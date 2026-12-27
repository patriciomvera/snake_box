import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s2275482 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 1157563659344281824) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 35736342749213) (lf 117659287601196) (lf 35736342749213) (lf 35736342749213)) (lf 11585104751532957909034) (lf 6107586587)) (node (node (lf 42334217805837) (lf 3326247) (lf 42334217805837) (lf 42334217805837)) (node (lf 774711505958748292) (lf 15436734566) (lf 774711505958748292) (lf 774711505958748292)) (lf 1441187618644951072) (lf 843875)) (node (node (lf 99516071190661) (lf 3490133) (lf 99516071190661) (lf 99516071190661)) (lf 58826892337187) (lf 1695949) (lf 130857723322538)) (node (node (lf 972865490711134344) (lf 3441023) (lf 972865490711134344) (lf 972865490711134344)) (lf 35737416605713) (lf 51132995510293) (lf 9445818464107209818288))) (node (node (node (lf 4630814725) (lf 3490053) (lf 4630814725) (lf 4630814725)) (node (lf 87046201075363972919820304) (lf 2031796) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 103916399665309) (lf 68725987057693)) (node (node (lf 1695903) (lf 3359031) (lf 1695903) (lf 1695903)) (node (lf 100616656707747) (lf 131956428636256) (lf 100616656707747) (lf 100616656707747)) (lf 1630403) (lf 61029808136231)) (node (node (lf 47832447000599) (lf 3375457) (lf 47832447000599) (lf 47832447000599)) (lf 59926672416811) (lf 14832738501) (lf 132507057873069)) (node (node (lf 120409073901723) (lf 14362402902) (lf 120409073901723) (lf 120409073901723)) (lf 106114751766697) (lf 122610110881943) (lf 2039989))) (node (node (node (lf 581639) (lf 3326223) (lf 581639) (lf 581639)) (node (lf 123708011454617) (lf 13087801408) (lf 123708011454617) (lf 123708011454617)) (lf 35738356211759) (lf 6510338139)) (node (node (lf 11879587985) (lf 3408193) (lf 11879587985) (lf 11879587985)) (lf 22542605918217) (lf 98530627489893313900199942) (lf 7047274537)) (node (node (lf 7895918115861830975622) (lf 3506535) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 8707709976289488486564) (lf 53331750395977) (lf 7449960495)) (node (node (lf 103914386137229) (lf 117657945423896) (lf 103914386137229) (lf 103914386137229)) (lf 3959840787) (lf 53332287332425) (lf 1024123))) (node (node (node (lf 110510650499205) (lf 3277083) (lf 110510650499205) (lf 110510650499205)) (node (lf 1351717) (lf 16107044931) (lf 1351717) (lf 1351717)) (lf 106115691372719) (lf 12986944727638820388896)) (node (node (lf 1220629) (lf 3162443) (lf 1220629) (lf 1220629)) (lf 89464347826474012186542088) (lf 99135754527527676485877768) (lf 132506789159081)) (node (node (lf 84626873552489231146975240) (lf 3473779) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 16040468655) (lf 132505178546321) (lf 13577312605488510795824)) (node (node (lf 6375596059) (lf 138548935098396) (lf 6375596059) (lf 6375596059)) (lf 93696104730988573316399126) (lf 136903762026697) (lf 7449862207)))) (node (node (node (node (lf 1597573) (lf 3187075) (lf 1597573) (lf 1597573)) (node (lf 18143888220177) (lf 12483723322) (lf 18143888220177) (lf 18143888220177)) (lf 94905178124557991190806554) (lf 14967070875)) (node (node (lf 95117487743109) (lf 3457321) (lf 95117487743109) (lf 95117487743109)) (node (lf 30239321546787) (lf 16913129596) (lf 30239321546787) (lf 30239321546787)) (lf 141300197744801) (lf 7315726435)) (node (node (lf 117108525670533) (lf 3424599) (lf 117108525670533) (lf 117108525670533)) (lf 10994736881380318601250) (lf 1794243) (lf 8389501035)) (node (node (lf 32437539397651) (lf 11274616839) (lf 32437539397651) (lf 32437539397651)) (lf 62126769446953) (lf 12544200348022960848916) (lf 974947))) (node (node (node (lf 11074084997) (lf 3383707) (lf 11074084997) (lf 11074084997)) (node (lf 123705863954589) (lf 12214362166) (lf 123705863954589) (lf 123705863954589)) (lf 106115557138589) (lf 123709890978005)) (node (node (lf 3288473613) (lf 3506487) (lf 3288473613) (lf 3288473613)) (node (lf 127005875314855) (lf 138553901154406) (lf 127005875314855) (lf 127005875314855)) (lf 5704851525) (lf 108203214782563847118569510)) (node (node (lf 84023517546408279781031942) (lf 3514795) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 11068532859376786292748) (lf 14832738445) (lf 139104127393965)) (node (node (lf 18143888236557) (lf 16107233392) (lf 18143888236557) (lf 18143888236557)) (lf 132504104607917) (lf 999917878962077846) (lf 138555109834932))) (node (node (node (lf 1630343) (lf 3277077) (lf 1630343) (lf 1630343)) (node (lf 1335331) (lf 117660629778496) (lf 1335331) (lf 1335331)) (lf 4362592287) (lf 6376087583)) (node (node (lf 1204243) (lf 3522881) (lf 1204243) (lf 1204243)) (lf 57727649128487) (lf 7896134315035445444742) (lf 7584161865)) (node (node (lf 18143619768341) (lf 3285391) (lf 18143619768341) (lf 18143619768341)) (lf 8707709976289488437388) (lf 62128917192777) (lf 132507192058031)) (node (node (lf 8117288054694580748428) (lf 16644243480) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 12148056213) (lf 12691792317210438467608) (lf 1007723))) (node (node (node (lf 92919001391241) (lf 3522845) (lf 92919001391241) (lf 92919001391241)) (node (lf 24741763391493) (lf 16912449603) (lf 24741763391493) (lf 24741763391493)) (lf 864796144299262110) (lf 141302345490593)) (node (node (lf 46731190542357) (lf 3293515) (lf 46731190542357) (lf 46731190542357)) (lf 92919941079177) (lf 128107668906183) (lf 1117020816129196200)) (node (node (lf 84628054252200188107210760) (lf 3187075) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 12819226791) (lf 8855446076609906966672) (lf 141303419363565)) (node (node (lf 86441664369572614550798358) (lf 11274838056) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 12752183446) (lf 123709622395033) (lf 1720442135247568958)))) (node (node (node (node (lf 1597587) (lf 3260675) (lf 1597587) (lf 1597587)) (node (lf 53328528777233) (lf 13423247432) (lf 53328528777233) (lf 53328528777233)) (lf 104466222637210) (lf 68725987057755)) (node (node (lf 112711552966797) (lf 3244331) (lf 112711552966797) (lf 112711552966797)) (node (lf 56628540153895) (lf 131955623329876) (lf 56628540153895) (lf 56628540153895)) (lf 9445602264933595480224) (lf 7315726405)) (node (node (lf 7822230220957683957892) (lf 3227993) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 129204227498147) (lf 5436448837) (lf 7584194637)) (node (node (lf 10404368998033204142098) (lf 12214255623) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 91882494582086001678942224) (lf 48934106587159) (lf 1007699))) (node (node (node (lf 13221601413) (lf 3195149) (lf 13221601413) (lf 13221601413)) (node (lf 88521223381137) (lf 117659958689846) (lf 88521223381137) (lf 88521223381137)) (lf 139101174472861) (lf 123709890863261)) (node (node (lf 5436088337) (lf 3309881) (lf 5436088337) (lf 5436088337)) (lf 127005875364007) (lf 5704818693) (lf 130857454854310)) (node (node (lf 100615985504407) (lf 3424613) (lf 100615985504407) (lf 100615985504407)) (lf 103915460059301) (lf 647239) (lf 1135039063399170220)) (node (node (lf 10478164980977407000588) (lf 92369177608216) (lf 10478164980977407000588) (lf 10478164980977407000588)) (lf 132503030800529) (lf 122060220711062) (lf 7986798679))) (node (node (node (lf 22541666230281) (lf 3326231) (lf 22541666230281) (lf 22541666230281)) (node (lf 3422871587) (lf 16644571200) (lf 3422871587) (lf 3422871587)) (lf 4228341807) (lf 123710025162911)) (node (node (lf 1812127763) (lf 3260743) (lf 1812127763) (lf 1812127763)) (lf 26940786647049) (lf 44535120453701) (lf 136905372803303)) (node (node (lf 48930482233367) (lf 3408241) (lf 48930482233367) (lf 48930482233367)) (lf 7449485359) (lf 101553310987325458780586000) (lf 1076488969238724782)) (node (node (lf 8117414157133615890572) (lf 12080873500) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 34638441930775) (lf 136904298930391) (lf 1711436586065690716))) (node (node (node (lf 6198790635083801870468) (lf 3359011) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 10773096719422698307588) (lf 126457259802696) (lf 10773096719422698307588) (lf 10773096719422698307588)) (lf 35738356228145) (lf 123709622460577)) (node (node (lf 86321931657363) (lf 3244369) (lf 86321931657363) (lf 86321931657363)) (lf 792726454291169416) (lf 8560262142083443769540) (lf 7315742819)) (node (node (lf 119307280507029) (lf 3416479) (lf 119307280507029) (lf 119307280507029)) (lf 1450033) (lf 6107619411) (lf 141303419363505)) (node (node (lf 10671579287) (lf 117659019165736) (lf 10671579287) (lf 10671579287)) (lf 35737953558569) (lf 8265118743802991411352) (lf 141304224751809)))) (node (node (node (node (lf 2483101701) (lf 3350935) (lf 2483101701) (lf 2483101701)) (node (lf 53330676293657) (lf 14362771542) (lf 53330676293657) (lf 53330676293657)) (lf 106115557187765) (lf 53332555767885)) (node (node (lf 9961593105864873607174) (lf 3522861) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 88858040197222780681601030) (lf 126458199326806) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 581699) (lf 1603340847549022244)) (node (node (lf 30238247673875) (lf 3244383) (lf 30238247673875) (lf 30238247673875)) (lf 1053937981860438178) (lf 5167947789) (lf 8389501005)) (node (node (lf 102814874558611) (lf 13422878792) (lf 102814874558611) (lf 102814874558611)) (lf 132503030849709) (lf 103367511405016791359471638) (lf 679987))) (node (node (node (lf 7231862348606289805445) (lf 3211535) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 123705863938193) (lf 16644489270) (lf 123705863938193) (lf 123705863938193)) (lf 1564735) (lf 9298154428528259072156)) (node (node (lf 11879456909) (lf 3522875) (lf 11879456909) (lf 11879456909)) (lf 8486322024707295297670) (lf 954873085387358340) (lf 130857387475110)) (node (node (lf 118208171532435) (lf 3359079) (lf 118208171532435) (lf 118208171532435)) (lf 103915460010125) (lf 1695943) (lf 7584211047)) (node (node (lf 121506840682651) (lf 102264782405656) (lf 121506840682651) (lf 121506840682651)) (lf 3959873587) (lf 48934106603545) (lf 17249018073))) (node (node (node (lf 79791760533807327459983364) (lf 3490073) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 11208532131) (lf 14228676692) (lf 11208532131) (lf 11208532131)) (lf 96111964126363120197550110) (lf 53332690018385)) (node (node (lf 10134659219) (lf 3424585) (lf 10134659219) (lf 10134659219)) (lf 57728185999369) (lf 48933703852041) (lf 136904835915945)) (node (node (lf 31337759285257) (lf 3539313) (lf 31337759285257) (lf 31337759285257)) (lf 7449468967) (lf 123709085556881) (lf 62129856716849)) (node (node (lf 4228128799) (lf 117658213859356) (lf 4228128799) (lf 4228128799)) (lf 93696104730989123407855654) (lf 136903762043033) (lf 208915598770268))) (node (node (node (lf 24740152582149) (lf 3211559) (lf 24740152582149) (lf 24740152582149)) (node (lf 99517413531813) (lf 14228774996) (lf 99517413531813) (lf 99517413531813)) (lf 1441187619047669808) (lf 9445746397716005191840)) (node (node (lf 117108525670547) (lf 3375445) (lf 117108525670547) (lf 117108525670547)) (lf 1044931881915941000) (lf 8560262142083443769480) (lf 109412288176133265261609002)) (node (node (lf 88520954912905) (lf 3539325) (lf 88520954912905) (lf 88520954912905)) (lf 62126769446959) (lf 51132995624981) (lf 141303419117745)) (node (node (lf 14966579351) (lf 138549740404776) (lf 14966579351) (lf 14966579351)) (lf 1405158271937331240) (lf 6376104027) (lf 141303956250849))))) (node (node (node (node (node (lf 1106053) (lf 1157563659344281792) (lf 1106053) (lf 1106053)) (node (lf 35736342749209) (lf 16644407340) (lf 35736342749209) (lf 35736342749209)) (lf 11585104751532957909018) (lf 104576584825608357357961242)) (node (node (lf 9887797112474236461060) (lf 3375401) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 810740302977712260) (lf 16107044943) (lf 810740302977712260) (lf 810740302977712260)) (lf 106115691421873) (lf 876643)) (node (node (lf 117108257235077) (lf 3539285) (lf 117108257235077) (lf 117108257235077)) (lf 58827831877675) (lf 1679555) (lf 1941613)) (node (node (lf 972865490711117960) (lf 3473791) (lf 972865490711117960) (lf 972865490711117960)) (lf 62126769446957) (lf 12544200349672429731908) (lf 9445818464106941382832))) (node (node (node (lf 78582687194285503361908741) (lf 3514795) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (node (lf 87046201075363972919787536) (lf 16912908412) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (lf 103916399599773) (lf 68725718556749)) (node (node (lf 927837191354318982) (lf 3408183) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 127004935774371) (lf 16644833376) (lf 127004935774371) (lf 127004935774371)) (lf 1613893) (lf 108203214782563847118798918)) (node (node (lf 47832446984211) (lf 3408225) (lf 47832446984211) (lf 47832446984211)) (lf 59926403964965) (lf 15906480325) (lf 139104127639725)) (node (node (lf 981871590655615122) (lf 15033491552) (lf 981871590655615122) (lf 981871590655615122)) (lf 97318390276241) (lf 119311441649815) (lf 2072789))) (node (node (node (lf 1122439) (lf 3358995) (lf 1122439) (lf 1122439)) (node (lf 123708011454609) (lf 109964048269376) (lf 123708011454609) (lf 123708011454609)) (lf 35738356211743) (lf 6510338135)) (node (node (lf 14027071633) (lf 3440961) (lf 14027071633) (lf 14027071633)) (lf 57727112241189) (lf 98531217785703672605851654) (lf 62129454243913)) (node (node (lf 7896026205551489900678) (lf 3539303) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 8707655931444491223180) (lf 62127843418185) (lf 7449927727)) (node (node (lf 121506572181645) (lf 123155503644696) (lf 121506572181645) (lf 121506572181645)) (lf 11289668611578869858322) (lf 53332287332377) (lf 8389615723))) (node (node (node (lf 92919001325701) (lf 3326235) (lf 92919001325701) (lf 92919001325701)) (node (lf 24741763391523) (lf 16107724912) (lf 24741763391523) (lf 24741763391523)) (lf 106115691372703) (lf 141302345490653)) (node (node (lf 15944596496403) (lf 3195211) (lf 15944596496403) (lf 15944596496403)) (lf 89464347826477860678582280) (lf 99135754527527676485861384) (lf 136904835670185)) (node (node (lf 84628054144109948558278664) (lf 3539315) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 11745452199) (lf 132506252353681) (lf 13577312605488242360368)) (node (node (lf 4228112407) (lf 12080971816) (lf 4228112407) (lf 4228112407)) (lf 105015642742935) (lf 119311307448473) (lf 1720442135784570974)))) (node (node (node (node (lf 1204359) (lf 3195139) (lf 1204359) (lf 1204359)) (node (lf 35736342732825) (lf 12886376512) (lf 35736342732825) (lf 35736342732825)) (lf 105015911211163) (lf 122060556427418)) (node (node (lf 95118293082253) (lf 3506473) (lf 95118293082253) (lf 95118293082253)) (node (lf 56627600613411) (lf 117661971955796) (lf 56627600613411) (lf 56627600613411)) (lf 869299194305052832) (lf 7047241797)) (node (node (lf 7822122132367603810436) (lf 3473751) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 96218878664867) (lf 1925315) (lf 7315742765)) (node (node (lf 50031738724379) (lf 11275395112) (lf 50031738724379) (lf 50031738724379)) (lf 62125695639569) (lf 12544200349672429617172) (lf 974931))) (node (node (node (lf 13221568645) (lf 3178761) (lf 13221568645) (lf 13221568645)) (node (lf 106113677910169) (lf 13087719478) (lf 106113677910169) (lf 106113677910169)) (lf 139101174472885) (lf 123709890977949)) (node (node (lf 5435957261) (lf 3522871) (lf 5435957261) (lf 5435957261)) (node (lf 100617059360931) (lf 16644964464) (lf 100617059360931) (lf 100617059360931)) (lf 5704884293) (lf 108203214782563297027211302)) (node (node (lf 87421443301523) (lf 3539297) (lf 87421443301523) (lf 87421443301523)) (lf 11068532859376786243596) (lf 15906480269) (lf 1135039063399416012)) (node (node (lf 18143888187405) (lf 2031623) (lf 18143888187405) (lf 18143888187405)) (lf 132503030833297) (lf 122060287959190) (lf 974951))) (node (node (node (lf 1122313) (lf 3211543) (lf 1122313) (lf 1122313)) (node (lf 2617548835) (lf 123158187999296) (lf 2617548835) (lf 2617548835)) (lf 34638576148527) (lf 6376054815)) (node (node (lf 1543675923) (lf 3547567) (lf 1543675923) (lf 1543675923)) (lf 57728185999399) (lf 8486430125394151096454) (lf 7584161833)) (node (node (lf 31337759301653) (lf 3309935) (lf 31337759301653) (lf 31337759301653)) (lf 1433647) (lf 53331750363153) (lf 1080995317913796814)) (node (node (lf 8117414157133615939732) (lf 138548666662936) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 103366241058964) (lf 119311441764553) (lf 1007707))) (node (node (node (lf 110511187435657) (lf 3522847) (lf 110511187435657) (lf 110511187435657)) (node (lf 3020234789) (lf 16913031292) (lf 3020234789) (lf 3020234789)) (lf 864796144030826654) (lf 123709890961617)) (node (node (lf 46730922074117) (lf 3342667) (lf 46730922074117) (lf 46730922074117)) (lf 128104447402149) (lf 119310502125705) (lf 1117024664621220008)) (node (node (lf 84628054252200188107194376) (lf 3219847) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 16040452263) (lf 5839167571) (lf 132507192107217)) (node (node (lf 10805829783) (lf 13087604776) (lf 10805829783) (lf 10805829783)) (lf 12282282134) (lf 136904298930329) (lf 1720439936224313406)))) (node (node (node (node (lf 1597603) (lf 3285391) (lf 1597603) (lf 1597603)) (node (lf 53330676293661) (lf 1474639) (lf 53330676293661) (lf 53330676293661)) (lf 855787295844155546) (lf 53332555816989)) (node (node (lf 918820095555379332) (lf 3309867) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 30239724199971) (lf 16644735060) (lf 30239724199971) (lf 30239724199971)) (lf 1153027620231053472) (lf 1603340847951921220)) (node (node (lf 7822230220957885309060) (lf 3359067) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 129205167038635) (lf 6241787981) (lf 7584194605)) (node (node (lf 10404369013426501148690) (lf 12214919222) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 91882494649641645491191824) (lf 52232641372183) (lf 1007667))) (node (node (node (lf 11074183301) (lf 3244301) (lf 11074183301) (lf 11074183301)) (node (lf 106113677893785) (lf 123157516910646) (lf 106113677893785) (lf 106113677893785)) (lf 103915996946589) (lf 121510330736797)) (node (node (lf 5436219409) (lf 3359035) (lf 5436219409) (lf 5436219409)) (lf 6715398561535624495238) (lf 117111747322053) (lf 1071984270166769830)) (node (node (lf 118208171548823) (lf 3457381) (lf 118208171548823) (lf 118208171548823)) (lf 130303739125925) (lf 778319) (lf 1957999)) (node (node (lf 10478164982626875768844) (lf 94568200896536) (lf 10478164982626875768844) (lf 10478164982626875768844)) (lf 132504104607889) (lf 1777753) (lf 7986798647))) (node (node (node (lf 40134926016521) (lf 3375385) (lf 40134926016521) (lf 40134926016521)) (node (lf 6644097059) (lf 138551351017536) (lf 6644097059) (lf 6644097059)) (lf 4228341791) (lf 1008928926708908190)) (node (node (lf 3422740499) (lf 3342663) (lf 3422740499) (lf 3422740499)) (lf 31338833158153) (lf 57729796874311) (lf 132506789404873)) (node (node (lf 18143619751945) (lf 3441009) (lf 18143619751945) (lf 18143619751945)) (lf 4228243499) (lf 101553901283135817486237712) (lf 1974385)) (node (node (lf 1302559) (lf 100066027552796) (lf 1302559) (lf 1302559)) (lf 30239992635415) (lf 123709622509721) (lf 208915598884972))) (node (node (node (lf 7379382255801213173892) (lf 3391779) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 95119098552483) (lf 131954818023496) (lf 95119098552483) (lf 95119098552483)) (lf 35738356228129) (lf 141302345375905)) (node (node (lf 99516071190675) (lf 3293521) (lf 99516071190675) (lf 99516071190675)) (lf 1044931881915957412) (lf 7969930299079227113608) (lf 7315742763)) (node (node (lf 88520954929289) (lf 3441021) (lf 88520954929289) (lf 88520954929289)) (lf 26941189365801) (lf 102157552558725185994768402) (lf 141303419347177)) (node (node (lf 12819095707) (lf 126455112319016) (lf 12819095707) (lf 12819095707)) (lf 35737953558553) (lf 9150562459341049888920) (lf 141304224686305)))) (node (node (node (node (lf 4630618117) (lf 3424517) (lf 4630618117) (lf 4630618117)) (node (lf 53330676293649) (lf 15033860192) (lf 53330676293649) (lf 53330676293649)) (lf 106115557187757) (lf 68725987057749)) (node (node (lf 1302673) (lf 3178801) (lf 1302673) (lf 1302673)) (node (lf 88859811084653856798556166) (lf 131955757547606) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 680003) (lf 1603340847951675428)) (node (node (lf 47830433718291) (lf 3277151) (lf 47830433718291) (lf 47830433718291)) (lf 1053944579064422562) (lf 14027432133) (lf 8389500973)) (node (node (lf 120407060603027) (lf 1695879) (lf 120407060603027) (lf 120407060603027)) (lf 106114751783081) (lf 103367511432038939215052822) (lf 13651140118577370775602))) (node (node (node (lf 73735) (lf 3244303) (lf 73735) (lf 73735)) (node (lf 123708011454621) (lf 138550679928886) (lf 123708011454621) (lf 123708011454621)) (lf 35738356244535) (lf 9298167940976408625308)) (node (node (lf 10805715081) (lf 3277119) (lf 10805715081) (lf 10805715081)) (lf 1384489) (lf 954875284410613892) (lf 1908841)) (node (node (lf 118209782145171) (lf 3408231) (lf 118209782145171) (lf 118209782145171)) (lf 130304812884133) (lf 1827023) (lf 62129856897071)) (node (node (lf 86322065875085) (lf 105563317338136) (lf 86322065875085) (lf 86322065875085)) (lf 3691405347) (lf 53332287348809) (lf 16712016089))) (node (node (node (lf 79791760605864921497911300) (lf 3522841) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 11476967587) (lf 14362894422) (lf 11476967587) (lf 11476967587)) (lf 106115691405495) (lf 53332690018337)) (node (node (lf 10403094675) (lf 3457353) (lf 10403094675) (lf 10403094675)) (lf 89462576903014139050622984) (lf 57729796874249) (lf 128108608430249)) (node (node (lf 31338296188937) (lf 3359091) (lf 31338296188937) (lf 31338296188937)) (lf 7449600047) (lf 132505178579089) (lf 62129722499121)) (node (node (lf 6375612447) (lf 126454307012636) (lf 6375612447) (lf 6375612447)) (lf 93696104730989123407855638) (lf 123709622493385) (lf 17249050861))) (node (node (node (lf 24740957921293) (lf 3227943) (lf 24740957921293) (lf 24740957921293)) (node (lf 95119098552453) (lf 14362001487) (lf 95119098552453) (lf 95119098552453)) (lf 1441187619047669792) (lf 9445746397716005126304)) (node (node (lf 86321931657349) (lf 3391829) (lf 86321931657349) (lf 86321931657349)) (lf 1400875) (lf 8560262142083443753096) (lf 16040960235)) (node (node (lf 720660063086346376) (lf 3359103) (lf 720660063086346376) (lf 720660063086346376)) (lf 35737416605737) (lf 46734814781461) (lf 9445818464107210014928)) (node (node (lf 14966841503) (lf 12081004588) (lf 14966841503) (lf 14966841503)) (lf 1405154423445192728) (lf 6241869907) (lf 141303956250817))))) (node (node (node (node (node (lf 1204357) (lf 1157563659344150720) (lf 1204357) (lf 1204357)) (node (lf 53328528793625) (lf 138550008840236) (lf 53328528793625) (lf 53328528793625)) (lf 11585104751532957843482) (lf 14967087323)) (node (node (lf 9887797121270329483268) (lf 3408169) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 810742502000967812) (lf 2031695) (lf 810742502000967812) (lf 810742502000967812)) (lf 141300197744829) (lf 811043)) (node (node (lf 117110136316053) (lf 3359063) (lf 117110136316053) (lf 117110136316053)) (lf 10994736874783114616866) (lf 1794253) (lf 7584194667)) (node (node (lf 1269787) (lf 3506559) (lf 1269787) (lf 1269787)) (lf 62125695672337) (lf 12544200349672429731860) (lf 9445818463007429755056))) (node (node (node (lf 9463472261) (lf 3522821) (lf 9463472261) (lf 9463472261)) (node (lf 88521357631641) (lf 102266795671606) (lf 88521357631641) (lf 88521357631641)) (lf 139100906021021) (lf 68725718556701)) (node (node (lf 1187857) (lf 3424567) (lf 1187857) (lf 1187857)) (node (lf 100617059377319) (lf 131956831289446) (lf 100617059377319) (lf 100617059377319)) (lf 46734412161093) (lf 108203214782563847118798886)) (node (node (lf 47832447049751) (lf 3440993) (lf 47832447049751) (lf 47832447049751)) (lf 11068532859376786292772) (lf 13758931085) (lf 139104396091565)) (node (node (lf 981886983952621714) (lf 15436144742) (lf 981886983952621714) (lf 981886983952621714)) (lf 132503030833321) (lf 122609976533143) (lf 2072757))) (node (node (node (lf 1237127) (lf 3391763) (lf 1237127) (lf 1237127)) (node (lf 8264866511433774596240) (lf 12885549120) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 4362592311) (lf 6510338079)) (node (node (lf 14027202705) (lf 3473729) (lf 14027202705) (lf 14027202705)) (lf 31339370061863) (lf 98531217821735768159698950) (lf 62129454243881)) (node (node (lf 7896026205551422750854) (lf 3359083) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 8707709976289488486540) (lf 62128917192781) (lf 110620845065368920025317422)) (node (node (lf 121508719730837) (lf 126454038577176) (lf 121508719730837) (lf 121508719730837)) (lf 103915996881045) (lf 48933972287513) (lf 8389615707))) (node (node (node (lf 110511187370117) (lf 3375389) (lf 110511187370117) (lf 110511187370117)) (node (lf 2751766563) (lf 2031683) (lf 2751766563) (lf 2751766563)) (lf 105015911309487) (lf 141302345490641)) (node (node (lf 46730922074131) (lf 3244363) (lf 46730922074131) (lf 46730922074131)) (lf 89464347826477860678565896) (lf 128106595147973) (lf 1117024664621465800)) (node (node (lf 84628054252200188107210772) (lf 3252619) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 12819226795) (lf 8855446076609906966728) (lf 13577312604388730732592)) (node (node (lf 6375596055) (lf 100066832859176) (lf 6375596055) (lf 6375596055)) (lf 104465886920854) (lf 136903762026649) (lf 1720442135784570942)))) (node (node (node (node (lf 1335431) (lf 3227907) (lf 1335431) (lf 1335431)) (node (lf 53328528777241) (lf 1474627) (lf 53328528777241) (lf 53328528777241)) (lf 855787295844155546) (lf 1810525)) (node (node (lf 112711552868493) (lf 3522857) (lf 112711552868493) (lf 112711552868493)) (node (lf 30239724216359) (lf 123159530176596) (lf 30239724216359) (lf 30239724216359)) (lf 1153027620231151792) (lf 7315677253)) (node (node (lf 7822230220957885309074) (lf 3490135) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 102816082665643) (lf 1925339) (lf 68726792478765)) (node (node (lf 32437673615379) (lf 1474567) (lf 32437673615379) (lf 32437673615379)) (lf 62126769446929) (lf 14564368533) (lf 974899))) (node (node (node (lf 10000375941) (lf 3227913) (lf 10000375941) (lf 10000375941)) (node (lf 123705863954585) (lf 109963377180726) (lf 123705863954585) (lf 123705863954585)) (lf 106115557073053) (lf 121510733455517)) (node (node (lf 2214731785) (lf 3227961) (lf 2214731785) (lf 2214731785)) (node (lf 127005338427555) (lf 138554572243056) (lf 127005338427555) (lf 127005338427555)) (lf 46734412128261) (lf 128108608413863)) (node (node (lf 100615582834835) (lf 3375461) (lf 100615582834835) (lf 100615582834835)) (lf 97318390292645) (lf 8707854109071898083468) (lf 1135039063399415980)) (node (node (lf 85837127537679366701088780) (lf 2031751) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (lf 106114751733905) (lf 118761685827734) (lf 974935))) (node (node (node (lf 13745036271621) (lf 3227927) (lf 13745036271621) (lf 13745036271621)) (node (lf 2885984291) (lf 126456722931776) (lf 2885984291) (lf 2885984291)) (lf 34638576148511) (lf 105784551419033653416149022)) (node (node (lf 1812111379) (lf 3211591) (lf 1812111379) (lf 1812111379)) (lf 57727112241161) (lf 8486466157489704943750) (lf 7047028777)) (node (node (lf 18143619768329) (lf 3342703) (lf 18143619768329) (lf 18143619768329)) (lf 3288719403) (lf 62127843385361) (lf 1080995317913600174)) (node (node (lf 8117414157133615939724) (lf 92369446043676) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 1499191) (lf 119311441764505) (lf 1007675))) (node (node (node (lf 110512261177481) (lf 3178785) (lf 110512261177481) (lf 110512261177481)) (node (lf 2751766533) (lf 116561655005256) (lf 2751766533) (lf 2751766533)) (lf 860289795624386718) (lf 141302345474265)) (node (node (lf 46731190509573) (lf 3178833) (lf 46731190509573) (lf 46731190509573)) (lf 97318121824393) (lf 128106595147913) (lf 1925227)) (node (node (lf 88520954929301) (lf 3375485) (lf 88520954929301) (lf 88520954929301)) (lf 16040583343) (lf 6107603027) (lf 132507192107185)) (node (node (lf 12819112095) (lf 109962437656616) (lf 12819112095) (lf 12819112095)) (lf 104465886920854) (lf 136903761928345) (lf 14093861976347205419070)))) (node (node (node (node (lf 873787397950718084) (lf 3293443) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 35736342700049) (lf 1695924) (lf 35736342700049) (lf 35736342700049)) (lf 103366643761306) (lf 68725718605909)) (node (node (lf 918828891648401540) (lf 3326251) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 56628540137507) (lf 138552693194836) (lf 56628540137507) (lf 56628540137507)) (lf 1153027620096835744) (lf 1603340847951921188)) (node (node (lf 1237015) (lf 3391835) (lf 1237015) (lf 1237015)) (lf 102816082649251) (lf 7315529805) (lf 68727060930637)) (node (node (lf 87421711769747) (lf 12885426183) (lf 87421711769747) (lf 87421711769747)) (lf 97318524526761) (lf 103367511432038939215151174) (lf 811091))) (node (node (node (lf 13221666949) (lf 3326221) (lf 13221666949) (lf 13221666949)) (node (lf 123705863938201) (lf 126456051843126) (lf 123705863938201) (lf 123705863938201)) (lf 9298010295745849426076) (lf 9298167940976811344076)) (node (node (lf 9731940489) (lf 3391803) (lf 9731940489) (lf 9731940489)) (lf 8486285992611741450374) (lf 112713432342661) (lf 127558852591782)) (node (node (lf 118209782161559) (lf 3506533) (lf 118209782161559) (lf 118209782161559)) (lf 130304812884139) (lf 909391) (lf 62129856929895)) (node (node (lf 88521223397517) (lf 12080840728) (lf 88521223397517) (lf 88521223397517)) (lf 8855234388183685070992) (lf 53332287348821) (lf 7986667575))) (node (node (node (lf 40134926082057) (lf 3408153) (lf 40134926082057) (lf 40134926082057)) (node (lf 3422904355) (lf 13423370312) (lf 3422904355) (lf 3422904355)) (lf 4228309039) (lf 1004422578034032798)) (node (node (lf 5570224147) (lf 3375433) (lf 5570224147) (lf 5570224147)) (lf 57728185999397) (lf 44535120453641) (lf 132506789404841)) (node (node (lf 31338296188949) (lf 3457393) (lf 31338296188949) (lf 31338296188949)) (lf 7449468971) (lf 132505178579145) (lf 62129856946225)) (node (node (lf 2214846491) (lf 109961632350236) (lf 2214846491) (lf 2214846491)) (lf 34638307581975) (lf 136903762043081) (lf 208915598884956))) (node (node (node (lf 7379454313395251101828) (lf 3457315) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 99517145063587) (lf 16644636744) (lf 99517145063587) (lf 99517145063587)) (lf 35737953509409) (lf 9445746397716005191888)) (node (node (lf 117108257235091) (lf 3342673) (lf 117108257235091) (lf 117108257235091)) (lf 1044928033423917192) (lf 8560226109437932765320) (lf 7449960547)) (node (node (lf 119307817394327) (lf 3473789) (lf 119307817394327) (lf 119307817394327)) (lf 35737416622125) (lf 1744981) (lf 132507057856689)) (node (node (lf 14966579355) (lf 131952670539816) (lf 14966579355) (lf 14966579355)) (lf 31339772715033) (lf 9150593986187708924056) (lf 141304224686273)))) (node (node (node (node (lf 2483200005) (lf 3449251) (lf 2483200005) (lf 2483200005)) (node (lf 87045020344130017658339344) (lf 15436513382) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 106115557187741) (lf 53332555767837)) (node (node (lf 1433745) (lf 3309873) (lf 1433745) (lf 1433745)) (node (lf 88859811120685952352403462) (lf 16644751446) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 811075) (lf 1892455)) (node (node (lf 30238650343447) (lf 3318163) (lf 30238650343447) (lf 30238650343447)) (lf 1417261) (lf 14832771277) (lf 7315497005)) (node (node (lf 120409073885339) (lf 14228185172) (lf 120409073885339) (lf 120409073885339)) (lf 132503030849705) (lf 103367511432038389123694614) (lf 2072825))) (node (node (node (lf 188423) (lf 3260687) (lf 188423) (lf 188423)) (node (lf 106113677861009) (lf 117660227125306) (lf 106113677861009) (lf 106113677861009)) (lf 35738356244511) (lf 1826911)) (node (node (lf 11879456905) (lf 3350935) (lf 11879456905) (lf 11879456905)) (lf 26940786663461) (lf 1630279) (lf 7584161895)) (node (node (lf 118209782210711) (lf 3424615) (lf 118209782210711) (lf 118209782210711)) (lf 130303739076749) (lf 1958095) (lf 7584210991)) (node (node (lf 103914386186389) (lf 109961363914776) (lf 103914386186389) (lf 103914386186389)) (lf 3691405331) (lf 53332287348761) (lf 141303956185305))) (node (node (node (lf 84122371432581) (lf 3195163) (lf 84122371432581) (lf 84122371432581)) (node (lf 11476983971) (lf 15033983072) (lf 11476983971) (lf 11476983971)) (lf 106115691405487) (lf 12986944728738600517712)) (node (node (lf 10403111059) (lf 3490121) (lf 10403111059) (lf 10403111059)) (lf 89464347826477860678582308) (lf 99135754527527676485877828) (lf 136905372803273)) (node (node (lf 48930482233353) (lf 3391859) (lf 48930482233353) (lf 48930482233353)) (lf 11879702695) (lf 132506252353737) (lf 13577312605488510992464)) (node (node (lf 2080595991) (lf 131951865233436) (lf 2080595991) (lf 2080595991)) (lf 93696104703966975552176150) (lf 136904298930389) (lf 8255299679))) (node (node (node (lf 24740957888517) (lf 3260711) (lf 24740957888517) (lf 24740957888517)) (node (lf 99517145063557) (lf 14362992726) (lf 99517145063557) (lf 99517145063557)) (lf 1441187619047604256) (lf 9445746397715736690848)) (node (node (lf 99516339658901) (lf 3424597) (lf 99516339658901) (lf 99516339658901)) (lf 32438747504683) (lf 876635) (lf 15906726059)) (node (node (lf 972865490711134356) (lf 3383707) (lf 972865490711134356) (lf 972865490711134356)) (lf 26941055115281) (lf 51133264076869) (lf 9445818464107210014896)) (node (node (lf 1318945) (lf 100067101294636) (lf 1318945) (lf 1318945)) (lf 1531963) (lf 6241869851) (lf 141303956119745))))) (node (node (node (node (node (lf 1335429) (lf 1157563658807279808) (lf 1335429) (lf 1335429)) (node (lf 53330676293663) (lf 12215287862) (lf 53330676293663) (lf 53330676293663)) (lf 11585104749883086422042) (lf 14832853147)) (node (node (lf 86321394720901) (lf 3424553) (lf 86321394720901) (lf 86321394720901)) (node (lf 1368103) (lf 2031823) (lf 1368103) (lf 1368103)) (lf 141300197744817) (lf 6913024035)) (node (node (lf 99516339626117) (lf 3408215) (lf 99516339626117) (lf 99516339626117)) (lf 10994736881380318609451) (lf 1925325) (lf 68727060930667)) (node (node (lf 32437673631771) (lf 3539327) (lf 32437673631771) (lf 32437673631771)) (lf 35737416572945) (lf 12544182333624451366932) (lf 1007735))) (node (node (node (lf 10000343173) (lf 3547567) (lf 10000343173) (lf 10000343173)) (node (lf 106113677910173) (lf 105565330604086) (lf 106113677910173) (lf 106113677910173)) (lf 106115557138605) (lf 68725718491165)) (node (node (lf 2214731789) (lf 3473719) (lf 2214731789) (lf 2214731789)) (node (lf 127005338443943) (lf 16644882534) (lf 127005338443943) (lf 127005338443943)) (lf 5167980613) (lf 108203214755541699262988326)) (node (node (lf 84023517438318590189256710) (lf 3490145) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 90673421184014633310388236) (lf 15906611405) (lf 132507057627309)) (node (node (lf 1286173) (lf 16107044871) (lf 1286173) (lf 1286173)) (lf 106114751766673) (lf 122060287959238) (lf 1745077))) (node (node (node (lf 1368199) (lf 3195157) (lf 1368199) (lf 1368199)) (node (lf 8265006124671624773776) (lf 116561118134336) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 4362592303) (lf 6376087639)) (node (node (lf 7674638256168252833928) (lf 3506497) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 26940786663433) (lf 127008023060679) (lf 57731273269289)) (node (node (lf 1253401) (lf 3211631) (lf 1253401) (lf 1253401)) (lf 8707709974640019669132) (lf 53331750395921) (lf 132507192090855)) (node (node (lf 6936696433977169445004) (lf 131951596797976) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 12685058197) (lf 53332287234073) (lf 8389615675))) (node (node (node (lf 110512261111941) (lf 3391773) (lf 110512261111941) (lf 110512261111941)) (node (lf 3020202019) (lf 2031811) (lf 3020202019) (lf 3020202019)) (lf 105015911309471) (lf 123710025113761)) (node (node (lf 46731190509587) (lf 3260747) (lf 46731190509587) (lf 46731190509587)) (lf 97318121824421) (lf 128107132035271) (lf 1080992019110232232)) (node (node (lf 84628054252196339615170568) (lf 3449251) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 16040452267) (lf 8265082710607389065360) (lf 132507192107241)) (node (node (lf 6375858207) (lf 105564391079976) (lf 6375858207) (lf 6375858207)) (lf 12752183462) (lf 136904298930377) (lf 1720442135784439870)))) (node (node (node (node (lf 1335443) (lf 3252619) (lf 1335443) (lf 1335443)) (node (lf 35736342732817) (lf 1597620) (lf 35736342732817) (lf 35736342732817)) (lf 104466222637226) (lf 53332555817045)) (node (node (lf 95118293049477) (lf 3195179) (lf 95118293049477) (lf 95118293049477)) (node (lf 56628003282983) (lf 126458065109076) (lf 56628003282983) (lf 56628003282983)) (lf 1153027620231151776) (lf 6644342821)) (node (node (lf 7822230218758660702340) (lf 3539287) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 102815948431523) (lf 1053962173398220994) (lf 8389533805)) (node (node (lf 50029859659795) (lf 1474695) (lf 50029859659795) (lf 50029859659795)) (lf 91880723694654925561987088) (lf 1761367) (lf 1007715))) (node (node (node (lf 11074117765) (lf 3178765) (lf 11074117765) (lf 11074117765)) (node (lf 123708011454623) (lf 116560447045686) (lf 123708011454623) (lf 123708011454623)) (lf 139101174472877) (lf 123709890928797)) (node (node (lf 3288604689) (lf 3277113) (lf 3288604689) (lf 3288604689)) (node (lf 127005875298467) (lf 16913465468) (lf 127005875298467) (lf 127005875298467)) (lf 5167947781) (lf 130857454854342)) (node (node (lf 118207768879251) (lf 3391845) (lf 118207768879251) (lf 118207768879251)) (lf 103915728511147) (lf 663631) (lf 1135037413930401964)) (node (node (lf 10478164982626875818004) (lf 16912539772) (lf 10478164982626875818004) (lf 10478164982626875818004)) (lf 132504104607913) (lf 999917878962077846) (lf 974903))) (node (node (node (lf 22541666164741) (lf 3277079) (lf 22541666164741) (lf 22541666164741)) (node (lf 2886000675) (lf 131954281152576) (lf 2886000675) (lf 2886000675)) (lf 4228341815) (lf 123710025195735)) (node (node (lf 3422724115) (lf 3227975) (lf 3422724115) (lf 3422724115)) (lf 31339370061861) (lf 1646665) (lf 62129453998121)) (node (node (lf 31338296188951) (lf 3375473) (lf 31338296188951) (lf 31338296188951)) (lf 3288719399) (lf 62128917192721) (lf 1080995317645164718)) (node (node (lf 8117414155484147122316) (lf 94568469331996) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 34638441930791) (lf 123709622509769) (lf 2072701))) (node (node (node (lf 110512261243017) (lf 3277089) (lf 110512261243017) (lf 110512261243017)) (node (lf 3020201989) (lf 117661166649416) (lf 3020201989) (lf 3020201989)) (lf 1581121) (lf 123709890896033)) (node (node (lf 10182728842672787832836) (lf 3211601) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 97318121808009) (lf 119311039013001) (lf 7449976939)) (node (node (lf 84122774184073) (lf 3391869) (lf 84122774184073) (lf 84122774184073)) (lf 8781505959783715651750) (lf 5704933395) (lf 141303419363537)) (node (node (lf 14966595743) (lf 116559507521576) (lf 14966595743) (lf 14966595743)) (lf 104465886920854) (lf 9150593986187843240136) (lf 141304224751857)))) (node (node (node (node (lf 1089541) (lf 3326211) (lf 1089541) (lf 1089541)) (node (lf 53328528744465) (lf 14228553812) (lf 53328528744465) (lf 53328528744465)) (lf 104466155389082) (lf 68725718605853)) (node (node (lf 918828892453707908) (lf 3457325) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 56628540203047) (lf 123159664394326) (lf 56628540203047) (lf 56628540203047)) (lf 565315) (lf 1603338648525766692)) (node (node (lf 17044108140563) (lf 3211615) (lf 17044108140563) (lf 17044108140563)) (lf 129205167022243) (lf 6241755205) (lf 68727060930605)) (node (node (lf 102815008792731) (lf 12886007872) (lf 102815008792731) (lf 102815008792731)) (lf 106114751783085) (lf 103367511432038939215151126) (lf 811059))) (node (node (node (lf 13221798021) (lf 3162383) (lf 13221798021) (lf 13221798021)) (node (lf 106113677893777) (lf 131953610063926) (lf 106113677893777) (lf 106113677893777)) (lf 9298023808193998979228) (lf 9298167940976811344028)) (node (node (lf 10805715085) (lf 3440955) (lf 10805715085) (lf 10805715085)) (lf 8486322024707362447494) (lf 117111478853765) (lf 1071984270166769830)) (node (node (lf 100615985488019) (lf 3539301) (lf 100615985488019) (lf 100615985488019)) (lf 130304007577765) (lf 1712335) (lf 7584211051)) (node (node (lf 103914654638235) (lf 100065759117336) (lf 103914654638235) (lf 103914654638235)) (lf 8855301943827497287824) (lf 48934106603593) (lf 17249018089))) (node (node (node (lf 79790579942186610048679940) (lf 3424537) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 87650737709102135901454371) (lf 1695939) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 4228309023) (lf 1843297)) (node (node (lf 82814444134824463330082835) (lf 3408201) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 57728186064937) (lf 48933703852101) (lf 136904835915977)) (node (node (lf 48930482233365) (lf 3482023) (lf 48930482233365) (lf 48930482233365)) (lf 4228243495) (lf 132506252353741) (lf 62129856913457)) (node (node (lf 2214846487) (lf 116558702215196) (lf 2214846487) (lf 2214846487)) (lf 93694038668630720082395158) (lf 119311441666201) (lf 1711436586065690716))) (node (node (node (lf 1155085) (lf 3309861) (lf 1155085) (lf 1155085)) (node (lf 99517413499043) (lf 138551887888456) (lf 99517413499043) (lf 99517413499043)) (lf 11806208975238511067168) (lf 8302034753247350751392)) (node (node (lf 99516339626131) (lf 3227987) (lf 99516339626131) (lf 99516339626131)) (lf 1044931881915957384) (lf 8560262138234951729288) (lf 7449960491)) (node (node (lf 119307280507017) (lf 3506557) (lf 119307280507017) (lf 119307280507017)) (lf 35737416622121) (lf 51133264076883) (lf 132507057660081)) (node (node (lf 12819095703) (lf 16644374568) (lf 12819095703) (lf 12819095703)) (lf 35737953443865) (lf 1794139) (lf 141304224555201)))) (node (node (node (node (lf 4630683653) (lf 3482023) (lf 4630683653) (lf 4630683653)) (node (lf 87046200935750735069642768) (lf 16107602032) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 103916399665325) (lf 68725987057741)) (node (node (lf 1433759) (lf 3277107) (lf 1433759) (lf 1433759)) (node (lf 96218610196643) (lf 138552827412566) (lf 96218610196643) (lf 96218610196643)) (lf 1614019) (lf 61029942616135)) (node (node (lf 47830836387863) (lf 3342687) (lf 47830836387863) (lf 47830836387863)) (lf 26941055131685) (lf 15906513101) (lf 68726792233005)) (node (node (lf 102815008776339) (lf 14362001415) (lf 102815008776339) (lf 102815008776339)) (lf 132504104607919) (lf 122610110881991) (lf 2040021))) (node (node (node (lf 319495) (lf 3293455) (lf 319495) (lf 319495)) (node (lf 123705863905425) (lf 16644522042) (lf 123705863905425) (lf 123705863905425)) (lf 4362592315) (lf 53332690034775)) (node (node (lf 14026940553) (lf 3375425) (lf 14026940553) (lf 14026940553)) (lf 31338833174565) (lf 56630687899719) (lf 7047274569)) (node (node (lf 6715326495144419672198) (lf 3457383) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 6936768500368374268044) (lf 1712209) (lf 7449960551)) (node (node (lf 88521223348365) (lf 116558433779736) (lf 88521223348365) (lf 88521223348365)) (lf 3959840803) (lf 48934106505241) (lf 140754200363224))) (node (node (node (lf 92918464454789) (lf 3244315) (lf 92918464454789) (lf 92918464454789)) (node (lf 93469629776035) (lf 15436636262) (lf 93469629776035) (lf 93469629776035)) (lf 106115691405471) (lf 12986944728738600517664)) (node (node (lf 84672462880915) (lf 3539273) (lf 84672462880915) (lf 84672462880915)) (lf 89464347790445215167578120) (lf 99135754527523827993837576) (lf 136905372803241)) (node (node (lf 48932092911641) (lf 3424627) (lf 48932092911641) (lf 48932092911641)) (lf 12819243183) (lf 123709085524113) (lf 13577312605488510992432)) (node (node (lf 4228112411) (lf 16644276252) (lf 4228112411) (lf 4228112411)) (lf 93696104730989123407757334) (lf 123709622493337) (lf 7986733119))) (node (node (node (lf 42333143932933) (lf 3309863) (lf 42333143932933) (lf 42333143932933)) (node (lf 99517413499013) (lf 15034081376) (lf 99517413499013) (lf 99517413499013)) (lf 11806208975238511067168) (lf 9445746396616225063072)) (node (node (lf 117108525703317) (lf 3473749) (lf 117108525703317) (lf 117108525703317)) (lf 32438613270563) (lf 12175328519692063703106) (lf 16040943787)) (node (node (lf 972861642219094152) (lf 3408255) (lf 972861642219094152) (lf 972861642219094152)) (lf 62125695672361) (lf 51133264076821) (lf 8892402629997261095088)) (node (node (lf 18144022470681) (lf 116559775957036) (lf 18144022470681) (lf 18144022470681)) (lf 11584834533905444192282) (lf 6376087579) (lf 141303419248833))))))
set_option maxRecDepth 524288 in
private def p2275482 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x20b64b2882c98ab17b4371806f09f5314e3e087d09213197c40ec81d121105e605d802702f201ca628c5d10b55313e49c896c989b1b7c3f787be98971f1c31087d491d723ac27f43ef850e0fba624c16915a212025e7c6810d822f3c603869489c3152c2704b4987d60fa41b48b48988f16ac27585b0988b30dc5d187d4988710a41e54c418f261e5c3eb8c3f92661a5261ec56b0b6e12a42c38b510d2530ee2f686e3187301bc27b4c378c36161261ac6dd0bce1efa619c7910b0930c608e8119159930162548c04985f18f42d84c2d8fae30ae5d1858498530a2c3534c278fa62c443b24c2585422c6a611c1210f6a0f6a206c1970819308625f86a6983f0e9c1cb80a2871f0e3c44dc89b01313076499869296bf08343304b4d8fa224ce5af893290b32d3442c485b8e1e1f4a42bc96710ad209e413885a907320e404c4c1b897e306634086a2911307d40d2481f903e222260bc09911da25a441b4c15919211f2609c2a907cd221e4b3888697e303a45f84c11822a10e41f44c0f962e1982606c5490cc1302e14384bd0d69302609d83ea91cb239427f4af3841611ea47dcaf311f5301e4978884980b1a043494c03826a16b2600c4a90d921a6a5ffc5c3043205925fec61d17ed2fee34b87950b0d2fde2e08bf697f312a459e4bf78952162a5fac13507d12fc61068bf097e717145f8c05502d52fbe11981d097db02440e8417382e60bc25f5c6e10f09239e15083e6902713fc40988e697d30a1c3534be781220d225f2c28d08960f625f1c92910b111de0b2847715a32b4442b4aed845a2bb25f0c13507d52f7e3d9829107b12f763e3844f0f5e2f6e5be87d297b302741d3846d09252f5e56d847897ab1eb43e086430c362f4e3f38bd196f61f525e7c6c105220b725e6c2910d8e0b82482c97d12092f2e22d84109793181c0d14bc7847a0eb424948bb907a252445d4bc5826616aa5e1c64f0b4d2f0609880a2977f111423c4af195e222ca5dec8a112d92eee1ce80a291c30ecc1cf80a29013202447084fe977304d45b142978e72190c3f4429587b60f640918297052a2b325dbc4cd0db613225dac7c10fa52ece37d874d06da0d9c2074ab38f5e111439c86c515652ec637786f50d252ebe0fa86090ca52eb62b585968fd70a1c1548aa70d021eac35247e98fd61e1c3f44bab8f9a10025d4c78d0f261f9a5d3c08b173d2e961b5836105ed2e8e4b988fd92ce23f2123c1eb048d2e863d7844f07b52e7e5c680a3173b065c2338410971b0c345c64b9b86d20bda5ccc56d0c2a16225cbc7390eb92e5626385b09727066406f4b9191c613fa5c7c41f08212e36232840e971709cc1784829905222cc2014b89861e10525a9c45d16a52e1e32187e6970b0e540514b838f4a2aba5c0c46501452dfe152846507c92dbe3718b6e96fb1f9c5bdc97b12d92de617b825905f12dde30d866096eb116c1f44b73854a028a5b8c30f06812dbe2f687be96db1ce4352486792e2219a5b5c7030efd2da613c8b67874a0be25b2c2a905e923464a488d096c7131c2d64b618f821c6c3e946738f7e1e7440342478ce6091a44bc32b112e1f4a5afc95712e92d761d0827905f12d6e15083ea96b300545abc49f094213da5aac33f068214ac0494b5388be028a5a8c93312ae23fa5a3c2a5168d2d3e15083e4969b24a44bb4b4b86be2d260f680a2968f11841f24b4587360a9417b4b438a6e14e427c4869904e21a244bc97512ae225a5a0c39b014524be4b8892e967f0be417b82590509146e27c84f70a3612ea40ec81d12492cf62b585869677131c35a4b39909621764b5885c96272c4c47d4b37874209e4178488f92d6223a52cca5900292cd62ae84f8966717b42f48aa2966317b42f18a92957729544cc8aba9263259c4984b2f9416288c596c7f114412cae2f685d715392ca61d7878290fb252443e4b278fc62c964bd8920964707d40d14b21889e1f9a58fc09909fe20e458ec96b11c52c6e1f383eb03ee050258ccadb09012c5e46389279252249a58ac65f12df25bc589c97112452c4656c8950961f25ec4a7493d92ce24f2455c82711552c3630e82130cbd25ee4be897a96170fdc23f4b09927a259c4c04b0783e2037409f4b058e721d7a581c6430cbd2c06105848095ff18f43f14afd930222964b388a495f70aa435a4af98b2e2bde4c08af592ce2422579c97110a9256e3cd87d512b62bc64be896c95df18943ea4aed847e028a415c95b0f35016e04c805b106e25a44154aeb8c1a1f42574c08b069121064698819813220644204ae78c42197a572c08b018d2b8e12e82b895c308bc12180a29203176453748239046240218dc349068a096c18d4add84322b7256fcadb08f52b7623d87d515b7230456cc97112dd2b5e3d9868104d60a4434a86a515ab24b449cc97d127122864be88a095a70014007828095a3259c4614acf836606bc03e8189030e2b360008099101625ac41c4833836606bc04281891066203e000880d901e2032565c9571265232641388c8959325c447d4ac7800213fc406896511c92b16286863895871f1c3e94ac18ac60ec43c1489b906e25a444d4abf8846102c1a24abd847208a40514abb84ea09f400a4ab98daa0aa417b4ab78f42287a55ac4a90b05142e285801495670a441f886a50f2e0f6239dc2970e761a92558c3f31369) (ReplayFast.packedGroup 6 0x1e743d08a2294ab22a446e859894830dfc3b24a2b8512098c1704a0f8a62210426249eb8f3a29da4d7c2ff175526a613582e4934b1ebc1ec49a38c42084c0d749a183e203740a2499d8846022c19f499b87460e54667499988b6106c2458c1f02620fa24cbc06b0ac2031a4c5c19708ce104a4bec41b072e0e9c20649718d0a20aa4b5c70f13e910365a9840d014525a6407871911c9259e1a2833f0e42004c004828292cb108c65c496388462e7a4b0c7b5195d00564d480149293268c4a44945935e251249fc9ad127d24a64c98928923b265c48e495f931e24524aec99d14b1244e4d0891292232694488490d9316243247bc99911ed255e29c8bb689430124250495586da326a45ec04715c5133629c84cc899314e426444cb8a72132a287c99b1179131629884c4898714c426144c18a621302262c4990989130e24c84c28983126426040138026143a004c0090a1d0046008850e802b298c00a494994ba00524a2ca6b002924fe5338014925328ac00a491d9482005248aca0f0029244e52d80149223297c00a490d93d6005247bca55002922f652b80148a13142400a44a189420052281c5030029127e24f8014902f22f440b4895917a2252440c8bd1101218e45e886290a322f44284835917a20d227fc91d09fd026648e80988003247400048f3923a23ca408c949102115ce4b2857291d3259448848ad92ca22b243dc96510f521364b2884c919f259446748cb92d62e42405c96b1015211e4b58846906325ac418482592d220920f4c8cb03d1008e4658022911b232c446489991962262435c96710d5206e4b3881a91b3259c46c484592e22112421c971108520ee4b8883a906f25c441b48b592e222d240ac92910292376494890c91b724a446e483f92ae20fa44fc95712a921d64ab893e90e7255c46d46f992fa1be2301c97d0c05095e4be825681af25f406b479b92c21e6a438c9630f3521ae4af879a908b25743cd46f9928a1be2301c9130c05210e48a86028ae723dc2b944ff91d213fa1e1c89f0785095e4388256907f21d412b483b90e6095a0f4c86b03d1035e42180d6906f211406b4099907e0262412c8370131208641d809880472094011481b9036008a40ac8210045000640a8000902320440004817902e000264dc6fb0ed21d3214ac7b1052913462dd84d09917320c6454c31807a30c25ecc09b17b12fc61d38c9a91c714d44714bb38b822fc25d3c423174d2d5e29e8bb28a372d5c28d4ad78d822b5a02dc03b00b532be2dc8cec8e771ecc39d4225844a32ba63fc45b18fd31a63708c68976f12845db42478186091a5d0c3b917410a7601f829c853300fc14c429b807e0a6a2b9c49b0ae5154e29785528e8b14d43a2464d8a66193202cc03b00b1015e01d8056898b010426244c38082130a260c041098115462978550825300f40944127807a049a635c6d518d533de3fc8c3480eb010c03a4071808601c2039c04300e5159e29b85668ad314dc2b445658a6e15920a0c045028105160228144827f011409f4143808a050a571c36315c50ade02382b6856b011c15a42b3808e0aca15cc0470571194e29d86528973127c25c474b8a7a1d2a3a6c53d0e991d3e29e874e8cab14ec32a44cd89421332264c4a109911d4629e8750899712842654c7586ce31d20bcc04302f12ebe29d8bae960f01145834cf58e7233ce34086a499e330cc3ea4cef898e1aba676c56b0242165a61cc4c7187120f641e8098917700b406344599176116258ec64d09fe2c7448b4a3d824228f2405c80b000133ae02f82f099d312a426f4ce785220b8245cc8cb117122ce4be88b2969703045a54ce582760fa2415c97d10550e661d583990145338e187840e90bf0c4412f480d83220004406885e91c713fc3a288e312d6251a670c5e90aba19da66fc40b067d33760348c85030614a4016809699b718f42d34cd9827a0fa266bc3e7054a2b8266ac5270a520d12669cc2b0fa9334609a85a8999f028c666c045008e0f92665c06f030533262118cc78626103a662c1a30821330e3258647163d3306655858290db21b404c44d18cba13442ca4cbf8e661ae210ec099043a21b641b896910d932f604e809b08d932ee3e087d48b5f131c2d748bb9176026241ec94910792b961d4823715c932e6303841095cb15845724cb78116071a64dc09b04862f6420d84949917322c64d44bb893e12ea65acc8b097613ea659c439092118e60d386389963131c2d34caf81e204ac0be4cad8872103a655c7950af61a5a654c12f0b55329e2b58584994b15ac6164ca38a7a14e435b4b7387d20f9c0988b72991b12f46464ca1825a05ea64fcc8f07cd327615283e699371e0c3c285270df6143a64cc0330221325e0fb80a2992b18142d34c938a4214742784c918e662bfa647c46308c2028a646c4a309e1322e24f84a109e132261d68b40990f04d40c04c8580d2031a562c5071589320e29e85370f0532063c4869498ff10742084c7d8faa31ee3c885828c7715ac2cc46378c76141431b4c79822a31de31e85aa98eb1bfc18c4c7384e60c3c19f4c7184e60a8c637c30f04bd31b60cc81ca98d70a9c3a486b098d30ec4633c06d05ed18fe2b8863f0b2931964b987d098c71f043f34c61811608c40e84c5f94a231763d08a0a98b704840b34c59822a166262bc11902cd)) (q (ReplayFast.packedGroup 6 0x1042700cc231c02258266bc25d06312eee1d88bba96db335c249483192722db20efc1af0366077c0428831107138de31e867c9083130446788e4851f1a94351828f1082130271ac1eb027d38ce2ae84fa9c6321d44534e2f8f261f925e0cc8f07ce0fa41588bc09bab1c2c6ea4317862e097a08fc11f02362b32716c3bb077a202a715c7b30d8e38ac3cb879517be38042ca4e2b8f660a441f886a71286250445588dd17be1e642ca4e298b8624244b04b1996321f62713cbb516221d7a712c7a11411388e70c871b1c432b2c4ba87d29c3f1eb432187e29c3b1f4c588875c9a871eb4482897b0b2a350c3f14deb87ea37aa6acc5c10b1635642528b1e9ad7170430d87d512e624c447e896d09521b345fb8e111c0e160c38c87090f321e2c2b78cab11d635ac13688169bb303a43128dd91b91386e1d484270929386638d8d3a9bdb170c6f64e178d6a1abc70ac36b0565384e2c388fb91f6059a708c4a90d9a383e34987950b0538363fc855d0bce19fa705c40301a21bce20084030de6064443188ea9c130fdc074820b17e5381e2b686151c0b375c3ea4e038e2e0dfc6134e0191ba22a2593cb270cb937fe2dc861b0fa225b44b98977120a23f44938dec9bfb274421689fa9bf704ec5b14b3d8b722cf26fcc5c30c3637de6ec87d09beb21cc47f4b0187122c026f7cdc912de37ba653c5b9194d37ce2e1854f042e2dda6f8c18703fe06ba6f7c5c50a9208345bb4d33898e1abc35a8d3306d614343a64ded8c3615ac3d68643186e165c0a4865e9bd7113c1dc8d2d15fa308a6f4c61b0a921f442718de791b225ca6f2cc8f091d378e50886d71439378647e89310d361a4c1308795079603842c34ddf8b8630da56ec61b15b937761dc844f17be2bf46944ddb95b21f526ecc97311fa162a6ebc97311fa160a574c3a715d137563418d3a9ba7022c0e84dd183ba06426e3c1d703ca197a21ec43d1b8e11ea447c88f128f251c3a24dcf877e1a144224dcd878215bc4224dcb86b20d4416e4dc98f8e2bba6e3c1d5080537160eb81669b870d444714dc18d061a4a5f2c3b917c911361dc811d089936fe4728685101d36f61bb844708f136ee44788389b730abc3584da39b46122a5fdc92f159212c41368bfa9b6f113c3f24db5889e10221c9c89d072536ce42e819094c315b42c149a7934e298458f4db1870e08542404205840a04740b44daf8e6e1f926d6c48b19b2307a4e7c429084e273a6d5c1dd08051c5631187150fa136a61c580b10ec9369e29785330cb9369624d84970b05361e3428d868e6b1cd43514da395d2323a6b0c4951ac2123a131c26305120b7252cc3d914b20f6a6d0c04f04da0b926cfc51711d5367637b83049b37014414e82e2889b11341ed4d9981ca161a60bcc170aa1365e3af87330e01365631e87e69b27086423d4d9186fa0b926c7c051041205aa193c083064d36361b884909b1704541f44d8988ae115441c4d8784ca1a521f7c43907dd361610886609b07084c23d4d8185ba0064171460f8c1e197a6bfc52f0a6a1d8a6bec5130a22162a4b8c8eb102e0efc4b845178b0a145c2c34d7b8936125c2c34d79840610f423d4d578f9a35c46ab81649aef080c0f281649aeb15b42fc85849ae715b430786410c05355e3e681e51aad35c60ec81db0fcd088643682209adf14d429987e29adb1f343228d569ad709943428cab105535a63e684510e7a1f926b3c1b30b1601dc25180389acb09fc1e5487d8f9a1ebc21d83b908f622fc45088b312f62e841ec8bab0806358c3f387e5023204741ac824f0bfe064414d887d10c1358e21f8d289ac3118c4704d5f88721f926aec87b0539356e39c87ab0fc535662b6860f0b091c1639b87050ebd355e22987e69aab1eb454e4d53813e026c1db4d51961e1d7a6a7c36d0e99353621f8a6695e710fc5794d4b892a123c2318c1e9a93168c1f54d47887234a26a2c03d0076059a699cd330b59350e25e87330d5d34fe2238449104120262a9880911d92ece074861d1a7e2eca6a0c92f11ad34fe42a8ac917ed34f63e6843f170d33f650a8cfc9a7709ac34a4d3987ce0fac0fb80d9028129ae1fb8389043229ac23f4d37959234c269ac90510a534ce09e86530b4d34c62e180e90c3a1612697c369056934b63e68b869a57003c003810a9a531f3468d4a6b918e249c46188d910ae0fdc5354d278d5e1ad41b5874c9a4b1ccc3d687e49a471f8c57b85949a4312a434b4d1f8c1e18644754b05925e25445824d1d8a9615046834b878f5a2e1a68dc7ab0e721f9268cc821119e130a68bc7b305221b046884d1591b2254a689c2911a231a043534d0f8e661ac2686c8d91301342e36b86b094bb002452e4d09813220f44498861060a06442044d078c82191458f4d0580a2085c0b546cf80aa1b3c1724d0387ea05ac0b280511861095e17f868704ad035e2b7811901ad34061be807b065533fe2b7858499fb004c008800912bd33ee26386d70d5d33e63d7828d0e7a0f64676cafd0fc933a65578cb98f4a2882657c10701ee24fa64dc71318012ede37b809912961d125cfc545163d2e463668ce895c70004449830494d708642e180550d9e15245f984e30b021982533c37b08f1298e4bd87e494bf113c3d783b907ea2e841ec8a59851a296252ec013002224fa52dc2fd159929661448c3094af) (ReplayFast.packedGroup 6 0x2a342de8a8a952f170c2dc8a96929326fc4e185b513812476371804701423ca42d987bf0f3a1e8428080a3054e282c76787fb0a7226fc4e289cb1386271c3d787c10e1e186c32c87d08a731e8479385c3143514de76787fb0ad102862d98067008e1b8c150879f01420a9405185018a0214dc29c802b09e102863cf8f2d014224744dd81370b8616e41f48a4b149207ec62840a1814216cc7678c8f19b20fa409b89130b6a2522796c0a1148e25746478f2b826e0fa2794c5b3136e289c7678a330b861e7c5174f239e463c9a558cab1140d3c9e3cf87a1142d3c8e1b88f1b0dc60bcc17c8f230b723c963d089b49e47019c02387a11432285455889b5140e170c15082a512be028c09d8a1b0ca2311a379c6f317693c863718f1f80de0be278ec49b092e162278dc6e31e3301b417c4f0d973e1d6437c4b9784320fdc78641f183e2050232cc975113e25b44bd86bd0e722e5c32c87e29e2f0abc1f54f1580ea0602788c17d004e06026fcc6bd0ccb1f043d58739176a389c4b6847114c500ae01584ba8a7b131c5b18cef0b4e1ad469380450a7a0dac32886650a0e028c27c84f100c212ea651c55f09f532663128ca685070014007828289d71b641548ca30f3e1e8457d86b107d60f9c024836d03ee028c6f784eb025a04d403484c905ee17b45a58c99030537be17980bd05e913ae36c82a90f422bec1f386b106da328c02483eb03ee028c27587bf0f3e1e746f78e2508b637e41d18c7105e60bdc014806d094204ec2644df9886e3c443a687f918d237e44e84f138f822b726fcca1b13f6285c4da8a1114461c6c25480e90f8237e2788c50d0dfe105406e81a289d701241f585a309d62c6c17a82f7000a003c1d182849bdf0ff415483e70db21ac41b68ca315f601241f581f701461e843cf8e9108de1ff43fd848705ee01b44e88a1b142e2cbc4da8a111bde287a787c621162913ae27584c89bcb1f043d6870f0d92354439b873d0fa63a3c4b685430a9a25ec66187e69a4712fc3d685bb0c8637943c787951a451ade36d84c70d6d3c3602a85c702d536563c88d950c153c2e1b2836904bd3c2606d860a986730cc3e84f078b0e3c163ca86928c27184c320865e9e070a1c1784dbf8d0636fa780c3ad0736323c05183ed82620fb261fcc3f16c13ac630b8eb09dff04c40c04efd830607ac0bf4efb86a20d3c3524ef1846e3bc277cc74719dd3bde1d782f29deb1d1c3584a3f9c4a28fa779c3a517cd3bc611380a29ddf072c0e3852901293bb65ef82910f2e1a92775c53f0f053ba656c8ac90b061e443eb4ee783fa05aa772cb7b0fc93b8e1b882f69dc322f419f4edf8f861c343e94edd8432120276dc1fd09253b662558df89daf1af46a04ed5805201ca769c7fd04761252768c09d00e53b3e3fe87be959b0a341448acc827f07e409f4ea192623a82718c7b3024216fc25f8ecf0b321e643ca83dd1c621a9a767c7b3121e242c455887507ba1e5c3534ecd99b6318a765c2191d93170c30d865e9d8f1e642cc4b258fce2c9432f4ec58e1209945634ec38fca2bf41ef4ec18f66048425f863a9aa335443f24ebf81ca03ac4054ebd8c2a2c7a68ac7650887345427142e1888611041fa88ab111a0b84171826d04ca0e1c61888391d7738b41ee4d419a361ce46a844dd8d26350426e4eb98fb21e5460e4eb78dbe1fec3df4eb595b23ace3878bb49d631f143ea4eaf83f616aa756c43903fa122a755c38704361202745c7391d15207640e865c9d5321d447f4e879d0e1a9a738c237044e323c7384ea78db22bea752c9311d3d3a8e07081829d4325cc3ec4e9f92e62ed274ec44708922c7a383c7070f861f4a74dc73d0e6e2c7a622c56b0c36311274cc7c1162b2c543ea4e9788f62b440b44e95804e00cc17a4e93805600dc17a4ae7841a2b9a748c36d08d137d63848bb49bd337d427141598e1e12a43648df902b237a2585cb0b12453a3e38786c9184d3a363878549180a2ddc49389349d17346c744cb090d513a1e6278bb49d0b249c26885829d071f444b7865c903b20742ca4c198d7a1eac39c8c1899eb1af467a4c1b8f5a1ce460d4e818c1a1f5273fc621197539f65da844515bd39ee39c8e269cf3391c2cd4e778d02388a73ac97f1ce72b645da4e71983e1232737c5ad0b4e07e406c813e9cdb148425d4e6b8eb22e7c3e487e49caf22a445288dd1302395a57cc3e707d610e408a8af90fd120be26685d50995020e412882f010539a62d186b496272c4c2c14e638f92398a733c56b0b291a8e26e86a31ccb24e446a4e638f962c7a730c7cb0fc52e7e2a78b9e9cbf04842de8c230f32165a72ec7950d31396e49c86a29cb31e143bd83610ea1395e2cb8791170d395625e859a85831afc34082c09ca71c4c3af4b0b95921612439c21916150b06483890b125e21cc43a869709be0b043534de58d46250449e88dd13021654089c7911c3d0436086800502252d067288de5191e089c5a0848c9ca308dc1d684949c9f15ac2c285951c9b2b244834e4b8b121e5434b4e49841a0592715c4bf1c55391e46e89408d9f0fdc1c486ce9c8b105c207841d0345390e43589729c8308c40884c1592f207f460a4e3f83fa060a615c0e90c4a30ac6e44e3d87061c5c23e8adb0fa538ee3c5856b0ade1a9c40588cd098115562aa852c99af0d8c66b4e398332))) (q (q (ReplayFast.packedGroup 6 0x328c79287a10dc61efc2d98f578baa053a7aacbcb03e303740f8414f94ae28643d6814f142d3d1e7a38a9515223d3e29c8a8e9e8f3b3c5568a9f02822aa2767c657189e287a741caad153e3a0c5544c7f9bfe31fa651cf470f3e1e843718f4f143633dc2f38ecf0f7e285450e853d05523a9c7a986b107ce0fac02484650e9a07dc58d85070146001425d806d19453d4e1548f518d620f9c1f581f71d213d1e3d086e314363d1c7954f4f8f42028450d8cf714ae3d3650f85398f561ce438786bd1dae1d7c21c894f07ce24e4143853896231c3c30d875f16221f42648c4c719de32442d346f98d021eac49c87c1163e2084384873f0df221ec355824f05313d2e3d584470e861f92585c2130c3a2c2a76bc7c10e1e3b5a7a4c7ad029d3d1e2f38ece9e8b113c6964f3d8e1e389a57cc0e90c4a3cf2468c0e90c4a334a0a7c6430ad62be40aa814f11a230da79fc47316292be62de861b15f102863d080a095f3197c4908923120a2b245d6814b194d148e29184ba95631ccc3594475952a1fbc54841418ad61ec43218e830e720a1c57c40a195620504792847501413cd63878ea51e753cc63128500993f1074778848a94f31e7c3718dff14f2327c5474e838e721eb429c8113127a04544c083e908720a5a64fc2a918ff0bdc0368c9e940b1ce43d5826107ce0fa4143825918fe251413d8a050a721c4c49d892f1e6d31fe08a85c30276037454f86430ad62eb44838af5159226046988e1f13c21f3463f8e249a4b34943fd87f11559349652787ef14a52f563fc87fd149d23467268bac8eab29243fd8a9a88eb1e7c13083710dc628344c68a13142e1d5450f8cf70fde1fec50d8a231416170c30d87c108e211d479887d5162a28644b6897312ee18f432086450baa25ec49889270cc2169c29f80b3098e3cd450e475594ae1e7c3e787530dc61f043aa846f08e2201c2f3870f176a25b44bd8d1b143a0aa429e86b11a4a28623aac7c10f3e285c3a983cd0dc6133c15d8a0b07f21ff44578a1b11a2170c30d8755143213042ea870f1a661f4450e896d12723062558c1411e4a02841b886e30f422ac479587fb0ffa287c5ea803700ce0bdc1438b2f1d0628642ea891d098e13da741c7c10b1e1e7c6274bd58f42050479587fb143e1ff450d8ab1165e2f542d985e10baa285c7418a1897ab3c943d081411e561fec50f87fd1436028413086e30f3e285c2e1861b0f821d5450c870f0fa225cc4988f3b143a131c35a82e90a3529fe245836f1de114de37184f709e201b429b41418dc60dc46ff8f250f7e16cc2f085e70baa295c79f814114fe38943d08a191436285c503844f17a929fe7a1841d14fe39442468a7916a53d0e3d08f2a94ff1074728848d08722d4c53e8f3114fd37fe021804705ed050652b86e30f7e17542f385e10b663c9405083710f4237fc71281411432317c2388f429bff1b8c3df85e10f42295c2ea85e70b663c946ff847114323d0e50b8f3114353d06154882e9bff295c37187bf0f423cfc2ea85e71e4a3c9c3e381a7131e286450a8a1b14162d046fe871b1bfd3cfe52b86e30f7e179c79287a114361e843df85d51e7e3c9c2b58a189e7f3cfc79341418f42116c1f383e90926123412c81eb0282106c00282849e7f1e844e8861b1a6223f44b98cba9e7b1f046164f3b8e1e3cda79cc7af1b1220e432287e69e6f1a0435e86949e6b1eac34087e50e660d4439f877f163e1c0c288869896172c2c32f43d18f5a190c482897b175a0f445c34f2f8e061e12741c61b0eab1f043218f2f1c3e1d643aa8e829e5f25fc4c28ad9124e1f443ad865c8f73186c280c70f0f823cba277c7ab19e902860508f248273350c4b640a181421b8c1b882f905e63c6c09c879d0f4214043df85e70baa13bc5118a1f1e4e286450d87850e061f046ff45018f421e7c03380470dc61ee4799850114ae3cac15082a512be028c09b83e903f607cc2338c4701be389450c80e10f8e1e8455b8f2719ee311450d4f338ff6287a550ca4b0ff62a82798c7ad0f82190c30d8b87164a25fc0aa8ac9194d37e652387fb152104e6371837105e604e452b87a11e560aa45058a1d14671c3c6fc41398142295c3d0879f0dc61f0409c87bf0bce175462741398ffa1b8c1b882f905e63c6c5198138989f285c50d8a190e1e37fa519c28705420a8c48ec7c10f3e28cc3d78a171436287430d891c94671f045178a33146a186c3d5891d8e721c3c29c8c4f0fa104e6033895f0f821ff43cf853b142a285c50d8a070c361ebc09c8a190c8637fc3aa875b164d04e650387af0f820a1c2ea8139054e1c3c50e891d0fa13cbe3e88a818f56247209cc0470572028c09c8b628a771ff43cf8047050e0a941548f290a7629fc5408a791e5e0fa4623843917aa29f2797c7ab022a04ec0898a7c9e53323c7944f2d88660f2a795cab114153ca679580a29e4721640b14c518f0a1e0c1b58a978df61d42546c621041a2c524a4cad916c1247639c896d127214e2089c6430e7214e44a0893d11ba2604089859681430dc437182f305f23c6c791879f014119661dc844f07c114e634086bd0d49028637180a11e5216cc3df8949123a1e743d08a0b1d9e1fec29c89bf1396270c4e387af0f82186c38787d10cb227142638b6303f2169a4a4c5b312923b3c52389bb0b7229224a4c949152e) (ReplayFast.packedGroup 6 0x1dc439986a30a6a3c943e0879f09ba02844de87ab0e861cfc3f385c50ff21fbc3d08a0d131a34740ad47719e4a1f0426e86df0fca1eac3b886a3137926ee09d85b08ee31eac3b889bb137b1e8450e49bb8f161b7c1548ab905e600a43d08c090b8a257c13989fb0952375c5b049b38d7e1a0469046a385521ac22a5c54b043619822eec6bf0d02308226ec33b09ba3d0a0a5c4bf09521afc340814a89bb13741d286df0f7e16cc05087a10f3e1e742ad8a1500062eec2ee860b050e1a8c4de89c1138a272c4d986bf0d021eb425f871b1d0d1a8e50e8a191422285c25486bf0d021eac25f814b82961a9a305c3eb03ee0f9a0a5c93b12822b2446e8b3d029618ea2eec4cb177604f466c85a183f616c22adcea7055201242ad44dd8dbe1efc19d80a11bfe13743d08f2b1d4e0aa42adcd490991137636f80a10ab614fc26e455b8f0a156c3c144dd8dbe1efc2d085d10bba16cc05087a10c161ccc3be87031432284450e8a17095212fc35f868109b9182e50c8a11143a285c25487ad097e1afc34086a28b431b7c3df85b3067602843d0879f0f3a16843be87850e6614fc305815b9446284450d8a1d142e12a430d86bf12de235c49184e302b61982305c9bd137e272c4e189c513761f04254861b0f5625bc491897f0cc211cc3f245a181421b7c3df879f0f3a1e842d987030b3f288c5088a1b143a285c3e084a90c361afc53c455b8df61dac3a88c51013a2e9476a82f286771b7c3fd87bf0b660ebc6ff80a10f3e1e8419d855b0ba23c9450b8a5714361f0430d8a11140e12a43d7859f0faa25bc4b9892312fe23f45fb815501d219844e8853f083a1e0c71287331b6d167e5088c83092a123428f843906da1ccc77887e513a225fc074856795922ff228fc77d0f06147c06185668ab7028419d87a10f3a1e7c36f83af1bfe1fec64187bf0be213242ad86af18d61d1c57084930b3e028c5a981fb03e638942d085570cd6182c67e45a18ff612543d0879d0f7e16cc3c2867b0e061834293872f063a26d43d0879f142e28643e6856b14ae30b40748dfc8b3f026c5f885630f0a1cbc28285270caa19ea2adc3af0ab60bcc17b802900e6027456085630ea21bec3c2455b875e3144338856309260da415c800700e62de219dc6df075e37fc3fd8c830f7e0cec2e88b6d0992323c753859f0ac631441f5433b8f3e1b7c1d78dff0ff6320c3df85f10676156c2d1859f027a3a9c24983e718a20a9406180a28b3f0ebc6ff8c8308c2323c1f182f70d6a02fc3c28a970f05156e1f58f410b610cee3ce86df075e37fc3fd8c830f7e16842cf8b4707d20fac7538463191e314432980bf0ab6030c28682f9092a1d443be833b0e5d2a362b5862501d230b2544c8dd126929f62e38549123929e63eb897311fa24c47074a058c363a8460248ad8c42084c456496f95922b6463e40038016000c006895e808f011402383ea923b083431088ad8cc225bc3ec45698e1e388479d453b85e600a417b45378746017c13d82f887f32ef43e840a181421f0452b414f8d7a1ce479e40a19e4a1e8465180a1029e28621e7c79f142d04362de8f48814304343d08a070f5e3cac651865701421b8c2ea879f0f7e285c52b87fb0c36287c38787d112da25ec6488a1d123a0f3c76b410d9946195c79287a101421b8c3cf8f59021a285450b83f9131e14dc50c85d50ce62eec66c813d1d5d14de7928ca30f42053e3cf8a170b86163c0a7450f85520faa1fcc6e31bfe28543cf86570b860fe47128a570f9e3d244038a190baa143c03382f905ee00dc15284fb0ac2028c2338cd88a1f37fc50a850f027604f44af8b79054201b45c083e68a1f2dfc2d583e908ce028c329806d0ac2141465a43f994ae186c3ea89791192282c21f821908f904367ac8ca31e4a1e8405086e30f3a1fec5028a790b860fe46ff85691eb63d24456853704e6143c152810c8a1f31fc1f58a7d0276143a086c2730ff61e7c32b86e305d23b3c2ea8b4316b204ec79483e90b56026c2448485175e194c06f8605021a022c0e645379eb61b8c6ff82f31e360be41508f330a76244c2508503093e14da456cf5b0f3a1fec2b485c3115914de2ea8536915b1fec3718a15143e31fc1508285167e257c78d853a8ad31b8c03382f905ee09841548a230c361f544b98931143e3cec50e43f98ff61e7423783ad0736121c1fc839b075a170c371879d0cae288c7a483e707d2011c15082ed0ad204ec53e8f288ad31284281849f0ad213d21fcc5c30f3e000c1fc8a89014633641f382a91e8d0fe63718a1f0b86186c3ea8977124e369c4b6897b1e920f3415d8df3151a1eac6b68d69131a0fe44568820951b287450c82a9167529e63ce879f08de37e454a8a8d090e14e453c4e838e2e2ed2546c79d0f3e2a541f382a91e9d28163ce846f1eb21e7c6518f250142389422d83e7055228142e18a951e9e37e2502ce2508b60f9c7ac87fb0dc61e74237879f19463c943d080a1151a175466c8e83140a2a5453c85391bf13a0e15283ad05da2d0c6674a05940a3d3422d83e705522872502c45b07ce0a9415480470f3a2a245568aa9014628141d68f1a951b116c1f382a9050e3d643fd879d0f3e328c79287a11eaa10745468e831e9228627aec53f009613d2546ca951516275c3218a8c9eab116c7aa83e89eb71e745114f598f3e)) (q (ReplayFast.packedGroup 6 0x3e6460080131262254c6cb4c818d961c3c663870108721ccc3af87c112a235444978c809f2b0c3c7b58423068a00347ca4f99942e1c3c25c8a110a5a30043068b4c9f2f0c3c0068f6b08460d144be82731f1a354c7cacf5f19c53e4e50583f1140d3e3613b8a4a9f0716e47c6472397123e0c3918f9194ae2aba7c7c52703993e362b581210b313e2e3cb878907b13e2621c8ce2983324e44bd8c191ab612f466d4f87817a03141878423081e3dec0068007001e3d7c7c28507097613ec2f68b1a9f073e0c2118f6b061e0d1c13b8a229f0b0d843a64f8388460c3c7b5834704ee3e063ce8a209abb357469f4f7f824219327bec7a714413dae2118f6b19c52e160068c7307462e127bdc7a71ef31e7c5104f7795561c3c5574b418f82346c5a0897e93e727d476b89f29eeb13ec27986d709993dce3e08d1a9ee3287c1c489e294970c3c211840f082a07cc7b5800d17120e645258966955b2ab47b7c7c1170d3db626486b89ed70c3c0068b8908460244045801316a610540f9896308d63c2c1b6833d0e01292e187800d084609cc4ce84151e1607cc05147299496293c52189bf14991c8e39487230025259e1a2872712cd3da63878a9a9ecf287c68d8a1c9ecb27e44fa8f3513e53d7e1af8f5e9ec73d8c36086cb15493d8e4fa86bd13e53d861878423001a3c2c19f8f5f92fa11aa7acc6cb0d9a29ca7abc70f0d35103612c825d055a26742064f558bb217b426444e18f0e1f4a029c05309c1269622789a49713108c0ce8b8897f703ac5fd4cff81ca33fa7a7c45d08253d3630d858a9e931c6c13588969e8f3be45034f438f42281a7a0c7e706b61f8a799c21700a205a2414c18510513ca62688a309e3b1c6c78dc4a914f13c365648ad918653be63d08a3898a71c6c6294ef3833a104264bc043092a123c1af80bd192d3bb641e884f02513b5631082130c8616ec5924ecf8c4a15ac2db8cd290db182c1f3825f06ca11a210fc86d043d3b066038c009d5f1a043d782910d821a9c4a1893d11562604750cba917bd26a636689a885c30a443d9805505c23a82754c79f15293a8614887b300aa22ac4468bdf07be2f3417183bb04da0e1c1bb8c309a1f0a1c6874e9b86261c843a387009cd717ac5804e3b80d205ea715c52f1cd505062da81408937126c71d487d87e621f2420c3f11c55052e3d8814a8e63126442040d781ca035a268c61b0f821f544b6897b1c3e16d4482856b0f5a190c2ca897311fa160c4bb892709a22e1c1ad8bad03c614d401e865f0cba02c441088cf0986144441288ed0e72154a396c72d0a0e1cc24b8c49712e114f62e7853c866314bc1984d599e3a356271dc7951c7529661fa8a5882271ec40894e8d8d863a3265ac7b11969052e2df814a9b2b1e2c6ca43d18b6a0f42502c6bf140939c62168e709d0f14d474d4b9f8a5e2e7a566c03f1599397e3da8e5e9c931ecc776411f807a047a661c5331985341e2998d06908314cc4204c4580163ca2541c5b51889269e54189a6881b10742064b49808e2d226f9c3bf1be52ee62eb8bb882b700340ad4c1b8d7a306a718c5b71d81383e3938ef29c0f1f147034db187ee36c212bc3bf04ad035e1de80d68eb70fd43ad4baf87462eba602c6bf180919663d786589ae7051c7a14bd58f9635ca574c42d15d1283e0208a0e95432f545504dfd8da63be24e7c9cf1bf929765438a5c905f012441749578092255a266c0490999132e02484ca9be71f1c17f84089bd317a471947358ada15bc40b87349b47097415a473591a623ac260873490e3308c45588709a930c342074d338c0a195268ec0d903013446340856b097e16dc25486a719d73aa42c34cb58b6e12fc2b586810d7e12a434b892d126a241446d88230b32137c2c38115009603840bf4ca3911a0b72641c6df0f7d31fe1898414828707dc0a14c7d824216f47244b018dbe1fe43df475b85221b1c7184333942226fc50c43318eb63c32196c3f7160102260448005006e00a4198832d06661044063852d0372068a628c42d1b45313e1d68f18984b26b4036805f099626ec49f4c21821224fa5f8c45b07cd2ebe13d8cea97033acc55744e98b6213a42d54b6d8a760bcc139893e814302845104b3b85521b6c59d48418c8619044204b43927a26046944b41925e3cea58dc0471635132602484c88bc3323c66c80a282b30a9423283e6814302840ac8a56879f37a42c142c583e20fa2050ca11014216cc2f08f5681433c9c05083cf13c62d046f18a570a72186c1628500968315d41e780a11422278c32b87530f3a288c3e0861b189e34cc50e850115c30b1429c40a1828e028450844318fe210c45a04ac1875a270e02f82f8879f051c2e38a2101420f3c508415982b23c9a1e7c3cf0f3a056451149c1891a123c1cd8ef08b8f281c1fa89e282b3171c3e08158937f1b0c39c8d22929303a45fe47ef96f634a219dc2a30d61000e19d80031e8513764a4897e80073c9426e87f90fde028400187a1143628645118a110b8e3d241e7459f8d7e34420adc00f1849000e7938a570dbe1e7c79284dd0ff21fbc050815b0872239c3d08a1500060fa42cf813b12bd167e50d8a110b8e10e41f38cd905520a94051853713f61c6c2cf415b8142056c4dec7a114211dc631e8b2482b713743fc815b0d471e8450d415b8f82186c5e886df0c36) (ReplayFast.packedGroup 6 0x1c4c3658d3a967302e40e8412981a2064459c8128980f301c34b4d4f8b8a29d26a0c82711920fac1f38115087205a423f804b1dc5156e2ad87be954b2a9c36f8aa49903190c72b4c73894a160a600c87b1a7d21de2a78d8484e3205c4694001800221dc1384ba3897e16520e7c107011e073a5c4c5e900e9144e2898b1e970b1c5c3e94b57852233d25a0c23309152c1675a88c0950f1c3c4184a7f89521c3c531c583149f2e8c3e84a4b81fa310a51bc25d056528d614883b6944f09ec0168348942b09e41e549a5877226924f9c643170e3ab432f45f98bf22a1a4f3c115076d270630d8b4d1809262e1c3847c90632efc56d8bb48e9f22d445145f98f422852273c3331435139620e8e5116a62702206c60b02b2028a1b0c6d90ce50cde23c8adb16c1043e0878c71066e0d841efc7a113c50d8619b810f07be1394393840d06c2287a206c7a1066f043c19b840d18e23dac18784230bf21d4c510827709ce0cfa2fcc423061e3dac1ef8a2104ee0d1c3938aaa821f108c006830f1ed60f7c087898b0e023e242fc474b83c60592391cb051e6d1c061cc8727068917e62118f6b061e043c4c58b850e463d8c2fc8277067e0d1c3d083710e062aac3e08d41154d17e62fc842304c2287c19f8371180117e65ab8a1e821f0f7c2838723084600341878f6b021e25f41a2833f0e061c9c13082770e9617e421c8701146a28da380ca1f143a1ce479b87b30f82298c49645f9861e108c7b5800d12fa0cfc12c8a7e821f0f7c3918423001a0c3c7b5810f0e0217e45a5874f04e62e141a381971f1d1d3e38084231ed60c3c39183df021e1d3c393834704ee278a3a7c4230bf20dc421c89f28bf30c3c63983450e4e17e2380c10f07be1c8c3e78423001a0c3c7b58413032e2e144f389e5088a1c041a2833f0e4e3202380c371073227ca087c4230e02043c67147018e020f7c211830f1ed60d1419f87271a9d043e38083df084600341878f6b1696043c3a783470a4e1c9c0e880fd143d1d3e38082771496287a087c00d16961c041ef8f7b0846001c1878f6b001e1d3c1a38277021e287c0e3819707311d3e15d87271aa63d7a380c2bb08460c3c7b5870104ee0cfc12f835d056d1c06391800d061e3dac3808ea5143a0e2450384451dad1c067c98423061e3dac3918701068a1c0c3a7838916811d3e15d87531ec629345138f370d020a443d9883112591c067c9872306e22d021efc423001a2e241878f6b0026338c20a819707be0d14380839906be293c3a74b41943a281c3878bce949f0f7c1878423082a065c19b8f9487bf3dac1878423001a2d0413b833f12fa0c3c5a0827704be108c6718f6b067e0dc420a819707be293c3918f61055e14e45264b419ed60c3c00683df16823a962118261067e25f45054b4187be282c52787030846338c21c8723081a3a9251acb4114693a967528f3714393a96496897b1ee62872527c3df001a2e24009872108463dac1878a4f12fa0cfc6a7c277143d0f7e5c480130e420f7c5558b8900261c841ef8ab6998f2adc55543df9712004c39084231ed60c3c20a8197170a338c39183df0bf20cdc4f182771ec117e63e785f9190309847b245f988720c3c19f837113e50f7e391842319c610e41c483df0bf21e84600ced714392d5e5a08a1c8bf30f7c2118f6b061e10540cb8b8519c61c8c5108389061e09dc12f8f0b056e14e455343df9712004c390836087af1b2c13684b11ead0ede1ef878d07ad0d862068c711ed60c3c21185f906c20cfc12f835d076d17e62118337081a027404d846b19c50d8613b83611441139e6a98f6119c513967b5830f08460d1c12c8cc686c309642fc4337881a31c4211800d061e262c1578b570732300419b89f71a161b5c1b086b5076e131c7c3433788460c3c4c5800d16ae0e64157825f066e331c55587231ef6108c0068b89061e3dac157825f16ae0cdc6638c0113160e641b882611902004c7c28db90d72139426384e70a5a18c45498a9d09a22a8a600cd4f08460c3c4c5800d16ae0e64157825f066e3dec1308c710e46331c4b58c009a9f0c3c157825f1ef609dc39187cf0f512d5e18782af04be09dc2118c711ef62e247b5834512ce3b4c6a786eb16ae36e2600c9ef13ea27b47528c009da7108c5c4830f055e097c13b8c711ed6259c1a287230f9e3dec7c687a89a9f0c3c2118345055e097c13b826118e2287c7b689e28bf310342fc4955855e0f9a206c30f1ed6108c006897d067e09dc510830f084600344be8ed31a9e003418784231ed625f419f827717121c8c3e78c7112ce0d1420684951002122c4aa87b70d61353e211800d1de2117467145f98846331c19b85f90dae1ac437d8ce3061e108c5c4827704e63dac4b38d4e8bf33dac7bd872304c209dc139842317120c3c663833712ce3db43818f930d9626345068a131416285c7b88a0714221f043d7844518023544496893712621cf439b897b119222344b98c6308fe0b943e8871503b617e40568b1e9edb1c0c2118bf11f1a1b2c5058a171ee228446008937126222344a986cf0ebe26d43998be11ed93e3636b8b570d61331e7bd8423001a2e241878f6b04ee09cc1308723068a0dc44be8f8d1f2e287c38786cb0f820f9c21c835f076e031466386d70d621ad439984c71aa2365e3d68a18998f285c38780071422)))) (q (q (q (ReplayFast.packedGroup 6 0x17b42ec85b31ffa1eec58988e71226005c537899f14f60aec0a383e716e60a1c0528537010e348c17c803906e22eec5bf84a3153634fc36185490e7220b43b180570885348e5008a6f04c21a0435f84a90d2e24c44b98b611f9d2dfe1b88bbb15361b0c2a487390ec6253c49c897b0d4a1e3c68d4b13808a0f8c17b8bbb2025002e2d085e50bda17645b285b3001629345248a43148e12fc68c890b10ea11d61f582870b3d002e2d08fe116ca11d450e800b13af17942f685d90b66242650c8a11142e274432189088a3f26fc548400b87d60a9400590090146139e0ca80de86670ccc50f44759fc22d6c5b2895f00c628747f0817b16fe16841f5804707d22d2c23a87bb05f111d62f285ed0bb216cc1758fd109ce190c0fe8b1314da2a444eb86bf1a463f2439984750a3d2c4e3ce8b129fa3176450c4b7f96ca28742d08fe116fe38945ad85e50bda17642d98fd100c6244c4ae88f7202f34f425f898511ba34627e8cfd102f540564df8014a027139c54d4b7fa0122dfc1f48467008e028a2d0c5a1154540465dd82f88b43294451085a1026a403e54e87a50f4e2abc806c4d11525402e13a827d12b9401613a827d122516865108fe116ca16845988feb96563a663d290048b43132c7f585b30b9a168454989df042618743d285b1155e18f474c45a181fa1682804c069046205ea617c791185d401e3f28f4b20031cfc68347dd8f1e1f7435245a1826a011c1f483eb1fa20da40bd80690b42028a7f0cfe10f4240027f0caa320023f84801c7a113ed3f8680087a11fc1242625f82130c3a242468c4fe1a0023f7c8018fe1200b13445574fe1a0062a1453289ab155e2cac3e08fe0a0071e94800ca1b16ca16cc5108a1d13c617642f685e51432284450b86430ad612fc2ca82c1942e12a41604d2f87d634bc1f44aa989a22aa27ffc9df0bca275a7feca9d0bca2a2a7fdc40f07ce368e1b18da2985f30bc3f3421d9e82197c32e8d71016208727fcc47908f60e1c10f4ff7807a01042cd4ff586c6103a7cfc0431f3d32de0058199196e028a7f9c36d12ad3fc63218f0f84263c3a775c73306e23baa7f7c0fb12bd2ce61f58fd1008e10340b88b389fdb36ec1824fe3870e34fa733c201041e208268cc6431ccd14c62988d189f8b12a44978ac919822fda7aac2070cbd2d967e28fe305523d541f58135025a05dc7058b650db63fae3d385ee9fd3197c490890512f62eb408a83e908723dbc5c14fe7813607b40bd802900e93f663d28fd9155d3f960798101127d3f8e7e287a115461e945578fe3165613445984fe39fbe1e9455787c1154627dc4d58a65150a3f866b58a749fbf1e9c5494b138c8615ac26889e114ee084c30e84a91626197a7eeca951dab1f0476a4fdb8c4a29fa7ecc7c11ad534b63218d2d15ee2eb27ebc9330d3527fe3218d3d12fe261456c88dd175a2a545b089fe9fa70aa436a86b49eab3d547534fc59f8a3f4c5104fd58f823b3a7e9cfd314351f8e7a088e30fc53f4e2f28a19142e134452b4e858ad625fc4c28ac911ba3a127e8c1751f85251607880fb12893f3e3ce8a9e9f9b03c407d89129f9703c407d895c9f931f047874fc78332071a7e2c5d914413f0e1188b489c1709d413e893e9b5736ac7054fc182762e4a7dfc2190f0e170c30d8add0fbf1f7c58a4fbd855209d44364fbb805200dc27a4b1b801e2c6a7dcc2a907c93c061548f009f6f0aa478082f69f6b148431a4025804a05ea7d9c23d0456028a7d8c13516e93ebe50187270e4229727d6c12f02fd3eae2ec87be9f5305f40c1813300d2028a220c44106f211e27d3c23102f63e9607d80f1127d2d463c587890d262d442c44b8b975e0e8c5c5893e9f470abc35a4c1d983a39c276bc5c11dad3e867d085b50b8229ba7d0ca8b0b7629b27cfc06b014533ee36c85d90f7e131c0378cfb0ede13e27cec78b095217042c14f9b80c63c440bf8b4b00660bc27ccc2a917c13e5e28384bb18a930762548c1c9f2b1b6437184ca9f1f0aa436c8ea70ce631ac02484c90c1631a405143ef88f20fbc16d4d218f123482558c4bd156134863668d208d5b2f843568c029f1b1fe436887be9f13375c65d4f878f561eb454c4f738f562712610cce5127d255e35c89570d6103e607c8c20825307740944f6d8a7e1e027b5c5530cb9004e0088013093d2c6e1578b1a9d5b186c7564f658996169a738c78710b5352e7388d4a83c7078c0b44f6184b20aca2fcc3831db904fe09f85a689cb17e4272440d8bf21032087c5f9021d1c062fc8700992f17e464b4c898bf232224b3c5f912cd3d7e2fc8f5e98a317e46284c9f8bf2327a780c5f91e0110c62fc8430988b17e462245e18bf21782738c5f91ce13bc62fc8ef09a9717e46a54bc18bf22f025ddc5f9177536b62fc8dac9ac317e46b040098bf20022008c5f90021307e2fc8c1e933717e44cd497d8bf225f2009c5f9002526662fc8998991f17e46474b4b8bf22d2a5b9c5f916e5333e2fc8cce873317e41cc4b498bf22d22470c5f911c12e9e2fc8ba695db17e457649638bf2258a5a9c5f916a5028e2fc80a2957b17e455e4ed78f161e1c30d8a7e9da707ec0fb85aa99ab024419f8cd50066074275acacb0d253ab65278dde9d4b02fc06282f69cd31b6436b89ec9caf1b743df4d859cd20faa69dc7891a75354e36586949a77) (ReplayFast.packedGroup 6 0x2c5478cb9152628e455789df0c3a11141098a4595be32ea521cc7b0fc9265601e803f076d16860058a38843b08743d385e51441087610e86a3154608762d085ed0bb2069c2d9800b028e2c345228995148e2924521856b0c862d9452987c10c363a1410e892315922ad25b2c79d0b412c362f685d90b662c343ce87a116c92d9e4648a6696cb286450b84451422267c5114b0d8bb228bc518879d09a228ea554c9f7151f2944537c3f1147116864fb8a2115263fac54989ab14ca2a142d04a4d825e2e4a138c271098528963e087151d0d28062548ac91f8a2fdc2c1826504da15bc424c811109203ba4ffc4ab1985277635a86af04b238524e0c0b1043d012649c88a1088a0a445ef807f146a39241dd83bd03ca1d0c093884b109e0124405499f8c86186c7428f6e921723fc3c78eb48ef31ccc14386b28b433f6453a43b189621a5a199c08f03a2071c01c86071f6901fe450897b1d41015e222843f1449012641e83871b01010e46b84de8017015c3d08a5100ae0124005807f008601a43d38333133e0aa45b9860b1fe6028a199c04900fe01a402b800b066603cc0968b0c8667002c024807f00de132c6018aa300de01a403180431f422a745538333127e0a84206407f80ae002c3d3807f0b422a8a03fc07f0016012402b817f008e1de426683b115462a744858aa692bb16d4549490b952624260a08aaa87631b841d8851b04fa0be23bcc1350b3e300c5ad890a8ce71afc53a407f9546002c02484cb1806011c02b807f153a2a9c3398a6d028229ca339c9bf155501fe0bf807f0b770ec470582f882ff03cc096817e87632eec1d8813116923bfa03fcaa70d762a743218a7500fe1de407080f31212045409885bb177619ca484c3eb16b60a1c688895c8ef33bf40bf8bbb022a04b42dd8673850e0bc41308cb5201501fe080827d1dfa05fc5dd811513ba0bc202bca0b00160124510807f00ae286a250c6df16cd01fe02384a11f1d015e5108049001628743cf8a1700fe012c031806900de132c5088c030b82015c484407f80922884023800b1382133403f8b6f0dc630ec339851b09f200dc3bc8f2080ff285c50c85b5143a284403f8909196a1b7c5268261026240424e0c135180606047ca84cb169216ac04d80c10186194c17c8c550a0a00dc25d4057801601245548a21008e015c08a812d0262028c0ac8e25087e270433986bb151e2a645458a6f153612a42a48d631a1a138a4e0c1591c4a10fc3e682a5189a1b7c1ce82f3138234b44ff827312b9270654c8a8b14de244c54f827313821c6c500405796b6015c586cb4902f9015e0788fcd00ae2442547c6431a7a34b44c28a8f11ba2c32589c6df16252c365d68b0c949b2934266817f16b603ec7e68911093e30ec02b44a1855204d46018c091f722d6c7cd84a096733f0c0c04aa98b3e03c45544b1397760bda586c59b097e29b2556c103127d2aa609a859f18062d6c53dc0fb0941293609680f102fd0cce53a8a93202e28fa03fc3331439012603f87a10092286a053c7c106f62d8438d8897066e25e4224844711921204053821e809301fc3d0804893bb0a1c2dd49db8b6a2c32024c07f0f3e01222ddc5dd0b7612fc73c49a793b627744df89d48093285c02489a7149901260058049134e04d460184c70b3e0fa42d584390c7a285c0708a111446186c6318bf710462612024c00b134e012450b8a4d944627ae2688a1893af0e2429c4049826a167c601804909962f841f485ab06d207ec7cf82b50146060400780071c81269e3ce807f954601fc528499f826a167c2d68f17128b03cc485c101094101fe03f800b154e28842d0c7a711ee2a743218a930b42277c109861d0b6a3fa247bc1350b3e3c5c7f245a181fa3a642d0407f80fe2a8a40ecdbd1cce11ec7f1848080ff01fc528479b825a24fa03fcf7d00fd08c634086c11c3101fe005807f19722a4c51f8aaf087e186c2688cbb153a25b409a897b18ee318a03fc79b01c2002c65c8a93155e1d8c30d87c1135a27dc4d58a650d3a04d42d683eb07d234bc2658287055610e42338249099e028c7cf80a5030207f411889df1cfe25b44bc8973127225ec464886911fa318c23d847d0366401c16b807f0a32126c2c4479b801632e42cf876395261ca6557860f89a22a722d0ca9d0b3f04d4221c17f02fa02ec5a444258c82183a1cac86b116d0a5e2ee8e6509bd081e13982f1072a0e8c051400b8b421e840058a1a82e315ac2548ceb1835021e43a879a801716843d085a11fc22d94005817116b6282c50e85e50bda17642d98fd11212015e32180e11f9603ec07888f7097e393c3ce861b1289002e2d085e50bda17647f08b650b66002c08a8045026205dc02b8a4d1492290c3948a470c8612fc36f8bbb175a0bdc485828710ea167a02bc5a116ca015c4eb8a1c80af16842f285d916ca015c5478a990f3a2aa202bc00b02ee04c402281150b4217942f68fe10b66015c321808714da26fc25f8a910b361b7c5dd890b05ee21d414385dc810f190c08a85ed0b662eb44858875010e0f9c14384d10bba27aa043c131008a16cc08a8643175a2bd44c08d3d147e056405180a5121e23242b581770bda10e41f18b87052e1fa43e487cb0e861eec17b837117762ab45398425097e2ce423e860d040e20742a089a680af05dc098812d008a)) (q (ReplayFast.packedGroup 6 0x25b44bc897312ee25ec46488fd124e1f9423e8da50cc20dc405983510a7e1d643d0898d143e1b7c424831d11392126424806f1e4213ec01b8b3e9093186c47e8da50f8226344fd8a111e722ff4254871b01ce03b456f80cb84ce202a00ec21d156a03bc52b861b0f82002c45689f9088a00742d486430ad6267c7b78b2512fe07f43d08ac9142230dc0378ea2803b08740778a0100162ad4456801d16ca032c5b7806f0dc6201c1d284a116f209ec58b895e8197002c10e8ab501de22b4500801d16ca284c2c78a570c361f044fc8445028e21245088e2509520ee465d80cb12de381c4b68973145e248c4bf88b311fa19143f28bab08060d5437b884e96cb03f450a484f931a28442a580cd9ab23ce40668db29093295c3d084a5021e28444af806301f609ec19984a103fa0d8450f8e8d1439007610e858f14ae186c4fc8445028e32ec065896d12e628bc45088fd0c7a00746d28b6f00de1e84403898f131a16ac08a813316260a1c1f083bd109d007610d8a570c36051c65d89730f42186c47e8da5131a28442548bf70e36160c56f856f003a099c424421b8f4227ea065c61b197625dc493884b12e623f46d284450f8225b44bd87e50fd225e446488a1132a2efc10d8351019620e43cc8e2d186e007c2c14b1781e23eb256fc93111fa39742c14a3b94ae13442d448ad8bda17642d988ad088a295c2d4899f137922b67948a3a81df2ad410e800b100a03bc5284829861e338c20a8f0b03e611aa077c8ad14721114414861d042603bc2da85c1153a2abc5108a750f8201bc5868e7f140625b44bc827912f6232443483cb0fca11f40708fe50e660dc40d98b79148601dc36d8ee081df1114109861d057603bc0378a8514ca26ac5578a210f823c3c73f863d0c8219144b6897912ee25ec46489270fca11f43308351113a2e1c5438adf15392c360378445197625b44bc897b1192318c31e865b08fa28845438adf9952382a456cadf147229442d980ef0bae1ca2077c0ef155e288453a82791cfe0f2c4b980e111fa2ff2077c445042618745108aaf14ea280c3e080ef1cfe2aac4b6897912e612a438d897b1192378445687e508fa1aec7754adf94a220a651c872910522b565108279079603f44ef482993be288422280fd07962abc5018e0b0f8212940978b61147e037c4b683b910512ad63ce8cb8950f0dc41c182f90dc22aaa523ce0b078a3eb2521c6b705ea2a9c3708d1b1555032e1ec80cb07b5213e3cc83bb0b0a160c2588848909719147aa48478cc20d4444e421b843611fc059866081df0e0c6068b1708f9032e3f480cb0b0a1e4451887e5109e0d6441e40cb8fd2032c093884b109e211c41e80ef06b2007c52147e98a6a14cc3f443f187e20e24543421d843a1a8c55a47dd87e211143ee8a46956b08745514a77911a0122529c40f14a6105210ec21d0f3e29da559c8a100fe31e451a4547973e1d14471894d0a8e206253bcf7d043916861098a76843b087462e85a0843b08741ef85a094d33a1c73187e4946315ac2b78126843b168410e8213146211141f8879d14d22a5453bc47b11822b6473f4a6987e21114109861d148a295a529c1f3034528b60808d648fbb1f74529879317bd28063d089d0843b16847938a310b4228b4321821d0b531e8450c421d843a16a452b87a10c7a051c4c68a0d143a28046588a109403186c3e083f1088a170450088a31246152c53487d112e623f44988e1094d3190c32286410a661c2438c8d0711d60a3442883d9076e1cc61de81268b53191431e83f1088a051c52b87c10c361e844c68a0d14d2133c36085a91146229c56c88750fa2344c38487190e6129a634e863d1ec9294e39c86c51a361f745848e48945b28c42d0844514ae186c5164a018b821b345004a4d8f9a269457e87e68fbb22944c088a710ea0a4436287dd1a3529262e08a10948f111439c87e9130e260c4558875156500460cc8c7f002128c64fc85a0945f1f0479f8a2d8f822f4a4fcc00b1e8516862d08a5093df0a4467949e1852226924edc34f06a2275671783d8913b02cc04c8e2b113a0e42495c27716e11d8e0798101125116862d08cb90ec516864fb85a1088a08740058147151e2a4c65c8aaf0f82186c4958c630c7a275430d87c1135629945428cbb1ad625b42f18a7493ab191431e8a93135629942228aa705221b0434085a9114e169c43a84bd0d4d24ae5e88aae8b531a0436082910b1e2f7c51a83bd022a049c2d4884b097a38b43538ad50761210628d803709ed0ec613683b08bc725ec45084c70b5e04541db83db050e1e4c65f87e4894b03c4526421d894a179455184a50bca087452845cd8522177210ec00b043a12942ba85cd0bc617947ff8a39088a210454e8a751daa2aba420c7a3094b12943518aa3094b317c2d9800b094a27944f7844513ee17642f689f113da278c4cf87a513f1129610e85b30016291c2ec85ed0f3a2754420844507e21292420ca3b14621f047f844a5945a12945458fdd14d91296109861d148a29a454f8a770c8615ac4ed8841164a248449589230f921f2c4bd88c915921fa423f84a50b0527562d989d31ffe27844ec89d5088a267a516c213145228bc5188a2d0c3a190c2b5865f164a248449589230f921f2c482897b11922b2468c87e908fe160c25f84a5871212946e14a47843a) (ReplayFast.packedGroup 6 0x22b631e89ad08721f841f388e719b232ec14382a9054a25b45538ccf12721a043528501184a1aec8088aaa90cf1e8423788ac89a711bc269403d807a3bb2424c34f06a23b0a423c7c10f061e143998703118e1f92343caf717511446075884889a7134c55a87a1001626d428880a181420fdc50f800313c51446511861b0f82002c4da86870872111421f8449088e281c712851107ce056414382a9143a140450f8867108d144651189b513c61444511861b0f82219e6ed89228a23144450f8f711009211e3a982190b86284c506898d131e3b2c3218a1919b226f4051451193c61d4c22384491446186c10c85c3142628344c68cbb12f2232475585108d0f288c3e0800b15ba26d22fcc13b0b5514563e088bf118225ec56c87e50fa21ccc5b544d3956a002c28a85f90872111421f84731392170c1fb8a8514ca26ac5578a39147e27dc3e0861b021a2c5465d8a9d0fc225b44b9897719b20f9c4738159127223f44938ccf050e0aa46108cff0cc2029455380171a7e203c46786870d561a9426984c08bf317e445685c304322a1453289ab155e1f0430d8b251c7a32ec322897912ee2324493847d06ea0e0428845f9915a170c10c83f7150a29944d58aaf0f82186c59286410c8a17e2394c10f195d1a8e150886c8bf332ec4b6897912ee25ec46489270fca211c23e451580162ad451085150d4610e4222843f0892111c43389c90b8608644d58aaf0c3632ec51c8a8514ca1ca451f897912ee3364464892702b2333c2fc89bd814a14424d1c4210795219e21f8445087227245578a03147e28e413c841f079603841f488e7171e0454657818517fe277c4d1886710a91a8e35189c8918f2dec3e8451580162ad428a89c913ee08644d585c3088e1124557861b150a299465d897912ee23244938edd1d560e24288c81911ea186c3e084250cc2144458f85530e1221ce2548247848e1f42288c7190a223192402c61b0f821c3c36587d1162225dc3f089271d9514560058ab5100a14544e446a39e262aba28ac9f70d4608644d585c31b2622fc46088c3118e25ec5648ad9110e249c3f4842514ca2abc55587c10c361f943e88cff0cc21ccc37787030a7e14543c0877b09fe23ac1b886bb129636846e582dd0e8a0a2c40b46a393ee08644d585c30712299455788730f82186c45f88c1164a26f44bd8ad90c821c54351436786ce0c6a4fcc63b1a6a059a4f3c07b036526f61c6854f181e11fa4d3ce2d14b11446288851515bd267e2638b3b0d6a2e54503828713cd077e07483f710aa215c4338ac9118606cc2c5848108f636f46d8801b0a320dec0ef48ad8016272244dc8191a0e23d47b5484f86ae1a92351c7e50d461f9a425c62514892126027816a900f15bc41547cb8db2156a1c8c89b07211de6255858a8d471914743465b9b2a16122d4c7cb0c821f9a2d0c0fd1e59152e77e8bba8a6718ec46684c2895b1c6c73e400b801612863518aa2852b12b413dc0ed0b110876716829484271de43f241b78d0220aa043c681010d002e00587a71ef2002a077c9a713b1002e00580cd9e4e2a4a005c0cd0016317200ecd0f0fc9002e10e80cd003a2ad400580ef16de201c52b861b09a232ec4b688a112f63d0c2228c630c7a16a42f686e300de1e84654898f19f616ac08a813317762c4c7908b79050e22f44af82b90cb200cc13d83691c4a060c21b81b7082d03be06689f9088a28ec10e85d914ae1f0430d8cbb12da25cc450897b11fa318c3f2863d0e66084c07787a11491084e36c86df0f423d9a077c7a10b56169c5088115099612a43588583050e1e641f040cd803a2ad410e800b100a294406685b30b6a170451c8aaf153a288453a84450c3601bc65d8b0d148e25b44bc8a0312f623242198c6313be196c2d0847d06e20be435d86db0dc22a9c5558f770cc9033655784d10942033451c8a9d0c3632ec4b6897b088a318c32087c10fca01bc4bb8927109625cc47e8da51ade25e446482bb01de084c23e866114420d444d58a47150e2272077c44500de186c65d8979119203bc5108a471406277c54380fd1c7e11f2250caaf09a22cac066c2bb155e186c65d8977124e212c4b988fd1b4a1f044b6897b1ade25e44648a39088a318c3f28641019a0c74077821308fa19841a889ab113903be510843313bd033630d8cbb12da25ec3e084450fca1ccc631897311fa36944bb892712f2232451080cd042611f433089ab14ea280c1b880b3070614fc2a08aab200e1e0c36a8aa6819b186c65d896d12f61114631864112ee249c42587c11ade25cc47e88b3135629d450189df0a96108451f83b91756100c17e830301990076077801d18b9091e56f8972803b08740778ab5001622b44fc8445003a16d42e08a570b52186c25081a7042639fc4b6897912f62324631847d0c7a0dc46548247137a01bc3718f2116f237fc13d8b58848f26f45b7806f0dc61e847908b3f006600dc2d58183048e3152250c21d0b5228042998b65131e28445b7806f0dc6201c250827b04e62c5c5ac45338b52295c3e08445043632ec4b68979114225ec46487e918c61f9431e86450cb638f423e87a1143e0dc41a88381131a283450886df107201bc17b8b3f0b560a1c00b81151c5a0f8200ecab501de002c10e88ad13f2111415d8a570f82186c00e82131e1e39fc29986410c8a))) (q (q (ReplayFast.packedGroup 6 0x174c47b4aa5899e15ac2db8a3b13fa18347024a7196c21c6c1358fd69493038407e8ecf13bd291e2548a3b8c4a375c5774a0189521c3c7108f56928b174c09a859f14022d6c4a248b1841e22c2500c5d3180522c61c0847c87f7174c09a859f16b63f92167c2d10f42156400c8a33059e0fec0bf45bb8dc22cd20bfc9ad14ea2aac2f4806f0dc205fc2dd43fb859e0aec3e087a10ab20f34014801907f622c45008aef16c2277c5018a2f88662b52500ca8514ca1a7426784cb0f8225b44b9897b1262318c3f28c050c7a1cfc38c892909fe191c54e42cf805215643d082ce80af18944c58056859f0b3c4cdc6c113ed0b3e3e0801913360b3c5778b610f3729d450189df0bd21e6a167c6810f8200644b6897912e624e44bd88c91262318c3f28f4b0c7a1cfc4fb823114ea280c2f48a01153a0b3c4ef879b846a03f42d0817d04fe09dc3cd42cf93562994167898b0e32330a4c5c20f13150b3e4d58a650c7a1a04349869509560afc16786a708fa12f41078cd119862a72500c13519a20fac25e8be893371f0400c84cf13362bbc5b08e8113fb277c501823501fa1684219827f04ee318449f80751941266e34e84cf099625b44b9893912f624c4631863d13ee1a042548697057e177454e89298ba6334248ac7d3122325cc4988c04921b1f3c7bb46c58ad616dc5d145599e4a272229bc96d120a25ec31d8ab10fc911c63408bb512da25cc49c89310d4e323434940578ad6330c2db8c72805300a402b84379eb628821d1c6bf1a2100a602b84450052281a197c993054e0a8c5768d1d125106f617c8411082e0cbc21b402980ae2804510843f147e10e46668471003217ac0de83e907ce045409a812d0262096448a8033005227f40c183a3148e14da1a1c9d11faa28420dec439199a10fc00c8e250bd60fa41f38115026a04b409881bd068627f451d83a39fea2bb21a1c43f1c4a10e41f48131025a0f9c666847106860e8c48883e9025a1b1448643a382da1f3c07d802d081e0d8c05189e31cd6199466b83a3069232142ac872a86870fa409682bb0686257c362c9551ff50d0e1f4816f01c204c4096813507ce17ac66680fb005a00d4207834319ae19962868cc4837b10fc712843907d204c40968135022a0f9c00c85eb199a11c452381bd13fa14de4f18287003217ac3e08a2f143227ec0c1842315da27441588625143a1f544b689390a72177450f8cf7142106f621c843f1c4a0f9c14383e9026204b409a80190bd633343e087cf08e215d423780e102da05bc0de8437022200b401a834313c639ac5b982a9133614dc7908c850d7614fc33286c5154a3a3c53846c59a2214e453946659ed219921a1c7c1143227447678a1119ee3dd450f855f01460d7418682b10686287438186c51cf5291e21c83e9026204b409a811507ce00642f58ccd0f9e11bc18e8437046a06f44fe8a3b8306278c517c575143201744af82af055628747cf8a110b6e28ba02ec57500ca017450880a30b6e0ac450e8a2f897e0b0431d41bd887e389421c83e9025a0f9c07d81bd145d244673588e70552005429c8910945f257c12e8416940326d402bc05705a11aa62db84bf0c76391c354472384d61c4c391405780ae111477c49e588de1e8454748af9c1627da02bc0cb115e015c21c8471087e28fc4e1826116c21c6c4bc8899064a0bec20748af887e28fc065805708421e844f289df0872032c3e08449088e111431287d512da25ec6b788ae93fb33345b98069047e060a457cccd135627dc1fd8b73115e029441e49e5887233343e084710892111c21f8019150a277c31287d512f225cc44c888d12620fa41f3812d02620a1c1358f490e360c9403d82fb13ca105c36686cb0d822f240d18a7515562a9c30482b115da3382332ca9b0cca2a624f2c26b1baa361c16f8325061200ec6dd4829804e00d4719405780ae10fc51f8763883e1e845014057888a10fc21c846f0f42032c5008a8f00ae27f44f2827910521d8c1e54a01937a28fc4e1c8c7199a0f2c07e810107d20f9c208840f0262097428481a2937b280c13f8277127e231e09683e8915b1f0445a8ad917560c843e9489d842a20e200ec8a112f600744d244d387ee25b426988a105122692433c8bf114222cc6d58ba089a70ee43e083f712da25e445088b312f623245d08be5089a2eac2018c630fca36c406884778dee17fc68440198942134c510801914ad045e072811708ed02860508a2089a70064168c7a11705006600c8a2108de002c00c89b50f82028456e846f0016006405089b50c36134c1308439087e11145048a0707ce0fa414382d113c6056447382a9143a140450f86df13d6263c66c813b1776028c4e1895e85a31114224844714260b42050c0a113691fae65789de85a3170c10c861b09a232ec4bc89731192209c47e8db11dba33fc168803d02d1032e3d089c880331f0426987a10196219c00c8adc89b7280c39489de8033170c30d8449088e111421c82190f8232ec58a8a39150a25b44bc89770fc20f9c1f489391192209c49381151dba19840b480b300320b444fb805b09b61faa065c7a10c36134c13088670b860fcc1fb810d14ca26ac5428a2f147227dc54e86450c8222b42e182190c361f0465d896d12f225cc4bb897b119223f449387e508fa33fc33083510166227441c826f0195) (ReplayFast.packedGroup 6 0x3643818a27127d13b62198a3f1bb2277a0aac32f037a055453a8753155e0fcc51c83f713ee3ddc5198aa705521b6c59d83eb15f62a7408a84bd0b7218ec739890682ab06f41f9832f147213b45538a2107ee27dc15483e7087217143a98aaf0f822a144d58a651eee264436489c50e7a00044ef8523079610cc1128a0302aa38f2291c6c901c20892276c32f14662aba197ca5708de1e840de814707ee278c0018a1f1ae60cbc36c82a90d620f9c39984390e1e2712197c1bd0f4228740a383f713c6000c27642978d922802112c70f09521f4c4b988fd12623c1a0dec029052e148c3f981bd14422e0c19789ad00321f041128a750bd21b6c037853d13be2bbc4bc88c90a96060c0798fe51c160a8c17a454b83fa2bb423e82a71dc5089651c832f135a1a7400c84a910062aac36a854b13be08d407e899302fa08947d4812f054e0e7470582f2844b0cbc00c8a390952200c555854b13be1a744c9853d00d21b54267846f151e26b42648a9d0ad616dc4b588af05d2089435987490145264e3e08a65065e00642d985d3153a15ac4b5826104f2280c5b0871b12da25e44b98e0712f622644988adf0fca1a64311868311c6370c1aa832492d703f43e08a650b420f2c501842116c2381c51f896d12e60ee4459897b11fa20ac5d587e50b061a0c1aa862311c5152e19786d50f8226b400c89ed13d22bbc54e896d12f6318c3f2863d0e6632a4705833b1fca24fc031854b05f1200e3e087cf150a26ac532846f151e00643a9870f1006271439e899112d600044ef823501fa16841e58a0308420e0c51f8e8f17ba14fc71b40018d921c3c2548aef0c4a25cc50088fd12621a4c3ca86850b1203b40738001101e399c71e496b8f82264425485d313d22a744b589de93231b241308a0092d72a144d58a650b42280c1c18de48ec31f0451d453d846a03f40c1432f88de2aa20dec01900520a5c29187f30aea17ac7c6879d12d61b643df87a1143e288c38787c1139a2844037853d14320cbc4c7814505ee1ac41b88733174a1d343f28aed0a0e260c0c1889f1d2a1d8425d853f18a905162f586d90f42263c3e0879d08de0a1c15382a315da060c0c082d3022a268406c89d112be0514577803303ee25b40de88a10cb22822197c7c10e1e00644c88a2913262ed44b6897912e625ec46488fd18c61f9439987370e7a1ac41538aed030603841978ad501f6274a4e6c0190bd61e7436c87a114463e3450f870f099e12a4364898f138a1ccc35786b109920a9c1518aed1f52038416989d1176a18944b988fd1262271e7828588938b1f044c5ce750fc925ae14b846f0f4225aa3f9c46f01963caa291c029131627144e38aa71442273455589ad003215d44fa8a4314ea2abc03785e90dc215742dd87f31bd2133453d827d0a4612ec2838e5894f71b8403785e914f60bd2521c9f514ea01bc00c85e9139a26b43e08aab0d021b842dd8b691bd2133450184a316c21c6c4b6897312f624c43f286990e6609845218a7b85f20d745dd8aed026606024fac4cf09962e0c00c87c10952244450182790b42277c577896d12f61f9c31e89e913da169c54e49ed8ad616dc51d49e98b66174c51d856b153927365198b82938f27144c580191cd61e8450f8a1d0f4228cc7ad491196c21c6c48849c5931627144e48003138e1e7451989ca93170a5c237896b0f422aa24b5cf9313c50b3e0348182852f0a5c167855912d615d423780191442031602382a90bd639ac7cc8ea709d61b64264823500de342c0c18f5305ee3e1474a840d018a3e5a4b5c2cf12d6288223ac93908e926263118cc292d70b3c3ce8a23059e287416780190ab20a5c73584ed9466287a14bc2cf0ab200a400c8a210bd61e740238a230f820a5c7c684ed131627b44c489e912d639a44fa8bb512da25e44b98bb912f6232447e89f10fca318c39987370e7a342c6dc86af05622bdc0708ad5139a03c453d4ad58ad618942c484ab1986083c1c6847c931713b400c8a210bd63e3434e879d14461f04023898d141a284450f8f711bc61b2c3878d510e661cdc39e8cef1a1636e450c82b10ad62bdc07082d313162742276c9e3099e006451085eb1f1a1e7451187c11eb2287c7b8870f1aa21cf42768a19026a3c5c2cf84a9142628344c687c101c20b4c4e88aef12da25e44b98e8f12f6232447e85430a9a11f45cc820114d113b65098a0d131a287c7b88de485a703c47f74297859e28741678a2100321e745118297144228445198cf7143d0a5e1678559099e132c51080190bd6300c4f186c7143212a42db84bf196a0b4c15f8296859f156400c82cf149213b4486c94513fe0aa402383e707d6182c096895706da028c3d08a751c161b6c6f744ed85a21f040148559059e292400c89ff008e400c56a87a114ea17a457b82b107ce0db435886b90da613b4555890d03060e2460a87d2961b09fc13b893e95ef17a4576817d030604c47cf4ad581fa1f0423787a107923f944ef82af04be2bbc43682fb12f20c3c44c8a030e360dec135832495631e8454e49ff8f422a9a4c5c62515de25b44bc897312f6232447e8c63131627fc2c44a4980322ac44a287a1154e0aa425483e707d6182c0968b831c162a742db856b08de1f0451d8a4913be0f2c2108e9112ad2ac616887c100321e8455389f709521b345388aa5153a)) (q (ReplayFast.packedGroup 6 0x8d42cc8595022a18f459c8f110cfa158c03a4497888a00647a1849709b31e844da85eb1f19125e00c8cf7087e389421c87c10032132c3d08a1d136a28442f58c03122212a47fd8a1913f6108c4f689d080bb295c02e8ab688e311143e0805b0fa639f4418896d12e6080c10a8377114225ec49888191072269c3f2894d096209b43a286f50d31077e105862503be3822171c96d12f225ec46483c718c50a761dc87c1114222cc4bd8be508061f9463185ff11c5017602e83de826f1004127829a80bb1f041c4847100b900ee6a8847f0e7a080c10a803b144a18543e8411787121b2c462889f0eca23044978d8707ae230c44387c11aa21cf401d87d10c2a1c5439b805b0032195c08b88eb1196239444088ef09b2366c2a8403b8d960e2402d80190cae25e44b989751192223447e8931113e11fc6c387650406085401d82e3007e026443f829d026e125c24e869289b31b2c45f88c1114224bc1eb8d87101e04641de83da826f25b44bc88a11192223423f8da1040608544d3883880bb017426c41178f820e243658d510e7a1cdc02d85c500aa12a409b8d1504ca150c2a686ab0fa218544728b1f101e080c08b46ab92da25e44b9897b11922364631847f09be330c1018a0e826f3b04367405d80ba04dc00c865700b61a74273c70f07121f043e98979119212046d88973126223f44468449088e11143658d87184e00ec171803f1ab900ee01d815d02a635f427344718d9611c202ec05d07bd152e3e0896d12f225ec46487e518c611e423d873d03b60e3410f405d80b601742a5469f821e07440e5808f0332257a2fcc199082e072a26cc38900b613622a5c38909b32c1423c43438e1e1f444bc897312ea223447e8931113e3604171876500b21364708405d888a3d0c21c83890f8204dc00c804707d20f9c08a82b1055e1e844da85eb026204d40968aed1432257c38786cb00ba309c0c1853f01c203ec01a8f750685110602a82e282a31f0438a8445177e110423d87d50e0e0e341018ebc80ff0a4422287c100b6006432b854b1b7a11ec6d882031032234c48f815100fe25b45da87d50c462c7c37786f10fca261c4c188ab10ea28d472486ab02421b1c260407f914201fc7bf8a3482a318542b687d512da228451a81510292334a2a5c7c1117e2304450897b00fe2b6451a87e50faa048408e873f0c46185458e45378b0a1e5435244e780a2015460b44719ade2c3c6bf44178c5618c4008413787be04dc3d08a1f143a1f7450343c79b7a11ec0ed8ff88093111445f88c3114224e403f8887146a344c2c98048865f21640b2432d8416212a0dec32d15b62bba0aac63103a104de3d0813713c5052e6008298826f1e8451187a1143a1e844eb8a1e80b70cbc51087a5065e06f40aa8aab155e1f041f98a3914420fdc4fb89ad00b61b5415483e707d6182c21c811517760bcc45782791812280c54e8b610b7214da02dc1bd065e055455583f3147228841fb89f7135a2a9c0a58a750dc2016c1e38279074a2da427682f300ce0a8449f813701be07cc1f443c7837a0cbc553805b003205545558a750aba0fdc4fb86e10d022abc3e083f314722884501871b16c225b44bc897312f6232443488fd12623d2c20b87e70c7a11c41308275115e09f434c84ab09620f1a238c9ad09da182c1508471153a173c09e85aa88e3074c1e5856b0b7221ac46889df0842139c51f893f077e0f0423844ed8dc22eec23982a505e5139e09b84e688e71b845dd8f19014511c654289ab14ca005c033880f150e208410a847c882f0fcc51c8a2107ee27dc21c843f08e60f9c4738a3f082e277c21083cb1c7222ba20bc9ad01d218940d78ca7030a2a7420b8cd919ae31d45dd86fd0efd0f1e25180c912f629d455387c1078e10e43f287e70e7e18f423885cf0bf111c62518a750f822a144d58a65135a2a74266856b0c8e330c27a8971014a0ba42068a3e878f0f9c61082e9099a13d202dc32f037a055455583f713ee29d43708aaf0f820fcc51c8a21135a03841e4805b074a2da4179806700da0a841528caf127e028c4ef80d915de18941f4897303f623f46238ca71539016e19781bd02aa2aac1fb89f714ea1b8455787c107e628e4510801914062d844b6897912f6232402d85b302be16e44148a9d010210e43f3847d0c7a0dc42fc8e0b127e0a84179408191ce308202dc32f140606f41978aaf0f822d844b6897b1e9625cc49888fd12f221a441380e1003205545558a750aba0fdc4fb86e107e628e45108a85135629944d6805b0fca1f9c39f8d75078e1a7c04089df195e0a8413a860b17760bca040c7c116c225b44bd8f4b12f221a4464820b0c4a22c40d981af0102078437c43c78e361a043e08a3913ee2a144d58a65028e1a54349826704de12ac46588eb10f2205c14c856f08e223442e789df02b632ba02dc0e107e628e451083f713ee2a1421c844908e60fa4473811501b232bc0b1893f13be005c31289e700b5052e0de832f154e05545558aaf07ee27dc51084cf0b8a12a448884cb140609e41d2814b0796107c276414b837a0cbc1f98a3914420fdc4fb85c51222280c0a587c1078e152c13c846f122a1c0c1a08a270fe60a84187886c8fe71f040de832f144232bc49f89df01b22bbc468896d12f630ba0a5c147153a34e4143814a8a9710e41f488e7122a) (q (ReplayFast.packedGroup 6 0x55452e414b829600ea1b7c30d06dd055604781548297111421c82bb000228e4609814b154d0a6e4ef84211406136c50a41178076000402d80190cae045c14d89ab150a27242a583431d06280a1a1c9df145e2882194c383066d0a6e3e082bb0002016c3128aef148a25b44bc820f040222844bd88c91ade346c3f284790e7a0e0c55389ab144227245018821109a21ec1948a39068628fc5d089a5077228c414d825312b50d0e13c841f18e23f941e54329803229244864117822e00ea170c06f0a7905161548a98822f111c222843f08720aec000805b003229944d58a851442272451f8a3907f62a742b58049083e108450189df07063a0c38b862512f22c6444c8e67022e16dc0a5890c822f18943e0876119a6007c07381ab101e225c12683288093270c4638e0a807700045578001155600044fb814500920e243e0800100b6006432b8a6513562a147bb86cb0426045c01d4213950a139a0a2c00113ee000402d80190cae3ddc0a2415383a2023c49f41458d962a144d583890f823cf41f88bb5184e1cf451c8979119211e42408439089202c41f389c11a7e0a1c312882d0685047e6d88ebd197501260248001155d012600080491555031631187190fa1012634e8f630e723cf41c4814a80031e7452b8001028a012400c8153018a1e845038a1d023e1744580411f8032016c222804918d61f0436f8a190426047c264421382421abc109873319da0de2114c4450f82016c11288bf118222844bd8ad912de0edc3f28df50c460b82112c4450f822efc23d884907bd02be38d80af040639f2062c7a1018a28720a9c00102a6006402487a1140e0514580898d141a00642f385d11422017450c4153828a1f0402486df003239ac3fc85750f4233dc5808a110ba212a44888a1913da27ec4e883a504521afc25485b3143212fc2b5832f11aa137c45f805b044a054c23d432f897e241462c8474844b28643e084a913da274448889fb0d7e16cc340805b003211bc1d18bf9187a0a1c481870307ce182c69c88c90efa0db41978468828b012400c8e6b1e49031636f87f919ee156a000c7a1143e1e84511870f018a00043d08049143a0514112452f8b8a12a43648f070d2603940758dbe86f315ac2dc8121076e302c2cc41458db21f0415483e70d6210e4399898a818b1e8429740018f42288c3d0852f143a1e842378575003201244da80c5140e111436c8a13131a283438787c10576016c32b87d3106225b42a58379114225ec00087e518c62844399863d133e01bc0a286b08a5f14bc511438d84062272112c52f0e1e1f0402d8019176a25b44bc897312f6232446c866b0fca318c23c847b0e7a1d5c3ac863d071a080c1128a1d120a26345038a110a62179c2f18f83143119ae2228a068a5f012415d814a849716dc5fc414b8d7a1ce438787c1176a3cd40a78e1d12da0e341bc852f127225ec67a87e5007e092c222814a844b1714254822502a6138a024c79d009114b67048ad115e501260248a5687bf08541c84139917e0f1a024c04907bd02be09084450f820cdc5b08849070225b441088a110f6308c1db83bb0535017622287c100b638c4487890715ea232456c898108f211ec5da8cbb18c61f947a580af0dde2622024c01900ba33dc024411f8b7215ac2ae85e7131e1b443e087f911a2274455e8e0d0cfa183431e81390fa9012602e8049023e006429685938ba23e32296c7a1131a284c50881df13a2171450686d10f82016c00c857509921abc39986cd095229c470389fb04521f944c3897f11922b644b78db108f636f46fa86230973080c58f4497901e2034448840506aa3672205c8df130e137c2c98c62865f108c23c847b06e207f434f860d0cd6211a114c98f0ff210e421f8e25084633247798cfd0e4e155c31880910f0a14b41cc84b9032e08a401a81ca8427243c57a88ab1302084c1db42e186b2238a08fc01900ba1fe461a84cb0092006402d811f0f422874506898d1426284450386c105c211143ad89871432318c2e88cda85830a74289411f8996012402e832f0f42284450e891113f6016c19689d1142626344c78a0d00321fe408f8a190ba22f0c2058e250846043c24b8d2f08ca119c09d8abd01460e645d3895f0ac60b02205c5c50952381c360805b0816144a2a1c85502cd144e02a88bf11aa25b46d88d791b7a138c65d8df50a25102e4bd8ecc8583031c013896704a3102c0e3411f895201542e286c10d02284c50687c10aea15ac25f82c109be18ec46a88df11ae24e44bd882b11922fec2ee8f4b04a236c408f432f899600643fc8439087e38943d08a1d131a284c50885c500aa24444fd832f143217445e1849703be274224bc98f1992108c67e85570c62024433a867f0ca22af4186870083bf17140ef432f89521b043408575097e0b0426f86c511aa1f8472d41db841603a41978aee8093017400c84d900ba125c00c87f900b6150c3d08a1d141a26345098a070d82012423c847b03b60dc40fe8a111c1a1b742ae860d108d076e02d86c100921f0400c865708f636f40ed86ab15de0f1c3678ff883b712a43e081da8d9f318c0eb8987115628d2355c96d14ee25e20edc4bf08f211ec6de89ed1d5e0e1c0ed821e8a871f0400c87f90aea1e8450e89b50bd633dc2658a11180612a450c89ed0ad612fc2db89d10582) (ReplayFast.packedGroup 6 0x44d689c9003200a4510804908ca2bb423380a30f822a9c0658a9d00ae277c07e8af714ea244425483431549015e00089c9009211944d684670146006457680cb153a2a9c05287c1150a29944d5865700b600e4425862515de0774100896d12f225cc4fb897b119223f43f287e71e96207439f805711d2172453a80e115ed032e3e08001003204d42e981810b3e01ac07e84cb13be24a4577863d16f901263e080010032016c01c81d50092304c4fb805986f60cda024cbf5153a075402c89df084201247fd405995de07744bc8b6713ed00a60658029087e28fc22284390032000432b8a21139226ac5428a390f4a2abc0ea805913be10844e188c704c2029c4574059887210fc51f80011392111451c81d517ea2a743d28aaf0f822a144d58aef12f2232444c888d0426304c4fb83e7103a0dec38d8f4904d60a1c41684811a0201f40d582db1d9e0162109c001087e28fc2228a3913921e9455787c115de25cc498843903aa2fd454e803900322a9c0ee823113ed07762b5817f0b6e291c0bf41d59406107c4de89c2805300a4065c43903aa032c38389b483ab11147a340cb81962fd43d08d54808f2a7c09a89ca8073011c7c0803882ab26b40cc8e39082a0d941898abd08d607342cc81fb01223c2452e403d83ba034401e415187ee278a0a2c7af114225ec7178c22808f1e9401cc1450ea611bc0a887870f161eac3d78039144628845038a1d1b2e05544f186d9008e3d4a0dec70f0b8a29fc311852e808f0aa427586d9131e1d4c0ac83eb008e3a946c286b506c2131c2d28abd142219dc2e2860d14fd05563a981510072288c0a2838907ee055451f843f08f2230456c8e7082ab00e43a98151028a1e1c51181bd13a20fdc0ea832913f6108c0878d970f5628744c787af140e28842ba870f02aa378c50885d5098e37ec4af896300c213e442084f70abe030c01a833282ab1b2c0a283f707121eb43d587890b8a01540aa41d58ea605440a283f7071200e45098a230f562014273415589521a4c68a8937126a24c42a688c911b6254c23f84df0ebe080c39e8a0e80731d4c0a887af1df21d4c0a887ab0f161e243c3814508de1e845578d55154e00e44fb82a918120f9c3058e0b02aa3ef4234893f06da0d7c35b853b1eee29d435d8c1c82ab0aa40238def0db629d42e28a7f0c4a277c29189a280731d4c0a887a1155e05141c483f7007228fc21f847911822b647bb84e080731e843a98151028a1e1c55781bd13be0fdc1c48a65135a26ac6aa878b0f1210840aa83291406136c0878f770d963f0449f8b0d011e2e344b180a503aa29d4030803909461a4c49b8931119225cc4a9847f0fa21d7c1018615144907560de89df135a17145358a7f1546183455e81d082ab05141fb83890ea6054455787ab100a084a0a2c1451f021e940a2c55902aa1ebc3d687ab028a28843808a38828b15640a281550f5e1eac3c387a11446281c50e8d9708fa04d42ec83891e2e2fd42cf843905a627445eb8aee828b2ad40aa87af0f5615640a281d508fb281c4f18a1d1f32365a0eac7a11aaa2a9c51c8f9913ed05162ac814502aa1ebc3d687ab0f121e1c3c6838909ae28fc3888a231426263438786cb10b6388c79e8c2712da25e44b987370e7a22cc464893108062eac23e8d8703aa0c140588dba89af0e243c587870e22288c5108a07143a365c5fa81350bb2119c2328f170b3e0384169870f0d9627443128cd3184e2d4429f84a309ae28442638f9f09e51c464f287018f422abc6aa8aa711ee174c5958aa31dae29d20a2c15508721ebc3d687ab0e021c447a38bf507ce05144f84711936e3dcc60989b08e03055421c87af0f5a15643808a070e0f2fd46cb470195622fd44f241d783ae35c43c983da82a73e940a9413787721f3409b89a48df325ec450873d051a2752378c97b114207840ee8ba907b51bbe2558711138d17262e48819123e1bbc58f45c98ada191c6ba858909521722377c64d095615ac2c443438686280a0aac75302a91b162b586c48113141404446a986fe1aa236ec5c11f89178e3d785e28ab71ecc2ad454b8db6152a367cda711351b163c5873486f3108c1bc46ad8fd229a210ec9950439022604d80888a8f1ed443845358a6a151a355c7ab1d151aa636087228d471e2c61741718b6e05c234fcccd1b5919ae22a8cf88bf31ec435445e3889e293224ec49d1b7d17762118cb68b9b07dc7f3440d8bb21ab2023c0470819166621185f88ab71b044f742078f6a1732006c00d040d152e2eb8c388a7b1eac5ab43a38f620e8a20bc423082d14c63d886c488ef010429844758f6217721fdc41f125500462118010839f10cc0e743df847a38ea169c0fd05a50e0e2138a1486c70d8c51b42e18f2a1622022c045027a028a0aac151000232e20a8c00100762aba0a5c5e905c100ee000803b1555045e21181548077016c08b814b065a0ca401d82bb000211bc53289ab150a288450189df04f210cc1c18a3f07be28e41dc887d040608540a888a111660fec4d2824f1755054645f896d02a10fee1dc87c1114222cc4bd8ba108062eac63187e51ad2046423b43df87961a8c657438380b6052c19480011442045c196829b00750de608789ad0c5618c420b8a5d127e0c4c0478415067e07cc7af4155821e26b4779840f1c720c34189893f157a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x6ac1698a2114720aec32b8aaf05b63f7c01dca03083e09e451c87af088a00a41f98aaf08de00ec19683a513be136c087811702aa0de449f81cf011e337a16dc7af088a00a41f987c1150a26ac5b084ad06520cdc4b68203042a0dd44bd8099107a318c3f2894b12360b6c057874509fa193216dc9111fbd0b4e0d581df82a2077c510421d8e1e3a7a0efc151155e29d410e81df1fbe056401480391556094455387ab1222016c196829a84a30aec28782a90daa04ec02288af1bdd077e0a88a75153a35542648fdf155e00ec0ef8fd3154d08760a88aaf14ea10e46098aa707d204547ef87ab0f8200a402d85c51222076c14d41df8f8212a448889ed053506ae0a88a2102a227dc55781df1472111453a8fdf00520fdc02c8a03083e01542e2832d0356277c26d811507962e4c58641df82a228840a889f7155e0b4c10e8a751fbe00a41fb80591406107c4d68039065a077c55589df09b6119c2328fc107322af40518b0d011609444ce42d382a2288421c815114ea27dc5578fdf03bf1b3454289ab005212a40ef8a7104fd08760a88a75005227dc02a8aaf153a16fc10e8a39088a04840d58a20853b136c0eec3cb161a055620b8154835700a41fb80591406107c54289ab14ca077474b89df09b607f40d583ca852b3df4549427f9406277c26d8116843f129c38c84df1bce1f4a10ec1511442054453a8fdf1aaa2a743668aaf0f8226b401d84a9144227b453889df09b6280c211811708ce11941cc80a3157a022c0d58cdf038d083e090820e803b1ebc00e420f91422414107421388de35ca084c10903a105463cf8150841f3b1c61141dd84160fdc3e08e97189205a41c3885515b21f4c6fa8eb10e323a720a8c029028e06c40a887a1142e288c5088a1b007200042e284a90c3608640508a1f0f161eac3d785830dbe28745038903055235020a8c1b1005207743c4878b0f42054450b898d141a284c5118a1113c6286c02a85c509521b3430d82191f3a0f3c48188ff11fa15044138acb124a2e5c2888d210d2610940728ec484031c6c61f41b1836207743d587a11b2e164c50e41dd80023c9a0d8cf2700722ada0a5c0f5155900de01b849e805300a40a58a2080531e7c01441939d121f92081c37b070e3fb200ac103002900a60a58029142d0046319862d002105fe3d78479106222fc38c87090539052e01481399e4e3f7a09bc6c11ced03763d08aaa81971e8454940a7808200fc353402980521e1c3d587af014e28844e48d55154e28e409a88f70ba6175c2878aa314ea27dc5c18a8514ca26ac6b540a780521ebc3d5878b00721e844da8a1f140e365c50e81350bb2136478b8c031436131c2cf85ab14220384169863d0b822c2c4e84029800228840148b8280eb1f943f3874509fa1bdc37a864d175615ac1ca404987722284459897b134a2eac3f283590dee04dc3a28881129900a60538a3f0002012451c83b90f822a144d589c91442006432b805b005201d406580dd13ee0d0c38d833716c239f41c08375115a25b410f88c1116610f206ec019000227244d58a850196277c11a80fd0f82299432b805b00720aec17187d50c1a188c09c8a030b4210cc6308b0d04fe072c06e817d171205ea09ccd4d1dbe0a7445f40cb87721f0402d803910962bbc100820f12da25e445088b312f623244d28bab0fca2efc1a78bb680eb029c51f8001009228e454289ab1392288400c865700b600a403a89df019627dc1a1814b02fd032e1dc829117be178c4508138814f00040248a39144200a41fe8001150a29944d589c90032195c02d80a70d3a032c4ef80fd084208d41e581ab14061c6c19b8b611cfa0e041ba896d043e22844bd81d681971f0400c865700b600e4425862515de0804107896d12f225cc4bd88c910d223f43f287e7177e0d4441e80991072246c430894b0e8a13f437a864d0ad6256c1de8e2d032603b42c4801b0361029e0008a851356272401c8aab0032195c02d8aa700ea277c07e8421046a0f2c13080cb099a06ac5018911014e29d44fb806f0bd216ea0d5c5991619032e34085d3094a22bc5868ab30d82280c4968e1880eb1f040008a8514ca26b44d589c900722aac00c805b109618945778201041e25b44bc8973114225ec46488fd0fca1f9c7a58bbf0e7e18f4733884d00ea2a742e980cb13ee0e4465488af14f605fe4888a7481972f7c3988a3480eb20e42b5821d052a330a024c0011392288402480cb197201d2065c03900022aac00c846f0d3a292453a86d31ea226b415782b11fca2bda03ac04900022abc4e48a21135a0064014846f02fe2a7409a8bf50ba625141f5859f06d204045768469019606043288c4700e905fe0008aa7155e012451f87cd1392288401c8019005206ac0ee817f12220d0a0eeca3f0f9a000455781ab154e272454289ab00722aac00c865700b627dc17187d50c1a07743f38987130a232446e8a670a621e6a0eec9f71392277c11a8aa7150a26ac32b863d078e338446089fd125e08c20d5c001154e272453289ab0032016c01c884b15de0774107896d12e627dc4bd89310fca1f9c7a5873f19861a0436084ab00af1c643494049800228845c18001139228844d680391556006401485750092119c2328aed00ae1a745248a750da617a47cf8af711ee38cc08084bb0a0a148432a8ce080af) (ReplayFast.packedGroup 6 0x2e740ac83c909d9040e01487ab00b60cb43408657000200e455587c1150a26ac5328049099e01643608149147e040c45f88c1127224bc56c8dcd0762031465d8df50c2a2394467880f098230a2081c6c10f56016c34080291b6236f423c8d79020625b46fa81b082070124267800113562a1440c88d30982247c3d587c1116624e44bd828f0d4e318c39f828b0c9a040c2ff8404807b01242e7858f00022a4c01c8aab0aba26b421c843f088a111c51f8a39015e2a9c01e89f70102336413e84ec807b1a043d580010f822a144d58049099e00a41fb86c1026e09fc1058aef01d218944b689791272232441388691b62120440e81af119e00f42608161058e1a9a057c4c71bf61b4c7d184f109f224fc25a802a80eb00045578039150a26ac0148a9d1aaa16e402d811f147211140908075057602bc01d814480eb195c08f80011aaa016c0148a39088a0cb44ef846f13ee016403a8a03147e10cc39481dc828b28fc1dc8ba11c02228432588bf044902be0148121088a000454289ab16c202bc4b688a1028a083c35083b6823f00046aa805b00722aac0248029028e05344fb815b03560cb44ef8caf02b2047c50184331429047e51f80011aaa016c014832d009200e455586e1153a15ac3e08a85135629942378b61066e0dd44b6897912e60e04459897b119223f4631847b1af2191c1c68819023e21747a98191154e0f040db4159935a05642108b9d0796028c7058c69033238e41f180de835700046aa805b00522a742dc87c1028e10e421f83e9147e04540f881db082210844ef414d8002355402d865700722aac0248029029a0cb402c8149147e01d60008d5500b600a41968a9d0ad61f0454289ab14ca01d445f88c112f62b646e78c63018a2ed46fa864711ca06ac258868d1b9a203a03ac0011aaa016c54e856b005216e43e08a85135629946d88dbd08f635e403a838d0d02072430a8623039e2c7a0a4ca0313be15744d68ba709b6043c4b182390756031c2cc8061127d047e2b585b9080a37cc1818ebf1b3d01d60008d5500b62a7401c87c1150a26ac5328049099e00a46d88dbd08f635e440c882108ee247c4a68075018a37d408f40758b7225b44b9890512f623f431d8075023605241df880f09622cf20e7cdf50e7e3b920e4ccd312b60efc75f41b18f82000454289ab14ca00a4062811e829b00046aa805b153a15ac01485b90f8201242678439087e11242238a3f11a209fc1bd813716c209ac4b68979120a23244468db1090211dc31d8115029a0fba054c1210b7a190c0e740018f3a06c43d0879f0001028605481b2800300a40508a171436288c7df8000809307240248a20839f320461186871cbd01263d2804883931e7402440a1828e028450d4155806a0f2a0a8c6fd0829045e3e08add08f611e4101821506ea20f440c891b00ba19345ed40d39a363d2c1c8405d8e3e1c34475404982a20124069805d02a201245518aaf022e28fc21f829502531f04014815515b9045e0ef805c81a728e43d78019052901760a88aaf00922a8c4fb8a750f822a144d58a651ad60a52024c151022e28fc0698657052a0aec0a88aaf087e1f0453a8a851356299401480390b8a12a46ec8e07025228e41f987af00ba064c1018215039220c45df87190e1222fc58f897b1e9601220e4c7af007210fc3e081cf009225b45b080c51bea0e44409834f123619342f14193877210fc3e08e7d08f61c64433405d8f5e0fcc2e284a91c0e376401c843f024201740d580af1af208a2094c1511442054401c8aab0576064c0e487ab025107260c9858f02a205545578a75005217142548dd913be381c01c8aab057610fc54289ab028e07246bc847b08f208541b881cf154e0aa436a8251157214ec76841cf80721f0434086bf12220e447a58b091df507263e08a8514ca00a445f88c1118625ec56c885718c62d840628df51406204c13c843312360f2c32680e11aed064e0a88155155e29d401485c5095237644ef8e0700722aac15d843f150a26ac5328147153a35542b58f890c1a06ac6bc847b08f207f410a837103262a9c28782a90daa2ae40f88d390a7601cc05a81c8832700e43e086bf122212fc1c88743069e064a0d5c56b0f8222fc46088b312f62b2456c8dcf18c61f9459e8b610c960394075849682ab00e455582bb00b628843d58d5502532a9c28782a90daa094409d839d115e0bca069c117147e05445578a75150a26ac532802913ee28840698a391fbe0fc43d786cd07ee10fc2e284a900fe11c470387190e120b02069c3cd02a23f7c0a88117147e10fc557802907ee01645018a7500aa1b3432b87c1150a26ac53285c50a5a12a44ef8e070866144c459897b02aa06ac2c780d303fa080c10a81cf0f1a1e2c2018f89030a04a430681cb01c2384a0e7c7c118c61f9432689191236233c41e84c50e82087c40940d387ee11ec74b88c102522b645fd8403018a37d406983bf158d06ae01483f702a229d42e28aaf150a1b3425489ab14ca381c289897b0aea015421f87c1028e2a746aa85f30ad6318c3f28f890c7a192c3068623035607f433b853f09c6237c46b88c9125e2b646de8bb1023d06ae21f847b1d2e232420541558b8a12a470380550d9a0fdc3e087ab122a3d2c63187190e12232c48b838d08f63a5c464840b03ca193208bc15114ea)) (q (ReplayFast.packedGroup 6 0xe342f04531871a3bc223bc38d08ed14be1c68bba8a5b0e346b04525871a307a284c38d0a11148e1c68b588a170e342854503871a140a290c38d133114661c68c8e8a2b0e345a54513871a2dca288c38d11c1108e1c68b5281470e340514089871a108c28e8527011e065c0dc8c1f19aa0d2455f830d0112028a287c6451ae2197a27ec5cb0b4d05263708561029104fe09f85ac89d71e4c3cc8c2c8723186c36484a90e1e3ae41c84361883228fa0adc69d02b502be34e80ae866f1a7419b41938d3a064a00ec01d06c10cee19d836081df1a7407744e793ba0d82270cf1706c1137e47b836089bb3c041b044d996360d8226bcc1306c1134e34e8f86881b10341b044cd9f460d82265c54b06c1131e7db83608977255c1b044b992aa0d8225bc69d1b4512d62d7836089671f2c1b044ad9d360d82253cb9506c112966488360893f2ee41b0449799de0d82240cd2706c111fe6fe836088fb3bd41b0447b9a860d8223cce1706c111de5e0836088e337ec1b0446998d60d82233cafb06c111965b18360855b0ab41b042b185620d82153c2a706c10a8e1518360855f0abc1b04451898e0d82224c74906c1111e3a3836085530aa41b044458d3a1b9a220c6d506c110fe36c8360887b1b6c1b0443b8d3a1ba221bc6d706c110ce3698360882f1a7445e42b78d3a0ada15ac69d05690ae634e82b888171ae41b043f38d660d821f8c6b106c10fbe35a8360878f1abc1b043bf8d3a13321d5c69d0ea10e9634e86e4873b1a74265439995720d821cac6d106c10e4625485c10c3629fc4858582871b263c3d089ac8253185409442e380aa339a06dc0db05c50e2e2548e4a87131f1c5c2438780de04d41bb8b471f650e062a7837b87161d921bcc643120a25ec2cb8c111edd05d67d98175168d0dde2eb8c8686eb125424783a716a50d864ff8a1c836f107410582371de22d4c0db420b891e12541d98b52802300440e5415b8ac202743708783152e056a0dacef104160c340da834486b31f1430887d086a31c5c520434f88aa1be210bc7cd164107fe3a2894d0c82191429a88e30c3e198410b881881af062406b411d823a07fc0b2434d841206ca0dbc39f091906be30e8b5e8347125424784631911006647e8018815f0fa40228cd91912122c12188e719ca2f2c2078665034602bc18c8505035e06dc1a4434381e6328219bc00f025a34ba199c93104e10cb62018af10fa50ca644783048213023c08442718e1e1b24349411b8b2e165408d827085cb085c028866101660b92171c609111100c6018852509750b6e09785ac853f0a7c11842d3892a123411e8b5285a31f342018bab030e062452d42c79e223c52160c4dd1edd0a7e38d8b4c853b05b406c8e34802712dc259801285171c7419585190d350a163e68db684ff18943e8897701d2208c2c542538d0212a43668c07179909463e3882a840715ac1018d3710a902a636384408033249400c40758c361ebc3e086430ad602a40908e2912c2115c22a8217121e241c41c88ab1592377c0758074847308347e442299c861f5a112c7c30e121f4210fcac915b233c210cc6430b35085622e8d4883c3114c20181e10fcd084e38d8872841f0c4c4be83448417108c778830d1e9d080e0748c7c83cb114420083550fc9078e282850d0e5d04ae002800f02560a14079817a83bf10cc6e9400b847e3ecc00541dd83b2078a0edc7210011073e21d8c4b15b6360a0e4c31b0116028a0dbc4730e5506c638d8a04835f17d47b241ab85a210da0c9c5ab105e16c20bfc0e91931056e2b08bea82b314ac52e41578c321de20a6c63d1c01052603684f4828b1a042a34137874629ca094c56d0b09047e14383a2822f07643a541038496393429840759d7e38b403a884481a71b04118826b194624da057c609164501fe1f98213147101d63c4825307b9016e31e896080b30efc4d74049853e097a01ec039093a1a5c762869280531b84014403b943a131c50c40398c2a2982014c06f16d100662de8b028003000451087a5000228843d3800115262abc0148039154600643d78a3900763efc09483f713ed00ee000801900522a8c30d85c304321f043ef4039800228840008a9300722aac024855d155e00a403a858f0b9e00f402d8a3907e60cb44ef805913ee01fc501803b04f210cc51f8e0f015e2a9c2638dfd17862972057c3b9000227dc01c8aab14060e9402486e100520fcc19687af0f822a145328681015e22fc4608515114222cc56c8dcd0c2a188c22686f2815f0ee401483f30f82000454289ab177e11ec6bc821501a60e444c3834d1172100203fc7af00520fcc01c87c100022a144d58a65095a2d8419b8375040608541c6896d12f225cc40c897b119223f44a687e5022e13f430a856d0e8a1a044ad83bb1c5a3afc09b40598052000451c83f3065a1ebc01c87c1150a26ac532846f00b202bc51f84d300fe031465d8df502fe18541bb83870972064a057c9df140610cc14e405b807a01242e7858f00022a4c01c8aab0aba00a40578aa70f561a0402d832d13be040c4fb86e1023e28fc0a28a0304f20e9421982f307960a84657414580b61f040008a85135629940148b61066e0dd44b6897912e622cc4bd88c911fa318c23d8117071a18542b685ff12b607246f983c102ae202c09bc4b11731047e4fb89ad0842) (ReplayFast.packedGroup 6 0x1b6a00ac0f50029201633d86790aba17ca401c0fd091e12540e5880183e614423ffc5db0aba19fa282c5050aae19ec3fec1fb0ca91fe6197867a8fe72ccc665477b8aba1dea32fc3af09150e6e1cd854e816302c432f4421850e0f5472a83f287b31834210435d964a02c6058865c840f146437382410bd6124c10380a306ba0f9a1a9c6e90482124a0b7c6e503461fcc117854b0919059e1d781670dd212320b3c6e90fe50036213838304f21ad41508b5b02de04c400640ad82ca02b40b3430785522fc2063c0c70f0a14ac04b419f8c32067c051425595b2089449787f70e3213fc38f877911261fe412a8289060e0d4c1ec42e181da12c417083b08ff3203c24e826507760a2441d47f7844a361c3e8878f0d260ec425587788fc3108c24846b18a32327429a46718dd219c21bbc6e91c35002e1bb813500162d22301c0f3025a1ac2210c42118d90b4639c8d5b0eba18f429f867483b3108c2074189845e194425040838cf21474250401b92f622cc3e0871304d60dfc3658e031c463d2469d8dd51b0e0a2c34d8e270f2e1e540558d6900360764743808305a2062430b87e10c051fce28c8243034506260c4818b0ef11fa6246848f045e152a0f6c349068202dc0f6436581fa2fba0f6c1ed06c90d9e1b383448fcf1414286872a8fbf114464a467d8b9e19d2309c6130ef9107e22d841f06ea123433e85248fbb08bc12180a28f970a4402a82e3015228ac134837306fa1c1a338c5630ce2178a2cac42d0b290d961b280a28de31b8437847c38bce174426441df846e077a103c09b040d1e6e09a8241030201ac28c8bf48c13182432946f38aba0cba27ec429047614b2015c55d0866173c228832f0de619fc27c8c9300550cbe3748243045e0cba009c45109fa10cc009478d84860ecc24847878e660f1a056c0ad04411dfe0008a508d8f0eac3c046338d8e18ca0ffc6c703fd01d6363807485a31b1c168477d8d8e202201ec6c700790176363805c8ef31b1c56341bd8d8e06f224ec6c70939116636384588d8b1b1c362438f8d8e0e3a3b2c6c71a3d1d863638acc81071b1c041428f8d8e0a3a3acc6c71ad5088636382208eaf1b1c52c47518d8e36223a5c6c7163d1d26363897089ff1b1c27f47478d8e204a3a2c6c711951d0636388ea8e6b1b1c40c47318d8e20f2396c6c71071026636380988e471b1c412471f8d8e239238ec6c710411c5e3638d028e231b1c52f470d8d8e25a2383c6c718610ad63638ace84b3096415a47019af615ac28b8cc28c23090c28c4541934a0f7451e89b88623184429641a5821e150424584630a32022c19f83110e56141429381a48df3123c24a84630a4906960d281cc8deb09d415088e70c1614642a5806d05e11bce22885cf09e11b1e3638a848b3b04542ce40138aba176c327845108fe004c27842f585460bd2378c55d0f091b1e3d08a12865f028c28884490f050cb659982410cfd04363d8832e80eb043403a41e58f8e0cb20f0c7cd03c907663e681e083af07640eb42e38d8e0b8a1a7c7af069d1b563d786f084331eb410c467d83da1b5216dc5d705b50a163d78284842f1ebc10b400b813a002a32bc657100117be32b85ee8beb195c2fa42458cae091231ac6570c6917c632b85f08acb195c2b246538cae194a31bc6570c6d128633e84a08cef19dc250467b8cf6128233cc679094119d633a84a08cff19fc250423f847e1282121c243094108b611684a0845f08bc250464f8c9e1282315c62b094118a631484a08483090425045d38ba612822e7c5cf094119be33784a08ce319c425045638ac61282333c6670941157e2af84a08abb157425046518ca21282334c6690941198e33184a08aaf155c25046318c621282317c62f094108d611a84a08dd31ffc250466d8cda12822efc5df094117ae2f584a08dcf1ff425045d18ba2128211dc23b09411b963fb84a08bb7176c25046db88a20fba2f3c5e709410076227801c862b106c18a447988f2003c09f41738a9e0a940b98b46873317a41cc46d991fe1e3c56582708b1312a42c4879504e11b5e1d0842709191b560f583e88da724e4277421588360852368c4511cdd00460cc80108d731b8478f46b784ea0a8c2208ef68d6b001c00783cb0f4e042a128c3b904a10b3e11e82ce8d670d747b046b187be14641f446af855231a4353c51909ad081e09882c6810f15ac04382068d430fd44f0469d8c4a0a7a34bc625149e05fa346c6251e391a1e1358c9a8c231844115c22b0a210b6e22882da8b97172c232463380b20b42316c0690301187e26483ee8c33108c20846118a5a1234230854e8bd3135c03485188bc7146424945e1890e0fb42a5454d8a9a283a2e4c131014510de4bd85d5183210dc25245bb854e028a060c48f06ba07ac06080a28b5f349461b8aa08b3716e431d431586ea0b4c115852480930c540244599801e0c3c0878a528473190c11c438d863a1cb20d1c38d03450e1e1c6838682eb0e340ba4375871a0dd22cac38d1a9506de1c681b684170e3410541b5871a06d2057c38d015d002e1c6800a841f0e341074013871a004a01bc38d006d0b4e1c682d283930e340e444ed871a13b2239c38d08e5164e1c68b1289bb0e3426e454f871a3eca263c38d098d13961c684e48a970e346444541871a314229dc38d193d10c61c684308a6b))) (q (q (ReplayFast.packedGroup 6 0x1cac32b85270ced04de3a98ae90692277c2178485155e3ddc53e84a0823f0c1c51f82a907ce1f3421c809d0ea6044c21e8d391aaa0e0c25d87330e9a1bfc37d811f155e3ddc7728ac2823f0e843d1842f068a05bc045854882270e841548b6d05ee30241f3851900da187a088c9f7155611041548a210c1614bc17988af18121dfc22086af0992119a01ac0350305040e4fb80150efd03c62e9859e81df062c0c3874a80d31e5c3c78402808f0ffc3c98404802b01a40778047142201a40778047002a180c55d40ef802a0e6403783870dc61e7c2f683bf1081025e28c83e318d22422034c2bb002a047c3018a20808f011c09a8b4700d22d6c2a7818102f6176423a4047802a0aec077812d023e03bc098804702ea05dc078839909a617ac2f285b3022a005413080970a3e03fe25f863b151226ca078c54b0ff6164c1f18492812f03bc0968015200a2862023c5f9008e08f4289404781de04c42a584cf002a0e640c18033008e1464051848b02262d141e28137074a239c0788110808f00540c1803301de04c42a5812d099e0e6409b8047127e0e945bc4047820604dc00a818301c203bc1308399028e025c07f843102b6011c3218a9a812f03bc098854b002a00cc09684cf022209e413a8503012d044600a803301de04b43cf811082b726fc79a8a9e812f159404b8c84826f3adc00a80ef025a0aec08fc8af1441040e0c180ef0262152c096811307c60bdc08181670dd21b7c2b18b8b0cfe071466e4103802a00cc07080ef025a133c1308399028e0e94373879f03461e84088879d038a19e431e8047808e3cd454d81031521011e02381031529044e00a81310a9609841cc837906a61b943738aab1e6a2aba077cb470a9e01a40c08b470a9e01a40bd80e1073203bc54e81130bbe2a4c09b811f07c904de0778a9d0226177c5498b470a9e01a40bd80e1073204dc0b88aaa826f14641d68015168e153c034817b0066059c3748671190a0ce40e0815a822703bc5a3854f00d205ec267858d0bdd03be2d980690bca03bc2f54069802a0ba4034851907c903be5a3854f073205ec07080ef075e1b7c3d08f2705ee0a1c1d18a1881df0e64077851f151503be5ad8399099e005401980f101de187426980e1022612fc3218e4e81e33f3407890148227005401989130c06286200ac39902e60b3c14382a1073600540c0817b01c2044c09b814b05da3f3454e8ffd13b217ac285856712750bb61cd8173002a0604089814b026e05ec07085b3059e0a8414383991f621ac42ec85d317ea28fc3d584c715563e9c21c8d290e721b0c4ef897f1306187456488750a6d052e595890114e904de0b9839b002a05ec16782a1075e0be436f8474822705cc1cd801502f603840c082cf050e0e6408981370bd6052c1d18a7482b7025c2948504829700540b9839b0302044c2f58812802b0b3c0b9801500d20bb42f1413780de2ccc0c04113873200540b981a3022604dc5b7814b09260ebc555414b8a32120c0ad8aaa826f044c2c7839b059e0a1c00a817303460e640a583ed0a32120c03483df03020be407085ef0dbe04dc79343ed87360fa20a5c14b059d0e6e16782a5002a0e6a167c01502e6068c404854b09060fb20a5c0150f3e05cc15282a102960b3c031817b073704c41f18bc701450b3e0898173002a2aac49f812d075e0f7c2f14113802a0e64089879f16de26fc0a08a6c822705cc00a82cf0926044c28c42cf82e6152c09880150346120c1f282ed02f63bfc5a7858f02960b3c2f74173873605ca1bcc6ab09250b3e03781750926152c0988b4f0bd1044e1cc89bf14ea01bc00a823d075a2f1c17883e30302050459840158226178414382a1054a0b3c1cc80150dd21b9c37284c71f4a2abc5558f3113bd005600a87a51659005608985e1050e0a8415282cf0a9e1724316839908de00545578d2502823aa200ac3990226178414382a1054a0b3c2a785c90c5a1ec43e084dd002a1344263401581c211bc3fd80151bf216d42b585af06f223e226ec1130bc20a1c15082a5059e153c2e4862d0c860e643a989bf1ab6195c4c1887509ba01bc79086ab9dfe152a316c39908de2a747e687f10eaa1b9c4ec8a9f0c4214022e4c1350c5a1ac2167c54f059e17240be45e18bc20bc42fcc0690a27146428942198dd22aaa089c21900de044c2f082f08227086459583990bda2ccc03781750b660a1c15285f9022a04c42398113155517e615085e982f611d67f28a20843316cc1cc839d0bd2086421c851908b6121c0348a3f05e20be415083e30f7a3e9c1ef89df01c2052c26387cd0c3a17bc23a8aaf043e334c4bf86a288eb1fd41d242198bd20e645fa86ab050e0fa408a813102ee152c17c87bd14ea16cc2a582f90f7a2a7425f84751282237410c44758a960be43de8475153917a61cc85eb0ba61ba42ef86e514ea2a745558a93155e12fc3e086c30e7217a435582871b1617e2355c5e107ca05dc17845e9873210e428c84870d5601a4781450b89de2a6a26ec4ef14e5131e0a58a92843f189410f4399855213741cc85e905e10e662f484dd07320aa423b809d098e180c13a827d17c2142a263c4c7087e2882285c50b0e9a12ea409c5df152515266cb8fa113be29d451f8a93153a1f34321861d0a922c9a404c2f102e601a42f1422d847e08b405140f58546) (ReplayFast.packedGroup 6 0x278c50f81ab1e4e0a443dc81128077284401d813d1bc505063e8862513a104f650f803b0dc6278c3ce87b71e4e288c3548539022216544e8862502b500ee3ce8a23143e1efc79386e70c361c3c3e087d112da05040638a19007611942d38481027a143432941418282306450c41db8ff6395a07fc7a11e4e000450581ab0f3a133c2e28117073a1b9c2d385ad0f7e1944327813b088a1f04288825309260f9c0d88667096e0dac1558e450f02257c07f872703b5094e37384a90f3a1e7c23085190fba158c33f860d060e29e42ca8703158a1b1a067c439136a015479385c50d9a12a426781ab141a26341e683f50f5e033c340839d0eb6094c50c826d053204fc2d680c9022a28d44518ac9125e015a067c439136a3c9c0d58a0d131a0e5413e8299019e0db41b483f08533045c2e8427d87ea01542e286cd0952133c506898d143213242b5812107de384c14380eb01ca0edc4518ac9125e160c311803c819f0f3421c80550b8a1b3415d84a908f212f45c880cf014a3b4c05140cf91aa235c4508ac9125e2fec13a87570b0e1e5c067805683271f042e0861b04d6084a08bc1ab0f822834793898d022e1d644f1411783561f047938391143e1fec2e0861b0952133c3cf846f131a0ebc641827d032626d400185f1079a12cc35886810d7e1eac05283070b2a274410680e91292376447c8903053224e441382f1022e1162183cf1d0221064e3cf81ab1e4e0e4450f87fb1906133c13e85f1000626d43e086df0b82186c2548a07197625bc4b68973114625fc47e894913a206dc5048217003a2e8431e811503250a663e088f911fa25ec4b989250fca1f4433087330e063db213ec1ab1e4e0e4450f86df0ff63eac4f54229891e125465e81f706be028a059c70f0f8e11bc15d86810d7a02cc42d896d12ea24e44bd889f0e721eac3f28d69014e114c0d142018dce08a2059c6bd0d021c3c3e3873902e208040a781771c3a26341ab844f08a6099c059827d05310be63208e6085e30d6c42742ef89663d0a176c00d14710bae3e6801c85a318f408a84b4859f0d8c20742a98c422d7a152c6f30ffd093e1dc828503c22eac37b824f065107d60fa8608854308943e887190e8109f643d871c84eb1e542b7805780ae00f2095c54b05de04aa0d1c75f03461d72139c63d0ced095e1de88068473130468b42298476125210dc51109210716374848f038a1232060c0c1091907ae0f580a2838b08bc28841c18dd21bc20d2c6e9047618bc3ff41a381660e3a0b3c2af08661b6a07ac43d01e9056e79a82bd0a01044e148870f0d961f0429e8501127224f4306894f13020b42088c21b1405031e2b585b50c8611ea00dceb312da25e44b988991262006a05fc07d00f602de1dc8632815f10e422783610915017e02f84030bfa1804114405f916e22cc435896d0bf61f5a006c9f7017e04443bf800d054a288402f87dd015e098413c82e905d609f4089815b1e6a124c0d18aab0a3210a42b180c6815f1dfc4fb800d00be28841508287017e040c4e487a5155e02dc54e80af147e07040b381a483831e9455780b7153a1ac404d87a71526109c2148a0313be37244b9893102ee1c6c5558c0509da29d205bc7a5155e1f043d38a930b7215ac05b842911a2277a05bc7a5155e1f043d38a9302ce0f2c7bb86970fd5017e510805f201d02063d3900c80bf33a40578a3f0f9a28844fb877f0d62029405f87ab001a0a841438103139226ac532805f04c209e44578a03019233945b086810e3610e44b6897312f6095c4988d6d18c61f9434c86410e861cfc38e874b095e203a02fc6b101361e9c549861b197625b44bd805f127e020421c8d4718c62aac31e84ed073a26ea02fc61b197625dc493897311fa25b44bd89391166170c3e680a51356299402f8ac103821aec07087eb19a62b9c0d787990f2a35f40f090010d4902be51089f70efe1ac400682a5022202fc081845b083214ec67287a70f4a122c45780b7015d07064b988fd12f221a42e18c4313be03a41068d6683631ba43ee8492834b2aac0bbca811d6505d67978a78801b003451041738b7a08e20b8c7ef071105be0f1865482b71ba479a8aaa81ff124c246823b086900360068fde812f16e438d8a8c801b040c4e489f70efe00344578c09153a16e413080bf0f560f9c1f58519022a03fc53a8c69012e2aac79a8113955e10ac0b7400d8efe27dc088810313920bcc3d282f10d762abc3e0800d0f4e2a4c08983831886280c4ef83e7023e14640368a7482271e9c65780270216302469c40bb8c7a1282006c77f13ee044405f8103000e0bc43d282f313921bd403980bb016a003450181130852277c5018a75155e1f0435d811f1fbd04de1068f231cfd047e2e2868c822729d43d28aaf0d6a39443d383a50dd206c4549400d801e1e94213800d1ca20d243b981a482231dfc05f89f719722abc1d78aab06e214e205fc77f13ee044405f8a7482230aa421e84d708c614642a58c66817f3df408189c9152617144fb8111017e280c1838a3f14421f3408980e101d2277c65c8c4313222aba089ca21022624c44b98eb30355044e25486c90e263c1c47e87a512e62e0205fc6a70ea6044c21e8a7507420aa44e4809d175e0fac1f3811f181224fc5c5827310be02ec05a80bf04be1d3420585a50b4604dc19a8c970fb6)) (q (ReplayFast.packedGroup 6 0x16c4ef8a21000229440d5815913921b6c54e8081034b1574196415985321f040008a51012e2a4c0b982a480b728840008a51085206ac0ac86db00b50566119880280b72a743e7831d000229444e48121036e056451f844f17420b04454823b034a201446e805b152505662148619082a0ecc2b082370f0a07340f186fd02b106de0008a51030a06e40db8a3e83731f041dc844f17421d3c201401d94421b3453a86cb15560b2c35d8291049a277c0d5800114a210a430682870f821c6c00e8439089e28fc0dc86e90fa225b4482897b0822065c2888b4113920a64161c7af0c8616f470f8733084106e60008a51085210440dc81970435007638d860d0f5e0b24161801d147d0b263e0800114a21ba43e8896d12f63dbc3f28a9d0e6611441f942c3800206dc528401d98a625b43e0801c8573111c52e424d8c1a299416482c3007e0ae451f844f19722abc38d824d18a50ae615c8a21000229440d386cb15561ba43fa87a70c6d0ae651086cd14ea1b2c55586bb05220a1c7ef8a210002294420c86db153a0ae42ae832f04150afe09085b911f6329a15cc4d103550a6636d8a9c84e3106c11d862b033a07340458618849b25b44bc88b3113202fc195420582421ed416682cb051a00fc2de82050c7e3ccc3a5424b8b7227e2116c2910da508065bc82b880071e8400141b18b6a27ca0bac5030a1218d20b7c22d0941002e09a83e9001601ac28c411780062882086c3b9089e2eaa07fc55f0ced033e7a080b10e5902ce3e6844f13c22bf43f640878c361f4201dc7af08ae1d443b08eba800706ac7938003142200ec2ea89eb0bcd000e04389b503563c9c0008a0b099e045c37380cf13c602cc50f8c830dbe0ebc00182990f86286407f89d102fe23e4450810d05de11a41f7812103620a1c21c83b6821b24142b585c51c62043450340ff9e4e000450580cf13c6045c37380b3143e320c14c8a190ad6021c00183af136a171426781ab131a069c272823b0402282424989cf08721c6c07f8a0705de04344968c0481ff15ac2e284a90f820ee461185471c02228c3238ac91dd2093412540b3819e278c0008a0b022e1b9c7938087136a171425484cf03561f044c6870f04fe27442728a0901660bbc21f87bf05321f0c50c83ef04a6048414388a30cb1033e0008a0b022e1b9c7938087136a171425481ab0f822634366805501fe1eec14c87c31432365c0ba860d0c4a274411d80cf143e094c49d88d712fe306c27183c70a7e1ccc57f867a819f045c0008a0b03563c9c0ba862513a208ec30a86230c1a03fc14c8a190f761b9c04389b50f3a28344c681b7141209c424a8493085a033c50384630ce219ec0b7878484e31b3425483710752044438d826b0d3624dc49a889910460c94125830305fe044e075811282eb000450580ff0532286408b87c30f76021c4da80550d9a1b9c79385c5095206ac3e08a0d131a09d413682c70a7e221446b8a1f172212fc1f7828702ea0dc41d482df04d6044207fc087136a015436682bb0002282c08b86e71e4e17140d58a0d131a1efc138827504da14fc42a88d7172212f415f8a19031216b408a82c7143e14441ca80ff140e171c0678edb02d10b1e25487c10e1e29fc3e88795066625ca15fcf27010e26d42e281ab0f8215ac25f839514fe287a136c6cd0b8a12a4564892f17f609b213ac0550d9a171425483cf09c6235c564892f17f609d2138c0550d9a17142548a0d131a1834311862513a208ec33f853f09c6235c564892f17f609d46cc803c84db09d42c141178002045c50540878002282c1368117010d09b650885ed0075094e254856b159224bc1258583007209c4126c0eb01ca188c24e420787520442043c5eb010d050602a86c90b8a2e442a684e28187106c0884087807606ac793808704da287c1c882f0810f030c043803b099e045c00a82070f7e1aec79381ab0f8205041ce844518060ecc50c83530b6e094a0a0c1ab0f8200544f1803b022e1efc35d8f27141a26341ca840d049a287c50c8a09060e006c31281110b2a2742043c03b099e281c0d58f270952000450581170dce09043df86bb010e287c3878141087e278c3e0824d14120cd445289310d361a1c0888bd9058e045432c82bf17410cd63878241065326044b987af089e318c3e8863d0c1a19e2126c9e3143e1c3c120831502221a1c498897312a61f441a8860d0a7e19fa0a0ca1f0e1e133c2228c05126225cc3e0870f0dce05040598a08828313940a040878002282c01d81170dce1efc79381ab19060e544f18087062a06dc08889d10f821a72043ca070dce1efc1ca8c8313c60a443d986810076133c1ce86bb095228344c68a090f8e0ee40438a190b5a045422786591146229c45a892f108a373443a8bab0d2626cc1d8856d0ab61bdc126870c810f1ecc04343078b6e15ac25485830db229fa178c6e7018509b63fd80c283b71cb4136880a807700ec061c001141500d627c851b09ee030c01a403b9422076c01d427d8c9616e43808ebf0e59056e4058750827b186c564892f15b233fc1ac87f6822703943bc403b8076281c50f846f1422044c59786e70f821ebc09e8de30f3e285c30d870f0fa225b421b80c7143104f6089846f165e1f043738a1f0e723c9c30d870f0fa225b44bd8c191c3e2862089c7bf1bc6284401d8a070dc6) (ReplayFast.packedGroup 6 0x6d60da811086cb12b4088435f86ea0442044c0890221083e1078110842b085408841e3863a078a1aec31d15a50d6e18e8eee83930724088435998fe0442014c0290221054e0a9811086af2c3408843538b420442087c10f02210d261c18110868f338c0884345971e04421a0ce1b02210cfe34f8110867b149408843398a42044219ac31d18e90cce4b28110865b2b94088432396ba0442190cb3702210c6e5aa81108117022c0884319872e0442189c31302210c3e19e8110861b0c74397408f811e0442185c30f02210c1e1d0811085030c741404095863a0252178c31d07690bbe18e831885c70c6c08842df868e0442166c34502210246048811085970d0408842c98e420442161c727022109de13b811084f309e408842c1874e044215fc42d02210a9621381108533116c5f88b7508320302134c61b159224bc6608f4c83bb01446c840a98522015417187cb015228ac1348a3506fa0dcc40781dd0e390a0e0728c5684f70fec088424f968613ba126c30d022108b619f811084471f246d742118f8e0ee41488bdf1146229c45a8ad9103e10043eb832306420b720c0c18101b2060a102c24103d30ddc08841d781320e4a0dcc73511e906de116892c832b11441f78497050e1ccc4ea416f86fe394a0b4c519091905861dc882a82b31574219832e824b10cc24b40c595b22b242558c7b01890426428805c81f3158403584fa81ef15740b740e38e6221bc11140d594ea002e0058a9c811b25ec450864508ae371c36a81d703d102060908ebf0a6501c675f88cc807f0ea420d8490803b1574599832f034a181425040058006001200bc44f0fd900160028a20802310e4227848d083628fa002c0110d962aac0008a51003a04443668a75059a0b2c35d8291050e0aec00b803f00e22724002829880e3386c2a7844907e100160028a3f0f9a113c1dc800114a2109c1d487af079a051c61188a5130202041f987330fda18f4321855d065e1284248867b0bb632f4736807109e902063d784bd00b63f7a01fc2910d760b2c16686cb15561b3453a801d0022005c0888287161a28fc22783b9000229443d7803f127e097c36d830b153a1e9c1f78a93097a016c4e4854f1c35016e2b58121184616e452a403f947e0ee42138a2d13920a640908c23115223743d383ef152612f42cd403398de24fa00bc1110002294418a89c9095a0ea400b855d0f0a1c943938aaf14ba09c44ef87a7152600ac31280e9057e2a7200bc1110002294418a89c9084e0ea43d78287007e005c24886db03fa2a7432185bd024205a442988a1120a25ec2cb8e5f0f220b0a00bc1110002294418a89c90752108c2b087850e4a038c55740118d962aac0008a51003a04441d486cd14ea1ebc35d8291050e00fc15d86e90fea2abc02d84ad083600cc4ef8a21002e00442fb864114ba02bc24587a718c6108c549897f011a15b456489971a62272200bc00114a21fd455786e9075212243d38a930002294453280d501022722008c6cb1556000452886e90fea2abc14382910d761ebc3668a75003a044402d8a210022106c3e083a914ca0a3401f80af09160b2421187090e32005c0528d070fc5038e53287a71526020603a829880670004528841b095a0ea4087808101c603b452e819d01ee24fc04783490066071a07bc41b1c72186422f845d15d21774394828281db106c1d4809117ce03b414180f71f8d03b61d4841b17ce0244087893f006e00cc2aa8089038d038e0008a510022106c25687f5155e1c0c39382c914ba10e4779408188360ea4040401188361fd455786e907521834310861b13be2a4c0088081836a14c4244876906dd004608780f90212004449f401792fe2b6400e81110002294402d841b0d962aac3fa8aaf0f821ba41d487af14ca0a2401f87030d121a443848719010221141de87791442005c1fd893f01c6277c26d81b507b232ea071c97f159218843d3827b1525035620d80ed0915020636586cd003a016c34486910002294455587f5155e1c2438c80810522299438f88cf09861d144c388ab022212b437483a90f5e0b2c01f879907b610e43a880d51442038c4e480af01db08542a740e384221c7c4c288dd130e209c16682cb040a3ccc0b085c301c615ca06ac70312fe2b64088800114a2106c4ef81b51442136c7798cbb14ba18345f6408192fe00045288aab0fea2abc3e081110f5e29941488289051a00fc08a83d507a6211406a8779002e03b44ef810f127e020451040ed81aa0454532871f130a249c4bf8ac90002294455587f5155e1f043748a750c42049454e857308ca03b42d9858a824b1ebc3218591024a0d74367408193be136c5c9405b800229443658aab0fea2abc3e086e9003a04443668a750f5e299416586bb05220a241468287147e0ee422780811442016c30682c90d121c2438c815911c61d041428863112a261c4bf8305115622e44228409174203546e8415987721ebc3208217130e25fc4558845174215c42b68115153a172c5494081889e1ebc625896d116625ec127405b800229442138a3f0dd20ea4148828713be1b6c54e8deb1392292c07e823306ca0fc423e8b0d067a072c22481950391007614382910d760b2c3668a7514421b2c555801d00b6000452886e90fea2abc38d87c10db62a743d38a930c361f44063896c80b7)))) (q (q (q (ReplayFast.packedGroup 6 0xc52880451392045c004820f0d962aac3608f7b152626ac53282cf0d7606ac312822b147e00942288a9d09a205642ae81e91666069400e84a104d61c6c62982c5191625e40e981f906e221a444c817d064a340407082fd05fe038c15a40258002000c52886cb155601144e48117045628fc36082cf1ef61aec0128a3908ee158411e806b0766265c01884f4804b0014004820f1ef6000c549800114a21b2c55581ab0c4a045c4d58a65089e00941a0826b0e36314c4b68979114222cc44c89a5017e0b5c19540258012083c7bd82cf0006000452886c10d962aac02289c90356045c54989ab14ca1aec0ac854f1cfe1344012897901a20a92012c39f091a11241b483f28013000c0008a51001210a408b4009800601144e482bb0d962aac3608f7b1526000452882cf0d7600241d387f5155e133c08b84d114962a740a5845109be139a004c009000601144e4800114a208cc3658aab06220b4c0308025092a20042474061840e1252012c233022e03f411481c7004a0d6a004c003008a27240008a5105761b2c55586c11ef62a4c16786bb07fa10740048117083a292c0d5820b0f821c6c0ff87d112da031c54e8451093e139a022c2bb00061b2c55586c1000229441678f7b022e042420c809f03561f3c0228365012209c40ce80610c3102461038faf14ba06d40764061834e136c0878419046e077c196809100c205d2022c0030002294415d86cb155606ac3e086bb1ef60b3c3608109008a28e41fa87af022e1064549871b02d62a7401581ff0fa225b4450897b032905ae51c84191356299403a820a813f000c15d86bb00023dec16786c10d962aac084804514720fd404f8a5080571ba401541558d223d3448188fd104e24946c786130551049e10685c301d209fc78684a310aa248c0b58f5d0551027e1078a39022e10640a38a930416080c54e845102aa027c22e8126813f10641058127013a027c1cf82450915055669584e70795049e15986da808b045c528841915260efc22d8b7517e207fc15882af024e083c10680e900322a742288045184215840308fbb02aa13d2093ca5108b6106429d8b9d0a21042608b82bb00061b2c55586c11ef62a4c0008a5113560b3c26786bb147e04240ff8127147233a40c8820f085206e429682d5087214642318461090e15840e48a9d1ede25fc4c28ac911ba249c6f641c9885206e4296845108fe059c6578c431f76125c140876903910b561f3848b07d20ac41d980450c1d06e6298823708c207aa0c8c5c30f9a312c6158dd9041a03a44b689790f321e2c34884ab162a22cc4bd8869123a19140dc412780063dec54986cb021207fc2e18a3f0d8200141fa89a5114622a44528ac915b2249c4c08127032107fe30d81aa8323045c2c5869118662e0a093cad9159222d422783b90f5e170c3e689ab14ca03a407580e5024e21142bc81ab18c635b4142822503220d540ff41278f2a1a14341868b102e1d942c14109947e1f3408b80030d962aac3608f7b1526000452889ab14ca0b3c26786e902b22ad40158aaf1aaa2a742b58109147200141dc844f07ea016c2a3812700e3130c3428070824f16e42b581470a82151c4518ac90661042637484fd03d2025c10740d18772113c3e087af000a22ac45c8899134a0f8405f840307ea0b5416b818b01a2061c1958109024d0f4e0a580f3025e32a40fa80de879f173c32784a0878b1f5c5de89e0877f1ba4296861103890ed673f820e859f000c3668a74832b065436d8439059d0eb620c820a8753106424742ef8802100c182818b05dd0e9e00186e90efd0e9600187850f0210ec22443a38c9e19f20f5c3e707d20ac40f543a18ca22f121cdc24109290e6625584b10e910e5e341870b0d2903be200840305fa03ba150c0030efd06463e083b9089e36d42d4819110c60a8202ec7c7116e25cc20084030fae0bf40c5818700b90e5607080fd17fa083a199c00313ed0cc63ca868b0b0d084e30d8212863f052c4bd84a485df13fc4494235846a083a164c31f0c8a0cc20f3c4510f0d068e0f381a2858b19fc69984a085070cfc162423b8476083e00189de807f1ba43ee803e84171ba410581c48263106422d8bf116ea11dc46382b1055e04c4207823d0cca0bbc19c415381c216041e582611ead040621e806f01ea0b6c29140638202018c0c140a98dd20692044c05507ea0a0c05440098006272451f8233021e054c7d28091127e023c0e3819d01120024164820e812306641ac81c701160244211833314b9054e0878fa518da054a1c9c70f10b624cc6a9438f925e2b245fd828300790a4e149883e870f19fc33d864f0be50afe11d82bf03a10bde0c8885d0e590b4e1d98237197a124202ec73500b9082e2118243041506e60d980ab0aa607840dc422b883208aa109c5c1042508ae11582d30766108a115c48f04560b4a100c20105ed039e2b780e70b09006600c8ca685bf09ec05c82de870712f45c84039895201542e2888511162b24497826d17f62f8c01c8d871b82188c1418778863b1c3c34b4141895205020bbc27b147d044615e8176807f00fc088401180220442019c033022103b6076811084e309c4088412b863a04aa1b3c3670221077e0ef8110862b0c54088437d883e04420f6c1ed02210de6516811086ef166408843758df204421b7c6d70221) (ReplayFast.packedGroup 6 0x25b44ba893912f6227c39d8d5b0346346a0d3c5bf18b5060e2e280551b8a2fca07dc13106b1019603280fb030506964b68bb48343115422b8827015905c622781708217069c0854093834e024a0cfc1c7041d06760e6820e8337072c10741998c62083a0cbc62b041d0646113820e8117022c107417b8386083a047c08f041d03ee07d820e820f041c1074177837e083a0bac237041d05be119820e82db10a410740fd81fa083a0b5c19d041d05660dd820e826b065c10741338336083a098c199041d02262e2808880730fd401c40cf8a1e033a040c7b5010104b63e3832882373fdc08d408d8f5e0232056cd450159029e053828e825716dc129405f8f8a017a091c12b060d044622a89da821f1ba43fc40b38f5602ca02dc7b500b501a63e0831c805718740344013802600aa084c6cb02dd03de59980f6820b170c0d741038f420a6a010c279004104061d781c081e714540f640f181860d7a076c7a109b5038e0018fae81931e841ab407f80fe0322003c7a1000d034617386b2819335cc52840c5800629d2060c003135502d60018a6481630f9c06083e880d722bc1e5406981d208340d940539c861f4a022c3af0dd20e6a01ac6e90f1900ce0f082f7080500a61dc80bf069a18ca010c2a5060e08b200fca9d01ea114421e8fe500de2cac2658efd006a04042dd8e92803b1d8416e400b88a213ca003c06b0f4a2abc003801f1556002c51c801d01e60f2c13082791e7606dc4fb401d8f4a2abc1bc87a71526002c51c80070f66007c55589ab14ca0d5c49f83530796092410780e11eee189435e86810fb225b44b9893911fa24c43778f370b121a4c01086c504a228fc1858377068e007420a81a11e1611aa00ec0b106ee0c1c3f3827a800f1f3c0038fe5003e2aac0058a390efe0a941a48379079627dc49f8f7704c21e9c549801d147e0c5410a819f0cae1f04018829714e900763e380c90d9626ac532839310b60a5c3c487950d0a1a0c4b6897314ea22cc482893105b60f5c34d8a9d102e0e6446984c3003a06142ff859d01bd00761dc8069080e112c571400780d61dfc13b83cb01c200743d28aaf06a6083c00f8029147e1f1c3d38a930c4a3ddc3eb897311fa2aac498858914ea25b44598007001628e40198a83153a052c232816d0266122c785846c80670d4c120848b197a043417d831a803b1e94557827706a6083c00f8029147e1f1c3d38a930c4a3ddc3eb897311fa2aac498858914ea25d444f896d11662284124800b06e200cc12f8287054627dc36583d7003a2ccc0008a511c4e0dc40058a391356299419e83a1153a196408687050e7a048c571401d94ea1f1c00e8a8314a22a740a5833d02661192019c27706a6083c3d28aaf003e00a451f87c70f4e2a4c3128f770fae25b4459800b14720bec086402984ee1e94003800f0ec60c2c01982ad06ee10540d087e705be028a00fc00b1472007c3d28277155e0d4c107804501c20414549800114a2081410387af0f8200a435b89f700a628fc115827b0ee61da438183c7010e25b44b980c711fa2a741ca845114e9014e3e089ab14ca312c268875912da2a740a58a7512f610cc25240298f8208140058a390f5e081c3128277049226ac340805314ea00a44fb8009052202c451f83b91896256c4b68973127224c41d8849a81630c2c10a82b704bd014e3128bf711fe23f45658973180a312c3818176808b007c13b806b0795007e3bf8045005227dc2678fe50ea6002c51c89ab14ca0a94102820706f20f2c004893f04c21ebc3d287a701922abc54987c103fe014c54e895d0c8615ac04f8bad022a037c0c280b11242248c450897b07a22f5456482691e8a095400f8584816315ac32187c103621974058897f15b2031442182250ef9027e4828af5124226040d840538b1e0f4a022cfe5001628e44d58a6514ea000452882a5040a081c1a48379079627dc49f82610f5e0b3c3d287a7155e2a4c3e084a903fe170436e824711ae248c4bf87090e32143c0d88a9d025e037c0fa85b1097a2e44029804b02f607f42a7842506961d2a005c09f147e32e4557804501fa3f94107810515261894070810313562994005877f040a00245558f771d6625b44b9897b11fa24c42c486ef14ea2ccc3cd8a9d1aaa35a404884b908ee10e40528c630446330a048ceb312e624c429c81111e6d002e65c8aaf008a3f940828a930016138409a860e801732e4557804501220414549877f0f561344005409f83aa116c3bf4091808a04145498a75072a23f44b98cb9155e03f41da406b854a1dfa022c0450efd00c6599803080c3074410740458f4e2a4c0228cb9155e040c23b82a5058208f41e58495067209841ab8a3f025a037c1a180090f8e110c025806b016a16cc53a8061153a03c430d86dd03ea235c1c185b080c329d42d98a930b1e15ac2f782050cda0afc5558fdb041d011608182bb0efe0a941e5833706ad00c6035823f030500963da83b910d5007651c8a6f039d002635d80011ef60b3c0018a5115261b2c3608aab008a2724004820f022e00741d387f50c3a2abc0128a3f026228e43d787c1099e1f54268896d063e2a72012c0030d962aac0008a51003a1fd455783a7022e0024107804513921b047bd8a93059e133c62584d112da2a740a588a112f6137c51c8005042e0b4432c401d8002)) (q (ReplayFast.packedGroup 6 0x24c4493850f19fe008c35b84410fd60f2c1308247042611a42518a75092e11443998149050a028c51f4023800605b43d38a93075e0034176871b0d02301453a86e100460164457813108221864036815c80b31b840b6800307963bdc62787eb04ba0762019c495091a05d421140238f5e1f0438d8a3f0772113c0f2805f00b200cc406826f096203ac026807900450056663800118be045c0018ab51f221f0400a82ed1e8e002471187891fbe064c06a4015802a2ad47c880030002317c08b80c1016a031c7ef86210f821f544b989310e36000c004826b0d36128c1cb8c4112f22264680829f12da22cc0c984d1095629d40a58a9d012a10cc24b8451147e13c43b7822a818f000c08b8fdf0006045c0008c5f06662ad47c880150c421f043ea896d018e1adc7f287af12e623f438d80c1016a15d4268801f018a170410984a914c6039c130826f0f320f2c0db8360818f0ebc38d80031fbe000c2688a05153a052c53a86e100de1ae45bc88af1fca3eb200ac0030002317c08b816d02de03f41e5826103561c6c3e0801520061e9c5498087032625b44b98a75126208c421980c7153a053422884e6802b1f0438d8003057600541d787a70cbe0bb40578a93010e084c4b68a7512f61b840378b8702ba007a06ac4d101a9012e53e8a75041a188407485c316ee05fc764858b0a7e2a7431e84a308a2129c02584f4833b05b4102404b822a012a0aecb9b040105362eb84de81df053454e40db8116067406d806081af03a431285c5095237da02ec71b07721f1c074862500ba1f5c47e896d12f225dc45980d710d210042018df105fe0c0c17e82b501de1cb40d484ab1016162c137815d102907a65498a7503a63842095c6cb153a16e44d5814714ea17cc02a84a90256241c46b896109c618f40f4420b8f42001c4e441d18aba0744378420581fa0f2a101c23501fa1fca0fcc3b70f2e001470c41f588660fc20f6c26b05ba220c44288a1125e3e2c70c41e98a7e12820efc2cf071603120eacad90fb1015e4978ac90f2a15bc1d8805683a301fc33a4135826a152a0e7c0e10335071e2e78654837f0dd430881be838b19ec03f8780822304440eb4163826a08ec10d404b8096058a0c8c4330329028e30c8135014505a61ba819102ea0cf40b441c38a56024a0dfc48d091e0c643ee4139859a0b2c017809281a701fc1c640cb95561b2453a40b7889e02dc25780ee812b113c077407f80061dfc0208095022d010608b8ab500062abc374807f0a4e071c0208139019607844fb81bf14720a440e180e30c72034c11d816d1b19070e381860d0c0e078c1a287c103a1032e09c81c703c2010400181bf1336032a0dfc527156a07341df81e30c7205b2065c60d0e06071c0f08333075a000c21c8041156a032c1028aaf0f82156451c8a3f07f21a82065c3ad038e0784020807f156a000c30680ca8273071c0f080410c1a2ad4001862913ee3e4407187c1053d032e0df8a38812b1ba404a81cf040a149c0ef8ab503c5025609c8041000619cc0e987030c1a2ad40018aaf14ea1f0478d40418dd2149c55a87a7012a07143ba80410a1a18e40f940418a4e000c52e87a7019602540e28ab50a4e0c3410281d30c1a000c03f84410d7618140cb81c3155e010c0208499097a15644fb8a750b6203a41368055022a150a0e9c0031a9e1562021c003155e29944d5855913ee29d413684a900aa010a0e1cab50a4e0c3410287a70386032a04ac7a70dd2071c2938ab50aba10cc3c182070026078c31c816d012906e600181b8838b075437487a70196071c293860d156a000c0e98783065e081c28881e30c7205b40e281fb094216cc55787c113ee29d41678f1c83a71ba43d38527156a1ddc33781f303a60d020eac7a70dd2071c2938ab5075e07cc3c186390cde1434186834083a30f1451f41c7956a071c29386fb0619073615283be838f071c0e882a0838f000c1b6877f054a071203fc07f039a149c0e3811683a31f740f441c780061bec3b3876d156a071c179836b0ed60eac3bf832f03d901fe0018a21156a149c0e8807f05420c3410241c7861a09e203fc1d103aa07342938ab5000601fc37483af03ea1f743378783038e0c341b4836e83eb2ad40f6c30d03d107460ea81cd0a4e2ad4001850d03da288403f86e9075e07440f9c23b02da12520f6c527039a143408b82a103bf2ad40ef804483c31b842ae86e9165101fe03f89c883bf07440b641d5839a0aec001800c83a7078c31c41cd80061dfc1d381cd022e073e0e780f7848205b40e28495073e03dc28841cf8a4e2ad40e781d18f4e18e20e7cab503c6001a0e6cab5000607342ac8a2113ee0fdc1fa8a5114720efc0f182a4839b000c2938ab51ef618e44e481cb800628844fb800307ee0fd45288a39039305b41df41c78dc20c341a48179064102560e283bf075a00d437480cb0a4e1c0c3068ab5000608ec24a8341075e0e7c28881f301ee02540e080e1155e2a743e08ca4812b0f2c0cf802f012903de0fd80f701fa17341e541c38e06000c0dd41c180062a742dc8558837f2abc51f821113ed00d604e809b08da00d20ddcaaf153a15643e08696837329944d58a7513ee09d42ac41b7889e22cc4bd81e1021a016414283031016251a0dac16f09290676045819c836318f408a84a6835f10cc3bd41a38e72) (ReplayFast.packedGroup 6 0x1f04004885b12f221a44b688b312e6113c014805d017e09bc258804d1035007e21e8241166601bc0318181127e382c17a40178f5e1f04004885b12da25ec3408569029e346c12b826704de0e140ad401585da27dc5498ce90f820024005885b12ee249c4b988fd12f2209c4d58a650e26134400a843d0096045c00f89c8801f16e42b58c231c02016c2a388a30c8e130c3418ac9119a145c3a2400b80063dec4d58a650002317c00b823b035600243a9811702da00cc15d86a9003628fc018800f1df20a645f8845b16ea0abc158848b0fd60bc405c80bd0796157c030819f06ba00dc336800b03e1003e0008c5f002e2a4c08b8033057606ac53289ab0012006c51f803113921b2c1bf826b0d5205b411d87c1099e1c4c0078a9d07ea011439e873700720f2c017896d12f225cc482888d11fa25840ee826304f900e609083f50f5e26ac53287c101c21fac124804912da25e44b98905111a23f44b081dd04f900c65998030801f0f3408b81ab14ca26ac0048033003628fc365837f0d520aec0008c5f02da005c2e7803113920fd401c800e806305b411d80fd00ca00c41e5828104b60762022c0090d960dfc084804512b22234131400f8b9e114409f840b001e04c419a8414805f04843d78009003609ac35482bb0f821c4c38a87d10c1a1854030802f05020924022873d0e6e044c0244045824216e40048109008a253c4828080809316e41bf87150fa218543a28741119a20d444a84c3061218ec125890f00a2013c44c8326808b1ebc00486cb06fe1c4c0848d510342256201cc2bb050e0d8c65681ec8067000462f811702da005c11d81ab00121d4c4fb82ed001a080c4e48033087a00e451f8041008a01ac09880df02861042022c7eb07920a8c19d8049062e1d32020c43d0b9e114436886db07960ba442040398f5e00243e08389089e25b4450897b0fca1ccc1f88497050e2a7409086588067000462f816d00121f040b88a3f006625ec68d8439015e04d4208403380121c4c0d2401780063dec004875303561f3c32b89ab14ca1f040008c5f0e262a4c30d808712da25cc4ba897712f624c444f8927022e005c13586cb06a2006c69d8e191b0e0e0408483970a8a28fc3ca873d1a0e318c21c80331392170c7568ebf019d00ce0b783a8802f000462f811702da002438981ab0f822a4c0438977124e25cc47e896d12f624143a987cf0cae26ac53289f705da003400a843d002e27246f68a9d08a203d43f583cb07de125c068873300660a1451f40178002317c4fb816d02de03f40ce81b5024601aa00ac7af12ea227c4b9893112da25ec49c80090f821c4c39c86810d7a3cec6ad873b0ebe1d7417c82c88013331c08b80031fbe005c062800903561f0438d80d7022e00540d587c100120a8400b80c5028e15d40e980450952030405a86e900061c6c0e4823b0082072c7a3900304d60b3c02a869b007226a4515892d126e24d40ee8373120a209c46d84e3172214fc03c858f12c217cc05d4079898a283c4668ebf0305011606080b50e361afc602868d125a24dc0e480411142209c4468f470112400a00bc003052a00542ae82a10dd200240a3800303561f0438d87cf022e011431281bb0fae004c2e7818912da1eac14f851112f60ccc17681d103c218f41d68733002e28fa022c0150aba0a840048147000606ac08b81c9047605b47a387af0082400c0e580450866004c54e81c1024201e4087863d12c2243c4838827115624bc5d08a3f00fa07e41ed407d84761ba4237843908aa115c0b181cf015901e600a82a10dd2000c0d587cf01a606640cb82b9035d011613580150aba0a8437481ab0e361f3c56b8bcf0e660dc43c08491038a01fc0f181fb038e19fa020c6e9075e07ca004c2a10006045c4e48fdf002a045c374804101ee000c0d59003001209ac1158a3f018202d43e0871b0c4a314c14f8c4112da25e44b988b3113224c46808dd50d36128c25480b714ea3d1c599843301f211da020c11700063f7c00a8041018a045c022816d000606ac12087c10e3612a43128c5312e624c460286b700f62a742db807880f73f942e9817d00c604bc49f40418152010408040798ad6298a02fc7cd02c101664bd88a1042e06c45d04023879a064200ac11701ba00542ac8117000606ac01180591fbe18843e0829f16c225dc4938973126223f40018173153a083438d85750b8603a457c8ec903d21e5431e843308a23864253812705b2045409b40598006045c1768fdf0f5e06ac0118b6112ee249c4b988fd12f221a44b6897b12ea188400a8559041a1f0438d80c1016a170c0748af901ae00ac082842519fe143c27581570f2a01f403d85530efa23c4476880f0e46099c18082928047000c08b8fdf00460aec08b800118be05b40d587c10e36000c00a8559010e064c4b6897312ee29d448288fd1262249c1188ded08662a7422880591e8e13343f583cb07de0a041588fbb0ac214d202cc003004606ac0c98a750e361f040438973126208c447e80150ab225b44828977124e37b454e84330b86045c0008c5f03fe33fc4bd88a104d6091c25882bb02da0f341fa87af032a1ebc06080b5147e0ee40db4023822e000462f816d03561f0438d8003002a156406080b506660bb43d387af152607fc2e1808700ea25b44bc897312ee2a74459897b11fa))) (q (q (ReplayFast.packedGroup 6 0x1ebc53289c90002317c009823b002e173c496894f0cfe04b41eb853f114a0dec3ab4043877201040d587c10cd6377436582bb0f5e26ac53289c91ef6000462f8013047629d4375812b095217142c782c70c2a010c0a0844d1146011e564892f00ae06f2021cddd05d62352020c9f70002317c009823b0012273c1838494806b15ac0a24013800600d40d580131472045c01fc00118be116c4e486250f821f3c00480c306fa073400d8f7717e21a5c1438a9d0a0200ba01ac003022e272407480350356004c0008c5f0012010401f80470dd201fc07180430aba0e8c0e08a9d02fe048447c8903120a209c4b081650c7a07f433d4043807e002400981ab006a2724020804701c601fc7bd800118be1ba407489ab14ca0aec31287cf0372074c1678a75008614fc26a826d070e21547734047939203a43d786250f821f3c0008c5f0012030c06e80690fa22a744b6897312f623f4498858914ea173c0258151068a1cac22e85270fba012201fc013035600d44e4804101d21ebc31287c10002317c004803f00361a5c3e88a9d12da25e44b9893912f621a447e89310a7a16240238a750b9e114402583450092198c2d3404b927214f41e68b0708c9012621c842318c6157c139403f802606ac01a89c90082000462f800901860124103803f0aba00c43c0878512761aec219892f0d021a5413082cb049a0c4c1d5403f8002317c0048207139203a44d58a65006a0aec0d586250f9e004c0dc81d3059e29d4021853f09aa12a41368785074a162c4518855087600fc47f8d8f023a069c21c8acb141e1a4c1468f8a809303a43d786250f821f3c7bd800118be002406180dd00d21f4454e896d12f225cc49c897b10d223f4498853d0b1229d42e7804700921f7c31c851d0106062431e833d1966318a024c5cf018619e433f86510abe0cf43f040478002317c00480c303fa08bc3ee833d08ba09341a282cd030a01dc0d640418f9e000462f83ad1eed00d60d580130006009e1e686250f823dec0008c5f0012030c4fb89c9060e03a408b8215075a00a43ee8cc70d2e1f440578a9d12da25cc4bd88fd1262346c2c4804114e9004e08b8a3f0356189402387cd1ef6000462f80090f42082c15280130d2e1f5c06b8a9d12da29d42e780171472073406e81bf012211c401780c90912121c28c83cb0abe042c01388ba802f2284004820b0d420162009c009041603a43d089ab14ca000462f82a5147e06ac31287cf008e1c0c38787090e323ddc00d8207077e00d451c87af0092214c4328883002622dc452893d17ca2e844d28031002e001414481d31b42363c383401380121e841058a650002317c15283bf1472012447c817f153a189407488651be224b41dc844f040e006c3e6810d08060bec0c582cb02721d1c13085571236077c3c0864d00261ccc05940498772113c3d787cd001222844598be5134a0a2417740478356045c31287cd0002317c00487a10416400c13c82a505da0c1c01487d701ae25b453a88a111662694086828705f60c8401082cb00ce01b40e140298002317c00487030e1e006c0144045856211240fa403995c213ba01bc287049e0a8a019c03700120b0424584390446318c0528d690f8200cc17786490782076c62040378c4e185c019cd6900120294160848b0872088c3568741030e22541828046806315743c087850e66156c219402f867e090c0f5402984f20c1c152836f01e6125200fc80b1022233411c83c280371b9c10c40179be2075c10480a0802b0f741db83bd0075004619980030002317c004830703561f043e7800b14ca26ac54982ed001a272403a8a9d002e1d4c3878391002a195c0438a7512da11444bd8117054a0d24070849500223ab414e86a2802f26ac5328a93001627240d582ed00ea2a742e187af0c36000462f8009060e1f0466380170882045c152834904f21adc77b83230fd60a9c013820d0216036400d85f502f216ac0578770803711cc62381ef03f6122a00bc9ab14ca2a4c00589c903560bb403a8a9d001a000462f8009002e133c1ce85f5022e39bc1a44017998e2a4c00589c90b8606ac30d800d05da000462f8009060e1f0453a86e1022e0a941a482791dee0c8c0708c4f082e019c01082cb0e06038c16180871e1a024c4b9897f02ee05640bd88fd015e196a00ac6810f82002438786bd0346021a005c009000f001c08b400980063dec0058a7500122a4c0d587c1002a09ac14b40158012002c53a8a9303561f0408b83910ea6032c4d58a650002317c38989f705da00543468625023e16dc5da8297002e272454e896d12e60984120807b116623f449882a30b12097c07082fb079604341b04015835600240058a7515261f0408b84a90ea6032c0008c5f0e2605b400a89c90b8a378474f4015822e26440ce400b822e1e847bd8ce90f820024005885b12ea227c4b9893112f222644b689ab14ca133c3898a93002a09ac1bf86cb0036380c68083d71b0e0424192828b072e1cf418488911126203c479809909fe063c5ea8550802b002c6748a930f82002442d896d12f626ac532800118be27dc176800d0f5e005408b8017087a007c4e48097153a173c07a8451005228fc20c802f087200c42a58651096a125c5838335082500c60008c5f083210e43f480af0cd2169a017c7c103ce1f92014c0e90c4a) (ReplayFast.packedGroup 6 0x552007c0070f821f3c7bb8015010d0016003800b1392170c4d58a65001a186c3e087cf0aea00244e784d10eb21f5454e896d12ee24e44bd8927000a003c0108a2102d2008c07087eb00360094052801c801f001400489cf0f9e001c32b8168800b001c30d87c10faa25b44bd88a114ca00344d5875914ea134454e8009139e002c4e482bb14720fd400a8001000a1b0400b40018ea6001c30d87c10faa25e44b685c312ee249c00683f5011a1ebc4b988fd19fe209c4bd88a115b200040088cd31a0a162c3cc84b10eae003c22a803b04ca1c1a008c753000e186c3e087d512f225b42e18977124e00341fa808d0f5e25cc47e8cff126225ec49c88a115b21d6426882bb000203ac008800f14f2361c347857b00a6017c00f8012802b001c4bc896d001627242e18977124e00341fa861b011a1ebc4b988fd19fe25d444f8931114226ac53287cf15563ddc365834f07ae0e046c387610e0e0052012c5190a6a0aac1f340238012081c4e78007079603246048ce502760da422d85190912037c0458061026618d4071850705c5008600489cf0016272400682bb000e1f0416786c1022e00943f583cb004603244bf898515922b6446e89271bda021c54e8703004100960b384d88047045c00686c1059e00244e783cb00460324071830f008a04cc6228175033d008e0048207139e001c00589c90b86003415d861b0f820f2c0648021153a1eb4321809f1ede30445d64021840e273c6048ce506d2096422d8519024a11fc0458366803b2a743a989ab14ca001c53a81670d021eac28780a70e7e1d0c367401b800e1f0438c8ed8802f1ebc00489cf134a004e0118a3e8023039407587af000e170c006861b0f82000428780110d0a09941dd800f108a24bc655401181ca03ac38c8709000e170c30d87c11d7e1de432080ce801f221445183f50f5e001c00482e502220072006c5750022001e7bd80cd000606ac005800118be00243e0800705da27dc006830714420a94014834904f2038400780270c4a28fc3eb896d12f222cc434810d05f6008416580770a5600b40d9809303fa027404d846d0915003e00389f70012002c0068a2104f2000462f8349054a0c1c17687c10476040c0f981070fd602bc2458a3f003600dc785832105e611b404d81f703f601cc623843d153a1a04694856b004a2602003c7c10f9e002c4e489ab14ca001c0008c5f00120fd45108a39054a07340df8aab1eee1b2c007862501d200fc34b87d1147e2a744b6897912e622cc49c897b10d223f4498803905c2361c377802f0a321224052803310661e2c0af8c2a801f001c00589c907ea28e4510800118be002400b80350061001e00480070006000462f80130012003c00b8116801f003c51c82ed0356004c0208117006328fc4e487c10f9e000462f823b0012273c0e68aab1eee06fc3e881d512e6241c4a888fd126200f40218a75006206640cb866d0cc6297437680470b722a7422885a6808f23f4498804314ea1b2c6c383d7135629940048cff1bc2205c2558741025215b407083cb04c203246a984710f122a74323811a808717147084041801e28e417681ab0026045c01ac60d147e27243e7800118be08ec00489cf039a2aac7bb86cb006a23e4496894f02a600f40188a7509521714783403d8d961ce479d875f06e20af42458439049d00d6004800118be0734555860d147e272401e803114ea171401a403d92f624e469484ef08720a1c1f340318476273c01e84d9006100f611d89cf005e173c28c80db01fd00d60008c5f0012073455586cb0f9e3ddc4e78a750952378410e40318fd601840cd808b0a320a0a007c1ab0f9e3dec004800118be004c00787a9002f08ec4e780ed008206640cb8a5d01f603241e5400f822e28fc1dc81ab0f9e000462f80310dd23ddc00d89ab14ca27243e080350d9637740218a75001e2a7400b885311f224b44a7896d1b0e0f5c3e887150c2a00f42be85770afe37043a38779123604645d088a3114a20dc4c0818d0c9a085a01ec00118be00c400d81ab07ae1b2c3e786e91eee361c1dc87c10cd626ac53289c90026011c07285810079011e3d787171b521c4411088a51302355a021c3b90f8219ac6ee844f0f5e171416386150086228c46b844d18460502021c5c509521b2c0234035947e0ee4227800118be00c400d83cd139206ac3e08013047600244e789f7060e0d2413c81070fd6122c785803708da0c84179809b03ee07ec03984e9087a00d454e40318002317c009823b001203c4018404180c2066c047813102d60ddc49f40319392000462f80130476002451f844f0772010c018807f01c601042ae867b079e03ba020ca3f0086002401880e300fe01040d58f7b0002317c009823b03a60e1c29f804a8087010c08b4031947e01040008c5f0012081c024855d00621e144a1843311562782024c00118be004c11d8009139e081c248804105760f340d581d3009614fc3c08785009210ec0cc8197057101267bd83870cf601243fe404b939229d402a84a9059e0aec4d58a650372138c31188df11ae209c1c740498002317c00482070cf60e94328846c808701044d58a65139206ac3e087cf01ba3ddc6ee8043099e003c54e8017009225b4575400f8772113c2b5800f00b601c42a340498356037402180410d961f3c7bb83b9089e)) (q (ReplayFast.packedGroup 2 0x186c000801b0b8626ac532800d0f821f3c0048aab0cae3ddc3658ead027a045c3c5856d124625fc152850f10ee02c47438d5e8003002c4e48007000a03a430d820d00322a744d58a65001a002451c83f51766045c53a82a5001e1d4c000800d000e2ecc074801b041a170c30d87c10d761b0422881270e12) (q (ReplayFast.packedGroup 1 0x29944d589c90b860014074801b00021d4c3ac87d5043e25e44b9892310d223f4082802b0b1602ac2a988f5106a12c4042400180162724003800501d2) (ReplayFast.packedGroup 0 0x7bd80cd0356000c150800b001a001c30d87c10012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2275482 : (runProg 6 (evenMask 217) (s2275482,get4 s2275482 0) p2275482).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1.H1 := by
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
  have Z35 := (m.sepC 1 (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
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
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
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
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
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
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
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
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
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
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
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
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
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
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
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
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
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
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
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
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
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
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3332 := (m.bitC 1 2 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3336 := (m.bitC 1 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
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
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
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
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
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
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h26 h30 h50 h60 h63 h64 h92 h122
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u114 := (R u50 Z2541 50)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u58 := (R u122 Z2946 122)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2275482 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z3311 u127 127),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z761,Z4009,Z761,Z761⟩,(R Z1469 u30 30),(R u37 Z2294 37)⟩,⟨⟨Z267,Z3506,Z267,Z267⟩,⟨(R Z913 u114 114),Z4123,(R Z913 u114 114),(R Z913 u114 114)⟩,(R (R Z1632 u30 30) u64 64),(R u57 (R u50 Z2490 50) 57)⟩,⟨⟨Z480,Z3713,Z480,Z480⟩,Z1030,(R u101 Z1889 101),(R (R Z2748 u113 113) u125 125)⟩,⟨⟨(R Z597 u92 92),Z3883,(R Z597 u92 92),(R Z597 u92 92)⟩,Z1196,Z2135,Z2909⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3336,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z782,(R (R Z4031 u26 26) u60 60),Z782,Z782⟩,Z1532,Z2345⟩,⟨⟨(R u71 Z331 71),Z3572,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z945,Z4149,Z945,Z945⟩,(R u101 (R u65 Z1698 65) 101),Z2613⟩,⟨⟨Z503,Z3758,Z503,Z503⟩,Z1080,(R u101 Z1936 101),Z2783⟩,⟨⟨Z641,Z3924,Z641,Z641⟩,Z1219,Z2203,(R u122 (R u121 Z2976 121) 122)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3390,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z803,Z4066,Z803,Z803⟩,Z1558,(R u63 Z2385 63)⟩,⟨⟨(R u71 Z368 71),Z3615,(R u71 Z368 71),(R u71 Z368 71)⟩,Z973,Z1787,(R u50 Z2651 50)⟩,⟨⟨Z541,Z3791,Z541,Z541⟩,Z1124,Z2022,(R u63 Z2821 63)⟩,⟨⟨Z695,Z3952,Z695,Z695⟩,(R u57 Z1254 57),Z2234,(R u63 (R u57 Z3106 57) 63)⟩⟩,⟨⟨⟨Z180,Z3446,Z180,Z180⟩,⟨Z864,Z4095,Z864,Z864⟩,Z1584,(R Z2461 u64 64)⟩,⟨⟨Z440,Z3661,Z440,Z440⟩,Z994,Z1843,Z2692⟩,⟨⟨Z567,Z3839,Z567,Z567⟩,(R u71 Z1165 71),Z2056,(R Z2883 u64 64)⟩,⟨⟨(R u7 Z720 7),Z3978,(R u7 Z720 7),(R u7 Z720 7)⟩,Z1367,Z2263,(R u63 Z3231 63)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3318,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z769,(R Z4018 u26 26),Z769,Z769⟩,Z1473,(R u101 Z2317 101)⟩,⟨⟨Z285,Z3512,Z285,Z285⟩,⟨Z919,Z4129,Z919,Z919⟩,Z1642,(R u50 Z2542 50)⟩,⟨⟨Z484,Z3719,Z484,Z484⟩,(R Z1049 u5 5),(R u101 Z1898 101),(R u50 Z2758 50)⟩,⟨⟨Z605,Z3899,Z605,Z605⟩,Z1200,(R Z2142 u58 58),(R u57 Z2920 57)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3341,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z788,Z4036,Z788,Z788⟩,Z1538,Z2356⟩,⟨⟨(R u7 Z337 7),Z3578,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z952,Z4160,Z952,Z952⟩,(R u50 Z1726 50),Z2619⟩,⟨⟨Z519,Z3763,Z519,Z519⟩,(R Z1100 u30 30),(R u101 Z1940 101),Z2799⟩,⟨⟨Z654,Z3932,Z654,Z654⟩,Z1223,(R Z2218 u105 105),(R u122 (R Z2998 u114 114) 122)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3417,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z811,Z4071,Z811,Z811⟩,(R u63 Z1563 63),(R u63 Z2398 63)⟩,⟨⟨Z387,Z3619,Z387,Z387⟩,Z977,Z1813,(R u50 Z2659 50)⟩,⟨⟨Z547,Z3823,Z547,Z547⟩,Z1128,Z2028,Z2839⟩,⟨⟨Z700,(R Z3957 u60 60),Z700,Z700⟩,(R u122 Z1334 122),(R Z2248 u60 60),(R u63 (R u57 Z3116 57) 63)⟩⟩,⟨⟨⟨Z184,Z3458,Z184,Z184⟩,⟨Z876,Z4099,Z876,Z876⟩,(R Z1603 u127 127),Z2471⟩,⟨⟨Z453,Z3668,Z453,Z453⟩,Z999,Z1852,(R Z2697 u114 114)⟩,⟨⟨Z571,Z3866,Z571,Z571⟩,(R u71 Z1172 71),Z2061,Z2887⟩,⟨⟨Z728,Z3985,Z728,Z728⟩,(R (R (R Z1390 u89 89) u92 92) u123 123),Z2267,(R (R u63 Z3235 63) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3323,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z773,(R Z4022 u26 26),Z773,Z773⟩,(R (R Z1496 u89 89) u125 125),Z2332⟩,⟨⟨Z293,Z3521,Z293,Z293⟩,⟨Z926,Z4136,Z926,Z926⟩,Z1656,(R u50 Z2553 50)⟩,⟨⟨Z491,Z3727,Z491,Z491⟩,Z1056,(R u37 Z1906 37),(R u50 Z2765 50)⟩,⟨⟨(R Z621 u5 5),Z3905,(R Z621 u5 5),(R Z621 u5 5)⟩,Z1205,Z2174,(R u57 Z2924 57)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3373,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z795,Z4042,Z795,Z795⟩,Z1542,Z2370⟩,⟨⟨(R u7 Z343 7),Z3586,(R u7 Z343 7),(R u7 Z343 7)⟩,Z961,(R u50 Z1732 50),(R (R Z2642 u113 113) u123 123)⟩,⟨⟨Z525,Z3778,Z525,Z525⟩,Z1107,(R u37 (R u7 Z1971 7) 37),(R Z2805 u114 114)⟩,⟨⟨(R Z677 u30 30),Z3940,(R Z677 u30 30),(R Z677 u30 30)⟩,Z1227,(R (R Z2222 u105 105) u123 123),(R u57 Z3013 57)⟩⟩,⟨⟨⟨Z158,Z3430,Z158,Z158⟩,⟨(R u1 Z825 1),(R Z4076 u60 60),(R u1 Z825 1),(R u1 Z825 1)⟩,(R u63 Z1568 63),Z2415⟩,⟨⟨(R u1 Z398 1),Z3647,(R u1 Z398 1),(R u1 Z398 1)⟩,Z982,Z1819,Z2678⟩,⟨⟨Z553,Z3827,Z553,Z553⟩,(R u7 Z1139 7),Z2033,(R Z2858 u127 127)⟩,⟨⟨Z704,(R Z3962 u26 26),Z704,Z704⟩,Z1347,Z2255,(R (R Z3179 u58 58) u64 64)⟩⟩,⟨⟨⟨Z188,Z3477,Z188,Z188⟩,⟨(R Z885 u26 26),Z4109,(R Z885 u26 26),(R Z885 u26 26)⟩,Z1611,Z2479⟩,⟨⟨Z467,Z3691,Z467,Z467⟩,(R Z1017 u92 92),Z1865,(R u37 Z2706 37)⟩,⟨⟨Z576,Z3875,Z576,Z576⟩,Z1182,(R u57 Z2076 57),Z2894⟩,⟨⟨(R u71 Z742 71),Z3991,(R u71 Z742 71),(R u71 Z742 71)⟩,Z1399,Z2271,Z3303⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3328,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z777,(R Z4026 u26 26),Z777,Z777⟩,Z1527,Z2340⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z3534,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,⟨Z938,Z4142,Z938,Z938⟩,(R u37 (R u1 Z1672 1) 37),(R (R u50 Z2566 50) u58 58)⟩,⟨⟨Z496,Z3753,Z496,Z496⟩,(R Z1072 u69 69),(R u37 Z1912 37),(R u50 Z2770 50)⟩,⟨⟨Z631,Z3916,Z631,Z631⟩,Z1212,Z2194,(R u57 Z2928 57)⟩⟩,⟨⟨⟨Z87,Z3384,Z87,Z87⟩,⟨Z799,(R Z4047 u60 60),Z799,Z799⟩,Z1553,Z2380⟩,⟨⟨(R u71 Z363 71),Z3596,(R u71 Z363 71),(R u71 Z363 71)⟩,Z969,(R Z1762 u114 114),(R (R Z2646 u113 113) u123 123)⟩,⟨⟨Z532,Z3784,Z532,Z532⟩,Z1119,(R u101 (R u71 Z1997 71) 101),(R u63 Z2811 63)⟩,⟨⟨Z682,Z3944,Z682,Z682⟩,(R u57 Z1248 57),Z2227,(R u122 Z3090 122)⟩⟩,⟨⟨⟨Z163,Z3437,Z163,Z163⟩,⟨(R u65 Z840 65),Z4086,(R u65 Z840 65),(R u65 Z840 65)⟩,Z1574,Z2440⟩,⟨⟨(R u65 Z415 65),Z3654,(R u65 Z415 65),(R u65 Z415 65)⟩,Z990,Z1836,Z2682⟩,⟨⟨Z560,Z3832,Z560,Z560⟩,(R u7 Z1148 7),Z2052,Z2869⟩,⟨⟨(R u7 Z713 7),Z3972,(R u7 Z713 7),(R u7 Z713 7)⟩,Z1363,Z2259,(R (R (R Z3184 u30 30) u58 58) u64 64)⟩⟩,⟨⟨⟨Z259,Z3500,Z259,Z259⟩,⟨Z901,Z4115,Z901,Z901⟩,(R (R Z1628 u30 30) u64 64),Z2484⟩,⟨⟨Z473,Z3707,Z473,Z473⟩,(R Z1022 u92 92),Z1869,Z2722⟩,⟨⟨Z583,Z3879,Z583,Z583⟩,Z1191,Z2124,Z2905⟩,⟨⟨(R u71 Z749 71),Z3997,(R u71 Z749 71),(R u71 Z749 71)⟩,(R (R Z1416 u26 26) u60 60),(R u37 Z2278 37),Z3307⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z3312 u127 127),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z764,(R Z4014 u60 60),Z764,Z764⟩,(R Z1470 u30 30),Z2299⟩,⟨⟨(R Z269 u5 5),Z3508,(R Z269 u5 5),(R Z269 u5 5)⟩,⟨(R Z914 u114 114),Z4124,(R Z914 u114 114),(R Z914 u114 114)⟩,Z1634,(R u57 (R u50 Z2493 50) 57)⟩,⟨⟨Z481,Z3715,Z481,Z481⟩,Z1032,(R u101 Z1890 101),Z2753⟩,⟨⟨(R Z598 u92 92),Z3884,(R Z598 u92 92),(R Z598 u92 92)⟩,Z1197,(R Z2138 u58 58),Z2910⟩⟩,⟨⟨⟨Z61,Z3337,Z61,Z61⟩,⟨Z783,(R Z4032 u26 26),Z783,Z783⟩,Z1534,Z2346⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3574,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨Z947,(R Z4150 u60 60),Z947,Z947⟩,Z1712,Z2615⟩,⟨⟨Z509,Z3759,Z509,Z509⟩,Z1083,(R u101 Z1937 101),Z2788⟩,⟨⟨(R Z647 u69 69),Z3926,(R Z647 u69 69),(R Z647 u69 69)⟩,Z1220,Z2205,(R u122 (R u121 Z2978 121) 122)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3401,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z804,Z4067,Z804,Z804⟩,Z1559,(R u63 Z2388 63)⟩,⟨⟨(R u71 Z369 71),Z3616,(R u71 Z369 71),(R u71 Z369 71)⟩,Z974,Z1788,Z2653⟩,⟨⟨Z544,Z3792,Z544,Z544⟩,Z1125,Z2023,(R u63 Z2824 63)⟩,⟨⟨Z696,Z3953,Z696,Z696⟩,(R Z1256 u26 26),Z2236,(R u57 Z3110 57)⟩⟩,⟨⟨⟨Z181,Z3449,Z181,Z181⟩,⟨Z865,Z4096,Z865,Z865⟩,Z1585,Z2464⟩,⟨⟨Z441,Z3663,Z441,Z441⟩,Z995,Z1844,Z2693⟩,⟨⟨Z568,Z3841,Z568,Z568⟩,(R u71 Z1167 71),Z2057,(R Z2884 u64 64)⟩,⟨⟨(R u7 Z722 7),(R Z3981 u26 26),(R u7 Z722 7),(R u7 Z722 7)⟩,Z1384,Z2264,(R (R u63 Z3232 63) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3319,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z770,(R Z4019 u26 26),Z770,Z770⟩,Z1487,(R (R Z2325 u105 105) u125 125)⟩,⟨⟨Z287,Z3514,Z287,Z287⟩,⟨Z921,Z4132,Z921,Z921⟩,(R Z1653 u92 92),(R u50 Z2544 50)⟩,⟨⟨Z488,Z3721,Z488,Z488⟩,Z1050,(R u101 Z1899 101),(R u50 Z2760 50)⟩,⟨⟨Z609,Z3900,Z609,Z609⟩,Z1201,(R Z2143 u58 58),(R u57 Z2921 57)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3351,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z790,Z4037,Z790,Z790⟩,Z1539,Z2359⟩,⟨⟨(R u7 Z338 7),Z3579,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z954,(R Z4162 u60 60),Z954,Z954⟩,(R u50 Z1729 50),Z2620⟩,⟨⟨Z520,Z3764,Z520,Z520⟩,(R Z1102 u30 30),(R u101 Z1941 101),(R Z2800 u114 114)⟩,⟨⟨Z663,(R Z3933 u60 60),Z663,Z663⟩,Z1224,(R (R Z2219 u105 105) u123 123),(R u63 (R u57 Z3010 57) 63)⟩⟩,⟨⟨⟨Z141,Z3424,Z141,Z141⟩,⟨(R u1 Z814 1),Z4072,(R u1 Z814 1),(R u1 Z814 1)⟩,Z1564,(R u63 Z2401 63)⟩,⟨⟨(R u1 Z389 1),Z3620,(R u1 Z389 1),(R u1 Z389 1)⟩,Z979,Z1814,(R u50 Z2660 50)⟩,⟨⟨Z549,Z3824,Z549,Z549⟩,Z1129,Z2029,(R Z2853 u127 127)⟩,⟨⟨Z701,Z3958,Z701,Z701⟩,(R (R Z1335 u89 89) u92 92),Z2251,(R u63 (R u57 Z3117 57) 63)⟩⟩,⟨⟨⟨Z185,Z3467,Z185,Z185⟩,⟨(R u50 Z877 50),Z4100,(R u50 Z877 50),(R u50 Z877 50)⟩,(R Z1604 u127 127),Z2472⟩,⟨⟨Z455,Z3670,Z455,Z455⟩,Z1000,Z1853,(R Z2699 u114 114)⟩,⟨⟨Z572,Z3868,Z572,Z572⟩,(R u71 Z1174 71),(R u57 Z2067 57),Z2888⟩,⟨⟨(R u71 Z736 71),Z3986,(R u71 Z736 71),(R u71 Z736 71)⟩,(R (R (R Z1391 u89 89) u92 92) u123 123),Z2268,(R (R u63 Z3236 63) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3324,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z774,(R Z4023 u26 26),Z774,Z774⟩,(R Z1497 u125 125),Z2333⟩,⟨⟨(R Z295 u69 69),Z3524,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z928,(R Z4137 u60 60),Z928,Z928⟩,(R Z1657 u92 92),(R (R u50 Z2562 50) u58 58)⟩,⟨⟨Z492,Z3733,Z492,Z492⟩,Z1058,(R u37 Z1907 37),(R u50 Z2766 50)⟩,⟨⟨(R Z625 u5 5),Z3906,(R Z625 u5 5),(R Z625 u5 5)⟩,Z1206,Z2188,(R u57 Z2925 57)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3375,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z796,Z4043,Z796,Z796⟩,Z1543,Z2373⟩,⟨⟨(R u7 Z344 7),Z3589,(R u7 Z344 7),(R u7 Z344 7)⟩,Z964,Z1749,(R Z2643 u113 113)⟩,⟨⟨Z526,Z3780,Z526,Z526⟩,Z1109,(R u37 (R u7 Z1973 7) 37),Z2806⟩,⟨⟨(R Z678 u30 30),Z3941,(R Z678 u30 30),(R Z678 u30 30)⟩,Z1228,Z2223,(R u57 Z3014 57)⟩⟩,⟨⟨⟨Z160,Z3432,Z160,Z160⟩,⟨(R u1 Z827 1),Z4077,(R u1 Z827 1),(R u1 Z827 1)⟩,(R u63 Z1569 63),(R Z2432 u127 127)⟩,⟨⟨(R u1 Z401 1),Z3651,(R u1 Z401 1),(R u1 Z401 1)⟩,Z984,Z1824,Z2679⟩,⟨⟨Z557,Z3828,Z557,Z557⟩,(R u7 Z1143 7),Z2034,Z2859⟩,⟨⟨Z705,Z3963,Z705,Z705⟩,Z1355,Z2256,(R (R (R Z3180 u30 30) u58 58) u64 64)⟩⟩,⟨⟨⟨Z189,Z3479,Z189,Z189⟩,⟨Z891,Z4110,Z891,Z891⟩,Z1612,Z2481⟩,⟨⟨Z469,Z3694,Z469,Z469⟩,(R Z1018 u92 92),Z1866,(R u37 Z2710 37)⟩,⟨⟨Z577,Z3876,Z577,Z577⟩,Z1183,Z2086,Z2896⟩,⟨⟨(R u71 Z745 71),Z3994,(R u71 Z745 71),(R u71 Z745 71)⟩,Z1400,Z2273,Z3304⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3332,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z778,(R Z4027 u26 26),Z778,Z778⟩,Z1528,Z2341⟩,⟨⟨(R u71 Z320 71),Z3545,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z940,Z4143,Z940,Z940⟩,(R u37 (R u1 Z1677 1) 37),(R (R u50 Z2567 50) u58 58)⟩,⟨⟨Z497,Z3754,Z497,Z497⟩,(R Z1075 u69 69),(R u101 Z1932 101),(R u50 Z2771 50)⟩,⟨⟨Z632,Z3920,Z632,Z632⟩,Z1213,Z2195,(R (R u57 Z2929 57) u58 58)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3385,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z800,Z4048,Z800,Z800⟩,Z1554,Z2381⟩,⟨⟨(R u71 Z365 71),Z3610,(R u71 Z365 71),(R u71 Z365 71)⟩,Z970,(R Z1763 u114 114),Z2647⟩,⟨⟨Z535,Z3786,Z535,Z535⟩,Z1120,(R u101 (R u71 Z1999 71) 101),Z2813⟩,⟨⟨Z683,Z3945,Z683,Z683⟩,(R u57 Z1250 57),Z2228,(R u122 Z3092 122)⟩⟩,⟨⟨⟨Z164,Z3439,Z164,Z164⟩,⟨(R u65 Z843 65),Z4088,(R u65 Z843 65),(R u65 Z843 65)⟩,Z1580,Z2442⟩,⟨⟨(R u65 Z418 65),Z3656,(R u65 Z418 65),(R u65 Z418 65)⟩,Z991,Z1837,Z2683⟩,⟨⟨Z563,Z3833,Z563,Z563⟩,(R u7 Z1149 7),Z2053,Z2875⟩,⟨⟨(R u7 Z714 7),Z3975,(R u7 Z714 7),(R u7 Z714 7)⟩,Z1364,Z2260,(R u122 Z3195 122)⟩⟩,⟨⟨⟨Z261,Z3501,Z261,Z261⟩,⟨Z902,Z4116,Z902,Z902⟩,(R (R Z1629 u30 30) u64 64),Z2485⟩,⟨⟨Z477,Z3708,Z477,Z477⟩,Z1023,Z1870,(R u101 Z2729 101)⟩,⟨⟨(R Z593 u92 92),Z3880,(R Z593 u92 92),(R Z593 u92 92)⟩,Z1193,Z2126,Z2906⟩,⟨⟨(R u71 Z751 71),(R Z3999 u26 26),(R u71 Z751 71),(R u71 Z751 71)⟩,(R (R Z1418 u26 26) u60 60),(R u37 Z2281 37),Z3308⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R Z3313 u127 127),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z765,Z4015,Z765,Z765⟩,(R Z1471 u30 30),(R u101 Z2304 101)⟩,⟨⟨(R Z270 u5 5),Z3509,(R Z270 u5 5),(R Z270 u5 5)⟩,⟨(R Z915 u114 114),(R Z4126 u60 60),(R Z915 u114 114),(R Z915 u114 114)⟩,Z1636,(R u57 (R u50 Z2497 50) 57)⟩,⟨⟨Z482,Z3716,Z482,Z482⟩,(R Z1046 u5 5),(R u101 Z1891 101),(R u50 Z2754 50)⟩,⟨⟨Z599,Z3885,Z599,Z599⟩,Z1198,(R Z2140 u58 58),Z2911⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3338,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z785,Z4034,Z785,Z785⟩,Z1536,Z2348⟩,⟨⟨Z334,Z3575,Z334,Z334⟩,⟨Z948,Z4158,Z948,Z948⟩,Z1723,Z2616⟩,⟨⟨Z512,Z3760,Z512,Z512⟩,(R Z1098 u30 30),(R u101 Z1938 101),Z2794⟩,⟨⟨(R Z651 u69 69),Z3930,(R Z651 u69 69),(R Z651 u69 69)⟩,Z1221,Z2214,(R u122 (R u121 Z2979 121) 122)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3403,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z806,Z4068,Z806,Z806⟩,(R u63 Z1560 63),(R u63 Z2392 63)⟩,⟨⟨(R u71 Z370 71),Z3617,(R u71 Z370 71),(R u71 Z370 71)⟩,Z975,Z1791,Z2654⟩,⟨⟨Z545,Z3801,Z545,Z545⟩,Z1126,Z2025,Z2829⟩,⟨⟨Z697,Z3955,Z697,Z697⟩,Z1331,Z2238,(R u57 Z3111 57)⟩⟩,⟨⟨⟨Z182,Z3451,Z182,Z182⟩,⟨(R u50 Z868 50),(R Z4097 u60 60),(R u50 Z868 50),(R u50 Z868 50)⟩,Z1590,Z2469⟩,⟨⟨Z444,Z3665,Z444,Z444⟩,Z996,Z1847,(R Z2694 u114 114)⟩,⟨⟨Z569,Z3854,Z569,Z569⟩,(R u71 Z1169 71),Z2058,(R Z2885 u64 64)⟩,⟨⟨(R u7 Z723 7),Z3982,(R u7 Z723 7),(R u7 Z723 7)⟩,(R (R Z1388 u89 89) u92 92),Z2265,(R (R u63 Z3233 63) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3321,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z771,(R Z4020 u26 26),Z771,Z771⟩,(R Z1494 u89 89),Z2329⟩,⟨⟨Z289,Z3515,Z289,Z289⟩,⟨Z922,Z4133,Z922,Z922⟩,(R Z1654 u92 92),(R u50 Z2547 50)⟩,⟨⟨Z489,Z3722,Z489,Z489⟩,Z1051,(R u101 Z1901 101),Z2762⟩,⟨⟨Z611,(R Z3903 u26 26),Z611,Z611⟩,Z1202,(R u122 Z2159 122),(R u57 Z2922 57)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3353,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z791,Z4038,Z791,Z791⟩,Z1540,Z2362⟩,⟨⟨(R u7 Z339 7),Z3583,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z956,Z4163,Z956,Z956⟩,Z1730,Z2630⟩,⟨⟨Z522,Z3775,Z522,Z522⟩,Z1103,Z1957,(R Z2801 u114 114)⟩,⟨⟨Z674,(R Z3934 u60 60),Z674,Z674⟩,Z1225,(R (R Z2220 u105 105) u123 123),(R u63 (R u57 Z3011 57) 63)⟩⟩,⟨⟨⟨Z152,Z3425,Z152,Z152⟩,⟨(R u1 Z817 1),Z4074,(R u1 Z817 1),(R u1 Z817 1)⟩,Z1565,Z2404⟩,⟨⟨(R u1 Z392 1),Z3644,(R u1 Z392 1),(R u1 Z392 1)⟩,Z980,Z1817,(R u50 Z2663 50)⟩,⟨⟨Z551,Z3825,Z551,Z551⟩,(R u7 Z1132 7),Z2030,(R Z2856 u127 127)⟩,⟨⟨Z702,Z3960,Z702,Z702⟩,Z1341,Z2253,(R u63 (R u57 Z3118 57) 63)⟩⟩,⟨⟨⟨Z186,Z3469,Z186,Z186⟩,⟨(R u50 Z880 50),Z4105,(R u50 Z880 50),(R u50 Z880 50)⟩,(R Z1605 u127 127),Z2473⟩,⟨⟨Z458,Z3689,Z458,Z458⟩,Z1002,Z1854,Z2700⟩,⟨⟨Z573,Z3873,Z573,Z573⟩,(R u71 Z1175 71),(R u57 Z2070 57),Z2889⟩,⟨⟨(R u71 Z739 71),Z3987,(R u71 Z739 71),(R u71 Z739 71)⟩,(R (R Z1392 u92 92) u123 123),Z2269,(R u63 Z3237 63)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3325,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z775,(R Z4024 u26 26),Z775,Z775⟩,(R (R Z1498 u89 89) u125 125),Z2335⟩,⟨⟨(R Z296 u69 69),Z3525,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z932,Z4138,Z932,Z932⟩,(R Z1658 u92 92),(R (R u50 Z2563 50) u58 58)⟩,⟨⟨Z493,Z3735,Z493,Z493⟩,Z1060,(R u37 Z1908 37),Z2767⟩,⟨⟨Z626,Z3909,Z626,Z626⟩,Z1209,Z2191,(R u57 Z2926 57)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3380,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z797,Z4045,Z797,Z797⟩,Z1551,Z2376⟩,⟨⟨(R u71 Z361 71),Z3591,(R u71 Z361 71),(R u71 Z361 71)⟩,Z966,Z1751,(R (R Z2644 u113 113) u123 123)⟩,⟨⟨Z529,Z3782,Z529,Z529⟩,Z1111,(R u37 (R u7 Z1974 7) 37),Z2807⟩,⟨⟨Z680,(R Z3942 u26 26),Z680,Z680⟩,Z1231,Z2224,(R u57 Z3015 57)⟩⟩,⟨⟨⟨Z161,Z3433,Z161,Z161⟩,⟨(R u1 Z828 1),Z4080,(R u1 Z828 1),(R u1 Z828 1)⟩,(R u63 Z1571 63),(R Z2434 u127 127)⟩,⟨⟨(R u1 Z402 1),Z3652,(R u1 Z402 1),(R u1 Z402 1)⟩,Z985,Z1825,Z2680⟩,⟨⟨Z558,Z3829,Z558,Z558⟩,(R u7 Z1145 7),Z2049,Z2863⟩,⟨⟨(R u7 Z707 7),Z3968,(R u7 Z707 7),(R u7 Z707 7)⟩,Z1358,Z2257,(R (R (R Z3181 u30 30) u58 58) u64 64)⟩⟩,⟨⟨⟨Z190,Z3483,Z190,Z190⟩,⟨Z892,(R Z4111 u60 60),Z892,Z892⟩,Z1623,Z2482⟩,⟨⟨Z470,Z3696,Z470,Z470⟩,(R Z1020 u92 92),Z1867,(R u37 Z2712 37)⟩,⟨⟨Z579,Z3877,Z579,Z579⟩,Z1184,Z2117,Z2898⟩,⟨⟨(R u71 Z746 71),Z3995,(R u71 Z746 71),(R u71 Z746 71)⟩,Z1402,Z2275,Z3305⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3333,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z779,(R Z4029 u26 26),Z779,Z779⟩,Z1529,Z2342⟩,⟨⟨(R u71 Z321 71),Z3550,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z943,(R Z4144 u60 60),Z943,Z943⟩,(R u37 (R u1 Z1678 1) 37),Z2594⟩,⟨⟨Z499,Z3756,Z499,Z499⟩,Z1076,(R u101 Z1933 101),(R u50 Z2772 50)⟩,⟨⟨Z635,Z3922,Z635,Z635⟩,Z1215,Z2196,(R u122 (R u121 Z2973 121) 122)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3386,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z801,Z4057,Z801,Z801⟩,Z1556,Z2382⟩,⟨⟨(R u71 Z366 71),Z3613,(R u71 Z366 71),(R u71 Z366 71)⟩,Z971,Z1765,(R u50 Z2648 50)⟩,⟨⟨Z538,Z3787,Z538,Z538⟩,Z1121,(R u101 (R u71 Z2000 71) 101),(R u63 Z2815 63)⟩,⟨⟨Z684,Z3948,Z684,Z684⟩,(R u57 Z1251 57),Z2230,Z3095⟩⟩,⟨⟨⟨Z178,Z3443,Z178,Z178⟩,⟨(R u65 Z849 65),Z4090,(R u65 Z849 65),(R u65 Z849 65)⟩,Z1581,(R Z2456 u64 64)⟩,⟨⟨(R u65 Z424 65),Z3658,(R u65 Z424 65),(R u65 Z424 65)⟩,Z992,Z1839,Z2690⟩,⟨⟨Z564,Z3835,Z564,Z564⟩,(R u71 Z1161 71),Z2054,(R Z2880 u64 64)⟩,⟨⟨(R u7 Z716 7),Z3976,(R u7 Z716 7),(R u7 Z716 7)⟩,Z1365,Z2261,(R u63 Z3225 63)⟩⟩,⟨⟨⟨Z264,Z3503,Z264,Z264⟩,⟨Z904,Z4117,Z904,Z904⟩,(R (R Z1630 u30 30) u64 64),Z2486⟩,⟨⟨Z478,Z3710,Z478,Z478⟩,Z1025,(R u37 Z1885 37),(R u101 Z2736 101)⟩,⟨⟨(R Z595 u92 92),Z3881,(R Z595 u92 92),(R Z595 u92 92)⟩,Z1194,Z2128,Z2907⟩,⟨⟨Z758,Z4000,Z758,Z758⟩,Z1447,(R u37 Z2285 37),Z3309⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),(R Z3314 u127 127),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z768,(R Z4017 u26 26),Z768,Z768⟩,(R Z1472 u30 30),(R u101 Z2311 101)⟩,⟨⟨Z284,Z3510,Z284,Z284⟩,⟨Z917,(R Z4127 u60 60),Z917,Z917⟩,Z1641,(R u57 Z2503 57)⟩,⟨⟨Z483,Z3718,Z483,Z483⟩,(R Z1047 u5 5),(R u101 Z1892 101),Z2755⟩,⟨⟨Z602,Z3886,Z602,Z602⟩,Z1199,(R Z2141 u58 58),(R u57 Z2919 57)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3339,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z787,Z4035,Z787,Z787⟩,Z1537,Z2349⟩,⟨⟨(R u7 Z336 7),Z3577,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z950,(R Z4159 u60 60),Z950,Z950⟩,(R u50 Z1724 50),Z2618⟩,⟨⟨Z515,Z3762,Z515,Z515⟩,Z1099,(R u101 Z1939 101),Z2795⟩,⟨⟨Z652,Z3931,Z652,Z652⟩,Z1222,(R (R Z2217 u105 105) u123 123),(R u122 (R u121 Z2982 121) 122)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3413,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z808,Z4070,Z808,Z808⟩,(R u63 Z1562 63),(R u63 Z2394 63)⟩,⟨⟨Z386,Z3618,Z386,Z386⟩,Z976,Z1799,Z2657⟩,⟨⟨Z546,Z3820,Z546,Z546⟩,Z1127,Z2026,Z2833⟩,⟨⟨Z699,Z3956,Z699,Z699⟩,(R u122 Z1333 122),Z2241,(R u57 Z3112 57)⟩⟩,⟨⟨⟨Z183,Z3452,Z183,Z183⟩,⟨(R u50 Z871 50),(R Z4098 u60 60),(R u50 Z871 50),(R u50 Z871 50)⟩,Z1591,Z2470⟩,⟨⟨Z447,Z3666,Z447,Z447⟩,Z997,Z1850,(R Z2696 u114 114)⟩,⟨⟨Z570,Z3861,Z570,Z570⟩,(R u71 Z1171 71),Z2059,Z2886⟩,⟨⟨(R u7 Z725 7),Z3984,(R u7 Z725 7),(R u7 Z725 7)⟩,(R (R (R Z1389 u89 89) u92 92) u123 123),Z2266,(R (R u63 Z3234 63) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3322,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z772,(R Z4021 u26 26),Z772,Z772⟩,(R (R Z1495 u89 89) u125 125),Z2330⟩,⟨⟨Z290,Z3519,Z290,Z290⟩,⟨Z924,Z4135,Z924,Z924⟩,(R Z1655 u92 92),(R u50 Z2551 50)⟩,⟨⟨Z490,Z3724,Z490,Z490⟩,Z1054,(R u101 (R Z1904 u69 69) 101),(R u50 Z2764 50)⟩,⟨⟨Z612,(R Z3904 u26 26),Z612,Z612⟩,Z1203,Z2170,(R u57 Z2923 57)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3372,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z794,Z4041,Z794,Z794⟩,Z1541,Z2368⟩,⟨⟨(R u7 Z342 7),Z3585,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z958,(R Z4165 u60 60),Z958,Z958⟩,(R u50 Z1731 50),(R (R Z2641 u113 113) u123 123)⟩,⟨⟨Z523,Z3776,Z523,Z523⟩,Z1104,(R u37 (R u7 Z1962 7) 37),(R Z2804 u114 114)⟩,⟨⟨(R Z675 u30 30),Z3936,(R Z675 u30 30),(R Z675 u30 30)⟩,Z1226,(R Z2221 u123 123),(R u63 (R u57 Z3012 57) 63)⟩⟩,⟨⟨⟨Z155,Z3427,Z155,Z155⟩,⟨(R u1 Z823 1),Z4075,(R u1 Z823 1),(R u1 Z823 1)⟩,(R u63 Z1566 63),Z2409⟩,⟨⟨(R u1 Z395 1),Z3645,(R u1 Z395 1),(R u1 Z395 1)⟩,Z981,Z1818,Z2666⟩,⟨⟨Z552,Z3826,Z552,Z552⟩,(R u7 Z1135 7),Z2031,(R Z2857 u127 127)⟩,⟨⟨Z703,Z3961,Z703,Z703⟩,Z1346,Z2254,Z3158⟩⟩,⟨⟨⟨Z187,Z3472,Z187,Z187⟩,⟨(R u50 Z883 50),Z4106,(R u50 Z883 50),(R u50 Z883 50)⟩,Z1606,Z2476⟩,⟨⟨(R Z461 u26 26),Z3690,(R Z461 u26 26),(R Z461 u26 26)⟩,Z1008,Z1862,(R u37 Z2703 37)⟩,⟨⟨Z574,Z3874,Z574,Z574⟩,Z1177,(R u57 Z2074 57),Z2893⟩,⟨⟨(R u71 Z740 71),Z3990,(R u71 Z740 71),(R u71 Z740 71)⟩,(R (R Z1393 u89 89) u123 123),Z2270,Z3301⟩⟩⟩,⟨⟨⟨⟨Z35,Z3327,Z35,Z35⟩,⟨Z776,(R Z4025 u26 26),Z776,Z776⟩,(R (R Z1499 u89 89) u125 125),Z2339⟩,⟨⟨(R Z298 u69 69),Z3531,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z935,Z4140,Z935,Z935⟩,(R u37 (R u1 Z1666 1) 37),(R (R u50 Z2565 50) u58 58)⟩,⟨⟨Z494,Z3752,Z494,Z494⟩,Z1067,(R u37 Z1910 37),Z2768⟩,⟨⟨Z628,Z3910,Z628,Z628⟩,Z1210,Z2193,(R u57 Z2927 57)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3382,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z798,Z4046,Z798,Z798⟩,Z1552,Z2378⟩,⟨⟨(R u71 Z362 71),Z3593,(R u71 Z362 71),(R u71 Z362 71)⟩,Z968,Z1753,(R Z2645 u123 123)⟩,⟨⟨Z531,Z3783,Z531,Z531⟩,Z1115,(R u101 (R u71 Z1988 71) 101),(R u63 Z2808 63)⟩,⟨⟨Z681,Z3943,Z681,Z681⟩,Z1233,Z2225,(R u122 Z3089 122)⟩⟩,⟨⟨⟨Z162,Z3434,Z162,Z162⟩,⟨Z833,Z4084,Z833,Z833⟩,(R u63 Z1572 63),Z2435⟩,⟨⟨Z410,Z3653,Z410,Z410⟩,Z988,Z1829,Z2681⟩,⟨⟨Z559,Z3830,Z559,Z559⟩,(R u7 Z1146 7),Z2051,Z2866⟩,⟨⟨(R u7 Z710 7),Z3971,(R u7 Z710 7),(R u7 Z710 7)⟩,Z1362,Z2258,(R (R Z3183 u30 30) u58 58)⟩⟩,⟨⟨⟨Z247,Z3495,Z247,Z247⟩,⟨Z895,Z4112,Z895,Z895⟩,(R Z1627 u30 30),Z2483⟩,⟨⟨Z472,Z3701,Z472,Z472⟩,(R Z1021 u92 92),Z1868,(R u37 Z2716 37)⟩,⟨⟨Z581,Z3878,Z581,Z581⟩,Z1187,Z2118,Z2901⟩,⟨⟨(R u71 Z748 71),(R Z3996 u60 60),(R u71 Z748 71),(R u71 Z748 71)⟩,Z1411,Z2276,Z3306⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3335,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z780,(R Z4030 u26 26),Z780,Z780⟩,Z1531,Z2343⟩,⟨⟨(R u71 Z330 71),Z3559,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z944,Z4145,Z944,Z944⟩,(R u101 (R u65 Z1692 65) 101),Z2600⟩,⟨⟨Z500,Z3757,Z500,Z500⟩,Z1077,(R u101 Z1934 101),Z2773⟩,⟨⟨Z637,Z3923,Z637,Z637⟩,Z1217,Z2201,(R u122 (R u121 Z2975 121) 122)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3388,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z802,(R Z4062 u60 60),Z802,Z802⟩,(R u63 Z1557 63),Z2383⟩,⟨⟨(R u71 Z367 71),Z3614,(R u71 Z367 71),(R u71 Z367 71)⟩,Z972,Z1773,(R u50 Z2650 50)⟩,⟨⟨Z540,Z3789,Z540,Z540⟩,Z1123,Z2011,(R u63 Z2817 63)⟩,⟨⟨Z689,Z3951,Z689,Z689⟩,(R u57 Z1253 57),Z2232,(R (R Z3103 u92 92) u123 123)⟩⟩,⟨⟨⟨Z179,Z3445,Z179,Z179⟩,⟨(R (R Z859 u89 89) u113 113),Z4094,(R (R Z859 u89 89) u113 113),(R (R Z859 u89 89) u113 113)⟩,Z1582,(R Z2458 u64 64)⟩,⟨⟨(R (R Z436 u89 89) u105 105),Z3660,(R (R Z436 u89 89) u105 105),(R (R Z436 u89 89) u105 105)⟩,Z993,Z1842,Z2691⟩,⟨⟨Z565,Z3837,Z565,Z565⟩,(R u71 Z1163 71),Z2055,(R Z2881 u64 64)⟩,⟨⟨(R u7 Z719 7),(R Z3977 u60 60),(R u7 Z719 7),(R u7 Z719 7)⟩,Z1366,Z2262,(R u63 Z3230 63)⟩⟩,⟨⟨⟨Z265,Z3505,Z265,Z265⟩,⟨Z907,Z4119,Z907,Z907⟩,(R Z1631 u64 64),Z2487⟩,⟨⟨Z479,Z3712,Z479,Z479⟩,Z1028,(R u37 (R Z1888 u5 5) 37),(R u101 Z2742 101)⟩,⟨⟨(R Z596 u92 92),Z3882,(R Z596 u92 92),(R Z596 u92 92)⟩,Z1195,Z2130,Z2908⟩,⟨⟨Z759,Z4008,Z759,Z759⟩,(R Z1468 u30 30),(R u37 Z2291 37),Z3310⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2275482 ok2275482)
