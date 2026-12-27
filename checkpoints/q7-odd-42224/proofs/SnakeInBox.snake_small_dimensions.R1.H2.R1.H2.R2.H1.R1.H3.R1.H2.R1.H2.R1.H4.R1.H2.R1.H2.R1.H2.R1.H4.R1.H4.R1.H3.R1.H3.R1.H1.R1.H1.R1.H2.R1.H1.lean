import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1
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
private def s2477551 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 3408153) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 55528088969221) (lf 16913031292) (lf 55528088969221) (lf 55528088969221)) (lf 140200551866543) (lf 123710025212113)) (node (node (lf 1433745) (lf 3375461) (lf 1433745) (lf 1433745)) (lf 8560118009301034107016) (lf 57729259970569) (lf 62129454243941)) (node (node (lf 47832447000599) (lf 109961363914776) (lf 47832447000599) (lf 47832447000599)) (lf 3959873587) (lf 14295916691) (lf 7584210993)) (node (node (lf 6936696433977169445004) (lf 102266661453876) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 1531963) (lf 119311441666201) (lf 8389500989))) (node (node (node (lf 11074084997) (lf 3375413) (lf 11074084997) (lf 11074084997)) (node (lf 125905692565637) (lf 15301640271) (lf 125905692565637) (lf 125905692565637)) (lf 106115557171377) (lf 6913024035)) (node (node (lf 14027071633) (lf 3391859) (lf 14027071633) (lf 14027071633)) (lf 130304007577765) (lf 8560262142083443769480) (lf 62129453998121)) (node (node (lf 7896026202252887867526) (lf 10469531676) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 1387141674136125460) (lf 121510330671253) (lf 2023635)) (node (node (lf 10671579287) (lf 13087719478) (lf 10671579287) (lf 10671579287)) (lf 33539064504349) (lf 14967070875) (lf 1148555360443547838))) (node (node (node (lf 1630343) (lf 3375425) (lf 1630343) (lf 1630343)) (node (lf 100617059377319) (lf 123159664394326) (lf 100617059377319) (lf 100617059377319)) (lf 1728707) (lf 13134568226422339960868)) (node (node (lf 46730922074131) (lf 11275395112) (lf 46730922074131) (lf 46730922074131)) (lf 3154468903) (lf 7315497029) (lf 16846282987)) (node (node (lf 119307817394325) (lf 102265856147496) (lf 119307817394325) (lf 119307817394325)) (lf 34638307581975) (lf 119311441649815) (lf 7986798679)) (node (node (lf 106113677910173) (lf 116560715481146) (lf 106113677910173) (lf 106113677910173)) (lf 106115557138605) (lf 139103053766813) (lf 14167666970339222224960))) (node (node (node (lf 110512261243017) (lf 3490133) (lf 110512261243017) (lf 110512261243017)) (node (lf 10920940892388331913224) (lf 138553901154406) (lf 10920940892388331913224) (lf 10920940892388331913224)) (lf 7822338331541218279556) (lf 108203214782563847118798886)) (node (node (lf 99516339658901) (lf 14362402902) (lf 99516339658901) (lf 99516339658901)) (lf 62126769446953) (lf 1695943) (lf 1135037413930598572)) (node (node (lf 102814874558611) (lf 12483657786) (lf 102814874558611) (lf 102814874558611)) (lf 9076653869361651826838) (lf 5973401625) (lf 8523833435)) (node (node (lf 8264866511433774596240) (lf 125357211287616) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 34638576148527) (lf 105784551419033653416149022) (lf 3211529)))) (node (node (node (node (lf 1597573) (lf 3522845) (lf 1597573) (lf 1597573)) (node (lf 125905424130211) (lf 117661166649416) (lf 125905424130211) (lf 125905424130211)) (lf 7084410014100092207262) (lf 123709890961617)) (node (node (lf 1695903) (lf 3539301) (lf 1695903) (lf 1695903)) (lf 102815948431523) (lf 119310502125765) (lf 7584161895)) (node (node (lf 84023517546408279781031942) (lf 117657945423896) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 12282405043) (lf 8043744303020015894674) (lf 974947)) (node (node (lf 8117414155484147122316) (lf 12080242740) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 105016045559963) (lf 123709622395033) (lf 139105000063196))) (node (node (node (lf 13221601413) (lf 3506485) (lf 13221601413) (lf 13221601413)) (node (lf 8412490009117514285188) (lf 1695856) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 7121298999747529801888) (lf 15369789603)) (node (node (lf 1812127763) (lf 3187075) (lf 1812127763) (lf 1812127763)) (lf 130303739076749) (lf 876623) (lf 128108608430249)) (node (node (lf 48929945346057) (lf 13892812828) (lf 48929945346057) (lf 48929945346057)) (lf 101716973740181) (lf 990909030104334484) (lf 2056371)) (node (node (lf 14966579351) (lf 116560447045686) (lf 14966579351) (lf 14966579351)) (lf 68723839311925) (lf 1810525) (lf 1040509))) (node (node (node (lf 40134926016521) (lf 3195205) (lf 40134926016521) (lf 40134926016521)) (node (lf 127005875298467) (lf 138552827412566) (lf 127005875298467) (lf 127005875298467)) (lf 55531042086981) (lf 128108474179749)) (node (node (lf 46731190542357) (lf 12214255623) (lf 46731190542357) (lf 46731190542357)) (lf 11879702699) (lf 14027432077) (lf 62129722712165)) (node (node (lf 7969714099905612644488) (lf 11274936360) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 11437512780695877238806) (lf 9076770979996205891734) (lf 17114783959)) (node (node (lf 123708011454623) (lf 126456320278586) (lf 123708011454623) (lf 123708011454623)) (lf 139101174472877) (lf 139103322218701) (lf 3252619))) (node (node (node (lf 1155085) (lf 3473751) (lf 1155085) (lf 1155085)) (node (lf 97318121824393) (lf 139654889193596) (lf 97318121824393) (lf 97318121824393)) (lf 56630687899719) (lf 131407277777063)) (node (node (lf 117110136316053) (lf 917511) (lf 117110136316053) (lf 117110136316053)) (lf 106114751783085) (lf 123709085556937) (lf 1957999)) (node (node (lf 981871590655615122) (lf 13423181896) (lf 981871590655615122) (lf 981871590655615122)) (lf 101717107974297) (lf 5973385289) (lf 17114833147)) (node (node (lf 11476967587) (lf 139650862661696) (lf 11476967587) (lf 11476967587)) (lf 106115691405495) (lf 140202833862871) (lf 3211535)))) (node (node (node (node (lf 1597587) (lf 3309863) (lf 1597587) (lf 1597587)) (node (lf 99517413531813) (lf 13422690376) (lf 99517413531813) (lf 99517413531813)) (lf 4362592317) (lf 1013431976714764448)) (node (node (lf 2214731785) (lf 3539303) (lf 2214731785) (lf 2214731785)) (lf 129205167022243) (lf 128107132035271) (lf 57731273269289)) (node (node (lf 100615985504407) (lf 138548666662936) (lf 100615985504407) (lf 100615985504407)) (lf 12550856883) (lf 12544200349672429731908) (lf 1007699)) (node (node (lf 6375612447) (lf 123157382692916) (lf 6375612447) (lf 6375612447)) (lf 9224227824150620029082) (lf 6376087579) (lf 139104060407996))) (node (node (node (lf 7231862348606289805445) (lf 3424567) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1368103) (lf 17047347326) (lf 1368103) (lf 1368103)) (lf 869299194036617376) (lf 8634112179769926238370)) (node (node (lf 12013707411) (lf 3359103) (lf 12013707411) (lf 12013707411)) (lf 8707655931444491223180) (lf 1794253) (lf 128108541313192)) (node (node (lf 10330573015638421438472) (lf 125354795368476) (lf 10330573015638421438472) (lf 10330573015638421438472)) (lf 103916265447573) (lf 52232775721031) (lf 1126035161941164210)) (node (node (lf 18144022470681) (lf 126456051843126) (lf 18144022470681) (lf 18144022470681)) (lf 106115557187757) (lf 53332555767837) (lf 8523751521))) (node (node (node (lf 84122371432581) (lf 3490121) (lf 84122371432581) (lf 84122371432581)) (node (lf 8486322024707362447494) (lf 15033303136) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 125907840344261) (lf 1044961022799544484)) (node (node (lf 46732801122309) (lf 12886007872) (lf 46732801122309) (lf 46732801122309)) (lf 11745452199) (lf 15906611405) (lf 13429788193594314408012)) (node (node (lf 7969822190145161560200) (lf 123156577386536) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 105015642841255) (lf 53332287348821) (lf 16577650871)) (node (node (lf 106113677893777) (lf 12885450816) (lf 106113677893777) (lf 106113677893777)) (lf 139100905971869) (lf 121510330736797) (lf 3350935))) (node (node (node (lf 112711552966797) (lf 3277149) (lf 112711552966797) (lf 112711552966797)) (lf 128104984289445) (lf 7896134315035445444742) (lf 131407143297191)) (node (node (lf 117110136283269) (lf 17046683655) (lf 117110136283269) (lf 117110136283269)) (lf 106114751766673) (lf 941365585509941392) (lf 140203773485287)) (node (node (lf 85837127663781805736280084) (lf 14362706006) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 106115288703145) (lf 53332287234073) (lf 17114816747)) (node (node (lf 12013854883) (lf 14228676692) (lf 12013854883) (lf 12013854883)) (lf 106115691372719) (lf 140202699612319) (lf 3326223)))) (node (node (node (node (lf 2483101701) (lf 3522857) (lf 2483101701) (lf 2483101701)) (node (lf 125906229469349) (lf 14228774996) (lf 125906229469349) (lf 125906229469349)) (lf 106115691421873) (lf 1859683)) (node (node (lf 10805715081) (lf 3309935) (lf 10805715081) (lf 10805715081)) (lf 1053944579064422562) (lf 8560262142083443769540) (lf 7047258153)) (node (node (lf 118209782145171) (lf 98966515908636) (lf 118209782145171) (lf 118209782145171)) (lf 12550824083) (lf 12544200349672429617172) (lf 679987)) (node (node (lf 10805829787) (lf 138550545711156) (lf 10805829787) (lf 10805829787)) (lf 1548349) (lf 16846135515) (lf 140204578693311))) (node (node (node (lf 581639) (lf 3359035) (lf 581639) (lf 581639)) (node (lf 30239724199971) (lf 126458065109076) (lf 30239724199971) (lf 30239724199971)) (lf 680003) (lf 59930430971973)) (node (node (lf 12013756563) (lf 3342721) (lf 12013756563) (lf 12013756563)) (lf 1433647) (lf 1925315) (lf 16040960235)) (node (node (lf 88520954929289) (lf 139648446742556) (lf 88520954929289) (lf 88520954929289)) (lf 828761849185206420) (lf 103367511432038939215151126) (lf 974935)) (node (node (lf 53330676293657) (lf 105565599039546) (lf 53330676293657) (lf 53330676293657)) (lf 139100906021045) (lf 139103322218715) (lf 8389402689))) (node (node (node (lf 110512261111941) (lf 3375445) (lf 110512261111941) (lf 110512261111941)) (node (lf 57727112241189) (lf 15301738596) (lf 57727112241189) (lf 57727112241189)) (lf 125907571875973) (lf 61029942616103)) (node (node (lf 99516339626131) (lf 1695879) (lf 99516339626131) (lf 99516339626131)) (lf 16040452263) (lf 647239) (lf 139104127590605)) (node (node (lf 50031738724379) (lf 138549740404776) (lf 50031738724379) (lf 50031738724379)) (lf 7010591510958326464662) (lf 6510288983) (lf 7919698008)) (node (node (lf 123705863905425) (lf 13893107776) (lf 123705863905425) (lf 123705863905425)) (lf 9298010295745849426076) (lf 9298167940976811344028) (lf 3514795))) (node (node (node (lf 647215) (lf 3293535) (lf 647215) (lf 647215)) (lf 8560118009301034123428) (lf 40136939708425) (lf 9076843046387410583718)) (node (node (lf 7822230220957683957892) (lf 100065759117336) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 3691421747) (lf 6107603027) (lf 1076488969238724782)) (node (node (lf 121506572230805) (lf 1409136) (lf 121506572230805) (lf 121506572230805)) (lf 864792845495992488) (lf 119311441764553) (lf 16846119099)) (node (node (lf 55528088969251) (lf 15436636262) (lf 55528088969251) (lf 55528088969251)) (lf 140200686117023) (lf 9371950412022486253726) (lf 3277079))))) (node (node (node (node (node (lf 1106053) (lf 3490073) (lf 1106053) (lf 1106053)) (node (lf 55528894275589) (lf 17047249022) (lf 55528894275589) (lf 55528894275589)) (lf 140200551866527) (lf 123710025212065)) (node (node (lf 1302663) (lf 3391845) (lf 1302663) (lf 1302663)) (lf 58827831894059) (lf 99135754527527676485877828) (lf 7047274597)) (node (node (lf 47832446984211) (lf 10201194520) (lf 47832446984211) (lf 47832446984211)) (lf 3691405347) (lf 14698602707) (lf 7584194609)) (node (node (lf 8117288054694580748428) (lf 105565196386356) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 94905178124558541550665770) (lf 123709622493385) (lf 14020088513050138345532))) (node (node (node (lf 13221568645) (lf 3391797) (lf 13221568645) (lf 13221568645)) (node (lf 125906229436549) (lf 15302516836) (lf 125906229436549) (lf 125906229436549)) (lf 106115557171361) (lf 106993846205060452603936802)) (node (node (lf 14027202705) (lf 3539315) (lf 14027202705) (lf 14027202705)) (lf 130304812916909) (lf 8560262142083443753096) (lf 7047028777)) (node (node (lf 7896026205551422750854) (lf 13087506460) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 1387137825643986964) (lf 990910679573217476) (lf 2023603)) (node (node (lf 12819095707) (lf 109963377180726) (lf 12819095707) (lf 12819095707)) (lf 68723570860085) (lf 14698569883) (lf 1148555359906676926))) (node (node (node (lf 1122313) (lf 3440961) (lf 1122313) (lf 1122313)) (node (lf 127005338443943) (lf 125358687682646) (lf 127005338443943) (lf 127005338443943)) (lf 1859779) (lf 130307497681061)) (node (node (lf 29139004465171) (lf 1409031) (lf 29139004465171) (lf 29139004465171)) (lf 7449468971) (lf 14027432133) (lf 16040943787)) (node (node (lf 119309428007061) (lf 105564391079976) (lf 119309428007061) (lf 119309428007061)) (lf 11437260579116744491030) (lf 9076798002144061571270) (lf 7986798647)) (node (node (lf 123705863954589) (lf 117660227125306) (lf 123705863954589) (lf 123705863954589)) (lf 106115557138589) (lf 123709890928845) (lf 3162371))) (node (node (node (lf 6198790635083801870468) (lf 3539285) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 97318121824421) (lf 139653412798566) (lf 97318121824421) (lf 97318121824421)) (lf 8412634141899923931268) (lf 108203214755541699262988326)) (node (node (lf 117108525703317) (lf 15033491552) (lf 117108525703317) (lf 117108525703317)) (lf 62125695639569) (lf 1827023) (lf 1067481769849749676)) (node (node (lf 120407060603027) (lf 12886310976) (lf 120407060603027) (lf 120407060603027)) (lf 9076653868811560468630) (lf 53332287332425) (lf 8523833403)) (node (node (lf 2617548835) (lf 126456722931776) (lf 2617548835) (lf 2617548835)) (lf 34638576148511) (lf 105785658228184424664121374) (lf 3227913)))) (node (node (node (node (lf 1204359) (lf 3178785) (lf 1204359) (lf 1204359)) (node (lf 99517413499043) (lf 123158724870216) (lf 99517413499043) (lf 99517413499043)) (lf 9371810785588483047582) (lf 123709890896033)) (node (node (lf 927837191354318982) (lf 3359079) (lf 927837191354318982) (lf 927837191354318982)) (lf 129204227498147) (lf 128106595147973) (lf 62129454243881)) (node (node (lf 87421443301523) (lf 123155503644696) (lf 87421443301523) (lf 87421443301523)) (lf 12550840499) (lf 1744981) (lf 974931)) (node (node (lf 8117414157133615890572) (lf 13893009460) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 102816351084699) (lf 977398781112287384) (lf 139105000063164))) (node (node (node (lf 11074183301) (lf 3522869) (lf 11074183301) (lf 11074183301)) (node (lf 8412526037914533249156) (lf 16912449615) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 869299194305118384) (lf 15772475619)) (node (node (lf 82814444134824463330082835) (lf 3219847) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 130304812884109) (lf 12175328519692063703106) (lf 128108474212521)) (node (node (lf 10330573015638421454868) (lf 116558702215196) (lf 10330573015638421454868) (lf 10330573015638421454868)) (lf 103915996995733) (lf 990910679573102740) (lf 1859795)) (node (node (lf 14966841503) (lf 117659958689846) (lf 14966841503) (lf 14966841503)) (lf 68723839311901) (lf 51133398294557) (lf 1040497))) (node (node (node (lf 40134926082057) (lf 3211591) (lf 40134926082057) (lf 40134926082057)) (node (lf 127005875364007) (lf 139652339056726) (lf 127005875364007) (lf 127005875364007)) (lf 55531042021381) (lf 1062977070778040516)) (node (node (lf 46732801155093) (lf 12214919222) (lf 46732801155093) (lf 46732801155093)) (lf 11879702695) (lf 14832738501) (lf 68726792478821)) (node (node (lf 7969822190145161576596) (lf 13892911144) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 11437512784544503480342) (lf 9076798002144061472918) (lf 17114783927)) (node (node (lf 88521223381137) (lf 12483166266) (lf 88521223381137) (lf 88521223381137)) (lf 139101174472861) (lf 123709890863261) (lf 3285391))) (node (node (node (lf 1207006482650996740) (lf 3490135) (lf 1207006482650996740) (lf 1207006482650996740)) (lf 128104984289447) (lf 98530627489893313900199942) (lf 128108608413863)) (node (node (lf 99516339626117) (lf 1106032) (lf 99516339626117) (lf 99516339626117)) (lf 106114751783081) (lf 114912724066449) (lf 69826572574823)) (node (node (lf 981886983952629915) (lf 1409103) (lf 981886983952629915) (lf 981886983952629915)) (lf 106115288719529) (lf 48933972287513) (lf 16980599019)) (node (node (lf 12013838499) (lf 13423370312) (lf 12013838499) (lf 12013838499)) (lf 106115691405487) (lf 123710025162911) (lf 3244303)))) (node (node (node (node (lf 1597603) (lf 3375401) (lf 1597603) (lf 1597603)) (node (lf 95119098552453) (lf 138551887888456) (lf 95119098552453) (lf 95119098552453)) (lf 4362592289) (lf 1013431976714698912)) (node (node (lf 3288473609) (lf 3195245) (lf 3288473609) (lf 3288473609)) (lf 837765199746654370) (lf 128107132035269) (lf 7584161893)) (node (node (lf 118208171548823) (lf 139648178307096) (lf 118208171548823) (lf 118208171548823)) (lf 12282388643) (lf 12544200349672429731860) (lf 1007667)) (node (node (lf 2080595991) (lf 125356405981236) (lf 2080595991) (lf 2080595991)) (lf 9224227824150619963546) (lf 104576584825608357357961242) (lf 2089087))) (node (node (node (lf 73735) (lf 3473719) (lf 73735) (lf 73735)) (node (lf 30239321546787) (lf 117661971955796) (lf 30239321546787) (lf 30239321546787)) (lf 869298094524989600) (lf 1876069)) (node (node (lf 14161191059) (lf 3383707) (lf 14161191059) (lf 14161191059)) (lf 8707709976289488486540) (lf 1925325) (lf 7449976939)) (node (node (lf 88520954929301) (lf 126454307012636) (lf 88520954929301) (lf 88520954929301)) (lf 103915996881045) (lf 48934106488855) (lf 2023543)) (node (node (lf 18143888220177) (lf 12214730806) (lf 18143888220177) (lf 18143888220177)) (lf 106115557187741) (lf 68725718556701) (lf 1024113))) (node (node (node (lf 92918464454789) (lf 3195211) (lf 92918464454789) (lf 92918464454789)) (node (lf 8486322024707295297670) (lf 138553498501216) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 112713432342661) (lf 1062975421309026468)) (node (node (lf 86321931657363) (lf 1597575) (lf 86321931657363) (lf 86321931657363)) (lf 12819226795) (lf 14832738445) (lf 139104127639781)) (node (node (lf 1269787) (lf 125355600674856) (lf 1269787) (lf 1269787)) (lf 105015642841239) (lf 48934106603593) (lf 974953)) (node (node (lf 123705863938193) (lf 13087801408) (lf 123705863938193) (lf 123705863938193)) (lf 139100905906333) (lf 139103053717661) (lf 3416479))) (node (node (node (lf 918828891648401540) (lf 3162463) (lf 918828891648401540) (lf 918828891648401540)) (lf 128104447385737) (lf 8486430125394151096454) (lf 9076870068535266394310)) (node (node (lf 6641530511650192507012) (lf 17046757502) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 106114751733905) (lf 1008921229322190992) (lf 140203773485231)) (node (node (lf 85837127663781805736230924) (lf 15033794656) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 106115288703129) (lf 6510288921) (lf 17114816731)) (node (node (lf 8338730055520019054755) (lf 14362894422) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 106115691372703) (lf 140202699579551) (lf 3358995)))) (node (node (node (node (lf 4630585349) (lf 3244331) (lf 4630585349) (lf 4630585349)) (node (lf 125905424130181) (lf 14362001487) (lf 125905424130181) (lf 125905424130181)) (lf 106115691421857) (lf 6913040483)) (node (node (lf 11879456905) (lf 3457393) (lf 11879456905) (lf 11879456905)) (lf 97318390292621) (lf 7969930299079227113608) (lf 57731139051561)) (node (node (lf 118209782210711) (lf 100066027552796) (lf 118209782210711) (lf 118209782210711)) (lf 6863008549520194945170) (lf 121510330785989) (lf 13651140118577370775602)) (node (node (lf 10805829783) (lf 139650057355316) (lf 10805829783) (lf 10805829783)) (lf 35738222026805) (lf 14832853147) (lf 140203773386943))) (node (node (node (lf 1122439) (lf 3391803) (lf 1122439) (lf 1122439)) (node (lf 88859811084653856798556166) (lf 14227996756) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 811075) (lf 13134568226422340206660)) (node (node (lf 14161240211) (lf 10201653272) (lf 14161240211) (lf 14161240211)) (lf 3288719399) (lf 1925339) (lf 15906726115)) (node (node (lf 119307817394327) (lf 11544100904) (lf 119307817394327) (lf 119307817394327)) (lf 846776247694688404) (lf 103367511405016791359471638) (lf 974903)) (node (node (lf 87046201075363972919820304) (lf 13087752250) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 103916399599773) (lf 123709890977949) (lf 925793))) (node (node (node (lf 92919001391241) (lf 3391829) (lf 92919001391241) (lf 92919001391241)) (node (lf 10920940892388331929636) (lf 138553766936676) (lf 10920940892388331929636) (lf 10920940892388331929636)) (lf 125908377247941) (lf 57731273252903)) (node (node (lf 117108525670547) (lf 14227767303) (lf 117108525670547) (lf 117108525670547)) (lf 16040583343) (lf 778319) (lf 139104127590573)) (node (node (lf 87421711769747) (lf 139649252048936) (lf 87421711769747) (lf 87421711769747)) (lf 9076653869361651925158) (lf 53332287348761) (lf 2056315)) (node (node (lf 123708011454617) (lf 116561118134336) (lf 123708011454617) (lf 123708011454617)) (lf 9298023808193998979228) (lf 9298154428528259072156) (lf 3547567))) (node (node (node (lf 9961593105864873607174) (lf 3318163) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 8560081976655523119240) (lf 48933166964745) (lf 9076870068535266164902)) (node (node (lf 1237015) (lf 102264782405656) (lf 1237015) (lf 1237015)) (lf 3959857203) (lf 5704933395) (lf 1144045712696787118)) (node (node (lf 103914654638229) (lf 16912842876) (lf 103914654638229) (lf 103914654638229)) (lf 833265998702641304) (lf 119311441764505) (lf 2072701)) (node (node (lf 55528894275619) (lf 917571) (lf 55528894275619) (lf 55528894275619)) (lf 105015911309487) (lf 1843297) (lf 3293463))))) (node (node (node (node (node (lf 1204357) (lf 3522841) (lf 1204357) (lf 1204357)) (node (lf 95119098552483) (lf 13422420040) (lf 95119098552483) (lf 95119098552483)) (lf 140200551833775) (lf 123710025179345)) (node (node (lf 1433735) (lf 3457381) (lf 1433735) (lf 1433735)) (lf 1342130966160039970) (lf 99135754527523827993837576) (lf 57731273498697)) (node (node (lf 47832447049751) (lf 13892780056) (lf 47832447049751) (lf 47832447049751)) (lf 3691405331) (lf 14430134419) (lf 111225344864161882050265136)) (node (node (lf 8117414157133615939732) (lf 13087703092) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 94905178124558541550665754) (lf 123709622493337) (lf 139105067180253))) (node (node (node (lf 10000375941) (lf 3424565) (lf 10000375941) (lf 10000375941)) (node (lf 6641602578041397330052) (lf 15436734566) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 106115557105825) (lf 15504023779)) (node (node (lf 7674638256168252833928) (lf 3252619) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 130304007577741) (lf 647245) (lf 128108608659657)) (node (node (lf 1253401) (lf 109961632350236) (lf 1253401) (lf 1253401)) (lf 11363464594523139899412) (lf 990910679573217428) (lf 2056419)) (node (node (lf 14966579355) (lf 12214460470) (lf 14966579355) (lf 14966579355)) (lf 68723570860061) (lf 16846119067) (lf 1148553160883421374))) (node (node (node (lf 22541666164741) (lf 3547567) (lf 22541666164741) (lf 22541666164741)) (node (lf 127005875314855) (lf 126458199326806) (lf 127005875314855) (lf 127005875314855)) (lf 1613893) (lf 125909316706469)) (node (node (lf 46732801122323) (lf 1409159) (lf 46732801122323) (lf 46732801122323)) (lf 4228243495) (lf 14832771277) (lf 9224444023324234498218)) (node (node (lf 119307817394313) (lf 13087604776) (lf 119307817394313) (lf 119307817394313)) (lf 11437512784544503578662) (lf 8191327264458147414166) (lf 7986667575)) (node (node (lf 106113677910169) (lf 123157785346106) (lf 106113677910169) (lf 106113677910169)) (lf 139101174472885) (lf 139103322218709) (lf 3195139))) (node (node (node (lf 7379382255801213173892) (lf 3359063) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 92919941079177) (lf 16912449648) (lf 92919941079177) (lf 92919941079177)) (lf 8412670172895966150788) (lf 108203214782563847118569510)) (node (node (lf 99516071190661) (lf 15301927012) (lf 99516071190661) (lf 99516071190661)) (lf 11216124835161333678096) (lf 1958095) (lf 1135037413930401964)) (node (node (lf 120409073885339) (lf 1409091) (lf 120409073885339) (lf 120409073885339)) (lf 106115288719541) (lf 6510288981) (lf 8255266875)) (node (node (lf 2886000675) (lf 12885819456) (lf 2886000675) (lf 2886000675)) (lf 69823216705591) (lf 123710025195735) (lf 3244301)))) (node (node (node (node (lf 1335431) (lf 3277089) (lf 1335431) (lf 1335431)) (node (lf 125905692565667) (lf 125357748158536) (lf 125905692565667) (lf 125905692565667)) (lf 9371806279240076607646) (lf 1013431976714764496)) (node (node (lf 1187857) (lf 3408231) (lf 1187857) (lf 1187857)) (lf 129205167038635) (lf 110514274869385) (lf 7047274569)) (node (node (lf 100615582834835) (lf 126454038577176) (lf 100615582834835) (lf 100615582834835)) (lf 12148170915) (lf 46734814781461) (lf 974899)) (node (node (lf 2214846487) (lf 116560312827956) (lf 2214846487) (lf 2214846487)) (lf 7010609527555859234970) (lf 6376104027) (lf 139104999932092))) (node (node (node (lf 13221666949) (lf 3359031) (lf 13221666949) (lf 13221666949)) (node (lf 8412526040113556504708) (lf 16913129596) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 869299194305118368) (lf 15504007331)) (node (node (lf 10134659219) (lf 3416479) (lf 10134659219) (lf 10134659219)) (lf 6936768500368374268044) (lf 1695949) (lf 128108541542600)) (node (node (lf 10330573011789929414664) (lf 117658213859356) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 99517816152213) (lf 1761367) (lf 1859763)) (node (node (lf 8191210140627843104918) (lf 123157516910646) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 68723570810909) (lf 53332555767885) (lf 1040481))) (node (node (node (lf 79791760533807327459983364) (lf 3342663) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 6715398561535624495238) (lf 125359358771296) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 97926681079912863791333380) (lf 1062977070778040484)) (node (node (lf 29139004465157) (lf 12483354682) (lf 29139004465157) (lf 29139004465157)) (lf 12819243183) (lf 15906480325) (lf 68727060930661)) (node (node (lf 7969822186296669536392) (lf 116559507521576) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 105015777091763) (lf 9076798001593970114710) (lf 16577781975)) (node (node (lf 106113677893785) (lf 138550948364346) (lf 106113677893785) (lf 106113677893785)) (lf 103915996946589) (lf 139103322218653) (lf 3293443))) (node (node (node (lf 95118293082253) (lf 3539287) (lf 95118293082253) (lf 95118293082253)) (lf 101716705222821) (lf 98531217785703672605851654) (lf 131407143526599)) (node (node (lf 117108525670533) (lf 16912449543) (lf 117108525670533) (lf 117108525670533)) (lf 106114751766697) (lf 123709085556881) (lf 110620845065368920025317422)) (node (node (lf 981886983952621714) (lf 1695916) (lf 981886983952621714) (lf 981886983952621714)) (lf 106115288719513) (lf 5973385241) (lf 16980599003)) (node (node (lf 15235063971) (lf 1597519) (lf 15235063971) (lf 15235063971)) (lf 106115691405471) (lf 140202833862815) (lf 3260687)))) (node (node (node (node (lf 873787397950718084) (lf 3408169) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 125905692598437) (lf 139651399532616) (lf 125905692598437) (lf 125905692598437)) (lf 11806208975238779502624) (lf 1013431976446263456)) (node (node (lf 10805715085) (lf 3211631) (lf 10805715085) (lf 10805715085)) (lf 1053937981860438178) (lf 114912455598217) (lf 62129454227497)) (node (node (lf 118209782161559) (lf 92369446043676) (lf 118209782161559) (lf 118209782161559)) (lf 12282388627) (lf 12544182333624451366932) (lf 811091)) (node (node (lf 4228112407) (lf 126455917625396) (lf 4228112407) (lf 4228112407)) (lf 9224218816401005428890) (lf 14967087323) (lf 115457101795695841518534718))) (node (node (node (lf 188423) (lf 3506487) (lf 188423) (lf 188423)) (node (lf 30239724216359) (lf 123159530176596) (lf 30239724216359) (lf 30239724216359)) (lf 565315) (lf 57731139264581)) (node (node (lf 10403111059) (lf 3441023) (lf 10403111059) (lf 10403111059)) (lf 8707709974640019669132) (lf 1794255) (lf 7449960491)) (node (node (lf 84122774184073) (lf 10469900316) (lf 84122774184073) (lf 84122774184073)) (lf 846777897163571364) (lf 52232641470487) (lf 1040503)) (node (node (lf 35736342732825) (lf 138550679928886) (lf 35736342732825) (lf 35736342732825)) (lf 139101174472891) (lf 105181121531399715726917660) (lf 1024097))) (node (node (node (lf 92919001325701) (lf 3244363) (lf 92919001325701) (lf 92919001325701)) (node (lf 1384489) (lf 139653010145376) (lf 1384489) (lf 1384489)) (lf 125908377215173) (lf 1062977070777794724)) (node (node (lf 99516071190675) (lf 13422878792) (lf 99516071190675) (lf 99516071190675)) (lf 16040452267) (lf 15906480269) (lf 130307900350637)) (node (node (lf 32437673631771) (lf 126455112319016) (lf 32437673631771) (lf 32437673631771)) (lf 105015642742935) (lf 5973401685) (lf 974937)) (node (node (lf 123708011454621) (lf 109964048269376) (lf 123708011454621) (lf 123708011454621)) (lf 7084401006900703232156) (lf 139103053652125) (lf 3449251))) (node (node (node (lf 647185) (lf 3244383) (lf 647185) (lf 647185)) (lf 128104984289417) (lf 8486466157489704943750) (lf 9076870068535266394278)) (node (node (lf 7822122132367603810436) (lf 92369177608216) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 797232803100295312) (lf 1728595) (lf 140203773452463)) (node (node (lf 88521223397525) (lf 15302230116) (lf 88521223397525) (lf 88521223397525)) (lf 101716973658265) (lf 5973286937) (lf 17114816699)) (node (node (lf 1351717) (lf 15033983072) (lf 1351717) (lf 1351717)) (lf 140200686117047) (lf 8265145767599913156766) (lf 3391763)))) (node (node (node (node (lf 2483200005) (lf 3309867) (lf 2483200005) (lf 2483200005)) (node (lf 99517413499013) (lf 14362992726) (lf 99517413499013) (lf 99517413499013)) (lf 106115691389105) (lf 7181475939)) (node (node (lf 14026940553) (lf 3482023) (lf 14026940553) (lf 14026940553)) (lf 130304007577771) (lf 8560226109437932765320) (lf 7584161865)) (node (node (lf 6715326495144419672198) (lf 102265050841116) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 1482805) (lf 117112149942421) (lf 2056439)) (node (node (lf 12819112095) (lf 102266795671606) (lf 12819112095) (lf 12819112095)) (lf 35738222026781) (lf 14967070931) (lf 1148555360443678942))) (node (node (node (lf 1237127) (lf 3277119) (lf 1237127) (lf 1237127)) (node (lf 100616656707747) (lf 138552693194836) (lf 100616656707747) (lf 100616656707747)) (lf 1614019) (lf 13134568226422340206628)) (node (node (lf 7748434236364146507923) (lf 10469212167) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 4228259887) (lf 1053962173398220994) (lf 15906726059)) (node (node (lf 119307280507017) (lf 98967321215016) (lf 119307280507017) (lf 119307280507017)) (lf 846777897163456660) (lf 103367511432038939215052822) (lf 8523800679)) (node (node (lf 87046201075363972919787536) (lf 109963645616186) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (lf 139100906021037) (lf 139103053766869) (lf 925761))) (node (node (node (lf 110511187435657) (lf 3424597) (lf 110511187435657) (lf 110511187435657)) (node (lf 10920940888539839889416) (lf 139653278580836) (lf 10920940888539839889416) (lf 10920940888539839889416)) (lf 117111747289221) (lf 56631493189671)) (node (node (lf 117110136283283) (lf 14228185172) (lf 117110136283283) (lf 117110136283283)) (lf 8781505959783715651750) (lf 909391) (lf 130307497500845)) (node (node (lf 102815008792731) (lf 12081004596) (lf 102815008792731) (lf 102815008792731)) (lf 9076653869361651925142) (lf 5973401673) (lf 8389615675)) (node (node (lf 123708011454609) (lf 117660629778496) (lf 123708011454609) (lf 123708011454609)) (lf 1564735) (lf 9298167940976408625308) (lf 3383707))) (node (node (node (lf 1187975) (lf 3514795) (lf 1187975) (lf 1187975)) (lf 8560118005452542083208) (lf 57729259986953) (lf 9076870067985174806694)) (node (node (lf 30238247673875) (lf 105563317338136) (lf 30238247673875) (lf 30238247673875)) (lf 3557187619) (lf 14430150867) (lf 1144045712428351662)) (node (node (lf 121506840682645) (lf 17047060606) (lf 121506840682645) (lf 121506840682645)) (lf 864792845495894168) (lf 123709622509769) (lf 8389615677)) (node (node (lf 29139809902597) (lf 1597552) (lf 29139809902597) (lf 29139809902597)) (lf 105015911309471) (lf 53332690051105) (lf 3326231))))) (node (node (node (node (node (lf 1335429) (lf 3490077) (lf 1335429) (lf 1335429)) (node (lf 99517145063587) (lf 116561655005256) (lf 99517145063587) (lf 99517145063587)) (lf 140200551833759) (lf 123710025179297)) (node (node (lf 1433759) (lf 3506533) (lf 1433759) (lf 1433759)) (lf 102816082665643) (lf 114912455614661) (lf 57731273498665)) (node (node (lf 84023517438318590189256710) (lf 116558433779736) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 3959840787) (lf 14698569875) (lf 1007735)) (node (node (lf 8117414157133615939724) (lf 109963242962996) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 105016045559987) (lf 119311307448473) (lf 139105067049149))) (node (node (node (lf 11074117765) (lf 3473717) (lf 11074117765) (lf 11074117765)) (node (lf 8412526040113757855906) (lf 917583) (lf 8412526040113757855906) (lf 8412526040113757855906)) (lf 106115288670369) (lf 15772459235)) (node (node (lf 1543675923) (lf 3449251) (lf 1543675923) (lf 1543675923)) (lf 130304812884133) (lf 745551) (lf 128108608659625)) (node (node (lf 48929945346069) (lf 10469629980) (lf 48929945346069) (lf 48929945346069)) (lf 1387141674136010772) (lf 972894631594852500) (lf 2056403)) (node (node (lf 12819095703) (lf 13893025846) (lf 12819095703) (lf 12819095703)) (lf 35738221977629) (lf 9224371956933029675162) (lf 9408965512754617893054))) (node (node (node (lf 22541666230281) (lf 3178821) (lf 22541666230281) (lf 22541666230281)) (node (lf 100617059360931) (lf 14362214486) (lf 100617059360931) (lf 100617059360931)) (lf 55531042054213) (lf 130307766132901)) (node (node (lf 29139004497941) (lf 12080701492) (lf 29139004497941) (lf 29139004497941)) (lf 7449600047) (lf 15906513101) (lf 1941613)) (node (node (lf 6789122479188201341064) (lf 109962437656616) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 11437512784544503578646) (lf 9076798002144061571222) (lf 17114783975)) (node (node (lf 123705863954585) (lf 125356808634426) (lf 123705863954585) (lf 123705863954585)) (lf 106115557073053) (lf 123709890928797) (lf 3227907))) (node (node (node (lf 7379454313395251101828) (lf 3408215) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 128104447402149) (lf 17046683760) (lf 128104447402149) (lf 128104447402149)) (lf 1630279) (lf 131407277777095)) (node (node (lf 117108257235077) (lf 15436144742) (lf 117108257235077) (lf 117108257235077)) (lf 97318524526761) (lf 1712209) (lf 1135037413527748780)) (node (node (lf 837756402579759250) (lf 1597612) (lf 837756402579759250) (lf 837756402579759250)) (lf 101717107974313) (lf 53332287332377) (lf 8255135803)) (node (node (lf 11208532131) (lf 138551351017536) (lf 11208532131) (lf 11208532131)) (lf 96114251527134608856825886) (lf 140202833862875) (lf 3162383)))) (node (node (node (node (lf 1335443) (lf 3162407) (lf 1335443) (lf 1335443)) (node (lf 125906229436579) (lf 126457259802696) (lf 125906229436579) (lf 125906229436579)) (lf 1581121) (lf 8302034753247350751392)) (node (node (lf 1140957193) (lf 3457383) (lf 1140957193) (lf 1140957193)) (lf 102816082649251) (lf 119311039013063) (lf 7047274537)) (node (node (lf 118207768879251) (lf 10201464856) (lf 118207768879251) (lf 118207768879251)) (lf 12148170899) (lf 48933972254741) (lf 1007715)) (node (node (lf 4228128799) (lf 117659824472116) (lf 4228128799) (lf 4228128799)) (lf 9224227824150620029098) (lf 6241869851) (lf 1139548160517701820))) (node (node (node (lf 13221798021) (lf 3408183) (lf 13221798021) (lf 13221798021)) (node (lf 8412526040113757855876) (lf 17046683727) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 869299194305052832) (lf 15772442787)) (node (node (lf 10403094675) (lf 3441021) (lf 10403094675) (lf 10403094675)) (lf 8707709976289488486564) (lf 1679555) (lf 128108541542568)) (node (node (lf 10330573015638421454856) (lf 123155772080156) (lf 10330573015638421454856) (lf 10330573015638421454856)) (lf 103916265447589) (lf 48934106587207) (lf 1728691)) (node (node (lf 1318945) (lf 125356540198966) (lf 1318945) (lf 1318945)) (lf 106115557187765) (lf 68725987057749) (lf 1040449))) (node (node (node (lf 79791760605864921497911300) (lf 3408201) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 8486285992611741450374) (lf 126458870415456) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 117111747322053) (lf 8707908163813707907236)) (node (node (lf 46732801187861) (lf 12885426183) (lf 46732801187861) (lf 46732801187861)) (lf 16040468655) (lf 13758931085) (lf 62129722662989)) (node (node (lf 7969822190145161576584) (lf 117659019165736) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 105015777091751) (lf 1777753) (lf 16577781943)) (node (node (lf 123705863938201) (lf 139650460008506) (lf 123705863938201) (lf 123705863938201)) (lf 139100905971885) (lf 139103053717709) (lf 3318163))) (node (node (node (lf 95118293049477) (lf 3359067) (lf 95118293049477) (lf 95118293049477)) (lf 97318121808009) (lf 127008023060679) (lf 131407143526567)) (node (node (lf 117110136348821) (lf 16912539772) (lf 117110136348821) (lf 117110136348821)) (lf 97318390276241) (lf 123709085524113) (lf 110621361578709332567638062)) (node (node (lf 1286173) (lf 14228488276) (lf 1286173) (lf 1286173)) (lf 101717107875993) (lf 6510288969) (lf 16980598971)) (node (node (lf 11476983971) (lf 14227767363) (lf 11476983971) (lf 11476983971)) (lf 140200686117051) (lf 140202699612375) (lf 3293455)))) (node (node (node (node (lf 1409359877) (lf 3457321) (lf 1409359877) (lf 1409359877)) (node (lf 99517145063557) (lf 14227767375) (lf 99517145063557) (lf 99517145063557)) (lf 106115691421881) (lf 1013430876934635680)) (node (node (lf 14026940557) (lf 3285391) (lf 14026940557) (lf 14026940557)) (lf 1053944579064430763) (lf 128107668971721) (lf 7047258185)) (node (node (lf 100615985488019) (lf 11544002588) (lf 100615985488019) (lf 100615985488019)) (lf 12550824099) (lf 12544200348022960848916) (lf 811059)) (node (node (lf 6375858207) (lf 12080513076) (lf 6375858207) (lf 6375858207)) (lf 9224227823600260169882) (lf 14832853203) (lf 140204578824415))) (node (node (node (lf 319495) (lf 3522871) (lf 319495) (lf 319495)) (node (lf 56628540153895) (lf 125358553464916) (lf 56628540153895) (lf 56628540153895)) (lf 581699) (lf 57731139264549)) (node (node (lf 12013723795) (lf 3277185) (lf 12013723795) (lf 12013723795)) (lf 8707709976289488437388) (lf 1794243) (lf 7181459499)) (node (node (lf 101715094462613) (lf 138548935098396) (lf 101715094462613) (lf 101715094462613)) (lf 846777897163571348) (lf 103367511432038939215151174) (lf 974951)) (node (node (lf 53328528777241) (lf 139650191573046) (lf 53328528777241) (lf 53328528777241)) (lf 103916399665325) (lf 123709890978005) (lf 1024065))) (node (node (node (lf 110511187370117) (lf 3260747) (lf 110511187370117) (lf 110511187370117)) (node (lf 22542605918217) (lf 126459138850916) (lf 22542605918217) (lf 22542605918217)) (lf 117111478853765) (lf 1892455)) (node (node (lf 117108257235091) (lf 1105999) (lf 117108257235091) (lf 117108257235091)) (lf 12819226791) (lf 663631) (lf 139104127639725)) (node (node (lf 32437539397651) (lf 11275206696) (lf 32437539397651) (lf 32437539397651)) (lf 135802505322663) (lf 48934106603545) (lf 860249)) (node (node (lf 106113677861009) (lf 12885549120) (lf 106113677861009) (lf 106113677861009)) (lf 9298023808194401632412) (lf 8265136760400524181660) (lf 3482023))) (node (node (node (lf 647199) (lf 3277151) (lf 647199) (lf 647199)) (lf 6789194545579406164104) (lf 1646665) (lf 8781695141208057757862)) (node (node (lf 7822230218758660702340) (lf 11543969816) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 1466419) (lf 5839167571) (lf 1144045712696983758)) (node (node (lf 88521223397517) (lf 15436447846) (lf 88521223397517) (lf 88521223397517)) (lf 106115288604825) (lf 123709622509781) (lf 16846250171)) (node (node (lf 29139809902627) (lf 15302418532) (lf 29139809902627) (lf 29139809902627)) (lf 140200686117039) (lf 9371954918371161129118) (lf 3227927)))) (node (node (node (node (lf 10000343173) (lf 3178801) (lf 10000343173) (lf 10000343173)) (node (lf 125906229502117) (lf 15034081376) (lf 125906229502117) (lf 125906229502117)) (lf 106115691389089) (lf 7181492323)) (node (node (lf 11879587985) (lf 3359091) (lf 11879587985) (lf 11879587985)) (lf 103915460059277) (lf 8560262138234951729288) (lf 7584161833)) (node (node (lf 7895918115861830975622) (lf 105563585773596) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 1387141674136125476) (lf 121510599237829) (lf 2023651)) (node (node (lf 14966595743) (lf 105565330604086) (lf 14966595743) (lf 14966595743)) (lf 68723839311931) (lf 16846151899) (lf 1148555360443678910))) (node (node (node (lf 1368199) (lf 3350935) (lf 1368199) (lf 1368199)) (node (lf 127004935774371) (lf 139652204838996) (lf 127004935774371) (lf 127004935774371)) (lf 1630403) (lf 13134550210374361710628)) (node (node (lf 1220629) (lf 10470088732) (lf 1220629) (lf 1220629)) (lf 7449485359) (lf 6241755205) (lf 16040943843)) (node (node (lf 88520954912905) (lf 100066832859176) (lf 88520954912905) (lf 88520954912905)) (lf 1499191) (lf 122610110881943) (lf 8523800631)) (node (node (lf 88521357631641) (lf 13893058618) (lf 88521357631641) (lf 88521357631641)) (lf 139100906021021) (lf 121510733455517) (lf 794689))) (node (node (node (lf 110512261177481) (lf 3473749) (lf 110512261177481) (lf 110512261177481)) (node (lf 10920940892388331929608) (lf 15435956326) (lf 10920940892388331929608) (lf 10920940892388331929608)) (lf 125908377182341) (lf 108203214782563847118798918)) (node (node (lf 86321931657349) (lf 14362001415) (lf 86321931657349) (lf 86321931657349)) (lf 1450033) (lf 1712335) (lf 139104127393965)) (node (node (lf 120407194837147) (lf 12215222326) (lf 120407194837147) (lf 120407194837147)) (lf 9076626847213796245654) (lf 48934106505241) (lf 8523833451)) (node (node (lf 7084274890716363292816) (lf 123158187999296) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 35738356244535) (lf 1826911) (lf 3178761))) (node (node (node (lf 1302673) (lf 3228003) (lf 1302673) (lf 1302673)) (lf 8560118009301034123400) (lf 48933166948361) (lf 1908841)) (node (node (lf 30238650343447) (lf 13087473688) (lf 30238650343447) (lf 30238650343447)) (lf 3557187603) (lf 14698586323) (lf 62129856946225)) (node (node (lf 121508719730837) (lf 100067638165556) (lf 121508719730837) (lf 121508719730837)) (lf 864792845361676440) (lf 123709622509721) (lf 68727732019261)) (node (node (lf 55528894308389) (lf 16912449603) (lf 55528894308389) (lf 55528894308389)) (lf 140200551866551) (lf 123710025212121) (lf 3375385))))))
set_option maxRecDepth 524288 in
private def p2477551 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1fb444b883c97df086c13e4bed833e027c0454be588b6148a5f0c4ff0a512f761e28ae495af0f143c649318c4a115435286509257086c22f8650924b24ac49889250d3a24d2498cbdd12562f844978bf50afa19fc4948923117e2b5c5f7848908ea18ac49a869312621b4c3254ad797c224bc494892315122f944958ad712621a4c49a4ad78ed224ac5f0892f1252248c45f878d15ae24d434487bd1266247c5f6879d0f421bd41fc841b011613bc3094bf592562f84497867f1252248c49a86930d3e1a24498891512662fb43de87b30f56247c49b89390ed22fcc544878d15ae184420d87a097e71da431286f10da619d43cf86c50c9a08fc12183ef042a0a4a5f8c41b0f192fb63a38bec97df24ac5f789330d1224d25f7c92b0cfe18ac5f786730e8e2f925f7c6f117c92fb63d5893897d717945f4c5030a852f9e088808a97c713fc2914bdf8c4e192a574c0e70a4d2a3e5478ae892572f8c4958bdf126924ae4958be592721eac49a4bdd926e1ecc49a4ae9889e148a495c75917ba24b42aa892b1252248c49a87bd0f66247c49b8ae9122d2f765ee8be3925e2f863dd893497bb1d242a78929117e17a449a87bd0f66247c49b87690f3a1e8416d83f90116077430a861109de17145ee4bdf8f5624e439987390e7624b448d85e90f7a1ecc48f8937175f0fd45d74bdd925615a44924bdb813e0b3c0454bd9822a11bc2a44bd78c3618f25eac4750d5211c25e9c46f16ba1cac33c4bd189ee14e25e7c76307052f3654c831e979707340e789de979322bc42ec8a710b92ea61768ba895d30f245744bc78e7e0f941a34bc583b610ca5d1c58917452f0e5db808b02ba0ff41c84bb7850e2eda5acc37116b12f0622a864a977f1c943c74bbd8ea20d725ddc46f0a992ee6314864c976f0fec1c74bb58bda1e82403c7d9100d2ece10c833897631d2c1ae4baf8ed21e825d6c15d03591006200840301152eae2f487490f412ea61028276974f1c9c2a34ba585120e525d1c1cf02912e863b7877514d12d061f58b4096f706645bd4b9f8f5e24e25bdc391072a06745bd4b9d877e1e325becb7d01152e6e1ff835c96fb0a1c2008393071e05845be4b998e5614925cbc4e90c2d2e563b5876d09792e4e2e98b9187961e325c7c7bf0f7a29425c6c39b12c12e2e2168b8987ee0fe40454b8784fe079c1404b8587d20d725c1c24101152e06563851496ff0ea44bd4b7d862e00525bdc2d301152de627e87490a912c861e48b2096ef18943254b75879e2dce105833a96e3087c5b7c6db0c992db61058b6496d71d2c203835c96d31334265878896cf091413e4b65879e0cd25b1ca6514ce1da436d878896c31da43c44b5f8eea0e5a5aec46f0e9a1522574c76915d12d6e38e839096b30bb4108828096af278c5a789e096ab11543284b53847a0c4c1af4b5185f20c8a5a7c61b0d0618fa5a6c3f50e961e7a5a5c015169310f421f849e968f0c8c5a2ca990c7d2d0e39d82f906892d061f6808a967f221444e885e967b090459acb3507e22cee391836096730b3459bc19d01152cd61f8835896670bac120827e96631f5c41348098fb62022597c2eb0115220e4568882965b0a0413f81e704592cae103833496530fbc1c84b27861a0cd2592c3ef0f411fee27f85248f9f1f3c3fd4b238942127c261846496431e2c3c8876b151d2c7e0ed814896031cac3148b010a4d2c762aa8b1b89ee145258cc7490a8d2c5e3b48a84962b11bc33c4b13861e2c4606a8336961f0bb4108837104ed2c364bc82ed13c92c2e36d878a9613161c06b814c960f16c42b28518960b0dd41bb898293e327c400a4b0391ba28640454b0181ae005257fc9bb119a005257ec58903b6053a57dc0e90b0e053257cc7490f392b5e3b485e70f121b4c56b4af7953a204a57ac62f0e612bce0d2816895e304ac577c82d11661ffa576c07b09561fa4455885295d70d6c1af81a7023d2ba63c5878d0dae2a3a573c5d30f192b963b4878a95c717142924ae189fa152256fc30f01ba0cda41bc7db106d22c645988b095bb1894353867495b7068405a811c95b313f42a34831914e20c256bc6d909792b5611b866095a7172c2dd84bc95a31584504482b8fb620aa567c4fd0a852b360968acb90462b264568800958f2ab44144ac581ae14042924ac38aaa2822560c1d901152afe3478a0e957b227c38d4abb80f6013c3f388a90fbd2ae6077833a956f1d0c330871706911fc603682b68fa301ec3e887f0956b054c0d64ab383de094a558c1c903ba022a557c1ff063d2ab63ec886095570bec1904aa9856e0acc0f48298954f153c3ac4aa58aaa1d62551c37108552a862838730953f2204445c8b3111521064208a9d916620b23f2c005001e08a23e4c1ed0c6105c6000807b0f8a22ac3f4406b82e605c403581570fca1f1e00087c90f8d2a6e31e8a99904e2a5e44e8884952b15943ac4a938a061532548c2f906412a3e2de85cf09792a361fa83ff07a92a2e456885a951316e42e484bc950f01fc0408408950b17143c44a83878a1e2a540c4bb0bb51f563ea882494ff1edc4ea4a7d915a208a53dc67f0eb129e63b88773097929de0e981c3011529d61e381d5085d12e625c801494e708dc3308717068929c62e085d5097929be5198559146929b622a852294d729ac52b868914b129ae349868314bd) (ReplayFast.packedGroup 6 0x10544208c5c98d31c442894c6787462aaa627c23106bd2cc62238c4e902f2cc440b4bc98f062f242894c6583fe2972631c23d15d531760808745068d30fe234866298730bc4174808a951f0f0419a45718ae230e2402c76902822a3c51f47db8fb62012547c54f0aea2a3c50a47e98fd201ea5cac69314cd2c863b48a0314622e540a08a3f187e27a4590897c98ab186c32f4b218dbe2c8261fc769187530ce1e28c1781d20cda554c769187d2a2639386170986148a538c2f5085d298e0d2816c8faf1f5c40b41418ed2050461e475b8d321d622a0c6830eb106e6122835a82831da43ad8729078a05044ad837118ba0cd20a0c75b0ed2315452e8699078a1ca40a08a63066905063ad876918aa297434c8a630ed206e450a875b078a315452e86990a821ca419b82df04aa142c5018a31172a1dbc3b6876b0e4e1c742158433033a29c45548a890266050452a85f70a8e15946324a719462280c6198a70955300ac07a800f04521b7c3c88c1709a607840408aa88a831da43ad854114c70d941b989b712261f4e39d86af8ada1d622a0c769140628c45ca875b078a31a40fa8c5514ba1f4c12d823104c2010c0dc8a1511e61dac39487250e3a0cdc01586af18c6133424e84a30a82319c23a81410cea10cc16786fa8a831ca438e846f0a82298c1af8c09136d318e3b48a0314622e543ad83c518d206e450a850b0ed629c43c88c170996295424e84a30aca315c525858108de318a634c4c7098a1e42357c75b078a1da40fa8c550fa6096c11881b9142a280c5188b950ed631a45448a550aca31943b4825514621aba634c75b078a1da41188c5504aa06e450a8a310d5e319a631ca6318c603d2357c76b0ed21c9438e86af08de19f437d82cf05b610aa633c769122615b4632ca4b18af1ce43ac47d38ed225f43ad83c50ed2280c5188b950dbe20543e9885b0eb61da45188a030e521e4460b85a914aa15943ac8c570e160cdc05f851298ab1d6c3b481b9142a280c5188b950e4a1b642288c5498c71ca438e8231046e26dc1b2835f015a0cda630c21906e20cd2623c21f067506e63b4875b188e1da45018a31172a06e452e86d90eb61c943c884cb18ab194c10f897c9863032461c41b98d2e1da462f89b70ad2111c3ad81b903ea2cfc62380bf0eb61da45018a31172a1dac394833706d2244c0648c30967f1d64384870b0c7e2cfc28a41b98ed2317c4db8c5512b61d6c5018a31172a1ca46308c63066a0d941b489e91226012c61981b898c71d6c3b48c4698c31d6c3b48729017e0ce419d836907a2244c064893898bf15a46294c558eb61da462a8c5d842225f262dc11906bd31562b4875b0ed2316c1b38c5498b71d6c3b4872916ca25f262cc73b136d215642a84aa98af28c450187590e76305c4db8a5506ca1efc4f44c55936e314e39d8758988f0f3c4be41b98ad628c45018c170f2229542d481b9188e04c4564cac910b531464418814989f186c31d4c4d822a15222fec5fd0255311e2b18c469893111c58d4c47888e1462538ca7107961e42622c11506b930e60db804b026130b639b8a628fb304541b7835c8eb71f643ad4c1b8d3a1d62442c6a70c991f7606585148fb31da4501876b146230e23adc76913361dbc4e782fb140628c45ca89390742033c19088290fb221846228a630eb628542b487dd0eb21c2c28a844714ba306c53387bd189227a23eec7690d3a299a3adc76f0ed2273c1d080cf05f61d6c525832110421f744168a0314622e543b6876b0e4e1c742378885122616045ae8543185a03ec08a8113136e17dc1a38a8907be27a2442c76f0ed2273c1d080cf05f61d6c525832110521f6443088270fae22142b68c470cfe1a94354875914ba299c4ad87090e161ef40ff851313d2312e31e85a90d8e1e44624c3c912f9311e237876914621dac392871d0cf219cc16c86fa988b1da439b8c45122615b43ac868914cd31163b48c43142a30fe5018a31172a1dac61f8c1898871cdc2b48c418d1a1d6261fca0314622a2461ec9e918771ef4533475b8ed2280c518876b0eb6033c49c8c3994e230e43c883d312f930e63b48a03146230cc5ca4c37879607343c884d503151d6e3b48a0314622e543ad8c338dbe25f23adc7690ed61dbc4e78a0314622e5461982fb0eb530d609c827695132a240ed8589172d1d6e27b85550e721d6c3928321104220a43ee87d9113e218438d8759163a18d433f84450c962972619ca3114060e641d08c31927225f45388c2f8dbe1e42547c769140628c45ca876b0e4e2a3a616c7370e76298c4db811516b930ae11e835a90af116c32947cb89561f2c42b4c29846a0f841a24c278e4e113c2bc8522984b0b440f78298900721f44014c2388b21942610c3bd051a0ad260fc92b043609f43268651099a008c2304ac1838e2b0260ec11506bd306e36c8a311406305c60cca550f76299a60bc7910f161dac5444c158c4a1d3423786a50cf1304e3a182370689304639d8c0f8ade1d62606c6a704f1302e01a803706913026343823704b5301e398839709fe06840b44c05846e1a4412e4be18b7a2f82601c0cb064d30064598864845f0c441f48390844f089c003822e97ff134435e84bc97fb02bc5fdc59b02d12fe60eb82f306ee10c25fbc3af06160cd25fac7750e461d1c1c78391051a069437c87a2907b)) (q (ReplayFast.packedGroup 6 0x32c1908cb110521d6443e86a310c22844289860b09ee291a681c54f0aaa15b430a85e9121116662cc85950f41340625685d907620c44217886519fe2ac42ed828709a2134c1594cff807a00fc479874b06c533f665d87a1048233ee394835a99f31dec2858ccf06da33ac2184cf7801600f4001803b01f2051a67ac7b319cd33be0cb8ce518de33bc17482f119e233b42e58a798f6623ac04589fd0f5229e45334cf38f5628c25dac1150a8929e63a58a79176932be657808b062200f401f835899e30fd46788ced199133c63d488f2995f26fc6574cef99d629d2676c7b3145133ae3d983f519cf1ea45334ad38f6a2942453c1ff14b120963d98978832f1ecc0cb477d8eee1ae435e8ad30f3d065e0cb89788c0331f44ba419799ca065c3d987a918de18044d985a90e760be46738ce91396284449a875d0ad2033c3be832114b2209441488a710fa22bc4308c430eb21e0c28c8a5f0cfe1a8c36384450c9e255a674c3ad07462472673c77b0a1612b467482e905e223ac5338ab119cd33a63bd850b095a0ec44758a6707de1dd4217860315621e841438ad38e460e3a300ca291366284439d860105da33aa300c8eb078e07542198a750ad233a42d48ced06ee272c4fe890f14ce0e8c56980cb171218040368a590daa085415b4ced8e7633ae663895699d333a427284e314620fbc3d14ce983aa33a417482f111d6339c5334ce994ea0fbc5334ce787de0ec444bc89719c133963da8ce38f66294266fc6a30eb12bf657e807a97eb15a42b28a0a95fb1f9c454880a93771bc43cf48978eea2fd45da483d89c6137c30a47ed807a00ec57e454b919a26ec30589c28a8b1514390854a896b1d34237854a895b12b425a85da87cf0f9c41e807a8727225c3f6438d87261ca41c64c598e6a316266ec5650ada242a66dc1ff12e92df617c8c12913f15942aa8a4090cb16642cd839090b71ce439d89aa88cb10f4232482d87620fbc21741978f6626cc3d98979032e31ba411c16f0bb51e960678c9a8efb0eb406786008c1715f43d2460185f21cec19088251052229c43e88af10c21d6428985190e2218e43c14197832e1ea43d987b50b521dec5338a51145227f44758a5919ba1df43008a470afa1e9430588228efb1ecc3da8a51019e032c49a890f078e07543048957161a18de1bb84328c131cec3ad460189ee0be439d8c570a26216443088b310fa227c4148323064218dc3be871a832f1ea43d987b50b521dec5338a51145227f44758cdd032e182c3048601098a13bc66d87a514f22e2436386d5148e1e843d184bd09ee1c8c3a3859b0b761be449a82d5075a033c1cb8bc90eba272a0cbc77b0f661ed43d48a6714a233744748a2705f21cec23b85a91046291c27b8b7d0b12243c06581010a26216442d8861116622b443e882d10ca20044148c5d06922f44095812d06460b140cb801904ae024455d4b7d8ef6142c3da87a90f66208c5238a6714a233744758a290b52337c4878ccf0c2a177c2f68b7d019e24d41e38ce100ba01b417880a499c32e2404582e9085d2df666f890f09ee23ac4fe8a2905f21cec62b85130cfe216443088b310fa219441485370642319c2338399075a272c24c84a1126a1dd422c805d16f9337e27b873b0196040462b85130cfe216442d88b3115a2194400853b025a119c02184a090471ecc47589fd14521ed452887a914ce0be42d485e90afa1e940ed81d5121e24d40658823075a0c8266ec8eb13fa28a4285854f0aaa15b4523890f199e1e925d3cba70f41336e47589fd14521cec30586090c02131427787a514f22e2452387a10aaa1c7c3a38a5f19b619fc62b4cdb8c9a08544ab8cd98d1e1d6266bc69f13c933562378542902f0c8c40b825a8a1b1c54286863e99a7043c2a3464f842a18943274cd189ee144a5c1c35d06b604445c14ccf839a076c2ec4ccd805603e2665c1a70115165e2cb85950a8530b639a8c2c99930fcc1f8808a8f4b1d242f48615098a13bc53c87a4998f1a8c662c5690eb1330e27284e3134e252c51287a319830f746094cbf8e4e1e7265ec73b13612afe55f86a30d1a255255fcabf128d2cbe1798b2e99771d2c3d187a109ca1ca4360835b048a1be265cc405080e022a65bc4ef0c2932d608a814e8f4b2e243d047a38f4a1c743d14a8189662a02659c4f70a751776021825c8bb3177425885d897df01645f74cb18e1a1c2c64d48238ada032c414887d10c2144c38587590cfe15f44114caf919a022a637c7b313c9208e30a81af0196208c41488ad10fa20044308c6f0a32010c22284a2995b1b0c14a4cab84361932654c28903e5329e02f827e994b01b40e5818a8f8722a43e180008fc722943f14ca38e8e18b43984bff8e4e11043c6878b0b2e2ffa59ec36b16793286176842a993f026400f813f00c93276445881299370c84563851299330dc419e4c97875227a264ac0c70261324e2b380cb026132460ff869504c1323e30d86871812314431e413182622b2c1904c8d85f60e6c1904c8b85f20d22644c7210a45321e2e98524990b031c1d08320990713f42bc8524990316f42d34b3786be0d7416b8b3698ff0f044be4c7d8d2e1d6263dc35904ca0ce263cc5270e5e0cea63bc7370eb131d619c8c738e5e149a638c3c3067931be065813098db1c741ad4c6b80c2127a420c3df0602) (ReplayFast.packedGroup 6 0x3452696cb5b064534ae36387908d43012c3508260808b011412e40ab89f603f40554d1d80123472694c013002200244504d1f8026004400488a291cb1e343b687910dbe1b5c4ec8d1f0026239268ac9bf1a29349e06583209a4b0c3410583349a470c344554d159a3e3452690c30f01b20cda35ac5450a8e0104281850500261102000c6b5000220741424d1f8f1a1e443b5876d0dbe002268ec011002621ea68dc72b0a853466031849a9a2f004c00888a89a2b1e343c8876b0eda1b7c689c01300222bfa688c0130022224a47fc01311fd343e6008d0d98ba23541ee85df0f41342e41a886b0a753426328864d099a1182683c07f05e91cfe39f83449a0b1d1c37886729a07293434c89509a03068405a812299f31c9c2924cf78de218ac3624cad87d20ec41b68cf108520ba461c8111195933c61768377085132b6188835906ba1c743a7838f0512093a640c289095a004a618ca1f0ae6241259ccb39143d3086280852297e722a42b0889c97ab244c2b98a54978722b42b988a896bf0be4491832116b729f44174b398ab22872594c9130aea2852568cb2915a22402594c55d0aea2422537ca6f121615d45054a6f8ae615bc4804a038a8a151c3a684729403189c39849fd86220ffc5af49f986320c5c25b42fd85fa0bfc3e349f789a2133429449f586220ffc4f9c775071d27c602980a493db1dd459449eb87620ba417889a093a71c8c5ad49a19682022c0ae838c930b0c5c1ca49678e4e149a4a2c72f0a51248e17c83468cef19dc38f867a91ff004445f48e7887a14a2472c0111145152e4df854a91bb1a9c5f948d987762f0a044c083011123563a28b38802b23ac00a48ad91c622b2455c8ef115522a645d88a8914b232c45248a391a2228a450c8c7114122fe46e89f0913b238444e489b91ce226a449c8bf1125223e472888e90ff23cc43f487d918221f243dc8c510f521e646a887891af1db461048d389c22f5225ec8d9097920fe46b883e887f010421f48b3807e29ba23ac4e108e911c6270847088e71384239446d89b211b2235c4d908d511b621b846c88d710dc23544bd91a612f2009c0130979002600484bc8023004425e401593fa0052456c9f5002922ae5008014915323fc00a48a593420052451c9d3002922864c28014913b27cc00a489b93f20052449c9230029223e4fb801490ff280c00a487d928a005243dc967002921e64f58014907f27b400a44b7896e005221fc43f002911062208014895f12bc00a443d887a0052221c44300291ff641f87fc80f721ec03d400190f60002439c87b10f1188e45286228fef22943fb47c591561f12437c8ab1125212645588488fcf22a43f3480f9152203a422c8a910e5206642288188fdf22b43f747eb915a1faa41dc8ad107521ae43e886a90a321f442847f5913a226a3f9c89d111d164e4598592815722cc055471b91461c6a3f7c8a10e35188e43f86228b2721bc2c940ab8fe602aa3f5c7f5015501ee3f7807a8fcf1f9c03d47cd8fd601ea000c7cd00012e0e1b78b82983f002460f4bf38e8e2fca5e1c3111785109e26e842696f7158c6184b498aaa315a044c08916f52c062218b0096472d245914abb80662aea59cc5571671225e1bb88969513170c5444bd38e9a2f4a61bc5d5186d193e353864e984313fc6404bed8dae30825ebc68317ad2f5621f8bd4976f0c445db4b75861a2dd25e3c301178d2cce1b58b32847700dc11d46238876188a377c4dd0ddd113621a844c8bc3136c2f045e389b6178a027c033009d0136019804c88db00e4236446b807211aa084c0350211041e01a810697b713945ed4b6d89c62fb2559c30d16d9118621e846080cf00ec03340638076018a032c03b00c913c626f84f089e7137c279411f807a047a091c03d0245047601e811c94df0b445594251807e0942127c03f049d1be627286f8849b00fc1264253807e094a44fc89f14dd17de27185f68a1311042844463887a118a37bc4e50ded1bee27286fa8dfb139437e47c988861f22318c4430c6117e627185f88beb138c2fa4475887e11d2238c43f08e111ce21f8472824300f40904c9f85aa32b25fec03b193d05e60bc8bfc95b700f456d4cef89de022a675c61b0cc1333e1fa8430995f17a43084c6b8e9a11bc3394b3989ee040429c4abd88de31aa3fcc7f907270e4c03d415382a6061a3e2c7c5000129e60298276912f016c5d448958d321a7c52c4839916620e2430c09f1671214e31481f28ddb04641ae45d991662af2269c289071d12b63bb838e89570a2c0f9442789561bb442988ab1129065e41281970b52142c3bd8cef0bb212b463784d305da0ba4178886119e2109c67487b319ea243c4ab88eb0e9629e42b680cb0116132c2688cb10bda1d643d0867f0d321c943258a58884f134c3bd850b0bb20ba41788cf1095a0e0444b81c9084e32ba5b5c75102360d7244bc3b10ef6142c2ec84d305d20bc467884ad0f6633d4475889690c30c74285877b0bb2134c1748ccf05e233c4256836d19ee022c0888cf50e9617b45b5860b8e521e82269c77b0a1612b42ec8ceb0f52182c3018cf50e961e8c3d085990e52176c67f84d109a62ac416c82d506b6108c159460b8ef6142c67c8ceb0f52340467487b3095a17642d4843106d633d43a585990bb612bc2628d031396243c4ab88eb05f6))) (q (q (ReplayFast.packedGroup 6 0x76c0ff89bf119a0c9c557831f017e267417b836d17ce333c04d81509ca338cc4e68e4113723944697c9c10b8a34bc4b04e518e6e162472089b903b61a643ac85551386272c3d589cf0a9632ba5b3c36f16cd393e122827a9c9b0dbc088814e9c9705440cd814c9c9317145a2c5250a4602fc2228b45064d391e590878c9b8f1cdc3ac8c430aba27046e389c2857f0afc15d86609c8b0d7c3978b189c871efc4e24e418f7a272a71fc0c3064138f60fd87c69c77111c58e4e3983fe190271bc1d10382022a71ac625182a36f46354637839a18da305c3f50e9610b4215860b17b5382e2ca85991c161e72719c7b3139538c639c8e2f8aba1d62716c5750eb12b365a4854a846b155c08082f901962b346934171846a08cc0b84e2b84ae04b2434c1a90239157e3a181010abe11a4434853b0e321c541a48dd90cc521a63a1886d10d220dc3f983490e2e198a714c5e90a8615143938505023a069c3d04e278b2a17da6a1c63b1a86120a712c7210a4d144654585109c471d0c11b8c0508f2198a305c19b033e182a6a7c4471a9d388634a81ff04b5387e00f802b04f93876109806f056e0ab435e82989c37111431d460b8c160d726f9c3130e9e09241b14ded89fa26fc2e286110c2e148c29285e5098600b46f6878916d237cc2314e198a92150c0d480ad023938461088b648ec33844325475f82a202b409146cf8ebe1d8229bc4f70a6d1b2636486ce95db13f429147618ec22bb270bc0e1066d385607d85449c2716f42924ae988ae2ba26a2c1ff1a89384601784609c1f0be406585fd1a4d2abe17c8aae9c1b1db42de878c9c170fdc37c4e0983a2381e17984329c0b0d24577812c9c0716c4700c4f70a2614dc545886696b72d6c1a44dff955a20d26fec0cb16bd353e0658d4e9bdb1dac6894d159bfa345436b8dec9bfb1e2c3c8876b1bd937ee29c87ff025537e61e28c609bdb26fc2de8dec9bef06dc0954df5841a088425c4df3937e1b4c36c8d129bcf0ce463a830f061a379a6f8c6250cf137be39785249bdb173c6894deb843232626f4c5870a4d379e22f843c9bcb0e5c1c783b302d1378e1d4839f1301378616b82d90f3d2e0600c801b1701134e18b84d29bbf0c640b0839090d7317443588d4876f084418583b70669377601580f4970b0c445c24d4f83fe353c38b871517032e041914d4f83fe353a6edc237182619946ecc7f31065375e2928dd5805a118a6e9c7230e5a19cc33e86a903e20932677c6110c2e17b46774dd18b6e179c3084be786da33241ad835d04962f9a6e7c30906d20d7a6e6c313062a10f2181c303060a1f126e5c5610eb1372622a8dc50ca1371e3a485850bd22b3a6e2c72b0a4d370e1e384329b831c9c2a14dbf8de61e7a6dec2d9049936961e08da490d721ac41a4dbb92320f1c4ae4db9866e0cf4187830d043e36de111887a9b6b04642828b5c9637155c58d4cd18aae33426d9c5ed19c136c630984970c2136be283830f0e612176457885d0a3136b605f8b1c9b57282c2378a409b5303640c54da794b2284452f821f1b211fc617887f09b4b10b421982f1171113ee07580d9117d0c1e18384fb0fdd368e30e863a9b0f28445238c1514bd30a61808c2892430c0407f8d86917b22f44908aec9b1b17a46c64a8f843e2a3a6d0c39f0746260a6cfc3011825367619d830f061a00526cdc935079a25e26ccc575140d2ec61fa8bb09b2f0f0c1e089169b2b24bc06c80eb1159364e18788a49817302c4644d918c4a1a943264d8f87ea2eaa6c6c57d0c212eee2818730903f1d345dd42e5903e0b926c5c5e90c2536263148652806301bc0184d8787c60d1a6c2c74b06120d941fa835a9b0728b40098009002222aa47fca1911fd345e3b6876b120a002468b4d819a2a25826bfc76b0eda347a6becd7714b1313e12e80fb189d35ee4bc8d798dbe35d26bbc6d91aeb28a40098009002200526b9c7891ae3357c4bc4bd18e722f42472c8e512c535be1e9895c9ac335843c6497f8e7625fa170c2e112c535b61848365066935ae1e789609ad307fc5a84d17920a1dac3b68d168b1b16342898d67897e16d26b2c25b0032097a6b1c30906ca0cda6b0c3cf07a2245a6afc6db14b121c622084430e6112fe28984bf0a2916d63e588710b69164e27c81590b5616342c94439949a087c4b94435887210d428a4d5d8db61e3a2c6c4f90b1a144a57ec0cb191906ee57e81ba9ab710e421d85d8977f2efc3294d59843a0cf2367c6cf10a935361e48d4c9aaf02bc07b4d5588a21a943254d5385b61bea47fc00911fd35461e8878c9a9f18fc444888710562ab419187190fb93536219842d07e630e268fc9d91a3d34460048d109a9700d4019812c9a6f34dc2a44d49958e159a6a3c7f3104d351630d86870c79350e441884e9a831b643698d29931634a269fc0fb025934f635c86f89a770d6c1af81a7015a047a69cc9a70026002400888a48fff30043ff4d37823617dc2a145678ace03242d885129a6b003c00380f49a67087c5b248458ce619e416c86fa90170b3c37c45e38f3a0b6c3d04191820213dc2ab882f106a2a2c401886b0a2604b409588d50b1a011c0c881bb0bc6211440542b1812e0ac2698c743046e1a1c69845fd820213dc2b38821105230044018aad0bf934c630d86628bfb23542fe85129a2700246894d2f8792) (ReplayFast.packedGroup 6 0x7fc30d82f90e8608dc1a4882f1066220c3eb87f31c4618fa757c6870c361d0c11b8d691a8e198a74fc5b1019e13dc2a88c9a9d331ddc35e83969d2b1cac3254e85964216f43c44e6986ee016c0a34e0b810239a22c6c4350b192f663b98e0a81831d445ec40ab818202aa571c4fd15c51b9e3ba87710ee626fa370c6e109661b9a734c0411d5d163626d858c9cbb39ac7344e238d22388a242c7410909382e25d8e0a82e300dc0b84a738e8629ca72ac7451b95376e3a18dda970303445c04cef907a33ba2c9c7670b252c561b58b149c3b1cac74f4d3786d63a62493c0071c3922f649388bc99031d4469b49a18766268260fc31719012cde7438b3697df2fbc60f4bd98b022f6259dc6a71675318e0068c629c6b1a9471a4c8585f63212055c30501552cc61778e5c8d0b1a145984dbb8e963a12626c751189935563128d548fe30f1c3f84bd18aaa2f42044c07f0111316e3a88c5a9b2f1d4474a4d799b2e36ea27dc0ef09f535de36b8d789a3b1b4c6bb4cf78ee233da682c62b1a09344e4b68d1c937f26fc689466b807e19aa696c7771ca9234e02088d288eb010423a4473808211ca443ca3100123aca428cac90acd1c6e17c80cb1a5a0d2228acc5d106e1c6a242c55308d213dc30d8685088e18fc440888718022144556853b090a145407d8043017e0532761c0e5042e0ce2725ce4b02453b0614683949d7f02740314ebd88aa149a6fbc6d70f15156e080855b1bed3aee114833a8abf08dc2af4eb980fe016c75bc123029d3ad62db85c30025157e348855e9d6728c4009801110fd3ac626184f09d5f1be423984ef0c2a18340e98a809d5b0f4c36b87909d571c7c3264ea9848a1d3c6f84a7985e629e2738c3e906220d6a72ec21314f1386e3638e1a962b1aa43a7824508de2c5433c82f305d6397258ac2450d5239c458a4bef8d562fba738c72d0e3e09143548e709d4f1aac3254ea588aa2f7e3558bde9d333a647048cc89be31a9c6f84ea38da61e2a72ec72d16d52bae7438aea88e301042384b6b99922dac04540659cba019413e4ea1862209041fd835a9d3f148c292802d015a110a74ec3cb0baa1e4274dc72f0a8532861e48ca080a70bcc02982809d3310ac21682eb1c6d3a5e003801f1c3e00b41408651059618941294c63801e318a74ac5050232153261fc6850c3630fa749c02d08c12a7e54f865e9d2310cc21583f71c6d39ee2598e7a9d1f0c5408f4e8d8a023a2c39783389d17081c10b84409d13149c29284cb08c53a1e01e803f06bd3a16120840506b53a0e13c802104fd3a0635f873098c70c4c6314c2b862630aa73fc24506bd06864bd83a312b902d605a81a09ce339c41ad827f00be332273ec207042e21fa595c30d165539ee25d85d69cf31dbc18583b9072139de2d4878c9ceb11bc24f4e738a4a148c06e843c9ce300ec01f827e9cdf1af414a4e6d879a0cf2735c4e509c61e72734c08b171210c40cf87a08cc3186c34086608343068408f4e6781c6161c295428390aa0a0c3e64ae38aee2b8a732c5e70ee61e82033c067029d398e0a5801f029d19ae33584729cc316cc6684e5f862610fa6a7c56b0d36353a115c005001e08aa72ec279013609f272dc0cf018e241a688c3ad074e279a62dc31518b52cee312821b041210fc33c4929925234421accb3b06b139663dd8e578f56295233dc74d0d5211bc33d4e558ede1de46c14e5385a60b5c0f94e518db62b925ddc7730e922eea65fc4e109c613943a48cbf0a992c9e1078b2696230c3c1b98b10952712dc44e843f007a1d245494e49897a00440098441087e22742f487490a9a150c2bf811c9b8f004c6e34e318a0e02bc2d34e2b802200240794dc78022002425e831b10e136ce3b484e509c6137c514879d0c261d1c3a485c5144a287450c86891691345619d833907820df25e2ce2b0691152e2a58db286c30ddc17982eb1992022c088836091f7043458448cd822a1d442bd8ae08a9739044dc8d2f0a9623345e288fa919b39044dc8d2f119a371c68a87589bdb1d1c72b4dc78d26272a697ce33139934562b68d2e978b2584566c37707920bb45e249bd8d8e26f22a5ce411372250434c8e33139a34544e288cd0a961d624dec5a90f21152e4a0869903fe152c47d8d15138a38cc4e6816f063a153c2ba856d0ac226f44e089c30b8a2b3427e8e490a4a148c30d8457139203cc0568b5c919b1ce439d8735138626744e78b211b1d152e4a0854b137a371c4e086991c8226e446689c91ca2273c718899d1c662734304854f0aba15bc4e189c503b637b2718c74707ea38c43978313062a2bfc07389cb0f761ecc4e289cd0b0a2b8a718c36d06ba045471889c297cf1d3c5f348cd928223347294dc783fe1a640678c0f888e15a459f48cd8a96233432b8473137a1a646078dc71389303e39b854b137a1a64607454b8a9636ce4e28d158f76272a566c3991a2a25822a5c5891c8226e40ed8699137e23345668399075a25844e6854b0c2e184427789cb1b661eac4e7454b9a2a27040ed8b490a96394e4e78e518f56272a566c9cb1ca2272471989cd0b1239044dc81db03fe1a644df88cd0f56273c55487471ca6209c54b8acd0c7a1c243ac8e550aaa27042e28cef1caf1bd41fb879e9cab270c2a58d8c959b1a6472089b90d8e2a144b089c107922b343c84e538e8e)) (q (ReplayFast.packedGroup 6 0x28d45188a3509c22932777ca550b9a24e2775c5950f393b9e31282150ca115ae0f3824c89c315ac2704e0b808217a45d5879d1c1632e2514c70d14513ad62e78d1e9d23294c4b983c915c939d63b483d315cd39ae66d893a90d321a42a1469587921a52724c4fd1595137e26f8f128817137c2054ccb89be332a58ac4df16292cbe26f8b2e9c6f137c7734a5789be295a715c4df1d2137f626f8eb4856b137c15a4ddd89be3baa1b0c4df06c1375626f8e2a9b8f137c7244db389be371a5b5c4df16d534de26f8d369b4b137c71b4d4d89be36925f3c4df17cd338626f8d4c8013137c004401189be004261cc4df18711ad626f86b49343137c4d0401389be004a656c4df1959332626f8cc890c3137c4304cb989be32e25ffc4df19c1100626f84009713137c5c44b8389be2e0a59bc4df166d2e2e26f8bfe9583137c5604ab189be2ac25a0c4df1715236626f88d89537137c5a0408b89be022a53bc4df14ed1a56384870d0f162c2c3638a5d14ce07fc34a8a9b063d33ce02c84531ce9307e60f89b499db06040c5859b02d9330e49f89b3135e26a406586cc96ff2dfc4b1445d81da11742954c979a2224dc1d4891e992b325c5344c518ad631446934c0d96763032032c6a700c9314656384e0989f0efc7774c318a4600b42924bf18a4614945b48dd4968f2a5c31d40658c4a2cec5f78064920b002c00180f28b3f167c3984571920a15c259cc7090e1a148c29280bf088a2d1a565c57914d91b36384870d03fe1a543668a9b064528c65638d26945b1c3439983231052209c40187d7189e04b2511ca5914462842514c1b519292896628863e9447353c51d4a1f8a4a00b46e64a1d9ae2299250cc4550a55276652186db12e12416565832289cb174c2de85cf1251138e316872b08de15e45ae8acf190200f42ca8e1c89c3111c3ee44df943a28a42718a2909be1a243498a25144613843a38cf289bf137c50c84e50d5e2412272cced145a28a43d587bd146227640ed8db289bf137c51484e38f76287a26fcced145a28a426f84e30b8a184c3d587bd14622c844ec8bf109c9262e1848df88fb31d4418887d889cb138c27287a2907b085c793411d823a1532270c83d09c2139431286a70ce5252e0808dfc907b252c676883c92db05c41a4483d945a3cb44ec8f2f12da262c41e8a290d3e377241ec4df09c6153c59c883d143d2ce62fd8565167230c450c8723134f0dcc60b496d945233cc73589a705f23cbc51682550ed23c545128cc315ca20bc36388831a8a288c728896c9e5f3cb44ec8a2d079225b2735ca2d1cd61da47974e6b945239ac3a58cf29cd739ac797ca310f5628a217ec2fd064d3cb63de8a289e57083c1118f298a021102793c0e5067931c60708c7083df07bc1264f25836e3252791c30906d20ce259cca1f09c2138c2a78b390aca2b3c50c4f21821a0d7a622c75118891f8e1dc83368f9b01343f187cc9e3f08dc1a14ed184263b4278cc213004a0ada78bc21119311cfe180873e9bbb28743ac42bb8576097265fc3c51ada37746b14a1d89c2138c27287330e6a1cdc39d8739146228944d38a1d0f463c6465f872506aa19f241ec60d107a171478b4e298e9238a241ec1db10793c760ff825c814f029c1a44f1b86ce0cd278cc74b1cd53c5e50c856d120903f618280fd06913c563a38e6a979b07fc5e68d449e2717542e080129e230dc45954f0f8412081437146858d0a25a2786c89512ad3c260ca812a95ef157c5084251859609421a5caf718110d0e1a5870d0685102e20587b71e1227943d9840a9e17065c4ed4f0987760a2418b89f319ea102a5d2cacb02551f7e2ab87de93d7220c6a247df89ee040429d42cf859e1bea3e1c7c30fbd102e2058289001a001c5d283bb062e3c2478587bb0f7a3b9c3c882b30b9a27ac4ef4f09877629946bb8791056617344f58b8f13c93bae1dd8289062e3bac7848a651e171ef43d589e713e629a2784c28907760c5c3db87b319ea27cc4f24f078f6e31ba782c7b713053c0e3d58a64983f0ea44cf440b801a001c5d283bb00e2102c60f4ca9847e32a2780c7af13cd229e4ab88a7132d3bfe77c8a649dfb1ef44f34efb8f66255a77cc7b713c93bde5298ef58f762992779c5730eb13bc62b98c529ddf1dbc5734eed93ce394e3de8a64856b083452b82b490af083436e885694af1b5452b498585f23172205c289001a001c5d283bb062e01c403680131682100431789850eee068c46c840b1ca60b6c15486c49dd700340038ba507761dbc2e9878f1dcf1b7c36b801294af1b74009468b9dce3ba452b868b14b13ba6343869514bd3b9e4a989570d022552772c44f0ba2148a771c45701da149a770c78b09a21e320c4c18503120254039473f87ca1cfa76fc78d0f121b6c1ea4edd8b7a173c69c42fd819a0bf276dc3d30db61db43c74ba5877605943bc89f917493b6606585129daf1ecc4d949f387de27ca1f5c3eb07193b562e681410f193b4e22f89449da301bc15b4d93861a364a44cc07b11313b3e39287a0930b1ddc4c24ecd8f6a26d2765c77902ca0e42256c6bd0959332e01d8433085a0b3404d8cca9d9317a4669c50519a51f1e3de89b283fb07f40fb87c69d8f1d1c33b86730e4a18b45a68ded04993b161b6835c9d6717a42bf861095df2bbc1a34ca9862e18b41028ca89c47) (q (ReplayFast.packedGroup 6 0x17a45d58e650f461c9c3b886f51b062ac43848cd51e651c262bb8a888c7b1cec092831d0ed218f42f48f5917560fd41fc83f7135e26a44658d4f1562022c4d184ef0afa185231ec7690e721c243868a431b1e07fc34c85c9189628cc0658323104e2a5c31e8ef712e1312e3b487090e1a2e4c542878d125a1b1c1cc80c70c7a2a641904b9188de38a259cc4e709c61a5439a870b0e121c345348a5d0e7207fc34c8a4b167228fc065856d064620a44138aad152e312c76c4b398b8a13f42bb8b388d2b049418e870b0e1a1ccc39b87390e761a545c880cb0ada320439487690eea1dc43b989b514c2292447789cd1b060fd42f487a30dea2ac46818d8b0b52172c64d8f65874224da681c4ed098e130c0458b77023619a41b14c818e761ce468189bd8e761cdc39989bd1902363c2f48bab0f3a0fd41fc83ef136218943788d390b72140c5dd85a71e5f02e40b34d8f8e721cdc399885b148a0fd45a68e650de2287a640c5c919012e4639c8b910e4e1da43b88773147a29246c18f5f0aee170c2914b918e761ce45c88d03936a363c5244b918e762e447ac8bab07ea26a25c8c7390e6628cc42d8f2d150a0fd43698e65143f00240088013113926f62e68b908d2b1cd45348b21137a1a544be49bd96420e64585897c8ae3171427e85770e62287c57644e38e161c3427180cb0ada26f42b887b5125e2dee2d983ad193515c6271856d0196139c38587090e1a15c45bd8a53149a340c0ff83231052209c5568a971db218f42d489731def1b1c6a4c3c90f212dee2b889bd09c6032c18e870b0e1a1eec45389351a920c8a2b8c57109c615b4065873b0e721cdc273873316f6293c52089ad14a60fd43b48b4d0f421bc42f78c651dc21b641cc8b610b5232c2632c0110012004c4564b7b937a138c63287bb0e1624d4508856715922dea632cc650e6e3d72632c633137a138c065870b0e1a24942b3886310560c8c0fa87bb143a36422b8c9bd09c615b406587350e161c3452a8a69127216c42b38c9b10c60e64415857118ca0c8a4dec9bd19c61ed44decf2f1dee138c2b680cb09ce1c2c384870d14a6293468183cb03fe26f2797cef51dee138c2b680cb09ce0c7438587090e1a0f2c3dd875314b2229c4dec3231052209c5568a971db226f431e4ef798323bdc2738f2f14a60f2c58589729e5f30642738ef507962c2c572878d1dc2339636985c11a25306639a8c188ae3138c39a814116163cba271cce509c615c477bc7691ded2b2e5658a609ec7002411245718ae228d47b0c7bb14752b2e3da8a4e8ae315c45658ce29ebf117c22d8f25897a3a46008801308792b2e3da857189c62b2c77b84e70e121c345c98571125e293468180c703fe0c8c4138a970c7a1b1c748457189ce2e4c79287bb126a031c18e870d1422229c2b84f258e6e3c947aec7bb14bd3cee00880130012226a792c57309ce2e4c18e870d1e4a13f42bc8b5d01f61eec4538935018e06dc5d283229e4b1ce45cdc7bb148d2b2e27184e717363bdc39d87390e6e139c3998f3b0ae62b2c7924f3b9e5a293c52089ad0c4a13f41fa8b4d0e621e843788315062617bc00488ac9e4b1cec39c87370f76291c27e8a5f0e6618943988a11136624d4188804b13960e847924f2d8b9e320636c8b6097ab1bc45a64acb8e721cdc092831d17aa1eec52f86250d4a2f045238d1d09fa16f45654bd5949e290427e8acb0b7a3cea5cdcb931ded138e39a8a55147e138c5908b9a89c71cd452a84e709c62e6e3da8a6889c71cd439c8a4b024a2f5452a8c2d18b21ccc2718a1500962e6c7928b9312712e6e1cc878d1dc21e2c2de8f2c89c713f4271857908de1cc46da8c81062616f4618887e945b18a439847f588b61b7432a445d8ba21172273c4e70eab250c3de895689cf1d547a98f37145a139c6b9470586222e6a273cf5d13b6032c39c89dd0bd21cec4cf873713c61cd438687330ed21e743d086e90de20ffc4f289b90d3e3d7c4ea804b1a9e27847b08d27196204c441385a9035e1fd43c486130d8e1b6c27382e10e093d861cc83a11daa247a7afc46f0afa2fac68f85c909d218327aec73913ba049418e8f591ae731bc4f34a2d8f6e28b266ac57d19a928b67a98f5d0f7a142c79b8a2d144618cc39c8a4701961cec4d98a650ed22eac1ff89cb073632c42d48d72945b3cdc7a987bd0e761ce439b8f5b1ebe29947a98f370bd21ccc3b48bab0f3a0b6c7a9857d1e6e17a4092831d06fe3d743de80cb0e761cdc52f89b3112a2964453846f096a101c59f803d06a611140458a2d09de010c24d4f5f94ca15f42f48769175611dc52f89b31b0e0d5425a4f5d8f6e1ef47a98f3714ca049418e8f5b1eb228ea7adc739148d3d663b485e909fa15dc2e28ae3163230c43c68611015a05ec0794f57815a03ca7aac24915d53d4e7a18f51971e277a7a7c4570a553d363df8f4b8f6a279a7a2c7751e893d2600988789e8f0ea41cd8c1f139a2e847a2c3110e613d0e3df8f418f76279279fc6a30d3e284279ec9430f7e254279dc46f0af213f422a8acb0d4a149c2e785d31a0a375279cc9dd0f7e290279bc73513d21cd461d4f35807a01042a44f3392b23ccc509460b8c162d32799ca5b1a9e28f2798c03d1e613c963868f249e6300fc1ac4f2f8e6a25f2796c8871e2b1b5c4be4f1396422b9a518c70b0e1a) (ReplayFast.packedGroup 6 0x28e63de8a4694631ce40f087691756272652389c18f7a2772496c3d314ee1b8c26386128cf71bc4315867c82c71cd459087350e72292c02582450b5e0784385870d0e66058c2b88a3f019615b46938cb1105216a455687dd088a1e2433d8a1509c2297435386250da6354c33a45718e6a1ce452588f303c2012c39985c50aee13f42b88aed186233fc316843d1b6a2fc20b1c7350e72292c4f488f3009609142d781e1063a1c2c3868733138224b451f80cb0ada349c65888290b522ab43ee84450f1219ec50a84e114ba1a9c31286d90da619444438b3b0bca140c2d381631dbd19ee2be86a908de19ec24c8beb0d7213a4443492d8ae21cb4496836293831cd439c8a4b11e6012c12281e10e1a1ccc188836301f624b451f80cb0ada349c65888290b52200c09581b5173a24e2496c5c50aee13f4398862d1c3916be2d7892d0e6e32f2496c7350b5e30b429f81e10e660cfc72f873713c60e6c4e089c88b5f16bc496873b183d24b639a85af18b20e640f0804b024a0c7439d892d133e3d641d389a91daa246a2d7c1e100961cd40928733067e16bc64a8e5f125a0ea44e0c3ff17550ea618e89c11b420ea44dc49c19b1e279a496c73913ba0ea449645af867e0e640f0804b0e6a049418e87330ef616bc72f892d1eb22eac1ff89c11daa24ce67988d9874e0e6c48e45af8ef60e642fd88f313d20e9c1cd89391dde25f44e78ba1195223640e982ef00da061c0b2816110fe084c4f88bed09da221a0f0c04b0e6630640f087370e763d4c5188a391362293c065856d07ea0dac615889b159632c42d785b114c224cc1e58ed895970fd41b58c2b11360e645658ed98ed2182a44dc00b0006226a518cf530e761ce40f08c19009604943998ee5148226b412283f506d60d6462d8ed9007a2c54505806514613b9639d89f91dca15cc0f08efb1e66032c65885af1de93cce6c58a3c9df71ccc025824518323d4c1fa836b06b61ca41ac803d01f63b942b9870d1bda1e8430581a907962cbc0458431035e026413b81f5063e249441480c7100604aa772c733009630647a98ed90e7627e276cc399048a0fd41b5835906b600f4394860a9d071efc4f14e5f863a1c9439387690eea3d1c4f38da11371363e1cd89cc9383276c1cd89c099e726e41d0891e925b1ce449689dc83c3078439b8f530e7626c460c8acb00960dac1fa8ca112ed291636986528a7f1cdc39c8a4483c33d4c60c804b024a0c743998d8f0e7614fc4d6824519e60dac62d806503c2338c529453f8f6a1cec29f89f98f7626ca29fc733009630647a98d8f0e7627e4092831d1dea07861b5824507ea0d6401e811b165e0d6c3948c2b19e613f45c98ca117aa1e8421881e10bde14fc04c8bf104ee173c004822c9bfb1cb412286791d06139a4fcc4fd0d4e18944958e5f136a232c3b48b9311ba3cb43988d390bde235c4fc8dfc9cbf09141fa836b13860d6a6fec7a103463cba6c7cf531832012c092873310b609141fa836b06b60d643948315023e06a43d04cf3848a13f42bc8db508de1aa433d8f350a8619e468285ef0f2e1cb4316887119e60022681c525091214a267fc6a70c4a24ac4e1873099871efc4d6492d8e721cdc399885b148a2924122892c9903173c6324a239446296434b8a1095130ffc188836294471a743498a0c938709142738df0925b1da41d3839b125a270c1ff831114462a225bdc24101152a261df8390944702d41b14a0f8b821e32384c4fd0af23b9234ac5bd110d18f6282873089cf0c5472f404b8e6a139c025895b0e721cec4a7893f07ea18f45d587691df6256231ec04b09c725443dd89568097139c207873309c618f434a804b0e6e1cec0cb870907ea216c4d889a90bd216dc366c6cd0ee21bc43ce4709881e065c3998e65190217a45d587711b161b362e185771bfa0024008843f159d012e27384e30d2a283c31e804b07ea0fdc39d885b119617a455886110aee330a025c4e709c61a5431e87370e12012c0658a390f66288a025c4e709c618f450786950e6e1c245bd8bab0eea335439387330d9a288c51c856d1512012a511c4e309ce1a5431e8a0f0e122dec5d587290bd21e8c39d87350dea330c5118cff1562363266ac7b314b12dee39c8a431466032c5bd47098e663994092831d190217a45d584fd0aee1e8c3b88caf1e6a33e40ea87091ba92dee3668f5a8e131c9c2f485770e122dec37a8ab097ab1dc45ea4a0f8c7a138c273840f0d2a1cec66a87710ee6283c3cc83f507f20fdc42d88cb1a72022c558870909da26a40cb8612941f1a5466a87730ee21c9c31e84e309ce103c092831d1b1e283c0cb8d031b171ecc51d4d038b86171c2bb8f5f1baa149a507c4e709c61a546c78cd50ee61dc43ba87270e521cec39b863d0e6a1ccc76c80cb0ada2a240258ed719fe340a025c5e9126627240ea8c671b1a20a42398a0f1006012a681c5e90f461bd45588d8b0f66340c6ba4ef78022005276cced90bd21e8c51c89a911fe1bd467f8d031562184a76cc5771ebe2bb26c7cc810c7934fe3d98a4699ab1cec27386950c7a33541fa8ed699ab18f42718695175632063d98f5a9897153c64d404b809634fc2a64b7b8a86183427484729673170c2c18b9695131c2c3868b7a8d2b33d431ec4e309ce1ccc34a8b390e6e1ce439d863d136a298452488ef07ea))))) (q (q (q (ReplayFast.packedGroup 6 0x15fc2a387270a8a01042d58bab05b6246c65c44e3894214fc39b873b1362012c4868115185a1ccc27183f506da3b1479887290be62cf44e145f38e6e128439d89b10096243429f811509c61ccc61683f51d8a0db4189872906b2378412744e389421cdc74144a18e76012c18e87331a9617cc271863d10b623e449f88cb0bd215fc2508ec913661ad4207837703b632bc30a84c509e202041798bf9174210cc1f788971352065c56589b4912f05fc2e280e707b2229411f88968d6b1cec31e87bd133d18f62718d4b0e661ad412289c90bd218f408a836f0afe391231ec7331a96138c35a89c90bd218f46cc49c98d6a352c39c804b0e6624241b78a4713920fd468d8bf91e62044451849c98e72270235ac4e30be6352c39c804b0e6623d44a781150bd215fc58c87271b6a255c35a87b312b1138e39d84e313f1270e5fc870d997a1e82250c58108de01843548abd1a0a12842618d390bde2fa2271cd4b0be6012c70e870d1c820fd408a8d1b09c51c362f987390e663ce408a8f3d06de091468d835f18b60c4c7a182451a9622b40018cb9166225ca383c72d048a1c1c4e146cd8b9e2fba2f9cd4b0e72012c39989c90be61c3436683f519b60db45c2816299b72444667c7b3121d1b3638689c91a9617cc207873b00961ccc42d88f9136a17a42bf81db195e065c4d48dd10d992e1608a8bab0afe1e62386c9c91a9617cc39d804b0e661c3442d88f90bd215fc0ed85ab0c2a184437884c50b7234e2386c9c90be6352c3b4873900960fd45d5890906da076c7988ce112e117ce39d870d0be63b344d645f38e721c3472f804b19b627246a5831d0e660fd41b68f31022a2e147628df306b22cd43948315049610b42188ccf0f42051c2f98c3907b2037c43d4e5f94821ed45244cdb92161ed4488475392f60f1c49b470d8e76012c3a98e1d1c8227e46a589c90ed237b412a831d0e1a1ccc1fa836d169a368479883c90796307c21882df05ea026c08a8ec506b2051c0a7872d062a08c433480bf0af6205c07c81f519b600b43284e418e723d6c3dd8a4093f327e44d64e1d92161eec4874e0b87922c2a6d0c3f506da3cc476c4bef8012004c5f749c9809636844e48f530afe363a6d0cd4b0e761ce43998d991ea636844ee899f0bd2045458c87271b6a279435a8df18f66279a35ac5e90b561bc435a4da19b4210d26e3c7710ee6004a6dac6f5080a1e9a6d0cf531b32352c39d87330ed236842f4879d0de21bd435a803d022a2b0475985b90b9234e235ac5e916321514281804115823acc2e480090d69368639c8a389b33012c6c7c8fd0f7a243a6a9c6d50ca5352e39a8c590096244c4798739149604546a58f37166b0db460f824b1669352e79b87350096244c62c836d11e625f46708a288e170dbc122870b1be2139c1af4d1b86de09141ac4cfb848a0d824ddc771137533ce6658150999f10c43d0809b197b17cc0454cb18eea377a64ac45f18a308843294c1f83ae07140454b85822a2e1260cc7730bde1e72018c0df00612dbe10a8b6e97df00444544ba182960544089805b01152e4600480110026223a5b5c3bd0f152b2e3b485e90b5616e42e486f11b652a360048dc694eb25cc36b8c648f331ca4393835d0f32151a518c24506de210c045872d137b1bd408449af822a15fc2f485450a8e13f43938e0a92372b0465b489b8db6194a421ce8719722e0a3fbca011ebd014602881508f8f0174045470b80aa0dbc122835906be37f470f8861028d1c1e3538bee8ae30154731814d10c200ac13b41e18eda3d7a054c0d31145012e399804b03c202a439b873b0ae21c1c29f89b10bd20fd41b587a118561ca444d88428e0f1cec399804b015215c40f081250f8e17a431e87071dae26d2383c733024a1cd402581e101521cec2b887c70e0e17a431e87f713460c74385870d0ed23d644de89a918a226ba383c5e90c7a1c1c4da83a3075a26744af891b07de0bb453a47078bd218f438389a907321da45d583ef133a3b541d0891a8e0f0c747ac8707136a0eb448d47c78e661f1c42d45718e6a15c4514ca6911a71ecc53345718e6a234c51f8c59185a2c842b848d38e6a012c0548c5906d61ccc61682451ce2273c0928739149623cc58a8a2911a6297450a870b0e1a3142514c8f307320e8469b893891a70dac1228c5b162a0192421cdbb16d62ac41798cce8fef15f45c847c7848a0fd41b5863d06b20d6c2f68e8e8e0f15dc0ea85c7195d18f612283f506d633ec3d040a981521cdc2d7c9e30f7a297a054c0a90e761f1c4cf45ab8ed21e72270c56d1b3102a60548d73015210d63db8e5282c734fc52441098cfa234c33a40a9809609142d781e10e161c3439981630ed228c456589c90bd22e845f6856d1a4e20a455687dd088a02a44ea84e102122782054c70b0ada1c346938829155a1f7422280cb196216a4399804b03c217a43b4879d0de210141ff83dd067e0c743c4878d01522a34084892d082b002c001800d05071ef400a4109848a1a9c312865104362cec4e1863c8153032c2b6870d1a4e20a455684350e1612fc4018d4b0faa210c410883919621ce438383d3124a06d451485ab1c8204ac20a80930f7a0e0c1c281930152042451387f705052fb64ed87bd14752e862be86a908de346c33c49c98e722722565c73903c2049418e8f591391) (ReplayFast.packedGroup 6 0x3ece076818a9f6330c47394faf8a4630c406d843c9f5b03c406e80149f570cf419a830d09f53d9e22a86ab16aa3d9c6e44f4f81ce3d3a7d4c45f01ce14aa7d3c02f0879154e06785529f4b13fc7af852b01ce110442b80129f473d7c2914fa181ce0052028c0e700a13bee2e885bf1df53e7e07880dd11513e76524811512213e6e3a7824506c539fe1b3874f1cfd2ef61b38bbc95df2bbc7c842ff81760bfa7c9c009002621c270bce1701c20dd41878f928f9f20443e78106993b0c043b18c9d0e7d3e5606783a7152138563538f948e871d0c70a4f8f8d2e33122a8c04b0aa11c2e3a7870a99d71d0c67548438e96210a271c74f09c52af63548abc970b08345c249c38ed22e4a496c5cd125914563a28514921b1d244e143ab875624326f1c3bb1f1d15462a88de28ae3000c2b84cff8e9e33fa385c6a70e153a5e10d8e9696bf012c5af4f9980961d626eec3cf1bb933ae3438cea93f31d144fc484386de210a67dc74f19f5138e18984e28be71d2c2f94dfd8e4637f23ccc74b0f312af62c08abc92971d144a54f9783fe323a711c6911c451c6e025871a822f0c5408b4cb783b232da574c58715d13bee1dd8efa9d870dd47614f718ed21e32383c7230e0d3d163a58f449dcf1a9c7734edb8b823b6a734c1d71cd1215e31488569ca30f2472849238096248a7b4c7511ee13c5e2fd8f68987f171461f473386221cca60cc74918312a263a58a888e0b1d2c38249bb8e8e26ea33dc7470cf528763198a1c9e230f147884c7187823c5a231c37318e10b46267846283df0b440f74d938612364a7cac62516dd046e01e811b01153e4e7c1833c9f2306d4064812a9d6703ec659490d881e0e7c4868eb3123a39b61ba8e6c98d31c446344f8f88163e3a684c555148d30763a88c1c98931b7436a8d28958f193468486dd0daa00222a9c55315222b1c62446318d7618c2693c2f91a4d3aee37186bd06160e5479b8005001e02bc75d4f498db2344a617c01100123d225cec5c9185d03ae2e68b9c81b324dc06c80ea9f1f06140c5816100de005264ec3830477079411d487590ea1782019c039006600dc64e825e9df73bec3bb8010822f045c0ad80bc9f1b016c0a84cb78b1232da560c5891582052c0a881110f8d3e2e3638bd69cdb08447364f89841e088c00a4f87886e10ec32f4f8589ee155428941b98e9e06e27c1cf830422081c10b887a9f0724ec10e820b10f92ee61078bb881d703ac49b4f81936a0d9c4ac4461805211827b8c5050232151a075c0eb1155359e2ea8f708fff32cc3ff812c98d3359c6344ddd956637727bfc217040e00527bec0d901d600527bdc30f10f53de61848367066d36063c6876f1b013dde18483671c213dd668b86df11ed3dce36f8d1e9ee31b643c74b9d8ede2e727b7c78d1dc221942eb4449889214627b6c6270c993dae36f878e909321242264f698ae633744834e6d81c239b2747c0e916260cf419b872f061a3a3c574887e9e4f0dd45958b131cfa3c9c43f4f2b88aa3cac4984c7988aa31e4795cf2b0a4d3d9e0738b0086970d2c6094f5b962622b2522c627148932ae31386d31955384e27f8e129eab0f3c4af4dd79bae2bb27a9c7a912f53916108833c98ab1a0c62a41e383c608ea70bc3751c2d2cc61df8b309bbb24bc6ca8d21146328c419e4dad888a36b22eec0d71c8911760fa85dc851b37741dd872f0e4e13fc2808441071e117414680089e6f0e3c79b83949e8f13343714f438c5a0c5c7014f3981c624923f1cf39001e1f8a79ec0e500293ce63b7830b07721f8c19a81ed03d21cc41c783950a063cde0d181689ab303946ac4f3582261512550c319154135be1e88d6e9df70c640b08ec10021385611b868f0cca2adc2338e1499d708dc6754ee5846e1cfa76fc07f00e5112e100844a9b6f083c6db4e9b8d0e2df430d882f14fa220c6b4850f0c7d00c602b803099031c8c74d4c3f8b7a32024fcc237187d1f8e185876f13f21f8a5b8c6a50c4a2dc2766c0cf15213b2601a8037068536f63b7878c88c700a423140a981be02a2598c165166119ce33c867303ce36f275ac6db16d5112e225863e9d6725ec1cf89609d1f3a2401785268063116411080309d0739645284e5f9612039c21f4e4581ce228a5b3c2450e9e1a9c59d8b669c83018471fc4550d56127a643c0e3190d33963c68ee119ca1e2a64ecc9d0cc914262de8eb485ff168c28441fd83fa0bfc71f4e1d8ea204540a6814b01322cda555c9b912662aaa701c76f0e6137ce39784e71899378e0678e029b6b0e741cd89189b331ec400a41bf800601540df82e70426352e1208276997b081c10b88ac97d3037c06988ac837f015406f81cb028e06fc04548e78882239a0e5c05b0396051a5bdcf3116f60d625c6c5c118c92dae3b78b6a8f8f00ec3e34b858db63622598c5c10309060667681a303012b2e06a80e5114528c610e88ac93f3035407288709393152c4e349b187a63c4a17ec2fd13d21eb44ef42fd8f7e1ebc52a41fd83fa0bf418f49af8bee153248dcb8d12b924366f183a9133119de3b7878a859f19e433b862b059d225e06980df11551cce3a7824b07f60d8a35acac7064d18f6010802f0939138e0078f5489430374078887080971ccc02587370e76128429f8c2d121a26c408a84e3149e17a42bf854508e626bc2f9c5e9022a)) (q (ReplayFast.packedGroup 6 0x1ef44b14aeb83ce2baa322c6450e6139de28084ff02d939960f381eb06b539860ec8c1f05f92266184836506b509860ff82608ddf137444c86ee87bf0c041ef8c5c9c9f0ef45b5878d0b7a35da722cadf1f0538f60c18a630c2138a636a8f6c9bf711447ea46ed862a1bb2493c08105de249a6c6c5a900d205ca6b5c5ef11ad2e965d28a90995715dc6574c69818e2a425efc1eb06352eee77b8a9096df080c71e4afd86ce39124a0c9611eee250248ac9151eee245a075cb8f086a1ebc0a080eb07321e343c585b915df1ef42d64a8d8b5a1e2a543ca570ca529de3db8998925b1edc455480184223a2c0058003001a21ea3b3c04b0eb516d6025856d18f903ae3d780eb187515062ce85f88713288c3ac434d8f7a2962151c0c91cc103ae5c787bd069a1d2c07580c90f5e15b47e781410a82291c39c85b507120a8c2d485b9169235d433f86f11a0a1e7423385df1c010a8e1a6874b1f9e16d41c4876707fe272c2a08a470e721ebc0a080eb0f6e15b406481b50f1a2d844bc83cf16c60a9c151899705f604c402187590cfe393c78647679cca26ec6ba438987123f3a336c861013209fa2dac541148e1ebc0a08a5f071216d43c485b9169235d433f8a6b0d1e189c4ab8b6f12f116d63d781410e9616d43d0879d080a34f22dac5e70b5b35dc4bc45418f5e05043a580eb02de17a45d5879d080e0ffc2a086f1071235d42dc85030b4e059c18a8d970cda2eea2a0c7af02822eac202874b0bd21e74475856d14be1be439b86b90d7e310c3ac8a110cfe29ac7ec857d0c9a2f7c6558f69041210f2208c56d0a810d363de80eb019210443d7856d069a216c21a814113663c6c523899702022bbc7c883011002272c54583b91cee3e122c7c65b0eb10d362b680eb01921ebc20787490bd23f3c0a08bab0b560b6c1a68dfb0812069c2c786f10b5a17242dc8d748b5b2a1c5b0458f8f5e05044d9873b175617a43a485ab05b615b40928a5f0df2310c35c8a110afa38a430a8b190922121c74a838794d61d621a6c9b3175617a43a485ab0a5a100c1c3834d151a0e262098978870f1ae435f878b0f120e1c1dc85a90e62265c27a82f919350d362dc85030b4e0e243c640eb8f7a3c2449287bd086a1ebc07585ad1ad6104457e882110522ab441c80eb0bf6032c025877b069a27ec51389cb148e0bec2b68f8509ee12fc3b385d907060e1435b858f0b691d9e3b2876718d10d362e68b611daa1d2c0a08bab0bd210142d586b9069a23ac496434d8b9a2d843a585e90b561ae40a08bab080a347447586f9197229dc2b687590c4a3634309867f1e7e2eec0518957069a37f257ecafd139516b63de8f44889316b42244f459ad61ebc21a8411081e24945c781410b9a03ac5b08a871e3726cc4a58a46950f1d245d585e9150e06742d58da785b610224cec2f905f62672543cbab0bd236345438f1b0c2535ae6d38fcb1b4e246421a87af1ad53c6e26384f09b4f369c5c74f098f7e294273ccd1d14b137ee0ce84089b4f1ebc21a8fd3124935be2f887a096371dc46944a398612084478d49fd8d1e2d2246ac2fb193518167bb897c8823104424ec7af1875104e2e486df16c1104620984111472155c27b87af086a050446a80cb00960c741ee840f024a349c3de89b30e961e843cf85df1bf603ec5c7860513962bf417d8821105204c46008aad008614dc58d875908ce11e4222867f093a2842302c52d0a163c243828a8906fe090437c86bf0d8627f417f8f44893b1274302849e92ab3f6c3c649538d121a7c34e869312aa251c4a98b711275357e351868f0d32357c6d34d6b9ade3b5246aca39086a3e6c46a87bd1ad62e3a721c79f0f1a16646614d6b8f5e05043a5830907ba39943cf8cc3079e25e2661cee10f161ae47ea48d58f5e050429683dd11aa35ac3918cc307be390c3de8e789c871ebc0a0850b1c860ee47b74e7987a235443c585c11aee272c6a885c107a21e2c73c838f095a057426f85f5193e1e8a6b5c7af02820f743d0879f1fc2330c1ef8e4291ab1ef446a491d8d860b5437c48d591aa1ebc0a089b307be24742dc878d077235aa48ec3df0e461ebc0a083dd13960ee41c78ee10f161af47eb48d58f5e3f4c0a083dd0f421e7c73285df1fc223547aa8fd091ab155c1ef810111aa247443687db1f213f861858e7907720e3c2d08ee10d863f5625e8fd49fbf0f3c5854fd19dc23f427e9c3d11da928e651c843507ba3f4a7eec73719b13f6e5d587491dc216642eb4fd992ae19fc3478f0d1e7e297c31386f118d53f5e68e8d770dc53f560088f929fa71ebc0a08bab171d3f463c586b91a713f3e3db8a64926f24dc2e58a529f9b194452d4fcb8f7e26427e4c7690eea27327e3c1a50b4217d27cdc7bd132d3c261888f9b06fe1c120c7c18f1e11349e0658d270aae3bde0808ba49b8f1dc43b980091b8e3bda7e2c087023d2bce2d08af29f871d2c6154fc18eea2eaa760c7771d813efe00880f488c3133c23047618ec2193279ec99712f20dd410883cf15662c4c79e833c96cb25e41e78b651f7b08745898fba9e4b30c4291844f1e493eee00a820b12f1018e22a849f093202740318021003e37227a1c72b0c5a3ec2701cf431c053e8e393876b0eda3e8a701ce03063210fa7dcc1f5064d206e40d82849f6f1de43984fb5818e2d7a7d7cfaf0a49) (ReplayFast.packedGroup 6 0x2a1e2d98f848a3b13fc28e8a8695d701bc7d94ae387762b061f58186864f148c6c48a4509fe0c9a544ca571b112a1e3958501150e1102542c7af1641113e2e8844f1ccd298e1ee892293631a8c71640a987522dfc20580a90776102c0c5818500de058445148858c4a22124cac0610af60dbc3a88115119a2d4c72f814c85fb140c2a18beb0bde0bf24c2c5a114c500a601484cf08c91f6e06980df117e21f45f485650c1111a65fa856516ba293a0c7c10101960be4025885910c62a74600882b0fb626141a48cb3064604b4095818f058a2f1400c8091157601ec234881103c5246602582fb0ec61762482c505021e15223f6c4330856075c54d40679cc6019a340c97907823ef419e466787921e2a083c349068a06540834641956233ba20dc7711d021e7a209c99d063d10163978fd4870f115c2278e90869f1dc46df42e19ece1aac720892b041210fa16bc2d719d23d9216bc999074a246212bc1011f6907ce59082e1070e17142c185250e4214ac227872f04ae2a1435c879f0f3a17b43c686bd1c26104c22b850117322b8c20d8ad707720d3c204808505ae239c0f98dd10f7a3eea1a7c5830a56115c29285010e5e2e642028641065e0d3c43d46418b0614ac22b85250a021c8439783391d0e2b0457588e68837160c2e285250e4214ac227872f04ae2a1435c879f0f1a160c70985ad0b06171470984130f7a190420d8dd08c83160c295844f08ae1494280861709de01cc4628401171238f41ea442580961ce44c7438796422a142c182e10b8a1494397852b1642113c78a8256864f1b6460242e18b062c844d88aef05c2171454283271e2a3012193c5c50b062da45cb84e90a462bb454442e1817e17142c18a850f1a104c17080e3158a0c9c1ea8387180a2da45cb84e91ed22bb40ec813f0936128c02084750cce10043cf4387884a071c0ec8169070d109630b861109de2bcc1c3c387118a10021c3c6b90f3e1c8c74c43278b8a160c54284130f1a0e640ed8b39180a1b4c35c8387082e0ddc4dd879f0d163da4222895d0d8e39ac1938827152e19044ba43878b06076c2e28caf0c2217b45628b4d0246185c27787ed029e2e2424a8f690f3d0b862e2878d017e160c76889c305c22d6c2128c05070e0fdc20d890519dd10964e18f590b8a1e342c18b69172e13a47b48523084a077428080f30006007c72e849b1bda11d21c3c5c50f1a0ed47ac8a8508260e6435c89bb169a1e7c7b4844511ee14fc1c38995132e263c4c986811b950e1e29f86c7133a0e1c2d6897706421a0430d8b47104d2d6e2e28a850f1a3b444e183b51eb2160c20984230842105c59c8c050d7a1ae44dd8b4d0f3e14fc3908c3101e6002c67782dd046223dc4b8895d122e25844af899d190a04045ad4387948615841c34f2995323512768ca850b5a1ef46e844138b8a104c36b8c049ba32a7c4b14aef936217145908a850f1a2b5c1e78aef12c526c62e2858309fe29b461884bb09622c84542878d0dc60f3c1de89b1079230f42f38dd111ae38c407981c702cd301625e80130012004421e84410a45095e70985250e423f520f1c25703c528961cc831f064e0bec06389b9077e247a171c2e304bd1a6e30d84470d3628946024ac98eba176254fc6d71ee525b62b0860890a30c04490896c844f214411346878096186c3438a9f1a8911e66b48827152e1f5c34d81ff0c363abc60284790c7d156e564855a96e70c345b94c07961a3b425d9c775071e24743cf4b578e9a13f4398830d1f612c5e312893114da24ac1048f28951318340cf85408d9b1b343c649e38a9e15a47d189068cef0ed433b46cd8b7a1b321f5c3bb1b4a0a1c1f546a186120d9c5d943ff8e4a1c9c3b58d7f0a121b64294820b0ca50b8622a85c50b062a14536852b0da61b6427f8dd4844f03242ad420b84163dbc54482e1044e0a9c1ed89e913ca1ecc3dd89e7162e277a170c2e107b71eac4f242e1817e3dbc105898303ea2a244a1802b13d21a8406b80e3114618a40f3820d03d207ac1ed83d516420ffc4cf82f913ca1a7c17088170f7608dc79689df13c62a1465186d309fe347a350c8fd16ae27947b7817f017e0e64105898303ea2a244a18327104e1f5c025869f0d421d644ea85611c9227725abc8fd1ede082c4c18a89009600ac079800f044a0a9c6b98b2113d23a147968b61150a347c29089df0c4e3bcc33f864a95133f2c5ab43ff95121d2c1ff8c069e8b15d463e4b578416260c01588a301ae23f4059804b1ae62d5c1168f4513aa15d43ac869d13c93d164f287bb13be17142c18a6c96af35cc1058983017e3dbc1cc81f5064e209c54b80d711fa02cc056804b042a27847a289d516ae277c2b98fd296af27842e285830a4611145ab8b5d13ba15847e9c7590d2627927b7cf6f13c93f4636e86d500213f2e10289628dff1bfc60446a1805607d407180db11fa228c350820d05c13e463c8878d0eda38da7b7cf6f0f561ecc59089e69edf1ecc3dd89e70f1a17144ef420b80560374451820b12c53db625884bb0dc53da63908f558b8a148a7a2c6971e3715d47cc45638ac631f2722ce451ad9392e725814c937b090c4de4f098e8e19ca76fc2231e110d3e202834f03e61af414b4e77830a062c73b80271dbd3c2610784409def06640b64ed59262083c111843e9d2b066c08f4e8b92f2))) (q (q (ReplayFast.packedGroup 6 0xcac1c084fb05050cae19587bf11591c6600180eb117e239c27dc003097203ac45f87bf187d0cae00188a901d622fc2fd84af096e12e44df832b01e61edc4558c3f1c790cae45480eb117e000c25c84af096e26fc627892c8507000c57f8769088212bc25b84b905062b5c45180eb117e39cc473854f017e13ec44981b50e323e4c195878c8e331d2c3a488a5113a0f7c0808af08507000c450804b024a1da425784b7097210fc405828316c21e341e48759002a1b8c34487190d4a2e746d942838506228a38cc0030cfe110c21e887d044a1a6438c49af8ea2313408a857f135d21a64348548962f1eac2d6480b800622a421e84410a9e15b45e18f55117d1c66328888e8e271c4c38c8bc88caf195c405491d8cae24722d7cb170b5d2fa678485ae937b26f42d74885910a16ba5abcb570b5d2ece32b8bb297cf3b542d74bd98cae34f25eace030b5d2f4e7a185ae8c63195c3184ba39cfe16ba0dcc1b90b5d2e7675485ae96ef38542d74b719e5616ba167c2cf0b5d2d9e5b385ae8ce719cc2d74b5d96e216ba399c7330b5d2cee67d85ae89c7138c2d7453f8cae14fa56ecadd0b5d1c1e38385ae966b37f42d74b1f8cae30b258acd1b0b5d2c0e59a85ae937726ec2d74abf97aa16ba55eccff0b5d2a4e77385ae94d72af42d7470b8e1616ba084c1090b5d094632b8250896b12d42d749ed981a16ba032c0650b5d24c632b8ee88d17195c34548f3962a16ba477cec70b5d207e40f85ae91d732a42d740c1818216ba471cb3b0b5d23866f685ae91bb195c5ec48d198d616ba422c8450b5d231e5bb85ae918b38d42d748c19ba616ba459cbe70b5d1f266d585ae8f4b35542d7474f9b2216ba3a6ccf70b5d1d1e68285ae8dfb195c55f464f8c9e16ba37ccca30b5d1bde49885ae8deb2f4c2d746f1982a16ba358c8dd0b5d1ab65ae85ae8497092c2d74243848616ba338c6710b5d08fe11f85ae849309242d7446f88de16ba334c6690b5d1aa637a85ae8d4f1bc42d7462d8c5a16ba122c2450b5d1a963a385ae8cfb1d342d7467b8d4e16ba33cc6a90b5d19d63a785ae8cdf1a942d7462b8cae22ca127c657049d189632b86f884a7195c12944bd8cfa16ba23ac6750b5d11ce33c85ae882b195c37b43bf8cae29aa154c6570df90a9633785ae8307195c3e440858c5616ba041c6250b5d01f632b84748083195c356403f8cae11ca01dc6570d6100361f78775168d000e0018f5880170c2c1d789ec8007020c743841511a2000c7b287908007000c005800d00763dba01ec2f9074e1e9201dc00d0016000c0c188e30b8a22fc2d480830076224c4608041007e00f447587ab10fe19ec2d7868900fa231c17c80851692238465785e915fe3e2c2a283a1189501f64758083008200fc006800300161eac43f867b0b5e1a240c188e30b8a22fc1e28a930aaa01f20c1c0830ed61efc4688df71189020e00680030016020c7b985b90b9212f2041c8f30ed223ac3de8f6911a101f662988c080770034001800b1ee600ec2e68f58807701f400680030016020c01d818309623d7443f87730bce184430988eb09e21ecc2c1858911de354407b4183854a23140c184bd173a3d62152c8c51d5a3d620c1cf59001a000c00583cb1edd020e0068003001607547b7403b810601f4001800b007612cc25d8be911de3ab4039818b03060efc0b6403b9eb2231420a88d1078e0614041800b160605b42d289850c2633b4460833f00fa00fc01d803d0f222b5c7da82a505522e8c6d8843304f60dea581c3bb198522ee217842d05da0dea042c0bf010a020c03e803b007a033c0638b031176161458f4fbb87423b32549c8e1001a000c005887f0bd22a4a7dac4c909e13e2e020803d09ea13dc7c588e09987062c0c2807102ca12f2549c8e100820034001803d001621fc0a08749152615343ce872f19853ece0a08ad6964b1dbc3a48b249f171d242a64f31843e189c6a94e878dae2312465cf8b0f15230646588c10e9623ce7ae88f291830034001800b11823dca5f9c7ad164123067ac88c11eba2c82460c8c111d52e5e2b68cde91831eac0068003001621fc46587bd11a23a1c1fa88c71e622eac025836b06da2fcc5cb88c09ee722b43dd88ea9edf10544514f698f1a3d961e488c49ebb1eac4754e879196000c6c983651d0d3d664778be98f6623aa5bfc01305312bde4878957148e2bdc4d94a61815e261252fc377076a1fb421682f31535293e3ba879f0f4225dc64f838f071a0c645794977801e0c5c57983908b5f16bc52f89770f6629824bbc9771eba293c5f483c9173a2dfa5f4cf5d149e0f246fb8b9d17d21e3279dc061022a32d459e8c1e975f1d2c5d7451f8a3e14840a84f1587de1df45724ed187de1df26fbc3c91bed226e10a889a8277307c09d8b3c9c83161c7204d5d87923572767c06106ee0a0265ac58119693ade219842d05e22a6a74cc2fb07460c7a748c3770fd93a063c58e6b8b7a16b2386c74917121c321f5c3cb0c6d05de6d283eb050e05dc1594e5f89fa15ec2924e3d877236f2716c5c51b7936fe18589f29b131a6477940ab82ae02aa674c0ff036204aa657c3ef1f812fae38f8ece97d316e479d4bc58e7615b45cbc69f0eb12dfe3b6876b1e75026e03f809b1d6d2d6e39d875b8ada1d6a5a3c7490f3d2ce6078833c95df10cc21683f3165d) (ReplayFast.packedGroup 6 0x1f24386805d09350c8e25984bb1cf625cc53a8d4884571b4c5b04181935a012c34f8a3512161d6444f8749081e0f2c5e5818104563a8c526422b935a0be42aa8569009608ac4108827153a1f5c23c83dd1d360d1404286a70f9208c425e422b897612cc4d685550ad203fc444825516a2143c5a78a75010a1a9c3e4874d03de12f20c0c3cb045629340c0890a8457359c5c6878c83030f2c025869f0eb2227c12a897303021f6c26f878c83030f2c3a48c3718ca17042f78ca502bf0e2c3d040ff881e0c7441588190896271417d8323063e25cc05f80cf073203fc4978da1149a2f2c61b89ad030231942e08185194a057c303418184aa1b5c23c838b00da1fc4115818088f310bc4dd82df1811112e20783b51b4226b45a880bf019e24bc5e58c3716623c5463242bf85da25ca15ec11106b1066e1b781b8832b0444045417787420c9207fc399074225cc49786db16163a7476d876b18c903462078979161a0f1c58040c5881605dc00a80db1bc5027e21682cb0336027c0454049863a18cc4538957144e23a449880491a9e03fa024c9571262186c18e8633114e289c474804916a211e44108827153a1f5c54b844b058d01264ab8931063a18cc4538a2711d2031402480d1155e208415f8826809308dc30d82f90096388c223869b0c7e01244408889153a222c40c8b7d13f230240ca82bd0ff2041a068c0d112ae08dc498861b05f20c7431988a70096289c47486cf0fae2a5c3f98c091e3a0b1c6a2863f0a1a33ac049882f0d6613043f7804d0efe1f8443786d08d9f03444ab89310c360c7431988a70096289c4748833058e2054441863f0a1e1d62163c23705f2012c1a48b7d032a302478e82bd01261f3215fc957153a2df44458ceb058e08dc17c804b06920654498861b063a18cc4538a2711d227ec3eb8a9718123c746a2863f0a1a024c35984c10bb21b3c37740ff846e186c17c804b01961c6c5a88eaf102e040407f8821104e11ac44587d7109a0afc78e80470fa11f7e233846f0fbe291a63cc0e516220052610c00d1842239a635c00f0512102c79b4c21801a30844e54c3386e630ca625c4fd0cfa1cc261cc31706320052610cc21097616b2616ce2d14a130864738dbd15df173c2de8d7491cf33d4532400d9396239c006400380062bba52fc00314bd307e0018f3a8277000c09d4c1580063ada606c0031d211c36001870c82ef000c0bb451d800614725ffc0031cc116be00185ae97b7000c76f4b5780062d5a1c3c003070d1906001864097a7000c7d342e180060b823f6c0030fd919b6001866c9793000c7c94bc380063eba5dbc00317a52ece0018f669743000c7d24b8980063ec2146c00305191f8e00187e296e3000c5b84b83800631e25b6c0031d192d2e0018ed89677000c59d4b418006307a597c00317412c0e0018b028c17000c305490d80062432385c0030e15128600184a091e7000c4794b2580062cba580c0031c550d86001836095ef000c72e4af3800634da578c0031b492b8e0018dcc95a7000c6fa4ac180063532558c00319dd22ce00188b29537000c6f34871800621c2501c00319c127d60018c38887b000c21e44438006110a25bc003096d27ce0018b4a8973000c25c444180061102257c003095d268600189a092ef000c50148a5800632b2449c003199121860018860905b000c65c460780062ffa200c00308010e2e0018b8885ff000c5c142c980062f6a14ec00316d90a560018ab0845f000c5a041a580062a6a0bac0031601022e001808a801b0b544f283ef0eea1df400689f3071a1c8c397831706321e8400a8af30b4203b44fb8d74801b27941f78775001a1e8c3d0891d0d49003600189e507de08bc16a82ff0efa16840d28d7509a213340068c210a562bcc077817501c610b4560842e801b000c4f283ef045e0b5417f81a507161df43ba800d053a1614303842d085e0b24597829506f607a455c8976801b27941f782d505fe16841c5877514a23f1c3a484fd001a2ecc41686f9193d20b66bb86e18f6a299217fc3ef0efa1dd44e983910f3e0bfc18b8dbd193e299414e8ad285ff13442cc8d7485ab27941f7822f0eea20b44cb830b095a0b5456b84d110ca35d216ac3ef061612b46df800b147626cc3ba8893195e291c17f829d0dc21b9463084c7099a255c452808105920b54470842b085e1e8c03e837303aa2bcc3038af7000a3462452c5550e760a5466c86f8853b0a7414388a491272b4c532482d800628ec4f283ef0eea224c49a8cb113ea29940cb897909a600540378ae302ba30e456981d5105927d61f78cb10eea27d44bc4ac1965e0dea4fac00309a635dc00a81650b8201bc560489393ca0fbc11789b302de27d41d68a6512f235c45788a470aaa18244ab8ca1164a224a4fac0cf02de0be47668829155a27d45328af1148e3e14592c5a91b792bc61f78749164a293c2f78d7693eb26fc52387b5195e2942473c9e511ce272a4dfc0cf0b66155427b8c9a925b1574620422f93ca08bc473c3b112f108be188877513ca12b411788e714ca2ebc2d08d7a91cf27944fa8979053a1dd45db8ad3114b000c558882c9127289c474837706e2243c4cb80c9031e334243ecdf3022a0db47314719800617a45d58cb7171113ee025873b132e0c244d9432b8f5e3c4a141c7b711561ebc38c812510fe)) (q (ReplayFast.packedGroup 6 0xa22c1c5c5005107560ea802885fb160c0144295810e01fc4d041f383e6264450284dd009624bc01489b113ae0bf433f8a270f5628bc0a086a511c20a544a885c90b721c643538b490b5617a450d42fd89ba2644502892f005207cc17e89490096289c34f87ab145e0504470829512a217245a48a1b0b721c64237874692a32a9c55841f39322281450b892f00521a1c0f9483f8db21e9217ec4dd05fa2ddc4b5471980260044004883e85fb254434382fc8c831c9c3b5876d09d517ce33e846f08e50bf64c88a05145e07cc3b48a170be615b42aa890314361c6417e45f394421904229c9b113ad0bf64c88a0503e6285c4eb80eb120601842c48a2f0ed213743528679063a11bc53585e9175617cc17e87471646114c65b84011b6519064c88a0503e6285c517876909ba012c4708a270d26190435789028c830a540f98a17145e1da426d84d906ee162403087190c82054450d85a9017e38024c8c991129224bc01489b113ae27144818a0b14562b344b54a0b8f66289a4e2c9c5142e289c4fcc69d13bf012c35749c59362275c513869d125e00a426e804b0f561ecc5178a2b0ed217144708295195638bc50d49b18f7a289a4c8c04b0d461d6402589b1120615bc2ae85690052285c3438a2f1436289c3de87b313ae28ac0ed8990935b2abc6a38cea92e719946ec834892a300a4497c7bb144d137651389950d0e28bc26e861b14421ecc4b58e5114551a1e3d58a2689bb289c025895114421a0c49788911032137426c897312d6240c3d987ab0f7a1eec5158a2f13ae00a41e48acd1b4225244d281ff0d0e1c0c6044951944e25444cac7bd13ad26462e28caa92e71a2402589311de61abc3d987ab140a00a450b81f31455254651387b30f5628ac5178e5112d524c62ba8c40925f136426e865e851b102c1468bc28d2b3b843c686d70d290ffe3b6876b1ebe0ffa247c48f090e149a0bac4550b0e05d2485c00f000e03ca466c3731ab122b635287a0914f1cdc44fc68f0d5d2226449842a85df0bbc173808a90df2d041208c35167900a66718028903f0bb41e08aa28a1b1dcc28648178782391240ac67d08de38623fcc3151e411fc633a8e708fdb0c241b283388fb71aac61147cd86022b223e4c1d71f191dfe0eb838a8ad70b2c2b5474d83ae22ca38dc30906d22cf47348b41112631ec0a347018e523b12377c45500c22ecc7208209043601f44f984fd0da3035c293463f8c52110a303c0830e61019e088806688732f4c293411997ce03745b8402994a2181c4a8863f12161b4451a869f14a600a44c88b8f13be0f1408c8d6d0e01046638d800f0c0e254431f890b0da228d466e86ef0d3e294c0148991171e277c1e281f508721d3449780c916922cfc52084470a0a282c5e289ad06ca2d2c08c87510dda316c1f883f3049e389c40f474d8052264438d860712a218fc48586d1146a1a7c5298b8f13be0f143a68d208e3725cc38d860712a218fc485869f0da228d45c789df005226443a6c3650e011c6e30389510c7e242c3688a350d3e294c0148991171e277c6ee816f197e1c063e989ac8c7f294c0148991171e277c1e28373162225cc559863e8ddf1eac377463f8c7e28c2377c6d1146a2e3c4ef802913223ecc52946d18da2294c52887691cb11b46014899114a62e3c4ef83c50f1a1e2c77085bd14e91ace23789048c0f181c7a8469b8af21ab2303ca53005226441e283711e221acc31f860714a118fe014899101ca3d6a303c607135a1cec014899114a60f141b88f110d361acc6ca816f0da22934630830f01ea3a5c33f863e8da300a44c88a53078a0dc47888607135a1cec349863e8d9f1b5c61282ac8d6700a44c8837114a60f1419b833d061e32f234dcadf115a32f459c463f92161d64357854f14de28d456f88ad197a03c422b8c748c0f00a44c88a53078a28e44b94029805225ca286c38b1ade022a275cc3f1e490bfe44982fe85c3161c17044df9682053a0f0c3c90db62efc0f08d5c88d318b433a83130e6100a60148a53171e11a461f89df14a20f24260c7ab1c8d11a623489de88f3265401f88cc88d31dac6fb439185f60e8418f42bf8a9e3e62014c0291ea106060d28390805300a451a8a5314a2396402589731ca2293434986ae81ff09141ac402994a6242c0148951057e0ddc51a83eb084224bc4e280cf01fe0bec0c089ad1d9a208454e8e83089632844b9444b86ee012c1ee8b5f068a03ec11883f707162d0402d814f04fe153c33f8f98830310844e282fb06ee0fac49780ff146a033c5288181089610c41fa8e5888970ddc0258b41167a090407d8115027209dc52081f509ee0c944108c010a72177c5d78e5888430ed46064323912610c20c0c377113e307c5fa40ff87320e843f689c480532944529802903fe29344b98e511cad00a634f8255121628d40258a530f5629545908759113e2fd43a4802907ea0db408a8c4506b21cbc1898de1049e0302014c90b135a06040148a4d1ca225ca014c69f146a03fc02587590ad2155449780cf16a2209c3eb832310422a7444f874917ea153c448831d0c6611e447087c916821c34482805d08d21e842f78c6509d6112c01484cd08a6132c05280f90f2210840a8446985f21d245fa854f00960f741a28923046203ec23484b50e561e6c25e447998121c04675444b91c2) (q (ReplayFast.packedGroup 6 0x17da4cac4ff0b6e29b24c4c68f163e1d624b5c5bb124924be18486750e6122f63a48771140121560b48f37010e39ba428c3c51931213e3b48ad682b703a45b9410b8216056c0d647e9976e2d5a35ac7ab147d17f61158fd4858f012c17d832110422a7449085fd18ba349c11a83e1037702440dd42258c96193422281f50d6a14620f0c1e1044901d603a82c6831f01d40c746c980ea1b223f3c07510a105c603a817087cf01d41f341bb80ea06ea3e5c0750f951f4603a87d0872701d41c9478780ea1fa203dc07500f51c6603a87e68b5701d442a44e580ea2aea0f0c96b0e32078449744cf80fe13b430885ff0afe17e20f0c76b0eda139445e84cf04aa0f242d58b210e6a1e1c0f087ab109e28ec79f8947998a2842427cb210f56078441f868f14761cd43d587590d5e1eb42a7890f09d226c2267c96b128e133c1e4893a899f22f44b589470e321c94267874188a23a9a267c3c912ba0f240f08b21099e1d04427869d12f1213e3d58a3b18be26ca267cb2109ca086c10484af0e321c74394872506d6262450889910d1a3c6c3d6884f121e076c32582ff00b6133c26182f3014926465ce824518b611c24c4c7ab164125ae590876d0ed61eac6ba484f84ce0d7c086884e928f1c64497cbf300f1240e34e8946917b240c5908735117a19fc1e284e5043e083c111887b16221abc47b490389ca078410f896e917b0f14272820f0e321db43b587250c962f4c00884cb0f21226e1e28d6c8d0f1cd43ac44e58eda1dac39284e50022004c004843d0d0e194a427c7ab121d139639286d90c9a19fc32984cb0986114411281e116421cd43d687590a9e13842ff81db13c6240217fc71d0e520bfa1ffc0871a0d0f6e3d58a3a844b2a141ed8b2083c32c843b6876b0e4a18cc7af81e10ca61eac6be41e1844a173c27286470f222c840f087af07fd07863b5876d1ebe1c9c11285cf0a520ccc0f08b210796213a112c76b0eda3d7c44d81e116420044009822491371db43b587270056002432ec5cf0a5108963d788a3044a34a410f8d128bb31ebc68f44e58ed61db47af87250e32192a0f0c76b0eda3d7c59087270e4a1764325865112561b643c28f0f043200442948d410f5e082c27280f302de07822ecc67b164219743b48b1f1f46153c53d44e58ed61db47af8b210e4e3e8c294858501ae3662112c8bd03c31dac3b68f5f0e4a1394112865303c23d22112c22507961dac3b68f5f09ca0c7444d85d90c8e1e42112c31d1136240c59087b10449226e3b5876d1ebe1c9444d89170ed61db47af872709ca14a4392889b125e3d24329492f81b603b4104887a92071dac3b686331afa3d7c392872709ca14a4329802b126a036c00a8b8512f122f618e8b2102de213e3d682258b0608942c28fa2844b1dac3b68f5f0e4e1c942c185291baa242c36c86530f2200ac1e482248e831eac50847198eda1dac36c86878db6344a32ec7ad0b0517663b6876b0e4a192c32886d90db616ae0098f628b4b1eb42e4459f885a10cc1f989f48b3b16742cf45a38b461694398451198022a7439d856d09ee04042ec853b0cba0d2226ec371078a2f74215842d05d60a745ec87a289b7072404544d98afa01840ed814f0862044c59244d789de077401444a98bd21e8a253c46f0afa1262252c73b19bd127e0ed814a890713f46eb41198cde0bf408c84550dee2dc424f84990432088c0748ebe88a719bc0418bc080eb01d45058a2a888f1834050860280eb289c03a899483e71e343c88f910ed63e8c7a340758d0e01d203cc5c90f2101d6497807509ba26241e28079145e2c845ee85cd0e321ae457c4079925e286c0f98a05088e114c03a84dd1312155403c8a1688a701d43a08758888f01d43448a2683e701d44968a1a80ef2f8429385f50b0901d603a8a051322262403b8687145e1da403a8a0509b2135c3c5878d0d8e16a40f98a170ad2114c5108697088e120c6a1884f0e2a1442229c687145e1da43c586d3144e1eec38c41f3925e160a03ac07508a5026e70985250bee160a03cc9d700ef0f3c4b5407583e626241e2892f13ae285c34383c50952129c252807900ee01d426d84d9145e05045728ad70d4a1c642d485c50d7226ec55f88bd0f3a0e2c4d285ab0b9a17b439d8a1b0aaa3804064890306e62c4404d84328e331e3477085b90e3128c62e6879c93af18544e2c5830f1926fe2c489b183b617fa4d0c3e5193925461d689be929307fc74d486f86ee21ba377c5870ddd13ae17e84ea8b5f19ec2d7492d8e8224b240bc2551c2d1f261b288168d670ddc3e446418b021aca30bc36d183d000e1b5800287571dec1d5461585fa1902309c08117fd0b5e1c082d68bf7161c7a745d78bf6175a279c5fb09e517de2fd85f68beb17ec2fa40298c2a00a2307c60f0051184630980288c1b184401446038c1a00a22ffc617005107660ec802883bb077401441c3838600a20e3c1c7005107260e480288bcb179401445bb8b7600a22dcc5b9005116de2db802883b7076c01445778aee00a22bfc57f005115f62be80288b13162401444ed89da00a2277c4ef005117b630180288bd717ac01445e98bda00a22f3c5e7005117362f480288b87170c01445cb8b9600a22e4c5c9005113a627480288b8f171c01441cf839e00a20e9c1d3005117162e680288b5717fc01445858b0a) (ReplayFast.packedGroup 6 0x19fc3df8b8f0f5e299c590840f072e177c2f485cd0bce291c6ba844f14762a8c5b484c7094614ac2ff806100be05ec0ef4499991a272c1de8978889f012c410882918022ab429b8e3b163a1d642338a11088a19fc2748498872f1efc21a8b8d171e1ebc5338603072e35d42638b60872f1efc21a8b8d171e183424587af14ce12c41cb8a3b01d6243c22786e316c1113e18e848b171a0a3c21a87b70f7e1ebc02585e30eb10e5e2588b21095d0a3e3df8435171e1ebc5338b21081e153c276828f0c1a180c1cb8d75089e28ec257ce851c26235c3718e3102f606641de8166889f1ebc533843516421efc0758555121e291c0e389e318320b6c0454397898e13a4551851714210a3e5c784ed0a9e17a42e685e70116291c6ba85550ac2157451d890f14222b142fd8aa3089e13ac2578d7702d21cbc1ea8401051e0e5a276c54f088e17342f38a471aea1584276890f03b217fa5c7c5c90b7235d25c6c48b0f5e299c21a8b210f7e012c25d89791aee00f44d98b670eb2153c5518a3b01d615542b4890f148e2844416c5cd170a20b44f14b8583b213bc0144b678e9619fc1df8f0d14461d1c04286a7048a11bc0844b6389de17fa58fc58905fa2c7a245c7af14ce10d459087bf16c634743c4878b0b5217242c185c5073235d451d89350c4e03ac067890f16ce16245b88555148e1d242e68cd309161934569897889172d8c3df84350f5e2c8468e87890b9235d45338583147616a43c583990c4e171449a80cf16e2155452385cd0e9203ac4878b670b12334c4bc8ad3007a29144d9848b17692dc60258a7b04492d9e51d804b14221d842b48a7a96c710d43d787b70f7e16e45b189789577161455d84f10c052cfe20089e2966319fc0f08d1d0e32193432a8eab0d1a1cb43138dfb142100f601e89790f5e1efc21a8b2114ce2cc44878b3f14763e5449a83d30b8a1e325abc7af14ce10d4590840f0d4a22b46d3879c967f1614727858313961e2464685ad017e1fea598c0eb166228ec73a8934915b1ebc59088ad14cd2ce6280845708812cc61d38c68963f243c0758a3a96031ebc533462d8c5a08fc2f9465995f2149a302c2310cfe1ba432c867d0c091afe2f984b5046203ec17145178ad228ea01ecb01148e20a4556882111162a744bc82f90e761ebc3df87b7086a2c8453387490b9a278c3ce83dd0dd20b6c4918b4301f608c458f85a90b0617142e485b9147624946ba85ad01d6033c35386bf121e304c621857f12ae28442a2854708ce13d401e85170eae111432f8ea70c36296258fca670b9a2d8c37a87590a9e111c306819d01151bd633f83bf144615f437a4b0190422a744bc873b0f7e1ebc3db84351642299c5808a3b0aaa13dc0758759121e00f45b18a230b1200f4075890f0e761d644bc85e30b5a2c7a01ec5a90b8a00f44924b1f96421e222f1ca67164216e42f38b630c1a111c1df81c70d4a178c0454b0192f239d42c18e4f0f12272c2d683df0bce235c487858515e618340e3816695f3035c7d04af38b0a160c5624ac985d62d024c4c79313112aee2c38a6c90ab0044009885490cb0ed46de867710ca39e23edc21b0fb51c66041864c85cb1c641724a418cf6255a51cc3b9078a26e249cc0610b0e05421e8ca6507a2265a465c1db086120461b5800310220724592842a8fe30f0451c41bb825606ec09643e786d609143f8434186820b140638a911052200c674812d174a02441f3485f8a9e182234acb210d2a1e2a022c201008918c65898d591a4a21fa302c08308e90b8e0258c8a808f011c17145db8e5e0c3c43445678aca3e620e5c6ab16a9060e55d81830c0a29a20c1c7b7157627a40c183c315e5060e514893913d22aec18481cb12262b244c5889b078a3c4451f8cbf14ba07d46b18141016602b45d18a410ace292c3a887310c62060c3c784b30bb5159e0a089e9078a13dc2b3885f152e232a520c3c513163ddc4088a4095930dc41e28ac8957730f455d8a3f06e231fc564cadf165639f459c887e9577072c489856d15762b2452e4acd8f7616e2564c1cb122603ac4f48a6719ea1eec53481e1078a1e2c56b8ee10da616e44434abf964a0bcc0ae8180957731645ca87588397299c67a87bd14d2072c4f4471b996a04543098b3683970f1479340d581aa043438d4117821a034c0e5811701152ac606f80d310fd2a8e2c187888e171c2c0868b66950b281c2ae8f988953195c2548b2483a7074c0454a758b823542537c1c107da10ba52ac5b90b9223fa529c60d098a00a2528c5c90f1116962d2896e93430ebc1f78a4c90e70fe41c58b2503ba10ca408c89303ba000a2c8c3010ec626841c288110b2221cc2f04a4d86e210ac21681c9164929061b28d6d085610b40ea81c9197e2c943f245db8976175a265c4cb0bb5289e2e68542940b0f3c57245a58b4a28ea157c2b7055e025450245a58b4a289a517c1d50b9a1842502c19d140916961e78a2f0f162c843c8876b0eda169447f4a2f9b1628f436f86d711fe1db41e78a2e946b19f42378596945f1e347b085b894571ef44ed4a278f6628f2510c1c903ba022a50dcb211fbd199e0f08666942f07542174a0b89a21842502c2d30115278e3a485cd0f4126ee1d88c15085607740d249b188aa171c733406780fe019a43ec11506da076c0a7887d00ba224c62249a58b42)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2d4c3d78ab082731eec2c44109948e000c4e040d58f7a00f2040c31506de30742828241022d01061738d4a804f1a3450840038336000c137836f09f204e42f14003833602041b7823d057a000c30b81150ea2307462d803f0d0a137c1ac8b530e5e1534015857f07ea12dc2fb4003847a0dbc15e8b250336009c26f810d00060354020802b0fdd010606a8003004e137c086823d06de0af4592819b0082086c3f74041804e1acc1b7819b09be043406a8bd30006020403e823d057a2c9413f8041093613cc2588897171903560018027010201f411e836f057a2c94102850b0336001c0f481eb04120354084814b0d660fc46dd82dd082a12cc23284f30935042611e836f057a2c94001802709be04cc13140d5847a0dbc15e8b2510de09fa001c23d06de0af4592827f0336020406a820900820dbc0cd802703b6054426f810d040a142c06a8207199a0dbc0ed8151032a000c449817f16c503560cd802706de076c0a8802b09be0434040807d047a0af4592820503ea2f4c44e80d5111e121443c849b09de0c8a06ac19b005604344614027847a0dbc15e8b2504fe02040cd813b04ce009c06a8315021a1fe459e868506b22ec438f871d01a60fa415482710b12010410a864705261b141a9810884e30dbc1338027021a0c545d88b8c84cf066c104813b047a0dbc15e8b2504fe0204020858904c710c41fa8b8c804f04ec11e836f057a2c9413f80810336098c191821b004e125c0204263847a0dbc15e8b25096e225c139887e847b066c1b7824104c62d0411e83550861009e01389f0847b09045a0800303361a14199827106ae0d441f483f500560dbc1318267047a081428582ff165a11e455887a906bd11e60cd8333199a02cc1ec81e10e622e34321862706a71e242e485b900210bfe1208b4106de280c67a8f0314d109c60cd8241168211e2102c36f040a0d4c17f827112ca22fa23cc26306de10c2138c2051666066c1b7827085ff0d4c599819b06de0bfc138c02b0d0a0444138435383360dbc0f38b87164a0af61f982bc85ff147c2c286c9010212e423c82f30cae005417f8b4d06a511e628f858516662d041b7847907e610c223cc6c9010211e43f7c4b70f5a225c43f451f96662d041b784df1c9a09c6592808b04fe0d545fc42058102066c1b7827104ce1fbc30b8843040a23ec28f8b1f137a2e3258fc0810c2e01f42c3849b03b613bc449819489bf0dbc26f49bd86de0fd43a583591856044425b88968a3f0dbc47d858703362f4c249851f171a0fd47e1451f86de076c28f85fe840b28ec3dd836f0102066c3f786171086076c1b0810d0409210e03e802f0056084c4b785870bf61bac359849b098a13ca3f7c19b0102210c4de87ef0336081645f820512dd26f61b78965862a04345d883db147d210e040819b0d92210c43780411187085443d48978e960fd41b78cfd086217d40ed486f833602041048040908702040cd87ef8436010239ec7ad12f91bae0ed858502a11b2608680d70d09137e59e84de8d0b0dbc59e8b41028d05de17d817689f3066c1b7826500b6224c1ac4325829e1eb42bf419b833613e41928a668cc31ea45094325864a000c27c87a912f20f2453244f986de0c940cd87ab09ce280c4be436180c216240a7435f8796225a1a9c7b110fd0c96564886e832b0dbc0ca84308337066c42183f517f106567268b2482972d041b786b3032a052a139c7ab002909ae2ca85f483370dbc0cd826b04ee21bc1a8843084d71ca43918b2507e609cc1354307805a2b8a139cb25081e2c343d087bb0bd109ae59281c503360dbc0888147017e1c8c1b0826b05da1cb4040827301ce037c016865112fa1cf418482ed12ba1c8c1b0823105da103c586897501021bac18882f70cc2186c448888d1056220c461896512c2245c4b7876307420c1c3f7832509ee13e45b789710d92185c342427385da0c4c18a887a83371c8c0cd826906c1066e02d889306de21bc2184081848a2cec58f8b3b06de020402d8273166a22ca040c35303360fd40408205135d04261ec8002810309141b78353183a066c1fa867506be04344de80810212084c4d7c9790df71eac4be44e78f5628a2221c7ab14b9042625c84430df604221a9c9bd03ae01fc1b7872f062a0c4c1a98115162a051c1fa802b09ce12dc4d7435386260c5439689bd03ae0204122867506de04245ca83f506a61bec0a3802b09712e565fc89bd8cea22cc449872d162a044408a808b137a2cec1b7843103b62e363dd8b678f5a299a58fc36f04ee21bc2f1c05b064502762958eb100fe02740a88149158a397c1b681228a2f0ed4616405980b2018407944ed8a9e0bf45118f98895f15dc27e8749144d12660ec81c70115122e2808440889f082410d8014872f1ebc0a043899ae21e2a0bdce7916c100f602587af0f7e10d4590848b02f6271451d80eb007a243c2a78589071100f60bd848b0f5e299c21a8b210f6e1efc075890f12f200f44d98397105a291c2aa8f990bc62d9c2d68b8f0f210e5e0258a11144633120efc4ef011505ee21a81df072e05ec05f87af086a2c843df8935019e28ec70985ad15450e5e0bd87bf051e24d406780c714761614487428f886a077e1e9897882f7122c3df804b063a2e34147875914462c7c245831d171a0a3c025843514b212643ac8a231e1a) (ReplayFast.packedGroup 6 0xd944ae804b06da23dc1b5893b021a099c357419592f21bec0ca8969021a0ccc4ae835d11ee27e44bc435d86662574745819512d2000c49d86a307d10cce745874b07ea0c2444c8bb107e6027a0cac3a70329091e1e28d62837f07843034195873e06542be87511d160c944be85cd13c61e8c26b87290f3206fc08d4195864a0ff418e835d07360e7c123833307560f644b88739021a3a2c3ac867f10ce13dc0ca897d02821d2c5d78e650bbe17a429c853701f6119c5d88359062a378443d808b09de18f21fec39b07fa3a2a1cdce8b12f21ecc3d5897b169625f21aec97106ba23dc123819503ea0e6c5458a7d021a0e64601810d1d1625746bc83c5054625ea1cdc35d1d160e6c545897111ee25e437d810d1d162d2c4bd842d0546075448b435d9d16076c1ae8e8b073610b21aece8b06ba0fa41fec95d07e70f1410343e9848e3e621aece8b000624ec133c69f12f1091e0868e8b0a9e15b42b28266832b3a2c1cd810d032a257412383ab122e033c1ae43ab9d160f2c103435d832a2574025824707320ccc4b082fb06421d644148aad104230041ec832512fa2c841ae83a78f7625e21aece8b175e177c33f810d13c6179c4b88f85163a2f442d4844501f62ec4396865116c225d434985ac86673a2c1da8206848f091c394871d06b63a2c138c35d013f027c21542479d16182c4d741959d16226c103410d832a2574745839f021a22643a88d8506ca0d641d3896f0612091c56f83c504dd091e1238c171d2a10a2123c3c512f61ed44658fc502fd04361cf896f032a25747458365075609c42a7824703ce0ccc1f489710ac2156408688f687d313f43a886ed0871091e1388e8b032a25741d3839f12de0d943f680e901e2037447b887b0ae6091c0bf410d8dd6066c010810d10f509c6745819512ba0eac1e2827112f50eae4b7819512ba3a2c1b28d631ada079c0fd42718f6a09c449d83a7073e06544ae8e8b06ca05fc7ee824a874f25e41388e8b032a25741ff83e9074e1f941f983ab1ac50fce1cf8e8b032a25741b2896f01d20ccc0fd8e6503ce1d4408f835887d33a2c4b7819512ba0d941d38db715be0eae1e2835e874f06544ae8e8b11360d7a138ce8b032a25744b78271078a25ec1cf83650612103c3d487b30f6a25f45868dbb02fd0e7e745839b87ea26ba09dc2450cf204ea0cac979032a1bea1b7c313145906564b78979032a0dbc3b4835e86df3a2c4bc87b312f62ebc5a687bb1546179c0ec86b90dc50d7e3d9897a832b06544b74357876a3b821aacb2502fd06564bc8e8b07ea1eec3d985c312f61da45b48f2d154627144ba84c70d260d4c27685ff0846076c0ca435380962a9c29143518b8a2d8219cc57715d90c963d58978864713f4280872106120d9c400833901d2318c25042ff9e8a25d2173c7270ed61db41c3865d1a250b762c182fd17122ce429542a98ed23a047b842938cf218b2139c629039509c61b38b2b03f63de2137ccf512f5099e2aa856911ee25c443e896884c71a4c4bc423d8ba62f0a10dcc4f040f20944bd42058ba6171c3da897a84070c044b041fb95be03c443d41e983c20f2c67241d98da63d220dfc2d906b5067e2de8be2833b160c5f8419b8b0a127a0cac72f0e42140427e8e9506b905fe0bf84db086105fe0ee843082ef30c47ab852482d72ec40d48bae829715dc3f4413b86d60fcc4498b25194d045e2d185a682131b64369801081b31ef44bc40a188ce3aca040cc43142901ae035808102121d4408a836f0afe02846f98c1d0482091405e8b3701160d840d5803f176902f602d81d9029d0286084857f01021d4408a836f1cc615c40ec8351166d02060848751022a0dbc622872f00d615fc6f985471cc617ac0ec8b7a80d71efc084813b000604241b78751022a2d4c03588a3010201540a780a10ae20674120808b022e0762050c11506de311458a872f007e3132040c36f00aa32d42c080030ea204540508c4506b21cbc1208547033e0202050c00306de15c40ce82410103022c4f287bb03b101ae08480bd017e000c06c89830096274446780810ea204541b7831518b6141437680d301ae08c4122891f13b6052c0308cb50b021c6c0d78b3710c224143cc8705011a07640508467137216c42b2816b13c21a0c30d8663112222344158809151605dc224820303f601aa0b5c6ab05021914251414b82120dbc62d82450a0a00fc626813b8afe045e0018f40817b0dbc3a8811516a6000c08b88a3062a316c3768e1d048209142c0803f0179045e001811506de01540a68f410afd03661b78751022a2d4c00183091746373c5de8acb048238742c0803f017a3b0c45140bd86de38742bf81150a0a045c05e8d97034616844d2870502d502061b78751022a2d4c001839901b202045658afd12c5020606c8751022a000c1b78983010226e43ec87051d420ff44f4808b00b6184c192408181b20dbc3a8811516a6000c1c0893312c602040df88a281b30e641b78751022a2d4c09d838107360e741cf80d91b6a246c04081bf1141036612a80d9102e245206cc97b01b22bf209dc11506de095409d87af03061c144a083ab139904ee1b78751022a2d4c09d89811236236404081bf15fd04ee1b781150e0a04ec1d387af133504ee3a8836f022a1f641fe8ea10116016c3828613028e2e7c1b78751022a)) (q (ReplayFast.packedGroup 6 0xffc05c8bfa826f04344af876f16420f944b040e180b20e64086895f0f1a36041f28b20811301641cc8979159a0654044407380b20e6406c896303d201cc2e080899eda1e42039c07311ee022402c839901b2258c07081ed0b8a25f458b879081c304344af80d912c607a44ba873b04c63bca039c00b12de03644b181cd026e0384039837707e60d82039c0d912c60734086895f03d225d402c83990e7624ec20a8699186e052402e805700e605e40c540e181b2258c0e6810d12be002c070895d011207a44ba896f00b20e641ee842d085e0ddc49d8699031206847708d1283131cec3c88179952a171209bc0d912c6073400580e112ba02240f4897500b20e6407d811302f20ddc09b893b186e344c0c483dd085e25e40d087910f7617120d0c2df07ba01641cc810d12be1b1c35d86b91f2e2d1c33e846f12fa12f41f282cb12c22304256418981b2258c0f489750d3204344af82f912de01641cc873b068e0ff441788830eb2159428785c51a5638e20bcc0d912c6073402c83990866332c2168b2502a20f7420a40e180b20e6406c8963060a23dc1b981cd07d20384679408981b2258c590876b0eda344c58b8e9c801701641cc800b01122b9c3b5876d0e12344a044c0590732002c0c4831d0342258414880590732002c06c896303120c740d0896107de06944be81d10f5a13bc2e385fe801701641cc80d912c6245c005835f12ba0eb41d0897b12c236f44eb81790ced002e48b8059001625841d283a112f625744bc834f0df5002e005876f0eea09ba005c91701b2258c192895d0112002c4be8f5300b20e646de878b0df639aa192c05907320eb44bd8dbd0f16275c0bcc5bd0845022604480d912c607b44d7408989fa043406c896300b20e644d388f712be11e41b8893b092e25d45368b8302f2021c03f808907da29c2148c4fd064a01641cc8ecb1dc61c2468987771bbe0e3c148887a864b0c5c18c8ee310f503965888f83093d0166192810d12be03944ae82f900b225bc06c89630e7625f41d589710aaa13dc412897b02820f544b484f9122e033c74f8c9b0b521d64131897512f22d8434481d90d4a238428685e7144213bc30844f981b2258c02c896f075625c42aa882512f603944ae810d12be07a41e589750c1224ec27c83eb11ee252c70783dd142d13e602c896f075625c42aa810d12be20944bd80d912c607a44ba860912761cec58686930eb10f561d5897100b225bc2aa83d4875725f4086895f00b225bc39d882512f6050427c89690ad20eaa27cc0d912c60e9c0f6c57d0b9a278c26b838a81cb081c02c80e5040613e40f6851f8f7635c227cc05901ca080c06c896317ba1cf20f6c05912de04344af81ed01c913b613186ae89bf04344af873b0ac625a2182c20301b2258c1e283050b821754689876b0f16108e3dd85ac860b0c14101c96f01b2258c1e281e712ea04344af81ed84c61f4a0f3c42303c21e2a072c0d912c60f1402c896f021a257c47b83731622127c0fa8f831b6e25d426f80e101ca21ec0f681e709da076c219842d05be0f742798c8f0d8e19dc101834a89e725bc086895f0e7603644b183c51622127c7c18db712ea1a641b984b103b610b421982cd0eb215544b8858904aa19f423783ff05ea1f8c25e84d70f361032276c699021a257c39d8a9489bf03644b183c511ee2c4424f8f831b6e25d434c805912de12c4086895f06e61cec19b839f00ae2a5426dc58903b60542258c0d912c60f14588849f021a257c7c1873b198e25a224fc0d912c60dcc1e2833d066a03941cf405980b225e224bc73b1b1111e606c896306be269c47b810d12be1cec56f83351b6e3e0c6c48974831325741af850b03122ae2154c0d912c60f14154405980b21bea1afc72f08f20e7a02cc05912ba0d3c1af447988ae03c4293434f81b2258c1e287690f76271202cc0d912c604344af831d05f20c944be801d08f225d410389c30ed225e43dd869305fa160c55186c71eda121447083f70c362f344f1893b00fa125c1a786e309d60e1c27485010a56016424d44978e4232242928445017e18ec54c8a90890b288430685ff0bd2077a23cc2070ed225e43dd8aa3087207621eac10d07aa257a232c26312e9116e27e85770a4911262778b3e88730bf44ca4401970a1002211c1d90b720652173c5c51aa1086e17e85ae831325bc10d895d01de20944bd85d31c260b9c3c7852b0a4a133422b850103123bdc73b42058d8612f2071c42301c6081467c8b93040d108e2c3801d803a25a220ac0e112ba038c05f893b07fa25d44bc87b303d225ea1fec10d12be25bc6b486091042153c2b285550ad2252454e897112d2248c23780fb0a8a25e42e686fa87d30f2c1f443f3879607341bb87ad12fa382411743e981c207341b98b1108c6051c19b802103d621ea1eac73b0757306c4bc439f861a3dea1cdc09d0bfd007600e897886bb16b43c843058f5a25f442787bf12c50076086895f003a1cec60d401d88ee153c2ae85750ade25c447b84fd003a20944bd8c871cbe2bb4074830509062fc426684c30ede1e442ff81db07a90c1657684fd03c2116c55181d90bca111c55d401d8ade160c1034017802e007412e40a7860a029a090c77507de10bc6ef89e3164a04842f48bac86671cec66c42678e761a3c56a419583c21e32086ce8b032a) (ReplayFast.packedGroup 6 0xf44f284279ca2002a196c1e101060cfc5e08b5508aa34745f084ff087200ac3d68a670d4a2fa43038bd503d60cb4058831a86ab16ec1aa43b1846208dc34f83b0884713dc0808c5d0aae342a20ac8b10b56109c3e586230f2a21dc48c85350bc110460ea83c31b510fa62c4849908a213a41f484a2880302c407943fd841a002a1f9cebd14321cbc28084ff09a22f221f6c0130012004421f43e9805217a43e3415f8ee6179c0af43d58202032c2ab87fe87631a8c6c3889487571a94239808314b10e9e48480eb14650e7e17d83a11d3d0e260f08b0a86bf0854005435586aa172449b43559b061714494435186ee232a10bc17f042e1e821a7c70703710d2e2bb807913ae160c241432586020f945e742a58a9e15cc2b0898f0ada26342ba8987054a0b2c182c99b05ff1eac4cb423d8b062bb4641861509fa150c5708e190bca05dc18384eb15ea08f2165c58315da1d242e68acf090e180a152c575130e15b44c68561131e15cc53b8983054a266c0f687710ee634a4154c5c3184d0a963d48998853b314400542919406002a032c991048a0192115c4b30976007411583cb0bad09be2f4835484c7367c4c042278762002a10bc5e9164908165b5800a83cf10043d0415f89ae057a0becb9b0f7624d474f8a3a80a71da45ee83c51e22081442784d10c16081c0be86a500a6214419b8217061e089a0bec3c503ce1da43058f1109ba0e2c1fb82530cd9014e1e28053066a085c0f3884f02fa1da43058bdd09a23c4472184a110e20e2c1fb80b303ba19b412987310bae0a947754053878a079c3b4860b040e0814391832d04c6014c70f801f07163784140829d0f41098e187884f17ba1344788822789721b8a103cf11078a08646fc8deb0e5a0c3c74b843d0ca108161e281e718e232845ac8bfd00be0e2a101c37703ce2d041fb82eb085507ee1e2837303b610b20f4c3c90015079e216843307f22c920ecc37700160bb4650877f0865074e176800a834332144e4418987620f244e6413795461dac3b685d9164104362bb8ace81cb1b6c0f08351123e1e2c5b08eb5019e0e642d485b90b922aac68f88211052189c54e8aad16e23e1406c854f0ada27744ea88fd0e92278c2e6882d07ba1e744cf8b43046e1a9a071c1c303a503660258cc681132b4c005407393ca01640f087890f76160a02cc6db00150086184872b0e4213f428084ff17b619343298f5f08aa117c25c8471007609241028852803b1dac751400b80b2081c00e800b12d203644b1810d12be1cec010405991ee002c103801d01b2258c071896f12d215a4086895f0e7607a4300402183d20bfa00ec00b00b20e6400e896f104a25ec010895d096223dc10184df12ea1eec0f08388804300744b78917001620944bd8059074225843b783990042137c3dd83888043002c4b4882512f615a4086895f0e760224300401d803a002e103810d12be1cec005897100e625bc2aa875900421eb4232808980b20e640f3402180b20e64010808904c6079c4ba4089801625c4039808881c31e743cf83f90be900864be807312de0504010895d00b20e64572878d1dc203842e0842281c301641cc80d912c6245c2eb83a10b3616544b083ef13a61e82039c02112ba01641cc80d912c6275c3d6897d0ed22b944e1878d1dc2245c2de83a11a263b444b04021801625c402c839901b2258c010837311ee01cc070897d0f5a275a070c00b12e203644b1802106e623dc039834f055101ce086895f12de080c27b8305044e245a010c10d12be03644b18059073201cc070893b00161cec19e8db9066e1f944ba839f0d32008407288f7154e392a072c07300b20e646dc80d912c6038449d89750d3204344af800b1caa25c2070c25506e2214419b830f1f0501ce005897100b20e6406c8963021a257c05f80e104aa3c441b8807303f623dc4b782030f5a25f442783050b52245c2ad8f8481c3002c4b88059073203644b1810d12be24ec07088f712da25d40f387ad12fa2f746b8834f12a60222070c00b12e201641cc80d912c603a424f8b1112de36dc4ba8699169102265a4896e80e701641cc80d901ca258a005c00b0af225bc2c088f7104a25ec086895f0e7613b4070400b840e002c4b7810d12be1cec04488f701c2104409b893b001601cc48b808901c218cc02c839901b2258c086867d08de19e40c4895d074225843b781a10d5a21a456d80050632060402f8b2283431dbc39785030a0a2e2c79b418988de19f41b885db066a0cdc7c18505102904de005896f011223dc070810d16b6257a070c059073225d41d381e6811301cc48b805901c225841d0895d01b2258c1cc8b11093e3e0c6db89750d320dcc005896f011210cc21581d703b60e2c2b2868712f902264bc8073122e016407089610742257406c896307322c4424f8f831b6e25d4086895f04aa07d4180808900160b7c1a581370ad61eec27941378e4a02143c58ee10dc503860448059073203644b1818912f21dbc039800b00b20e6406c896301c206543c581d9146a1eac4be874911b9038649d876f122e01641cc897501c225743c58ee11eda3aea070c96f019e0ff2044c08900e6002c09b80e0831330340bccac914bd04de09b83dd00b20e6406c8963021a257c3c58ee112aa344c2eb897d0d7a076c1f2842d085e25841bb84ad071a))) (q (q (ReplayFast.packedGroup 6 0x20dc40c80171ad10aee03a8045148e0aec4cb82a5147616142c180e919f2384c2d68788857701d4022825505f200f449689e51422076c2c4804913960aec5908a67020e160c4eb8aa30c1a0e642f389ad1cf1012628b83b51476012452c8195061700745c74303988628ca15dc68f0e76262477283e50ec620c46ed88b50a621e52154c411131d0a96347873b15490806347873b154a029a083c3330aaa28ea03ac3330ab21eec03a8a46814f16944c6407580ea1eec19987b50f7e159451d8a6513ca07840f4801d15de1e3203ac7bb0666159451d87ad0f760ccc3da87bf0ab215bc2a780450d1e1cec03a80fb0226043c0838039086e11ac42580a710661fcc2d540a78f761ed43df82370d1e1cec1a48343156e0b8c180830307ba224444680a71032220c100825d00362d3a083c2370cca224441b881906920d0c171810705ee0c041ee87491f920a944c189e71472390a152cfc90e921e842f7879f054a24746f242a5939a30cc4c040a793c20c2c4e3407589fa1eb43dd83330f6a1efc2ac856f0aca153c02282370d1e1cec05386651122223441b88191106041c3a4854914b20494347873b054a265c19f82f9181601d2152c61b007e1a3c0748527088a123431d8afb0d8e0dcc0058a0513cd041e0928a5d13d223c4534807513360dcc1e28e8e80eb08dc75781ff002f005c03a40a789fa049411b846708d61524152884d0e461d243fe8a5d14d233ac6198891133620ac41b82f91ad2029c08342a593b62de44f441299512002a093c3c100150116347873b0576049c7798044824f1a3c72a4045808a0aec347873b024e1ecc67a86af0f6e28ec4f28129007e01f42dd8e4883f3170c6e34129895e291a093c2bb066615b40938045025207840fc84e114661ad40f68a2a83f307842a7858303f22b443d58455087213ac5258c890e5e3cb42fe41f98b06392401f84af0f562ca2094c2bb066615b42ba8127008a08dc347873b1492284c51e84550872392427e85c31b0607e409488910cca139c23384ae8253189c41b8819069204a412e81f51aa6002a0fcc2f7117a139a0f9c6af1479049e15d8045066615d42b68a3b008e299207ec5c31b05011e2c18a471c922842022c2bb046e1a3c39d82a9008a03f440986af066615d42b08a5919d6224441b80470b4a27bc4c681f905c6049c757404781fa0aa415d8045008e0ccc2b08a59110220845238a650c361a3c2c1833908b6111405f863b1ad21b1c152800b079e1e4207ec2bb0552222c02285aa808f1a3c77840458f761ef411b868f0e7607cc675833311223954005854f0aea15b441b881901fa011402387ab088627fc5098a3d1492279c27384fd03da17347e48b1901f61f9a221c56d0aea153c22189dd13d2275416589da888720142b683c9138a28cc51f81ed09c107ce347873b14b627842218267112220ac3578a370b06395452184fd0aee0ce422d80bf03e6264c5488399098107ce1e281f31711110e11b868f0e761c5c22187ab0cca376c52e8b2111220f7441b89e30692040452144438d1e1cec23386af0eb228dc2218561095e290a154c2bb0b5e0aa22ddc5c31b8e07b2154c7b30f6e0ccc15289e519ea15b42d285610aea1ed43d98a47142207b41548dc683f3011407e803908d6212c18187c5069207e4094825c8b5f16bc4d68cd48b5f1ecc3c085af1102351452c45af911616ae6758a5885770aec66d45a3878e002a15dc73b0a1a1a3c3ac87ad0f7e3c5c59088fd0576002a2d0c30f01ba166e623800a8ae32b5c77085d685770f246fb86cc809b1f84026878705763242259c48b062a1cc220dc7690f421e7c3128bd9096612ec20d87890bae13f42fa456b90e629322b1c5e50c1914e60f48810869f04ec1a7450d8a1a363c29c855b83d21e4229ccd8f03d214347ba878c8a1b363c2e4850d1a2e143a29bc69d198914d636b800a8a1f37dc005450d8b7217245f744f99c22002a279cac10015088e111866f184513b63dd857c843b087400544eb85fa29b226fc6df00150f4e1e9800a89ab2acc00544b99e62002a258cb77001509ce27e8501091611c44718272877b0ef400544ad879e002a11cc3e104722d0a1abc3b515ca1dbc1f78357149e1df46de872313a616f442a44898b12135a208c92d130d0fa639b8c54842b1aac10a8ece87631a943b48606837b0e4c40681bc8617296c4c9830b10c90a5e2dc8b9084b30a5c3db83b10d3e08c411b867f04b20a5c79f84ad1476020c39d8ce70d4a11cc23a87b50d521a9c35289e5096210443ef890f07d216240af8d7488231aa451086a710da219c4158a8b1d32265c20887971b8e1e942638a0a88231a9404184b9091235d426884cd09aa0fa4328890f1f120a8c20889348913057c6d784891f12194225cc08317721c6446387a517a636bc6ba44b193ca1a944e5800d0eea0fbc3d085e70f4a35d2256ccf501062f0435284750d4e002c36e8d750f6a10e2250c21f00150cb62a7860c852f3cfc11b808307621a7c33f825514ca0cb451d829708ca265c50e87ad0aaa07843c4878b0b5217141cc8b71019e2492232cb5d00150a5e11b883f03c2020c34f867f0462299c35284750d4e1aa46ba8465132e2d746d78f890ca2116400a830d10a60a5c37c83b91715127e1e2847986e62c445938f8918f20cf2232c69f14ce) (ReplayFast.packedGroup 6 0x1dbc77289ca8093011400b80a300ea076c018857f0092183447380338b7200ca051c37309ce1eac00583c50c61012603a80310bca005c4738033878a2a3200bc017008a01d4018857f046e1a3c39d80331306012441987f30cca1d6423382ff13361d242e684af0a86029c393856903da261a024c0170066260c022807503b600c42bf83050b9a183401484c500920f741f7826280931d244f18599163500ce7cd80178066005c01e8048802f0be40228125046e1a3c39d833f19d607fc1998891111a20dc40c888318163c745a7847f002d0126019804913c902064ed80d913a9012617c804500ea00c42bf852d046e1a3c39d81db014602043d48107105e20cc4188a7d10761fcc45a8f8704ce1994387803908ce01241f287950016177c2a2811313ea042c217839903d21d4c1c281fd02b2055443a410b8062011403a857f0e761a3c11b80a30102041c41987f30cca119c41888b504ce1c3c02483e50f2a177c2a28113105e29f41c080390c3e18847c3883b0f520be419f840d0572042c1cc81e90ea62f3c0fe881a8217028c040800b0f5200cc52c838914c901263d480750066095402441078f5201d401982551dca0122072c1890015012653280491395028e022807500660be4018857f046e1cec3a485cd01460d2460980fb07ba2e9a051c5cd0e921a3c41987f30cca119c25785430e4e07b450880d91475020653380338f7a00cc11b808119d63884446870313d502063d987ab001600c403a80450102279c4f489e100e603944ed40818afe076c0408a6914b61d242e68cd30c1a00a446e84c51b061b543b88ad313c61e741c5891d01460ac2040cb2103d20e2452e89e30e9214c42e6838b07ee10743ce8029012e24745ec82b28067011403a80310afe204c54e888b0f561d0c67585cd0bca139c4f48a5d164207a400e8ee1110d00c603a8045046e041c15d87bd0f56126c0188b21010200cc4ee8373131e07a40858813111633ac5218195003a3b842dc8a1e821738842604033820e1eac0188b2100ea042c019820183d22712019c0450d1e1cec24d8033024a24b41178201002e2d2451b422f806208bc128c389001508be085892d0a2d042e04081070f5600c459087bd00ea095419f89e906f2132c0054081820e1eac0188b2109361ef403a8045046e1a3c19f82510102076c4ee82d704be010c08589db0b0a2714725839900e603a44f089ad1305042e08387bd008a01d404081db054a2772040c251020e1eac0188b2109361ef403a8045046e1a3c19f822f05ae097c021808113d2042c0a785850b12276c154cc4313a9042e0918087034e17a43d18bd915462d244ed408189361a3c11b822f05ae097c02182510062011412a833f021602040a78123034e10c421683c907fd020608387ab00ea01142c28589055202042d2410b89361a3c11b822f05ae097c0218251006201d40228255067e042c091814f0b0a0aa45a485a4845f0944018849b020e1eac3de8075008a08dc3478255067e2774525830304be010c0858123029e153c199410b80fe042c1e4822e84a31a3c39d849b020e1ef403a8045046e09444ee81db0606097c021831f0a9e162466f8a088607011403a81070f7a27740ed80310d1e204c54e888b14e60f740f4842c84a3041c3d5803116421a3c39d849b00661ef403a8045024a08dc12882d704be010c154831f03b627a44c189630606005c4f080e515e6276a154c0310d1e1cec24d8033020e1eac3de8075008a04942c482a9125a005c4ea8a1500163944506431f829e02b40a842d7846e1a3c39d881306662a7444586650a662ada128c031020e1ef403a804516262bcc1e282a513b500c6018800a8217021c1fc83ff02fd00c60228075020e1ef415d89e703b61eac5348a490d1e1cec24d803300fa049412a8559133224b424680171426145c52d8031091210ba018c1db0a6216242ac8999067e094417489f5083a12142f48beb0f46247431286c10f421c8c1c789cd05ae2a04018810b11562b4c25542d78b120be44d882d7063d14c6219842d05e20e2a24dc1070f561ef415d8075093614c44968a488ab30dcc560453196420c0e005892d13ba0f244e283028937041c00587ab0f7a0aec03a8045024a1a3c24d89d5119e279c4f48aa90996260c00b89e10db6039455189da89970f3c502878d0b722a7a24dc10700160b7c3d582bb00fa01d4022868f03b6145c217843307ba0dcc2448b210712271424d898f054a263224dc1070f7a0aec02281250d1e1cec17c8ddb0072005c3ac84c10aaa28da244c1db024a23b45098a69133216241c583f7002e13bc244805d014a121452d85e7093601b422a84ca8a2f002c15d8075008a0494347839907920f040c488ed1492284c3a989990602162400b8a5b091a3b3451e8175063d123611b868f0e761234410431f88aa0c7c54881f5017e194c71289670daa0fca260c00b1492290c4ee89d90ccd0aee3d98106851b171c1464107820e3be415d4107808a01d40ed81070576265c1b984f319e9041e0838a46891b12343ac4107820e1a3c0228125125a23a400b8a5900ea28442c48455087205d4106c20d0015123654e888b05c614cc332420d882208320bac72b15d205d2106c653192a0834245865888231b5436e8d7485770aec5324017846e33ac0ff88911056)) (q (ReplayFast.packedGroup 6 0x1da44e28a3b01d6243c070c37501a320f417f404993ca00f44cb80af126a272c1ce804906ea0d9c198832f121e26cc07581b50e7628ec77f858308b61ebc5338a470ac20f7c080884101a220d416f8803025e1d64021867f14460efc13d823f05b901260248a3b1dfe2794075890f007a3cf2024c9e5007a265c070890f00920f3c21a41538c5e12aa070c9e5007a265c2c280e916da14942c18fce8093279405789cb07ae160c02489b30f5e299c3b480d114b20384523857709fa0b2c0ce40e18e7602bc49a81b5007a265c2b083df020220d4401812b1e8a02fc5088b6d05fa1492068c58316c2049468e85e70872235c27f8a1115b60314523892d115a068c5ab40c58aee2c62024c0af07ae04944f2803d132e0124184858314ce1da43a58b6106461cc435d80c50dc627dc2668fad0672318a062c3230d420dbc7d640af82de0b5c48780af13ca00f407589971b360312057c40f015e038453283cb01a20754586843281a303445b340e18f6a02bc20781d500162c346e140d1815e0b5c48780e1147603ac06889e481c3142c07089e5007a265c3db83d10189038605780d0818b02bc1598a3a815f0b5c487828f06e2265c02580c5147615b40a98a65079602bc57881d516ce1da407088e1032a04861df8758815f0a3c0a98a650796103c0578b0d085d03de5338b8d0ec60f945e385eb070a03ec55a40af851e054c53283cb0242272c16b890f018a28ec2b68371132e012c1b589b302de23a41ee80af14ce2e343b185c50f22065452c8f45142203dc523857d0c1a17942d640f781960be427b818f10d6145430e858c815f0a3c0a98a65079604841b8899705ae243c0628a3b07160fe407080af00db01b400540e18ed20f2c02585c50baa17046ba801d0d5e19fc51183bf0d4a1d1c353846f01c102be3c88195030e062c05780f702da249c7b641538242272c1478371132e0b5c48780c51476032c1b589b305f2012c207816f11d2065c1d18c670f6a0b1c41081d519ea291c41c8a2f0b9a1abc306867f0afa284451189310376054c20b89e31b8e131c26188c683770bcc13684f11d62131c32a41538eba10bc18283dd012e054c1c24121851e0ecc1b8899700960dac16b890f024229940dd8a6f052a107c1f781a5171a17143c8819514b23d14508805f09de02942ff861100da15f47b685f8852b0ecc1c0840f142e2e34006867683771dbc1d982ed164a0bac55f8295062e39bc33b412187661ed467a81d5024103160dd828f0766103c1c08c2105720a943bc87771aea17440058b0d01890a960dd828f081e0ecc1c08c21057230e455f800b081e0ecc1c08c21054a3bec06242b98766103c603800a854b102c603801483770a3c0dd83cb057216b415241bb93960a3c1b8899706d626cc17c804b081e0b5c487816f11d229941d1832b017e0c844108829153a200c49087b519ea171c0ea8379148e04042b08c5d07c206ea195ca650656002a1bcc57706671734306432b851e0bb41e387b50b8e07540c5806d060b33d41c5842e851f279416b890f01d628ec14787b706562992181c997007a279216bc2d713ca002c58683c70c6d0ace1598faa85ff2cac589801485af00f44cb8e6d00150aee7bf833c85731db450742b395be3dfa158cf11078a2b7c7d68f7f10a10ab60f08e0a854b0f2c74e878b0ed61db46ba428d86ee021c0e28b2e84cf15ec1334287850e002a133c4fd15da2b14618843c82f305e421042638d561bba12fc2ad0015084e109800a845f10f429341fd933e01ac4a141e7851a002a0c4c21f01d211540ba89671e6238941f9865282b7002c1b983c11ab2056c085cb11115501d6318800a808b10dc21d866280731a54005403194d228fc0f48694802f011403a80310afe1a3c39d80390e921734085801719d6224441b818906023f244f1879d07ba0b6c78f849901f600a42a2803f03ce07b422489b88313173411b818918261c9c1ee89e2802f01d401880390b9a01142bf82370d1e1cec0fe830103121c9c4f18017198107f60858075006200e42e68749008a15fc7e489e30f3a0f7416d84990052079c00b8f1f01f6151c2a28bd90e5600fc248848703da192c4f0401780ea0114018857f007217344f187490f3a0b6c24c860d0052131400b82370d1e095439d88330fe6099c33287590c32119c25785451902165c2d281131faa15a404586b909de00ec3b08a0c83cf01d402280310afe00e42e6810b1f92278c3a4879d05b6126401483dd002e08dc347873b067e103c3de81fd10661fcc3328467095e15142d281130812079c4a341fd8b9a3c7c07d8545007e11244e5410b80ea00c401c8017008a1a3c39d81fd0f6e042a0fec5cd0e9215fc11b833f07020c040ac81890e4e278c3ce83dd05b6376c20484671e6906263a48b190a8603ec233897282b3076c1b984f2821701d401880390b9a01142bf8c6f03b600a430684c50dce278c1f78e32807300e408380391879041e3d580498f5e279201cc017008a01d4018857f046e1a3c39d81db06e6012441788330fae1fcc7c3826719d619943ac87170e2a188401c8127086500e601c83730a5a0b7c12d825f1aca07d4021847b08c6053c0a8846b124a03ec05f884b0f8a041c3f587ab02ae2fdc4e7410794b2127c47340a38b06239a024c045002e028c02488e71642) (q (ReplayFast.packedGroup 6 0x17340f680c51b8e170c0bb405393960c04057893507420c844138a9710422a7439d80270f261d8c1f2873f178e095c07d8a470aee13f4029857514221ab4023ca11148e13f42bb88e70eae011c2c1861514b21e24291861b1c35014e27e857704621e4c190882111621d6447386f50b06181472487950bbe25da013c049081e272c057893504aa27ec4748a3b004e1cec18080a100a6265c1d080cf064220844148a9d107230044588aad024605542b689df1242164c04780ab02821d8c1f2873f178e095c11880fb148e164437a86050f290506532840f11d2299c0a087c10d4a238468688b7148e0e4c046870c81570c041f0834505820c941c187c10e221d9445b84bf0f95023e18080cf07420c844108a9d0e76248405589df10522ab440385b1160e06dc64981730902006c04784e5009e08e43e141558246299402989971476272c0138301015e24d406783a10642208454e80a10092243c0aa87ad073e299c0a08a4703b223840d8890c82ab012448783770246299402989971476272c0138301015e24d406783a1064220a45568821153a028439d89fb02aa291c2aa84f7163a164c3ac84bf040e299c0a086a503b223840d88216840f20e454e876307ca1cfc5e3832512320b040f281050c6a1adc20a4155921e048c5328053132e28ec4e58027060202bc49a80cf07420c844108839153a028402482550a5a081c533876307ca1cfc5e38325070a0b0411d815502ae1f3a103c76903b2278c0d8c4190895048e0138053132e272c0578935060228ec024840f0ef625443da8197148e239c2e68123121e076c0bdc57f0c19048e02989971476272c0138301015e24d406783a106421f54457875d0b661e0c3638829155a02842b689df0a32111431c8a5901a3193c00540538142009c19f8a3b0092272c057893504aa0dc401280d1121e15b406480530432221452080830ca21b1c103844514ca1d742d9885d0f05014e01380d1121e048c02483710e7629647a28a1100a605ea0d1c46f0afa289a029c0a10cf2009c068890f015e24d451d80c90ada048c4e583010e7601240d883c500a60f940be81a315ae1c9438e876b108a119c2378423148d068e2d48b8f010a1ae44688a4719a237fc62e417d8f161e443b58b8e81a3048c024837101a205ee00583c10ad6239a091c0490142009c51d85650f5a1b84029ca6706e21cec029867b0cf2296463e8a10804b01241b8840f139602bc49a8399074a068c0058b0d14ca0c3c1868c710422005400f80251e321b3c58740a18142299c3d6812281a30ddc06841238142299c013873b1476048c0bd890f0f5229940f083bf0d5d05ee0508a6700921ea4532817b132e00ce0198ad682f728ec0508a670246243c3d48a650092277c0dd83be8247272c01380a114ce0f9451d8049015e24d40ed83770246265c1d080cf16be03ec1b08224824702840708123009103461e280d082470f1447340a19396009c180833f14760124057893501421c8c394812302f629943ae822b132e0dc4187830d1efe005411a89e3042e291c175817d06a2243a11ac38b07ee094c53c422b815e24d44a88a4703da08966218a1082f7012409180a10e521c8c4e5802706021cec51d80af126a06c44cb83a1019e3b344108829153a30045568c43142207b452385551f0a34343ac85a9121e1a0c0bd858902bd048e05087290e461cb4013873b147601244e580af126a16c42b287b514ca048c4cb83a1019e0e7c3ac8a470cfe0efc3418225045639e42f78c190f4204ee16d862482472b5c1e288dd0ae1028651d80a10aca009c39d80490f6a1d645328427077d02863c98027147601244e580af126a095405081410246243c2b681b1132e277c3468a11027607b452341b186e20f142b5413b89ee032418083a11776095c11a81b303620f845c084e4824728ec3c980a102820124013873b139602bc49a81db06ee080c0d183c5132e3b344108a9d1802310c50881ed06c2291c07d855509ee0b8c2c7853a8143272c0138301067e28ec02480af126a29943ae80a1077e1a34508813b148e05f448781db06ee01841b08589063e09b42f4812284db076c26b838b06a2183454084a882fb0a8c2888858827717342be81ed0e4a371c3a084e909a2180a050ca650092272c01383011476103c05789350142265c4ef819712a2243c52381db0afe0cca050c04906e2049c2b54027827628ec02489b30006243c01380a1033a277c4cb817d07ea137453287b5036905f60248003121e277c4cb8a6711ce0f143d68810827702bc51d80491366000c4878027014206744ef8997048a2e8c6c288e7197e02b412340a194b20124001890f0ada0dac4e580af126a1cb4391830909f6265c64285b50d5e2084508867f077e3004122813b11e60d6423980a1148d009e51d89b30092000c487836b02fa1cb4189831509f61c1c00a86af0fb6009a0beca3b136602bc49a80490006243c064856d06d6272c0d1826d0b6209bc532898b132e0bec3d688d502fa299c27a875107ea36ec0b5841b076109be4d987b504db01240da88e703770ab400541b586d60fd46dd826f1975068e057893507420e9400589971c2229920cec36b14460efc09d81b8809327943df8048825f0844005404993ca0124580812f086905b65958adf1f5a0aea097c03d132e) (ReplayFast.packedGroup 6 0x5bc39d833f0ef603ac4f2800512ae15b4092808319be1abc508867f0fbe23bc3a384730ce60b6438c8651049a133469a830d1a2a1b92002c00f121e00140128a65004e265c1dc80e0804f00f40128a65001e243c002817913c900960138025132d009e007890f000a0dd41db800a804b003c487803d13ca0ddc00287a914ce0fbc3da8b0d1195003e0078a65000a02bc49a87b70f6a33d43d489e50eea26841f789e3132e291c1d68025062206d2012c561015e24d40638005070223a44d98a9104ae04041a08821153a0b8a007c025001e03ac0138a3a801f299c002876f015e27940078e4f06ad00963d78024804f00143b78e4f001500964f287ad000a0ed40be8dbd003f16e42d6400f93ca0ed416a8ae4800b02bc024801f000a003c4d9836b0f6a1eb45328a6707ea1d2c6dd816b083606e2007c025132e012c002800f003e009c0578935008601042b981b70f6a031c3d68bbb14ca299c523876909fa1d2477989310e620efc508862715de3922020c01f0dc2007c0208b8c8087007c3da8b8d14ca010c020c041121d010e012899700960014007801f004e02bc49a8573036e031c5dd8ba5148e03ec3ac84fd0d360ec45114041809207a40ec4025804e02840244005803e009c02487b514ca00144cb837105610016057893509f6007c0078043142215bc02089b3000a243c3da8a65036e1ca40138049018e1eb45dd8a67148e3d144988a590d6223847968d750e1a35ac03f8f2e801f272c0578935074200944cb4005800a02dc0238049003e1ca4391800f164a06a40d387ad0f42299a023c0411efe2f7a007c00f000a02dc0248377003e0104013827703e2011a007c005016e007c0218a11008226cc3978027026a015409e80151d1207ac3da8a651c262cc4608400580920ddc00f8043142201044d9872f0e46009c002800f000e07c40f5805300b6021c04d80770af61524744803f13d901de3d6807714cd026e024840f1619021e024801f008226cc0218a11000a07c40f5805300b613ec2b787b514ca0ddc3948723027e1eb4533838b0f4210c43ac8b25144617c4598405386ee09f433f8c10800b01241bb801f0082009c0028047808e0c6a002c049004e2be4734801f00861cbc39180050f6a29940298087148e099c2bd828d0a92151c5778e89013600fc3584087803e010c508804906ee1c8c39680270a5a1eb42388a6700ee09d4134892d08e501de394872307161e843978af70862021c0a2826b0a49014e00f830f0f6a29940028049004e2be473483770e5e1ca43918147029a2d040e2857b05d61eb45338203071637841e487a104ee09fc03b86490459010e01380490086014c05b80a3121e0ddc0308b08814701044d9804300a60c3c4cb89cb015e24d41d080b7016213ec397801f004e15cc0db80c71776291c34d85790eb23af41df4043808226cc27d872f0e5a007c0138049139602bc49a830d03d6265c0e583a100860ddc4878573036e031c5d28bbb01f6291c090869a808707ac1868997139602bc49a81f109f60bdc00f80490086243c0308ba90015010e1d08573036e031c098804314f609f2029c041003e009c024831b06e2011e15886e0808313ec396801f0092272c057893500060dac1848313062a01044878997002a28442b981b7190a031c3ed8829171a200c1fa812b0eb203ec1df80fe803f009c02989b3003e011c3978313062a010400a8a1108ae0bf429340478092014c4d981b5003e009c0518a1105fa02ac4cb80470cfe067475e8dc90a02113a055c0270092014c4d982550155028e0248053136606d423b80a2803f012402989b3003e284402081b5014502ae3e4800a8147299c39a804906d62844001890f1e8a24c452c867500c901060248003121e009c394872f09f63d144988abd14b1007e02480531366000c1b58027081e02bc17e80a30e5e0c2418a830701e6148c015801f0b06002c58688e700820fd40bf40a38092014c4d98027036a028c0558fad132e011c33f819d09d61cac495848a808f012402989b30006243c0578935139632144138a9714ce1cd423b80270eb21584523804711e502ae0248003015e242c3f8800a8147012402989b3036a028c0134053804e0124029899701430dc4093816c811f086454d40538092009c02980bf015e24d4063890f03b60ddc49c86eb011e066c2c286b3063a332c1ec82ed08620e2c473408f83b616142c1839a80a7272c057893507420c0401380490642208454e883900a6243c2c2837703b6023c5338bc701f602f41b0814f11ce160c30685ff1d62148c64480a103560ce42a040a19422272c533873f046202bc49a83a1060201242188b2504ea03dc5238471125a0b3a047c32110422a7418e808f08960d42047c20303b616141768b2507b217a42c1860c80a7272c18080af126a0e8419088291006208454e831d0e76009c474892100a6299c04780a1148e31740808bbb07ba0d2409681af036602ac1f087d0815708c452387590092299c4108c01004e103c4e5884d11721f043ae80ab0bbe14f423e865b08d902ae33f87a30156183417e8a1108e21a3434b83aa81571f5445785a90b6e170c3c18d750d8e1a9c49883bf1d4a2842050c4fd0b9a031407d8b5f174a0f740d789e303f20de2047c049024a009c057854f0aea15845088a4709fa))))) (q (q (q (ReplayFast.packedGroup 6 0x3be07789248253115421c8128839f12b44ac87b7042106a647285c90b7235fc6e8878a8307073c492417983d206e40d482970f19051e02d831f1d7104860e98200805f0ea464b85c70242009c0f38bc3091603b402a81470a56038c01781d88073168c49240318072266c02581791226299c0c186930d5e00c451f418394ce29740c184e684730d7c37b417991a629a411c8a5d02f206e461e423991a629a40c1c1bb187905e60188a3f11a629a40bc895b030618242a785650aaa30ec52589e903d2076c1398239110d09ce2dc85628063234c61d89e90a1600c2137c7b3042905e60bc8a2884db1164535420988aa0b8406b85011bd105e612a8179042908060f4843282f31ef41008a3f04122974349826d030600e44cd804b13d2076c1bb817910422a7429b8759142a15541b08a4b01f6298c26c420184da2c843de820113d1082602c820903c21e2211dc5810cfa08ea104c26d030600e44cd85a91dde160c2dc85c9147e221c06786d30c4e082476683990039082651f826d10522ab47c28a4b04de1aac3ed864d041221fc0878c3b13d2076c1bb836084df28fc50a8761188619ea136c255048f1eec10a4179830600e44cd8179139e074c1f58fbb1249060e5c68182843b2e7433d8245010619d455e892b04e5072e2e389248307072c0c1895b136e30ec29c89e88397060c2738214830726dc61d89e9171a28a401c899b00962c840f4822b037627144898a5d0eb628fa03ac3d303c22b9a026c7c5009900e651481a714ba30ec4f48a2900ea00e41b2889b048e135410e8b2110fe03745c681ca807327a403a89130306256c34c8c5900721abc51f403993d228a4093803880eb049c1b9807483ab075449241a98b9206a2134c54b03fe0e42133c0b1085d09661868a2c84a712bc2bb82cb007d093607480dd01e20a0c7cf41b183a606c211dc67900c20a4c32089f28473137c03c40b38106078444d8d63125e02cc5ed423589d217fa116c0170dfe2f5a115c36d03d20a445a083f1013610aa114c2db093102be05783110e9908961b884f882530ff4094422181e20674396859a843f24440758a3c842f24040758a06842b00144ab42038026080a043c62f010e1b12108c1271285083e25080590ca5081e4a2852903d704fc0f5833a8407004400481f883f714d47ea41f1936a07c448841f9850622a20f8ca490abe284a0f5c21d0915076616982cd04bd072e09381b90f1a3b8417385b91f7d06e63b5850e836f03dc3264189899a1344291400b8312002a018c031001506d6208800a8367110c00541b1842a002a0d7cc49001506ae699800a83533dac00541a79436002a0d1c9bb0015067664a800a83370abc00541919ab2002a0bfc8cd001505f6635800a82ef0bbc005416d8b3e002a0b5c81f00150566549800a82ab147400541539a4a002a0a7c8eb0015053645d800a828f2bac00541459fa2002a0a0c153001504fe5b9800a827b38a400541359d82002a098cba1001504b6563800a82471fd400541218816002a07fce37001503de52b800a81eb134c00540f390ae002a070c2b500150326547800a818b33c400540b193ea002a057c8a5001502ae5ba800a81472c3c00540a1853e002a04fc29b0015026e174800a810f0a2c00540778556002a038c2a1001501be36a800a80ab01bc00540538512002a024c0710015011e36e800a80870adc0054041854e002a019c221001500b6178800a804f0eec0054025879a002a006c00d003e1b84012890e802b0054005402594ca33d421a815913c900561e08373162223346928014803f00344878005004a009c4f28373078a07ec0ed817d08660b3400f80330ed61db43c28d751aee133c17a401f8ed2007a013c02514760e5c256801f82fa007c3c64025801a00943df89e4804b0f144878373004a0c3463c8680804b243c1b98b64801f1d24518400d800a255c51d88a7001a299400289571476003c4d9873b004a28ec0068a6501d627941e2808303c2010c0138f891b5e34743c54027947603ac4f2800d14ca003c4d9804303c2009c0928041005a34d43e98a7516610106041800f13661cec07589e5078a00144ab856d1b3a088c66f8a10805b0784041863306521cc4059802d0029009e51d800d14ca03ac4f283c5024a01043198083164e010c013833d066a3df418780f5005b00b46b88652804f2c9c10f8f89061e009c19b404383c20f143528a670f5a0c2c56b4041800a255c44a8a3b001a299400787d31365003e07589e5078a00144ab83650612226c1238b4b0cea299c39a800f004e083c01240278056001400a8229016606fa007c0eb13ca0d941e28b4b14ce1cd400289571abe1aba006ca3b01d6279400689b306ca0c2400583c119ea0fd45d8809f1b09003651d800512ae1cec44f8cf51476003c352879301d6279449a83c30e7600144ab856d19be1abc3da8a110cfe225412c80830446009c523810100861c643288d9d0082003426680bf10b20c046e381911a1d010e04186a501d627941e1833f000a19cc7c487df10da20dc1a4834306020f7465889ca808319446d68d9c804f1a942e6857d08de37040f6400f8e7600144ab8a3b0ada03242d987b519ea1a940078859150e144c66f8a4709ea068c508400f94761cec00289571802003c012c8950d5d003e51d8cf50d4a) (ReplayFast.packedGroup 6 0x1f8427b87dd097e2122111c6890d3e25640f1818f047e1eec34e8a130d26296c08c8223043e22ac1b8830f0191078e34e8a130d26296c34f895903623bf20d2c26d0475063e344869314b6020c33f869d142617cc52487bb0d3e25644768911034a266406a89e7056e0bec4da81810ac21ce404184f70196063c25f8b1d03c6119c23987ab05ad078e06584f702020b0465982bd10da2e044158837089a2d441a48847058a203c0f141a58232086410f837103a609e20c0c239147903d6158806d00aa069407a88ab063205840c042fb85f60be44e683e7136907ae168817c804b03bc01281cb03d50b46168818a86ab148474943518dd20fa2040c08112850c2e14a82cf0615043614a82cf02190d3e270856912010d2e16b8304845f16dc2c280e90012004c0088441045d0d0e4ac801713690d0617582e90115080e1018d1e867b0b3416c830686770ddc0e68432858f13f42bb82cf052a0b1c4bb432d80da061a11ec6af17d9020666b8255010208f44f08f9911fa153c007856d0ac219bc5f689dd08de018a11ecf41010223f418e86991f32003c2b6856117da277433e846f13ca08f46f8409f830e027c1c64081810227920cfc5851e72072c29240818d3e02040cf8bed019e1eec0c187b313ce1eac19643398a9e1554306829513b90cb619283290f2237447cc82a70659067e3dd819f1be1021e04386690281067e2c28081017e384c2c18cf90b0637443c440818d3e012c040899f1522209c3d987ab0f762a5c4f387591642153c19c8bed154601cc0cf89e08673153c16b855501b227744ea8295060e12d41ee80fb16bd020634f804b0cea0ce44ee81150f561d643dd82950a9e151c25a84fd01010ce634f804b0f561ecc3ac87bb13ce15542ae8b2117da2754551858315e617ec4518469066b13fc6e840ed81da122a199c5b70ff5036e06d80ed114501d603a87fa82fb3ce40e5852a804f009c029817d02ca0e520cfc6c71ba238e4222819e86630584451432f8dd20bfa195c08505e60c2c25e829508e1017e02f84ef00da029209dc30b02760c1a0e1c60d088e070c0454097812e062a0b7c92d13b903e60b780f882d305bc0b4416782de059a0c3c187124906160c2892486530f4c49241c383862492192c5c512490c8e2e5892483830704492406d80da249202ac0551249037e06f892481db03b449241d183a224920e6c1cd12490c7e1d9892481a7034c49240db81b6249218dc5d1124905960b2892482bb0574492416182c22492018c7a700610c2e3ce8030860f1e8401843058f3e00c217fc7a300610bd62f4803085e71a9c01842f18be200c2177c6f300610bb6201803085d70fe401842e987ee00c2173c40700610b862f7803085bf1aa401842dd87de00c216cc3f500610b5e352803085ab1dcc01842d38ee200c2167c74900610b363a5803085971dd401842c78af22b620d9c561036508f617e823c85870354512421b8d12086a160c74508450af602583d480cb01ac032418f8aae063a054c0a9192d04c6280813081670f14059400b8b0e002a0dbc3fd036d0aee39b893085731de45504213825e084a15bc36b069d05f618b817c8447020c11142b58b122e120cdc8610335057e313815e806f16e401b42b386da0af20bfc12702fd0ac60f48752855f0014786400f8aea003a04bc0971f6900960128924840b1e2410285c91b650ab602583bf1b95007e00f899685071e344e2878b0a6a0a0a104c175041101ae0358b9d0a5a11c2155c48b0da10006161800081c7038c49242a78bce00c2152c5b71b050a8e023806f040509c61b2830904e2226201bc76d15ad00d601a803705c62322013c02712490a8607d80bf16bd0a7e207829d8f7a042214dc04b0eba0bec6ad42958b9a00c2129c72918d9084e09381d304bd07ae2928def03d507be27f85850b6e14920c5c18b124906261b684da82bf01bc0ce415183de1b120a5c0e90b0a0dcc54d404980922492084c00d060502b6109892481470c447db40758b7e2492028c0a303a6309412f402381ce0db402881511166008c639400f80ea284c67a80751426003c53f40758ae613840928ad10a9e057c2c1848300ea078427e8c3108b6052c40580ad12ee17940848aa2829707842c18a11024a18a40a582530f5600c203ac07509c1057e0928ad109c213f42b9854f0b86057c4ea82950a46130c301415f801e00c4330854f09c2049456884fd0ae607b40c4815e852b15cc0928ad10b9a12720f6c5c317c9057e0f4834a8297052c27e845b18621004625400f8aea15cc2a782950b9a057c27084af007e003c0f685b70b8630ba0f6c4470c1a0e2c51086a90f45003e3b886a7001d057e2b982950b9a1d242b6854f03da057c39387690ee2150c14b83ed0b863cca14bc60309d2301447f42958ae61e4c2078561052a06cc52442958ac234fa149c28714420532148c4590539087e10f89e684371a7c349869d12b2296c10d8a1282f717940bd428f8d2e3952146c4990afe2cba145c9a9169226aa144c58314a90a0e52a827f969209ca13ec94301d6253213dc5b90b92347a10bc21713a909d61d389dc84e716e42e48a1e8423032c2ab84f70e26326a01ec00d132e00f4108421382de0d52108c99714ca065c51d420193063c2c4f341e794ee260a0bbc1770426097a0ecc04b12fd)) (q (ReplayFast.packedGroup 6 0xb741a0808d132e0eb417c82690a962084413875d05362a7441c87d7152e0e141c18ec91686248c61481570326079403d817105ca207413082850036077a103c26f004a01e43d9820704db076c48742078f6628ec4cb8699081e2d240cb8c530a9e183414a816283fb13bc4df41b3867e05240d981eb8f6600320d9c025067e052403c81b304dd070e01c81d505ba0bac1a082e9016206a421941b3807207543d981b3085e02c417a803d10be18320d9c03903aa0cfc16e82eb06820ba4058843306f600f40d4c06d03160cb40698143130a070a0bec2f5065d05b608080b105ea0444380833c8127024c172415d81160b7c1824149804a075401c820702920dec0a6815d086505260e5802503aa161479c81eb02fa17fc0c28495029104e61b6816c81df01842c4875f06c1009601280ef0f7a0012077cc6f13ce06a44c1804b00f200940028693164203bc15e8aa304fa374415388d7027223f40bbc1b30eb104e62c1858515e605da077cc6f13ce06a44c1804b00f20094002869317da03bc35788fc81df01e401280050d2609540778b4903f903be63789e70352260c012826d009601e4002869316420b0c4ee82cf052a15fc185830701de1ba416d827b05e6186c7c789d5056a022c09c82ed08ce152c32f8d471f750b0e03c8025000a1a4c5a44299854e0c1a0efc6cb1b45073e3d98004804b1d540ef8025039e02447298b21095a271213ec2cb077a2712117c5c3045d09c63db82c484532d2452441df8f6e00920e7c29d004903063de801e804b01e401280c118de279c0d4c4ad035103ae393830a8183260c0ff8c6f13ce2c84060850d01d62fb455189c50d8e0e641618f29010103ae2b68766818331bc4f38b21130607fc34c80c101d62fb42c28aa3138a0e64040861b066a2d12075c0c113ca2c840ff8699019e303c4ea80eb133e0b343b385890aaa2774077cb21052a0c2c3068229060d03ae0ff8b510c12209c19c85550fae2a5c24c89dd045a0b7c18540c196421a642c1827b17da2d244ee82cf052a15fc18583070dd20bcc1778017188612644cf89d500520b9c0ef402581d6250c01288f501aa24f413e80ef0182073c19b837d067e0af41378f8081d7009413880eb17da0af414c8e52857b2c8415e42c58a1a244214cc7b704e103ae28580eb0a1a1edc10f427180f21a6401288fd1ae62c8419283291ac227144c189df17d900967838299004a09c45f642c1815a315c169830b149100960e58f390b0a33e40128999057b0ca44e242719e0e09c4285829c85333c1c138831d051f1ef4181427193ce09b619481a884d7021417986c484a70b5c169832a84831ecc08441498c1a052414a8d00823f0dac08f81d30201047e16c836b00060b340e48a2104822cf41ad8253062a0cf414a811e80f301e466a8a5a84cb012c0078cde849710cc216815d85d602c204fc15d013d07ae0e585851e7207aa11dc7a905b9071e183842f05ea02c20bbc60d038e059a03cc079069a2782013c317004d01e60bb851f00f105e62be82950d7d05de03c853509be2e443b68178800f001c14c817682f716e40ed817a84730d04183421b83a60cea03cc1b904722e4410d81e900f108e610d85b90ab5088e153833c84371eec52c421985960bfc1c78307123a0b5a103c0ef004a072c10382fd05a107e618d8049031505b60b681c103a202c444441f5885610b404d8a2083c7077470341c589fe34a20d2c2d3060d063e16c82cd0609062628d845f15c61fda0c0c62707fa06742598088827315fc17a8f3482570c3c691411585ea2c9207ec295060d03060928091061a0c3c0fc80c1081e03ac5f68729086a173c2de84ad001214d43c540cb8b6e03f2060c0910182024420780eb17da0494186830f03f209344a284571da61cbc6188309081e03ac5f687b70f7e0d342bb89b514260a3c52440c18e5212b43c6409181aa3e6a02bc2d705e60b4c0a884bc80630b641b6802303ae00b42184023819622cc1898315115600c402b80231dea161202bc8b30612266451e80cf01220c4c18a88ab0622273439782f70e5a000c4ac832110522ab406c8a130182015c524839f0aaa2c740c48f990ece1114015867f1f99032e0e680ca806322cc18489990e5e1ca439688930cea04945a081c5039a2c0c09981db04963e7408a8a650f620b7c01884bd0bbe09ac23384711a06154451e410185b210c206fc04f1f31032e1b682b102d9031e02a80df031502fe0278758815f0b3416c812704e1024668883a1015e273200cc9591426296c355804f010600642f98a490e7204ac041895914261aac2f98a490e72013c6e589108033296c041895914261aac0278231047e09144da80c71492040409c8911019628f437b84551256024410c82650946122c4cc848f017e006209cc245136a1cec027812b84122a9451e4101827209144da804f0302032e3e98910818f296c02784ed048a26d40d2891108de1cec04881f2809f19fc34986890d3e1a7452d808312b2284c3dd81e31222063c118823f048a26d41118999009e0064524867d0afa11bc06385430f560a52063c5050fb61102048c6f704ca38fa00cc73b0ac20062027c2231332078c48887bb018e032c51e81cb0435006608082e3106a200c4178a8b14fa0be45098a5b1c0a2d4409581f5003202445aa804f147a) (ReplayFast.packedGroup 6 0x4ea077c0390271033e01c821a819700443dd807901961a640088a3b0ace265a065c2470021029e1a081c1085901de215843303a20d02001c00303ae01da052c2d70a060b84237854c804b1eec008401b80363d04008401b8f7e004600d802503d20042034c2df06950046008801b004a01a4590842d02920bfc2f6878c80d30044012834103ba00b42194023828e0454088401180360094008802300f100de1968d570315008e1bb850d06d60dc420781c903b205da008c01b004a00441b683650a1a009400d8b2105b203f40c78223067a07a4011808d14421e4416f82ef09be34a41568a1e8023006c0128b21002203f401b81e9138a01a42dc85c9011a0c1c16b81b90d1609fc47f408d85ea17b4133406995ae0dea01bc011004a076c011c01b164200940f4842f01620bd418382cf05ae1a2c141401180362c8401282eb082e2714046802306f600dc5418ad70b4a3b845a481b901fe0fb4139800900220b3c14a84410239008e0128373003602345908417083a107c174834105d60b742078079004601a415a80a502f60b3c2bf8a53037236ca052cb21138a076405380a51a121d62053c0a7150a28ca052c7590a6e2b0a034cb21138a0f7414a80690515023603c8693055d01a64e281d9032601a41808125011a25340538a3311b627bc13483a1104220a43048a9d100e153c2ae8347068a30a45038103020a06f43e384ef02e202942ff80cd1b1901a60ec8aa503260764092808d129e237c4c7826903fe0e84067882110523e646078b5f153a201c2a78a0918521f1c27780a50bfe01a42d48173031a06f2011c3250351006e012801b023e008c0658079004a006c0b489b50e76074c0b58093034610c40e4899903b624440d089df104228f44458f450eb2284c2b081de8047032c012801b0682078c0938079004a006c0b480cb03860d040f1839905d6072417483dd136a1cec4cc80ef052a02f40118910817b15fc14682a1017903be0ee89b51492095c16280ef02da284c2a98a3c83870d0415881e2819701e4012801b02d226d41b883771222070c0d989990e76032c0d0882111163d1450981c90eb21abc2b08a3d03bf2924086829508ce11bc1a882fe83931a4c00240fd859e03f20e1c025068205a400d8377122201e439d80050d26395452482950045032e1658227052605341c781c90e460a6406541b383a6024a0c9c54b130105b60ee858500ed05a60e7801a82cf01b41968a610315057616a85b709fe0ccc71881670b4d0526216842b03920b220a3c2cb063e0c1c39182188223075418f842e81970b2c1138293071e0e3418c816880ef0ddc0a3401b803601dc4ac80790d32009406580af1332012c088833d05aa0b4c6c186af147a170c3ac854f052e003a088c077004a032c05789990096006c4ac80790d320442065c01b00ee256403c8699004a26d439d814902ba0bfc374834302ae0b7c51087590a9e15b40658a3c82bb1cec34c8023068105264da873b02230a5403dcdcb149101de137801b0f660444012807b067a02bc03c899705aa1a644ef8f99001e01dc51d411180f2009400d87b300f602bc14a8425022101ee03c8699004a05240ae82ff02da28844d98193132e003403d85771caa291a0c9c69913be182451d854f00f505b637482df002e26ca0aec29510b604420a4c079004a26cc1a086990e760524011c0230eb1052639d81118d320a5401ac7590ac2291a011c54f09ae003a00dc01b004a00d416289b503b60b3416c836d086200b4058809b00460444159824f06263b12072c2cd05b20db40ed816c806b006c01a8cce8127075401c842e806b009401a87b303b6024c17f89b306da0cf4080872905a600b404d86251165024e0ed82f5016210c41b689b2809b22cc17a8729067900d616c8ed68037009403c801b12b20b140ed805d1332024c0268149147a161401a842f01620bd417f860d0dd2170c2db801702ae360a01ac1ff0d321cec207839901ca18245578821104e2a743eb8a971852032c0ab8237045a00d2065c15d019618320aec295054e29242ae8a131b06170c11a415785ae0b4c1798304829307fc34c80cf0c12303c2a7855514262924167829500520c1c27480a185aa0b4c6c1404d858a01744cc81ff03b61a644ff88ed0e76103c1ee82dd05d60d0417489cd04d202c404683a1104220a44138609153a201c3eb8c291686248c11980fb14ca028451e82c7149215740828103142601340de84ef0f8e03344df8d8d014902862a780d90aaa284c524829509ad024e03c8959004a076c34c833f029200e451e8093085e07d405882f505fe1ba400b82d705e60c1c05682d50c1a18446c181430992062a049c341038602b404982b5142615a462182f30581024e14a82288037009400d8ccf00bb049c0ed83730495006e13782070366009403c87b3003618242a7805d0162072417a807a80bb01e40d98025040e1ecc13687b3067e006c4cb843106f610bc11382690a9601744104035867e00d45a1825b04ba0f8c049405d8b0a01ec17a805c80f70bfc30686e90b8616dc00b82f31ae9017644586090d321cec14a82a702c61574508807700ba186c698852f0f99017621782d700ba057203bc72705a635d41c385c306a50176277805d137e02942e180a100ee35d4169826a80371a6439d840f07ba))) (q (q (ReplayFast.packedGroup 6 0x89c0e340b785ae0044041858702da05ac0838673037e00cc27f843f016b035c0dc408b85ae0044041837702f604940ef81d301ea0a0413c84ff05aa016c121823f0e620d040458b41096e02e405b82f1035902be00881e500d500863d981c08023008405780b501aa06ec0cd81e90cea02041cc819500b216f42848011030204fa08ec4df03f502d601080b5015f336c00a80d50256279c08e8f4b015d047608e8021010609140bd81e903be021416a80dc8257047401082d900ee03cc05181570256011c0da87b31b0504ae00a804b0342003c053875881e71ed477a40db89fe122c0798249037e050400940b5810602540cd80b501e60c4c12481bf0282071423440b5810601640ce80950cea122c4508315034502be18e802101020dfc1cc83ad005e0ea40e58577015e138c07180db0169008601080ab815604860cd8059154502ae04180950f7606ec181409580b2067405581e0804304740958021122204840078094824304840b5412b80423bd208ec0cb00b2066c3d68aa2815701640cd84ad03ea1e3c21e8521015500863bd811d0f6a00540658021024305b40c98106823b00540b580218f660082083c033037e077c16b80830ce610fc0a2811d02720b4c1798151010903de095852712ce01bc20240878b0a020c79c819f039607bc3978727091604c407a80f7010d009e2c28f390396058401340a79e7e029c10a40f5824204f409c40f1863e05940c340cb8f523c0a053cf3f1205008610a8a1104ca243a00ac0150196083c07880830cea279c78080f5014e01940e8810703a20c24010410781d23c8a078c0f1020b03a40e88f2280cb19d41b3806481eb020c16a84ff125d0086104802101b903c63d480f4813303c404c40f5861219d404181d101ea041408380dd00de00861698021025d037609c8203008e04aa04cc0dd0131083e00a80cb041b0c240c4c365019100460c4801080f318fc008401980f200620c0c1810021052e0a5801083db07b4008415f82be0042104c2a30021081e148801080d701ac00841ff844200420fac5a1002107a610e801083cb082400840b381660042094c129002107861078010806700cc008408f811e00420efc35f002106c60d8801083bb01e4260417582ea0042005c00b00210226044801083af1194008405980b200420e8c4a1002107262588010835706ac00841c384a200420ddc1bb002103460688010833b06740084123824600420dac1b5002103de07b80108383083400840e181c200420dbc1b7002106fe1fe8010837b12e40084195832a0042064c0c9002106e675e8010835f11e4008415982b20042032c0650021069e0d78010834706fc00841a188a6004200ec01d00210086010801080e701cc008419b83c200420c9c4390021063e0d38010831b1c2c008418584c600420bfc83f002105ee33d801082ef2b740084083810600420b9c8c7002105c63a7801082db19bc008416b8dee00420b4c8c50021058650c801082b71bc40084155864e00420a9c6a1002105160a28010827b04f400841498ec20042031c0630021051e7d48010826304c4008412d825a004209fca45002104e67af801081e703cc008412f94020042095c65300210496495801080df01bc00841218ca20042023c0470021047e3248010823b192c00841198c9a004208bc65500210456228801082231154008410b8d560042065c09f1331019e03380b081470b5411140a189fe028a03bc0110cea0adc1b58064802b028400a891100ee3bb200acf07013e02843d9801480af004404186530e323d7c02b866b04a5027616a82d31a51009e0ed85851e7200e40e58185158a009c4c2809d0c1d028606580a11dd9041e16a82a70b6e13fc08b40a18022266404184a1024e29942d08f0305ae1eec08380f102aa22ac095873101e60282083c0110b4204fc2cd88ab02be08847698047054904163dc8f4081eb004425082d7010619ec4958159024604f410182d509fe36bc12c843c819709bc04f87b300221ed408c800f1366129450840a78022128437b409f8f66265a011c2dd004501e6319801080ef056c4cc401180ee004202ac1d5012600e404f80b0809300344cb401f8092032a008c055003e0f6c00840518d5e0b1200fc051003e004439a8079058a1d6c07a401f803e004402a87ab0019007e02880f5014e015400887ab003e041453281b9171d007e00f8998820b01e40538a6503d21d9c3c885550b5a05ec523410383b624f44cc8b050241015602a80a7820e004202ac0110f52029c53281e90b0638341ae402799f2009c02a40f5814e085202ac18b0a56061402a81610879032e69680f4816b062c0c28055066102be143873307f602d41c640a78f56004204cc24d114501de3d6801080a31ea40084025859e0b541708306802b0054487401b807201dc01680a70161004600887b50036004403c80250196014404c8103015e26d2081c33f092e26d204cc01b004a032c04c8010817f05fc1b9812702a6042a04cc91102b628f42b280af012b26d4532873b017d014601280cb0036256409781d306e2049c0b5843305ba0d040cd80950132084c35e8050819700440658b2100362b5c0dc80110f762bba065c7bb0019021616b808505e611d2012c0cb004a3bd40084025803607a47068b210f1600942d640ff8b2a) (ReplayFast.packedGroup 6 0x67424580b511550046003800d12221cdc532868903e6001c0068a650d120054488873701e6004403d40159e06003600a87a9003e1ecc00c400981e6076c2c48009052a0b3c3068a53001a208a00cc007003228ec10a89fd148d007e07985890222064c0ba8020802b1ecc00380151476012448782150d1e277a00cc0f30afa0a5416784d70682009407e872705a6150c1f684e9007a180a00ac007002a01f407982fd04de0954031867f0f66001c29f8035121d005607987a900230bf427e81ed0326043414a82cf09ae0fb41a081a48013002400380f30022006451e8589081e06c44ac868f1e0603bc1a186e9002a00bc05682d306162d240ee40158072075400a801e8033162479c81cb02c100260798011001216243d487b30031005616e8014803300f4017823b00a9005604682fe80230054079800712221cdc00c89590d1e00440f9401983aa3c0c02f401581e609bc00a87b3000e1a3c39b86af121d00566c5801182220bf40e581290a5603b42914009839a00e408885871e7205d40dc89671c4a07e403a872f0a023f5404480f6800f001c0088019061200241b481aa8013001c00c8023004e004403380a70012066c0598bed069e0a7c343801504f62d24179830b04e9005603380110106006400480070336009c33a801306121e2400a80710b3a162c301844709e1009e00881d70031008e0188026803300240118007003200c4008802d0212070c1cc87bd010100b600480c11305008e00380190456004200cc009053e008c5f68983009600640048011053e008c4c1802d000e05fc0b68675010601640e4817302e2081c0408ae3037e2f4c1cc83a1034602ec28389b9026a080a00cc019042d00b6008819b00b20ca43c54023837600460038011005a00cc0118eec80670da419f8056805b001c0088309001200b40c4821e805b008c0084027861219d4122806502a60d9c0ad8d3a8023001c0048027005a00c400881e71a220a740404011800e009c018802d03ce3d340c1843500120042018c06b00c20632016c027000e032c018836d0f6a076c080802d009a02c2013c009004e090410f4027804e26640048a3d122215b406f8a64804f001c0658027013e1ed40198077014e014c4ef8cce80670b640ab80a30012396c1d6816d00a616cc3d9890f1aea045427484a702c62a1c10888630d8e20ac7dc8116804f001c06582d9081e0024013809f0f6a055c02381d5000e0b6433a8009012602e404d802d005e00cc2c5833d05fe046c394872706c619c42a64027800e032c16c840f0cea014c3da80a302ae027c0cb81d5017200cc30884e90f6635d2006c2d5054e0ad411c4007800e009c006818e804f019c003800d03920b5c0cd8059004e1e242dc82048027066c26f8a50801b001c00481bb0109001e0098eed002626d403380070e760024006804f147a02fc0284023801207aa009c00903d6001e03381d9000e00dc065804100d229940278959136a002451e80231d9a208454e87590aaa036452480131425008e16b8d110742008c4e640699dae014c1d682f90f663b344a88821153a020c10a8a4701b228440b6817880a700246c5404183b2073c0048a3d0082284c29b80048083095423b8040806f266400487b30091008e16582dd00d2288405c4007800e008a008c081040202a2003c0110196001c03381d5081e0b5c00480b90072006c1bd8027008e00cc01786110b1200da023c96b064602b40cb88fe804f020c17982d300de009a017c1d500661832008c0cb000e2664782806703aa0b5c05c803900360dec01780110066183430880378286025a019c03903aa0bd40b380b10682024a017c08312d60c8c0d3809d1a520bcc013c151005d00462c481fd0c1a26fc1a082a709d2004200fc01f0072031c078818b01a622ac02980e0800f001c011ceed0012090200cc5370211001e067807f0032019c011803301c600240e981df0072053401382eb0682011c037806d04be001c5bf896b006d02163d5810880ff00640ec87a91426001400485371479017e0e981b300be0d0200cc00508ee09543d9801880e319f428181a280cf002402187bb0211015e09380c90322364a021c1bb01e5004e0b6808302d223440ad81bf05e608c417180fb014a021c0098115022d010600c800480670b5c16f8056804f00240ef81d301a21184021401583360472008c1571a5100260558027015e004408280150066032c00483a9051e0202004c2d701060c4405082cb0e62036c0af819d008e0022019c027019600441b682d9008216140ed843100220db4057803300cd010601380cb00221ed4018403380220db42c381a102d606fc01980710082122c21481b902662c0a02bc24302ed00be129816d0109009e06580110106009c017858500fe02dc53287bd13ce076c0898087033a015c08381bf023e0aac4554087808e01bc6c1402f9dea009e00a80cb0022009c3da8585005e01fc3db808080ff00442c282d7010607940bd812503be022c09180f5010e13fc16a82a70b6e05742d3807f033213c4307408b810605ec09281df02b2053c07a82b90879009e16b801101161ed42c281db004e02e408987b3036a043a089c2a70b6e1832087c0b7142200442c280a700961d642ae816309fa0b1c14a81ed0226043c0ae8d750112015a05cc2cb05ba)) (q (ReplayFast.packedGroup 5 0x16009800501e500561ba808e80271eec008c0010605003e001858702c100360008003000e250c0c289d48007000c14f800c800700340078271002a000c002800f0022284c15d80068007003414f8001001e0054001801300b204da00ac7b70019003e3df800d8002001c39b800d0d1223f4007823c802300040e8811103260bf409481bd0132371406e400f8002003c0908d72801f1eec006c00113c90026086816e800b12b400640038002266406a89e6800300041068003001206ec3da8005017e0002004c00100ba00160038737000600040048005001e268c47c89b503360f1456b801d1dc23b7469c89a900222e5c3918225127d003e00380030002003c00a80170d1e1ba400c819b078a2b5c00e830b04fe0a2200cc0070012005412a8003000a003c01d80170dd2000401f81f1021a0c2c39282d503a204b200ac0070006003c10a86890012007c63b400f800a1eec01040058f66001c39b80030012085434787b5003e1d62001c7ab0f52000c4d98005042a003c0038001078a0ebc4e68691046e0dcc3d68ee510661f5c62185a501d2052c22e86ea801f06bc0004005800e1ea410a80090f5a0b140078988800700240dd8a128003010c011802501ca001c021802503b6008c004803f0002000c01d8005021a0a54167857f0a863204529872b0e4e140c7ea81490d720c2a002c0090376284c0138a488007010c01180250002006c003837700560d040f1839905d20f74002868903b6002400c8003136a268c00a802c80070ddc05e82bf000500ae1bb81db03a610c200dc25500860094000840f020500560038013033600fc0868295059e15fc59784470276241400a8355027d00160038009007e284410a89b3000e005c3748027148e0a54167857f01d6150a000c043004a008c3d9809f1366001c01582dd133a0f7400d83ad0012001437e877b0e6e085411b801716fa34bc41788330eba29f441d87f318ce104c1c18045018603340fb88e9000100ae0048215005626ca016c92d135500ae00380170dd20bfc14a8a11004e291a00dc1db081e006c01c89b300560b741a082e90352065c0e58a3a8057001c0498215016205f400b4027925a001a012c00700860094162800903760aec50940258f66001c00480430046007c39b8cd90429007e003803f15a2043400f40238f521eac010c1bb14c9007e007834f120d006600381d303be0ddc0e68039018a0d0402d806d04ee18ac12f4015805603e2008c007097603fa006c059012a07d40ff8078801306ec0068011017e001c00a8011001a03cc4cc8019147a00245248a650aaa1a247cc401982ea064c2c48129010e) (q (ReplayFast.packedGroup 3 0xc2c669813b05de022424c813f027a00a4249803a801f002c0068007001200040ef805903361e2413d813d02160aa2006c7bb0009002e0008d72800b00140008108801300140008bec800b001c0018009001e03a4002800b03a2003401d813d045d003e00180e9000a161400a400981220022006c003000e00140f78585001d00260018007000200142c2800904aa004407380d70bba082c03c800d0b060554088803b00b20462008c003000e002412a80050b0a07bc0068583001f003c0a38525173200ec0db848a801b00044f387b300210026004800100e500260018001000e250c0c2803f001a00144f387a90011) (ReplayFast.packedGroup 1 0x43de80048003000400380050d12000c4ee8b490011000e005800d001e001400180070afe066c3d58295059e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2477551 : (runProg 6 (evenMask 217) (s2477551,get4 s2477551 0) p2477551).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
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
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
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
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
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
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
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
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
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
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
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
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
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
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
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
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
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
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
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
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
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
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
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
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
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
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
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
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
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
  have Z3162 := (m.upC 61 0 [60, 63, 29] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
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
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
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
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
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
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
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
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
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
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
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
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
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
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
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
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h22 h28 h58 h60 h64 h120 h122 h188
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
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
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2477551 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3433,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z880,Z4100,Z880,Z880⟩,Z1594,Z2463⟩,⟨⟨(R u71 Z321 71),Z3775,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1022,Z1834,Z2648⟩,⟨⟨Z503,Z3948,Z503,Z503⟩,(R u57 Z1248 57),(R u121 Z2100 121),(R u64 Z2868 64)⟩,⟨⟨Z699,Z4018,Z699,Z699⟩,Z1447,Z2258,(R u64 Z3173 64)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3563,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z909,Z4120,Z909,Z909⟩,Z1643,(R u57 Z2503 57)⟩,⟨⟨(R u71 Z369 71),Z3835,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1115,Z1869,Z2666⟩,⟨⟨Z543,Z3966,Z543,Z543⟩,(R (R Z1311 u28 28) u58 58),Z2161,(R u121 Z2937 121)⟩,⟨⟨(R u71 Z742 71),Z4037,(R u71 Z742 71),(R u71 Z742 71)⟩,Z1506,(R u101 Z2317 101),(R Z3260 u128 128)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3614,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z948,Z4140,Z948,Z948⟩,(R u101 (R u65 Z1703 65) 101),(R Z2567 u58 58)⟩,⟨⟨Z444,Z3900,Z444,Z444⟩,(R u7 Z1141 7),(R u37 Z1911 37),(R u101 Z2740 101)⟩,⟨⟨Z585,Z3983,Z585,Z585⟩,Z1358,Z2205,(R u57 Z3013 57)⟩,⟨⟨Z787,Z4056,Z787,Z787⟩,Z1537,Z2365,(R u64 Z3288 64)⟩⟩,⟨⟨⟨Z187,Z3713,Z187,Z187⟩,⟨(R Z996 u28 28),Z4160,(R Z996 u28 28),(R Z996 u28 28)⟩,Z1760,Z2616⟩,⟨⟨Z478,Z3924,Z478,Z478⟩,Z1200,(R u101 (R u71 Z1997 71) 101),(R Z2801 u120 120)⟩,⟨⟨Z631,(R Z4001 u22 22),Z631,Z631⟩,Z1392,(R u60 Z2233 60),(R u57 Z3117 57)⟩,⟨⟨Z806,Z4073,Z806,Z806⟩,Z1564,Z2404,Z3352⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3458,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z894,Z4106,Z894,Z894⟩,Z1600,Z2472⟩,⟨⟨(R u71 Z331 71),Z3783,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1054,Z1846,(R u60 Z2652 60)⟩,⟨⟨Z519,Z3952,Z519,Z519⟩,(R u121 Z1265 121),Z2112,(R u57 Z2920 57)⟩,⟨⟨Z703,Z4023,Z703,Z703⟩,Z1476,Z2267,(R (R Z3205 u122 122) u128 128)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3569,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z913,(R Z4125 u120 120),Z913,Z913⟩,Z1653,(R u121 Z2523 121)⟩,⟨⟨(R u1 Z398 1),Z3866,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1121,(R u37 Z1880 37),Z2683⟩,⟨⟨Z555,Z3970,Z555,Z555⟩,Z1317,(R Z2168 u122 122),(R u121 Z2941 121)⟩,⟨⟨(R u71 Z749 71),Z4041,(R u71 Z749 71),(R u71 Z749 71)⟩,Z1513,Z2329,(R u64 (R u60 Z3265 60) 64)⟩⟩,⟨⟨⟨Z160,Z3633,Z160,Z160⟩,⟨Z958,Z4145,Z958,Z958⟩,Z1729,Z2583⟩,⟨⟨Z453,Z3905,Z453,Z453⟩,(R u71 Z1158 71),(R u101 Z1935 101),Z2754⟩,⟨⟨Z594,Z3988,Z594,Z594⟩,(R Z1365 u28 28),Z2220,(R u121 Z3037 121)⟩,⟨⟨Z794,Z4060,Z794,Z794⟩,Z1541,Z2369,Z3322⟩⟩,⟨⟨⟨Z247,Z3721,Z247,Z247⟩,⟨Z1002,Z4167,Z1002,Z1002⟩,Z1773,Z2627⟩,⟨⟨Z482,(R Z3931 u120 120),Z482,Z482⟩,Z1210,Z2048,Z2806⟩,⟨⟨(R Z647 u69 69),(R Z4005 u22 22),(R Z647 u69 69),(R Z647 u69 69)⟩,Z1423,(R u60 Z2237 60),(R u121 Z3132 121)⟩,⟨⟨(R u65 Z843 65),Z4078,(R u65 Z843 65),(R u65 Z843 65)⟩,Z1580,Z2414,Z3384⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3505,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z901,(R Z4110 u120 120),Z901,Z901⟩,(R u64 Z1610 64),(R Z2484 u128 128)⟩,⟨⟨(R u7 Z339 7),Z3792,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1067,Z1850,Z2657⟩,⟨⟨Z525,Z3958,Z525,Z525⟩,(R u121 Z1274 121),(R Z2138 u58 58),(R u57 Z2924 57)⟩,⟨⟨(R u7 Z714 7),Z4027,(R u7 Z714 7),(R u7 Z714 7)⟩,Z1496,(R u37 Z2291 37),(R (R Z3210 u122 122) u128 128)⟩⟩,⟨⟨⟨Z87,Z3575,Z87,Z87⟩,⟨Z917,Z4131,Z917,Z917⟩,(R Z1657 u128 128),Z2537⟩,⟨⟨(R u65 Z421 65),Z3880,(R u65 Z421 65),(R u65 Z421 65)⟩,Z1125,(R u101 Z1891 101),(R (R Z2698 u120 120) u124 124)⟩,⟨⟨(R Z572 u28 28),Z3974,(R Z572 u28 28),(R Z572 u28 28)⟩,Z1326,Z2175,(R (R u121 Z2945 121) u122 122)⟩,⟨⟨Z759,Z4045,Z759,Z759⟩,Z1528,Z2342,(R u64 Z3272 64)⟩⟩,⟨⟨⟨Z178,Z3658,Z178,Z178⟩,⟨Z968,(R Z4149 u120 120),Z968,Z968⟩,Z1750,(R Z2591 u122 122)⟩,⟨⟨Z460,Z3910,Z460,Z460⟩,(R u71 Z1167 71),(R u101 Z1939 101),(R Z2777 u22 22)⟩,⟨⟨Z598,Z3992,Z598,Z598⟩,Z1378,Z2224,(R u121 Z3041 121)⟩,⟨⟨Z798,Z4065,Z798,Z798⟩,Z1545,Z2373,Z3328⟩⟩,⟨⟨⟨Z293,Z3746,Z293,Z293⟩,Z1009,Z1813,Z2639⟩,⟨⟨Z486,Z3937,Z486,Z486⟩,Z1222,(R Z2060 u120 120),Z2843⟩,⟨⟨Z675,(R Z4009 u22 22),Z675,Z675⟩,Z1431,Z2241,(R u121 Z3142 121)⟩,⟨⟨(R u65 Z851 65),Z4086,(R u65 Z851 65),(R u65 Z851 65)⟩,Z1584,Z2424,Z3390⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3515,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z905,Z4115,Z905,Z905⟩,Z1634,Z2488⟩,⟨⟨(R u71 Z365 71),Z3824,(R u71 Z365 71),(R u71 Z365 71)⟩,(R Z1075 u69 69),Z1865,(R u60 Z2662 60)⟩,⟨⟨Z535,Z3962,Z535,Z535⟩,(R u121 Z1280 121),(R Z2143 u58 58),(R u57 Z2928 57)⟩,⟨⟨(R u71 Z733 71),Z4032,(R u71 Z733 71),(R u71 Z733 71)⟩,Z1500,(R u101 Z2310 101),Z3253⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3589,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z928,Z4135,Z928,Z928⟩,(R u37 (R u1 Z1677 1) 37),Z2553⟩,⟨⟨(R u65 Z430 65),Z3892,(R u65 Z430 65),(R u65 Z430 65)⟩,Z1129,(R u101 Z1899 101),(R u101 Z2729 101)⟩,⟨⟨Z577,Z3979,Z577,Z577⟩,(R Z1338 u122 122),Z2193,(R u60 (R u57 Z3002 57) 60)⟩,⟨⟨Z777,Z4050,Z777,Z777⟩,Z1533,Z2358,(R u64 Z3280 64)⟩⟩,⟨⟨⟨Z183,Z3707,Z183,Z183⟩,⟨Z974,(R Z4154 u120 120),Z974,Z974⟩,Z1754,Z2601⟩,⟨⟨Z472,Z3920,Z472,Z472⟩,(R u71 Z1174 71),(R u37 (R u7 Z1971 7) 37),Z2796⟩,⟨⟨Z609,Z3997,Z609,Z609⟩,Z1388,(R u60 Z2229 60),(R (R u60 (R (R Z3076 u28 28) u58 58) 60) u188 188)⟩,⟨⟨Z802,Z4069,Z802,Z802⟩,Z1551,Z2378,Z3337⟩⟩,⟨⟨⟨(R u7 Z316 7),Z3755,(R u7 Z316 7),(R u7 Z316 7)⟩,Z1018,Z1822,Z2644⟩,⟨⟨Z491,Z3943,Z491,Z491⟩,(R u57 Z1239 57),(R u57 Z2070 57),(R Z2855 u120 120)⟩,⟨⟨Z685,(R (R Z4013 u22 22) u120 120),Z685,Z685⟩,(R Z1442 u124 124),Z2251,(R u121 Z3150 121)⟩,⟨⟨Z868,Z4094,Z868,Z868⟩,Z1589,Z2434,Z3427⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3437,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z884,Z4102,Z884,Z884⟩,Z1595,Z2465⟩,⟨⟨(R u71 Z327 71),Z3776,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1038,Z1839,(R u60 Z2649 60)⟩,⟨⟨Z509,Z3949,Z509,Z509⟩,(R u57 Z1250 57),(R u121 Z2102 121),(R u64 Z2874 64)⟩,⟨⟨Z700,Z4019,Z700,Z700⟩,Z1469,Z2260,(R Z3183 u58 58)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3564,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z910,Z4121,Z910,Z910⟩,Z1644,Z2511⟩,⟨⟨(R u71 Z370 71),Z3841,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1117,Z1870,(R u60 Z2667 60)⟩,⟨⟨Z545,Z3967,Z545,Z545⟩,(R (R Z1312 u28 28) u58 58),(R Z2164 u122 122),(R u121 Z2938 121)⟩,⟨⟨(R u71 Z745 71),Z4038,(R u71 Z745 71),(R u71 Z745 71)⟩,Z1507,(R u101 Z2320 101),(R Z3261 u128 128)⟩⟩,⟨⟨⟨Z141,Z3616,Z141,Z141⟩,⟨Z950,Z4141,Z950,Z950⟩,(R u101 (R u65 Z1704 65) 101),Z2574⟩,⟨⟨Z446,(R Z3901 u22 22),Z446,Z446⟩,(R u7 Z1145 7),(R u101 Z1932 101),(R u101 Z2742 101)⟩,⟨⟨Z588,Z3984,Z588,Z588⟩,(R Z1362 u28 28),Z2217,(R u57 Z3014 57)⟩,⟨⟨Z788,Z4057,Z788,Z788⟩,Z1538,Z2366,Z3317⟩⟩,⟨⟨⟨Z188,Z3715,Z188,Z188⟩,⟨Z997,Z4161,Z997,Z997⟩,Z1761,Z2618⟩,⟨⟨Z479,Z3926,Z479,Z479⟩,Z1201,(R u101 (R u71 Z1999 71) 101),(R Z2802 u120 120)⟩,⟨⟨Z632,(R Z4002 u22 22),Z632,Z632⟩,Z1393,Z2234,(R u57 Z3118 57)⟩,⟨⟨(R u1 Z814 1),Z4074,(R u1 Z814 1),(R u1 Z814 1)⟩,Z1565,Z2406,Z3353⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3469,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z895,Z4107,Z895,Z895⟩,Z1604,Z2476⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3784,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1056,Z1847,Z2654⟩,⟨⟨Z520,Z3953,Z520,Z520⟩,(R u121 Z1268 121),Z2117,(R u57 Z2921 57)⟩,⟨⟨Z704,Z4024,Z704,Z704⟩,Z1490,(R Z2273 u124 124),(R (R Z3206 u122 122) u128 128)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3570,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z914,Z4128,Z914,Z914⟩,(R Z1654 u128 128),(R u121 Z2525 121)⟩,⟨⟨Z410,Z3868,Z410,Z410⟩,Z1122,(R u37 (R Z1888 u5 5) 37),Z2689⟩,⟨⟨(R Z569 u28 28),Z3971,(R Z569 u28 28),(R Z569 u28 28)⟩,Z1320,(R Z2169 u122 122),(R u121 Z2942 121)⟩,⟨⟨(R u71 Z751 71),Z4042,(R u71 Z751 71),(R u71 Z751 71)⟩,Z1516,Z2336,(R u64 (R u60 Z3269 60) 64)⟩⟩,⟨⟨⟨Z161,Z3644,Z161,Z161⟩,⟨Z961,Z4146,Z961,Z961⟩,Z1732,(R Z2588 u122 122)⟩,⟨⟨Z456,Z3906,Z456,Z456⟩,(R u71 Z1161 71),(R u101 Z1936 101),Z2758⟩,⟨⟨Z595,Z3989,Z595,Z595⟩,(R Z1366 u28 28),Z2221,(R u121 Z3038 121)⟩,⟨⟨Z795,(R Z4061 u120 120),Z795,Z795⟩,Z1542,Z2370,Z3324⟩⟩,⟨⟨⟨(R (R Z270 u5 5) u22 22),Z3722,(R (R Z270 u5 5) u22 22),(R (R Z270 u5 5) u22 22)⟩,Z1003,Z1787,Z2630⟩,⟨⟨Z483,(R Z3932 u120 120),Z483,Z483⟩,Z1213,Z2050,Z2811⟩,⟨⟨(R Z649 u69 69),(R Z4006 u22 22),(R Z649 u69 69),(R Z649 u69 69)⟩,Z1425,Z2238,(R u121 Z3136 121)⟩,⟨⟨(R u65 Z845 65),Z4080,(R u65 Z845 65),(R u65 Z845 65)⟩,Z1581,Z2415,Z3385⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3508,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z902,Z4112,Z902,Z902⟩,(R u64 Z1616 64),(R Z2485 u128 128)⟩,⟨⟨(R u7 Z340 7),Z3811,(R u7 Z340 7),(R u7 Z340 7)⟩,(R Z1070 u69 69),Z1856,(R u60 Z2658 60)⟩,⟨⟨Z526,Z3959,Z526,Z526⟩,(R u121 Z1276 121),(R Z2140 u58 58),(R u57 Z2925 57)⟩,⟨⟨(R u7 Z716 7),Z4028,(R u7 Z716 7),(R u7 Z716 7)⟩,Z1497,Z2299,Z3211⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3577,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z919,Z4132,Z919,Z919⟩,(R Z1658 u128 128),Z2541⟩,⟨⟨(R u65 Z422 65),Z3881,(R u65 Z422 65),(R u65 Z422 65)⟩,Z1126,(R u101 Z1892 101),(R u37 Z2703 37)⟩,⟨⟨Z573,Z3975,Z573,Z573⟩,Z1331,Z2179,Z2999⟩,⟨⟨Z769,(R Z4046 u120 120),Z769,Z769⟩,Z1529,Z2348,(R u64 (R u60 Z3275 60) 64)⟩⟩,⟨⟨⟨Z179,Z3663,Z179,Z179⟩,⟨Z969,Z4151,Z969,Z969⟩,Z1751,(R Z2592 u122 122)⟩,⟨⟨Z467,Z3914,Z467,Z467⟩,(R u71 Z1169 71),(R u101 Z1940 101),Z2784⟩,⟨⟨Z599,Z3993,Z599,Z599⟩,Z1379,Z2225,(R u64 (R u60 Z3057 60) 64)⟩,⟨⟨Z799,Z4066,Z799,Z799⟩,Z1546,Z2374,Z3331⟩⟩,⟨⟨⟨(R Z296 u69 69),Z3750,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1012,Z1814,Z2641⟩,⟨⟨Z487,Z3938,Z487,Z487⟩,Z1225,(R Z2061 u120 120),Z2847⟩,⟨⟨Z678,(R Z4010 u22 22),Z678,Z678⟩,Z1432,(R u60 Z2242 60),(R u121 Z3143 121)⟩,⟨⟨Z859,Z4088,Z859,Z859⟩,Z1585,Z2427,Z3401⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3521,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z906,Z4116,Z906,Z906⟩,Z1635,(R u57 Z2490 57)⟩,⟨⟨(R u71 Z366 71),Z3829,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1105,Z1866,Z2663⟩,⟨⟨Z538,Z3963,Z538,Z538⟩,Z1282,Z2148,(R (R u57 Z2929 57) u58 58)⟩,⟨⟨(R u71 Z736 71),Z4033,(R u71 Z736 71),(R u71 Z736 71)⟩,Z1501,(R u101 Z2311 101),Z3257⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3591,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z940,(R Z4136 u120 120),Z940,Z940⟩,(R u37 (R u1 Z1678 1) 37),(R Z2562 u58 58)⟩,⟨⟨(R u65 Z431 65),Z3896,(R u65 Z431 65),(R u65 Z431 65)⟩,(R u7 Z1135 7),(R u101 Z1901 101),(R u101 Z2732 101)⟩,⟨⟨Z579,(R Z3980 u22 22),Z579,Z579⟩,(R Z1339 u122 122),Z2194,(R u60 (R u57 Z3003 57) 60)⟩,⟨⟨Z782,Z4052,Z782,Z782⟩,Z1534,Z2359,(R u64 (R u60 Z3281 60) 64)⟩⟩,⟨⟨⟨Z184,Z3708,Z184,Z184⟩,⟨(R Z992 u28 28),Z4156,(R Z992 u28 28),(R Z992 u28 28)⟩,Z1755,Z2604⟩,⟨⟨Z473,Z3921,Z473,Z473⟩,(R u71 Z1175 71),(R u37 (R u7 Z1973 7) 37),Z2797⟩,⟨⟨Z626,Z3998,Z626,Z626⟩,Z1389,Z2230,Z3105⟩,⟨⟨Z803,Z4070,Z803,Z803⟩,Z1552,Z2380,Z3339⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z3756,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1019,Z1827,Z2645⟩,⟨⟨Z493,Z3944,Z493,Z493⟩,(R u57 Z1242 57),(R u57 Z2074 57),(R Z2856 u120 120)⟩,⟨⟨Z690,(R Z4015 u22 22),Z690,Z690⟩,(R Z1444 u124 124),Z2253,Z3158⟩,⟨⟨Z873,(R Z4095 u120 120),Z873,Z873⟩,Z1590,Z2435,Z3428⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3439,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z891,Z4103,Z891,Z891⟩,Z1597,Z2466⟩,⟨⟨(R u71 Z328 71),Z3780,(R u71 Z328 71),(R u71 Z328 71)⟩,(R (R Z1046 u5 5) u22 22),Z1842,Z2650⟩,⟨⟨Z512,Z3950,Z512,Z512⟩,(R u57 Z1251 57),(R u121 Z2106 121),Z2882⟩,⟨⟨Z701,Z4021,Z701,Z701⟩,Z1470,Z2262,Z3192⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3566,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z911,Z4123,Z911,Z911⟩,Z1646,(R u121 Z2516 121)⟩,⟨⟨Z386,Z3854,Z386,Z386⟩,Z1118,(R u37 Z1873 37),Z2676⟩,⟨⟨Z546,Z3968,Z546,Z546⟩,(R Z1313 u58 58),(R Z2166 u122 122),(R u121 Z2939 121)⟩,⟨⟨(R u71 Z746 71),Z4039,(R u71 Z746 71),(R u71 Z746 71)⟩,Z1510,(R u101 Z2322 101),(R Z3262 u128 128)⟩⟩,⟨⟨⟨Z155,Z3620,Z155,Z155⟩,⟨Z952,Z4142,Z952,Z952⟩,Z1712,Z2577⟩,⟨⟨Z450,(R Z3902 u22 22),Z450,Z450⟩,(R u7 Z1146 7),(R u101 Z1933 101),Z2748⟩,⟨⟨Z590,Z3986,Z590,Z590⟩,(R Z1363 u28 28),Z2218,(R u57 Z3015 57)⟩,⟨⟨Z790,Z4058,Z790,Z790⟩,Z1539,Z2367,Z3319⟩⟩,⟨⟨⟨Z189,Z3716,Z189,Z189⟩,⟨Z999,(R Z4163 u120 120),Z999,Z999⟩,Z1763,Z2619⟩,⟨⟨Z480,Z3928,Z480,Z480⟩,(R Z1206 u22 22),(R u101 (R u71 Z2000 71) 101),(R Z2803 u120 120)⟩,⟨⟨Z635,(R Z4003 u22 22),Z635,Z635⟩,Z1421,(R u60 Z2235 60),(R u57 Z3123 57)⟩,⟨⟨(R u1 Z823 1),(R Z4075 u120 120),(R u1 Z823 1),(R u1 Z823 1)⟩,Z1566,Z2409,Z3375⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3472,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z897,Z4108,Z897,Z897⟩,Z1605,(R Z2482 u128 128)⟩,⟨⟨Z334,Z3786,Z334,Z334⟩,Z1058,Z1848,(R u60 Z2655 60)⟩,⟨⟨Z522,Z3955,Z522,Z522⟩,(R u121 Z1270 121),Z2126,(R u57 Z2922 57)⟩,⟨⟨(R u7 Z710 7),Z4025,(R u7 Z710 7),(R u7 Z710 7)⟩,Z1494,(R u37 Z2278 37),(R (R Z3207 u122 122) u128 128)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3572,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z915,Z4129,Z915,Z915⟩,(R Z1655 u128 128),(R u121 Z2529 121)⟩,⟨⟨(R u65 Z415 65),Z3875,(R u65 Z415 65),(R u65 Z415 65)⟩,Z1123,(R u101 Z1889 101),(R (R Z2694 u120 120) u124 124)⟩,⟨⟨(R Z570 u28 28),Z3972,(R Z570 u28 28),(R Z570 u28 28)⟩,Z1322,Z2170,(R u121 Z2943 121)⟩,⟨⟨Z754,Z4043,Z754,Z754⟩,Z1519,Z2340,(R u64 (R u60 Z3270 60) 64)⟩⟩,⟨⟨⟨Z163,Z3651,Z163,Z163⟩,⟨Z964,Z4147,Z964,Z964⟩,Z1735,(R Z2589 u122 122)⟩,⟨⟨Z457,Z3908,Z457,Z457⟩,(R u71 Z1163 71),(R u101 Z1937 101),Z2764⟩,⟨⟨Z596,Z3990,Z596,Z596⟩,Z1368,Z2222,(R u121 Z3039 121)⟩,⟨⟨Z796,Z4063,Z796,Z796⟩,Z1543,Z2371,Z3325⟩⟩,⟨⟨⟨Z287,Z3724,Z287,Z287⟩,Z1007,Z1788,Z2632⟩,⟨⟨Z484,Z3935,Z484,Z484⟩,Z1219,Z2052,Z2829⟩,⟨⟨(R Z651 u69 69),(R Z4007 u22 22),(R Z651 u69 69),(R Z651 u69 69)⟩,Z1426,(R u60 Z2239 60),(R u121 Z3137 121)⟩,⟨⟨(R u65 Z847 65),Z4083,(R u65 Z847 65),(R u65 Z847 65)⟩,Z1582,Z2418,Z3386⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3509,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z903,Z4113,Z903,Z903⟩,(R Z1627 u28 28),(R Z2486 u128 128)⟩,⟨⟨(R u71 Z362 71),Z3820,(R u71 Z362 71),(R u71 Z362 71)⟩,(R Z1072 u69 69),Z1857,Z2660⟩,⟨⟨Z529,Z3960,Z529,Z529⟩,(R u121 Z1277 121),(R Z2141 u58 58),(R u57 Z2926 57)⟩,⟨⟨(R u7 Z722 7),Z4029,(R u7 Z722 7),(R u7 Z722 7)⟩,Z1498,(R u101 Z2304 101),Z3237⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3578,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z922,Z4133,Z922,Z922⟩,(R u37 (R u1 Z1666 1) 37),Z2544⟩,⟨⟨(R u65 Z424 65),Z3883,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1127,(R u101 Z1895 101),(R u37 Z2716 37)⟩,⟨⟨Z574,(R Z3976 u120 120),Z574,Z574⟩,(R Z1336 u122 122),Z2183,(R u60 (R u57 Z3000 57) 60)⟩,⟨⟨Z770,Z4048,Z770,Z770⟩,Z1530,Z2353,(R u64 (R u60 Z3276 60) 64)⟩⟩,⟨⟨⟨Z181,Z3665,Z181,Z181⟩,⟨Z970,Z4152,Z970,Z970⟩,Z1752,(R Z2593 u122 122)⟩,⟨⟨Z469,Z3916,Z469,Z469⟩,(R u71 Z1171 71),(R u101 Z1941 101),Z2786⟩,⟨⟨Z602,Z3994,Z602,Z602⟩,Z1384,(R u60 Z2226 60),(R u64 (R u60 Z3058 60) 64)⟩,⟨⟨Z800,Z4067,Z800,Z800⟩,Z1547,Z2375,Z3333⟩⟩,⟨⟨⟨(R u7 Z306 7),Z3753,(R u7 Z306 7),(R u7 Z306 7)⟩,Z1015,Z1817,Z2642⟩,⟨⟨Z488,Z3940,Z488,Z488⟩,(R Z1231 u120 120),Z2064,Z2850⟩,⟨⟨Z679,(R Z4011 u22 22),Z679,Z679⟩,Z1434,(R u60 Z2243 60),(R u121 Z3144 121)⟩,⟨⟨Z864,Z4090,Z864,Z864⟩,Z1586,Z2430,Z3403⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3524,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z907,Z4117,Z907,Z907⟩,Z1637,(R u57 Z2493 57)⟩,⟨⟨(R u71 Z367 71),Z3830,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1106,Z1867,(R u60 Z2664 60)⟩,⟨⟨Z540,Z3964,Z540,Z540⟩,Z1288,Z2152,(R u121 Z2935 121)⟩,⟨⟨(R u71 Z739 71),Z4034,(R u71 Z739 71),(R u71 Z739 71)⟩,Z1503,(R u101 Z2313 101),(R Z3258 u128 128)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3610,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z945,Z4138,Z945,Z945⟩,(R u101 (R u65 Z1692 65) 101),(R Z2563 u58 58)⟩,⟨⟨Z436,Z3897,Z436,Z436⟩,(R u7 Z1137 7),(R u101 (R Z1904 u69 69) 101),(R u101 Z2736 101)⟩,⟨⟨Z581,Z3981,Z581,Z581⟩,(R Z1340 u122 122),Z2195,(R u57 Z3010 57)⟩,⟨⟨Z783,Z4053,Z783,Z783⟩,Z1535,Z2361,(R u64 (R u60 Z3282 60) 64)⟩⟩,⟨⟨⟨Z185,Z3710,Z185,Z185⟩,⟨(R Z994 u28 28),Z4157,(R Z994 u28 28),(R Z994 u28 28)⟩,Z1756,Z2610⟩,⟨⟨Z476,Z3922,Z476,Z476⟩,Z1177,(R u37 (R u7 Z1974 7) 37),Z2798⟩,⟨⟨Z628,(R Z3999 u22 22),Z628,Z628⟩,Z1390,(R u60 Z2231 60),(R u57 Z3112 57)⟩,⟨⟨Z804,Z4071,Z804,Z804⟩,Z1553,Z2381,Z3341⟩⟩,⟨⟨⟨(R u71 Z319 71),Z3763,(R u71 Z319 71),(R u71 Z319 71)⟩,Z1020,Z1828,Z2646⟩,⟨⟨Z496,Z3945,Z496,Z496⟩,(R u57 Z1244 57),(R u121 Z2093 121),(R Z2857 u120 120)⟩,⟨⟨Z691,(R Z4016 u22 22),Z691,Z691⟩,(R Z1445 u124 124),Z2254,(R u64 Z3162 64)⟩,⟨⟨Z878,(R Z4096 u120 120),Z878,Z878⟩,Z1591,Z2439,Z3430⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3456,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z892,Z4105,Z892,Z892⟩,Z1598,Z2468⟩,⟨⟨(R u71 Z330 71),Z3782,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1051,Z1845,Z2651⟩,⟨⟨Z515,Z3951,Z515,Z515⟩,(R u57 Z1254 57),(R u121 Z2109 121),(R u57 Z2919 57)⟩,⟨⟨Z702,Z4022,Z702,Z702⟩,Z1474,Z2264,Z3194⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3568,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z912,(R Z4124 u120 120),Z912,Z912⟩,Z1649,(R u121 Z2519 121)⟩,⟨⟨(R u1 Z389 1),Z3861,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1120,(R u37 Z1879 37),Z2677⟩,⟨⟨Z550,Z3969,Z550,Z550⟩,(R (R Z1314 u28 28) u58 58),(R Z2167 u122 122),(R u121 Z2940 121)⟩,⟨⟨(R u71 Z748 71),Z4040,(R u71 Z748 71),(R u71 Z748 71)⟩,Z1512,Z2325,Z3263⟩⟩,⟨⟨⟨Z158,Z3632,Z158,Z158⟩,⟨Z954,(R Z4143 u120 120),Z954,Z954⟩,Z1726,Z2580⟩,⟨⟨Z452,Z3904,Z452,Z452⟩,(R u7 Z1149 7),(R u101 Z1934 101),Z2753⟩,⟨⟨Z593,Z3987,Z593,Z593⟩,(R Z1364 u28 28),Z2219,(R u121 Z3036 121)⟩,⟨⟨Z791,Z4059,Z791,Z791⟩,Z1540,Z2368,Z3321⟩⟩,⟨⟨⟨Z190,Z3718,Z190,Z190⟩,⟨Z1000,(R Z4164 u120 120),Z1000,Z1000⟩,Z1765,Z2626⟩,⟨⟨Z481,Z3930,Z481,Z481⟩,Z1209,Z2011,(R Z2805 u120 120)⟩,⟨⟨(R Z646 u69 69),(R Z4004 u22 22),(R Z646 u69 69),(R Z646 u69 69)⟩,Z1422,Z2236,(R u57 Z3124 57)⟩,⟨⟨(R u65 Z840 65),Z4077,(R u65 Z840 65),(R u65 Z840 65)⟩,Z1577,Z2411,Z3382⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3498,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z899,Z4109,Z899,Z899⟩,Z1606,Z2483⟩,⟨⟨(R u7 Z335 7),Z3789,(R u7 Z335 7),(R u7 Z335 7)⟩,Z1060,Z1849,(R u60 Z2656 60)⟩,⟨⟨Z523,(R Z3956 u120 120),Z523,Z523⟩,(R u121 Z1271 121),Z2132,(R u57 Z2923 57)⟩,⟨⟨(R u7 Z713 7),Z4026,(R u7 Z713 7),(R u7 Z713 7)⟩,Z1495,(R u37 Z2285 37),(R Z3209 u122 122)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3574,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z916,Z4130,Z916,Z916⟩,(R Z1656 u128 128),(R u121 Z2532 121)⟩,⟨⟨(R u65 Z418 65),Z3876,(R u65 Z418 65),(R u65 Z418 65)⟩,Z1124,(R u101 Z1890 101),(R (R Z2695 u120 120) u124 124)⟩,⟨⟨(R Z571 u28 28),Z3973,(R Z571 u28 28),(R Z571 u28 28)⟩,Z1325,Z2172,(R u121 Z2944 121)⟩,⟨⟨Z758,Z4044,Z758,Z758⟩,Z1527,Z2341,(R u64 (R u60 Z3271 60) 64)⟩⟩,⟨⟨⟨Z164,Z3653,Z164,Z164⟩,⟨Z966,Z4148,Z966,Z966⟩,Z1749,Z2590⟩,⟨⟨Z459,Z3909,Z459,Z459⟩,(R u71 Z1165 71),(R u101 Z1938 101),Z2765⟩,⟨⟨Z597,Z3991,Z597,Z597⟩,Z1372,Z2223,(R u121 Z3040 121)⟩,⟨⟨Z797,Z4064,Z797,Z797⟩,Z1544,Z2372,Z3326⟩⟩,⟨⟨⟨Z290,Z3733,Z290,Z290⟩,Z1008,Z1799,Z2633⟩,⟨⟨Z485,Z3936,Z485,Z485⟩,Z1220,Z2055,Z2830⟩,⟨⟨Z652,(R Z4008 u22 22),Z652,Z652⟩,Z1428,(R u60 Z2240 60),(R u121 Z3138 121)⟩,⟨⟨(R u65 Z849 65),Z4085,(R u65 Z849 65),(R u65 Z849 65)⟩,Z1583,Z2420,Z3388⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3512,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z904,Z4114,Z904,Z904⟩,Z1633,(R Z2487 u128 128)⟩,⟨⟨(R u71 Z364 71),Z3823,(R u71 Z364 71),(R u71 Z364 71)⟩,(R Z1073 u69 69),Z1861,(R u60 Z2661 60)⟩,⟨⟨Z531,(R Z3961 u22 22),Z531,Z531⟩,(R u121 Z1279 121),(R Z2142 u58 58),(R u57 Z2927 57)⟩,⟨⟨(R u7 Z725 7),(R Z4030 u120 120),(R u7 Z725 7),(R u7 Z725 7)⟩,Z1499,(R u101 Z2307 101),Z3251⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3579,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z926,Z4134,Z926,Z926⟩,(R u37 (R u1 Z1672 1) 37),Z2545⟩,⟨⟨(R u65 Z427 65),Z3890,(R u65 Z427 65),(R u65 Z427 65)⟩,Z1128,(R u101 Z1898 101),(R u37 Z2719 37)⟩,⟨⟨Z575,Z3978,Z575,Z575⟩,(R Z1337 u122 122),Z2191,(R u60 (R u57 Z3001 57) 60)⟩,⟨⟨Z771,Z4049,Z771,Z771⟩,Z1531,Z2356,(R u64 (R u60 Z3277 60) 64)⟩⟩,⟨⟨⟨Z182,Z3666,Z182,Z182⟩,⟨Z973,Z4153,Z973,Z973⟩,Z1753,Z2594⟩,⟨⟨Z470,Z3919,Z470,Z470⟩,(R u71 Z1172 71),(R u37 (R u7 Z1962 7) 37),Z2788⟩,⟨⟨Z605,(R Z3995 u120 120),Z605,Z605⟩,Z1385,Z2227,(R u64 (R u60 Z3069 60) 64)⟩,⟨⟨Z801,Z4068,Z801,Z801⟩,Z1550,Z2377,Z3335⟩⟩,⟨⟨⟨(R u7 Z315 7),Z3754,(R u7 Z315 7),(R u7 Z315 7)⟩,Z1017,Z1818,Z2643⟩,⟨⟨Z490,(R Z3941 u22 22),Z490,Z490⟩,Z1235,(R u57 Z2067 57),(R Z2853 u120 120)⟩,⟨⟨Z680,(R Z4012 u22 22),Z680,Z680⟩,Z1437,Z2250,(R u121 Z3149 121)⟩,⟨⟨Z866,Z4092,Z866,Z866⟩,Z1588,Z2432,Z3425⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z3545,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z908,Z4119,Z908,Z908⟩,Z1638,(R u57 Z2499 57)⟩,⟨⟨(R u71 Z368 71),Z3833,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1110,Z1868,(R u60 Z2665 60)⟩,⟨⟨Z541,Z3965,Z541,Z541⟩,(R (R Z1310 u28 28) u58 58),Z2154,(R u121 Z2936 121)⟩,⟨⟨(R u71 Z740 71),Z4035,(R u71 Z740 71),(R u71 Z740 71)⟩,Z1504,(R u101 Z2316 101),(R Z3259 u128 128)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3613,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z947,Z4139,Z947,Z947⟩,(R u101 (R u65 Z1698 65) 101),(R Z2565 u58 58)⟩,⟨⟨Z440,Z3898,Z440,Z440⟩,(R u7 Z1139 7),(R u37 Z1910 37),(R u101 Z2738 101)⟩,⟨⟨Z583,Z3982,Z583,Z583⟩,Z1341,Z2203,(R u57 Z3012 57)⟩,⟨⟨Z785,Z4055,Z785,Z785⟩,Z1536,Z2362,(R u64 (R u60 Z3283 60) 64)⟩⟩,⟨⟨⟨Z186,Z3712,Z186,Z186⟩,⟨(R Z995 u28 28),(R Z4158 u120 120),(R Z995 u28 28),(R Z995 u28 28)⟩,Z1758,Z2615⟩,⟨⟨Z477,Z3923,Z477,Z477⟩,Z1182,(R u101 (R u71 Z1988 71) 101),Z2799⟩,⟨⟨Z629,(R Z4000 u22 22),Z629,Z629⟩,Z1391,Z2232,(R u57 Z3116 57)⟩,⟨⟨Z805,Z4072,Z805,Z805⟩,Z1554,Z2382,Z3351⟩⟩,⟨⟨⟨(R u71 Z320 71),Z3769,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1021,Z1833,Z2647⟩,⟨⟨Z499,Z3947,Z499,Z499⟩,(R u57 Z1245 57),(R u121 Z2096 121),Z2863⟩,⟨⟨Z697,Z4017,Z697,Z697⟩,(R Z1446 u124 124),Z2256,Z3167⟩,⟨⟨Z879,Z4099,Z879,Z879⟩,Z1592,Z2462,Z3432⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2477551 ok2477551)
