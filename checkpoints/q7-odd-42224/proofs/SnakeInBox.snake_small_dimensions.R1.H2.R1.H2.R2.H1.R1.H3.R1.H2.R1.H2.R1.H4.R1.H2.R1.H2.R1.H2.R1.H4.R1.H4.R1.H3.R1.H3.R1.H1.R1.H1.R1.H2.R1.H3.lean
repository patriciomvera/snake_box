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
private def s2480013 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 3522881) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 125906229469349) (lf 8412670172895966150788) (lf 130307497435301)) (node (node (lf 9961593105864873607174) (lf 1597575) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 130303739076749) (lf 647239) (lf 139104127639781)) (node (node (lf 100615582834835) (lf 139649252048936) (lf 100615582834835) (lf 100615582834835)) (lf 134702591025317) (lf 135804653068487) (lf 16980549861)) (node (node (lf 121508719730837) (lf 16912449600) (lf 121508719730837) (lf 121508719730837)) (lf 139100906021045) (lf 123709890928797) (lf 1148555359906676926))) (node (node (node (lf 4630814725) (lf 3473749) (lf 4630814725) (lf 4630814725)) (lf 100617059377319) (lf 99135754527527676485877828) (lf 128108608643239)) (node (node (lf 14026940553) (lf 92369177608216) (lf 14026940553) (lf 14026940553)) (lf 11745452199) (lf 15101206673) (lf 17114718443)) (node (node (lf 10330573015638421454868) (lf 17047060606) (lf 10330573015638421454868) (lf 10330573015638421454868)) (lf 105015777091763) (lf 53332287332425) (lf 17114783959)) (node (node (lf 14966579355) (lf 13893173320) (lf 14966579355) (lf 14966579355)) (lf 35738356211743) (lf 140202833862871) (lf 3350935))) (node (node (node (lf 1237127) (lf 3457383) (lf 1237127) (lf 1237127)) (lf 97318121824421) (lf 7969930299079227113608) (lf 57731139051561)) (node (node (lf 46731190509587) (lf 139648178307096) (lf 46731190509587) (lf 46731190509587)) (lf 1466419) (lf 48933972254741) (lf 15638077617)) (node (node (lf 7969822190145161576596) (lf 12214337590) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 101717107974297) (lf 119311307448473) (lf 16980598971)) (node (node (lf 123705863938201) (lf 16912449615) (lf 123705863938201) (lf 123705863938201)) (lf 35738356260913) (lf 123709890961569) (lf 3211543))) (node (node (node (lf 110512261177481) (lf 3219847) (lf 110512261177481) (lf 110512261177481)) (lf 102815948431523) (lf 7315529805) (lf 16040960235)) (node (node (lf 99516339658901) (lf 139648446742556) (lf 99516339658901) (lf 99516339658901)) (lf 12550824099) (lf 134704470204565) (lf 2023669)) (node (node (lf 981871590655615122) (lf 117660227125306) (lf 981871590655615122) (lf 981871590655615122)) (lf 9224227824150619963546) (lf 68725718605909) (lf 1139548161054703804)) (node (node (lf 1351717) (lf 126458870415456) (lf 1351717) (lf 1351717)) (lf 55530236715013) (lf 15504007331) (lf 3391797)))) (node (node (node (node (lf 1597573) (lf 3227975) (lf 1597573) (lf 1597573)) (lf 125905692565637) (lf 98531217821735768159698950) (lf 8707908163813707907236)) (node (node (lf 1302663) (lf 14227767303) (lf 1302663) (lf 1302663)) (lf 8707709976289488486540) (lf 1695943) (lf 15906676941)) (node (node (lf 118209782161559) (lf 1409088) (lf 118209782161559) (lf 118209782161559)) (lf 9002857885867424759972) (lf 9076798002144061571222) (lf 16443547829)) (node (node (lf 8117414157133615939724) (lf 14227767363) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 103915996946589) (lf 139103053717709) (lf 8523849793))) (node (node (node (lf 10000375941) (lf 3408215) (lf 10000375941) (lf 10000375941)) (lf 127005875364007) (lf 99135754527527676485861384) (lf 8781695141208057757862)) (node (node (lf 7674638256168252833928) (lf 102264782405656) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 16040452263) (lf 6107603027) (lf 17114718383)) (node (node (lf 88520954929301) (lf 13087703092) (lf 88520954929301) (lf 88520954929301)) (lf 105015642841255) (lf 5973385241) (lf 16577650871)) (node (node (lf 8191210140627843104918) (lf 125357748158536) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 105015911309487) (lf 140202699612319) (lf 3514795))) (node (node (node (lf 22541666164741) (lf 3162479) (lf 22541666164741) (lf 22541666164741)) (lf 101716168335497) (lf 8560262142083443753096) (lf 128108608659625)) (node (node (lf 29138736029701) (lf 100066027552796) (lf 29138736029701) (lf 29138736029701)) (lf 3557187603) (lf 12544200348022960848916) (lf 130857454665904)) (node (node (lf 1269787) (lf 116560447045686) (lf 1269787) (lf 1269787)) (lf 101717040758936) (lf 1008925627905540248) (lf 16846250171)) (node (node (lf 1008894837821505688) (lf 117661971955796) (lf 1008894837821505688) (lf 1008894837821505688)) (lf 4362575905) (lf 1013431976714698912) (lf 3408153))) (node (node (node (lf 7379454317793767399558) (lf 3383707) (lf 7379454317793767399558) (lf 7379454317793767399558)) (lf 129205167022243) (lf 7315496973) (lf 16040943843)) (node (node (lf 117110136316053) (lf 102265856147496) (lf 117110136316053) (lf 117110136316053)) (lf 1387141674136125476) (lf 9002984002601856041108) (lf 2007219)) (node (node (lf 85837127663781805736280084) (lf 138550948364346) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 35738222026805) (lf 53332555767837) (lf 1139544861982818492)) (node (node (lf 55528088969221) (lf 138553766936676) (lf 55528088969221) (lf 55528088969221)) (lf 117111747322053) (lf 57731139264581) (lf 3522869)))) (node (node (node (node (lf 1597587) (lf 3539273) (lf 1597587) (lf 1597587)) (lf 8412490009117514285188) (lf 8486466157489704943750) (lf 1892455)) (node (node (lf 1187857) (lf 15033171975) (lf 1187857) (lf 1187857)) (lf 4228259887) (lf 123709085556937) (lf 15906480301)) (node (node (lf 6715326495144419672198) (lf 1409103) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 9002857885867424645268) (lf 1777753) (lf 1040503)) (node (node (lf 2080595991) (lf 15033983072) (lf 2080595991) (lf 2080595991)) (lf 851282596235411612) (lf 8265136760400524181660) (lf 1024065))) (node (node (node (lf 13221666949) (lf 3514795) (lf 13221666949) (lf 13221666949)) (lf 8486322024707295297670) (lf 114912455614601) (lf 1908841)) (node (node (lf 10403094675) (lf 109961363914776) (lf 10403094675) (lf 10403094675)) (lf 97318524526761) (lf 14295916691) (lf 9372022478413690945710)) (node (node (lf 119307280507017) (lf 116560312827956) (lf 119307280507017) (lf 119307280507017)) (lf 135802505322663) (lf 123709622509781) (lf 2056315)) (node (node (lf 53328528777241) (lf 14227767375) (lf 53328528777241) (lf 53328528777241)) (lf 140200551866527) (lf 9371950412022486253726) (lf 3227913))) (node (node (node (lf 79791760533807327459983364) (lf 3482023) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 8560118009301034123428) (lf 1794253) (lf 15638241481)) (node (node (lf 46732801122309) (lf 109961632350236) (lf 46732801122309) (lf 46732801122309)) (lf 3959840803) (lf 119311307530389) (lf 974899)) (node (node (lf 102815008792731) (lf 126456051843126) (lf 102815008792731) (lf 102815008792731)) (lf 94905178124558541550665754) (lf 16846135515) (lf 8389500989)) (node (node (lf 11476967587) (lf 138552693194836) (lf 11476967587) (lf 11476967587)) (lf 680003) (lf 6913040483) (lf 3391773))) (node (node (node (lf 95117487743109) (lf 1409031) (lf 95117487743109) (lf 95117487743109)) (lf 1053944579064422562) (lf 14832738501) (lf 9224444023324234498218)) (node (node (lf 117110136283269) (lf 11274936360) (lf 117110136283269) (lf 117110136283269)) (lf 1387141674136010772) (lf 48934106587159) (lf 2023603)) (node (node (lf 121506840682651) (lf 13422362688) (lf 121506840682651) (lf 121506840682651)) (lf 68723570860085) (lf 123709890978005) (lf 140204578824383)) (node (node (lf 125905424130211) (lf 139654889193596) (lf 125905424130211) (lf 125905424130211)) (lf 117111478853765) (lf 13134568226422340206660) (lf 3506487)))) (node (node (node (node (lf 1409359877) (lf 3342667) (lf 1409359877) (lf 1409359877)) (lf 1368103) (lf 40136939708425) (lf 108203214782563847118798886)) (node (node (lf 11879456909) (lf 16912449543) (lf 11879456909) (lf 11879456909)) (lf 11879702699) (lf 14027432081) (lf 139104127393965)) (node (node (lf 1253401) (lf 15033794656) (lf 1253401) (lf 1253401)) (lf 11437512784544503578662) (lf 48934106603545) (lf 7986798679)) (node (node (lf 12819112095) (lf 16913031292) (lf 12819112095) (lf 12819112095)) (lf 1135011022027194524) (lf 1826911) (lf 3227907))) (node (node (node (lf 188423) (lf 3506533) (lf 188423) (lf 188423)) (lf 10920940892388331929636) (lf 128107668906181) (lf 7047274569)) (node (node (lf 14161240211) (lf 123155503644696) (lf 14161240211) (lf 14161240211)) (lf 11879686313) (lf 8043744303020015894674) (lf 16040927441)) (node (node (lf 119309428007061) (lf 126455917625396) (lf 119309428007061) (lf 119309428007061)) (lf 9076626847213796245654) (lf 123709622509721) (lf 8255135803)) (node (node (lf 88521357631641) (lf 15033172047) (lf 88521357631641) (lf 88521357631641)) (lf 1144019321196298414) (lf 123710025212065) (lf 3211535))) (node (node (node (lf 92919001325701) (lf 3539315) (lf 92919001325701) (lf 92919001325701)) (lf 8560118009301034107016) (lf 1925315) (lf 1049465172316979368)) (node (node (lf 99516339626131) (lf 123155772080156) (lf 99516339626131) (lf 99516339626131)) (lf 12148170899) (lf 134704738771093) (lf 811091)) (node (node (lf 120409073885339) (lf 13087752250) (lf 120409073885339) (lf 120409073885339)) (lf 138001528610971) (lf 14967070875) (lf 139104664527037)) (node (node (lf 15235080355) (lf 126458199326806) (lf 15235080355) (lf 15235080355)) (lf 1728707) (lf 15504023779) (lf 3408169))) (node (node (node (lf 95118293049477) (lf 12214919222) (lf 95118293049477) (lf 95118293049477)) (lf 95119232770189) (lf 14832738445) (lf 1639378441399517260)) (node (node (lf 30238247673875) (lf 123156577386536) (lf 30238247673875) (lf 30238247673875)) (lf 103916265447589) (lf 103367511405016791359471638) (lf 1859795)) (node (node (lf 103914386186381) (lf 14362001472) (lf 103914386186381) (lf 103914386186381)) (lf 68723839311901) (lf 121510733455517) (lf 140203773386943)) (node (lf 99517413531813) (lf 125908377182341) (lf 130307497681093) (lf 3350935))))) (node (node (node (node (node (lf 1106053) (lf 3547567) (lf 1106053) (lf 1106053)) (lf 125905424130181) (lf 1630279) (lf 134705543946405)) (node (node (lf 1187975) (lf 13422878792) (lf 1187975) (lf 1187975)) (lf 6936768500368374268044) (lf 778319) (lf 130307900350637)) (node (node (lf 118207768879251) (lf 12081004596) (lf 118207768879251) (lf 118207768879251)) (lf 134702591025301) (lf 122609976533143) (lf 16980549845)) (node (node (lf 6936696433977169445004) (lf 17046683712) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 103916399599773) (lf 139103322218701) (lf 1148553160883421374))) (node (node (node (lf 10000343173) (lf 3490133) (lf 10000343173) (lf 10000343173)) (lf 127005338443943) (lf 99135164195684672269221896) (lf 131407277777095)) (node (node (lf 11879587985) (lf 11543969816) (lf 11879587985) (lf 11879587985)) (lf 12819226795) (lf 8265082710607389065360) (lf 16040943791)) (node (node (lf 10330573011789929414664) (lf 100067638165556) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 105015777091751) (lf 6510288981) (lf 17114783927)) (node (node (lf 12819095703) (lf 116561655005256) (lf 12819095703) (lf 12819095703)) (lf 69823350956087) (lf 123710025162911) (lf 3416479))) (node (node (node (lf 1368199) (lf 3539303) (lf 1368199) (lf 1368199)) (lf 92919941079177) (lf 8560226109437932765320) (lf 7047028777)) (node (node (lf 46732801122323) (lf 92369446043676) (lf 46732801122323) (lf 46732801122323)) (lf 3691421747) (lf 12544200349672429731908) (lf 130857723298000)) (node (node (lf 7969822186296669536392) (lf 13087719478) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 101717107875993) (lf 123709622395033) (lf 17114816747)) (node (node (lf 123705863938193) (lf 16913129596) (lf 123705863938193) (lf 123705863938193)) (lf 4362592317) (lf 123709622460577) (lf 3227927))) (node (node (node (lf 110512261243017) (lf 3391869) (lf 110512261243017) (lf 110512261243017)) (lf 129204227498147) (lf 6241755205) (lf 15906726115)) (node (node (lf 117108525703317) (lf 11544100904) (lf 117108525703317) (lf 117108525703317)) (lf 12550824083) (lf 9003002018649834406084) (lf 2056437)) (node (node (lf 981886983952629915) (lf 123157785346106) (lf 981886983952629915) (lf 981886983952629915)) (lf 9224218816401005428890) (lf 51133398294557) (lf 1139548161054572732)) (node (node (lf 55528088969251) (lf 138553498501216) (lf 55528088969251) (lf 55528088969251)) (lf 55531042086981) (lf 15772442787) (lf 3424565)))) (node (node (node (node (lf 1204359) (lf 3342663) (lf 1204359) (lf 1204359)) (lf 125906229436549) (lf 127008023060679) (lf 9003056068993060733092)) (node (node (lf 1433735) (lf 14228185172) (lf 1433735) (lf 1433735)) (lf 8707709974640019669132) (lf 1827023) (lf 15906676909)) (node (node (lf 100615985488019) (lf 1409091) (lf 100615985488019) (lf 100615985488019)) (lf 9002857885867424759956) (lf 9076770979996205891734) (lf 16443416757)) (node (node (lf 8117414155484147122316) (lf 14228676692) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 139100905971885) (lf 121510330736797) (lf 1040481))) (node (node (node (lf 11074117765) (lf 3490135) (lf 11074117765) (lf 11074117765)) (lf 6715398561535624495238) (lf 114912455614661) (lf 9076843046387410583718)) (node (node (lf 1204243) (lf 10201071640) (lf 1204243) (lf 1204243)) (lf 16040583343) (lf 5704933395) (lf 140203773485287)) (node (node (lf 119307280507029) (lf 109963242962996) (lf 119307280507029) (lf 119307280507029)) (lf 105015642841239) (lf 6510288969) (lf 974937)) (node (node (lf 1318945) (lf 126457259802696) (lf 1318945) (lf 1318945)) (lf 105015911309471) (lf 140202699579551) (lf 3547567))) (node (node (node (lf 22541666230281) (lf 3244399) (lf 22541666230281) (lf 22541666230281)) (lf 128105521160359) (lf 12175328519692063703106) (lf 15638257865)) (node (node (lf 46730922074117) (lf 102265050841116) (lf 46730922074117) (lf 46730922074117)) (lf 3959873587) (lf 12544200349672429617172) (lf 129757943038128)) (node (node (lf 32437673631771) (lf 117659958689846) (lf 32437673631771) (lf 32437673631771)) (lf 101716906541208) (lf 1008925627771322520) (lf 16846119099)) (node (node (lf 1008894837821472912) (lf 123159530176596) (lf 1008894837821472912) (lf 1008894837821472912)) (lf 11806208975238779502624) (lf 1013431976446263456) (lf 3424537))) (node (node (node (lf 1155085) (lf 10201653272) (lf 1155085) (lf 1155085)) (lf 837765199746654370) (lf 14027432133) (lf 16040943787)) (node (node (lf 99516339626117) (lf 11274813480) (lf 99516339626117) (lf 99516339626117)) (lf 1387141674136125460) (lf 9003002017000365523092) (lf 2056439)) (node (node (lf 85837127663781805736230924) (lf 139650460008506) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 35738222026781) (lf 51132995575837) (lf 2089087)) (node (node (lf 55528894275589) (lf 139653278580836) (lf 55528894275589) (lf 55528894275589)) (lf 125907840344261) (lf 59930162520101) (lf 3359031)))) (node (node (node (node (lf 1597603) (lf 3195211) (lf 1597603) (lf 1597603)) (lf 8412526037914533249156) (lf 1646665) (lf 57731273482311)) (node (node (lf 1140957193) (lf 15033491552) (lf 1140957193) (lf 1140957193)) (lf 7449485359) (lf 14027432137) (lf 139104127590605)) (node (node (lf 7895918115861830975622) (lf 1695916) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 1499191) (lf 53332287348821) (lf 974951)) (node (node (lf 4228112407) (lf 15302418532) (lf 4228112407) (lf 4228112407)) (lf 1135011022429913260) (lf 9298167940976811344028) (lf 8389402689))) (node (node (node (lf 13221798021) (lf 3375461) (lf 13221798021) (lf 13221798021)) (lf 1384489) (lf 128107668906183) (lf 7047274597)) (node (node (lf 12013707411) (lf 10201194520) (lf 12013707411) (lf 12013707411)) (lf 11879702701) (lf 14698602707) (lf 16040960233)) (node (node (lf 88520954912905) (lf 117659824472116) (lf 88520954912905) (lf 88520954912905)) (lf 7010591510958326464662) (lf 119311441764553) (lf 8389615675)) (node (node (lf 53330676293661) (lf 14228774996) (lf 53330676293661) (lf 53330676293661)) (lf 140200551833775) (lf 1843297) (lf 3326217))) (node (node (node (lf 79791760605864921497911300) (lf 3359091) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 8560081976655523119240) (lf 1925325) (lf 15638241449)) (node (node (lf 86321931657363) (lf 13892812828) (lf 86321931657363) (lf 86321931657363)) (lf 12282405043) (lf 121510330785989) (lf 1007715)) (node (node (lf 120407194837147) (lf 138550679928886) (lf 120407194837147) (lf 120407194837147)) (lf 105016045559979) (lf 14832853147) (lf 14020088513050138345532)) (node (node (lf 12013838499) (lf 139652204838996) (lf 12013838499) (lf 12013838499)) (lf 811075) (lf 7181475939) (lf 3490077))) (node (node (node (lf 95118293082253) (lf 1409159) (lf 95118293082253) (lf 95118293082253)) (lf 97318390292645) (lf 15906480325) (lf 1941613)) (node (node (lf 6641530511650192507012) (lf 13892911144) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 103916265447603) (lf 48934106488855) (lf 2056419)) (node (node (lf 86322065875085) (lf 647232) (lf 86322065875085) (lf 86322065875085)) (lf 68723570860061) (lf 139103322218715) (lf 140204578693311)) (node (lf 99517413499043) (lf 125907571875973) (lf 13134568226422340206628) (lf 3522871)))) (node (node (node (node (lf 2483101701) (lf 3375445) (lf 2483101701) (lf 2483101701)) (lf 56628540153895) (lf 57729259986953) (lf 108203214755541699262988326)) (node (node (lf 14026940557) (lf 16912539772) (lf 14026940557) (lf 14026940557)) (lf 11879702695) (lf 15101206729) (lf 1957999)) (node (node (lf 48929945346069) (lf 15302230116) (lf 48929945346069) (lf 48929945346069)) (lf 11437512784544503578646) (lf 6510288983) (lf 7986798647)) (node (node (lf 14966595743) (lf 17046683715) (lf 14966595743) (lf 14966595743)) (lf 1564735) (lf 123710025195735) (lf 3252619))) (node (node (node (lf 319495) (lf 3539301) (lf 319495) (lf 319495)) (lf 10920940888539839889416) (lf 119310502109321) (lf 7047274537)) (node (node (lf 7748434236364146507923) (lf 125354526933016) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 11879686289) (lf 1744981) (lf 16040927409)) (node (node (lf 119309428072601) (lf 138550545711156) (lf 119309428072601) (lf 119309428072601)) (lf 9076653869361651826838) (lf 119311441666201) (lf 17114833147)) (node (node (lf 123705863954589) (lf 15034081376) (lf 123705863954589) (lf 123705863954589)) (lf 1144019321196298398) (lf 123710025179345) (lf 3244303))) (node (node (node (lf 110512261111941) (lf 3252619) (lf 110512261111941) (lf 110512261111941)) (lf 58827831894059) (lf 1925339) (lf 1925227)) (node (node (lf 117108525670547) (lf 125354795368476) (lf 117108525670547) (lf 117108525670547)) (lf 12550856883) (lf 134705007206597) (lf 811059)) (node (node (lf 102815008776339) (lf 109963645616186) (lf 102815008776339) (lf 102815008776339)) (lf 7010609527555859234970) (lf 14698569883) (lf 139104664395965)) (node (node (lf 12013887651) (lf 138552827412566) (lf 12013887651) (lf 12013887651)) (lf 1859779) (lf 15772459235) (lf 3457321))) (node (node (node (lf 112711552966797) (lf 12483354682) (lf 112711552966797) (lf 112711552966797)) (lf 130303739125925) (lf 15906480269) (lf 15906726117)) (node (node (lf 47832447000599) (lf 125355600674856) (lf 47832447000599) (lf 47832447000599)) (lf 103916265447573) (lf 122610110882003) (lf 1859763)) (node (node (lf 121508719730843) (lf 15033172032) (lf 121508719730843) (lf 121508719730843)) (lf 68723570810909) (lf 139103053766813) (lf 1148555360443678942)) (node (lf 95119098552453) (lf 8412670172896167502018) (lf 125909316706469) (lf 3375425))))) (node (node (node (node (node (lf 1204357) (lf 3342661) (lf 1204357) (lf 1204357)) (lf 99517413499013) (lf 56630687899719) (lf 9003074085041039229124)) (node (node (lf 1302673) (lf 1105999) (lf 1302673) (lf 1302673)) (lf 8707709976289488486564) (lf 909391) (lf 139104127639725)) (node (node (lf 100615985504407) (lf 12215222326) (lf 100615985504407) (lf 100615985504407)) (lf 103915996881045) (lf 9076798002144061571270) (lf 16980549813)) (node (node (lf 8117288054694580748428) (lf 13423370312) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 139100906021037) (lf 123709890863261) (lf 9408965512754617893054))) (node (node (node (lf 11074084997) (lf 3539285) (lf 11074084997) (lf 11074084997)) (lf 127005875314855) (lf 99135754527523827993837576) (lf 9076870068535266394310)) (node (node (lf 14027071633) (lf 98966247473176) (lf 14027071633) (lf 14027071633)) (lf 16040452267) (lf 1728595) (lf 17114718439)) (node (node (lf 10330573015638421454856) (lf 102266661453876) (lf 10330573015638421454856) (lf 10330573015638421454856)) (lf 105015777091735) (lf 5973385289) (lf 16577781975)) (node (node (lf 14966579351) (lf 117661166649416) (lf 14966579351) (lf 14966579351)) (lf 69823216705591) (lf 140202833862815) (lf 3449251))) (node (node (node (lf 1630343) (lf 3178861) (lf 1630343) (lf 1630343)) (lf 128104447402149) (lf 8560262138234951729288) (lf 15638257893)) (node (node (lf 29139004497941) (lf 11544002588) (lf 29139004497941) (lf 29139004497941)) (lf 3959857203) (lf 12544200349672429731860) (lf 130857723297968)) (node (node (lf 7969822190145161576584) (lf 109963377180726) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 101716973658265) (lf 1008925627905638600) (lf 17114816731)) (node (node (lf 123705863905425) (lf 17046683727) (lf 123705863905425) (lf 123705863905425)) (lf 4362592305) (lf 1013431976714764496) (lf 3277079))) (node (node (node (lf 6198790635083801870468) (lf 3416479) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 129205167038635) (lf 7315497029) (lf 16846266603)) (node (node (lf 99516071190661) (lf 98967321215016) (lf 99516071190661) (lf 99516071190661)) (lf 6863008549520194945170) (lf 8117540287063797563540) (lf 2007267)) (node (node (lf 981886983952621714) (lf 125356808634426) (lf 981886983952621714) (lf 981886983952621714)) (lf 9224227823600260169882) (lf 53332555767885) (lf 1139548160517701820)) (node (node (lf 55528894275619) (lf 139653010145376) (lf 55528894275619) (lf 55528894275619)) (lf 55531042021381) (lf 8634112179769926238370) (lf 3473717)))) (node (node (node (node (lf 1335431) (lf 3408201) (lf 1335431) (lf 1335431)) (lf 6641602578041397330052) (lf 7896134315035445444742) (lf 9003074083391570215076)) (node (node (lf 1433759) (lf 14362001415) (lf 1433759) (lf 1433759)) (lf 8707709976289488437388) (lf 1958095) (lf 16980484301)) (node (node (lf 118209782145171) (lf 1597612) (lf 118209782145171) (lf 118209782145171)) (lf 9002839869819446395028) (lf 9076798002144061472918) (lf 1135041811574325428)) (node (node (lf 8117414157133615890572) (lf 14362894422) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 139100905971869) (lf 139103053717661) (lf 1040449))) (node (node (node (lf 13221601413) (lf 3539287) (lf 13221601413) (lf 13221601413)) (lf 8486285992611741450374) (lf 119310502125765) (lf 9076870068535266164902)) (node (node (lf 1812127763) (lf 10201096216) (lf 1812127763) (lf 1812127763)) (lf 8781505959783715651750) (lf 14430150867) (lf 140203773485231)) (node (node (lf 88520954929289) (lf 12080242740) (lf 88520954929289) (lf 88520954929289)) (lf 100617327796375) (lf 6510288921) (lf 860249)) (node (node (lf 18144022470681) (lf 138551887888456) (lf 18144022470681) (lf 18144022470681)) (lf 140200551866551) (lf 8265145767599913156766) (lf 3383707))) (node (node (node (lf 40134926082057) (lf 3285391) (lf 40134926082057) (lf 40134926082057)) (lf 101716705222821) (lf 1695949) (lf 15638257833)) (node (node (lf 46732801155093) (lf 10469507100) (lf 46732801155093) (lf 46732801155093)) (lf 3691405347) (lf 121510599237843) (lf 974947)) (node (node (lf 32437539397651) (lf 123157516910646) (lf 32437539397651) (lf 32437539397651)) (lf 1531963) (lf 14967087323) (lf 2072701)) (node (node (lf 1008894837687255184) (lf 125358553464916) (lf 1008894837687255184) (lf 1008894837687255184)) (lf 565315) (lf 1013430876934635680) (lf 3490073))) (node (node (node (lf 1207006482650996740) (lf 10470088732) (lf 1207006482650996740) (lf 1207006482650996740)) (lf 1053937981860438178) (lf 14832771277) (lf 15772442795)) (node (node (lf 117108525670533) (lf 13087604776) (lf 117108525670533) (lf 117108525670533)) (lf 1387137825643986964) (lf 9003002018649834291348) (lf 2023651)) (node (node (lf 88521223397525) (lf 548928) (lf 88521223397525) (lf 88521223397525)) (lf 68723839311931) (lf 68725718556701) (lf 8523833407)) (node (node (lf 95119098552483) (lf 138553901154406) (lf 95119098552483) (lf 95119098552483)) (lf 112713432342661) (lf 59930430971973) (lf 3408183)))) (node (node (node (node (lf 873787397950718084) (lf 3244363) (lf 873787397950718084) (lf 873787397950718084)) (lf 8412526040113556504708) (lf 48933166964805) (lf 57731273252903)) (node (node (lf 3288473609) (lf 15301927012) (lf 3288473609) (lf 3288473609)) (lf 7449468967) (lf 15101206733) (lf 139104127590573)) (node (node (lf 7896026205551489900678) (lf 14228488276) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 34638307581975) (lf 48934106603593) (lf 974935)) (node (node (lf 10805829787) (lf 15436636262) (lf 10805829787) (lf 10805829787)) (lf 1135011022429913244) (lf 9298154428528259072156) (lf 794689))) (node (node (node (lf 7231862348606289805445) (lf 3391845) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 57727112241161) (lf 119311039013061) (lf 57731273498697)) (node (node (lf 14161191059) (lf 116558433779736) (lf 14161191059) (lf 14161191059)) (lf 11879702697) (lf 14430134419) (lf 16040960209)) (node (node (lf 101715631349909) (lf 123157382692916) (lf 101715631349909) (lf 101715631349909)) (lf 9076653869361651925158) (lf 119311441764505) (lf 8523833403)) (node (node (lf 35736342700049) (lf 14362001487) (lf 35736342700049) (lf 35736342700049)) (lf 140200551833759) (lf 123710025212121) (lf 3244301))) (node (node (node (lf 84122371432581) (lf 3391859) (lf 84122371432581) (lf 84122371432581)) (lf 8560118005452542083208) (lf 1794255) (lf 128108474212521)) (node (node (lf 99516071190675) (lf 116558702215196) (lf 99516071190675) (lf 99516071190675)) (lf 12550840499) (lf 121510330785941) (lf 1007699)) (node (node (lf 102814874558611) (lf 139650191573046) (lf 102814874558611) (lf 102814874558611)) (lf 105016045559963) (lf 14967070931) (lf 139105067180221)) (node (node (lf 15235063971) (lf 123159664394326) (lf 15235063971) (lf 15235063971)) (lf 1614019) (lf 6778806307) (lf 3522845))) (node (node (node (lf 112710479126669) (lf 12080701492) (lf 112710479126669) (lf 112710479126669)) (lf 103915728511147) (lf 13758931085) (lf 68726792478821)) (node (node (lf 7822230220957683957892) (lf 116559507521576) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 103915996995733) (lf 103367511432038939215151174) (lf 2056403)) (node (node (lf 103914386186389) (lf 1695808) (lf 103914386186389) (lf 103914386186389)) (lf 35738221977629) (lf 123709890977949) (lf 140204310388959)) (node (lf 125905692565667) (lf 125908377247941) (lf 13134550210374361710628) (lf 3359035)))) (node (node (node (node (lf 4630585349) (lf 3391829) (lf 4630585349) (lf 4630585349)) (lf 100616656707747) (lf 48933166948361) (lf 108203214782563847118569510)) (node (node (lf 10805715081) (lf 17046683655) (lf 10805715081) (lf 10805715081)) (lf 12819243183) (lf 123709085524113) (lf 13503584176538449985582)) (node (node (lf 48929945346057) (lf 15436447846) (lf 48929945346057) (lf 48929945346057)) (lf 11437512780695877238806) (lf 5973401673) (lf 7986667575)) (node (node (lf 10671579287) (lf 17047249022) (lf 10671579287) (lf 10671579287)) (lf 35738356244535) (lf 140202833862875) (lf 3285391))) (node (node (node (lf 581639) (lf 3359079) (lf 581639) (lf 581639)) (lf 10920940892388331929608) (lf 128107668906121) (lf 7047258185)) (node (node (lf 1220629) (lf 126454038577176) (lf 1220629) (lf 1220629)) (lf 11879653521) (lf 48933972369477) (lf 16040730801)) (node (node (lf 6789122479188201341064) (lf 139650057355316) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 9076653868811560468630) (lf 123709622493385) (lf 16980599019)) (node (node (lf 123705863954585) (lf 15301640271) (lf 123705863954585) (lf 123705863954585)) (lf 1144019321196232862) (lf 123710025179297) (lf 3260687))) (node (node (node (lf 92919001391241) (lf 3449251) (lf 92919001391241) (lf 92919001391241)) (lf 102816082665643) (lf 1053962173398220994) (lf 7449976939)) (node (node (lf 117110136283283) (lf 126454307012636) (lf 117110136283283) (lf 117110136283283)) (lf 12282388643) (lf 121510330671253) (lf 679987)) (node (node (lf 120409073868947) (lf 13893058618) (lf 120409073868947) (lf 120409073868947)) (lf 9224227824150620029098) (lf 9224371956933029675162) (lf 139104127525053)) (node (node (lf 15235113123) (lf 139652339056726) (lf 15235113123) (lf 15235113123)) (lf 1613893) (lf 15369789603) (lf 3522857))) (node (node (node (lf 918820095555379332) (lf 524295) (lf 918820095555379332) (lf 918820095555379332)) (lf 103915728511141) (lf 8707854109071898083468) (lf 16980484331)) (node (node (lf 47832447049751) (lf 126455112319016) (lf 47832447049751) (lf 47832447049751)) (lf 134702859493557) (lf 122610110881991) (lf 1728691)) (node (node (lf 103914654638229) (lf 15301640256) (lf 103914654638229) (lf 103914654638229)) (lf 103916399665325) (lf 123709890928845) (lf 1148555360443678910)) (node (lf 125905692598437) (lf 7822338331541218279556) (lf 128108474179749) (lf 3408193))))) (node (node (node (node (node (lf 1335429) (lf 3211591) (lf 1335429) (lf 1335429)) (lf 125906229502117) (lf 98530627489893313900199942) (lf 9003074085041039229092)) (node (node (lf 1433745) (lf 1695879) (lf 1433745) (lf 1433745)) (lf 8707655931444491223180) (lf 1712335) (lf 16980484325)) (node (node (lf 118208171548823) (lf 12483657786) (lf 118208171548823) (lf 118208171548823)) (lf 6936804533563976614036) (lf 8191327264458147414166) (lf 16443547861)) (node (node (lf 8117414157133615939732) (lf 1597519) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 139100906021021) (lf 139103322218653) (lf 1040509))) (node (node (node (lf 13221568645) (lf 3359063) (lf 13221568645) (lf 13221568645)) (lf 127005875298467) (lf 99135754527527676485877768) (lf 9076870068535266394278)) (node (node (lf 14027202705) (lf 100065759117336) (lf 14027202705) (lf 14027202705)) (lf 12819226791) (lf 5839167571) (lf 16040911023)) (node (node (lf 10330573015638421438472) (lf 12080119860) (lf 10330573015638421438472) (lf 10330573015638421438472)) (lf 101717107859607) (lf 48933972287513) (lf 16577781943)) (node (node (lf 14966841503) (lf 123158724870216) (lf 14966841503) (lf 14966841503)) (lf 96114251527134608856825886) (lf 140202699612375) (lf 3482023))) (node (node (node (lf 1122313) (lf 3244397) (lf 1122313) (lf 1122313)) (lf 101716705222823) (lf 8560262142083443769480) (lf 128108608659657)) (node (node (lf 46731190542357) (lf 98966515908636) (lf 46731190542357) (lf 46731190542357)) (lf 3557187619) (lf 12544182333624451366932) (lf 130857723101360)) (node (node (lf 7969822190145161560200) (lf 13893025846) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 101717040857256) (lf 977398781112287384) (lf 17114816699)) (node (node (lf 725166411895472272) (lf 17047347326) (lf 725166411895472272) (lf 725166411895472272)) (lf 4362592289) (lf 1013431976714764448) (lf 3375385))) (node (node (node (lf 7379454313395251101828) (lf 3441021) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 102816082649251) (lf 5167947789) (lf 15906726059)) (node (node (lf 117108257235077) (lf 100066832859176) (lf 117108257235077) (lf 117108257235077)) (lf 1482805) (lf 9003002018649834406036) (lf 2007251)) (node (node (lf 1286173) (lf 126456320278586) (lf 1286173) (lf 1286173)) (lf 1548349) (lf 68725987057749) (lf 9335178535360133824700)) (node (node (lf 55528894308389) (lf 126459138850916) (lf 55528894308389) (lf 55528894308389)) (lf 97926090784102505085681668) (lf 1876069) (lf 3506485)))) (node (node (node (node (lf 1335443) (lf 3457353) (lf 1335443) (lf 1335443)) (lf 8412526040113757855906) (lf 8486430125394151096454) (lf 9003074085041038983332)) (node (node (lf 927837191354318982) (lf 14362402902) (lf 927837191354318982) (lf 927837191354318982)) (lf 3288719399) (lf 1712209) (lf 16980484269)) (node (node (lf 118209782210711) (lf 13423181896) (lf 118209782210711) (lf 118209782210711)) (lf 9002857884217955877012) (lf 9076798001593970114710) (lf 2023543)) (node (node (lf 4228128799) (lf 15033172035) (lf 4228128799) (lf 4228128799)) (lf 139100905906333) (lf 139103053652125) (lf 1024097))) (node (node (node (lf 11074183301) (lf 3277149) (lf 11074183301) (lf 11074183301)) (lf 8486322024707362447494) (lf 119311039013063) (lf 9076870067985174806694)) (node (node (lf 10134659219) (lf 13087473688) (lf 10134659219) (lf 10134659219)) (lf 1450033) (lf 14698586323) (lf 140203773452463)) (node (node (lf 119307817394327) (lf 13893009460) (lf 119307817394327) (lf 119307817394327)) (lf 105015642742935) (lf 5973286937) (lf 7919698008)) (node (node (lf 35736342732825) (lf 139651399532616) (lf 35736342732825) (lf 35736342732825)) (lf 140200551866543) (lf 9371954918371161129118) (lf 3211529))) (node (node (node (lf 79790579942186610048679940) (lf 3342703) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 6789194545579406164104) (lf 1679555) (lf 128108608430249)) (node (node (lf 46732801187861) (lf 13087506460) (lf 46732801187861) (lf 46732801187861)) (lf 3691405331) (lf 119311307530437) (lf 974931)) (node (node (lf 87421711769747) (lf 125356540198966) (lf 87421711769747) (lf 87421711769747)) (lf 94905178124558541550665770) (lf 14832853203) (lf 8389615725)) (node (node (lf 11208532131) (lf 126458065109076) (lf 11208532131) (lf 11208532131)) (lf 581699) (lf 1859683) (lf 3522841))) (node (node (node (lf 86321394720901) (lf 11275395112) (lf 86321394720901) (lf 86321394720901)) (lf 1053944579064430763) (lf 15906513101) (lf 16846250155)) (node (node (lf 117110136348821) (lf 109962437656616) (lf 117110136348821) (lf 117110136348821)) (lf 11363464594523139899412) (lf 1761367) (lf 2023635)) (node (node (lf 103914654638235) (lf 1597504) (lf 103914654638235) (lf 103914654638235)) (lf 33539064504349) (lf 105181121531399715726917660) (lf 140204578824415)) (node (node (lf 99517145063587) (lf 139653412798566) (lf 99517145063587) (lf 99517145063587)) (lf 125908377215173) (lf 57731139018789) (lf 3473719)))) (node (node (node (node (lf 872488965) (lf 3260747) (lf 872488965) (lf 872488965)) (lf 8412526040113757855876) (lf 57729259987013) (lf 108203214782563847118798918)) (node (node (lf 10805715085) (lf 15436144742) (lf 10805715085) (lf 10805715085)) (lf 7449600047) (lf 123709085556881) (lf 130307497500845)) (node (node (lf 7896026205551422750854) (lf 14362706006) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 11437260579116744491030) (lf 5973401685) (lf 974903)) (node (node (lf 10805829783) (lf 16912449603) (lf 10805829783) (lf 10805829783)) (lf 1135011022429847708) (lf 9298167940976408625308) (lf 3195139))) (node (node (node (lf 73735) (lf 3457381) (lf 73735) (lf 73735)) (lf 57727649128457) (lf 114912455598217) (lf 57731273498665)) (node (node (lf 10403111059) (lf 117657945423896) (lf 10403111059) (lf 10403111059)) (lf 97318390276241) (lf 14698569875) (lf 16040960177)) (node (node (lf 119307280490633) (lf 125356405981236) (lf 119307280490633) (lf 119307280490633)) (lf 9076653869361651925142) (lf 123709622509769) (lf 8255266875)) (node (node (lf 53330676293657) (lf 14362992726) (lf 53330676293657) (lf 53330676293657)) (lf 860289795624386718) (lf 123710025212113) (lf 3326221))) (node (node (node (lf 92918464454789) (lf 3473779) (lf 92918464454789) (lf 92918464454789)) (lf 8560118009301034123400) (lf 1794243) (lf 15638012073)) (node (node (lf 117108257235091) (lf 117658213859356) (lf 117108257235091) (lf 117108257235091)) (lf 12148170915) (lf 134704738771141) (lf 1007667)) (node (node (lf 120407060603027) (lf 12482773050) (lf 120407060603027) (lf 120407060603027)) (lf 105015911211163) (lf 16846151899) (lf 139105067049149)) (node (node (lf 11476983971) (lf 125358687682646) (lf 11476983971) (lf 11476983971)) (lf 1630403) (lf 6913024035) (lf 3375401))) (node (node (node (lf 112711552868493) (lf 12214255623) (lf 112711552868493) (lf 112711552868493)) (lf 103915460059301) (lf 15906611405) (lf 68726792429645)) (node (node (lf 1237015) (lf 117659019165736) (lf 1237015) (lf 1237015)) (lf 99517816152213) (lf 103367511432038939215151126) (lf 2056371)) (node (node (lf 121506572230805) (lf 14227767360) (lf 121506572230805) (lf 121506572230805)) (lf 68723839311925) (lf 139103053766869) (lf 140204310388927)) (node (lf 125906229436579) (lf 117111747289221) (lf 13134568226422339960868) (lf 3277119)))) (node (node (node (node (lf 2483200005) (lf 3424597) (lf 2483200005) (lf 2483200005)) (lf 127004935774371) (lf 57729259970569) (lf 108203214782563297027211302)) (node (node (lf 11879456905) (lf 17046757502) (lf 11879456905) (lf 11879456905)) (lf 16040468655) (lf 14027399313) (lf 16040943847)) (node (node (lf 10330320810210796666888) (lf 16912842876) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 11437512784544503480342) (lf 5973401625) (lf 17114783975)) (node (node (lf 12819095707) (lf 13422420040) (lf 12819095707) (lf 12819095707)) (lf 35738356211759) (lf 123710025195679) (lf 3326211))) (node (node (node (lf 1122439) (lf 3408231) (lf 1122439) (lf 1122439)) (lf 10920940892388331913224) (lf 8560262142083443769540) (lf 7047258153)) (node (node (lf 46730922074131) (lf 138548666662936) (lf 46730922074131) (lf 46730922074131)) (lf 797232803100295312) (lf 51133264076869) (lf 15906513073)) (node (node (lf 7969714099905612644488) (lf 102266795671606) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 101717107974313) (lf 123709622493337) (lf 16980599003)) (node (node (lf 88521223381137) (lf 15302516836) (lf 88521223381137) (lf 88521223381137)) (lf 1144019320927797406) (lf 123709890961617) (lf 3326223))) (node (node (node (lf 110511187435657) (lf 3187075) (lf 110511187435657) (lf 110511187435657)) (lf 129204361732267) (lf 1679437) (lf 7449960547)) (node (node (lf 86321931657349) (lf 138548935098396) (lf 86321931657349) (lf 86321931657349)) (lf 12282388627) (lf 134705007206549) (lf 13651140118577370775602)) (node (node (lf 837756402579759250) (lf 116560715481146) (lf 837756402579759250) (lf 837756402579759250)) (lf 9224227824150620029082) (lf 1810525) (lf 1139548161054703836)) (node (node (lf 8338730055520019054755) (lf 125359358771296) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 55531042054213) (lf 15772475619) (lf 3375413))) (node (node (node (lf 918828891648401540) (lf 1105984) (lf 918828891648401540) (lf 918828891648401540)) (lf 130304812884133) (lf 663631) (lf 15906726061)) (node (node (lf 84023517546408279781031942) (lf 138549740404776) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 101716973625493) (lf 122609976631495) (lf 9224480056518695862450)) (node (node (lf 121508719763613) (lf 15435874368) (lf 121508719763613) (lf 121508719763613)) (lf 103916399665309) (lf 139103322218709) (lf 1148555360443547838)) (node (lf 99517145063557) (lf 8412634141899923931268) (lf 134706081079493) (lf 3440961))))))
set_option maxRecDepth 524288 in
private def p2480013 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2d7a5c0ca0d0c62177c34f86250e3e23843c388df16ff19f43614b7d8d3e177c3124b7b8b3612cc2824b798b3a1dea5bbc1c50d962dd615a808e96e719ec5b8c5db0c092dbe112862a96db039c2744b6b8d4a08943134b698de61df25b2ca2916d128365068b6495eb1cec57a4a0d941a1c5446b871311ba1c44470870f0b421a943bd873b16cd28365068b5f91c21e344664a0d8e5e144446988cf141a235c28d851d0a2e236446888d516d62d7c5b6857f16cd2db624d85c496d71b8c37a8a050afa2da61f484e296bf1cbc50688d70a36236428b88d50b3a234c4678b5f16cf237c3c888cc96bf1c0c2bf875f0cfa2d7a506ca0d16cb23645b1c79511992d8624f808e96bf1a3422e4a0d8e42168428888d3119e21b4466879111be1cec3bd877f0d521a8451085c70b8a06645064b5d81460a7c0474b5b858a0da41744b598ba217ca5abc4110c9e10325aac19f02bd2c863b287630cfa1a3459041cd88162bbc37c862a8393072404281cc8cbf197432f85f096a717d45a8ca3705d12d3e35482b50d912d360e0897a903f219c42e881e8ecb1d943718768969709740478b4182a20eac1af425d84ba2d025a4c3ef0c092d1e3948336968b102c28748139026112a5a1c37d06bd2d061d4835c8fa71ea43e94b3f875e0ec40474b3d8d0e25f259dc5a10e421dfa1d2c3a5130529f616e8a7c96731bd42844b3784c20d8a59ac39b07462cc41af4b3381c6163438184ad09cd2cc63a0874713e12cbe3c688e096230d7c1b1819916212cb6158808e96570e1c3b14b29875a0cda593c6f909cd2c9624885cc96471cf4590c73f08b92c7e24d85430b992c761b48906963708840474b1994ce131a58bc377117d2c561bb891e96270ae40fe825896230a8c0474b0f83e20952586c4ad0e42142a585c1f3061d2c2634a86068fa321943e84b078d0e181a582c2b90d1e1b2a581c1f905720962580c723076a0cda57fc47308e21d7a57ec22504a92bee382838b06112aee34782b915752be63478af78e761d7a57ac6a50ef92bce1ce83ca95e31d1c1b24aef88161c942854aed8dd60d7a575c97f15d32b8c4be4ae7843a0b7419c4ae585860bb2571c5d10c6617d2570c01515bf0f541eb844495bb0bb456dca370be92b6638b8ad785860c6256ac83710a22082569c6f106752b4614e8acf8332023a566c7a70fc91f563d587d4906b219441a4acb84b2095c0e78214959307bc1844ac78d1e1d82562c4af09cd2b0e223844508d61002560c7610ed21cf45144a9d8e0e1be42ee8a9d09d12afe28b8abd894e131a55dc49b0d952ae63908508956f1c0c39d8a1a956b037454d4ab385b203541854ab185722422557ca4502892ab638086950ec12aae2a080d702852aa62b4852309952a9e0fc891a9317262c00a4aa58936111a551c92b040226a2550c88b1366023a54fc49b0b992a7606b8014953712c405d4a9992b221ec00a4a97868a23aa54ac1a102c12a4e07486f106152a460908a8f8fd621a43e34a8d866a0ce40d18112951716042734a898b1a1d8a543c73b0ec12a162bf84e6950712b428547f38f561fca540c5d90c92189a53fc19d016e044253ec2df002929ee256850894f316343b34a778436186253ac58514e715d422e4a718a3e26923f4c7ab0fd129be256850494db1ad42e44a6b8fc229a643287c894cf291c3f34a6581ae12c42734a63838a023a530c63b1355297e42986de94bb0abc35d86b7047207843034a5b81de0c3a52cc71b0c321b6c18e47bf80e60a323d0c0810f421efa52bc1d7046129562ba85c894a71a2c103860694a30abc3654a4f8d16181a526c2bd00ba095a4d0c9a1141d292e0f382e89493285c4334a478f52208a521c2c505d52896146828903a209c2431c86510c5281e25085c89343289437087011352281c35289ab0c661c4c38189a30dce220c4d08985081e290c4d28505148b14443974a438c661c4c520c5170e5d28fe434883c947b1fec51dc8690fd528ce32982bd04b202843654a2f800a003c10847b983aa17923dac00101021e5c43087b88f3705ac0b4806d029a1ed43ccc0010f361e62512ca25140e1a944d586a10e2628cc517875e947317cc51bc7e5146b214441b4a33934226145108a29134e268c518c5230e5d28be347890e945b12cc2874a2b85860baa400c7ab100128a62bb858908b9289650386a5135618cc4d489851342281c35086870ebe28845124a27875a0e42512c9a70f2a25c2511c865103928862b9858308b9287e0428087076d2876000844b0f32216c40a4a1b8afe1d7a503ca07121d286622d8594942f1e943f14a158c020962509c4a1057a1b22503ca070d1e283e50589ac941b12840474a0b8f2225c2503c77b0dc21e0450582b305461b1c5038971134226143c88795135a269c3af84950ae61172505c77b0e3e26ac50687810e421c3c44189a11416023c0cc8a0f12e1284643287e0941f269439787910a2227e428b89ad0b8e15fc4d14a0d8c6218ec36282b911dd282e15d86c70d8a12844fc8a098c621cba503c6a10ce21bb43bd4a058e861d1422e4a03838606ec0474a018c6618fc4d5822511dd27fe326822504ad116622c801493fb086c30c86db063127ee2bd858f08b927e64fc851b0a5626924fcc9d50a3a269a4fbc51b0a5a22da4fac9c90a36272a4f9c3ef09c5) (ReplayFast.packedGroup 6 0x183407180d7170a0e423aac73b17f224f45bb8901138e1cf44ce876913a628a4591874112d6227c39f86f50dd61b8c0f38b5b0fca1e9c41b8b210f2a1d544f284950a7e2fac2e284e309ce05f40948a63037a0f741c882b30b622b8c36586c70a16188c4f74b778dc61cec39e899d138e1da44e98a2916ee1d545904b7797e61cec4e3873d133a1da44e98a291646227c39f86f50dd61b8c3ca89e5092a14fc5f585c509ce04a40de8b770b621934207850a97f31cec4e3873d133a1da44e98a2916461bd437180e909d611cc5348ac097ef03a41854bf38e761da44e9854116c906ce39d899d138e2c8c3b489d30e7a28a40d58bf311822fac4f281b30e7626744e38b230ed2274c39e8a2917e6230437a86e301c613ac2398bb515812fd6077830a97e71cec3b489d3133a271c591873d145206ac5f989e517d2291629e89af17ea14c44ee871514892fd639d876913a626744e38b230c7a2fd41fa89ea97eb1cec4ce89c716461bcc37186310c7a27ac346860497e706dc4c14bf18c862f625f4c6f50dc62fa25f7c98317db1e544f241b391c206cc4c141398dea1b8c271813909d52fae37a86e30a7e2fa62e6846b09c52f9e0d081648ed31cec3b48a2194d228825f2c7a70fb52886371873b130626744e3873d0f2a27945108b2097c718fc3974b21938e26745904be18d322e9a5efc6330e5d2f76112833497b714a43974bd98e2a1cba5ebc207061d2f5623a860c97a719143034bd18e5e1b3436785f515aa131a5e7c1f912412f36086833897971c5c4aa4815902a112a5e4c79513052f1e38b872e94d30e2c490481d94d220725e2c1090a152f0e023823e974702dc5d14bbd819e15a45de4bc18bea1b642634bbd8a422ef25dfc3df15792ef61ef84ca976f042419b4baf87ba132a5d6c527172f01340934b95871e1d92592c71313dd1ea60848343066d1da63b487a893f705940c3485380f606323f5c0cd098d1da639d899d0e7a271c4fd86e30ed11eb656d8b5a8f531cec49e874112d60b144ce89c716461bcc37188e106de033c17587e70f52208c42989ef0f5a26bc29287eb0e5e1b3c26383dd07be27ac3498b948fd71cec4ce89c716461d0437986e30c6218f432189eb12021a4c5cb860703fa0e423d6c7410e7625ac1b780cf058a2eb44ee82eb0fbe1eb43f586f5164a230429d8aef175203dc084895506360e744c14b258e821cec4b5836f019e0b145d689dd05d61f9c3d488230fc21e8c3e4864b0a52102c39d899d138e2c8c37986eb0c561894154868d09261b2c592843f088614dc02389e50362049a592c9c7113e0f742388aa913ca14dc5928b8b0b89214e39d899d138e2c8c37986e30e262eec4d78853118214a439786310c6627ac3468bb690a71cec49e8bad13ba1d044b588e106de033c16282eb177626bc3f387a9104626744e38b230e7a214c480853b00c62ebc4f28aa907ba124c32b844897771c4c2928bb98c721cba5d7c99d138e288444f8491175e06f4346865716ed214e389873b127a23843a0896b06de033c16282eb0fca1e9c41b87df0f5a214c4ce89c71646227c39e87310dc618ec39785230a4a27944d78a2109222ebc531868d16420e4415986cb0ca227ac0f385d115c612f436f4bb787d618125d6c73b133a271c39e86e3175a033c47089fb0ed32ecc3b48bb5871e24825d9c73b133a271c5d98b22975b1cec4ce89c716462eb45d9c69912412eb6371873b0e7a1d044b5899d138e2c8c5d582c517592ec632b86ca975f150c5924bad894e145c38a87310de61b8c17587df0fce1eb43d4885310461b7c3978abf0bd218c41ee860513d52eae4e3899d06ce0dbc470892113f61a643b44b658e7626744e38b230e7a1bd43718b6497531c4c38b89ef12aa04245774817843a0cd23cec44b0f3a205a5d3c07b05192e9615081d704e12e8e0ce81648f9b20c43e64ba18e021bcc2ed8a210ebd2e7e1f9860a8f4b1f8c3f287a50f4e219c41b87530da617ca5cec38504ca0a2a531c1bd14c52e6e0848339028205140118a7c9733042419c4b978d261c042ec876508e22e56322860497271764392840b0c8e18aa188c71b04360c62183c3070dd20c4201dc03900760c725c8c637043608e25c7cb210ec211c45914b5f8aee2d7a5c6c0cd05e1085e4348826841f083c00382168fef1ef442687f69717066c051808e970b08240fa801496c70fd42714b5f895e13aa5aec5d907de191c3054a0d8e0e080c1fc860a91a321b446788d3141a18c45b188d916ba234431c88dd0c7a236c2ec8b85092a2d7c352871f140a18943bd85a108192e165068b5d11a218e446e863d11b617645b188d90c62234c467886d119a1e3447086a50e3e1b0c3128689081a28145c0c5a10ef52d9e083850896bb2d9c5068b6311b22d7429b863111a6233c4368b8b170210bc5c2841097172d8c46c88d3119e28845af8a0d16c6236431888d310da1cec5c488db0c7e18cc46188dd09362d3c352871f14261df43bd81a7011d2e2639d8b838e021a1c3af4b5d941a2d8c46c863111a6233c436849b170623343c8878d11be23845c38a210b8a17342d2859d16ba117434686c2970f1a845bf4b858cfa1a7c3614b838c621b243658b8311ba18cc46d868716cd2e0e3528b5e97032d8c46c849b141a18c45c088dd0c66236c33d86c30d42)) (q (ReplayFast.packedGroup 6 0xb6c647c74904ca0d72304c6090fc225d44b78a750b0a17b4646c97512de1e1c4c18723140a322e350877c8c131f842f6897512de29d443f860919131e1c4c146098c12310a643c8a103ce22ea642c46d08ee1b1a641c68b0c1d17b62f689088f4b282436546098942318a2f6c7870fc21e942af894112e2260c38b82c30a4a320c466837b019e17b4175897d0fce1a2c41888230e5e2eec26586310c8625fc1ee860911d5320e38b897512de29d46418ab118fe23aa641c6a10cfe320650486c498ff190c3974b698d4a1b12426c5250a46269a3fbc68b03fa183a286c6ab0ef9141e28386ef0a191656392840b0a19113622684550b290e9e1d387f701011ef642687bc86c31a945b48c0c86b70d8437b835a97971c445e54c7d8a4614a445c4c7b85860c4263cc5230a2e275263bc5510aa60d7a63ac7150e2e252a639c6910d8d31366268c5c98e302a423c80730b2910061ea840092b3256453a88ca98df192c636c6a50d9131ae5ef895098d31a4423c8a2498cf059c2ca4c65819e301a631c6a10cfe1b1a2f6c37b019e17b261dc717141117b6161871705d61f8c3f3885d1062219c411872f098a132c36a85ed0ea530e638b8be296731c842d0853716721dfa5a6c63117b129ce31d872e8f4b0b9c4848941187223ac1a387a50c7e25f4345878f0f0e25ec4c1849b188d1e9648487a5017a033c06688cd115625d44b7878f0f0e25ec5a689830b0a15d42a1849b08ba051c33f86a100be1b1c1598c3a8f4b1e943f0c78f12f51e96161890912ea25bc2af87e10ce611dc345897d03ce0bb43d2837b119a19fc53947e185861c5c484887f12ea25bc3c3898309361f8436586c3055e0aec15986a10d4a25fc10d8c6312fa1f6c0f0860f08e211742ba88cd06f60bac61188ab0a86298c61d47db85da1f6c11c4c638586079c609cb910fb60bb23f0c2c30ca2192c4be897f03ce086c2e882ed0fbe1f844348865107a1f646098b91055e1b1a61cc65712820b0c38b8c3898c3040c2844c3992ea25bc2af878f0f0e25ec5588983093631742ba88cd06f6033c17587e7184620c44558823187118260fe85d90c11317e25384c496370cdc19a81051635317636486cb08ee198422e4c5b805e03d262cc54f0a9a1412592c7111649315e238846d087d31563218c538a4a1cba628c39b0621313e38b895094c32984321863911f931361ea83d7087d298653088ee98971c842d0877f0b961dec1558a6298931de435285cb12fe14445604c478c6218ec36186a512fd311628b86a512fe18ec5ec4c4387660ed4047482790fe25d44b78723028e051405e80f7021204144bc84a7098a206c434882709ee16642e584a1092a023c50283b30efd310624e85ca987f21fc4ba83430e461444292851712e225e403185a10212051428481c50dfa2b3a61ec10902892e6e1a1887f12de1c54389897912fe08945cd4c3b8b96122c2d2808f008200fc0a2478380ba02a23c0c7830dd61e0261cc87f12ea30e428885250a2e25c44bc86570b422d3c53185ca987321fc4ba872f098a18c42538b4f12f2298c29c8c389433114c50c4c398b42172a61bc6e10ef530d624684870d91183e30786e50c1130ce25384f89863088c35786268b2f194430245938b2e11442c94c2f9776269a616c6d10d9e301a615c0f70a1130a6352877a984f17646064c2590f6023a611c5290abe03343f388311046131425389790f1e25ec3678787130616843978631093630942e581ab1845309606685290abe14dc2da8979094e131441188310fce0bac52187870586255c4c189410e8e1c8c1d6877e984703343f087e710ca20c43e4882309da132c02383dd08913086335826c983f1c041018606983b07b41308282983709840ef4c19857a018412b4c17858a0dc41774b6f8dc21b945b74c158dc21b94352864b0c4d304e34d86a50c3225fa608c073037e0632607c0f709f11ec642d87b0981b1c7c352862498171c7c2f086fe98131bac370868d0ebd04ce04e802302660192603c2eb14ce1312602c96b070a2482601c7030b1a300627584e5095a15225ffc8e106ea260a5fec377130520660628be8889720642254bfb8f22260a08fc2eb14d6047a5fcc6610d912fce16a837d061d2fae40e84c497d3049c53582ea97930b141b482ea97670b0c18e4bab8b1a139a5c2c0c506de0baa5bbc33704920cf25b2c5770ab92c8e2c0853d09c92b3e19c8337054e2b3a590c63d0e5d2b363c889f095831c4c39744ed819a049a272c4e50dce13b251ec39d05960f2c51e87a6948b1b542624a4386e2290a514c2190671288636e84c48fb72b343ed481f8ea6207c26247cf83ce27aa3e5c21d15191e9e07d871d06351e8e202861a8eab21743e541b38e761e9c4f289c70e7a26743b489d314521bd437181b3148a139a0d9c73b113e1da44e980bd14422d944e3899d0dea1d543718bb315822c8c39e8a290f4e27945f4817d0f9e138c1fb80f3015e1bac39f846b0b8a066c2d8850b081e26bc49e874112d62eac16288c1036614bc17587e10f461f24093804d120224843268b0494431cec3d389e50ed229144e947cf8e7628823d5c7ab0f9d20de53581268f4f1cec5e447558e76260c39d87a70eaa27aa3d3cbf90e76271c39e899d0ed2274c5148b23113e1d0437a86f30dc61a4c1fa8ac109d6) (ReplayFast.packedGroup 6 0x147c45c4c45858626441758c3f94221fb261ac74b0ab930c6460852f135d29c66188a71116130c628e852f116d308e61188b90a5e269a611c52d0a5622c2610c5070a121c942074b658e0e176c37f4af185b60eb45784b4b85c60b8422b49f38e0e27ca163c2c705921e62589c47708e613aa576c711164a089c42a4adf82a20eac1ad4a7d85b60eb43a3835c94af015c054499d8de22bb24ccc7070c1926362a9874b131a2656170836293271ba437e84ea93230b0c18d498d8e96115c0ae82e306c518a631486ed0c5905760ae8456931726cc13082650012261e008886c930b0f54275496f85120a0c33f868b00260024109494392ea0994004897504c20994494c01110c924361c18b4a91db14ec56f48cf8e3a29f200ac893002922be44d88ec911721ac457488790f2233a432c87f10c9218643a886090db222c4c5485f911e217a42dc89710b52166436885890af225442b4855913e2152428c86f10a1212643988489063220c41848858e7e2d92244c48916251176443845c8ff322143fc43d7808a0f5a440c04314ad10462448410881b1224206440f8912103a204c4810811101e240840688130f3c2044407879e101a22ec88108b9004e009845c8013002422e40118022117200ac991002923b64cc8014915f22bc00a48cf92860052432c96f00292186494801490bf263400a485b932a005242cc8cf0029215e4c9801490ab267400a485191da0052424c90d002920c64c280148ff3261c00a445788ae00521ebc3d700290f661ec8014889f113c00a43d587aa00521edc3db002900063fc80008f6f1fe43db47b38ff21eca3e1c85b0f85202642d880890272184409479790c21e5a401c85f10911f7640187dc8f3f21943cf482b906220aa420c8511081203e428880e8dbf215c36f47bb90b21b7a3cfc8550dbd02063dd808080031e7c0004b1b86862c6a60ccc3518992d2e16d8b4a9753145c5ec4b8f87aa2e3a56fc71117512a761ed8a9c95872b7c5614a7d8a3229f2276c52909d92e861ed8ba0839b1c940e64b9d8cae30625c5c71f186125664ae895896cb12bc5b24b598d0a2e725abc63316b12c4e1eb8b5684bb0b6c12e4a018ca62c4a34ec63d14011216242869c87cf0f341f34053806e014a028c03700a1013e01b804e881300f42044407807a101a07fc03901fd294e3848a5294bf0eb452f4b5d8e0e2d72245c48b17152d7e3818b5e87fb0f541fe4067807e019a032c03f00c901a601f80688947121c25141138082044a08bc041022d04460208110822b010408a4a578542295a117c043045d08b6021822c8457010c1154231808608c24facc7913e916be24585ae89730f6425c43fb87aa0fea1ffc3d507fd1ee61ed87b88bcb0f6c2f245b1891616c22d6c48b0b5910461eb8410881b0f5c20646b1891a1ac2207c3d7081d0a961528c20826700fc0994a7f808229fa5cdc5d10c312d362d085c695a31c94205862494fb129c07d84f68f7b1ef40404a5f8e461d1c3c247978f2e0002510c057049d10961ef842490d3098c14247f590d21fd250cc33d048e0d2a502c0a315a1219e2ee81de90bb1bcc313483d821a0cda413c6db05d9208e2d0849b0a6e17123f1c86914bd1e0e15d82b3011d1826130835c8bdb1d241ae45eb98aa25c21ddc26303bd0ee61dd808d077100a601489088b27145c29488b6889b15442a6877e86772884175412d8082010c44f8723067900a63a684bb0c1211342c985ed05ce21fc3f1882300520cec3c3898315620aec15988eb0696023c09685a50dee1e045808c45021e25e219dc0290bda182441187e30e9a12ec2268593067623ac3c389830bd621fc4b782b3025a298c0478a050b4a11b43c085cb188a32522f5c2bb00510cee55880298f0e260c01488eb0bda182441187e312de1d3425d844d1432164c173812d140a0cec23684770d521b1a19dc747140a0e54634412d8efa2cec6228978805317b430488230fc621fc4b7874d097611342c985eb11560d0c0148a63038a088458d833b14fa04b40fd824e8bd717b4466837b019e208c4b7874d097611342c98529104e1e1c4ab89830e8e1dfc59d854d0b6e25e45a68c5c805317b430488230fc621fc4b7874d0976113450c82e7068617ac58d82db05ba29f41ca81fb00b2093c110832d04e204f401482828bd717b43a684bb0c12164c3f18c890f0617ac4ab48238e4632223c1c34305b621fc4b78c890e461d1c19b83350202087400a80710f0616dc3bf47e39932182446680cf06f621fc3a684bb089a164c2f6855f191a255c1628733104e22ac41e882311d60bac3c387e313062174621886709421d4c33986c7188e312241ec87f14c60ecc64448278e660b142af8529185a1e1c17589830fc6308c42e897110ce2eec397875312fe18c43398b6890471d34304887f097611342f68c97191a255c0438085077a17ae3a684bb0c12164c2f68c3f0e4601745cd83430e662334067837b0abe12844ff882718e225fc2da85430a7215444b889790ef618e425384050d36131440f881b104619cc43488310d9620f43f386530c2e305c2f5897c991b17b41d68c88984b04242834a7592ba3092304c5ed0fc225d44b78a750c12161464646098c12326615d887f12ea17b464bcc4319112e6e38787151736325629c897899270b6c1c18c8e9923))) (q (q (ReplayFast.packedGroup 6 0x1e34659c95d12d606cc352871f170e1dec361859d1965379639787910e261c544b489671bca25823ccc1e50f3137c63228dec9bdf0f7c55f4ded8bb237ae38086049bd3079c2fb4d338c8a34ca6f3c58f0d1a1d9a6f2c7250f1a1e544b581b312c6378e3528b809bc31a7c2ef8ad09bbf1a7c2ef86269bbb100c6d34dd792ba15ec6eb4ddb85722e9a6ecc701171d2d866378dd516c1375e2c78c9e984f19146134b498e0e2d226eac6a50e3e1dec0d3877c9ba31c546e84dd392c2374628e872e9b9f054c2ae4dcd8a5e1cba6e5c79112ad372616182e89b8f0ae43624dc587ba138a6e1c1e10c1513e636e84f8943b19d40f18a1c9b831c6c07d8405186536fe0778a8a999b17c466684209b7b1bbc2744dbb9446130a6c6c5991b1936e614a8484906f03140d7883705e136de15487809b6b0f7c66a4db3804600bc12a428383f601e414682830cce09c20d6c1ad085136c637c86ed178936be54889909b5b142c28281a5015e04426d5c47108012bee0fc8afa9b3336643024da981d2139a514c2c11451369e25384f49b4b12b42714da381c20c2a6d0c5df0dfd367e2bb84e69b3b0fc45b64d9b8d961b0c14f86b0999f079c6674d9980660ff2525c2c31495365e0668c4495ab17c456a84c299ab033466a4d95833616c26c9c7e30fbd2e365338b8c9b2313dc66481209b1f0b5c19f87ca971f1a1c3b08b8f0de618126c6cd4f0ef5362e0fa820908b136262ec862a9b0f1bf42734d8583662e0a583c653160d360e2a084e89b030ddc1b689249af7080430540c9854e0aa43be4021854235ea00dc0c90036049c3e48a1114460bb401087ea9aef07ac176401b803600746bb4d7f9afa22bc304c2e10c1135f6171815506bd352e3d38d4b119d35ee0eb826c96eb0af45ba4d7983f20b541be830899ab079c66a86db0db235de58c82ec99ab079c66a4d75893611226b9c21b062218746b8c8410fdd35be2718d6d89ce35ae01883fe9ad315f424a85cc9acf0b4c1a083389acb09a40ef4d6385ba0b7c1ea4d61859a0b3c3cb4d5f8a3e1cba639c2bb093231ca6aec70b01d22fca6adc70707de35443054d598e4214fc6abc5a114dd35563a483ad1aa71c8c6454d518dca1be42744d4f8d36185a6a6c5dd14a52eb606381af1759352e41587f09a93082c4244d47919203ac4434d45821a12d45774abd8a322af26a1c38901b20c3a0d6c80f1041052e0a581ad02d1350637386049a7f1c3c3888715164a2f2c44f89c7135e27742ec849b0a6e2e4c20582270c4a111c5bd843f0d3e009c1ea83eb002134f638887151a7534b6696897e9a7727944d789dd093614dc2e64d39934e102c4ea4d378c7e246a69ac9d5134e27842058c269a6717645294d3186920c1a697c0eb01b221b214ac295052608e2696c49b18dd34ae2e985f09a531a843a1877a9a4f20542ea87989a4b192c691c7270bc2089c3134bc1906a288c1f281e91781348612f86709a3f0db41b889269a3b0b2c1884d1b8952130a68cc52f134521de16c8886807700ec43b4d1789661bfa5a2c6f50dd62d1268ac7251689344e2e48d11893626b2687c5dd0c19343632883fc9a1716845038c430f01118e36a87370e72118c2254d098e1227a2683c8df0712247a682c69b0ce1340e4e180130012004445749879366261a680c73d0e7e32a24dfc687137d33fe3468ca899fb12542e44cb9847603dc5144cb78d1e32e24dfc9bf0d1a004c0048cb699ef1a3c67b4cfb8d0e24da67cc49b0b9133de343891a925324a44844cf5871e240a417c705105e1d8a679c9030d321a144974cf18e2e248a677c0d901d62a62676c38b120d33ae0f38ae48adf118c2b74ce9861e0c1c1698348905f0e2c1c688c48f3b0f641ed86fe88c7131423184c68adf1e74417856e99cf0f441e684c699cb0abc11c4ce38d2a1c043b34cdf819a2f22479c8f319bd3386102830699bf0024009801110a1337631886ca99b703dc090459787d6165a66cc3eb0c8e18124c3c009130d335e1c6876299ab17d441d88390fd2291c17686dd0fd5334e07b833c995325d46544c9d8012327201bc039006e048a163c809058e101c176861719a321043f24ccf8ba218dc2f94ccd906a2032659c68d193d24be4978cb2999702bc08941b7836e06bc46c4947928e004c0048011110d332610b87c6998f0a9c1164cc587be17d2661c71b043618dc660c5d10c3532fe0ea86fe993f002464f4cbd8d1e1d9265dc049047532e6489868d194b00246524cb78022215a65ac4ab098932ce009801100122182654c0130022002443249298ec61cfc3b286990d0a25d46548013125132864ae8ca0996303341754caf85ae07cc1844ca199523282656c2d901b20c2a655c5070a12011425984b500260f62212c641084932a63b187650e7a1cfc34c8008994f06340c480d902c9329600880131091328e37c850499431d8c3b2873d0e7e1a6464fc01300222a6264ec013002221624c3c013130d326e3f8882b09f13266462836b120d325e38f86ab0c4932564ef863f11f1323e0ce80b7022d32361c180730505263e37186f509cd1ed64c789b911221ed263cc4a10b9931c625086ca849304fc12481408f7f0e0c3df4c698d56177c3384b278dca2c9a62ec2610bda004a626c2e3191e0042624c88b0a3e217a623c0150a5a222a4fbc9f713aa) (ReplayFast.packedGroup 6 0x25ba759c1f31a4d32d634b801296971d8423b8762966f0e0c0ac874b16962cda5e0c0cd0989032e0658bc0817f02fc65a4eb18b0e1da43b14eaf87f2264a756c6c908de1b12755c40f0a1d3aa61038d269d4f09a44ca4ea58cf61a843634c6d8c8a31b2659c3df0a4a32ca751c67d0ec93a8635087809d3f01e4146487785ae21da645c74319153436306860708e234324cac7491329305e33d860694931ccc60b8a490ea53a763c789529d371d2c74cc15906bd17b633385ec9d2f1a3c4824e958cfa251a749c67d0ec1318625a8c608f8b1e446c289528f7b1ef43e280fe874727ac1d1894e9d231a2433d8d029d1f168429c85c6951f2a3c18d4e8d83e608144574c1b85c217840f68c1a9c8f139c7238e44978718dc2e881e717ca28d466785f50ce60f743658449055e2f0a744c6371d113a2e35486c49d13174438d821b19d6334430d4e878d2219fc6814e8584ca19fc34f8670986b056461a4d418df23502741c1b31d031c0c2bb875e9cff1a3c4904e5b8dca396a6c7c00d1b1d2a162568a849acb178c6b24e7d8086011431449fd8e3627f2731c71d1abd35ce38d8d729cb71be47314e238e16388a141c007050520de1ba88369b1f003c6c74d7f870635fa62ec2e118b92b3e7218ace993b192464e47cb801a1f2a6e0c5151b81376e3488dda86c31c7c1b04b85858a2e12510c2b714412a163818a849c7f1c8c71f4b818e422e025e2c72917892f4e2ec8bd2960f1c045834d6585c235926a1c2d91a8533662ec8cd88b2f1a242cb4aed95da2f2a5e6c729179937c63948e5a9bc3192c6f04d2f8d0e37c2652c0ef1a5d31a63a18c68992f177c64b4c9f922632924aec95d193d37fe3a48dfe891301142444411808a1042207c045081d39ee37586ed05460aac3384e79870606340c3807902aa215213dc9c7001209ea73bc55f175e181273ac1d704592ffe3d387bb8fe61eea56bc1c117fd0f0607281ff0619045e6e98116874f18dc2e8821b0586079c2fa8833107628ec51f87e90fba0c7456b861905d208e411d80fd052e0f041b88095074d39ce13283629ce302840324e6f87de13a2736c5710afa004a1f0c3e103d617d213dc9c70026004442a4273871e1a143b2407180e20014019802504ee09cc13d835f015211f40b881609cd708943938d88944307ec51044338a1e10cc2844b718caa2dc2734c0ed180536263248d889ccf1a043b04a8d9c862a32206c0450819399616d822107520cd2731c4e309ce00c405783da835b06b42614e618b1e1d9272fc6fd0a09330631a8cc08f97003c3e54e5d87fe13aa72dc4b5021a143a72cc38302aa062a3d1c6350ba21e8a72bc33903460cd270dc6cb1c361b2272ac747075a1df2716c4531c59394e25c86fe9ca315d42ae4e4f80de060a726c77d0ef6069c2d64e4b8962392437e830c9c9307bc0ff83d89c8f162c2bc80089c8b13a4273847107fd390e02080430671390670a8af09c7f08841d983349c7b094401282569c7719a437f47cb85ba1f2a02bc2b700ae38e60fd8258902f0b7440b4e37844a0ce270ac0b71c2938d610182589c6717a43f14e3188e61b2a717c1ef03fe2152564c2d7159138b622d85909c570a943c24e298e820b541c0835e9c4f11cc2004e2588161112711c4e709c603741ea4e21893e1b2a70fc6a90ef938761c483069c3719843584e1980c6096270bc06104b138560ce811284b7205412d8080950b14c45424e138b3a1d143bf4e118bbe1a7c3174e0f85ba089c19c4e0d80ce0512705c14100460512704c2dd07ad381e69c88b9139623e4702c9df1b6b149c3208db49c07001400782129c030dec1ba8980979b0b7c5e64c9d8bb2080c0f883d70c552d0e16a8b4291a7234c64e4b8f971e2e0c569c3670abe301a199cad3066535be25685310e0615fc6b74cd78e0a335a316c7250c9e102c3164dff8e821d2c6814dfd85460a9c0ef4bd58e8a1c8468b447b88f62f52516c45710be0f5c0208721145937ee22e801100260f641eb885f0b421c8428785050a720442172c01305c937e6008800901e50b96008800908ba0b943ce4a9f8a7a2a7a434c67f10d1349e385838914b532ce26386d90be121ee43d895698971c4c5ef45d38ba6349a55bc1011555256e08487290a6a2a0a413c4e309ce0f7405e88270be921ee4ae887b12b62adc4af8cb312ce18cc3ca89630f221e344b4896b0ed2126c6f285110a2e14a44b08c4b115132ce55b895f12b637e4474863f1bca148c4b1864b196537e64ad864f0f2a258c659c7910f1a25a424d8cb295fb0d0c57e4df78816355a6f9c34313fd374e0a3819702852ade0b382e7156e37d21f3c5f50be611941f34b6989ce138c05e83dd15b60bc255bc7910f1a37cc4b483910e0615fc0d9876292b7256c31e8de512b614944af851d12c212b429788a90a220dd431e879512c62da46e9887b156e0ba4161893f021230842d0878d12d52ade3f28a350be619cc3c8878d12d22adc4b54b6992b6241c5b48bbb12be1e544b18df38f221e344b4896b0e761a3c50dc70314350a4e149828f0c312da64b381e711d2241c3c8878d12d225ac326868f05722da26e9c6cd0ba2259c6e589691be6256c31e87950f1a06cc4b1896b0d4a1c7c5c08dd29be717444b3864b1be637d63ca896295eb1c7c57a4df3893617444b38dcb12d2)) (q (ReplayFast.packedGroup 6 0x335638889831e4a274c56687110a521c544ee8537164a102c5e5870f0ed23b6468b83dd13d618fc66a4f258e22260c566871513ba12b429b87030afe27cc4f581e70c7e2b725f7c71117dd345e6f0889f0e0234bc2ec859707e609ec6b18d169e470104022850a9e43310c3bf877d0b563c7e354808e9dd31b3c36889e913a23ba44d64e059c0a272a78ec8ff1e3a26b278ccf19135d3c764f48db513a1159e4c0856712ed3c6e0208f1a8acf03342b38c2c83631b440d84f1b80860cca78cc90113d636d44e94f1784f61a144904a8983662a2278aca671d3d3b8636786d113963b844e58e9f13bd3c4e4e5858711a93c464f2858711c13c3e4f0871b12993c3635286269e17252438d89ce9d3f149c74f4f09871e2ab240cc6d110313c1e3a18d029e0b16246544f03809a2fa2780c73b071e2a2277fc6f909a61832527c1fd0bb2293a337c66f03bd3bf62c08455895a3b8a18fc455063d0a2e22a828a85031154140496f88aa25ba723c4551c8d3ad622a8eb4877f11541df4e6d88aa39b2762c4551d8937e622a8df89bf711546fd42e588aa0b925c7c455171d2d8622a8b609bb311546ec4b7588aa2dd2685c4551a15002622a8008802311540084c4d88aa3132655c4551955004e22a8012940b11545024c4388aa310a59fc455167d2c6e22a8b1a8f0711543c14acf88aa2b3a5d0c4551741298e22a8a6296231154588490d88aa2432047c455011d280e22a8a029df712bc13d4a3994720ba2712c9ed06ee25fa02dc05b07da389260dcc1b12a53be62bd868504f53bde3a382e118153bd60c1818d0aa60592779c9530e3a276a58acb1512113bc60768eef87ee1392700ce0111be0ddc4664bfd97fa27c2776c45518ee0044004845d0f393bae22a8c91189a00243ce4ee98a4e3ba46584b6f8c9e102c5b74ee994ce3a7a75ec3871d793b9e271803109cd35ae27184e715fe35aa772c5570dfd2b7636686d109c62b742734e858bbe1d247424add817a0f7456e4ee38a6627ca408c0cd0d9e1b444084dc38aea12cc61a4811902220343f48a231b853b865338cb099731b4438782ed0fce1f943e68be51972048a76fc9a5139236d44eb4edd93ce36d44d54edb8386063240cc1af10313b66325849b087d3b5e27380311ac53b4e1f784e49d971a5448b47c38f8603fa75dc9d111be162c2bc8d029d7316342bb858911a50f9e36683e69b871fac17683dd1b853a7e1ef87ea991b0e143b347a98e520b6c3d44c1380660ffa5fac0fb1b2d2f5e20284f4847b011c11e4a5b8e122f5a3d8c70b14b504ce099844080a31ec40284bb783ee082c4e3c4b107b1270e07283068457075c11541b1836220624bac70b17e9123616983410619121e080833888ab25d422a8487091a1b0a4ddc2d306820c2a4d9c729176d25d64ba8c13138626ec31889b2936f161c1c3876493671e3422a848d138e06cc5c08a1b136e2ea44d949bb92ea1e544dd4c1d87020c2a040c0510f620202609c79112e917f627584e70bfa00cc21c83fe96a3086c18b491383f63a7a22ac91312ea115434787911d0d2cde116833c965b079c11d4adf867e0c2251ec1af147928de16780f9063926560f38ccf146e2d6a3c4c1e716a2333a18fc58f0af6004a145ce571cca023a140c383001a0984140831f05c20a2c3a3835d0762304a1adc9370c7e2392145c28b12de0e0c13082811d8a0c7c1ad89270f1224f21adc1f313290a2e1c1800d04c20a0418f828b15be304a1acc19302410a2e18f8383001a0984140835b166e28141ac81ed165a0a2c0a88eca86b300341ad838305023b1418f8359166e23ac15d8b3f1da52cde1308b3686b70c7c1c1800d04c20a041ad815118271e0c59b435984c20e0c0068c1306b23072609c31f070609841408b378d220a221acc31f070609841408359132b1a441454359801a2814157831f1d8a0e0c0038b3704c20a0475d81e103e63ae43a383590312060c2c280bd132a1e4c493897d12fe25041618c12932b25ec3c489e4863f0e0c0068007166e09841408013132a054418f878305110c7e0068007166e19fc0094317863e1b4418b496f843e0b9c7628c8d050209840068007166e0e0c4b7878302a20d6c50281890f223b5601489769da71e244804ed191ea18fc4e64ecf94d60482766c835199d3b2e23b81889d93027c0324ec5850209840068007166e0e0c764828b03e63ae43a08ec49d933ad47434ec78a22051a62ec791124d30761ad81510f05306e1bb8940850300340038b37070601ec1408c5c843f087c60d4b2d801a307415b8b2c996b1e444bf4c8d870632343048cb51d8e1d1c5fd8383191a32d43c38ec78c123b165988eb78f1a260265ac7031d6d32361708eb30502323465a83591d713b0e3c888ea991b0e0c0068007166e098414082e11d6628146464ec18a5a1cba75fc52d178d3af63a0870315110e9e38e83a69d7707d41df828a9d730b84130838306ba0d8c0cf8281001a001c59b8783191b32344b74cb584c200340038b37070606244ca858b00250efe3418cb4850309840068007166e0e0c170807b00e6004c59f85e3132a1d240cf890d077e37f415582810ce13236130800d000e2cdc1c182e103da3074646807b0026178c4ca8dfd033e023a75bc00d000e2cdc1c187410b1a1d9c75ac6990d0a004a4b7c2890d22) (q (ReplayFast.packedGroup 6 0x3d147a3c79512993d160248bef1e7e19343528e7d05ce1c3c1128d231bbe189c37985d91e823d0e3ca89e29e833c843bd82bd0b4e1b243628ead01421a3c004821504a53cfe32686a51cfa1c5463a89db044a1cec57a86291baa0ecc2068f3d96ea2d82796c7150e261c3c63a89d913b608947964f3b9c121bfa79cc5891dc53cde1d682db06793aee1128e091b113ae625d8eb91d753cb639d837506d2235c4b083ad05b63cb47974f358e861a843c24f338442023a798c1870316065c04b81ca9e5f0e1c1af4f2d9c2a0cf2795c4b50dfd382616f8e089cdb15f42988e6d001200441eb8a6e9bf337e42744f2989661572778c6cf0da23bc2793c5370b953c962bf8703095a14c456e4c298e02160c6144f1d80120044009885e9daf15fc25685310dfe3b5c6d24ef18ada0dec6034ee380220024009801499a708a46694edf8c8618fc4d44edd87f20fd4764c45d1b6b004400983d49a170044009800910b5338e383858918531a4c57b4a5f8f1e27c23e7c3f50d2e183a213c58b1de1012621388eb0f220122395c6a51701012621380490f9e1c5447b85a10e2623f43878c2911fd109e39587170e2a1c4c02487cf05ce1b44213897f12f225042d08ce312ee0334764898100523b744b8804d1b6a25f461386a5008a297c68589570356347c5f44b2985b62ca276ecce312ee3b244c080290e2a25e42d0871712821c4c4bf870f081614dc28285070dea01042e2877f093a310a764c71512f21684389897f0e1e30a639d8c2899c71c544bc85a10e2e2504389897f0e1e12b42988f230d4a2e043c087430e8a310c65484970afa1712213c791084d204624d82ec884f012467184bb0e2a1c4c3e7870f1d923b7c2d084271e3a1cec3bd86a51db9109e389871509763b7c066871115a627b44d686450bb21a94321804d17021b8c3a288111d22109a569c6cf0da21cec38086871b0a2b4c3b04edf9c0a3b7a764c7cf00921c5c3898df70b4214dc764895313da192c20585950d4a3b8c1b04ec9809214dc3e785a119c6033438986cf0da21c3c39d877b09361a942e2855f0b0e301c1ba88dc9bef1c54389870f13b631d44ec873b0c961a9424d8d2316fe1dec176859d0d1a0044004885e99c71e4438b87150e2601243e7811905ce1c3c6718df71d9227444f689db135a27a425685310d4a190c02681e7170220dc37187431d762b72764c71302320b9c387873b1d921c5476f8a1b1e031a3c48b4df78e2a1c4c3878f0113a227b44ed853d1bed3c06389870f0e763c04764c5a10ef63b24703c7031c0d3c0638a8713139231d44ec853d0afe192c57a849b0d4a2a7c1d98c6f0b8a39f42454ce399c638142d08f0113a2254c4f684ad0a62176432286a515721e0419786269e03168439d87010ef6381c764c6a5139d381e39d85a1095a14c42bf8a8515723b9c3b185c7015e05f40794e05881a309c4ec4ce39c0a14dc6718f25139d38164e4853d19c5345e3818f0099c71c1c1f7849b0ca2112421f8ce3082212b42d08efd09d22ae40118ce5815e03ca671cb5d18de009476444278d4a191461386c30806123c2134bc1844e2a32176c6a50c961b0a024c7cf00922f044bd8d171396033438b894d0e26278447c871502321b4439d8ce313be381464a8e0703ce269c17687e50d4a192c57a8be51cfa18a41d98b6104323392671c5290e2e253438989e10d9e1b443878f290e021cec1b3837506d2236448c896319c60a0416d83ad0b1e324c7764bc180921f3c3ca897711d611a4066871512f21c4c4bf852d0d9e1b34368873b1e4e25f40f3863f1b6a0bb44b887e70fca291c51a86a50c962f042f98ad10abe19cc372875e9e4f1c4c4bf852d0d9e1b4479383671e5332c43f38a470fd60f746974f278e02179c59e87609e4b27242058c269e331e4447f4e698f2a345e3c889e299ff192c606481987e21392024c049100b1edc4f1879112f51ede3ca84698f1e2602036c74700d90cb6009883083630ddc1b48c1b12d22cc4036c2db0dfd012608f80490e2601b2024c0490e061f3c08c8c23065a06c44ef897b134e079c026883711b23c0448c41b18f9e012408c8c230e2a1c0c39d870f0f2a25e44b8804d0d4a1dec2d383e715ee1d842c68367036223321f3c67d19fd0cb608c8c230e2e1c54381873b0e1e1764196897b134e25344ea804d095a1bfc16d82dd05be258c00a836907f2206473488d8865b176438b87150e061cec387879512f2250425686ff05ba0b7c43283f91a5d0126024811f91d61e5447c40498e260124036c97f00971e544f040498e2e1f3c66a8533095a104c38184bb02320b9c36686d10e1e102c5778a6f01ee169c68b8f19065a1e544ef81e715ba157c2c681b711b203141ba82ed023e1f9c3f2804b00921f4c51a83e702d617cc40284690f6e01b2196c7030e761c3c4be894103ce2b742c48ca90d56177c317832d0dfd3c66318863f129e2bd43528ee3865e18a268bc40b0a6612b438183ef1dc6191c27485890b1a325c6fc4cd58e2a32e64bc8b8f8f2a27523e7c11905ce0d2c388898312022fbc66a8c310f9e274c78c8acd019a1c4459286cf0da21da43808645171d1f3e3888bef19aa26bc0268643023230c44c18acd0e221c544ee8531095a2c945e5889f0e1e1c0c2bf8a851b4a3b9c05e81b31ac61bfc65c85d90f9d) (ReplayFast.packedGroup 6 0x3dac5e981f512413dae2ec889f0d0e34bc38081b317a600cc42a8d631e553da65e6833905ba21526c4cd891c120ce252fc71114bd3d9e1a1822506652db61fc8b6c9ecb127c6374f63820a2c027b0c0731de914363a1850c9ebf1d1c6be4f5d84e20a227adc55f1859026604c81849b8f19346e34f598e8a169c3bd40a78bb219146978ad10d861b1457f80a709453d5e0d383b69eab088c0474b098e0207f45844f538022222a7a8c141028e041c02e808e9e9b06fc0474f498d5600227a2c0090022004c42b4f3f870a1d826fdc0091bf53cb648c86851dc53be637b86f5066e1dcc2844ee98d5e1222770c1090a721684283840f0a121bd4790849b038a172a620ca6318813b5e3618e9f814e1b12215cc270d0e34bc206842b05d939b63a28edc9cb70c8c3c24b1b9c86310c58d4b0f843a2c3a71ecb651db936ce0f383df16a71b343688b529a47390c6218335066e08a4082808e998b017c6624d1980be023a662c1bf028d30b636783df0a42130a5b7c0590686089419983391c7a36cc502813c962f01647058143140a00bc12744918d9a1242569c7010afe3b5c6d2873d0e7e3b72248c6411989087e069886480b71d8c5a5876111c23be4490404b962e22aa024c04b0d9e1b4410f805b1e822c94389849113ce01244e780cd0a5232c461687e70abe291c74f88231355012602d87130e2e25440258b251e821684024870f0a6212b45378f230a12103c087865709362dd42e285711831124602d871312fe12443e2c79113d9124602d871300961c445928f4102320b9c70389cf019a14a4569405b843e012c02486cf0da21c3c02d8bcb16de1c5c63a89490a5232c43f38a470fd60f743e2894f1d3e251429b864f08162dec64b843f0922251a3e2c05b16de1c5c4a48529043e0334616855f12821c443e24c4f8e761dea5b7c05b17960b9c08c804b0e2e31d44a08e0710bb1e444a9462d8d4a217202dc21f0096012436786d10e1e08943168b6f0e2a016c68c897712f232c42d087e7189e291c4b88e9f12fa1a945404d1980920894352870f0092012c6f185a1189e2a043c88ee8951714a468c485d8c9a217202dcb6f0d4a1c3c0248b6f044a016c3728a8b00961684371877a9517012438786a5091318bc244862680b71c545b7862d043e012c024805b12f2168429884ad15721a9438a8979044a1c3c3268d2280b701243878de300b61e4402585a10a6212b455c80f70da226b42978a8b05d61f9c3e68121035606bc46f85810b8d2a2e2568531017a031454588de9a4714c42568f230c4e348c2ef8e5b1c4b15c47364de38e2a377e3c889da99471a94314485d90ba2e025b7c62d0e222b344c1462d80961c3c316873b1bc62dba627c5370c9e102c651862a96df1d3479f8048941b1aac2ef862e8c5b1c440d987110e2a27740248225043e012c36786d10e1e28344e980cd0a5232c461687e70abe291c3f58b6f07ba1d7c31689af1d3e36144f54a0d8e221c544ee889f00960124387857f0e0614c42568ed71b4a3b9c50685e107aa35146b5462d8a6e193c205862d087e2dec330849104f52dbe3808b6f13d63a7c4d7421f843e377c3898c4e9bbf1c4410f8b251e82012c387831303621c4c4bf83691c4a259a10fc21f1bbe1c5c60d4ddf8e22087c5e583670096012408c82e70e1e1cec38b8ddf12821684703837506d21dec4a488c9120a24fc35585871d6226dc3738699186a251a10fc04b00921c4408c870f0626087c5fe81b11bbe347c712c3ad1675347e1738e251a3e0ddc4ab4e259e9226026efc71512f20ddc796421f8626012c024871102321c3c3a6821f0362378c79647bf9e8a159e1ba83691195087e3a683670b66227c4c1837506d22384788892112d62cc410f890d03860adc039818902b2055442a81fb14ae2d6424b827a80971c5c38a871300962fbc02487110e1e159c4f089d5129a08943df864d0d4a18b431389a70bb23b823dfc94d12f60d9c0d8837506ee0da446c89e31232258c1d682db1afa087c1af8c91025a00540ac890d03f61efc00445678e26159c5f0c79512fd159e5f0852d0096377c3ca85669bbf2f843688ddf19621e543f38a471e9a38944b84f4d8d9e14b43f583dd1d3e34bc4be4e259c4a2fbc38a879512f2012411286a50c59389638b8f4c9bbf012c3ca897697c31c5c3898bef00921c4438783670362377c4bf89511c4a1e4c1ba836911ba24744b38ec5075a0b6c6488d7d025a0d7c42d890d02b207ec15b8be1001106c617386f30dc61bd439d874703623d426efcddf0f6d3d464c08d1f12ad3d261b489689d7725dc1bb89d09bbf1c5c7a68f4917de0eb46ef800b0006003443283691531377e0258bef1e920eb47a780cd0092089408c874d1e5a14b438882e70e1e19343528ad31bbe3aea7a7c97706d2257a7a6c79512813d2e2bd858f128d3d2657a8bee9e8b255c1b788cc9e5b1c5479689788f7f0adc34c87be9e831c4c38a89d89c7b1bec112862b1c7a3822025c04b0fc21e440254e7d8e862d9202dc225095a14cc5b78d450816193c3168f230a0a18ac64b85a70ede1bec2f0879d00b60022216c4e7085a13aa025c7170e2a1c4c5f7804905ce1c3c025897f12f225044c084ad044a1cec3818a0d0c9a1a946ef8e7d1d77348c7a04a0d8c9217645068ebb0dfd012e389804b0e2e))))) (q (q (q (ReplayFast.packedGroup 6 0x25663828c1c91db02140cc813d004a019a41cc3a91682023a1d4c72704520ea419e46d194ce0bc2357c13b037e2b3a313c37505e1124639e8da0839b00940198442823f003c5e0404b81ba03c43ce40498e1e0124389871700963d0459288bd12a2042408f89e10b4214e428380451dc106c62d081090a72142437a8507008a313c59d82ab1882310a08fc04b0e262f82025c71700921c3c0e6804b023e06c463a88a711ce21e4244c5390b421a94326872b0c5a284c3c086f5054e2d9c04741b18e1e073408f81b10912089431644898362047c0e6871500921c3c45b8343044a1a94326848914261bec58d41b1823e012c0e687150092228447b81090b4214e4368411f8e2e047c4a681b11d3909ce0aa80ba8363012c0e687170e1e047c63a88e710f21cec352864d1baa2dd47568f591d2a1b1208fc04911da012c38a870f1972042408f8343044a3d9c19c8bcd05ba06c43ca8865000619345b741b1844a073400a80031886288448c40a78e02029a038c0750319015600480131ea5012e0e68049009609cc02a853911562b4c39d872a80ab01544bd846900aa09cc0258049115614ec4b8853512ee25ec0e6870f0e761a947ac877b07ce13f4613897d03ce189c248836710721d945238f5a80ab39a402a8273009601c43ca80491172277c29a853b1396189c4d3407196da09ca02ac1cd0e2e1c44387836703620ddc4b786af1a3e2c547008c1b11360eb416d8a7d19220d7c6bf890d02a2056402a807901be0024608846d08e201c401a46af86d2073438b8795129a2fbc4b142738096073438a8713009225e445b8cd50a7e150c4e489a504e6189c70289d68c4f190c6d942738e2a0ddc1ba836904e6276a025c1cd0e2e1c5402586270d5e25e44ac8940947312542e246af8e2e012c35786271472217256bc7430e8a004a51cc1cd1bc625662d081090da32ae437a872a8d5f189c02581cd0e2e1c3c39d86d10b421dec35586af12b201040848a631d1e15cc2c1894692b3168455c8507096601145318e8f0b06002465546d18096189c4ac874d039a1c5436889c91472275c31f81e716a60f7c6fb89a4947310ac0e646d18096189c4ac81cd0e761c5436686d1143619cc56b89d70c7e079c51c4ad78c4e073439d8a1b0e2a3b2a4acc1cd0e761c5c387837506d209cc2d0877b0d561abc4ac887911923d2c53185c692b31cec59d85a106d20dd41b38109075a2ae458e89590dce3282139c7150e1e31d446b891712c2161c13983ad136e384c34c8f1c8c4f189c4bd84691726189c4be81e70c7e1c5c4a0871512f2012c0e68ad716a60f74599897707be2b744b84b338e7612b44ad870309d2039c06b83d71c12302a56bcb930c4e25f40f3863f12f61c544bc804b039a1c3c1b38ad712ee2ccc4b884911072291c616855f0eca1a947ac83e69667189c025871512f21c5c4a081cd15bb102c69e4ad786ce1cec38a89790e2e2504084870f095a1c0c5998f230a122b743df85a70b120eb416d89090c123baa313ce69190e189c5c9804b0e2e3d1c11981cd0e2a2b5c3ca8c9513be079c5a983df134e34e469ecdb119fd2b5e08481cd0e761d34388836706d234f43ca891912c60eb416d8ec5025a3d7c56b80149a7b0dd44684c879cd2189c5c9804b0e2e321c7a381cd0e7608cc366870f02121e5464a89df1396079c256895b0e062d4c2848b6907ba169c2c484e91dc6039c2ef8f3a990f189c02583750f2a272c59988d897272e4c4bd846916da33525c9ccd51cd22db60e6873b0e021a940534ad7921a037c02a81bf027d029e34380a691531c1c5b646278e2a2e3a025c1cd0e2a012417388ab116e2e4c0258ad71169012e0248715116e2e4c3668627117618fc1198c87009620ec2fa83dd092222c42058ed88097012438b88a71156073436887e905d22d6c02588a917df0eb457a4b93809223b647688aa8c4f012438b88a70e2a22dc11982e7069622ac0e6870f0bb225bc2d086a50c8a2e043138781065e3be256bce0715a71e4445f4a5f8d0626624b7c04911db1e5445c41cd8e2a1c44024870f1796230444f89dd021207344768901068608947b38bcd0672281416e885500b2093c0fd892091db1c4402488c10e2a27744c18a5f039a1c4402488c10e2a27745e58109113e1c3c5f78a6315ae08a44b789eb0c7e079c5a983dd15a6274c1ef89af11da102c37c86fd0c5e0aac19e4ad38e221c544ee8bcb02121c3c25685090b7234f4272496f8e22012446081cd17de07044708bcb113e298c114871513ba1c3c5c989af12de274c06785251de22b4c4f8496f8e221c544ee8bcb02121c3c25687070a1216e42738ee7026a25ba69ec13501ce25be388871513ba2f2c084870f12b6035c7048aed06710736388871513ba01244608bcb0e1e260c4b78901039a297e29c8bec92df042444f8343044a19345b78f68839b1c444c18acd0e22297c4f581e70c7e2fbc2d989830092230438a89dd179604243668f2513a6073429283df16a61eb45e883751bca02f44708f11124225bc73c41cd8b661c4438a89dd179626bc69e864b1a8a37840e685830ae600245764a5f8e22260c38a89dd17961c3c3228a5f13ca34fc2098acd15a7176444f8ad31a5e1c040d98f6b15fe001c1fe4d89868608945b78d8894bf1c4438a89dd17961c3c52f86870e02) (ReplayFast.packedGroup 6 0xc0dc4ef98c6e3c923d1c71d0f4537de0068df692df1c044b74aa39546298258dc3431635047e16e811e9a471c9c69141b18e4606c25fac7231df118b6390862c94931c745fa4a3d86d628f21b8c3711491365e0248d969ed30e0c7b4410b85be042a3dec7090f791fae1c787ea97af1c645eb4b4185b62d026cec5411b393b2e0308eca98831c046204eeb86823baa60ec1671839351e1c18d4687830d141e04f598e761d8a797c7411e5d3bfe3738efe949f19145274a898e062a22036c72300d9264602489909e671c047994c7d8b6631f279cc57f1e710ea616d83a89e7f1c847ac4f378e463cda594c7231651143638f850c941b1c7c5064e878d1e3a1a748c6871d213ace16b8eb2854311d479f422b854208aa43bc2d310ed2c262ec8b089f5701741274ec587023b1270ec7011c393ea6020810f011d37fe4288306992306bc063812095932f3448b46d586da299c78d88cb068a2b222b7c6d50add214e46f837f05aa0a046488f7d1bfe16144294bd385a62f4c70a8b4297331ca45cc4fa7849a1b2a61ac5751869303e3478caa977f198c2f24a29894e2efc40d8405042e303c5144f3b858632c2196c01100120cb275ac90f1d6a3cea7d2c5830d321d927d0c5871729350e2b988d29623161c595474b920a21e41c482d50502350c7d082ff0e9605642ba818703862c427d1c20517e53e86464837f120a0a046a1820505fe221c7b48e5900f6351a7bec8df01b23df274cc1551ed2061a6ffcdff1d32340a7cfc07b00e62c443a58d469ed315d42c28d479ed21d240084d439192350c6a38bf29f3b2bfc2004f9b8cae2dd470b822104a1042e085814f0175385e32b8b751c2e023a7ccc5830ebd330638086530d0e2e843024a29947e17446608a290fc53e5e3738bc49f2b07541ed4f938dca1bcc2f083c10f393e460f788ae9f1f1bb43384aa58cae2a927c6c40f184a2692564c1f915912f5e253851517ad3e2e3438ba1160d3e2605883649f0f129c28b84c497bb1c9c5ee485190a23e160fc81ef03fe2122428c8e3040a07cc4284f3182aa3cc472c80bb00f61bd425b8f689d1f0e047474f7d9efa237a7c1c953067e23fa73ac2d51ce93e0601683fc94b70e24184830b195a00bc0f988ae8f7b0df41038308807300e43de4a5394b61bec5294f7f8d161b2a7bec0eb115d38762c78e1c8adf15bc522442385a60cfc1854409884610a431c840895f70b4c19f8afa9c5f1a646544e1d8d261d9a595c74116552d6610c804704a511c65c184711a5d22b63b18b4b11592a063a0828111263b8c7b48b5900f21162456cc770b210f8e1f184ca8fd7163c34c876687a3089454042c98f5e014a061c2c901850f361e883cd13121fac4564c7d8a5a31f445a4ac981c238724e1c34515922acc71789c310a92ede1f78b5d176e13a27bdc0d501ca21527bcc1e117e53dde16c80d50619307e60f83fc9de3176c3408c1e9b3f1c0c2578d9e9c971c2c72549c7868a271c7784f5b871624126b6cd6d1b4935de1c28904963307e418340d181a20f9458c8d768187030c7ad4d7781a235da6d1c705068a368a64ec0d7193905861ae816106c53dd607188d09ee70fcc3074f719036130a7b7c38f197905860cf816099c303946704f6d820e141a7b5c67d130d33d61c68cf49ed30b8c0aa8e7300213d6e2558c069e4b086c5cd431b8de20c6a615c1e91e490c6e16086fd18560c6a6a4c1f71a913d4e102830e9cbf1bc472f427381a609ca79cc5771e711e8e10d87a29e9b033c5154f4b8e821d8a79fc02d07fd087e06f821e84e70b8c139495985aa2562139c10304e53cee3428011001220c2799c69519553c961f285f49e37247c1b6890684e712d41394f059c8a00cc2744ef585a60d0c4e38eeb1de1271e0318059007e03a4385830d03de08044e38e449de303a43858143061a0f0402081ef1c920f542744eeb81aa04040a14ee19cf225f2555caab01ce0f5a64ec0e710c92eae3818baa95fb08943938649193a2bf276cc03f02852eae0718baa9d97195c74e4ae180c60d0c32a8b0f088e11141f98ae11ac604040a280a5159d34f61628d3c9d8b0e144814e9d893e111a74ac5771e09156e2ad84b89d1f0df448f4db38f1636ca60ec36b183939e61f78651087d39d63828381061139be39481091c1f050c0a0809d159d38260f38b5a9c0f1c1c7374c2d85b630b2702c6fd1c122f126fbc1ed049e0ac415b808e9bcb0dac1b488c69bc7000c02c81b9056207ec110824e9b671e344bd4aa3954626ac31e89e6954718e43198aa29b63039418641b980b2037c6c0813d0372023a4c2c3d91309360602e81bf027935160dc8f4c9a7f3c6c7998332998f331c6b34bf78e162fda69ecd9316b534665a5867d19ab15ec7714cab8e823cfa19dca1114460cea650c2a11ce930b66168bd2990f00fc68c4c5f8d1a24ba620c6870ca2181a616c33d03ae0d7260ec7bf12493046481837511892fbe77a819f03052f4e19e835d054208b25e0c03309d52e4e06a80e510c923b6476830c96db15a40678c5e96cf2d9c4c186af8f1625ea097c12f0d5d2d9e3ca8b538f1a2792446c039007a30cc446447188e225ba266c7030aee162426684910dfe1174004801300220f6a599c3d70a1d2c763938e0e95bb2c744814a679b02347c49d496f9a5e1a1c1fe803317a5)) (q (ReplayFast.packedGroup 6 0xb4c18987150f2214641cd80f7066e3e0c397863f0c8627a42cb89aca0232f8c4f4500fa0161e4428c839b1e861dbe3a187451a061c5444d84951fe21dbc2d2872f0c623ab43618b75201b3a4447f863f13d1402e3c88d650e2a226c28c84a7073612ec80588df035e031c7a1900985a61c8c2778f1f010e1dfc3be8e130b321a946c880f7066e0cf419f9008a0171e446b28519073604647a18e598e461c5444d84ef09763c7c04281c309421df470986a10d4a340c4f6858500ea31e42a38e5914e623fa804c22d1fd707640078e529acb1e446b2870913d21b844a9839d06b20e6c7d8c7150a3235ee3be86a517be27b26b2ce690f22254c07d87150a323ec4376871f13da359446f80c719221f245118abd0e5e0f74318863b0c6623fc6bd89e89acb1e444a98fb10e3e0e744b482d506b203ec38a8519094e0e6c08c816706fe3d7c1ae88811f960f1c6b24fcb83a23e447be8fea9acb0dfc16a8e9b02ce226c18780bd1efa36446b280130b323fc27d8c791073a25a416a835901f61464277839b09761dfc2cc88cf105a1eac64888df06fe3f947a98d7e890714a4241839d07363f2c7d8893312961e3439187050ed21df43508cb9200f384c78e90018d1a160c57b4de78e0a0e346f34fb19f96120c7d8839b0f1a1da459d87b49f630e6c1ce90010f1a1da459d8fb10f2a2bd447c89e1200b1c4c5394de79bce3d643be844d0d42400e0088fae9f630b4c3c6812d0e0a1da459d8721168e3ec419f8817021e04343ce81ff0f2a3e6c61789e0a0031e343b48b3b1e8d3fbe3b08661128d3f2e3c889db111a1e443a287431a061b8c379839b1cd216843c086a513da1c4c5dd872f135a18cc2cb89e89993237c2c289e298ef182c4f4488d8f2a1e444ed839b1676278a2ebc56902d1120e1cd879109060d644ed893312c21c141c082d51eb22d2c3b08c770cfa3c72241c39b0f22120c1ac8df50f220e6c2eb87b58f2a24d22ebc7950e42278c38283810efe1df45a585a70d423b8a241c3591676276c49989610e0a0e045a587611eb219f42b98f1c86b31cec3a38968862b126415d8fca831f120c7f740378a3213bc4468cc9006d03e60c78358803722444dc87a110163cec3f387cd0fbe28fc16180cd00922fa4090831501f2187c36c85d700361ed230fc61f0c32106c2034fff819a3cec28c80fb1d9d3ff62538ffb81f636427fcc4950efa1aa43bf85a516763c7c50180751fef31e472c85469feb16943b787830d8d3fce2d087811fe21a940208b389fe312542c287810b921aa45014eab940616145034b398b421bac37a8b391d553fbe2408da713693c7e3bf877d0b4a3c7a7f6c075030939665ba8e58952b156454a4feb86920c2a038c26704d2004c501808f0b0a01c27a9c0eb1ea53fa61bc88d09faf0b541b3835f1fae13bc70a8fe8860703ac181879c9fd30b541ae89050e463cdc010877c9fcf1c24075820b061d3f963a38e9b1afa1df41ae84b9054a077437f40218cd600827ebc9211232245c3a38b3a9f3f00fc02182529f03238446c88dd0e56235a6a1c7410ec21d8c5a58b111a8539ce34387609cb301840544a1d867e3e6a2b0c7491fad0f4e2b083d30bea28742f84d998e9239ca677c2d50016036472c8f9f1d31294e78d83671a9a294c7be836d19de232a23ac4751f01364e6cc8606983f1a1c5d08cc10ca6307a521c2c51b26290a7eec73f0ae62e0a68dc3450cae3f722b0c5611a35189e06786269fc7231c2c38f6f1205350e33e8d429fc3195c3644aa588162a927efc8cb0b0e3dbc4834ea3918e161c1c389b71d363a8c62f4cbd92063b1465e4fdd80c62c0a764c2d3068226ca6adc1f90691019677384e307d23b22011c3ef088a10fc0508065004a008c6ad4fdb8dea12c46168b4102253c562538f1519bd3f660d780c51b5d3f5e33383629f871bd439e873f1f853f561c689749fa70e2c65e4a7f8a1e29fc2ae4fcf85aa3f3a754c2d31d513f460e18ace9f9f0dfc3d84fcd8d12181227cc0fb1476085c27c4fc79f8e139a7e5c6910d9513e627c87a69f933b9c7114fc789c63b9c06d83d4982f176c60b4c8d8e82323240cc0e710313f1601983d49f431a3c7d04fc39dba138a61fca4b187e31ea3ddc5d10f760c427e0c06300b239127dfc38b158d3ef638580ef0b1a0e3427386fd06153eee07880dd11153ee6072820b06193ede5dd89ac9f6b18e431989a89f2307fc7c84fb381761bbc567467780c6150c55241918cee17c2056c727044a0cf201cc191015a00e27d8c33f17b938de19f87271c6d19b633681dd0bc92d1e19f8b46951f2a3c648455b8a6e103a233c4cb08ce05aa05cc0b90ab53ebe00480130f3937fe64384409b47368c070834505b237fa7d6c7010e0a24da7c9c7bf118d2c260678375145519263248b088e971d2c4644d6b868a35aa77cc63d18a52dbe3938b6e9b131c9c6c4428b85b60a2a5b6c71b1df1144e2898b6c96371c8c58d411f8e4e047a3dec2d50f7911be236846f0ec90b1e02482c697ff1c745ff48ed834623b26b5c6ed1f2534f60248d3c90730b6c41c4bb78e0635aa36ac3790da9174e3838bb687a70f4c2e94b1780062c5a790c7231e411226390848896df000c5b74d898c923622025c70b00950a2e721828a9b5f01246d74c4580923112792c0490e5d3a661c18e988373) (ReplayFast.packedGroup 6 0x5a40b5809300710e8600d878d13ba1e444f8895507421ba43828701179624f44f58bed0f1a006c1ce896b0f2227c43b4839b078e0d9c1ba8b3506ba23844908265136e056434c827a878f0b0c066852900361e3461c83c712022fa439780470c7a18cc4d789ef0a6e2a921d0c78d003627745f6801b0f1a25541ce896b0f2227c41cd8769074224f45e5852914ae03dc39784190cfa1a34343827b13d6166c259863d0c6626bc68a89ee883332ac49043a185aa0e043b18b4b0ec215cc2f6827a854b1a846a18ee28497161c1c8424795fe1a4c6f6401b878e0f0c00d888d054a0e6c7ff87950496008602485190f1a1da4391877f15ea00842ce854d07422782010c1190f1a0b9c3b484ef019a129c02485190e461dfc2cc8d9101ee008457a84110efa1a8420c824712c627847718cdf0d1a1f7c1cf821709262f5c4d344198a32129c066804905821ba416e82df19622fa460387df0fce011c2af8217148e1d7c6d38abd0d6a1a34359841907ba0024221883088df0b043748c070abe3d62123c72305ce04b419b833d03923c7c1a58247196e31c2010c7230efa1dfc16d8f37025a11bc2ac802106bd11be594834b1e6e091c39182db03921df4350877f09320e7c27685ad1dc60684237802195e20e1401044ed98e23c7a24cc2db0d421c8c347868d0042400c3ac8a7c849722341cd894d04961b847f7901908f315cc74b8af6849722341cd8af512a20a9428c80490f1a1da43be8e1320261c045ef894e83930cdc19e824b0695006e29483c700362234152839b009232e43978af50c6227645dd8633134a275c24d8c291fba2e1c78e401b8f2a006c1e1839b0f1a22343b48b3b11261c8415280cd05ce04643bf877d15ea3c842d385ab0d422784771868d09322ddc2768121008e03dc1cf86e905b62d2c6a1875f0722072423c878301512dde02487c90676157c1d0c72f1b0a18cc4ef439f866e0cf41a5824b048e1b2a00dc39b0f1a22343b48b3b129a0f0c15283a1073e0e6c3c6888d0ed22cec44987210efe1df457a85ab0d361aa44f0808f0122006a446c2a5019a0124173879107360464294888d0dee1bac3a2874306b2340c1ce8cdf12a61f9c1e38e690f9a1254090872f01ee18c419b833d0696089412389ed0d9618cc34489e8911b1e44294889b054a033402482e707362ddc16086f11bae0b6c533888d196213bc1e38e690fce1df45f48f1f0942291c3528047157e1cbc20883dd0c62107c22189ac96ef1e44294889b054a033402482e7073604646eb87231c52237c44681af0f2a13bc25389e30efe1df47098f1f0942166435286a11b22104468180f7066e0cf41a58b770496091c18a86cb07320084344847306ba27a422189691e2a26b2714c7911bae1c8c294889b054a033402482e7073612ec08c888d094e0f1c734877f0efa384c2cc86a11b22340c07b85851ff20d2c19b4de7967639a26ebc79112a60a9452b80fb1119295e1e18529019a3cec1e38ece892f125c15b8a569ab7258c1ce894c94a7169c79448ad861e356c18544838c6218fc52989e8882f179437f42a58906105c15287b50906105c1528715115a248c39188750f1a1da428c84a707360464709877f0efa16646eb88c7035e031c6c880f71e3e1a846f3892f0dd21a3419b833d0696092c1238c709bcf1a84800892e9baf1da438a8cf50e02375c1ad872e9baf1c8c25d85870efa384c43a86a11ff224ba67accf51d61350e346858f15ed33b6391877f201e0cf2456c483082e0a941ce871d01f6249445686e10e3e24e43da88cf8f1a1da428c8b11118e031c64887c914463e1c397855f0c6633ec3af48ad8906105c152839d124a0e6c3da866b81f61e343b485190efe1664467882d0f5632444638b110dd23a8a152c2a50cd61c8c38a87050f1a1da428c84a709de0e6c25d88ad036e1dfc3be859915ea1aa467680f71b221e5406388d899db0b4c19b833d067e402a18fc77d0ec6113418f48ad87361e3439187150ed2146425384bb0efe166445683c71b22031c46848ad8e0a1c8c169839b1c261df427780f7066e0cf419f82a91fd62bd4116431f96960c7c3b0466b854a0b4c1cd878d025a1c8c3b48de6863f198480142a58f1a1da4277839b19da19ac3788f47073a0a943c68769097637d4382838111590a96382838d19ae1d8434782a50cfa375a152ccd70af61c141c687611c520d742f68151063e16b415287808cd71e343b4839b0efe1df43358f47073a37d2676cf5b0f1a1c143b4839b20360e746a185730ec60e046764d4381f60e743c68d650a32129c1cd8fef17d640544ae85991d412fae38283811a863d640638c910abe2faa80dc7051fde40642b98fd3120940668098781128e19f457b85b7202f2ea43188b869fdf160c6044f5b8f1a3594382876907361dfc3be8e130b3219ac80a8f5b1fdd405628c839d01f6233c465882d0f563242809c6a12002251a335c70505aa38a41c0835d0ab22d2c335900388ba400a556c38b15593fbe5a58feea01f0324805c22d1af7003c0ec86ff0aaa12e26b2c705071a3ac220bc4830f2224ec6b287230a321e441cd84170dc61c244f487151af5105e3c88d650e461c5428c900b0de61d143a18d03201e237c063901319221f1c3e48217144630cc55e872f0806105c4d6859713d233fc31989eca027))) (q (q (ReplayFast.packedGroup 6 0x1684627858715ee19846a18b450016000c0068a2d08b9159666f8fde87c729244ea42e58aca0f8a0a9c4f5019a1e3403f87690036234446385291a86054c2af857b137e0e1c3ae893f180e0b942538b8e85cb0124173872105ca1a84694877d0b560edc14e8c8082a70b9c3c687690036054c3ca8cb9149225320a9c72116562bdc6a1867d05ca3cfc25985a70aba1aa43bf8153076d231e173876909760464758858716222bdc5368d430cfa231c3778ca70b3a15740b78758994f251c5248f1c918f161c57b8b111a8619f446382e5037616746538e1294db1c8459d85a114da0664653cc4f05560eda49fc2c3058a24fa463c58715ee2c446a1867d05ca16744634a6d8e421684463ca6d189d13d627a88c70f6929fe25985a714fd231e27a88c700fe1e3467a4b458d521ad450185c889eb234427a807f071a1e343b48cd70af626fe3c6876916961d843ca8f2c8e3b19f44df44f98e3a13e256fc199076d1f063288b8689eb1e3403f8d6511a101fe03f879111be39a449d8b450a521c8c066804902321f0465887df0fce085c523872f07a223fc321863b0c7e2b7c4d689ed13d21d14748881087a314a4397863111360f444d6849b169e280c61489db094e2af47c383dd0abe17242cc85a509ea023c2018c7780c2110a1e8c723177618f44f689e90d4a0f423e0c2c506b225a41d68e590f82276a5a2c93b0092006c4a98d971e76292407b87df13b628ec39085a115b20864294872f0c6231dc47f8c7b0c862b7c4f68b45135931de44d862d13da2eec4d6849b18522d3c5014a438e66290a614c49b0b423c9a602c939149225425f7c5a109de1d1c6e18b3b1702030e1d880c2976b05547b48cee88331d1c16a877b0efe1aa459f8a0308312dde16a888f05023d4c42f80d91d323d7c1d78a0282a30eb419a407f82a201fa552c67b0bb61bfc33884b9001e09aa3b7c6890ca21b0a0a8c7911a0d01fe03f879111be3d0c1698313154a05444ed8529113604643b783b507660eb46218a0300ea2ddc3a28f0696ef0b4c0a889db0e2a14a43918b3595be1cba20cc4190aea281a56fc6430c7618fc4d689ed13d220443528b791d211dbe3b78e5882a339a444d87230b421f041d98c4314063aac503857502a2340a552cf8311fe32b47c88308911b0b4c4464a5790a20c22446c1f915bd204e169881280eb114403a48139c860cfc43740758b0a01d46534499892a1a447fa41518e86106203fc01b0f1a046424c84ef094e14643c8889b1382265c46f89531de603ec734879502a225a41658d4b0f4e16643f687f114461f344158c330e5e100c318836110262ffc39887370e7215bc05e807f0356280c50281250556106c68886c880ff287c318807f0df60b5c16c8c0d115e2fbc4f6802d005618cc63b407f87860c3c185834903f207fc100807f13d20634319857513da1c7c20c48138c62100c2e78613181a27b21b0c89b1fe21e041b086a10d5227b46818a031b8215d4689415189de3bcc46f889b09762cc416a8151075e2cfc50184a102e6281c1e185cb0aea340c2a384190d421dc438f88ff13da099e31d8ba882e712842ce87790e5e18c4509900d0d85054616a88df11360d7c1ae8d7d02a23f2c184830f06923df40bb816d02e6099c04784a11fed1dc632b8a128eb333e42a385c689db241446482d50e9613b224cc499069a1e4444d88df13b639a42d087c10bda1d143a187711a061d64348891e8bdb1f042d0872111361dec15586a1076e280c0cf83c30bda340a3e0c7211676384c7f98f068eb30f0c24a8a050d8d17b62598e50893312643a38dcb06b1126624c85ec8d3b11dc2e445ed9b9625a224cc499012513b61408f53195a221a24cc3af07621e44734889b11be276c5c08b3f0b4203e220cc77b0d42400c1e1c58519f903e65018a070aea3aac061c6a11bf5024e6f38dde80370f0c3c68791003627c404986e90dc21c1406189550f2a03e43c6801b0f2239fc4f843c79f422482061c01b0f1a1e444f88705127a030c07d8a5687430b1460340938f1a1e4400d89f11cfe006c3c680c3012624f40668519094e1e444f887690ebe157c60382c5083225aa07fcafb1241030e00d878d13ba1e444f8839b0742030c3748705127a03fc1b3837506d22384490896b19263a6c13d86991cc103fe00d878d0f2227c438286e90e521e5473f80f980361e3449e80cd009214a43c889f1073612ec08c89e501f21d942af8f11067606bc39787c919b603fa07cc01b0f1a24f406685290f2227c41cd84bb01f223840d783c719be30121e3c93d009204643f387cd02421cbc07b80ff878e12541cf40f98f1a1e4400d8bb513e1030e00d878d13ba0e84394879113e21da41cd8093127a030c1b383690ec62d2c3b0892112d6182434282db1dd9030e3ca801b0f1a1e444f88e7f0f1a006c4f28529012624f4066804913ba0e8439483130f2227c43b4899b138a0e6c25d81190ebe157c2c18f110ae6030c19d81af04f61cbc3e4865b01f2324407b80ff0f820f1c1608cb1180e1f9c25487d3148e119c40943c7873e0cdc19e849b06961a7460f89ea80b70d9c1b5805a81271e3400d809317d900e606387ab0072049a049c01b0f1a1e444f88769012629a43b18b4b02d315cc78b409380361e343c889f10ed229a43b04039818e06bc3d587d51922) (ReplayFast.packedGroup 6 0x4400980090dfa0cac599403996760eb41da834e802f01fc3c8852902a6031c0d7889b002e1bcc37b87450e86340c01c89db094e1c5422f89ed0d4a02fc3918c430f0216642d28d9119a6023a22fc79113b610cc4f485971f6d10ce38a83518a522f7a01cc7910e8a1d0c681889b0b4200e43528781188602fe639891e80731e443a28359113614a418989ed0e2602fc01c8e9105272f7c4f440398f2227b427789971382226401c855f06a102fe2d08c4316721e043548fa8802f1e4444d852902a61c8c00b89db0e2a096c04284a108ce02fc7b28c6d08bd02fe03f81af02a61c8c2948791002e276c38a889b04b6021423384a1094e0c4c0638167097627b420880bf12d20a4c21984791f0e2ea441286310c7618e43ea86c911fe26b40b5877900c23b2c03584a90b8202a223cc0c70a521e444ed8715010a119c219855f08f212a625089db0e2a14a425d81190ef61d642e286b3013a151c22183dd157e20943f48cdf0e5e24ec31d86331f0623fc50a89e888f31674743891e88671e444ed87150a5210ca233c89b16ea156a149c07f0f22226c12d84a1002e276c38a84a70a521c8c06381af097640243bf893b0b32337c16287df0fce2fa410b8a47008e2f5c55e872f135a0f74318844284b71c8c6218f1e817f276c44d8723023235541d682db2012384c3be877f1e3e340c35485991b2203dc79b8ced0392087418a826d073229f200bc07f0f22265c4e0889b113214a4391831302ce13bc2d08b3b17021cac7908d29076a0eb434d89ed12d2005c681825b0abe00e435984b313da168425d8bbb017e26b40a4853717aa0cac55c40bf8e261cbc5dd863b135a23fc29b80611ae900e63898529018e06bc00d8293017e1b4c01c8a4485271c4c29480c7035e006c36d86dd098a00e640d8825147e200401c83cb05260abc3188c70817f14a406381af003602fc23c83cb0ffa1f445118466802f1e444f687130a52005c23b86891046117e4f4828f964226b200bc45f0f2227b4389809109de265c4e088990a52031c0d7801b06a2157c00b80bf0da61cdc39c8a45102a206c4128809147e20043d580390796049c147861e802f1e444cb88990a52031c0d78016817f024429480c7035e006c23c80bf079511e629482af08672824638435193da208c7db434f8ae6096a168c3510a1d096e259872b0b42208c2ae840f1be2057a00bc6dd05a2131441287ab0faa049c0b580170f35052e2878433081d02fe3fd87fd0ffe1fd43e88755069e052c6488a23098a02fc25487c304b5054e0a9878d00fe31d451687690aca233c27c894b08f2254457a871f0d4a37543bd83b70b3a0a8c30a894688f31e343b485650a5229b423c894694db294c24d89450f8f18e45d444f980fe06bc63a8a2d0f1a1da42b28529018e13e457a871f0d4a375462783b70b3a0a8c53686158cfa31a227cc52900fe006c58882cb12ce258407d8c910f8e28ec27c83170c2a1cba588c78d0ed21594294807f00362a3c07d89d91776269424d8a531e3a15cc7808af694a728245c348cf8f1a01fc63a8a2d0ed2233c4a58a530ae635dc3b14a5390f215944a39019167e128480b48cf8f1a1da42b2852900fe031c0d788cf0e3e1a94627859d14a629b653684a71e39294e57a867d0ec20d4c63448cf8f1a1da42b2852914a60b0c46783810ec21d8c33e85731621233e499893901f6233a588c2c30dba3c7449780fb17d529b62cc859d1ff63c72529c78d0ed21594294807f00362a3c07d8a531e3a15cc3b18385122d294e33e8cab122d28b63c88c750a52006c4ed895301f632443e38a3b09f20c5c201872f043218c430a8ca313d9054e3c681530ed20d52463c2c3180d0d5659d85a10e42313c1558d290e5615941aa8adf076e30a40d1840f0a1e1bf4259900286ab159439085a11a522cec27783b11bf615cc259855d06aa1d8a2b2c68d1f31054e03f856510ba1c842d08d290a52006c38b8791113625a41658a8f01ee231c37a87450a1e14246818537135a103c0a98c7f11fd231e59d8b810e561aa44f68adf17761a7661489ac8acb21743a387210a5201fc38b879109ea156e59a88fe89eb1d1c59d889b167e128439589ed076212ec5ba84f505822eec4d688230a6e195c03086cb183211240a48bd489eb1c5c2d0852900362a3c07b8bbb135a208c29b8657157212cc60c43518ab614220a9c4950d4a193475687810d86281434e41498bf2389c0038bbe80ff23442b281530e4613d4024878d00fe1da429481490b1e15ec1a887951dc60a94694877d0b570ed42d643518af6163c3ca872f11263b8c79686311e420a9474f8b868293159429484f5019a01243c6807f0e9a12ec08c8b2b1bea337c16287df0fce085c52383cd0292063c3ca872f0ade27546c284a7157e38cc4ef4149823212ec2b2852909ea01fc5958df519be1f9c52383cd0fbe1fd41628af70f1a1da4066874d00361e544dc856f1a8619f41a88ee30292294a2b2c8d100fe2c440a984f50aca1f9c52380cd009216ac463456f8e6e1ce42b748c78b0e2bdc39184bb0232350c4638519157a0f744df859d189e1a9435986b5168a10442e2803f0886151a4dfc67d0e3a004c004801108ba1cbc59083d707b618cc4188cff10b5231e2c38af70cfa350c391888f1e3a401c621859d0386281a2d5c72309de)) (q (ReplayFast.packedGroup 6 0x1b8c37084bb06760e7c380835b112a279c62186a509421dec2ce871d14121b0a1cfc6e30dc2226c38689ed04b6191435284a10ef61b0c2ce8e9086770b3c0b980cd0092054c29481a3002e1b8c308841106761c0444a825b09420d6c1d6896519be1f9c5238abf0e5e2eec1ee86310c7626a4221806111f50d6e00b86e302a61c0444a825b0942021416781730f2a0b9c0d186e10dd20464709877d00421c7435081ab035e0e7c7a288db1c2a332c2c18fec8677068c30884110f220b3c2538173019a01240a983130a52005c37186e11136096c19d83ad12d2337c1d084790fbe1f9c46f8217148e0f442ad433b802e1b8c0a987911136096c250808502e60b9c25d870d059e129c06680490a52068c37086e90232384c3bf877d1d221664350839f1a0603dc70a8ccb09ee364441481ab035e0cec46f855f1fd90b3e0b980490f2a068c4ea888f02a614a400b86e304b61e444ed870113ae1cbc319863d0c7e27644d288f70d4a1dc2164c5c90b8e12742a341738f2a005c0b982cf126905ce1ad82c902a614a400b8791078605cc1f142cd99fe085c6ee41738dc61a942f3871502e621d412d82cd0e5d05ce37086e30d4a1dec3be87150e0a226c0b9825a87c727b4382893887870d6c21982c886b7005c3c881b48593068c00b87910899054e0d18c75002e054c3c8801b05920d6c524887908ce0b9c29486e30dca1cbc31886330c7a18fc1f1894511ce37545c58f3c86b7005c0d1815305921e4463a85290036252c4ed8f3b0e021f7c1e18a3b15b21cbc10c86330c7a276460a89a482a71e5400d8153059f1c1473442c98346005c3c88235836a179c2268c750a521b8c370801b046a1c1443a892305920d4449c86a5189e16646a582cb124a1cbc59f82cd8c62284c1ad42c980361dfc3358599124a0b2c6a5423598ea14a400d889b12a63ec41a889ed0d4a37543bd859902e6352c21782cb12d106d67d68d09127500de01b80fb094e14a400d84f71b22352c4168829036a0b3c16687ab0fe6288c0918317157e339c397801d0f2e107c11a82c8889b24cc38289da8787275c524894e83471e4400b86e50a52068c1e180490f2a278c38089df089a1a9439786310c7a2b444d3444d87861e540d180170f22278c38089df009214a45ef89e0885f023c59f8e1e8787068c21787b4834714a43c8842f09de005c37186e100361e3425d85b30b421cac5c0877f05a21aa40d180f70082023c22f80cd188a0f0c2f3870d08de0eb4254896719be1f9c3e68c9102423e040d5844c895301241a8446f8036033462280490a5231aa1e1c5a10dc61cac16880f70dc21dfc694852908ce0eb42378701078625946488a6b19bd11be066852913da25a466f87e70f9a04845dd81ab0d39119e4a98701129d117e294893b12721c043898bdf126d11362c38a0685a31b9c37082d0885f005c38287910e1227a43718e690a521cac62589ec87872e0435485a111b622545018f210786281c2ba8f4482a7054c4a643e3980a27620a9c3e3126905266c285910d0e2bfc2368fa70c1d049e48786991d6901fe5df86fe8073127c5d840178f1a01fc00b8e690ed214a401c87fd0ffe1e5450887551126324407b8149024e2bd46ea83b3075a258c66f893505a638dc47c8bad134e2d843c189188293005c294807f00721ffc3aa8c910f2a224c3c68e690ed205244a686a51baa1c5c07d872f13aa18c40538f3f192a2dd43628ead1e5900e603f80170a521e347348769035e059c00d84bb07960abc3ca80390e46049c57a86a50ef610bc1a78af68073006c03f81af0f2a0f2c15780170a521e347348769018e059c25d8039129a2bd438f86a50e2e1dec2cc842f15ee1a347968f3f1ffa2752093c07f1cd2031c3c681270ffa1e5451189e10e261cbc318863b0c6623e44ef8d85017e157c100833b1269049e03f8e69035e006c1e5879513c20d3c3898893055e1c8c3c6807f1cd21da40b3875f024e310c3898bbb0e5e269c3188e20824f12ec093844d13aa16445d4846d19b9052603f80171cd214a4063878d00721ff45088a230f2a3c3c4f0894d0e5e3cec318863b0c6624d447c89df040202fe6c286870c1e157c5d740398f1a01fc00b8e690ed214a406381af00360f2c15787951e1e25341a787610ebe054c2af81490976059c217894d1e1e1e343b4852900360464390877b0d5202fc01c80f703463f641db8381126902fe25d84b3017d10be3bc854d190a16421a7c68f1231054e3c6876902ce031c25d875f0abe049c0a4c9d501f63e1c40e8c90824f1c8422680bf8b2211b43d240399572143c0a5854b085e1b2a00bc78d002e1da429481530e4601fc06381670976159401c80bf15ea1a941d983ad0ef616741a7867d0bbe18543b0875f102216dc20686c70c5e09d41948feb04d502fe03f816702a6005c3c68769007215942948723018e06bc00d84bb02323d0420880bf010602142508a53069e15cc7ee859d1c261d8c57b85c5140e1dec34786b30a8e0274513844305a60f747ce8149039a1bfc50e84a5098e209440087ab0796049c397823711fa18cc47d434f8e463c7480184a705820b4c16d892f08de301c1c8855f15f102fe01c85650e46096c04481c7017e34a43ac857308b902fe2b2859d08ba19f452985b70ebd00e62b287230b422cec69480392006) (q (ReplayFast.packedGroup 6 0x3d642bd81a30ec100de00b8367023200dc37b86e30e8e1d143a18a671e361e444b48d0306d6237c04986e30dee296c3a287431a06226c3a386eb0d2203e43c183b51cd212647f840f980f62e9c51282891d1a0bfc043808d05462e9419e80b70316060c2c281ca8127005c1b588df14b60d9c08c834903f2376a01bc017006e024c07c896906d6237a07cc37906da232a049c017006e38041b3811901f224ec48f812102a6024c734415392760eb45a18119067e054c5944121806e005c70080f9123e24ec294811912a61c5c090834911fe1ef480841219cd200dc07c89530e2e237c0638529003604846488a8f0f921b7451184c50abe28b4411872b135a2eec4f64121806e03e446f80f701f6276c2d0872b05a213d207ccfe9002d024e1d686090e462cec3be86a517a501d607b80fb11ae1cac1814037802e0d9c01b8a671e36024c3c8889b1cd2096c04281c30576128403a8c631a06167452a40939cd200dc00b8a670f22254c38b81670a52024c47f84830e5d024e01b801714ce347c78d879112d2254c16587170a520d9c00d81f9079217b415c823513b603ec3d38d4b0fe216643e6882b02420494619872f017a011c201841b0c620c3c4d6836104a61bec16b8cff054e08c201bce69006e0b9c08c80f90696005c1b3809305b60eb4594835f02a7379c70a4093806e005c1bb889b019a14a400d8c1b01260f240a9816913b5024e01b8093002d03e67348017006e0ddc44d8b1506ce03e416d83ad04ba324c4868e9b1afe280c0048073092d03e600b803706ee226c06680490a52006c60d8177075e0ec459f872f079218c450981690ef203e20bbc037002e306c049c0cd0a52006c1e48169012500de01b816c822b167461a40379cd200dc3748167002e0d9c3c68177022a077412e83ad025a280c3c8885283bb005c1b38bb5050204641668d310f223a3208ac5b3002e1e3408c8115059105de00b8367023207745da8177067e2ca41d68b411bce044a181c5a105a105de0bb879111350b360b3835a83bb00dc370801706ce0464164833f16520eb45a08d7d102e044c2d081dc85930b340bb41dd8dc21ba4715835c82ef00dc3c8823502a6379a01bc03702db1e4449d4037806e39a201fc18b012e061a01bc2d5002e0d9c01f803705023d4c5da80b98f2222ba01bc2d502ce005c1b384bb02320b3405c870f0e421c8c48b8349060632b41858309017a03ac01b88490b3207441b1817702d902e600b878d023202e42d982d506ce0c2c1a4811586260eb47eb40b9802e0b3416a83670976046407580d90f3a04540ee83ad06920c240e881d501720d8a0eec35d1d3607747294115859a2cec1d68152807f0b5400b8367023200fc37787210e460e7c16485850aea0e8418781151f090e861b380eb01b205dc4248ea700250e7e0b3828103f22fcc1adc7911ef90b2600b81670e460c0c16a8367059a0b241878f8502aa35f40c58187012e2cfa164c0170e42245c166870f06ce12ec08c80bd006e16640b6c72102da0ebc59f8a03059105b6390899d02da1d62181c36709d90b3e25286fe846f07e41668e48807f0b5400b83670976046411b82cf007e151c32b835b050207e46bc8bf3176a0ae47cf830286b708dc16a83671fca0b3459f84190ef21dc2167c3670b0a15d48018d290d4216942db82cf0d8e0cee5ba82b905990b3e3318561017302e437f403f802e08dc16a816706ce12ec1678281111a07e46bc8b7717e62ed415c874b18ea02f41818037007e010c2cc82530ef61ae42e242cf86ce3f941d782cd140631e459f42cd8016000c0068848846f08cc1b385a11b861064694800b0006003422e88511bb621220d1c67d196d05a607d8dae82a72cfc1d785a11d562fba08ac1551afa02ec1d8811481a312cc2d38508802f1e3400b852901a2054c3828701127a27ac0b98169120105ce0248be282d31e3400b80d102a61c1449e879513ca1c044f581a3009214a45904153802e1e3456640d18a52005c00d878d0f2227c43b48169127a0124066879513ca03440b988e1035e054c4808921070a25ac66f82c5142e2fa43ff872f046e0f2a0a9c0170f1a05a449e80490f2a27943c889f10ed214a40a989eb1642068e4d7849b031f195c582892082a7159406684bb1f16307c0f08b8d02a505ce00b878d0f2a27943c883c713e105a63c680170f2227c43b4879513ca29a4068415397061a1c5d086511ced03462b2876102d21d8a029cd79124100863b18fa50d0a15cc13d4017859e05cc024879505ce054c29480170dc61b8437284bb0676179c386802106b627843528af50ef60eb42cc8df519be3c543ef82cd134d008619d8791059e129c0b980490f2a03340a985290346005c25d811906b600841da83b3075a0e7c04883a119be0b1478a87df0fce034410b8a47031e0f3455f872f0bd218fc2f78d3d08c615bc3d98053106d0e8600b815302e60b3c19d835b00420ed41d983ad073e0b9c25d85e70e1a012429481a30dc61b8408c887b12ce232c352858703861dec63c859d0a8e204434689be873f1b8c12d8a750016000c0068043112e3c5460a883080430d6c00b817305ce12ec19d85e70e1a0b3c3ca815315ea00840d788dd1f4224721adc17309520cee3c88795002e0cec4ef870113c50cee3c8817300920b9c0a98529002e) (ReplayFast.packedGroup 6 0x10e439182d301de1c2c0e58eb31a4e0e24102807f16460fa429e8dbf131e12c4257879d2006106c0218a0d08863124213407f85fe0d0421c872305a603bc385827909d636fc1e682a100fe062c0c68e1502ca070c06185bd0016023c6db833c84f310e439182d301de1c2c3b586f5096212bc3ce8089025a05940618186839700fc17f8341067e245c451891b11c61c5428f8be2807f00fc759817e819b2e8c0c2403f807e12b421c80ef0e1613ac16980cd0066118a066c03f095a01b421c80ef0e1613ac273853305420b4c1ff807f08a2114c589846b08c60d0419f843905a603bc3b582f90486084406181cb025a021c05180cc80db10e4077870b09d60b4c3b5837f075a1d1c7e7806d1afa04b40198f94807f0d04233843901de1c2c27584e70a920fc41f4817f087203bc38584eb05a63acc6938389007e01fc0c3818d00e609e453e846f0e8a1d0c008816488df1c8c16986ff08de055c74688650f260052237c7230b5a0594801800b0cd2310c3c24467868210e439182d301de1c2c37a84b1095e119c17c817f1d663d4c3ce80410086020c0448f37039627ea233c2d308c7349c0bf445f8e462664330877d0b561dea221c85b0c66215a21cc5810b1a2012219c791195110b656b8cbe884f3d04397442396ba07dc10583d688371c2c75983d707123d4a193c1970225030e1da83b3075a0be40ff80ef0836030c15083ff08a2114c2c5847303160594005800f140a3d7410840c387660c9c0618a031a2e05c644d879110fd030e1938eb308360c941da834101de1c8c169870b03963004061808302e212b454d83d70f3a1dcc287432788360c8c1d9834103fe03bc39182d30e160b9c108800d03aa280c6008c230af2162c56b80130dfe12b42068a0d064d106e1d9834101de000c01982051406300c0bfce691211030e01f84b103fe03bc169870b0a92030c0e5808308360f640bf80331801030e25784b10dea1c8c04483b50336030c1ec8785084e3d2220dc2d312ea1524206803f095e12c437a8723010602141ec85ad084e002420d8a0d0d56396a20dc9f705ce0c9e7a08aa30e5d030e391808d076a065c59b407f8112042c1ea403f8e160b4c3918327007e01fc0ff841b06823d044fb87b7192a1cba03fc73b0b1a01fc3b3403f85a607fc20d834101de1c8c385841f007e1524723403f8e160b4c391841f064e1ec40ff841b068203bc0b3803f0af2162c75c8ee30f2632a201fc41f09d610b401983e9007e1bcc67f403fa006030c0e58083007e055c1ea441f8e863682193c2d303fe106c1a080ef0e160e240b7817f09ce13ac2a4842d07e210e41f48423192e107c0cd81cb01060f5454d83271945107e38584eb082e107c22e83d4884703bc38584eb0682139c2a483e907e21c8c169884902160f4420b841f8e460b4c3858a9b00220c943a186ff0cd21e1220dc0ef0e160c2c186838902fe2f0410841ff81de1c8c169870b04660cfc2118e3f10260c340b7817f1a8a280c72581ff03de139c27589851536042c08681cb0a92028c04e843907d2095c197822507a2105c20ccf350021105e3a2855c87a316b42ab845b082d090e39182d3030a06345d1838905f20cdc19c8e431886073c1088241048602a21e6c4510e8a0ffc1e4c5fb0dfd0f1e169830d068215221e1c4b1095e05921d0c2010ca609621cfc1cf03a60cd21bcc6511d390d860e28b6686b7079c11f43038a3a2b0217fc4ad0a621c2c6df42e38f22247a168c2cb073a1e9a010c5310b4212b455c87211e4600846948e25046a208c2e28197081e12847aa862c859b08945ee86fb0c550b261718f8885070b7c41e425d810e0adc14142358a622d320eec65703fa0fbc64141c99422031451541839dba3f320bbc6fb0bb6400a0b4c1f104a1048640b8848822b2d6418e405b88aa1c8425684e71f8e36b477b840e804314c46ab401b8f2a016a00bc0210f1a006c00b893d0f2a24841ba88e117fa016e7d089e4806f07ac3cc40218036005c3c6802112d60db44f887690e0a016a010c01b0f1a2fb400d878d002e00dc470892106f227c41b38b310e0a0084655403785aa006c00b83670f1a04643c889f116621c1449082810fd63d4c01b8855176a3cc42bd8d4681f30cfc58c403781d6036442a401b802e006c01b8115183a3e4a066ca2500e6023a061c5a91b9d024e4838afb11d100de049801b006e005c061879512c60da449a40c39f422b72049c78d006e005c1b387051d621da43ca80f88037030c3c680370ed2006c16d801706ce0eb409681190126304412e82db075a0d7c391877f0ab2068454a808f189a02dc0e483148187005c1b380370f1a1da400d83ad05b61c8c382831e80eb230c57d88c48037024c00d81af11a1006e00d80170126045446883750f69006e01b801701260454608878d0ed214a41b3801b158e030c1ba80751191030e00b8367006e1e343b4809318222b1c7d2874d046a32f42778b3b170215cc06140759fc601d40668dae822b045401b87050f1a1da400b8367158e1e5448c4115806e1c143c68769002e0d9c3b187610ae6068a07cc70501f2335a049c78d006e1da400b8795022a024c37281210d1e3dbc2c7857b1dc609940a9c6a10ce1048634789b681271da4049411581261b9c48c89b7022a068a049c367012503e668c87608127)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x6040ba886503ea07440e98b8913020e4c3a38af106ca25041cd82c30f4e1e3c4bc897b0a62016a0ffc8ab130602f4099836703be249c0f080a911d60bc43ef8a3b019a012401780f3001e083413e827704fe07fc0d989831d06338c57b8a1b195213744bd85db1d8218c430241ff8162249c43f8981072a1e3c3a38af112f60b244a0839b167e31ec2508c6d12fd05fe079838f04f102a612180a8816b14bc59040a98266077c493802f10ca035c45580db019a012405480b5042a0e443a0817f12e214bc397863912fe2e0c26e8d2e82ff0fbc660868712f62dc43c5898319c63a0c65440b58152077c49380bd02660d9c0f082f10fca28d406b88ab016a033402481fd04fe25f4096897102fe25ec3c5852d13061cbc319897f0d4a371a0bfc57f0a7a138c1ee8aeb0c9e2aea054c1df124e04cc06d80d7115601244c083990f1e07f413e897b015225f2066c13303be249c024802f0e0e1c0c4be8981019a05fc432821501ae09f4455878f12f602a60548c8882ff090c066c70703be249c024802f019904ce0ef8927009200bc0bf870703fe033610981cf0e0e25f4475863f0e06260426f86e30e5e1e3c3c3897b13060334455813312e214744bc8d590e56103a099c4e109be136424d8823182a2a7c2088132819b14bc28f80cc83ff05fc381898119120c2c455817f0e062604383897d03be249c024878f12f62ac4054417f82fe077c0ff83711c0600bc109820f11d625f419c80c383be249c4c080c31c020a0468f40c39306077c4938049005e02f40f082f10fbe28ec51f80c301e618fc39785110f1e25ec1bf89790a3a25c415687230e3e25044bf82c31986086c279831c855b126c0e981d1039e077c493887f073e04a453181c5026a1aa41598acf055a31bc4a0839b187e25fa1cfc1d3163e35a426a842c86ff074c25687210b4210b428481291ad1030e4c180e31156012431f812d0f1e1cbc4b8897b0a3e16040614371921205fc4c1830b1156077c49381ff12fa012415c80a912f61e3c4c0833983662b1a054c02112f2147c39786331a5a02a20bfc78b12f605fc13c430b805e035c121886485ff1c7c78641ff84820bfc6ec82ff11d60c2c1cf833903be249c02480bd03c226040ff82f10fbe28fc1bf8023080627cc1b885cf0de617644bf84110c76185c3c787870d3625ec5c0898286e3157c17f81df124e00bc05e81e110fe165c5a486730d1619ec1b8820d1952255c0e8898c873f0fbc37c84af1a82165c33d8ca886ff14f43f0433987de0bfc0ef8927005e02f40f0887f01ae150454e88650b2e2d240e886730d0e19ec4c08ca9095e27cc2af898d06e2255a185c1df124e0bfc024802f12e2190c397852f0a3a14ac455897912f6376406b898110ca1e1c2ee81cf130635643908f0d081d0bfe0ef8927009218c4328864512e2103c397852f0a3a14ac455897912f635640bf898304f31e1c4c0424383da2422120c1fd121107fe0ef8927005e380458a80db03ea21920efc02f01ba072e43281f31211062e3a4816082ff15fc49441798afe138a097c59d0ae6281a096c63d0a5e3c9208bc21d1bed044e3298f7e821b1c8c3268b6a815325c420680a8819b25c4061c82312f102a631c863d12fe309c4be4099981a110a03fc64d181901c608b814280df010476c406d84463ba2034c39d1a3900fe0fb8848805703bc38582d30e4610e401f830b061a0e341c4806909d6139425684b10056073c546853f02fd00ae07782d30e1600fc034830b07120e340158b2302fd00ae07782d30e4610e401f870b06160dfc03484e509d612bc1868e43096201b4725838904220094015806f025e033409e406f896212b4391854900de0f0c0898fd1030901be0dd8b011c2a0612036c20b00e101a639182d3007e390c077870b061a10e403481f70bf63f14258806e80d303bc169870b007e0c34019830b07121c8c721843900d20fa403682111f8a38fc0ff8e4b0216139c2fe808f0a66150421d853d086a01fc112824107a202a40bc8a9b082e0cbc20c407f8672095c70a809880db0fa439182d3007e390c077870b061a003c1cf81cf085a0ed46218339095a133c662811280d303bc169870b007e0c34019830b07120e341bf87231c8610e415083ff08a211ac12181ff04220e7c1d98a0302fd00fe01f84390e76335a01fc4390e460b4c077870b007e01a42ee81f700da01bc03f86f51aa501fe38580ef05a61c8c21c806f095e1bd476e90030d122662037c4eb1cfa39b437f406d807e01a40fb85dd001a3aa403684390e460b4c38583b3076a0c8c62181df04de116c3a18b650cce12b468784cf1a5216b45018c7880d300fc75480690016000c424406988721c8c16980ef0e1601a427584e71cfa0fbc1fc83d51dba0f340ab8a9b082e04342ce83c680d30d0421c872305a603bc38586f90dea12b425884af0f3a0fe410584e500d20fe430587230a92117c21e900308f600d2034c3f9041610e407782d31fce1bd40368341067e2c8c03f806900de096a034c185006a070c034407f878605e40428069006901b6169876b06fe0eb43a38fcf1afa01b47f3812d00e307dc1ec403f86820cfc21c872305a603bc385876b007e0bfc03f837f075a1d1c7e7835d06be35f45a08e9b00da04b47ed80711c2a261441c802b1db501fe01f82ff0682) (ReplayFast.packedGroup 6 0x224c02188750e0a3d642b2838108ba057c1db859d1c261bbc2ae4043801a002c00188650f2a224c02083131712225439d876b082e21641738375008a21bc1a3863f149630e40f387e50a22020c51a886b008601bc3398a1b01e90116001800b001a21943ca889300820c4c5c4873b0e2e022c044804510921a3c3b28af714360e14372886d076e01fc59d84431482223a041c7951126022c0448083002e04b455083931105010e02082c3008a010c3c485f3112e173c38f8180882f0034001800b0a96105c2c38170882f0034001800b10ca21cc3c88f6f1135074e38f86a503a50ef63908a7e8497081c2ed8a5e83031a94317404190f2010439184f880830034001800b008200543ca886482eb1e2c0d9404182e213f41a6887901160224021804102ea1bdc39d83bd067905d6006800b000605d4436887900860104432801710d6359c006800b000605d4436887902e2133c432801710d62154041804510ea060437486e70e022c6c44a886f0c7e3c942888517178a223a0c0c875001a002c001817510da21e40b884cf10ca005c435885509fa0d340418045008615941258b1b10de060422e8a0d048604bc133888e830315cc0c08fdd0ebe1a9444a8673132a04ba125c5650aae002c37d86fd049611742b9859d0302105c3af8b550d6a07042e4424b8d4219f469486710ebe1d8412582750b6e318a2abce130efa1a8422e4175801a000c00581750a970054285c79510fd05d60b8870309fa0d340068003001615fc432878d10aa06cc1c98af70ec636142b2867d07fe11745af859d1c2612bc20b817516a9141e31d8f2489fb0224041808b14ea21e402080431e6e13e644f84cf801a002c001878d10c904be097897e892f1494792412f825e1f12233c0e71ddd092e57b824b0ec104be3c689ef123a04bc5f089e10e761a3c50d89cf092e24e4024889708ce1cbc31884f914c613f435085070d96125424d8d0b081e3f7426789e68a0f125c5f089e1112e0ae43c186bd14c216942a185ca89fb18c436286c30572126c53044f985663a2a233c49717c2278444b84670a2e298c4ec84f78d522e0224bc49712fe13dc3c68be113c215fc0978939117a01241c98d85135602d44f344f7939e22f400b897e89b30e3c26c44f58a7630f2276c52b18fd13863a386e90dc2084a26fc0591c6905a610e816889bb12b429a84e689b31c0c53c41a1875a1d1c16d8723070e3cbc3bf8e9b034204243d48c2c89ab0e047a543e38ca22d22097c2e712fe1e441f189ed17c2278409789cf0f1a1da47df891c899f18fc31e88fd0cee26aa097c97f0f2227b42bf812f13ce1e346c2412f92fe1e4426a80e9117a27b4097895112fe1c5c26744d585ce25fc09789510f220f8c4f6871709aa22f4267c0b50f1a133a26aca8513b215fc097895112fe1c5c29f8a6509ce1bf44e388fd0c7e1cbc3c6851d099f0e4c4d544c785b22ad20d0c1a10b5912a631f8ec08907126c29e8e7884b71c843be412f92fe0b9c097879107c504be4bf8483139e005c45e834109521c8c5f089e105a6225c24b873b036210442b2825b0942021c04281c5025e342c6aa867d0d4234a45c38af70ec21b1c2da838b16ea027c0a38aa50cb203947ce84408363042429c85a10a0e06c4207448392fe1f14254870b17c227842bf873b09061d8a254c97f0f1a27ba24cc4eb16260ffa24bccb513d9120e1c5891c88f70d04169800f0202331c19b447986860b7410e8fab163511be1a1810105be360458d44678a2e14943c689d9135630a44f743bf877e343a231c78d0365117e2b88df8843f190c6e641559a3e2c54140821f07060a040c6818700f20554432443d80c614d41a187290212256c5738aab028510ee259850516f6169c5b344398caa3dca216c55917cd109e426852315de278220dc049058a1cd43f14419896a040c28543e98dc22a4a1e8ce0b1c19009e72284e9000a009a1e6c00703ee34321e3c7431c761df21e1c3f107d236d21cfc0490e2a24ca1ccc6f90bc601921c9c57f0a7a06cc3818a1b0aca19f41c9839588ba004c004801107aa0f6427143938a7a06cc2bf849b14361a3c2e2859d12410dfe3818d9f09ce1bbc80143718d2e1a0c65443658efa0a8c338435f8d4a395219cc6851c5d0c2e27e840c855b1b8c37282191942341430c42438b4234a210ac6511bb1084e59f842f0efe06841af420f813e021c24f8e1a841b2b6c17741ff85ae2c2a0efc1e117e62422013c02700e1075628884e709ca12b425883f118910546391815083a71d145bc41818b3a313a0bfc723066a2e7462141539b6606ca099c7010de61bd439e8d011d2a1a4c275805b0c1903362c68b94818731a428681d101530d4c151826a80b7078401781df02660334054805b12fa083c1098e0304fa09fc0bf898311d6075413b80c303663a0c57b858902a505fe475892706ce012431f872f0a2221fc357817f0f0e26042bf8a1b0dea1cf439f8b69195217446b4849512fe298c35386c680b7077c49380a911d60334024805b030218ec321897f12e20fbc697827883031cbc3c587870a2225ec4c080e38afe3f0c5c1405b8266077c017805b01ae038c43285dd03ea07441cc81b31306179c59e8e8319c6054e0a98ca880b7260c05e813306ce077c49381e105e21f7c51d80cd005e21fc45581ff01b6)) (q (ReplayFast.packedGroup 6 0x84c3808e670561084e4e58153069e08cc64a838700920b9c3b087650dd21b842bd858f068e3b8a0dfc2130d4206fc3be8e4d0ce209cc1ab82691c9e00521a3c23312f61e344f2801711721cbc10986a10a2221346628e55068d06864e580cf11b208cc4bd878d13ca054c0d089df192a079c7048f250fca27d442684c1146a1c846f48ae30ce6110c14ac12d0f090686784891880a3272c4bd878d13ca005c45c89e302a601440f081e713be24643808f330d2a3c2457b89631c5a157c5e487df0fce28ec5238f8713aa1c8423786070c1e01fc1ee8aff09963b8c28880d102120bba028c9e3139601244bd878d13ca005c45c81530b2a1cbc4fa872100a22b945e48627129a258c46c81a106bd0146024897b0f1a27942ca872f109a145c2928511002e22444dc87df0fca28ec51f879913be014439a894d07ca17ec2f7842680a328d45f288b90092024424f805f0f3a110c2e88b5715c630ac33983dd0882100c30b869b052a19743638485055e212c028835a8f3b2f0c2f784468f3301244bd878d13ca1c842ca872f109a145c2928511002e22e4380846f0d0e34d43c286a10f322534084873501a2127c02f8ee315fe11223ccc2c318f6086c1e287da8f0b1df43bd86c51dae069c36b829d0db60eda2cac2330c763254053c12d014e10aa1f2c7e5146a2f943ef8a3b15c60f94040446f80161944617442785861c84426851100920e6c18c8991043203dc21385950df21de420842b18e02387466a876284bb11bc1a1878505ba005412e8913056206e43c9c105011d1e161a1846f1c7e2c6c3c280851ec10bbe4a68d5b18f50a461b782ee832703a426e408184360b0c024831d18f6064c5c88b2d052202540404161801e0984140816089c3133c19e400380061382109c00304250f0e00183c28f0b000c6a2417f800605fa3c1c0031f8910be001842e8ee7000c7d7477180063f1a3b3c00314391d660018e168eab000c7e4475380063e6a34bc0030d2d174e00185d28e97000c725474980062b8239cc00313091cde0018f508e6b000c790448980061222312c0030c49012e001804a8e57000c71147278006358a392c0031b151c7e001879c82bb000c0ae43d580060f521edc00307b5115e001845687b3000c1ec46eb8006308236ec00314091b6e0018c428daf000c59f46d380061e0a245c00309151ac60018a628d5f000c54e408f8006023a22cc51d1771113e299850485eb1cec024871710c21c14079c003110e21dc391879c81731e44457878d01330bd400b886d0e06046442a80b9069a03cc04c40b981721e5400a42f58006005c4368703130a03ce0018459002e21b43ca8f388173000c445801710da16cc227845708b2257405c80f30e161e444578f3909a902e6445801710da000c22c844f08ae257475e80b88133000c54c873b07b2113c22b84590132219400b886d1c46261428880bd194a21640d786af1f5e0bd43b146af8e461c84443885f02f30b4407d8a908133000c4308049023205e41ed845907ae219400b886d0f1a1e5439788551e7218c45c480988d57195c24f8c768303142c267822503011a9e0248bb882f3000c44583d507b214442948c4710da1c0c0bc4611948a1d4a0e9c6d70dba207a097c1d3025d068630881a0836318440d8447b8c2211ea336c6110cd9083e308820e86bf0d7c097406d80da04ba156c6110559108e211812e821b043409740c3818604ba20fc41f025d0bfe17f812e829718440a542cd859a04ba123c247025d1a966f9812e8d3f2df409740ad815a04ba34ec611177d1a5e6b5812e8d0738dc097467b9cd604ba324c649025d174e2e9812e8cef18447c6447188e204ba266c4cd025d19ae57e812e8ccf25bc09743a9875204ba331cb1d025d1246248812e823f047c09746599a4604ba327c6111e81029e053812e8c9b1844785464b9b8e04ba323ca4f025d19163088b248c5f3d9c097450d8a1a04ba176c2ed025d18b6408812e8c572834097442b885604ba244c489025d18a65b7812e8c4b362409746238c2232822cac595025d1886742812e8c3f384409746159a6604ba305c6111b3518266f6812e8bfb378409745fb95ea04ba2f9cdd5025d17be69c812e8bdb336409745e99a4a04ba2f2cc69025d17863088a608bbf31bc09745d9981604ba2d5cc0d025d16a65ae812e845308a40974223844604ba113c227025d102e205812e8b331a9c097458b8d5604ba2b7c69f025d15862f0812e844b0894097455b8c4604ba2abc71f025d152e392812e8a17193409744fd8c9e04ba27cc6110cb1133e393812e88bb191c09744438c9604ba20bc611110108be308822e845b184411642318c2208c2208c62f025d103e314812e830318ac09741718c4a04ba096c6a5025d03d6310812e811718443dc40898c221792041c5df025d01fe2ec812e808b184420840438c221ac2020c611081d00364ff812e80171914097400382e221fc02080450e7a0034001800b0f1a2154021867d10ea1c143af4041808a1cf4001800b001a105c42c80410626022c044855f0a16224c2bf886d10ca1e3442a86a10cfa2e044478517094e01bc43a87051f7e1d841c083b704d63e3c3be406f85860dd46324045801a000c00580450a9615cc2c1845c808b13e439d841700820c4c0458089001a000c00588650f2a) (ReplayFast.packedGroup 6 0x7160e28014837706ec00a41bd837a00522cdc59b002915d62ba80148ae715cc00a45718ae200522d1c5c1002916862de80148a6314c400a45398a72005229bc5370029150e2a180148b3f16ec00a459d8b7e00522cac5c3002912862508014893b127400a449b893600522c8c5b90029161e2db80148b0b168c00a45838b4a00522c0c59f002915fe2ce80148afb168400a4495892a00522b2c57d002914fe2c280148a7b160c00a44f78b0200520e0c1c10029070e0e1801489b3161c00a44898b6a0052241c53f002911ee2bf8014887b14f400a412f88de00543c689c50c5a04bc33e868d043d103e2b78b7e84871a045a442238e021a4c2f6421f8026004400487f883631bd439e873f00c9029e0248bda8043029c00a821f11e2104c071850b090e27140968a1312e6008420685ab081e1bcc11185f3011d00862448021036222ca053c78b138a16cc07182430c7a26f4053878f1381090e2958f24843f0124321872f0092087c459841301c61444295851d0a4a00544d889b5095a121c4e285a1048604243754243936a12b42a585a10dd6041c09782431bf6389451c4393949633445b642358c3a35c418e41b1802e26c2071c04901c626f431989730f221e543c6872f138200544e281b3046a10f44d88703072615944cf8d6f036110f600b8517116626d427b86b0846b271411a899f072630a44d88517136908d65dd8459136226d42bf8234836311644da40e3836223c423d843d11660124241899f177611644d889b50e0e14fc01089c50f0e038c4e044838ca6150c031849b088e011424184c1938a121e3c689728907126c5a786b1185110f621e847b802a11be3ca8972887b012422f899f0232194c173846f0e0e10f41f784830a7a15f46d2804488df26c400b897288bf14bc5dc443d8e0e0fbc241853d16e6011425684551dfa117a0d8c1b112e50d5632883ed169106c631d87910f2a1e344e08015138a1cec3808687143626c400b8ba9116626d40d8835488732a2447041338e7e1cf476e8132884f1e2c4c1442389260bb220fc51d178d0fb61f785410d5d0f963708dbc87a31c2c0788fa2802b00544bd409b813602841438ba504a50e360808b2886df195c70c435f974a0a1a1adc2df090d0d5e3a682e2869f0b4c19f830c868f19545cf4015802a1d34734432b85b60542190c5dd07b50bbe03f86fe85d704141e842c9884603742e9412b8256359a158c38d151100564bd8015126a278c48c838b0e0a1e344f2873b158d0a96391847a814f1cec053428186820b4c7dc42738a6a39ba134c12d0ef5097679285f70a223712032c7031e7201920dfc6ed03b20cd20dbc73d010615bc33841538ac2133c16e86fe802b00544bd4149887a01044ad4051858a0dbc174401580a2278c0a4834f123223e400a870302a61e344f2873b0aae04b42fd85f315ee16547418e4d0f0a1b4c79c8589095a110c363841f094602847928a1f014a14446118321065605120a9c703191a188479c40cd8a223c9200ac78d1232054c38189e50e762bdc0668cab1d063ce446c89630d420b1400a87231c9a1cd415d86c7093e269c020895b1172308c0db81a1818a3c0a00ac9e50e062bdc79c86a1123232ac4b180cd11b21cec0a9863b009225341778d5b0fda30fc50889df16b62e1439785db03c222e4288867118823bfc4548263008227e400a87210831052602889e3029224643818c0f05721a3c381804916a61dac39d8af71d063ce42c48c630d421b14329865713be269c02084a3010e02140df81a1016a22e20dfce4d0b5a1c8c1db87808343096c4ad8a1e82a70dd41b488d912c61d0426c414993c624643478b530e7602fe2ab82b080a3278c02888f903420d3c4e5897b0f1a279400b88b902a602fc3b087650dc21c0415889df0c662ea44ea814906ea0da446c8963037e246205fc04912f61e344f2815306ce097415880bf0e02277c319814913ea1cba0a4c9cb009225ec3c689e50562277c2e88633002e22e414082eb0fbe28fc5dd872f134e144403186570f0a1a6c3508617080610ec561844507da3b8a05fc153139601244bd878d13ca0d9c12e82b1002e22e41738af7017e14444fa884d0502195c17587850fbe1a6c51f814913be18cc2e88617080610ec62b82a50b2105264f286570f0a1a844e5897b002e22e40318af70292310421c860f0bba0f6c57f8c610a9a3b8a0a4c9e50f0a1aa43508af7139625ec00b88b9040607f40f8801504d209b4630810307221de42a682c90292050a05fc55f009225ec3c689e50562005c45c8bbb0e5e269c318863300c61e144ef86a104e6275429d828105d61f9c52384cb017e0f7410181f1089200542498c610a9a0042140c2c3058a25344b183ad0f5109ce2538f87180e209416082c30fd22534178834316360784519425d93961b84390872315ee27544fa894d0abe129c46341bf870a0a042bd858f04e6097454041a180a223e44e5897b0f1a279400b88b913c6054c05e80cf11b2068448c838f0ec21d9437286e90dc215ec2c781bf1dc509760fd8014837f1a8469481bf0efa19c40d3825d05460eda158c12d0a161e12134caf70b1e15ec77185db0ec20e1c3298b07054a1b140f88671056a09aa109c6310c66155c3c241a1869e278a028c9e302a6272c02880bd019e23640d08963070e))) (q (q (ReplayFast.packedGroup 6 0xa2207ec6351262274c3a6814b0cea257c3a38ebb012b18dc31a893103ce252410d82c313a619344448393149630fc34d87df0fca0e6c14b825b14762f9424289c9063a2e44596884f01fa02543b7414b869a02664bb8099029509de31281010cd5052e3ca87b1100218d44988557025a1cec2f9877b0afa15fc4e4842b0fee3b4421184151345026648a82770f1a274c3c889d10e761e5415c868f0f561c8c04c86c70efa128436d409993a61c8c34782b908e201044d1873b0d521a8440b8af70dce1eb4582845913921cd43de857d029602142db8df102120c94197809d116a045c51080988f571e444e8868f04ee1e5415c847113461e344e9873b0f561aa4350881715ee1b8437387ad0fa215f43e247d18efe2b7c2db47ad892a12844c3808f0afe15740cf877e8f571e444e8868f04ee1e5415c8471134618e43c689d30e761b1c24a87ab15ee1b94370877b0efa15fc2c189871a420eda3d5c2b90d1e11c44d1863512621f444e484158a3a3c9213bc78d13a61e444e8873b0f2a18d43d58167082a1a1c5c487010fa2205c3b089c90bb61a841c8867104ee310422c89a2882b257c3ca878d0f22274447a863b13a61cec31a893106d20b1402489cd03ce38243c485d11e4a1eb43ef867307ba28ec51f806912921c8c48a881d134613e420a8d4f0f092076288849b103a205c2d5857d0b06272402288050a3e11043548c87116920763508d290b062012302c60508d61b0a3e8c7210ae615f43e848198d0e1c2404087eb87021d823dcc57f04d117ce285873b0bf609a42f9857f0f720cec3f547d18a7a1f4240bc5730a7a261a40ac2d31ec518d631a8914902710340b84423825a110c21187850e8a1d0c4c3481183f20cfc112850b05720942404c57d0a091f0e1c58a868c6b18d43e189d08ba714442e9463587162024382876103661d9439e873f0c6a261a404c7c30d1e27422e9cc7d0ba519b633686fe900b1b4c36348018f1a274a3ffc1b315591ff62cd85aa8ff302045c147f78d1a3daa1f5c4cf07d51fd624d84468fd71254250808f130e1a8c33e86c48fc3128400a47db810239ca3e8cd29130d1f1622c89c88f871e444bb44718cae11c23dec7210afa1dfa3ddc06104a51ee62c187790f6b0cec36447b38b661d8a3d8c79113a11eae2d988d51ede24523d2c5730a7a1ac23cec78d12ed07460e887828e1f1c3c02487150f3a24f44ee81c505a60d040848ace85d70214175479d80921c5449e89dd0a721e723d0c4f1063916be2ac85ae8f3b2f2c1698341173204247378e0b01aa2bb23ccc4af0ae227ca38dc78717f5191631d86450e5d118623086788c131b444e9860903661c0c08c85110a5a30c428f849b08f627743af85ab095a19f42cd80648c13012436889d318fe1cbc4d786310c7618fc4f583ef0d0e1822368c01713051abe2ba88d08bdb0b4c26786fe84d3155c134421f8a9612b410f4597986e1d82265c57f072909063808deb0c0e0f740f086d10995020623186af0e021cf439f81b30d6202042f68971048223ac321813312ee149438d43eb8202359a120c24107d50206231813312ee06cc39e873f0d621bcc3808bbb0b2e25c2010c02101010f4e01083d288970084225476f80421e8238ec1cf045917ae24a85a485d30ba417882c50bd51c6e388872e8bd7257c06788ca87d704cc0d987110e7e1cf437987010e36118c65488eb12ee1a4c30683eb0bd51c6e3798b068dab1e34484413383661e3409946b18f1a32a2357c73f0e7a1a4c34a8c9e8c6b1e2c29e462d893a11022aac5551dc90cf636e833c8c2f194c6a645ef9146005c484448184022a9a010c973004212022e9c57d0b55173624585aa887f102c29b843e8b53149438b8c7e898308047bb44818f222702237c54d0aaa138a227c4ad1ad90b2624a85650b55082e22e843d05920fbc2d485d3088a10fc100820b01d239c210fc40b089d04be2da80a50b5500864b9846f025e008410f878d138a038e390857d1a51008601080e3125a3f4c488447f80ca06c433e875e843f11bc29e85cc825f11bc4da821f12e6008438c84811362005c28b88b3025e267c24d872f0a8616ac00a8573037a11fa240c4810981121e23d84870b55130623d85ab0042038c49687050f1a27140d98af7090f126c34386b5176e1bbc3bd4481804210f422c899e843f13042bf8583136a087c4cf847f09020084071892d0e0a145c30b89b08903008438c872e88ff0084318863b0c6623c438e833b08e3126c365421f804211644da412f88b20086097899f004224b42f7821e88431e54298421f890e271439d812f133e00844968705090211fc5a587610ec619cc2af821f1362149423889bd0c7a0f7c2108ccd101a1b646dd4471825e267c010892d0e0a121c4e2873b16961d843b18471043f15dc33e821e825f04bc4b946218afa309230bc5c90bdf0e2c48845cd8ae6087a2e5c57d0ef517260d885c788f61d8a2e2c7191451170e38d87ba874f038c1d3418388a2060a2e0c0491485019621e806488b31c6422c43038c6a0c0a2dfc2331b45124e249876e8b7b1d3436a41b1887a06c22ddc6530fed16e62a088188b6711ec78945458b6615122a4c5b30a91128e2d984a28b5f16cc2d745ad8b6616b200ac5cb002916de2e480148b6b171c00a45ab8b8a00522d2c5cd0029) (ReplayFast.packedGroup 6 0x5260f68971029207ee3c689ae82930d0c02c890f0572093c110871303e21cbc02c83430a2207ec4d28677029215f429189a283f7144428b851b1346039c6e9837f028d07b60f681fa890b0d0c09e878f038907ee0fd883084df016471c41f1868618c431c8633135207c4500890e83e3017402c816910620b7c58d89af0f1a25c20b4c34305ba08740f8886702d20a6419d82b9020a395c19986e10756305c13741ed83da243a0fdc1fb121d0a46162829088cb05143c585388897018c2a18144887f15342d6403180621c9a21cc531095a1c844044423838a06f404743fd89620f621e2c78d0ed10bce39085390f7a1dec09782f30b690e8638185c686ff071404743478afe068a19ecaf70dc20c963bd877f05e71b6c36b82ab15bd0b462be82cf0db61ef2167c1c5093a0052120c04914120902163c7950a850aee0cc808e856b16dc2da849b0a8d0ac62d885b6855b120c2da42978a3a2c82144c43d0936169213dc0b51359097622884950b6e069c2d8425b88b226b212ac48308f62992126c49b0d85080e1018346847f0e044ab4239892a0ff2118c2d91e5505e60f48cba824b01245d9410b8a463c9207fc49b0382150c2d240658a4605ca013c02717f603fc4f840538402305a013cbcb0462009c4c1805300ca23044e9870b0f2227c40d9875f0ec60bec179879503662e0c346867d13d60dfc21e80b5135d01964c1823113a61e440bc89f080a7260c11889d3004e2304085805312d61e444f88fbd11c206bc092806502f31e5423d412592aa009c460823113a612b43a589dd017a147c0bc40659306042c3c889f1036608c44e9870b0ec61d7c7de802709ce0c145c1867d176e1e54032849b0b5616942c081c7010e1d62029c23113a61c2c029410b8462274c385810b004e23044aa823113a61e5429889dd01f610f44d7851117960b443f887cd0f2227c415888e1035e28f409282af008e0e8405a89ea8463009c36888c08217014c4b54027804e042c4d7418f8cae126c224414b89ea04241b08ace8217346c49040c18a4a18f41ef85f1196617dc69586d90baa007c06084c30002158c2b5844a804f052c08589eb0c7a009c62989d282970d143898715179608944ee82d31731009e5e7870b13860d9c07483450e96042c4f58f77061a0d3c16082d505ae25544b588551b3a01644d7802704b209545e582af043218f44c1839d063228ec3fd8af30e5e06ac76340278e16270c0a5850b02160d14074870b061a1d2c7bb82d710aa367402c834f00821e3c24184e7004e051c2c88e5e82d708043848345000e016426f828104aa0ad4118410b97f6042c4f8414b94d227c2085c70914d2270a081c10101a63604085808e81fb1c241a284c080d7037c069885480371e543c889f10366006c48080fd00d627ac3808d850d0e194c3b0855f0a7a11ec788857306ce274c067827b0bb60902035c01b12021e444f8879500d603f40248b2081fb006c480879113e206cc3ca851101fa248415c868f08e226bc292851d13a6277423d84ad176d03f63968511003624043c889f10f2a1c046c286530a7a11ec2b989d3175209ec00b852513ba3bc460b88c1135e07c424d80631832215419d824d020606f40a2406b935e126c0c7401b8f2227c40d9879504b6006c0a58511047e03f44f585d100d6274c381847b0ebe1d8c346867d06ce09ec2578b6880d7006c07e89eb0ba21e543c889f1029608fc288825b0472255430488c1046606cc0248bbb0a2e26bc4ee849b0e52042412e8d3b0b5606ac1b081bd0382166c04788e106ea033c31387df0fce1f9451f87d3146a2d5c571867307ba12fc3af816b0dd201ac23e827b0d460ab419e86c684bb2eec2e8879113e21e5429e8f110ae6033c313827b0fca196c5f28a3516ae2b8c61584650cf2266c44e8847108a0b1c4018db881fb1e543c889f1029608fc12d823912aa06cc3808d850abe14f423d8f110ae6274c5d480cf04f6149431389dd0bb626bc3f387290ca231045238b7300660f7407e82cf099108fe0f081e713d6361429e847b0ae6274c13d85250bb631044d7414b8f2a1e444f8825b1e49006e3ca879113e2096c11c89550c1223040d9814b099e27ac0f3823f142220d4704896b05b6006c31389d30906097200dc79113e2238400d892084bb1c0c23d88270ebe2994257868d0cfa1dca11fc14b13d6079c267825b0c1223040d980490fb21cbc288823f13a61c0c23d875f14ca1a3433e827b095e3b9c0a980fd0e3d096e31d863f029627aa11cc25b1422012411c872e84b71e444f881b30f2a2484347801b11c22c244e982478e0611ec3af423986261e444f887950fb208e40a589eb03ce091c11f836706ea10e44e942398fb21fb410d806918f625ac1e2823903ce27ac7998920848f25546e487df0fca28ec5f28247043618ec63d83c50471091e4aa8dc917f627c43f28a3517ca1e540d9814b13d618fc61c823f13a61c0c23d875f0ce61a3433e8efb04b908fe28885250a2e26bc4ee849b0886152c205843b0bfa10fc223827b008e11cc528823e829706cc3808d850016091c23d85730cce09ec24d840e81fb0b7416f8854812b19cc31a893113a6252407e89d10366052c1c9865d0129052e31a89311e9e0d9c3b087650c6a24c4001897706ce0dd448a88d50576163c2bd80731316)) (q (ReplayFast.packedGroup 6 0x1c2c1868037033223b41638140806f0ccc19b871d099d00be1a0881512020414169802f1d920cdc4ee8267099d00be3ca8341102a0414169802f1732359c4ee84cf009e2402017c341102a1c3c0cc8901006e00bc082806b0cc6215470585110a8631fc4d7406b8662069c480810500d62eec4d7406b8a8614244ee804f8a2e191201bc02f06822054082808505a61bbc72b8acf066e069c3c68901006e0b1c7058141028a2bb41ec80e9044e274c31d8a310c8a145c4ee8c250862005201bc341102a041416986ef066e02145678e570dce26bc17588ed09a23dec4e98bbb044d00be1a08105010a0b4c00280d5005e04f40a082c700cd00be04281951f65009e11284cf000213bc1a18b1b0db61bec199806d0f25003603185430fe900060008027001a1ca408483430a7200bc7028b990442089401b8acf011e112c0d38041184900de02e8035838a0512017c00d0a72009c39481090686382c58b81c506522b3a013c00d0e5204241a189b30dfa000429c8e050a12382c2c281c51a7d00063ca800d06861ca40848ae7009e2194049800d000214e401a83430e520424573804f10ca039c4bb8075124e012403581f11461000600683430e520424573804f10ca01ac4b88075124e00d4073897701be23340178059017a25b443e8027023208cc0a281ab01562c5c36e8199043208841128259011e0104318809106c207145e28b290a4215a42528957098a20943c787d51302175c01b814d000102ae0848343136618bc37e8041178901ae1a1805909ea00d429d802f0e52042403589b30dfa14240cd875280d70d0c36e836e809f003401a80bd00ea249c024896d10fa009c394810906860b7c5e684b50506034c06b8219044a23344bb804f00c613d429d814b03562b3c36e841917ea2ca404881c5014a100c4ab85690a4601ac4be86330ba2186c421883f0fd21f54511829105ca07ac0f2879a80d7195412c84490c060f22027c00d00ea249c01a80d712ee034c4668343179a089411082190e520a0c25a80ab12da21f40848119046625c40208bc50a1e144429c8137034e023c0f880910f1e2604000803792fa02043808343167a1e2c5008761144e260a000c04907be2ef42e8881b104228fc4078a350c322b8c2f883e10cbe079401b80010f2e211c40587af08c2013c204403586861ca40848ae7006a219416f8bcd050639bc11082250a760104035403582120d0c02c81430a7200d4043808d1a7e0ecc2134035821200d4049c50b0c5100d61a181090372233404982db0dfa01640a1853512ee01d449380cf0a7614e409e80270e5201040f8850f0f1e066c2458981011e0d8404b85a701f200d419940f986c21bdc37483430652288451380bb8ec22d2c33e8ca8812704241a18059028614d44bb8075124e033c29d813d004e1ca45cc89b3159e089436e8361012e07c45948035806a194c26f403592ae0b144bb897112fa17441ef820d03c200d4484814907f501d61a1872902122b9c16986831ace2d1c5c982211cde14e429d804100d6219402b846880d70d0c7378539021212d408180bb1be2067c2ac85af1652058a013c3430e5204245738367004e01ac5c980f9121101ae013872902120d0c493806b12ae1ea45948e650756260c047805d06c21192035c02706861ca40848ae7069a1efc48484791bc62192013c36706861ca40848ae7004e0d341b4836b06da01ac6f28add08f2378c430406b846601ac2df807480d7247c7be80f8804f04241a1823300d61e340138b29012616f44b4406b86861ca40848ae700d6249456e856708f2378c54c406b86860424594806b06ea03363c6893c80d71ca41a181090f520eac732808f00ba2ca41b0813d165e0d0c394810915ce1e34035400d801a0b7410e80cd122d015e38283c0801b015c10184bf0e460d0c48b800d05be0e341ad8b1b00ba0adc0f6847308d6052412286ca83db00141ff8ab708010526229847300ee0d7a006c0570f06245c25f81ed06860ae4006836f0991015e02b850b0cae1322086c70b069d033625f83430e460d6c0f68b1b1cae288408b885e80af12fc3b58979068603340a48b1b010a01740868917022e0adc02b825910be07e40fd410d897e2c6c02e8343021905261a182df05ba217c26080cd081a12fc391897906861b6c0a482cc821b08942a58256819b12fc1a180cd163605fc355804504490336031820313ae12fc37d82d3021a24cc02284450c660332101c4bf0686132c031865504ee2c3c02284350d562c6c37d86e905be080c42f4435897e1c8c0318277008a1d241a1865507e61c9c21a8b1b1c7e021415e87590c021b2a0fdc1fb1265152e15b89168997103433d84c9897e05244bc44c180ae245a25fc9790f1a27720a4c04102921e54242c5390c4105260a481f1090907b602c805d03da217a242c7130f2a1e444ed872f17761cec28889c90e06091c23d868d0cfa132c24341fb85be07ec58d801a88f30b7c1a18b99096a088408141fb83e21c4c02e810106861e540e28aae82930d0c4b8814905be040448781fb12561e343ca8791003626b43918b1b0d1e1cec15c84a1066e1b1c3bc89a083f7040416f834301aa07e457d8f77135a1b84373835b066e02ec110819f011e017424241ed85ba2c6a0a4c97103da052441881fb06ff0b7423c82bd1635) (q (ReplayFast.packedGroup 6 0xa2a017c90900d6238c00084ef008a00ac48780630bce0d0c01382db000e0b9c58d8e3f010a0292015c8e30002001c0248296804f238c4848007009200ac48a878d0bde24840008517005e009c590890e804f17bc0008517000e012403180270e5d00be015891511c617bc00084ef12121e344908723123600bc0318277008a0b1c3a4402f923600ac48a88e30bde0004277890f081a116433d40278c66009c15e86a48057001c173890902061e343ca801b03660e84123847b0e460e440d1857f0ef6221435a816f0b6d00961a3877e800f24241718909000e1cec03540079206009448a8007006212b448b8909005e243c02b802a806312b425886ef0e160b4c19f8237061a03a43e5804a8057147463f88e2800f24244818025122a00bc035890f00ae1c2c16987230dfe001c0a1891b005602d4451402b85a600ac34b822507d5001e391870b05a6001c451834101d200ac04f8815061a08cc42880c306b5001e01881190f2a0b4c38587230dfe11ec1d08247000e012c34e85f909d5001e38582d3001e001c2ee81d9151a0bec24c40318e4600c402087950a622022018c70b0061015e38587130e2a245c2568031884200c2017c903004a24543858103005e1c4438987151242245c39d84ad0a6600c2017c1031206009448a8909005e1b54490805701921cec38582fb0f2a11ec21e8247158a068a064c70b0f2a1722058c49b0b55015e48a805711c6228c38582d31faa02c40648309061a39d407880b901a60354539811e81ab1c2c16984ad0e5214cc06a86ff0e7a1cfc3ab83c31b490356539856081a71444296851f08f606c448b84ad0e521bfc0df839916aa166c44240c99146245438582d301921444296851f08f606c448b84ad0e5232fc3aa40c9922a015c47182d30162352409e40b18e1612c406e830d145e0fbc5af84eb0b12327c2ed86510485015e451870b05a608cc19f80b1069e07bc24088510192015c5ef852d08f6075202bc22500ad03263898715044a2b22058c2d3067e228c06e80f10172087402bc78d02fe248201fc49b087a082c0228e78805f240c2a08ef505c600ae47182d306822fdc1c0802a804b240c48485ef068200943c68921102a00fc01787950a8600d2017c1030e0a17bc1a08909097600bc3c68921102a00fc1d98c870db61c8c1698b9906b61e542a18423093a051c04885a501ca0c1425c853d1092034c64f403f82060b4c48484bb0f1a248439185ef06820cd47648705078a00fc064877d0efe35ec116812c807f0b4c1a083370202015c090402f816217bc48480d50f2a00bc38a814d06820b4c0a48ab3007e04f669b872e81ab17bc1a0890905a6053418440b18a4602c2012c9030bde242409e80250f2a238c487852501aa2fc448b40d586820b4c0278b990a72039406a8849039e089c18480411f2d0096481813d11c617bc484878d1242054c0a583050f2200920a9c903029b1c14171414b92121e34490890f027a238c32185ef06820b4c6d88f771092052c48b81090cc61c4c0208a310909052e4878643175104f62f7834109760b4c4848233000213bc3c68921020638fc58d870500ae01740a4813d1eee0dfc424413d868221441828eeb02021514211813c82932acc52b402f8a860b4c1a08917000200ba058c2d30bde0d0448485110a2e149448b8001121e00be4d98b99005e00d2057c9090e7a116c024878d00361c8c0d186a114121e12018c03108f61e54484403182a6052426784e709c61d5477380311092124405780b102960ea41368af10daa24820a5c3910ec505262c6877082871c04177414189ce263c27284b103a20d72081c91f01f30d5c48440f38ec21d7c07985730a7a327a07ac47b176d03ce3ae873d08b6155c286858b0bca1dec0d380a903b6003c2ec81d70c5613fc21f847b097100ae015806b8f1a2482015c34105a62fdc119806b00561d341cb40e79c822ca206fc5311505035e7738ce509cd034e2f1866f0dfd030e258802b05a61c2c391873b12b21bfc045845b02c6131c19783c6815706742ae40a58cae0cec3ac808f1596127c0e6409f8e761c8c38289bb07160b4c1a0830d0626080414081f701e60a94080807f006e17b411884b1096e027c57b80c30022088c2a2853c813f1a4c3408010812315fc2b985b6804b01ac1a082d3122a247c1e28091123618fc0128b991752245a012c915078a02445178723039e0844012809f01921c7204fc72306820b4c32c85fb025a09a41978037027a027c36e80a501ea1b2204fc2d30bda155427d84b881231c8c01f82a500fe08c4215406b8e460d0416980e90e160c340358207007e247c15284b108c60bba035c09106820b4c5fb802f1d1e1c2c074830d04e600ac391806b040a024c08084c7096200dc0b1854108a2154c72e406b839e247c108873b00d600cc0648b5f0e3a16b4134409186820b4c017870b01d20c341398723066a0d6c36d83b3007e0242049c38b1d19024638580e9061a024403a86f30df215841ed8d9d0f06081478284eb099a247a01fc281040e00fa048c0e90f2a120c0e284a1028e0054643809f0ef213e4364407585fe04b4221806d881a1042035c48304aa11ec3c184e4809f0d0416985391cdd00d619782a7011e321c01a403786820b4c707402f8f1a0d0440a8105011a0b4c01789d301d2) (ReplayFast.packedGroup 6 0x7d6347800283e315f417941ef8e7609a4096857d0afe24cc1cf842b19e624dc1238213148224c20f6c08f094207ae402800283cb1c0c2c48af683b7081c00141d58aea06420e8c54d0029073e07d85190245073625380fb0f4e146464d41bf83ea000a0dcc013001200441eb41af802e22ea0d6c8b7002e27220d0c1fd0005067625783711dfd06460c8853d1991064668184d911a505fe211801482cb1444296851f126614a4498852f125605940b6c47b0e0612b424d87fd08fd05960b6892682c7320c00140cb8c82149c1ef8a23106a032c0b1401f809a190429383df035a10a44068a23106a032c00f4163803e130a0a9c719080a085c51f8d8d17ad054636d877e829b15cc497414b9956000a0a2c31500050096012877e81670a743be400d8ca21c0404085431bb2126c123875f0d961b0c26c85730a7a0a7c6548423182e1a8420785db002a09f405982bf011e00342c2804481671944042820f0b620de4280850309fe051409f86ff05f202cc62d4149848e1cf439f86b10365050e2988a6e827b155c14a4121823e25c424d80290092194436586c3053e048431d82ed0e3504865ed872f1156144421185a4823f012462a40f3893608e202dc0f300b625c408f847b0a56000c09081fd178e190c47541219d2a176c4b8847b0a561c1c61d8606823f03cc04087070ebd040e392800280b703cc1f781030df212b46a0899912f218c402d8bc70a22146c23d8ed282070fbc07987070ca22dcc3078e9500b613aa079c695000501b62b08227099e17a403640d58c7e2ea2060cbbb04d1027e55886570d89000e001890880af12b429884e680a710f43cc4025859e1b5a003c0e909c9000e02989070f2a1e443c6891f16622484001891508f6009406a824680071e4448f879500a6241c3c68b311242001c482890b10e217bc02b88c500060d9c7628f4d019e1f9c3f28a47146a03cc6c2891b013e19cc0d180c10afe243c2a180b0813f1e4448f878d0f2a24840298907166217bc02b88c500063b140678007120a0d9c7a687e7148e03cc6c2891b0e2e027c34d812d072618cc47181030e5d027e3c8891f0f1a24843ca8053120e2cc42f78057118a000c76280cf000e24141b38f4d0fce291c0798af70dc2361448d871704261dec04f872e81e7157c2b9853d1f0e327c07189168007014c48387950f22247c3c68b31124217bc00185730a7a068c64f87610d42038c3708785122e18c45d440039eb204840e2800280af0e1c08f405380a6001c48280570f22247c1ce82cb0e2e1fec51d831904321e543c681b31242155c134857d0afe01d40d186e501e5014e003890500ae1e4448f87fb14760e74165834d0e2e0c4447187950f1a06cc49080530c661cbc2888103034615cc2bf8487027a2452081c511048e245428b8525122e243c2be87bd093611c406fc6dd0029014e490891b19ee1c046c286531bb2012c2b9853d0722014c64f405785c61e5402b406b800a059202bc057055e01ac2b9853d08f6327c3c6892101be068c350849b0d8d037e48a878d12421cf448780df0d021c045dd80f281bf243c29280de80d701ac39d8b891236040c0d1857f027a245406ac0d5090e10f4487413d84d218cc00389050e2e17bc1798a41122d040e5c4891b0e76001c482834d0e2e1d943af82470e0a24541c881490bdd015e0038905073a0d3438b8791123e1e543c681b31242040c48a85ef027a0d9c1e581ab02862e2448d805703461d7c3828391029303fc77c890e80af24842f781b30afe024413482f30936015a0a1c915069a15cc29e875d09b21d6c64f839101c61a8448b8517028634a43c086ed0ce202a41e6891b04262ea20a1c53d0ae6327c00389050e2e161c5048b7e827b001c4828791123e1e344908103122a17bc0d98795073a0d3408f88c519320f2c0d581210abe15cc29e8c9f0346038c3b089170e0a145c253806f120504860908f58823f136408f81c102431d9437081a30afe024435a877a823f13643b14103800e24141ce810306d61e541e5847b035606bc01282ad1145040e39d87030976001c482839d118a16343ca87b306ce0f2c0d58289121e163406a40f989d62c4c609830e81cb1ba46c340d581aa1fe408140d581aa037e48d863d000e2f1c48240d58826144428e852f122e228c25680d501f2247c3818bab09ba369407487f9089e2edc239874107221d9206ac52b08f6040a069c72101bd007e36c84ab03220f4a00cc019003e08ea064c71714e5030e38b863b14ed02be0cb808e814b14bc0d04057922e116448740278b121d7a012c73b068e091a003c909000e009c3c8878d0f2a006c48f873b00ae24540128247120e19cc67b81a3132a1ee202bc909000e1e3400d87230f22247c3ca80570ae614f464f8d29015e027e2be8517122d015e2f78909000e1e3400d8791123e1cec01380490ff2246c31f809f121e015c397409f804e246c31f8497000d015e28885230a2e0b4448b404b8e02136457b402f84322e6c112402b8a623692013c00701f2247c01585ef122a009c48480258e821e343ca801b048e1c8c1d680248057009c16d88e3068600ac48d802f043a012c36a8921071a2c6c42482bd09bd012e471802b0ca6246a017c8e3004e0d0c16d890902a201aa015c8e30686009c015890f005e133c11284fd149a))))) (q (q (q (ReplayFast.packedGroup 6 0x32428b8889003203fc3eb811b947628fc09284f30c3903fe08d863b0436116401e80c90a22145c4d1849b0405017e01488cd01fe25c2025c045007a034c08c863b009622644ed805f127611644d68543093600644f48e790479006610d8b6d03ce210c3f487f30fba0064675405f9302276c02f823d84e62742101c651040608f4223405f93b6011401e878d13e2017c4f4803f04b5017e06980e90e1600f42418b6d0606210c41f89ad0fe620d424d806906b225a413583dd07ca1104012805f0b0610ba135cae31ef2000a132c4230bd5012e025826b0f1a0a0c4bc803d0936034c2a182c3008a086c31d871704ca1fbc0928c7b0e5e13c43b685170dbe25dc2e88ee084cb086c5f28841023a0992135c04b0ed603243c68927050600f4069826b045a145c4bc428392f211644b842778f1a25f2135c49b0a8611ec07482890b56367c0de85b08097012c4ee803d036607d4123827313a5012e02581f5007a06cc12380a904d61fe4139881708b2268c24d87c084e718ec38b8a4084d700f4123811b8c761c5c52089cc81530c4c5b680c9107e145c41a822d012a333a025c03d0366034c08d89c903ea012c3b087650e02113426c89d711ae2db406788430fd233aa025c0d3007a06cc08d89c903ea086c31d836704e6275c3fc804b0abe14f42b988d71e3a176c05489331e9a033c3f2824117ca149408e89a48153176c0d986a10ce21c0440c87ff079a09ac05482990f02161c752427386ce2db41c9884312661fcc1c0897900d2258208dc483048e121c33e868d0afe3c7201ec0c90a361e544bc878f0f2a032429585230a22034c01e85e7023608b425688a904e624ec4958cfb06a909ce07481771c0e26b2116c6351261046e01e878b01921e3c3ca852b0a461444069821b0e2e046c42180c30b9e25dc10ac5e712e2260459e83e282370b0c2f387f3063a03dc4bb84ad1152046c4b88b3d06a9046e25688a90e0e26b44f883ef07da2ae408d83e283d31c043ed403d8f1603242918313007a273431a893116da0254766883e807b1e2c064878f0f2a146c295863b0e2e085407b822d007a0f3c203880703d21fbc420826483d31e5410d863b0e2e0c7452c8d61108620fc4be87dd106a07a411d801d15c508b610d861d10861fcc18e8317024a260c16082cb07361c841ac892713021c2c11f831e842b12b43c580c90f1e1e5429585230a22034c10d863b0e2e085430e8843107e1fcc3ee8835130625f408c863b04e621f4116892684e7174431d870b01d213a41ee85f10ce6000c11b8980845b086c74481e7003300640104215880625dc586898283930efc001417780b618d208dc46f1d21034e31d8717045a046c76080d2823718ec73140d3845a18ec38b80d30e362f6c3c8872f08be25dc288828081a718ec10d822d01a6046c064411d81021c0434387f90ca2126c361853d0ae61b2c52e86ed02ed046e2978529023a2a2c4e8811b0ff2085431a87d90b660d9c0e48930823b047438389ad13b619441f7805308aa2dcc0b6c5651a05047623d87f8823714a454589d10d0e194424d87010ff21b2c36188170cd22972069c22d043618ec38b82770506034c3eb8bdb01921444297851f02da2db442187f304e618d44c48931023a049408d8e8884e718ec38b80d304ee08b41418bdb01921444297851f02da20cc3ef827314e2276c0d881f684e709cc14885710aca340c071828a852314bc4d6849b0a2216ac2be828b9d6e27c2139c5d10c7611ec381802b00ae0f7405e85f119d619cc0b2800307161d920b6c9e9139a26a40b689d681a708b4141821b0c761c5c1898a3b147e27f452c8b6d0c3a03dc07d840313ae09cc00b83a301a62732141c63b1d7d09de11682770f221e3c06485110a5e147c29481650c6a1c6c140c97912e215f407180b103c70b240bcc571195104760bc8a37007a101c4038d610f2e0c740f1811d047509de13b83930f2225f213bc3770ea209cc4198ccf12f909ce51f826596da25f2116c8ab044b089413988be83af099400140e78656395407382a903ae08b2139c795047109b6342800284730154460813d8f1a22aa05fc6531b2501560fa873b00aa1dac123813d0e2602fa02ac73b0c6208e402a867d01c6091c57b88b50e0a164c136405584720154133c6e104b307d457b40558e7608e4318805504d21dec38986b3048e096445a4055847218c42bf8055092a1a340f2826715ee1c14136cf25114908e623d82390cfa038c45b87150ed602fa133c26d116902fe45a88c10e7602fc458849b04ce18c4397826d8b26174c0718238817f2eec29280bf18fe2282133c8c109360bb439d8b870d96099c2c9872f0c6622ec11c8d8484cf15f43de853701bd09663978bbb0a2202c4458424b889214dc02242398ae608e2122c6910005090e3448604847314f402a42378e0a1f0a118cc73000508963c888aa840b081400142238cfa1a34358421d8d32000a10bcc0f0005084e1c7800284233f4c001420f8496000a106c6490005082e1c28002840f0e2c0014203855e1b2c100c68b000507ee0fd893083fb08643dd41fb8a4a03320f7cf6f000505fe24d817e819b07ec0668791127618c40f786390c6624ac49b87f90f2a126c2b9853d170e24ba0f7c79112761e540f741fb8f1a1e443ca893d12762b040f741f7848e) (ReplayFast.packedGroup 6 0x2c2188c49b0e76030c2bf8f1d060a0c3e2a181ad12f107b62bf85830e76030c0f68f1d0d1a0b920f6c73b0b0619f41878af70dca1b84338877d054607b2187c67d0b06161c0f540c18e760302184c5730a7a3c72182c68d0a7a1b1c2f58c090166122a17fc3d907ae144428b880910bd07560b381d485f7249c76a898085f3012467840ef81de23420e4c3ef00a607220a9c5d10c66145c00d87230b8a37bc398815310350bde24d85de83831ee400d40bb925214f42b98d01017504e60e088d0826b11ec1238149131e04e42358134803b007459642ef89ee234200dc2ef003624f2179c70b04e60d2413f80b885df260c17789d317f627c40fa87050ed2081c3b042ef8f221e544f8847b0421014643d81e700a10bae6c780b8850b12bc14240b981d2037407880b91f750b9624a81ea85c7034c23842dd83ea1c1410882070ec206cc39e878b0f490b6e0fa82070e0a1d8439e873f036608442c486b0839306fc0e4401b8036260a168c4e31dce0ffc2288495059236542d24095845a252416180950f1107963b58e8303ca0a62167c20303ea1b2a166c8bf002e27420fbc73b03ed0b1e4588017134504d609a85a4858b1b7436342c184e2077a15fc6230e3a077a15cc2c50f110a66009829883e7178c0f98670856f194c60b42b38e021a4c29e8af6855f15cc65442ad809202d445542ab8152255a152c9411292005c45341af835e273214fc26d1d2908164c9828d09d50536102814d07f90a1637a80a9050a05841fe428d83fe0a3418742998022002414bc0b911150a5616c820505ee1ce2148c4a70ba20f7c0a98f70851b08141fe41af835e25f20cec14d0f05000e0ce800284df09bc00140938126000a145c81100050a1e6708002850b0f4400142818c2e000a0b0c1610005026e04d800284ff32bc001427d8c2a000a13ac64b0005045e08b8002807f00fc00141138226000a0ffc1ff000509ce456800284d716ec00141dd83ba000a131cd990005098668d800284bf1f3c001425b8c8e000a11fce87000508f6434800284772d0c0014237960a000a11acb030005082612f800283f709d400141f98566000a0f9c263000501e603c800283e3098400141df850e000a03dc07b000501de03b8002839b0a1400141b5851a000a0bbc67f0005057613f8002829b07cc00141418412000a08ec27d000503fe15b800281a70ae400140d18706000a064c3890005030e39085ca81530df40014073894e145c38b81cd17fe184c397406983f2000a01fc5e3077500f6039800280770f54274402592820004475401981a600f401f85390c761c5c01287210afa00ec00c8b6d10861fcc03482cb06b21ef41cd8b5101ee142437380c880d315f410d806906221bd41cd87bc803300f401f80250afa034c29c821b0c761c5c00c82cb00d21bd43de80c318a1006600c803b036a00f401f80250afa1c8406985390e2e0d643de877b07360aac21180150b6a02a4061c03d01a600fc29c80250afa1ef4390877b0556108c2da801508da006401d81b5043618ec38b80c2819300f4069803f0a7200942be803b06b21ef4390877b0556108c2da801508da0e6c10d863b0e2e02a4061c7ef108218742018e5f18b203fa054c46d0afa1c845a8831b01ee034407f403b807a00fc01280d30c761c5c0548791007502a62be87210a72086c189834d059601a437a87bd0ef60e6c1558d73076e100c7b640698e422ae428280f7080608d201dc03d007e00942be80d30a72255c3a387bd075e1b5c21187e0804b009401e803b00d21e343c3895713021c1411f84d50e823a4c3d24069807600944c1896b0f2227c459881f50e0a1faa01dc2cb00d20c443f7884101860b2c03483110fde2f94012803d043618ec2e8803b0f1a1e1c4be898102ee0474054403b8ba2009401d800280d30e741d2403b93d62fec3ff89f0804b0064012893d0f1a249a012c03b16da210c3f9801901a600f401f85390e4215f4493879100d224ec4928359004a07c4495847b03f500ee00c8937124e006401e803f0f1a1e4449e893b01c61fe429e814c8033034c01e803f0a72086c31d8717058600640a0878d0f22006c390857d01c600ec3f687ef1422210430e84030872141421d8e5f0dce1bd480181f10a7a064458489d080770c44034839b06b21ef200cc2c301a6046410d863b0e2e0c4c5b681e70192210c41f87f30fba20d401d8b2d15c6107400c414181a600f401f853912fa04944c087870006260c3458141024225da0a0c57d0e4213bc537828108260102092c6870ff211ec0068977023e25c207fc0e32005011e023800281532eec4b8404b88b2276a023c705071608dc3b18573067100fe022804b01fe049401f87170c76086c22c803d01a61e443c3897d124e25c44c180a90ba22db42a1870b01d20324421883f0fe61f7441a800302ba255c0ef814115d208ec36b83dd008e18b20aec2cb0e661e843cf414181d21c2c16a87471aba0df41e88b4303e605041ae815d0aca250a01fc125009600fc22c8a0a807f08f4092803d007e09cc31a423d81fe31740254125824a012a101c6d3000503fe025804501fe04963c889788237126c32886ca81ff03fc22c8a0b007a034c10d863b0e2e150c24d8e79024a046c064412590661e444be83930ea2333a07fc7170c76086c22c80d30232)) (q (ReplayFast.packedGroup 6 0x342b9873f0122080c0ca819b0b56157435f86e70ebd024605186dd001a15cc39f85a10122029419d81c7011e0d2c0b7829b0aba0ccc25984b7064d029636e8195032e157437e86ef14320cda048c511008e006c00685730ff21e344be89411872034c475400d808e006c111809108f604a4123874101ae02cc00680ad047207bc0d5876506ce234410880d30f1a249c4b888eb127e0292056c0b301ae01be0fc8422801b035c05980a30dba011c00d8223012211ec0a48c0900de003405780ad030204ec09a418185ba0d2a056c6dd0676065c05640af866a0cdc11480ae8167011c00d82230122091c379847b0292302424a806f025202cc00685a50b6e120c298830b0b6208e412e81a50322060419b82110695064600d878d12fa062e4b889791282056e31e8e6281af011c00d8223012211ec3b282470dea0524604849502521c0c00687110d961b1c318855b0b32056c0c580d714e21cba0c5c0470036088c16d809082b7120c132409185ba02420a8c4950b9a17aa048c047003602443d2876502a2011c00d80910d6212543d2800d0f1a056c28885250bd616ac4b8819b08860b3a0adc04700361e3404886b1092a00340ad88eb0a1608da0adc0b3008e006c3c6892702e609da092cf25124d0246023801b01660034048879d0f1a25c429282770e222c82060c1fb0d8902ce006804700361fe4380868700fe002c29e847b0f4a02446c9400d808e006c06082dd0f1a1a1c38080810ec20d9c023801b0ff21e942ed84d911a211ec2af8977124e033c0ad800d01660494475415b847214a412040c185ba064433e873d0182114c0a4817d0ec21ba43b284d905c602540eb82630316056c701820303990256023801b04ee18cc04a878d0f7e249a0bec047003609dc319836705c605f20c8c0c10936011c00d86b10f4a1a343b2860b06ce18c432b812902fb082c04ac047003609dc2e880990f1a255c49388eb03ce039c28382e90fbe1f9451a8094825306c412340c1808e006c0c887a503de0104023801b03221ac43d28c090d1a1d94060879d0e06091c37a81ad01ae125430584f901a61b1c0218087011a067a06bc53100ae2a0c2f5817d0252035a0d6c0470036030416d879c833f1c0c02382d10906071c1584191808e006c229867d029203043ce40e789b207ba060c047003609dc388878d12e214945ef40bf884614e439b40b38cfa114c2ed8701017d025620d84bd0be9024624d8443081d01be37486f70ebd015623d84830e060e52023c73b008e07d4123806f0a7a0acc24a8c090bd62bdc3b28091060a02cc0cd870506ce15f40968423011e193c0228055035e0304765834b0186025400b89790a3e2f7a04ac76b0132039c04a40c391d6005c47a40c1835e0b1c06082ad124d030622c81ac80df067c39d81f5008e030465480130012004414c83d507ae01bc2c180c317062bdc7a286e103ca0cb431e819083cb126c0598dfe8323030439d81f5048e067c4c3806f0afa3c7428b80090026004417a872e818707d403785830b0e030c060819f008e32a414c8011002600241ea83d700de160c2c3873b03ea06440598dff065a15f40f240b38d5202cc363419180de161c0fa85830eea07aa037c0c1033e1cec0fa8247130e32a43a680910abe06440f687230e42251c184851700dd07b6048855f0e7609a4060819f03ea091c4c38009002600441eb83db07aa0f646548299008e1dec17f85050d520c240bf8423065a005431c82910d7237ac7a2409183ea011c39d8090833f07d4023873b0afe15cc048c5b5025e0cf2023c1f50e76011c2448b830b3e15f428882470122151c0d782ed0c9e2f7a0a8c20b01310246023859f0b060244061c12d03d502462a1804709122bdc382857d0a2202444d286a71265024639d8543008e12245c1809108b226a2048c0470afa193c2888bde808f030439d8269008e1254250849b0b3a030c048853913420544133877b0d6a1aa457b808f0dce067c2ae81e588b23c720a8c73b0efe1e0437086b515ed030e391815081231cec023859d04d2126c020849501820244654897108b20ef44bc40918e7609a4023849b0082167424a80c105320ef4023859d0b2a07dc15a40478a221cec02387bd0efe030c39180c10e9a07942db80910abe14f40c8847b0612261c4a3806f894e01bc16e892e83cb1cec023877f0dc2168c12c40c38e7609a432780c317be25f2023c0c103da079415785b7038a011c0fb8976808f015439d8269018625f431980a7008e249a0f2c1ed0e7609a406081e5002e08e42a18539038a26842db87c7061107960f680c103ca120c0e288170b6d079606081f503ca026440b820b0ec907b636b81ed03ee02620f6c73b04d2144418780170472150c29c81ed13410c3e39d80c1055e16dc19286dd0eee07d436342af8ae614f465440c381821cec5c182b3055d030639d86a10cfa030c3bd85970dda1b843388af7018216740fd86c6858f0b1c4b840c18e76030c13486a10cfa091c3c085970ef61bb433883530132030473d872315be005424d89a10a2a038c0f6c64f1771030e33e86a10b0607ac2c1867d0e76161c2508af7011e1b94370836481831cec061830f134a07b4060430f8976126c188867d0d8e0c3c2c181ea861f1cec06187810dba0c3c00a43118e76030c1848311061e) (q (ReplayFast.packedGroup 6 0x442125c8ab0a521c4c0cfca7311d506660e186af0b6d05163c3878f02f2075c03b86e10dc60ad400d812d093609940bf88ab00e605140cf88ea80e70e6c1348285033225044ab801505961ccc29b807312f1067e32b849b011e0cec1878061033e092a0a2c17903ae1e1c37086e300ee006c132878f02fe22ac2949005025901de3c7878703aa0aec654849505ee01dc221812d048a1b0a03bc2f70f1e1e1c0ea82bb195212540bc81d7031a25e425382af0dc61b8403b82b309260a8c1cd897d11d60514146827712ae250439982cb0b8505161628ca880ef1a6c3c78787055e075415d8ca905ee06340228265011e0c3c47580191282096c0bc874d0dc21ba40a286510d661aec3868077057e0cd417e8301036905163c7878703aa0aec0a28ca8861f0cec32b819f0d550bde3c78787031a25e44b884590f1e1e1c0c6840d03aa0aec65482af0dc61b84372812d08220acc15382c58462023a15dc78f0f0e063415786e30dc2098c15982bb12e2103417b861f054e023c250828285771e1c131878f055e126c14142a386763f82141c17703d505e63c7878702f20a8c14182af062a0cec2b285871952098c0bb86c685070a8c37186e10036098c0968ca9059210f4298828285471b8c370857103aa0aec00d843d0a620a0c09641798f1e1e1c475817903aa0c3c3c7878711d605e416282a282f31c2c49386e30dc2006c15a869b04ca098c0968019128209a404785070942144416481790b550a8e38381d5055e080c18282a30aca161c65482630d8d0c1621e859f0d8e0c1436543158f1e1e1c0c68979055e0b1419d831508e20a8c4b8859f03d60c5e22c812c862b1e3c3c381d5061f05dc184c24519510a8e15781d5054632a424a85eb08fa1b1c04b82ff84ca023a162c7070f1e1e1c26b84db061e0aec0ea82af058a0a8c65483f705fd0aee37186e1003604bc15a85b504ca0aea162c707061e136c26b878f0f0e075415782a307860c2465442a38dc61b8437282630ce20acc151808f09420b142d2430f89b6135c3c7878708e60c3c0ea831182ee32a2187c6e30dc2006c35a85aa8617126c14486570b56066c0ea833b17f20f0a184c49505920abc10181eb033e0c1627c812c85ff0b8c558897107fe067c164850b05ef06340e3c45912f1035e32189710c76035c24d812d0d85059e0b381c680fb059c03e415f82ce057a0c4c18911a106160c288d0830f061c4684213842623420ddc1bb11a1070e0e188d085eb136446842ed8a7e234201ec03d11a101e603c88d081db03b446840eb81d62342174c58d11a1036e06d88d081b3036446840e181c22342168c58f11a105660ac88d082f705ec468414f829e23420abc15711a1010e3b58042859f1dac1dc42bd8ed616c200dc77b00350ad63bf801a85671df400d42b18f02006a157c58300350a6e2c5801a85231ab400d428d875e006a142c3b1003509de1d9801a84d30ed400d42678b4e006a132c6a90035098e350801a825b04b400d425d8eee006a12dc779003509661d6801a84ab155c00d42378e8a006a115c7430035088e390801a84371c8c00d42198e8e006a07fc53314f503e638580f8813703fc04d4035864600d20aac1551c010816385820482ff150c0bf416b8ca605aa108c52f172d07ee389845e83ef1c0c10b41c98e0e07220b0c2e102c105a632981688227034c0894039857a00e20f7c3fd0e5507b616a828483271c2c0c940318dea00c20f2c70304a906de33e81b680eb14bc03a41d7832225da064c0c911a1001e2418006839b09b41038c5e82671bbc3708da881c7159414c40ad8f2204cc0e680e30092005c0c887070e5e1e5403789ad015a117c12d88fe8267038c00b8191023204cc01341d58afe006a0e6c0e3002e0644297852d00de01d2087c729021e161428440e381c606c63c88795001a27a2071c795001a1e3400d8791002e064402480e302e623fc06980b50e5e26b431982f681c71444297851f01c601d20d6c5710531038e3c889db0afa038c05882c90ae2340a013c0270aee07d4381875e804f1c0c0d68299043a009a0d6c26d0f2a091a0cfc4951c61065620b81de81a3034446841918f2227440c1c795001901be3838053087a0fbc24d86511cf22dcc0dc81830df201ba0c6c57d0035060638586fd051905f638584e701ca0a320b7c4af090615c427341499bfa0eda09dc18d11a104d62bb87f881eb08ac33840e78f16035e0068278816715ec468407b80f62342057c1d511a102b632180a5801a26b2051c57911a101d603a8a0e812315f438d40758a5a0032037c7070aca2d8a010c2cd1301007600d81e714961f7c3f28a3b147e2f9403785570c6e1e8c10d83a7003a0082037ca4b0fbe28ec645839b15b230fc10c808300e9011e36586c709f21662006c00d012200342b987f9008e006c38882770f1a25dc0fa806f1df225c2037c49b05ba01bc00685730ff211440a4876502fa110c365409989361b22037c2dd008e006c388800d0ae61fe4037809504ee07d406987650186082c31f8bdb01310256006809188a207d40a4406f80de00342b987f90e7e08e404884af09060a2407a4091847201bc00685730ff21cfc0fa80e701a6080c3af87650b021b94370820b0b6e16d404a849b0d821af429c881280df00342b9806f03ea1d92037c2dd00de) (ReplayFast.packedGroup 6 0xa5c05c899307e23abc37e86e91dce0b4c00b81d70f221e540d8853112a626b40ad89da82cb1ba437b82070ec503360568165019903d612a829b045603d4208417182e204f420641a7833205120d2c0ef01920bbc0be4199854204ea0c8c143002a1b1c2a682bd04b505e620f89da804300344c080210f1a04e40c6801482b3008c475414380221e1c00881378f1a03b2039c7870021017600b819080230034008807304ca04dc2a6857102fe05d403981370ae2003402e82fa826f01cc02e86b70cc21acc008849b08ee00346818c19125e10f42a18987053200a2039c47700e603ee09e86f5046e08ac0444073802203ec2a685510ae20704389813703ae145c39781d70562126c00686310c761b2414e817f00421e4447588ab00e60a8a09bc979001a377a07dc17701f504ae10d8277056503ee0068477026d02260dc818d0446141429c817a8023080400880891352273407d8bbb025903ee23b8089025600444e680fb027a2ea44eb40fb811211dc3188fb51dbe03fc0cc88fa811311dc04486311f6a18f476f812d01fe066447740898022050c044847702b203ec09e8bd9134903ee00881430112312c096408988ee05644d185170112269409e86b30cc21adc35a826501f5056611b822b0659050e00881430a4a075a0a1c6730abe1cbc36686cf009208b41ef8ad4827b0634111801a802315c423b81771e8a06e4004801300220cb4098885f0c7a3742098c18d0446050a08ac21b02b1022654585251161017602e86610d3611dc006808906820d1401d8115130202fc3c6812c807715c424180e90e160024009801107b200ea08ac05d01120d141a086610d3611dc0bc81150d5e251c00c88f2822b022402e834506821ad423b800d18ce15343c38265084604c400a40fb8846069a044c05d0d6a1adc33086b308ee157c006817b0a9a15442a9854f0ae21abc31a808904ca04b401087911156031c01980fb06ce0dcc100895704760b541b1825d0cd903ee31a88ab0a52008438986730112074c09e87ed0f922f6c5dd863b12e223ac034833f054a069415a822312f203ec08a81ce834b1c4c1cd8073063207f4047413d9446218c3084089827a005c13c405d80ba0b4c10081a5011203a43858bf702ba1232044c0890402069400686b50d6e198435984770c6a1e34132812d08461c4c0d387910525069e2888525002a153460c832c8113080402e81a50cc211dc654854d0aa2153c04441a5801a198423b817b0ae218d40d78175115626043c3812d0e260d4202ec2010cc211dc006805d02f615c431a82a5035e1c5c0ba88ab13021e1c1a8812c82eb1e44166405d8d6e1acc34d800d00ba0aa42cc8265034a1e1c05f405d8d6e1acc211805d02ea0696034825082eb1ad43308477001a04c400a854d026f10cc6814131801a144429c854318ea02a409685e10e5d02fe47f801912a50176006805d045e04b4054c78d04f1017621182010d6a1acc23b800d00d208d4130805d011e04dc18380bf015231d40988489034a0922098c00d0d6a11dc00a8511026205d4167812d1f6a1cba09bc0e901c204dc0e88c668333142c12a801b0566161c0d387b482f70a64654412b846e08ac7a2408b8436006a044c2d3001a26043c380330436070415a86ff003609dc04580890d6a108c24681d9025600520bac0150352120c0bd855318cd03564f480d513b503fe12a86f3046e08ac0dc81708157069405540ed801a260206bc4ad0a62088c0c680ff0dd503063c3812d0123110c12640238092019445580ed0182008c4be863f01ae0244094cbdb03ad02464b880490e5e147c09489791302024410f40d7804625f403282ac804708cc0328023018203b4024872f0c62035a011c8ab0a2201d4294851f08ba075c4bc840b0045054602484a880cb01944c080c102a205d20bcc787025905d63c7878704aa04b400d82b3034e07040c681eb0936128424a840d011e32a4153861e82a30194173815105f6075c06080ed130205d44be863f0f0e2ea411b822b12f232a429c818d092a16aa0bac065024226020a8c0c101da120c076806513021e1c0968237045632a424a85650d8e07e40a840c181821994184806513021e1c11b40c18182019417382fb08ee03b42b8831081db019423440c1818208044be40c180ca260431f8f250f0e1e3c12a812d00360acc0c689790a2e14740eb897108860a2424d86dd0d910196006806503ae1c0c06087f912fa18fc0ba875f0f160f9c12a812d00363c94133851b12f1030603281d70e06003402485890aee3a5468083e7036e15bc3b080c1088613b44b84065801a148c0bc855f00ca25f459e800b00fe09040768dd880cb01940064179801a148c3fc817312f903b6067821281b7036c076886482c3028c562415984b20aca001c4b1000505167ba82ef09c9000e0818002822303440f8816102b20d8a075c929053e1d8201cc2d1007101de041829b003610440c6840c80c303ac06c8864807302cc65440338f0e1b843718077003604b4019897102f22eec0eb40338f0e1b843718077003604b41318265056a05e40eb878f0e9a126c0bf88ab0a5201cc0478145195206642b6824b00720184339803312f2011425386ab07ba17fc4be86330ba22b52019c65709361b9c37085370a1216ac22482fb0bfe36ac00280330ece)))) (q (q (ReplayFast.packedGroup 6 0x1a00ec00d13b5001e0d88013003a001c4c08705040e02ea004c2890936066c0b381d5012e0114131817b0786091423e40078362001c45580130012075c0268057831a035c25685310592013c0bd82370ae202ac2da812f02cd013e1158263027901360d88007115618fc023c9790e2a357a022c283046205ea01ac08b056208dc11582690069008615781d504060c140bb8020806b07ac010c24502f500262b680c70c7e2ea44bc818d12da21f40108971093614dc2d58143001100860c682230a52013406587c9101a048c21281fb01ee100c096850f003f1bd409e40098c7e25b443e800912e22f6c38980c08013007c065848f0f9200540d58210800f06c4009801d00421c2c0748483006a139c003814d0919001e0d88483026603a44c7800712820744159839b00360abc38584e7094a299459380e502de06740be81ed02920aac1db81ef0e660b2c15385b908ce00242e18076806b06c4009801d004200d438580e90906159401d822b0286098c022821b035e00dc246808b0566041408e85870b220642022c263008a126c0158282808b25e44b8840d060600fe04180f4806b03a4385816f0212064c09889410aca06e411581d9027900860eb81b10c7e008401a818d0a7216ac2da8423092a099407d402183ae06c431f8021006b2ea44bc402b811a07c2010c1b1002600740c68539004225041698341173239bc7648c25172609a411380350081008629c818d0e9a004c0e8813d056208dc633846d01be321200ec0ed124e079c31f837b02b2174400e88ab018a029c17881d70fca28d466785f502e619cc1ee80330a2201d428f849b12f2063406b802b002a0b240cb8571009e32a200ec9270ba20dec0f380490c7e007401081d70906011c05e82f10fbe1f9451a8ccf0bea05cc1ee80330e9e138c01584a512f201142e087e30a3a21ec161803e808f00840eb8483124e0dec00e85d103ce18fc27283dd0bea00cc41d80570fd225e402280511496116401fc941022a25c2010c92706f6007431f8ba9023e25e44b8818d0a7202c200ec1190e9a249c43e82fb0ae215942418ca90456098c09e8979003a250410d802101160acc21182af0b0e080c0c84021852204aa009c01311d6008445080ad11ca00fc06140138042004c01181d7007a00fc3c8893b015a00a201fc2ef019203bc385817d033206040ff8ce9087a16540dd81c3052a03e417f81ea807b06cc0a24029847222fa011c4bb002e08e40ba4013836218fc01088ab002606cc17a8213105e0e8449380a703ad004e01081b11302011c49380c90026075c17780ef0e1605f40578199030207fc67485950376070c14a8022802722ac31f805f007a078401f8971093601b406485b700660abc0ea8ce90406018406c8029047a10b4009807b031100fe455863f007e01b60dd81c3011e099403c403f807a078431f805f115603240198ce900c20b5c13f834903f604b40368227031a04f401f85b7046e1254009403d915614a401e8971093602dc0dd81c30406023c13286c91896110a05bc03d12e2126c31f805f1156169429b89790e2a2f6a01ec63f00be22ac29483df17762f4409680bd007a06ec0e1808f00f32f6c38a871712f225040c68277056100f6064813b030e00cc01e807903fe219416c814f016e09cc04782770452138202fc8ab0a521abc176817b0456098c09e805e808f008445581b10c7e029c0eb8047015f0bbc144849b087a06ec0e185ab011e07541328283061207aa023c2ad12e1008e07c80468043008c0108067801a23fa010c023027200840c281d7001a24ec03385430936169400a80af055e06da033c1b1001a26b429280c901c218fc09c8bbb025a069c09d8187007a01e4033813f0a722f644ed413f828e0d0409f41a7815e2f64115813d13b506161778f750906263c0d2893b028b084c1d040218362008c006806b13a2047c4d68543093600844ed851702e501de12a822b00ed01ae24181451eea0bbc09c82890bd616d40d382a107fe0abc0ea80d100d60612088c39f02120be2027c26303d5008e3c8802280530864088402391d604e40d88023124e0384064819903ae013c2a1849b0052169400a894102860abc0e881ea809f0384475804f12e104fe2da813f031a323a0aac7151df1013e292863f0b522504027805f97b225e2014c341043600dc14383070202072a011c1390046104c2a1849b00be169417781d6804704e4475874d12e2008c0eb82ef1eea120c0aa84e50b6a17ac0ac83ff055e075400484f90406098c0bb86c480471d340148bbb02aa008a0d8c1b112f9063e171806300e60c2c0c741f983f2080c0f8c2af02fd045624d85430436086412c8115056a099413182af03aa0f0c6ff41098212035a0ecc69b00320a6a0d3c2ef09063dd40d3415f8b6a06f40af411185c204420e9c73f1d0106460c885a483a31a6c00c812c833303bc0d282ef040a10f40cc41cf8a620634164844e838309dc19a41b784c60a0a023c08f0406011a0d7c70b137506a626983f90e4e38f20b2c539055e3db20adc119019a0b5c16c829702b6005c0eb86f70dd205942c48577040e3a4c004416582b6033416982d5002e075c3c8879502ca05b62b8816c82cb1bdc37886fb0f1a050c13186710566006c1048f5682b703340b280cd002e075c08c82d705b2) (ReplayFast.packedGroup 6 0x276056898080b7016c4a0409987fa004c11b80a302c2115c2a4815704ce1572004c0f1001100ee023817b048a00ea004c0dd001100060d480008007000c000409786420002049c135000101be0378000811f0484000408d856e0002045c1c9000102260a08000810b0684000408382060002040c1db000101fe106800080f707a4000407782360002039c25f000101c60df800080db083c000406b842a0002034c1690001016e02d800080cf0204000406584860002031c16b0001014e029800080c303f4000405f8482000202bc2810001015603f80008017002c000405182260002027cc170001013613580008093077400040479dba0002022c7f9000100fe0b18000807b2d94000403b9332000201cc651000100de1f98000806b0fd4000403187f20002017c607000100ae30680008053183c00040278bba0002012c5db0001008e10080008043194c00040178e02000200ac3ef0001004e3838000802309f400040078002076c38380ef019233a2000c00700021e1c09b8000801302e443240078f1600060008795000e002400081b105ba07d44938013009218cc0088ec11155004616e892703ea2ac40d9823300222504012821b09de005c01081d70e060052010c343002618cc0248513019e206c0a98a3f12e2018c32b809f005e095a00bc21b03ea06cc1098765007202cc00b401183ea004c16e8927156206cc189801103ae1c0c0fb81d30ebe162474a8263013e1b1c2518085143e0acc15882230b590046319810a8013004400488ea80230044003800103621e5416e8151124d004600480108037084c3b087630166068a00bc2630566006c13485ac802b1d7c74a82630566006c134843e802300444558007002a0b740034015836218fc0d98001124e079c08581d70e06005c339801506ce082c03280510fca3c943af8a350a3614ac74a8ae912f225c413181f307ba12b464e8d82802f00541b3820b00ca0ae44ab401583661c0c0754011800e00040d882dd042606cc00881d705d21c0c3b140118c7e148c09240098f2a0002003c7b70003002400b8001007a06cc01381b3048e0874136807b0041000600b8009000e08cc00080ad0022008c49d89531f06056c01480310e160464034802b069e063406b8531021e3ea405c81170142027400a402b8e16086c175834e802300040118017000e06c4015843d09360044171402b8e2e09ea000c00915a6001c01b8035002e044424181b10046254c000802b011626b40308b20806f005c24180070e160d14074874b1f82139c0a3803b0846164411582910562006c36e82a71cf60fa40ae824e806b005c00381b1004600ac01a813100da01040964035935a18f40bc40238f220022010c05503aa00844424017801a00240eb801700f206c4003800900461e4429c818d005601b401a8265025a023c0208164806b07143f04023806a008a017c69b005d008e01181d6806b075c01a80010f2200ac0aa89ac806b31d43c889db0a2e0a3c015c0d30a86126c00884708053086c0144009801203b2010c47b090607940af4009806a001c0108069001206c401b88ab1562015c0158046806f1c2c003823309062a5c0748ef51eee0c343a580e51f8200ec0278070806b001c0108069001206c40d280ef090614c421e810d031622aa010c0090362001c4938049004200d44558ab100ae00ac6af8978806b00242418007006a063c4b840358362249c0038ab1005600cc0048483082600d420a8978806b063402781e3039d00ae31886330c7a04b404c8970805308840e040218012249c02481b1004222ac05780b512e1008603580098042249c0eb800703622ac400489710cae126c17186c900e605dc122812d195218cc0ea8ba90b5614dc4bc4009846618f40148009115500a631e852517b22f1c012402183ae001c0d88ab1004225c424d865705c61b240bb824504ca04b4654863303aa029c0bf88aa8043012477c4013825a09d2004cbdb03f61c5c1458940800f001c0338ec3000f00ac026800700ee004c01b803500ae276c0108263062e002402f4021805600a410d8020806b06cc01a4029836218fc00980070056013403b80370052056c179820712a6398c02b89da806b081c1d04021806a00ac03b800700260acc158803f055e00842b285eb0462059a01fc23704560a62004c43d0936002416481ad0b5500d613b8269011e128402281d5006900260ea80e3001100de3c880cd005100ae03b804d010600ac0068036805701dc041870b01d205bc173808900ee013404181d106261c2c074816f090606c411f806d13b600fc10181bd055e00ac164801500be103468186c10606095434f403f8d8e1b1424d8495081a13e401f8d02811306cc12381cd074100de074870b0906254c10d8037137612340808092810706c431f804d00ee120c006893b0106254c08489db0112022e006826304ca0c5c21189ad02da0a22044c0611e49020e0d8863f090607445e38061801a01b44ed851d135a126c015806080f7086410583a08077159401d4077800e075c00b807700f31e44014407783ae013400680d500da14e40c6869b04ca04b405f8c2502fe0102036c04f0a720634111813d0dea08dc284823f0112041c172406183d60046008823f03aa16aa02fc9ad03661c1410387610ec615cc093404d8f22)) (q (ReplayFast.packedGroup 5 0x1e340128041002200743c880008023000c29c822308310006493898100021edc008400188d20024002800100320132008c8eb000e008c04740098016001c38980090022004c00687950a46067a009c00b000e1edc009878d002a0096001802303f201da00ac79117760292009c007001200443db80248023000c01080d3009a0d0c034826f07a9002600580070046002400b8067001a1e542918927008a157c3b0801b06ce033c5dd805f12e2004404b4009802a1edc05480270026217401181d100520022009c7b70026009a014c49b00721b0a004c00b000601043c88008804f001c012c023124e03b404788ea802300e400840158002008c01080d3009a1edc00a801981e6014200ac0030016021402c802d032a094a003c1d70003000400680068027003478c400980320292003c00b000201bc0208007001202943c68131009500263c8800780020034005800100de01044b8898100021e1c098805512f100063ca800b00021c4c3c78981008a3a5401284ed00d500063ca878f11d6260401a80008007001c0138002800f000c0098079002a002416d8013000e26b40fd800a8013000c004802780ba0892004c013002a025400440158f22000a009c7950005002603888be800f020400a8053087a022c03680091aa200ea001c00b0e2622ac00388eb0c7604a400588eb0c761c4c455807b000226043c7806f006d0006011806700b601140e9821b1d2a00040128003005200f2003c00b000e008c455804d00260f740eb802705c62eec1634027818e008c3c78aa91302209400b82dd02961fa44938b8512ad004e0058085004201ec009804900e6013c020897102f6024c4c0878f0262071a003c00b0e2622ac01589810f1e00cc01388eb0c7604a400588eb0e2622ac037800700ea31fc0324027804601ec0108085009a034c01782e3009e009c23a86c5007e077c13280d104e100be009802300f60084042804d0092013c013802f0062011c06d86f30df2025c051809902ae07542ae401f80160084011804d01a60144362846b0086007c0438253086e128a03dc78d01cd00d600580210026008c028804d010a034c0248035011a1b142518087008501c604e893a80cb24ac0568970806f01d4397401f806e002a00ec9ad00aa276a00cc00b00321a6c02a801d031a088c29c801f0a09015622c800a804f009c038802e806f0aa4021402b80ce005c00d40298dd20b7c041802a802300dc044802880170044006801101520194005805480cb04b4011809080ab01ec3718055025a019407f407b84aa01540968170802300443db8795124e01fc0ac836700f500fe01f84750369) (q (ReplayFast.packedGroup 2 0x1e1c0128971000b001463f40038002002402b804d07aa000c031800a8013018400140078e26002a002c525000d000600580070002005c0068795124e148c004800f000a085c008850711d500460338017003607d40068021009a02140698051011a2bfc362809b003e099403e82c08003002c00087950012) (ReplayFast.packedGroup 1 0x81830002000c003800911fe002c3c68025000a0292005c795000100263c880018002002416e89808013000c47580070f1e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2480013 : (runProg 6 (evenMask 217) (s2480013,get4 s2480013 0) p2480013).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1.H3 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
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
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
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
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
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
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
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
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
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
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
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
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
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
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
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
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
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
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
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
  have Z2806 := (m.sepC 54 (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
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
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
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
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3215 := (m.upC 62 0 [63, 60, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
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
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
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
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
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
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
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
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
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
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h22 h28 h58 h60 h64 h96 h120 h188
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2480013 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3619,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z905,Z1763,Z2586⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z3914,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1121,(R u37 (R u7 Z1971 7) 37),Z2784⟩,⟨⟨Z522,Z3998,Z522,Z522⟩,Z1329,Z2213,(R u121 Z2977 121)⟩,⟨⟨Z697,(R Z4077 u96 96),Z697,Z697⟩,Z1533,Z2368,(R Z3261 u128 128)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3712,(R u1 Z45 1),(R u1 Z45 1)⟩,Z948,Z1839,Z2624⟩,⟨⟨(R u71 Z367 71),Z3940,(R u71 Z367 71),(R u71 Z367 71)⟩,(R u71 Z1167 71),(R u120 Z2057 120),(R u120 Z2834 120)⟩,⟨⟨(R Z569 u28 28),(R Z4016 u22 22),(R Z569 u28 28),(R Z569 u28 28)⟩,Z1368,Z2234,(R u121 Z3037 121)⟩,⟨⟨(R u71 Z746 71),Z4104,(R u71 Z746 71),(R u71 Z746 71)⟩,Z1559,Z2414,Z3328⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3789,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z997,Z1866,Z2663⟩,⟨⟨Z447,Z3959,Z447,Z447⟩,Z1235,Z2132,(R u120 Z2904 120)⟩,⟨⟨Z595,(R Z4035 u96 96),Z595,Z595⟩,Z1423,Z2264,(R u121 Z3138 121)⟩,⟨⟨Z797,Z4128,Z797,Z797⟩,Z1608,Z2474,Z3424⟩⟩,⟨⟨⟨Z186,Z3868,Z186,Z186⟩,Z1054,(R u37 Z1908 37),(R u101 Z2729 101)⟩,⟨⟨Z478,Z3979,Z478,Z478⟩,(R u121 Z1279 121),Z2163,(R u121 Z2930 121)⟩,⟨⟨(R Z647 u69 69),Z4057,(R Z647 u69 69),(R Z647 u69 69)⟩,Z1497,Z2335,(R Z3206 u128 128)⟩,⟨⟨Z864,Z4148,Z864,Z864⟩,Z1728,(R u121 Z2529 121),Z3564⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3645,(R u65 Z23 65),(R u65 Z23 65)⟩,Z909,Z1791,Z2590⟩,⟨⟨(R u71 Z327 71),Z3921,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1126,(R u101 (R u71 Z1997 71) 101),(R u120 Z2791 120)⟩,⟨⟨Z529,(R (R Z4002 u22 22) u96 96),Z529,Z529⟩,Z1336,Z2219,(R u121 Z2981 121)⟩,⟨⟨Z702,Z4085,Z702,Z702⟩,Z1543,Z2372,(R u64 Z3268 64)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3718,(R u65 Z66 65),(R u65 Z66 65)⟩,Z961,Z1844,Z2643⟩,⟨⟨Z386,Z3944,Z386,Z386⟩,(R u71 Z1174 71),(R u57 Z2070 57),(R u120 Z2841 120)⟩,⟨⟨Z573,Z4021,Z573,Z573⟩,Z1378,(R u60 Z2239 60),(R u121 Z3041 121)⟩,⟨⟨Z754,Z4108,Z754,Z754⟩,Z1590,Z2424,Z3337⟩⟩,⟨⟨⟨Z155,Z3818,Z155,Z155⟩,Z1004,Z1870,Z2677⟩,⟨⟨Z454,Z3963,Z454,Z454⟩,(R u57 Z1245 57),(R Z2142 u58 58),(R (R u120 Z2910 120) u128 128)⟩,⟨⟨Z599,Z4041,Z599,Z599⟩,(R (R Z1445 u96 96) u124 124),(R Z2274 u124 124),(R u121 Z3149 121)⟩,⟨⟨(R Z807 u96 96),Z4132,(R Z807 u96 96),(R Z807 u96 96)⟩,(R u64 Z1622 64),(R Z2485 u128 128),Z3433⟩⟩,⟨⟨⟨Z192,Z3881,Z192,Z192⟩,Z1067,(R u37 Z1915 37),(R u101 Z2738 101)⟩,⟨⟨Z482,Z3983,Z482,Z482⟩,(R (R Z1310 u28 28) u58 58),Z2167,(R u121 Z2934 121)⟩,⟨⟨Z675,Z4063,Z675,Z675⟩,Z1501,Z2342,(R Z3210 u128 128)⟩,⟨⟨Z880,Z4156,Z880,Z880⟩,Z1749,Z2544,Z3570⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3660,(R u65 Z32 65),(R u65 Z32 65)⟩,Z913,Z1817,Z2594⟩,⟨⟨Z334,Z3925,Z334,Z334⟩,(R u7 Z1137 7),Z2048,(R u120 Z2795 120)⟩,⟨⟨Z540,(R Z4006 u22 22),Z540,Z540⟩,Z1340,Z2223,(R u60 (R u57 Z3000 57) 60)⟩,⟨⟨(R u7 Z716 7),Z4090,(R u7 Z716 7),(R u7 Z716 7)⟩,(R Z1547 u96 96),Z2377,(R u64 (R u60 Z3277 60) 64)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3763,(R u65 Z70 65),(R u65 Z70 65)⟩,Z969,Z1851,Z2647⟩,⟨⟨(R u65 Z418 65),Z3948,(R u65 Z418 65),(R u65 Z418 65)⟩,Z1209,(R u121 Z2100 121),Z2858⟩,⟨⟨Z581,Z4025,Z581,Z581⟩,Z1385,Z2250,Z3105⟩,⟨⟨Z771,Z4114,Z771,Z771⟩,Z1595,Z2434,Z3353⟩⟩,⟨⟨⟨Z163,Z3830,Z163,Z163⟩,Z1018,(R u101 Z1891 101),(R u120 Z2685 120)⟩,⟨⟨Z460,Z3968,Z460,Z460⟩,(R u57 Z1253 57),Z2147,(R u57 Z2922 57)⟩,⟨⟨Z628,Z4045,Z628,Z628⟩,Z1470,(R u101 Z2310 101),(R u64 Z3173 64)⟩,⟨⟨(R u65 Z843 65),Z4138,(R u65 Z843 65),(R u65 Z843 65)⟩,(R u37 (R u1 Z1677 1) 37),(R u57 Z2490 57),Z3452⟩⟩,⟨⟨⟨Z285,(R Z3901 u22 22),Z285,Z285⟩,(R Z1075 u69 69),(R u101 Z1936 101),Z2748⟩,⟨⟨Z486,Z3988,Z486,Z486⟩,(R (R Z1314 u28 28) u58 58),Z2174,(R u121 Z2938 121)⟩,⟨⟨Z682,(R Z4067 u96 96),Z682,Z682⟩,Z1507,Z2356,Z3252⟩,⟨⟨Z894,Z4167,Z894,Z894⟩,Z1753,(R Z2562 u58 58),Z3578⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3670,(R u1 Z37 1),(R u1 Z37 1)⟩,Z917,Z1822,Z2616⟩,⟨⟨(R u71 Z363 71),Z3935,(R u71 Z363 71),(R u71 Z363 71)⟩,(R u71 Z1158 71),(R u120 Z2053 120),Z2799⟩,⟨⟨Z546,(R Z4010 u22 22),Z546,Z546⟩,(R Z1363 u28 28),Z2227,(R u57 Z3013 57)⟩,⟨⟨(R u71 Z739 71),Z4100,(R u71 Z739 71),(R u71 Z739 71)⟩,(R Z1552 u96 96),Z2382,Z3321⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3782,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R Z992 u28 28),Z1858,(R u60 Z2655 60)⟩,⟨⟨(R u65 Z431 65),Z3953,(R u65 Z431 65),(R u65 Z431 65)⟩,(R u120 Z1221 120),Z2112,(R u120 Z2891 120)⟩,⟨⟨Z588,Z4029,Z588,Z588⟩,Z1391,Z2256,(R u57 Z3124 57)⟩,⟨⟨Z785,Z4118,Z785,Z785⟩,(R Z1601 u96 96),Z2465,Z3384⟩⟩,⟨⟨⟨Z181,Z3841,Z181,Z181⟩,Z1022,(R u101 Z1899 101),(R Z2697 u124 124)⟩,⟨⟨Z472,Z3973,Z472,Z472⟩,(R u121 Z1271 121),Z2159,(R u57 Z2926 57)⟩,⟨⟨Z635,Z4052,Z635,Z635⟩,Z1489,(R u101 Z2317 101),Z3202⟩,⟨⟨(R u65 Z853 65),Z4142,(R u65 Z853 65),(R u65 Z853 65)⟩,(R u101 (R u65 Z1703 65) 101),(R u121 Z2516 121),Z3509⟩⟩,⟨⟨⟨Z290,Z3906,Z290,Z290⟩,Z1108,(R u101 Z1940 101),(R (R Z2777 u22 22) u56 56)⟩,⟨⟨Z496,Z3992,Z496,Z496⟩,Z1325,Z2194,(R u121 Z2942 121)⟩,⟨⟨Z686,(R Z4071 u96 96),Z686,Z686⟩,Z1516,Z2362,Z3257⟩,⟨Z901,Z1758,Z2573,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3620,(R u65 Z19 65),(R u65 Z19 65)⟩,Z906,Z1765,Z2587⟩,⟨⟨(R u71 Z319 71),Z3916,(R u71 Z319 71),(R u71 Z319 71)⟩,Z1123,(R u37 (R u7 Z1973 7) 37),Z2786⟩,⟨⟨Z523,(R Z3999 u22 22),Z523,Z523⟩,Z1330,Z2214,(R u121 Z2978 121)⟩,⟨⟨Z699,(R Z4078 u96 96),Z699,Z699⟩,Z1534,Z2369,(R Z3262 u128 128)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3713,(R u65 Z63 65),(R u65 Z63 65)⟩,Z950,Z1840,Z2626⟩,⟨⟨(R u71 Z368 71),(R Z3941 u22 22),(R u71 Z368 71),(R u71 Z368 71)⟩,(R u71 Z1169 71),Z2059,(R u120 Z2836 120)⟩,⟨⟨(R Z570 u28 28),Z4017,(R Z570 u28 28),(R Z570 u28 28)⟩,Z1372,(R u60 Z2235 60),(R u121 Z3038 121)⟩,⟨⟨(R u71 Z748 71),Z4105,(R u71 Z748 71),(R u71 Z748 71)⟩,Z1560,Z2415,Z3331⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3792,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z999,Z1867,(R u60 Z2667 60)⟩,⟨⟨Z450,Z3960,Z450,Z450⟩,(R u57 Z1239 57),(R Z2138 u58 58),(R (R u120 Z2906 120) u128 128)⟩,⟨⟨Z596,Z4037,Z596,Z596⟩,Z1428,Z2267,(R u121 Z3142 121)⟩,⟨⟨Z799,Z4129,Z799,Z799⟩,(R u64 Z1610 64),Z2479,Z3425⟩⟩,⟨⟨⟨Z187,Z3874,Z187,Z187⟩,Z1056,(R u37 Z1910 37),(R u101 Z2732 101)⟩,⟨⟨Z479,(R Z3980 u22 22),Z479,Z479⟩,(R u121 Z1280 121),Z2164,(R u121 Z2931 121)⟩,⟨⟨(R Z649 u69 69),Z4058,(R Z649 u69 69),(R Z649 u69 69)⟩,Z1498,Z2336,(R Z3207 u128 128)⟩,⟨⟨Z868,Z4151,Z868,Z868⟩,Z1729,(R u121 Z2532 121),Z3566⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3651,(R u65 Z25 65),(R u65 Z25 65)⟩,Z910,Z1799,Z2591⟩,⟨⟨(R u71 Z328 71),Z3922,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1127,(R u101 (R u71 Z1999 71) 101),(R u120 Z2792 120)⟩,⟨⟨Z531,(R Z4003 u22 22),Z531,Z531⟩,Z1337,Z2220,(R u121 Z2982 121)⟩,⟨⟨Z703,Z4086,Z703,Z703⟩,Z1544,Z2373,(R u64 (R u60 Z3270 60) 64)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3722,(R u65 Z67 65),(R u65 Z67 65)⟩,Z964,Z1845,Z2644⟩,⟨⟨Z387,(R Z3945 u96 96),Z387,Z387⟩,(R u71 Z1175 71),(R u57 Z2074 57),Z2843⟩,⟨⟨Z576,Z4022,Z576,Z576⟩,Z1379,(R u60 Z2240 60),(R u64 (R u60 Z3058 60) 64)⟩,⟨⟨Z758,Z4109,Z758,Z758⟩,Z1591,Z2427,Z3339⟩⟩,⟨⟨⟨Z158,Z3821,Z158,Z158⟩,Z1005,(R u37 (R Z1888 u5 5) 37),(R u120 Z2679 120)⟩,⟨⟨Z455,Z3964,Z455,Z455⟩,(R u57 Z1248 57),(R Z2143 u58 58),(R (R u120 Z2911 120) u128 128)⟩,⟨⟨Z602,Z4042,Z602,Z602⟩,(R (R Z1446 u96 96) u124 124),(R Z2275 u124 124),(R u121 Z3150 121)⟩,⟨⟨(R Z809 u96 96),Z4133,(R Z809 u96 96),(R Z809 u96 96)⟩,(R Z1627 u28 28),(R Z2486 u128 128),Z3434⟩⟩,⟨⟨⟨Z247,Z3896,Z247,Z247⟩,(R Z1070 u69 69),(R u101 Z1932 101),(R u101 Z2742 101)⟩,⟨⟨Z483,(R Z3984 u96 96),Z483,Z483⟩,(R (R Z1311 u28 28) u58 58),Z2168,(R u121 Z2935 121)⟩,⟨⟨Z678,Z4064,Z678,Z678⟩,Z1503,Z2347,Z3211⟩,⟨⟨Z884,Z4157,Z884,Z884⟩,Z1750,Z2548,Z3572⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3663,(R u65 Z33 65),(R u65 Z33 65)⟩,Z914,Z1818,Z2597⟩,⟨⟨(R u7 Z335 7),Z3926,(R u7 Z335 7),(R u7 Z335 7)⟩,(R u7 Z1139 7),(R u120 Z2049 120),Z2796⟩,⟨⟨Z541,(R Z4007 u22 22),Z541,Z541⟩,Z1341,Z2224,(R u60 (R u57 Z3001 57) 60)⟩,⟨⟨(R u7 Z722 7),Z4092,(R u7 Z722 7),(R u7 Z722 7)⟩,(R Z1548 u96 96),Z2378,(R u64 Z3280 64)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3775,(R u65 Z71 65),(R u65 Z71 65)⟩,Z970,Z1852,(R u60 Z2649 60)⟩,⟨⟨(R u65 Z421 65),Z3949,(R u65 Z421 65),(R u65 Z421 65)⟩,(R u120 Z1212 120),(R u121 Z2102 121),(R u120 Z2886 120)⟩,⟨⟨Z583,Z4026,Z583,Z583⟩,Z1388,Z2251,(R u57 Z3112 57)⟩,⟨⟨Z774,Z4115,Z774,Z774⟩,Z1597,Z2435,Z3359⟩⟩,⟨⟨⟨Z164,Z3833,Z164,Z164⟩,Z1019,(R u101 Z1892 101),(R u120 Z2686 120)⟩,⟨⟨Z467,Z3970,Z467,Z467⟩,(R u121 Z1265 121),Z2148,(R u57 Z2923 57)⟩,⟨⟨Z629,Z4048,Z629,Z629⟩,Z1475,(R u101 Z2311 101),(R Z3183 u58 58)⟩,⟨⟨(R u65 Z845 65),Z4139,(R u65 Z845 65),(R u65 Z845 65)⟩,(R u37 (R u1 Z1678 1) 37),(R u57 Z2493 57),Z3456⟩⟩,⟨⟨⟨Z287,(R Z3902 u22 22),Z287,Z287⟩,Z1103,(R u101 Z1937 101),Z2753⟩,⟨⟨Z487,Z3989,Z487,Z487⟩,Z1315,Z2179,(R u121 Z2939 121)⟩,⟨⟨Z683,(R Z4068 u96 96),Z683,Z683⟩,Z1510,Z2358,Z3253⟩,⟨Z895,Z1754,(R Z2563 u58 58),Z3579⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3707,(R u1 Z38 1),(R u1 Z38 1)⟩,Z926,Z1828,Z2618⟩,⟨⟨(R u71 Z364 71),Z3936,(R u71 Z364 71),(R u71 Z364 71)⟩,(R u71 Z1161 71),(R u120 Z2054 120),Z2806⟩,⟨⟨Z550,(R Z4011 u22 22),Z550,Z550⟩,(R Z1364 u28 28),(R u60 Z2229 60),(R u57 Z3014 57)⟩,⟨⟨(R u71 Z740 71),Z4101,(R u71 Z740 71),(R u71 Z740 71)⟩,Z1553,Z2409,Z3322⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3783,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R Z994 u28 28),Z1859,(R u60 Z2656 60)⟩,⟨⟨Z436,Z3954,Z436,Z436⟩,(R u120 Z1224 120),Z2117,(R u120 Z2892 120)⟩,⟨⟨Z591,Z4032,Z591,Z591⟩,Z1392,Z2258,(R u121 Z3132 121)⟩,⟨⟨Z788,Z4119,Z788,Z788⟩,(R Z1602 u96 96),Z2466,Z3385⟩⟩,⟨⟨⟨Z183,Z3854,Z183,Z183⟩,Z1038,(R u101 Z1901 101),Z2700⟩,⟨⟨Z473,Z3974,Z473,Z473⟩,(R u121 Z1274 121),Z2160,(R u57 Z2927 57)⟩,⟨⟨Z637,Z4053,Z637,Z637⟩,Z1494,(R u101 Z2320 101),Z3203⟩,⟨⟨(R u65 Z854 65),Z4145,(R u65 Z854 65),(R u65 Z854 65)⟩,(R u101 (R u65 Z1704 65) 101),(R u121 Z2519 121),Z3512⟩⟩,⟨⟨⟨Z293,Z3908,Z293,Z293⟩,Z1109,(R u101 Z1941 101),(R u120 Z2780 120)⟩,⟨⟨Z503,Z3993,Z503,Z503⟩,Z1326,Z2197,(R u121 Z2943 121)⟩,⟨⟨Z688,(R Z4072 u96 96),Z688,Z688⟩,Z1519,Z2365,(R Z3258 u128 128)⟩,⟨Z902,Z1759,Z2577,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3641,(R u65 Z21 65),(R u65 Z21 65)⟩,Z907,Z1773,Z2588⟩,⟨⟨(R u71 Z320 71),Z3919,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1124,(R u37 (R u7 Z1974 7) 37),Z2788⟩,⟨⟨Z525,(R Z4000 u22 22),Z525,Z525⟩,Z1331,Z2217,(R u121 Z2979 121)⟩,⟨⟨Z700,Z4080,Z700,Z700⟩,Z1535,Z2370,Z3263⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3715,(R u65 Z64 65),(R u65 Z64 65)⟩,Z952,Z1842,Z2641⟩,⟨⟨(R u71 Z369 71),Z3942,(R u71 Z369 71),(R u71 Z369 71)⟩,(R u71 Z1171 71),Z2064,(R u120 Z2837 120)⟩,⟨⟨(R Z571 u28 28),Z4018,(R Z571 u28 28),(R Z571 u28 28)⟩,Z1373,(R u60 Z2237 60),(R u121 Z3039 121)⟩,⟨⟨(R u71 Z749 71),Z4106,(R u71 Z749 71),(R u71 Z749 71)⟩,Z1566,Z2418,Z3333⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3810,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1000,Z1868,(R u120 Z2674 120)⟩,⟨⟨Z452,(R Z3961 u22 22),Z452,Z452⟩,(R u57 Z1242 57),(R Z2140 u58 58),(R (R u120 Z2907 120) u128 128)⟩,⟨⟨Z597,Z4038,Z597,Z597⟩,Z1434,(R Z2270 u124 124),(R u121 Z3143 121)⟩,⟨⟨Z802,Z4130,Z802,Z802⟩,(R u64 Z1615 64),(R Z2482 u128 128),Z3427⟩⟩,⟨⟨⟨Z188,Z3875,Z188,Z188⟩,Z1058,(R u37 Z1911 37),(R u101 Z2734 101)⟩,⟨⟨Z480,Z3981,Z480,Z480⟩,Z1282,Z2165,(R u121 Z2932 121)⟩,⟨⟨(R Z651 u69 69),Z4059,(R Z651 u69 69),(R Z651 u69 69)⟩,Z1499,Z2340,(R Z3208 u128 128)⟩,⟨⟨Z873,Z4152,Z873,Z873⟩,Z1732,Z2537,Z3568⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3653,(R u65 Z26 65),(R u65 Z26 65)⟩,Z911,Z1813,Z2592⟩,⟨⟨(R u71 Z330 71),Z3923,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1128,(R u101 (R u71 Z2000 71) 101),(R u120 Z2793 120)⟩,⟨⟨Z535,(R Z4004 u22 22),Z535,Z535⟩,Z1338,Z2221,(R Z2998 u124 124)⟩,⟨⟨Z704,Z4088,Z704,Z704⟩,Z1545,Z2374,(R u64 (R u60 Z3271 60) 64)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3724,(R u65 Z68 65),(R u65 Z68 65)⟩,Z966,Z1846,Z2645⟩,⟨⟨(R u1 Z398 1),Z3946,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1177,(R u121 Z2093 121),Z2847⟩,⟨⟨Z577,Z4023,Z577,Z577⟩,Z1381,(R u60 Z2242 60),(R u64 (R u60 Z3069 60) 64)⟩,⟨⟨Z759,Z4112,Z759,Z759⟩,Z1592,Z2430,Z3341⟩⟩,⟨⟨⟨Z161,Z3823,Z161,Z161⟩,Z1007,(R u101 Z1889 101),(R u120 Z2680 120)⟩,⟨⟨Z456,(R Z3965 u96 96),Z456,Z456⟩,(R u57 Z1250 57),Z2144,(R u57 Z2920 57)⟩,⟨⟨Z605,Z4043,Z605,Z605⟩,Z1447,(R u101 Z2304 101),Z3158⟩,⟨⟨(R Z810 u96 96),Z4134,(R Z810 u96 96),(R Z810 u96 96)⟩,(R u37 (R u1 Z1666 1) 37),(R Z2487 u128 128),Z3437⟩⟩,⟨⟨⟨(R (R Z270 u5 5) u22 22),Z3898,(R (R Z270 u5 5) u22 22),(R (R Z270 u5 5) u22 22)⟩,(R Z1072 u69 69),(R u101 Z1933 101),(R u101 Z2745 101)⟩,⟨⟨Z484,Z3986,Z484,Z484⟩,(R (R Z1312 u28 28) u58 58),Z2169,(R u121 Z2936 121)⟩,⟨⟨Z679,(R Z4065 u96 96),Z679,Z679⟩,Z1504,Z2348,(R u64 Z3215 64)⟩,⟨⟨Z891,Z4160,Z891,Z891⟩,Z1751,Z2553,Z3574⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3665,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z915,Z1820,Z2604⟩,⟨⟨(R u7 Z340 7),Z3928,(R u7 Z340 7),(R u7 Z340 7)⟩,(R u7 Z1148 7),(R u120 Z2051 120),Z2797⟩,⟨⟨Z544,(R Z4008 u22 22),Z544,Z544⟩,Z1358,Z2225,(R u60 (R u57 Z3002 57) 60)⟩,⟨⟨(R u71 Z733 71),Z4094,(R u71 Z733 71),(R u71 Z733 71)⟩,(R Z1549 u96 96),Z2380,(R u64 (R u60 Z3283 60) 64)⟩⟩,⟨⟨⟨Z87,Z3776,Z87,Z87⟩,Z980,Z1855,Z2650⟩,⟨⟨(R u65 Z422 65),Z3951,(R u65 Z422 65),(R u65 Z422 65)⟩,(R u120 Z1215 120),(R u121 Z2106 121),(R u120 Z2888 120)⟩,⟨⟨Z584,Z4027,Z584,Z584⟩,Z1389,Z2253,(R u57 Z3118 57)⟩,⟨⟨Z775,Z4116,Z775,Z775⟩,Z1598,Z2462,Z3375⟩⟩,⟨⟨⟨Z178,Z3835,Z178,Z178⟩,Z1020,(R u101 Z1895 101),Z2689⟩,⟨⟨Z469,Z3971,Z469,Z469⟩,(R u121 Z1268 121),Z2150,(R u57 Z2924 57)⟩,⟨⟨Z631,Z4049,Z631,Z631⟩,Z1476,(R u101 Z2313 101),Z3193⟩,⟨⟨(R u65 Z847 65),Z4140,(R u65 Z847 65),(R u65 Z847 65)⟩,(R u101 (R u65 Z1692 65) 101),(R u57 Z2497 57),Z3458⟩⟩,⟨⟨⟨Z288,Z3904,Z288,Z288⟩,Z1104,(R u101 Z1938 101),Z2758⟩,⟨⟨Z491,Z3990,Z491,Z491⟩,Z1320,Z2191,(R u121 Z2940 121)⟩,⟨⟨Z684,(R Z4069 u96 96),Z684,Z684⟩,Z1512,Z2359,Z3254⟩,⟨Z897,Z1755,(R Z2565 u58 58),Z3589⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3708,(R u1 Z39 1),(R u1 Z39 1)⟩,Z945,Z1833,Z2619⟩,⟨⟨(R u71 Z365 71),Z3937,(R u71 Z365 71),(R u71 Z365 71)⟩,(R u71 Z1163 71),Z2055,(R Z2830 u56 56)⟩,⟨⟨Z555,(R Z4012 u22 22),Z555,Z555⟩,(R Z1365 u28 28),(R u60 Z2231 60),(R u57 Z3015 57)⟩,⟨⟨(R u71 Z742 71),Z4102,(R u71 Z742 71),(R u71 Z742 71)⟩,Z1554,Z2411,Z3324⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3784,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R Z995 u28 28),Z1864,(R u60 Z2661 60)⟩,⟨⟨Z440,Z3955,Z440,Z440⟩,(R u120 Z1227 120),Z2119,(R u120 Z2895 120)⟩,⟨⟨Z593,Z4033,Z593,Z593⟩,Z1393,Z2260,(R u121 Z3136 121)⟩,⟨⟨Z791,Z4120,Z791,Z791⟩,(R Z1603 u96 96),Z2468,Z3386⟩⟩,⟨⟨⟨Z184,Z3861,Z184,Z184⟩,Z1051,(R u101 (R Z1904 u69 69) 101),(R u37 Z2703 37)⟩,⟨⟨Z476,Z3975,Z476,Z476⟩,(R u121 Z1276 121),Z2161,(R u57 Z2928 57)⟩,⟨⟨Z644,Z4055,Z644,Z644⟩,Z1495,Z2325,Z3204⟩,⟨⟨(R u65 Z856 65),Z4146,(R u65 Z856 65),(R u65 Z856 65)⟩,Z1712,(R u121 Z2523 121),Z3515⟩⟩,⟨⟨⟨(R Z295 u69 69),(R Z3909 u96 96),(R Z295 u69 69),(R Z295 u69 69)⟩,Z1113,Z1957,(R u120 Z2781 120)⟩,⟨⟨Z512,Z3994,Z512,Z512⟩,Z1327,Z2201,(R u121 Z2944 121)⟩,⟨⟨Z690,(R Z4073 u96 96),Z690,Z690⟩,Z1531,Z2366,(R Z3259 u128 128)⟩,⟨Z903,Z1760,Z2583,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3644,(R u65 Z22 65),(R u65 Z22 65)⟩,Z908,Z1787,Z2589⟩,⟨⟨(R u71 Z321 71),Z3920,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1125,(R u101 (R u71 Z1988 71) 101),(R u120 Z2790 120)⟩,⟨⟨Z526,(R Z4001 u22 22),Z526,Z526⟩,Z1335,Z2218,(R u121 Z2980 121)⟩,⟨⟨Z701,Z4083,Z701,Z701⟩,Z1536,Z2371,(R u64 (R u60 Z3265 60) 64)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3716,(R u65 Z65 65),(R u65 Z65 65)⟩,Z958,Z1843,Z2642⟩,⟨⟨(R u71 Z370 71),Z3943,(R u71 Z370 71),(R u71 Z370 71)⟩,(R u71 Z1172 71),(R u57 Z2067 57),(R u120 Z2839 120)⟩,⟨⟨(R Z572 u28 28),(R Z4019 u96 96),(R Z572 u28 28),(R Z572 u28 28)⟩,Z1375,Z2238,(R u121 Z3040 121)⟩,⟨⟨(R u71 Z751 71),Z4107,(R u71 Z751 71),(R u71 Z751 71)⟩,Z1577,Z2420,Z3335⟩⟩,⟨⟨⟨Z141,Z3813,Z141,Z141⟩,Z1001,Z1869,Z2676⟩,⟨⟨Z453,Z3962,Z453,Z453⟩,(R u57 Z1244 57),(R Z2141 u58 58),(R (R u120 Z2909 120) u128 128)⟩,⟨⟨Z598,Z4040,Z598,Z598⟩,(R (R Z1442 u96 96) u124 124),(R Z2273 u124 124),(R u121 Z3144 121)⟩,⟨⟨(R Z805 u96 96),Z4131,(R Z805 u96 96),(R Z805 u96 96)⟩,(R u64 Z1616 64),(R Z2484 u128 128),Z3432⟩⟩,⟨⟨⟨Z190,Z3876,Z190,Z190⟩,Z1060,(R u37 Z1912 37),(R u101 Z2736 101)⟩,⟨⟨Z481,Z3982,Z481,Z481⟩,Z1288,Z2166,(R u121 Z2933 121)⟩,⟨⟨Z652,Z4060,Z652,Z652⟩,Z1500,Z2341,Z3209⟩,⟨⟨Z879,Z4153,Z879,Z879⟩,Z1734,Z2541,Z3569⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3656,(R u65 Z31 65),(R u65 Z31 65)⟩,Z912,Z1814,Z2593⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3924,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u7 Z1135 7),Z2011,(R u120 Z2794 120)⟩,⟨⟨Z538,(R Z4005 u22 22),Z538,Z538⟩,Z1339,Z2222,Z2999⟩,⟨⟨(R u7 Z713 7),Z4089,(R u7 Z713 7),(R u7 Z713 7)⟩,Z1546,Z2375,(R u64 (R u60 Z3276 60) 64)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3746,(R u65 Z69 65),(R u65 Z69 65)⟩,Z968,Z1849,Z2646⟩,⟨⟨(R u65 Z415 65),Z3947,(R u65 Z415 65),(R u65 Z415 65)⟩,Z1182,(R u121 Z2096 121),Z2850⟩,⟨⟨Z579,Z4024,Z579,Z579⟩,Z1384,(R u60 Z2243 60),(R (R u60 (R (R Z3076 u28 28) u58 58) 60) u188 188)⟩,⟨⟨Z770,Z4113,Z770,Z770⟩,Z1594,Z2432,Z3352⟩⟩,⟨⟨⟨Z162,Z3825,Z162,Z162⟩,Z1017,(R u101 Z1890 101),Z2683⟩,⟨⟨Z459,Z3967,Z459,Z459⟩,(R u57 Z1251 57),Z2145,(R u57 Z2921 57)⟩,⟨⟨Z626,Z4044,Z626,Z626⟩,Z1469,(R u101 Z2307 101),(R u64 Z3160 64)⟩,⟨⟨(R u65 Z840 65),Z4135,(R u65 Z840 65),(R u65 Z840 65)⟩,(R u37 (R u1 Z1672 1) 37),Z2488,Z3439⟩⟩,⟨⟨⟨Z284,Z3900,Z284,Z284⟩,(R Z1073 u69 69),(R u101 Z1934 101),(R u101 Z2746 101)⟩,⟨⟨Z485,Z3987,Z485,Z485⟩,(R Z1313 u58 58),Z2170,(R u121 Z2937 121)⟩,⟨⟨Z681,(R Z4066 u96 96),Z681,Z681⟩,Z1506,Z2353,Z3251⟩,⟨⟨Z892,Z4161,Z892,Z892⟩,Z1752,Z2557,Z3577⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3666,(R u1 Z36 1),(R u1 Z36 1)⟩,Z916,Z1821,Z2615⟩,⟨⟨(R u71 Z362 71),Z3930,(R u71 Z362 71),(R u71 Z362 71)⟩,(R u7 Z1149 7),Z2052,Z2798⟩,⟨⟨Z545,(R Z4009 u22 22),Z545,Z545⟩,(R Z1362 u28 28),(R u60 Z2226 60),(R u60 (R u57 Z3003 57) 60)⟩,⟨⟨(R u71 Z736 71),Z4099,(R u71 Z736 71),(R u71 Z736 71)⟩,(R Z1550 u96 96),Z2381,Z3319⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3780,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z989,Z1857,Z2651⟩,⟨⟨(R u65 Z424 65),Z3952,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1220,(R u121 Z2109 121),(R u120 Z2889 120)⟩,⟨⟨Z587,Z4028,Z587,Z587⟩,Z1390,Z2254,(R u57 Z3123 57)⟩,⟨⟨Z777,Z4117,Z777,Z777⟩,(R Z1600 u96 96),Z2463,Z3380⟩⟩,⟨⟨⟨Z179,Z3839,Z179,Z179⟩,Z1021,(R u101 Z1898 101),(R u120 Z2692 120)⟩,⟨⟨Z470,Z3972,Z470,Z470⟩,(R u121 Z1270 121),Z2157,(R u57 Z2925 57)⟩,⟨⟨Z632,(R Z4050 u96 96),Z632,Z632⟩,Z1487,(R u101 Z2316 101),Z3194⟩,⟨⟨(R u65 Z849 65),Z4141,(R u65 Z849 65),(R u65 Z849 65)⟩,(R u101 (R u65 Z1698 65) 101),(R u57 Z2503 57),Z3508⟩⟩,⟨⟨⟨Z289,Z3905,Z289,Z289⟩,Z1107,(R u101 Z1939 101),Z2770⟩,⟨⟨Z493,Z3991,Z493,Z493⟩,Z1322,Z2193,(R u121 Z2941 121)⟩,⟨⟨Z685,(R Z4070 u96 96),Z685,Z685⟩,Z1513,Z2361,Z3255⟩,⟨Z899,Z1756,(R Z2567 u58 58),Z3610⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3710,(R u1 Z43 1),(R u1 Z43 1)⟩,Z947,Z1834,Z2620⟩,⟨⟨(R u71 Z366 71),Z3938,(R u71 Z366 71),(R u71 Z366 71)⟩,(R u71 Z1165 71),(R u120 Z2056 120),(R u120 Z2833 120)⟩,⟨⟨(R Z567 u28 28),(R Z4015 u22 22),(R Z567 u28 28),(R Z567 u28 28)⟩,(R Z1366 u28 28),(R u60 Z2233 60),(R u121 Z3036 121)⟩,⟨⟨(R u71 Z745 71),Z4103,(R u71 Z745 71),(R u71 Z745 71)⟩,Z1558,Z2412,Z3327⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3786,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R Z996 u28 28),Z1865,(R u60 Z2662 60)⟩,⟨⟨Z444,Z3958,Z444,Z444⟩,(R Z1229 u96 96),Z2128,(R u120 Z2901 120)⟩,⟨⟨Z594,Z4034,Z594,Z594⟩,Z1422,Z2262,(R u121 Z3137 121)⟩,⟨⟨Z795,Z4121,Z795,Z795⟩,(R Z1604 u96 96),Z2472,Z3390⟩⟩,⟨⟨⟨Z185,Z3866,Z185,Z185⟩,Z1053,Z1905,(R u37 Z2712 37)⟩,⟨⟨Z477,Z3978,Z477,Z477⟩,(R u121 Z1277 121),Z2162,(R (R u57 Z2929 57) u58 58)⟩,⟨⟨(R Z646 u69 69),Z4056,(R Z646 u69 69),(R Z646 u69 69)⟩,Z1496,Z2329,(R Z3205 u128 128)⟩,⟨⟨Z859,Z4147,Z859,Z859⟩,Z1726,(R u121 Z2525 121),Z3563⟩⟩,⟨⟨⟨(R Z296 u69 69),(R Z3910 u96 96),(R Z296 u69 69),(R Z296 u69 69)⟩,Z1120,(R u37 (R u7 Z1962 7) 37),(R u120 Z2783 120)⟩,⟨⟨Z519,Z3997,Z519,Z519⟩,Z1328,Z2207,(R u121 Z2945 121)⟩,⟨⟨Z694,(R Z4074 u96 96),Z694,Z694⟩,Z1532,Z2367,(R Z3260 u128 128)⟩,⟨Z904,Z1761,Z2584,Z3616⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2480013 ok2480013)
