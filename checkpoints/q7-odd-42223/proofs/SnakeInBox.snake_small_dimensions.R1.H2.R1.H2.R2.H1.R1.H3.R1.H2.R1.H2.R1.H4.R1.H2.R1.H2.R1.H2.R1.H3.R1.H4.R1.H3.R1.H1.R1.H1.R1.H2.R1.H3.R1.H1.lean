import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1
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

theorem spliceBase {f : Nat → Bool} {depth n : Nat} {s base : Store4} (hb : Good4 f base) (hs : Good4 f s)
    {p : Prog} {a : List (Nat × Nat)}
    (ok : fits4 (runProg depth (evenMask n) (s, get4 s 0) p).1 a = true) :
    Good4 f (carry4 depth base a) := by
  have r := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).1
  induction a with
  | nil => exact hb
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

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s2438809 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 3178821) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 8264866511433774596240) (lf 139652204838996) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 8486466157489704943750) (lf 13134568226422340206628)) (node (node (lf 9961593105864873607174) (lf 3408249) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 127554490237064) (lf 132505178546321) (lf 13429788191944845393964)) (node (node (lf 99516339626117) (lf 126454038577176) (lf 99516339626117) (lf 99516339626117)) (lf 6863008549520194945170) (lf 6510288981) (lf 7986798647)) (node (node (lf 981886983952621714) (lf 139650191573046) (lf 981886983952621714) (lf 981886983952621714)) (lf 1564735) (lf 121510330736797) (lf 3252619))) (node (node (node (lf 78582687194285503361908741) (lf 3457357) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (node (lf 29140078338083) (lf 16108011622) (lf 29140078338083) (lf 29140078338083)) (lf 8560262138234951729288) (lf 108203214782563847118798886)) (node (node (lf 14026940557) (lf 10201653272) (lf 14026940557) (lf 14026940557)) (lf 102816082649251) (lf 14698569875) (lf 9372026984762097385646)) (node (node (lf 84023517438318590189256710) (lf 125354795368476) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 34638307680279) (lf 119311307448473) (lf 8523833403)) (node (node (lf 121506572230805) (lf 647235) (lf 121506572230805) (lf 121506572230805)) (lf 105015911309487) (lf 140202833862871) (lf 3244303))) (node (node (node (lf 1237127) (lf 3244383) (lf 1237127) (lf 1237127)) (lf 11611185285) (lf 1925339) (lf 7047258185)) (node (node (lf 12013756563) (lf 1105999) (lf 12013756563) (lf 12013756563)) (lf 95119165653132) (lf 9003002018649834406084) (lf 811059)) (node (node (lf 48929945346069) (lf 126455380754476) (lf 48929945346069) (lf 48929945346069)) (lf 12416639129) (lf 14832853147) (lf 8389500989)) (node (node (lf 2080595991) (lf 17046683715) (lf 2080595991) (lf 2080595991)) (lf 1614019) (lf 123710025179345) (lf 3490077))) (node (node (node (lf 7379382255801213173892) (lf 3457383) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 12282290339) (lf 778319) (lf 7181459499)) (node (node (lf 46731190509573) (lf 17046683655) (lf 46731190509573) (lf 46731190509573)) (lf 3959857203) (lf 8191327264458147414166) (lf 1859763)) (node (node (lf 32437673631771) (lf 16107601972) (lf 32437673631771) (lf 32437673631771)) (lf 1126004372998078634) (lf 51132995575837) (lf 140203773386943)) (node (node (lf 18144022470681) (lf 15033172047) (lf 18144022470681) (lf 18144022470681)) (lf 125907840344261) (lf 7181492323) (lf 3473717)))) (node (node (node (node (lf 1597573) (lf 3227975) (lf 1597573) (lf 1597573)) (node (lf 2886000675) (lf 16107880534) (lf 2886000675) (lf 2886000675)) (lf 57729259970569) (lf 128108474179749)) (node (node (lf 1302663) (lf 3506553) (lf 1302663) (lf 1302663)) (lf 1400875) (lf 1728595) (lf 13503584176538449985582)) (node (node (lf 6641530511650192507012) (lf 94568469331996) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 1387141674136125460) (lf 5973385241) (lf 17114783927)) (node (node (lf 51131384569883) (lf 12482895930) (lf 51131384569883) (lf 51131384569883)) (lf 69823216672815) (lf 8265136760400524181660) (lf 3326211))) (node (node (node (lf 10000375941) (lf 3424597) (lf 10000375941) (lf 10000375941)) (node (lf 55528894341157) (lf 17047617662) (lf 55528894341157) (lf 55528894341157)) (lf 745551) (lf 135805726941383)) (node (node (lf 936836693155217544) (lf 11543830572) (lf 936836693155217544) (lf 936836693155217544)) (lf 1053944579064430763) (lf 51132995510293) (lf 16175186152)) (node (node (lf 118208171548823) (lf 139648446742556) (lf 118208171548823) (lf 118208171548823)) (lf 11437512784544503578646) (lf 1008925627905540248) (lf 16980599019)) (node (node (lf 121506840682637) (lf 14362001475) (lf 121506840682637) (lf 121506840682637)) (lf 140200551833759) (lf 122610245099679) (lf 3358995))) (node (node (node (lf 13745036271621) (lf 3490145) (lf 13745036271621) (lf 13745036271621)) (lf 15369281669) (lf 7315497029) (lf 132506789404873)) (node (node (lf 15944596496403) (lf 14362001415) (lf 15944596496403) (lf 15944596496403)) (lf 4228243495) (lf 9003002017000365523092) (lf 2056437)) (node (node (lf 10330573015638421454856) (lf 100067638165556) (lf 10330573015638421454856) (lf 10330573015638421454856)) (lf 12416622745) (lf 9224371956933029675162) (lf 16980590836)) (node (node (lf 6375858207) (lf 116561655005256) (lf 6375858207) (lf 6375858207)) (lf 1613893) (lf 123709890961569) (lf 3359011))) (node (node (node (lf 95117487743109) (lf 3441003) (lf 95117487743109) (lf 95117487743109)) (lf 15503646887) (lf 1827023) (lf 16040943787)) (node (node (lf 86321931657363) (lf 98966247473176) (lf 86321931657363) (lf 86321931657363)) (lf 3691405331) (lf 9076798001593970114710) (lf 16980549845)) (node (node (lf 10404369013426501148690) (lf 12214362166) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 9224227823600260169882) (lf 139103322218715) (lf 1148555359906676926)) (node (node (lf 10805829789) (lf 1966159) (lf 10805829789) (lf 10805829789)) (lf 125908377247941) (lf 15772459235) (lf 3408183)))) (node (node (node (node (lf 1597587) (lf 3457353) (lf 1597587) (lf 1597587)) (node (lf 12013838499) (lf 126458870415456) (lf 12013838499) (lf 12013838499)) (lf 99135754527527676485861384) (lf 9003056068993060733092)) (node (node (lf 927837191354318982) (lf 3391869) (lf 927837191354318982) (lf 927837191354318982)) (lf 32438613270563) (lf 6107619411) (lf 140203907735783)) (node (node (lf 7822230220957683957892) (lf 10469531676) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 101716973740181) (lf 123709622509781) (lf 1144050110474928310)) (node (node (lf 85837127663781805736280084) (lf 123157785346106) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 12819325103) (lf 9298167940976408625308) (lf 3514795))) (node (node (node (lf 13221666949) (lf 3359063) (lf 13221666949) (lf 13221666949)) (lf 10773348923200854310916) (lf 12175328519692063703106) (lf 8781695141208057757862)) (node (node (lf 1812127763) (lf 12214919222) (lf 1812127763) (lf 1812127763)) (lf 59927477723173) (lf 12544200349672429617172) (lf 16175136976)) (node (node (lf 118209782145171) (lf 11543273516) (lf 118209782145171) (lf 118209782145171)) (lf 9076653869361651925158) (lf 6241869851) (lf 17114816731)) (node (node (lf 990879889489084564) (lf 15301640259) (lf 990879889489084564) (lf 990879889489084564)) (lf 12752191648) (lf 9371954918371161129118) (lf 3293463))) (node (node (node (lf 9740205138888510980100) (lf 3391845) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 8412526040113556504708) (lf 14832771277) (lf 16175145189)) (node (node (lf 46731190509587) (lf 15301640199) (lf 46731190509587) (lf 46731190509587)) (lf 12819226795) (lf 47834326425623) (lf 2056439)) (node (node (lf 119309428007061) (lf 109963242962996) (lf 119309428007061) (lf 119309428007061)) (lf 94905178124558541550665770) (lf 68725718605909) (lf 16980541660)) (node (node (lf 14966595743) (lf 126457259802696) (lf 14966595743) (lf 14966595743)) (lf 46734143692805) (lf 1013431976714764448) (lf 3227941))) (node (node (node (lf 95118293049477) (lf 3285391) (lf 95118293049477) (lf 95118293049477)) (lf 12416508041) (lf 53331750363153) (lf 68726792478821)) (node (node (lf 117108525670547) (lf 13087473688) (lf 117108525670547) (lf 117108525670547)) (lf 12550840499) (lf 5973401685) (lf 16443416757)) (node (node (lf 102814874558611) (lf 13893025846) (lf 102814874558611) (lf 102814874558611)) (lf 33539064438813) (lf 139103053766813) (lf 1040481)) (node (node (lf 10805813401) (lf 17046683727) (lf 10805813401) (lf 10805813401)) (lf 8412670172895966150788) (lf 15772442787) (lf 3522871)))) (node (node (node (node (lf 4630585349) (lf 3244363) (lf 4630585349) (lf 4630585349)) (node (lf 15235080355) (lf 126459138850916) (lf 15235080355) (lf 15235080355)) (lf 119310502109321) (lf 61029942616103)) (node (node (lf 3288473609) (lf 3359103) (lf 3288473609) (lf 3288473609)) (lf 129204361732267) (lf 14698586323) (lf 140203773485231)) (node (node (lf 30238650343447) (lf 13892812828) (lf 30238650343447) (lf 30238650343447)) (lf 9002839869819446395028) (lf 123709622509721) (lf 8389615723)) (node (node (lf 88521223397525) (lf 138550948364346) (lf 88521223397525) (lf 88521223397525)) (lf 12819292319) (lf 105785658223678075989245982) (lf 3178761))) (node (node (node (lf 188423) (lf 3359067) (lf 188423) (lf 188423)) (lf 99517413499043) (lf 1925325) (lf 1908841)) (node (node (lf 12013707411) (lf 1597575) (lf 12013707411) (lf 12013707411)) (lf 90673421238057828838834188) (lf 119311307415701) (lf 1007715)) (node (node (lf 7896026205551489900678) (lf 116559775957036) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 9076653868811560468630) (lf 104576584825608357357961242) (lf 2072701)) (node (node (lf 2214846491) (lf 1966147) (lf 2214846491) (lf 2214846491)) (lf 565315) (lf 106389051217826615441096736) (lf 3522841))) (node (node (node (lf 10268844169) (lf 3539301) (lf 10268844169) (lf 10268844169)) (lf 56628540203047) (lf 14832738445) (lf 7449976939)) (node (node (lf 46731190542357) (lf 1966087) (lf 46731190542357) (lf 46731190542357)) (lf 16040583343) (lf 103367511432038939215052822) (lf 2056419)) (node (node (lf 7969822186296669536392) (lf 117659824472116) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 105015911211163) (lf 68725987057749) (lf 115457101795695841518534718)) (node (node (lf 12819095703) (lf 14227767375) (lf 12819095703) (lf 12819095703)) (lf 55531042021381) (lf 1859683) (lf 3522861))) (node (node (node (lf 918828892453707908) (lf 3391859) (lf 918828892453707908) (lf 918828892453707908)) (lf 15637717129) (lf 132506252353741) (lf 68726792429613)) (node (node (lf 117108525703317) (lf 116558433779736) (lf 117108525703317) (lf 117108525703317)) (lf 12282388643) (lf 5973401673) (lf 974935)) (node (node (lf 120407194820755) (lf 125356540198966) (lf 120407194820755) (lf 120407194820755)) (lf 68723570810925) (lf 139103322218701) (lf 3187075)) (node (node (lf 10805780625) (lf 125358553464916) (lf 10805780625) (lf 10805780625)) (lf 98531217785703672605851654) (lf 59930162520101) (lf 3244349))))) (node (node (node (node (node (lf 1106053) (lf 3195205) (lf 1106053) (lf 1106053)) (node (lf 1335331) (lf 123159664394326) (lf 1335331) (lf 1335331)) (lf 1646665) (lf 13134550210374361710628)) (node (node (lf 1187975) (lf 3424633) (lf 1187975) (lf 1187975)) (lf 1044936279761125512) (lf 132506252353681) (lf 1957999)) (node (node (lf 117108525670533) (lf 16107372568) (lf 117108525670533) (lf 117108525670533)) (lf 1482805) (lf 53332287332377) (lf 7986667575)) (node (node (lf 1286173) (lf 12482797626) (lf 1286173) (lf 1286173)) (lf 34638576148527) (lf 139103053717661) (lf 3285391))) (node (node (node (lf 10000343173) (lf 3342675) (lf 10000343173) (lf 10000343173)) (node (lf 55528357404707) (lf 138553901154406) (lf 55528357404707) (lf 55528357404707)) (lf 8560262142083443769480) (lf 108203214755541699262988326)) (node (node (lf 10805715081) (lf 10469212167) (lf 10805715081) (lf 10805715081)) (lf 129205167055019) (lf 1744981) (lf 9372022478413690945710)) (node (node (lf 84023517546408279781031942) (lf 126454307012636) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 34638307581975) (lf 123709622395033) (lf 8255266875)) (node (node (lf 121506572230797) (lf 1597519) (lf 121506572230797) (lf 121506572230797)) (lf 140200551866543) (lf 123710025162911) (lf 3260687))) (node (node (node (lf 1368199) (lf 3277151) (lf 1368199) (lf 1368199)) (lf 15369347237) (lf 1053962173398220994) (lf 132506789404901)) (node (node (lf 14161240211) (lf 1695879) (lf 14161240211) (lf 14161240211)) (lf 11611226252) (lf 8117540287063797563540) (lf 679987)) (node (node (lf 18143619751945) (lf 16107536428) (lf 18143619751945) (lf 18143619751945)) (lf 12416639129) (lf 14967070931) (lf 68726792364093)) (node (node (lf 4228112411) (lf 17047249022) (lf 4228112411) (lf 4228112411)) (lf 1630403) (lf 123710025179297) (lf 3522845))) (node (node (node (lf 24740957921293) (lf 3506535) (lf 24740957921293) (lf 24740957921293)) (lf 15503515811) (lf 909391) (lf 109412288176133265261609002)) (node (node (lf 46732801187861) (lf 17046757502) (lf 46732801187861) (lf 46732801187861)) (lf 3557187619) (lf 9076798002144061571222) (lf 1728691)) (node (node (lf 32437539397651) (lf 138550545711156) (lf 32437539397651) (lf 32437539397651)) (lf 1126004372998078618) (lf 68725718556701) (lf 1148555360443678942)) (node (node (lf 18143888220177) (lf 15034081376) (lf 18143888220177) (lf 18143888220177)) (lf 125908377215173) (lf 6913024035) (lf 3506485)))) (node (node (node (node (lf 1204359) (lf 3342663) (lf 1204359) (lf 1204359)) (node (lf 87650737709102135901454371) (lf 138552827412566) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 99135754527527676485877828) (lf 1099005867797004484)) (node (node (lf 1433735) (lf 3539321) (lf 1433735) (lf 1433735)) (lf 25841543503907) (lf 5839167571) (lf 132507192090855)) (node (node (lf 7822122132367603810436) (lf 98966515908636) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 1387137825643986964) (lf 6510288969) (lf 16577781975)) (node (node (lf 51131384569877) (lf 13893058618) (lf 51131384569877) (lf 51131384569877)) (lf 69823216672799) (lf 9298167940976811344028) (lf 3350935))) (node (node (node (lf 11074117765) (lf 3473749) (lf 11074117765) (lf 11074117765)) (node (lf 55528357404677) (lf 139654889193596) (lf 55528357404677) (lf 55528357404677)) (lf 876623) (lf 131407143297191)) (node (node (lf 1204243) (lf 12080021511) (lf 1204243) (lf 1204243)) (lf 1053944579064422562) (lf 12544200349672429731908) (lf 132507124957392)) (node (node (lf 118209782161559) (lf 98967589650476) (lf 118209782161559) (lf 118209782161559)) (lf 11437512780695877238806) (lf 1008925627771322520) (lf 16980599003)) (node (node (lf 121506572181645) (lf 14362894422) (lf 121506572181645) (lf 121506572181645)) (lf 9371806279240076607646) (lf 140202699612319) (lf 3178773))) (node (node (node (lf 40133852209157) (lf 3514795) (lf 40133852209157) (lf 40133852209157)) (lf 125906229502117) (lf 7315628109) (lf 16175145191)) (node (node (lf 29138736029715) (lf 14362402902) (lf 29138736029715) (lf 29138736029715)) (lf 7449468967) (lf 9003002018649834291348) (lf 2007267)) (node (node (lf 10330573015638421438472) (lf 102266661453876) (lf 10330573015638421438472) (lf 10330573015638421438472)) (lf 1515673) (lf 1810525) (lf 139105000128732)) (node (node (lf 10805829787) (lf 117661166649416) (lf 10805829787) (lf 10805829787)) (lf 46734412161093) (lf 123709890896033) (lf 3457315))) (node (node (node (lf 95118293082253) (lf 3178861) (lf 95118293082253) (lf 95118293082253)) (lf 8486322024707295297670) (lf 1958095) (lf 15772442795)) (node (node (lf 99516071190675) (lf 100065759117336) (lf 99516071190675) (lf 99516071190675)) (lf 3959840803) (lf 1777753) (lf 16980549813)) (node (node (lf 87421711769747) (lf 13087719478) (lf 87421711769747) (lf 87421711769747)) (lf 33539064504365) (lf 123709890977949) (lf 1148553160883421374)) (node (node (lf 10805829785) (lf 1966287) (lf 10805829785) (lf 10805829785)) (lf 125908377182341) (lf 15369789603) (lf 3424567)))) (node (node (node (node (lf 1597603) (lf 3490121) (lf 1597603) (lf 1597603)) (node (lf 15235063971) (lf 16107962464) (lf 15235063971) (lf 15235063971)) (lf 110514274869385) (lf 1099004218327990436)) (node (node (lf 1187857) (lf 3416479) (lf 1187857) (lf 1187857)) (lf 58827831877675) (lf 5839151123) (lf 132507192058031)) (node (node (lf 7822230220957885309060) (lf 13087506460) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 828761849185206420) (lf 119311441764553) (lf 206716105719896)) (node (node (lf 85837127663781805736280076) (lf 125356808634426) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 12819325087) (lf 1826911) (lf 3522821))) (node (node (node (lf 13221798021) (lf 3473751) (lf 13221798021) (lf 13221798021)) (lf 11611185315) (lf 1695949) (lf 9076843046387410583718)) (node (node (lf 82814444134824463330082835) (lf 12482723847) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 59926403915789) (lf 119311307530437) (lf 974947)) (node (node (lf 118209782210711) (lf 13087637548) (lf 118209782210711) (lf 118209782210711)) (lf 9076653869361651925142) (lf 8255168603) (lf 17114816699)) (node (node (lf 990879889489084556) (lf 15302418532) (lf 990879889489084556) (lf 990879889489084556)) (lf 1556640) (lf 9371950412022486253726) (lf 3375385))) (node (node (node (lf 9731907717) (lf 3424613) (lf 9731907717) (lf 9731907717)) (lf 1368103) (lf 14027432077) (lf 15638241481)) (node (node (lf 46732801122323) (lf 15301927012) (lf 46732801122323) (lf 46732801122323)) (lf 16040452267) (lf 103367511432038939215151174) (lf 2023651)) (node (node (lf 6789122479188201341064) (lf 12080242740) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 94905178124558541550665754) (lf 51133398294557) (lf 2089087)) (node (node (lf 10671579287) (lf 16107765832) (lf 10671579287) (lf 10671579287)) (lf 55530236715013) (lf 1013431976714698912) (lf 3309861))) (node (node (node (lf 112711552966797) (lf 3309935) (lf 112711552966797) (lf 112711552966797)) (lf 15637880999) (lf 123709085556937) (lf 59930565189677)) (node (node (lf 117110136283283) (lf 109961363914776) (lf 117110136283283) (lf 117110136283283)) (lf 12148170915) (lf 48934106603545) (lf 2023543)) (node (node (lf 120407060603027) (lf 116560447045686) (lf 120407060603027) (lf 120407060603027)) (lf 68723570860077) (lf 123709890928845) (lf 1024097)) (node (node (lf 10805813393) (lf 17047347326) (lf 10805813393) (lf 10805813393)) (lf 1630279) (lf 1876069) (lf 3359035)))) (node (node (node (node (lf 2483200005) (lf 3260747) (lf 2483200005) (lf 2483200005)) (node (lf 15235113123) (lf 16107995236) (lf 15235113123) (lf 15235113123)) (lf 119311039013001) (lf 57731273252903)) (node (node (lf 5435957257) (lf 3383707) (lf 5435957257) (lf 5435957257)) (lf 102815948431523) (lf 14295916691) (lf 140203773452463)) (node (node (lf 47832447000599) (lf 116558702215196) (lf 47832447000599) (lf 47832447000599)) (lf 1098977826827436180) (lf 119311441666201) (lf 8389615675)) (node (node (lf 88521223397517) (lf 139650460008506) (lf 88521223397517) (lf 88521223397517)) (lf 17114325175) (lf 123710025195735) (lf 3211529))) (node (node (node (lf 319495) (lf 3244381) (lf 319495) (lf 319495)) (lf 125905692565667) (lf 1794255) (lf 7047274597)) (node (node (lf 14161191059) (lf 13422362631) (lf 14161191059) (lf 14161191059)) (lf 95119232770189) (lf 134704738771093) (lf 1007699)) (node (node (lf 7896026205551422750854) (lf 117659287601196) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 12416639157) (lf 14967087323) (lf 8389615725)) (node (node (lf 2214846487) (lf 1966275) (lf 2214846487) (lf 2214846487)) (lf 581699) (lf 123710025212121) (lf 3195163))) (node (node (node (lf 110511187435657) (lf 3359079) (lf 110511187435657) (lf 110511187435657)) (lf 10846928735012479320070) (lf 990906280989720716) (lf 7315742819)) (node (node (lf 29138736029701) (lf 1966215) (lf 29138736029701) (lf 29138736029701)) (lf 1071961176664260774) (lf 122610110881991) (lf 2056403)) (node (node (lf 7969822190145161576584) (lf 123157382692916) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 102816351084699) (lf 53332555767837) (lf 140204578824415)) (node (node (lf 14966579351) (lf 14228774996) (lf 14966579351) (lf 14966579351)) (lf 97926090784102505085681668) (lf 6913040483) (lf 3375413))) (node (node (node (lf 647185) (lf 3506547) (lf 647185) (lf 647185)) (lf 15637880969) (lf 132505178579089) (lf 59930162339885)) (node (node (lf 99516071190661) (lf 117657945423896) (lf 99516071190661) (lf 99516071190661)) (lf 12282388627) (lf 48934106505241) (lf 974903)) (node (node (lf 120409073868947) (lf 126456051843126) (lf 120409073868947) (lf 120409073868947)) (lf 68723570810909) (lf 123709890863261) (lf 3195139)) (node (node (lf 123705863905425) (lf 126458065109076) (lf 123705863905425) (lf 123705863905425)) (lf 127008023060679) (lf 59930430971973) (lf 3309885))))) (node (node (node (node (node (lf 1204357) (lf 3227973) (lf 1204357) (lf 1204357)) (node (lf 2617548835) (lf 125358687682646) (lf 2617548835) (lf 2617548835)) (lf 40136939708425) (lf 13134568224772871192612)) (node (node (lf 1302673) (lf 3449251) (lf 1302673) (lf 1302673)) (lf 127555698213000) (lf 8265082710607389065360) (lf 61030076833839)) (node (node (lf 117110136348821) (lf 138548666662936) (lf 117110136348821) (lf 117110136348821)) (lf 33538661720085) (lf 5973385289) (lf 17114783975)) (node (node (lf 15944730714125) (lf 13087752250) (lf 15944730714125) (lf 15944730714125)) (lf 34638576148511) (lf 139103053652125) (lf 3293443))) (node (node (node (lf 11074084997) (lf 3375445) (lf 11074084997) (lf 11074084997)) (node (lf 55528894275619) (lf 139653412798566) (lf 55528894275619) (lf 55528894275619)) (lf 8560262142083443753096) (lf 108203214782563847118569510)) (node (node (lf 14026940553) (lf 10470088732) (lf 14026940553) (lf 14026940553)) (lf 837765199746654370) (lf 51132995625029) (lf 132507192074449)) (node (node (lf 118207768879251) (lf 16107405340) (lf 118207768879251) (lf 118207768879251)) (lf 11437260579116744491030) (lf 1008925627905638552) (lf 8255135803)) (node (node (lf 88521223348365) (lf 14227767363) (lf 88521223348365) (lf 88521223348365)) (lf 140200551866527) (lf 140202833862815) (lf 3293455))) (node (node (node (lf 1630343) (lf 3293535) (lf 1630343) (lf 1630343)) (lf 12148056197) (lf 1679437) (lf 128108608659657)) (node (node (lf 7748434236364146507923) (lf 14227767303) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 11611177100) (lf 9003002018649834406036) (lf 13651140118577370775602)) (node (node (lf 10330573015638421454868) (lf 138550008840236) (lf 10330573015638421454868) (lf 10330573015638421454868)) (lf 1515701) (lf 16846151899) (lf 14020088513050138345532)) (node (node (lf 4228112407) (lf 13422420040) (lf 4228112407) (lf 4228112407)) (lf 1728707) (lf 123710025113761) (lf 3178785))) (node (node (node (lf 24740957888517) (lf 3539303) (lf 24740957888517) (lf 24740957888517)) (lf 12282355879) (lf 1712335) (lf 16040943843)) (node (node (lf 46732801122309) (lf 85772107743256) (lf 46732801122309) (lf 46732801122309)) (lf 3557187603) (lf 9076770979996205891734) (lf 9224480056518695862450)) (node (node (lf 50031738724379) (lf 139650057355316) (lf 50031738724379) (lf 50031738724379)) (lf 1126004372998013082) (lf 105181121531399715726917660) (lf 1148555360443678910)) (node (node (lf 53328528777241) (lf 15301640271) (lf 53328528777241) (lf 53328528777241)) (lf 117111478853765) (lf 106993846205060452603936802) (lf 3522869)))) (node (node (node (node (lf 1335431) (lf 3375433) (lf 1335431) (lf 1335431)) (node (lf 11208532131) (lf 139652339056726) (lf 11208532131) (lf 11208532131)) (lf 99135754527523827993837576) (lf 1099005867797004452)) (node (node (lf 1433759) (lf 3187075) (lf 1433759) (lf 1433759)) (lf 32438747504683) (lf 6107603027) (lf 140203907735787)) (node (node (lf 7822230220957885309074) (lf 100066027552796) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 11363464594523139899412) (lf 6510288921) (lf 16577781943)) (node (node (lf 85835946946058649289785356) (lf 116560715481146) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (lf 11732696719070832476190) (lf 9298167940976811278492) (lf 3416479))) (node (node (node (lf 13221601413) (lf 3490133) (lf 13221601413) (lf 13221601413)) (lf 55528894275589) (lf 876611) (lf 9076870068535266394310)) (node (node (lf 1543675923) (lf 12080701492) (lf 1543675923) (lf 1543675923)) (lf 1417261) (lf 12544200349672429731860) (lf 16175186128)) (node (node (lf 100615985488019) (lf 100067101294636) (lf 100615985488019) (lf 100615985488019)) (lf 11437512784544503480342) (lf 1794139) (lf 16980598971)) (node (node (lf 720662262378037388) (lf 15033172035) (lf 720662262378037388) (lf 720662262378037388)) (lf 12819308705) (lf 140202699579551) (lf 3162391))) (node (node (node (lf 40133852274697) (lf 3228003) (lf 40133852274697) (lf 40133852274697)) (lf 125905692565637) (lf 100344827939109294114897932) (lf 15638257865)) (node (node (lf 46730922074131) (lf 15033171975) (lf 46730922074131) (lf 46730922074131)) (lf 7449600047) (lf 1761367) (lf 2007251)) (node (node (lf 88520954929301) (lf 12080144436) (lf 88520954929301) (lf 88520954929301)) (lf 1531963) (lf 53332555817045) (lf 16980590812)) (node (node (lf 10805829783) (lf 123158724870216) (lf 10805829783) (lf 10805829783)) (lf 55530505183301) (lf 123709622460577) (lf 3522851))) (node (node (node (lf 112710479126669) (lf 3211631) (lf 112710479126669) (lf 112710479126669)) (lf 12416508069) (lf 1712209) (lf 16846250155)) (node (node (lf 117108257235091) (lf 102264782405656) (lf 117108257235091) (lf 117108257235091)) (lf 3959840787) (lf 53332287348821) (lf 16443547861)) (node (node (lf 102815008792731) (lf 109963377180726) (lf 102815008792731) (lf 102815008792731)) (lf 33539064504349) (lf 139103053766869) (lf 1040509)) (node (node (lf 15100813471) (lf 16912449615) (lf 15100813471) (lf 15100813471)) (lf 7822338331541218279556) (lf 15772475619) (lf 3473719)))) (node (node (node (node (lf 873787397950718084) (lf 3162443) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 11476983971) (lf 138553498501216) (lf 11476983971) (lf 11476983971)) (lf 119310502125705) (lf 1099005867796758692)) (node (node (lf 1140957193) (lf 3441021) (lf 1140957193) (lf 1140957193)) (lf 96218878664867) (lf 102157552558725185994768402) (lf 140203907735727)) (node (node (lf 1237015) (lf 109961632350236) (lf 1237015) (lf 1237015)) (lf 1098979476296319140) (lf 119311441764505) (lf 2056315)) (node (node (lf 85837127663780156267462668) (lf 126456320278586) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (lf 17114325179) (lf 105784551419033653416149022) (lf 3547567))) (node (node (node (lf 1105927) (lf 3490135) (lf 1105927) (lf 1105927)) (lf 12148056227) (lf 1679555) (lf 9076870068535266164902)) (node (node (lf 10134659219) (lf 12483354682) (lf 10134659219) (lf 10134659219)) (lf 59927477723149) (lf 117112149942421) (lf 974931)) (node (node (lf 6715326495144419672198) (lf 109962706092076) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 9076626847213796245654) (lf 6376087579) (lf 16846250171)) (node (node (lf 990878240020267148) (lf 15435874371) (lf 990878240020267148) (lf 990878240020267148)) (lf 12752191648) (lf 1843297) (lf 3408153))) (node (node (node (lf 10268778629) (lf 3457381) (lf 10268778629) (lf 10268778629)) (lf 30239724199971) (lf 14832738501) (lf 16175145161)) (node (node (lf 15944596496389) (lf 15435874311) (lf 15944596496389) (lf 15944596496389)) (lf 12819226791) (lf 103367511432038939215151126) (lf 2023635)) (node (node (lf 7969714099905612644488) (lf 13893009460) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 94905178115550791936065562) (lf 68725718605853) (lf 8523604031)) (node (node (lf 12819095707) (lf 138551887888456) (lf 12819095707) (lf 12819095707)) (lf 55531042086981) (lf 1013431976446263456) (lf 3211559))) (node (node (node (lf 918820095555379332) (lf 3482023) (lf 918820095555379332) (lf 918820095555379332)) (lf 12416491657) (lf 132505178579145) (lf 68726792478765)) (node (node (lf 86321931657349) (lf 10201194520) (lf 86321931657349) (lf 86321931657349)) (lf 12148170899) (lf 6510288983) (lf 1040503)) (node (node (lf 120409073885339) (lf 117659958689846) (lf 120409073885339) (lf 120409073885339)) (lf 68723570860061) (lf 139103322218709) (lf 211114689265760)) (node (node (lf 123705863938193) (lf 117661971955796) (lf 123705863938193) (lf 123705863938193)) (lf 56630687899719) (lf 57731139264581) (lf 3391803)))) (node (node (node (node (lf 4630683653) (lf 3342667) (lf 4630683653) (lf 4630683653)) (node (lf 8338730055520019054755) (lf 138553766936676) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 8560262142083443769540) (lf 56631493189671)) (node (node (lf 9731940489) (lf 3277185) (lf 9731940489) (lf 9731940489)) (lf 129204227498147) (lf 14698602707) (lf 8855513644349823500462)) (node (node (lf 47832446984211) (lf 117658213859356) (lf 47832446984211) (lf 47832446984211)) (lf 1098979476296204436) (lf 123709622493385) (lf 8523833451)) (node (node (lf 121506840682651) (lf 13422362691) (lf 121506840682651) (lf 121506840682651)) (lf 17114325167) (lf 140202833862875) (lf 3162383))) (node (node (node (lf 581639) (lf 3277149) (lf 581639) (lf 581639)) (lf 125906229436579) (lf 1794243) (lf 57731273498697)) (node (node (lf 10403111059) (lf 13422878792) (lf 10403111059) (lf 10403111059)) (lf 95119165653132) (lf 121510330671253) (lf 1007667)) (node (node (lf 1253401) (lf 123156845821996) (lf 1253401) (lf 1253401)) (lf 12416639157) (lf 14832853203) (lf 8389615677)) (node (node (lf 4228128799) (lf 16912449603) (lf 4228128799) (lf 4228128799)) (lf 680003) (lf 123710025212113) (lf 3244315))) (node (node (node (lf 13490069641) (lf 3408231) (lf 13490069641) (lf 13490069641)) (lf 10847144907794593103878) (lf 663631) (lf 8255283307)) (node (node (lf 46730922074117) (lf 16912449543) (lf 46730922074117) (lf 46730922074117)) (lf 1466419) (lf 135804653084887) (lf 2056371)) (node (node (lf 7969822190145161560200) (lf 125356405981236) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 138001260044443) (lf 53332555702301) (lf 140204310388927)) (node (node (lf 14966841503) (lf 14362001487) (lf 14966841503) (lf 14966841503)) (lf 97926681079912863791333380) (lf 7181475939) (lf 3391797))) (node (node (node (lf 647199) (lf 3252619) (lf 647199) (lf 647199)) (lf 101166211170440) (lf 132506252353737) (lf 68726792233005)) (node (node (lf 117108257235077) (lf 123155503644696) (lf 117108257235077) (lf 117108257235077)) (lf 12550824099) (lf 5973401625) (lf 8523800631)) (node (node (lf 837756402579759250) (lf 16107618358) (lf 837756402579759250) (lf 837756402579759250)) (lf 68723570745373) (lf 139103322218653) (lf 3219847)) (node (node (lf 15100813465) (lf 16107864148) (lf 15100813465) (lf 15100813465)) (lf 7896134315035445444742) (lf 59930162274341) (lf 3277119))))) (node (node (node (node (node (lf 1335429) (lf 3211591) (lf 1335429) (lf 1335429)) (node (lf 6644080675) (lf 126458199326806) (lf 6644080675) (lf 6644080675)) (lf 57729259986953) (lf 13134568226422339960868)) (node (node (lf 1433745) (lf 3473785) (lf 1433745) (lf 1433745)) (lf 127555698196616) (lf 8855378520966094717072) (lf 13503516619794991923246)) (node (node (lf 117110136283269) (lf 139648178307096) (lf 117110136283269) (lf 117110136283269)) (lf 1387141674136125476) (lf 48933972287513) (lf 17114783959)) (node (node (lf 51129237069845) (lf 109963645616186) (lf 51129237069845) (lf 51129237069845)) (lf 69823216705591) (lf 9298167940976811344076) (lf 3318163))) (node (node (node (lf 13221568645) (lf 3391829) (lf 13221568645) (lf 13221568645)) (node (lf 29140078338053) (lf 16913399932) (lf 29140078338053) (lf 29140078338053)) (lf 647245) (lf 131407143526599)) (node (node (lf 14027071633) (lf 11543085063) (lf 14027071633) (lf 14027071633)) (lf 1053937981860438178) (lf 46734814781461) (lf 132507124957392)) (node (node (lf 100615985504407) (lf 138548935098396) (lf 100615985504407) (lf 100615985504407)) (lf 11437512784544503578662) (lf 977398781112287384) (lf 17114833147)) (node (node (lf 121506840682645) (lf 14228676692) (lf 121506840682645) (lf 121506840682645)) (lf 140200551833775) (lf 140202699612375) (lf 3326223))) (node (node (node (lf 1122313) (lf 3318163) (lf 1122313) (lf 1122313)) (lf 15369412773) (lf 6241755205) (lf 15638257893)) (node (node (lf 1220629) (lf 14228185172) (lf 1220629) (lf 1220629)) (lf 3154468903) (lf 9002984002601856041108) (lf 2023669)) (node (node (lf 10330573011789929414664) (lf 139649520484396) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 12416622745) (lf 14967070875) (lf 139105000128732)) (node (node (lf 6375596055) (lf 13893173320) (lf 6375596055) (lf 6375596055)) (lf 1859779) (lf 123709890961617) (lf 3244321))) (node (node (node (lf 42334217805837) (lf 3359083) (lf 42334217805837) (lf 42334217805837)) (lf 15503581351) (lf 1695943) (lf 16846282987)) (node (node (lf 83418980732527781374738436) (lf 94568200896536) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 3959873587) (lf 9076798002144061472918) (lf 16980549861)) (node (node (lf 10404368998033204142098) (lf 102266795671606) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 1126002723126591642) (lf 123709890978005) (lf 1148555360443547838)) (node (node (lf 10625756950164884652048) (lf 15435874383) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 125907571875973) (lf 15504023779) (lf 3359031)))) (node (node (node (node (lf 1335443) (lf 3408201) (lf 1335443) (lf 1335443)) (node (lf 11476967587) (lf 125359358771296) (lf 11476967587) (lf 11476967587)) (lf 99135754527527676485877768) (lf 1044961022799544484)) (node (node (lf 1695903) (lf 3219847) (lf 1695903) (lf 1695903)) (lf 58827026571307) (lf 5704933395) (lf 132507192090799)) (node (node (lf 7822230218758660702340) (lf 102265050841116) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 1387141674136010772) (lf 5973286937) (lf 16577650871)) (node (node (lf 85837127537679366701088780) (lf 117660227125306) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (lf 12819325111) (lf 9298154428528259072156) (lf 3449251))) (node (node (node (lf 11074183301) (lf 3539285) (lf 11074183301) (lf 11074183301)) (lf 10773132750418740527108) (lf 876635) (lf 9076870068535266394278)) (node (node (lf 1812111379) (lf 12214255623) (lf 1812111379) (lf 1812111379)) (lf 59926403964965) (lf 12544182333624451366932) (lf 132507124957392)) (node (node (lf 118208171532435) (lf 102266124582956) (lf 118208171532435) (lf 118208171532435)) (lf 7010591510958326464662) (lf 6376104027) (lf 17114816747)) (node (node (lf 8117288054694580748428) (lf 15033983072) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 1556664) (lf 8265145767599913156766) (lf 3227927))) (node (node (node (lf 9739988966106397196292) (lf 3375461) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 125906229436549) (lf 14027432133) (lf 132506789388489)) (node (node (lf 29139004465171) (lf 15033491552) (lf 29139004465171) (lf 29139004465171)) (lf 11745452199) (lf 52232641470487) (lf 2007219)) (node (node (lf 88520954912905) (lf 13087703092) (lf 88520954912905) (lf 88520954912905)) (lf 94902964506261946789871642) (lf 53332555816989) (lf 139105000128732)) (node (node (lf 12819112095) (lf 125357748158536) (lf 12819112095) (lf 12819112095)) (lf 55531042054213) (lf 1013431976714764496) (lf 3178789))) (node (node (node (lf 112711552868493) (lf 3244399) (lf 112711552868493) (lf 112711552868493)) (lf 15637733541) (lf 53331750395977) (lf 1126030764498763946)) (node (node (lf 99516339626131) (lf 10201096216) (lf 99516339626131) (lf 99516339626131)) (lf 12282405043) (lf 48934106603593) (lf 16443547829)) (node (node (lf 120407194837147) (lf 12214460470) (lf 120407194837147) (lf 120407194837147)) (lf 68723570860085) (lf 121510733455517) (lf 8523849825)) (node (node (lf 88521223381137) (lf 16913129596) (lf 88521223381137) (lf 88521223381137)) (lf 8412634141899923931268) (lf 15504007331) (lf 3506487)))) (node (node (node (node (lf 2483101701) (lf 3195211) (lf 2483101701) (lf 2483101701)) (node (lf 12013854883) (lf 139653010145376) (lf 12013854883) (lf 12013854883)) (lf 114912455598217) (lf 1892455)) (node (node (lf 2214731785) (lf 3539325) (lf 2214731785) (lf 2214731785)) (lf 102816082665643) (lf 14430150867) (lf 140203773485287)) (node (node (lf 30238247673875) (lf 10469629980) (lf 30238247673875) (lf 30238247673875)) (lf 1098979476296319124) (lf 123709622509769) (lf 8523849851)) (node (node (lf 85837127663781805736230924) (lf 16107651130) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 12819292335) (lf 105785658228184424664121374) (lf 3383707))) (node (node (node (lf 73735) (lf 3539287) (lf 73735) (lf 73735)) (lf 15369281699) (lf 1794253) (lf 9076870067985174806694)) (node (node (lf 10403094675) (lf 1105987) (lf 10403094675) (lf 10403094675)) (lf 90673421238059478307651596) (lf 121510599237781) (lf 974899)) (node (node (lf 7895918115861830975622) (lf 13892943916) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 9076653869361651826838) (lf 6107586587) (lf 16846119099)) (node (node (lf 990879889489035404) (lf 15436636262) (lf 990879889489035404) (lf 990879889489035404)) (lf 1507488) (lf 53332690051105) (lf 3490073))) (node (node (node (lf 13490004101) (lf 3506533) (lf 13490004101) (lf 13490004101)) (lf 56628540137507) (lf 13758931085) (lf 1925227)) (node (node (lf 29139004497941) (lf 15436144742) (lf 29139004497941) (lf 29139004497941)) (lf 16040452263) (lf 103367511405016791359471638) (lf 2023603)) (node (node (lf 7969822190145161576596) (lf 116560312827956) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 94905178124557991190806554) (lf 53332555767885) (lf 69826438225983)) (node (node (lf 14966579355) (lf 139651399532616) (lf 14966579355) (lf 14966579355)) (lf 46734412128261) (lf 1013430876934635680) (lf 3309863))) (node (node (node (lf 918828891648401540) (lf 3359091) (lf 918828891648401540) (lf 918828891648401540)) (lf 15637880997) (lf 114912724066449) (lf 68726792429645)) (node (node (lf 99516339658901) (lf 13892780056) (lf 99516339658901) (lf 99516339658901)) (lf 12550856883) (lf 53332287348761) (lf 974951)) (node (node (lf 102815008776339) (lf 123157516910646) (lf 102815008776339) (lf 102815008776339)) (lf 33538661785629) (lf 123709890928797) (lf 3162371)) (node (node (lf 15100813469) (lf 123159530176596) (lf 15100813469) (lf 15100813469)) (lf 98530627489893313900199942) (lf 57731139264549) (lf 3440955)))) (node (node (node (node (lf 4630814725) (lf 3440973) (lf 4630814725) (lf 4630814725)) (node (lf 1351717) (lf 139653278580836) (lf 1351717) (lf 1351717)) (lf 8560226109437932765320) (lf 108203214782563847118798918)) (node (node (lf 10805715085) (lf 10200743943) (lf 10805715085) (lf 10805715085)) (lf 129205167038635) (lf 14430134419) (lf 9372026984762365821102)) (node (node (lf 47832447049751) (lf 123155772080156) (lf 47832447049751) (lf 47832447049751)) (lf 1499191) (lf 123709622493337) (lf 8523833435)) (node (node (lf 86322065875085) (lf 13423370312) (lf 86322065875085) (lf 86322065875085)) (lf 17114325151) (lf 123710025195679) (lf 3211535))) (node (node (node (lf 1122439) (lf 3211615) (lf 1122439) (lf 1122439)) (lf 12148121765) (lf 1925315) (lf 7047274569)) (node (node (lf 12013723795) (lf 647175) (lf 12013723795) (lf 12013723795)) (lf 11611226276) (lf 134705007206549) (lf 811091)) (node (node (lf 18143619768341) (lf 125355869110316) (lf 18143619768341) (lf 18143619768341)) (lf 1515703) (lf 16846135515) (lf 68727732019293)) (node (node (lf 6375612447) (lf 16913031292) (lf 6375612447) (lf 6375612447)) (lf 811075) (lf 123710025212065) (lf 3277083))) (node (node (node (lf 13490135177) (lf 3424615) (lf 13490135177) (lf 13490135177)) (lf 11745419427) (lf 647239) (lf 7449960547)) (node (node (lf 46732801155093) (lf 16912539772) (lf 46732801155093) (lf 46732801155093)) (lf 3691421747) (lf 9076798002144061571270) (lf 1859795)) (node (node (lf 1269787) (lf 126455917625396) (lf 1269787) (lf 1269787)) (lf 855786745484361882) (lf 68725718556749) (lf 140204310257855)) (node (node (lf 1318945) (lf 14362992726) (lf 1318945) (lf 1318945)) (lf 117111747322053) (lf 6778806307) (lf 3424565))) (node (node (node (lf 647215) (lf 3375481) (lf 647215) (lf 647215)) (lf 127555698213028) (lf 123709085524113) (lf 13429720636300764741676)) (node (node (lf 117110136316053) (lf 125354526933016) (lf 117110136316053) (lf 117110136316053)) (lf 12550824083) (lf 53332287332425) (lf 7986798679)) (node (node (lf 981871590655615122) (lf 138550679928886) (lf 981871590655615122) (lf 981871590655615122)) (lf 11658900734477227884572) (lf 139103053717709) (lf 3227907)) (node (node (lf 15100813457) (lf 138552693194836) (lf 15100813457) (lf 15100813457)) (lf 8486430125394151096454) (lf 13134568226422340206660) (lf 3547567))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3ac07d82350029 0x2882516c315062e 0x1302517ca1b0c76 0x13d44fb4a3187c6) (w 0x143447d4a3393ea 0x13e44e64a3589ea 0x142c4e54a379406 0xca251bca3709ea)) (q (w 0x110a51cc4d50d86 0x5251dc5710b0a 0x83c153843f887e 0x192c1348284947b) (w 0x8d41228014947f 0x290e0fb83b29483 0x291639787310885 0xb12523c3590585))) (q (q (w 0x1dcc4ea4a49847e 0x120c4e687491497 0x18e43544a4d8d5a 0x294644987dc949f) (w 0xe7c0484a539102 0x22f44e38a4d14ab 0xe743b186c70ed2 0x224c4404a4d8ed2)) (q (w 0xe7c241809094af 0x22f44e38773139a 0x296e052828094b3 0x1e2252ec34b076d) (w 0x1aba3c4c0010f16 0x1e3c3ef4a5f8906 0xa1c106826a8f1f 0x7fc2ea4a61850a)))) (q (q (q (w 0x13ac51b8a638906 0x299e440871294cb 0x29a63a288910f1a 0x1d1a535c1f9076d) (w 0x21f440c4a6d8aea 0x29be00084310efe 0x15e42214a7187aa 0x224c4134a738ad2)) (q (w 0x29de22886b094eb 0x110a53cc1150651 0xc2253dc56d0afe 0x12742744a7d85be) (w 0x2a0643a885494ff 0x4541c7810efd 0x1dec447879e950b 0x584543c0010102))) (q (q (w 0x65c0c8806502c6 0xa1c05286b09513 0x2a361238a8b8ca2 0x216a547c89b0fcd) (w 0x2a4e4278a919136 0xeba54ac395130d 0x1c942184a97868a 0x2441d289870e46)) (q (w 0x1e7c40c80810126 0x1dec3bf877d0f02 0x17fc11683d50002 0x27144ce88bb0c02) (w 0x1a0254cc8bd138e 0x1ddc225877910d6 0x8b42fe80010956 0x28ec48a46818452))))) (q (q (q (q (w 0x1a0418580e30e9a 0x96412b8a990cba 0xc9c362811d023e 0x1f7441388510652) (w 0x1e5c3c687e710ee 0x122c389887f1102 0x267c4ce88bb09e2 0x176c1c08739138e)) (q (w 0x47616f863b0dee 0xca432eca8f10fd 0x13a427581150e26 0xb7c08e89cb09be) (w 0x267c1ff868d0d2a 0x272436688bd138e 0x18ec37b83810dd2 0x273c526869113a2))) (q (q (w 0x1d9c37589510dce 0x25b208ec7490d8e 0x1b1c3b3811d0736 0x120c2e9411d8e92) (w 0x1de644988908d03 0x22462b385730885 0xb14161820f0555 0x2a6e17083089533)) (q (w 0x225254ec7911059 0x19e43004a9f8f1e 0x2a8e1cd87669543 0x1645304aa58e12) (w 0x29861a5839f0122 0x1f9438987951115 0x139c18384eb154f 0x46c13f89cb043e)))) (q (q (q (w 0xc9c1948253022a 0x28c2ea4aa985be 0x29642758287139a 0xc1c389821f0ee6) (w 0x1f9c3cb87db10fe 0x2aa61c082df1552 0x296427585d51399 0x13a252cc7130ee6)) (q (w 0x37c4e589c9092e 0xca418481150236 0x1e5c3c687e70fba 0xeb452c887f1102) (w 0xffc53088f31552 0xb7c4e88701133e 0xe7c048838112da 0x2732554c9c7117a))) (q (q (w 0x296652c877303fe 0x1a4434a8aa90ecd 0x27541b78aa5149a 0x159c2214aa9823a) (w 0x7b42ea85d108f2 0x28dc27880911392 0x271c4cf84eb14ca 0x2452532c9cb117a)) (q (w 0x110c06b854902de 0x174c28f847911e6 0x271c4cf88910ba2 0x176c30689ce9557) (w 0x2aac4e4848b0d8a 0x2ab63b989cc9557 0x244557c4830d61 0x2aae45e89c71556)))))) (q (q (q (q (q (w 0x2ac60f681ff0121 0xc2410f8aad1556 0x1e3443b87dd060e 0x1c4c43f88810f2e) (w 0x272c45e89c714ca 0x1b4c36a87071557 0x1c6c1b78aa90d8e 0x2744380868d0d2a)) (q (w 0x4744ea8a4d0d22 0x2aa6552896d05be 0x242559ca650e25 0x24540e58ab583e6) (w 0x22f44e3837b06c6 0xd8c0e58090956f 0x188412982810146 0xc1c555821f0d72))) (q (q (w 0x1e3442d87dd156e 0x1c4c43f88810f2e 0x1a0c45e89c714ca 0x1b4c36382df0e02) (w 0x8541354a658dae 0x1d7453283b29557 0x274434686950e0e 0x4744ea8a4d0d22)) (q (w 0x2aa44c38aa512da 0xe543b386d512a2 0x1d764a88aa9130e 0xde4532c229060d) (w 0x72c04f80909553 0x2ae61b182c50766 0x24d255dc06b0151 0x19444e78aa91572)))) (q (q (q (w 0x254416f88bd138e 0x2ae63ee86d712da 0x87c1838ab70765 0x25b44a882df1572) (w 0x2ab255bc7dd0dae 0x204049809103da 0x1dec1c2877d0f3e 0x124c26880010652)) (q (w 0x187c31086c504b2 0x267445d85db044a 0x1c0445e89c7138a 0x242268c71b05be) (w 0x273a556c1eb03f2 0x272c1d984d10ca2 0x1e5c43b885b0fce 0xc1c184801b10fe))) (q (q (w 0x22043c687dd06de 0x261c16f87011566 0x2acc440878d156e 0x1a5434187670e0e) (w 0x1a444e887010d1a 0x25b44a8811d13aa 0x1346526875d154a 0x20430f811f07ed)) (q (w 0x273c3cf88070bb6 0x43bd86510efa 0xc9c056825904ae 0x27144ce88bb0652) (w 0x2964048477d8e02 0x29664e388bd073e 0x1e5c3f3885b0ef9 0x2440498a5910fe))))) (q (q (q (q (w 0xdbc184839f0036 0xb7c38088bd138e 0x1df654a838112da 0xc1a42dc36f1529) (w 0x216c4b682df0efa 0x1e344408a588efb 0x1d74268877d0fba 0x1c0434a868312a2)) (q (w 0x1a444e88aa512da 0x134608e89d5149a 0x1d76040878b0f4d 0x2a823bec06b0589) (w 0x87c12389cf0bb6 0x274413e823f126a 0x1e9e05183b68f17 0xc9c12983450f16))) (q (q (w 0xe54048898705ce 0x1e343f38851073e 0x296443f88810f2e 0x22f44e386950702) (w 0x1e2e34889d10e02 0xd8a42dc1050635 0x22343cc4a5982da 0x2a5604080510f3a)) (q (w 0x2a860ef80470291 0xed2559c1eb0769 0x1e2c54b4aad955a 0x27545268aa512da) (w 0x1b1208ec4d1023a 0xe6c53044d190ee 0x271c1a58aad0f17 0x13124e3c639117a)))) (q (q (q (w 0x472530c0ed0936 0x293434a8691138e 0x271e54e87e2823b 0x1f74526c8930f69) (w 0x135a556c147154b 0x137a55bc32b0c36 0x1e543f24ab9892e 0x2afe27e89ca957b)) (q (w 0x2b062bd856b0885 0x2b0e16280a10d61 0x1d3a3f5c8850fd5 0x125c2714ac58b06) (w 0x74c05e8134958f 0x2b2e548887e9593 0x2b362f386470c5d 0x2262441c8851105))) (q (q (w 0x1e543f848999136 0x217e442885e8fe3 0x2b3e17a80f3062d 0x2122568c49709c9) (w 0x1c9c3a448499096 0x1b7c259861095a7 0xcd40ec81368967 0x223c40b4ad58662)) (q (w 0x2b5e04084310f3e 0x2b663f3889b0f65 0x75c0bf4adb828a 0x1eb644687ac95bb) (w 0x2b7e37586f113fd 0x283a570c5010961 0x22d400a4ae383fa 0x22144294ae5930a))))))) (q (q (q (q (q (q (w 0x2b9e24d80c490a7 0x242574c0ed0029 0x1302575c8c713b6 0x18ec3014aed8dbe) (w 0x269c00a4aef8bb6 0x2bc611f893e934f 0x12bc579ca751101 0x2bde1a5827c95eb)) (q (w 0x562570c55b15c1 0xa0257cc52101da 0x1d2257dc2430ca6 0xd1413e4afd8dce) (w 0x1c4a580c23f15ff 0x2c162588b0395e6 0xbd4583c0eb062d 0x2c2e37583169613))) (q (q (w 0x18ca3ddc88f0f75 0x1c1c2714b0d87f6 0x2c4623e86b0961f 0x13c4589c48b095d) (w 0x17ac57484c6962b 0x552574c6ed0dbe 0x113c1f84b1783fa 0x1ec258cc4230842)) (q (w 0x126426247878f0e 0xdf41b889988f63 0x2c761ca83629637 0x28b258fc2350629) (w 0x2c0c5704a2d8692 0x224c4284b218a02 0x295e52b88509647 0xa123e1c7950f85)))) (q (q (q (w 0xe5c1974b2584ca 0xcde36b8336964f 0x2c9e1328b27072e 0x215642a88751055) (w 0xc9a594c3930121 0x1082595c6fb05be 0x54596c3c10786 0xe6c3848764965f)) (q (w 0x2cce16f830a9663 0xa0259acabd0615 0x2ce61198b3784be 0x2cee37683e30c21) (w 0xd8a59ec23f050d 0x1c2c2724b3f8da2 0x1b9c3a34b4187f6 0x1d925a2c7271687))) (q (q (w 0x1c9c3a34b478d22 0x2d2e34a80909693 0x1d1a5a6c6eb0629 0x152c3a34b4f88aa) (w 0x2d4e5298b3296a3 0x2425aac5e70c15 0xbf400a4b5785a2 0xc325adc2ff16b3)) (q (w 0x90c1434b5d938e 0x2d864e384ae96bf 0xcca5b1c2650121 0x8341434b65871e) (w 0xe7452a420d850a 0x11f429185d694ab 0x2da63748ac496cf 0x2dae394872b0885))))) (q (q (q (q (w 0xc5c18a80ef1481 0x2dbe36f84c496db 0xd941b0817116b1 0x2d6604882970746) (w 0xd8c1b381cf16ad 0x2ca25b8c1cb16af 0x1ccc5154b298722 0xa6c1b34b738e5a)) (q (w 0x2dde0b6809096eb 0x16845bcc7070ecd 0xe8c1d2809096f7 0x259c1b5892c874b) (w 0x2dfe384833296fb 0x2db23e0c7910f81 0x205c2184b6d8dd6 0x2e0e2f5860c9703))) (q (q (w 0xcca5c2c3fb09d1 0xf8c3054b878e1e 0x2e2e16a82849713 0x1d425bbc29716ed) (w 0xeda3a6c74d0d92 0xe1c1944b8d83fa 0x22144144b8f8dfa 0x1aba5c8c8951053)) (q (w 0x1c841a84b938d2a 0xc2436184ae972b 0x102a283c0df0a0e 0x13525cbc40d0136) (w 0x197c2ff4b998916 0x1b7c31946598cb2 0xff232fc3fb1682 0x18025cdc4010c9a)))) (q (q (q (w 0x142448d4b9d8bb6 0x173c0fe857311ca 0x2e7e27584790baa 0x1a541cf8a630121) (w 0x2e7c52287630ece 0x13ac48c8913114a 0x298e38385a1124a 0x1d8c3468a7b0e8d)) (q (w 0x1ba438389191226 0x2d3c2604b9f8e4e 0x2d3e3748a7b0886 0x1ab45d0c4810121) (w 0x2d3c3468765073a 0x1c9c5cf85ad0b4e 0x24944938915092e 0x14043b9850b1236))) (q (q (w 0x22943838a63123e 0x298e27589191226 0xed2536c6e914d9 0x1a343564b4f8696) (w 0x7f42eb8891173f 0x249448c891308fa 0x245427e88e509d6 0x247c278891b09f2)) (q (w 0x1c4c531891d09ea 0x298e23e89249123 0x245423e81fd0ba9 0x13ac284850511ca) (w 0x239428789149747 0x17442e781fd08fa 0x13ac5d1891b0aea 0x113c39484429747)))))) (q (q (q (q (q (w 0x7f42608a6d0bae 0x1ba42ba84970b36 0x143c48d891d11ca 0x2464489850509f2) (w 0x1ac2536cba309d6 0x2e9623e8ba38caa 0x24944938a6d122a 0x24a43b8876d123e)) (q (w 0x1daa448c7131122 0x168449286910736 0x248c37a89290de6 0x243437c891d0dee) (w 0x2d1a536c8910df6 0x24941cd8b478e4e 0x29b448f8773124e 0x1bec4948923121a))) (q (q (w 0x224437986f50dee 0x18ec57e89209123 0x29b652786911246 0x29b45d3c7711251) (w 0x1c9c5d34a6d9122 0x1b643b24a6d94da 0x29b43b98926974f 0x2ea607e84c694db)) (q (w 0x182a536ca6d1249 0x8dc3064bab8bd2 0x2ebe10f8306975b 0x18b25d8c59d0ec5) (w 0x24925d9c68b0bda 0x2ed644886390d62 0x298e536891f14c6 0x2ede0f681ff1695)))) (q (q (q (w 0x1a9a5dcc6390d61 0x11f45dc4bbb8d1a 0xe5412182a4977b 0x19bc306826304ce) (w 0x179c34b862f0eca 0x1d925dfc6e70e4e 0x1a443574bc1873e 0x2f163b689269787)) (q (w 0x1d8a5e3c12909c5 0x16841fe4bc98b42 0x1c14522862d0ec6 0x1cac3a34bcb8d22) (w 0x1aa43458a730886 0x24a43b689270dce 0x179c5da84791796 0x18fc49186411242))) (q (q (w 0x247c5318915124a 0x2464448863914da 0x1842448c8a51226 0x298e376824907d6) (w 0x179c1f186450c21 0x2ed624c84c894db 0x1eaa5e6c3e90981 0x40738777111a)) (q (w 0x1e8c43887fc81cf 0x1ff617883148f57 0x5fa5e7c1f9169d 0xde41834bd18a82) (w 0xbdc1c7836297a7 0x2f5e44d883097ab 0x2daa5ecca53060d 0x2f6e3a6874908aa))))) (q (q (q (q (w 0xd7c39b81d302fd 0x1b3c18e4bdd86c2 0xe7c55a43138626 0xc2218ec3af076e) (w 0x142c3894ab594a6 0x1ca45394bdf8df6 0xcd25f0c7510e92 0x9243064be38256)) (q (w 0x179c3238bac97cb 0x2f9e1f38610975b 0x1b642f48a730e8d 0x212c3db4a738dce) (w 0xb3c10a82aa8f6f 0xf7c28984c097d3 0xb125f5c6db0d92 0x1e0c40d4bed80e6))) (q (q (w 0x98419847838862 0x24a451d87509037 0x2fbe4f989c306da 0x18e41e4860b143d) (w 0x1b143898b150bea 0x1e4443b8881105a 0x1f743f187970f1a 0x1b6436483090fb6)) (q (w 0x122c27886f90e2a 0x1e5e23a86b08e2b 0x266c5f782e10e29 0x1b2439387290e5a) (w 0x28ee51d874c8e2b 0x1c540718bef9252 0x1c9c4e189f30e52 0x2fc61f0860a8e2b)))) (q (q (q (w 0x2fce2398ba31451 0x14145fac63f0e25 0x19542124bf78dee 0x2b8451483c908ea) (w 0x146c02f8bf3142e 0x20b44e189f316d6 0x2fdc4eb87e30f22 0xc243ee878d1102)) (q (w 0x24a41b680e305c2 0x1c54506872d1336 0x287a5f9c72712ca 0x1c4c31c863b17e2) (w 0x275c5f989070a12 0x1b6436486f717ee 0x22044e189f316d6 0xb8418487dd0f1a))) (q (q (w 0x266c494836d01c6 0x2fc639389650e5a 0x18b416b87970d3d 0x1ca436c86d10c66) (w 0x1c9c4e189f316d6 0x1c54506864d07f6 0x113c358469f8e4e 0x287c514860b0e2b)) (q (w 0x1b6436486390c82 0x1c9c4e189f316d6 0x287c323860a97e7 0x1ad425783c9079e) (w 0x275c2828bf30e26 0x20b45f88a250d3e 0x1f8c3c687911102 0xdb407183090fba)))))))) (q (q (q (q (q (q (q (w 0xb8436c86c91252 0x1c9c4b2872d1336 0x1e4606f84ae8d3f 0x1b6436486530c19) (w 0x2fce37b8a2497e3 0x27cc3948a3b0d3d 0x12c234fc7271386 0xf3c2584a3b8792)) (q (w 0x2fee1e78b1297f3 0x2fe25fec5930b71 0x1afc2574bff89fe 0x156c5ff4c018c06) (w 0x512602c0e31807 0x176c2ff45b78b6e 0x302624584aa980f 0x3002526ca4d104d))) (q (q (w 0x1d32600c82710a2 0x30362588c0b8a96 0x1e04607c8190861 0x4255877f0aa6) (w 0x34435f85dd0bbe 0x209c600860301c2 0x1bec4c0478190a2 0x1a7c36e8b4c90a3)) (q (w 0x12c42a587509823 0xc6c41386c9018e 0x1bec38988810f1a 0x1b24608833d1302) (w 0xf3c34f87270dba 0x4c419a47518a0a 0x2834134833d1823 0x1bec37c8a251302)))) (q (q (q (w 0x1b74368871317ee 0x1e045f74c138a0a 0x290460988810f1a 0x27c43948751043e) (w 0x111447189c111c2 0x1c9c4e189f316d6 0x1d4628283cf0d3e 0x1ad43018855095d)) (q (w 0x1e3444087130d66 0x19043a847819802 0x18343288a288ea3 0x1e3636c86c9048e) (w 0x1a7a5f7c6430c19 0x1c9c3a88a1f0f1a 0x92e125831a8ea3 0x1e3612383450629))) (q (q (w 0x2bce3898af30959 0x28a2600c6f90916 0x1a8c04884770d5e 0xccc134826f0732) (w 0x1ca43688b27066a 0x1d444eb89f316d6 0x238c18a8a41016a 0x1c9c1a283171386)) (q (w 0x11de34f86dd0d92 0x2a5c0e782d50755 0x802520c345076e 0x2a5c02e81cf17c2) (w 0x29044f98285076e 0x2db43a889d7145a 0xd1423b89c311c6 0x1cb434f86dd0d92))))) (q (q (q (q (w 0x195451444778e4e 0x1c9c3a889d708ee 0x1a7e134833088ef 0x6023a8c65d0e25) (w 0x2a9c1844a2d83ae 0x2dae5ec87129483 0x176c30f4b6d8452 0x280453d874c97b3)) (q (w 0x27cc39489c308ee 0x1e7c0404a7b8e4e 0x1e563ca87b88f3f 0xca23dcc3f50c45) (w 0x2b525f0c11b0e06 0x2e442564ad584c2 0x1b0c2564b918e8a 0x301a60ac30b1827))) (q (q (w 0xdbc54d4c07879e 0x46408b8a869537 0x305e16f8bd2950f 0x12b23c6c6ef0f19) (w 0x17c2104c198d76 0x307636883309837 0x130e26186cd0995 0x131a265c0df0295)) (q (w 0x307e37883190dc6 0x1056271841509d1 0xc22610c56d0a91 0x1312611c0d706da) (w 0xb7c1954c258b06 0x52c5528308984f 0x30ae28180df1853 0x10c2616c6b11451)))) (q (q (q (w 0xd14189481d903a 0x130c24b8528985f 0x116403a4c318992 0xc244e384ac9867) (w 0x8c0a78060986b 0xcfc593414f8146 0x1b6c3668748964f 0x1c14348862c986f)) (q (w 0x30ee02f82849873 0x261ec11b028d 0xc323bbc88d0eee 0xa12186c2e106de) (w 0x1a4c3174c3f80ba 0x310636386cb04ce 0x310e119829b0579 0x1a8a622c669054d))) (q (q (w 0x1092623c5e70bd2 0x132c25880470792 0x224c42587b5105a 0x77c06f87dd0fc6) (w 0x26145224c498baa 0x18344bc4c4b8e66 0x313636986c70e12 0xe7c627c8b50121)) (q (w 0x1d8c3b38695072a 0xed2626cc4b189a 0x26045948c51867e 0x16f462688e31336) (w 0x119424185cb08f2 0x2e645044c4d8d62 0xccc2c985a1022a 0x1ccc384833f0ece)))))) (q (q (q (q (q (w 0x265c4be8a29071e 0x1c4c3b68639189a 0x226c44988311102 0x8a42568825104e) (w 0x1adc36182df043e 0xc241878a9b05ba 0x2822626c3790a96 0x314e2de85a10d62)) (q (w 0x281c62ac5e71871 0x11f41fe89cb0c7e 0x26ac46589df1772 0x1d8a4efc639140a) (w 0xf0c1ff8a450d22 0x171c27184df0082 0x1c1c232847d08f2 0x18e44ef86b118af))) (q (q (w 0x18e428b8c4893bf 0x20b425686b50e26 0x142406f87e31096 0x31263ee88931102) (w 0xc9c4cb820906a1 0x1b243b38381072a 0x179c0dd860b0246 0x28840008c29028e)) (q (w 0xf2431f83d10812 0x18e406f85090772 0x6ee504870711b2 0x145c0a3811509c5) (w 0x6ec1ee89d30032 0x21f43bf87af100a 0x282421887071032 0x314c4ef89e91436)))) (q (q (q (w 0x18e406f85090772 0x1dfe23e8c488377 0x45435885c709c5 0x102451281470e16) (w 0x1ed43bf89d70c7e 0x1c4c31c84890962 0x1f7444988810d6a 0x20b4256848b141a)) (q (w 0x152c06f87e31096 0x16f4358477f8a12 0x19d40dd8a290efe 0x1db431c86790cfa) (w 0x123c24687130e8a 0x1b0c35a86bb0916 0x20b425884ad0912 0x1fcc3da8881112a))) (q (q (w 0x224c442884b0fce 0x1f743ef87e31136 0xde42a58c4d0fb6 0x30d20ddc0df0a12) (w 0x161a3d7c6b70d6a 0x2732402c5a714ee 0x244508848117ee 0x1d8c1ce839f0d22)) (q (w 0x2ee42288a450ece 0x122c5018707100a 0x20b438984ad0c72 0x1f8c449884b1102) (w 0x26bc25187390fba 0x1db450b89e3119e 0xcfc1d748058a96 0x25dc626c38f1033))))) (q (q (q (q (w 0xc2454d82df1322 0x1ebc3b98a13100a 0x37c0dd854b06f2 0x10dc2c541bb8a12) (w 0x7c452e458b8b22 0x1ce4251858b0b23 0x316e327860a98b3 0x1ab432784510909)) (q (w 0x317604886950d52 0x31660dd8c5911f9 0x317e133869b0c5d 0x10d621a843d0b0d) (w 0x183a630c48b09ad 0xed230ac6150d96 0x11943574c63872a 0x1dcc62c4c6588d6))) (q (q (w 0x38c2828c0098b3 0x23ec31f856b11ca 0x1a3438389010886 0x29543b487670d22) (w 0x23c445088f3148a 0x172c23c85bd14ba 0x152c232848308fa 0x1a5455883b298cf)) (q (w 0x1dac368876898d3 0x1ab23b5cc690ed3 0x16940488c698d2a 0x8a447f476b8ed6) (w 0x1ac431c865116d6 0x168447d84f118d7 0x1dac0ff83b298db 0x31aa3b5c8f71142)))) (q (q (q (w 0xe7455885d509d6 0x1bec16f8c6d0ed6 0xde445088f711d6 0x7f452e476b98ce) (w 0x31640dd876b18cf 0x31ae4dd84428ed7 0x3162636cbd710fd 0x1dac0dd890318ce)) (q (w 0x31be52a87668ed7 0xea61d383a90121 0x7f4638c39b0769 0x16fc1da4c738686) (w 0x99455883b098eb 0x31d43b386dd0662 0x228447b839b067e 0x6ec3b5870918e6))) (q (q (w 0x29543b443b198b2 0x1ab23b5c4830b7a 0x1c6c1a84c598b7a 0x2f0c23c8bca98e7) (w 0x30e402183c308ce 0x1c1432185e70c5e 0x1dac5e14bcb8d22 0x2914637476b8d22)) (q (w 0x16842ea845108fe 0xe5c0484c6f8e0e 0x114420e4c758732 0x1bd45f94c7788aa) (w 0x14f429d84de97e7 0x31ee3b68a2898f3 0x31f60f881fd0b15 0x241a63fc2650661))))))) (q (q (q (q (q (q (w 0x1dcc3b68a1718ce 0x320e32886149903 0x49c5b14c85843e 0x12b2093c3330662) (w 0xec46404b638916 0x179c30741bb8376 0x49427143b18486 0x1afc25386028c1f)) (q (w 0x68c5ad8366894f 0x7640624c8180e2 0x29e61c08a78818b 0x295462e81e90765) (w 0x12042c588cf142e 0x193c3588c651622 0x194c121860c98bb 0x29543b386d30d8e))) (q (q (w 0x16f4228847f148a 0x319646d89bb13d6 0x28244818c7d18dd 0x128c27584f10a12) (w 0x321e46d89bb13d6 0x37c624837b0611 0x7f40fb8903124a 0x152c2d0851718de)) (q (w 0x284c3b68a2905be 0x236c4dd89eb0ee6 0xfcc02384229893 0x20c43da84d7028e) (w 0x2094413889b1126 0x46c60084ad0c72 0x322624586fb01be 0x1ccc1f3805b16b1)))) (q (q (q (w 0x265c20e8423124a 0xc2454d83f306f6 0x212c41887e309a6 0x18e4412882d1136) (w 0xb7c37d8c01095a 0x122c46d89bb13d6 0xeca5accc891206 0x16c55d4c8b94aa)) (q (w 0x2d6407189251916 0x31f42ea85930b4a 0x27ac2a58c891206 0x28a45098c8711b6) (w 0x1db462e8c491412 0x2aee39c84a30ee6 0x72400b80971529 0x5140a3830b0592))) (q (q (w 0x1f8c5f0832b1732 0x212c3f388310f6a 0x209c416889b1126 0x37c08d84ad104a) (w 0x122c55d85231206 0x100c2a58c491412 0x23644f482df0df6 0x31745148a13190e)) (q (w 0x1ce425187730eda 0x31745148a1318ca 0x1db43b984a30e72 0x17dc39e86c48fcf) (w 0x21dc3f1830b0612 0x2094416889b1096 0xb7c37d8c01095a 0x7dc52e45f78916))))) (q (q (q (q (w 0x38c06f89251206 0x312239ec7731426 0x282428b8c6f0b96 0x286c643873d0bee) (w 0x284c4f589bb11b6 0x1dcc2a587391452 0x1da22fbc7e70eda 0x7fc5588a550d2a)) (q (w 0x17ec3a2473d8b7e 0x1c4c25684b10d76 0x212c4408895105a 0x1f7c3f18893110a) (w 0xb7c37d83090fba 0x1f9e28b8c6e8fbf 0x20c61bd80e30fbd 0xeca43bc05d0151))) (q (q (w 0x7a45a5488583be 0x295429d83b30ed2 0x2e8c22884810b0e 0x162c46789e3142e) (w 0x128c39c85f7174a 0x250a2fbc76d0ee6 0x17dc4f1c93d174a 0x1c4a2fbc7730376)) (q (w 0x2f0a55dc97b0c76 0x220455d8b4b8c92 0x38c25688271126 0x243437c848b09e2) (w 0x25e43f38ac112ea 0x317439e847d173e 0x25ac458897112ee 0x1db42fb897d1302)))) (q (q (q (w 0x152c25187390ee6 0x2614560890e8bef 0x26161ca83b28fcf 0x25d21f8c3c107e1) (w 0x161a55dc6f90df6 0xd8a5acc4330876 0x2d6a624c53f0a82 0x150462481ad00e2)) (q (w 0x6b45bb82c296b7 0x162c5ad858708b2 0x280a5adcb59086a 0x23f25bbc50109e2) (w 0x214262ec5010a12 0x1b741af48518dea 0x24414b835f86ca 0x2d645ad819d03d2))) (q (q (w 0x2e9c61c43658b16 0x21c43d14b5b8d22 0xe343d580808f47 0x10cc21d858e871b) (w 0x138436a84e68867 0x138634b87648877 0xeaa273c0df120d 0x1aa23d5c087010a)) (q (w 0x90c30a48718d06 0x31963858acc974f 0x1e763ce888d0f89 0x1f1628285011399) (w 0x1aa23cec79d0101 0x31f452e4c6f8d22 0x69c1b24c878e72 0x162c1ca83b303e6)))))) (q (q (q (q (q (w 0x26444028a9a86cb 0x321c47e80df06ca 0x25dc5098a170df6 0x1ce43b9876d119e) (w 0xd962fb87c50946 0x24f2402c2530509 0xd960dd83650ee6 0xb0a643c4a70955)) (q (w 0x2b0414f87351902 0xa243f983509903 0x1b4c43f866f1136 0x1da43b187130702) (w 0x2e7c35485bd0c72 0xf241d84c898d1a 0x238c4e18c809917 0x1da2640ca43072a))) (q (q (w 0x11ac23489f3072a 0x1ac54c4c819902 0x2b044e18a55073a 0x323e32886b0991b) (w 0x1f7c3bf8a1f0b7a 0x266c06f836f0612 0x1dfe16f854b120e 0x1dfc52a8483173d)) (q (w 0xb123bfca43191a 0x1f7c0358a1b0486 0x28a41b780df14aa 0xd2c3bf89971206) (w 0x290c2828c810a96 0x32223bfc1f7076e 0x2b0438d836f0e5e 0x22e445a88db11c6)))) (q (q (q (w 0x1bec2828c810efe 0x120c52a477f85be 0x1f7e5608b9f1486 0x25ac458897d1302) (w 0x274c3ef89d69903 0x32043bf88bd133e 0x119435689ea8eff 0x1dfe3bf87df88d6)) (q (w 0x12c431c8c8b1449 0x2204416871317ee 0x1f743f188931096 0x38c4188309143e) (w 0xb7c37d892906f6 0x5fc1b14c818a0a 0x2c36b8c491913 0x16fc0f6873d0ece))) (q (q (w 0x32041ca87330766 0x1ce425184330a96 0xa5c36b8360991b 0xecc2df8ab10ece) (w 0x236c51483950e66 0x275c39e89849923 0x10cc6488c8d117a 0x243a646c7390946)) (q (w 0x243a648c37b06de 0xa2418480e318e6 0x1ffc15f87f30fca 0x21fc445821f1136) (w 0x1ac431c871316d6 0xecc1c08a550906 0x1640a94c739922 0x32564408bf69927))))) (q (q (q (q (w 0xb7c37d873d18e5 0x1ce425184330a0a 0x224c64a88d698e7 0xc2446987dd1796) (w 0x31cc45280e31062 0xb7c2a585051902 0x314c4ef4c739922 0x12b431c84890916)) (q (w 0x1bec2a588310e26 0x1b6c62b49df81c6 0x23cc2d0811d0baa 0x13ac27885091396) (w 0x212c440882d13be 0xc243ee87e31126 0x24544eb873d01c6 0x128c2198c73117a))) (q (q (w 0x323464882df0e72 0x288431c8c8a823b 0x20b45fb87130962 0x1f8c449884b1102) (w 0x20c41848a1b0fba 0x274c492850501c6 0xb7c6468c91023a 0x1daa08ec54b0df6)) (q (w 0x2fdc389897b0c72 0xc243ee88931102 0x1414458854b0f5e 0x86410b86e48ed7) (w 0x259c170876a905b 0x1cf41bd80e3130a 0x22c44be8981121a 0x1dfc219811d12da)))) (q (q (q (w 0x17dc25187390eda 0x1db44a3411d86ca 0x1dfe32087128ed7 0x1da452a84830d59) (w 0x251c34689df98b2 0x2b0445489430eda 0x6ec08e89371266 0x32544a04ac186ca)) (q (w 0x250c3ee8bcb1126 0x1db4184893f128e 0x24241bd80e31062 0x24d416f85051582) (w 0x17dc1b2811d125a 0x233a08ec1bb0a96 0x1dcc50b43658ee6 0x20c63b98a128bef))) (q (q (w 0x2914560c4510d59 0x1c2441886950eca 0x7cc0f485f70122 0x128c5ac84350766) (w 0xe6c50b44358e72 0x4743b9876d086a 0x87c15f436586ca 0x17de19f83b6886b)) (q (w 0x262c627483183ee 0x4744188364948b 0x20c61a083b686cb 0x2d6639c84a318fa) (w 0xc01f811102a5 0x30b25e5c00b0082 0x224c44087130c72 0x120c3d78a9b0fba))))))))) (q (q (q (q (q (q (q (q (w 0x266c63a850901be 0x1db463d88e3120e 0xe3c648838f0736 0x128c219858b0a96) (w 0x1c2419c4c2d8e72 0xce6020804311c6 0xa5c627c4590585 0x312419c8ab10b1e)) (q (w 0x10cc2c582f70766 0x304e60983088b1f 0x224c3f28827904e 0x1f9644588810ffe) (w 0x1d9a3eec7dd104d 0x1c4a413c53f0a76 0x30b46284c538fca 0x1ed40a24c5796b2))) (q (q (w 0x2c9c3ee81151126 0x241c558850901be 0x2ac23eec1df11c6 0x1b7419c833104ca) (w 0xcfc3ee87090ece 0x163c6488c570b7e 0x152c5ac8c2d0eda 0x1ce425184330b16)) (q (w 0x1c3c09983328867 0x4741b284328267 0x20641cd876a86cb 0x4760dd811d06ca) (w 0x21b20ddc3590579 0x10c43438817111e 0x454187bc86cb 0x1cd41b0443382ce)))) (q (q (q (w 0x163e14d83608b17 0x173a268c89b09a1 0x1a1e2d0847d0a2e 0x2054446886b0cfd) (w 0x4c419944318862 0x1ef636086008cff 0x1d123eec6d90c5d 0x17ac10e4815912a)) (q (w 0x1fce44d87f2902f 0x2a04303486b8fb6 0x1a0c310488d910e 0xa7614e82be9507) (w 0x9f25acc0c70361 0x1dec0004c2d80a6 0x315e13382da8ef7 0x20262cc15f0365))) (q (q (w 0xfec60d47a38f46 0x122c08d84d49837 0x1c2c1fd862c98e7 0x32062d085d098fb) (w 0x322e4ca863f130d 0x2b22646c5db0c41 0xfc0a74ac98082 0x31161698c44829f)) (q (w 0x1a8a1ffc3c307fd 0xf0c1fe46a388d6 0x10061e1840087fb 0x16ca2d7c4690b5d) (w 0x11ac35045b388d2 0xfbe1e083ee8d43 0x28ca234c4690b61 0x10c13545b196ee))))) (q (q (q (q (w 0x1a76235869c84d7 0x4e2167c2cf1555 0x10409a41398082 0x4ee020813a826b) (w 0x121209bc041026d 0x1194243448588ca 0x18601f806088cb 0x2b3a1f6c3c107d9)) (q (w 0x1bb453644878de2 0x11ae2358c469467 0x482536c64b1881 0xe409141218072) (w 0xfde01e83f68247 0x13a1fcc03d07f1 0xdc028404f806e 0xf6e1dc83da80a3))) (q (q (w 0x16522cbc4610b2d 0x11842cc459588c2 0xf761dc83dc8b33 0x1792344c4630d11) (w 0xef424a45e5877e 0x97601d825c892b 0x2c4212dc03b04b5 0xcfc5924aab8c9e)) (q (w 0x2c963288b5e959f 0x2e6a5afc2e7171d 0x18ec5ce4b778786 0x2e6e24c8c20971f) (w 0x2d9a3f3c98b0fcd 0x191c1d84b6783fa 0x2e763828c5e8763 0x2aca610c655187d)))) (q (q (q (w 0x1c2c32f4ab38696 0x29ce1e38a728cbf 0x31ca265c5090995 0xdc54a4c4189e6) (w 0x2c665968b18952b 0x2dc2574c3c715d1 0xf045ed408f811e 0x2dc62788c00965b)) (q (w 0x2efa1b2c46306c9 0xe45434bbf8e0a 0x49e1a18126950f 0x2544c3711511) (w 0x1e4c01040018f0a 0x1e163d080808043 0x2ca040c7a50101 0x1f2c10540b38f52))) (q (q (w 0x1e863e4820a8f27 0x1132105c7cd0415 0x207c22647a59042 0x12564118494889b) (w 0x179229cc8390a71 0x219c33145e5909a 0x198e43486628f53 0x1b123e4c8790d89)) (q (w 0x226c05946c590f6 0x1e8644d87a08167 0x1ea229cc89b0a71 0x21d440847a99136) (w 0x1f3643a88608f97 0x1e923c9c8750f25 0x212c40947a590ea 0x204e42588349023)))))) (q (q (q (q (q (w 0x1f223fac8930fe9 0x1ffc3ec47c99126 0x863ff80208fb3 0x200a105c7ff0415) (w 0x223c3bd47ff911e 0x200e4478b808ef7 0x1f42404c87d1011 0x21f42f247d190fa)) (q (w 0x207e42388448bcb 0x202000c8470001 0xf1c00a4081908e 0xf061e08014878f) (w 0x521e2c3c50029 0x10f400a43c38786 0x20864d18014887b 0x52411c99f0029))) (q (q (w 0x270c00a48359266 0x21164d980149073 0x52423c9130029 0x26ac00a484b936e) (w 0x21864a78014909b 0x52433c96b0029 0x26fc00a486991e2 0x21e64d7801490eb)) (q (w 0x110a00ac9bb0029 0x2422140118022 0x4e00984428013 0xfda221c8b90885) (w 0xeec1fc43f78776 0xfde22f83f68777 0xffa1ddc45f0775 0x119c1fe43f988ce)))) (q (q (q (w 0xffe233840087fb 0xf0a167c043059d 0x230441043c3808a 0x110e46184428803) (w 0x2e6a233c46716ed 0x22f441148218e56 0x20d645488349047 0x211241cc8e31071)) (q (w 0x2294423484591a6 0x212e46b884a908f 0x269a426c8cb1099 0x22b4430487b918e) (w 0x219e458886690c3 0x21d2434c8a110d1 0x233c43c487591be 0x5646d801490f3))) (q (q (w 0x23a43ec7031881 0x191c5df408f8112 0x1e2e1ce878a911f 0x21ea449c3c10991) (w 0xa7c004889b8022 0x10f2452c9db0536 0x1b4c31a48a982f6 0xb7c19446318c62)) (q (w 0x1b3c37184c89173 0x231e17e83669187 0x2ca4048816d06bd 0x244e376861291e3) (w 0x2c72499c6d7167d 0x1ccc1b0494f8e66 0x1cdc454836292d7 0xb0c22b84c8933f))))) (q (q (q (q (w 0xb9454249a3989e 0x1bb451849a785c6 0xbfc17e843c9357 0x1bb42f486e4935f) (w 0x138c38583f89367 0x142c47949b78876 0x143c4e649bb8a1a 0x23ea4dfc9bb11fa)) (q (w 0x23ca4e1c4f90a1e 0x275a4e1c9c3157e 0x1fa2518c9070a1e 0xb7c45c830914a2) (w 0x280c27e88fc957f 0x14344344b1d946a 0x13f44264b3f90f2 0x162c0094b7790d2))) (q (q (w 0x1b2c5b7429b8536 0x55413881568b17 0x9c6129832b022a 0x13125b7c4830bad) (w 0x18b25c0c6c90db6 0xc9a5cdc7050d2e 0x204c26b46fd8dfa 0xf442584bbf8fde)) (q (w 0x51c56c8b5e97b7 0xe042c9876695b3 0x226a600cbe110fa 0x44423489b8026) (w 0x445724c418026 0x444344c478026 0x4c41a4c5f8026 0x4545af4c738022)))) (q (q (q (w 0xbd40778316992f 0x326e17988749933 0xc225acc15f16b1 0x244304c9d81be) (w 0x12b264fc0130022 0x246394ca1891e 0x123c08b80b298e7 0xa442f187a08167)) (q (w 0x7540ee85488f43 0x311e0048c469947 0x12b2109c2130dc9 0x1edc54e887d0b6e) (w 0x140c3ed87e317ae 0x2f9a652c11b0916 0x156c256424f849e 0x12c2653c50301b2))) (q (q (w 0x2f5c3d94ca994ea 0x2400888668f67 0x51a655c9710026 0x255464f4cad822a) (w 0x327e42c860292ab 0xde01c8037028d 0x3102657c4790d61 0x58c1aa4c418012)) (q (w 0x226e004889a9963 0x32ce1f086450c15 0x12b262dc3e118b5 0x134265ac48d0a9a) (w 0x79a65bc3bd077e 0x14bc256479d8f3a 0xee4257452f891a 0x14bc2ca4cb9877a))))))) (q (q (q (q (q (q (w 0x154c29785389977 0x1f52297c48d02ca 0x20f42b245398ef6 0x111c257483d8f06) (w 0x11242584447895a 0x1fee00087fa997b 0x32fe1e283c70dc9 0x3306177833b062d)) (q (w 0x317a41ec4471079 0x317e47b87290e56 0xbbc661c33b0629 0x331e1708c9c998b) (w 0x3326394872b12a9 0x2e62665c47d0ba5 0x27ac6354b998df2 0x31ae23c85d293d7))) (q (q (w 0x1ca447b800918bd 0x276c44d48f78e56 0x2400888749137 0xca24edc9ef0026) (w 0x1bbc50e49ef870a 0x333619d83b698bf 0x52a5c2c70b1709 0x1bac3a54ccf809a)) (q (w 0x334e24e86e499a3 0x2b5a66ac39b16f5 0x335e4f289b111a2 0x32e601b8cb915ad) (w 0x33661de83b90955 0x21e266dc2f510cd 0x337648f80ef0202 0x27225bfc39b16fd)))) (q (q (q (w 0x12342554cdf8a1e 0x338e1c3835699c3 0x339660785df1509 0x339e346872f0ec5) (w 0x27be173811913dd 0xd4a674c5dd0bfd 0x3bc43d41b98372 0x1a3c3564ceb8202)) (q (w 0x33be24784ae99db 0x283423e85170bad 0x182a678ca1713ae 0xe0c3c24cf38d9a) (w 0x13cc5b14385870a 0x2c4e2798b1299eb 0x33de2ff86bf0955 0x131a34cc6990ec9))) (q (q (w 0x2ae267cc6cb0dbe 0x33e43084cfb8b42 0x1ab267cc6ed07c6 0xbec1e04cfd88f6) (w 0x124c5374cff85f2 0x11e42eb4d018922 0xc41f74d038ae6 0x341e2608d05898a)) (q (w 0x4d2684c7cd0fd9 0x2d841854d0b839a 0x2d9617b8b6496c3 0x141a686c02f0215) (w 0x1ff2283ca5114ea 0x5c41b14d0f847e 0xbf42c74d1185fe 0x5c00c8b608b1f))))) (q (q (q (q (w 0x344e116830a96c3 0x188c3bd880707ed 0x345635a848b091e 0x345e4b3871b12fd) (w 0x131a68cc3eb0781 0x91c6174d1b8a42 0x347e2bf8c469a3b 0x18ca690ca7b1685)) (q (w 0xbcc68c4d238bce 0x346618c8c1f05ea 0x182a692c81310c5 0x349e3a48b2d0db2) (w 0x347a694c1e50289 0x2b5268fc98b0ada 0x1b92695c2f3067a 0x1ecc0a24d2d892e))) (q (q (w 0x1ca468f4d2f89aa 0x12aa68fc7490e9a 0x34c62ff885590aa 0xeda699c0df157d) (w 0x140894d3583e6 0x15b43a5410d821a 0x37c6528c9c8227 0xcc1f64d3785be)) (q (w 0x34ee548861e9a73 0x1b9269ec3e51751 0x1afc30f4d3f8bda 0x350e24b84c09a83) (w 0x187c6a2ca911019 0x122c2694d478816 0x352e1e4860a9a93 0x2d3269ccd390c15)))) (q (q (q (w 0x2d409a4d4d847e 0x353e27284df03b6 0x131a56dcadb1171 0x195c5374d51818e) (w 0x1ef63de83069aa7 0x1dec4d380cb0611 0x131a3cfc79f0f0a 0x17ac1354d558daa)) (q (w 0x3245424d578bce 0x46c1fa8c609ab3 0x1b0c26b4d5b8e02 0x4d40ec87669abb) (w 0x137c21d86db093e 0x1b04311443b8b42 0x20cc3f887cd0656 0x188a3f8c701106e))) (q (q (w 0x1b0c35f832b1a12 0x13ec1fa87f109ae 0x4d23f8c7010236 0xfd426c483783b6) (w 0x37c5568c9c9a13 0x2ab6279811b05be 0x26546038b231929 0x18e4328864b1326)) (q (w 0xed45db87689abf 0x357e6af8996976f 0x265c6af8655130d 0x1dcc58889909abf) (w 0x265a6b0cd5f132e 0xd2c4764d638d62 0x2fdc43f8bd71ab6 0x1c244c7899512ce)))))) (q (q (q (q (q (w 0x1da43b38b7b0d22 0x11e452a8c4b176e 0x261c2828d630906 0x26444c588b51ac2) (w 0x1db44cd89970ee6 0x1a543544d5b9abe 0x22d424180911ac3 0x21fc5fb4d639316)) (q (w 0xfd42698bd71acb 0x261c6b18bc3132a 0x13c437c85a50b26 0x2c442d0898f0916) (w 0x265c3b989911ab6 0x356e6af876d1336 0x1de430f86b90e89 0x357e43f88811522))) (q (q (w 0x11f42ea873d0b9d 0x16842888ab907f2 0x2e944c84d638e0e 0x1c4a6b3c9970ee6) (w 0x35ae5c78d6994ae 0x102a6b6c6550d5d 0x19442e9846d1a96 0x134c4c985930dda)) (q (w 0x176435f85db0a96 0x1a5430f8d5f1562 0x13e464586f70d06 0x358c4c7898707ea) (w 0x265c3b6899b0c2e 0x22d44c587731322 0x204443f8a9117ae 0x356c4c68d671112)))) (q (q (q (w 0x23b435e8be09a97 0x17542a5851f0e8a 0x259c55884830d02 0xe041cd839d14aa) (w 0x26444c588b50ed2 0x1db44cd89970ee6 0x13026afcd5b131a 0x312c1e487650d8e)) (q (w 0x11e42e0840b14aa 0x152c356846d0906 0x134c24486bb0e8a 0x20446a58d5f0b26) (w 0x22245478bd70ef2 0x1bdc389887f1102 0x261c1fa84f91916 0x185c6b1898f1ace))) (q (q (w 0x1db44cd8d5b131a 0x262c3b98991132e 0x192c5e14d4b916a 0x1d9462584791ab7) (w 0x357e38286911316 0x357c52a84831ab5 0x262c45a8d4b132a 0x266c4cb87731322)) (q (w 0x159c6234d4b8eda 0xeda6adc98b0ae6 0x4744a58d5f868a 0x1d843408d5b131a) (w 0x2ac424186ad0d1a 0x262c45a839d14aa 0xb7c06b8ab49ab7 0xd14287894b0e26))))) (q (q (q (q (w 0x7fc5e783b511da 0x35c2878a40956b 0xd2c4a588ed05be 0x17146344a41868a) (w 0x2ede1da8bb71562 0x1a5435685c50ed1 0xa644974d639562 0x264c16d8c470cf2)) (q (w 0x11e432882730b3a 0x1a5435686a90ed2 0x169404842739316 0x359e35687690906) (w 0x8943388d0109a1 0x264c43f85f9045a 0x18e4328871316d6 0x263c557844509fa))) (q (q (w 0x16742d08091188e 0x22cc4c189890b4a 0x1bec1a588ed0e76 0x259c1a2894b05be) (w 0x9cc6b3868d067e 0x26446a58d5b176e 0x265c45a898b0ee6 0x261a2fcc76d1336)) (q (w 0x18e432a87e7156a 0x259c37d8aaf0d02 0x262c6b18bb7067e 0x29043f3473b916a) (w 0x195435289870ba6 0xcfc4b386fb0c72 0x2ad60b785488d4b 0x1d9c48787e70daa)))) (q (q (q (w 0x322c6258c471482 0x1ac423e8479130e 0x17e439d80910d4a 0x9cc6b3868d0d22) (w 0xcfc4b386fb1ac6 0x356c4c588b5176e 0x265c3b6899b1a96 0x2f02139c7731322)) (q (w 0x2e222fcc6910e0a 0x190c62a46a58dda 0x1f9e1cd83ae8e77 0x21c2520c6e91a3d) (w 0x295441348718caa 0x1dc43a4899b0d8e 0x120462389910e56 0x262c45a847508fa))) (q (q (w 0x1d2436387649713 0x26643938a550d1a 0x26443b887731336 0x262c45a847d0902) (w 0xd144a54bc18d62 0x31563b88a7a9897 0x2e263a68b890d61 0x17e65a585f91741)) (q (w 0x2e225d0c6e71a4d 0x115c1f64b899782 0x1834162802d0dda 0x2f062f382430762) (w 0x242645c47d0d5d 0xe044424d1f83d2 0x349e34586a8910b 0x352e34585ed0c5d)))))))) (q (q (q (q (q (q (q (w 0x31f26adc34504fd 0x347a63ec68b0bda 0x1b9c3054d1f83e6 0xf3c58a4d678bce) (w 0x359e3218d669adf 0x180a6b8c2251509 0x2d1a6b9c3070d82 0x192c61c4d758e0a)) (q (w 0xcd43718b0e9873 0x35e638384de9aef 0x5626bdc2731331 0x1d926bec15d039a) (w 0x18026bfc69b073a 0x20041ed4d8194ae 0xe742fc43db8eee 0x20063938705168e))) (q (q (w 0x2d1e1e785050f01 0x33526c1c37b04e5 0x263c4b3899b14f6 0x335637c86fb0dea) (w 0x1b0c4c68c0b0959 0x222c55e830b1482 0x354a6c2c88114ea 0x311c247848d07aa)) (q (w 0x15e42b484ad0962 0x22cc4c189890a96 0x29044c6874d1316 0x35c6c28225045a) (w 0x1d32459c88114ea 0x14244c68d538aea 0x319c47688b31b0b 0x261c58889969167)))) (q (q (q (w 0x26626c3c6390c82 0x22ce4598d839b06 0x1c4a6bfc7051afd 0x33544598d871b0a) (w 0x319c47648b39b06 0x1dcc4c848b39166 0x17746724cd59166 0x360e3258c6e99cb)) (q (w 0x1bec16f837716d9 0x1dc46c1899a96db 0x36164598991132e 0x263223dc47b0d61) (w 0x220453a8c051482 0x33544cc89870e26 0x18ec37b88b31322 0x2e226c2cd85132a))) (q (q (w 0x26644cb8d850caa 0x1a545224b8999aa 0x2f3c55987070eca 0x263c32a8c6f0f16) (w 0x143427a898711da 0x265c4cd8b890a16 0x33544cc877114f6 0x262c45a88b31322)) (q (w 0x1b046c087129167 0x1afc2ff48b58d6e 0x1bc442d498f895e 0x2e260718b7090b7) (w 0x335616f86fb16d5 0x128625080b70a91 0xf0c020870714fd 0xd4a53fc43d109a))))) (q (q (q (q (w 0xd1c5834d8186e2 0x1c1c6694b0785ea 0xdd44944cd38e62 0x1cdc4ed4d859336) (w 0xfec31a4d878e5a 0x341a31ac70b0c9a 0x125c28886e90aea 0xcbe19b832e9b13)) (q (w 0x259219bc9191881 0x287c4eb8a01180a 0x8dc1e186329233 0x3042620c5e70492) (w 0x35c47c4c1185f6 0xbe41e14d8b81c6 0x363e2b18cf49b1b 0x18da6c8c02707e1))) (q (q (w 0x1d9a6c9c5ed0d16 0x4da6cac59d0e62 0x1b643094d9783a6 0x2cb63738b2d0e92) (w 0x2b5c0b3872306a5 0xa1a0b3c7a30f7e 0x17c14347bf80ba 0x24409683329b33)) (q (w 0x1d92096c2fb18ea 0x36761ce8d9b8d2a 0xa126cfc38f075d 0xf026d0c03f0086) (w 0x368e26284c101e6 0x16226d2c2470c19 0xbcc58f4da78882 0x8d41228838963f)))) (q (q (q (w 0x36ae12482869b53 0x17463a4dad80ae 0x36866d08331050a 0x24aa6cbc0bd1b2d) (w 0x25126d7c36f06e6 0x36be6d7896306d6 0x13226d8c2690669 0x13226d9c49b016a)) (q (w 0x36d653181030dbe 0x2b5240dc2f91035 0x19943724ad585f2 0x9fc01282849b6f) (w 0x188c69284d69b73 0x1ae637f86b90d76 0x349613283a70661 0x36ee02080430669))) (q (q (w 0x131c262845507dd 0x16042b780089b7b 0x298c1f58db50bd2 0x8d412283c49b6b) (w 0x1d8c0ee85ae9b7f 0x214c67b4dc18eca 0x20a63a288951052 0x369a6e1c2fb026d)) (q (w 0x3645c84da78872 0x347a6e2c48b0ac6 0x371e1db83af073a 0xfb26e4c2930cc5) (w 0xf4c5374dcb8062 0x11c42084dcd879a 0x18f42ed87b89b9f 0x374614987a88f73)))))) (q (q (q (q (q (w 0x300a56ac00f15a9 0x14c1434dd381b2 0x37562c2874c80a7 0xbdc13283a10661) (w 0x31d409980908743 0x21c0308ace9baf 0xff602283fc9bb3 0x9946ec802504fd)) (q (w 0x152c5ff4acf959e 0x348e3238d229bb3 0x376e1d78d3518e9 0x377608180f110c1) (w 0xf8c6efc6531755 0x378e329860a9bc3 0x1b4c134864d1b41 0x9a43268b0d0dc2))) (q (q (w 0x1c3c6cb4b0d8e1a 0xe3c17b83309b43 0x379e1e784ae9bcb 0x37a6134870d1a45) (w 0x37ae36986c70c19 0x2f5c5488d4109ad 0xd9c1c882a69a83 0x3c0028441133e)) (q (w 0xa9a0bdc17b05fe 0x267e1c88367041e 0x2a422d819d02fd 0x14019802506c6) (w 0x18f4300402580d2 0x113c23240698bb6 0x4c008883888b7 0x15cc009446593e6)))) (q (q (q (w 0x13dc6944ded8ace 0xf8c26344f78236 0x37c614f83669bdf 0x3ec6f9c2450631) (w 0x1b4436387489beb 0x37e614b83609bef 0x2d0c2a58a3b0c15 0x28ee36886c70da6)) (q (w 0x11964f9800908c9 0x6c403881711071 0x1141fc49f3836e 0xffe02283fe87f3) (w 0x361a233c04508cd 0x262c6234d878e6a 0x24de49b8c729317 0x33aa5cdc5ed1735))) (q (q (w 0x192463e4c47820a 0x30463878c1098e7 0x2e62047c085011d 0x179c6594b9989e2) (w 0x2fbe2f38bee98fb 0x34925e4c7071791 0x194c6d64cb38e12 0x301e31e8c0699d7)) (q (w 0x5ea692c6ed1bc1 0xba4059417b8e6e 0xba617587a08167 0x2d6a3d0c2e11845) (w 0xcfc5674b5b8e0a 0x308e3768db4959f 0x310256ac00d15a9 0xbf414d4c418c8e))))) (q (q (q (q (w 0x34663768d188537 0x34aa680c3bd1a01 0xee41ed4d2b801e 0x2f063218bc087b7) (w 0x4b26d6c33f1bb5 0x1bc46d1412d8016 0x2c3619f8b0c9b47 0x14ba6a0c6ff1a81)) (q (w 0x3945b0452f8e4a 0x28e63818a3896c3 0x37326dac64918dd 0x1afc68a43b98772) (w 0x10c02286309a2b 0x5ee005817a9b9b 0x34aa059c0cd0165 0xef468a4d2b801a))) (q (q (w 0x324e1a58c92877b 0x345653d86e90225 0x30d2679c6df19e5 0x156c071848b09da) (w 0xa7c345866e9bb7 0x168428c85d09bc3 0x37f61a083329bf7 0x1d22307c49f0c1d)) (q (w 0x1dc44c04dff8dd6 0x380e14b82bc9c03 0xb12702c11d12fd 0x38260d58e07805e) (w 0x25fc3b8857d12ed 0x383613b86a89c17 0x16141db8cab0cd2 0x252408e897f0ae2)))) (q (q (q (w 0x219c07780f112e6 0x6ac16182c5041e 0x25fa107ce09034e 0x2a7c3a24e098ee6) (w 0x219a186c71b061a 0x1cd41b3821105fe 0x383e08e8972953f 0xbc4a4886701e2)) (q (w 0xc3433c8979046e 0x87c2a58a9f12ce 0xde406381a1005e 0x2a7e4a4820f125a) (w 0x32aa708c4bd0c15 0x383c709c5810ade 0x43a54fc949153e 0x1b9c128834b001e))) (q (q (w 0xedc65587290e92 0x25fc2c185710b0a 0x83c0d3802f153e 0xb8431d8b6a84a3) (w 0x2df4280897b17e6 0xd9c345868d12ce 0x1d2436586cf0cde 0x32ac4bc87290452)) (q (w 0x15c42c28b2d12ee 0x24b40d089710afa 0x231a54fce05041e 0x8a418648c78e6a) (w 0x25e2186c3790cf2 0x231c4b3830d1226 0x384c4bf88670be2 0x160c08180f1097a))))))) (q (q (q (q (q (q (w 0x152c1288a9f12e6 0x83c49681a1018e 0x1ca465541a19292 0x15c42c28dff04a3) (w 0x244e3b68980918f 0x1a343374a9f8e5e 0x25fc2f88a9f1226 0x38163b98976953f)) (q (w 0x684463897f0ad6 0x2a7e54f8caa9c27 0x384c54f857b1c09 0x3bc43388c712fe) (w 0xeca0d0c1a10202 0x161a433c2a905a2 0x10e4220866913be 0x244c2c3c98510ce))) (q (q (w 0x25c408288c712fe 0x68410781a71162 0x2a7e53a8c1493bf 0x12fc4b9811d1c15) (w 0x30564c089df1292 0x15c42c282510e91 0x944489897e84a3 0x12fc7084c15982a)) (q (w 0xc342c389790ca2 0x24b4063854b0e72 0x19ac4ef894912ce 0x25c4458898510ce) (w 0x6840d3820f182a 0x1f945278712861b 0x25dc4b985010f5e 0xc344bf857d0b06)))) (q (q (q (w 0x26145be88670cd2 0x6844ef8949182a 0x152c06381a7041e 0x1e3c5d782c48343) (w 0xd3c00787f7054a 0x2840d6815f0302 0x29544b386ad05c2 0xa241c081dd072a)) (q (w 0x1d8c33787651a3e 0x22c44b8868d1b3a 0x231c4a481a11c02 0x32ac36486c70d96) (w 0x25dc12885710b0a 0x1df20d0c97f0afa 0x2df452a831d1c1a 0x1a346ce89850eca))) (q (q (w 0x22c44b887711302 0x68436486c712ee 0x32ac463894904a2 0x25fc2be85850ae2) (w 0x347c6ce8e008343 0x25dc36386c90342 0x25c44bf857d04a2 0x7dc70241a19162)) (q (w 0x6842bb8e04834f 0x19e41e78828841f 0xa9636c876684a3 0x83e1078e0f0341) (w 0xa8e1c882a306c1 0x336a186c08110e5 0x38140d0431d85e6 0x83c6af89488343))))) (q (q (q (q (w 0x1da20d0c1a103ee 0x1564258420f8d1a 0x12fe0ba81b2869f 0x244a2c3c64b0d45) (w 0x22c4335c3b314aa 0x1d344bf47af92e2 0x222a3d7c1a10f5e 0x14144c74867966a)) (q (w 0x6843a648c7879e 0x277e3218bc29227 0x1ab43b085d31c09 0xd4c0af81b30142) (w 0xb8454d87db0fe6 0xecc4b38d170702 0x31c3d781a1130a 0x244c4bf892d06f2))) (q (q (w 0x244c3b6897e966b 0x2cd45d7c98116fb 0x2cd61db83451292 0x25fa5e1ca81171d) (w 0x151c2e989131c0a 0x2cd40db80a10362 0x32aa489c7af0342 0x2df44c08913173e)) (q (w 0x2cd40db806d0142 0xeca3d7c1a10f5e 0x244e0af83530702 0x2cd63ed87f30366) (w 0x2cd4335c06b0cd5 0x22c44b880c71536 0x25241b782e11a2e 0x1ebc3a6897f1abe)))) (q (q (q (w 0x6da59ac9670342 0x22c44b88b350cd6 0x6843d7874d12fe 0x19ac4c28bae8cd7) (w 0x30c43278cf28cd7 0x25fa3d7c6ed0992 0x684335874d034e 0x69e3998d9c8343)) (q (w 0x1d2a335c6dd1b39 0xe441af497188ee 0x25ae1ca896a966b 0x32820d0c1a112f9) (w 0x194c1f64b7d819a 0x1b3424c86130c1a 0x26bc5ba46138dbe 0x1bf25bac1750e6e))) (q (q (w 0x27c03b46fd870e 0x13025d7c1b1036a 0x216a60ac3df0b02 0x1ac59442398472) (w 0xb7c5f04c31801a 0x33ce3968b6899b7 0xa6a68bca5715dd 0x1c5ba80731862)) (q (w 0x1ddc3cc429b801a 0x3364069877a96eb 0x38062d083fc9863 0xc92552caa50289) (w 0x310a192c32d0d6e 0x37c47f429b8536 0x7140a2432d93f2 0x34d459483ae8d6f)))))) (q (q (q (q (q (w 0xd143758b1e9c0b 0x383e0a783b69c17 0x2f0c3f04e118caa 0x19441238d5a9787) (w 0x385655387a09c27 0x1c4a21dc7070875 0x223628283cf111a 0x1bac6628d0d1981)) (q (w 0x1bf617386fc9a1b 0xb1270bc23f185d 0x30ba70cc2410052 0x1d3270dc0c7043e) (w 0x3dc1894e1d8afa 0x388607d83129c3f 0xcba711c49b0789 0xd8a6d0c3311b42))) (q (q (w 0x1bbc125499f933e 0x38961fa84d28497 0x3882713c11b1a65 0x7c45a74e29848a) (w 0x38b61bb8a7c9c57 0xcda717c2ef0f19 0x38c62c1856d0afe 0x249c2c0856f13b5)) (q (w 0x4545b24e3393fe 0x38de28989aa9c6b 0x37862f687351bc1 0x9fa71cc5450dc9) (w 0xc42624e3b9882 0x191c71d4e3d8982 0x313c01781b69c77 0x60271fc073057a)))) (q (q (q (w 0x39060d681b70a82 0x390e4a383791455 0x1e2a048c7df0121 0x1f7c594478b8fbe) (w 0x2d5e3ef8b569653 0x29ca558c7df1561 0x1f7c0934a738fbe 0x1cf63ef873c824f)) (q (w 0xe9252ac7df14a9 0x1f7c1d443a58fbe 0x31d63ef8c748753 0x23c2009c7df0025) (w 0x1f7c00848f18fbe 0x263ef80088023 0x20025d0c7df1741 0x1f7c68f48018fbe))) (q (q (w 0x17e63ef85f89a3f 0x2eda6b1c7df1ac5 0x1f7c6d64bb78fbe 0x308e3ef8c229b5b) (w 0x4b26ebc7df1bad 0x1f7c596412d8fbe 0x37b63ef8dec965b 0x2c326e3c7df1b8d)) (q (w 0x1f7c14d4b0d8fbe 0x1f7e3ef8e048537 0x872702c4971c6d 0x179c306421d8cda) (w 0x20dc26f466d8486 0x38de348862e906f 0x246a0e2c1c50291 0x2b12722c9f70afa))))) (q (q (q (q (w 0x10c1974ac594f6 0xfe426f4e478082 0x392e34a80909c93 0x3936020804509c9) (w 0x422727c0131045 0x1a445e44e51816a 0x395624086b09ca7 0x242272bc3e90c29)) (q (w 0x15fc5a44e5981ae 0x244254e5b8dda 0x2cc272ec0110026 0x4c1e04e5f8d22) (w 0x398e2218e618022 0x2822732c3eb07d2 0x399e37c8abb1cbe 0x21e2734c7731421))) (q (q (w 0x39ae00880090026 0x2132736c57d0e95 0x39be00480110026 0x249a738c0c102f9) (w 0x145c2ea4e7386da 0x39de00880149ceb 0x2400883c31571 0x37b62b985111bda)) (q (w 0x30526c6c2fb1b19 0x28a260ac4970a26 0x1e9c0304e798dea 0x39e432582851b72) (w 0x2c3419f8269027a 0x1be45068bf310a2 0x1dcc51547a78dea 0x39ee73286109cf3)))) (q (q (q (w 0x38c47194e7d8e62 0x36346914e318946 0x19044e94e7f84d2 0x15fc7354e819436) (w 0x298c73f86e49d07 0x26ca742c6470bce 0x36e46c64e878e5e 0x363637082690c66)) (q (w 0x1e9c744c33f0fcd 0x360e6c1897c9d17 0x1e9e37d87a71d16 0x3a3637b86f9140d) (w 0x1bdc37d8e8b12f5 0x68448647a78f4e 0x1a5c2f686368343 0x1f763ee8bc89d17))) (q (q (w 0x3a3e32586910c61 0x18ba6f6c5671bd9 0x1f72233c63708ce 0x142466f47dd8c96) (w 0x1f7634887dc99bf 0x14440fb85771901 0x3a4e1ca8a429d23 0x2f9274ac5a70ecd)) (w 0x363419a4be58c8e 0x57274bc34304d2 0x24020f7c05b03de 0x74cc8fb0dfe)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14942159955973048942596),(4,128657491853445),(8,128657491853459),(9,128657491853475),(10,131952268165252),(16,130868728892618215167950853),(18,2787889910604369205882404913006210515964403845),(27,1261056275853246471),(39,1188963496839159812),(40,1188989885118226436),(41,1044936279626752133),(48,900803498022609028),(52,13134568225872584187940),(64,14942214005766452543494),(71,1126002723126517919),(72,95668115996806),(89,15237393441090730926099),(98,63475652987732343903125651),(115,1703885825068828578298268649308164),(134,954862087519273109),(137,1139548161054564565),(142,121504424173621),(144,10256777031044749778962),(145,10256777044239291965458),(147,74355948493304302486552710),(150,9076626847213527654544),(153,7932955736791659724959),(154,819742003801809042),(155,963857191877664914),(156,963870386419859607),(157,963870386419851410),(167,109961968525449),(179,1924881752448672614255098183005977527084704378400391954438),(189,120409074008211),(208,12214255644),(211,1148553161084461231),(220,777463219196383572383053914143),(221,7047498504406129926284),(226,84628054283725385901481992),(247,65289410679056260041703569),(261,130869835760325128897200163),(262,127555698188424),(263,1148550411903025342),(265,75566940622992358264578211),(270,75868766168444007664091299),(284,7859128224800969089181),(293,1031423832416952468),(295,73753035317191153861173381),(296,20771662145633012960815346511126167597),(301,1324087980348203042),(302,1324114368627269666),(309,1035927981531652258),(312,6288081817707545731848874188267570),(313,102262970482746),(333,102815948365981),(334,129204227440803),(337,1126029112009703599),(338,1148553160145223870),(359,126456052408487),(372,124825391170226766032961571),(390,13540261456164526620678),(393,101167217803412),(398,819754649997312054),(402,1396149973036613654),(406,8412670144302153113621),(407,855785096552431766),(411,1053962173263609884),(412,855784546460819582),(423,102763306790159455309299732),(431,104466155389082),(434,33551602663466231138893870),(450,119686534117683002794442758),(454,311984466277949301900057903110),(464,1107988325019869359),(466,1148522920890466438),(468,1148522920622030982),(472,127008962543789),(476,2150185509078721673959301611405318),(477,179227241021511),(478,59485062437015105915108400262820184068),(480,887298196832829572),(481,109412279795844),(482,950348591616016516),(483,1022406185653944452),(493,207996898847158477818741964804),(494,11953940561512800755716),(502,954875284611965060),(503,1026932878649892996),(504,1026937276964839556),(507,179226167279687),(508,15436677319),(510,14362935495),(511,15436792007),(512,89070240825423),(522,74357129229057803381031049),(536,269902968788186869195566759980),(537,1825580282690812405835944039596036),(538,11611226149),(541,77077323008161509486805144),(542,986377388634980484),(543,1058434982672908420),(545,128657491853447),(547,12544182333624451440660),(550,126941195970631135958433804),(557,1080978822957408400),(562,1144042962843959422),(563,9076870067985174937766),(564,1144037465621479582),(565,1144045712361414830),(571,139105066270805),(573,132506722082961),(578,1008921229187940496),(579,117110337872019),(586,15052948535398095282194),(592,9224371956933029175443),(595,107598235323379625314517013),(601,73753035317186206864400548),(607,8117553783565672751244),(609,990910679573102740),(613,10330559516384881221640),(616,15237560108916392214578),(624,9408965512754416640190),(627,9371630605862749773845),(635,84628386433217747979804692),(643,126033652970117782307250201),(663,1022641234502095135462077472788),(668,10883876259756947587076),(707,9372031488361993412782),(709,1022438076189417620),(711,1126004372998037667),(712,1286297),(714,12913153249393756520478),(715,12913288357932669026334),(716,12913288357382577635358),(727,1008928926708973726),(728,123159665344601),(729,1144036915530088606),(731,693275741956238865851345977364),(754,14647192232167689969698),(763,1499296),(764,77078245457963981942931590),(775,9076798002144061104275),(777,8449595190089537060996),(778,127558718357668),(792,1071984270166769830),(794,1071983719337238694),(812,13134581738870691110980),(814,3088695),(815,70126220906306276448059542),(817,126941712560545388294848554),(821,1148553161084395695),(822,1099005867931246765),(831,74356870862036485904154771),(832,8892344075504718184593),(835,9408924968811891450057),(836,1648386740300103726),(844,9408965512754416304303),(846,1080995317913796782),(847,9076838520244976148658),(848,1144046262788341934),(849,1144045712696983726),(850,1044961022799683785),(859,84628054283725385901482004),(860,304564685535939171768556896278),(866,15790962431127678763058),(894,1396185707433091110),(906,132506722083013),(925,1148550411634647238),(926,9408924968811958116486),(934,2072796),(936,170981977817176),(942,15089787958356128956422),(948,140203706269886),(949,139649520476204),(955,14351864145614343290884),(956,3416445),(957,14499438098204019703812),(958,95118762942609),(959,1693418337856061513),(960,31435797948646748888268820),(961,14794766178158820032578),(962,14610172612439680614406),(963,3318039),(964,15089733908562725355524),(965,9408884439162077520006),(966,15369412786),(967,3449141),(968,102761941677051505598177305),(969,128451984121095870547787811),(970,3547417),(971,132506722083017),(974,237708063293524588113074192390),(975,3434420939639543337634424304236807586849013764),(976,1387141124380139545),(977,14794640053176776130566),(978,128452353245149422426816524),(979,974873),(980,124826092376219787239112746),(981,1144019321196298385),(982,3186967),(983,596756318203858484072673378452),(984,9003002020299303198868),(985,2810137),(987,3514649),(988,108203214751036999385817126),(989,3219739),(990,881506399244266231986502672420),(991,1044945626817921169),(992,3514653),(993,3547421),(994,123158724812885),(996,15385134061506068627506),(997,3481929),(998,3481959),(1000,3252517),(1004,3547437),(1006,77078097884011393877467302),(1007,102816686514310),(1010,113944653095951862753304596),(1011,17114267831),(1013,3449143),(1016,31435871731112846156939289),(1017,3383611),(1018,3416379),(1021,11695532999000167858180),(1022,1098981125765111972),(1023,3219781),(1024,9408979020804251000966),(1025,14499618272979467206722),(1026,127555697967143),(1028,3252551),(1032,3514697),(1033,3514711),(1034,15495828038946902474812),(1035,8449410519962276364451),(1036,1556663),(1037,1107989974287311011),(1038,15053020595190753755202),(1039,3318111),(1040,1139532766214004890),(1041,900808995714924616),(1043,1148553159742546110),(1044,20771662155537440301522509057554415676),(1046,9224480056517621768355),(1048,12282232985),(1050,774708206148550700),(1051,4990007617582793537179848369430674),(1052,1144003375592931454),(1054,31058292583779672107377354354880662830898529665044),(1058,1026909785281298532),(1059,729668911339962396),(1060,3514721),(1061,1035916984536039526),(1062,963859390498111574),(1064,17047142519),(1065,3449189),(1066,13171389648178554486852),(1069,959366238378950813),(1071,3449191),(1072,810737003167514676),(1075,1697886199932551188),(1076,729666712316706840),(1077,2580789),(1080,16174882927),(1082,1134996176338190460),(1083,936859234150260876),(1084,1008895386771816544),(1085,954852191243370580),(1086,12617996332616766644249),(1089,3449209),(1090,516129),(1094,35667296643781374205567012),(1095,1148557008972865765),(1096,25234210844),(1097,4949452701291341407418559786696836),(1100,3383679),(1101,1053962173800874068),(1106,65894279507321682803384404),(1108,8080516166485946712196),(1113,837725059920863261),(1114,3984965149813752881188),(1116,11437512784544503603222),(1121,990909029164671124),(1123,881516070650823149021578207252),(1144,6899866003371560403078),(1147,1139548708125474840),(1161,94906580495976993749688370),(1164,6896648207698118955661719977599005),(1177,135802438246554),(1179,1053962173263740972),(1191,140200283357338),(1194,1053962173263806516),(1205,140200283357354),(1208,1139544860908306517),(1218,17114292384),(1221,1053962173263855674),(1223,7221379650771543236786418746949652),(1231,75566497644411817886523546),(1233,73752334255336413226942612),(1235,14647012061241271173124),(1237,8449599696438547857609),(1239,986391134744920196),(1241,75566940582470409327886514),(1243,67103352950441143751065734),(1245,109961364119641),(1247,123158725328985),(1249,117661167190105),(1251,2793781),(1261,1135035763589218428),(1263,1148550411634647248),(1265,110512462102572),(1269,131957100593356),(1271,11437512782895235981337),(1273,5152276789468475225108085965226110),(1302,1004422576154566802),(1303,131956832239721),(1304,1144024266716463193),(1305,1040457422299799716),(1306,117657945514073),(1307,123159665246297),(1308,846844682090604492249562013718),(1309,841875700385885745652760748052),(1310,52594619603403980974112900),(1311,1085494516138827912),(1312,139102516625466),(1313,15101051037),(1314,837765198806908986),(1315,860290344776065164),(1316,12148121740),(1317,138551887667272),(1318,2793753),(1319,16175186025),(1320,3416373),(1321,3088693),(1322,140200551514246),(1323,3088741),(1324,9224227823600260079773),(1325,1044950023656472721),(1326,1310873),(1327,1085498367651094673),(1328,9003002018649833939091),(1329,1044961022799683717),(1330,11363649245956354228269),(1331,228706338275416),(1332,309521886412761362250599170108),(1333,12349284497),(1334,134706349531311),(1335,2150158270771006118228631549427716),(1336,144296506903552030783294527340900364894212),(1337,139103590703329),(1338,3416405),(1339,132506722214093),(1340,11437841596249796960306),(1341,16980598910),(1342,1387141674270367764),(1343,77077212341178725563400278),(1344,3481957),(1345,108207678930658481849253926),(1346,14647012050793696116740),(1347,1582191373794443236556237485244420),(1348,25942680003081725013854013281011702741382419578886),(1349,1085493416627044497),(1350,1085493416627183761),(1351,3383607),(1352,3383655),(1353,2941285),(1354,23576710020813959689478148),(1355,1556661),(1356,1053944579064438924),(1357,1387177408666705940),(1358,3514709),(1359,1032535083446714748774889324564),(1360,10330901836139807842326),(1361,1148555360443547831),(1362,11400484171913575448596),(1363,169882466189400),(1364,11363757354887399489581),(1365,132506520920265),(1366,26297272793356932942602248),(1367,132506722246801),(1368,123706736386182),(1369,12751986841),(1370,75566055071195379098968221),(1371,465557787926264815280205399265674623598614),(1372,9076798002144061595846),(1373,14362787959),(1374,3547445),(1375,35665599345142918407176212),(1376,132507124867277),(1377,1085495065156288657),(1378,1139544860438798462),(1379,9076798002144061595798),(1380,100065961246871),(1381,3088743),(1382,1108016365720871078),(1383,1044945076995088536),(1384,9076770979996407218326),(1385,17114833140),(1386,9076761955752708694168),(1387,2150158270771006118235229424582662),(1388,314463368523481624088825462792),(1389,2393542229418190921537392270819348),(1390,1004422574141300882),(1391,134702322122836),(1392,12544222866020157857812),(1393,1026909235994984544),(1394,837758600931737658),(1395,7859114700806403817619),(1396,567045152502920110435027959940),(1397,954858789118541908),(1398,9003033546046450606276),(1399,1603338098971279396),(1400,1026920231916568620),(1401,35667149015778442175201300),(1402,13909241395078958186516),(1403,91270472212616),(1404,64382716314343088936083592),(1405,1031434827197628552),(1406,16980590821),(1407,99516943728776),(1408,99517413507208),(1409,187474652233816),(1410,35667149015778442175086612),(1411,134152566546579),(1412,1098979476296114323),(1413,1139511872942653588),(1414,127008023060663),(1415,9408839395470833500310),(1416,132506722246857),(1417,12544177830023884120084),(1418,1531271707766587412),(1419,8302007694811517321352),(1420,574473094970082794893887996036),(1421,1135009364772757533),(1422,123159664853081),(1423,134152768102563),(1424,35667149038294789903327252),(1425,3416421),(1426,1085493416627118216),(1427,12282355862),(1428,105015910989958),(1429,1396149973036736550),(1430,16980418724),(1431,574469467638996418572978274436),(1432,140204511707319),(1433,1387138925356941332),(1434,102816082641050),(1435,1044931331824574600),(1436,1044931332428554376),(1437,8560320698775009566884),(1438,1044936280767832200),(1439,8264871011734195830873),(1440,8523368657784919367830),(1441,139105000005852),(1442,140204712960220),(1443,3837377677628094578708),(1444,140204713083100),(1445,1148550411634475209),(1446,1139511872942653604),(1447,12751995033),(1448,139105000128605),(1449,1697887299645505556),(1450,1099005867931246788),(1451,75564763609927145485369478),(1452,990879889488044053),(1453,9408924972660920205502),(1454,12580949703387970306068),(1455,1396185707433091094),(1456,26599504347338682325344261),(1457,12544200349672563974164),(1458,1107988325019869334),(1459,1085491220020011161),(1460,139104999874717),(1461,35667148997748648355184676),(1462,31435797948630255207292957),(1463,8892344074404938121361),(1464,468424944620576788),(1465,138001259675772),(1466,9777071615334374490116),(1467,7895936130260004798553),(1468,1148555358832877758),(1469,1148555359034204350),(1470,12544200349672429264915),(1471,1148519072331612310),(1472,1130524467246309524),(1473,1099005867796496547),(1474,8523395679382683590806),(1475,7932955736791659724950),(1476,3837337146331765317661),(1477,1044940129259872392),(1478,15101001881),(1479,1603340847884836900),(1480,2535603290470436162648534027829268),(1481,1148550411701584047),(1482,94905362591999278646181930),(1483,99135754527523827993837585),(1484,1540282755446382614),(1485,1148547113166889158),(1486,1148545463832297647),(1487,140203907702992),(1488,16980443365),(1489,16174940361),(1490,16175079625),(1491,127558718357677),(1492,73752444949314404688797829),(1493,1099007517265797316),(1494,134155922612387),(1495,66498447125092136012382340),(1496,9408965512754617917659),(1497,9076883580983483097286),(1498,9003002020299101733012),(1499,9408924968809877930118),(1500,16174940265),(1501,1148550411903107280),(1502,132506252288105),(1503,93998336303003415255498774),(1504,1085494519158866093),(1505,1391671665398423588),(1506,138548935122972),(1507,74357129233564152391524505),(1508,1148555359906701527),(1509,64079857652130375701569671),(1510,73752924596188818204934349),(1511,12751937681),(1512,995382389537726610),(1513,11363757328498919055396),(1514,137451504328858),(1515,3383639),(1516,108203214782563847118823494),(1517,102762089264516543759417349),(1518,57430876315712655801376914),(1519,1693410641006108727),(1520,11437373172956055093273),(1521,74356870835014338048475289),(1522,1099005318041190533),(1523,73753035317191153861034117),(1524,128655344099495),(1525,9261256435132012273865),(1526,112711553024157),(1527,1099010815733571748),(1528,138004078862500),(1529,17047535735),(1530,1693418337990279241),(1531,206715098931273),(1532,102762421323925919114010644),(1533,102762421305910970848714772),(1534,106393699810843989130215456),(1535,102762421346446116274118676),(1536,56830784998207272559928974162472091673),(1537,102762421346442267177754644),(1538,102762421346442267177951261),(1539,13134568225872584286281),(1540,12544200349672563974212),(1541,2072669),(1542,12544925429212436267028),(1543,14610298737421724516418),(1544,968375087236694163),(1545,841892317396766186440894095380),(1546,9002979499001893167261),(1547,11363757329598632009764),(1548,12544339963460102823956),(1549,70126220906306276448305305),(1550,9261121310098747441318),(1551,65289853454972069885542548),(1552,1085478023464272017),(1553,1044961021926809733),(1554,76473561074627897155887252),(1555,11437512780696078565398),(1556,217895582757101217208311382024),(1557,240186059508878591315727818760),(1558,828753601908318341),(1559,12148048020),(1560,65305221540006800557070358328972984324),(1561,995381289220677764),(1562,227807566732857313112256561172),(1563,2072787),(1564,1148550411634622662),(1565,1044945626817937561),(1566,84628054391824420939399176),(1567,1044945626817937553),(1568,9076838541684244783250),(1569,102815948365964),(1570,131403183644834),(1571,815240603533221972),(1572,995415926924337330),(1573,102266996998196),(1574,1532087),(1575,121509793603754),(1576,12752183456),(1577,292185284737256998297772924948),(1578,16980598881),(1579,1071983717659304106),(1580,990879889488969755),(1581,9003096601389707141321),(1582,123155503587413),(1583,1135041808419487844),(1584,103367511405016791560798230),(1585,140200283406496),(1586,1071983720276877478),(1587,1843353),(1588,140203907481775),(1589,8892344075504718553248),(1590,3088727),(1591,140203907678439),(1592,140200082071712),(1593,1085496718316462281),(1594,105015642554502),(1595,8560284664479895593158),(1596,9076793500193768792262),(1597,17047617661),(1598,1099005318041018569),(1599,9076653869361651925167),(1600,9408852908468806017184),(1601,132506520682660),(1602,132506520682533),(1603,59157542089216054855065195877165727765),(1604,619035913110464153746670846098),(1605,1085498367651094729),(1606,108203214782563847118823462),(1607,16175112400),(1608,837755300986986549),(1609,720660063086346385),(1610,228705331486793),(1611,1396198906136059959),(1612,1098979476296147091),(1613,9297974263098257735804),(1614,11363577188362316300313),(1615,15938455309578213556260),(1616,12544200349672429223955),(1617,9224362949183414984863),(1618,93393098625440303915671572),(1619,12544222866021097381913),(1620,15384998937023700566036),(1621,1053962173263822902),(1622,10330856773201271357448),(1623,132506722246861),(1624,777463219122592087540249108499),(1625,1148519072331612335),(1626,12544222869320035377172),(1627,1860053724232704050),(1628,31060032041904160473561125012703293039438213578768),(1629,7099685189522523655457626275430420),(1630,102762716471831098466869268),(1631,619044377583409274917980520580),(1632,134152700993684),(1633,1098978926540505252),(1634,134152700993700),(1635,11363577188362718978073),(1636,1139548708125704244),(1637,8892344075504718520480),(1638,12282405024),(1639,84628054328761381772492817),(1640,139104999932085),(1641,9408938480160462266546),(1642,3837319117087835594788),(1643,564532698138107373520033136656),(1644,1531274456747122755),(1645,11437373172956055117849),(1646,8264956585624875040796),(1647,116561655046169),(1648,12544200351321898524740),(1649,777464732567262873716017938458),(1650,2048768509300306193827614299308036),(1651,1148553161084854494),(1652,13134568228071808999492),(1653,125907571769477),(1654,132506923434159),(1655,12544182333623511449619),(1656,628946385854892998704788848712),(1657,139102516633757),(1658,12544200349122673451028),(1659,7221379650771543236788617971671108),(1660,70126147119328882098208916),(1661,77078097811945552831226054),(1662,132507124736145),(1663,887309743919513732),(1664,262469585527588075253608267780),(1665,8892344072205713907872),(1666,4949472510447811748475113492250821),(1667,604183656060523895077528502472),(1668,846786653983331405525145952278),(1669,819743653069250706),(1670,76472380334370796231393426),(1671,1098981125765111981),(1672,1126004372997906579),(1673,11363649242107861958661),(1674,139102919499902),(1675,1697913691146059812),(1676,567041827846105093127747567750),(1677,73752334255334215747051668),(1678,15369412756),(1679,95668317429894),(1680,139103590645886),(1681,1108012517295702182),(1682,129207985938633),(1683,132506923630823),(1684,84628386437707053687554068),(1685,9076761955202818662552),(1686,75566940623001156841021618),(1687,2393557092557860895820887300947988),(1688,2190757759251544686370865824809028),(1689,292179541232683067103909191702),(1690,12349317265),(1691,29319661241962540315353113),(1692,604184865318429938479590342821),(1693,124825944802264998271008838),(1694,73752444949314405024342149),(1695,75566940623006105717063858),(1696,1022571721747150195846537592854),(1697,9003002018649968648388),(1698,2941257),(1699,19608344260406572436250161416688418884),(1700,103367511432038939215175750),(1701,9076883580983483097254),(1702,1139511872942653613),(1703,609131789255712101706524459157),(1704,9002984002601856040981),(1705,16980386005),(1706,9113790569483148492948),(1707,1031449121452834983),(1708,982944339723124794798035222532),(1709,127555496886436),(1710,103367511405016790554009622),(1711,1482912),(1712,140203907678383),(1713,9408924968809877741702),(1714,226506308231241),(1715,1139543212379906244),(1716,196270745256024),(1717,35667296643782474791059492),(1718,132507124760777),(1719,12544240881519320178708),(1720,982954919004746136508650536964),(1721,881506399096678750456002289700),(1722,1148557009375518910),(1723,5172623582533857315628648406237334),(1724,9408839395470833500358),(1725,138550947840058),(1726,7969822189595405746312),(1727,140204511649967),(1728,777463219196379063835288641562),(1729,140203236180022),(1730,9371783744745506840637),(1731,138002401026172),(1732,76472970819351034809909448),(1733,954846687443263509),(1734,9076843046384591888563),(1735,102763306745121806009704468),(1736,1026937276964839561),(1737,9076883580983415718054),(1738,1148553160010981566),(1739,117658147291287),(1740,1044945626817921177),(1741,9408965512754818957487),(1742,1148555360443703471),(1743,12550865079),(1744,57430765657770610398552216),(1745,544758907139085341769740632196),(1746,1099005867797004469),(1747,1058469072567173276),(1748,1144013822228578430),(1749,1044961019980480645),(1750,12282208390),(1751,1135006073687089211),(1752,9076838516946374115478),(1753,9003002016999425630355),(1754,140203907670217),(1755,75566940623008305008754866),(1756,127555698212997),(1757,1107986675685277831),(1758,604183655912936430039030988932),(1759,950359038251647110),(1760,77078245480485829914345686),(1761,7896030720696392024215),(1762,2535603290470288584192343247396889),(1763,140200081858694),(1764,1039906509295987820911399493677),(1765,954875284611965077),(1766,130857454854279),(1767,812120101421584147895967424520),(1768,1022575348745992497062811754541),(1769,102762421346442267177754649),(1770,16980222109),(1771,64986552030362043277246598),(1772,102766848583040953855057940),(1773,29319661241962540181110813),(1774,7859123712404174839860),(1775,1099007517064241348),(1776,1085496718316232877),(1777,1099004218328031428),(1778,1107988325019869350),(1779,102762421305909871135760404),(1780,127008962560183),(1781,135805257162916),(1782,74357571995958167096451285),(1783,73752924578172770226610324),(1784,9224430485583491866778),(1785,9002839869819446263941),(1786,9002839869819446304901),(1787,2072823),(1788,9224227823600260210861),(1789,9408852908468738457753),(1790,9076653868811560362134),(1791,16980590773),(1792,1148541615004516551),(1793,842269349196890252),(1794,1031445275377049801),(1795,95117756170373),(1796,138550679707702),(1797,16980025507),(1798,132507124572325),(1799,109963512029321),(1800,1085495615650177161),(1801,132506520559782),(1802,35667148997748098599198745),(1803,12148121748),(1804,11611054213),(1805,12147007509),(1806,16980385949),(1807,828761848245624985),(1808,828761848245592197),(1809,959382729979379844),(1810,846786653983331405525146026057),(1811,292180146544152111757304176665),(1812,101167217713285),(1813,12751970457),(1814,11363442076524667445268),(1815,15369429173),(1816,1053963823134769180),(1817,9298212976966775767068),(1818,1107988325019869207),(1819,77078097884011944036024486),(1820,74357940935343790536409266),(1821,9076838541685452750994),(1822,9003002018649834406021),(1823,7563944286425678323845),(1824,56220954281838906400981132),(1825,9372080991117005791285),(1826,9335047913369357680668),(1827,104465954168967),(1828,74357424408491479600349384),(1829,9408924976504311513222),(1830,1108004270019068039),(1831,70730204146716229030150216),(1832,6641530511650326749316),(1833,9408965510005369086167),(1834,132506722050193),(1835,1044961021927202980),(1836,6346382552037966684181),(1837,1148557008570065101),(1838,1053968771273293926),(1839,1148555360108077239),(1840,8634058123378244501636),(1841,1053962173263945860),(1842,1053968221517553861),(1843,1148555359436849271),(1844,126458870603878),(1845,1053965472738410592),(1846,1139548161054613661),(1847,1053962173935091798),(1848,837767947586076827),(1849,9297861642865298858037),(1850,8302034750498034753696),(1851,8855491117553848434820),(1852,139654889193569),(1853,604185469892033728732838142116),(1854,5172635968584006336684446965211300),(1855,9076838541685385748612),(1856,131956697792617),(1857,76473192175779618567659616),(1858,619044377583648002536367603895),(1859,77078097856988695796269234),(1860,2089143),(1861,9408947492308324499622),(1862,15436791927),(1863,1148550411634393254),(1864,1148541614467752093),(1865,140202833567901),(1866,9408965512753342767294),(1867,9076843046384524533910),(1868,1035945572240908312)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2438809,get4 s2438809 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2438809 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe0434185930ed1 0x26ce4d98e649d37 0x49e6dd83a9024d 0x211274ec7311cc9) (w 0x3a7e00480110026 0x57409480590121 0x44434412982ae 0x3a8e13380909d43)) (q (w 0x1d8a752c6430d51 0x36f2753c7310b4e 0x7ac0484ea9804e 0x1ccc68841eb83f2) (w 0x3ab62d680909d57 0x3a52270c72f09c1 0x158c40a4e958e62 0x2ea61f58ba8902b))) (q (q (w 0x3abe1a18269065d 0x28a4095864b1d2d 0x1e9c48388510de6 0x3a5e37a86f9141a) (w 0x4a5d4c6ed1751 0x3a82758c72f0e62 0x240a750c0090026 0x241272fc8eb1cbe)) (q (w 0x3ad647e8eb38ee6 0x3ade50187731415 0x39fa757c12b1d5d 0x2f9636786e117ca) (w 0x399c73fc39b1d5d 0x1c9c37d87a71cbe 0x3ab43b34e5f9d2e 0x360a756cbcf1ccf)))) (q (q (q (w 0x360e74b86fb1cbe 0x13a72fc6f91d6e 0x3ad2757c40d172e 0x3a5c3d38e5f1cfe) (w 0x360c7044e5f9b06 0x360e37d8e5f12ee 0x119c52f86e1024d 0xd0c13486910c96)) (q (w 0x1e9c37988fb1412 0x119e6c18e970df2 0x9a43ee87a71205 0x1bcc74b8d8308ce) (w 0xd0c28c8d769cbf 0x119c2d08e5f0256 0x360c74b86f304d2 0xb545e3809088cf))) (q (q (w 0x1f7452f87690db6 0x1684348864b1ca6 0x23ac458897d0a32 0x3a5c6c184671576) (w 0x119e37d87a70de6 0x391c36e8b271d59 0x1bcc1cd83411bfa 0x1e9c480812b17e6)) (q (w 0x3a3437b86fb12f6 0x41c65f412b88ce 0x9146de446781e6 0x1d223d3c6f10632) (w 0xcc5f74abb8e5a 0x2ffa5e3cd6707da 0xf3c5918a75190e 0x115622a8bc697e7))))) (q (q (q (q (w 0xe401e8c611191 0x3d607a8860990f 0x2d8a430c8b31325 0x24525b1c55b01c6) (w 0x16142324cbf87ea 0x360e2ad8b889aef 0x304e5288a751825 0x176c1e788550c05)) (q (w 0x37f63b98a2290ab 0x1362449c3c51125 0x31c18c4e5398da 0x8d4122887a9cbf) (w 0x8d412288789cff 0x3a5e132827c9d1b 0x3ad624980ad09ad 0x37ba436c86d0d11))) (q (q (w 0x11241ed4def8dda 0xf8c327841c87b7 0x3ade24084228893 0x3ada75cc00907d9) (w 0xfd44e44eb78caa 0x30925cccb9909b2 0x194c2104c2581f2 0x309275dc05f07c6)) (q (w 0xf042634c258dd2 0x37d402082351b7e 0x3fc37881590632 0x1f2e3e5888682b3) (w 0x8d41238e231b79 0xfc07f86f10632 0xc3a6fac05f00aa 0xcc2634e238452)))) (q (q (q (w 0xf3c5774dbd9b7a 0x2fdc1e78d169d7b 0x24fc1e789349a2f 0x2c2e1788b0a9d7f) (w 0x1d2a760c02d07dd 0x38c53e4ec38e5a 0x3a0e2b68e829d8b 0x30d2763c08500ed)) (q (w 0x37c40084ec9891e 0x32826f8c2ff02e2 0x15b47324ca181a6 0x3b3622b80769d97) (w 0x33ba767c2431bd5 0x2a743624cef81a6 0x21ec73f8e208d8b 0x3b461a48b1f1612))) (q (q (w 0x3b22769c0e51a25 0x271c2584ec981a6 0x3b5607283d91da6 0x2fca76bc20504b9) (w 0x2f6276cc5010c82 0x179c6d24bd98c76 0x1c412082c49db7 0x34166828d429dbb)) (q (w 0x1e9a76dc64b1db5 0x11a23d3c319048e 0x126c3d3446983a2 0x56607f8df502b2) (w 0x196224ac7890929 0x2c2443c4df58c82 0x3b8607e8ae89dbf 0x20e2771c811081d)))))) (q (q (q (q (q (w 0x20e2075c0eb01f6 0x2c7c5848da91c42 0x317447c4e218692 0xb947644ee58a1a) (w 0x2a7e5288a9e9d93 0x12fa773c3d50961 0xa7c15f44bf8ae2 0x2a1441d85649dd3)) (q (w 0x2d0c22a8d668acb 0x20ee023828088ab 0xdfa538c22514e1 0xb243104eeb8ff2) (w 0x5d44d783629ddb 0xb4c3514eef8e6e 0x3bce17a88349de3 0x3bd612282350029))) (q (q (w 0x2a6241ec83d1831 0x11645608ef785a6 0x9341624c4f989e 0xfb601683ec849b) (w 0x12c25a6c2f11699 0x8f45c14ef9803e 0x8d412288349707 0x123c0b44efb847e)) (q (w 0x1c3434f41698a6e 0x122c27884ac8d3f 0x3bfe12288469dfb 0x322622087351911) (w 0x3c0624584ef1c49 0x21d2781c23f1c3d 0x3a407a4f05846a 0x1944539860a81d3)))) (q (q (q (w 0x1640ae40f58dce 0x3c262bc87469e0f 0x8ac0258021193d 0x1cd4008402180ca) (w 0x15ac2bd8c9f9be2 0x3c2e39b8d109be3 0x37c60b88df10361 0xd4412ec20904b9)) (q (w 0x3c3e2bc874c9e1b 0x3c46394872b066d 0x393e00880091c9d 0x2fea789c2df1939) (w 0x2fee2778a7d138e 0x20f25f1c70f17c5 0x1c7e38e871f0d76 0x318241ec3491e05))) (q (q (w 0xb941844f03822a 0x9f278bc0d31e2b 0xbbc18e4f1980b2 0x3b0622b8ec0863b) (w 0x387a11cc2f30471 0x1c147454e1f868e 0x138638284e09d17 0x3a0a753c7071d4d)) (q (w 0x1bbc5c14e838aea 0x3b962da8ee49707 0x22e2074c0f701d1 0x7e464940f78256) (w 0x2b163748ac49173 0x2f92336c6430cd9 0x1bb42594be58dae 0x324e39683628967))))) (q (q (q (q (w 0x3ada3dcc6ff0f71 0x148469e4eb780ba 0x3b6e3738eda9a7b 0x34ca780c6ff1e01) (w 0x10dc3094d338256 0x389e3818e268c27 0x1f7260dc51b1835 0x1b5c6c647dd8e0e)) (q (w 0x49e1a181269b1b 0x2daa1a1c6e7178d 0x4ac55f4b6b8256 0x2b6e0958ada957f) (w 0x119a4f9c29b13e5 0x1c3474244678de2 0xefe1df8ce4978f 0x5625ccc6ff1731))) (q (q (w 0x1bc43d341598692 0x33963838eac8f4f 0x1c7a010c3d30041 0x21401247178e2e) (w 0x1c7e228874c804b 0x2da2742c6e715a5 0x193460d4ead8e4e 0x49e38481269837)) (q (w 0x2f1a276c4ed16c5 0x1bc40ac4b638dda 0x2236320888c82b3 0x2fca42ac63d10a9) (w 0x3946184bc789fe 0x8606a802097e7 0x9206ac26f0d61 0x2d641a94025886e)))) (q (q (q (w 0xf5e1eb84b084df 0xb9c3908f0d0df9 0x1f5c3c3812096b3 0x1b9c375895c8243) (w 0x2e1e19e8b868f0f 0x30c619e870d1b61 0x188a33bc6770bfd 0x3c1201ec03d0076)) (q (w 0x18ec4e74db1848a 0x15bc64f4f058c7e 0x39942604f0d8b02 0xce01983c09e37) (w 0x33e278ec6550419 0xf8c3298b3b1dc2 0x3c7e2f4860c9dc3 0xc4c18a82f3188d))) (q (q (w 0x41c07980149e43 0x38f407883c09e47 0x38f46d14f258982 0x35766ae8be09b47) (w 0x3c9e243810710e9 0x6da794cec10985 0x3c942624f2b8206 0x3cb606b8abe9e4b)) (q (w 0x46c5478bd71ab9 0x3cbe39b8e649abb 0x3cc608380f310f1 0x19f633e86751039) (w 0x3cce2748ac90a91 0x3a0a79ac2e717c1 0x1cac78d4f378e52 0x51278dc6db0e52))))))) (q (q (q (q (q (q (w 0x212a058c0cb0162 0x3ce64a0829b193e 0x38f426083df1cc5 0x96412b8a869cc7) (w 0x21fa79dc3270652 0x17c59e4d3b9a76 0x2c0018868967b 0x33862a88ce09e7b)) (q (w 0x3cfe4878eff1699 0x2cf61a486551679 0x2f4a7a0c3e10c29 0x269e54289a70442) (w 0x3d0e0728227061d 0x3d1639585691685 0x32bc69ccd390c19 0xfb622b83ec995f))) (q (q (w 0x2e523a1c7430961 0x180a175c2eb0522 0x164c43e4603877e 0xf5e06e83d69e8f) (w 0x23264d488c915ad 0x21324d4c6ef0c19 0x213606381011dfa 0x2e1a56ec54715b9)) (q (w 0x169472541318262 0x27725c3c7670eca 0x33d2725c45f1a92 0x3ac473b4a4d949a) (w 0x39de39787310012 0x2a92697c11b1a5d 0x3c4c2798f498236 0x27744644f4b81be)))) (q (q (q (w 0x1ade0de86b69193 0x133464387b3006d 0x151c2d7403789e6 0x32a444047b383ae) (w 0x32a62ad8190990f 0x3d36493857b1429 0x1a727a7c48d0959 0x231a7a8c66905a6)) (q (w 0x295e320871314ae 0x31aa7a9c2e11869 0x149c2e84c6b8af6 0x8fc6614f559996) (w 0x3d5e77d83149987 0x2a2661c2ef1985 0x168473a427984f2 0x16ac3b34e7588fa))) (q (q (w 0xf3c5a884b09eb3 0x1c0e3818d5c96a3 0x357624e85a71e65 0x3cce16f82e112cd) (w 0x3b9a7adc6390e25 0xea45c34ee78aae 0x28c14243a98e12 0x3d762408ba2970f)) (q (w 0x13da6c7c0d91b1d 0x2b2c3894a4d949a 0x2441d28d9a9597 0x1e1c62f89629b37) (w 0x2864377895e8f0f 0x288c375895e98bf 0x39262958e489ebf 0x16ca7b0c5430b65))))) (q (q (q (q (w 0x29d45a84f638a8a 0x2d4632087131102 0xf3c38985071101 0x141e09585090c82) (w 0x127624e85a709c5 0x2427b2c11b15b5 0x27c0d84a5994b2 0x15ac22141b5836a)) (q (w 0x19745f04f678af6 0x12a43014f698e26 0x2ad2254c5570a9a 0x3bc41c45578b56) (w 0x8b46b840ef8202 0x16ae7a48a7c8203 0x1a02301c51119f5 0x350442746818ec2))) (q (q (w 0x33ee732860a956b 0x35c637686d91cf9 0x3a3a73ec23704fd 0x164c26c4f4984d2) (w 0xf8c30a4f6b822a 0x32027b6c6550486 0x2a9453e4c818a22 0x20862d38820954b)) (q (w 0x3bea33fc2fb0cfd 0x3a8c3ee4f6f890e 0x173c0e683f90906 0x339c6f68c810d0e) (w 0x2c3c3838e4d0c06 0x1f7628885a1092e 0xc36231830d0d11 0x13e437b8acb0f71)))) (q (q (q (w 0x6f60de81c49597 0x716177833b0661 0x1be41fa863f0c45 0xea436e8cb29903) (w 0x37b663881ff1562 0x91c726c651050d 0x126c24c81809d47 0x34fe3978d3e9ee3)) (q (w 0x2112109ceb10425 0x3dce42588458c76 0x1bc4177833d1be5 0x1cbc00881809be7) (w 0x3a743724f758e62 0x3b1a743c4c91d0e 0x6c40db8f710056 0x131437181589d3b))) (q (q (w 0x4c6177813082b3 0x39459184a9178d 0x1c4c3c0888101a6 0x4ac1e784ff0c82) (w 0x1364636871281a7 0x12a62878b6a81cb 0x15d42604ec78c82 0x13643ab8d409eef)) (q (w 0x38de3828e369ef3 0x143c3bf4f7b8c96 0x3df628687128eff 0x2d0a7bfca511102) (w 0x13da78dc5751e36 0xa5c59a4f8181b2 0xdac1834b359a3e 0x2ec27c1c2e10452)))))) (q (q (q (q (q (w 0xe446fc4bb18e62 0x6da6fcc6c90d9e 0x1cd43724f85820a 0x3e2624086ae9f0f) (w 0x1ccc1b08f510ec9 0x3cbe39a8f2e9ea3 0x13627c5c0b706c5 0x2f5c3818d411d36)) (q (w 0x75c1b14e9b8236 0x366e1d28d9b0ece 0x2f6a5dac3c91769 0x193c5d04bdb81ba) (w 0x37c5a987129f1b 0x136c1fe4b538a12 0x34262c98d089f1f 0x19ba7c8c55f0955))) (q (q (w 0x1d2a7c9c76505a2 0xf142604f958dd2 0x4c00480110782 0x17c47314f978886) (w 0x46c7964f998dbe 0x258c1ba890a9e5b 0x3e6c6488e729f37 0x298c11b83c29923)) (q (w 0x39ce77086531d76 0x398234cc72f0d31 0xc1a730c3e507be 0x2d46854f9b9e66) (w 0x36dc3b2414d829a 0x13f43894d0b8e5e 0xbd407987a69b6f 0x7ac16c86a88f4f)))) (q (q (q (w 0x1a27cec3af076e 0x19da549c7b91526 0x124c2488d010772 0x340622884848cef) (w 0xedc1d781f91651 0x127c09284e49f3f 0x192c6c6869e9f43 0x3e9612480529f47)) (q (w 0x4ac170872109a1 0xfd43eb8ed69f4f 0x5c04b8a950102 0x51c0a286b70592) (w 0x336c1958c610616 0x2a3c5eb8abd0f2a 0xb7c0958825105e 0xfc2040c11b01be))) (q (q (w 0x28b21f8c02d08ae 0x32c78a4a2d8a8e 0x34fe3828d3e9daf 0x3a6a693c6491a4d) (w 0x3c5637b863f07ea 0x3ea639b87351cb9 0x3eae398872f1cb9 0x6ca7d6c76d1449)) (q (w 0x9846d04faf966a 0x1db45114fb1867e 0x3caa7dac5751f67 0x3c46f84f2b80e2) (w 0x15dc14d8f2b1096 0x2504491899503ee 0x288c1bc837b06de 0x322416282a69be3))))) (q (q (q (q (w 0x4cc40d867f17ba 0x2ac2099c70f0666 0x28441d78ccd072e 0x235c3f38a250ee2) (w 0x2dc51e42a78676 0x1ff46608cc3048a 0x41c1894a3d8676 0x2c7c425824517bb)) (q (w 0x1d92122c4870de2 0x38a44254c898e0e 0x330e4808b07163e 0x38a646b8a551f59) (w 0x330c7af8b8d1cd1 0x2ac2661c3031202 0x284464583b705b2 0x28bc32089d10ee6))) (q (q (w 0x322e2f988d70c72 0x27441298c211441 0x12c436183cf064e 0x22045478a75095a) (w 0x322c714871310fe 0x25ec37d83af0702 0x3642b18509054e 0x34d452a42a79986)) (q (w 0xebc46b876d144a 0xeda153c2a71246 0x9144fd4c8b83ee 0x1ca43a44245854e) (w 0x15e42b48e5d054f 0x3d7c714c74d1987 0x9145088a230606 0x3eb63b88a249cd3)))) (q (q (q (w 0x9147af87491445 0x9145118c550606 0x1d3451142459cd2 0x1cac3948e5c9cd3) (w 0x18327dbc7491ebf 0xeda7dcc3150dc2 0x3eca7ddc39d1562 0x235c7dd8a251c52)) (q (w 0x9141818c5f075e 0x3ece62a87489c53 0x38a450887731446 0x916122830318be) (w 0x1a1e73a873d0d0d 0x512152c6d30549 0x28e239ec11903c2 0x2a3c0a286b7037e))) (q (q (w 0x222c3ca887f17ae 0x207c65d41bf8232 0x317e0b180b28d6f 0x802714cc89140d) (w 0x912046c087011a 0xe041944245868a 0x3eee33c888c9ceb 0x1cc79c83a51ddd)) (q (w 0x250446b807100d6 0x281c3c58e48874b 0x34e46ed86d3054a 0x345429d853d13f6) (w 0x348434684511cba 0x100c2da88d7144a 0x265417086a90d62 0x1dcc51186e71576)))))))) (q (q (q (q (q (q (q (w 0x1dc4122895f0ca2 0x1dcc5d08a22854b 0x286415289d10c9e 0x34861708354854b) (w 0x3bbe24b85150989 0x3ce63738dd51f6d 0x286415289231bfa 0xe94126884a854b)) (q (w 0x250414d83951d56 0xa5c0cd82c2849b 0x34421d2cd1f166a 0x1cc594884b1f52) (w 0x2892688c06b00e2 0x248c4ca824d0ede 0x257c1bd837906de 0xdb44ca424d848a))) (q (q (w 0x3ce455d89230edf 0x257c1268a230dce 0x98473e424d848a 0x36ae02a8daa9cfb) (w 0xa92755c6511f39 0x49a126ca19049a 0x1c245e781eb0cd6 0x2892093c33f18e2)) (q (w 0xa9619f87710fce 0x3ce617082291d8d 0x22d632088b51d8d 0x5c40788f0d0361) (w 0xe9414d8edd1096 0x7e452a484b91ae 0x235c1a583af076e 0x2e1a763c771144a)))) (q (q (q (w 0x2cac7be82530c72 0x1f6c5288a8f1102 0xe0452a80d714fa 0x371c1d783b71246) (w 0x9144af812b11ae 0x1dc451282a512f6 0x3df25c3cec71202 0x29f452888811772)) (q (w 0x7cc053892301ae 0x25ec122895f0256 0x3b767638901054a 0x16ac0e88b79140d) (w 0x257c0c180d70402 0x2de60ef8901048a 0x27ec34a8d371c51 0x2de44918ac51a3e))) (q (q (w 0x16d446b83ad1dba 0xa944bd824512be 0x288c3b88a7b144a 0x3b1c480850d0ee6) (w 0x3d744e84b79970e 0x2b144fd8507170f 0xecc52a824512be 0x2e1a562c8d7144a)) (q (w 0x1e8452888810efe 0x29544ca8ac51246 0x235c5bc83b3072a 0x9144af824d0256) (w 0x1dc451287731446 0x399a562cec71202 0x23a5bcc70714aa 0x3d743a480910d9e))))) (q (q (q (q (w 0xdb451189950e5a 0x257c68f89230ee6 0x2e1e46b8ac5048a 0xd84714c2d30d51) (w 0x399c36787489ccf 0x39726fecdfd0e5a 0x15c42c286a90d1e 0x26541b78a230e9a)) (q (w 0xeb45c3808d1bfa 0x2b142da824512be 0x1d225c3c34b0caa 0x399e3968dfd8dd2) (w 0x27ea763c34b1f3d 0x1dcc6e98a231cce 0x19045ef888114ea 0x2404152897b049a))) (q (q (w 0x250276ec8d71d8e 0x399c4258a2306f2 0x3baa425c24512be 0x33bc15881010ab2) (w 0xf3c0698bff118e 0x248c42589fb01be 0xd3476389011dba 0x142c4f389b511aa)) (q (w 0x2f7c4408b2314ea 0x2b144bd824d0c82 0x9144af88d7054a 0x27ec06f8bfe81a7) (w 0x1d34480854b0b06 0xdbc4918a230b22 0x29d4069899506da 0x257c3208bdf1102)))) (q (q (q (w 0x2b144bd824d048a 0x1a347d640d3854a 0x15c42c286a91cba 0xdbc4918a230e9a) (w 0x2b14122895f06da 0x93606989d10caa 0x2e1c1d98f5d1651 0x265406989d10fbe)) (q (w 0x1a8a152c8d7049a 0x1b3c3638df91b36 0x1d246d38f5d0d52 0x25043968e670e9a) (w 0x248c3b983771446 0x19541268995054a 0x235c56280d313a2 0x34e2da824512be))) (q (q (w 0x2ca4048816d1925 0x2ca46fc8a58849b 0xdbc18342a58d9e 0x3ec45ea484b85c2) (w 0x2cd252cc2fd071e 0x6ec1d941998332 0x2dc0cf810f005e 0x1fe2086c10d0332)) (q (w 0x5d45d7410f8202 0x6ee2908eba833f 0xd2c02f851b02b9 0x235c6884ac583e2) (w 0x34c5104b878536 0xe3c17b836081a7 0x1b3c3638f509927 0x2a8a677c39515a6)))))) (q (q (q (q (q (w 0x3eba688c7090e4e 0x2882086c1b7021a 0x257c28389d1174a 0x24040698a11048a) (w 0xe443b74ba59432 0xedc6458ab11246 0x9144af88d7075e 0x1dbe5d280d31422)) (q (w 0x1b9c5398b11195d 0x2abc52a8bb694e7 0x29cc511876d144a 0x34c50888d70ca2) (w 0x1dbe51089fb0ede 0x25ec50384fd0b55 0x2ede2ba8ec2974b 0x28946f687dd1749))) (q (q (w 0x1dbc46b876d1442 0x7dc49180d703be 0x24040698a11076e 0x288a5d2c24512be) (w 0x34c5088ba51aa6 0x354c6f84ba58ede 0x2844122895f174a 0x304a3b7c76f01a6)) (q (w 0x28425d2c37b0ac6 0x2742609c0d314e6 0x304c50c877f1622 0x18e40698a110946) (w 0x4ac52888810e26 0x304e51089010a12 0x34c50886e71985 0x1e8455d89949917)))) (q (q (q (w 0x9144af857d1246 0x34c50889011826 0xddc14f8940995f 0x1c4c35087e50cde) (w 0x37c0958a2f19de 0x1b2c645854b0a12 0x397465786cf0546 0x26542bc8f5f0ad2)) (q (w 0x28442be89230f42 0x304c122895f01a6 0x8b453846a19202 0x2a7c2588f4f1942) (w 0x2ef43894a7194ea 0x28643508a711102 0x15a472e86571916 0x26d446a854b0af2))) (q (q (w 0x257c06f812b13ce 0x28444808509048a 0x62405946a181a6 0x1f2438e871714de) (w 0x25ea059ca75094a 0x1a843a64189867e 0x1dfc5388880894b 0x322c72e8a190cae)) (q (w 0x23542a585790ad2 0x37c09589e7136a 0x2404284824512be 0x12944e880d31422) (w 0x1d0c52b44a58e9a 0x141c1e7888114ea 0x142406f812b0efe 0x235c5c3810c8d43))))) (q (q (q (q (w 0x2a6c4ca811d0946 0x248c0fb888b157a 0x12945118881174a 0x9144af80df0a12) (w 0x43648080d31422 0x257c1bc8f130311 0x288c480876f048a 0x4344a04189894a)) (q (w 0x4364458abd0312 0x2dec72e859d1ea9 0x29543468fab1ac6 0x1ac455786a908f2) (w 0x128c0698a1111ae 0x14243898639023a 0x4343b68a251442 0x2404122895f0256))) (q (q (w 0x25ea086c4a51446 0x265408d87330752 0x2af43ca87a1028a 0x13f431c87131116) (w 0x16842e28a070d5e 0x1a54491876901ae 0x77c55881ff03ee 0x240409588d70766)) (q (w 0x34c508824512be 0x15dc34086ae8313 0x1e8438989230c72 0x1fa45478a5110fe) (w 0x1f7450384fd17c2 0x2654799848312f6 0xeb41ca8a550736 0x4ac46b81890702)))) (q (q (q (w 0x1dbc122895f1202 0x34c508810d13f6 0x91616c86a28313 0x27ec0698fb51421) (w 0x4360c48a25021a 0x2894086876d1cd1 0xd8a086ca210312 0x62600782fd15ba)) (q (w 0xd841af82ff15b9 0x1d943b38189188a 0x2e3450841898e66 0x34e086834b01a6) (w 0xaaa086caa71d89 0x1db447142fd8026 0x2a3c5f088cb1d22 0x129619f88b08753))) (q (q (w 0x391a340c77110f1 0xaac15f471d867e 0xc7419d8dba8e87 0x1c7218ec8b10006) (w 0x1db438ec8390736 0x34001800b11be 0x1b743a5476f9162 0x10c02084a5066a)) (q (w 0x1dbc2ba86e91162 0x21e43b8871c894b 0x34001800b094a 0x2d4445e44a59162) (w 0x194432a86cf11a6 0x142419f8285066a 0x10c01f804101be 0x34005800310f6))))))) (q (q (q (q (q (q (w 0x236c18e88ad0dea 0x1f26458876f094a 0xcd45e586cf1cd9 0x1f24450834103fa) (w 0x22c40218041063a 0x110a18ec4a50ede 0xce46ca86cf1e12 0x20e4598839b0d1a)) (q (w 0xc7400680030016 0xc763b788b111b6 0x1cac3948f0f0885 0xc340876f063a) (w 0x22c438e800d0016 0xc7600680030016 0xc7219cc57f0885 0x1db446f44a59bee))) (q (q (w 0x1c2447184a50d03 0x16da18ec8b1063a 0x344a252c87d0236 0xd1458545b781b6) (w 0x13a23b7c0c70e3b 0x5d422147c98e0e 0x22c60db81b100e6 0x2356021803f15ed)) (q (w 0x3a40a9c34702a5 0xfc0068041115a 0x1f2446540e983e2 0x11402084890916) (w 0x10428c8b168f93 0xd1c0ad4901807e 0xfc020851903fa 0x228428f8b169247)))) (q (q (q (w 0x10407180d715d6 0x22c0448083007e 0x15447a74941818e 0x387434088e28aa3) (w 0x6040d84681930a 0x238e0058089086e 0x257e38286911761 0x20c47180771c81)) (q (w 0xc00586810112 0xd4c1b788ac8d03 0x1c4c43f87f3068a 0xedc45e80d30c7e) (w 0xecc665895f0702 0x1db438d883911b6 0x1744275874d11be 0x6c40af8a2d0302))) (q (q (w 0x1a044588ae505ce 0x22400680030016 0x602340c31d0df6 0x2c1d981b1072a) (w 0x1dc0db41818112 0x1db40c088389163 0x110400680030016 0x1d3446f41818d02)) (q (w 0x1d8435641818302 0x110c23c8c6b1486 0x2c3b6883903ee 0x237c46d800d0006) (w 0x2a6c45646818e9a 0x1c4c4458abd068a 0x2b9445e88cb09f2 0xedc23e8bc9149e))))) (q (q (q (q (w 0xecc5cf868d072a 0x1db441c88db0e5e 0xc005874d11be 0x31c18e86fb001a) (w 0x1a0634081f70302 0x238e3b68e1d11bd 0x3cf47aa83a910fd 0x54431f82e70e26)) (q (w 0xedc06988bd15ca 0x332c46f8381072a 0x1bec3a683b312be 0x17442758181063a) (w 0x167453f84cd03ee 0xc00688e31072 0x54646d800b0d02 0x606021803f1601))) (q (q (w 0xea62848f151ac9 0x164c7208395041d 0x2f5c53a887d109a 0xc74044887f1102) (w 0x2f2446581f70a96 0x60403b872f0d1a 0x47445680e91e7a 0x20e446d857710f6)) (q (w 0x237c006800b0eda 0x20c0018f670afa 0x1a9a0c0c1510af6 0x11f40c087130c72) (w 0x142446583a9117a 0x1a3479e80d31792 0x236c074872f1d16 0x21ec3b6811d1072)))) (q (q (q (w 0x3d9c2be857711be 0x34001800b02a2 0xc7437d80450086 0x3dcc3488dcc81d3) (w 0x236c31c8ba102a3 0x1dcc46f87711072 0xc00580e910f2 0x16142214181801a)) (q (w 0x8a459946818ae2 0x37c538484d81be 0x1bac37388ad11a6 0x152c340865715a6) (w 0xd438988810e9a 0xc7437d88b71182 0x237c756887b0a02 0x21e43b888390ee6))) (q (q (w 0x34001800b01d2 0x34045cf41818302 0x1b346e084e50a36 0x1d343468ad30d8e) (w 0x20c02280410882 0x21f4340874c90fb 0x20e453d81811142 0x1dcc3b888df11b6)) (q (w 0xc00580e910f2 0x15b419c40e9801a 0x228410f88d48303 0x2c8444080d9178e) (w 0x211c18e86fb0e26 0xc005800d01d2 0x2b4a19cc3cf0a02 0xce445e46818dd6)))))) (q (q (q (q (q (w 0x1ac4328865511a6 0x11442bc88791772 0x1d340c0887b0a96 0xce6006800b0006) (w 0x1d2452286cf129d 0xb7c0718c3506da 0x22c0418681115a 0x2f442a58847063a)) (q (w 0x140429f808901d2 0x21e43b888390f92 0x60443d853b0ad2 0x3400580030e9a) (w 0x2c31c81508107 0x110a044c00d0006 0x20e46d83390106 0x20e4045c6e915a5))) (q (q (w 0x2c2da87711b4e 0x20c074800d0006 0x2bf46c98f7282a3 0x34001800b1bee) (w 0x20c39480450086 0x87c59688d28303 0x1c4c4408a9f14e2 0x232c4808f3d0a12)) (q (w 0x4444a081811712 0x22dc4608035115a 0x3a4423831d0df6 0x21ec2a580830cae) (w 0xc0a888cf0aea 0x1ca46ff800d0016 0xd63a688db0106 0xb7c53282291785)))) (q (q (q (w 0x2e3c10f8afe8107 0x20c4568043007e 0x211c01a88df06fa 0xc005800d01d2) (w 0x10ec5bb4111863a 0xc7418f804509d6 0xc005876d1072 0x237c3b988cf001a)) (q (w 0x13e44654151806a 0xce658088ac8303 0x22433c8d690221 0x20e418e86fb11a6) (w 0x34001800b0eda 0x22601a88df11b6 0x18e431f8b111179 0x237c46d8773119e))) (q (q (w 0x87c66a4111806a 0x384c3288281115a 0x236c18e8043007e 0xd446f837d0112) (w 0x2c00680e9108e 0x22606981110006 0x7f445e8dfb0301 0x1db441c815116ce)) (q (w 0x233c00680030016 0xd446f88db0ee6 0x10c74780888303 0x2c3b68839008a) (w 0x237c46d800d0006 0x235a044c181006a 0x20e431c811118de 0x2c00680030eda))))) (q (q (q (q (w 0x10ee01a88df11b6 0xb7c1bd89410611 0x340748847063a 0x1dcc46780030016) (w 0x2af419c803511be 0x1bec21d87131116 0x22441a8181063a 0x10c005800d0006)) (q (w 0x10c7474089807e 0x2c3b68839008a 0x237c46d800d0006 0x7f40a94043806a) (w 0x10406380d91142 0x340748847007e 0x1dcc46780030016 0x237c044811d115a))) (q (q (w 0x4445b8403f806a 0x14ec43d8a7f007e 0xc3b688390ace 0x237c3b988cf001a) (w 0x2c044854b006a 0xd42020c04301a6 0xdd4144887f0fe6 0x19bc38982e70e36)) (q (w 0xe5436984f915ca 0x83c67388bd0702 0x10ec35685bd08fa 0x1cbc3468bc91196) (w 0x3a4423831d0df6 0xc005876d1072 0x236c3b988cf001a 0x10e044803511be)))) (q (q (q (w 0x16840a887c915e5 0x22b45b888cb1246 0x21ec5dc811d007e 0x10c221857308a2) (w 0x236c044854b0082 0x1db43b98839119e 0x2c37d803511be 0xe18e800d0006)) (q (w 0x2e1ca87331911 0x34a006c6170e21 0x28fc06940358c86 0x10630b83f8807f) (w 0xffa021c6170d45 0x179c06940458c2e 0x3a62f680d28113 0x34a088c62901a5))) (q (q (w 0x185c51741518d22 0x60631680d282a7 0x34a18ec63301a5 0x18c406943398c5e) (w 0xffe31b80d287f3 0x1a72135c61704d5 0x185c167443b8c2e 0x110e32480d2859f)) (q (w 0x34a29fc64501a5 0x193406945e78e1a 0x18a632380d28bdb 0x1e2a316c64b01a5) (w 0x1c2c069462f8c2e 0x18ce38280d28c63 0x34a134c26901a5 0x189c06945ef8bde))))))))) (q (q (q (q (q (q (q (q (w 0x18de34580d28c4f 0x34a321c69701a5 0x1a4c06946458d36 0xfee1fd80d28c8f) (w 0x34a131c26301a5 0x99c069462b8c56 0x19265a080d284cf 0x34a325c88f01a5)) (q (w 0x28cc069464d8cbe 0x19be5d680d28cbf 0x34a345cb4b01a5 0x2e7406943b18762) (w 0x1a4e62b80d28d23 0x34a34bca6d01a5 0x31bc069469b9736 0x1a8e63e80d28d3b))) (q (q (w 0x34a382c73b01a5 0x359c069470b9002 0x1c466ba80d28e1b 0x34a39dcbef01a5) (w 0x31cc069478b9a96 0x20065ad80d28f93 0x34a2fcc5f901a5 0x36d4069487d9782)) (q (w 0x22866bf80d2911f 0x34a456cc4101a5 0x18d406948b79a46 0x22f64ef80d28c6b) (w 0x34a460cb8501a5 0x2c3406948cb9bc2 0x234e71d80d2919f 0x34a46acc1b01a5)))) (q (q (q (w 0x2d5406948d796c6 0x138627080d291b7 0x34a336c66d01a5 0x185c74c48df9b1a) (w 0x240675280d291c7 0x34a491cbe501a5 0xd0c0694941959a 0x253e76d80d28687)) (q (w 0x34a22ac45501a5 0x1a7c069495f9bd2 0x25ee61880d28d3f 0x34a4cacbb301a5) (w 0x3d2406949b598ca 0x277e30b8e4893a3 0x34a4f3ce3701a5 0x3e8c06949fb9ef6))) (q (q (w 0x284630b8f50940f 0x34a50ccd3f01a5 0x349c0694a219872 0x288e30b8ef081a7) (w 0x2e42122c6170489 0x1d1230bc6bd0d86 0xe743b446bd9832 0x1ba47bb4a258d2a)) (q (w 0x13ac2848b3f10f6 0xc43483c1078a 0x20de41b84e490d3 0x35c43dc37b14f9) (w 0x179c134831c945f 0x35c6944a338c5a 0x291628984de947f 0xd741ad80250121))))) (q (q (q (q (w 0x38fc1628a47052e 0x1144038816d033a 0xdac79c40258006 0xd762c1874c86b7) (w 0x2fd2523c5090e25 0x122c61a4a4f89f2 0x29b6071856309e2 0x24253fc773144d)) (q (w 0xc31740918006 0x2a9e0018ae88c5f 0x2d5a557c0031651 0xc52a4ab18006) (w 0x2b360018c7494ab 0x23c24dbc003136d 0xc1e248f18006 0x10fe001843e878b))) (q (q (w 0x10f256ec003165d 0xc1e3443d8006 0xf0600183c0878f 0x22a24d7c003135d) (w 0xc68c48a98006 0x2ba60018cfe95cb 0x347a385c0030e15 0xc2fc4aeb8006)) (q (w 0x2bce0018dac8bf3 0x36fa57fc0031bad 0xc6e34b018006 0x1f7e00187de9617) (w 0x3392233c00308cd 0xc0944b0d8006 0x7ae00181ea8253 0x368a449c0031125)))) (q (q (q (w 0xc7704b178006 0x2cbe0018f249653 0x3e7a598c0031bd9 0xc7394b3f8006) (w 0xce00180329683 0x2cd25a5c0031cc1 0xc7d74b358006 0x28f60018a3c96ab)) (q (w 0xe92343c0030d0d 0xc75543a58006 0x49e001812696af 0x3b1a5adc00316f1) (w 0xc1264b638006 0xa9600182a4849b 0x289a001c0030331 0x15b44f5419998f6))) (q (q (w 0x1db4513456d8afe 0x1ba45db8a1296cf 0x3dc08a88b896ef 0x2dee08d8b5e96f3) (w 0x31c25c2ca550ecd 0xddc7114b878682 0x49e1cd8126971b 0x283c1a187150e19)) (q (w 0x17c4e6863f0c82 0x1c4c1298639050a 0x29445478881064e 0x2cfc4c843438fb6) (w 0x1954142471586da 0xb541a187c500be 0xedc1d781eb0702 0xb7c762834b13ee)))))) (q (q (q (q (q (w 0x247c38a89f70256 0x7aa16ac34b0b22 0xd2c41883af072e 0xb5616a89770687) (w 0x13ac31c821f16d5 0x1640ad828504fa 0x94c1ce8a5503d6 0xe0455f8327022a)) (q (w 0x284a38ac34b0256 0xb5650a88fd05aa 0x18ca418c269065d 0xcac6308a470c36) (w 0x2a3c5eb88811802 0x46c28487db14a2 0x2e6e7ae89cc967f 0x36745ad869d0c7e))) (q (q (w 0x280c52387070c72 0x1c9c5288b3f1102 0x18e431d869c973b 0x3d741e789cc975b) (w 0x280c53a8b5b0962 0x2eb45238b711102 0x1d346fb854b1b3a 0x2ccc10f8b2d141e)) (q (w 0x37c0958727173a 0x1ea25cec2df0a12 0xf3c2fe89cd10e2 0x12c460c82890bba) (w 0x1d342a582bf14e2 0x2cb45078229127a 0x2af453a8b33043e 0x278443f888b1102)))) (q (q (q (w 0xd8a2eec8cd135a 0x9043a147a9955e 0x1ea454c8c33000e 0x1d242b885410d9e) (w 0x23023a1c72b0e9a 0x1ea45018991192e 0x150429e86cf19ea 0x1d343a4854b0a76)) (q (w 0x1f8c5478a9d0e56 0x24f41148b330fb6 0x3d7423a8e6b0e86 0x18ec4e686370c8e) (w 0x1ac45ce8a170efe 0x177452386390d52 0x14f609580df0a12 0x18e429e8ba1141d))) (q (q (w 0x37c28485dd148e 0x11c656453d8256 0x179c46f803f066a 0x31fc09645dd84d2) (w 0x3d7443c8acd05f6 0x273473e8ceb1476 0x177431d863f141e 0x2a744408a470c72)) (q (w 0x1e843f18a510f6e 0xcfc48f8d9f1322 0x284c29e897715e6 0x142406f812b142a) (w 0x2a7a16ac2d513ee 0x240229ec8811816 0x1cac089474382a2 0x294c3bf48718dd2))))) (q (q (q (q (w 0x3cdc3a448c18f42 0x2a1a46fc6e90e9a 0x24060a5814703c6 0xb5616a88df1429) (w 0x56a51dc5211681 0x18dc3544a7180b2 0x398a5cec62d1683 0x2425d8c6e91d06)) (q (w 0x2f725d9ca551eb2 0x2ede24388791d1a 0xc5c18982f51d19 0xd1450a86eb1773) (w 0x3b7a5dec2d512b6 0xb544ad86eb01f6 0x9ac3164bc1942a 0x42c7468053185a))) (q (q (w 0x33740c18bb71a1a 0xd147058bbd1782 0x14e50a82d512b6 0x9ac68b8c211399) (w 0x2f1e31686b09787 0x2f0e0488a131786 0x2f0c06a8df70669 0xbd405a8315043e)) (q (w 0x29c7518a0f00a6 0x2340e780910146 0x2f045098d5f075e 0x27dc5de8cdd0306) (w 0x1bac1a28e0b176e 0x14e50a82d512b6 0x2732046c5130c91 0x18ec32081510c6a)))) (q (q (q (w 0xb5631683f881ab 0x1c4a19ac1510ec5 0xbd443c463595ea 0x12e418c4a1585e6) (w 0x2ef62b1825095eb 0x1a725e0c0890dc9 0x16457b4bc38c5a 0x19446118bae95ef)) (q (w 0x11142af89f71426 0x14c40c3881d123e 0x2bc3a287890a96 0xd4c157829302be) (w 0x26b4466871b06a2 0x283c3bc87f513c2 0x2f4c110822714ca 0x1fa45288309018e))) (q (q (w 0x14c49e837905be 0x26fc7778a36815f 0x18cc0a88764830f 0x33e425984c8888b) (w 0x2fd2259c6ed07c6 0x1bb425989cd030e 0xb5c0f541878256 0x16455783b50d52)) (q (w 0x14c61a5827f050e 0x39ac73285810f5d 0x10dc2b7819e8f5f 0x1bb478f8c230f5e) (w 0x37c4fb419f8ca2 0x23f406b891f033e 0x284c3288531018e 0x87c5328a0f0612))))))) (q (q (q (q (q (q (w 0xde43f48a5117a6 0x264416f8053127a 0x2244f340af815e 0x36742fc419f806a) (w 0x2a043008641139a 0x19e41148aa90fc2 0x27ec50785d90db2 0xb7c0298633033e)) (q (w 0x17e63b68a168a63 0x94c0298a130a62 0x29961a58c3a8a63 0x16b473586990121) (w 0x3954271847514aa 0x12744fb84970d62 0x13ac5328b1d18ba 0x10456889f69553))) (q (q (w 0x285c55487c5146e 0x14c50981150eda 0x1c1c2fc4aa989d6 0x2f260298a37175f) (w 0x2f245328baf1639 0x284c32880531552 0xde433c80829553 0x2ebe6ce80908107)) (q (w 0x11d45ad87311cd5 0x1ac47ae868d0d2a 0x23f466d8a030d52 0x18fc50b89cd14ca) (w 0x194455487130eda 0x305c52888811426 0x14c40418a0f04a6 0xb7c05783291656)))) (q (q (q (w 0x2996029893d0256 0x35c42d6841513bd 0x2d6c04886db0e5e 0x24c2fc8d610e0e) (w 0x23f466d8f3b1406 0x194413f82810696 0x94c08a89e1135a 0x2cac2988083141e)) (q (w 0x14c09582df0652 0x299410f82271426 0x16aa057c93d015e 0x158c61a441581ae) (w 0x1a7450b453181c6 0x20c2d6c62d0eda 0x24f45098053141e 0x29966698e6493bf))) (q (q (w 0x2aa602987430bf1 0x277a5e4c76d00a5 0x131a554ca131552 0x11456e849701da) (w 0x2ca40dd82370492 0x6ee1f186ed00be 0x2d6c23a872f1cd5 0x209c6b086b11caa)) (q (w 0x14c3b68a170e0e 0x277c32880af0702 0x2c7456ece051426 0x2aa450986510376) (w 0x2d5a0ddc9df09d6 0x6ec4df8b298696 0x3a520ddca1313be 0x1db450b8b578e0e))))) (q (q (q (q (w 0x32225e5c38100a6 0x285c5e8c68d0e5e 0x2f425f2c0530eda 0x2f947354bd18702) (w 0x2fbe1c083e11796 0x494307846902b5 0x92436388790696 0x18546ef8bd1046e)) (q (w 0x194421284751cd6 0x1f145f78bcb00be 0x6ec4fb85b118ba 0x284c4ef80af09d6) (w 0x23f459f8c9c8377 0x280c536891f1c56 0xde4095873116ae 0x14c16f876d142e))) (q (q (w 0x122c08d8ab688d3 0x2f943cb8e6a8b63 0x2fdc4e685b11406 0x2a3c5eb88810e26) (w 0x4ac64e87db14a2 0x358404845b185be 0x16c447e8ab3179e 0xde43b68a1708d2)) (q (w 0x1a22234c65100a6 0x15bc3d745b1859a 0x3c7c259860f923e 0xc2410f80c701ae) (w 0x3c5455e89cd182e 0x14c1bc887f1116 0x1a2647e86ed05be 0x35c78f860f030d)))) (q (q (q (w 0x305c184821f018e 0x1bb416f805306f2 0x1240a3418791fa 0x210c54287a301b6) (w 0x124c0e485971082 0x186c26b84d90922 0x1edc19582c904ae 0x1f6c3f18a8f17ae)) (q (w 0x285c3448713030e 0x4ac4f089ad119a 0x11a44fb865105be 0x2ca447e811b0702) (w 0x284c4ef8aa90376 0x1eba024c93d015e 0x35c448f87670b4e 0x87c06380d71e3e))) (q (q (w 0x14c1bc8c170612 0x1c1c47e86ed05be 0x18fc56e89cc830f 0x61c52888810e26) (w 0x2f2450b80491406 0x6ec23489f71652 0x284c4ef86511552 0x4ac49e80af0702)) (q (w 0x1db47448a168093 0x126024897700a6 0xcfc6108acd140d 0x2bac4c240af84d2) (w 0x6ee2fc8052830f 0xedc1d781f914a9 0x7e60fc8f068393 0x256c0dd83490391)))))) (q (q (q (q (q (w 0x194c5f344698092 0x1bc479883188c1f 0x1b845318a148d13 0x91c32883450d12) (w 0x1a26509804912b6 0x1244ad8345176d 0xf7c109831a8f5f 0x84e17986f1098e)) (q (w 0x169c24e8aa30269 0x1b945ad8f99010a 0x12f41ef8eb11b3a 0x1f163838497001e) (w 0x12741cd839f0269 0x284a413c707104e 0x209c2c684751746 0x1c1c10987c50982))) (q (q (w 0x13ac58e89bf092e 0x60c37884690e72 0x1ebc179800f00a6 0x84e509804912b6) (w 0xbcc11a83450631 0x17bc13189fa8f8b 0x1c4c32e8f3a904f 0xed44bb838105ce)) (q (w 0x53c010809318e2 0x356c32a89cd00c2 0x24f44f089ad04fa 0xd14509846911fa) (w 0x1244ad863b0dee 0x155424a414f8bb6 0x1d1408b811b0456 0x2c8c3bc832b171e)))) (q (q (q (w 0x21fc4408a8f09a2 0x9844bb82e70e26 0x18ec2ed814f04a6 0x264438d88270dee) (w 0x8d41a287c50ffa 0x23f44d688cd0426 0x1bc42518a1308d2 0x14c1be804912b6)) (q (w 0x1ebc1018007127a 0x18b46ad414f941e 0x6ea109c23504c6 0x84c509414f829e) (w 0x2cea2aac04912b6 0x334c50148278c9e 0x25dc3b687f1142e 0x184473e82531cca))) (q (q (w 0x194470983451e3e 0x155441389cd0c7e 0xbcc0a7823d0bd6 0x284c23488fd0f5e) (w 0x14c024895b0de2 0x19445c18688829f 0x283c509804912b6 0x53c029893d0cf2)) (q (w 0xd143e28bb6829f 0x1bc40a7891f020a 0x2ee20a7c04912b6 0x8f6024895b068a) (w 0x61e0d381870311 0x2c8c5c7821f0625 0x18ec3898881068a 0x19e40a789f70a12))))) (q (q (q (q (w 0x24f411e86ef141e 0x1244ad86fb00a6 0x285a0d3c46911fa 0x22344e6876d111e) (w 0x53c4fb8c2f043e 0x8f43778a0f0cf2 0x256c37d8053127a 0x69e50981a70092)) (q (w 0xcec02987e70bf1 0x1244ad81a712ee 0xdf42b186bc834f 0x82a11ec77914ea) (w 0x225c1de82910446 0x1d1430b885d07b2 0x8f441482511722 0x19e41b9871b0ac6))) (q (q (w 0x2bac1db45558bb6 0x155448f8cdd04be 0x27dc28488cd04a6 0x31c23488fd029e) (w 0x14c49e8345034e 0x1556024895b0c76 0x69c13e8e111ab5 0x1244ad83451426)) (q (w 0x337442988148c2f 0x185c10f8235171e 0x256c50786790aaa 0x69c0a789f70092) (w 0x24f402983730e36 0x1e340118a14846b 0xd1450981a71d46 0x27da2aac04912b6)))) (q (q (q (w 0x11a447e814f148e 0x1554507863b0dee 0x85412f88f08c2f 0x87c32a87bf1ab6) (w 0x180448f8cdd139a 0x29d4591823d118e 0x176c4c886171102 0x283c11a86790c76)) (q (w 0x14c49e83450aaa 0x53c4fb85091426 0x11a447e804912b6 0x284c2d681a7018e) (w 0x179c6f2404980a6 0xbbc19e8318829f 0x8d632a8d98834f 0x6d60da8ab10361))) (q (q (w 0x8f60358a550bf1 0x284c50b80d50461 0x4389876d0fa6 0x94c10281411406) (w 0xc9c1948be101b6 0x220c76b8a9b1096 0xd443fb878f0fd6 0xd144ad86fb06de)) (q (w 0xa241688aeb076e 0x23f415689ad119a 0xb9c029871b0b22 0xe040248af312ee) (w 0x12411e805281ab 0x35602480d50586 0x90c3288e29057d 0xb6c13682be8283)))))))) (q (q (q (q (q (q (q (w 0x2f2450b8695075e 0x12406a83b315d6 0x358413b8bec847b 0x97e02485a71cd6) (w 0x32c45082570865 0x14b4398832b01b6 0x2c742d7811b0b56 0xa64690825f1406)) (q (w 0x1fcc4f7823d0512 0x60c4d688cd151e 0xb9c38d859111fa 0x25dc37d81e903be) (w 0xd144ad836f15e6 0x2bac5128053075e 0x285c02480d50766 0x195435440cb9792))) (q (q (w 0x21fc3bf89cd047b 0x50434a8a0f0196 0xecc575859111fa 0x2bcc4bb80d50df6) (w 0x284c5e48a170092 0x3561d280488197 0x35412fc9850bf1 0x32e065899100a6)) (q (w 0x35631883fb1a9d 0x2e6a12fc25f00a5 0x29c6478a0f0efe 0x23c36b876688d3) (w 0xe54234820103a2 0x1db45098a170e66 0x35c53e8a511102 0x247c1bd812b11fa)))) (q (q (q (w 0x25dc12f80530196 0xeba047cc4d16c6 0x1db450b825f872a 0x23c4ad834500a6) (w 0x11a63988bb2811f 0x2941608be90501 0x39ac23485558142 0x1aa46f5844f0d1a)) (q (w 0x194430a8c8f1ac2 0x6ec04780490486 0x39ac22982c48b5b 0x1ac4346855508d2) (w 0x23c0248d610d52 0xb1402445558376 0x17e422984848bf3 0x2acc04886950d5a))) (q (q (w 0x2a5c4ad88c111fa 0x2644065891f14aa 0x16b450781bb011e 0x19544e6862d0dee) (w 0x2a0c35645f98aaa 0xb043f680a10f9a 0x9f412982cf1656 0x2f3c02c89770702)) (q (w 0x230447e834b024e 0x23c4c880cb123e 0x1bdc02481bb175a 0x16b4507862d0bb6) (w 0x17e42aa8655139a 0xb1404f83b6824f 0x17e4093895b068a 0x2bdc47e41278092))))) (q (q (q (q (w 0x2b2c43f8e9b04a6 0x273451b8a4f07ea 0x16b45078bad1eba 0x1c244bb86330de6) (w 0x6ec09387071406 0x1ab421b84848583 0x7ac51286950b5e 0x29541da82351566)) (q (w 0x23f458e84148aab 0xdd41da81df0aaa 0x32c48f808f1322 0x280c384897700a6) (w 0x2a5c4ad81270e0e 0x10560dd82c114aa 0xd2c47e8b1d1c29 0x295454b895b082a))) (q (q (w 0x49c37987070582 0x2644065891f175a 0x16b450781bb011e 0xb061a581c8824f) (w 0xb1220ac12b1181 0x1c1c24e4555813e 0x13ac58e812f1cd6 0x1c4c048868d08ea)) (q (w 0x2eb46b086a90d62 0x10544e686551eba 0x6ec065891f11fa 0x90443c85ad141e) (w 0x2944440812b0466 0x12411f895b1096 0x23c4c88127043e 0x284c0dd82c100a6)))) (q (q (q (w 0x14e7018aea8093 0x2a9a047c6c71aa9 0x187a065c3e30a42 0x3892093c45f08c6) (w 0x143c5fa41bb89f2 0x25bc19f8b30882b 0x105455589c48b5b 0x3a144f645f98256)) (q (w 0x1dc43b989f10c2f 0x27b22fcc5f90092 0x1f744f8876d1e36 0x27644ee86ed0a3e) (w 0x2aac4e28bf7149e 0x1a262fc88f50256 0xed4354869503d5 0x27c435ec34b0c5e))) (q (q (w 0x23d434480490ee2 0x185a2fcc6510bf2 0x2aac4f880490ee6 0x1de63b689ec8d13) (w 0x18fc4e286891742 0x17e443f8a91024e 0x17e64f486510256 0x1244e2868713b9)) (q (w 0x1a1e2808bf709e2 0x2764344ca7b1bf9 0x27a438989f10d0e 0x18ec0938a9110fe) (w 0x1ebe09585f913ca 0x7f40fc8a550769 0x31c06b88f50696 0x29523e2c37b14fa)))))) (q (q (q (q (q (w 0x7dc2bb8a4316de 0x245c3e285ac8fa7 0x27b43b980490fa6 0x27c434389d90f5e) (w 0x13ac4f48865157a 0x49c548887f0e26 0x17e44f2863b0256 0x142463388f48b5b)) (q (w 0x1dc402488df13b2 0x21fc38985ad0ef2 0x279431d81271522 0x2e822d6c12b0bf2) (w 0x176c4f285f98ca2 0x27a43bc86878b5a 0xdbc74989888f5f 0x185a3e2ce1d13da))) (q (q (w 0x185e3e2891706f6 0x6ee0dd8c6d149d 0x6c3bd879b009d 0xc2464e8f17081e) (w 0x22245b58abd1022 0x27645fb85051116 0x6ec4ee87070c06 0x4ac02089c50c7e)) (q (w 0x22fc230845f08ba 0x1afc36089a100f6 0x1ebc4f886170bc6 0x2aac2d685db13ca) (w 0x16b42ed89e513d2 0x103e3b989ec809f 0x124207868713d1 0x1afc093404f809e)))) (q (q (q (w 0x2f5c54884d30b5b 0x18f41e78d468bc7 0x118c22f845d0bb6 0x185e3e587128c07) (w 0x27a44f8804f1785 0x399453946878ee2 0x279407a8f45173a 0x1c4c3b6864113da)) (q (w 0x3d1473247af8c5a 0x276207aca7301ea 0x1f1620583cf11be 0x2e7407a89e50c82) (w 0x2044316845f08ba 0x1243d787791112 0x27a4095804f0d0e 0x2e7407a8d888f5f))) (q (q (w 0x27640fe8d030ef2 0x13e428288f513ba 0x100c3d784eb0a1e 0x27a431686870092) (w 0x38043b440f5809e 0x297c52a81511002 0x18b407a89f102a2 0x124201804f13d2)) (q (w 0xfec18e40f58d0e 0x1cac5d846878c62 0x27a23d7c6db0e52 0x3d44e285ed1622) (w 0x1dc44f847cb809e 0x27143e9c9e90e16 0x1f2c024804f01ea 0x4400484008f97))))) (q (q (q (q (w 0x18dc35347dd8026 0x1a5400587b28fd7 0x367436b81f30f52 0x7dc5758a250e66) (w 0x1474024400b930a 0x7de0fb80488a3b 0x1222bac5750091 0x16ec024451f8a3e)) (q (w 0x15f62be80488b77 0x1220fac1f50091 0x11cc02445778aee 0x15e62bc804888e7) (w 0x1222bdc57b0091 0x11e402445738ae6 0x16862d0804888f3 0x1222cec59d0091))) (q (q (w 0x1694024459f8b3e 0x168e2d180488b4b 0x1222dec5bd0091 0x11f402445bf8b7e) (w 0x11fe23f804888fb 0x1222e2c5c50091 0x173402444838906 0x171e2e380488b9b)) (q (w 0x1222e5c5cb0091 0x148c02445c18b82 0x145e28b80488a47 0x12228cc5190091) (w 0x170c02445118a22 0x7f60fe80488b87 0x1222e4c5c90091 0x15a402445678ace)))) (q (q (q (w 0x15ae2b580488ad3 0x1222cdc59b0091 0x7fc02441ed83da 0x7ee0fd804883ff) (w 0x1222ebc5d70091 0x174402445cf8b9e 0x174e2e980488ba3 0x16ba024c5d50091)) (q (w 0x16d424245af8b6a 0x14a62da8528890b 0x16322c4c5b50b11 0x16d4100458d8b6a) (w 0x14962da85248403 0x3912295c5b50a55 0x19445d345b58aea 0x1ece1a68c908bab))) (q (q (w 0x1eba3f6c08703d5 0xd2c0fc47af8a3a 0x205631e8aca83f3 0x3892413c6ff149d) (w 0xe540c348298dfe 0x10de21b8cfa830f 0x14c2425c37b14d9 0x1bfc0dd453186f6)) (q (w 0x219627d8f148377 0x3cea43cc38716b1 0x18b42ee488d8e02 0x223e0fe85d68bbb) (w 0x225e04886470d5d 0x173c2eb81d103fe 0x23062ba874a917f 0x1514394871f0fb9))))))) (q (q (q (q (q (w 0x233666885d70ba2 0x1d32478c5a10ec5 0x1cac3ee88fd8af2 0x11f43f58749122f) (w 0x1bac3e989e90886 0x27a23e5c7cb12a6 0x271407a8953129e 0x1f403d8cd70f96)) (q (w 0x10ac214842700fe 0x7f42ba88cc8fa7 0x143c28288f513b2 0x233607a895309d6) (w 0x1c4c44488110f89 0x1bd43208771119a 0x271422f845d0fa6 0x37fc4a947c58f96))) (q (q (w 0x1f2c4e280f50fa7 0x1f163e289f10e4e 0x20a23e5c5a11191 0x11845eb8a910b5a) (w 0x21fc41345ad8dfe 0x13e42d6c5ad119b 0x1ac248fc63f13ba 0x117c2f1493d88fa)) (q (w 0x16b22f1c6ff08c2 0x29ec3a445ad8c7e 0x254c3758fb292b7 0x1f4a4bbc7c5009e) (w 0x245a3e2c7c5009e 0x1f164bb87c50e52 0x1f4e38385a119cd 0x245e2e880a70b9d)))) (q (q (q (w 0x10043ee82f31431 0x41c07985730ace 0x1a924bbc4c70982 0x25da29fc53f0112) (w 0x1db44f846a58792 0x1f144f6870512ef 0x21fc3bf45ad8b5a 0x178e32086f90bc6)) (q (w 0x25ba4c4c6f90efd 0x1de408d89f113a2 0x25be43f8bd709b2 0x16b44f285e31312) (w 0x23d44e283fd0df2 0x144428f851d13ba 0x1f14230845f09d6 0x1a944f8499193d2))) (q (q (w 0x134c3bc840b0912 0x21fc4448bd71022 0x1f14230845f08ba 0x13e407a89530de2) (w 0x1a962418a5489a7 0x7f40a880490ed2 0x26243b688f513e2 0x19043e289ed09a6)) (q (w 0x173a4c4c99113d2 0x25da4d0c4790ae6 0x27b42b387dd19ce 0x27a44c889a10f8a) (w 0x26fe24b8d04935b 0x26fa4e6c77913e1 0x26244648631135a 0x109c03f807d00f6))))) (q (q (w 0x1bc44d0842b0852 0x26444f480f512a6 0x1f724c4c9c513ca 0x232467381511d4e) (w 0x1bcc37a86f913e2 0x1fc03e807b1312 0x26842158429084e 0x24f2379c9e91322)) (q (w 0x27a437989898886 0x1f743468d6c8de7 0x268423e85cf0ace 0x1de44f889e91322) (w 0x9ad8f8a 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,14942159955973048942596),(1,842268248879898773),(4,128657491853445),(5,140203907309725),(6,1144050109400924263),(8,128657491853459),(9,128657491853475),(10,131952268165252),(16,257522057164194992526507319301),(18,66800715541046731430125701),(25,108312969625746),(26,132506789388390),(27,4353823461293957480455),(30,13208400238713586335751),(31,1085468677548081254),(32,13423403111),(33,1144045712696524903),(34,14362927207),(36,999917878492004448),(39,6912860213),(40,1188989885118226436),(41,6899861496473666691212),(48,900803498022609028),(52,13134568225872584187940),(64,6916519578589406715916121169666054),(65,4612149944718035689517),(68,15369789542),(69,17114833109),(70,7933059333877948137574),(71,1112507869512106132),(72,11678236816),(87,132504641527910),(88,84628054238689389359341587),(89,6329616183304937013886112710892687783852669808923894455125234154962139161300519927812),(98,63475652987732343903125651),(101,8449631219985866236036),(105,132506923376742),(106,534855084482626399623435165798),(114,35667149024785641564061718),(115,1703885825068828578298268649308164),(116,15772442726),(117,9371761230047717007486),(119,9371761230047985442942),(122,5302198325),(123,1396149973036736534),(128,119989614136321549866778630),(134,292185284589669521164983509021),(135,95811097744028966372655110),(136,135805726679142),(137,1139548161054564565),(142,121504424173621),(144,10883966329550874533906),(145,10256777044239291965458),(147,13208400238713586335823),(148,65289927187899670227787924),(149,119),(150,9076626847213527654544),(152,968378385771700371),(153,35726856507589499934414927856974135436),(154,819742003801809042),(155,963857191877664914),(156,963870386419859607),(157,963870386419851410),(160,132506520510637),(166,100066363891861),(167,842274297670320230),(168,140203907735654),(169,131956697014375),(172,604181238061297195281848410260),(179,1924881752448672614255098183005977527084704378400391954438),(180,10404346509174138716187),(189,120409074008211),(192,9076870068534930620518),(195,1148553161084461228),(196,9408947467566359871644),(204,17047716080),(207,1148550411499913318),(208,12214255644),(211,1098978926540390548),(218,75565981135577753012355220),(220,777463219196383572383053914143),(221,463922444504809545),(222,10330573032681254363144),(223,113944505517479178828718100),(226,1107989974220185766),(228,17114267801),(245,11678261401),(246,10805829728),(247,65289410679056260041703569),(250,88521223315552),(251,10805813344),(252,118757524668561),(253,88520954880096),(254,10805780576),(255,10805715040),(256,5940563246247708852321),(261,130869835760325128897200163),(262,127555698188424),(263,1148550411903025342),(265,132503299186790),(270,75868766168444007664091299),(282,1085478023464255641),(284,959366238043398301),(286,16175186121),(290,1144045712696664167),(293,1031423832416952468),(294,9334894772295564501136),(295,73753035317191153861173381),(296,20771662145633012960815346511126167597),(301,1324087980348203042),(302,1324114368627302439),(303,17114292408),(305,11208515686),(307,11745419366),(308,12282290278),(309,819750800901554279),(311,52176661360859018789994067825449648149),(312,6288081817707545731848874188267570),(313,102262970482746),(316,8597119577791592013964),(333,102815948365981),(334,129204227440803),(337,1126029112009703599),(338,9224475521579429896336),(339,16980541675),(352,2089113),(359,100067035111527),(362,1085498365368909926),(372,124825391170226766032961571),(373,94905362591999278646140963),(382,8634058123377506631851),(390,38085258972452033805811718),(393,101167217803412),(398,9076843043636752203878),(402,1396149973036613654),(406,8412670144302153113621),(407,855785096552431766),(410,9408965512754819219558),(411,1053962173263609884),(412,9076870068534930358374),(417,1499289),(423,102763306790159455309299732),(429,3726571098101277630489),(430,16980287645),(431,104466155389082),(434,33551602663466231138893870),(450,119686534117683002794442758),(454,311984466277949301900057903110),(464,1107988325019869359),(466,102815948349597),(468,77072821421571695779962905),(472,125907236135014),(476,2150185509078721673959301611405318),(477,179227241021511),(478,59485062437015105915108400262820184068),(479,250093812170447533423001124868),(480,108312768168068),(481,109412279795844),(482,116009349562500),(483,124805442584708),(491,102762089264516544027893765),(493,269896318663066720822047588356),(494,11953940561512800755716),(502,116561655931021),(503,1026932878649892996),(504,125358554259597),(507,179226167279687),(508,1071984267951915110),(509,118210990497894),(510,14362935495),(511,9076870065234516426854),(512,89070240825423),(519,16912228431),(522,1693418337990156313),(536,269902968788186869195566759980),(537,1825580282690812405835944039596036),(538,11611226149),(539,73753109117679898526916813),(541,1080995317913337959),(542,120407396073604),(543,129203489095812),(545,132506789159014),(546,1148555360107741286),(547,12544182333624451440660),(548,72846230213461798211363014),(550,126941195970631135958433804),(554,626473226745224934811143569510),(557,1080978822957408400),(562,1144042962843959422),(563,75566940483364826897465493),(564,1148553159607959696),(565,1144045712361414830),(569,114912724066400),(571,139105066270805),(572,132505178579040),(573,132506722082961),(574,132505178546272),(575,114912455172192),(577,132505178087520),(578,941364485729419361),(579,117110337872019),(586,1825629815405912092242252031639556),(590,9408947483511224983702),(592,9224371956933029175443),(594,56830176134682654428045087389484523540),(595,107598235323379625314517013),(596,31434764804860238193000473),(601,70126147137343280607690900),(607,9335038892430503157900),(609,990910679573102740),(613,10330559516384881221640),(616,15237560108916392214578),(617,62644250829236673156036296265645547593),(624,140203504681062),(627,9371630605862749773845),(630,12544222867120810532893),(635,84628386433217747979804692),(643,3726625148993857298457),(648,119311441764448),(651,119311441666144),(652,119311441272928),(654,119311307448416),(655,119311307055200),(657,119310501748832),(658,977398781111894113),(660,977398780306587745),(661,977397680794959969),(663,1022641234502095135462077472788),(664,37782178872765186451062813),(668,10883876259756947587076),(670,113950592947543596759023636),(671,125908377215078),(680,12544348970109601751060),(682,95118762975377),(683,77078245363381793302241437),(690,168796006615221842187011064880922290601988),(691,121510733455456),(692,139103053766752),(693,121510732996704),(694,1139542662825353429),(697,121510330736736),(698,139103053717600),(699,121510330343520),(700,139103053652064),(701,121509793472608),(702,139103053258848),(707,9372031488361993412782),(708,8154442781860312612961),(709,1022438076189417620),(710,9298154428527721807969),(711,1126004372998037667),(712,1286297),(714,12913153249393756520478),(715,12913288357932669026334),(716,12913288357382577635358),(717,122610245099616),(718,140202699612256),(719,122610244640864),(720,140202699579488),(721,122609976205408),(722,140202699120736),(725,217903743264660562530653118484),(726,72846230132328277320785993),(727,1004422578033639521),(728,1648386740300103743),(729,1144036915530088606),(730,1139532208202743836),(731,11363649242107861999621),(733,122610379333728),(734,122610379268192),(735,122610378874976),(736,122610110832736),(737,122610110439520),(738,122609573568608),(739,121510599204960),(740,121510598811744),(741,121510061940832),(742,119311038685280),(743,999920078052524128),(744,999920078052130912),(745,999920077515260000),(746,132506520682669),(747,990910679237263456),(750,693319266569670769289208209428),(753,31133566493744191844720665),(754,14647192232167689969698),(755,16577388646),(758,15638012006),(759,15235047526),(763,1499296),(764,16980517093),(769,35667112162822691402408009),(775,9003042556543233196165),(777,1031444725352398980),(778,127558718357668),(779,180877582467160),(787,131406874861670),(788,15638241382),(789,131404995551334),(790,16175145062),(791,1148545461147344999),(792,16577650790),(793,17114783846),(794,35667148997762394196836372),(795,132507192090726),(801,140203773485158),(802,140203772993638),(803,132507191599206),(804,7969961829224621981798),(805,1148557008972849254),(806,70125667499472766603804774),(812,13134581738870691110980),(814,3088695),(815,1031441426146426982),(817,126941712560545388294848554),(821,1148553161084395695),(822,1099010815598895206),(823,134155787853926),(827,32519805371484503681167478438865655560670323720196),(830,123315045777652445849600045),(831,9076766462650938220691),(832,17114833077),(835,8560307181928007909478),(836,16980287614),(837,1148550410090913894),(840,1148545463496335462),(841,1071961176664260710),(843,134706349072486),(844,1148553160681832623),(845,1148547113166618726),(846,140203907678310),(847,855785096552530022),(848,4612140928723895885849),(849,1099004216918745190),(850,1148550410157940832),(859,8215217717723365528774725096161300),(860,304564685535939171768556896278),(862,1148550411701133415),(866,12581228962302216781874),(889,8412715213833666035791),(894,1396185707433091110),(897,124824837894019089818902553),(898,1148550411500175462),(901,1148557009375273062),(902,1139543212245418086),(904,1148557009375182950),(906,6288178384283906235895162436206612),(907,56494765991440855491439745914795950100),(910,139100771754132),(911,16980254925),(925,1099010815598821478),(926,84628054247696038992486420),(929,140203907653734),(934,2072796),(936,170981977817176),(942,15089787958356128956422),(948,140203706269886),(949,139649520476204),(951,139100771754005),(955,14351864145614343290884),(956,16912474191),(957,14499438098204019703812),(958,95118762942609),(959,1693418337855938585),(960,31435797948646748888268820),(961,14794766178158820032578),(962,14610172612439680614406),(963,134698496720948),(964,15089733908562725355524),(965,9076883580983482564710),(966,15369412786),(967,3449141),(968,102761941677051505598177305),(969,128451984121095870547787811),(970,3547417),(971,132506722083017),(974,237708063293524588113074192390),(975,3434420939639543337634424304236807586849013764),(976,1387141124380139545),(977,14794640053176776130566),(978,128452353245149422426816524),(979,65289853518031260963217555),(980,1126002723126460560),(981,1144019321196298385),(982,3186967),(983,1139548708729856096),(984,9003002020299303198868),(985,1135006072613347387),(987,3514649),(988,13208332683068834390054),(989,3219739),(990,881506399244266231986502672420),(991,1044945626817921169),(992,3514653),(993,3547421),(994,2072655),(996,1085496717242605670),(997,42373665605458113640286044282482311184),(998,3481959),(1000,3252517),(1001,1148550411902967904),(1004,3547437),(1006,128657491853391),(1007,12550865053),(1010,113944653095951862753304596),(1011,17114267831),(1013,1085496718383513702),(1014,10805780625),(1016,31435871731112846156939289),(1017,3383611),(1018,3416379),(1021,11695532999000167858180),(1022,1098981125765111972),(1023,3219781),(1024,9408924972658705547366),(1025,14499618272979467206722),(1026,127555697967143),(1028,3252551),(1032,3514697),(1033,3514711),(1034,463926292795432998),(1035,8449410519962276364451),(1036,1556663),(1037,1107989974287311011),(1038,15053020595190753755202),(1039,3318111),(1040,9408979008708549451930),(1041,900808995714924616),(1043,206715098947657),(1044,103366958029716727928602697),(1046,9224480056517621768355),(1048,855785096552300646),(1050,774708206148550700),(1051,609131789255712101706524459154),(1052,1144003375592931454),(1053,127554490236937),(1054,99517413433497),(1058,8412444961024397615207),(1059,729668911339962396),(1060,3514721),(1061,4612077878327770497053),(1062,93091014735465544235196441),(1064,17047142519),(1065,3449189),(1066,255046176864330879080394727460),(1069,959366238378950813),(1071,3449191),(1072,1026922973514604573),(1074,124830999178606649434103833),(1075,1697886199932551188),(1076,9334782168009349824601),(1077,2580789),(1078,1765480330611736622),(1080,16980336853),(1082,1134996176338190460),(1083,936859234150260876),(1084,6369444227231715122959992228339758),(1085,11363757329598631878676),(1086,1085493417700860006),(1089,3449209),(1090,516129),(1094,51509674117993261889263145027350167556),(1095,990910679237206112),(1096,25234210844),(1097,73752592523240602864861316),(1099,8892375593001367502950),(1100,3383679),(1101,1053962173800874068),(1104,140204511191142),(1106,65894279507321682803384404),(1108,986391133604241540),(1110,9076829499850306502758),(1112,544755278848768290661585780868),(1113,837725059920863261),(1114,267425577109543161499457191961),(1115,1108011415703437414),(1116,84122707067025),(1118,1148550411500257382),(1119,72846340911942288244785248),(1120,1139548161054515296),(1121,990909029164671124),(1123,881516070650823149021578207252),(1124,529870376669163829950157144080),(1125,1085496715363328102),(1126,226506308247625),(1127,118210990366822),(1129,9076829509745978261606),(1130,968384433957838950),(1131,9224403478281526370406),(1133,1099005867796758630),(1135,16980287584),(1137,963853891127795736),(1144,9408965512754617835616),(1147,1139548708125474840),(1150,16980222048),(1152,3122224120148755144278218659919299570659557380),(1161,94906580495976993749688370),(1163,999920078052008032),(1164,6896648207698118955661719977599005),(1167,117654657032265),(1169,125906363768934),(1177,135802438246554),(1179,1053962173263740972),(1182,132506722050144),(1184,1108016365586137190),(1191,1139543212245295206),(1194,1053962173263806516),(1197,16980541566),(1199,125907370434662),(1205,140200283357354),(1207,4204033514595888350457448026103804991745081369),(1208,1139544860908306517),(1211,17046675535),(1213,824258249557721190),(1218,17114292384),(1220,132504640864352),(1221,1053962173263855674),(1223,7221379650771543236786418746949652),(1224,119311306588239),(1226,9076883580983482826854),(1231,75566497644411817886523546),(1232,8892330561406831796320),(1233,73752334255336413226942612),(1235,8052879221495280024446808461721604),(1236,1044961022799421604),(1237,8449599696438547857609),(1238,999916228754276431),(1239,120409074065540),(1241,619044377030187124733630783666),(1242,1071982619825324134),(1243,8191327264458147430550),(1245,109961364119641),(1247,604183656060523896177241456840),(1249,117661167190105),(1251,2793781),(1254,17047715919),(1261,1135035763589218428),(1265,110512462102572),(1267,9408924972660584398950),(1269,131957100593356),(1271,11437512782895235981337),(1273,628940037776913478527738871934),(1288,77078097879485251711287399),(1292,9408938485107660308582),(1296,1148550411298848870),(1297,1144045712696500327),(1298,140203907596463),(1302,122608030015634),(1303,11363757329598631878681),(1304,1144024266716463193),(1305,1085491768299282534),(1306,117657945514073),(1308,846844682090604492249562013718),(1309,8449626716386238865554),(1310,73751374903034196318838939),(1311,84628386437720248095547414),(1312,139102516625466),(1314,74357129229059453252870342),(1315,1693418338057363481),(1316,12148121740),(1317,138551887667272),(1318,240188176125331214833752940564),(1320,3416373),(1321,3088693),(1322,17114325136),(1323,841834894010688850359902347284),(1324,1126002723462078616),(1325,1044950023656472721),(1326,1310873),(1328,9003002018649833939091),(1329,1044961022799683717),(1330,5172618634400957297853993127026866),(1331,228706338275416),(1332,309521886412761362250599170108),(1333,12349284497),(1335,2150158270771006118228631549427716),(1336,7969822190145161576593),(1338,3416405),(1339,132506722214093),(1340,11437841596249796960306),(1341,16980598910),(1342,1387141674270367764),(1343,16913399905),(1344,3481957),(1345,108207678930658481849253926),(1346,14647012050793696116740),(1347,1582191373794443236556237485244420),(1348,25942680003081725013854013281011702741382419578886),(1349,1085493416627044497),(1350,1085493416627183761),(1351,3383607),(1352,3383655),(1353,32644797613785567904186404),(1354,23576710020813959689478148),(1355,1556661),(1356,1053944579064438924),(1357,1387177408666705940),(1358,3514709),(1359,126033911292098154030465044),(1360,10330901836139807842326),(1362,217895582830901704302031716372),(1366,26297272793356932942602248),(1367,12819325072),(1370,883922437347187605057835679766),(1372,9076798002144061595846),(1373,16980541627),(1374,3547445),(1375,2287666511357753344020),(1376,132507124867277),(1377,1085495065156288657),(1378,968384431340593300),(1379,9076798002144061595798),(1380,100065961246871),(1382,12819292304),(1383,1044945076995088536),(1384,9076770979996407218326),(1385,17114833140),(1386,9076761955752708694168),(1387,2150158270771006118235229424582662),(1388,314463368523481624088825462792),(1389,217896187293811511616619069460),(1391,134702322122836),(1392,12544222866020157857812),(1393,1026909235994984544),(1394,69218973125745250625945748),(1395,7859114700806403817619),(1396,108314177724548),(1397,11678261405),(1398,9003033546046450606276),(1399,1603338098971279396),(1400,1026920231916568620),(1401,1499293),(1402,604180331256179953477579325604),(1404,64382716314343088936083592),(1405,1031434827197628552),(1406,16980590821),(1407,7932928714643804110992),(1408,116010624786578),(1409,187474652233816),(1410,35667149015778442175086612),(1411,134152566546579),(1412,1098979476296114323),(1413,17114267805),(1414,9408965495708966043801),(1415,9408839395470833500310),(1417,12544177830023884120084),(1418,1531271707766587412),(1419,73752592536779443454517410),(1420,574473094970082794893887996036),(1421,1135009364772757533),(1423,134152768102563),(1424,35667149038294789903327252),(1425,3416421),(1426,1085493416627118216),(1427,12282355862),(1429,1396149973036736550),(1430,16980418724),(1431,73752592536779443454361757),(1433,1387138925356941332),(1434,842268248879898778),(1435,1044931331824574600),(1436,1044931332428554376),(1437,8560320698775009566884),(1438,1085478023263002777),(1440,132506923630694),(1441,139105000005852),(1442,140204712960220),(1443,3837377677628094578708),(1444,140204713083100),(1445,1053962173867958469),(1446,1139513522411446436),(1447,12751995033),(1448,5132068673492344190401825829625876),(1449,35667148984235100693889049),(1450,8117409660680814149772),(1453,1148555358362779792),(1454,12580949703387970306068),(1455,1396185707433091094),(1456,26599504347338682325344261),(1457,1532057),(1458,1107988325019869334),(1459,16913399935),(1460,139104999874717),(1461,3837319117087701352484),(1462,31435797948630255207292957),(1464,468424944620576788),(1465,138001259675772),(1466,9777071615334374490116),(1467,1139542661415788640),(1468,93697396390432779767570485),(1469,11437553330685313736729),(1470,12544200349672429264915),(1471,1148519072331612310),(1472,1130524467246309524),(1473,127558718234787),(1474,1148555360443547792),(1475,140200014774425),(1476,3837337146331765317661),(1477,1044940129259872392),(1478,11363649242107526488084),(1479,1603340847884836900),(1481,1148550411701584047),(1482,94905362591999278646181930),(1483,99135754527523827993837585),(1484,846815067318801235305653002262),(1486,16175161446),(1487,140203907702992),(1489,16174940361),(1490,126035128777207018860814356),(1492,8449581680390569140357),(1493,1099007517265797316),(1494,140203906637925),(1495,9408965512754818695312),(1498,9003002020299101339717),(1501,1148550411903107280),(1502,20771662145633012813227876524625338397),(1503,93998336303003415255498774),(1504,75566940623002805772632166),(1505,17114734694),(1506,138548935122972),(1507,16174940262),(1510,73752924596188818204934349),(1513,11363757328498919055396),(1514,137451504328858),(1515,3383639),(1516,13208400242012121243718),(1517,102762089264516543759458309),(1518,959367887847719045),(1519,1693410641006108727),(1520,11437373172956055093273),(1521,7932928714643804045465),(1525,9261256435132012273865),(1526,112711553024157),(1528,138004078862500),(1529,7971828801270361396126752725704710),(1531,206715098931273),(1532,102762421323925919114010644),(1533,250090185208498722006635028500),(1534,106393699810843989130215456),(1535,102762421346446116274118676),(1536,56830784998207272559928974162472091673),(1537,102762421346442267177754644),(1538,102762421346442267177951261),(1539,13134568225872584286281),(1540,12544200349672563974212),(1541,2072669),(1542,12544925429212436267028),(1543,14610298737421724516418),(1544,968375087236694163),(1546,9002979499001893167261),(1547,11363757329598632009764),(1548,12544339963460102823956),(1550,9261121310098747441318),(1551,65289853454972069885542548),(1553,1044961021926809733),(1554,9335025395928627650713),(1555,11437512780696078565398),(1556,217895582757101217208311382024),(1557,240186059508878591315727818760),(1559,12148048020),(1561,995381289220677764),(1562,227807566732857313112256561172),(1563,2072787),(1566,84628054391824420939399176),(1567,1044945626817937553),(1569,102815948365964),(1570,131403183644834),(1571,815240603533221972),(1572,995415926924337330),(1573,102266996998196),(1574,1532087),(1575,8892384607350602285229),(1576,12752183456),(1577,292185284737256998297772924948),(1578,16980598881),(1580,990879889488969755),(1581,9003096601389707141321),(1583,124824727087445609443172371),(1584,103367511405016791560798230),(1585,140200283406496),(1588,140203907481775),(1595,8560284664479895593158),(1596,9076793500193768792262),(1597,17047617661),(1599,9076653869361651925167),(1600,13208332681419566948390),(1601,132506520682660),(1602,132506520682533),(1603,13909259411126936436756),(1604,1148555359906619582),(1606,108203214782563847118823462),(1607,16175112400),(1609,137451504328874),(1610,228705331486793),(1611,1396198906136059959),(1612,1098979476296147091),(1613,9297974263098257735804),(1614,11363577188362316300313),(1615,8043699253277296402579),(1616,12544200349672429494291),(1617,9224362949183414984863),(1618,93393098625440303915671572),(1619,12544222866021097381913),(1620,703179261901438377002587602964),(1621,1053962173263822902),(1624,777463219122592087540249108499),(1625,1148519072331612335),(1626,12544222869320035377172),(1627,1860053724232704050),(1628,31060032041904160473561125012703293039438213578768),(1629,7099685189522523655457626275430420),(1630,102762716471831098466869268),(1631,7379400247656378327068),(1632,134152700993684),(1634,134152700993700),(1635,11363577188362718978073),(1636,1139548708125704244),(1638,12282405024),(1639,84628054328761381772492817),(1640,139104999932085),(1642,3837319117087835594788),(1643,564532698138107373520033136656),(1644,1531274456747122755),(1647,116561655046169),(1648,12544348970109601751108),(1649,777464732567262873716017938458),(1651,1148553161084854494),(1652,13134568228071808999492),(1653,125907571769477),(1654,132506923434159),(1656,628946385854892998704788848712),(1657,139102516633757),(1658,12544200349122673451028),(1659,7221379650771543236788617971671108),(1662,132507124736145),(1667,604183656060523895077528502472),(1668,846818388839539144148914872342),(1669,77078097897524390775996594),(1670,76472380334370796231393426),(1671,1098981125765111981),(1672,140204712902839),(1673,11363649242107861958661),(1674,139102919499902),(1675,463926292661215268),(1677,73752334255334215747051668),(1678,15369412756),(1680,94905178115550792137392154),(1682,129207985938633),(1685,9076761955202818662552),(1686,75566940623001156841021618),(1687,2393557092557860895833532154454036),(1688,2190757759251544686370865824809028),(1689,25691961333322227715874838),(1690,12349317265),(1691,29319661241962540315353113),(1692,73753035317191154599559368),(1693,113945612425733335698653254),(1694,9002970490153102155909),(1696,1022571721747150195846537592854),(1697,9003002018649968648388),(1698,2941257),(1700,103367511432038939215175750),(1702,1139511872942653613),(1703,609131789255712101706524459157),(1704,9002984002601856040981),(1707,1031449121452834983),(1708,982944339723124794798035222532),(1710,5172633493307874108342654270357656),(1711,1482912),(1716,196270745256024),(1717,35667296643782474791059492),(1719,12544240881519320178708),(1720,77078282319927483605622948),(1721,881506399096678750456002289700),(1723,76776124651994073097543806),(1724,9408839395470833500358),(1725,138550947840058),(1726,7969822189595405746312),(1728,777463219196379063835288641562),(1729,3837359664329902170141),(1730,9371783744745506840637),(1731,138002401026172),(1733,954846687443263509),(1735,12544348967910376710169),(1736,1026937276964839561),(1739,117658147291287),(1742,1148555360443703471),(1744,57430765657770610398552216),(1746,1099005867797004469),(1748,1144013822228578430),(1749,1044961019980619909),(1751,1135006073687089211),(1752,1135006622973837436),(1753,9003002016999425630355),(1755,1693418338057379865),(1756,127555698212997),(1758,604183655912936430039031128212),(1761,7896030720696392024215),(1762,2535603290470288584192343247396889),(1764,1039906509295987820911399493677),(1765,954875284611965077),(1767,812120101421584147895967424520),(1768,1022575348745992497062811754541),(1769,102762421346442267177754649),(1770,16980222109),(1772,102766848583040953855057940),(1773,29319661241962540181110813),(1774,7859123712404174839860),(1777,1099004218328031428),(1779,102762421305909871135760404),(1781,135805257162916),(1783,8449581680390569533588),(1785,959367338091774085),(1786,13134581738870489555012),(1787,2072823),(1788,134702725193901),(1790,16980590805),(1791,16980590773),(1793,842269349196890252),(1794,1031445275377049801),(1795,95117756170373),(1796,138550679707702),(1797,16980025507),(1798,132507124572325),(1799,109963512029321),(1801,132506520559782),(1803,12148121748),(1804,11611054213),(1805,12147007509),(1807,99516809453721),(1808,1144048457918652542),(1811,26297272802366881110859801),(1813,12751970457),(1814,11363442076524667445268),(1815,15369429173),(1816,1053963823134769180),(1817,9298212976966775767068),(1818,1107988325019869207),(1820,74357940935343790536409266),(1822,9003002018649834406021),(1823,7563944286425678323845),(1825,9372080991117005791285),(1829,103371053314990781107970127),(1830,1085493416627044488),(1831,1053962173263970376),(1832,6641530511650326749316),(1833,113945612353666944493731862),(1834,132506722050193),(1835,1044961021927202980),(1836,6346382552037966684181),(1837,1148557008570065101),(1839,9002839869819446394901),(1842,1053968221517553861),(1847,1053962173935091798),(1848,837767947586076827),(1850,11437841578103627202582),(1851,140204578832588),(1852,139654889193569),(1853,604185469892033728732838142116),(1855,954862637879017556),(1856,131956697792617),(1858,17114833125),(1859,42374132442590650273090883088098410644),(1867,828762948495507592),(1870,36558090559803122968849322293882757268),(1871,1053967671761666148),(1872,1053962173263577112),(1873,1085493416627183752),(1875,140203706245335),(1876,4949472509238775234879745149796489),(1878,140204712829085),(1879,6653284013773808845578436851466244),(1880,140204578537635),(1881,138548666441752),(1882,103367511405016790553763859),(1883,1085486270942593169),(1884,8634058127776761315525),(1886,13134545706773861965860),(1887,8412616112100734443564),(1888,125357748953229),(1890,11363577188362450542621),(1892,3394597273063037247507),(1893,9335106469518751998149),(1894,887303694256808068),(1895,135805257162925),(1896,1098994869458903124),(1897,11363649259700249575429),(1898,30528771542542449228791813),(1899,1387141674135920659),(1900,126034243374027727887212580),(1905,129661131472797063147208712),(1906,116558433886297),(1907,102762421346443917250895892),(1908,129205167038628),(1910,886400735498763035597200678959),(1911,9003002018100078125204),(1913,6678527593585029709868),(1914,131953543389330),(1915,8818597611812162986124),(1916,102762089264516541343498245),(1917,99516876472364),(1918,1531274456680013844),(1919,6678464537692285845532),(1920,12618036868861838139465),(1921,103368729025234195102474310),(1922,125357748199527),(1925,986392784549421203),(1928,1139548708125507612),(1929,11363577188362450542617),(1931,1387155418501259283),(1932,828753601908383889),(1934,1085478023464247432),(1935,1099007517265797284),(1936,9002839869818506813524),(1937,1080981020705308821),(1939,76170185777458886386819196),(1940,68916889258320926084333709),(1941,8117526754271327133829),(1942,26296424243129542303260697),(1943,1130529414847176891),(1945,102266795630643),(1946,11437373172956323569689),(1951,626453277144555715635190382620),(1952,1044961021390299300),(1953,11363577188362316259333),(1955,12618577296968697438233),(1957,26297272793356932942659609),(1958,9298154421375527026716),(1959,12544200351321898524692),(1961,227807566732857313112659238932),(1963,9002839869819446247468),(1965,206723823353944),(1966,16174882961),(1968,1144036915261628574),(1969,1144052309028421790),(1970,217903743338447538825491324948),(1972,292185284589678529463749853209),(1973,103371385505016089722675270),(1974,1085493418573504685),(1975,959367887847727148),(1976,959382731590189211),(1978,9408969993261010895003),(1980,562203297226368351743966718439428549238806),(1982,1693418338057461785),(1983,1391677163023638553),(1984,84628386433234242399084569),(1985,1387164214527172653),(1986,8117526758669373644940),(1987,74357940975877835846017202),(1988,1085498367650898065),(1989,9224227823600259997843),(1990,139104396026057),(1991,122610110759111),(1992,102763306749625409194270788),(1993,77078245480485830652608687),(1994,139104999932117),(1995,73753109063630655013429452),(1997,11364032118995359801380),(2000,9076770979995400216723),(2002,1044961019980554373),(2003,15237582615918338859061),(2012,9003056068990242037924),(2013,37783285749468853671665700)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2438809 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1bdc0938a911199 0x35e24e8c63b0bb6 0x274402088c9092e 0x1de44f889ad138a) (w 0x109c03f807d00f6 0x26443e2842b0852 0x1de2379c9e50de6 0xa844b548c98f8a)) (q (w 0x4140e5817d0122 0x245c2a4800f05e6 0x159c2e88b17098a 0x247a0bec7310932) (w 0x1f7467386330e0e 0x268446489f102fa 0x27a44c886f30dda 0x3c7a0bec9ad138a))) (q (q (w 0x5f44a941cb848e 0x5f64d689c501ea 0x18941e48d450815 0x143c30886f70c7e) (w 0x1004129821904c6 0x3fc079827f11ea 0x117c22e8ae5020e 0x254c12386ed08c6)) (q (w 0xd144a9421981ea 0x16b44ee440181ea 0x100c27585111f1e 0x194420082188b5b) (w 0x27c210cc17d0b5a 0x1ec37a86f90f96 0x10a4213807f00fa 0x150c26044018856)))) (q (q (q (w 0x2bb462d45ad8a76 0x2eac2d687dd0ae6 0x1bb428e83e30c9e 0x1bcc10c89c48de7) (w 0x27a210cc9e902fa 0x16c52a46f39312 0xd1c0fe815d076a 0x27c46db88f501fe)) (q (w 0x187c548887f0ef2 0x118c22f86f30bb6 0x10043e2821913ca 0x176c093405b82fa) (w 0x1bce0fe8156824f 0x13e44e884d30e25 0x8644f2805b138a 0x16e4ee817d0802))) (q (q (w 0x27142f1896f0e25 0x147c28e8f8f11ea 0x117c4ee805b09d6 0x8644f287c508c2) (w 0x16e4f4817d0802 0x16c2d088c913e1 0x2d2c20e405b82fa 0x14742cd83fb0f92)) (q (w 0x167c3ee440188fa 0x1abc32386370122 0x5f475b841d07be 0x175a269c47d0a3a) (w 0x16b40e887dd0ae6 0x5f402e84130122 0xc4478e44138a3a 0x150c3d886e5162e))))) (q (q (q (q (w 0x10945a585450a76 0x44432386270826 0x11f428e86f102fa 0x1fac23e86af09a6) (w 0x18ec4f489c508fa 0x279402d86390c82 0x1a2c4bb405b8432 0x13c4e289e908fa)) (q (w 0x27b402d895301ea 0x224532405b8f8a 0x49a088c4971432 0x1f1420741278c76) (w 0x1a2a02dc05b02fb 0x27b43b989e908fa 0x8663e2877913e2 0x1bbc04486291b49))) (q (q (w 0x271407a89530623 0x145c20e40f58432 0x544357421987f6 0x1f144f6876d13e2) (w 0x1dcc23e440f8c5a 0x104e20787c513da 0x16847538ce70fb9 0x277437c8e4a883b)) (q (w 0x134e02d89d908c2 0x5f423c81510839 0x2f5c2698631081e 0xf3c22f840b101a) (w 0x2714320805b13b2 0x117407a89e50826 0x271207ac7c5139a 0x3d428085051312)))) (q (q (q (w 0x3d64f4805b13b2 0x103e23f81ff0091 0x2bfc56682650389 0xbbc387833d081e) (w 0x145c07a804f12a6 0x11cc0f680488827 0x1cc427187dd026a 0x27c43b386db0e5e)) (q (w 0x104e20985171192 0x27a220ec1fd0769 0x138c09780910d2a 0x1d9c3b484130db6) (w 0x107446489f10e0e 0x3d40278953068a 0x25da209c517081e 0x27b4207841314aa))) (q (q (w 0x218a209c5170f8a 0x3a8c31280471dc6 0xd144f48e1304a6 0x254c231845f08ba) (w 0x180c66b863f009e 0x276407a86f70a0a 0x109c214807d00b6 0x1176215807b00fe)) (q (w 0x25da209c413138a 0x1f144f684130b42 0x118e0f680908827 0x27a423e83b51726) (w 0x271432987bf14aa 0x27c41a2824708ba 0x49c66b87c50ef2 0x13c46a488330f9a)))))) (q (q (q (q (q (w 0x16c4ec841313ba 0x1f437b845f08c2 0x1ec03f84270852 0x3d402789530856) (w 0x91c578404f82fa 0x9fc5c1826a80b7 0x91c1ce839b068a 0x135c30e832a80f7)) (q (w 0x1424245811b09a2 0x1f65eb8a8f0df6 0x239203fc5431c71 0x2b3207ac91b193a) (w 0x315447e412783fe 0x182c32889ea82fb 0x1b9c00880130066 0x2cb439587290db2))) (q (q (w 0x9a460883fc8067 0xf846f1441392be 0xce0be8032884f 0x175a0bec1fd0ba1) (w 0x1414389442988f2 0x37c4338a468857 0x117e0278a8888bb 0x2a1a230c04f1529)) (q (w 0x13c3c244d3809e 0x15160278c0e8a87 0x1d722f1c04f0f45 0x13c40e4603809e) (w 0x189602788028c3b 0x32e2313c04f0f05 0x13c218475d809e 0x1de60278ad68863)))) (q (q (q (w 0xe123c1c04f0f39 0x13c1c64385809e 0x1e16027879e871b 0xee20b3c04f02cd) (w 0x13c1df43b9809e 0x1c5e0278716877f 0x29ba3cec04f1119 0x13c33e479f809e)) (q (w 0x20602780808cfb 0x2ca33bc04f0ced 0x13c48040b3809e 0x1e0e04b8782809f) (w 0x2f847a58aad0706 0x1f6c54789ef194a 0x1e8e09582e10612 0x33423e2ca850a85))) (q (q (w 0x18cc19a47c98e4e 0x1f2e0ff83b2866b 0x1f360b180c90321 0xfec52284430801) (w 0x1192200c4970c62 0x2eac3eec5730ace 0x26aa401c3e31c0a 0x39ea406c4990ace)) (q (w 0x225a40ec6ed1e3e 0x3642419c1ff03da 0x8642eb842318ee 0x110c28b83fb1066) (w 0x3aa460f486788fa 0x1bc41a38dbd02ba 0x1fac3ee488d81fe 0x1aa244bc0350bae))))) (q (q (q (q (w 0x1152464c0910d1e 0x6d247ac0330dce 0x2aba0dac73702ea 0x24061db83af03fe) (w 0xa0248fc37b0b55 0x16843b3495380ba 0x195449e496b8e0e 0xb46168809092df)) (q (w 0x28944bbc5c50d59 0xecc0f680910d2a 0x15ac2e9498994aa 0x1c6c534499183ee) (w 0x26b61b5898c9357 0xeca4e2c4830d59 0xd1c1d749cd83ee 0x2766019874893a3))) (q (q (w 0x27624eec4830091 0x11f421149df8dde 0x1b3c151824c8847 0x9363a687490b12) (w 0x28024f0c77313fd 0x27a652a89e58eda 0x2d0a4f6cadf1da1 0x7fc04849f18066)) (q (w 0xe5454b49f783da 0x27fc56f8aba93f7 0x27ec500876d1407 0x2a5c2aa8acc940f) (w 0x27f22aac23f199a 0x1cac44d8a07189e 0x1bac3a4874d0e52 0x284e77b82c2941f)))) (q (q (q (w 0x281c35486b108a6 0x262250ac9fd0872 0xafc3168a230ee6 0x27fc509806f047e) (w 0x1be21c8a07141e 0x1bc35684531491 0xb42037c9fd142a 0x16842e942d1839e)) (q (w 0x69403a445383ee 0xb141db8029013e 0x69611f83451c2e 0xb1415f809f05a1) (w 0x1be03781a49313 0xeba0d2c5a109bd 0x5943cf4a078676 0x207c2ca4a0f82c6))) (q (q (w 0x21e41a987d70a6a 0x39fa29ac2e70e42 0x17da40fcf211932 0xeda43ccacd03fe) (w 0x285652a8a1383fe 0x27a240ac81513f1 0x1a44e8821f1e32 0x1bc49c89ed0cf2)) (q (w 0x2c8c47c834913f2 0x209c43f888110ca 0x20564b9881504a6 0x1c0c6a087571731) (w 0x46c3bf887f17ae 0x13e4201863b0dee 0x1db44f649d187ea 0x205450089d111f2))))))) (q (q (q (q (q (q (w 0x27fa40ac9f912e6 0x49c50349d18eda 0x20543b88127999a 0x88c6e483b8940f) (w 0x19e44c68a930bfe 0x1da44ff87330d06 0x12442498d110ece 0x204c5cc84d70b26)) (q (w 0x2174431885f1646 0x7141298c810d72 0xcec5bf839b022a 0xbbc5038a010e12) (w 0x231427c83f5102a 0x176c37b806f1272 0x71620189f90c76 0x39fc05a80bb09c9))) (q (q (w 0x33041a181270a56 0x28043b68adf198a 0x1c3c20180410fce 0xcee19e81c513ea) (w 0xb9c272c0930f39 0x73c010898d0402 0xebc48d83811406 0x24e44d28d5f103e)) (q (w 0xd1431d85db00de 0x27e43bf887f151e 0xcec4b988f90dee 0x2a841da46b98ee6) (w 0xca4129838104fa 0x122427481150656 0x2634173871b09a2 0x28043fe87070b42)))) (q (q (q (w 0x19e4034876d043e 0x1042ed806f1272 0x100c0e289f5068a 0x1e5443f8a8f0a1e) (w 0x1dfc4408b231116 0xcec4b986f713f2 0x1cac47e889a9027 0x27fc40ac7490e52)) (q (w 0x1ae647c86b91026 0x353c0a685c309d1 0x1040a6c3b70626 0x100c0e289f5068a) (w 0x1a410f86cd0d8e 0x2c8c35c8adf0cf2 0x23e437b877f1102 0x1bc49c89f90676))) (q (q (w 0x1a635c8adf0ee6 0x1a4037c77313d9 0x170e2d089e48677 0x170c024848313d1) (w 0xcec28c81fd076a 0x27d41a2806913da 0x2722034c9fd038a 0x1bc4fe806912de)) (q (w 0x7163b88a0080df 0x207c1d781cf0401 0xcee1a28adf1abe 0x27f40348ba31391) (w 0x11f43b9833a8b87 0x27244fe85c30902 0x122034c06f00d2 0x16842078a2508c6))))) (q (q (q (q (w 0x15e444d406f88fa 0x5441d545c38ad2 0x29c501803f0d5e 0xebc04380850146) (w 0x18b41a2833b1abe 0x205409e89fd00d2 0x23e201fcadf13fe 0x280201fc03f13da)) (q (w 0x27f4316876d0d3a 0xeca01fc03f00d2 0xfa034c1e90726 0xb5c23543118622) (w 0x274219dc60d0d52 0xc6a1c9c03f13be 0x28c751431b988e 0x28942e28b9288d7))) (q (q (w 0x19443b981ed0122 0x27fc1c98a0108d6 0xed2235c03f13be 0x2804235865100f6) (w 0xfe01f83110726 0xfa037c51700dd 0x113c353403f868a 0xfc4fe407b8c16)) (q (w 0x209c1fa8d3a8623 0x1ba446043938c7e 0x7c00e830e88d7 0x17163778e20803b) (w 0x33da305c6f11c41 0x1e7a35cca751646 0x38425388138446 0x12ac258848d091e)))) (q (q (q (w 0x2f8a40aca751646 0x21441348a0d05de 0x217e1a486f70df2 0xacc1118a0f0325) (w 0x182c2158a0090c7 0x217c2e28a1f0c82 0x23063758e208857 0x24a406385630961)) (q (w 0x182c500883d1c2e 0x231c70d8606918b 0xf3c46289470cf2 0x14142e28a1f0c82) (w 0x2c8c53a860b1402 0x158430e48c59102 0x34425587890aa6 0x33a435f85df0036))) (q (q (w 0x17fc46385df8c0e 0x18762828641079e 0x23143c4c8c11455 0x1bac4b8442b8856) (w 0x23162a585631456 0x204a463c60b1402 0x28a2409c67b0ce6 0x3844098947167a)) (q (w 0x12c4246848f094e 0x270447088c70956 0x171450f860b1402 0x251c33c8788918f) (w 0x20f62e28a1f107a 0x20f44948d69118d 0x217c6b4483d90be 0x17fc2ef898e918f)))))) (q (q (q (q (q (w 0x28044e088e1118e 0x20f42e28a1f0c16 0x387a2efc42b13ae 0x171450f8607043e) (w 0x20f42ef89291ad2 0x177e21589d710be 0x146c2ac8c091419 0x99c14246078a46)) (q (w 0x17c1a48284907b 0x1fb404848c78c72 0x98c0758d7d02ba 0x287c31d883d118e) (w 0xd2402f86390b8a 0x3ac303878881d7 0x275c3058a010bbe 0x230473c43498856))) (q (q (w 0x275c2efc5230b8b 0x11f421246078856 0x181c2e28a290caa 0x275c02f83490792) (w 0x3ac38943498856 0x29d444085df10be 0x3ae21589d70692 0x3ac280896f1451)) (q (w 0x182c500842b13ae 0xb2c32c830c81d7 0x1ee430f8b97038e 0x2c8c4088f0118c2) (w 0x22044448bd71522 0xfd42ed83cf10fe 0x36a40778312838f 0xc361a28c99163e)))) (q (q (q (w 0x15641a4c1f7076d 0x251a212ca750962 0xc4c70b821f1f76 0x1bac5158425018e) (w 0x12c2212c345061a 0x1092215c0d9118a 0x241c215892910a2 0x28a2212ca7501d6)) (q (w 0x152c2ac81f719e2 0x156653a84b1162a 0x181435f8f91077d 0x385c10f89470cf2) (w 0x31c06e80cd0626 0x1bac5158ce10ab2 0x241c1a288e1061a 0x3365918a7501d6))) (q (q (w 0x1094066842b1251 0x336075890714ea 0x275c23e8833076d 0x1dfc63d86390c76) (w 0x241c1a288510e26 0x1dcc066888101d6 0x37623b8dfe819b 0x25ba066c0cd1456)) (q (w 0x3745158a290ee6 0x33606683cf13ae 0x1bbc328833b1c25 0x287c514830d848e) (w 0x3ac4838509019a 0x36a45ee8838819b 0xcee3788487163e 0x33450083bf868a))))) (q (q (q (q (w 0xcee19d8a00819b 0xcf407589070a12 0xc3450f4425819a 0x371419d430d8cf2) (w 0x33419e80eb120e 0x251c186871b084a 0x2bfa186c99b1452 0xcee3878acd18fe)) (q (w 0x199c50086f11a59 0x18b41228bbd0cca 0x287c35886ad0c82 0x7fc5468483076a) (w 0xc34506870f0676 0x251c212896f13ae 0xbbc19e8a290aaa 0x36143b9871b019a))) (q (q (w 0x2802122c9291336 0xc4a06ec3bf01ba 0x36a441c81330052 0x1b1c5b28d97017a) (w 0x324c6d08265147a 0xe3c0758bd514b2 0xa6066833d05de 0x33045b280b51b51)) (q (w 0xa436486d10ffa 0xcf406e8a2b048a 0xa60668af3019a 0x2c5c264851d07dd) (w 0x1bc4002800f01e6 0xfd475a80e6817b 0x3763298b3a819b 0x3ae515811d1401)))) (q (q (q (w 0x3aa099c4bf0ade 0x4cc23285810b0a 0x6b45aa80ef12ca 0x38fc23240eb8536) (w 0xd640b881751072 0x1ac1c88aeb01d6 0x291a077c29b155e 0x158c28481338fca)) (q (w 0x6b606b837b0256 0x9163b986891455 0xc363a685711aed 0x241c334843508b9) (w 0xb8432a85910d52 0x2e8c24082a51336 0x1d342c18a010256 0x3e3450f80d30c76))) (q (q (w 0x275c1868a7b0e92 0x18ec5a9890681a7 0x2bcc5ce85911302 0x4ac06989470452) (w 0x3e343758a1f12ca 0x29ec5b48a010e92 0x37fa069c9d7061a 0x194469c42a594f6)) (q (w 0x16442738bfe861b 0x1904389888114ea 0x152c2be86e7143e 0x28043a687490a0a) (w 0xa944b2812b16d2 0x2592069ca7b01a6 0xbd441b43598052 0x4ac61343bf8dc6)))))))) (q (q (q (q (q (q (q (w 0xce60448338884b 0xa7c41c8f0b08c9 0x2fb416282bf00e2 0x9441c442b8536) (w 0x3aa012c29b02e2 0x9423240eb874a 0xaec075402582ea 0x96077802506be)) (q (w 0x943be8aaf0855 0x14c1208838804b 0x27cc59a819b02e2 0x20e2029c0250536) (w 0x1cc0d981711c0e 0x26bc3d440eb8536 0x5d45aa806b00e2 0xc07584650e6e))) (q (q (w 0xaf2001c02500a6 0x327c41c80710482 0xc21c8441053e 0x5dc04840038536) (w 0x107a012c2ff0f52 0xed2029c0a1013a 0x2cac048838103da 0x3e946dc825304ce)) (q (w 0x3be2cd846481d7 0x99c1fc89b507f9 0x7b423e80910c8e 0x5de31481ff1066) (w 0x390c4cd80031251 0x66e39c836f06f6 0x31ec3b9817714b9 0x2a9404b838c8537)))) (q (q (q (w 0x1f8c3db873d028e 0xc8c16480d714fa 0xcfc134814e853f 0x8a433c88b4829f) (w 0x5143c181468577 0xcfc43c83ae8593 0x17c290815c871b 0x107e5b18992874b)) (q (w 0x1352215cb6311d1 0x183a190c6c30642 0x2e47c544358492 0x13563b68962897f) (w 0x2972273c47d0d4d 0x15663b8855583fa 0x211c77f80fb185d 0xd1c3758b091c16))) (q (q (w 0x16d43b78efc8adf 0x1bac396874b0a96 0x243c4408a750ee2 0x224443f8a8f16be) (w 0x2f142ac88e50236 0x101404b84608b03 0x2ccc0a38145003e 0x122c3c880df18c2)) (q (w 0x7e27e811b0df6 0x21fc547888501ed 0x46c2c0890b1122 0x249204bc55911ca) (w 0x13448a82810caa 0x94c04b8149008e 0x36c1828785043e 0x1dc427e87950592))))) (q (q (q (q (w 0x222c55e89110712 0x81445180f70716 0x2a3c2c0890b084a 0x239408d889110fe) (w 0x16d47ca45c58ab2 0x268c19b45b58e5a 0x90442388a90186 0x30e14b82811672)) (q (w 0x1a3c0618277057d 0x37e414b835f05b6 0x16d449383791212 0x1f2c1d781ed0122) (w 0x52402389250766 0x31c2e28307012e 0x94c00f891b0592 0x10941c0838b0712))) (q (q (w 0x160448582df01ee 0x1e5453a8b5f121e 0x22045478bd7157a 0x13f4448887f1116) (w 0x228c2ac88e50236 0x34316401f8ee2 0x86c10a807f0502 0x10f44d7899f06ce)) (q (w 0x3c4081806b013a 0x11040ba81b10366 0x120c2e985b31ec6 0x7dc1d98069155e) (w 0x12ec0da400d8aee 0x120c2e985d70b66 0x340348aaf0d9e 0x362bb81f70766)))) (q (q (q (w 0x29842e88a2d0361 0x1a62bb851f01f2 0x34520876d1331 0xc7c3a984cd0ee2) (w 0xb4461831a80ff 0x41425180070056 0x3a7423c85d28057 0x230c24d885b145a)) (q (w 0x7dc08281b10992 0x1eac3e540978aee 0xac76680968187 0x25e2bb81f71f0a) (w 0x3dc417a824b0179 0x8e403981d51126 0x6c401580970766 0x15dc0fb81051f0a))) (q (q (w 0x50428e8ec08057 0x3dc41d584c50992 0xecc2bb81b103aa 0xdbc43a409783ee) (w 0x241205ec0f11bba 0x21fc5478be10eda 0x1bec59c86390e26 0x1db441389d482eb)) (q (w 0x98c37e8a8f10fe 0xdbc48241b584a6 0x11f40da421591d2 0xeac0ee82811322) (w 0x4c56c804702ea 0x31c05e8233053a 0x18e408d8f2b0766 0x2f84547887f0e26)))))) (q (q (q (q (q (w 0x13f437d82e7070e 0xac2bb874d042a 0x133400680690186 0x1dc40fb831f0ea6) (w 0x25c0db406980fe 0x2fb204bc57703ee 0x25c05e80690466 0x1fc2bb874d1e56)) (q (w 0x34061802b03ee 0x1dc418f8753099a 0x1a43a68dae80d3 0x30c03f85770056) (w 0x1d4c3b884cd001a 0x19743bf402b863e 0x25bc10a89d517c2 0xedc17386fb0696))) (q (q (w 0x25e23e85d680d3 0x1a450e40bd8a3a 0x1ba4376876d03ee 0x1fc1c3802b0de2) (w 0x11f4293402b8ee2 0x276a034c5d30ba2 0x145c326407f8c6e 0x30e31c81531d02)) (q (w 0x1a0c30c86310671 0x17420bac2530c72 0x15a44f541b58b3a 0x11fc04842158af2) (w 0x8ce24d83c48437 0x69211cc6530965 0x69628884970e0e 0x298477783410275)))) (q (q (q (w 0x294376815d02aa 0x113c22d83ef010a 0x1dc451440a58986 0xc60188ae88497) (w 0x3f64ff80fd10e9 0x56a18dc53b0b5d 0x57219cc05f0a46 0xe321a0c1fd0a3e)) (q (w 0x1bc40d343678ee2 0x1640fd815a834f 0xe261f98f0283f7 0x54422183fd07fd) (w 0x15a42e9438b93ce 0x30fc56643ab8b3a 0x76c68843c5867e 0x74c2a443ef96fe))) (q (q (w 0x17c410e86e483a7 0xffe24186b0843b 0x3684499443d8ca2 0x38f472884c48967) (w 0x15660ff83b48977 0x118e2ac84630769 0x21da2acc51115a1 0x147c37944818902)) (q (w 0x121c08388348b03 0x17163b989448b6b 0x3e1a2c1c5830aee 0x1dc44a340e981d2) (w 0x17c63738bc08bbf 0x24ba302c5eb01b9 0x15fc49b46078e5a 0x3fc56a84668c17))))) (q (q (q (q (w 0xbbc19e8b010632 0x125c24d86d50de2 0x741ed433d8db6 0x35cc3de82e305ca) (w 0x1db44a2401d860e 0x96e165825a85cb 0x1dec30f86230faa 0x187c12d86228597)) (q (w 0xf6e2888d4284b7 0x183e1298c8d04d1 0xeca30cc57f0e8d 0x1d6c356462393ee) (w 0x28944fb85d28cb3 0x15cc23c86590ccb 0xcfc1d084628cb3 0x2f2347c7090736))) (q (q (w 0xf12353c1f70aee 0x1aba1e2c2690bda 0x32cc23146af8c5a 0x2b343b881fe8da3) (w 0xebc2fb839b128e 0x1d6e77d892a8de7 0x32f23b7c6eb1981 0xcfc379455f8abe)) (q (w 0x24b46428b328de7 0x19c449f89430de6 0x11e423489368efb 0x16843328a250906) (w 0x24ec4a384698e0e 0x1344245876d0ee6 0xb7c08e877d0fb6 0x195c379892d0df6)))) (q (q (q (w 0x196e4a1865b0e32 0x196c495805b1905 0x196e338893f1286 0x24b437d84150d39) (w 0x1c6631c89430de6 0x1c6638c893d1269 0x1db43b98639128e 0x250c53a8881148e)) (q (w 0x24b437d855f0efb 0x12945b847838de6 0x24b449a83f708fa 0x5c11744a58de6) (w 0xf3c3508ebd0822 0x188430f8257094a 0x1aa4358868308da 0x2a445eb87d11012))) (q (q (w 0x2c8c445879510fe 0x1c4c44488111102 0x176c379892d0df6 0xd14383814c802f) (w 0x24ac49d821f0912 0x219475e8de7069e 0x24d475f80410d42 0x21fc2f980170caa)) (q (w 0x1c4c4408b2314ea 0x24b437d813d175a 0x15142188bc30de6 0x251c4a187831262) (w 0x152c23440178eda 0x53658984b11276 0x220452386390e31 0x24b437d814d14ea))))))) (q (q (q (q (q (q (w 0x251c3b989430de6 0x195c32d83c90eda 0x5c3be8550829b 0x1bcc49686fb029a) (w 0x24ac1a383b6802f 0x24b43a08a7d03fa 0x2af400b88e70de6 0x387c484414d905e)) (q (w 0x1e04258821f0ac6 0x17cc49a8ebf0c82 0x1344245893a845f 0x176c389887f00de) (w 0x1bec23e868b0c76 0x1bcc49682e71286 0x24ac2478100869f 0x8bc6f386410f02))) (q (q (w 0x229c1a789351d7e 0x17cc00b88e71262 0xd2c0fe8c62845f 0x5c473822f125e) (w 0x15442af85450862 0x8be4988947029a 0x534117873f1831 0xa6a0a6c76d0ee6)) (q (w 0x194400b88e70d3a 0x250c0a68671127e 0x8bc35e876a845f 0x250c00b88e70ca2) (w 0x5e0a68671127e 0x36ba0a6c00b125d 0x61c1db892f068a 0x16c3778fb8830f)))) (q (q (q (w 0x194453e892b068a 0x2af453a8a57127e 0x24b437d888b1102 0x5e49a80170de6) (w 0x16e5fb86390d39 0x24b437d80170e26 0x27dc0c389350de6 0x1c1c39c806f144a)) (q (w 0xea434e40178b42 0x24ec379892d126a 0x61e473863912de 0x2f5c117cf4700d1) (w 0x1c4c5b8887f0a96 0x1bec52e88e7030e 0x24ec25186f3125a 0x164c6974187802e))) (q (q (w 0x27dc0fe8a2511ce 0x24ec245818703be 0x1bcc49686fb002e 0x5e3b989430ed6) (w 0x251a0c3c1c7104d 0x2c2c48441c78392 0x3640e388e68393 0x5c3b689470392)) (q (w 0x16844a341c7868a 0x38ac317869c8393 0x1bec38986391286 0x38c48480df11ce) (w 0x24ac3b68947002e 0xa6e379892d038e 0xd3e1c08b7914a9 0x2a3c379892d1c56))))) (q (q (q (q (w 0x1db44a3829b10fe 0x242406f88e7018e 0x5c0e3892b01c6 0x71e32382da802f) (w 0x6c20a6cdaf0299 0xa6e0fb85771226 0x13843988659126d 0x156216dc773088a)) (q (w 0x320449d44318e0e 0xb7c3f9829a88d3 0x1dcc06386f3125a 0x24bc38d80171272) (w 0x1a9445e429b8016 0x190431f893f05b6 0x24d414d887f0e26 0x24e437d87730d4e))) (q (q (w 0xa6e379892d002e 0x147c49d886511cd 0x1296379892d0a22 0x25ac49d88650199) (w 0x24c445384a51702 0x24e4379892d0df6 0x11a2066cbd7018e 0x2e04102820712d6)) (q (w 0x31c49c84a5019a 0x24ea066c01b1522 0x10c4073846990ca 0x3dc1028115015a) (w 0x10406683811656 0x15dc5e186a7126a 0x5c49c8931114e 0x2a3c0c186f3125a)))) (q (q (q (w 0x35c43b240ad8036 0x19441c086831e3e 0x24fc59586210dda 0x1bec1128205040e) (w 0x33610f86f3125a 0x1da440085a107f9 0x2422102c1510c5a 0x1ce4181837b029a)) (q (w 0x81e2828016829b 0x5444d08ea7126d 0x10c638385a119ce 0x15cc270c567126d) (w 0x10421889428aa3 0x100c2d087071572 0x13e449d850b09d6 0x10c63b582071272))) (q (q (w 0x15662858575128a 0x223a317c03308d5 0x350c31789bf089e 0x156421889450dd2) (w 0x143c285893b11ce 0x10c620184eb09f2 0x29f41b686070e9d 0x24ac389888b157a)) (q (w 0x3bbc48480c701fe 0x24b437d86e9184a 0x113e28a84970de6 0x1dcc3b681c90b9d) (w 0x72423c89428393 0x113c4a285150ee6 0x1566218893f0c82 0x251c2418a5512d5)))))) (q (q (q (q (q (w 0x181e3b9876d0392 0x26fc364844f128a 0x190428a84030ab2 0x113e4a18431127e) (w 0x1db43038eb1128d 0x20d44a189f1128a 0x2ea46a18a6107d2 0x125c28a844f0dda)) (q (w 0x251c4138704889f 0x29f4528876d1102 0x31c07c890906f6 0x20a22acc6f3125a) (w 0x13142e884890b26 0x10c43b9851f03fa 0x21fc5eb844f1276 0x1bb4227893b104e))) (q (q (w 0x181c382876a8c0f 0x24ec20183fd0ab2 0x5622acc945089e 0x1bb43b881598a3e) (w 0x164c0dd460781fe 0x1b541f4893719ce 0x131426187b10912 0x251c38287730a3e)) (q (w 0x156449580ff0c0e 0x113c1fe893b0dda 0x5622acc9450806 0x1dcc07f86f10806) (w 0x251a0acc92b128a 0xdec0a689090056 0xae4a286f3125a 0xfd40678b751d5d)))) (q (q (q (w 0xf2414d8a211212 0x24c428f858b0986 0x204420183fd027a 0x29f400d80c71112) (w 0xc1c3b68947044a 0x1c4c015888b157a 0x56416f84310c82 0x24ec4a28559127e)) (q (w 0x1bcc49686fb089e 0x1d344a28773114e 0x2942eb402b9286 0x85c0cf8942814b) (w 0x10408880c1106a 0x169c38385491aba 0x1bcc01584030a52 0x1cc424c83eb0dda))) (q (q (w 0x2f841c087668223 0x22da0acc6f3125a 0x564547887f082a 0x17ac74382dd042e) (w 0x24b401588e70df6 0x10520cfc6ed0de6 0x5640448a8f10fe 0x3044978e8705ce)) (q (w 0x1bec0cf88351152 0x16742a4840307fa 0x144449d87310932 0xac47386ed0f62) (w 0x10520acc6f3125a 0x67e379892d0df6 0x18cc0cf84a510fd 0x239c3d8811102b2))))) (q (q (q (q (w 0x4461f586ed0056 0x2e5c249804b0f89 0x1e5440884d7028e 0x222c44481bf17ae) (w 0x95c12c819f10fe 0x24ec08d83f50fe2 0x229c31987070c7e 0x1bcc49686fb1262)) (q (w 0xfd472984148097 0x128449d85930236 0x17ac02088351a9e 0x10c420186fb0112) (w 0x1bcc496802b11ce 0x1dcc0da41598932 0x25146d78aa503be 0x127449d811b1d5a))) (q (q (w 0x24ac0848557026a 0x26bc41a892f05e6 0x12c0ac86e50172 0x1cc408880c70972) (w 0x24b401588e70862 0xfac1e486ed0de6 0x27c44a2404b8932 0xbcc77941118eda)) (q (w 0x446088894682b3 0x21fa025ce650096 0x1c1420a819f90ca 0xf6c4a1893b07fa) (w 0x1bec5a289450ee6 0x24b401588e70806 0x44402586ed0de6 0x44679a892e8097)))) (q (q (q (w 0xaa0dac6e713b1 0x6fe29089350b06 0xf941ef81ef1161 0x6fc01584c3126a) (w 0x6fe2c181f101f2 0x25143b986a71285 0xd2c0df41ef96d2 0xf7e64b892e837f)) (q (w 0x3c24d8583165d 0x24e449586f10eb6 0x18ec6b48aee801f 0x124e23e8048889f) (w 0x1dec5f98ef91665 0x1474406449d9942 0x148628080168943 0x155e24b85110989))) (q (q (w 0x11a64b584690889 0x1f4c4d084e10b9d 0x1dc42ba44e18b42 0x25143a6876d128a) (w 0x1ebc23545598eda 0x156404589468b07 0x19da303c5c50b17 0x1f3c0dd82310d7e)) (q (w 0x3343b187770b26 0x2a445478931114e 0x1c4c4408b2310fe 0x24b437d84310c7e) (w 0x3dac0aa40cd8de6 0x103423680470092 0x23c06641558816 0xfd40aa872f0792))))))))) (q (q (q (q (q (q (q (q (w 0x1a34473893b03fa 0x35c06786570fa6 0x15cc2b38909126e 0x251430384a5015a) (w 0x204443f8bd70b16 0x29f400d80c71112 0x1bec389888b157a 0x24d4218863f16d6)) (q (w 0x250c379892d05be 0x239a00dc559128e 0x6c015829b1cb2 0x25142ac89471286) (w 0x222c55e8a7d0b16 0x24d4218863f0e26 0x6e379892d0df6 0xb6c52a84830d5d))) (q (q (w 0x5442c589450ee6 0x15644a3801b1286 0x18ec38589428037 0x25143b989e2811f) (w 0x15644a3808b0036 0x175c2d2821a8037 0x16ba045c9f70ba2 0x131a056c54703ae)) (q (w 0x33637883e5020e 0x24b41c083950221 0x3340ac41118de6 0x121c41a41558dc6) (w 0x14720ddce0b068a 0x2b4c4a2421b8ee6 0x14743b889470436 0x86e00d892b0de2)))) (q (q (q (w 0x554251800f10b5 0x121c7ab400f9256 0x5561a281550de2 0x86e00d892b0436) (w 0x8c624d84970275 0x223457286090d61 0x1240ed8231098e 0x3fc28f81fd0b02)) (q (w 0x3fe37886f3068e 0x1db449b8b9f128d 0x277c4a285730ace 0x27da118c01b1256) (w 0x8c42eb804b19da 0x812118c21b126a 0x251c49d8a5510ca 0x1d344a2876d0392))) (q (q (w 0x1dfc43f81ff0b7e 0x239c37d893f126a 0x726379892d01fe 0x2194088c1110889) (w 0x251c270872f1276 0x159c4a289370eda 0x7242eb85750ae6 0x24fc3bf887f151e)) (q (w 0x239c49a86fb0462 0x6c495821b01fe 0xe2a0e4c6f3125a 0x251c31984450db2) (w 0x94c3a689450eda 0xe0419083f50656 0x2a3c5eb8a3909b2 0x10c4379892d0df6))))) (q (q (q (q (w 0x24fa118c93b0b26 0x24b437d804b0efe 0x1c1449f404b8de6 0x1db4413877f128e) (w 0xa6e379892d0df6 0xa6c16dc74d1289 0x24ec08d823110fe 0x72428885bb1f1e)) (q (w 0x86c07f88e7126a 0x1bcc496801b1256 0x1cbc25281108393 0x21fc547876d128e) (w 0x24ec46f89450536 0x3fc473851107fa 0x86c49a801b1256 0x1544332876a81ff))) (q (q (w 0x1daa088c8df128a 0x3fc02489f7144a 0x237c4a281c90222 0x251c52a820e81ff) (w 0x237c4a285bd0eda 0xa6a088c0ff0906 0x24ec1fe8445033e 0x24b43e9872f14aa)) (q (w 0x239c3b589350de6 0x237c4a281110056 0x3fc241821b126a 0x295439884688223) (w 0x1db4025894710fe 0x154449b802b11ce 0x3fc23c84830222 0x1bcc49688df128a)))) (q (q (q (w 0xae4a1821b126a 0x1ca4305404b8ee6 0x177a07fc7490e9a 0x2514378811195a6) (w 0x6c495802b0096 0xc5407d81588037 0x3bec1a386eb0626 0x24da015c6eb160e)) (q (w 0x1d343a485690e52 0x3ee375804b91fa 0x15c42c282a7126d 0x2c820acc6eb0e9a) (w 0x1bec49a8ebf0c82 0x67e2f986f3125a 0x72607d86810bbd 0x148410389e31269))) (q (q (w 0x6c49c81c9128a 0x16840be88e68393 0x5c29084eb0a12 0x24ac00d8939023a) (w 0x103c52a417d8392 0x83e28b85a112d6 0x37c4848ac511cd 0x6c49c80c701c6)) (q (w 0x2d6a10dc1c91256 0x250c118cd9d1eba 0x16c5ef429b8e0e 0xc4e2c888e680b7) (w 0x2af47628f131212 0x24e44a1805b1116 0x24b40e4892b0036 0x141c473405b8de6)))))) (q (q (q (q (q (w 0x24e40da8591127e 0xc860e4892b0036 0x22045fb83351285 0xc844848ec514a2) (w 0xa6c49a805b0b42 0x24e40be894508ee 0x24b40e4892b0036 0x27c202dc9470de6)) (q (w 0x2fec61a893f0a96 0x72449582df01c6 0x251424586f3125a 0x6c49c84f1002e) (w 0x5f4190890882fb 0x24ec2788017128a 0x5f600d893900b6 0x389c69b83811399))) (q (q (w 0x1bcc496859111ce 0x16c49d81c91256 0x24fa14dc01b1272 0x2204389808f13e2) (w 0x3b1461a8a510a96 0x24d414d890901c6 0x122c00b894502fa 0x251c02d893b09e2)) (q (w 0xb7c00d89390df6 0x1bcc49681c91256 0x5f60da893e80b7 0xc84320810d1211) (w 0x5f400d89390df6 0x72449586f3125a 0xa6e3b8896e821b 0x16c4a1810d126a)))) (q (q (q (w 0x2d8c1ef8338821b 0x16c379892d0696 0x239c0fe8505126a 0x24e408685010a12) (w 0xc863ed8a8f0036 0x24d4190821b14f9 0x43427885051276 0x724495801b1272)) (q (w 0x16c17286f3125a 0x16e0aa892a8037 0x148449c801b06f6 0xdec3a48944821b) (w 0x16e484805b0036 0x24dc5f5810d0aa1 0x1cb439b8735128a 0x24ac1bd8944821b))) (q (q (w 0x55600d86f10dd2 0x24240aa810d00b5 0x24ac06681ba80b7 0x24bc1ba836d128a) (w 0x242424b801b00b6 0x24da066c1ef00b7 0x1cdc39a810d982a 0x36bc49780cd0d92)) (q (w 0x6c02d800f0606 0x1ca4395810c801f 0x16c0078b690dd2 0x1cac6ea8936801f) (w 0x17b4326405b8e52 0x43652a83b2819b 0x94c066879d0126 0x21fc1168a8f064e))))) (q (q (q (q (w 0x251c0478f7d08ba 0xb7c37d89310ee2 0x3c0ac892b1272 0x1bcc49681b5127e) (w 0x6ee2be874c819b 0x3362c888e7019a 0x251c3838d9d1285 0x3340fb8aeb0ee2)) (q (w 0xc8c64640cd80b6 0x77c57581451142 0x222c54887950766 0x32247be868310fe) (w 0x142402d86fb011e 0x564495893901be 0x24b40da893f001e 0x27342ef83810de6))) (q (q (w 0x1dc4211405b8702 0x18ec4a383fb1286 0x291c0238639011e 0x2a3c3db887f028e) (w 0x33408a83290fde 0x239c06f850900b6 0x24fc49c86fb0b22 0x56449582df036a)) (q (w 0x16e379892d001e 0x24bc1b6802b1255 0x16c484801b16c6 0x24fc7c68942819b) (w 0x3bec24f80d48393 0xd141df8315062e 0x3561fd86310dd6 0xbfc3d4805d1631)))) (q (q (q (w 0x192441b8ac9000a 0xdb4497872d186e 0xfec2f680d51256 0x17cc00d86f30c62) (w 0x16c48480cd0392 0x195441d4005801e 0x94c12c8943009e 0x100c49888a7077a)) (q (w 0x21fc54880d90a12 0x1bec523888b0f2a 0x251a027c6f3125a 0x12b410785530166) (w 0xb7c112804f194e 0x24c44538dff1256 0x21fc06c85090036 0x17fc1ec83d514ea))) (q (q (w 0x22045918601043e 0x1bcc49686fb148e 0x72400285db0c76 0x16c48480cd11ce) (w 0x12a027c00f1272 0x12e3648a7b0ee2 0x1bac2fe853d1255 0x12c40258749009e)) (q (w 0x364284874d0a96 0x18ec523888114ea 0x16c48481c9000a 0x24b437d800f1272) (w 0x1606688e70de6 0x1cc40248473126d 0x7f42d0820f0e5e 0x148400b850911ce))))))) (q (q (q (q (q (q (w 0x3c49c8005128a 0x1600289450ed6 0x1e7a007c01705b5 0x29d47a78b7d1dce) (w 0x291c22e8881044a 0x250a025ced501be 0x12c31c863b132a 0x152c2b889370cae)) (q (w 0x1bec49888a7001e 0x24fc379892d05be 0x375400b8945036a 0x5c4a284db09ba) (w 0x302c4a2400f89d6 0xb1c269404f802e 0x2cac19483570126 0xb7c3b3838114aa))) (q (q (w 0x1dc44a3870714f6 0x1fe41bf89ef0866 0x13c5be8c190202 0x2a3c3f98a75196a) (w 0x21fc440822d044a 0x24c44538a4708ba 0x5c4a2801b0df6 0x37c379892d05be)) (q (w 0x13c04785de809f 0x145c0da893f001e 0x5c4a2851b11ce 0x1427585131272) (w 0xe540c4400f8306 0x24bc3b889470e0e 0x6c007890906da 0x24aa007c0050a2e)))) (q (q (q (w 0x5c4a2800f0d02 0x14289893909d6 0x1600285170bbe 0x5642a58a4d1211) (w 0x3ec3b889470f92 0xac2da88e71272 0x24b40638e0b068a 0x3e002893b0de6)) (q (w 0x30bc18b82f51df5 0x3c00bc6eb068a 0x13e5698946801f 0x16e37481110b05) (w 0xb7c5eb8c010625 0x21fc54784770d8e 0x242437d84f10e26 0x1b9c49f808f1b06))) (q (q (w 0x1449d8947009e 0x1bcc496800f1256 0x16ba027c05b1272 0x2ce3b18765073e) (w 0x13c066c5690e99 0xe7434c893681ab 0x7f42eb808b08e6 0x1b1c60088e70a46)) (q (w 0xb7c002893b0e96 0x1bcc496800f1256 0x251c02d893908ee 0x2f5c54780d5009e) (w 0x15f45c489088117 0x1c4c43f808b0a96 0x24b4007892b0df6 0x16c49c84f10de6))))) (q (q (q (q (w 0x1602780051276 0x251c002808f02f9 0x143b889e2800b 0x30ba002c9e30b8a) (w 0x16d4007c3451ede 0xdec4958345163e 0x5a027c1550036 0x5e70583450b6a)) (q (w 0x24bc396811301fd 0x6c00b892b06da 0x2424027894502aa 0x6d45a8893e802f) (w 0x1414379892d0df6 0x1449a8207128a 0xdb4497872d01c6 0x24d410389450036))) (q (q (w 0x29d4606404f800a 0x24fc75f877f1102 0x24b437d804f0dce 0x81c4a285050de6) (w 0x13e0718005126a 0x24bc0278b6311cd 0x24e4484801b06da 0x276449f404f802e)) (q (w 0x239c06c80fb033e 0x13c49586eb0056 0x5c49c8207128a 0x5e4848005126a) (w 0x24e44958105001d 0x5c0028935040e 0x250c0a6876a801f 0x3e4a2801b001e)))) (q (q (q (w 0x24aa027c4970a51 0x37c52b405b82b2 0x1dfc4408a750a1e 0x2ffc1828ed88117) (w 0x29d43a6854b0afa 0x24fc32087131102 0x1bcc49686fb036a 0x24ac49a85050036)) (q (w 0x5c0df89390056 0x6e4738005001e 0x220453a8dd90e99 0x1bec0da893f0efe) (w 0x1449a86f3125a 0x1600d80df001e 0x5c002835d1271 0x3c00b805b001e))) (q (q (w 0x1600780170376 0x3e264804f0985 0x34841a881c30865 0xb8421782930e46) (w 0x28043b88348802f 0x6e1d78d3514aa 0x15f44fe800b0389 0x1ca457e400b8e9a)) (q (w 0x2c1ad898c8057 0x161444d802b13f2 0xd2c47c874d0ae2 0xd1440f400b8036) (w 0xd7400589570dd6 0x280200dc0050017 0x13e4e4870b0536 0x3b9412689ad16d5)))))) (q (q (q (q (q (w 0x25cc2c8872905be 0x15c45798f5d1136 0x255c1148dd50e9a 0x3e344fc863b007e) (w 0x13c0dd89fd1392 0x6e00d800513fa 0x181201fc771120d 0xd7400d404f846e)) (q (w 0xacc50781948037 0x301c11582230cf6 0x20ac3e18a811d7a 0xf3c28284b1105e) (w 0x12342a984aa80b7 0xf3c66c8814811f 0x19ec3398a750c82 0x3ee1668eec81ab))) (q (q (w 0x189207fc54d0955 0x2ae2080c6730cf6 0x14cc41441058a22 0x4465eb849109a2) (w 0x2e32089c42b1295 0x1f9c514414d81ae 0x3dfc3d04155867e 0x2b3405386b10c72)) (q (w 0x34c2fb83af1252 0x266c4b2812b02aa 0x1f9c1a18029120e 0x29e626838d067e) (w 0x27f20aac7a110c1 0x56650489251bb6 0x234a0bec40f1709 0x11520cac41304d2)))) (q (q (q (w 0x15cc5f5419f8066 0x83c397873112aa 0x256428684d512ca 0x2544284895709fa) (w 0x143c4a885830a1e 0x6fe286850912ae 0x70e17383871729 0x10720e2c9230d3d)) (q (w 0x15f419b41c98696 0x15e47a641ef93b6 0x83413541ef83de 0x8361218004840f) (w 0x86e170836d1bb5 0x286a121c5ef078d 0x18cc0a8831d0112 0x1cc42ce817c8537))) (q (q (w 0x2400883c282fb 0x8ec00242cd8026 0x18c41fe83f88477 0x165216dc78b0c6e) (w 0x1d644218fa7099e 0x15141b286270bca 0x13cc5df42e59132 0xc16245811b17c2)) (q (w 0x67a189c5170091 0x1c3437389f11d96 0xc562b581ee833f 0xc8631987270be1) (w 0x198a19ac6511d9d 0x2f62147c685051e 0x94c4a943578dee 0xd9643288cc86bb))))) (q (q (q (q (w 0xe2e1c182551655 0x3a821decac30009 0x23a21dfc5690af2 0x1f4c47d86811712) (w 0x23942ba88f9077e 0xf7e31c854b0afa 0x1d321fcc4790d59 0x1b1c5a443df87be)) (q (w 0x18fc0c388fe8817 0x13bc36986c71a72 0x11f42de88f319ce 0x2eec34e88fb11c6) (w 0x15d41df88f90fa6 0x1d4c1ef874d0af2 0x23dc3a44187913e 0x190458243df8af2))) (q (q (w 0x23a447f8d8b079e 0x1bd41ef86eb0dce 0x152c0c389070a0a 0x15d447c857d11ca) (w 0x32521efc47d11e6 0x14141e784b114ea 0x25bc32888f311fe 0xf7c47c854b0d62)) (q (w 0x15f447285751b16 0x23a21dfc3bf173a 0x15e447b83bf1bfe 0x110c41943bf8e9a) (w 0xf140e243df88fa 0xefe1df8902838b 0x2a5a206c2e709a1 0x125c2d74413942a)))) (q (q (q (w 0x110468587470b12 0x1d9c3b2843b0872 0x1f9c01f441d8e4e 0x39da01fc3bf067e) (w 0xc444ab44238ae6 0xd8c3678aba8857 0x1b7c69e80ca86c7 0x193c35840cb8dda)) (q (w 0x2d40ae442f88fa 0x46c48e415b82b6 0x1684271415d91ca 0x10c624b85110e0e) (w 0x25920dfc1bf11d1 0xe043b9876d12d6 0xc96212832512c6 0x1215ec2bd0009))) (q (q (w 0x1cac4f54297852e 0x10ee6ea87490e52 0x121c7918ef5185d 0x92a22ace0b088b) (w 0x43463d44698582 0x7dc0db806b021b 0x1742243c7730aee 0x129628884918b42)) (q (w 0xb422b80a100ed 0x26ca016c4c30bae 0x1d7c2ce8a2d0182 0x3dd41d985d30992) (w 0x214050806d1ee2 0xaec50d86ed021a 0x13f4016851d13a6 0x6c463d84a51412)))))))) (q (q (q (q (q (w 0xdbc2c88903036e 0x121c002834512c2 0x289c0fb8577132e 0xb22016ca270ee6) (w 0x46c27e8be10706 0x15dc0fb84a51412 0x1edc4f7877318f6 0xc243ed87e3151e)) (q (w 0x289c1b7802d018e 0x1644481818311b2 0xcfc4be82df0256 0xb64cb834512c2) (w 0xb601686e90875 0x1dcc63d83951399 0xb46798a2700db 0x1d340ce8362805b))) (q (q (w 0x6ea060c72d0766 0x3041ca819d8496 0xd4a036c06d144e 0x4341c080a118b2) (w 0x1fcc229871b0766 0x1f6c0fb8c7b1412 0xdbc54d87730f46 0xb7c0c188d9023a)) (q (w 0x27f406f833f12fa 0x25842c88903005a 0x1b60368997068a 0x1a6c32183fb0165) (w 0x18e474081530c66 0x195c0158a1b0096 0x15f42c2857113d6 0x4ac4dc88d90a96)))) (q (q (q (w 0xb7c3a687270a12 0xb44fe833f12fa 0xd144b085911206 0x289c0ce806d144e) (w 0x92c585802d80da 0x662016c02d0692 0x1444587404b8dd6 0x28658f844480db)) (q (w 0x3a040a983c50d3d 0x353451340b3867e 0xdb41ba800512c2 0x306016892506e2) (w 0x43619f87e70495 0x6763d08a53148d 0xb2619f839b0da1 0x12c4b043498d9e))) (q (q (w 0xd2451486f5033a 0xb449280b3021a 0x265c36783431206 0x1dcc1a48c7a8097) (w 0x12e02586e7144e 0x43616481b50331 0x4321a4c63f13a5 0xc8221dc97d0ee6)) (q (w 0xe6c65983ef083a 0x56451484890e1e 0x258417087711ea6 0x156c21d8a271c5e) (w 0xcfc4cb80c1021a 0xd0c48180d90a12 0x25f4025802d124a 0x10d41a4410d93fa))))) (q (q (q (q (w 0x248c4b08015033a 0xbbc17c82fb0256 0xb4492810d0dc2 0x12c1a18903132e) (w 0x2822025c9fd12fa 0x233c197831d0712 0x54c5eb8269078a 0x6743ed89d30c72)) (q (w 0x25841b687a10a0e 0x1b8436b82ef0256 0xcfc4cb802d124a 0x286c1a189030a12) (w 0x566095819c821b 0x2a5a0cec3671451 0x5644b0819d0736 0x240c025810d0166))) (q (q (w 0x265c4fe897d0686 0x2dc2025c02d124a 0xd1420940b381b2 0x7f428c8490821b) (w 0x47442589031412 0x2494086896102b2 0x12c17389fd005a 0x39da0ceca27132e)) (q (w 0x83c36c86c9084e 0x363c03e882484d3 0x103c52a81c880fb 0xc742d2813a863b) (w 0x17c19c852302b6 0x1f448181fd0696 0x18fc4e982691412 0x289c38d819d02a6)))) (q (q (q (w 0xc7c4fe802d124a 0x1f64cb804b05ce 0x7841c18b6108c1 0x16ac7968aad03c6) (w 0x122c06c82e706da 0x4ec1078a088277 0x25840ac863f13a6 0xb044818509021a)) (q (w 0xb4492807d08ee 0x1d4c02589fd132e 0x289c742815280fb 0x38c3f287730e26) (w 0x265c02586fb06da 0x140401689250ab6 0x29fa09dc9fd00fa 0x1f409d89610d02))) (q (q (w 0x5640da815280fb 0x1554481876d144e 0x28a44cb802d124a 0x258209dc9fd00fa) (w 0x1db4513813b1bfe 0x1d3209dc07d1452 0x289c0adc729042a 0x1f4514813b0eda)) (q (w 0x1f603e8a290ee2 0xbcc70b8e190029 0xdc4060800505ea 0xd144cb802d124a) (w 0x29fc3408a288183 0x13b8ee2 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,14942159955973048942596),(1,1144017121300422782),(2,1409068),(4,128657491853445),(5,1139497023025258541),(6,628946385633770794141401456736),(7,604181237950558181843465830497),(8,128657491853459),(9,128657491853475),(10,131952268165252),(11,3501362647989698050778189707964489325845987332),(13,139099764924500),(14,59156893052108737706391653046831841286),(15,702631366697082908),(16,257522057164194992526507319301),(18,1126002722857967760),(20,17047134334),(21,16980467941),(22,1966237),(24,108314177724565),(25,16980599013),(26,132506789388390),(27,4353823461293957480455),(30,13208400238713586335751),(31,139100503080984),(32,13423403111),(33,1144045712696524903),(34,14362927207),(36,999917878492004448),(37,131955623936054),(39,125908377215139),(40,1188989885118226436),(41,8560194582591139094669),(45,9683596973184320242387442383595701802462825578502),(48,900803498022609028),(52,596754202436073183732005273696),(54,77077212323192368895541344),(55,1148550410560675936),(61,73753367399120177693737165),(62,131955623936103),(63,76171219042845337410568294),(64,844301706370777174356961468422),(65,4612149944718035689517),(68,15369789542),(69,35667296630261778424963097),(70,7933059333877948137574),(71,12544195846072802246685),(72,11678236816),(75,8892321554206771380320),(80,1099010264769429685),(82,39881302538514759205204527510440673376),(83,16980041854),(86,122609909063777),(87,132504641527910),(88,84628054238689389359341587),(89,3837337146331765121049),(94,8892321552557503938656),(96,131953879064637),(97,72543961860540551454859360),(98,63475652987732343903125651),(101,1031449123533430937),(102,16980336736),(105,1144053409747542142),(106,69288220313027234383694908344546598918),(110,1031448573777617060),(114,35667149024785641564061718),(115,1703885825068828578298268649308164),(116,74357940975869038209417318),(117,6288121450528038421662678435422261),(119,76775423626176376758845536),(122,762635143024302555813766381596),(123,1396149973036736534),(125,108203214755541699262930991),(126,76168304069934186304077908),(127,102762273745469729810300996),(128,14499631789826468495405),(130,9076798001594171441248),(134,17114243168),(135,95811097744028966372655110),(136,8376927351290867061626189736648754),(137,98959939239960),(142,121504424173621),(144,10883966329550874533906),(145,10256777044239291965458),(147,12282404960),(148,65289927187899670227787924),(149,119),(150,9076626847213527654544),(152,968378385771700371),(153,2393581852567609330055355801214996),(154,819742003801809042),(155,963857191877664914),(156,963870386419859607),(157,16107610209),(160,132506520510637),(166,11363649242107526488089),(167,12550856806),(168,140203907735654),(169,131956697014375),(170,11364221272378262659097),(172,3837305605739063255065),(173,139105067204704),(174,7895909108656132816919),(179,234970917024642749074449764047382063738605271225860102),(180,10404346509174138716187),(186,1031442519617773607),(187,1085493415083032672),(189,120409074008211),(190,9408947483511224868960),(192,9076870068534930620518),(195,9408979020798948540440),(196,9408947467566359871644),(202,9076829518543279546470),(204,17047716080),(205,1143983582973763637),(207,9335137997465459425382),(208,12214255644),(210,1148536116775272544),(211,959367338091905172),(214,4612154439521435623449),(218,2072805),(220,777463219196383572383053914143),(221,16979828832),(222,10330573032681254363144),(223,98966247776308),(225,11585127268431583174698),(226,1031434827935965286),(227,8892186423675881570406),(228,12751937632),(229,1099007517265797301),(233,75566055071195379098968215),(245,11678261401),(246,10805829728),(247,8634071641868808749084),(250,88521223315552),(251,10805813344),(252,118757524668561),(253,7969822186296669511776),(254,10805780576),(255,10805715040),(256,5940563246247708852321),(258,9408924955065981911136),(259,70124486759218418149294183),(261,130869835760325128897200163),(262,15369281580),(263,1148555358363000928),(265,132503299186790),(266,1139542662825353312),(268,70125630574459423805980768),(269,3579060210200438284317),(270,609140252474319156062939545763),(279,3813755497708559186556693778098266442171867161),(280,9408965512754819162313),(281,117112149655684),(282,1085478023464255641),(284,8449599694788474732692),(285,125905155678252),(286,16175186121),(289,124804368728166),(290,139652271947873),(293,17047617633),(294,5132068670775950945046989255082081),(295,73753035317191153861173381),(296,20771662145633012960815346511126167597),(301,7261830582517546880698291272990754),(302,1324114368627302439),(303,17114292408),(305,11208515686),(307,11745419366),(308,9408920467410951676000),(309,819750800901554279),(311,52176661360859018789994067825449648149),(312,6288081817707545731848874188267570),(313,102262970482746),(316,8597119577791592013964),(327,1039906509222196338817910562861),(331,102816082649132),(333,77077839589043819395203172),(334,129204227440803),(335,171516935714046995026365991337392745947142),(337,1126029112009703599),(338,16980025470),(339,16980541675),(349,309515538445246090846027489305),(350,93469495361580),(352,2089113),(356,140200014921824),(357,3991994021096221501340137090413143547923447812),(358,128657491853511),(359,100067035111527),(360,105014837387408),(362,1085498365368909926),(365,8892389116997207900262),(370,1391859497588521438652147248512501239891856466477295656638382547910679),(372,124825391170226766032961571),(373,94905362591999278646140963),(382,8634058123377506631851),(386,292180146544188141653834743833),(390,73753367358584481371488456),(392,14228562004),(393,8191322757009625055328),(394,8634071608333704101916),(397,1004424227301081185),(400,9408979014205771759718),(402,767598995907911901809861771286),(406,8412670144302153113621),(407,855785096552431766),(410,135805861142701),(411,1053962173263609884),(412,7416419867933875028064),(413,968375087236792464),(414,117112149827765),(416,7859141721854277910624),(417,1499289),(423,93701159719883004310904885),(427,1612349146651205702),(428,17046683700),(429,3726571098101277630489),(430,1044945625475588135),(431,104466155389082),(433,1139548157430423706),(434,9408303396187145691161),(450,14610105065593773359110),(453,11437247068318063779875),(454,1499232),(457,4353927053985891147849),(464,1107988325019869359),(466,7859218300091178885268),(468,77072821421571695779962905),(469,9408979008708079255648),(472,125907236135014),(476,262473817026188621641226010630),(477,179227241021511),(478,1085495064552153132),(479,139098422247448),(480,108312768168068),(481,109412279795844),(483,124805442584708),(491,102762089264516544027893765),(493,9003002018100078477408),(494,11953940561512800755716),(495,1085478021920243808),(502,116561655931021),(503,9408978989464948195487),(504,125358554259597),(507,179226167279687),(508,132507124736096),(509,118210990497894),(510,14362935495),(511,132506721591392),(512,8892299034559366611040),(517,140204713107676),(518,124826092412243085021896759),(519,999917878022119520),(521,140200082055264),(522,1693418337990156313),(526,2843689419446688812868932515479727559406313569),(527,125354594041914),(529,9408970013054569455712),(530,1396146124611698710),(532,8892321554207039815776),(533,14227767348),(535,132506520723552),(536,1148536116774879328),(537,1825580282690812405835944039596036),(538,1099004218328031365),(539,73753109117679898526916813),(542,132506520264800),(543,129203489095812),(545,132506789159014),(547,12544182333624451440660),(548,72846230213461798211363014),(550,126941195970631135958433804),(551,4353895527688316682276),(554,1139542661415764149),(557,1080978822957408400),(558,35667148984234000980934681),(559,3166831053069703132748883200831401373210902534),(560,2656538328690782707716),(561,104465954095200),(562,1144042962843959422),(563,75566940483364826897465493),(564,16107380833),(565,139104999874656),(569,114912724066400),(571,139105066270805),(572,132505178579040),(573,132506722082961),(574,132505178546272),(575,114912455172192),(576,1085478021853487244),(577,132505178087520),(578,941364485729419361),(585,8892330561406026121312),(586,1825629815405912092242252031639556),(590,534980379236746088980470570511324378578950),(592,1031444725486919776),(594,9408830387721688318048),(595,107598235323379625314517013),(596,31434764804860238193000473),(601,611599810283320597202035064984),(605,4949452702198146668784348896100503),(607,1126004372997841043),(609,990910679573102740),(613,10330559516384881221640),(616,15237560108916392214578),(618,138550545735732),(626,6287906010875685696251216376569860),(627,1085498367650898016),(630,12544222867120810532893),(635,84628386433217747979804692),(643,3726625148993857298457),(648,119311441764448),(651,119311441666144),(652,119311441272928),(654,119311307448416),(655,119311307055200),(658,977398781111894113),(660,977398780306587745),(661,977397680794959969),(663,1022641234502095135462077472788),(664,37782178872765186451062813),(666,28685426421005134016463806547380510051389053190174),(668,10883876259756947587076),(670,113950592947543596759023636),(671,125908377215078),(673,1783450743219552262),(682,1253472),(683,9003002018100078084192),(687,102763306844202650837819412),(690,168796006615221842187011064880922290601988),(691,121510733455456),(692,139103053766752),(693,121510732996704),(694,1139542662825353429),(695,1139510221997285404),(697,121510330736736),(698,139103053717600),(699,121510330343520),(700,139103053652064),(701,121509793472608),(702,139103053258848),(705,139102516748384),(707,9372031488361993412782),(708,8154442781860312612961),(710,9298154428527721807969),(711,1126004372998037667),(715,12913288357932669026334),(716,12913288357382577635358),(717,122610245099616),(718,140202699612256),(719,122610244640864),(720,140202699579488),(721,122609976205408),(722,140202699120736),(725,217903743264660562530653118484),(726,9003015531098185310404),(728,1648386740300103743),(729,1144036915530088606),(731,11363649242107861999621),(734,122610379268192),(736,122610110832736),(737,9335106465120100548692),(739,121510599204960),(740,121510598811744),(741,121510061940832),(742,119311038685280),(743,999920078052524128),(744,999920078052130912),(745,999920077515260000),(746,132506520682669),(747,990910679237263456),(750,693319266569670769289208209428),(753,1805968741356404742),(755,16577388646),(758,15638012006),(764,16980517093),(769,1841997538375368710),(775,108205613116006305171832933),(777,1031444725352398980),(778,127558718357668),(779,180877582467160),(780,1139548161054515405),(782,7221379650771432484256134839115782),(785,12752109664),(787,1806001730732261442),(788,15638241382),(789,131404995551334),(790,16175145062),(792,16577650790),(793,17114783846),(794,35667148997762394196836372),(795,132507192090726),(801,140203773485158),(802,140203772993638),(803,132507191599206),(805,1148557008972849254),(814,3088695),(815,1031441426146426982),(818,9408924967162623950944),(821,1148553161084395695),(822,1099010815598895206),(823,134155787853926),(830,15053106174029839482925),(831,9076766462650938220691),(832,17114833077),(835,8560307181928007909478),(836,16980287614),(839,140200283398240),(840,1148545463496335462),(841,1071961176664260710),(843,134706349072486),(846,140203907678310),(847,855785096552530022),(849,1099004216918745190),(855,132507124760678),(859,8215217717723365528774725096161300),(860,1032474637598514425730978979908),(862,1148550411701133415),(866,12581228962302216781874),(894,1396185707433091110),(897,124824837894019089818902553),(902,1139543212245418086),(904,1148557009375182950),(906,6288178384283906235895162436206612),(907,6896333739189557555107390053122068),(910,139100771754132),(911,16980254925),(925,1099010815598821478),(926,84628054247696038992486420),(929,140203907653734),(934,2072796),(936,170981977817176),(942,3791507817615253964057754444230164371015368720),(948,140203706269886),(951,139100503318676),(956,262470491963644309505084358662),(957,14499438098204019703812),(959,1693418337855938585),(960,31435797948646748888268820),(963,134698496720948),(965,9076883580983482564710),(966,15369412786),(967,3449141),(968,102761941677051505598177305),(969,128451984121095870547787811),(970,3547417),(971,132506722083017),(974,6287802012729674287392267459231748),(975,262470491963644302907209203716),(976,1387141124380139545),(977,14457078607547908909280440348271869958),(978,128452353245149422426816524),(979,65289853518031260963217555),(980,1126002723126460560),(981,1144019321196298385),(982,3186967),(985,1135006072613347387),(987,3514649),(989,3219739),(991,1044945626817921169),(992,3514653),(993,3547421),(998,703177749821822151431014260755),(1004,3547437),(1006,9371999953267587006560),(1007,12550865053),(1010,113944653095951862753304596),(1013,1085496718383513702),(1017,3383611),(1018,3416379),(1021,11695532999000167858180),(1023,3219781),(1025,5152336224192842668082035069796448),(1026,127555697967143),(1032,3514697),(1033,2211032737889233837254991509766148),(1035,8449410519962276364451),(1036,1556663),(1037,1107989974287311011),(1038,8560320698775345209508),(1040,9408979008708549451930),(1041,900808995714924616),(1043,206715098947657),(1046,9224480056517621768355),(1048,855785096552300646),(1052,1144003375592931454),(1058,8412444961024397615207),(1060,3514721),(1061,4612077878327770497053),(1062,93091014735465544235196441),(1065,3449189),(1066,255046176864330879080394727460),(1073,1740996507590600566311438995306870767786940597224911978500),(1075,72846193315469500938502240),(1076,9334782168009349824601),(1077,2580789),(1078,1765480330611736622),(1080,16980336853),(1082,1134996176338190460),(1085,11363757329598631878676),(1086,1085493417700860006),(1089,3449209),(1090,516129),(1096,25234210844),(1099,42207877493927386863481213422842724448),(1100,3383679),(1101,1053962173800874068),(1104,140204511191142),(1106,65894279507321682803384404),(1108,986391133604241540),(1110,9076829499850306502758),(1113,837725059920863261),(1115,1108011415703437414),(1116,84122707067025),(1119,72846340911942288244785248),(1124,1085496718383104144),(1125,1085496715363328102),(1129,9076829509745978261606),(1130,968384433957838950),(1131,9224403478281526370406),(1133,1099005867796758630),(1135,16980287584),(1144,9408965512754617835616),(1146,9335137994715539505254),(1150,16980222048),(1152,12550864992),(1163,999920078052008032),(1164,6896648207698118955661719977599005),(1167,2535519104199538987096455640195092),(1177,135802438246554),(1182,132506722050144),(1184,1108016365586137190),(1191,1139543212245295206),(1193,1044945625609961617),(1194,1053962173263806516),(1197,16980541566),(1199,125907370434662),(1205,1148555358362910816),(1207,16174882912),(1211,1085498367046590560),(1213,824258249557721190),(1218,17114292384),(1220,105014971629729),(1221,1053962173263855674),(1224,999919527759421536),(1231,75566497644411817886523546),(1235,8052879221495280024446808461721604),(1236,1044961022799421604),(1237,309520677117988845151385518139),(1239,120409074065540),(1243,8191327264458147430550),(1245,109961364119641),(1247,604183656060523896177241456840),(1249,117661167190105),(1250,132507124244576),(1251,2793781),(1254,12751970400),(1256,138552693219412),(1261,1135035763589218428),(1262,8892330561403274535008),(1264,138552692973652),(1269,131957100593356),(1271,11437512782895235981337),(1275,11678261344),(1277,17114292405),(1287,2150123604822501335320604474130436),(1288,77078097879485251711287399),(1289,12349218912),(1298,140203907596463),(1303,11363757329598631878681),(1304,1144024266716463193),(1305,1085491768299282534),(1306,117657945514073),(1309,8449626716386238865554),(1311,84628386437720248095547414),(1315,1693418338057363481),(1317,138551887667272),(1320,3416373),(1321,3088693),(1322,17114325136),(1323,841834894010688850359902347284),(1325,1044950023656472721),(1326,1310873),(1329,1044961022799683717),(1331,228706338275416),(1333,12349284497),(1336,7969822190145161576593),(1338,3416405),(1339,132506722214093),(1340,11437841596249796960306),(1341,16980598910),(1342,1387141674270367764),(1343,16913399905),(1344,3481957),(1345,108207678930658481849253926),(1346,14647012050793696116740),(1349,1085493416627044497),(1351,3383607),(1352,3383655),(1355,1556661),(1356,1053944579064438924),(1357,1387177408666705940),(1358,3514709),(1359,126033911292098154030465044),(1362,217895582830901704302031716372),(1367,12819325072),(1370,883922437347187605057835679766),(1372,9076798002144061595846),(1373,16980541627),(1374,3547445),(1375,2287666511357753344020),(1376,132507124867277),(1379,9076798002144061595798),(1382,12819292304),(1383,1044945076995088536),(1384,9076770979996407218326),(1385,17114833140),(1389,217896187293811511616619069460),(1391,134702322122836),(1392,12544222866020157857812),(1393,1026909235994984544),(1395,7859114700806403817619),(1399,1603338098971279396),(1402,604180331256179953477579325604),(1404,64382716314343088936083592),(1405,1031434827197628552),(1409,187474652233816),(1414,9408965495708966043801),(1417,12544177830023884120084),(1418,1531271707766587412),(1419,73752592536779443454517410),(1421,1135009364772757533),(1423,134152768102563),(1424,35667149038294789903327252),(1425,3416421),(1426,1085493416627118216),(1427,12282355862),(1429,1396149973036736550),(1430,16980418724),(1431,73752592536779443454361757),(1433,1387138925356941332),(1435,1044931331824574600),(1440,132506923630694),(1443,3837377677628094578708),(1444,140204713083100),(1446,1139513522411446436),(1447,12751995033),(1453,1148555358362779792),(1454,12580949703387970306068),(1455,1396185707433091094),(1457,1532057),(1459,16913399935),(1462,31435797948630255207292957),(1464,468424944620576788),(1465,138001259675772),(1466,9777071615334374490116),(1467,1139542661415788640),(1469,11437553330685313736729),(1470,12544200349672429264915),(1475,140200014774425),(1477,1044940129259872392),(1478,11363649242107526488084),(1479,1603340847884836900),(1486,16175161446),(1490,126035128777207018860814356),(1493,1099007517265797316),(1495,9408965512754818695312),(1498,9003002020299101339717),(1505,17114734694),(1506,138548935122972),(1507,16174940262),(1510,73752924596188818204934349),(1513,11363757328498919055396),(1515,3383639),(1517,102762089264516543759458309),(1520,11437373172956055093273),(1528,138004078862500),(1531,206715098931273),(1532,102762421323925919114010644),(1534,106393699810843989130215456),(1536,56830784998207272559928974162472091673),(1537,102762421346442267177754644),(1538,102762421346442267177951261),(1539,13134568225872584286281),(1541,2072669),(1547,11363757329598632009764),(1548,12544339963460102823956),(1550,9261121310098747441318),(1553,1044961021926809733),(1556,217895582757101217208311382024),(1557,240186059508878591315727818760),(1561,995381289220677764),(1562,227807566732857313112256561172),(1566,84628054391824420939399176),(1569,102815948365964),(1570,131403183644834),(1572,995415926924337330),(1573,102266996998196),(1574,1532087),(1575,8892384607350602285229),(1576,12752183456),(1577,292185284737256998297772924948),(1583,124824727087445609443172371),(1588,140203907481775),(1596,9076793500193768792262),(1597,17047617661),(1600,13208332681419566948390),(1603,13909259411126936436756),(1607,16175112400),(1613,9297974263098257735804),(1614,11363577188362316300313),(1617,9224362949183414984863),(1619,12544222866021097381913),(1620,703179261901438377002587602964),(1621,1053962173263822902),(1624,777463219122592087540249108499),(1625,1148519072331612335),(1626,12544222869320035377172),(1627,1860053724232704050),(1629,7099685189522523655457626275430420),(1631,7379400247656378327068),(1632,134152700993684),(1635,11363577188362718978073),(1636,1139548708125704244),(1639,84628054328761381772492817),(1642,3837319117087835594788),(1644,1531274456747122755),(1647,116561655046169),(1649,777464732567262873716017938458),(1653,125907571769477),(1654,132506923434159),(1658,12544200349122673451028),(1662,132507124736145),(1667,604183656060523895077528502472),(1668,846818388839539144148914872342),(1670,76472380334370796231393426),(1671,1098981125765111981),(1672,140204712902839),(1673,11363649242107861958661),(1674,139102919499902),(1675,463926292661215268),(1677,73752334255334215747051668),(1678,15369412756),(1682,129207985938633),(1685,9076761955202818662552),(1688,2190757759251544686370865824809028),(1689,25691961333322227715874838),(1692,73753035317191154599559368),(1696,1022571721747150195846537592854),(1697,9003002018649968648388),(1703,609131789255712101706524459157),(1704,9002984002601856040981),(1707,1031449121452834983),(1708,982944339723124794798035222532),(1711,1482912),(1717,35667296643782474791059492),(1719,12544240881519320178708),(1725,138550947840058),(1728,777463219196379063835288641562),(1729,3837359664329902170141),(1731,138002401026172),(1733,954846687443263509),(1749,1044961019980619909),(1751,1135006073687089211),(1752,1135006622973837436),(1753,9003002016999425630355),(1756,127555698212997),(1761,7896030720696392024215),(1765,954875284611965077),(1767,812120101421584147895967424520),(1768,1022575348745992497062811754541),(1769,102762421346442267177754649),(1781,135805257162916),(1783,8449581680390569533588),(1785,959367338091774085),(1786,13134581738870489555012),(1787,2072823),(1788,134702725193901),(1790,16980590805),(1791,16980590773),(1793,842269349196890252),(1794,1031445275377049801),(1796,138550679707702),(1797,16980025507),(1798,132507124572325),(1799,109963512029321),(1803,12148121748),(1814,11363442076524667445268),(1816,1053963823134769180),(1817,9298212976966775767068),(1818,1107988325019869207),(1822,9003002018649834406021),(1830,1085493416627044488),(1831,1053962173263970376),(1834,132506722050193),(1835,1044961021927202980),(1837,1148557008570065101),(1839,9002839869819446394901),(1842,1053968221517553861),(1847,1053962173935091798),(1848,837767947586076827),(1850,11437841578103627202582),(1851,140204578832588),(1852,139654889193569),(1856,131956697792617),(1867,828762948495507592),(1871,1053967671761666148),(1872,1053962173263577112),(1873,1085493416627183752),(1879,6653284013773808845578436851466244),(1881,138548666441752),(1882,103367511405016790553763859),(1884,8634058127776761315525),(1886,13134545706773861965860),(1890,11363577188362450542621),(1892,3394597273063037247507),(1897,11363649259700249575429),(1898,30528771542542449228791813),(1899,1387141674135920659),(1906,116558433886297),(1908,129205167038628),(1918,1531274456680013844),(1920,12618036868861838139465),(1922,125357748199527),(1928,1139548708125507612),(1929,11363577188362450542617),(1931,1387155418501259283),(1935,1099007517265797284),(1939,76170185777458886386819196),(1940,68916889258320926084333709),(1941,8117526754271327133829),(1942,26296424243129542303260697),(1943,1130529414847176891),(1945,102266795630643),(1946,11437373172956323569689),(1951,626453277144555715635190382620),(1952,1044961021390299300),(1953,11363577188362316259333),(1957,26297272793356932942659609),(1965,206723823353944),(1966,16174882961),(1968,1144036915261628574),(1970,217903743338447538825491324948),(1972,292185284589678529463749853209),(1974,1085493418573504685),(1976,959382731590189211),(1980,562203297226368351743966718439428549238806),(1982,1693418338057461785),(1984,84628386433234242399084569),(1985,1387164214527172653),(1988,1085498367650898065),(1990,139104396026057),(1991,122610110759111),(1993,77078245480485830652608687),(1995,73753109063630655013429452),(1997,11364032118995359801380),(2000,9076770979995400216723),(2003,15237582615918338859061)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2438809 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1d220cec4130331 0x4ec375815b82b6 0x4ee09d8345033a 0x24c3cf838b0c05) (w 0x2d6c5ed86750cfa 0x1a4436489d3000a 0x22446d82690762 0x18e41e485fb1436)) (q (w 0x27bc29784b10abe 0x2364284815918be 0x1f6c547807d1372 0x1bec3b987e3153a) (w 0x1ce40cc884b1412 0x225438d85630e8a 0x38c1b683090f1e 0x12c173802d124a))) (q (q (w 0x4ec4b089fd132e 0x7f428c85d0833b 0x6642d0819d1206 0x212c3b9811d1412) (w 0x249417389fd0e72 0x4ec4b08997005a 0x1c544b5419d8096 0x58c09042698e4e)) (q (w 0xd4c163825d02c2 0xe1c37e8b5f0386 0x13341348a290e42 0x1f6c3f98a8f00fa) (w 0x2494071836d0612 0x265c02582e7005a 0x289c09d896113fa 0xb92090c903033a)))) (q (q (q (w 0x82408f85f50cc2 0x2d7c0e18fa7058e 0x2a3c39083870dfa 0x1c54231411f8fe6) (w 0x47c51484771142 0x2c542978713088e 0x48450484f10916 0x2a3c03e86fb1372)) (q (w 0x22043f18a9d0fb6 0x38c1b6830914a2 0x12c173802d124a 0x4ec4b089fd132e) (w 0x240c1a5819d144e 0x228438a8b0c823f 0x86c51484771412 0x1f4481811f0ee2))) (q (q (w 0xdb418487db151e 0xb9c016892501c6 0x25844fe89970096 0x47e0ce8a270276) (w 0x1184028838b16e9 0x65c2048019012a 0x156c57081e51856 0x5643f18a9d0f82)) (q (w 0x2a3c37d89ef18be 0x38c1b683090fb6 0x111c313412185ce 0x1dd435d8723113a) (w 0xc9c16381c306a2 0x2d6a0b1c2e70706 0x227450485e30126 0x1dd431988a11802))))) (q (q (q (q (w 0x289c46c8a2908ee 0x30c0ba87588413 0x94c08a8a090a6a 0xe1c37e8b5f1e5a) (w 0x4840b182090e42 0x14240ac89ef0a5e 0x226454e819d023e 0x1f8c54787f317ae)) (q (w 0xdb407183090fb6 0xb9c03e813b12c2 0x23644fe804b0df6 0x265c01689251372) (w 0x1d642c989b68097 0x30c2ba81751c0a 0x1f6c44c87130332 0x1d4c1848a511102))) (q (q (w 0x1f624b851104a6 0x30e4e985830331 0x454504807d0a1e 0xe1c37e8b5f1e5a) (w 0x1bec02587530e42 0xdb418487db151e 0x265c173802d124a 0x39dc2b984ba80fb)) (q (w 0x1684107806d0d92 0x13f44e98a09092e 0x12c01684eb0a1e 0x108c252411f827a) (w 0x2a941c081df12d6 0x16840368115157e 0x34944e9406d892e 0x27ac321841502a6)))) (q (q (q (w 0x294444085670ae6 0x18fc320829a8243 0x174428e89d307fa 0x48631c87690242) (w 0x1364203861b0775 0x12c40581210b26 0x1c4c51487db17ae 0x94c5048a511102)) (q (w 0x4841c186028243 0xcac0a381df03c6 0x2f8408d85ab0702 0x28a408f806d1412) (w 0x12c46c89ef00fa 0x1f6c54783030df6 0xdb418487e30f6e 0x265c173802d124a))) (q (q (w 0x2a3c38a81c880db 0x3d8203ec3090fb6 0x13041da81dd07b6 0x15d42e885d708b6) (w 0x7ec19c81990dd2 0x1f45148b5f022a 0x240c28f834b03fa 0xc243ed8a8f00da)) (q (w 0x24941b682e70096 0x292036c997005a 0x1f60fe851f0aea 0x7e41da8a550331) (w 0xd0402a807d0a3e 0x240c0fe834b074a 0x31c016892501ae 0x28202ac04b00da)))))) (q (q (q (q (q (w 0x1544b083450de2 0x30c02540558096 0x25f4164840300db 0xe6c231407d80aa) (w 0x8c2ba81991d2e 0xc408484c1005e 0x1b3c37182ef05f6 0x12c016851d00fa)) (q (w 0x1544be8343067e 0x105446b8a1a8047 0x1e8452888810efe 0x1b8c177812b12c2) (w 0x265c01689250dba 0xbe1a189030096 0x105450d85e70329 0x1e8452888810efe))) (q (q (w 0xd0c481802d124a 0x1bd44cb833f13a6 0x11540cc40319452 0xbc164803112c2) (w 0xcfc025802313a6 0x2d9a011c05512fa 0x100c01889610ede 0x25f41648a290046)) (q (w 0x25f4164806d00aa 0x1474263403180aa 0xbc00a89d307ca 0x1b3c37182f905f6) (w 0x1544be80230062 0x54c41840238096 0xe6c0a28713022a 0x294412587b71102)))) (q (q (q (w 0x1e8406b84350fc6 0x544e9850d03ca 0xbec017890312c2 0xd0c19f82ef05f2) (w 0x8c4cb802d124a 0x5609586cf0dc2 0xbe1a2845514fd 0x54011804b0602)) (q (w 0x22047ad82828063 0x35c6148a51008e 0xdb428681e50f42 0x240c02f827c80ab) (w 0x4ac16e802300aa 0x265c0168925042e 0x15610882f312c2 0x220404681530e25))) (q (q (w 0x16ac52881151412 0x7943d080d7154a 0x1541a589030a1a 0x8444b080dd06da) (w 0x265c016892505e6 0x1b8c37080230096 0x15600a897d0256 0x144c3898def02a5)) (q (w 0x29445048881011a 0x7943d080d70b56 0x1b8c011804b0a1a 0xdb405f80b90256) (w 0x25844cb802d124a 0x25f402a803105ea 0x17c57c406d802a 0x2fc03689030696))))) (q (q (q (q (w 0xc602580550062 0x258202ac4690045 0xb4492836d0182 0x214738406d932e) (w 0x396c4f58b5b1042 0x105450d864b1142 0x28a44408a090efe 0x35c3b88a510b56)) (q (w 0x79436e804b0f42 0x1544818773144e 0x274c285801512fa 0x4ac011806d0062) (w 0x560168925132e 0x544b0834508a9 0x8c0258773144e 0x8c017804a802b))) (q (q (w 0x2341908e80805f 0x282408a8713092e 0x29442d58aa51102 0x14340f287a101ae) (w 0x12c4cb802d124a 0x4ac00a806d0046 0x240a018c02f12c2 0x289c01880558582)) (q (w 0xc601187730496 0x15601180550495 0x274c2f4856d1c09 0x3df420a86e502a6) (w 0x220439384970e0e 0x29445148a090dd2 0x35c3b885ab144e 0x14340f287730f42)))) (q (q (q (w 0xb4492803100aa 0x1b4011804b132e 0xbc4b0812b002a 0xfbc20e869e805f) (w 0x1ba41cd87091966 0x1dcc3b88a271452 0x54017897d067e 0x56016804b0046)) (q (w 0x2aba011c77102b5 0xecc017c38109ca 0x2e340028df913ee 0x2af43b882df1da6) (w 0x21fc445897d151e 0x54c06c8a47189a 0x1b9c4fe89611436 0x26e401186e90dd6))) (q (q (w 0x1bdc00a802d124a 0x1b1c1ca8a108047 0x28a2018ca290d9e 0x8c018804b95a6) (w 0x2a3c2124023802a 0x3cb408d829f0fb6 0xd3446c897d14fa 0xb449280d7002a)) (q (w 0x28241bd868f09fa 0x27ec1ca896b12c2 0x1dcc63d876d0e66 0xc600a802d124a) (w 0x52011c023144e 0x8c481805596c6 0x15401889028047 0x85415186228063))))))) (q (q (q (q (q (q (w 0x1cb455d874d0d9e 0x1b60188a27002a 0x14c50483f30609 0x11fc05483f10432) (w 0x1bec01185ed00ba 0x14e4fe80551206 0x1763bf83cf190d 0x152c50d805313a6)) (q (w 0x27dc55d874d0dce 0x1b41c08391155e 0x289c5bb89fd0a12 0x249406b86fb0062) (w 0xb7c02a8903005a 0x8c0a7897d12c2 0x1a1c7404053802a 0x87c13b826d08ba))) (q (q (w 0x27f42c48459058a 0x1b9c2a081d70636 0x1d9c0c486cb0dd2 0x12c1b1874d04be) (w 0x92c3b883950c66 0xb44b082df00a6 0x1bec0188a270e5a 0x54011814f12fa)) (q (w 0x1cb46ff80551206 0x5600a8031144e 0x23c2011c52b136d 0x8fc002402d8e0e) (w 0x12e12080048063 0x12029c2c50009 0x1cc0024055857e 0x1ce161800480db)))) (q (q (q (w 0xaa203eca990009 0xab403b408d855a 0x1c6038800480ef 0x1203cc2ad00f1) (w 0xa6400240a1852a 0x1ae0358004814b 0x1205ccafb0009 0xab462240bf964a)) (q (w 0x30e62180048183 0x12084c8a50009 0xa74002411f9a1e 0x4ee156817a8243) (w 0x120a3c2ad133d 0x385c00241538b1e 0x58e336800482b7 0x120bdcee90009))) (q (q (w 0x175400241899eda 0x67670180048333 0x120ebcdf90009 0x3cac00241dd90fa) (w 0x826465800483f7 0x120a0c1410009 0xab46d742119312 0xe0018004842b)) (q (w 0x6a10bcc4f0009 0xcd4002401b855a 0x123c06884ac800b 0x8fe37d8f688433) (w 0x247a120c6511e3d 0x81c142424b81ae 0x97e0b981ae840f 0x1842134c0df0f45))))) (q (q (q (q (w 0x180c33e428395ea 0x12c44e38f12852b 0xa6606f856306f6 0x200a14dc2df0341) (w 0xcfc480429d8dda 0xa7e53e81551302 0x4f4518850d12dd 0x119402286a28547)) (q (w 0x1124250829d1756 0x11f4376864f07c6 0x10434b429d8a3a 0x174436389f71572) (w 0x14442b3859b137e 0x29f41c689808553 0xafe0fb81b6855b 0x266c5158b7308d5))) (q (q (w 0xa7a15dc35b0576 0x9bc54d429f81ae 0x266c1c082e10e36 0x15dc0fb80030766) (w 0x237c515829f1252 0x222c3f98abd0576 0x4ac2f9877f10fe 0x9be4b789d70546)) (q (w 0x1ac0ea81410121 0x7dc1d982bf0362 0x220420a873a8283 0x2a6c41c8a510476) (w 0x266c0a080c701e2 0x15dc0fb800303f6 0x6d451586ed0256 0x220420a81628007)))) (q (q (q (w 0x1520a0c12b14a2 0x6c61d989f7052e 0x266c4c0821f071e 0x50454d8a7d061e) (w 0x28ac001892901ae 0x1bb44b789d7036a 0x39320a0c26f143e 0x7560a58047067e)) (q (w 0x1edc4448415029d 0xc3c4c0821f03aa 0x756151812b14fa 0x194419f8acf08c5) (w 0xda211dc38f03f7 0x3cbc73288a9135e 0x236c31b8a630182 0x2abc20a80890cde))) (q (q (w 0x1ac452884831102 0x4ac32886a903aa 0x287c376896f13ae 0x3214fc14104de) (w 0x24a42bb8557071a 0x1bb414f80c701ae 0x232214fc26f143e 0x16cc73285d30906)) (q (w 0x18459b42bb8ca2 0x20e424182370122 0xaec2a381731322 0x308c0fb8f710992) (w 0x1bb42bb85570ca2 0x17ac11b881c857f 0xafc0b7816b1072 0x1ac215fc6511846)))))) (q (q (q (q (q (w 0xffc03b42c388f2 0x7dc61182bf035e 0x31c06b89290aee 0xafe32882c3027a) (w 0xff42d5895f1301 0x99c3c542c5941a 0x168c2cd809108ca 0x18c444b89b70906)) (q (w 0x5dc1628511092e 0x22040a28415022a 0xc243f18a510f6e 0xb8432882c3057e) (w 0x287c0a0829f1336 0x4ac4b789d704de 0x99c4a041418546 0x1b242a4426f8c8e))) (q (q (w 0x22b42328d3902e6 0x22432882810f16 0x18ac354429f8c62 0xb0c2d184e9053e) (w 0x174a15fc6310ca2 0x3be24187eb01de 0x24a413782bf0122 0x18c4244854b0ac6)) (q (w 0xb143c884b11456 0x2fdc20488f502ee 0x11c32882c313ae 0x1c4c54e82e11852) (w 0x4540958a511102 0x331c3f187b7028a 0xa8c0a08a0101be 0x3d2c4c042c992de)))) (q (q (q (w 0xb964b789d685bb 0x24a44e680ef155d 0x12c4515854b0ac6 0x102447a8177058a) (w 0x2204265871317ee 0x1f8c52887b7153a 0xb0c06f82a30256 0x266c0a08a010ca2)) (q (w 0x75417284030592 0x37c164899b05ca 0xab2077c1411402 0xb7450641d581be) (w 0x1c4c31d8867015e 0x275c0ea8a511102 0x4ac0778a1f0a0e 0x3be0a08a010546))) (q (q (w 0x29f44cd8c4d1301 0x48a0a0c0d70f42 0x1dec3d681690716 0x11843cd87990f76) (w 0x640cb809500a2 0x13b405881c10812 0x329c57087130ab6 0x280451f84cb1952)) (q (w 0x1edc3e08a9d1102 0x1f8c5288245151e 0x270447081410fb6 0x35c07782a30256) (w 0x3bc73c80d31252 0x283408a8022812b 0x2abc7b28adb1eba 0x4f4624853b0702))))) (q (q (q (q (w 0x1b34367874d01ae 0x280462689810a12 0x266c53d87490dd2 0x28ac069892906da) (w 0x1ac2011c0950336 0x10e438f8ac10b0e 0x2c401185888163 0x29ec3a481d70dd2)) (q (w 0xddc3a6836d1336 0x66c51580d31252 0x87c2274023812a 0x11941e7820902f6) (w 0x8c4b7856913ae 0x75c50085090162 0x266c50f87490dd2 0xddc1b681b50e9a))) (q (q (w 0x28ac0698a7b1252 0xd6409580950336 0x79453d846a8047 0x25601180d31252) (w 0x2e7431d87510f39 0x15a42bc8ed508ca 0xe0416f874d0a96 0x27041c683b31302)) (q (w 0x24a40f181e503be 0x4ac284802301a6 0x254500802912ca 0x3be0da8a1e812b) (w 0x87c1204095812a 0x254515819b061e 0x48e49480d70dda 0x1c4c20a86391681)))) (q (q (q (w 0x28c40918a511102 0xa742bb87dd13ae 0x28ac09e811d1402 0x48e1ac812b012a) (w 0x175c2e9859b0a4d 0x2241618d388283 0x5a620184a3006a 0x2a6c4c0823b1335)) (q (w 0x17720dac19b14fa 0x18440241c1867e 0x3ac1c087ab1656 0xc92075c7df076a) (w 0xafc14f811504a6 0x9c30a41d58b46 0x2440ea806104ea 0x50423240278586))) (q (q (w 0x8bc50641d58fd6 0x3ac0ea8483004e 0x1a5c16181c11302 0x18a40b486c90d9a) (w 0x2f5c3db8881082a 0x1f6c3f18a51151e 0x259409580df036a 0x77c09e84030052)) (q (w 0x48c04a8a2b0046 0x9e49485090946 0x9c075c42f13ad 0xa2c12a8792804f) (w 0x18543cf875d043e 0x22540cc87450cea 0x1aec35f848d153a 0x1e3c1e483d10796)))))))) (q (q (q (q (q (q (q (w 0xa6429887e30fc2 0x7044c082df1e26 0x3b243da86390c7e 0x25940cd8ba5035a) (w 0x3642b180eb0052 0x142401381e103c6 0x28ac01189c111c2 0x7645734027812a)) (q (w 0x152425c86dd0766 0x2440bc859f0ba2 0x18dc32384830022 0x1aa435888390466) (w 0x1bb416188db0cde 0x1054328808914c6 0x35c53e8a511102 0x275c091802303be))) (q (q (w 0x1bec0138a01053a 0x28ac01489650336 0x3c412f40eb812a 0x8dc131828082d3) (w 0x6bc0b582ba82f3 0x3c40b485110992 0x5e441c8233165e 0xa74376806100ee)) (q (w 0x1de3288c230586 0x1f1c1c281b903cd 0x1fd453e80db134e 0x94c21287e914a2) (w 0x3c457386d7116e 0x36e38d82df0156 0x98c40b86d7116d 0x23406d8839046e)))) (q (q (q (w 0x4e42a3811b1336 0x3e3c2d98a0d001a 0x175c2e987eb0a22 0x24c04380850906) (w 0x2704470813d00ee 0xc7c091802303be 0xc3288c230336 0xa744eb80eb1252)) (q (w 0xa44b280271402 0x1362006c0951456 0x28340de83f50b2e 0x21042ab80f70a5a) (w 0x31c0a1813f08ca 0x29f476b8241134e 0x2af43ca821f044e 0x222c66a8a8f17ae))) (q (q (w 0x3420a863f10fe 0x66c07589290006 0xa432889650586 0x28ac01189c111c2) (w 0x275c3768123012a 0x9c500829d1462 0x2b32001c6fb027a 0xc4c081fb087a)) (q (w 0x4f40138a01053a 0xca409f82ac8007 0x21fc4458a8f157a 0xe044b789d70efe) (w 0x4ac0018a1f0046 0xe344c082df0336 0x254515802912ca 0xe01181df0766))))) (q (q (q (q (w 0xe00180951cf1 0x5141bf81170ff5 0x242c06f8f13045a 0xe544c28a9703be) (w 0x142439c89111146 0x22444458795157a 0x31344868b6311ca 0xd145a6400d921e)) (q (w 0x1cc0258c328047 0xedc3d582d10422 0x3e0c3a683af0582 0x242c448888b157a) (w 0x243c1a1834b0ade 0x338c1448054804f 0x11747c18433043e 0x12e39082e70b6e))) (q (q (w 0x1cac394820103dd 0xebc3a487ab039e 0x242c1a286eb1abe 0x134412b848d0096) (w 0x228c49487210dfa 0x176c31d87391222 0x222c55e87f305ce 0x1bdc43f8a8f13de)) (q (w 0x29d42a58b7d121e 0x142448688911102 0x12e490802711ca 0x24746fb82311229) (w 0x37c2588efd079e 0x12c39386811216 0x249401388e50a12 0x22444408a751242)))) (q (q (q (w 0x29a025c74d0a96 0x12e025838d0ee2 0x1ce02586eb1575 0x1b3c0588c49066d) (w 0x2aec00681d7005e 0x8a4547817b0e9a 0x21fc10f8225045a 0x243414d889108ba)) (q (w 0x242c5b18c4d11ca 0x2494025834d00e6 0x1bdc48889210c76 0x12e2fc8924801b) (w 0xd0c07a400d801a 0x128c448888b157a 0x722039c36b05c2 0x24a45c3890d069e))) (q (q (w 0x1dcc06381fd0eda 0x1ecc1708a9b01ea 0x3449383030946 0x222c55e887f151e) (w 0x5740a240779122 0x243428480df03be 0x1ccc1ca896b130a 0x2d8c494838d11ca)) (q (w 0x3449387730eda 0x243c448888b0f2a 0x434485407780ee 0x249c494877300ee) (w 0x34493876d001a 0x343405a897a801b 0x3425182ef1982 0x3c443a440778686)))))) (q (q (q (q (q (w 0x2163a682a7042e 0x243c03b80731215 0x972039c925010a 0x3d0c78b828d0a72) (w 0x2af437e81c305d6 0x21fc4458a8f0fe6 0x2444451836b1122 0xf7a03bc387001a)) (q (w 0x28c03081cf0402 0x36e41428d5f075e 0x2484013862d068a 0x2a3c37e8253129e) (w 0x1dc485889110fe 0x24a40428073121a 0x34492890f15a6 0x24a43b88568804f))) (q (q (w 0x2e7410b8bc3066e 0x2af47c189250e9a 0x248400688911116 0x9c375890b0dce) (w 0x18c448e4027921e 0x51c49480e9003e 0x12fc05d80b7072a 0xd14705811f1e7e)) (q (w 0x1bac178871d0046 0x239200fc72d069a 0x8e06380df1172 0xa04114809d00a5) (w 0x2494596862d1242 0x454011830b043e 0x2abc59580f704a6 0x21fc547800d0702)))) (q (q (q (w 0x9c448888b157a 0x45c087402385be 0x77c114814506fe 0x87c59683b31242) (w 0x3d428480df0616 0x128c48888a311ca 0x1e5455e834d0e72 0x8c16f88911116)) (q (w 0x34013801f1216 0x8e1e488d4803f 0x7e0138b63003d 0x9c00f814f1219) (w 0xa5c349401f801a 0x7e00f8bc4804f 0x18b400f869d1251 0x102006c00d124a))) (q (q (w 0x243200fc1a500de 0x295448e81fb06ca 0x2454241801f11ca 0x25bc64787430d7a) (w 0x1dcc006891b0ca2 0x249c492876d1252 0x19ac659404b8096 0x1c241cd833f08c6)) (q (w 0x32fc28e849280e7 0x5441ab801f123a 0x28943b489f70d06 0x21fc548800d1236) (w 0x7e02589211122 0x13644b78cbf0409 0x168448e815d09fa 0x724472801f0b26))))) (q (q (q (q (w 0x1bec448887f17ae 0x29c200fc073121a 0x572025c51f0696 0xca408a804b0862) (w 0x295448789f705ce 0x7c1c08395073a 0x246c039890d0df6 0x224443f8a8f001a)) (q (w 0x346fe891a803f 0x38c43a6404b8e4e 0x1dcc025892680e7 0x1ca4039401f803e) (w 0x1d24493800d1236 0x249c006891b0dd2 0x12e0ff89dc801b 0x7c494876d0019))) (q (q (w 0x22cc625400d924a 0x282c79a8998803f 0x7dc0064073920a 0x14741ef809680ef) (w 0x14040718cb4810b 0x241c0018014810f 0x2364c083430007 0x3204ac5770019)) (q (w 0x2b8200dc3770036 0x2a7431d89190046 0x3b143f287e30e26 0x266c10d836d141a) (w 0x34071855b16c6 0xa44b2812b01a6 0x17cc3b98a2b011a 0x541228a010a02)))) (q (q (q (w 0x15543b98a2b01de 0x3b424d8d1a8047 0xa637683e31476 0x2cba001c0230005) (w 0x32011c00d0466 0x294c5c6408d81f2 0x1afc2fa84ae812f 0x28e06a861c813b)) (q (w 0xa340b281610529 0x22541a883530e8a 0xa053c71b0fee 0x60c18a40b18eda) (w 0x15a42bc8e6e816b 0x1b2c3638f92816f 0x16f42418b490122 0x1a3435685a50e4e))) (q (q (w 0x1da40258a548177 0x1ab2025c68d0176 0x1b1c5a4804b0b8e 0x1c9c34680bb0ec6) (w 0x2ee373830c8097 0x34e393840b0ecd 0x35631d86f71ad5 0x19942eb85a10a4d)) (q (w 0x1b1c2d28bae81b7 0x29543938b4901a6 0xea465540d38906 0x170c05b8d111c9e) (w 0x25ac06985bd0ad2 0x120c23e8a550e22 0x1c9c235804b08f2 0x5644c288b2816f))))))) (q (q (q (q (q (q (w 0x323c5e18e9f108a 0x4c004801112aa 0x1ce42bc81ef0b86 0x1a04393846b0096) (w 0x2dc63489f70756 0x25bc06d404b830e 0x2dc63489f70096 0xb04393846b030e)) (q (w 0x3641bb81328097 0x117446f889a816f 0xc1df82df0dea 0x30cc02940d38096) (w 0x87c114874d0afa 0x36c52e80d281b7 0x32ac241864713ee 0x28cc74f86b10d52))) (q (q (w 0xf0c1e3870d0c5a 0x4c00480110782 0x3a7c06c8bf881a7 0x152c0f785750b86) (w 0x393c39c874d0bf2 0x10544408a7512de 0x34c2aa83bf10d2 0x4c02580030dea)) (q (w 0x25bc72780110012 0x42a069c8fd12aa 0xd146af831703fa 0x15f42ba80090022) (w 0x1d243a688fd0dba 0x14f2069c0d30dd6 0x36e2848a4701be 0x70a074c0d90a5d)))) (q (q (q (w 0x17a405d40eb8fe6 0x15541df40bb8872 0x172c67640ef8a12 0x5544ac40f593ee) (w 0x16f42e38aaf09be 0xf3c4a840f78906 0x9dc02a80b712ba 0x3dc35686b10cd2)) (q (w 0x220455e8a750962 0x3643898b711116 0x1bd40dd800d01de 0x1b34363854b0056) (w 0x2e744b780410e92 0x12c0018555077e 0xedc1d987291bfe 0xba077c74d01ea))) (q (q (w 0x2a3c55e81551a26 0x21fc4458d8b05be 0x255c4b989a513f2 0xecc0778cdf0e26) (w 0x25bc2aa83bf01ea 0x11ac6ff8b9d071a 0x1bd40dd800d0e52 0x1d34015804b0006)) (q (w 0x29f45298bf68057 0xac069404b81c6 0x11e405d8e4e8057 0x18ec4b786b1139e) (w 0x2ee01586390c7e 0x11e474f86411c9d 0x18e44b786b111ea 0x237c05d8b9d0056))))) (q (q (q (q (w 0x18ec4b789ce8057 0x8ac40940bb8c7e 0x29d459180a281a7 0xa4c3cf40a38a0a) (w 0x1cac23540ef8522 0x33401540f58056 0x36406b89568057 0x3de14b8622819b)) (q (w 0x143427e896f1411 0x226a07cc13d1386 0x42e2e784731f2e 0x42c166857313f9) (w 0x1b2436d872f09be 0x13ac107806f02fa 0x3e42d087070a12 0x190c016406f8a1a))) (q (q (w 0x19143b4402d8e5e 0x245c2e88a5513ee 0x159c2b98e4e8217 0x694020802d0216) (w 0x3e42d0806f19be 0xb6287850d09d6 0x1be37685731799 0x274a07cc33f0675)) (q (w 0x3d62868cdf01ea 0x3d44ea802d0161 0x2c62d18090805b 0x3207ac02b13a9) (w 0x15c400640b5816a 0x43620b86aa8217 0x3742087c3ff1599 0x6dc006411f8ce6)))) (q (q (q (w 0x147c2b384c48247 0xbb465841338932 0x150c3bc8a850526 0x1db40158a1c8273) (w 0x2c006413f8ee2 0x3072005c0d701be 0xb0400141438dba 0xa0aec76d028f)) (q (w 0xb8465b41658b42 0x1ba0b4c12b0e36 0x2eac16684370dbe 0xf8c23e864f0892) (w 0x1be37684a10a3a 0x540b5c7710055 0x5ee015801482f3 0x373a0bec62d0029))) (q (q (w 0xb3c15e40998132 0xec21288ae830f 0x10e421b40398072 0x7940cb403b8dda) (w 0x194507419b81b2 0xa0c8c191032e 0x1bb40b141978b3a 0xa6065802882c7)) (q (w 0x341a065ca531c59 0x1b5436385bd0b82 0xb6287802c834b 0x9720d6c70f0cfd) (w 0x41c6f941af858e 0x6de3278f40836b 0x2c5a0dcc343159d 0x19440e541bb8de2)))))) (q (q (q (q (q (w 0x70619f81c4837b 0x1e9a0e1c6e90c31 0x38c5d241c58936 0x73e37b84148397) (w 0xd8a07fc48d01fd 0x178414741d58e5a 0x47e391811e83af 0x66a0f0c40110cd)) (q (w 0x13cc040419b8ab6 0x79e37f83928103 0x7ea045c12b0115 0x13f411f41ef8686) (w 0x7ee2828a5683ef 0x442102c439042d 0x1bbc14141118dfe 0x2de28480b68413))) (q (q (w 0xaa06dc12b01b5 0x10b400b420f849a 0x29e1b980a6802f 0x2b1a02dc37100b5) (w 0x1ccc00142178a26 0x8be38480028437 0xa118c7070005 0x1cc4001423b8e5e)) (q (w 0x9163198002847f 0xa126c7610005 0x1a34001415182a2 0x97634a800284ab) (w 0xa12fc39b0005 0x19140014275872a 0xa162d380028507 0xa145c3a70005)))) (q (q (q (w 0xe7c001428d873a 0xa461d18002851f 0xa149c5a50005 0x1d9400142958ed2) (w 0xa663b38002852f 0x16ca001c7630005 0x1d4c021429d8ea6 0x5c60b8800c8087)) (q (w 0x320b9c1730019 0x5bc006416d82da 0x68e0d1800c82df 0x3214fc5850019) (w 0x3c4006406d80da 0x7c60f8800c81e3 0x320f9c1f30019 0x1c400641038206))) (q (q (w 0x6ae0d5800c80e3 0x320d4c1a90019 0x7a4006406b80d6 0xa8e2b5800c83d3) (w 0x32153c57b0019 0x7d400642ad8afa 0x360d9800c83eb 0x1d20bfc18302fd)) (q (w 0x60c03c40758306 0x6ce0c1858c80f3 0x80215dc1830b11 0x97414b41838306) (w 0xafe58184aa8403 0x174a160c62d0301 0xa520fac1f50546 0x13ec61e42a38d06))))) (q (q (q (q (w 0x23404a84c4858b 0x110c27342c78a3e 0x36035800c8593 0x8c40b28217136d) (w 0x3e22168c4970a22 0xa7c3a642dd8886 0xd2c0f883b6853f 0x42e085874c85cb)) (q (w 0x38c601837716b9 0xd45a042ed8452 0xf343d24035833e 0x67e33d855d00ce) (w 0x1d342bf8cc90e91 0x76c0e942f18dd2 0x25e428388ea83a7 0x76e4b6894912e6))) (q (q (w 0xb3400882430581 0x24467e8b9d0012 0x29ec14b828f051a 0x90e0b58151048a) (w 0x1d2c1fe86cb0581 0xc121853b050a 0xa3c146809105ba 0x5441228a7b052e)) (q (w 0xb340c0424382d6 0x91436c823f0476 0xb763b68a1c8583 0xbce117825f0531) (w 0xbe6147828d0121 0xbe2180c077076d 0xb64021820700b2 0x337c28288f280b3)))) (q (q (q (w 0x220453a81fa85b3 0x28744ea871301b2 0xb9c0fb41fb920a 0x5941188104860b) (w 0x59411880028617 0x1be424582be861b 0x1acc35a8d30857f 0xf3c35c88810e26)) (q (w 0x28744ff86410a0a 0x8ec727431593aa 0x97c09a4317847e 0x13a428c829503b2) (w 0xb340b2823109be 0x2e744ed41358022 0x76601585730ace 0x8ec09a84510d5d))) (q (q (w 0x282c18686db047e 0x190428283cf057e 0x27fc2a582c913aa 0x129a09ac02b03b2) (w 0x12c4246848f01a6 0x220453a8b230956 0x190428283cf0e26 0x1bd416489d5062a)) (q (w 0x26f446e854b026a 0xac0ec89ff0be6 0x14140518a66826b 0x25bc4ea42c98c82) (w 0x1bd405a82c9059b 0x27fc09a81510c6e 0x26f446e854b03b2 0x1a0c1ab40b58056))))))))) (q (q (q (q (q (q (q (q (w 0x14ec14e824c826b 0x372a0ecc0490d5a 0x3ca409142c9897a 0xc5604a851100ee) (w 0xb7c4cc814f12fd 0x5c43d4414f85c2 0x2abc0a9887505fe 0x3c9a0a9c06b00e2)) (q (w 0xe820b8c6f1163e 0xbde17b82650966 0x1e8451f8e351331 0xc6e1a1833f120a) (w 0xff218ec25f0769 0xa620c0c181061a 0x356422f432182ca 0x3602192c383070a))) (q (q (w 0xc9e3cf8a0f0e4a 0xa0cfc46f033d 0xbd464d400382a2 0x1a0c1ab815085eb) (w 0x594185829507e6 0x1b8412782f48653 0x8bc14b424f8dde 0x5e426a433584be)) (q (w 0x23a408d80e4866f 0xfd40e480e59292 0x164c14b8335048a 0x5944ac84f90256) (w 0xfe44aa41c9852a 0xa540cb81c90476 0x72432a89508393 0xa2c19841c98d52)))) (q (q (q (w 0x3c140018e808517 0xb7417c400394f6 0xb7654b87391426 0xb7219cc1f30121) (w 0x164c15142dd8ee6 0xcee0a886a88547 0x46c389865d0655 0x242195c6fb09fa)) (q (w 0x2b20b6c7a902da 0x86c14a82970462 0xd064bb83b2815b 0xbe216ec34505b9) (w 0x7642eb434994d6 0x286c09f895a83b3 0x28741818787069b 0xac50d42dd85ba))) (q (q (w 0xd3e09f8a1a8607 0xa1acc7710605 0x1c4c50d86391caa 0xbe44c9836d0fca) (w 0x1b1c14c850104ea 0x156c3a687490a76 0x4ac68a89f901c6 0x2574181872b0216)) (q (w 0x3c12001c35905ba 0x107a1acc6390f2e 0x4ac38987e506da 0xd8e16e895d01c6) (w 0x1d3410f845900a5 0xd8c47f80b701b6 0x140450d824306b2 0x257409583030ab6))))) (q (q (q (q (w 0xc74f829f05ba 0x1d1c09f8a7a816f 0x1ba40018e9f0afe 0xe50d80b713f2) (w 0x2441d980c5087d 0x6ac0d1806b00e2 0x15402980a50352 0x1c636686cf0242)) (q (w 0x18e405bc2550d51 0x48606d80c58ee2 0x1d3415d8071043e 0xd3400184410872) (w 0x27e447f82dd12ba 0xa09fca1b0056 0xac16e895d0242 0xac06280028243))) (q (q (w 0x3d744e740c59436 0x264c3cf820f0796 0xdac5be8cb50962 0x291c44087e514ea) (w 0x4841108227018a 0x286c0158c0b027e 0x234447f832d0a12 0x10e44ae812b1362)) (q (w 0xc39486570882 0xb92062c9f905ba 0x110421c874d0576 0xe18180c50006) (w 0xe00186e90699 0xa62062c08119e9 0x37c062412184ea 0x4fe13a8296818b)))) (q (q (q (w 0x20620d1c25705d1 0x1db413a41ab84be 0x1dc0018a1d0766 0xd4c4358308841f) (w 0x34091815f018e 0x1c6c17082f900d6 0x287416e895d06de 0xecc006c3810006)) (q (w 0xb744ae811d0eda 0x32091c003143a 0x48c4fc80950eda 0x287403b820f1326) (w 0x3603b83b30006 0x48e00187731439 0x57450e400d801a 0x2ec19d415d8006))) (q (q (w 0x220452386391436 0x4ac4fc8c9d14a2 0xc50e800d06f2 0xb744ae88ff05be) (w 0x1dc13a83b28177 0x18e4782833a841f 0xb86316833a8577 0x7dc1fa85b11a81)) (q (w 0xc2c50242e98236 0x21bc02082e90607 0x3b5c4d3801705c2 0x89c11087f3157a) (w 0x1c4c66a887f1116 0xb410789930576 0x25450d80bd139e 0x26c446880770176)))))) (q (q (q (q (q (w 0x287400683790256 0x257447f82df0006 0x25e40ae812305ba 0x97c628400d869e) (w 0xd3c091800d00ee 0x2ee28281ca801b 0x147c1da81f905f1 0x23fc4fc834b15c6)) (q (w 0x257406380d701c6 0x27e20aec00d05ba 0x10402588270606 0x29f45288881139e) (w 0x2874006837b02ba 0xb8416e895d0006 0x25e450d896f1436 0xbcc0b281368007))) (q (q (w 0x2c9c198814305f6 0x8bc0f689f704ca 0xc7412f833f0686 0xd3c001800d867e) (w 0x12e22186a88007 0x50e10d82910401 0xa5a001c1230005 0xefc48241239cea)) (q (w 0x8ec12a830c82bb 0x35bc0c582be8397 0x1c4c4408a75079e 0x314a0c5c4f10df2) (w 0x7e609586410a0a 0x94c14a8d0905a9 0x2f84195811b0702 0xa2a148c12b05be)))) (q (q (q (w 0x65c14c428b84ca 0xa2e117828a8577 0x1bec1688a790651 0x37c01b8268857f) (w 0x86c09040378256 0xb462b984288243 0xb561d989c505f1 0x103a16ec0770765)) (q (w 0x18ec19d43038a2e 0xbfc0bf430d8c72 0x86c07b836106be 0x7fc16a801482ff) (w 0x149a126c24d05f2 0x12040ec85d3012a 0x1ac0ff80150906 0x72c03e42d58aaa))) (q (q (w 0x9d403582d5002a 0x93417c828f051a 0xdcc1288822851f 0x4c008896f0e36) (w 0x254004889b1316 0x954275854b054e 0x1ab402485d303ea 0xa3c00a830d0906)) (q (w 0xbe40ff82750006 0xb9c0ed4009849a 0xbf43f983510ace 0xdd402a887f0512) (w 0x9dc38982050e36 0xc1a2834b003e 0x252a008c96f0702 0x4450940139166))))) (q (q (q (q (w 0x174c12a84eb0d62 0x120c35686f70092 0xc00a82e1061a 0x7fc146825f04ea) (w 0x46004824d05f2 0x13ac2a589ab1af5 0x120c37b80490ba6 0xdf400a82e1061a)) (q (w 0x93400480110cf2 0xc13a82f903fe 0x1b5c15d817e8013 0x3dc1d9836103da) (w 0xd0414a40118436 0x241d989f704ba 0x7d44ed4009802a 0x9ec0b281cb08f6))) (q (q (w 0x120c0fb80a91416 0xc0358015061a 0x258c16f834b120a 0xbe41c08009068a) (w 0x594189401f875a 0x2754547847f00e6 0x24147c1835b0fb6 0xc0c4ea40499332)) (q (w 0x2204505877f02ca 0x5541b68a511e5a 0xeb44cc8049003e 0x1bec1c0827505f2) (w 0x24141a289630006 0x5200fc0090696 0x8c41904049861a 0xfec09a829480e7)))) (q (q (q (w 0x282c185816507e6 0x291c27e89ff0153 0x1dfc4ea80490e26 0x1f6c5288a911102) (w 0x258c37d801102aa 0xd2c482801f05ba 0xc004897f068a 0x4d617080148023)) (q (w 0x520bfc04916d9 0x13f44ff8a0b057e 0x2a3c548817f0a12 0x35c0088e2d0fb6) (w 0x241416f801f05ba 0xc1a2834b12c6 0xbe2008c00912fe 0x2a200fc0111426))) (q (q (w 0x1dfc38989d509fa 0x29444ff8a911102 0x24140aa81590fb6 0x1244b1899903fa) (w 0x2a5c16e8901076a 0xc004897f0df6 0x5ec006801f0022 0xcc46e1832e8013)) (q (w 0x7e11882968023 0x2bba024c4ff10a9 0x1522054c3d9045a 0xd0c4b6415982de) (w 0x36e31d80da82df 0x16e20bfcb8b040d 0x20fc02885990136 0x45410b40518f36))))))) (q (q (q (q (q (q (w 0xae40c283548137 0x19c237844c83b7 0xadc04c8138840b 0x6140b080fb0446) (w 0x3bc1aa835103b6 0x2a7460180e1040a 0x123424787f30fb2 0x216442b88530d76)) (q (w 0x176c6038d31109e 0x1b1204cc3cf0ab6 0x23e246808f0e4a 0x17fc15982b10335) (w 0x20ac3e18a811d7a 0x176c6e983cf105e 0x19540bf83b481f7 0x19540bf83ae82c3))) (q (q (w 0x5402f834b0686 0x61623a89da82ff 0x156c17686c30091 0x95409140498452) (w 0x8c45688e4f022a 0x272c54788710386 0x140427a87db1392 0x2db416f8f9b09d6)) (q (w 0xd0c5b1822906ee 0x18ec020895102de 0x25ca091ca7b0dee 0x1242858b6d0d12) (w 0x5fc31d82e50246 0xd0c00a80030012 0x95c10588588093 0x34c3cf80ef1d7a)))) (q (q (q (w 0x19cc02d80d101c2 0x217440780990cf6 0x156c1e780a3011e 0x142c37b863b0bb6) (w 0x255a02dc2e706e2 0xd0c4a4805b05e2 0x124455894d0226 0x2400a82e50246)) (q (w 0x126001817f027a 0x16e4ea808302dd 0x142c1728b6d1c11 0x16e1a1863b00b6) (w 0x16c041c77312c5 0x5fc00480030092 0xd1c1a483ae8093 0x96443640498092))) (q (q (w 0x44464083570202 0x19cc1fa85db1522 0x29ec146820080b7 0x26606b8e2c811f) (w 0xecc14c81d10671 0x28e10d82750286 0x18ec66a8dfd1dc9 0x1b1c55d40d18452)) (q (w 0x3441b588ed0146 0x5453d803f0342 0xf4005801c81a3 0x2a4455e8b23061e) (w 0x21fc44588810036 0x8a40688f7d01b6 0x2e37b863b0bb6 0x1aa400dc25512a9))))) (q (q (q (q (w 0x195400ec29f0216 0x22045918c0712a2 0x10ac37b863b0e26 0x3fc06940d185e2) (w 0x19544a88d17079e 0x22ac605801d16fa 0x1c4c4408a75129a 0xbc421586f70c76)) (q (w 0x6fc474801501a2 0x2dc750400b8016 0x23cc0e188710caa 0x23ac5b6850b1dca) (w 0x5453d863b007e 0x35c04b8712803b 0x1bdc31d801d0a1a 0x18c0eb8138803b))) (q (q (w 0xf5407481911832 0x7942ad819b01b2 0x1f0c43f87f31106 0xdc44408a751116) (w 0x1aa4438801a807f 0x64c03183248037 0x195c3e68a0f064e 0x21c43a389550a96)) (q (w 0x21fc3f9894d1156 0xb9c1b8888b0f86 0x1dec02840638dd2 0x86465a814b0e7a) (w 0x3342ad8dd31f02 0x88c11582f10856 0x6fc4a688ab171e 0x29d4445879503ca)))) (q (q (q (w 0x222442488811646 0x1bdc474863b1efa 0x124005801d1292 0x14204bc0030012) (w 0x3a40a583d90202 0x374c7c080d915c2 0x68a068c1e50ab6 0x254401080630446)) (q (w 0x255c0e1801b0caa 0x29ec2ed89ef01a2 0x21fc54781e5129a 0x220453a888b0f2a) (w 0x18ec7be88891092 0x32a200dc67b0dee 0x3342a5818f056a 0xbc43a6815f0856))) (q (q (w 0x6c4a5827503aa 0x7940df8949012e 0x18ec7be888b0f86 0xc005801d11d2) (w 0x6e00486f70092 0x25540a281c30199 0x441978285022a 0x1a0c12a81d10c1e)) (q (w 0xcfc19a82f3076a 0x1e5400d822f04be 0x3df443f888b1522 0x6fc53d86f70c76) (w 0x2c00e88e903ca 0x5400180090092 0x5b415080c08017 0x24cc0f98361015a)))))) (q (q (q (q (q (w 0x86c05183b30dae 0x534513801184ea 0x222c55e8f831332 0x18ec3b989051efa) (w 0x4400a401b8dee 0x2c00d8082803b 0x2e02480090006 0xebc00dc1f305f1)) (q (w 0x2a031c3451abe 0x6c1db4097854a 0x35440a5401b875e 0x81c023841b082e) (w 0x195435486b104ba 0x10141918148815b 0x47c310861f064e 0x1fcc17387010bb6))) (q (q (w 0x1e72060c63d1522 0xa5206dc2e7070a 0x9d454b40e197fa 0x3be54280da81d3) (w 0x19406a8223007d 0x3640cd80d10962 0x1f0c3ca83710ab6 0x21244408a751116)) (q (w 0x21fc54789ef1112 0x1bdc286863b0e26 0x52c17a8e5e807f 0x1954143804700ae) (w 0x11c417c80e081a3 0x2a1434180db0126 0xdc40f287cd0182 0x13dc50540c1951e)))) (q (q (q (w 0x3862618d43018e 0x52c08b804d01dd 0x125c26480c7028a 0x3042a580e10a52) (w 0xf2406889d5033e 0x17fc10f82230456 0x23740f285db01aa 0x221c1a28773137a)) (q (w 0x1f0c3ca887f151e 0x21244408b231116 0x1bdc31d87131112 0x126c6d840d58a1a) (w 0x302056c0d1015a 0x1e5443f844f0346 0x2224424888b0f86 0x8428686f70e26))) (q (q (w 0x794431863b0bb6 0x1c4c44587c306e2 0x19cc33d850d0dee 0x30631d85db0042) (w 0x21d408b82030771 0x31c0798107028a 0x34646e83c90992 0x34c50780c90319)) (q (w 0x34457782230566 0x125c060854b0a9e 0x275402d80211416 0x35433d8673015a) (w 0x2c8c01f8adf0622 0x222c44087950f86 0xc7c173871310fe 0x26f446e81e50bb6))))) (q (q (q (q (w 0x3acc2868773068a 0x18c1b886f70c76 0x7140988528807f 0x3ec18881b510ea) (w 0x7340488f5d13aa 0x206c199828b076a 0x1dcc117825f05de 0x266202dc3450c76)) (q (w 0x16c4bf803f01d2 0x540318eb30ee6 0x25c00580490012 0x90c00a400b8006) (w 0x54402589d4807f 0x12e0f483388093 0x2e00a800b05c1 0x6c03882551c19))) (q (q (w 0x6a417c83b280b7 0x28c02d807d00d6 0x1d243a68df7011e 0x16e0058a7b002a) (w 0xecc05281e90121 0x1ac03682f913b6 0xbe2031c05300aa 0x282a038c38109ca)) (q (w 0x24408d825d003e 0x77c0f481f3028a 0x18c11f80710766 0x87c1168a8f0f2a) (w 0x1c4c22e887f1116 0x37c09589bd0c76 0x25fc16f89ff120a 0xcfc00a82e112c6)))) (q (q (q (w 0xb944ff85010036 0x2c004800300b6 0xd5c341813e803f 0x4c40383f71bee) (w 0x2a41b682250ef6 0x360c3f28a9f180a 0xf45918a7b1b16 0x33642ed887f1522)) (q (w 0x1c4c4408a750432 0x156c772812b0c76 0xa5c12b8a8280b7 0x14411880710ef6) (w 0x32d44ac80190d86 0x374c653873d1642 0x3340f280b30296 0x86402d88e91292))) (q (q (w 0x29d4424803d19b2 0x22245478a910f2a 0x1c4c43f888b1102 0x3b9453d85db0c76) (w 0xc01f812b0ab6 0x42200cc1ab0012 0xd840298c4908b2 0x2ccc0aa821f04ea)) (q (w 0x1c4c367888b157a 0x90c3a6863b0e92 0x362c0d58973002a 0x644ab88f90256) (w 0x3b940058a7b0006 0x6600f81470012 0x275410f82350029 0x2c8444083cf153e)))))))) (q (q (q (q (q (w 0x38c095863b0e26 0x5201ec5010ab6 0x1f60fc805b8092 0x2d3c0f58283004d) (w 0x1f41b6801304ea 0x156c071834b007a 0x21c028401392c6 0x212424e814b0e7a)) (q (w 0x89455e879514ea 0x222c4408889079e 0x4ac3898b2108ba 0x3b5406281e501c6) (w 0x9e281855b05be 0x9c31d86410091 0x9e4de88dd002a 0xf655e87950635))) (q (q (w 0x275431d80af0029 0x20bc4458c051efa 0x9c4bf822f007a 0x24281812b0006) (w 0x258c4ff8013120a 0x24001801f0032 0x383403140138016 0x1041488a0b050a)) (q (w 0x97414a823d13aa 0x7a40488bd70a1a 0x16dc03883b303e6 0x2a3c4de888b157a) (w 0xcfc4bf82df10fe 0x24140958f7d0036 0x6651389630c76 0x6400dc2e1144d)))) (q (q (q (w 0x1a2417280090006 0x241200cc00b0026 0x7e0098689028e 0x2ccc4bf822f0079) (w 0x18ec02d4027957a 0x4ac0048f7d0efe 0x7c00180130d12 0x60c04f80528093)) (q (w 0x282c118829903a2 0xecc19f897f09ee 0x9d406b813d075e 0x9c0aa821f0436) (w 0x1244458abd0f2a 0x2400f850d01ae 0x1a2400c89630016 0x97c40d40138026))) (q (q (w 0x2a5c10883b68033 0x4c00fc031068a 0x2600487730016 0xa62005c25d0d51) (w 0x4e118823f050a 0x22013c38105b9 0x2a3c01740318ee2 0x266443f83d30766)) (q (w 0xb41ad877f089e 0x27fc04a80bd13aa 0x18ec11482df08ba 0x12603b802b137a) (w 0x574024838d0341 0x2437a80030062 0x282a024c2e5002a 0x2740f084d10916))))) (q (q (q (w 0x190454e89d50e2e 0x213422e87db0fc6 0x8a437a850901be 0xac4de80090006) (w 0x31c18a8a0a80b7 0x2af41c08b3317c2 0x21fc44583b3151e 0x27fc04289d50efe)) (q (w 0x1dc11486f500b6 0x2d40158009029e 0xe344bf405b8006 0xc4015815d00b6) (w 0x1db400a82e50092 0x1db400440498012 0x25840b5896280b7 0x12602d80490012))) (q (q (w 0x1552031c2f70095 0xac166407d8062 0x2944440877f010b 0xc00486f5029a) (w 0x124018801502ba 0x126004876d00fa 0x1244b0802b09a9 0x1032024c0090062)) (q (w 0x15540ae407d8e42 0xabc07540878062 0x291c3c081fb10fe 0x142409e80090dea) (w 0x27541e7864101b2 0x8f8006 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,14942159955973048942596),(1,1867876),(2,135805861142572),(4,1867902),(5,132506721837182),(6,12281954400),(7,604181237950558181843465830497),(8,8892172885934064640028),(9,120410953203838),(10,240),(11,427412432494233002523461965661257422913540),(12,1107986675685154942),(13,138546921832550),(14,842242406060761116),(15,1482796),(16,257522057164194992526507319301),(17,73752592536779440232890396),(18,1126002722857967760),(19,6442967068),(20,125908377215129),(21,16980516960),(22,13422501913),(23,6288019926748107240219572781129732),(24,1867873),(25,16980599013),(26,1139543212245450854),(27,215427258723198010165697937433),(28,170436516552711),(29,1044961022799683789),(30,8782907354516663098358066919677981),(31,2072678),(32,13423403111),(33,1076488965479981159),(34,14362927207),(36,15302295597),(37,11678261276),(39,125908377215139),(40,35810715217280494569469605721030924131328694755332),(41,11007000620),(42,11409850412),(44,591806069499008766105846227047),(45,1867901),(46,292184378042892287326764081172),(48,900803498022609028),(49,57430876342741400726732828),(52,596754202436073183732005273696),(53,79724055724060),(54,112709404557340),(55,1085493418573504608),(56,6288019908311988491096477866860548),(57,1126018117094326368),(58,918813498284212253),(59,10805313564),(60,918811848412078109),(61,73753367399120177693737165),(62,124826276879683822117412919),(63,76171219042845337410568294),(64,103064136238452171058913286),(65,138550545489972),(66,132499473432648),(67,15301836824),(68,15369789542),(69,3984951630217771130905),(70,117108257234972),(71,343042512910974796825423763732398300438553),(72,11678236816),(74,121510329843740),(76,11363442076524667445273),(77,9076798001594171465751),(80,96218744381484),(83,571695147480755868290649956702293539815430),(88,1004420926081728608),(90,72845934651164423063601197),(91,132506923630718),(92,1031434826727620652),(93,15385147554161330921501),(95,1085493416626815020),(97,102815277088812),(98,27808503967441504933453830),(101,13909092758696585568276),(102,954862078995406869),(109,65803073593366065272345363564579569668),(110,1031448573777617060),(114,30243588114204932501018310337507147828),(115,1703885825068828578298268649308164),(120,117107988783132),(122,1085477469681352776),(123,855786745013993516),(124,118209782366352),(126,76168304069934186304077908),(129,117107988668444),(130,9076798001594171441248),(134,8892402627796157374601),(135,1085495066364403808),(142,121504424173621),(144,135254829916286),(147,12282404960),(148,65289927187899670227787924),(149,119),(150,9076626847213527654544),(153,9002997513396912554080),(154,1032294),(155,963857191877664914),(157,120409073803309),(160,544759813796547567840174211168),(163,1253502),(168,132507191197798),(169,76171550850009146992197660),(170,11364221272378262659097),(172,75566055071195379098968092),(173,12147916844),(174,83571205996568),(176,72845197051661436748628071),(177,1085493418572693548),(178,122609975935072),(179,234970917024642749074449764047382063738605271225860102),(180,1860055370077528117),(184,9298118381037461610620),(185,120406926319644),(186,1031442519617773607),(187,1085493415083032672),(188,2072703),(189,2072672),(190,1908838),(192,5071211539351892587326175722651744),(194,76171219020327339609890940),(195,6715367034137397223468),(196,1085493418573504556),(197,31435797944143149596647453),(202,9076829518543279546470),(203,122610244370528),(204,132506520682540),(205,85837312243827926678839308),(206,842269348592713772),(208,12214255644),(210,611611296406903128170872504416),(211,959367338091905172),(214,968378385838825619),(215,161635054739495),(216,855786744544231468),(217,9298154428527721324573),(218,117110270763141),(219,1085493418036633764),(220,127556772094127),(221,8117540287063797440674),(222,1099010816002007221),(223,98966247776308),(224,125907571761254),(226,7969952816526668505235),(227,8892186423675881570406),(228,596759037032393828156041855028),(229,1085496717241991264),(231,206715098832921),(233,9224362949183414722711),(236,596752388825955799761092329568),(238,1085493417700278316),(243,495452590436966473),(245,11678261401),(246,10805829728),(247,8892362077806586683488),(248,10805780508),(250,8191340771404375916572),(251,3837314614587719827481),(254,10805780576),(255,10805715040),(260,4706086072897495897044092261384356),(262,15369281580),(263,102812793700380),(265,132503299186790),(266,1135006066237988909),(270,609140252474319156062939545763),(279,16577388670),(280,16577650814),(281,117112149655684),(284,8449599694788474732692),(285,16846250110),(287,16846119038),(288,1099010816002007204),(290,16576921702),(293,309511609399357786510797807641),(295,76170886956406666973044860),(298,132507192090750),(301,7261830582517546880698291272990754),(302,132507191599230),(303,12819292286),(305,11208515686),(307,11745419366),(308,1764780103460438099277397503451142),(309,819750800901554279),(311,1108018014853652582),(312,6288081817707545731848874188267570),(313,102262970482746),(316,8597119577791592013964),(322,122610245099646),(325,828762948696924286),(329,122606217838688),(330,130856783429758),(332,1126035161672564862),(333,100059115315228),(334,1004422578033639551),(337,104462061264991),(340,596756015787913621680684597344),(342,139103052759068),(350,93469495361580),(352,9261337509270549151846),(353,132506722082912),(354,84628017435285878737109000),(355,9002970490149880463388),(356,995407681258299541),(357,3991994021096221501340137090413143547923447812),(359,100067035111527),(360,8892303538159262892128),(364,954873082366599253),(365,8892389116997207900262),(366,12751470620),(370,1253404),(372,4605602077819237059190709537260050524292923417),(373,94905362591999278646140963),(378,1135006623913246844),(380,12818972798),(384,12348817436),(386,3837314614587988303897),(389,968391031161602144),(392,14228562004),(394,68916704777362239791038492),(395,1130515670078832712),(405,3837314610739093487641),(411,12080635956),(413,132506721435750),(414,117112149827765),(417,1499289),(430,1044945625475588135),(454,1499232),(478,1085495064552153132),(480,108312768168068),(491,102762089264516544027893765),(494,11953940561512800755716),(502,116561655931021),(510,14362935495),(530,1396146124611698710),(558,35667148984234000980934681),(563,75566940483364826897465493),(572,132505178579040),(577,132505178087520),(578,941364485729419361),(586,1825629815405912092242252031639556),(596,31434764804860238193000473),(618,138550545735732),(630,12544222867120810532893),(643,3726625148993857298457),(648,119311441764448),(652,119311441272928),(655,119311307055200),(658,977398781111894113),(671,125908377215078),(682,1253472),(683,9003002018100078084192),(690,168796006615221842187011064880922290601988),(691,121510733455456),(697,121510330736736),(717,122610245099616),(721,122609976205408),(725,217903743264660562530653118484),(726,9003015531098185310404),(731,11363649242107861999621),(739,121510599204960),(740,121510598811744),(742,119311038685280),(744,999920078052130912),(745,999920077515260000),(747,990910679237263456),(755,16577388646),(777,1031444725352398980),(778,127558718357668),(779,180877582467160),(785,12752109664),(788,15638241382),(789,131404995551334),(790,16175145062),(792,16577650790),(794,35667148997762394196836372),(795,132507192090726),(815,1031441426146426982),(859,8215217717723365528774725096161300),(894,1396185707433091110),(897,124824837894019089818902553),(925,1099010815598821478),(926,84628054247696038992486420),(957,14499438098204019703812),(959,1693418337855938585),(966,15369412786),(970,3547417),(975,262470491963644302907209203716),(987,3514649),(991,1044945626817921169),(992,3514653),(1017,3383611),(1023,3219781),(1032,3514697),(1038,8560320698775345209508),(1043,206715098947657),(1046,9224480056517621768355),(1060,3514721),(1082,1134996176338190460),(1085,11363757329598631878676),(1089,3449209),(1090,516129),(1100,3383679),(1101,1053962173800874068),(1110,9076829499850306502758),(1113,837725059920863261),(1115,1108011415703437414),(1119,72846340911942288244785248),(1129,9076829509745978261606),(1152,12550864992),(1182,132506722050144),(1193,1044945625609961617),(1194,1053962173263806516),(1207,16174882912),(1235,8052879221495280024446808461721604),(1236,1044961022799421604),(1245,109961364119641),(1249,117661167190105),(1256,138552693219412),(1261,1135035763589218428),(1264,138552692973652),(1271,11437512782895235981337),(1275,11678261344),(1303,11363757329598631878681),(1306,117657945514073),(1315,1693418338057363481),(1317,138551887667272),(1320,3416373),(1325,1044950023656472721),(1329,1044961022799683717),(1338,3416405),(1339,132506722214093),(1342,1387141674270367764),(1343,16913399905),(1346,14647012050793696116740),(1349,1085493416627044497),(1351,3383607),(1352,3383655),(1358,3514709),(1362,217895582830901704302031716372),(1367,12819325072),(1370,883922437347187605057835679766),(1374,3547445),(1382,12819292304),(1391,134702322122836),(1392,12544222866020157857812),(1399,1603338098971279396),(1417,12544177830023884120084),(1421,1135009364772757533),(1425,3416421),(1427,12282355862),(1429,1396149973036736550),(1433,1387138925356941332),(1440,132506923630694),(1443,3837377677628094578708),(1455,1396185707433091094),(1469,11437553330685313736729),(1498,9003002020299101339717),(1507,16174940262),(1513,11363757328498919055396),(1515,3383639),(1520,11437373172956055093273),(1528,138004078862500),(1531,206715098931273),(1547,11363757329598632009764),(1556,217895582757101217208311382024),(1562,227807566732857313112256561172),(1576,12752183456),(1596,9076793500193768792262),(1607,16175112400),(1614,11363577188362316300313),(1617,9224362949183414984863),(1626,12544222869320035377172),(1629,7099685189522523655457626275430420),(1635,11363577188362718978073),(1639,84628054328761381772492817),(1642,3837319117087835594788),(1653,125907571769477),(1658,12544200349122673451028),(1678,15369412756),(1682,129207985938633),(1685,9076761955202818662552),(1689,25691961333322227715874838),(1692,73753035317191154599559368),(1696,1022571721747150195846537592854),(1703,609131789255712101706524459157),(1707,1031449121452834983),(1728,777463219196379063835288641562),(1731,138002401026172),(1733,954846687443263509),(1749,1044961019980619909),(1752,1135006622973837436),(1753,9003002016999425630355),(1767,812120101421584147895967424520),(1781,135805257162916),(1786,13134581738870489555012),(1794,1031445275377049801),(1799,109963512029321),(1814,11363442076524667445268),(1816,1053963823134769180),(1817,9298212976966775767068),(1822,9003002018649834406021),(1831,1053962173263970376),(1835,1044961021927202980),(1847,1053962173935091798),(1872,1053962173263577112),(1873,1085493416627183752),(1879,6653284013773808845578436851466244),(1882,103367511405016790553763859),(1884,8634058127776761315525),(1899,1387141674135920659),(1920,12618036868861838139465),(1929,11363577188362450542617),(1942,26296424243129542303260697),(1945,102266795630643),(1980,562203297226368351743966718439428549238806),(1984,84628386433234242399084569),(1990,139104396026057),(1997,11364032118995359801380),(2000,9076770979995400216723)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2438809 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x23c04bc12712fd 0x2c6c4cc808712de 0xd14480802b0602 0x25ba047c0310092) (w 0x45c24a409d8062 0x2d7c1758d810a6e 0x21fc54787f300fa 0xb9c1c3871303ee)) (q (w 0x276a03ec7210dea 0x21d41688261043a 0x7142cd81ff1b62 0x1444387810501f2) (w 0x6d417783450056 0x10c356409f867a 0x69a021c0090882 0x12dc087807904f2))) (q (q (w 0x10c14e85d30ae6 0xe641cb848303b2 0xc0400483b5159a 0x1240da8031068a) (w 0x2bbc3418ab48087 0x17346d983c90d5a 0x9f40e2821f0b92 0x2c9c0308115026e)) (q (w 0x7b44fb81ff04ca 0x27c50583f50086 0x8403e897f036a 0xc2ed863b0082) (w 0x266409e89bd11ba 0xd1448083011636 0x2744ea8087005a 0x1240478adf0622)))) (q (q (q (w 0x86018802b0012 0x282c28884970375 0xb9c1c380b503ee 0xd144808999010e) (w 0xc4404e89d50c82 0x84c001802b011e 0x12401880090042 0xc40158049012e)) (q (w 0x86004876d002a 0x1082021c3450601 0xd140b8404980ae 0x87c0d8407982b6) (w 0x35c0aa8b33005e 0xb7c00185b70042 0x175c0d28d4e80fb 0x1dc18a82d10ba2))) (q (q (w 0x1444020807d012a 0x1d5c26c407d892e 0x46c1fa81e703ee 0x26f42ed807d1416) (w 0x2a3c320802d05be 0x222c55e887f17ae 0x2437a89d50efe 0xac4b1890512fe)) (q (w 0xaa44ed407d8006 0x11e445f40878056 0x2d04043408f8ae6 0x21e3168511011e) (w 0x266431180f7038d 0xcac5bd838104a6 0x1f40438a0b03ee 0x19043bf887f151e))))) (q (q (q (q (w 0x25fc16f896f13aa 0x1bd40018905071a 0x8403c89630012 0x1db400a85550056) (w 0x221479640798012 0x21d203ec37b0496 0x54a043c0f10206 0x3d44e9408f9b0e)) (q (w 0x2760bd8962812f 0x21041c08cbb0eb1 0x2a1407b873d1bea 0x29d4591897f0f3e) (w 0x1aec24788990f2a 0x8b411280551166 0x222c440838d043e 0xdb40c5863510fe))) (q (q (w 0x1dfc46e89bd168e 0xac2838641079e 0x158400a809d012e 0x1bd400180210aa6) (w 0x57406c85090012 0x17404b409f8aaa 0x2437a8003013e 0x15540ae80d90a12)) (q (w 0x28e4b78014813f 0x17202dc05b013e 0x7c02d405d8a12 0xac4fe401f8042) (w 0x274403c801f0043 0x7e004801f00f2 0x123c2b240438086 0x18d4112822d091a)))) (q (q (q (w 0x275432083cf168e 0x26f446e844b12de 0x22c042405b8056 0x2437a800300b6) (w 0x15540ae80df0a12 0x174042401f803e 0x15540ae801f01be 0x1bd40018015013a)) (q (w 0x243b680430012 0x7e036808e8007 0x274403c80030041 0xc4004800300f2) (w 0xe3c0318c508007 0x17cc0014009867e 0xc60b180028043 0x54314876d0675))) (q (q (w 0x83c4a540438006 0x12d416481ba80b7 0xfa418c820904c6 0x184417a865f04fe) (w 0x18a45318247068a 0x258c00180890dda 0x8ec4aa405d8086 0x99c4694063847e)) (q (w 0x7c40ab8129024a 0x18c428a834b011a 0x98c45b406d8006 0x1b436a823307fa) (w 0x18a453186ed058e 0xa600180290112 0x179c0e0833f0329 0x1bb4007406d8006)))))) (q (q (q (q (q (w 0x1bb4001400f8006 0x216545800280f3 0xa045c6530005 0xf84001408d87c6) (w 0x27e3738002811f 0xa052c6ef0005 0x194400140a9848e 0x2be2f58002815b)) (q (w 0xa059c6150005 0xfac00140b58c1a 0x8601083dc817b 0xa060c3e70005) (w 0x8dc00140c98492 0x34e308800281a3 0xa05cc0b90005 0x2fc400140bf817e))) (q (q (w 0x366531800281ab 0xa070c78d0005 0x33ac00140e99a3a 0x3be456800281d7) (w 0xa078cdeb0005 0x349400140f38c26 0x3de702800281eb 0xa07ccd390005)) (q (w 0x66400140fb8312 0x406647800281ff 0xa081cea30005 0x77400141078e76) (w 0x22604480028213 0xa085cf8d0005 0x8e400141119b56 0x4560de80028227)))) (q (q (q (w 0xa08bc81d0005 0x5dc00140dd81ba 0x1ee03d8002823f 0xa019c0330005) (w 0x14fc001412382ea 0x13e0278002824b 0xa093ce570005 0x8340014005800a)) (q (w 0x4c60f780028253 0xa09bc26f0005 0x1bc00141398482 0xee01d800280df) (w 0xa09ec1b70005 0x93c001413f9352 0xd601a80028287 0x52001cd570005))) (q (q (w 0x9c5f041458062 0x1d5420384d8804f 0x4ac08d8f2d058a 0x1e4083414981ae) (w 0x9c2ab8a0a820f 0x1f6c0688a8f010e 0x25fc16f8079060e 0x9e4828095043e)) (q (w 0xb6c43a813b13b5 0x240413680d901a2 0x1bc013836b1332 0x18b4044803b0ee2) (w 0x174424180b0804f 0x1aa2058c62d117e 0x4dc058856700fe 0x47c50586310a22))))) (q (q (q (q (w 0x12a45eb87b70292 0x25c3ed87e3005a 0xddc3b8830700de 0xec083821f004e) (w 0x24140a280890c5a 0x1743b6897f05be 0x289a013c76d144e 0x41c51340318062)) (q (w 0x276c13882da80ff 0x25fc044803b00de 0x1e409981fd0a3e 0x1f6c5478a270c5a) (w 0x4ac0148377060e 0x1fc10f897f05be 0x3b406880fc8053 0x1dc4018807f0052))) (q (q (w 0x17425180270eda 0xa60568014804f 0x10c00d8179004d 0x49401a80148037) (w 0x260a00dc06d0036 0xfb4029402782d2 0x74c27140318166 0x50c07040358b52)) (q (w 0x1dcc19d8a268077 0x2ca021c77102fa 0xfc021405d811e 0x2f1a021c0a3007f) (w 0x541d98aaf0906 0x1d62037c03f00ee 0x6bc09187d70d6e 0x220437e8351148e)))) (q (q (q (w 0x2a3c3f98899153a 0x1f8c5288a0b0232 0x3c4c01b8d330fb6 0x1c8400a810906d6) (w 0x266416c80df070e 0x1db44ff815d12fe 0x4ac01f84d51e66 0xb9403780430036)) (q (w 0x2240a8818080df 0xb0203fc015048a 0x1b24044815100f6 0x10c037807f002a) (w 0x52021c03f02fa 0x135409a406f927a 0x1be0be806e80f7 0x1fe03781090029))) (q (q (w 0x2ca047cca30765 0x18ac1e4812f01de 0x171c63c84b109c6 0x276c2d1808f0a96) (w 0x18dc36486cd0122 0x1ac435480f90906 0x47c00d89ff0112 0x18c409b817d0586)) (q (w 0x15540ae81491416 0x2a7444080150e26 0x1f8c5288bd70f6e 0x1fc1bb8e2d0fb6) (w 0x38c03789d50a0a 0xfc3b689ff12fe 0x6c03d80430256 0x5f409f401b826a))))))) (q (q (q (q (q (q (w 0x6e00d80a90112 0xcc04f82ad0e95 0xfc0bd801a8087 0x324119401b80da) (w 0x23403c81130992 0x3d4718403f809e 0x13c3b98087007e 0x4a4045805c807f)) (q (w 0xfe01f89e080bb 0x254c02b802510e9 0x6746c3826b0502 0x22c094805d0186) (w 0x243b9801f0036 0x243b8801c8013 0x2e4169810c8013 0x3fc02a82cf0556))) (q (q (w 0x5400d81290116 0x106401a401d8882 0x282c2a580b90122 0x12c416780a100d6) (w 0x15402980f31626 0x3fc00283c901aa 0x5400d80070252 0x7606f8501003a)) (q (w 0x541de82f90025 0x740408a0b0ee2 0x25fc46e81290116 0x105c3558014803b) (w 0x2cc33482cf0172 0x258c00e89db00aa 0x4a402e8773120a 0x2401f801b0116)))) (q (q (q (w 0xbe41ae8b2a803b 0x59a00fc08b0702 0x24c2a5825907ae 0xbe403885491656) (w 0xa1400981730702 0x1f6c3f98a8f047e 0x2ac66387e3153a 0x276a012c01b093e)) (q (w 0x4f400f8013016e 0x61200fc0150116 0x94354810104aa 0x7c06880c910ea) (w 0x2a3c54e89ef196a 0x1f6c3f18a0b002a 0x85466380370ee2 0x25fc4cc80df1e66))) (q (q (w 0x23744de890512c6 0x140437b808b0ee6 0x2401f801d0036 0x12c17d828a8013) (w 0x641da80eb10ea 0x1dc4117825f067e 0xea004c0090ee6 0x24200ec7730116)) (q (w 0x74004400b8016 0xd2c0f881608013 0x1dcc513801b00be 0x28c00483430012) (w 0x7653b81b28013 0x26a012c0a901b9 0xddc00e8aa50b5a 0x1dc41188a2701f6))))) (q (q (q (q (w 0x35c0f2850d0116 0x1e4004890512c6 0x7607b8513011a 0xf243f48a7515c1) (w 0x2409480ff003e 0x1ffc010401f944e 0x12c4032806700a2 0x212408c848d0336)) (q (w 0x30a461a87c1153a 0x38b41bb87e3154a 0x27fc2ad8771003e 0x100c4bf82df003a) (w 0x35c0f2850d099a 0x76004890512c6 0x640d680eb10e9 0x1c3c19f877104be))) (q (q (w 0x4f44ed4019803a 0xbe400a8013022a 0x2a41a287bf0ee2 0x1dcc00c80a50116) (w 0xddc07d80148033 0x7606b81e50b56 0xcfc3b8825f075d 0x258c004801d12fe)) (q (w 0xf43b8822e803b 0x314276897f105e 0x2400e89ff0ab6 0x282c51a896311ba) (w 0x7600c8773120a 0x1b6437084670631 0x29402780250da6 0x176405a401f8152)))) (q (q (q (w 0x21d406080488043 0xa2c117812d1a56 0x1e547c0897f0ee2 0x14942ad8cf5105e) (w 0xc6400f80c713fe 0x2a41a281430f7e 0x7405280450116 0x1dcc48280191416)) (q (w 0x51a004c01b0012 0x544b780090ee2 0xa02004c0150216 0x15403582cf00c2) (w 0x3fc0948053017a 0xc200cc01b0012 0x8a00ec1290052 0x2400e401f80f2))) (q (q (w 0x9fc1f68186803b 0x54014812901fe 0x8e00d80090696 0xa400cc0190039) (w 0x9740018a5a804b 0x49c35480b5090a 0x1e401481290202 0x243b889e1002a)) (q (w 0x21409384848007 0xcfc01481290202 0x29fc00189e10012 0xc251801c8007) (w 0x373c1e4800e8007 0x4e406d8e33009a 0x89c11080c7150a 0x335453e8ed7043e)))))) (q (q (q (q (q (w 0x2a3c008899906d6 0x20444458abd10fe 0x1bdc31f87131112 0x24144de80091376) (w 0x25fc00d89ff00f2 0x2a3c01c87710ee6 0x292c31f871310fe 0x244dd86f70006)) (q (w 0x2662007c01b0106 0x241464e82150022 0x2af400a800f0ee6 0xa6c31f87131116) (w 0x1bdc3b880831496 0x6c00180091376 0x241404c897e801f 0x1c4c4458abd0ee6))) (q (q (w 0x3c0418a4b0c7e 0xc00489bb0dee 0x6e402540038036 0x2419f8029076a) (w 0x3e001877104be 0x24140e7803d1115 0x3c0418a4b0ee6 0x244dd8003045e)) (q (w 0x162001c01b0ee2 0xa41da86a904aa 0x7aa007c01b0696 0xa400786a904ba) (w 0xd0c0018771002a 0x27c3a440038006 0x62001c0030066 0xa417282dd159a)))) (q (q (q (w 0x45a007c1010906 0x7c2cd80af01a2 0x125c04a8e3d0ba2 0x3a008c0790a22) (w 0x1d2007c0150006 0xb5c13582bd000e 0x2fc140833f059e 0x11b42418411008e)) (q (w 0x4a435482c30792 0x6c01480ff0202 0x275431f8617000f 0x5401586f70012) (w 0xc3b680198036 0x166c750400f801e 0xb0c03c81050272 0xa4002812911f2))) (q (q (w 0xb44e188f30a0a 0xc0048041001e 0x20b2007c01b002a 0xf0403c84970cce) (w 0x8c1da827f00b2 0xd2c35481111f42 0x3fc00281290686 0x6c00480410052)) (q (w 0x760fe80150a32 0x7400fc76d1415 0xc00a802b001e 0xecc0178998801f) (w 0x117464e8227042a 0x1dc37b829b0342 0x21fc547863f137a 0x27545fb888b157a))))) (q (q (q (q (w 0x7600d80090056 0x74011c10f0261 0x443b6890513fe 0x1dc01580090052) (w 0x3c0018015066e 0x8e00480228023 0x25fc06b80cb039d 0x8c3b689d5120a)) (q (w 0xc01580090052 0x5419b80110036 0x54015801f001e 0x3e00185550006) (w 0x4601682d911f1 0x3de200fc1e3199d 0xb7c43f81f717ae 0x46c31f83f5104e))) (q (q (w 0x258c0ae809712fe 0x1bdc01480230eda 0xac00484cd1386 0x3c00a801b0006) (w 0x92007c0030aaa 0x7d2003c003000e 0x72c17c89550906 0x8e031816500e6)) (q (w 0x35041c086830391 0x25641fa811b060a 0x254431f805b0046 0x6c00689490012) (w 0x252c17380a68047 0x4841c08563003e 0x8c40398957019a 0x2534020830b02ca)))) (q (q (q (w 0x6c00489511156 0x35041c082a2803f 0xfd408d870301ca 0x1c011801f12b2) (w 0x222444187951022 0x25240e7887f1116 0xa41618063001a 0x25440df88e90c7e)) (q (w 0xc00786f70012 0x2d2003c01b002a 0xa4c14c86d90d92 0x4a424182f90016) (w 0x3c0148101000a 0xa62002c0150006 0x393c0cb800b81e2 0x1c403c801f8272))) (q (q (w 0x331c10f82271392 0x222c5478abd182e 0xc5c4ce837910fe 0x83c4c382df0586) (w 0x242011c01b0012 0x9742418e4f02b2 0x164c14a85d304aa 0x186c26b84d90912)) (q (w 0x272c5478bd7084a 0xbe00d831700e6 0x1f6c60b821f003d 0x272403c8095005e) (w 0x1cc4e5811b04d2 0xc5c45d83790dee 0x40200fc01b005a 0x7c017c2f90906)))))))) (q (q (q (q (q (w 0x83c4c380230e26 0xb416186f700ee 0x50200fc01b0012 0x393c08e81ff0906) (w 0x1cc0e589c905f2 0x7c03e89cb0616 0x23cc4b68317005a 0x3c16180090082)) (q (w 0x9ca00fc01b0006 0x3ae4069402386f2 0x72c00986d90d92 0x6c020830b00e6) (w 0x65c11f800a805b 0x27d403c81391cde 0xde401188fb198e 0x164c034400b805a))) (q (q (w 0x39c251811d1e02 0x21bc139801705d2 0x2c1fa8eb5134e 0x1fcc03b863f0dee) (w 0x83c43f802717ae 0x88411383790612 0x2f4c10f802d1386 0xa4161888b157a)) (q (w 0x96a005c01b0012 0x25cc3ea80790042 0xfd476b8cc70ef6 0x2c4ba88eb12ce) (w 0xde437b8009005a 0x2a4431f80290586 0xe400a820f004e 0x89c10f887f151e)))) (q (q (q (w 0x222c55e8bd30442 0x42005c01b0536 0x6c02089c30616 0x54017800a8023) (w 0x4437b863f0e26 0x226a005c01b0012 0x4e18581cb0026 0x3a8475785671769)) (q (w 0xfd43bd81390f36 0x23ec06380cf00f2 0x89c11088ef11f2 0x33545178a7d043e) (w 0x20444458abd06f2 0x1c4c44080bb1112 0x8600d86f70c7e 0x1b0417182270595))) (q (q (w 0x35c1fa8309061e 0x23ac4b489751dae 0x2af454883790042 0x21fc54780391116) (w 0x6c37b863f0e26 0x362c43d89728043 0x2c05d80210616 0x1c4c4458881157a)) (q (w 0x1bdc020801f0c7e 0x1400380090022 0xc00780290586 0x4c2002c01b002a) (w 0xc002800904be 0x83a002c015001e 0x21cc17440078006 0x88450580170002))))) (q (q (q (w 0x3e6c76b8013044e 0x741b5802f0586 0x10451380250052 0x25fc4de88dd0022) (w 0x3c0038f331332 0x21fc3f9863f12c6 0x27540e7888b157a 0x140ae80430012)) (q (w 0x38b2000c01b0006 0xac445897f157a 0x35c00a80190e26 0x1bdc04b809d0c7e) (w 0x574004800f0022 0x6c0008003000a 0x3c001800c8003 0xbc1da40018002))) (q (w 0x3c0fe834b002a 0x3a2000c0030002 0x41a280091c1e 0x5400083450206) (w 0x0 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1.H1 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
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
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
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
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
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
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z662 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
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
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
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
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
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
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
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
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2637 := (m.upC 50 1 [54, 58, 34] (by decide))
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
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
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
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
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
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3162 := (m.upC 61 0 [60, 63, 29] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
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
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3917 := (m.pairC 2 0 38 0 (by decide))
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
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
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
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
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
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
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
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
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
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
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
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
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
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 38 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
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
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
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
  intro h28 h56 h58 h60 h64 h84 h88 h94 h96 h118
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u32 := (R u96 Z1606 96)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2438809 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3632,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z806,Z4139,Z806,Z806⟩,Z1817,(R Z2563 u58 58)⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z3859,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R (R u84 Z1019 84) u88 88),Z2056,(R Z2777 u56 56)⟩,⟨⟨Z483,Z3955,Z483,Z483⟩,Z1282,(R u60 Z2235 60),(R u57 Z3014 57)⟩,⟨⟨(R Z651 u69 69),Z4049,(R Z651 u69 69),(R Z651 u69 69)⟩,Z1553,Z2373,Z3322⟩⟩,⟨⟨⟨Z61,Z3675,Z61,Z61⟩,⟨Z869,(R Z4158 u56 56),Z869,Z869⟩,Z1868,Z2616⟩,⟨⟨(R u71 Z364 71),Z3896,(R u71 Z364 71),(R u71 Z364 71)⟩,Z1060,(R u121 Z2109 121),Z2857⟩,⟨⟨Z515,Z3974,Z515,Z515⟩,Z1353,Z2264,(R u57 Z3118 57)⟩,⟨⟨Z685,Z4081,Z685,Z685⟩,Z1590,Z2414,Z3385⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3753,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u84 Z902 84),(R u101 Z1901 101),(R u60 Z2661 60)⟩,⟨⟨(R u65 Z430 65),Z3919,(R u65 Z430 65),(R u65 Z430 65)⟩,(R (R Z1125 u88 88) u118 118),Z2164,(R u57 Z2927 57)⟩,⟨⟨Z550,Z4012,Z550,Z550⟩,(R u96 Z1426 96),(R u101 Z2311 101),(R u64 Z3173 64)⟩,⟨⟨(R u7 Z716 7),Z4101,(R u7 Z716 7),(R u7 Z716 7)⟩,(R u101 (R u65 Z1692 65) 101),Z2466,Z3456⟩⟩,⟨⟨⟨Z189,Z3789,Z189,Z189⟩,(R u84 Z945 84),(R u37 (R u7 Z1973 7) 37),(R u37 Z2719 37)⟩,⟨⟨Z458,Z3937,Z458,Z458⟩,(R u57 Z1242 57),Z2218,(R u121 Z2943 121)⟩,⟨⟨Z602,(R Z4030 u56 56),Z602,Z602⟩,(R Z1495 u94 94),Z2347,Z3257⟩,⟨⟨Z759,Z4118,Z759,Z759⟩,Z1750,(R u57 Z2499 57),Z3568⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3645,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u1 Z823 1),(R Z4143 u56 56),(R u1 Z823 1),(R u1 Z823 1)⟩,Z1834,Z2583⟩,⟨⟨(R u71 Z327 71),Z3863,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1023,Z2064,(R Z2830 u56 56)⟩,⟨⟨Z487,Z3961,Z487,Z487⟩,(R (R Z1311 u28 28) u58 58),(R u60 Z2239 60),(R u121 Z3038 121)⟩,⟨⟨Z662,Z4054,Z662,Z662⟩,Z1571,Z2377,Z3327⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3710,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z882,(R Z4164 u56 56),Z882,Z882⟩,(R u37 Z1879 37),Z2637⟩,⟨⟨(R Z386 u88 88),Z3902,(R Z386 u88 88),(R Z386 u88 88)⟩,(R Z1073 u69 69),Z2135,(R (R (R Z2907 u88 88) u118 118) u128 128)⟩,⟨⟨Z526,Z3979,Z526,Z526⟩,(R Z1364 u28 28),(R Z2274 u124 124),(R u121 Z3136 121)⟩,⟨⟨Z693,Z4087,Z693,Z693⟩,Z1598,Z2421,Z3401⟩⟩,⟨⟨⟨Z152,Z3762,Z152,Z152⟩,(R u84 Z906 84),(R u37 Z1911 37),Z2679⟩,⟨⟨Z441,Z3923,Z441,Z441⟩,(R u7 Z1146 7),Z2168,(R u121 Z2931 121)⟩,⟨⟨(R Z571 u28 28),Z4017,(R Z571 u28 28),(R Z571 u28 28)⟩,(R u84 Z1434 84),Z2325,(R (R (R Z3206 u94 94) u118 118) u128 128)⟩,⟨⟨(R u7 Z725 7),Z4105,(R u7 Z725 7),(R u7 Z725 7)⟩,Z1712,Z2474,Z3477⟩⟩,⟨⟨⟨Z285,Z3805,Z285,Z285⟩,(R u84 Z952 84),(R u101 (R u71 Z1999 71) 101),(R u101 Z2742 101)⟩,⟨⟨Z467,Z3942,Z467,Z467⟩,(R u57 Z1251 57),Z2222,(R u121 Z2978 121)⟩,⟨⟨(R Z625 u5 5),Z4036,(R Z625 u5 5),(R Z625 u5 5)⟩,Z1499,Z2358,(R Z3261 u128 128)⟩,⟨⟨(R u96 Z787 96),(R Z4124 u56 56),(R u96 Z787 96),(R u96 Z787 96)⟩,Z1755,(R u121 Z2519 121),Z3574⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3656,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u65 Z845 65),Z4148,(R u65 Z845 65),(R u65 Z845 65)⟩,Z1844,Z2591⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3874,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1028,(R u57 Z2076 57),Z2837⟩,⟨⟨Z491,Z3966,Z491,Z491⟩,Z1317,Z2250,(R Z3050 u124 124)⟩,⟨⟨Z675,Z4058,Z675,Z675⟩,(R u96 Z1581 96),Z2381,Z3337⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3716,(R u65 Z70 65),(R u65 Z70 65)⟩,(R Z887 u20 20),(R u37 (R Z1888 u5 5) 37),Z2643⟩,⟨⟨(R u1 Z398 1),Z3906,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1094,(R Z2143 u58 58),(R (R (R Z2911 u88 88) u118 118) u128 128)⟩,⟨⟨Z535,Z4003,Z535,Z535⟩,Z1389,(R u37 Z2285 37),(R u121 Z3143 121)⟩,⟨⟨(R Z701 u94 94),Z4091,(R Z701 u94 94),(R Z701 u94 94)⟩,(R (R u96 (R Z1655 u94 94) 96) u128 128),Z2432,Z3428⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3776,(R Z164 u20 20),(R Z164 u20 20)⟩,Z915,(R u101 Z1933 101),(R u84 Z2686 84)⟩,⟨⟨Z447,Z3927,Z447,Z447⟩,(R u71 Z1169 71),Z2185,(R u121 Z2935 121)⟩,⟨⟨Z588,Z4022,Z588,Z588⟩,Z1469,Z2335,(R (R (R Z3210 u94 94) u118 118) u128 128)⟩,⟨⟨(R u71 Z740 71),Z4109,(R u71 Z740 71),(R u71 Z740 71)⟩,Z1727,(R Z2484 u128 128),Z3491⟩⟩,⟨⟨⟨Z290,Z3823,Z290,Z290⟩,(R u84 Z1004 84),Z2029,Z2758⟩,⟨⟨Z473,Z3947,Z473,Z473⟩,(R u121 Z1268 121),(R u60 Z2226 60),(R u121 Z2982 121)⟩,⟨⟨Z631,Z4040,Z631,Z631⟩,Z1508,Z2365,(R u64 (R u60 Z3270 60) 64)⟩,⟨⟨(R u96 Z796 96),Z4130,(R u96 Z796 96),(R u96 Z796 96)⟩,Z1763,(R u121 Z2532 121),Z3579⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3665,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u65 Z853 65),Z4153,(R u65 Z853 65),(R u65 Z853 65)⟩,Z1859,Z2601⟩,⟨⟨(R u7 Z340 7),Z3880,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1053,(R u121 Z2096 121),Z2847⟩,⟨⟨Z499,Z3970,Z499,Z499⟩,Z1338,Z2256,(R u57 Z3110 57)⟩,⟨⟨Z679,Z4063,Z679,Z679⟩,(R u96 Z1585 96),Z2408,Z3351⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3733,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z895,(R u101 Z1892 101),Z2647⟩,⟨⟨(R u65 Z421 65),Z3914,(R u65 Z421 65),(R u65 Z421 65)⟩,Z1101,Z2158,(R u57 Z2923 57)⟩,⟨⟨Z544,Z4008,Z544,Z544⟩,Z1393,Z2299,Z3158⟩,⟨⟨(R u7 Z707 7),(R Z4095 u56 56),(R u7 Z707 7),(R u7 Z707 7)⟩,(R u37 (R u1 Z1666 1) 37),Z2457,Z3439⟩⟩,⟨⟨⟨(R u84 Z184 84),Z3783,(R u84 Z184 84),(R u84 Z184 84)⟩,Z935,(R u101 Z1940 101),(R u37 Z2703 37)⟩,⟨⟨Z453,(R Z3931 u56 56),Z453,Z453⟩,(R u71 Z1175 71),Z2195,(R u121 Z2939 121)⟩,⟨⟨Z596,Z4026,Z596,Z596⟩,Z1487,Z2341,Z3237⟩,⟨⟨(R u71 Z748 71),Z4114,(R u71 Z748 71),(R u71 Z748 71)⟩,Z1732,Z2488,Z3534⟩⟩,⟨⟨⟨(R Z298 u69 69),Z3835,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u84 Z1012 84),Z2051,Z2771⟩,⟨⟨Z479,Z3951,Z479,Z479⟩,(R u121 Z1276 121),(R u60 Z2231 60),(R u60 (R u57 Z3002 57) 60)⟩,⟨⟨Z638,Z4044,Z638,Z638⟩,Z1518,Z2369,Z3318⟩,⟨⟨(R u96 Z801 96),Z4134,(R u96 Z801 96),(R u96 Z801 96)⟩,Z1788,Z2548,Z3601⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3633,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z811,Z4140,Z811,Z811⟩,Z1818,(R Z2565 u58 58)⟩,⟨⟨(R u71 Z319 71),Z3860,(R u71 Z319 71),(R u71 Z319 71)⟩,(R u84 Z1020 84),Z2057,Z2806⟩,⟨⟨Z484,(R Z3956 u56 56),Z484,Z484⟩,Z1288,Z2236,(R u57 Z3015 57)⟩,⟨⟨Z652,Z4051,Z652,Z652⟩,Z1564,Z2374,Z3324⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3706,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z871,Z4160,Z871,Z871⟩,Z1869,Z2618⟩,⟨⟨(R u71 Z365 71),Z3897,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1064,Z2117,Z2858⟩,⟨⟨Z519,Z3975,Z519,Z519⟩,Z1358,Z2267,(R u57 Z3123 57)⟩,⟨⟨Z687,Z4083,Z687,Z687⟩,Z1594,Z2415,Z3386⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3754,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u84 Z903 84),(R u101 (R Z1904 u69 69) 101),Z2674⟩,⟨⟨(R u65 Z431 65),Z3920,(R u65 Z431 65),(R u65 Z431 65)⟩,(R (R (R Z1126 u88 88) u94 94) u118 118),Z2165,(R u57 Z2928 57)⟩,⟨⟨Z557,(R Z4013 u56 56),Z557,Z557⟩,(R u84 Z1428 84),(R u101 Z2313 101),Z3178⟩,⟨⟨(R u7 Z719 7),Z4102,(R u7 Z719 7),(R u7 Z719 7)⟩,(R u101 (R u65 Z1698 65) 101),Z2468,Z3458⟩⟩,⟨⟨⟨Z261,Z3791,Z261,Z261⟩,(R u84 Z947 84),(R u37 (R u7 Z1974 7) 37),Z2722⟩,⟨⟨Z459,Z3938,Z459,Z459⟩,(R u57 Z1244 57),Z2219,(R u121 Z2944 121)⟩,⟨⟨Z605,Z4032,Z605,Z605⟩,(R Z1496 u94 94),Z2348,(R Z3258 u128 128)⟩,⟨⟨Z769,Z4119,Z769,Z769⟩,Z1752,(R u57 Z2503 57),Z3569⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3651,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z833,Z4145,Z833,Z833⟩,Z1839,(R Z2588 u118 118)⟩,⟨⟨(R u71 Z328 71),Z3864,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1024,(R u57 Z2067 57),Z2833⟩,⟨⟨Z488,Z3962,Z488,Z488⟩,(R (R Z1312 u28 28) u58 58),(R u60 Z2240 60),(R u121 Z3039 121)⟩,⟨⟨Z671,Z4055,Z671,Z671⟩,Z1572,Z2378,Z3328⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3712,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z883,Z4167,Z883,Z883⟩,(R u37 Z1880 37),Z2639⟩,⟨⟨Z387,Z3903,Z387,Z387⟩,(R Z1075 u69 69),(R Z2138 u58 58),(R (R Z2908 u88 88) u118 118)⟩,⟨⟨Z529,Z3999,Z529,Z529⟩,(R Z1365 u28 28),(R Z2275 u124 124),(R u121 Z3137 121)⟩,⟨⟨Z696,Z4088,Z696,Z696⟩,Z1605,Z2424,Z3412⟩⟩,⟨⟨⟨Z156,Z3763,Z156,Z156⟩,Z908,(R u37 Z1913 37),(R u84 Z2680 84)⟩,⟨⟨Z443,Z3924,Z443,Z443⟩,(R u7 Z1148 7),Z2169,(R u121 Z2932 121)⟩,⟨⟨(R Z572 u28 28),Z4018,(R Z572 u28 28),(R Z572 u28 28)⟩,(R u96 (R u84 Z1437 84) 96),Z2329,(R (R Z3207 u94 94) u128 128)⟩,⟨⟨(R u71 Z733 71),Z4106,(R u71 Z733 71),(R u71 Z733 71)⟩,Z1723,Z2476,Z3483⟩⟩,⟨⟨⟨Z287,Z3810,Z287,Z287⟩,Z969,(R u101 (R u71 Z2000 71) 101),(R u101 Z2745 101)⟩,⟨⟨Z469,Z3943,Z469,Z469⟩,(R u57 Z1253 57),Z2223,(R u121 Z2979 121)⟩,⟨⟨Z626,Z4037,Z626,Z626⟩,Z1505,Z2359,(R Z3262 u128 128)⟩,⟨⟨(R u96 Z790 96),(R Z4125 u56 56),(R u96 Z790 96),(R u96 Z790 96)⟩,Z1758,(R u121 Z2523 121),Z3575⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3658,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u65 Z847 65),(R Z4149 u56 56),(R u65 Z847 65),(R u65 Z847 65)⟩,Z1848,(R Z2592 u118 118)⟩,⟨⟨Z334,Z3875,Z334,Z334⟩,Z1032,(R u57 Z2080 57),Z2839⟩,⟨⟨Z492,Z3967,Z492,Z492⟩,(R Z1335 u94 94),Z2251,(R u60 (R (R Z3076 u28 28) u58 58) 60)⟩,⟨⟨Z676,Z4059,Z676,Z676⟩,(R u96 Z1582 96),Z2382,Z3338⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3721,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u84 Z891 84),(R u101 Z1889 101),Z2644⟩,⟨⟨Z410,Z3907,Z410,Z410⟩,Z1095,Z2145,(R u57 Z2920 57)⟩,⟨⟨Z538,Z4004,Z538,Z538⟩,Z1390,(R u37 Z2290 37),(R u121 Z3144 121)⟩,⟨⟨(R Z702 u94 94),Z4092,(R Z702 u94 94),(R Z702 u94 94)⟩,(R (R u96 (R (R Z1656 u88 88) u94 94) 96) u128 128),Z2434,Z3432⟩⟩,⟨⟨⟨(R u84 Z179 84),Z3778,(R u84 Z179 84),(R u84 Z179 84)⟩,Z917,(R u101 Z1935 101),(R u84 Z2689 84)⟩,⟨⟨Z450,Z3928,Z450,Z450⟩,(R u71 Z1171 71),Z2191,(R u121 Z2936 121)⟩,⟨⟨Z593,Z4023,Z593,Z593⟩,Z1470,Z2336,Z3211⟩,⟨⟨(R u71 Z742 71),(R Z4110 u56 56),(R u71 Z742 71),(R u71 Z742 71)⟩,Z1728,(R Z2485 u128 128),Z3495⟩⟩,⟨⟨⟨Z293,Z3824,Z293,Z293⟩,(R u84 Z1005 84),Z2048,Z2760⟩,⟨⟨Z476,Z3948,Z476,Z476⟩,(R u121 Z1270 121),Z2227,Z2999⟩,⟨⟨Z632,Z4041,Z632,Z632⟩,Z1509,Z2366,(R u64 (R u60 Z3276 60) 64)⟩,⟨⟨(R u96 Z798 96),Z4131,(R u96 Z798 96),(R u96 Z798 96)⟩,Z1765,Z2541,Z3589⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3666,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u65 Z856 65),(R Z4154 u56 56),(R u65 Z856 65),(R u65 Z856 65)⟩,Z1862,Z2604⟩,⟨⟨(R u7 Z341 7),Z3881,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1054,(R u121 Z2100 121),Z2850⟩,⟨⟨Z503,Z3971,Z503,Z503⟩,(R Z1339 u94 94),Z2258,(R u57 Z3112 57)⟩,⟨⟨Z680,Z4064,Z680,Z680⟩,(R u96 Z1586 96),Z2409,Z3352⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3745,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z897,(R u101 Z1895 101),(R u60 Z2649 60)⟩,⟨⟨(R u65 Z422 65),Z3915,(R u65 Z422 65),(R u65 Z422 65)⟩,Z1108,Z2159,(R u57 Z2924 57)⟩,⟨⟨Z545,Z4009,Z545,Z545⟩,(R u96 Z1421 96),(R u101 Z2304 101),(R u64 Z3160 64)⟩,⟨⟨(R u7 Z710 7),(R Z4096 u56 56),(R u7 Z710 7),(R u7 Z710 7)⟩,(R u37 (R u1 Z1672 1) 37),Z2462,Z3443⟩⟩,⟨⟨⟨Z185,Z3784,Z185,Z185⟩,(R Z938 u20 20),(R Z1957 u118 118),(R u37 Z2706 37)⟩,⟨⟨Z454,(R Z3932 u56 56),Z454,Z454⟩,(R Z1177 u88 88),Z2201,(R u121 Z2940 121)⟩,⟨⟨Z597,Z4027,Z597,Z597⟩,Z1490,Z2342,Z3251⟩,⟨⟨(R u71 Z749 71),Z4115,(R u71 Z749 71),(R u71 Z749 71)⟩,Z1734,(R u57 Z2490 57),Z3563⟩⟩,⟨⟨⟨(R u7 Z306 7),Z3840,(R u7 Z306 7),(R u7 Z306 7)⟩,(R u84 Z1016 84),Z2053,Z2772⟩,⟨⟨Z480,Z3952,Z480,Z480⟩,(R u121 Z1277 121),Z2232,(R u60 (R u57 Z3003 57) 60)⟩,⟨⟨Z644,Z4045,Z644,Z644⟩,Z1519,Z2370,Z3319⟩,⟨⟨Z802,Z4135,Z802,Z802⟩,Z1799,Z2553,Z3603⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3635,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u1 Z814 1),Z4141,(R u1 Z814 1),(R u1 Z814 1)⟩,Z1822,(R Z2566 u58 58)⟩,⟨⟨(R u71 Z320 71),Z3861,(R u71 Z320 71),(R u71 Z320 71)⟩,(R (R u84 Z1021 84) u88 88),Z2059,Z2819⟩,⟨⟨Z485,Z3958,Z485,Z485⟩,Z1305,(R u60 Z2237 60),(R u121 Z3036 121)⟩,⟨⟨Z657,Z4052,Z657,Z657⟩,Z1565,Z2375,Z3325⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3707,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z873,Z4161,Z873,Z873⟩,Z1870,Z2619⟩,⟨⟨(R u71 Z367 71),Z3898,(R u71 Z367 71),(R u71 Z367 71)⟩,(R Z1070 u69 69),Z2122,Z2891⟩,⟨⟨Z523,(R Z3976 u56 56),Z523,Z523⟩,(R Z1362 u28 28),(R Z2272 u124 124),(R u57 Z3124 57)⟩,⟨⟨Z689,Z4085,Z689,Z689⟩,Z1595,Z2418,Z3388⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3755,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u84 Z904 84),Z1905,Z2676⟩,⟨⟨Z436,Z3921,Z436,Z436⟩,(R (R (R Z1128 u88 88) u94 94) u118 118),Z2166,(R (R u57 Z2929 57) u58 58)⟩,⟨⟨(R Z569 u28 28),Z4015,(R Z569 u28 28),(R Z569 u28 28)⟩,(R u96 (R u84 Z1431 84) 96),(R u101 Z2316 101),(R Z3183 u58 58)⟩,⟨⟨(R u7 Z722 7),Z4103,(R u7 Z722 7),(R u7 Z722 7)⟩,(R u101 (R u65 Z1703 65) 101),Z2470,Z3469⟩⟩,⟨⟨⟨Z264,Z3792,Z264,Z264⟩,(R u84 Z948 84),(R u101 (R u71 Z1988 71) 101),(R u101 Z2738 101)⟩,⟨⟨Z460,Z3939,Z460,Z460⟩,(R u57 Z1245 57),Z2220,(R u121 Z2945 121)⟩,⟨⟨Z609,Z4033,Z609,Z609⟩,(R Z1497 u94 94),Z2353,(R Z3259 u128 128)⟩,⟨⟨Z771,Z4120,Z771,Z771⟩,Z1753,Z2511,Z3570⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3652,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u65 Z840 65),Z4146,(R u65 Z840 65),(R u65 Z840 65)⟩,Z1842,(R Z2589 u118 118)⟩,⟨⟨(R u71 Z330 71),Z3866,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1025,(R u57 Z2070 57),Z2834⟩,⟨⟨Z489,Z3963,Z489,Z489⟩,(R Z1313 u58 58),(R u60 Z2242 60),(R u121 Z3040 121)⟩,⟨⟨Z673,Z4056,Z673,Z673⟩,(R Z1577 u32 32),Z2379,Z3331⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3713,(R u65 Z68 65),(R u65 Z68 65)⟩,Z884,(R u37 Z1883 37),Z2641⟩,⟨⟨(R u1 Z389 1),Z3904,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1076,(R Z2140 u58 58),(R (R (R Z2909 u88 88) u118 118) u128 128)⟩,⟨⟨Z531,Z4000,Z531,Z531⟩,(R Z1366 u28 28),Z2276,(R u121 Z3138 121)⟩,⟨⟨(R Z699 u94 94),Z4089,(R Z699 u94 94),(R Z699 u94 94)⟩,(R u96 Z1638 96),Z2427,Z3422⟩⟩,⟨⟨⟨Z159,Z3769,Z159,Z159⟩,Z909,Z1931,(R u84 Z2683 84)⟩,⟨⟨Z444,Z3925,Z444,Z444⟩,(R u7 Z1149 7),Z2170,(R u121 Z2933 121)⟩,⟨⟨Z573,Z4020,Z573,Z573⟩,Z1447,Z2330,(R (R (R Z3208 u94 94) u118 118) u128 128)⟩,⟨⟨(R u71 Z736 71),Z4107,(R u71 Z736 71),(R u71 Z736 71)⟩,Z1724,Z2479,Z3486⟩⟩,⟨⟨⟨Z288,Z3820,Z288,Z288⟩,(R u84 Z998 84),Z2011,(R u101 Z2746 101)⟩,⟨⟨Z470,Z3944,Z470,Z470⟩,(R u57 Z1254 57),Z2224,(R u121 Z2980 121)⟩,⟨⟨Z628,Z4038,Z628,Z628⟩,Z1506,Z2361,(R u64 (R u60 Z3265 60) 64)⟩,⟨⟨(R u96 Z794 96),Z4128,(R u96 Z794 96),(R u96 Z794 96)⟩,Z1760,(R u121 Z2525 121),Z3577⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3661,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u65 Z849 65),Z4151,(R u65 Z849 65),(R u65 Z849 65)⟩,Z1853,(R Z2593 u118 118)⟩,⟨⟨(R u7 Z335 7),Z3876,(R u7 Z335 7),(R u7 Z335 7)⟩,Z1050,Z2086,Z2841⟩,⟨⟨Z493,Z3968,Z493,Z493⟩,(R Z1336 u94 94),Z2253,Z3105⟩,⟨⟨Z677,Z4060,Z677,Z677⟩,(R u96 Z1583 96),Z2404,Z3339⟩⟩,⟨⟨⟨Z88,Z3722,Z88,Z88⟩,(R u84 Z892 84),(R u101 Z1890 101),Z2645⟩,⟨⟨(R u65 Z415 65),Z3908,(R u65 Z415 65),(R u65 Z415 65)⟩,Z1096,Z2152,(R u57 Z2921 57)⟩,⟨⟨Z540,Z4005,Z540,Z540⟩,Z1391,(R u37 Z2291 37),(R u121 Z3149 121)⟩,⟨⟨(R Z703 u94 94),Z4093,(R Z703 u94 94),(R Z703 u94 94)⟩,(R (R u96 (R Z1657 u88 88) 96) u128 128),Z2435,Z3433⟩⟩,⟨⟨⟨(R u84 Z181 84),Z3780,(R u84 Z181 84),(R u84 Z181 84)⟩,Z928,(R u101 Z1936 101),(R u84 Z2692 84)⟩,⟨⟨Z451,Z3929,Z451,Z451⟩,(R u71 Z1172 71),Z2193,(R u121 Z2937 121)⟩,⟨⟨Z594,Z4024,Z594,Z594⟩,Z1472,Z2339,(R u64 Z3221 64)⟩,⟨⟨(R u71 Z745 71),Z4112,(R u71 Z745 71),(R u71 Z745 71)⟩,Z1729,(R Z2486 u128 128),Z3500⟩⟩,⟨⟨⟨(R Z295 u69 69),Z3830,(R Z295 u69 69),(R Z295 u69 69)⟩,(R u84 Z1010 84),Z2049,Z2762⟩,⟨⟨Z477,Z3949,Z477,Z477⟩,(R u121 Z1271 121),(R u60 Z2229 60),(R u60 (R u57 Z3000 57) 60)⟩,⟨⟨Z635,Z4042,Z635,Z635⟩,Z1510,Z2367,(R u64 (R (R Z3288 u32 32) u56 56) 64)⟩,⟨⟨Z799,Z4132,Z799,Z799⟩,Z1773,Z2544,Z3591⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3670,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z859,Z4156,Z859,Z859⟩,Z1865,Z2610⟩,⟨⟨(R u71 Z361 71),Z3890,(R u71 Z361 71),(R u71 Z361 71)⟩,Z1056,(R u121 Z2102 121),Z2855⟩,⟨⟨Z509,Z3972,Z509,Z509⟩,(R Z1340 u94 94),Z2260,(R u57 Z3116 57)⟩,⟨⟨Z682,Z4079,Z682,Z682⟩,(R u96 Z1588 96),Z2411,Z3382⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3746,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z899,(R u101 Z1898 101),Z2650⟩,⟨⟨(R u65 Z424 65),Z3916,(R u65 Z424 65),(R u65 Z424 65)⟩,(R (R Z1123 u88 88) u94 94),Z2161,(R u57 Z2925 57)⟩,⟨⟨Z546,Z4010,Z546,Z546⟩,(R u84 Z1422 84),(R u101 Z2307 101),(R u64 Z3162 64)⟩,⟨⟨(R u7 Z713 7),Z4099,(R u7 Z713 7),(R u7 Z713 7)⟩,(R u37 (R u1 Z1677 1) 37),Z2463,Z3445⟩⟩,⟨⟨⟨(R u84 Z186 84),Z3786,(R u84 Z186 84),(R u84 Z186 84)⟩,(R Z940 u20 20),(R u37 (R u7 Z1962 7) 37),(R u37 Z2708 37)⟩,⟨⟨Z455,Z3935,Z455,Z455⟩,Z1235,Z2202,(R u121 Z2941 121)⟩,⟨⟨Z598,Z4028,Z598,Z598⟩,Z1493,Z2344,Z3255⟩,⟨⟨(R u71 Z751 71),Z4116,(R u71 Z751 71),(R u71 Z751 71)⟩,Z1735,(R u57 Z2493 57),Z3564⟩⟩,⟨⟨⟨(R u7 Z315 7),Z3854,(R u7 Z315 7),(R u7 Z315 7)⟩,(R (R u84 Z1017 84) u88 88),Z2054,Z2773⟩,⟨⟨Z481,Z3953,Z481,Z481⟩,(R u121 Z1279 121),(R u60 Z2233 60),(R u57 Z3012 57)⟩,⟨⟨(R Z646 u69 69),(R Z4046 u56 56),(R Z646 u69 69),(R Z646 u69 69)⟩,Z1520,Z2371,Z3320⟩,⟨⟨(R u96 Z803 96),(R Z4136 u56 56),(R u96 Z803 96),(R u96 Z803 96)⟩,Z1813,Z2560,Z3610⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3644,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u1 Z821 1),Z4142,(R u1 Z821 1),(R u1 Z821 1)⟩,Z1828,(R Z2567 u58 58)⟩,⟨⟨(R u71 Z321 71),Z3862,(R u71 Z321 71),(R u71 Z321 71)⟩,(R (R u84 Z1022 84) u88 88),Z2060,(R Z2829 u56 56)⟩,⟨⟨Z486,Z3959,Z486,Z486⟩,(R (R Z1310 u28 28) u58 58),Z2238,(R u121 Z3037 121)⟩,⟨⟨Z659,Z4053,Z659,Z659⟩,Z1566,Z2376,Z3326⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3708,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z881,(R Z4163 u56 56),Z881,Z881⟩,(R u37 Z1873 37),Z2632⟩,⟨⟨(R u71 Z369 71),Z3901,(R u71 Z369 71),(R u71 Z369 71)⟩,(R Z1072 u69 69),Z2126,(R (R Z2906 u118 118) u128 128)⟩,⟨⟨Z525,Z3978,Z525,Z525⟩,(R Z1363 u28 28),(R Z2273 u124 124),(R u121 Z3132 121)⟩,⟨⟨Z691,Z4086,Z691,Z691⟩,Z1597,Z2420,Z3390⟩⟩,⟨⟨⟨Z141,Z3756,Z141,Z141⟩,(R u84 Z905 84),(R u37 Z1910 37),(R u84 Z2677 84)⟩,⟨⟨Z440,Z3922,Z440,Z440⟩,(R u7 Z1141 7),Z2167,(R u121 Z2930 121)⟩,⟨⟨(R Z570 u28 28),Z4016,(R Z570 u28 28),(R Z570 u28 28)⟩,(R u96 Z1432 96),(R u101 Z2317 101),(R (R Z3205 u118 118) u128 128)⟩,⟨⟨(R u7 Z723 7),Z4104,(R u7 Z723 7),(R u7 Z723 7)⟩,(R u101 (R u65 Z1704 65) 101),Z2472,Z3471⟩⟩,⟨⟨⟨Z267,Z3801,Z267,Z267⟩,(R u84 Z950 84),(R u101 (R u71 Z1997 71) 101),(R u101 Z2740 101)⟩,⟨⟨Z462,Z3941,Z462,Z462⟩,(R u57 Z1248 57),Z2221,(R u121 Z2977 121)⟩,⟨⟨(R Z621 u5 5),Z4034,(R Z621 u5 5),(R Z621 u5 5)⟩,(R Z1498 u94 94),Z2356,(R Z3260 u128 128)⟩,⟨⟨(R Z782 u32 32),Z4122,(R Z782 u32 32),(R Z782 u32 32)⟩,Z1754,(R u121 Z2516 121),Z3572⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3653,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u65 Z843 65),Z4147,(R u65 Z843 65),(R u65 Z843 65)⟩,Z1843,(R Z2590 u118 118)⟩,⟨⟨(R u71 Z331 71),Z3868,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1027,(R u57 Z2074 57),Z2836⟩,⟨⟨Z490,Z3964,Z490,Z490⟩,(R (R Z1314 u28 28) u58 58),(R u60 Z2243 60),(R u121 Z3041 121)⟩,⟨⟨Z674,Z4057,Z674,Z674⟩,(R u96 Z1580 96),Z2380,Z3333⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3715,(R u65 Z69 65),(R u65 Z69 65)⟩,(R Z885 u20 20),(R u37 Z1885 37),Z2642⟩,⟨⟨(R u1 Z392 1),Z3905,(R u1 Z392 1),(R u1 Z392 1)⟩,Z1083,(R Z2141 u58 58),(R (R Z2910 u88 88) u128 128)⟩,⟨⟨Z532,Z4001,Z532,Z532⟩,Z1388,(R u37 Z2278 37),(R u121 Z3142 121)⟩,⟨⟨Z700,Z4090,Z700,Z700⟩,(R (R u96 (R (R Z1654 u88 88) u94 94) 96) u128 128),Z2430,Z3425⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3775,(R Z162 u20 20),(R Z162 u20 20)⟩,Z910,(R u101 Z1932 101),Z2685⟩,⟨⟨Z446,Z3926,Z446,Z446⟩,(R u71 Z1167 71),Z2183,(R u121 Z2934 121)⟩,⟨⟨Z583,Z4021,Z583,Z583⟩,Z1468,Z2333,(R (R Z3209 u94 94) u118 118)⟩,⟨⟨(R u71 Z739 71),Z4108,(R u71 Z739 71),(R u71 Z739 71)⟩,Z1726,(R Z2482 u128 128),Z3488⟩⟩,⟨⟨⟨Z289,Z3821,Z289,Z289⟩,(R u84 Z1000 84),Z2022,(R Z2748 u118 118)⟩,⟨⟨Z472,Z3946,Z472,Z472⟩,(R u121 Z1265 121),Z2225,(R u121 Z2981 121)⟩,⟨⟨Z629,Z4039,Z629,Z629⟩,Z1507,Z2362,(R u64 Z3267 64)⟩,⟨⟨Z795,Z4129,Z795,Z795⟩,Z1761,(R u121 Z2529 121),Z3578⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3663,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u65 Z851 65),Z4152,(R u65 Z851 65),(R u65 Z851 65)⟩,Z1857,Z2594⟩,⟨⟨(R u7 Z339 7),Z3879,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1051,(R u121 Z2093 121),Z2843⟩,⟨⟨Z496,Z3969,Z496,Z496⟩,(R Z1337 u94 94),Z2254,(R u57 Z3106 57)⟩,⟨⟨Z678,(R Z4061 u56 56),Z678,Z678⟩,(R u96 Z1584 96),Z2406,Z3341⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3724,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u84 Z894 84),(R u101 Z1891 101),Z2646⟩,⟨⟨(R u65 Z418 65),Z3913,(R u65 Z418 65),(R u65 Z418 65)⟩,Z1100,Z2156,(R u57 Z2922 57)⟩,⟨⟨Z541,Z4007,Z541,Z541⟩,Z1392,(R u37 Z2294 37),(R u121 Z3150 121)⟩,⟨⟨(R Z704 u94 94),Z4094,(R Z704 u94 94),(R Z704 u94 94)⟩,(R (R u96 (R (R Z1658 u88 88) u94 94) 96) u128 128),Z2439,Z3437⟩⟩,⟨⟨⟨(R u84 Z183 84),Z3782,(R u84 Z183 84),(R u84 Z183 84)⟩,Z932,(R u101 Z1938 101),Z2700⟩,⟨⟨Z452,Z3930,Z452,Z452⟩,(R u71 Z1174 71),Z2194,(R u121 Z2938 121)⟩,⟨⟨Z595,Z4025,Z595,Z595⟩,Z1473,Z2340,Z3231⟩,⟨⟨(R u71 Z746 71),Z4113,(R u71 Z746 71),(R u71 Z746 71)⟩,Z1730,(R Z2487 u128 128),Z3505⟩⟩,⟨⟨⟨(R Z296 u69 69),Z3833,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u84 Z1011 84),Z2050,Z2770⟩,⟨⟨Z478,Z3950,Z478,Z478⟩,(R u121 Z1274 121),Z2230,(R u60 (R u57 Z3001 57) 60)⟩,⟨⟨Z637,Z4043,Z637,Z637⟩,Z1517,Z2368,Z3317⟩,⟨⟨(R u96 Z800 96),Z4133,(R u96 Z800 96),(R u96 Z800 96)⟩,Z1787,Z2545,Z3593⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3674,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z864,Z4157,Z864,Z864⟩,Z1867,Z2615⟩,⟨⟨(R u71 Z362 71),Z3895,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1058,(R u121 Z2106 121),Z2856⟩,⟨⟨Z512,Z3973,Z512,Z512⟩,Z1341,Z2262,(R u57 Z3117 57)⟩,⟨⟨Z683,Z4080,Z683,Z683⟩,(R u96 Z1589 96),Z2412,Z3384⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3752,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u84 Z901 84),(R u101 Z1899 101),(R u60 Z2655 60)⟩,⟨⟨(R u65 Z427 65),Z3917,(R u65 Z427 65),(R u65 Z427 65)⟩,(R (R (R Z1124 u88 88) u94 94) u118 118),Z2162,(R u57 Z2926 57)⟩,⟨⟨Z547,Z4011,Z547,Z547⟩,(R u96 (R u84 Z1425 84) 96),(R u101 Z2310 101),Z3166⟩,⟨⟨(R u7 Z714 7),Z4100,(R u7 Z714 7),(R u7 Z714 7)⟩,(R u37 (R u1 Z1678 1) 37),Z2465,Z3446⟩⟩,⟨⟨⟨(R u84 Z187 84),Z3787,(R u84 Z187 84),(R u84 Z187 84)⟩,(R u84 Z944 84),(R u37 (R u7 Z1971 7) 37),(R u37 Z2712 37)⟩,⟨⟨Z456,Z3936,Z456,Z456⟩,(R u57 Z1239 57),Z2217,(R u121 Z2942 121)⟩,⟨⟨Z599,Z4029,Z599,Z599⟩,(R Z1494 u94 94),Z2346,Z3256⟩,⟨⟨Z758,Z4117,Z758,Z758⟩,Z1749,(R u57 Z2497 57),Z3566⟩⟩,⟨⟨⟨(R u7 Z316 7),Z3858,(R u7 Z316 7),(R u7 Z316 7)⟩,(R (R u84 Z1018 84) u88 88),Z2055,(R Z2776 u56 56)⟩,⟨⟨Z482,Z3954,Z482,Z482⟩,(R u121 Z1280 121),Z2234,(R u57 Z3013 57)⟩,⟨⟨(R Z647 u69 69),Z4048,(R Z647 u69 69),(R Z647 u69 69)⟩,(R Z1524 u32 32),Z2372,Z3321⟩,⟨⟨(R u96 Z804 96),Z4138,(R u96 Z804 96),(R u96 Z804 96)⟩,Z1814,(R Z2562 u58 58),Z3620⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
