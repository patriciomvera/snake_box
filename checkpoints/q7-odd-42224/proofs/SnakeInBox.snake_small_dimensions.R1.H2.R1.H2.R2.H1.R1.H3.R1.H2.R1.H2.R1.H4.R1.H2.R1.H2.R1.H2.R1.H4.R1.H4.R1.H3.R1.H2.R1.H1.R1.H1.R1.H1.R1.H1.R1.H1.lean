import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s1925586 : Store4 := (node (node (node (node (node (lf 155653) (lf 35737416622121) (lf 1585320401323032608) (lf 17046929436)) (node (lf 10403111059) (lf 35738222026805) (lf 139104127639781) (lf 131953878499386)) (node (lf 121508719730843) (lf 125908377247941) (lf 1139548161054572732) (lf 2080982)) (node (lf 1026913085091496068) (lf 122610110881991) (lf 3285391) (lf 1026913085091496068))) (node (node (lf 10000343173) (lf 106114751733905) (lf 15504007331) (lf 131952670539816)) (node (lf 86321931657349) (lf 139100906021021) (lf 132507192090855) (lf 1695939)) (node (lf 14966595743) (lf 1794255) (lf 3350935) (lf 14966595743)) (node (lf 101716705222823) (lf 6241869851) (lf 11543830572) (lf 101716705222823))) (node (node (lf 79791760605864921497911300) (lf 1387141674136010772) (lf 130857387704518) (lf 17047060524)) (node (lf 118209782210711) (lf 140200686117047) (lf 132506990543024) (lf 1753160)) (node (lf 106113677910169) (lf 663631) (lf 3195163) (lf 106113677910169)) (node (lf 1053944579064430763) (lf 139103322218715) (lf 16912539772) (lf 1053944579064430763))) (node (node (lf 1433745) (lf 105565532782744) (lf 16846266603) (lf 1753270)) (node (lf 7969822190145161560200) (lf 1441187618913386528) (lf 17114833147) (lf 16107823216)) (node (lf 8338730055520019054755) (lf 14430134419) (lf 3547567) (lf 8338730055520019054755)) (node (lf 8707655931444491223180) (lf 9298167940976811344028) (lf 17046896664) (lf 8707655931444491223180)))) (node (node (node (lf 1335429) (lf 97318524526761) (lf 123709890961617) (lf 102265856147496)) (node (lf 1220629) (lf 33539064504349) (lf 132507057823949) (lf 12885491776)) (node (lf 121506572181645) (lf 954875284410613892) (lf 140204578824383) (lf 138553498501216)) (node (lf 127004935774371) (lf 118211661586583) (lf 3219847) (lf 127004935774371))) (node (node (lf 13221666949) (lf 8855234388183685070992) (lf 7315693637) (lf 102266124582956)) (node (lf 702645114753925252) (lf 864795044787617948) (lf 132507192058031) (lf 15301640259)) (node (lf 8191210140627843104918) (lf 1053962173398220994) (lf 3547567) (lf 8191210140627843104918)) (node (lf 792726454291169416) (lf 14967070875) (lf 12886007872) (lf 792726454291169416))) (node (node (lf 92919001391241) (lf 7010591510958326464662) (lf 1071983720075411622) (lf 15301640244)) (node (lf 13745439023113) (lf 105015911309471) (lf 2007219) (lf 16107044936)) (node (lf 123705863938201) (lf 1827023) (lf 3424565) (lf 123705863938201)) (node (lf 97318390292645) (lf 139103053766813) (lf 94568200896536) (lf 97318390292645))) (node (node (lf 14026940557) (lf 1414164371881811994) (lf 15772442795) (lf 16107618416)) (node (lf 102814874558611) (lf 869299194305118368) (lf 17114816747) (lf 14363033684)) (node (lf 29140078370853) (lf 186923151433748) (lf 3244363) (lf 29140078370853)) (node (lf 3288719403) (lf 123710025195735) (lf 102265050841116) (lf 3288719403)))) (node (node (node (lf 1335443) (lf 132503030849705) (lf 1013431976714764448) (lf 11274879016)) (node (lf 46731190542357) (lf 68723839311925) (lf 132507057627309) (lf 123158187999296)) (node (lf 8117288054694580748428) (lf 5436416069) (lf 140204511707326) (lf 138553766936676)) (node (lf 127005875298467) (lf 972895731106496662) (lf 3441021) (lf 127005875298467))) (node (node (lf 188423) (lf 12282388643) (lf 1099008066820260004) (lf 13892943916)) (node (lf 1252017190627065862) (lf 35738356244511) (lf 8855513644349823500462) (lf 16107044931)) (node (lf 35736342732825) (lf 14832771277) (lf 3260687) (lf 35736342732825)) (node (lf 1400875) (lf 68725718605909) (lf 1695879) (lf 1400875))) (node (node (lf 95118293082253) (lf 855785096552431766) (lf 827465) (lf 12483739706)) (node (lf 1261025489527668744) (lf 140200551833775) (lf 1859795) (lf 1753167)) (node (lf 106113677861009) (lf 123709085556881) (lf 3440955) (lf 106113677861009)) (node (lf 95119232770189) (lf 139103322218701) (lf 13087473688) (lf 95119232770189))) (node (node (lf 11879587985) (lf 138001528610971) (lf 68726792478765) (lf 13087752250)) (node (lf 837756402579759250) (lf 565315) (lf 16846119099) (lf 131955623329876)) (node (lf 125905424130211) (lf 134705007206549) (lf 3424597) (lf 125905424130211)) (node (lf 12819243183) (lf 140202699612375) (lf 13892812828) (lf 12819243183)))) (node (node (node (lf 2483101701) (lf 132503030833321) (lf 15504023779) (lf 14362673192)) (node (lf 46732801122309) (lf 106115557187757) (lf 139104127393965) (lf 138551351017536)) (node (lf 2214846491) (lf 1695949) (lf 1148555359906676926) (lf 2080998)) (node (lf 1384489) (lf 119311441764505) (lf 10201653272) (lf 1384489))) (node (node (lf 1630343) (lf 837769598262853778) (lf 1099008066820014244) (lf 125355869110316)) (node (lf 100615985504407) (lf 106115691405471) (lf 132507124990128) (lf 2080963)) (node (lf 53330676293649) (lf 13758931085) (lf 3277079) (lf 53330676293649)) (node (lf 129205167038635) (lf 68725987057693) (lf 15301927012) (lf 129205167038635))) (node (node (lf 112711552966797) (lf 101717107875993) (lf 925737) (lf 1491016)) (node (lf 7969714099905612644488) (lf 1581121) (lf 16980549861) (lf 15302516836)) (node (lf 11208532131) (lf 14430150867) (lf 3408193) (lf 11208532131)) (node (lf 97318390243469) (lf 121510330736797) (lf 125354526933016) (lf 97318390243469))) (node (node (lf 1204243) (lf 9224227824150619963546) (lf 110016382146554406048989228) (lf 14362820666)) (node (lf 121506840682651) (lf 1859779) (lf 208915598639164) (lf 15302574180)) (node (lf 125905424130181) (lf 9002984002601856041108) (lf 3408225) (lf 125905424130181)) (node (lf 12819226791) (lf 1843297) (lf 125354795368476) (lf 12819226791))))) (node (node (node (node (lf 9518817198302440767492) (lf 35737416605737) (lf 123710025212121) (lf 94569274638376)) (node (lf 12013723795) (lf 35738222026797) (lf 130307900350637) (lf 138550948364346)) (node (lf 103914654638229) (lf 117111747289221) (lf 1139548160517701820) (lf 125359358771296)) (node (lf 1026915284114751620) (lf 122610110881943) (lf 3252619) (lf 1026915284114751620))) (node (node (lf 11074084997) (lf 132504104607913) (lf 15772442787) (lf 138549740404776)) (node (lf 117108525703317) (lf 106115557073053) (lf 140203907735787) (lf 14228676692)) (node (lf 10671579287) (lf 1925327) (lf 3416479) (lf 10671579287)) (node (lf 97318121824393) (lf 14967087323) (lf 1490951) (lf 97318121824393))) (node (node (lf 84122371432581) (lf 1387141674136010772) (lf 130857387704486) (lf 1490996)) (node (lf 6715326495144419672198) (lf 140200686117039) (lf 2056437) (lf 15033172040)) (node (lf 123708011454623) (lf 778319) (lf 3326235) (lf 123708011454623)) (node (lf 1053944579064422562) (lf 123709890977949) (lf 2080775) (lf 1053944579064422562))) (node (node (lf 927837191354318982) (lf 1531963) (lf 15906726059) (lf 15033876576)) (node (lf 1269787) (lf 106115288670369) (lf 16980599019) (lf 16913129596)) (node (lf 1351717) (lf 14698569875) (lf 3178821) (lf 1351717)) (node (lf 8707709976289488486540) (lf 9298154428528259072156) (lf 92369446043676) (lf 8707709976289488486540)))) (node (node (node (lf 1597573) (lf 106114751783085) (lf 123709890896033) (lf 105564391079976)) (node (lf 29138736029715) (lf 68723570860085) (lf 132507057823917) (lf 13893107776)) (node (lf 121508719730837) (lf 1026932878448541828) (lf 140204578693311) (lf 17047486560)) (node (lf 100617059377319) (lf 122609976533143) (lf 3375485) (lf 100617059377319))) (node (node (lf 13221798021) (lf 8855301943827497320592) (lf 7315693605) (lf 105564659515436)) (node (lf 954846693886673028) (lf 1135011022429847708) (lf 140203907735727) (lf 15302418532)) (node (lf 1318945) (lf 6241755205) (lf 3178761) (lf 1318945)) (node (lf 828755251310133384) (lf 9224371956933029675162) (lf 1597575) (lf 828755251310133384))) (node (node (lf 684626317392527492) (lf 855785096552530086) (lf 925797) (lf 1884212)) (node (lf 18143619768329) (lf 140200551866551) (lf 2056419) (lf 16912449608)) (node (lf 106113677893777) (lf 1958095) (lf 3506485) (lf 106113677893777)) (node (lf 97318390292621) (lf 123709890928845) (lf 12215058456) (lf 97318390292621))) (node (node (lf 10805715081) (lf 1414163272302936090) (lf 16846250155) (lf 16912924796)) (node (lf 120407060603027) (lf 869299194305052832) (lf 17114816731) (lf 123159530176596)) (node (lf 55528894308389) (lf 186922681532436) (lf 3293515) (lf 55528894308389)) (node (lf 4228259887) (lf 140202833862875) (lf 105563585773596) (lf 4228259887)))) (node (node (node (lf 1597587) (lf 132504104607919) (lf 1013431976714698912) (lf 11274936360)) (node (lf 29138736029701) (lf 33538661785629) (lf 139104127590605) (lf 125357211287616)) (node (lf 8117414157133615939732) (lf 4899512329) (lf 140204511576254) (lf 17047519332)) (node (lf 127005875364007) (lf 999917878962077846) (lf 3506557) (lf 127005875364007))) (node (node (lf 1122439) (lf 12282388627) (lf 1062975421309026468) (lf 116559775957036)) (node (lf 87421443301523) (lf 1432179320012783646) (lf 9372026984762365821102) (lf 16107724912)) (node (lf 53328528777241) (lf 15906513101) (lf 3326223) (lf 53328528777241)) (node (lf 102816082665643) (lf 53332555767885) (lf 14228185172) (lf 102816082665643))) (node (node (lf 112710479126669) (lf 855784546461073558) (lf 827433) (lf 12886392896)) (node (lf 101715631349911) (lf 140200551833759) (lf 1859763) (lf 1753295)) (node (lf 123708011454617) (lf 132506252353681) (lf 3277119) (lf 123708011454617)) (node (lf 130303739125925) (lf 123709890863261) (lf 10201137176) (lf 130303739125925))) (node (node (lf 14027071633) (lf 7010609527555859234970) (lf 68727060930661) (lf 12482838586)) (node (lf 981871590655615122) (lf 1614019) (lf 2072701) (lf 138552693194836)) (node (lf 125905692565667) (lf 9003002018649834406084) (lf 3490133) (lf 125905692565667)) (node (lf 16040468655) (lf 140202699579551) (lf 116558702215196) (lf 16040468655)))) (node (node (node (lf 4630585349) (lf 106114751766673) (lf 15772459235) (lf 123156577386536)) (node (lf 86321931657363) (lf 106115557187741) (lf 8855504637150434525356) (lf 17047224384)) (node (lf 4228112407) (lf 1679555) (lf 3195139) (lf 138554572243056)) (node (lf 3288670245) (lf 123709622509721) (lf 10470088732) (lf 3288670245))) (node (node (lf 22541666164741) (lf 169328817643556) (lf 131407143526599) (lf 15436447788)) (node (lf 118208171548823) (lf 140200686117051) (lf 1085498367919390896) (lf 647240)) (node (lf 88521357631641) (lf 15906611405) (lf 3408153) (lf 88521357631641)) (node (lf 129205167022243) (lf 68725718556749) (lf 1884167) (lf 129205167022243))) (node (node (lf 9961593105864873607174) (lf 106115288604825) (lf 598057) (lf 1491023)) (node (lf 7969822190145161576596) (lf 35738356162593) (lf 16980549845) (lf 1884239)) (node (lf 11476967587) (lf 14698586323) (lf 3440961) (lf 11476967587)) (node (lf 130303739076749) (lf 139103053717661) (lf 15436283928) (lf 130303739076749))) (node (node (lf 1812127763) (lf 9224218816401005428890) (lf 132507057873125) (lf 123157785346106)) (node (lf 86322065875085) (lf 1613893) (lf 1711436585126035516) (lf 1884374)) (node (lf 125905692565637) (lf 9003002017000365523092) (lf 3490145) (lf 125905692565637)) (node (lf 16040452263) (lf 1585320401457348688) (lf 15436316700) (lf 16040452263))))) (node (node (node (node (lf 1106053) (lf 62126769446957) (lf 123710025212113) (lf 11274715176)) (node (lf 12013756563) (lf 68723839311931) (lf 139104127639725) (lf 17047175226)) (node (lf 121506840682645) (lf 125907840311429) (lf 9335178535360133824700) (lf 15436873824)) (node (lf 1026915284316102788) (lf 119311441649815) (lf 3449251) (lf 1026915284316102788))) (node (node (lf 13221568645) (lf 132503030800529) (lf 8634112179769926238370) (lf 17047027752)) (node (lf 117108257235077) (lf 139101174472877) (lf 132507192090799) (lf 1753283)) (node (lf 12819095707) (lf 1794243) (lf 3449251) (lf 12819095707)) (node (lf 6789194545579406164104) (lf 16846135515) (lf 1491079) (lf 6789194545579406164104))) (node (node (lf 92918464454789) (lf 105015777091735) (lf 127008761233574) (lf 12885426228)) (node (lf 7895918115861830975622) (lf 140200686117023) (lf 2007267) (lf 15301640264)) (node (lf 88521223381137) (lf 1712335) (lf 3375413) (lf 88521223381137)) (node (lf 1417261) (lf 139103053766869) (lf 2080903) (lf 1417261))) (node (node (lf 1187857) (lf 11584834534455803985946) (lf 16846282987) (lf 15302312036)) (node (lf 10404368998033204142098) (lf 7121298999747529801888) (lf 16980599003) (lf 2080847)) (node (lf 29139809902627) (lf 1744981) (lf 3342661) (lf 29139809902627)) (node (lf 8707709974640019669132) (lf 9298167940976408625308) (lf 94568469331996) (lf 8707709974640019669132)))) (node (node (node (lf 1204359) (lf 132503030849709) (lf 1013431976714764496) (lf 11274838056)) (node (lf 46732801122323) (lf 35738221977645) (lf 139104396091597) (lf 116561118134336)) (node (lf 121508719730829) (lf 963883583311200390) (lf 140203773386943) (lf 15436906596)) (node (lf 127005338443943) (lf 999917878962176198) (lf 3391869) (lf 127005338443943))) (node (node (lf 7231862348606289805445) (lf 8855301943827497287824) (lf 6778560549) (lf 13087637548)) (node (lf 954848892909928580) (lf 1564735) (lf 140203773485287) (lf 1884227)) (node (lf 35736342749209) (lf 7315628109) (lf 3162383) (lf 35736342749209)) (node (lf 828759099802173576) (lf 1810525) (lf 589831) (lf 828759099802173576))) (node (node (lf 86321394720901) (lf 855785096552530070) (lf 7584129097) (lf 16107044916)) (node (lf 1261025489527685140) (lf 140200551866543) (lf 2056403) (lf 2080840)) (node (lf 123705863938193) (lf 1712209) (lf 3522869) (lf 123705863938193)) (node (lf 130304007577771) (lf 139103322218709) (lf 102264782405656) (lf 130304007577771))) (node (node (lf 11879456905) (lf 105016045559987) (lf 9224444023324234498218) (lf 2080950)) (node (lf 120409073885339) (lf 869299194036617376) (lf 17114816699) (lf 125358553464916)) (node (lf 55528894341157) (lf 1531274456545656852) (lf 3342667) (lf 55528894341157)) (node (lf 11879702699) (lf 140202833862871) (lf 13087506460) (lf 11879702699)))) (node (node (node (lf 1597603) (lf 106114751766697) (lf 1013431976446263456) (lf 13892911144)) (node (lf 46732801155093) (lf 68723570810925) (lf 139104127590573) (lf 15436611648)) (node (lf 8117414157133615939724) (lf 5436416009) (lf 1148555359906676926) (lf 16108011632)) (node (lf 6715398561535624495238) (lf 999917328870719638) (lf 3539325) (lf 6715398561535624495238))) (node (node (lf 1237127) (lf 12550824099) (lf 1099004218327990436) (lf 14362705964)) (node (lf 100615582834835) (lf 106115691405495) (lf 1974385) (lf 16913031292)) (node (lf 35736342700049) (lf 14832738501) (lf 3211543) (lf 35736342700049)) (node (lf 129204361732267) (lf 68725987057749) (lf 1753223) (lf 129204361732267))) (node (node (lf 95118293049477) (lf 106115288719529) (lf 6778593321) (lf 1491011)) (node (lf 119309428007061) (lf 9371810785588751483038) (lf 1728691) (lf 15033172047)) (node (lf 123708011454609) (lf 1008921229322190992) (lf 3350935) (lf 123708011454609)) (node (lf 130303739125901) (lf 139103322218653) (lf 13892780056) (lf 130303739125901))) (node (node (lf 14027202705) (lf 9224227824150620029098) (lf 68727060930605) (lf 13893058618)) (node (lf 981886983952621714) (lf 1630403) (lf 208915598770268) (lf 17047388244)) (node (lf 95119098552453) (lf 8117540287063797563540) (lf 3539285) (lf 95119098552453)) (node (lf 12819226795) (lf 8265145767599913156766) (lf 14362574876) (lf 12819226795)))) (node (node (node (lf 2483200005) (lf 132504104607917) (lf 15369789603) (lf 125355600674856)) (node (lf 117108257235091) (lf 103916399599773) (lf 9298240007368015970476) (lf 589891)) (node (lf 10805829783) (lf 1794253) (lf 3227907) (lf 17047617648)) (node (lf 2751766537) (lf 123159866687700) (lf 11274616839) (lf 2751766537))) (node (node (lf 40133852274697) (lf 169328817643540) (lf 127008828350631) (lf 131952938975276)) (node (lf 118209782161559) (lf 106115691372719) (lf 1085498367919390896) (lf 1695816)) (node (lf 106113677910173) (lf 14832738445) (lf 3490073) (lf 106113677910173)) (node (lf 837765199746654370) (lf 68725718556701) (lf 1884295) (lf 837765199746654370))) (node (node (lf 1187975) (lf 105565532897432) (lf 7315742763) (lf 1695926)) (node (lf 7969822186296669536392) (lf 1441187619047702576) (lf 16443547861) (lf 1884367)) (node (lf 12013838499) (lf 14295916691) (lf 3506497) (lf 12013838499)) (node (lf 6936768500368374268044) (lf 139103053652125) (lf 131951596797976) (lf 6936768500368374268044))) (node (node (lf 10134659219) (lf 9224227823600260169882) (lf 139104396091627) (lf 125356808634426)) (node (lf 121506572230805) (lf 55531042054213) (lf 1139548161054703836) (lf 16107880560)) (node (lf 774711505958748292) (lf 9003002018649834291348) (lf 3514795) (lf 774711505958748292)) (node (lf 16040583343) (lf 1585320401457348640) (lf 131951865233436) (lf 16040583343))))) (node (node (node (node (lf 1204357) (lf 62126769446929) (lf 123710025212065) (lf 12215189544)) (node (lf 7748434236364146507923) (lf 33539064504365) (lf 139104396091621) (lf 13087801408)) (node (lf 121508719763613) (lf 125908377182341) (lf 1139544861982818492) (lf 131956428636256)) (node (lf 100616656707747) (lf 122609976631495) (lf 3187075) (lf 100616656707747))) (node (node (lf 11074183301) (lf 132504104607889) (lf 1876069) (lf 12215222316)) (node (lf 117108525670533) (lf 139101174472861) (lf 140203907735783) (lf 15033983072)) (node (lf 14966841503) (lf 1925339) (lf 3514795) (lf 14966841503)) (node (lf 828759099802173604) (lf 14832853147) (lf 12483354682) (lf 828759099802173604))) (node (node (lf 92919001325701) (lf 105015642742935) (lf 130857387475110) (lf 589876)) (node (lf 1253401) (lf 105015911309487) (lf 2007251) (lf 1884232)) (node (lf 106113677893785) (lf 1695943) (lf 3391797) (lf 106113677893785)) (node (lf 59926403964965) (lf 121510733455517) (lf 92369177608216) (lf 59926403964965))) (node (node (lf 3288473609) (lf 1414164371881812010) (lf 16040943787) (lf 1884342)) (node (lf 102815008792731) (lf 869299194305118384) (lf 16980598971) (lf 2080975)) (node (lf 29140078338083) (lf 186923151433796) (lf 3195211) (lf 29140078338083)) (node (lf 8707709976289488437388) (lf 1826911) (lf 12215091228) (lf 8707709976289488437388)))) (node (node (node (lf 1335431) (lf 106114751783081) (lf 8302034753247350751392) (lf 13087604776)) (node (lf 29139004497941) (lf 35738221977629) (lf 139104396091565) (lf 14362869824)) (node (lf 6936696433977169445004) (lf 1035941177349128326) (lf 140204511707358) (lf 131956697071716)) (node (lf 127005875314855) (lf 999917878962176150) (lf 3416479) (lf 127005875314855))) (node (node (lf 73735) (lf 12550856883) (lf 1099008066820260036) (lf 11543314476)) (node (lf 1237015) (lf 35738356244527) (lf 140203773452463) (lf 1884355)) (node (lf 53330676293663) (lf 14027432133) (lf 3211535) (lf 53330676293663)) (node (lf 828759099802157192) (lf 68725987057755) (lf 1105992) (lf 828759099802157192))) (node (node (lf 95117487743109) (lf 828762948696850582) (lf 7584129065) (lf 2080820)) (node (lf 1261021641035644936) (lf 140200551866527) (lf 2056371) (lf 14228774996)) (node (lf 123708011454621) (lf 132506252353741) (lf 3359035) (lf 123708011454621)) (node (lf 103915460059301) (lf 123709890928797) (lf 105563317338136) (lf 103915460059301))) (node (node (lf 14026940553) (lf 105015911211163) (lf 1941613) (lf 105565599039546)) (node (lf 120409073868947) (lf 869298094524989600) (lf 16846250171) (lf 15436775508)) (node (lf 95119098552483) (lf 121510330671253) (lf 3391829) (lf 95119098552483)) (node (lf 11879702695) (lf 140202833862815) (lf 10469572636) (lf 11879702695)))) (node (node (node (lf 873787397950718084) (lf 97318390276241) (lf 1013430876934635680) (lf 116559507521576)) (node (lf 46732801187861) (lf 68723570810909) (lf 130307497500845) (lf 131954281152576)) (node (lf 8117414157133615890572) (lf 12175328519692063703106) (lf 140203706269886) (lf 16913318012)) (node (lf 8486322024707295297670) (lf 123709622509781) (lf 3383707) (lf 8486322024707295297670))) (node (node (lf 1368199) (lf 12550824083) (lf 9003074083391570215076) (lf 123156845821996)) (node (lf 118207768879251) (lf 106115691405487) (lf 132507124990160) (lf 2080835)) (node (lf 53330676293657) (lf 15906480325) (lf 3227927) (lf 53330676293657)) (node (lf 102815948431523) (lf 53332555767837) (lf 15033491552) (lf 102815948431523))) (node (node (lf 112710479093893) (lf 106115288719513) (lf 925769) (lf 1597622)) (node (lf 6789122479188201341064) (lf 9371810785588483047582) (lf 1126034062429536434) (lf 15301640271)) (node (lf 2885984291) (lf 1080978823360118928) (lf 3375425) (lf 2885984291)) (node (lf 103915728511141) (lf 139103053717709) (lf 14362542104) (lf 103915728511141))) (node (node (lf 7674638256168252833928) (lf 9224227824150620029082) (lf 68726792429613) (lf 116560715481146)) (node (lf 88521223397525) (lf 1728707) (lf 208915598770236) (lf 15034138720)) (node (lf 125905692598437) (lf 9003002018649834406036) (lf 3318163) (lf 125905692598437)) (node (lf 16040452267) (lf 9371950412022486253726) (lf 123155772080156) (lf 16040452267)))) (node (node (node (lf 4630814725) (lf 132503030833297) (lf 15772475619) (lf 15436415016)) (node (lf 117108525670547) (lf 139100906021037) (lf 9298226494919463764140) (lf 1597512)) (node (lf 12819112095) (lf 1925325) (lf 3252619) (lf 17047715964)) (node (lf 3288670217) (lf 123159866687640) (lf 11275395112) (lf 3288670217))) (node (node (lf 40134926082057) (lf 169328347742228) (lf 131407143297191) (lf 138550008840236)) (node (lf 118209782145171) (lf 106115691372703) (lf 132507124760752) (lf 14227767368)) (node (lf 123705863954589) (lf 8707854109071898083468) (lf 3522841) (lf 123705863954589)) (node (lf 1053937981860438178) (lf 123709890978005) (lf 16107233392) (lf 1053937981860438178))) (node (node (lf 1302673) (lf 101717040758936) (lf 16040960235) (lf 14228570196)) (node (lf 7969822190145161576584) (lf 1441187619047702560) (lf 138554908639444) (lf 16107044943)) (node (lf 12013854883) (lf 14698602707) (lf 3522881) (lf 12013854883)) (node (lf 8707709976289488486564) (lf 9298167940976811344076) (lf 138548666662936) (lf 8707709976289488486564))) (node (node (lf 10403094675) (lf 1548349) (lf 132507057873069) (lf 15436562490)) (node (lf 121506572230797) (lf 97926681079912863791333380) (lf 1139548161054703804) (lf 16913186940)) (node (lf 1026915284316102818) (lf 119311441748167) (lf 3309933) (lf 1026915284316102818)) (node (lf 1450033) (lf 1585320401457250336) (lf 138548935098396) (lf 1450033))))))
set_option maxRecDepth 524288 in
private def p1925586 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xa5441c8163107620c412b82c108720bec19a83df064e0c8427583a30a3220bc31085bf105a12c40f981fb034d20c641d8163052a10e417d8830887310e42628432907705b438784570d8920e61d682950e8d20de18d832507bd20d612880370ea60284419c02301ad20c6334882f88ea13ec2c885850ae20d9a24ec33b093a0c9c1ef418d831a12bc22148218442012406b81af02b202dc0bc80168e8f208411d43e5852a20843a343e180c612ac25e833106a90e76410828681b704a406d83f307390c761f2831d07c10fd612d82c10aa60fd40c580630172050412682ed05d208bc0d182ab0216035a1fac24b04a2133c05e80b90a260e8c1fa482d831e10641288445017a0c32415c03500720e52414c4191021209e2d38062904b0a5404a823d075a02544054823847a20862a487b709f1207e23381be903b13640bc8430903705bc0db81dc903306dc0b044a9898a06342548442902f0b4c1688063044a051402480d7048e06b240ac28b0481204e0288145022d204625384408edb09543b6480f842a0b9a406c23d101714ac1b4439f86f60dd41ac839e90130ee427c480785221a6a402c08f0e9115b62b68316900702543a4c0d10e9208f2400c28104791ffe1e283aa823f093c12681f9023d1ff627781848ff70a2c27c47f9855a094a1bec09501a10dd61ba84c706f91fde050809b002d1fd61da83688fe70a2c11e47f18f560da215cc2b901ce09ca29fc21b0416018a294c5290a7d14be297805a8f1f138436684e10a4e1bd435c86e70f1e11443f883010e251fc627086b90dce1e3c26584c308ae114438e8713091a10ba3f7c4cd0986105c19783728fd712643f241ed83da07023f1c0bf049d15a62b483168f7704dc066472381021f8a293c4e10e3213843f5864f09c21b3433687230d36138438086b90dce1e3c27386850b8a133c26584c308a2116c3898625092610c4217818f02e205e40b182fb002e1eec05f854b049e149c12c85730bc21e3604a836a8e47138436686b909c61b9c39184c3054e1e343f6c4570e391fae270864f0c02138404b84e70d0a0a2435c86e70f1e132c261823d0a96149c2b9836b05f61fa4249842e8fd31ec436647e7830e092a141c28305b91f9602c81e68fc7048c07a453d8afa14f2143c2870e8d0a7e14f81b903c90c263ec8179035610c421a8337004a0c223f0c0bd049e036c06f80210ea51f7e3c684ff066a1e3a0c2c22f056a09da0bfc17f001206123eec33b08c60ca23edc07f074e03ca2a9c1510442096c17642b380b60acc29885810aa505ee0bd8173002d1f6626e8179060e10d23ebc4a70e56110428783ed06191f561f6850e817702ec1c747d3894e12fc3df82c50fa30fbc28b47cf89b2138420c84ad0902110c288846d086206240c682bb02ee06f23e6c0b900c51f2e0b1823a8f93060c0d447c58422018a2fec7c90f8a17f23e4c4570bdd1f163e285ee8f8f02941bc47c588b611442f185f90bf6106430085e70f87129c0c784428f83129c3b8477589c21dd23dfc2270426018a3dec07103e6018a3ddc28104751ee63a084f68f6f16142c847b588be12cc0fe81f704e91e36281850108fa12343c647b38276018a3d8c4510e251ebe2558211097d1eb60a381490d211eae2c885078b0a15c2281c5030986141a3d4c4f708de078a3d3c7a700c6039c16482768f4f06cc3d3479d83661e723d3c2c704e91e961f785128f47075408a42cf8ca20a1c31342cd859a0b3c03147a18d26121c34b479f87da144a3a9c2310ea51dbe07380fb0ede018a3cec0e700c51e6e0b781a48f3306dc13d479781da0ca23cac4e709da1c7a3b7c20903b90ade15b876e8f2708240314791859609323c7c4e30f1b1394194478b87b61e2615385008f0f0b0c162806282b306b40ac81ae8f0b0ad412647838a560daa2efc2910bbd1e0614682910c7d1dfe11b8235002d1df620c842e8ef712542184779890e10c22a3c337066a13f2291c5230a8d1dde27084fc8eeb129c288477389b213f2291c5230ab20b8221fc43f0a311dc616085108edf0ae4031476d83161dae15e82508ed307c408fc11f00c515e6107818b0359150610780628a6b14d42c485408adf15e42b747678ece085410c86968ecf18ac111863c8ecb136424a84fe8ec71cbc2ac46a38d46005a3b0c5b30d9e018a3afc6710b4e005a3aec7030e261be41f6875b89c2143a2b3c05b062e14bc2c485668eb3138427f458f879a0dda2aec55d0af715f42bd458d87fa16342bcc58f0af11d5e1ac83908eab106422147538466005a3a8c359071d1d3e1e983c306511d36294854c8e970d641c647498a8e163c29d452589f2164429285490ae208ec21683668a571cfc2a5404180b6010429685870a5514ce02881e68a43016c29085328e8f05a411d4745852a05b411d415582860554031419784b60b1411180630092065a3a1c48b08611d0639985908e7f149c2b9473d8b1e163239dc3530825147e001805b0a361624297451d8006147c28e455f8a52157a39cc58f0add1cde1e684fc8e6b0c9c1f14197835a06bc0ac81968e6714942a4473186a6089425f472f8b1e151a396c29d04de078a395c4e909d60ca209fc14d027e018a394c2a3029e0baa393c4530d8e063c3084725831e06b2391c3c907ba0ca2390c665089619a2102c20505b9) (q (ReplayFast.packedGroup 6 0x1d1c0b1852506ce1a4c17d848b087117463508837045e0a7427682cb0f4e09d413b86bd043e01440db87dd01f203a41ef81e7002e0cc42c0c0230ba1090605682410c4d0aae15585170f0e089c1a984bc8a2b0a6c40f8514885b0a5c14585e888170d4c20542418ece0eb41b282410ca6169432e85cb012a208c13f82970516179c32888170fb50db604a828b104509063b383ad0ca619642c0865105161fec2ca85910ac216142a685710fae179c04b824106da058c21682fb08ae20d433247d78cba195c1e9874f0cb219742d286570cda115c3338669083e1f5a2c0c4f306ca054c1d685810fee179a2c0c2990cba169432b87db053216023edc65d0cae1d3c2d2810108fe120c39045818416086c15b8580880f0aec14c87db080d04063a781b909de078c14e81008ecf02b43b38626903f13b415d829b04261efc073827904ee08d440f8510905b052c08287348ecf199c33186590cda194c05683ad09e61d9c3fa8095105a172a41ac439091619a23b3c5730afa164c22d84f508ae181c23786690ece20c625384b8905b0d9418e8153105a116c303482d84b60a8c10a82ee904b11443084821821e079c074817a902f086c10582a3029e018c15b80e704f206e40e5874f021e004c00580aa8fef0a5c3f0c09710451f6e27687a486431fec2ca85610a9a17f404b87f286330c6419083e28b03018c0738279036e072c3fb810e8a63160429847d388de079a39ac31d05461a8439a80f9027a018c0d9827984f2133c13947d183ce11bc27a4735906e0c7439a87d106760f7a3dbc7b70ff51f463508837063a1cd41ef833d021e1ece3ce81e28e6b0e9c35e810f00aa1dfa35ec3a5074e09da350c31906420f7a2ebc4910979174603b833d00a20f8a2a0c2990a2b0aec1754433894e12fa205c4a308fe12f2204c25b05dd101e3c3806304160baa201c4ef0651040602a80ff0efe09ea06fc177083210ca056c0ad104a040406f869a87eb09342648753106a009421a40df8bc21b34336845b04ae189411185c50d721c64380818f0e4a02f402380de82a7051c0a9831c820302b4080871c85730a6c15c4101815a04020acc4570d8d040622b86cc81bf1d4c12740db857e0af403140ad82b202b406d860708b219a206dc0db01be056408043c3806e00e4223439d894e10642218811006e0bd41a387d3069e1f5a155c40507de1efc25e427d899a143a108c45b0ba5040608084a703f71b1c22d861e820304041a28353080a03843c385168203040430a845b0d79040625f822701c21efc3c387d081c3167c22d85ae81bf194c056c15901b60f0c056860b052a0eb407082cb01bd038606d83c3015a038428983ed0d1d03860ac860b052a0eb427680df873a19ba056c1c506ca13cc0a9825705820ba405684cf049a02f406f834b0692145a06fc1c509e61a9410840ad8582095c0a982e905da144c288840508060fbc0f981fb00da038406f810b00fa0aac08087db015a08bc13e8009037d0f0e0ac80db104a0a541d685cf0b8e0b041e1851309da0e742e643c387da175a0acc0db104a07142798159078617442e785990baa0b0412a83f50a26133c276872b04960f4c0c582ab02aa0ba21fac40707de0bb41f0c2210a810f0e12c83c302a60b042a982ed0446083c1f08405080607ea1f0c5170a260d2c26784650496063c25843c384b21a3c34a839b07da02f40c78357871e1354127432385a20b4c031419784b216a4343868f0d2a063c3f04159832e036c41281590b96194c0e284f30812102c12d8323044201242a982ef01c20aec08582aa86470cc41a2835682b320942e5819701b60714329815304b60564110820f03f6100c2d2865d038a13cc3c382e90a2e0c8c1e983c307c212c4232851287c3145c25683290d66115c34f4323855613b428941fb882a0d241f78063006a00cc06f415989e6054c12d82ed05de0aec155810d07c219740ac419781b620940e284f30ca6088c0fd85cb02a6096c17682ef05760aac1e9810d07c205641a583230d4212f40cb849e87c3012403b421189da1cac1e982aa83f7088c279834506a6102c1a7840502b217442cc872b0f0e144a0acc25b05da0bbc15d82c3058a0aac031810b1041040618f873481b720941d6836509e60c741f2883703f60fd406d85cf0c16194c2d4868b02b2089410887b30201056612c85a90d160f8416882d3102e018c050809b0092056400b43e184b216a4345882d0d29040612c82250422018c16980b904a209340d187530142035a06dc4f306ca20dc1d683e5063a0f8428a81970c2a167c418883b0f7e20e417481010216181c05c80da90730f9441c483b85da20e612b860690630b04303419784b6088c177810b032e208601a803301ad065e111883104b60bb416282c10586018c0cb882108320c34408483186960d1425f45158b8e088c28a82c10b95145617682550b950f8641b831d029604f40a385c70b321754111806307c20b0c255848907be1cac1d1851487eb0eb4412829510720fd441885d887eb13cc1d683e5038a20ec30e85b90db20fd4332483b852a20c241cc2950d2620c60b6874683f707ec417c697093b115c34441fb89e60d940e2849d075a209414a81fb0bba11d427d87470b2216142b8816302da176421c82fb06cd07ee2798365038a127441b83ad07ca) (ReplayFast.packedGroup 6 0x68c08b811503ba03b4074846301560ca4010833300ed072e14e81df0fca079c0db81b900aa005c194877f01d213c413b41b3853a01640e5805503650b8e20b841307360fda10fc21f041a018a0c2c185016509be14e809b0142005c3bf8263836e09d2059c29d01660904131805900aa07440d94263853a1ecc08a4241853a014440981e3013602843b341d580aa07540d9c77f04f209d4076840283470a7408a879d03b9061614e849108fe0ca407687a304f102ce14e81e700a202ca0a9c4ef04e902ce14e81e703be1f9402a81b3036e06e43bf8063002e0ca4073809b01660d8c043410b892e120c19440ff853a045413781dc815b02b412080ff0c56042c2f28097052e050e1d6882282170eb40a186310216172404a8153030a208c0d1828b0c060954110820f05d204f42cc41a3830a0eb40a1810b0b9202540a986310b4218b4411828b0c5208bc35e81a30e9e1ff4073826283470eb42e487db02d618e40b1836509e60f7c19a833b087106161d681430216172404a81530c6218b41b284f305ce0bac12a814f01f2180c41187db0516058c0b586290c7208bc0c282790d7a132c26187dd07be0cd421b4153875a09fc411410b82860d94279815304ae0bb4174810b0c5a168431884f306ca054c0d182490c05098e3df84590c79092622d862e8347095c110820f00c602e406b804703461d4c12441438582190207fc241075a03fc24e854d07c613cc1b2831d0416086c2e8831904c6101c0a182e30b311756060824c880f13cc1b2831d06320f8c10d83ad0ba208bc2d384070ba919c6267851287470e941d18512867b0cec19e81e287c70eb41f1854d885a0c843f085e887c71534279836506320c7414c822f0d7a0f8c19d833d03c606cc2d3815505d517563fb86008b4f00d401b82528ac3133c125454d875a0b0415a83210d0912761d680ff0fee17aa15cc7f109f104a6165869a81ff090415c80ff054604a410e82150416086c2e8849d0a9a0d2c1a485170dcd15361e983ad0b4e15342df85d500c515363fd85950ac215343f980950e69175635986a10e39169e0a78746893b04a410d85d1093a0d2c33a86e709da144224ec1290436174415185d50b5612742d345d58252082c10d85d10baa095c1e9836500c6205c33886850d431cac3d245d58546053c094821b0ba20ba22ccc59900c608bc01a80370491174616085c50dce036a2ccc675104d04a60948728893b04343a74129855a0a8c0a783ad02520a2c3fd858b0b2a165c2b0854f0a9a09a43f980e3011202540878051080a17542cc80da880b095c1774129856a0b0434240ff85721a2c343874f01fe0f4c24e81290d2d03fe07f8405043e15c610b840b8d2e116430544058b521a2c12081b586461a6a0cbc19707361a3a094c1290d3503fe07f882e820308bc14e8100821b08bc080c4ef037209d207fc40b05721a2c343874f04820eb423f80ff04fe0a74086866f0ff616542b0854d0476058c0f0846708d6144434d40ff8d161a1c3a7847f0b520eb408080ff0cde05263db854882531cac251851081ff1a2c343874f08fe16a4080866f05161fcc11d809502c6173c0f381df0292014407f81b508ce018c05c8129080a12f2205c2b90d161a1c3a78241075a0ab42b88697081609fc14e810d0cde1fec2c585950b2e15842a7854d04ce08ec0d881630ba20782205c5710d2e0ab434586870e9e102c2e8c4830b03112c34945718d161a1c3a785a907ea1a6a205c5a90d161a1c1d681010cde0a2c3fd858b0b2a165c2b0854f0a9a099c11d81b102c6077a1fac40b06450ae6120857107ea160410a82b908b2167a15cc21b041613cc1b286a1075a018c06d82b90ba11d1e12b82e88ba304f4151874705d10ae6105821b09e60d94350806301b60a8c41b822f0ba21e9c15c86bd0996130c3ee81c907be0cd421b844b0e2516061fa857104820eb42c08035006e202c3a385c505820942405c037006a08bc15a82528b030fd42b882a304820eb42c0880b05ce1d1e12a82570e6a0254411828b08b2182239ac4590b8d0fd62b884f306ca1a8441b8241075a1cd441a8821043a0854105821b0d02188403180db051604f441688230e8e095c05c808902d61c5406b870f08320fd241ac037007216fc2e285bd094e111a410c2410ae21cd4151880b09e60d943508837075a0bac0a9814b027a2084031882d095614443958331067612f2416c68106da1772410c68506da178240fc0951045202e15184f306ca1a8441b83ad0582036c0a580510d0a0a2c41187470112058c08781e703ba0e9c3ee473585460eb41b284f3045e0ad435e83df06761cd401a80370b7e092410e82570fca16640b187db812a1f5a39ac4f306ca0a8c15a822f0d7a0f7c19e833b066a1a841d68581043a0854105821b0c42018c3d3813d01ce0ae426584c3021e072404484370fae05ac387458189e60d9415182b5045e1af41ef833b075a1f940b1882d05ca09542c080890fad160641682a307be0cf419d81e30fca056c19888370e6a20842c081808faf202c11f4571893a15c23b3c1b7002d174614e822f0d4220dc27682cb04ea09dc3d386bd036e1f7407c80fd01fe03a41ef8017066a0cc42c081c900da00b22c0c58103cd15c634d86970b5213cc1b28241075a174433785258ff616442c285710516))) (q (q (ReplayFast.packedGroup 6 0x3bc203c23504f5101626184cd06f103be278830d01de08dc13d40ef81de0c32201c6cf036e06e400583e380260f8a1fbc4c909aa08d4179837a8303078c0ee847f09160054005818085ab0a7416a40178b7e005a1dec5b707790ea62e083a8870716941c143558b520d521f1c5b30d450d162da8344864b16f419243218b360c8218ec5b906390c6e2e2831a8633167c18c43178b420c5a187c5af061d09ce2728272865316c419442f580720bd20bdc34702f501ae1a3806a865316ac1944015802a0ca2005c00b0651004e0098328802f1acc00b43bd8d4e005a1d4c6b5002d0e0e32b801686ab1a1c00b43458d4a005a192c6af002d0c862f68016863b1aac00b431b8d72005a18cc60f002d0c5e3168016861f1a7c00b430d864a005a17ac2f5002d0bde17b801686170c6c00b42f385e6005a17cc2f9002d0c262aa854285e315dc17842ff8b0614da001c5890005016e2c3805a85e315ac18b405b8a5a016a14fc29f0a290b8e005830885ab08bc3d342c785e61f7a15fc34b0f6901060178040857b0f2c3f7429f843a1502139c35b0ffd09be242829e848309542bc420d88a21c9a104c2f105fd02c601880b081ff0b2c07f41ef86961ef2025c033009507661a28354818b00d406240c3806a030a0eac34b0961065601b8194839b0bcc18541cb869612ca0dac2f9084905ee17a830c80d70bd4187405f80be01ac0bd41b385820bb20d2c6590347115c33441a187da10420bdc42d048217f2035c06b053205ec15a82ea82f7017c0bd41978a62016a0bdc3630bcd017e035819700be0d2c1a483470dce0b0428c86dd0996110207fc4ed0a31017e0cb805f00d60a8c056836501fe0bac15182bd057e036c0288115022e01fc05580f50012009c193817a832f197402f806b054602b407f85cb0ca2025414587f30cda15142cb82eb0a9e0ab43c3826900a2038c08a40038a36000a07fc05f00d60a8c056836501fe0baa0bdc1c303b904ee02281a481ff0a8c07f82b6825311bc0ef405f80d60a8c02f865d04ae0b9416086e680bf01ac151840500d60a8c02f82ea81ab114c22c870e81a70f9c28c405f815a01ac02f80b38f0e19b202fc0b30546017c0288813022a022404d80f50752034c33182ef01aa104208fc5970a9d034e1da882305161942059c2bb0cd901c61da87d680d70f8c059806b0ca616a434580d300e219bc1718691027e0834104840a80e3042c038822f0346047408f825303420982085c0710ed1034e03580b300e2194c2d4868b064204ec3378063045e0b1c0f7824b01a6094a059c3e3021619bc14580b300d6194c2d48687015a0b8c34884030b9e025411e85490a9616142be85910ae613dc1b5846f05f610a4349843903b2075c0bd811500fe045a085c6870ca602cc080868b015a0a742d4806b03660454076832901ce03a408b822f06ca04a4055802902161a440d18075067e073413a84ed032d068e1178063041207bc130824a832f085c03a82610826105c1fb83830499042e056829d0d0e1a2c2d480b300d606cc08b811501d20d9409480ab00520b542e78653020203b4194822f076a042c3ed87a706320c72094c68b0b5201ac056829d0d0e02cc0d98117021609ba059c06b0ca616a4345869b05a60c8c10f857080d7065c05985cf0ca616a434583bd0bd604a4035866f05c61a4409f869b0d1e1a541f68193095e14640c2c4cb088501ae05985cf077a17ac0cb86530b521a2c117829d00d60ed4348814d030901ae32980b30b9e0ef42f5812902020a7411781970b521a2c34387db02c6072c0ea81dd036e1a6c276827701da03a407b8329002e0cdc016806b0f4d04a605985cf077a17ac0cb86530b521a2c094866f05c61a440a681b4832f02cc2e780950ca616a43458687015a0d941de85eb032e068c337828b0fe615242a585850afa1a3c34a85910ae613dc3c6846f05f610a4349843901be1064217817b04c213240e8c0bf0499068e117829d0202068c16a805903a20ca407682728347072c0ea81a2877b02540f0c297077a208a0cbc2ad0166173c04a86530b521a2c34380ad06ca101c337828b05c61fcc34885450a92152c2cb85850afa1a6c2a785910ae6065c191826709ee1e3434b8051036211bc214845903c21a4c0bb860a880f0b1c164829d00c603fe02880ff05ab045c08a802701d202aa0cbc2d5064502ce059866f032e0c8617187ad0bd60ef41904197816619bc17186910ca6065c201c69b0d1e1a5405e839b07da0e3c1c984d5099a0fd621f8252832f02cc33782e30d22194c1fa869708b2065c30543f5816619bc17186910ca616a43458687015a06d416ac06100be0d4c16a83f50e760fac28685d706510b8e1da8525105d02ce059865307c608bc2d4868b053a05140c2c7a7021713b434d40b387c60a7432985a90d161a1c056810b0d2204a408080b303aa045408b80e701da09bc19484ed06660b8a094c1290ca5042e14e81850d2e194c2d4868b0d0e02b41da84030166075408a80ed02161602201c29d058e0b240318051102603fc04481630fad061632985a90d161a1c056818507c717ac1b1c29704830ef43f04185853a061416382c900c601441208115092211fc3cb431d80ea0cfa18cc0ed053a16a43458687039a042c349816b0c16085c3b741d5853a01640ea41a3853a) (ReplayFast.packedGroup 6 0xa4440f4007809e001c0158023039e07240e9827700ee0cfc07c80f283170ad4117824a827705d409d40db8c6215fc06d40618482062c10780610046069a0bdc03902f50186030804b0481175606d85d500c506ae2f2804b03550be61b98377005201f417c4639854a203a318c2e705d2083c2a7462d85f610d2314c361017e0e52039c4b9097e0ccc03981d888370bbc17382c30a9d031611980c4837f1f6418381bf083618561ec83c7001507361bc8377066a0732115c1a70bca08aa307c18b05a2092a0d6c1a7004606b20d7c217008a05d40d7451f84621f9a0dfc7d9014e13441bd40818102183a091c22f056a0a6c126824b0316061c28f82150442018c1d381230ffa06fa28fc29b0a9e0b9216dc033006e06b20f4c2c3095614420abc34b0692143a088c13905b6099c0ab81e90a3d015e05080570221183e09180c48b1f0e5c2c743eb87d613ac28945f1876a13e22f6c23105e9006e140801a8bcb069c03681aa8baf0a5c14786988ba308cc3f145c9883205e40b882f5088916fe397823a862f17c418b45bd84fe16e61d6880c8b6f07d40fc8160868713ac1a1427d868e0d241a5827d0729016e00a805a8473004c00580a882d3189c0b4860680b7004c00583290472016a2dac21d05d6153c25584b88173096c110820f01b6018c05c82508b6702f41cc875687730ee414b808f104516c625782c30a2116be2ac872f047916ae26d87368b530b7c05787f88b43106426c842e8a9f052c2a7459f8942107c22145998cfe194434285990d02129c2cd84190cfa1144339459b888619cc0c7845b0c11086610c87e48b33115c339454f827a018a163c4d9058d10260a38408823b0b0417482e7023a07ba065c4a70a1e049c28840c98192032c2a7823c88e311c427b4597826e0b822b7c163086906560fc8194824313e427b832d075e15a208ec11d024215ba2c6c58d09f1162601080270355070e0ba805503ce077423181c28adf19c4126455d8462064412943ff8aba0ffa1fec3b7012215bc1fe40dd86b20dca052c0a506f2009406e457f8296088417742c7890e13fc16384cb085d14ee20c844481a31e3c018401f826e200a00dc2df0ec614da00cc0930032034429d872f0e7208fc00f878c8033006400d857e8753161c1d48263846a098a2c3c23701d209da2c2c2250f89160e11787848aff1e0c11f4417805207321a7c3cb069e105a2bec15f032915ce1df83eb082115b620283350a35159612b80db049609340c987cc8ac708c411982f28a73087415182ea8a6711cc0b584f708f31d0411d430984ce09a422e80e5061215b2178c45b0ce6116c00086bf08b6174c229845908b61b24299847905e114ce323836d876a0db223cc6cd0cb21b0c0fd8419094e20441e1834705ee1b02178c6d90b721c3429887130df20bc4332421b843614ca08cc2b102320b7a104c5650411046608c826885e3129c17b416588420644221400382ca000a142c2850516191209ac47905e215fa000c0010c12185c2e386230c0a14e431081350c16189429386070f82187a09ac6150b3e15cc140872f0ab2189429386190c0e187c253851105ee0ab409a861a8a7300041f1c4570c210dae160879e86870d7c26b400180020d0622d86ca863b0fb420942f787da1cec1918516850f1b8c00a800b00260ea2000c0010507116c35f4135826e0b7a017c6cf07c5000610880010f1e1164340802f0063136424384fc805f114c33e4017805e121c24986e1002a002c0098016805f1c3c36c848d002a002c18e400188b2149c000809508a619241a18772800311641a0845308b6000426c86c48003116c229827f0a4e13f40cb8343050e152c39f878d005e00043d082a70bfa024401884870d9100c638787130e1a129c3ae40018a4e13f40cb82870e5e15642a5853d040600c42be8523025a04d4100828305ee00021a1c64d090e19220cbc48f032d0d06293850109b20cae229845b0d890bde15686d50dca1e7c36842038c7a121c31c403183fe080c0188638855f11642ee4197892a1c3a02dc2f705f2135a01dc34106860ffa017c36906560daa000c02f00b6065c2b185390412000401d80b1019d080610082af05b915f61408137100615e60cf85228aef125426c85048ae7025440045718c2a002c00a8013063101fe03f80aa8ad707f40e5455589c6120428243e380160f8a2a0c68b0a810c863b182dc862f002c19040318c7a18c424384c109fa132c27184e5085e0cbc18b402f806200bc067452390020a04291454f8ec60b7a2a6c0af019d152632e80150016004c1c1409181220edc1b444018af610022a1c2a5091e140a143c0950a6e0a1c11f827f0c6205ac28185010c72138c2728493062f002c18b431d80260c722a0c0150026002c1aa4537812a08f218bc013002a0c5a141c20305050c8600a801306410f8e00a83e28a631c0c229861a8a5b1d443304525853a01440ee451b898613341bb4515853a14ca259c4ad083e11b214cc2b50532095c172853f017208bc1264153836e054c00a44b189e20eaa24ec4dd0836135a186c237046a0c3219cc337067a078c19c837a866f0cec19b837a88831c640c8831a8593039c1648278887f08bc165842d89da09d2212c04500ed082e14c820b04360e9a205c4dd086d0e9e15b806301ce09e2077c3a709e2)) (q (ReplayFast.packedGroup 6 0x16dc0fe81db08d905a60db800f001203bc14e823502de206c2928059002a108c0bf85b702cf0494031415d801e0024077829d09ce0f6c282813d8932121400a412983c612440c04121892e0052084c1f10211044e30f870d089e1c52084c20b05ad03f627f833b0a0103e626c850109fa1254154409f86ba027c318837a81df0a7407684f1061a1e62071c09506d102ce27381cf0a0a124c2a4409b857610b2039c3d50a4e1402029c65d00a6052c2d280b300e6026c31385430cd6169432e80f901c603bc321816304761ccc2c884f708de16d433640ef8a8616fa04dc0e3038a16840398053028e053c2d2865d0a9e052c09e87bf01de026a07cc0530136038c0a781470cba169409e87bf0296153c039864301f2189c16780ef8c86097c07e81090cd603bc246854909ca14042548666821311bc27b85950e9a1d14332866d091207643d740fd897212ac33640f980a6026c0a781470cba169409e87bf0296153c12f821901fa077c0fb80f881fb11fc2a4866d09d607a207dc47102ce147409040f5897e0ccc25c40e380a6169432e854f0cda13b40f4405380e60b64029821d0a8619ac07180fd05ca190c2d2805f0cbe042402c805501f6044c1fb80f481f7015404f80fb070606dc13c4109822e028c053809f04be206c1c140fd81c6014c10e80730b4a197415b8051022a1cb4076849108fe1522071c07301fa044c029811700a219442a1866b0c8608742d2865d0a72038c14582ad024a09a40318551023e07d4399858b047613dc0b1812881fb194403980530a8619ac321828b043a169432e80890fe6042402880fc82131ccc2c88545023e087408a80e304d606c43d440538cda04240398053022e01a411384330ccd03d6076854909de03d2029c6430cda05743358627052a0224084822700e6169432e829f05d6194415687f30a8a1ccc08f859104d2038c08a805300d205b40b4866482db060c2a484eb09ee11bc25e850d02da13e20c1c47b094612f20b6c3ab08260d6c33183b50cbd05a621384c1093e117c25f415d80e6140c243815b8cca049e22886588213169432e80b305d6088c303810588b6196204dc65d0b4a026c33640fd81660baa077c47d0a0501ce03986428137106c04d813d0f7d026e17782e9044e1e1a039c073013603bc10982eb058619b204dc09b05b20572077c09b00e618c407783ad0b4a1974082806301fa11bc23f847b09f6189c33285950e9a1d12082c09b075a0414111821d0c0e0f94313410580e60bac162866c81fb18c4113866d094612e2077c5a50cba0a2c14a86510c4e087429c847f0372134415b40738b4a19742a7813d0f7e053c07784a500e503be0c1809b875a19ac1ea83db07920f7408480fd0cbe152432184d90cca041404d814701dd026e33583d507ba04241e485490c8603f426c8665013604160b1816b02da181c313822303be083c23380f983b212f204dc66b01fa190c04d83db0cbe136433283ad01de03e4167821d0812114c30340f98b4a197414f866c81eb161c13a81bb070503be3ed85ca813719ac07e809b079204241ee85490c861314261866d0b4a197425181e90a1e11b4288854f03620ab409382bb0f0e1efc32884bd00d2043c07180f504ca00442a881bd0e661f2c0f3409b875a169432e8089020a026c321866d053e0b3c077866b07b6203432f40ef81de041404d866d0cba169414f815b08d2118c32186510c4e02241d684f301f205a433283710b1d050e044814283070b6431e40fd87920f7408480fd09fd05a614f815b063e0c9c231846705560f7a0adc1c103da07d417540fd89c61522077c09b0b4a197407782230426089c303829b0ca203f433583c907ba04242a484e309fe13640a4c4530cc903f6321816901120eb40a440ef8c86026c31380fd01120eb4077815b0cbe0f6c053809f06de18c43358383084605fc32880f90cca11ec20540f9852a11dc0b680f882ff13bc203415b85b218541e483dd0212152427184ff098a11b4250866681df026c08280fd0112009c077815b0cd60f6c1e483dd05de152427184ff09b205fc0c1825b002202aa0adc64305b2056c31ec15d0c630f641e385488b1f0dbc217415b8c86022407e802702c60eb40ad86510293052440a415d815a197a0adc4ef04f6057411b838281df058c3218627075a1694237833b021219ac14a80f90ca203bc2a484ef08f609ec0ae818282130cec2c7409b8212026a07cc0f91029042619d847f0a920f1c32f848f0cd6190c16c80ac813718c410e810903c6079c0ad83830136027c32f86430b96058c1d687da8c63087408482d9014e009c321865f03ce123c30ac0ad0cd516fe33586510516190a2d0c2cf0c85163e1e4857f88fa15222aac2910b7d134602881e28967095c12644b1846a10840b78818839b0ddc30a81cc8883124423f8286875303b425842f9898a0be219fc359067d0be626882f88247095409140db84aa036a0e1c00903850e9e14e83a885370a6c1d34153846a054a0dfc4dd037d018612a80608433124410c43f7846e0fda09dc21702750cfe26d858e84831064218421b89b21de2107c2a30435080e220866c83a7121c2d041cf89b215520cbc1970405072627484b280d700e4035404f8dce002c02740f98e8213ea079c3bf07960052027c6e7002a004c18d4023876a) (ReplayFast.packedGroup 6 0xddc18383810ac6065428c403184fa13840188611053a0a7e228861c853b18641ac86070c3e136c20c84d7046208cc18c830703a6115c3104031806209b622d86c6806309f4018832a83af116c34440318832136c270829906b2135c14d84870eea129c0188205086209b425c83db03ae0aa214dc45b08b21b2214cc45b0d8109f6312827988b61b3201ac03500720e4213ac1f30a2614441f984ab00c509c6035838c81ef03dc311411d823a1dc2132c69904ca1a32131c03504c5099604a83b51019098e01b825082db1bac0b686eb021e1c0a12fc70b07aa1802077c6bf0d7603bc364425b855a0b7a121c21703c508e620c8177086908d607583aa845b129c22140ef8a6e1ccc2ad854b0a7a025409b801f0f76006416f80ef05c2089e08d81eb0081087625f834d0439087e2758570843b04dc1ff82de8433132c0bb843108de125c23084f7009e16541d2874d0a6e08f437a80890a3501660bb84190e85002602c8008839b01640e6421380b20f820aec05902b903ce02c80f2827b016409e40b980b202e2107c0590471016e02c805a82470164091420b80b217520dfc059037d036e02c80da840f01642a7420580b20b1a101c0590ac907fe02c858483eb016417b400b80b2002a009c0590025005602c80148217016408541f380b20c8a0f8c059059907be02c878683db016414f41e780b2087a0f2c0590f7d055602c815483c7016416a406380b2018a09fc059027d077e38b82910d29028e1da80a2839f125c0e741db83b619aa055c607015619a20eec7810d320a5431541cf860a10e20ddc5d70bfe0a442f541b7900e1c7a0d8c1b10a6d069e2e481a6804b02543dd402182ea06a4012802106e906c6295810e83570dcc0148376832f0dcc1bb8547082d060e20c85c905c606aa0bfc28b0a6505b6295853682d31b0422a86f881cb1c3422a86c681631c3c22a86c880f701ec07285350161059e098880482af0ddc014856282a7065c31f848b0e35051e335865f07b6179a09cc2ff016104a637985ff07b20f1c143412187b60f141eb831682270bec2b7410f85fa1e32084c28d040903be09c820705c1028e17e847306ce1eac27a40018256000204dc3d50542140a02cc34706920d2c37386dd0cba1b4c28b815704fa132c12384488013026c14e800f036e016405186670592002410f849103c5002614e8059036e199c16481bb001e002407781828157113c33240a3853a003c00480ef036e0164090801502fe039c0dd80a303c6087c08980a3036e0a74007800901de00540bf80e701560422051c09b001e0024077801508fe0a7402c81b702fe039c0dd81828137026c055864281370a740db800f001203bc02c8121028e035404d81d9027a028c02c81b7001e0024077829d02d204a427781ff043e0054073849104f20794156810b02c6043c08a808902a602b4346415385220c84121414783b2181c055c29d036e0b2400780ab043e08d4210819102c2028c00480ef00b204840b1843f0136076409e84f309be059422281f302ce07bc0bd822d02da0c7c03a84d7070e0dfc20a83df022e022432781470e3a113c31241478dda01c438140ab846a06dc0c8829d087e026c0ec800f001203bc02c81e3025202ac0bd8165057e05b40fe855d049602f413040ab88420644222409b814601640db800f001203bc14e80110416051c04d82b50532054c055833d022d026e11a81b7053a003c051813d0416051c04d82d90c9e003c02f865e8303185c22986ec828f0a74007800901de06dc10581d900b204840518235013604f40a781470a6207740b181e308de178432786f5012a0ed427a85950e9a08fa084c1b700b20a740f1800f001203bc00a8153039204220b6c4ef09da072a0b3c1f3039504f6007800901de059c0b6813d08821c6a0b6c167053a003c0db805903c605b438d821f059219aa0b6c1b7001e016414e81e502de0024077812109ce05a406a862082cf0a74007800901de06dc02c812102ce10fc225866482cf11640b3816f0c49059e14e800f001203bc0db805903ca04f438f40a3853a003c00480ef036e0164090816703b2073c051812901a9028e0db81670146076402c81cf053a003c00480ef0242042c0c08125043e035207bc4530e21028e14e826309da028c00480110405028e11a829d001e002407781b700b2059c210815307b2098c27684cd098609e40ec816d0672028c07b81b103bd05b614e827901ce13b4105816d022e028c0efc261049619b20edc2910ca505b60f7844280b3003c00480ef053a01640b6815283b3062425841cf853a003c00480ef036e04840ec81cf01ce09e4085818083b30a74007800901de06dc090861d025207120e7c61d043e071622586208377003c40d82170f25059e14e816704c613b438c41b1836e0a7413c80e7001e14fc175416782da059c14e800f001203bc0db8121036204a408941b182ce0a74007800901de06dc0b681210216060413881690225057626d815c82cf05b414e800f1036085c08581f102ce06020c1c121022505ce1e7840e824305cc09081e482d308d40db829d04ea09ec092816d001e0024077821f02d204a20c0c1b7001e0024077829d022a05fc1ec80148243120c090416d836e003c00480ef053a08d402c8051002a0adc166842302fe13bc09282d505ae)))) (q (q (ReplayFast.packedGroup 6 0x145c25380e481e30f2c1e7839702d6083c1bc402f8002002413c819d07da145c0a484eb09d213b426684c3099e024406380dd005e025401f84af03c2169c078403f87da19fc3f9854b00d61b1c29e803e81e303741f68517095e0742017c0dd07da145c377865f005e12bc2d380f102aa104a06ec39702d603720cec2790002002437d839d05350526000800904f2024416c80c7029202b40d5879f058206720d5c1c507961ba20a4c001001209e406381ab06ca052416082bb058607862d281d182aa0bc20a4c0010012052413c41ab818e05241608661033b197c1ac80c282931e7c37d814388b2067a01fc03f0a9a0e52061c39707da0e3c01a84dd0f3e0b0416282bb0586030c0aa8083034215cc24e83cb00b503de3808719083219b426e8359072e135c117823304621a1418d828b060e06ac0a18378812300240008091033a052407b41cf872e0af20a4c4e102d21e7c1608148833b0004004809102af114c3894091818e09e40ab80950122130c27084ed09d213ac33587170dfe1704341828705820fb428b84af02aa03c418e83ad07a6203414485fe81e30ccc197877c8123067426c8091014e07141f6879f0a1e0b0416282bb0cce1064256854907820d7c1a183ab010b021407841c58cc21bec160877107d612b400a40a789b20f44053415782ae130c26684e109d213ac37986ff050e05ac1cb83cb06e5055e0ab819d8cd60dac37f415782ae00c43cf82c10cbd055e3748661020616ac160848107d600560058013002a0d12048c3d50f11005e1e68359072e135c0ab80dc8013002404a8017012203f40f085f681fb0ee42fe4091865609e400480950002024438286f70cc61c2416084e109b21dc428984ad07e2067407e849304fe16e43bb419d8026002c00a83bc8123005c00480950bfa04cc04885750e9a14a41be819d047d005e0008009002e09e40e284ed03360db422d8672838b09e422d86c70302196200bc32b04f2005c2708340802f09e40008341084e0a9c26c87590a0212041e48459002d0026004828281ab035438b4009865607ec13c8009020a13a4275816b0986132c0bec29b086a10bc253848909160594005817c801309e400080090dde197c3e080e588b21bc206ac705077217ea004c00901ca002413c814900021f0406a419f8cc21f0437e41818f820a6a004c27908b200240fd416b860e0c041948013002a0bca004c4dd000200ac1ac80090535040e26e83d7014f124c3bb4041895a1dc2004c1e90832129c26b84430ee215f2000c27d00120104305861f0c32029c30b8001052214dc2a587330e7e16443c684f705f610a4237861d0efa130c30880e388ae188400dc4a70fa9000602080a70c2e0254004827d0c32181c30580c70c4613843cf82ad05961824140880d00360eb400040a7801209f4020861907da181c30f8359072e00d40718621094e1f5428b84e909d607cc2b88353014d038e1f180418082075a064c22f0f21029e1e5840c8083002413e8041012a11640718291104616bc1d6845b019204ac053829b03f6038432c84a703e90326064874881c70024020845904fa029c1f680e301ee02c4270850f094e0392071c09505360d04054c4e109b2121c06885bd09fd029e01581688083002413e845900820a64195828307da0d641cb874b071e01ac25384190a2e110c22d82470cb1010622d86c88063136c27083ed06b20e5c1e6833f071e06ac280841100fa040c054402b82f61bec41486fc801300240cd861a801300ac13e80310d1a182c329809500821a64132807104fe06ec145829502c605ac337862b0d2613b4004822f0596161c13b810106aa03b40e7854080830104229869280831a54020827f0a6e152c39f878d05f6074c22c8696808311641028696806300ac13e8137014e184c30b861f0c0e025401180190c4600c430e80e30c120a0400d85230562007c0f5806708a20102071c2cb0eea0712018c0230c4604dc00c80950c0e1674309842701c614dc406801f0b5e152c1d982e10a7a1cfc03380250f1a00c4189820881c7138413f828f051a0a042f186030c1215dc16583dd079204042b840a7814e00ac136819e814f00ac13e80a701ca0744071818083a30a0413e84530cca19f4165877501a9029e053819f8506038e09b8095003e16bc064c19f05c1029e270813704fe0a3c1468281014e0eb406487db01c615d4294819d06f9032632f85f30c6619dc1ee83c9080610fa053c577049100c606482e103d6046c290402b8062029c311861b0056057e412861c8057187c30582910c22106426e861906b2181c09b827d018e098422b80e10c4220a42538165088600ac399823b047a058c044824102be0cdc23d821e8057181c30c861f0522156c2c882df09ee0ab423782410efa00ac18c856303a1029e053832a84db0a441a040a78062029c0cdc45b0d85029e13e80a703ad06562768194814f09b426e841905320d6412d80a7075a0d0427c85950abe1d342cb819b0475029e1ac813709ba116c36583b9014e135c1a184ed09d219cc14e808906f60c1c1808013002a0c3a14ec5790e91029e26e86590bde08c4119830f060e029c1bd425b85220a040ed86830f2a065611784d682bf0d6426e8291026e135c0af83ad09f216342ca83e70abe096c28c415f82be00e41ac84dd06f6) (q (ReplayFast.packedGroup 6 0xc9418381790016120421b405b807a00fc09a805b0116198a02dc135007a00fc00080850772022c2f3815b0b4a106426e818d0cb2081c22b86690446129c41880f503da11ec02d84eb0a91016e02d850e82c309fc14582950ca2189c27682bb03b2161c1c1408b8002031c0c782c104aa1744125808b02c1021609a803d007e0004042816702b5016e1f8805a82cf000401f803d026a02140c782c104aa092c0b0c4cf0f8203ea092c4d3031e11140d68008810b0d6420c84dd0fb2049433585a509c21e2c3e7810309ae15241f88273061a0212092c18f05820954072824a810b144c0928084826b00f401f80010cc2063c16082550496132426784d5012602040cf403d807e000401e86950ca61a2409a84510d2504d60c7809f8832110c253809188ae1a5a01ec09109e600fc0008291013e199c2dd87050d5a1b6c06a86fb026e0d6403586c7007a0224228870d09ba06fc09a8325030e08c420e817102c210d426b834308d605aa09ac4dd06b208cc31483e707e216341d6837b02d613a424e409f812200fc000816702fe04d433185a30caa196c1dc85e70cb200f404484510cca13742538359083220a402c81bf031a110c0c48383033a18c404f837702d60e042758234833b13a424e847b039208dc0de4135807e05fc2538001096a059c048818f0886167c22384c509a6106409a86c308a21c0a09ac291026e0ee40558089026a0ee409b8359052211442f781cd070a094c15682df0ab21cf42aa842b09ed04d61ac82910dae1aa42fc81cd070a0484129867d055a0b7c2ab8559023e1cbc39e826904ce08ec27b84f90742071c22e832d026905fe0d2817f09ba03ea0bfc03f02ce02440a38291026e03ec000818f06b2106429d80930886133c27484eb0a1202ac0b5825301120e142024167807e0576000811b8cc2063c058c11b0df2112c37e84a70161046e0bd853a812300fc00080910d2a1a3c329869906b2063c27084db0126046c34b84a70b3e0f0c0a4c1650201046e04880010d2a194c3478359007e1a6427084db0b02024e20c87d901ca135a048c03f0002031c048809302361c5c38286c702920344228870c829304dc1d683db0bf6023c0b3823d062a10042a5411b818e000401f8093094e0f0c08d86630cd613843ba850f01960ab41f381ff0439046e000803f0166129c1e1818f02ca167c22184cb0832040438884510d95040613a850f044a0fc425f84b901ea01bc247800b0f9102ce2538661031e02c60bd8446812709fc147828d050201ec1ac80930202063c253859f0886111c05884c5099614043418121071603fa03dc6610df61bfc0c7807a81230244059811b02b21c5208dc11b028f1c1c22b86c28237046c0d2412988ae196208dc13701f600040c7803f018e106426e87d90886039425680ab06860224047816b01620e7a059c09106b200fc13f828f051a0a0404980b302031c5c2fd863b0cfe138426d83db02ba0b2c0ca8577020206d2059c03f01220d6400080b301f5024e1ac83650cd619442f381470c4e138426d850509321214049854881f703ec08d4121859608bc129411b8e1e114436440fb88ae112c36240b385020a3c13f83650832137412d87d909c2135c07285a50ca2051c18680b281cb063c004853a81630d94090812881231bf422b86c08103112c37c407b89c20a3c14085f50cf20b2c1178081012100f61488137047a1d242a2854b0e6600f408f853d0ab61644066859705be13dc27c8809023607ac19683af0566159c03d845d04d502ae11e854b0e6614f42ad85a90199024e1f883a881230a8413b40818102094a01fc0010cda1c640c78701007e09542e886cd0fda088c0d387b0811713740c1403f8e161fa434d870100021c64336818f0b8a1064366803f0dea008c38f878f09b2115c38e848703a6086c40e85630b9201061b084d6807f1c6420c80010cda063c221853b0d3604dc38086e50d6e170c1ac84dd0fb2002426b878f08ca1c7c0db802f04a60ab40fe82df039615642d780590e5e1cf4049808b0c8203ec11d402f8e020d6438c841909ba19b4000818f0a761f6400484d70f1e1c7c2218465070a02fc10c82f50b92058421a81f702d613c40e04009846617b2000c00902be002400086250c3e1864303803f005e188201fc2c1094e20a43e080410a2e00e427583f30ae2079407a402f87c6002600082d90012024401780e5007e02b405582c10cc2199c32f83ed077e004c27484ad0a1d02ae16c80ad07d605a41f6879f0a2e13b427480130dda1bbc33b84a7051614cc378401387960e5c079800b00260bd43a5403f80020024072802f007e0b0416186610b4a0fb40aa81ef0e7602aa01fc001001203940178091018e05240b483ed0f3e145c26784ed033a00fc04a86ef0cee05fc058403f818e00040048091005e03940a4816907da145c3cf84cf09da0674266844f007e02c600480e5005e05a41f68517094e02c20cec70d0cca12bc2d381d082930fac063816907da1e7c1ac83970a2e13a40d080350a36053c10784cd07da0e5c0e78271095e0552020c4e9008103960ab802f8122002400082d904f2052427484eb005e142c16082c5058619842d2854900c605540e783510cbe02b4209402f84f2052427584e9099a130c048800900020b64063819d005e02b407886ef07da) (ReplayFast.packedGroup 6 0x15a2017c7010002063c00780c7072e0d6436687b1083203dc26e802f088611941c783e9004703c406e40178032003c00b84e1004605741f6850f094e00dc00783ed09c2143c253803b09b203ea01dc5370a961cfc3c682fb0002003c1f684e10a1e129c07d818f083210d40bc85c901ca010201bc6f108ae1afa011c00f0002031c018811a8043003c27087750f3e14441f586fd095a00540538080802f1e3c000818f0032005c01086f5012a14dc406854b075a1cfc01184fd0d9a043c389841901a212042b5844280431c040078001079a136c1cb83590126065a00bc7010d361714000818f0032003c01b80170dea025429b880d0a960eb439f878d05f6008c27e86cd021e1c4c20c8493090210d402785c907d20d7c1d580eb01f1005e26d801709a6008412940378e021714000818f001e08bc12980af00421bd404a8537101a152c1d6853d0e7e0334098860105421404011c4d90e26043c3664021879a136c1cb835909ae108417c40198032199c00c87190df6003c0428695050219fc165879e803300640ed80190cda09fc0078001018e1384011865307da00c4147828d0502143c32f85e70c4e194425683d500e6026c26384990752152200cc00f0002031c00c81b7010a008c01282cb045e169c0104025804a0a14148866e804b052434c402183760774010808f07da146425684af027e0094142829100be090c337402583ba06ec13f869905021a0c11783a703c609dc02a8045042e03b403b8351050d00861cb8359006a0fb41cb874b06b2063c1c780bf0182008428c82d103e6091409f8217027605cc17a806f0f3500861e784af00c604fc10b8173004201bc17a816f0351008e347829100f5006613f800f0002031c2798019010a01ec1f680310f3e143c16584ad094e048c0118073098e20ac16882cb003e07ca011c08b051e0a042f4401f87aa01cc09f850309b2104c1a8807500d2126c08b8115038601fa00cc4f304fe0fe42e2869b051e0a34140860104be1904342879503b2078c0a6821700a2045407680e9063605d4212826f06a2013a007c001007e00f400780190dde199c38280950582095428f8005003e20341da83b70e2e17ec153800c803f0b0412a851f000a09fc006871701aa0a2c01b867e801b138408e4005801a00141924019801e00fc000801f0032198a00fc00f007a00fc00f80230cbe025440683ad076a0edc33585e709c20a9c029850109b21c82011c00f007e0064000401f801e00f401f800104fe006432f8095003e19ac07e8071076a1fd414a816102c6141c31380550b2208543e8401f807a000401f800f0032197c13f84e1003e0aec32882cf05121d942f380530e41007e27085b10b4a198428983e707e6084c03182eb029604ac1fe85e68033031c0c782c104aa092c26484cf04661f040c180fa801f00f401f8001001e1c14331818f0032051c25384430d8610640b640198cc61a4413f8085051e0a4414682810bee1c2431b867b059608bc2c381d904ee04342d383bd01da078c0ba805b0015003e01e800f003e1bbc00c8694803f0094007803d007e00040cc818f003e099400c86bf08a21bb420c8443094e008a00fc00f003e14dc00c854b0e7e1a243c682fb021e1a4c0e98090803f00fc012801f05a20b4c2708001031e003c01e81990d1a1ba43b0805d0046129c2cf8165088610640804025801e00f432980190cbd007e01f8775001e03bc41780198a6e152c39f878d0e66156c2bd853d0002066409b801f004a0b8400c803b05be0c4c033822681df000401f8775001e00f40cc868d00471bc422b80ee801f00f401f800104fe021400786ef0d2a199c0ef8023051e0a3414085fb0c7619fc09e82cb045e04342c385a704ee0c940f180ed02ea085c3f5800a810b132c26184cd09c213b412d8166801f00f401f8001010a076c0c7808f001e04d4165815b02cf1a64142866e82b7008c0a4c2810d05003e0068005001e17040118354826b00f4047809503b606ec13f8001026a1a6403883b50fea0a1414a81630a0e19bc315859103c613d410b80510fa504d601182810f021a0c0f183a7042e05d402281a8811f1a3414886f2810b09fc01f8001018e023c042825d0ca61694147828d0502179c313865103b207c432c81af070608dc074827b0372040c2bb813388a21992042c08f007e0b2c042800d000a003c1aa82810ebd021601e803f011e0b2c09180950002063c06384f300f6021425380a90b3e0522091c68d050219da047c27f007e00043ba808f0ca60a3c14682810bce189c32881d90b0e0e0c02a817504de040c2bb872082070f241ee8548811f00fc3ba8084811719bc14485ea810b031c000803f09e601ec417828101f600040c7803f0832136429d859902420e240ca407b80f61a3a02dc2170932145201ec03f000200f402d86670e0a0b0412a80850e1a022c38b80d5006e19fc145844b0e2a088c17382a30c761d1423b87b88117000433382550582138426d878b0c7217ec31d808f02660a4c11e854b0a7a0334057820d04a1021602d8705000200f43338255007e031c04280d501161c5411181b305b60184103408b80b6056201bc255024600dc0c5408589ba000412a82c10a3e1bec270878b0c72040c28985fb0c760fc40478133052608f42a5853d019a02bc12684d30466))) (q (q (ReplayFast.packedGroup 6 0x7c3748303002205a200fc0ad06c6015c2fa4011801e13ac27484c3099606640be400d8006050c007400987320022002c2c104ae098c0064003800200ac14c800307360842001c1d7065604140cd802b000a002c02e829907320a0c20c801109860a640158199001e116c14d80e1102216b434e86bb0d96129c1c085f101fe14642c585950b3607cc08f855f0e9a0194001400b86560414007805f0531001e25385dc800b003c13f80850522001400f802503ba06ec0ed85c1059608bc21f810d04ee0e9c0f180e701da010c02a80a10016204c1988335000e00b200fc32b0532003c02f801e800b0a0400780010b9600142e682cb0eea0aba015c05d00560414007829907da02f41c784cd00360a6a015c32b03ae00ac082401f84fe0214147828d0502076c2f386270ca212542bb801f020500ae01e802b00ba012c0cd800f00c202f400884c7006a0e3c1f383f30832003c22d829b0d96129c1da8443101a0f942c68193011218bc095806303ce122c06c806f097500461b2841908b60042030c00f00bf066414d80e10039012e02e802b017a003c0428291009600940dd81dd0b820b2c1d381e30142010c0a280d880970a34148827f084e136422c815309fd00f6015828300ba003c082800986b2013c26e8419017a16cc1c7800909ae13a4285804b0aba00f2027c4dd009d00ae00784590055000e14081190402000c297405d8002084202dc2570062064c3b5400f8e0200042f0866d001e0174312400f817a171412c818f001e016a02ec15700021784380866d017a171413e805384b2063c007805280b7174412782310635014e29d8009049d014612c818f04a1013e18387c6809b063c05c404b89ba0de41bb83a302d5011e1f98062808b05ac1bc404189d60fc428c403f851611e43fd403d813a0bd201dc36706d20bec0448833086900c60a8814100c500be05e8582804713ac1f8850e804313640bb877a803f06e40e4401d89c2129c2438275096e01d425c401982f201340164003847a08ec00e808d0005004e097811080231b0c35f86cb076a13e42ca85910e9a141c11d811306cd003e0238259031e094412781250b12042c06b40058bbe173a000c001001e004401d80130df6199c1f682c104aa144c28f84cf000a00ba009c011001e00ec00080c700460fb400c8659003e004c32f85370a961cfc0878665073a068a009c001002200ec00780c700460fb400c865906b2004c099401f87da006400f866b05160a5414b86510c4e179c15d82150e51007e1f680190042197c13f85a509c21d6c3cf85b1095a129c15d81ef0ca2007c14485e6804300c4010866b052e179a011c0230cc100ee008800f0002031c2e2866d0e321c040c7803b0e2600f437a839706b2112c38e859f00c2055401f834f07d2013a01fc06102aa09540c7838f0182084c39281ad009601bc20a403d8002004433682550e32063c0c58685018e1c042e2803d00761c4c0d886cc807b171413f828901b6180201dc255031e17440c185c900c21794264820a805f183c1058155044206ca011c18f0582095400c825104960fbc0624021872e053c1e781a08033063c16082550ac2144a009c0c309ba13a427580228023006400880130e1a008437785370a961cfc08786c68043004400787190df60fb401040138022199c00787190df60fb400c800100261c5c01086ef0a6e152c399873f0b221e3427b82fb08de10e40bc8171064a01ac3144021872e01ac3a540138022199c00787190df60fb400c80c709c200c426c875b0f3e1bbc1688095101a02a41d681d5090213f2008c0190026004432f85370a961cfc0108665021e1962010c0130022197c00c85370a961cfc3c682fb0e661644330866d001e000420c80210cd613dc237842f01be130c3138475003619a2010c0130022197c00c8653000214dc2a5873f0f1a0bec399855b0cda008426c81d3055a08e433481090c4d0046009866d018e097400780010cc20fb41cb852d005e0044332844b0cd200de253803a8023106426e81830022005a017c66107da0e5c3a586590a5a062421e8133002f0d6426e87d90706020c03e84d7068615b4274854880270064000818f002e00bc00980370d1a14dc2a5873f0d12043c04f8692806f00040c78037094e00f407d8001031e106401f86f10dbe1ac436480950a6e20341b185450a961ccc1dd83b1023e14f439f85910f1a13dc17d831308de0df4067842f087204b405784c90b92048412980790d020ab4184403f88ae000435f85370a961ccc39f85910f1a13dc17d846f08ea037c317403d8d96115c38d4037801e00ec00086ff0dd214dc2a587330e7e16443c684f705f611bc21486f90eaa037c253863508ea1bf2009c01309ba00bc01b84a701f500de000802f031e004c26284dd006e003c26187d4806f1be401b84a708961bf201bc17b0891004e0178001031e003c05883ed072e0d641c7874b002612b4253843b01f60d641cb83ed071e02fc3a587d9012600dc17a4013801e00040c7839706b200d42218165083e0be41df8012807706143ea403789d603cc06e402f802e00040c780190d6e1b9434d871f005e1bd404a8537103e152c39983bb076214f439f85910f1a13dc17d846f08521c4c20c842f0872037c36684c90b92190418980ab00f211c4067812d0272) (ReplayFast.packedGroup 5 0xc0ac4007800607ea002c06b0b65000e000800f0006001400386610b96181c2d2800b001219a2005c39b07da129c00d80370e62145c26681f90176018a004c129000f00140078007031e00341f6800b017a09641cd8356800f0014001800f0002171c30c80bd07da0e6c1c78611099a038a002c0070cb204cc0028003000e181c330800f001219a42538223106203d4011847b0a9100260038128800b001c331800f0cc200042e580030c0e1964002866b0b4a196c32a85a30ca6076c00e86650832005415684570cd2129c3aa81890012197c2f883b506c6004c2ca85910572179c328874d0a0e02240f8823b06ce01240b182fb003210d41c184c9098e02dc07480868013129c3aa8189083219841cc801700120fc4296401d800e049a00ac007000a076c331800f0cc200042e580030c0e1964335841908ae19a425380410012197c2f883b50b2a16442c9874d0a0e15ec11d836702c60bec188843507f6130c0694009894e1d540c48419031a0e641ac804f09ba0e0c02c809d033a0112003c009031e00340078007017a096400a40078012063c0008006801300340028003001e00042e386230c3602f4004860b0582095c01784b30aba098c30484d30992133c26a823300b60a2c3e0801d063218843088617076a028c27c861d0b22141c01d40098006167430686130002171c007801f055a0b2c30480130c2e00240af4013852217c41da858b0b2a203401f811f0abe026404682dd00260b7a00fc0030c220a7c001800f0002171c148861108ae188405e8419001220a430b85f1076a16542c885930e9a141c2bd823b06ce058c17d8311086a0fec26484c307ce0fd2006c0030c32063c058800e800b001400786610006181c32c800d034500462a980470a2500362d284e1094e032c0ff80f5004615fc25c4005801e1384001800b001a0b043e08257000a16c413182a500620bb4026822900da186431080bd0966157406b84d3099208cc18c8029004e184421a844d0c390036005800f001a02f40088259031e005612784d3002a08b407d401d817a0e642d980a505e9005626484d3031e0b8c0724011801a000c0af8003001e184422b80e1003a1882006c00b0006003c30c80b30dfa00341688081031e096420c853b004208ac01c85c9016a014a006c0030c32063c12c80510496147c05a84d309920d1417180808017000400185c7031e001e007800d0eaa002c003400d8ba611442ec400b88ae174a001c10500ba000c00782c1001602f425984cf0301002e00780030582017412b826300160b6437f800d099e13b427484eb0966080c1258015016a1c8c0a881910616)) (q (ReplayFast.packedGroup 3 0x190c323845108ae116c324864d0c0a00143e18002800b1064001c64b0003000400186fb0e32176c33380bd000a1c141f6839b00d60e4a002c0030df6199c00085db017a1c6400282c104ae12cc13184cf000e1db400840058006001438684510d8d001600186fb0002176c3338007000a1bbc34a8719017a0964064867f05021b6c35685bb00121c540058089012e17ec0068717076a004c2f8803f055a16440b1824d0a0e134c264862d06cd003612c80bd09c2136424384ff01a2041c06b8033009209d2005c00300121c5437d80010bb6199c00380050dde1a5438c80bd04b2032433f8281101a0ed405487168013) (ReplayFast.packedGroup 0 0x10c9e)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1925586 : (runProg 6 (evenMask 217) (s1925586,get4 s1925586 0) p1925586).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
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
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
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
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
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
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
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
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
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
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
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
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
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
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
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
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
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
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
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
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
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
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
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
  intro h28 h44 h58 h60 h64 h90 h100 h128 h188
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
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
  have u59 := (R (R (R u60 (R (R (R Z3075 u28 28) u44 44) u58 58) 60) u64 64) u188 188)
  have u52 := (R (R (R u60 (R (R (R Z3078 u28 28) u44 44) u58 58) 60) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have u116 := (R u52 Z2647 52)
  have u61 := (R u59 (R u57 Z2919 57) 59)
  have u41 := (R u59 (R u57 Z2921 57) 59)
  have u25 := (R u59 (R u57 Z2922 57) 59)
  have u123 := (R u59 Z2999 59)
  have u63 := (R u60 (R u59 (R u57 Z3000 57) 59) 60)
  have u51 := (R u60 (R u59 (R u57 Z3001 57) 59) 60)
  have u43 := (R u60 (R u59 (R u57 Z3002 57) 59) 60)
  have u27 := (R u60 (R u59 (R u57 Z3003 57) 59) 60)
  have good : Claims4 f s1925586 := ⟨⟨⟨⟨⟨(R u1 Z5 1),Z1187,(R (R Z2461 u44 44) u64 64),(R Z3979 u63 63)⟩,⟨(R u65 Z424 65),Z1501,Z2784,Z4061⟩,⟨Z688,Z1755,(R Z3207 u128 128),(R (R Z4146 u43 43) u63 63)⟩,⟨(R Z914 u90 90),Z2201,Z3823,(R Z914 u90 90)⟩⟩,⟨⟨(R u65 Z63 65),Z1225,(R u121 Z2529 121),Z3995⟩,⟨Z477,Z1536,Z2833,Z4084⟩,⟨(R u71 Z740 71),(R u101 Z1895 101),Z3328,(R u71 Z740 71)⟩,⟨Z1001,(R u37 Z2285 37),Z3902,Z1001⟩⟩,⟨⟨Z164,(R (R Z1313 u25 25) u58 58),(R (R Z2641 u116 116) u123 123),(R Z4016 u63 63)⟩,⟨Z538,Z1586,(R (R Z2911 u116 116) u128 128),(R (R Z4106 u43 43) u100 100)⟩,⟨Z790,(R u37 (R u7 Z1962 7) 37),Z3443,Z790⟩,⟨(R Z1073 u69 69),Z2358,Z3936,(R Z1073 u69 69)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z1446 u90 90) u124 124),(R u101 Z2734 101),(R (R Z4042 u27 27) u43 43)⟩,⟨Z598,(R (R Z1632 u28 28) u64 64),(R u121 Z3132 121),Z4125⟩,⟨Z859,(R u121 Z2106 121),Z3620,Z859⟩,⟨Z1125,Z2378,(R Z3959 u63 63),Z1125⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z1209,Z2472,Z3983⟩,⟨Z440,Z1506,Z2791,(R Z4067 u100 100)⟩,⟨Z696,(R Z1760 u100 100),Z3252,Z4151⟩,⟨Z947,Z2211,Z3868,Z947⟩⟩,⟨⟨(R u65 Z70 65),Z1231,(R u52 Z2553 52),Z4001⟩,⟨(R Z487 u90 90),(R Z1547 u90 90),Z2839,Z4091⟩,⟨Z754,(R u101 (R Z1904 u69 69) 101),Z3339,Z754⟩,⟨(R Z1019 u116 116),(R u101 Z2317 101),Z3910,(R Z1019 u116 116)⟩⟩,⟨⟨Z184,Z1388,(R Z2646 u123 123),(R Z4028 u90 90)⟩,⟨Z548,Z1591,(R u121 Z2934 121),(R Z4110 u100 100)⟩,⟨Z797,(R u101 (R u71 Z1999 71) 101),Z3566,Z797⟩,⟨Z1103,Z2365,Z3941,Z1103⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z1470 u25 25) u61 61),(R u101 Z2745 101),(R Z4046 u27 27)⟩,⟨Z631,(R Z1655 u128 128),(R u121 Z3142 121),(R Z4132 u43 43)⟩,⟨Z875,(R (R (R Z2140 u41 41) u44 44) u58 58),Z3665,Z875⟩,⟨(R u7 Z1132 7),Z2409,Z3964,(R u7 Z1132 7)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1215,(R Z2484 u128 128),(R Z3987 u100 100)⟩,⟨Z453,Z1513,Z2795,Z4072⟩,⟨Z700,(R u52 Z1830 52),(R (R Z3259 u123 123) u128 128),Z4156⟩,⟨Z958,(R Z2220 u123 123),Z3876,Z958⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R u121 Z1276 121),(R Z2589 u116 116),Z4007⟩,⟨(R (R Z519 u27 27) u43 43),Z1556,Z2855,Z4095⟩,⟨Z770,(R u101 Z1933 101),Z3386,Z770⟩,⟨Z1023,Z2335,Z3920,Z1023⟩⟩,⟨⟨Z287,(R Z1392 u123 123),(R u60 (R u52 Z2661 52) 60),(R Z4034 u27 27)⟩,⟨(R (R Z572 u28 28) u44 44),Z1597,(R u121 Z2942 121),(R Z4116 u43 43)⟩,⟨Z801,Z2052,Z3593,Z801⟩,⟨Z1108,Z2369,Z3947,Z1108⟩⟩,⟨⟨(R u71 Z368 71),Z1489,Z2762,Z4052⟩,⟨(R Z646 u69 69),(R u37 (R u1 Z1666 1) 37),(R u121 Z3150 121),Z4136⟩,⟨Z894,Z2162,Z3710,Z894⟩,⟨(R u71 Z1163 71),Z2420,Z3970,(R u71 Z1163 71)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1221,(R u121 Z2516 121),(R Z3991 u43 43)⟩,⟨Z460,Z1528,Z2799,Z4077⟩,⟨(R u7 Z707 7),(R u101 Z1889 101),(R Z3263 u123 123),(R (R Z4161 u51 51) u63 63)⟩,⟨Z970,Z2253,Z3896,Z970⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R Z1282 u90 90),(R Z2593 u116 116),Z4011⟩,⟨Z525,Z1582,(R (R Z2907 u116 116) u128 128),(R Z4102 u63 63)⟩,⟨Z778,(R u101 Z1938 101),Z3427,Z778⟩,⟨Z1058,Z2345,Z3928,Z1058⟩⟩,⟨⟨Z293,Z1428,(R u60 (R u52 Z2665 52) 60),(R (R Z4038 u27 27) u100 100)⟩,⟨Z594,Z1606,(R u121 Z2977 121),Z4121⟩,⟨(R u65 Z840 65),(R u121 Z2093 121),Z3615,(R u65 Z840 65)⟩,⟨Z1114,Z2373,Z3954,Z1114⟩⟩,⟨⟨Z387,Z1497,Z2776,(R Z4057 u43 43)⟩,⟨Z682,(R u101 (R u65 Z1704 65) 101),(R (R (R Z3181 u58 58) u61 61) u64 64),(R Z4141 u43 43)⟩,⟨Z906,Z2167,Z3759,Z906⟩,⟨(R u71 Z1172 71),Z2435,Z3974,(R u71 Z1172 71)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1193,Z2462,Z3980⟩,⟨(R u65 Z427 65),Z1502,Z2786,Z4063⟩,⟨Z690,Z1756,(R Z3208 u128 128),Z4147⟩,⟨(R Z915 u90 90),Z2203,Z3854,(R Z915 u90 90)⟩⟩,⟨⟨(R u65 Z64 65),Z1226,(R u121 Z2532 121),Z3997⟩,⟨Z479,Z1540,Z2834,Z4086⟩,⟨(R u71 Z742 71),(R u101 Z1896 101),Z3331,(R u71 Z742 71)⟩,⟨Z1002,(R u101 Z2304 101),(R Z3905 u27 27),Z1002⟩⟩,⟨⟨Z178,(R (R Z1314 u28 28) u58 58),(R (R Z2642 u116 116) u123 123),(R (R Z4017 u27 27) u90 90)⟩,⟨Z540,Z1588,(R u121 Z2931 121),(R Z4107 u100 100)⟩,⟨Z794,(R u37 (R u7 Z1973 7) 37),Z3449,Z794⟩,⟨(R Z1075 u69 69),Z2359,(R Z3937 u63 63),(R Z1075 u69 69)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z1447,(R u101 Z2736 101),(R Z4043 u27 27)⟩,⟨Z599,Z1649,(R u121 Z3136 121),Z4129⟩,⟨Z864,(R u121 Z2109 121),Z3632,Z864⟩,⟨Z1126,Z2380,Z3960,Z1126⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1210,Z2476,Z3984⟩,⟨Z443,Z1507,Z2792,Z4069⟩,⟨Z697,(R Z1761 u100 100),Z3253,(R Z4152 u63 63)⟩,⟨Z948,Z2214,Z3873,Z948⟩⟩,⟨⟨(R u65 Z71 65),Z1232,(R u52 Z2554 52),Z4002⟩,⟨(R Z490 u90 90),(R Z1551 u90 90),Z2841,Z4092⟩,⟨Z758,(R u37 Z1910 37),Z3351,Z758⟩,⟨(R Z1020 u116 116),Z2325,Z3914,(R Z1020 u116 116)⟩⟩,⟨⟨(R Z189 u100 100),(R Z1389 u123 123),(R u60 (R u52 Z2658 52) 60),(R (R Z4029 u51 51) u90 90)⟩,⟨Z551,Z1592,(R u121 Z2939 121),(R Z4112 u100 100)⟩,⟨Z798,(R u101 (R u71 Z2000 71) 101),Z3569,Z798⟩,⟨Z1105,Z2366,(R Z3943 u27 27),Z1105⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z1472 u25 25) u61 61),(R u101 Z2746 101),(R Z4048 u27 27)⟩,⟨Z632,(R Z1656 u128 128),(R u121 Z3143 121),Z4133⟩,⟨Z879,(R (R (R Z2141 u41 41) u44 44) u58 58),Z3668,Z879⟩,⟨(R u7 Z1137 7),Z2411,Z3965,(R u7 Z1137 7)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1217,(R Z2485 u128 128),Z3988⟩,⟨Z454,Z1517,Z2796,Z4073⟩,⟨Z701,(R u52 Z1834 52),(R (R Z3260 u123 123) u128 128),(R Z4157 u63 63)⟩,⟨Z961,(R Z2221 u123 123),Z3878,Z961⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R u121 Z1277 121),(R Z2590 u116 116),Z4008⟩,⟨Z520,(R (R Z1579 u27 27) u63 63),Z2856,Z4096⟩,⟨Z771,(R u101 Z1934 101),Z3390,Z771⟩,⟨Z1051,Z2340,Z3922,Z1051⟩⟩,⟨⟨Z288,(R Z1393 u123 123),(R u60 (R u52 Z2662 52) 60),(R Z4035 u27 27)⟩,⟨Z578,Z1598,(R u121 Z2943 121),(R Z4117 u43 43)⟩,⟨Z803,Z2057,Z3610,Z803⟩,⟨Z1109,Z2370,(R Z3948 u100 100),Z1109⟩⟩,⟨⟨(R u71 Z369 71),Z1494,Z2764,(R Z4053 u100 100)⟩,⟨(R Z647 u69 69),(R u101 (R u65 Z1692 65) 101),Z3158,Z4138⟩,⟨Z897,Z2164,Z3713,Z897⟩,⟨(R u71 Z1165 71),Z2427,Z3971,(R u71 Z1165 71)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1222,(R u121 Z2519 121),Z3992⟩,⟨Z467,Z1529,Z2802,(R Z4078 u63 63)⟩,⟨(R u7 Z722 7),(R u101 Z1890 101),Z3319,Z4163⟩,⟨(R u52 Z983 52),Z2256,Z3898,(R u52 Z983 52)⟩⟩,⟨⟨Z155,(R (R (R Z1310 u25 25) u28 28) u58 58),Z2632,(R Z4012 u51 51)⟩,⟨Z526,Z1583,(R Z2908 u116 116),(R Z4103 u100 100)⟩,⟨Z785,(R u101 Z1939 101),Z3433,Z785⟩,⟨Z1067,Z2346,(R Z3929 u51 51),Z1067⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z1437,(R u60 (R u52 Z2667 52) 60),(R Z4039 u27 27)⟩,⟨Z595,Z1614,(R u121 Z2978 121),(R Z4122 u51 51)⟩,⟨(R u65 Z843 65),(R u121 Z2096 121),Z3616,(R u65 Z843 65)⟩,⟨Z1121,Z2374,(R Z3955 u51 51),Z1121⟩⟩,⟨⟨(R u1 Z398 1),Z1498,Z2780,Z4058⟩,⟨Z683,Z1712,(R (R Z3184 u58 58) u64 64),(R (R Z4142 u43 43) u51 51)⟩,⟨Z909,Z2168,Z3762,Z909⟩,⟨(R u71 Z1174 71),(R (R Z2456 u44 44) u64 64),(R Z3975 u51 51),(R u71 Z1174 71)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1197,Z2463,(R Z3981 u90 90)⟩,⟨(R u65 Z430 65),Z1504,Z2788,(R Z4064 u63 63)⟩,⟨Z691,Z1757,Z3209,(R Z4148 u51 51)⟩,⟨(R Z916 u90 90),Z2205,Z3861,(R Z916 u90 90)⟩⟩,⟨⟨(R u65 Z65 65),Z1227,Z2537,(R Z3998 u63 63)⟩,⟨Z481,Z1541,Z2836,(R Z4088 u43 43)⟩,⟨(R u71 Z745 71),(R u101 Z1898 101),Z3333,(R u71 Z745 71)⟩,⟨Z1017,(R u101 Z2310 101),(R Z3906 u27 27),Z1017⟩⟩,⟨⟨Z179,Z1373,(R (R Z2644 u116 116) u123 123),(R Z4019 u90 90)⟩,⟨Z541,Z1589,(R u121 Z2932 121),(R Z4108 u100 100)⟩,⟨Z795,(R u101 (R u71 Z1988 71) 101),Z3563,Z795⟩,⟨Z1076,Z2361,(R Z3938 u63 63),Z1076⟩⟩,⟨⟨Z334,(R Z1468 u25 25),(R u101 Z2740 101),(R Z4044 u27 27)⟩,⟨(R Z621 u5 5),Z1653,(R u121 Z3137 121),(R Z4130 u63 63)⟩,⟨Z866,Z2117,Z3641,Z866⟩,⟨Z1127,Z2381,Z3961,Z1127⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1212,(R Z2482 u128 128),Z3985⟩,⟨Z450,Z1511,Z2793,Z4070⟩,⟨Z698,(R Z1813 u100 100),Z3257,(R Z4153 u51 51)⟩,⟨Z950,(R Z2217 u123 123),Z3874,Z950⟩⟩,⟨⟨Z87,Z1233,(R u52 Z2557 52),Z4004⟩,⟨(R Z491 u90 90),Z1553,Z2843,(R Z4093 u51 51)⟩,⟨Z764,(R u37 Z1913 37),Z3382,Z764⟩,⟨(R Z1021 u116 116),Z2329,(R Z3915 u100 100),(R Z1021 u116 116)⟩⟩,⟨⟨Z284,(R Z1390 u123 123),(R u52 Z2659 52),(R Z4030 u90 90)⟩,⟨(R (R Z569 u28 28) u44 44),Z1594,(R u121 Z2940 121),(R (R Z4113 u63 63) u100 100)⟩,⟨Z799,Z2011,Z3570,Z799⟩,⟨Z1106,Z2367,Z3944,Z1106⟩⟩,⟨⟨(R u71 Z366 71),Z1474,Z2748,(R (R Z4049 u27 27) u63 63)⟩,⟨Z635,(R Z1657 u128 128),(R u121 Z3144 121),Z4134⟩,⟨Z882,(R (R Z2143 u44 44) u58 58),Z3670,Z882⟩,⟨(R u71 Z1158 71),Z2414,Z3967,(R u71 Z1158 71)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z1219,(R Z2486 u128 128),Z3989⟩,⟨Z456,Z1518,Z2797,(R Z4074 u51 51)⟩,⟨Z702,(R u52 Z1837 52),(R Z3261 u128 128),(R Z4158 u51 51)⟩,⟨Z964,(R Z2222 u123 123),Z3879,Z964⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R u121 Z1279 121),(R Z2591 u116 116),(R Z4009 u43 43)⟩,⟨Z522,Z1580,Z2859,Z4100⟩,⟨Z775,(R u101 Z1936 101),Z3424,Z775⟩,⟨Z1053,Z2341,(R Z3924 u43 43),Z1053⟩⟩,⟨⟨Z290,Z1425,(R u52 Z2663 52),(R Z4036 u27 27)⟩,⟨Z588,Z1603,(R u121 Z2944 121),Z4118⟩,⟨Z804,(R Z2059 u100 100),Z3613,Z804⟩,⟨Z1112,Z2371,Z3950,Z1112⟩⟩,⟨⟨(R u71 Z370 71),Z1495,Z2768,Z4055⟩,⟨(R Z651 u69 69),(R u101 (R u65 Z1698 65) 101),(R (R (R Z3179 u58 58) u61 61) u64 64),(R Z4139 u63 63)⟩,⟨Z902,Z2165,Z3715,Z902⟩,⟨(R u71 Z1169 71),Z2430,(R Z3972 u43 43),(R u71 Z1169 71)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1223,(R u121 Z2523 121),Z3993⟩,⟨Z470,Z1534,Z2803,(R Z4079 u100 100)⟩,⟨(R u71 Z736 71),(R u101 Z1891 101),Z3321,(R Z4164 u63 63)⟩,⟨(R u52 Z986 52),(R (R Z2270 u100 100) u124 124),Z3899,(R u52 Z986 52)⟩⟩,⟨⟨Z159,(R (R (R Z1311 u25 25) u28 28) u58 58),Z2636,Z4013⟩,⟨Z529,Z1584,(R Z2909 u128 128),(R Z4104 u100 100)⟩,⟨Z787,(R u101 Z1940 101),Z3437,Z787⟩,⟨(R Z1070 u69 69),Z2348,(R Z3930 u51 51),(R Z1070 u69 69)⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z1443 u90 90) u124 124),(R u37 Z2710 37),(R Z4040 u27 27)⟩,⟨Z596,(R (R Z1628 u28 28) u64 64),(R u121 Z2980 121),(R Z4123 u51 51)⟩,⟨(R u65 Z845 65),(R u121 Z2100 121),Z3618,(R u65 Z845 65)⟩,⟨Z1123,Z2375,Z3956,Z1123⟩⟩,⟨⟨(R u65 Z415 65),Z1499,Z2781,Z4059⟩,⟨Z685,Z1726,(R Z3205 u128 128),(R Z4143 u43 43)⟩,⟨(R Z911 u90 90),Z2169,Z3763,(R Z911 u90 90)⟩,⟨(R u71 Z1175 71),(R (R Z2458 u44 44) u64 64),Z3976,(R u71 Z1175 71)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1202,Z2465,(R Z3982 u27 27)⟩,⟨Z436,Z1505,Z2790,Z4066⟩,⟨Z694,Z1758,(R Z3210 u128 128),Z4149⟩,⟨Z945,Z2207,Z3866,Z945⟩⟩,⟨⟨(R u65 Z69 65),Z1228,Z2541,(R Z4000 u27 27)⟩,⟨Z484,Z1542,Z2837,Z4090⟩,⟨(R u71 Z751 71),(R u101 Z1901 101),Z3337,(R u71 Z751 71)⟩,⟨(R Z1018 u116 116),(R u101 Z2311 101),Z3908,(R Z1018 u116 116)⟩⟩,⟨⟨Z181,Z1384,(R (R Z2645 u116 116) u123 123),(R (R Z4022 u90 90) u100 100)⟩,⟨Z546,Z1590,(R u121 Z2933 121),(R (R Z4109 u51 51) u100 100)⟩,⟨Z796,(R u101 (R u71 Z1997 71) 101),Z3564,Z796⟩,⟨Z1083,Z2362,Z3940,Z1083⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z1469 u25 25) u61 61),(R u101 Z2742 101),(R (R Z4045 u27 27) u51 51)⟩,⟨Z628,(R Z1654 u128 128),(R u121 Z3138 121),(R Z4131 u63 63)⟩,⟨Z869,(R (R (R Z2138 u41 41) u44 44) u58 58),Z3663,Z869⟩,⟨Z1128,Z2382,(R Z3963 u27 27),Z1128⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1213,Z2483,Z3986⟩,⟨Z452,Z1512,Z2794,(R Z4071 u43 43)⟩,⟨Z699,(R Z1814 u100 100),(R (R Z3258 u123 123) u128 128),Z4154⟩,⟨Z952,(R Z2219 u123 123),Z3875,Z952⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R u121 Z1274 121),(R Z2588 u116 116),(R Z4005 u100 100)⟩,⟨Z493,Z1555,Z2850,(R Z4094 u51 51)⟩,⟨Z768,(R u101 Z1932 101),Z3384,Z768⟩,⟨(R Z1022 u116 116),Z2332,(R Z3916 u100 100),(R Z1022 u116 116)⟩⟩,⟨⟨Z285,(R Z1391 u123 123),(R u52 Z2660 52),(R (R Z4033 u63 63) u90 90)⟩,⟨(R (R Z570 u28 28) u44 44),Z1595,(R u121 Z2941 121),Z4115⟩,⟨Z800,Z2051,Z3589,Z800⟩,⟨Z1107,Z2368,Z3945,Z1107⟩⟩,⟨⟨(R u71 Z367 71),Z1487,Z2753,Z4050⟩,⟨Z644,(R Z1658 u128 128),(R u121 Z3149 121),(R Z4135 u51 51)⟩,⟨Z891,Z2161,Z3708,Z891⟩,⟨(R u71 Z1161 71),Z2418,(R Z3968 u100 100),(R u71 Z1161 71)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1220,(R Z2487 u128 128),Z3990⟩,⟨Z459,Z1519,Z2798,Z4075⟩,⟨Z704,(R u37 (R Z1888 u5 5) 37),(R (R Z3262 u123 123) u128 128),(R Z4160 u51 51)⟩,⟨Z969,Z2250,Z3881,Z969⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R u121 Z1280 121),Z2592,Z4010⟩,⟨Z523,Z1581,(R (R Z2906 u116 116) u128 128),(R Z4101 u63 63)⟩,⟨Z777,(R u101 Z1937 101),Z3425,Z777⟩,⟨Z1054,Z2342,Z3926,Z1054⟩⟩,⟨⟨Z291,Z1426,(R u60 (R u52 Z2664 52) 60),(R Z4037 u27 27)⟩,⟨Z593,Z1604,(R (R u121 Z2945 121) u123 123),Z4120⟩,⟨(R u1 Z817 1),(R Z2060 u100 100),Z3614,(R u1 Z817 1)⟩,⟨Z1113,Z2372,(R Z3952 u43 43),Z1113⟩⟩,⟨⟨Z386,Z1496,Z2771,Z4056⟩,⟨Z679,(R u101 (R u65 Z1703 65) 101),(R (R (R Z3180 u58 58) u61 61) u64 64),(R Z4140 u43 43)⟩,⟨Z903,Z2166,Z3756,Z903⟩,⟨(R u71 Z1171 71),Z2434,Z3973,(R u71 Z1171 71)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1224,(R u121 Z2525 121),(R Z3994 u51 51)⟩,⟨Z473,Z1535,Z2804,(R Z4080 u100 100)⟩,⟨(R u71 Z739 71),(R u101 Z1892 101),Z3322,(R Z4167 u63 63)⟩,⟨(R u52 Z989 52),(R (R Z2274 u100 100) u124 124),Z3900,(R u52 Z989 52)⟩⟩,⟨⟨Z161,(R (R (R Z1312 u25 25) u28 28) u58 58),Z2639,Z4015⟩,⟨Z535,Z1585,(R (R Z2910 u116 116) u128 128),(R Z4105 u100 100)⟩,⟨Z788,Z1957,Z3439,Z788⟩,⟨(R Z1072 u69 69),Z2356,Z3932,(R Z1072 u69 69)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z1444 u90 90) u124 124),(R u101 Z2729 101),(R Z4041 u27 27)⟩,⟨Z597,(R (R Z1629 u28 28) u64 64),(R (R Z2998 u90 90) u124 124),Z4124⟩,⟨(R u65 Z851 65),(R u121 Z2102 121),Z3619,(R u65 Z851 65)⟩,⟨Z1124,Z2376,Z3958,Z1124⟩⟩,⟨⟨(R u65 Z418 65),Z1500,Z2783,(R Z4060 u51 51)⟩,⟨Z687,Z1735,(R Z3206 u128 128),(R Z4145 u43 43)⟩,⟨(R Z912 u90 90),Z2198,Z3816,(R Z912 u90 90)⟩,⟨Z1182,(R (R Z2460 u44 44) u64 64),Z3978,Z1182⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1925586 ok1925586)
