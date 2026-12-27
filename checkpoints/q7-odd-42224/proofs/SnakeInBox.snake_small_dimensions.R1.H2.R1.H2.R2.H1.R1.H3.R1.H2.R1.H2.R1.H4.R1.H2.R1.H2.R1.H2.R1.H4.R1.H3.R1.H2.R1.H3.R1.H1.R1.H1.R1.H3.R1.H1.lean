import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1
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
private def s2478313 : Store4 := (node (node (node (node (node (lf 1161964990027153414) (lf 106114751733905) (lf 1585320401457348688) (lf 3178833)) (node (lf 1286293) (lf 140200686117051) (lf 136905372803241) (lf 85772107743256)) (node (lf 14966841503) (lf 745551) (lf 141303419314353) (lf 12483264570)) (node (lf 89464347826477860678582280) (lf 119311441764553) (lf 3383707) (lf 126458870415456))) (node (node (lf 40134926016521) (lf 1556630) (lf 128108474425541) (lf 3473761)) (node (lf 10330320810210796666888) (lf 11806208975238779502624) (lf 62129722712109) (lf 10201563160)) (node (lf 123705863954585) (lf 15906611405) (lf 140754200363224) (lf 14362001475)) (node (lf 102816082665643) (lf 9150593986187843240136) (lf 3424537) (lf 139654083887216))) (node (node (lf 647215) (lf 1126004373065261210) (lf 1071983720075411622) (lf 3482023)) (node (lf 50031738724379) (lf 55531042054213) (lf 130307497500845) (lf 94569274638376)) (node (lf 8265006124671624741008) (lf 101553901283135817486237712) (lf 1720444884026638398) (lf 14227767375)) (node (lf 7449468971) (lf 68725987057749) (lf 3522857) (lf 7449468971))) (node (node (lf 14027071633) (lf 12953559197) (lf 66527500509225) (lf 3539325)) (node (lf 8117288054694580748428) (lf 126458200178887) (lf 140203907735727) (lf 105564659515436)) (node (lf 1417381) (lf 990909030104334484) (lf 141303956119745) (lf 117661971955796)) (node (lf 26941055115281) (lf 1008927826794610844) (lf 3547567) (lf 26941055115281)))) (node (node (node (lf 1220749) (lf 7084346957107568115856) (lf 141302345490653) (lf 3408215)) (node (lf 1237015) (lf 140200686117039) (lf 9150666052579048063144) (lf 105563317338136)) (node (lf 53328528793625) (lf 1794253) (lf 2056419) (lf 12885549120)) (node (lf 128104984289447) (lf 136903762043081) (lf 3162383) (lf 139653010145376))) (node (node (lf 11342651529) (lf 35737953443865) (lf 1062975421309026468) (lf 3391845)) (node (lf 10330428900450345582600) (lf 141300197744829) (lf 68727060930637) (lf 105563585773596)) (node (lf 123705863938201) (lf 778319) (lf 140754200363224) (lf 1015875)) (node (lf 1417261) (lf 6376087579) (lf 3195163) (lf 1417261))) (node (node (lf 1695889) (lf 35738222026781) (lf 57731273498665) (lf 3375481)) (node (lf 1286173) (lf 125908377215173) (lf 1080994217999302828) (lf 11274936360)) (node (lf 2886000675) (lf 14430150867) (lf 1153061709118554334) (lf 15034081376)) (node (lf 11745452199) (lf 68725987057693) (lf 3522861) (lf 11745452199))) (node (node (lf 1812127763) (lf 35738356244527) (lf 128108608659625) (lf 3441023)) (node (lf 4228112411) (lf 12101424440460528091144) (lf 1974385) (lf 117659287601196)) (node (lf 56627600613411) (lf 188022797295686) (lf 3162371) (lf 131955623329876)) (node (lf 35737416572945) (lf 69825498701911) (lf 3342663) (lf 35737416572945)))) (node (node (node (lf 1613989) (lf 12617810068) (lf 9445746397716005126304) (lf 3539287)) (node (lf 10671562903) (lf 17114325179) (lf 1630363545496281130) (lf 13892780056)) (node (lf 53330676293661) (lf 1925339) (lf 991333) (lf 123158187999296)) (node (lf 1044931881915957384) (lf 123709622493337) (lf 3326223) (lf 15301836900))) (node (node (lf 110512261243017) (lf 1405189058732695592) (lf 1612349146718330918) (lf 3506535)) (node (lf 119307280507017) (lf 1153027620231151792) (lf 59930162339885) (lf 117658213859356)) (node (lf 106113677861009) (lf 1827023) (lf 16846250171) (lf 117661166649416)) (node (lf 90673421238059478307651620) (lf 14967070931) (lf 3522845) (lf 90673421238059478307651620))) (node (node (lf 113261375897744) (lf 35738221912093) (lf 66527500755017) (lf 3539321)) (node (lf 51129237020685) (lf 15369674949) (lf 62129856929839) (lf 123156577386536)) (node (lf 55528088969251) (lf 51132995510293) (lf 1148555359906676926) (lf 16107044943)) (node (lf 16040452263) (lf 121510733455517) (lf 3326271) (lf 16040452263))) (node (node (lf 46731190542357) (lf 69823350956063) (lf 136904835915945) (lf 10200743943)) (node (lf 6375858207) (lf 119310502125765) (lf 13577312605488510992432) (lf 131952938975276)) (node (lf 15503532199) (lf 119311441748119) (lf 3252619) (lf 123159664394326)) (node (lf 106114751783085) (lf 69825364418591) (lf 3457353) (lf 106114751783085)))) (node (node (node (lf 581639) (lf 12617810068) (lf 15772475619) (lf 3342687)) (node (lf 1253401) (lf 1581121) (lf 16040943787) (lf 125354526933016)) (node (lf 53330676293649) (lf 6241787981) (lf 827477) (lf 136352327729216)) (node (lf 32438613270563) (lf 136904298930377) (lf 3277079) (lf 15436054630))) (node (node (lf 1207006483456327693) (lf 1414164371881811994) (lf 1071984270166999238) (lf 3375473)) (node (lf 972865490711134344) (lf 565315) (lf 130307900350637) (lf 131951865233436)) (node (lf 7084274890716363292816) (lf 62128917192781) (lf 69826438225983) (lf 131954818023496)) (node (lf 8707709976289488486564) (lf 53332555817045) (lf 3375401) (lf 8707709976289488486564))) (node (node (lf 82209907429036952849055752) (lf 12953559227) (lf 62129454227497) (lf 3391869)) (node (lf 103914654638229) (lf 98531217821735768159698950) (lf 69826438324327) (lf 136350717116456)) (node (lf 125905692598437) (lf 119311307415701) (lf 141304358904001) (lf 1015887)) (node (lf 62125695688749) (lf 121510330736797) (lf 3440961) (lf 62125695688749))) (node (node (lf 117108525703317) (lf 11732696719620923834398) (lf 136904835899593) (lf 15301640199)) (node (lf 10671579287) (lf 8560226109437932765320) (lf 132507192074417) (lf 105565599039546)) (node (lf 89462576903014139050622984) (lf 999917878962176150) (lf 3350935) (lf 136353804124246)) (node (lf 106114751766697) (lf 8265145767599913156766) (lf 3244363) (lf 106114751766697))))) (node (node (node (node (lf 1220745) (lf 132504104607913) (lf 1585320401457348640) (lf 3211601)) (node (lf 14295474325) (lf 12953575599) (lf 132506789159081) (lf 92369177608216)) (node (lf 1318945) (lf 876623) (lf 9445818464107210014928) (lf 139650460008506)) (node (lf 89464347826477860678565896) (lf 136903762043093) (lf 3178765) (lf 131956428636256))) (node (node (lf 40134926082057) (lf 1360022) (lf 1062977070778040516) (lf 3490145)) (node (lf 10330428900450345598996) (lf 11806208975238511067168) (lf 68726792478765) (lf 139648178307096)) (node (lf 123708011454623) (lf 8707854109071898083468) (lf 17181909224) (lf 15301640259)) (node (lf 102266259734699) (lf 8265118743802991411352) (lf 3473689) (lf 16644014200))) (node (node (lf 9961593105864873607174) (lf 1126004372998013082) (lf 1908841) (lf 3506545)) (node (lf 10404368998033204142098) (lf 11953868503918762827842) (lf 1080994218402152620) (lf 102265856147496)) (node (lf 8265006124671490523280) (lf 132506252353741) (lf 141304358985967) (lf 14228774996)) (node (lf 7449468967) (lf 53332555767837) (lf 3162411) (lf 7449468967))) (node (node (lf 7674638256168252833928) (lf 12684992669) (lf 132506789404901) (lf 3359103)) (node (lf 4228128799) (lf 1646665) (lf 140203773485287) (lf 109962706092076)) (node (lf 15369347237) (lf 990910679573102740) (lf 141303419248833) (lf 123159530176596)) (node (lf 62125695672361) (lf 1826911) (lf 3178821) (lf 62125695672361)))) (node (node (node (lf 1351821) (lf 8855301943827497320616) (lf 123710025179297) (lf 3424599)) (node (lf 47830433718291) (lf 140200686117023) (lf 8855486620552901755048) (lf 10201096216)) (node (lf 53330676293663) (lf 1925325) (lf 1859795) (lf 13893107776)) (node (lf 792726454291169416) (lf 136903762043033) (lf 3211535) (lf 126459138850916))) (node (node (lf 13490135177) (lf 66524816023593) (lf 1062977070777794724) (lf 3359079)) (node (lf 119307280507029) (lf 141300197744817) (lf 68727060930605) (lf 109961632350236)) (node (lf 106113677893777) (lf 909391) (lf 17114816747) (lf 13422420040)) (node (lf 26941055131685) (lf 1558297154291458074) (lf 3244315) (lf 26941055131685))) (node (node (lf 1433759) (lf 68723839311931) (lf 66528037642343) (lf 3424633)) (node (lf 15944730714125) (lf 14295834821) (lf 1957999) (lf 13892911144)) (node (lf 1306066984232058915) (lf 14698586323) (lf 1153061709118554302) (lf 15301640271)) (node (lf 12819226795) (lf 68725718556701) (lf 3277113) (lf 12819226795))) (node (node (lf 1220629) (lf 35738356244511) (lf 136905372803303) (lf 3473791)) (node (lf 6375596059) (lf 12101532526851584983048) (lf 62129856946257) (lf 123156845821996)) (node (lf 56628003282983) (lf 188022797295638) (lf 3187075) (lf 136353669906516)) (node (lf 62126769446953) (lf 53332690001951) (lf 3375433) (lf 62126769446953)))) (node (node (node (lf 73735) (lf 1540260) (lf 9445746397715736690848) (lf 3391835)) (node (lf 14429659287) (lf 17114325167) (lf 16040960235) (lf 116558433779736)) (node (lf 35736342700049) (lf 128657491869900) (lf 991317) (lf 125357211287616)) (node (lf 1044931881915941000) (lf 136903762026697) (lf 3490065) (lf 139653278580836))) (node (node (lf 1155085) (lf 1531963) (lf 1612345848116068390) (lf 3539303)) (node (lf 720660063086346376) (lf 1153027620231151776) (lf 68726792233005) (lf 123155772080156)) (node (lf 123705863905425) (lf 1958095) (lf 16846119099) (lf 123158724870216)) (node (lf 90673421238059478307651596) (lf 16846151899) (lf 3359011) (lf 90673421238059478307651596))) (node (node (lf 1187857) (lf 68723839311917) (lf 66527500754985) (lf 3187075)) (node (lf 51131384569877) (lf 1630279) (lf 69826572574823) (lf 125355600674856)) (node (lf 55528357437477) (lf 1531274456545656852) (lf 141304358969585) (lf 16107823216)) (node (lf 16040583343) (lf 123709890928845) (lf 3350935) (lf 16040583343))) (node (node (lf 1243039678521843730) (lf 69823216705583) (lf 136905372803301) (lf 12885426183)) (node (lf 10805829783) (lf 119311039013063) (lf 13577312605488242360368) (lf 136350985551916)) (node (lf 15503581351) (lf 122610110881943) (lf 3285391) (lf 125358687682646)) (node (lf 106114751783081) (lf 105784551419033653416149022) (lf 3539273) (lf 106114751783081)))) (node (node (node (lf 1122313) (lf 12819161239) (lf 1876069) (lf 3375457)) (node (lf 18143619768329) (lf 96716463925156082222497824) (lf 9224444023324234498218) (lf 126454038577176)) (node (lf 106113677910173) (lf 7315529805) (lf 2039929) (lf 12885917760)) (node (lf 58827831877675) (lf 123709622395033) (lf 3326231) (lf 139653412798566))) (node (node (lf 1207006484530069517) (lf 1414163272302936090) (lf 1071984270166999206) (lf 3408241)) (node (lf 972865490711117960) (lf 581699) (lf 132507057823949) (lf 136349911810076)) (node (lf 8264866511433774596240) (lf 62128917192777) (lf 210015244632158) (lf 136352864600136)) (node (lf 8707709976289488437388) (lf 68725987057755) (lf 3424553) (lf 8707709976289488437388))) (node (node (lf 10805715085) (lf 12685107373) (lf 66527500738601) (lf 3416479)) (node (lf 121506840682645) (lf 127008023060679) (lf 69826438324271) (lf 11275305000)) (node (lf 1384613) (lf 990910679573217476) (lf 141304358772929) (lf 1695868)) (node (lf 35737416622121) (lf 1008927827197329564) (lf 3473729) (lf 35737416622121))) (node (node (lf 1253525) (lf 12953575611) (lf 136904835899561) (lf 16107044871)) (node (lf 14966579355) (lf 8560262138234951729288) (lf 141303419347153) (lf 13893058618)) (node (lf 89464347826477860678582308) (lf 972895731106496662) (lf 3449251) (lf 14362312790)) (node (lf 97318390276241) (lf 9371954918371161129118) (lf 3260747) (lf 97318390276241))))) (node (node (node (node (lf 1351817) (lf 132503030800529) (lf 1585320401457250336) (lf 3391829)) (node (lf 14295474325) (lf 12953575583) (lf 136904835670185) (lf 94568200896536)) (node (lf 18144022470681) (lf 12175328519692063703106) (lf 8892402629997261095088) (lf 12885450816)) (node (lf 128104447402149) (lf 119311441764505) (lf 3195149) (lf 136354475212896))) (node (node (lf 10268844169) (lf 12752044182) (lf 1062977070778040484) (lf 3514795)) (node (lf 10330428896601853558792) (lf 11806208974138999439392) (lf 68727060930661) (lf 92369446043676)) (node (lf 88521223381137) (lf 663631) (lf 17181909208) (lf 16107044931)) (node (lf 128654538801323) (lf 9150593986187843240088) (lf 3490073) (lf 139654620758136))) (node (node (lf 1302673) (lf 1548349) (lf 62129454243941) (lf 3539313)) (node (lf 119857371906203) (lf 11953940565911115702338) (lf 1080994218401956012) (lf 105564391079976)) (node (lf 2617548835) (lf 132506252353737) (lf 141304358887615) (lf 14362001487)) (node (lf 11879702695) (lf 68725987057741) (lf 3309867) (lf 11879702695))) (node (node (lf 1543675923) (lf 864795044787617948) (lf 136904835916005) (lf 3383707)) (node (lf 6375612447) (lf 44535120437257) (lf 8855513644349823500462) (lf 13892943916)) (node (lf 1876133) (lf 1761367) (lf 1157564758855909600) (lf 125358553464916)) (node (lf 62126769446957) (lf 53332690034775) (lf 3227973) (lf 62126769446957)))) (node (node (node (lf 1351829) (lf 8855234388183685070992) (lf 141302345375905) (lf 3473751)) (node (lf 47830836387863) (lf 12819325103) (lf 7449976939) (lf 109961363914776)) (node (lf 35736342732825) (lf 1794255) (lf 16779067602) (lf 116561118134336)) (node (lf 1044931881915957412) (lf 123709622493385) (lf 3244303) (lf 131956697071716))) (node (node (lf 13490266249) (lf 66524816023577) (lf 1892455) (lf 3424615)) (node (lf 88520954929289) (lf 141300197728417) (lf 62129722466349) (lf 13892812828)) (node (lf 123705863938193) (lf 1712335) (lf 17114816731) (lf 13893173320)) (node (lf 26941055082509) (lf 14967087323) (lf 3326235) (lf 26941055082509))) (node (node (lf 1695903) (lf 68723570860077) (lf 62129454243913) (lf 3449251)) (node (lf 51129237069845) (lf 15369576645) (lf 62129856929895) (lf 116559507521576)) (node (lf 1351717) (lf 14698602707) (lf 1153061709118423230) (lf 15302516836)) (node (lf 16040452267) (lf 68725718491165) (lf 3359035) (lf 16040452267))) (node (node (lf 15944596496403) (lf 69823350956091) (lf 132506789404841) (lf 3506559)) (node (lf 4228112407) (lf 12101532530700077023240) (lf 62129722695761) (lf 125355869110316)) (node (lf 10847144907794593103878) (lf 188022327394326) (lf 3195139) (lf 14228095060)) (node (lf 62125695639569) (lf 69825498701855) (lf 3408201) (lf 62125695639569)))) (node (node (node (lf 188423) (lf 1540244) (lf 15504023779) (lf 3539291)) (node (lf 14429708439) (lf 17114325151) (lf 16040943843) (lf 117657945423896)) (node (lf 53328528744465) (lf 1679437) (lf 1024101) (lf 126456722931776)) (node (lf 1400875) (lf 119311307448473) (lf 3195157) (lf 131956831289446))) (node (node (lf 24740957921293) (lf 34638576050203) (lf 13208364209916567142438) (lf 3441003)) (node (lf 972865490711134356) (lf 1153027620231053472) (lf 132507057873125) (lf 125354795368476)) (node (lf 123708011454617) (lf 1712209) (lf 1711436585126035516) (lf 125357748158536)) (node (lf 90673421238059478307602444) (lf 14967070875) (lf 3309861) (lf 90673421238059478307602444))) (node (node (lf 1140957193) (lf 68723839311901) (lf 57731273269289) (lf 3219847)) (node (lf 85837127663781805736280084) (lf 56630687899719) (lf 62129856897071) (lf 126455112319016)) (node (lf 1315106069726666786) (lf 121510599237843) (lf 141304358969569) (lf 16643981391)) (node (lf 1450033) (lf 123709890928797) (lf 3375425) (lf 1450033))) (node (node (lf 10537345173) (lf 69823216705567) (lf 132506789388489) (lf 14227767303)) (node (lf 12819112095) (lf 8560262142083443769540) (lf 13577312604388730732592) (lf 11543740460)) (node (lf 126455515512999) (lf 119311441649815) (lf 3293443) (lf 126458199326806)) (node (lf 132503030849705) (lf 140202833862871) (lf 3162443) (lf 132503030849705)))) (node (node (node (lf 22541666230281) (lf 12752044182) (lf 13134568226422339960868) (lf 3408225)) (node (lf 31337759301641) (lf 11806208975238779568176) (lf 1941613) (lf 131951596797976)) (node (lf 123705863954589) (lf 5167947789) (lf 206716307046456) (lf 139650862661696)) (node (lf 10994736874783114616866) (lf 136904298930329) (lf 3375385) (lf 136355548954736))) (node (node (lf 647185) (lf 855787295844155546) (lf 1044962122311188646) (lf 3441009)) (node (lf 32437673631771) (lf 1613893) (lf 132507057823917) (lf 10469998620)) (node (lf 8265006124671624773784) (lf 53331750363153) (lf 210015244632126) (lf 13422788680)) (node (lf 3288719399) (lf 53332555816989) (lf 3457321) (lf 3288719399))) (node (node (lf 10805715081) (lf 12685107357) (lf 57731139051561) (lf 3473789)) (node (lf 103914654638221) (lf 117661570236615) (lf 69826438291503) (lf 139649252048936)) (node (lf 15369314469) (lf 990910679573217428) (lf 141303956250849) (lf 17046683727)) (node (lf 62126769446959) (lf 1008927827197264028) (lf 3506497) (lf 62126769446959))) (node (node (lf 14295441557) (lf 106115691405487) (lf 128108474212521) (lf 16643981319)) (node (lf 12819095703) (lf 8560262142083443753096) (lf 141303419347121) (lf 116560715481146)) (node (lf 89464347790445215167578120) (lf 999917878962077846) (lf 3482023) (lf 139652339056726)) (node (lf 132503030833321) (lf 1843297) (lf 3342667) (lf 132503030833321))))) (node (node (node (node (lf 1613961) (lf 132504104607889) (lf 1585320401323032608) (lf 3359063)) (node (lf 1745045) (lf 17114341567) (lf 9150666052579048063176) (lf 102264782405656)) (node (lf 35736342749209) (lf 1695949) (lf 9445818464106941382832) (lf 109964048269376)) (node (lf 97318121824393) (lf 136904298930391) (lf 3244301) (lf 15033401440))) (node (node (lf 11342585993) (lf 12752044182) (lf 1044961022799544484) (lf 3539297)) (node (lf 10330428900450345598984) (lf 106115691421873) (lf 62129722662957) (lf 94568469331996)) (node (lf 106113677893785) (lf 647239) (lf 16712007896) (lf 16643981379)) (node (lf 128655344124075) (lf 9150593986187843141784) (lf 3522841) (lf 17046683772))) (node (node (lf 1433745) (lf 35738222026797) (lf 57731273498697) (lf 3252619)) (node (lf 119859250970779) (lf 125907840344261) (lf 1067481769849749676) (lf 109962437656616)) (node (lf 2885984291) (lf 8855446076609906966672) (lf 140203773386943) (lf 14362992726)) (node (lf 12819243183) (lf 53332555702301) (lf 3391789) (lf 12819243183))) (node (node (lf 1812111379) (lf 1564735) (lf 128108608659657) (lf 3408255)) (node (lf 2080595991) (lf 12101532530700077023300) (lf 9372026984762365821102) (lf 116559775957036)) (node (lf 1368103) (lf 52232641372183) (lf 1157564758318907584) (lf 126458065109076)) (node (lf 62125695672337) (lf 69825498701915) (lf 3342661) (lf 62125695672337)))) (node (node (node (lf 1613973) (lf 8855301943827497320592) (lf 9445746397716005191888) (lf 3490135)) (node (lf 10256777031044682629126) (lf 12819325087) (lf 7449960491) (lf 10201194520)) (node (lf 53328528777241) (lf 1925327) (lf 1024121) (lf 117660629778496)) (node (lf 1044928033423917192) (lf 136904298930389) (lf 3260687) (lf 136354743648356))) (node (node (lf 92919001391241) (lf 66524279021593) (lf 1612349146718330950) (lf 3457383)) (node (lf 119307817394327) (lf 869299194305052832) (lf 68726792429613) (lf 116558702215196)) (node (lf 123708011454621) (lf 1695943) (lf 17114816699) (lf 116561655005256)) (node (lf 90671650296583557193433100) (lf 14832853203) (lf 3391773) (lf 90671650296583557193433100))) (node (node (lf 1695919) (lf 68723570860061) (lf 62129454243881) (lf 3506553)) (node (lf 33537319477269) (lf 125908377247941) (lf 69826572574827) (lf 117659019165736)) (node (lf 24741763391523) (lf 1744981) (lf 1153061708313116862) (lf 15436734566)) (node (lf 12819226791) (lf 123709890978005) (lf 3277119) (lf 12819226791))) (node (node (lf 46730922074131) (lf 69823350956079) (lf 136904835915977) (lf 3539327)) (node (lf 6375596055) (lf 12101532530700077006856) (lf 13577312605488510992464) (lf 126455380754476)) (node (lf 11745435815) (lf 1540282755446259734) (lf 3227907) (lf 139652204838996)) (node (lf 62126769446929) (lf 69825364451415) (lf 3424585) (lf 62126769446929)))) (node (node (node (lf 319495) (lf 1343636) (lf 15772459235) (lf 3318163)) (node (lf 117658348617879) (lf 9371810785588751483038) (lf 16846282987) (lf 123155503644696)) (node (lf 53330676293657) (lf 5436448837) (lf 1024085) (lf 131954281152576)) (node (lf 32438747504683) (lf 136903762026649) (lf 3211543) (lf 136354877866086))) (node (node (lf 42334217805837) (lf 1414164371881812010) (lf 131407277777063) (lf 3285391)) (node (lf 972861642219094152) (lf 1153027620096835744) (lf 132507057873069) (lf 126454307012636)) (node (lf 123708011454609) (lf 53331750395977) (lf 2089087) (lf 126457259802696)) (node (lf 130304812916909) (lf 1810525) (lf 3227943) (lf 130304812916909))) (node (node (lf 5435957257) (lf 68723570745373) (lf 62129454227529) (lf 3375485)) (node (lf 85837127663781805736230924) (lf 98530627489893313900199942) (lf 69826572574767) (lf 131952670539816)) (node (lf 11611218085) (lf 119311307530437) (lf 141304358969537) (lf 16644694136)) (node (lf 26941189365801) (lf 123709890863261) (lf 3408193) (lf 26941189365801))) (node (node (lf 10537345173) (lf 11732417495893935505438) (lf 132506789388457) (lf 14362001415)) (node (lf 14966595743) (lf 7969930299079227113608) (lf 141303419363565) (lf 139649520484396)) (node (lf 1384489) (lf 999917878962176198) (lf 3326211) (lf 131955757547606)) (node (lf 132504104607919) (lf 140202833862815) (lf 3195211) (lf 132504104607919)))) (node (node (node (lf 40133852274697) (lf 1556646) (lf 130307766132963) (lf 3440993)) (node (lf 84626873552489231146975240) (lf 11806208975238779568160) (lf 68727060930667) (lf 136349643374616)) (node (lf 106113677910169) (lf 100344827939109294114897932) (lf 141303956185305) (lf 14227767363)) (node (lf 10994736881380318601250) (lf 136903761928345) (lf 3408153) (lf 16107143280))) (node (node (lf 647199) (lf 1126004373065261226) (lf 1071984270166769830) (lf 3457393)) (node (lf 32437539397651) (lf 55530505183301) (lf 132507057627309) (lf 139648446742556)) (node (lf 8265006124671624773776) (lf 62128917192721) (lf 210015244501054) (lf 139651399532616)) (node (lf 7449485359) (lf 53332555767885) (lf 3506473) (lf 7449485359))) (node (node (lf 11879587985) (lf 12953559213) (lf 62129453998121) (lf 3506557)) (node (lf 121508719763613) (lf 126457663258823) (lf 140203907735783) (lf 102266124582956)) (node (lf 15369314469) (lf 972894631594852500) (lf 141303956250817) (lf 17047347326)) (node (lf 35737416605737) (lf 995415378645057692) (lf 3522881) (lf 35737416605737))) (node (node (lf 14295441557) (lf 106115691405471) (lf 136905372803273) (lf 1015815)) (node (lf 14966579351) (lf 647245) (lf 141303419314385) (lf 125356808634426)) (node (lf 89464347826474012186542088) (lf 123709622509781) (lf 3547567) (lf 125359358771296)) (node (lf 106114751766673) (lf 53332690051153) (lf 3457357) (lf 106114751766673))))))
set_option maxRecDepth 524288 in
private def p2478313 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xc9c15d42d7864e0b5a15dc2bb05b10b5e15d82d68aef174c2bb45d18ba617422d6c5d30b59166e2e9859a8003185c00045b78c8e16da2f0c6550bed15b632a856c8b2b19542ca45858caa1612021c6530085170e32985c28b8317842e045c98bc217222f7c64d0bdd162632d858880b3189402c45f18c4a183a18fc641063d16ce320863e8b271904317458d8c8217c20a5c6650295124631a8490875718541d545898c260eaa18fc5ff063d052e2d9814a80b3164c02c40438b12010a2bac58d008500062ba80008aef15dc000489388be224a0b6c01702d90d06192834087e70ca41f942c585720b12161c2b905850b6600c82d885af006416b408f802a023a2e6c2910b99230e2ae88c290d30cc44344347865a0d1a272c33309c90fee19883fa89cf0ccc27343f986620fe20e6c1cd11c923fe143855905690b6e16d84388b1f163c02145cd8a5e15422b6c56d0001118e23184388b5719942e641c780be071a2b7c0c3000215bc2d548fd87c60dda47dc095044123e625e842a82b305642154637899613ca209c331065a104a1efc307061a0f7a2c7c6370b1d23de199832f087d214e110821f0122214a47ac16f043d0ebe1d783ad06ed23ce044836a91e30a14141805091df23bc23084510da923be36384530e6d20f6100883c91db153c2a68333092e087c0b884e48f6b0a4c3da48eb805e018a283c333065a141a257c4af09561e32474c0050165239e19d84f487c3105421c43db88ea108a184c3e106120f6a472c4990349238e1f283688ad3194c2b480008bcb191c2f248e18522152a26fc4df0871237e17388dd86d2236e30385ea8c17100c2bdc57b0c1523661bd837d069a0fea2fec36106c60d241d343058bfa0c1246bc25b04312356293852508fe159a469c0f30441234605381330549233e1ea838d06c5233619e82ec9083088c11081cf1081232e0018005042d232628787a6918f187c20348c584ba084a461c47f073214a2460c3870a4922fe2af87be917b0b5421941f183fe07c402848bb821e101a2d3c25f0425168632685a08aff15fc2d348b9871e14922c5c58b008522de043876e916b01fc459c15b042d22c60428214915f0e6429248ad88f216f628c87928afb15f42de48ab82ce087a454c171043d229e08887bd8f7a1472452c1570425228e3dd81828b7719342dd48a182ba084a44fc5130f49227603888809137060c15187bb8f7616ea44cc33b080d22561248894912f056c3e745f98bf20c1244ac10d053d224e0f582290046060c05488918b7a19042d1488f801a084a446c39f0a4d222e08b80a291130f0c443c2c106a52216049822091070e2c2924881821e21f243fc4790a4121f601180a890f70e7429240ad815a062a2fdc247053915ce18285730bf5069e0e481a690f303e406348778a3a028c32785a58c4a169243ac2cd084d21ce111821f0112099c051829b02671eec2d04121824204ca438c45f06760bb2437c47310db157c29146078cca181a435c13104020ad2434c0f700be0142433c4150592119c21345f582be0b442134207812201420fac1f500a107de10381f700a115ae2b585f50609219626983e90a81218e0f78143867e13d209ec13d008a050a430c2c90845217e26984ee8bef17dc182485d84b6090242dc2470e010fd60ae821684ff0fd42a6427d84fa09fa42cc3e90a7d215e1488220903f0a2414580508c57207c315485584f60882429c16f00a1214620a84228b5f196c2d7484f82ae07f40c9484d852a0882425c171031d21260db820e908f14bc12147bd8f7a0a92422c1570325210e164842684ff09fc028483f82de20fa0e3c1c7108303d4028483f850608722d8c57f0b6120f60f980508c53196c314483b850209022bdc57b0c3d20262cb85a98caa16a22e3c65b0b8d181620388090c0920e623c8526906f0e7c1ca876a906b1d0c02848338ec61dbc2aa876a90631194290482f8a2e1cf2416c663054120ae40d81750096073c414c0970441209e29d88258fea186a411c07f042920861c18524903f199431c481d80860c142c586550bed206e10f8223103303f404b48178a160d5c213481587aa0d72409c4730a4120462328522900f1cf428a873502ca201a407c403101b1774311c6250c45202e1cb85268cb31964404c65b0c39201e39e85170e5e2016043821690071f1c31d480189e214ec3ffc7f50c711ff60b182128fbf091410947d38a7a198e3e986628bbf177c3ef853e8c5b193431647fb80fe1fe60b282168fef059410947f58cca198a3f9c22905451fc6316864d0cd11fbe12287ed84261fae00682148fd3099c3f3c0890441192e326864a8b031604303836a8fcb134c27847e387d2100a3f0c10d05491f7e2bf866e8fbb05c410f843d087e10640e984e68fb70dac3ecc6690faf193430547d5869614323e9c6650ba91f461a483768f9f01ec10b4133826601422f4c085043116462f48579808615e42c847cd8792100a3e5c06b04291f262eb87c78cb619623e2c3970a491f0e0b082168f83199431547bf8902148a3dec64b0f7719342ec47b9807602fc2c38571800215be2b8856e8f6f15fc2ef47b5852a01423d9c65b0c091ec600083050ade191c2fc446d825a0474028419188da05c40c847af82b6084a3d6c339078e101a3d5c3bd07ca100a3d4c2c906b5) (ReplayFast.packedGroup 6 0x2666313857f10fa265e28c873d08f21e424cac2870f4d264e1ad8991801e0d72103c8f1043e08840b98206931f0b24213898d8a160d7a3ffc7ff09dd262e2d0861e9263091412989310dbd2626265842e930f0fa429d49298c0e1fd41b489290a75261605380a90112260e0358223042e059c0a6817891f3058c47c4981845201c4086887c92eb097c4ba497f88f225f61cc8526904f209c200497b81021ada4bcc2630fd91f860f587e0820b02f408280d492ef155c291497585660adc0ff881e92e7053c0d7497183be25be08b82a483b7076c137829c92db058c2d344db89b614f24b5c1e902260a924b4c6b304c61baa4b3c28704412596130825f0d4d1c8e1928329080119e63a587230cf220724b1c2870a9d2586303836c92bf044c2ba492b9256029a000c00112bb144c3b64145830605140c0416d82da0602495c92b0301256e143821e92b31d6c1894957822e0a7a4aac7430625254e0f181eb0dc125461248111053d13462b685710b1613442fc494f84da17ea4a1c02302fd24f61dc84028633005400980a6862f0c6418b8352921b0c9419484049207041c135829e83db04540f640e581c6039429f48e586560ca429d41ed803a07b419f805887b70fb41ed489d84e6135c29e400180021b6a2dac16104210bce136865a80031db435087010f4600043cf82f30e3616d429187e988e6018a2dac229129216d439e80230aa615743d3878704da045c14f85d90b4216ec43e889d014e01ac35e8089042e0854111814d04c6059c37a81df02f116d623f88c30a46149c3c385530712045c3d3877b04da2494331829e85e721bc031c5190f21000638086a10eda0004291852508860bcc38d822903d62524031873d0046249c2f986110a321e44408879909ce1e1c1c3877b05aa240a273c1eb0452045c27382a480c71c6c2da87a7073211e43c380630f2116d64a481eb0452110c1368907053a1e642ec846f0b4216ec39e802312450bce3b680010d4216d417987a7050e0ad410f81c50a321e4440881748f7311bc0ba45b583aa078c4a182b685e7149429184430a321e44408894108f21e6435e873d09a6008c1058787070e1dec16a890c8417043c1e1833b11c9000635087e90f4e155c2aa871b0f0e08a40f58949022e0a942ea85d70bb2139c2d585c70b4216ec39e80630f2200040aac06b0ff100063c886350ef611e429385550f0e155c38d8117129207ac114875b0eb21ca433f8873111602a4326816701120234045801b0442099c14985450f6a082c11b8147000215c42da8575032e0552178c0810d79082e38d81eb09d205ec2278799082a10e417982f1084e108c0b1849d0dea082c49e40638e3607ac4a48229022e0a942ed85b30bb216ec2d085d70b8e13a43ad84591246006c3dc806b00e2085c10a86bd029a098c0bd86f502ce129c10f84f5036a0a4c3da83350066082c03147b983d625241148117054a17642dd85a108b2248c00e85dd0c46175c2d787290cfe21cc0b3817b029a054c0a882130dea098c35e83c301aa1eb43dc80d68fd31fa40f181eb0dea1c6c4a6c25f1263058410947e98a6e13a435087e90e36159c114826d12920a7448385d90f3216842dd894b12621cf24a5c3990cc925261228247128f084c4a2c1610de91fa635085610f0e14643c889410d7a043c1e187e90e7a117c19d84070c4216cc27984d30f32119442347e98c6a1dec1f487e90c36100a4a0c2610fed1fa61f486070fea0dac3f489409287097c37a49418cb621643cc883b0ef524fe269853a87b709d429f42c7858e0f6a49ec1b50066018a400c44f09a6200249dc5190f1d24e6269865b126f1ffc2784935803602a2499c26d112924c6011845f124515ae0da81b10072066c2b58582925f0adc159828503e124b61ba82229257059c04482268b0f17942c3491b92360dea494c2d3099610e2486c929121a13ca494c2d50c7218f430385ef12070da448182ec8c67134c16a8633085d249e2e0857f1245249613688589247060c0c0814d02ce085c111806b01120292490c117021a1aca48fc22903d6045c27382a286a30cec27986450c7a190c2bf8350923b0224487c221121e088a48dc09507f60dda472c8e509e524663118642922f1464389491588f2244e166842a884b105423284249223091410a490f839e05d231ac4790712149a273c5dd0c4617642f785a1045218d221ec439087a0744273490d866a10441f1853b12171f641b44909893a132c278490784da241614e86630cb5240e1f183350821240619e83370ca523963218623080d231e216817490e305942124847882a16342d984f509e61274265842308720af416982e690770e24332c46f0a4d196e269853c8cab059c0bf465387ce0fb440e464d803a045405446478046117c0c1414b8332052a320c1e1006a06d22e2c58d0b45067600085c503390d462f7862306a118fe23585228c6b045c1a8c02308be0cec43e82ef06a2101a2fdc1df0bf5189608783c30c4a2272317c02310e1189619d85a1118d18660f184f48c2f13d42dd863c85770c9c2c882ba8c2b079427a4613826602a2307c46b0a41127e0a9818283bb077424f881c89c715e430c449b89c6106424d45ff882e14322fbc291108d174e013806285c314bc41d42df865e0b8216ec32f05b90b6619782de8577)) (q (ReplayFast.packedGroup 6 0x146c11885cb090a149c1cc852313d625f44ec87af04c2096415481910dfe08840448a3f0fb21db43b087410cea1d9c3578a2307d2134c1e4827304ea209c19f858e8fb3145c3bd879907d2134c1b587d90a7528fe3b18a2b8a2e1e1a514c48512ee28fa511c6af0ec6043c51141b7810228e2022c97d145606dc4f5899907321d8c08b876d13d601143ef825302ae1b9a022c29909d227ac51482670442087c0b78045109314543b2404593b212140ae8213042e025c016800f008a064c424842a945312144cc839913d61d8c15085d70f8e14543b2815d042e020435783c90a6a1274255842b149a1b9a510c9790dcd083e28b877a836f25f42428a410a2e083c37a8157149a084c28c8791085606dc514420f853213a40d4815b090a2764109821701022884110821f02de025c0168045041e064a526c157001e085a525c25d042929261cc8998948325f414c84e9090a277a51cc15b042125f6242852312fa28cc28b89eb144925f64be8a39148227ac522c5170ed129064be8a39140227ac51fc5170edd25f652286a1090a149c522848512fa1e1c51f83930eda045c1f485190f22057410b80810d7a0f0c2018a41140d291628a8a450a2e27ac3494a45948a05744f58a478a2e1d92522ca3f090a149c10b89eb0732291428b8762948b045c1f4851701021abc5118a438f9a2906133861b0442181c4794a3f93b227ac51ec77b1477145c3b04a2b82b628aa51cc79f14021e9a4e5c6f503ca1c6a218c3e90862134c0b389ca946f1c340f286e6946b098410a48658e260794376443189a60774218862d011219a4110826710c928ce38d855f0f3d28c62ae85610e2d28be387855f0eed28b628a8698945707542428a29805a064a513c7110abe1e0a512c70d0abe1da2511c7630eda1abc1f483c9140d277e29385230732159a496c263042123de28a87129097145c386443187d2134c0ee86310be20daa0eec445086103560f780d50a6a03040ee45458062064a1bac117045221f207cc0f9012d02e605a80030171074e0b8892d13bd06462388527137205c447b8223043e03f4425837513be15140e987dd00a207d40138190909705c411184710a4e206c058815b1095288614882648d5b1ab418949b1882a119421e8439092626c250fc4710a4d26ce16a83e913652876299895894370ef41f3840294330cec2004225840207cc478805101a7024411240cf819e034c20345698ad2178c1614a178256046c0284a158006085a509c3830a4d2846238848505b121a610081f30406155c40f82b310d215342a7852b13721392507c4451271283626c881c9417198c4ab41dd89520772504c14d084d18463db8610940f14fc4128402902b021440a4937926e14f22b6c06f0ad9281613185e8813f01ac04f4a038aa6148a500c5530f7d27fe23d852693fb049c03c80b493f7119429347f189a61fc24fcc5570f89236e46d836e93ef155c29249f593aa10024f9c3eb07ca20724cbc931022e265a27cc28703ee13e42a780ff109927c62a7852d07f127be23d852293db0dcc11049eb890a27a226bc2cb06c5133e26b84cf103927a61c9852693cf0a7c09980a693cb000c006818e93c70cec226885e93c3043c3e649df88e210fa4eec0871165276e05480a700de023a4ecc38913311fc632d87f10869275e22682d505d9001e00380ba93ab15ec1b449d3888a134c21749bf80fe058c10b49938692024c4df44098812264a4e8c11703d608a415249cf84a60a724e6c9ab06dd236619d840482030df446c810111f5272e10f822304ce02243ed854093930b7c1c482d8938f0b4421149c582e2088a4d8c9b10849160e02185830071270e4d182e693830d241ad4419883214324dfc07d06be001c05b48ab8f8222ac21849bd92ae16042ea49bb890a148a4dcc4710a4526de2a4854b07c6099c202880d054526d625384f08fe7045c3f9462b8c5610ba4d9c42f0c6217c41b449b18022108a37fc6ff0dfa145c38049af88e6148a4d6c2d1001a10aa37fc0870dfd26961e1833b022226921acc42b06b2149a4d5c5f10c6126a62ec829a8dff1fe437f85150e01269e49b8986934b101c48c84f49347163431049a1845207ac323499f8022085a4cec7bb0301228e45182a49337008c1774931849624c24ccc4850a4d265e0f284ab132b0a8427a88878b66176a439c6f9049e093435489790dc11fa61c187d08b23073c0e8854a840b07240d241f5840a07d2074c0e9133a1b6a16bc15704b6084a074c7e90f3e221c07485610e360b5c4cb45858442088c1338167054610c42c985da85af043411480711302224c2d0814d0bb21f7c3f040e982ee221c28c879108ca11e43cc873d01d216942f889810e3623043bd82d506da022414140e98b7e14643c884790e7a008c3f4879f00e2110c074871b045204340f58893030205340b38213048a21ca074c887118218c428c879108f21cf423287990ef60b543f4879f088610cc217816709a6265410f403b81aa035c074803b0b0a162a0b5c431085e05ac2c882d6910f1e1c3f4879f0786043c038899d0db6221c4cc899a85070884111828302e9267623d8062910f1fa41e1810f00e208a438d89970f3e008c19d84070c36189c30e87f50afe1ecc050888701121e44110846504ce0a1c3cc865b0f4d266e203833b132d) (q (ReplayFast.packedGroup 6 0x148c29284430a061d1c3f4838907161d0c396869104521c2c283875f111e246628c874c911f0824186830f060e0f844b6874f0dca134c0f1820b0d5a1d4e130888f1469140e281875f0a0e1c2c11482978eb60a5c34845038a460824281872d08f211bc3a9450387d208241b2852308861494302874f07c21d34281820906760b8c1fe830d061e0c1c34883a304521c2c4a68a810dca1ab40f184a7021e13d448c88d88ea71d34218874e8a0b040c00043e188ca0f8225bc74d097e12da1acc3590e99140e3e284b78a321d0a1acc5150eb508263ad820914f90a5e3e28a7e8413012425b8753065a0ccc3ab84730a0a013c281855f06b208242a9804d02c6084c12d829686b31d4c3ab84b708e61d6c0ae821706b229fa544c07b04292a1e0b188d6950b021c3e14a8380220d82540c0851469258e283875e8c2301dc51a44b7896e1d5a283c3310666258a27ec55912c512de27e8753061a12dc3a684bd097611cc1f0874f0dca05dc027804910da1c2c10481df04a6141c2ae85530e921d7c30882290d22202c53fc5170e85184619783310a2e1d0c3f4880b13d21d1c348872d05aa0fa44b7861106d10a5e14b84c787c2013c53f44b7861e0c1c20d84b7098d29fe0ba821e896f1d4c1868515096d13f63a9830d09fa12f453e84b6932f17343af44fd8d9613f43abc7570a1e1d6a27ec753061e0c1c27e84c687c30cbc19983e089fb12044f784fd132d29f628a874c94a31e2c528877e94f7284c4f482dc94f30e641c382dc85b711bc16d4a778a2e212253ac39908de0bf247ec7c10fea274c49f82d311f90bde17e82f708de0b7a539c6d103d61e0a538c6050f3129be38887170e0e1c74302871494db29b4537878b089e1e32537c44908b21e52536c6d30dae111436a4a6b94d6116422f873494d71e3422e873894d30e2c1cf82dc94cf1c742aa87108043008446644d1811a022c2684a0582c62812532c58f0b32023a2efc5df12ad298e1e2853494c30f2408883e9140d292e03b8a4a94bf25244834a5d88fe27a225fc561117112ee25d84b512b1127e22e849e896f12fc25b8958884726342114633805e02ca2e2c0770429140622686328993007c2e241d388e2074a261c4c30616132206ac24901a90d4622f835089a30cac26844f98a0213e24dec3e9137924061948900899f0cac26749f3865227ca329c3290ca5196612a86588ad30ae42b449758aae25d2518c177000125ae14a88d2926308a44b5415f88fa057a439c93110e50b1e25d82c69293092c4a442bb80320aea513ca31144d126e295849a94b71d5c1894a1d8a62287252cc44f03d605ea448c0a7112205e252bc4730f41171619e811505da17140534a55867611341734a538266028a294c4810aba14a2528c7350c0a1dca527c5d905451f8611487e0949b1dac1a4877894830b544b04a2984f6087a444c8f111f60142146c16f051a087a302c44d09a626ca0fec10f078618140388888831307f43df855d090201140c48526941f181c1b441fd917e12045098a0f0e8607f2507c8bf0a2e1d6c0fec48102b6265c109821703fa07d404088fb051e09924cbc15b042e2656001819283a7074c29348bd867a0464203457b8af60dba0c7c447117906264ee83a2812b28540c74083940202543cf8095010627bc28a8a010f19025604a808313de01142918525132a06245078713132e0e3c5234a1781021ad24cbc73508861dfc19d8a170746021c10b818502ae087c37682670522265a50bc383148d283e28a899491c314bc4704491899a066c24849ed856e0ac41448a16932b020c4f787910312020c2918525012a011439e871b132a087c0c289ed042d265613382910dfe252422189ed042e055c4ca86f493db1464043876c932b079425387d910531e1c1c785190ed91f6608b833b1329062604184e9050e20d447683310a461f64100818900a203fc10e47d9850e23b429282b511a627b44144095812a1a822fac62b09dd025604189ef1459020e02285570aa6155404a868d0d421a2434e86970a2a1a6423d88a10bea1a04131825d010517d623d815d0fb20cec1e481110cb21274212869b0bea145c34940838d421a44132851701061a4a3ecc93104a60b5c34246598792044432c45f5889a0cec2938383080e1a5430e861f05aa1f1c2f7853505ce0af43ec40838bea0b44041841707b20f441894095812a056c10b847b141e021c3b680e905e1283e50782169447020410b4a0f8a2a145c0438764934f0cec4d349df8a2a1e3204ac0450129269e08783c90cb3101c32c8534812b056c04a41fb81f217da04ac2170322021c29385550746085c2a981fb0102025241ac16f0526087a04ac5270aaa0e8c10b821313ca05bc04a41fb852227b40fd40958aae099401389a7012a20d44be8050934f088442687b5106a25f628b875a908b053410b437193560db20fdc52f0522173410f822102de0dc427284950a19009e0fd80271089020e2fa80830a160d822e5c2bd066a006c17c41dd89a6129422285cb09e2099c31c821f0f82059c0ee484b888a134c4d3482784de137429e415f805a057c0c947d9893a12ac252868502b21a622e5c4a5141d011602289eb04eb1a4c118c5170d410116242804513d608c4139897714521e9a139c84b0e3508c6242897d09d214dc4ef8177008a) (ReplayFast.packedGroup 6 0x207c287877b0126243a48cc6bb072e1aba474c779072e1d82449c23f0392087a434c251112507260e48174903f21a440f891911d2245c40f497583be1baa474c81f1192207c474892f045708ac28e89630a1e11841ca873c91d3207c474891f815622ba094c1290ef523a647489750c921fd41108267123e2164367491f8442099c32887b7103e01ec10a8217123e0584132497d8456077c1524975870a207c4b1c50f12b924be28786da923f08ac122825b053a0a7c0ef81110d4d210642082169233143c38d49178a1e1e1a478c75f0db523a640f8077115f143c288821702ca1e42453c3e906d11c863fa88590e41224e0ef88a6911f1dec49287008217042c201481f903e21a60b88223015622ca40fc81f0f0a1c6443486bb02221e94444876b070a1de41f487a314862982444c5170f4521a640f87a300ee214e10b883d8a2a05943c7481f903e29a41cb883d108b1ee43ee483d88d6148c20a843909ee0594212481f872e29a44d8881f122e1c3240fca69072e26c441e881f14d20e5c4d888450b7a1dba422c39f100e0e7c534839713620e2c42287610d9a1da43b286af07d229ac0f5833b0222236431085b309ea12943b6484594d226c43dc484181ea23a241ec3970716171403b825d0eb609cc10b86ff0ff2001405980890fb6207e36587628fb71f6c404c76f0fcb145c3d347db947a0fa43ed89248fbb21243b647b98a2e018a3dac5170e351d7e28b86cc8eb702bc3ad466384da254433189248eb704941a847578a4e149423585668e9f1c3c11486ce844b05c4112474d8262047c02847498aa615543c142cb85960d7a1e9c3d314b50f8602883e111f50d661f083588e8f20341524025804a02ea3a1c09100a10d1e02383468e5b09b437f458785a22142073c587058501a607380688e1714ac2ff46fb86fe0b444e046e58b2205d2365c5190efd1a463488a668d5b1e4c2aa877e81db03b40534503857a140a348c5610aae1e22312c7a70aaa1e1a283c1e512dd140e1db8362865b0d241964049809220f227cc04913d908960248224898f012444444b7809221a2080c049020111b602484f8886301244974413809225d2103c049040d07d602481f48627012418941f1809207c2207c04911e1071e02481c687c301243da43df8092207a1acc04910a50d46024884083ef01240fb41218092048213ec04904f90cce02487dc80a301240284331809211b2197c415059e1434298853314b50cb61c087a8861f15f40bf406980d2030c404808e861b1e8c3c383870ef50c1e2ae852483df0b5452a4119823207bc152404980921d6a106c15d1009012628a874d00921b2c0ae8217010e29fa104c2d506d104e612a87e0809301243ab412987d20daa06dc0c9018901361cb836280931d6c10481290e9e113c3f6824501b61c2c0f58049061a0c3c1988307066614543a6804d04ba096c35686e5095604e43f086910ff61d0c1e585350cba16cc27884d3132d04e610485d70bb61f1c2d9853509e20f2426987490aaa1d7a026c5150e9a1fb406d85170e860134132812f810a1fe2026c5170e8614543a689bf060e0c3418787ed04c61ab406d870b0a2a1d3437d85170e8604bc3a4811107920cbc19887e9041204a43a7844f048a07ac026869104521f842eb85dd0f8e188c29a8407012e13ac2c2412f82521d3c3f682450412036c38581eb009215543af8907045226fc34841298eb60f8453e40db929a1fbc02485570ebe1d6c2b0874902ee0824186830f060e1b940f184ab0fda0aa413086ad079214d432e85b314fa08241f084c70e9e013e22187e48093036c104812f0e1607ac106804d00920cb419883510272013c3a488b907be1042027c12f0e160c1c186830f01b61ab4106820903d60d44348810d0a4a148c2218129009e091415285d90b4216ec49180230e5a0e4c23c89190e85013e097870b060e0c3418780db0d5a083410481eb06a21a44086852302ee013c0268413012e1cb43dc822286a31494183830d061e1ab4104887b0f8a0e7c3a487430e5a04441e1833b080e189c3db82a504aa1d6a06dc525111e148c06d847906b1036e06d8749025e1c2c34881170a46110c094820903d6083439683a30046104c042824508610a5e0a688a282530824097870b03d60834197833106661fa43a1852507120e2c396869108be008c48f811704ce0d442a7875f0a7212dc46c40db825e1c2c106832d06620a5c09486910a061cb41cc840f01b6037c10a45038412008c22f810303d6104c12280d9086321144514413842608540a6806b11250a5e209838f12fa1d0a097c2970a0e1d7c2928523061a0c3c183812f0e921d4c3568431021e140a218c209071211bc3a3874f086211e43a64503860e0c3418785230ea61ab4283875f041204bc3a48443041a0cbc198872d004618943a187e90e8e25341f486e511b2078c25bc9270c4d04be283875f0a4a05dc1cc872d004604ba106ca8b0d2208a438589630a061d24545869104521c2c457872d004605dc097c12f07c212da097c4bf0a461cb44608747041213a402780490e9e122c280896d0afe08345468103025d2a36196833108220adc13083de825f12fc3a1830d009e0c3c183812f0d5a01c4050808902ea088a545c50310f61d22457c503115e1d22447c97d0f8a1d0a281c32f0662)))) (q (q (ReplayFast.packedGroup 6 0xa6429b807504521a820e9c0d70a2e00cc0a682990a6e01d410986a104b6097437a86bd01d20d040db85670a45035e14c853700ea00cc28b80d709c506b6350822d0f45035e13682670a6e1bfc0a68299042e084c035824504b6097435086f512421af411080e9078602242918567036e222c2cf85a10b5e176406b81ad054906de350822903121b6a085c0810d7500ce29b8299069e145c08586db00ea136c49886a1022e00cc37f805704da1af44bc86f5048e255c2ea85d90bba1fd42d08623111e24941ed893d0c9a1cf40db83bf0a7a132c29f81170eb21ca433f81d30f32136440f8573003e16644ed41b784da255c2ea87f50a7a132c08b85dd0c4614fc394867f080e22f419b881f03a61e62019c53705320d3c28b810b0db601d426d89310d420b5c37a81290d7a0d041e18032825309740db40338a2e14dc14c834f02161b6c26d82d70dea01d449886a1022e099c14682210112180409e86bd00e20944445859d0b3e168430385af0bb2187c09480d7054a101c47d803303aa0cd42e98050821714dc14c8075069e136c28b89310d42042c37f80570d7a293c37f8891022e14dc14c85fb03be17542ec87f50b4216ec44789850c9a008c39e4a4f92f21bd24c5c5d90b4216ec4c2410b8a2e042c1e182e58c021af2085c53705320d3c26d851700ea1a8449888910216189c3db87ef12ad042e29b8299069e136c28b80750d4224c44488117127a042c203898b0dea0d040ef86bd0fe609743e582e493171fac031489184ce09b438082210112180435e80710786222c4c5826d0e02099c10f81670442022408b85370532100c1f4877b0c9a1cf4011889103be146437a87eb0f2124c6350829904521b6c0c488c58ace27bc03147eb84b61ff200ac01514c919361c488d485cb17642d085d70f6617543fa8117099e0b92301c231045a2222300c25d0fd623120c1c02308c2060a2a0c5170db5138e28987a289b7258c44442a394a60a8a1f9c4e307e5015e1e1807104da045c02b889486830f0c03881171276015e02b83178bba188c08b8341062d133e08b864d03d2168452740578bb217742d0862300ae02a21a0c3ed140d0c5e203893d0baa175c2ec87f50f661684172c3190a8202a41a9831705720b9426783410c0618042f084db0085127e0ef849e83b701c4114859f0b4216bc3d985d901ae0d4c152829f03b624c418e81df0075299e0408680899f14f4267853e86730efc19c8406899f0fb4267492d80ee24b252bc16510cd28f63fa865a9473091451c4a199426286441049c1951a1ac24c8c9911381286624085668c2b115c253833b0c29042e1f6810a939f2034150454186560ca42a0493b8222094414f48ef8202085a46bc3e91431232e37a824b0dbd16d603d85b4915b1f4c2fd489f88de22322c1c16111ad015602a858280af015c203482d83be094414e47db91de1e5c22a873a8efb077c4e7443f82ce10fa381c93b0ed50406008835e80eb01d408087fb0b7b1e4c115c5150f4d02de0d0817480eb232c11581010ede20b403a89fb0b7901d6080876f00ea01ec08087890d7e0f0c38e8111105a08ac293879b016e0174044877d113e22b439f4075820208ac3c4871d00ee01d452580b70e0602243ed489f85aa0db430385190c361e4c44c8a570a4d01d603a805c905b227c080c8970201063e288878a820308ac53381010f0e149c545847314790406533822b0a4e14943ab856709d211cc23f82d90202211403f821702c2063c47b8a32831f01fc10a824515220fa40c7882d0a2a1ad454981110c0e186c3e6482d87d21b6c3cc87910e7a1af437a811103be2734133882d0a7d2736110821f0112164e0b389cc831f292c37f8a9107d22494336866b0be2164c0c7851515271e2c1048734831f1e643c8873d05aa063c1b781670112088a548c77b0a2a1dca547c2450fed27360c782d513992a3635b86b90c0a1aaa0eec1eb03b92a2e2b38524920f07ac48341018126040253fc6e90dc618143784a6794fe299c52a4a7f80f622ba53ec99f06c529be12d86f494cf01fc41ec217107a1e8a52dc5150f1d0bd6164847505e92956444876a80bb024c05b80b500ba0d4249ec3e712792946528878c947b14543bf49978c46193a4bec5170d79245e28788a78a221e42115c8970455207e29e882709b2194a115c22b103e0e5c3b7851911e21e4a40fc22b11921e92115c81f04561c4438a88a70e320e2c1cf83970e1e1c1c3868a6f0c0a146438989af1217145c51948a78456144c386807f042e14440b287128457229c11583970ec614643bf88f180f61fe2453c22b0b8b245c3c2422b8456171436c839711e11716497822b903e08ac28d838b073e0e5c45388e90e5e1d9c1f482d50eda17144be86ae8b8b0fa452585c4914f0e7c48583e9132e145c3cc873d0d7a0b5408883c30c16229a4cbca4b0dfe249428b866d0f321cf42f882d5114d242e1c5820e8457207c4df899707d208ac3cb87a3106e1dac39d807f05aa0854485891912fb04444ea87cc92170fa412e85c58dfe242c492422b87d20d9411586490ca2193c3fa87b70c4617144f6807f042a28f4521811112fa1f3437a825b111d290e28786bc947b249412e86fe93db143c3b645c5848a208c122876d04aa17143574997937e265c3bc83850ed526fe2898888932f) (ReplayFast.packedGroup 6 0x64430d878b0e5b181c1044529871e287c3c587350a521e342268a8505321bb4432882e899f133c39a805d004608a43b9872d0efe045c1f485df04ce088404480a711a216840ef861f0dda1f344f2472d8e6a017401189690d6a0c361c7808500ba08a429387c3042a110c186825d0e5925a61c782290a4e22ac22189478f1a07ac49bc8930fc1182e47183bb0c15246e20289a305d92446043891090f70974458484f8036213a204c4090fd1214e04288b2901b20341a084410dad20361c789dd0bf51fc61c187578c1e1d5c16c47c3871e22ac35c808507aa29f23ddc14d10090c3e18785a288830e3c22046878442088c1338167053e1eec0bf460f87060d241d6c7e912360eb44c845738d6625a4458453987d2177a267c25304aa285a248c5150ed90f4e01987dc879f0f3c1e9407d80fa135a210c539085d0d6e1ad84210a1911062ae860e83bb105c25a8860830b157440941018496094c3438a870d0901d60b382d5089a1fc202ec4cf00ba040403a876b116a1b6203ac10100ba133c03a876d116a1b6a03ac4cf0202017403a87fb116a241203ac53705321b3403a85731091040602e84cf0d26040435041218c0a1a52080c6830a2a021c1fa869880bb01743d184cf00ba12440c2853705321db40ee879900fe1f1440583970ff61e7c31982170ace110c237879103d60b740b0810114621bd4090850b094e214c22041858a6e0a6403a887b073a149c3b6879f088601fc3fd81eb042e1e440b086f5030a129c133893889231a8402ec4cf05321f0c02e880d03bb14dc43d807480bb1f0c29b829900ea1f0c0ee84cf0a6e0a6402e84910ff61daa248c4910ff61d9a02ec7c303ba296c1ce8527088629dc03f821700ba14543c6878b03d6252c080816105ba142c37681210956087c220826710a7132c49b47c383ba133c349869f0d361f0c2358a7b0a46145434c8415087213dc4e347c38a6e0a643e18567102228b23e1c38f13f628b20eec4cf0a6e0a640ee80750f8621ec406c76b00fe214a3e1c1dd00f61fe40ee807b101a14543e186ec901b248c4ef41dd899e1a4c34f81dd0d02021428a880c9247077c227882e83bb077452e868d11561a5c08883c9124611cc516492394261a5416a83e913aa100a455c55d1171077621681dd0d3a113c0f5882f0d0a21060b18804905f134c25584f1126e18e413388aa802f006400b8432901b1fe434c45b780662222049c77b01261a820b6c229125605b42db89228fb7203444c45d38886223453544919022174c2b3448984a2251a18bc3170ace26e202ac01300a90cce250849081b3036424440fd81fa210218bc317066518ce1c5899285ef04c431942e582ee1f6a116c10d00e2028a0a8c1510ad9083e129824b03ab09540c6c6f30dfe042c5434107937e00ce01982e5020e07540c682e5006602641a084da83ab14dc01982e50f7206342b9881f0d35063617287b9006606342ae89ee831b0b94019818d149220ba0c6c2e50f7211ec019895f0319025623d815d0129063646282e50f72083c17b82d5089a063412288a0831b28f42ea87b905ca08b414e81d508f605740c681670fe10bde17b88c492bf0e1c29342f784ce0bda151c10d00e20a8a083c48112bd015e083805694bf277c3cf4a538d7a145435a4a4f8a2e1e42525c5170de917ce37889070ddd0c360f5889305390b9601982e50a2e292c35086db045a230c160c73d0aba148c16084730f210c1e28d83fd061a0c1a160c2c108ba008c2ae851b07fa0c5c291879901d2149435e830d12f20b5437a82eb03be249c2f94a4b80660b9443dc55d10f5224e48485d8816f087c449823d0a6202dc102495f8aba148a491c10712bd05b60a2816c85cb145c17280330a6e207c03149098b4216ec491443b884a242421d4a3184ce06143e743cb821a0f2c0edc1db1301285e37689e592f21ad24edca4b0d6925ee040858285cb0b942a041138226007c46842e585ca136a280c97b04290b9646284cf045a00cc0f58a5f0dfe145c227851b07fa14643c8897f0e7a008c4938501061a149c07482e4927b24f43f586a7135709743fb493d8d6a0974498ca17042924b636d89058a2a1b4a301c1eb12090776350869d0d36077434c422d899e026430184cf013222440228807099e02644488189118a133c04c803311221ee40ae847b042e27940b389ff0a6e0624199822d07fa145c3cc830d089a0b5417b82670fe10bde110821f0112059c17b48c58a2e1e7a448c2290a81207e4d88a7913f504860b9812108191b0e01780ba8c9b07944da45fb8a4e14942ae848a8ba70e744fd45998f2e25fc39b44cf899e08c22b9c39d13fd136e28b8798899f23c43dc440d800a02ea1dfc15712590d060b88a1f070e206a199c471143e29e419943178aba18fa17bc4d3089a0bda0c2c221073a087c43d80930a4e15740c2807b02ca001405d840d024205cc06c42f785aa0db44d58434851b056c36c41d38d86097435240d98916004417b40d782b605843604033806628aa02bc1130b1500ce4df8033029a145c0e986ff01ae0a6429b80750d42015c178821681af035c28b82990a6e01d414c8537036e231436d40d783a60a341a080d70a2e00cc0a682990a6e01d41a78213042e09140358957099e0c5c1db8a3101b204f21a0c2990a6e01d4118428d8a2e)) (q (ReplayFast.packedGroup 6 0x1db43c382dd012a1e6420a846505320c644d8809f10a20c3425d409f859e0d5c50e850c812b1dec1f4873d0046045c16a82290fd6283c37a859d0b72077c4c24075803204a4019876d071e27fc00c86db003200cc3b6838f0e7a04a402e81850f3e025437f80750e7902560f5822904da2524483829d0f3217642ed85bb0b66027a03ac0330eda0e3c0c2879f08be008c0f5822910f6242435e85d9061e1f8200cc1290032083403a8019025201740fa80950dfe14dc14c87570679025629b82990eae02521a0c34905b20eb204ac53705320b7404a831988ca105441884390ace13dc2c3430d8a661f5204ac095022e0c3418c8340861b025418683418a4e21ec23989c0861b03241864095812a21ec086830d063107d603a8019025201741c181f50dfe0cf6136833d0da21b3c530812f0d490cf6125826d05ba0cf423284150872132c1a0822904da10243e98956881309b44568572867b08a4125826d067a045c4ab85df0bb20fa42d087750e620dd422a802300d6279c10b8089029a1a1a19ec2290e661e040118455067a15cc0ef8893129d0cf60118229049609b4086891d13cd0c5e1f482d508aa182c48d89b3066e0cf450641f587060b740fa8465082a10e426583170682025443d843a8683043412a84090fa60a7a18bc38304ce0d0443d86a512221fac11083170d4d0d0606482550682122436787eb04421ba418bc089062d12261f48987104a27820fac87b03ea0e0c4908319012a10ee35286b1122208a429c431984aa102414f85d50bae17642ee87c70b4216ec3118319091210ec36844898fea14f429f825507921c8442c8535080e1dd4398848d104e240221dc73300461fac4ba898488130a64114874f14c21b420fac87b04ce0e0c20d830d0d4a244449e81df03e90c361338255061a0d0420486c70d9e1b541f4842185aa27544f044099242099c0fa81df04421fac40380890dde1ba401180a707d20b54507859c83eb1f9c0fa43418da208843f580890dd60c5e0ef81f4861b0a64114874f04421b1c36886d507d20b54044857b13c107d6114892111a2008c403407580320e3c09489ff00e9027e0f5841508ca008c22f81f5134101d604f8019071e04a40c2807483eb06040a68167087501d600c81290a4e27ec22181f5150a01d20fac12913f6149c22186ff0496006402e822903ea2a142f941f58452092c13681df129e0d042ec830d0e710556011810d11a1027e00c8129151e01741c7818502aa149c4fd87eb088601d40fa81670446087c044826706821ce418b86f10046043441681df113617640a685a1013e085a1a0c1eb0c060a7439b85d9061b008c484428f87c61fa203ac0750dad07d63f5805d03ea008c2cc873912461b8a0fac7eb083607d418b86f1021a077c4ce82a483eb07ac0c085bb0bb21f8449e89230a02097435b41558452149c4fd86d70fd6110c03ac6d50d8207944174019803204a402e80990a6e0a6403a847b00661d8c4f7815d022e159c3ef818902aa1bfc136829f0bb216844508217010201ac132884f015105560ae87df0ec6045c23d821700d602640c4852707460554133828f053e07d42ec81930b4224d20aac8fb03ea265203ac0190252017403a86ff04da092c019872f0ec61b3408b8229016f0a7c2ec85a102aa0dd203ac07500661cbc3b186cd0046045c11487eb0dce077c4c5877c812b26ac359407584ce00cc39787630d9a008c110811704521fac04486e704a6077c46840198252017404a86ff04da092c04c807500320c3401984090d99025604c80b7084201d623d830d0682257c019872f0ed21d843b380750129108605b8019061a145c36685170812094c3f586e6881314dc3b48603103e1d9a05bc26701320a6405b89ef06821574019872f0ed21d9c16b844d0dce28dc41740b780321d7c04c80b704aa043418680330e5e1da4011822103d60da604488d0816f106c29b80b7030a0c5c08386af04ba207c49e89230a010c5e4d586b8816f0e1c53c830d0a6e26c401986af0442097407c80b6861b15744d740198452224436640138032004c176430788420da2094c3d300ba1024094838306920d9429b82990fe20c1c40a879f0d7a0c344ee86da861b0c3c29384430e7a008c186430f848a1222186c1eb045204343dd88a28253102418686db0ef61cf43c8805d01320a641878787062e062426786bd05e204a437f888f04da19bc3db8a3912ad133e02e809905320c5c0c483e90cc6064437f879905ae0b544e686f5141e099c2ea893a862f14dc3cf831714e10c3e204830d0db61dec39e879107a6017404c880d0682115c3cc82d509a6274c3e0862d0c7219a432682f30dea0b5c37f430d88121e441e9830d0f0e244439e830f0ef511060ef88a2861f017408b845d004608a41878267137a02243dd8686861f017408b845d004608a4110821f01121eec0b3830f014d0c361e9891108121cf402e879108ba0f4c011822902ee0e3c2fd84410f3e07ac48485d90fc20c3435e440987a614dc14c8515099e0e0c1a485290da62864509882114221022294c3d3099e017429b8735004608a41a4838305321fc44888527102a22ac22189470d69133e1e989110ee601741e984cf0da614a43bf83e90e6a026429b82990f861ad4458825d0dfe09b42ef8189062e29423e1c3e913c2) (q (ReplayFast.packedGroup 6 0xcc05b878500ce00541c0877907d202943d1820f00ba045c1e487cd0c3a1f1c29a849d09561e7423a8068816f00cc3d180a5041e0054033838d00ba033405b86d90452042c3ce860314ae1e5a085c113071a0d1423a82f510c2042c25a83ce82270e342858417079e1ea205bc26d0dfe00cc3d180a5041e0054033838d00ba02dc0fa86f30d76043406686d90452077c15285d70bb61f1c2d9804f0f3a0d1423a82f5021607741e7410b865a295c16f404f895614d41db87a90a1605944338843009e1e5a066c47d02ba021c4c740a5806602943c740b784da1bfc0438582814b00cc03a409f893a01a60b2891280cf00cc2db876a80af0e4c23c82c905f60014001898e806700cc3f6404583ca1b5a019c01500ae121401989e9013d00ce00a8057090a27a400a805d0132015c02289d90065015e0348067048a005406680a5016e1e1c3cf809f0c6a0054164839308f201743bd80570dfe21fc08982df082a214416384bb143a1f5205bc0b702160332089c2c905ea13ec4d6842282170054077c393107102de05280cd002a18d4019c067048a017401987610ec6015c1f481170dfe177c12e82670d5e08843e680890b02186a052c06900ce005402e85370452029436b8393016d033606683d3002a03ae1c98524819b005429b80670532159c23f89e907a502de02e809904521d7c0db4069802a14dc033829909d2159c03484790a4501a6033801500d20e4c274853705322a2a052c29911a901a608387dc80cf019c00a897f002a230c52f80a5016e1bfc02e801500d20e6406686f504c61af449985d50fea0bcc3328798819b00541cc80cc81a314543c540cd819a145437682630d69033600a805d126617543fa82f30a2a19943c540a5816e1bfc1368245002a230c1cc82990352099404288cf057a266452f806903ca0a742eb8629014a1e4436d84a708b2054c20e40b784ba294c12d824500ba043405b8a6f0197145437640b7802a230c52f80151492005403481e5054a176c2d985d70c5202943c886db094e11640a9812909ea193420e801b066a134c15e8a750f31029600a85150da6248c4a5878a80d3005402e809904520114496406787a625fc00a405993ba1b6202bc26d1416249200cc2170a2e021c3b54015803222243b580b7041a02dc00c86d902161bfc0ed805700ce1bcc052836500321e8c125826d0e76017401182290eaa1c9c44a85d50bae17642ee85ab0fea1f1c2d0853d047208dc05f80bd01820704247810d0452279c0548015011e033406581e900b2165c29a831b0bc1019e02b836500321e8c08586ff049609b439d805d0db2008c11487550cfa077c4a785d50b561fd4033853f047208dc1d4806901d6065c4f38113022e0fca033c0190f46042c37f86d903b6015c125826d01dd015e0ed80190f46042c37f873b00ba1b6401180b70eaa19f4393877905ba015c3798067014b281435d40678de60174125826d004608a433e8727021a22544f385d50bb2022c2d587f50b7614f411b81c1091e06740a38149134205fc168879d088623e202bc24b04da08a40ef894f0baa175c2ec85ab0fea171c3e385a10b7614fc29e83f107de132c0a280d1047208dc0cb817900ae16a4061808b00ce02920bcc9e7011615ba085c0190db2042c0ed823300ba08a405b80190f461cec0ea818d060e1e140bc89570de6176454385a100d60dd20bcc019016e1e8c11981d5031a06cc077c05d021a08a400c87a30efa177431185d90b42175c3e385d50fea0d241b2873b00461d5439389e701520224032853f07c603bc1bc808f06fe166c3c283c9143605e429a41d584a607520c6c0190e7601741198023045202dc13786f3031a2a1c086806b0c260a7a137c0190e7601743bc82dd004608a405b87a30eaa19f439381df0efa17542eb85d90fea171c3e385a10b7614fc29e83ef0996051406881b383ea1aea068c1df0452043446880a9011615dc0bc8535079a0344182848f036505e625984a3060905160a7814502f2110c21f82e483b7006452a416d8a2e1daa085c0190db2042c0ed412d825a0d42085c0b704de09c413380190e76017401182290f461d5404c82cf0de6077c08582530f0a045c4b788d10baa17642ee87f50b4216ec311837500d601940b683650692005449588bd05ca0edc19785fc82db1cec3aa867d0e4e1de416e83e9062e261c46c879709961e7420a84628217006405b82cf0de61e8c08581f50d7605b4183c3490df60f3c29885fe859f021c54341f584ba05942f4416d83be006439d805d0ef202dc1378267004608a43aa867d021a234415280890baa176430387c10b4216ec0fa842d082a05b4113844302ce05e41688a0883eb1cec3cb82e505aa0c1a0edc0190e7601743b587a30db202dc3aa867d02160f2c4d586ba830b055c402412982a61102085c25304aa1bcc0858582816f006404ac78f00eb14543d140198252006404a8074813f00cc3b64095806608343b64075803201d4094805d0db6025404f86ff04da1cf41148787022e252405b409f8db61e1c39e85370532027c2328415030a1db41c183490a4214342b385330976161a0c2c1170cfe1d643f586010dea1af412883c303b5027e29b80330eda0e0c1a0409580ba08a400c80750f0e04a404a86ff111e09b433787b71292255a04ac5370066) (ReplayFast.packedGroup 6 0x204437240ed8aa215541fc40d581c603b2031c52f022617da02cc0d50db6018c02c88411209051e2a9881281ab018c0c2805881470f2444c406380b20004366806300d6055c10b406380021db4366806300b2000438f86750e8214dc500815705ae1da43ef86ff12f21abc0c8810d0ece052c3b0815110660f240a3895102d2175c2ec85dd07d616bc3e385a10c46035429a80a3080e13ac27680890b09051e086826704d6088404480a30b3e16842d787c70bb2051a0bfc4a50ec9052e086800114021da438f86750e82065c4ec87630e5e0f2444c86270c3a1edc2d887c71206051e06a82a480c71b6402c8001030a1daa02cc06300b2052c2aa855302fe1a9436086db0da2051c36b414b82fe052c36d41998dca206a0a5c17f0d82018c35280590296066436b814711721b420ccc05902fe148c239890482ff27740a54179894a269a0a3c251028d052e02c80630a6e000437386af04a205e42a9883302961db20bcc00100b21b343b6815193de29da0a5c769028f0f240134059800201643b54133867618dc4db410786421312013c4ab004e141a040c76307061dc2031c0630db62414000812f0d99018e42980010eda29dc0ae8a2280ab155445c40018fde041c00087e4804f1f2429a400181320154013806302a2020428b89bf01920d3c14c8099026606443cf80010a8205e442b4133828e26fc099815100c60b7c1e18027021a01c428b834f013203a414f85270bae17642ee83a30f66168431183530152172c203414782a228aa040c151026626fc1a780990aa602042924133937e052c0a380630322054441d81330a2e1e7c2a084e70e79052e0318071021a009c0bf814b0232022444585a10bb20a7a0a5c02700c604340a5817f0a2e0f0c4df89d90f3e0a7c3ed873c831b03a4291417f937e052c0a8810700c605fc09983890c6a149428c86ac82ff05444df81070a2e18944f786ca829726fc2a9814a82f302240f582a282671ccc36881330f0505a6407829e810302041d14133821a009c0994151937e15540a5c52300c6145c074413383d604ca02ac22900a904ce14d81331301015628b8054828f11ac50140638a2e0bc410b816500c504661108223052605d2040c47f140501be148821e804f041c28b87a70132145c013822900ab06b404186da804f1fbc013403b87621432013c5130a2e1d6433f802706ca099c3d1822101120204297852d0a5607044ac8269062a051c3cf814b022e015435e8071045a0f0c2cf85a10b5e176428381190075015608b826b04d2099c11080890a2e1ca43ac867f019225e437a850703ca175c2ec87b711a2171c2d08055111601ac0378217029a06bc0cd823503321ec41dc83e50755052e28b826706ca041c0a3879f043e059c1108089069e02643c386250a4a148c1cc844301d21cf435e897907ae1bd40f2814b0db6008c0c085bf0b4a1414053414b836608820a3c09904420d3c2a98a030a4a03a423f86bd02fe0e8a040c0990a2e1e8c133822101f2022408387590cfe052c3cf8151022e05a43808269028e145c3d18267020e0884044809901f2052c3cf815102d21c041358269022e1ca43ac867f053203244bc80810dea272c36d850711a2175c2ec85dd003a171c2d086230b16222c19c856d00aa06644b941698a2e099c300885d0d7a1bd411681330a0d054610f82210f0e18942a585230b2210dc0c681748297145c133834f013228042a98a030db605e423f82c0828f1af4038822d0786167c2d085af0bb2187c28381190f5a00ea09ec45902a605ea080c14f02d2052a013c1cd0a2e1dec01382330a2e138c284851704ce0d3c14c8099032e1e1c10f81670fda04043cf813d0db600040ce84e703d6098c2a1873d12de1bd416d86350bb21e643c885bb02a6296209ec9d902b61cf410b833b05e2003c0fe80e9084e1e42080c21f0aa61efc0ce40278a26009a000c13d06120002013c517039a1dec39487590cfe09ac134823304ce0a643d18101028e088408b8553043e02243cf8167004e1b6c27381eb0e7a25bc468883b0c6a176400e879114da16842dd858b02f6054444540278f461fb441a808107c21af413280e9004d04063bd878702021e8a0e6c6ff039a075428b82670f0e045c3f68a6f04ba141c35e85d900e216843f380a283ab145c0e082670ef6040427141cd8a2e1e7c28b81c104ce1dec4df8553028d07062978700836f11ac26f41b3906a06320cec2210a4614941b9854f03a210dc0ba417f86860f5c0bf854f0822138419841978aaa23020c6c55511da05fe1fb809682f3087c110854d0a96148c292859101fe10dc1d183f908fe0c442724081810222ca0a3c2210a9a05161b98524825308a44b84113839a152a085c499040904062aa827e819b232c05bc25310b50296350810104aa299a034c50f0065017604382ca809f021c26b403380ce005405282c900661e8c10780b70f0a0d3c02e8069019a1b64114804f12ae17543fa8859149a027e043835e809f0174019801500ce029403480cd0db208a43d1820f016e1e1413686ff059e1bcc0ef896f0bae176c3e385b3009e1e7423a89ab0d760f2404f853480d3019c05280330f46083c02e80b70f0a045c00a83810ef20fa403485df140e08a41e486d90d760574042821680d3019c052803304da1bfc16786f30366))))) (q (q (q (ReplayFast.packedGroup 6 0x1d742ab8708865b146c18e808100020f0438487230aae186c3ae87f511c90c8e1958327064a110c240847b0ea21d2c190c4a50be90c763aa85550ac20c6e3ae80330e110c661948327064a008c22a88dd05d90c5e51b8768853b07f414e849305350c5619b83c5080d0c4e24e826e861f097c2da41758aae05d2056c74d02de02b441f42e589061512098c1310d85020604085c481a309fc53482c0813f099c442408181021a5c3e78165013d020651f8081013f1dfc28a87868103027c1c1839305ba020412e81f503fa0734068850d028f059440b40d18a36150c24b878905b600cc3884081841a0d3c04f808107261ccc16a83830a361e1c368802308aa0344388803304521e2400586b3124209541728267022607ac5398749135d044e114890913510346368878710de25b43c186eb0956078c06882870aae044a068c78302b21e2204fc0d104fe027c0f4805701a2027c3b8851b0f1200cc388827f0e660b54293896d0dd61e243c3844308f611cc368878303c612ac0ac409f84fe027c0ed860e81a309fc4fb87110a3602640cc86d10452051c53987870f06113c06881e900ae1ccc011800b12121acc49085d904aa0a92068c34901a1027e1a482c9013d06660bb8198861b118428e4309881e0ad2183c2ab01a60122179c38911fa0a12177c01f11990b961108089014e25842ce405f85660714079805f00a1040e3ce81030d390b860fa825d084d05fe0bf876881cb0fb4072840285bf0e4c1af42db8abe147c14e418f885a063a02ac63f00a90b6644f805485af10b44154119885a0462167c9c500a90b2e50f8054858f10b44e042c193620152112c22500a90a8e4548054839310b40e441918322015214fc42d13910a7621e80548537214402a428590760152141c9b900a909fe4fd805484fb24a402a4207840e0152138c42d050509be212805484db211c02a417382e60152135c43700a905c60b8805484d310b4245425d88ca015211bc46900a908d62388054845b11bc02a420f88ce01520ffc42d09c907f621c805483eb105402a41e9885a0b7a0eec42d090d076e21682d883ab11ac02a41cd902201520e0c25905c106de25284ee83671d1c44c40a38222028a057c74d015e20fa0d7c2b7056607fc13e41ad86920e141ae41a3895618620cdc39313ed063e2928523073e122a0c4c3c31175016615b82b3050a012202ac0550f2e0164289876681a3021c168835e80b3021c02a8797042e05940c740558fda146c02c878109b61d9c25f80550335016602c84db0ecd016628d81a30d6e09143cc80d102ee27ac39b88b50d3608343c581790f2a22fc0c480590e29068e005826103371e6c019871481a31e64122819b0e2a098412f86b70dde034434d839710161f1403f87fb055a157c05d802b091503460d184ab134e1cdc4f4847901a1068e38a879510de03420cdc6d50f32091428d80330f3606b434d819b0f2a154c4d780d0833708a428d80330f36002c35b83c903d6009c0cd81a30dde14540b1878a835b1e643fd80d08227044c10f419b8222149429184430a3600cc3cd839707261a6c0cd87370452008c48485d9054a09543cc41a38f2e085c0d186b70426091403580330f36154c3ca879907921f3c34d87e10452175c2ec87c70b42145429a88810f16127448a87368347021403b876700021a6a0cec01b05dd016601980590f35066e36a851b0d3606660418058830b053c3d84133879204ca081c1030abe06140cbc491135e1d920c2c55f0f89040e3b487c50c661e7c14c8a2713f21e841cb8a2f07d2216433685f10c4623cc4fe86b90f9a040c03f80b482eb0a1c15a4169896206d418e841c82b3134c31584f082af055c38b87bf030a149438b815908e61c4c0b4882102e905a638b815908e61c4c0b4838f02eb1464386416982d21c1c0ac87150e1e243c38b84730e261c440cb89cd043e05d41f183e903a2153c38e4197827a20620c2c71708fe05620b4c63f0e2d056629181579466242c38688f70283021c3fc413d8e36145c28a870d0ff61c4a099c4ab04ae14d2096c11702650476266842e81c3044412882a481b311ec0ac40c788f2223204bc0330ede0004351406183c604f2005c085042e03640b4816506c6002c1c981968017021406c821504ba05a41b183610696085c002800b018e0d2416e8061012d031e3ad81410165025e1a483a7018e055c04b812d01c1031e08e884d01f20382030c085042e03640b4836102ca0854005834b06920d8c12e8055072e018407080f9109a031a0b4c085133d050643c80e0808b077c02240cd819a1c6c370824d0df1036606c8085115d03661ec83d102820c4c1aa83491162037c131825d07aa021441e88b3042e1494293800502ca154c05d84c31036036424d81730345036606c834702e905061ec83d1010a05a40a083130a5606142868495012a22cc10b801106be0e0c1cb8199103605d4025829301d905061ec83d1028105a61ec83d1122e0506385831281bb03cc04b406182d20d2c2858853010a2a0443d8215042e206c13180df01ba0044030814101e60d42030c04700c205d40d181b709860c8c24d8312832f245c04a41858a5610620b4c085042a085c06f8a8282af0d2c063415182ba11dc0c94113902205d4089804b03a227c20a5c29104f61e9c019871a8227) (ReplayFast.packedGroup 6 0x3dc207802f0316064c10d84ff01660024475417582ea080c17241758a3605541008359070d055609a851b015e0abc1438386826b0aa448f82208247146c4b38387068e27b208cc171044a056c014c0290315044e0c580ad005e0c2207bc203055d03560f9874c819f0d5409a82b4811f0bcc32b40658452008c0f5833b0c8a18f432187b70afe17bc31187f3054a0dd4053862f080a0354067836700c901ce2af805480cb019404785970b2a01ca055c6dd00771e9c28b89dd0edd00563b6850f0ed61f74055870d11e21f743a986af0a4611e439780150dce00ec3b489ef0d9a078c12e84430a4a1a4c3fb82450eda12ac4d3839b0ec20b540ac876f050e087c4638287038a07440ba835d0a9d02ae3b587dd0a4611e439780150dce00ec3b489ef0d9a078c292825d01561a4c1148023064e17640b286cd0d2608a410982450a0e0cf416b403b8fba03dc01d876c81ef1db4239832a81eb11cc50140c593da1daa034c0690ed902ae47887dc8077143c01d40a389a61ffc32d4083865a1492033c2b10566048c02440158eda0cac0cb8015093a031437e87690eda05fc0b1826f12da1c34125808304c61abc4f786cd03d6113c2918525042e11e4397806704ce088404480ab0d2608a40aa406783d61db428d80f50d26019c08889cf014503d608680230225020e00a876d0ffa05fa040c123010207c41ef82b0802b27b43b58015129a1c3429185250eda020c36682290d26019c41b89790e5e1abc32c833b0ed226bc53b40838eda00cc3b7876b1402020c2428769077e019c39786af00b70cec32c401593da03d43b780330e1a097c00a81f1038e10c200ac9ed01ea1dbc019870d04be0054158805b056d03d64f6876b01ea1c3412f8413050e25ac0f882b081eb27b43b5876d0a4603d43b4847314ed03d64f6876b0eda03d44f7884881eb031437e89ed0ed625e435782490a461b340f5876d01ea14d453b83c908f20974033872f0d260464086802306d103d6330865f0f6e188c07b405b82c206ec0dc805b01ea072a00ac0150ed900ee291876a802b0cac424851b098212e44aa84bd02c6148c2d3847904ba107c386801500761dbc296854d0a920a4c0ff40f78ed6031437e824b12f2148c29286af01ee019c349819902721b3207bc76b01461cbc41b84850d26274436640c5818a1c3413d825b035e0ac41c781f0818b1db407b80c50a5e0a442a640f780d21dba062c76d018a0ca43b780690e190316062825b038209ec120853303420dcc07b81ae8343031412d827b047a0684198836d82460204028433184b606ba195c50f0ed50ca6470854704b614bc12080c5876a03ec4bd80c4864f148c2218908864b21b423987dc838f071c46941cb8396014218ec32d067a0b7218dc8f10d250c6603f88ee860b14543c9430391e216f2180c2c3046f179411b406780ce1dac419839885ff0b5411ac5f106d906162b88234807b00f40c2416b807a05aa176c03d10390ba601e856a85bf00f418242cf807a15e2142c03d0b1d010e01e8042846f00f42fc4235807a15d20ecc9270ca1075624e89e2836f0fa449f41ad8d0a0004370404189aa0764279403f898e103c47a400f83ea08dc0ae8427001e0fd201ec759007a145c3a0403d850a1cac1d1875506360c0c18082ff008200fc01e81ad0e8a0b7416f868f036e148c18e81d5046a1b2418c845d0cf207d417481fc846b1a3c1d187550eb20b3c10684470e950756194832706360a1439581ad0e8a0e8c3aa82df0d1e06dc291833106de0c7419282ed013624341c8861a836f0b7c34782850e5606b43a283a30eaa1d641958327064a110c11a86c900460c6417681d504ba17bc3a8874b0c7a06da16fc31b050a1cac0d6874507461d541948327064a0e5c03f880b0886237c28189f4835b0e8c3aa838306920a14395831b064e0c9416f807f101606b41af8443076e0af44e1872285bf0e8c3aa83830eb21a3c16f86c9046a149a16fc3a30eaa0e0c142872b00460b7c221852685bf0a1439583a30eaa0c9c19282ed063a2082142c3a30eaa0e4c181830105fe010401f803d050a0b7c33c827f03d2015a16fc3a30eaa0e4c16f822d845a149a16fc3a30eaa0e4c2938a5d08860e743a8428587461d541c989990d920a1416f874b08920e7452e875085bf0d241d187550592021c16f428587460a143aa430d845e0c3218dc7590742143c3aa8343065e0c6a01dc3b300750e8e287875887431d64191850f0ea90e763ac832b064e0c94190439b867a14921ccc3450a490e461948327141d0c8e19c852485b7155c16d402784a6009a11ac3230469018e14880628253094c094438f81ea234a0ccc099033101f61ca807c871b0ff42b3438787fa15921c2c3fd07410dfe1fe83a482770ff409d413f87fa04fa1bcc3fd07b90dce1fe83fa826f0ff41fc4081826e0202091c123010104d609a808086bb102c0404357873602021aac56301010d462ae8080868f0e440404345873a02021a1c56101010d062ad8080867b0e1c0404339871e0202197c55501010c7628d831d01020ca419585eb0bde1fd430f853b065e2432174c023064e0c9431782e90ea20af427b829a865b0e6404042cf859e0cb43a042cf846a0ca41938a130e8a0cc41b78089059d0cc628d831d0102181c3eb861b0cd22434472832f822e)) (q (ReplayFast.packedGroup 6 0x1f14058c7b90029015602a80f50162293a09cca770f2102c628c805580aa154c3e28553002901562a98055002a02c4274815700aa145c06e40558aa61efc02a882105ad037635080010ed9033e34680010e5d02c6501846d01620a1c5008553044203744ad80730aa604e427088c681630a1c2a981b9019e012c2708883016104e60a284fc81bb259c06e88ff08da148a040c1bf0dad000e0d681ff042601ec04081750006005400086a0810305d4033800382ea146c0f98003012e06b43da8080800707cc0ba85570aa607440fd81ff04ea05d400180010eda1b3451086af0792095409c81550a2a175c39787650f8e058c31a853505ae0c4a0ffc17504e507ee0ba851b04ea066413941f380f6084a0e7c51b038300cc181418b82ae157c0e8417182e21d920b0c1610431019628f854303f9013e1c9804e8007000c197832300ca062c001832f0f6a00520c5c003065e0e641978015000208c20b8c1710e250196001832f03ba01940fd40038006086c10e871b0a4a0ce4033c5170029000e0ee821504360e6c00183990381000e0ee80cb00ce07cc15b836d0006073c0c541c183ba086c0ff82d70382206a10ec51b064614941a280968437146c109821b006622dc28d821b00660d3c18180968437084c1a1813d0e36145c28d8343010e0202109c161042d020604b870c80cb020403241a983520c5a083c1a9020d036606c806480c706a4031420f914a0192085c1a9021508160d4820483ff10c403241fb882601920fcc1a912a507ce0fc8064834b06a40d241f1835209920b0c16100c907ae131806483bb097c03241d1948a1e7a0e5c27b1452215412c805e838f0c3c032416583ea05920e0c17306d906fe4ee87690322144c3ce41bb8a261da20c8c1bb0e2e146c0c881990d3a231445a8768837706fc0e0851b013206ec0e389ef0f19071e28c81c193ba064a0dfc0090d3906ee3ce869d0002242a0dcc74d056906ce0f189b4830b129c30c40bd817a06120d7c349070201720b1c16300c906b64a6806482cb05941078874834f13d40df84ee8347134c3e087f50a76068622784d306760cfc1f483ed02d5065e16282e683270c943b441918f4200cc0ab41878f2600cc389417f8d1a117c34e41798d56117c35c4175950a01920b8c0010d3105be5088a1282bf12ac0d188030a690556114811702a9056e09e868882ab07ac0d9414383ea0a7209bc49303f902c62a780b10a9504c62bd88d8823f03fc09b40b9823e03fc05c412d857208dc162412387ce14ea08cc9dd0d8903f60f3814281f7185c32340f3879222ea075c3b501f604da06bc461045e250a02fc05f05610356079805081a7053432a40cb82ee035a032ca4b0dce201403281650a221bb205ac393045901963f7806501a61bd405a81230132032c0d6838d0dce03ac08c86ed00ca034c37880cb0dc202d409180d50d8227442ee8623013206b437381170de6226407786e281d7002c1e486a68197292c3738a810de6292c373806501a61bc437a80b502461a9c1e4810f01961b8c19d81791132269c376861b0c3e12743fa85ef01d6064412e829b0d820af422f899a81d7019437985570dee034c37880b501fa076c147893e81971bcc37a89e908f2032a032c6f300ca1bc437a89af0195019603286e30de6292c07586e680cb019437084e90dea02d409186f305c604b436081310dda129428b86e710420a0c53f86f702aa12dc15884f905021a9c36f824f134d055609886ed024602d437a80650dc209140bc896482631bcc09689ef0d8104b652586f30246008c05a833b0dea1b9c09688210c3e1ba42f789d7039a032a096c0650dc21bd405a86e702620f24096413180ca1b8437380b502462264087812d8d4e259445840cd84ba0a6a032c0b5024600cc00080d50dee1b9c36081eb0262008c03286ed02aa117c01181eb0452045c14c88e7025a1274284852f05a2033414b842882ab048c06a86c104521bcc193863c80cb048c06a86c108be07ac05a811700021bd4252806511cd04c609186f300021b9c07586e2816b1bd405a86f3026204d61a18524816b1bcc19c80b482631bcc37080330dee0cbc0918099035a0c8c37341238246292c37341238d0a04643fd86ec8233145437a40d381a61bca089c245104503f62af855714fe1bda07bc3e904f90356379803303321bda069c5530abe1bdc01986e0816b145c37340198f460a3400c40b383f6215a058c52d026d02be17e838103d102b60b8881a80b30244110807b01f900fe1a2832f0a4900c62a885cd0a56069a004c15b001100be30285150ef500a616386be8013002401480310161002601f8029001200bc0c38308806300fc0b78009006100fe004802900b2044c02482a701a500c6048821b10d60142014c0d501590026014816f001201ec3a681310e8602d2014c30700510026004803f073e0e5401880af01620244024815f0e0502c603d80b2807f00fc20782ab005e062c10d807b05ed00fe0048119110a00fc0b382210112024405880490326147c39d80490326147c3bc82d506e201240c9851f0ef20b542218432807f0c1c10e80b10315002605781190a3604d4004835506ae00fc157840f005e064c45081dc807f00241aa80490122144c0914009826a146c0ba8009040200fc41183848013055409a80af0406) (q (ReplayFast.packedGroup 6 0x20425580451042284c1978443026619742d988e700ba1b1a03cc5410d9a24bc36c8003007e1b14019803b0466002c0f8403f925e1b6402a80810006150436682610db600a401f86c7033600ec03c86cf015618d41a48133011e1b4a03cc0b506ca07a402b8904807f24bc36c800300aa020436d84ab04c200a42a086cd048a00fc29b80070d06269c039c339026900fe02a8081007627e42ab8323134e1a0a012c03f000d0086003839f13ed001e0108519000d0086003834f00aa00ec010839f07160d140e88a4f01a2145c0174021800e00840638a4e8043001c28b851b007600cc38d8791026a00ec02a879f0a3600cc38d80d103b61cf404c86050ef6024c05c40078076146c0198099000e01cc03c815b004a00843fd8790805f1cf4302877a804301543cf800303c6129c22c8021016a212c49c809f0ef5008602a80990a3600cc0ad879f072e1cf40108319069200ba03cc0070ed901ce003803b0a3600cc04c815b00121b6a003c007068a00ec1cb80550a360e7c3978769071623a430280d114ed001e01d851b006604f4003802586861f1400a4007800e1f1400a80078076146c0198007144a19d402a838d000612ac00486cd03c614543b2827f151220041308149026600a2003c515000d008603f8024800f18cc02a838d0012001c01d851b013205d403981030f1a2504014827f00aa008406387388043015433d872501020fa428d8033041211544d984d909ba0b541f486090c1a181c3eb858d0c3619a4010840101ca0cdc17682850b12173c060827680e7001c0b78072800f04bc00383c90051001e03c8127000d01ce089803b0cae197c3fa8623036e235c03980b50e6905d628d8033145e1b3c3b9827f02ea24fc333866b0f8e16cc0b7811313c604bc164873082eb09fc22784d30cee05bc0ba81130cae19743e085b3034213ba0bac3c9025e0ffc01482bd0592217c03c81270e6218f405d85ef033905be25580028293113c26986570cba1f042d981a109e5050e0b787e88227044c29a412f876e0f241b18079005104162548a6281c3078c2558142812f0f04030c33b02bd00ee46487a500761a8c0ba81cf027900ee3d2809900c208ac3c980e1012e03bc070812f0052000c128803b0dba08a402a87a103c61cfc22f8023126d038634883231011018604c87a5030e1c7404b85bd000600ec36e80550f42078c077873f08be1e9c2558129110e239a021c1e3045203842ed85b30bb216ec2eb86290b8e16bc128800102a61164253861502d2107403081b30362190416181c30292123c2f185690602170c021806d077a04140cf418780ca1e9402a87a1000608ac3c987a70956095c4d3873f08f2145c4f4876e82f312ac12b89a682eb05e40ba8611005105e61a1839882eb1e9c001803b0dba01543d081e3095604cc32e85b30a2a1e4c063873f0287117c47340ab86860e6a032c753005300a452186ba80531af428a86b5028607d412e827f039a02ac01486af028e29ec032850c8053000c28a86b50286073405585570d52094c13f815500aa1ae425580290d4a078c00083c10d0214d416c865d0d5605e42d988e68157145435a8143015601ce12e805514f601ca0aac055065e0c7416041438a36050c29281550d02145c48c415580aa1ae401486a50006078c2558155089e145435a81430a4611e435588e70c7a17bc19d802313ae1ac441080aa82ab050c19180aa8287146c0a1832f06861afc01986a88287015435c80290d4a113c28a86b5000612ac0f181430d02055435f85570d5204a400085db0d5e16cc47380ef0d55055628a86b500aa1ae400184ab00521a940f1880107c60fa4358863503b6145c3f486ae8287145435a87fb015502e61bd837d069a02e41b94137853e149a039c2d1028500a6529807301ea00a435e40f588f60d0c2914029805202ae28b86ae805301cc23d897702ba01545098a7b015627ac01440ab83ea09fc0e682db026e09ba039c47b0a361aa401986bf03321a04405897d0d5d00962928215040e0ab4012405581ea01540aa84e90156055c4378a2c80ab055428a84e90156055c039815509d202ac0ab855f10de01543b9882114ed01560ba84e90156055c437805502aa061c1f484210d6a2a0428b8192830f13a405581570abe061c1918324830f145c0aa405582aa13a4055815700aa21bc182417589d202ac0ab81b9100d055627480ab02ae157c292817509d202ac0ab81550672064c07a81870d41055627480ab02ae0554437879082ab055427480ab02ae157c3df86da837311fc436415582aa13a405581570abe148c23f873c830f03a4436417589d202ac0ab81638d7a0bc451a415589d202ac0ab855f02aa208428c832482ab13a4055815700e605dc0aa80f50ef60fa413880890b26206a0aac0550f4d02ae02a851b006602ac0aa80550a3600cc07a86a302ea058c094800282eb01541a8821c82c7015428d80330f4d055602a851b053205540c3803301ea025c52e873f0d4617642dd81630dba08a4011849f0005058e02a851b006600ea0aac00300aa03d428d80330d4626bc1a887a7012e297439f8253022e146c019803b0dba08a4011812903be23442ec80890b4216ec4c1887c81eb015428d84e901ea07040ab40f590de03d20a2c24d000503d602a84e901ea157c0e7815681eb) (ReplayFast.packedGroup 6 0x2902013c791004e143c3c7405f81da017a013c0270e2601bc1a187910646291a037c0270e2601bc0b9893080df1e4402a878d000601bc36981e3095e009c38981330cba16cc0708735148e0e4c05a844f09e2134c06a852480df000c3c880270e261ebc12281730272001c34c807300aa12bc3c689a713d61cd201dc33b01f5009e48b878f020a01543c681e50066009c128829900de00ec34c8171021a0a942eb87c7009e009c08289170f1e015403d878c8077245c3c780550f1a009c08280250076175c3e3807a80df245c3c780550f1a009c08280770bae1f1c037802500f704cc3c8406f853201ba03bc299007601be34c8171045201ba01dc9170f1e041402a878d03ca00cc01382510532009408882a104ce0884048807b0f9e08540a680110f22032425781330a2e031c33087650b920e5c4c681b10faa065401d406f93ba1b4a026c0930441009e07787910f1e00cc14c804d02e2009c027c339025e1492013c78f00aa1e34082806f0da6013434c8229053205c409480270bb60edc2d980e1009e1cd2037c29900ee22ca026c897009a03ca015c823072a01f406f802a80a30494028810b00dd013636980550ba6276c37f829900ee08543c8802500aa1e340828247042e1b4c00881070e6a0cec0af8a77076e0132083c39f0056037c1b18a76820b000c079c78f01df143c3c8407780ee00fc0b8409b845e043c04d851c806f0cdc01b40278f1e1e4402a80270f1903ae28885190f46001c3b640d983ba25141084029807e00a40b040cd80aa01d2061c8a70f450276093811300a1026e4cb87e2806f12c41e38037057e0c7a045c01f0e25011616a82ea8077036c121400d8f6a01a408c871b11ee022c3da8069001a00fc3fc400d8076076c3838157089e000c02a80450e3612ac0ad800d0f6a01a412b89a70a4a1a440ac880105aa0f8c3e8870e81171ed407780688077003400f827f0e25007e28a871a801b1c6c47b801f0f6a01a4168803b001a0b8201dc01f0f6a01a4168800307060e4c16e805504ba07d40a380cd03fa0d842498106803f055c3da806906720e4c383833b0e360e5c34483830e1e113416a801f0262022a00fc03b02ae1ed4034833907261c1c19d83970d120e0c387809d003e275a045c7b500d20e4c38383830e1e022c046ca410bd5022e0ab87b500d20ce41c9870707061c3c1cb868905aa022c22682ef05fe03aa045c08d021100ee3da806907061c3c1c9870705aa055c19c871b072e1a240b585150e26007c317820d0d89007e3da806907061c3c1c9870705aa055c22685eb0f8226240ab87b500d20ce41c9870706760e5c344871b0bde187c079844d07061c3c16a85eb0f82047430388e30b56026c045808d0c0a1c1433980d905da0b7c00f81150b5a174448d80c304f20f8c01d86f910e608e206cc5ef0c3e17b43e383c5020a100443983e30077031c049803a81371ed403483830e1e0e4c38382d502ae113419c833b0e36135406c83210135036626a85eb0bde1f0431e8435037a13ca04dc7130f6a01a41c1870f07261c1c16a8157089a0ce419d871b072e1a240f789d70c5e0af404d86c501b218e432186070f82188c471811d062a04b206cc041034e127406c416b8f6a01a41c1870f07261c1c16a8157089a0ce419d871b072e1a24084816b026325842f5863903de18bc02081a7057a1b1424e84a501b21c4a084c10907d604c20b5c7b500d20ce41cb868902ae0e4c383844d07061c3c16a84c9046a03ae33982cf0bce1ed4034833907061c3c0ab83930e0e181416a844d06761c6c38286310cbe190c08e851502d61be40638093030a12a408284ef048a132c12080eb007506160cb89f311b505ae0a2810513e60bb41dd89f481ff0dec07f816a805700ac03b80ba8307146403440c9819207c209dc0c9027504fe064813e82eb03241bc402983d600a208dc11b0051037e06f8028825704ac0144125824a00a20b9c261005101de03b802882df14dc1c3416b8a6e0dca01dc5510075053e2a5803a8293153c01d413d868200ea097c32f0075049e145803a82270a2401d410b852600ea081c295007503b6143803a81cb156401d40d58aae00ea068c52d0075031e297803a802f005c0b540c580aa063a060c459030902e622c81b2816708bc0c1400793f2001a057c055032101a6034870c81571a7c02a869c80bf087c02f8220813f06941214069818a01a428d809f1066005204fc0030eda01543b487dd013e1b34055872f01c219143db8129063502ae02a876901561f1c09980290956094c29a83bb020a171c04f86cd053206a43ee871f0cea11e406386930a4e18041c486ff0ec202bc2278164815f27442ed85b30baa181c27a84f110c60ffc174836b029e1342055c09f0d9a01543b487dd0bae18ec09480e10d26031c397409f8fba01a401d851b03321a4c4ff80550ed212ac1cf872f06761964014807707e9024e148803a811f02bc17c4085950200a203cc0dd0e3501be10f822102e60352031c513002901760678706808b077c0fc8716807f021401440318fda002e36d85410d9a002c3fd89048017011449786d9007e1b14019803b00061504366800b03e214bc42b829100de02cc07c8205021600c4031831101fe03b2022c92f007e1b14019803b00f21b642a086cd0692074c1c1800300aa)))) (q (q (ReplayFast.packedGroup 6 0x1940018049026e003402b81d109a604cc32b87f5130e28ea004c07f0002019400781e9015e19fc3d187290d421dec08780090db608bc22981ad003603b410f822102ce0724021808901261e7c38081e30a3a21dc328864f0c9601b42e08623066605ec3d587ad0079006e000822f08a6144c3b68035021e19fc1f4809b0a3a0edc32486510c9e15fc3118405004a0cd40d1801b0f3e02a401f804f00d602041b040098002003c0f4803313ba0dfc01d80088087000407288c7008e012c0e2813b0569009600080350cfe0fa420283350346023c01f879e801f003c3d181af12b9003e0d7850f02d9003606a85228003029402a802b0002003c006800303a20094041807f00f20174255805a804b029428d8025025e022a007c0a500ee01f4291852700b2003c05280770a4e148c04a805500560744001800100a60f0c28b86a10e7a01c4087833b1132187431087b306a60af403a80370062078c22f804280a71db439781790d25003e05280770a4e148c06a8095000201f416c8049001e0f0c28b86a101321dea007c0a500920b6403b852301aa149c04a800100561db4349809d0ec1000603f802b00ca01a4052800d0002020c007803100ee149c291809500aa0744001807900ba014c0bf809680b329a40fe82db09260162052c0a50f4602be05280ad805605b2052c02b12c5028e117802303b20c3204fc023045e1184087830d0ca215fc2e080a711020224035822301a6085a04ec07d0792026608780f70c361f8a002c0f5000902560aa800481231fe4002400f801e0012045c1cd0009020e0b28004800f001c0964081828e001203fc8f1000901f60fa800480ef0974002407585c20012037c15100090166438800480af015c0024053814a0012028c35b0009013e17a8004809b27bc00240498c6a0012021c26d000900fe23a800480770b3400240398856001201bc15d000900d61648004806711f4002402d88f20012015c1410009009e25589a6800f106c002c005000e245c012c03300ed001e00381ac803f0ebc00bc0ff06ed001e48b8006801300b417d4007804e14540138095000a00cc03b8007068620a42924007803e009c012845903c6054c04a8005006601dc2538009000e005c19d80c10c72191431e87f50b8217bc35080230c5e05f40b3821f1452099c20786ff10b2014c05183db113a0aea012c06f000a00cc03b8095004a0d0c1918008802f005c39e402580620254002803300ee0024003802505960e0c0564025800a005c04a80090e7a007c01384a713c600bc31c8349070623f200bc095108a0e4c002803300ee001c01282e3005600d400b8134806b211405a8094802f001400f802708b2078c25384d3017218e4321884b100224e43e083e301e2274c00b82d3006a1fa40f686948057211404a8393133200c2012c06f004900a61a18082804b00140198077010a00263dc876c800b01bc0048005004a009c00181dd0f4600a422d802b045e03b41108089006e043c3e58876806f0bc406c402b801200140e386a08053002400281dd041e1b6a004c0270a22009c28a8009000a009401580290f46148c41080ed0442087c135814f0292034408f4029806e00140158029002a1e8c0c686a0806f0014048802b81aa1e8a014c02701d6001200fc91700de00763d180550f3d002648b8005004e002406a80748013009c01280050012007c00e81770052145435087a30a46149413480e907260052014c091000900760408029003a00c401580190a46145407489dd0ed900ae22284a70d3e1a2c33886a102660f244dd865d0cbe1a342d986230676145c01b80fd09de069c2008015099a27cc4108694803b00c400e802981aa006200ec173003a0804024809d02360aca00fc0cd004d00760b982b1056e04ac04e4009804e00240bb801d0a2201d200ec00501aa0312004c03100120016013801f122e00ac00e8025000a009c0148039012a00ec28a81e5094e00fc034825102221a8439e84570c2a0cec3ec86390c86099c311840507c61ebc1518143019201343bd403b8a3200ea014c00502ee00a4021806913d60062021c34f0a2e01e201fc34f019e115c4d2403b916a01a201cc177015e0062015c005004e00a4015803f116500ae28a80788053009c0c188b50009007600e808b000a032c000880500d1007648b807c8023145c034400580620014012802700de1c6c33f87290452004400e80430f3e01543d1845b10d1007603780030185004603780050e3608a40128117013201e4013801103be054c00e87a308b614743de8651048a02dc3db85c1018e1fcc059817b04ce1cf40b38241044e06bc07c401d82a6077c01f8229022e000402a879f08b2129c01d8215048a274445185d7003a171c31481b5083a05a40738038802302640148078800b009c288806f0d42013c03f802500fa1e8c411839700b2085c01580c9018e052c008800506be0d8c05d834b02ea04fc06d830b008e027a015c07f042e01643d1805510160e5c015826900a21032005c00b00bd009648b8027004a01d2049c259018e08fa012c0b101260092058c025027a02c2049c13d064502460b9805e80fb000c0f9869e80f7040c47d404f8306009a012c0270a22009403b806f01ba013c3d14025922e01bc01287a280ef003438c406f8a2a009a026c04d0112) (q (ReplayFast.packedGroup 4 0x194001873b035a1a7c0bc879d01ca00640bb80ed043e01ec0fb82b50276011c463400980fe000c010851b0026002429186a1002e058c41080e90029002600080130042146c0d6800303b60a6439e8a330d421ca400b84d3089a0cec004800f0f661db40b180e90786082c038818903c60d4c3108031057a16cc01b81d50071004e01081ad004e013429181cb0062110c37f814500ce02141e4802d00c20004010851b004e00b402a8067010a0f2400181db001e02ac3bb810f0025009e00080210a36000c0ed8029001e00b401381210155009e03283c9035a095c14c810f004e004c517402d8006201a014c02100ca06b400182990316145c0294021804200a43d140138fc6004c30d4029815a0086010850f0052006c03286a1013e1b6a014c9dd00c50086287802102dd009604381ba80430194350801b013e007436d401f81ca1e7a00ec03704062854037401b80061cf200bc001005e0072009c00107d21cb2007c7e906920e0c5098017003e0ecc0284009800211342f6861d0c76199c00084d302460cec4f1801309e6010425684a103ce196c176865301c62362001c00300520292001c00900420004004802d0a360194001801d0d42043c007876d07860124006877b09a6261c41287e2801f002401689e880070004004802d00aa) (ReplayFast.packedGroup 3 0x40168009001e035402f817307920914026800b001a110c02a80ed044202240d6869d03a2043c011834f10421ddc52085eb0c36195c02283150f5614d42518006801f003c3d18009001e058c07682210112087c0b381ad000600640e5805f048a1a8439e867f0e521c04087801f001622cc00e80170049007e0008451004608bc053859d0b4616ac080857d01ae06040d581d703c208ec05f80bc803300240b181ad0006007c350873d00261b6c00bc9dd0a26014a009c001089606b40f180a2801f000400480ed04420224001850f00ca006434f873b021e008c007877914821674050806b0121003e00080090a1e))) (q (ReplayFast.packedGroup 2 0x1c000876d000a138a004c02b000e0154271876c8007000c00380130e79001e00080af068601cc033400180fe000400480ed04420224007805501aa0034026805f001605cc003879f00361a8419d80e900460054410877b011a275a003c009001e035402f8173048a0134005800d088606b41e4802d00c2) (q (ReplayFast.packedGroup 1 0x40158010800301fc00386a10056000c00080150002001c0b1818d0f450006003800106861e8a001c0070d4200ac00480050376001c00186da800b) (ReplayFast.packedGroup 0 0x1fc000802b00f2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2478313 : (runProg 6 (evenMask 217) (s2478313,get4 s2478313 0) p2478313).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1.H1 := by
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
  have Z35 := (m.sepC 1 (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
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
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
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
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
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
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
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
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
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
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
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
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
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
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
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
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h44 h58 h64 h66 h90 h91 h92 h123 h126
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := posOk (f:=f) (i:=66) ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mpr h66)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u67 := (R u66 (R u65 Z19 65) 66)
  have u73 := (R u66 (R u65 Z21 65) 66)
  have u81 := (R u66 (R u65 Z22 65) 66)
  have u97 := (R u66 (R u65 Z23 65) 66)
  have u2 := (R u66 Z35 66)
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u27 := (R u91 Z1341 91)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u58 (R u57 Z2914 57) 58)
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u122 := (R u58 Z2946 58)
  have u5 := Z3893
  have u69 := Z3894
  have u89 := (R u121 (R u91 (R u90 Z1265 90) 91) 121)
  have good : Claims4 f s2478313 := ⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u5 5),Z1225,(R (R Z2456 u44 44) u64 64),Z3689⟩,⟨(R u90 (R u66 Z483 66) 90),Z1583,Z2691,Z3939⟩,⟨(R u71 Z751 71),(R u37 Z1879 37),Z2903,(R Z4063 u126 126)⟩,⟨Z995,Z2251,Z3341,Z4148⟩⟩,⟨⟨Z160,(R (R (R u91 (R Z1390 u89 89) 91) u92 92) u123 123),Z2570,Z3761⟩,⟨(R Z568 u44 44),(R Z1630 u64 64),Z2757,(R Z3958 u126 126)⟩,⟨Z791,(R u101 Z1939 101),(R (R Z3099 u122 122) u123 123),Z4087⟩,⟨Z1051,Z2270,Z3434,Z4164⟩⟩,⟨⟨(R u7 Z316 7),(R Z1496 u89 89),(R Z2646 u123 123),Z3830⟩,⟨Z609,Z1726,Z2798,Z3980⟩,⟨Z809,Z2034,(R (R Z3236 u59 59) u64 64),Z4114⟩,⟨(R u7 Z1145 7),Z2341,Z3515,(R u7 Z1145 7)⟩⟩,⟨⟨(R u71 Z369 71),(R u90 Z1538 90),Z2667,Z3879⟩,⟨Z700,(R (R Z1817 u67 67) u97 97),Z2841,Z4002⟩,⟨(R u90 (R u66 Z907 66) 90),(R Z2168 u122 122),Z3309,Z4132⟩,⟨Z1194,(R Z2381 u126 126),Z3620,Z1194⟩⟩⟩,⟨⟨⟨(R u66 (R u65 Z66 65) 66),Z1229,Z2464,Z3718⟩,⟨Z493,Z1588,Z2695,Z3945⟩,⟨Z765,(R u101 Z1891 101),(R u121 Z2939 121),Z4068⟩,⟨Z1003,Z2257,Z3382,Z4152⟩⟩,⟨⟨(R u66 Z181 66),Z1411,(R Z2592 u122 122),Z3776⟩,⟨(R Z572 u44 44),Z1636,Z2767,Z3965⟩,⟨Z797,(R u37 (R u7 Z1973 7) 37),(R (R Z3104 u92 92) u122 122),(R Z4099 u126 126)⟩,⟨Z1076,(R u37 Z2291 37),Z3443,Z1076⟩⟩,⟨⟨(R u71 Z322 71),Z1503,Z2651,Z3858⟩,⟨Z652,Z1752,(R Z2805 u126 126),Z3988⟩,⟨(R u1 Z823 1),(R u121 Z2093 121),(R Z3258 u123 123),Z4119⟩,⟨(R u71 Z1167 71),Z2345,Z3534,(R u71 Z1167 71)⟩⟩,⟨⟨(R u1 Z398 1),Z1555,Z2677,Z3883⟩,⟨(R u7 Z719 7),(R Z1840 u44 44),Z2859,Z4009⟩,⟨Z921,(R (R (R Z2191 u41 41) u44 44) u59 59),Z3317,Z4136⟩,⟨Z1199,Z2388,Z3651,Z1199⟩⟩⟩,⟨⟨⟨(R u66 (R u65 Z71 65) 66),(R (R u90 (R Z1335 u89 89) 90) u92 92),Z2485,Z3724⟩,⟨(R u91 Z525 91),(R u91 Z1592 91),(R (R Z2722 u49 49) u61 61),Z3950⟩,⟨Z774,(R u101 Z1901 101),(R u58 (R u57 Z2948 57) 58),Z4072⟩,⟨(R Z1021 u92 92),Z2262,Z3390,(R Z4156 u126 126)⟩⟩,⟨⟨Z187,(R (R Z1416 u26 26) u27 27),(R (R Z2616 u49 49) u59 59),Z3791⟩,⟨Z581,(R Z1654 u92 92),Z2772,Z3972⟩,⟨Z801,(R u101 (R u71 Z1999 71) 101),(R u121 Z3149 121),Z4106⟩,⟨Z1098,(R u101 Z2313 101),Z3458,Z1098⟩⟩,⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),Z1514,Z2655,Z3864⟩,⟨Z670,(R u66 Z1758 66),Z2810,Z3992⟩,⟨Z868,Z2135,(R Z3263 u123 123),Z4124⟩,⟨(R u71 Z1174 71),Z2362,Z3612,(R u71 Z1174 71)⟩⟩,⟨⟨Z453,Z1563,Z2682,Z3895⟩,⟨(R u7 Z725 7),Z1846,(R Z2881 u64 64),Z4013⟩,⟨(R u91 Z952 91),Z2200,Z3322,Z4140⟩,⟨Z1210,Z2401,Z3656,Z1210⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R u90 (R Z1339 u89 89) 90) u122 122),(R u121 Z2525 121),Z3757⟩,⟨Z546,Z1606,(R u101 Z2742 101),Z3954⟩,⟨Z778,(R u37 Z1907 37),(R u58 (R u57 Z2954 57) 58),Z4076⟩,⟨Z1028,Z2266,Z3427,(R Z4160 u126 126)⟩⟩,⟨⟨(R (R Z269 u2 2) u5 5),(R (R Z1470 u25 25) u61 61),(R Z2641 u123 123),Z3826⟩,⟨(R Z597 u92 92),(R u37 (R u1 Z1666 1) 37),Z2786,Z3976⟩,⟨Z805,Z2025,Z3231,Z4110⟩,⟨Z1124,Z2330,Z3508,Z1124⟩⟩,⟨⟨Z360,(R u90 Z1527 90),Z2660,Z3874⟩,⟨Z690,Z1791,Z2817,Z3996⟩,⟨Z903,Z2158,Z3299,(R Z4128 u126 126)⟩,⟨Z1186,Z2373,Z3616,Z1186⟩⟩,⟨⟨Z479,(R Z1578 u27 27),Z2687,Z3927⟩,⟨(R u71 Z742 71),Z1867,Z2892,Z4050⟩,⟨Z991,(R Z2219 u123 123),Z3328,Z4144⟩,⟨Z1219,Z2430,Z3665,Z1219⟩⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z63 65) 66),Z1226,(R (R Z2458 u44 44) u64 64),Z3690⟩,⟨(R u66 Z484 66),(R u91 Z1584 91),Z2692,Z3940⟩,⟨Z758,(R u37 Z1880 37),Z2906,Z4064⟩,⟨Z996,Z2252,Z3372,Z4149⟩⟩,⟨⟨Z161,(R (R (R u91 (R Z1391 u89 89) 91) u92 92) u123 123),(R Z2588 u122 122),Z3762⟩,⟨(R Z569 u44 44),(R Z1631 u64 64),Z2762,Z3959⟩,⟨Z794,Z1957,(R (R (R Z3100 u92 92) u122 122) u123 123),Z4091⟩,⟨(R (R Z1070 u69 69) u81 81),Z2271,Z3436,(R Z4165 u126 126)⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R Z1499 u89 89),Z2647,Z3831⟩,⟨(R Z621 u5 5),(R Z1734 u2 2),(R Z2801 u126 126),Z3983⟩,⟨Z810,Z2051,Z3239,Z4115⟩,⟨(R u7 Z1148 7),Z2342,Z3517,(R u7 Z1148 7)⟩⟩,⟨⟨Z386,(R u90 Z1543 90),Z2674,Z3880⟩,⟨(R u7 Z713 7),Z1818,Z2843,Z4005⟩,⟨(R u90 Z908 90),(R Z2169 u122 122),Z3310,Z4133⟩,⟨Z1195,Z2382,Z3632,Z1195⟩⟩⟩,⟨⟨⟨(R u66 (R u65 Z67 65) 66),Z1230,Z2468,Z3719⟩,⟨Z497,Z1589,Z2696,Z3946⟩,⟨Z768,(R u101 Z1892 101),(R u121 Z2942 121),Z4069⟩,⟨(R Z1017 u92 92),Z2259,Z3384,Z4153⟩⟩,⟨⟨(R u66 Z182 66),Z1412,(R Z2593 u122 122),Z3784⟩,⟨Z576,Z1641,Z2768,Z3968⟩,⟨Z798,(R u37 (R u7 Z1974 7) 37),(R u121 Z3142 121),Z4103⟩,⟨Z1077,(R (R Z2299 u41 41) u61 61),Z3445,Z1077⟩⟩,⟨⟨(R u71 Z330 71),Z1504,Z2652,Z3860⟩,⟨Z657,(R u66 Z1753 66),Z2806,Z3989⟩,⟨(R (R Z833 u25 25) u49 49),(R u121 Z2096 121),(R Z3259 u123 123),Z4120⟩,⟨(R u71 Z1169 71),Z2348,Z3585,(R u71 Z1169 71)⟩⟩,⟨⟨Z440,Z1556,Z2678,Z3884⟩,⟨(R u7 Z720 7),(R Z1842 u44 44),Z2862,Z4010⟩,⟨Z924,(R (R (R Z2193 u41 41) u44 44) u59 59),Z3318,Z4137⟩,⟨Z1200,Z2389,Z3652,Z1200⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R (R u90 (R Z1336 u89 89) 90) u92 92) u122 122),Z2486,Z3735⟩,⟨(R u91 Z529 91),(R u91 Z1597 91),(R u101 Z2729 101),Z3951⟩,⟨Z775,(R u101 (R (R Z1904 u69 69) u97 97) 101),(R u58 (R u57 Z2949 57) 58),Z4073⟩,⟨(R Z1022 u92 92),Z2263,Z3397,Z4157⟩⟩,⟨⟨Z247,Z1447,(R (R Z2618 u49 49) u59 59),Z3792⟩,⟨(R Z593 u92 92),(R Z1655 u92 92),Z2773,Z3973⟩,⟨Z802,(R u101 (R u71 Z2000 71) 101),(R u121 Z3150 121),Z4107⟩,⟨Z1100,(R u101 Z2316 101),Z3477,Z1100⟩⟩,⟨⟨Z334,Z1515,Z2656,Z3866⟩,⟨Z671,Z1765,Z2811,Z3993⟩,⟨Z877,(R (R Z2139 u41 41) u44 44),Z3295,Z4125⟩,⟨(R u71 Z1175 71),Z2366,Z3613,(R u71 Z1175 71)⟩⟩,⟨⟨(R (R Z465 u2 2) u26 26),Z1568,Z2684,Z3909⟩,⟨(R u71 Z736 71),Z1849,(R Z2884 u64 64),Z4014⟩,⟨(R u91 Z961 91),Z2203,Z3324,Z4141⟩,⟨Z1213,Z2404,Z3660,Z1213⟩⟩⟩,⟨⟨⟨Z141,(R u91 Z1384 91),Z2541,Z3758⟩,⟨Z551,Z1627,Z2748,Z3955⟩,⟨Z787,(R u37 Z1908 37),Z3052,(R Z4077 u126 126)⟩,⟨Z1032,Z2267,Z3430,Z4161⟩⟩,⟨⟨(R (R Z270 u2 2) u5 5),(R (R Z1472 u25 25) u61 61),(R Z2642 u123 123),Z3827⟩,⟨(R Z598 u92 92),(R u37 (R u1 Z1672 1) 37),Z2791,Z3977⟩,⟨Z806,Z2028,(R (R (R Z3232 u59 59) u61 61) u64 64),Z4111⟩,⟨Z1128,Z2332,Z3510,Z1128⟩⟩,⟨⟨(R u71 Z362 71),(R u90 Z1531 90),Z2662,Z3875⟩,⟨Z691,Z1799,Z2821,(R Z3997 u126 126)⟩,⟨(R u90 (R u66 Z904 66) 90),(R Z2164 u122 122),Z3300,(R Z4129 u126 126)⟩,⟨Z1187,(R Z2378 u126 126),Z3617,Z1187⟩⟩,⟨⟨(R u90 (R u66 Z480 66) 90),(R u91 Z1580 91),Z2688,Z3931⟩,⟨(R u71 Z746 71),Z1868,Z2899,Z4055⟩,⟨Z992,(R Z2220 u123 123),Z3333,(R Z4145 u126 126)⟩,⟨Z1220,Z2432,Z3666,Z1220⟩⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z64 65) 66),Z1227,(R (R Z2460 u44 44) u64 64),Z3708⟩,⟨(R u90 Z485 90),(R u91 Z1585 91),Z2693,Z3941⟩,⟨Z759,(R u37 (R Z1888 u5 5) 37),Z2908,Z4065⟩,⟨Z1000,Z2253,Z3373,Z4150⟩⟩,⟨⟨(R u66 Z178 66),(R (R (R u91 Z1392 91) u92 92) u123 123),(R Z2589 u122 122),Z3763⟩,⟨(R Z570 u44 44),(R Z1632 u64 64),Z2764,Z3960⟩,⟨Z795,(R u37 (R u7 Z1962 7) 37),(R (R (R Z3101 u92 92) u122 122) u123 123),Z4095⟩,⟨(R (R Z1072 u69 69) u81 81),Z2272,Z3437,Z4166⟩⟩,⟨⟨(R u71 Z320 71),Z1500,Z2648,Z3832⟩,⟨(R (R Z647 u69 69) u73 73),(R Z1737 u2 2),(R Z2803 u126 126),Z3984⟩,⟨(R u1 Z814 1),Z2054,Z3246,Z4116⟩,⟨(R u71 Z1161 71),Z2343,Z3524,(R u71 Z1161 71)⟩⟩,⟨⟨(R u1 Z389 1),(R Z1550 u126 126),Z2675,Z3881⟩,⟨(R u7 Z714 7),Z1831,Z2855,Z4007⟩,⟨(R u90 (R u66 Z910 66) 90),Z2170,(R Z3311 u126 126),Z4134⟩,⟨Z1197,Z2383,Z3635,Z1197⟩⟩⟩,⟨⟨⟨(R u66 (R u65 Z69 65) 66),Z1231,Z2481,Z3721⟩,⟨Z500,(R u91 Z1590 91),(R u37 Z2703 37),Z3948⟩,⟨Z770,(R u101 Z1895 101),(R (R (R u121 (R Z2945 u89 89) 121) u122 122) u123 123),Z4070⟩,⟨(R Z1018 u92 92),Z2260,Z3385,Z4154⟩⟩,⟨⟨(R u66 Z183 66),Z1413,Z2594,Z3787⟩,⟨Z577,Z1648,Z2769,Z3970⟩,⟨Z799,(R u101 (R u71 Z1988 71) 101),(R u121 Z3143 121),Z4104⟩,⟨Z1088,(R u101 Z2304 101),Z3449,Z1088⟩⟩,⟨⟨(R u71 Z331 71),Z1509,Z2653,Z3861⟩,⟨Z659,(R u66 Z1754 66),Z2807,Z3990⟩,⟨Z864,(R u121 Z2102 121),(R Z3260 u123 123),Z4121⟩,⟨(R u71 Z1171 71),Z2349,Z3589,(R u71 Z1171 71)⟩⟩,⟨⟨Z441,Z1557,Z2680,Z3885⟩,⟨(R u7 Z722 7),(R Z1843 u44 44),Z2871,Z4011⟩,⟨(R Z943 u27 27),(R (R (R Z2194 u41 41) u44 44) u59 59),Z3319,(R Z4138 u126 126)⟩,⟨Z1201,Z2392,Z3653,Z1201⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R (R u90 (R Z1337 u89 89) 90) u92 92) u122 122),(R u121 Z2516 121),Z3741⟩,⟨(R u91 Z538 91),(R u91 Z1598 91),(R u101 Z2738 101),Z3952⟩,⟨Z776,Z1905,(R u58 (R u57 Z2951 57) 58),Z4074⟩,⟨Z1023,Z2264,Z3413,Z4158⟩⟩,⟨⟨Z261,Z1461,(R Z2619 u59 59),Z3805⟩,⟨(R Z595 u92 92),(R Z1657 u92 92),Z2780,Z3974⟩,⟨Z803,Z2011,(R (R Z3182 u61 61) u64 64),Z4108⟩,⟨Z1102,(R u101 Z2317 101),Z3495,Z1102⟩⟩,⟨⟨(R u7 Z335 7),Z1516,Z2657,Z3868⟩,⟨Z675,Z1773,Z2813,Z3994⟩,⟨(R (R Z889 u2 2) u26 26),Z2144,Z3296,Z4126⟩,⟨Z1182,Z2368,Z3614,Z1182⟩⟩,⟨⟨(R u66 Z477 66),Z1569,Z2685,Z3921⟩,⟨(R u71 Z739 71),Z1865,(R Z2885 u64 64),(R Z4015 u126 126)⟩,⟨(R (R Z966 u67 67) u81 81),Z2205,Z3325,Z4142⟩,⟨Z1215,Z2414,Z3661,Z1215⟩⟩⟩,⟨⟨⟨Z158,(R (R u91 (R Z1388 u89 89) 91) u92 92),(R Z2564 u49 49),Z3759⟩,⟨Z554,(R Z1628 u64 64),Z2753,Z3956⟩,⟨Z788,(R u37 Z1912 37),(R (R (R Z3077 u44 44) u59 59) u64 64),Z4078⟩,⟨(R Z1046 u5 5),Z2268,Z3432,Z4162⟩⟩,⟨⟨(R u7 Z306 7),(R Z1494 u89 89),(R Z2644 u123 123),Z3828⟩,⟨Z602,Z1712,Z2792,(R Z3978 u126 126)⟩,⟨Z807,Z2029,(R (R (R Z3233 u59 59) u61 61) u64 64),(R Z4112 u126 126)⟩,⟨(R u7 Z1135 7),Z2333,Z3512,(R u7 Z1135 7)⟩⟩,⟨⟨(R u71 Z365 71),(R u90 Z1532 90),Z2663,Z3877⟩,⟨Z692,(R (R Z1813 u67 67) u97 97),Z2824,Z3998⟩,⟨(R u90 Z905 90),(R Z2166 u122 122),Z3307,Z4130⟩,⟨Z1191,(R Z2379 u126 126),Z3618,Z1191⟩⟩,⟨⟨(R u66 Z481 66),Z1581,Z2689,Z3933⟩,⟨(R u71 Z748 71),Z1870,Z2900,Z4056⟩,⟨Z993,(R Z2221 u123 123),Z3335,Z4146⟩,⟨Z1221,Z2435,Z3670,Z1221⟩⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z65 65) 66),Z1228,(R (R Z2461 u44 44) u64 64),Z3716⟩,⟨(R u90 (R u66 Z486 66) 90),(R u91 Z1586 91),Z2694,Z3944⟩,⟨Z764,(R u101 Z1889 101),Z2910,Z4067⟩,⟨Z1002,Z2255,Z3375,(R Z4151 u126 126)⟩⟩,⟨⟨(R u66 Z179 66),(R (R u91 (R Z1393 u89 89) 91) u123 123),(R Z2591 u122 122),Z3764⟩,⟨(R Z571 u44 44),Z1634,Z2766,Z3961⟩,⟨Z796,(R u37 (R u7 Z1971 7) 37),(R (R (R Z3102 u92 92) u122 122) u123 123),Z4097⟩,⟨(R (R Z1075 u69 69) u81 81),Z2274,Z3439,(R Z4167 u126 126)⟩⟩,⟨⟨(R u71 Z321 71),Z1502,Z2650,Z3854⟩,⟨(R (R Z651 u69 69) u73 73),Z1750,(R Z2804 u126 126),Z3987⟩,⟨(R u1 Z817 1),Z2061,Z3257,Z4117⟩,⟨(R u71 Z1163 71),Z2344,Z3528,(R u71 Z1163 71)⟩⟩,⟨⟨(R u1 Z392 1),Z1553,Z2676,Z3882⟩,⟨(R u7 Z716 7),(R Z1839 u44 44),Z2856,Z4008⟩,⟨Z917,Z2188,(R Z3314 u126 126),Z4135⟩,⟨Z1198,Z2385,Z3641,Z1198⟩⟩⟩,⟨⟨⟨(R u66 (R u65 Z70 65) 66),Z1232,Z2482,Z3722⟩,⟨(R Z519 u27 27),(R u91 Z1591 91),(R u37 Z2716 37),Z3949⟩,⟨Z771,(R u101 Z1896 101),(R u58 (R u57 Z2947 57) 58),Z4071⟩,⟨(R Z1020 u92 92),Z2261,Z3386,Z4155⟩⟩,⟨⟨Z184,Z1414,(R (R Z2615 u49 49) u59 59),Z3789⟩,⟨Z579,(R Z1653 u92 92),Z2771,Z3971⟩,⟨Z800,(R u101 (R u71 Z1997 71) 101),(R u121 Z3144 121),Z4105⟩,⟨Z1097,(R u101 Z2307 101),Z3452,Z1097⟩⟩,⟨⟨(R u71 Z332 71),Z1510,Z2654,Z3863⟩,⟨Z664,Z1755,Z2808,Z3991⟩,⟨Z865,Z2117,(R Z3262 u123 123),Z4123⟩,⟨(R u71 Z1172 71),Z2356,Z3610,(R u71 Z1172 71)⟩⟩,⟨⟨Z444,Z1562,Z2681,Z3886⟩,⟨(R u7 Z723 7),(R Z1844 u44 44),(R Z2880 u64 64),Z4012⟩,⟨(R u91 Z948 91),(R (R Z2195 u44 44) u59 59),Z3321,Z4139⟩,⟨Z1202,Z2394,Z3654,Z1202⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R (R u90 (R Z1338 u89 89) 90) u92 92) u122 122),(R u121 Z2519 121),Z3756⟩,⟨(R (R Z541 u67 67) u73 73),Z1603,(R u101 Z2740 101),Z3953⟩,⟨Z777,(R u37 Z1906 37),(R u58 (R u57 Z2952 57) 58),Z4075⟩,⟨Z1025,Z2265,Z3424,Z4159⟩⟩,⟨⟨Z267,(R (R Z1469 u25 25) u61 61),Z2627,Z3823⟩,⟨(R Z596 u92 92),(R Z1658 u92 92),Z2783,Z3975⟩,⟨Z804,Z2022,Z3211,Z4109⟩,⟨Z1117,Z2329,Z3501,Z1117⟩⟩,⟨⟨(R u7 Z341 7),Z1520,Z2659,Z3873⟩,⟨Z678,Z1787,Z2815,Z3995⟩,⟨(R u90 Z901 90),Z2145,Z3297,Z4127⟩,⟨Z1183,Z2370,Z3615,Z1183⟩⟩,⟨⟨(R u90 Z478 90),(R Z1574 u27 27),Z2686,Z3923⟩,⟨(R u71 Z740 71),Z1866,Z2887,Z4016⟩,⟨Z970,(R Z2217 u123 123),Z3327,Z4143⟩,⟨Z1217,Z2418,Z3663,Z1217⟩⟩⟩,⟨⟨⟨Z159,(R (R (R u91 (R Z1389 u89 89) 91) u92 92) u123 123),Z2568,Z3760⟩,⟨Z567,(R Z1629 u64 64),Z2755,Z3957⟩,⟨Z790,Z1931,Z3095,Z4085⟩,⟨(R Z1049 u5 5),Z2269,Z3433,(R Z4163 u126 126)⟩⟩,⟨⟨(R u7 Z315 7),(R Z1495 u89 89),(R Z2645 u123 123),Z3829⟩,⟨Z605,Z1724,Z2795,Z3979⟩,⟨Z808,Z2031,(R (R (R Z3234 u59 59) u61 61) u64 64),Z4113⟩,⟨(R u7 Z1139 7),Z2340,Z3514,(R u7 Z1139 7)⟩⟩,⟨⟨(R u71 Z368 71),(R u90 Z1537 90),Z2666,Z3878⟩,⟨Z694,(R (R Z1814 u67 67) u97 97),Z2837,Z4001⟩,⟨(R u66 Z906 66),(R Z2167 u122 122),Z3308,Z4131⟩,⟨Z1193,(R Z2380 u126 126),Z3619,Z1193⟩⟩,⟨⟨(R u90 Z482 90),Z1582,Z2690,(R Z3935 u126 126)⟩,⟨(R u71 Z749 71),(R u37 Z1873 37),Z2902,Z4059⟩,⟨Z994,Z2250,Z3339,Z4147⟩,⟨Z1222,Z2437,Z3675,Z1222⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2478313 ok2478313)
