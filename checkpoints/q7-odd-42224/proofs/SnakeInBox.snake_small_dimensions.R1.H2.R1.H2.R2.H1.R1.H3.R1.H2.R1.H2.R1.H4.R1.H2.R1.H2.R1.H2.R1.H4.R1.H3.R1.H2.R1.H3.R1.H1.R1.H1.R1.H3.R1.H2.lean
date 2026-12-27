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
private def s2478313 : Store4 := (node (node (node (node (node (node (lf 1161964990027153414) (lf 10469629980) (lf 1161964990027153414) (lf 1161964990027153414)) (lf 16040452267) (lf 136903762043033) (lf 2039929)) (node (node (lf 117108525703317) (lf 13422362691) (lf 117108525703317) (lf 117108525703317)) (lf 12685107357) (lf 140202833862815) (lf 9482770504547611443392)) (node (lf 6375596055) (lf 56630687899719) (lf 66527500755045) (lf 3277119)) (node (lf 11745435815) (lf 53331750395977) (lf 132507057873125) (lf 3285391))) (node (node (node (lf 40134926082057) (lf 13892911144) (lf 40134926082057) (lf 40134926082057)) (lf 132503030849705) (lf 9150593986187708924056) (lf 17249034477)) (node (node (lf 14429708439) (lf 136352864600136) (lf 14429708439) (lf 14429708439)) (lf 69823216705583) (lf 123710025179297) (lf 3211529)) (node (lf 35736342749209) (lf 128106595147973) (lf 66528037642281) (lf 3457353)) (node (lf 89464347826477860678582280) (lf 8265082710607389065360) (lf 69826572574827) (lf 3187075))) (node (node (node (lf 112711552966797) (lf 117659287601196) (lf 112711552966797) (lf 112711552966797)) (lf 12617810068) (lf 53332555816989) (lf 69826438225983)) (node (node (lf 972865490711134344) (lf 17047347326) (lf 972865490711134344) (lf 972865490711134344)) (lf 35738356260921) (lf 130307766132963) (lf 3227927)) (node (lf 123708011454623) (lf 1794253) (lf 136904835899593) (lf 3359063)) (node (lf 58827831877675) (lf 990910679573217476) (lf 140203773485287) (lf 13422362631))) (node (node (node (lf 10805715081) (lf 126456320278586) (lf 10805715081) (lf 10805715081)) (lf 105016045559979) (lf 15101304989) (lf 17249067201)) (node (node (lf 85837127663781805736280084) (lf 131956428636256) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 1613893) (lf 1612345848116068390) (lf 3359011)) (node (lf 24741763391523) (lf 15906480325) (lf 15906726115) (lf 3514795)) (node (lf 90673421238059478307651596) (lf 119311441649815) (lf 141303419347177) (lf 10201194520)))) (node (node (node (node (lf 1220749) (lf 123155772080156) (lf 1220749) (lf 1220749)) (lf 1450033) (lf 136903762026697) (lf 17181909208)) (node (node (lf 1286293) (lf 15301640259) (lf 1286293) (lf 1286293)) (lf 12953559213) (lf 9371954918371161129118) (lf 3227907)) (node (lf 12819112095) (lf 117661570236615) (lf 62129454243913) (lf 3440961)) (node (lf 1384489) (lf 62127843385361) (lf 15906726061) (lf 3441009))) (node (node (node (lf 13490266249) (lf 125355600674856) (lf 13490266249) (lf 13490266249)) (lf 132503030800529) (lf 1558297154291458074) (lf 16846266557)) (node (node (lf 10330320810210796666888) (lf 14362001487) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 12953575599) (lf 8302034753247350751392) (lf 3244301)) (node (lf 53328528777241) (lf 128106595147913) (lf 136904835916005) (lf 3195211)) (node (lf 128104984289447) (lf 14698602707) (lf 69826572574767) (lf 3383707))) (node (node (node (lf 9961593105864873607174) (lf 131952938975276) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 1556646) (lf 53332555702301) (lf 1720444884026638398)) (node (node (lf 32437539397651) (lf 126458065109076) (lf 32437539397651) (lf 32437539397651)) (lf 96716463925156082222497824) (lf 125909316706469) (lf 3408153)) (node (lf 106113677861009) (lf 1925339) (lf 136905372803241) (lf 3490135)) (node (lf 129205167038635) (lf 990910679573102740) (lf 9372022478413690945710) (lf 15033171975))) (node (node (node (lf 14027071633) (lf 12885450816) (lf 14027071633) (lf 14027071633)) (lf 1126003273486385306) (lf 8265136760400524181660) (lf 141304358904033)) (node (node (lf 103914654638229) (lf 131956697071716) (lf 103914654638229) (lf 103914654638229)) (lf 11953868503918762827842) (lf 128108608643239) (lf 3408169)) (node (lf 125905692598437) (lf 15906480269) (lf 16846282987) (lf 3457381)) (node (lf 8707709976289488486564) (lf 972895731106496662) (lf 9445818464107210014896) (lf 123155503644696)))) (node (node (node (node (lf 1613989) (lf 136349911810076) (lf 1613989) (lf 1613989)) (lf 26941055115281) (lf 123709622395033) (lf 2056427)) (node (node (lf 1237015) (lf 13422420040) (lf 1237015) (lf 1237015)) (lf 1548445) (lf 12986944728738600452128) (lf 3350935)) (node (lf 14966579355) (lf 44535120437257) (lf 57731273269289) (lf 3547567)) (node (lf 31339370061861) (lf 123709085556937) (lf 16175177933) (lf 3539313))) (node (node (node (lf 24740957921293) (lf 139649252048936) (lf 24740957921293) (lf 24740957921293)) (lf 8855234388183685070992) (lf 14832853147) (lf 17248788669)) (node (node (lf 10330428900450345582600) (lf 15301640271) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 12819325103) (lf 9445746396616225063072) (lf 3260687)) (node (lf 35736342700049) (lf 8560226109437932765320) (lf 132506789404873) (lf 3211601)) (node (lf 1044931881915957412) (lf 1531274456545656852) (lf 110620845065368920025317422) (lf 3506559))) (node (node (node (lf 1433759) (lf 12482797626) (lf 1433759) (lf 1433759)) (lf 35737953443865) (lf 15101305051) (lf 1153061709118554334)) (node (node (lf 120409073885339) (lf 123159664394326) (lf 120409073885339) (lf 120409073885339)) (lf 11806208975238511067168) (lf 1062977070778040516) (lf 3522841)) (node (lf 8265006124671624773784) (lf 6241787981) (lf 9150634525732254580904) (lf 3244383)) (node (lf 1417261) (lf 188022797295638) (lf 13577312605488510795824) (lf 17046683655))) (node (node (node (lf 1812127763) (lf 116561118134336) (lf 1812127763) (lf 1812127763)) (lf 33539064438813) (lf 69825498701911) (lf 17249018049)) (node (node (lf 8117414157133615939724) (lf 136354877866086) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 125907840344261) (lf 131407143297191) (lf 3522857)) (node (lf 1417381) (lf 647239) (lf 1941613) (lf 3506535)) (node (lf 7449468967) (lf 119311441764553) (lf 9445818463007429755056) (lf 136349643374616)))) (node (node (node (node (lf 581639) (lf 105564391079976) (lf 581639) (lf 581639)) (lf 35737416572945) (lf 8265118743802991411352) (lf 17114816731)) (node (node (lf 10256524826167014998022) (lf 123158724870216) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 35738356244511) (lf 123710025212121) (lf 3514795)) (node (lf 1318945) (lf 12101532530700077023240) (lf 66527500738633) (lf 3260743)) (node (lf 89462576903014139050622984) (lf 132505178579089) (lf 15906480301) (lf 3449251))) (node (node (node (lf 13758505101) (lf 109962706092076) (lf 13758505101) (lf 13758505101)) (lf 12617810068) (lf 14698569883) (lf 140754267373756)) (node (node (lf 720660063086346376) (lf 16107823216) (lf 720660063086346376) (lf 720660063086346376)) (lf 17114325167) (lf 128658297356515) (lf 3391763)) (node (lf 87045020344130017658339344) (lf 745551) (lf 128108608430249) (lf 3391829)) (node (lf 1400875) (lf 121510599237829) (lf 140203907735787) (lf 11274616839))) (node (node (node (lf 1187857) (lf 116560715481146) (lf 1187857) (lf 1187857)) (lf 1531963) (lf 123709890928845) (lf 1148555359906676926)) (node (node (lf 1286173) (lf 136353804124246) (lf 1286173) (lf 1286173)) (lf 1153027620231053472) (lf 1062977070777794724) (lf 3440925)) (node (lf 2885984291) (lf 14027432133) (lf 7315742763) (lf 3408225)) (node (lf 59927477723173) (lf 119311441748167) (lf 141303419363565) (lf 102264782405656))) (node (node (node (lf 46731190509587) (lf 126456722931776) (lf 46731190509587) (lf 46731190509587)) (lf 12685107357) (lf 105785658223678075989245982) (lf 141303956250849)) (node (node (lf 4228128799) (lf 139654620758136) (lf 4228128799) (lf 4228128799)) (lf 125908377247941) (lf 1071984270166769830) (lf 3359023)) (node (lf 56627600613411) (lf 1695943) (lf 62129722662989) (lf 3457387)) (node (lf 12819243183) (lf 136904298930391) (lf 16779067602) (lf 102265050841116))))) (node (node (node (node (node (lf 1220745) (lf 13892812828) (lf 1220745) (lf 1220745)) (lf 12819226791) (lf 123709622493385) (lf 206716307046456)) (node (node (lf 1253525) (lf 14227767363) (lf 1253525) (lf 1253525)) (lf 12953559213) (lf 140202699612375) (lf 3162371)) (node (lf 86441664369572614550798358) (lf 98530627489893313900199942) (lf 57731273498697) (lf 3350935)) (node (lf 15503532199) (lf 62128917192781) (lf 16175177963) (lf 3309935))) (node (node (node (lf 9740205152083120300038) (lf 116559507521576) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 132504104607919) (lf 1794139) (lf 17249034461)) (node (node (lf 117658348617879) (lf 139651399532616) (lf 117658348617879) (lf 117658348617879)) (lf 69823216705567) (lf 141302345474265) (lf 3227913)) (node (lf 53330676293663) (lf 110514274869385) (lf 62129453998121) (lf 3490121)) (node (lf 89464347826477860678565896) (lf 8855378520966094717072) (lf 62129856929839) (lf 3219847))) (node (node (node (lf 647185) (lf 123156845821996) (lf 647185) (lf 647185)) (lf 12617810068) (lf 51133398294557) (lf 210015244632158)) (node (node (lf 972865490711117960) (lf 117661971955796) (lf 972865490711117960) (lf 972865490711117960)) (lf 35738356260897) (lf 128108474425509) (lf 3277079)) (node (lf 123705863938201) (lf 1925325) (lf 136904835899561) (lf 3408215)) (node (lf 32438747488291) (lf 990910679573217428) (lf 140203773485231) (lf 1695751))) (node (node (node (lf 11879456905) (lf 131953878499386) (lf 11879456905) (lf 11879456905)) (lf 105016045559963) (lf 14832804045) (lf 141304358969585)) (node (node (lf 85837127663781805736280076) (lf 136354475212896) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 46734412161093) (lf 13208364209916567142438) (lf 3506467)) (node (lf 55528357404707) (lf 13758931085) (lf 16846266603) (lf 3539297)) (node (lf 90673421238059478307602444) (lf 122609976631495) (lf 132507057856721) (lf 13892780056)))) (node (node (node (node (lf 1351821) (lf 125354795368476) (lf 1351821) (lf 1351821)) (lf 35737416622125) (lf 119311307448473) (lf 16712007896)) (node (node (lf 14295474325) (lf 16107044931) (lf 14295474325) (lf 14295474325)) (lf 12953559197) (lf 9371950412022486253726) (lf 3252619)) (node (lf 14966595743) (lf 126457663258823) (lf 62129454243881) (lf 3473729)) (node (lf 22542605918217) (lf 62128917192721) (lf 16175177957) (lf 3457393))) (node (node (node (lf 110512261177481) (lf 126455112319016) (lf 110512261177481) (lf 110512261177481)) (lf 132504104607889) (lf 14967087323) (lf 16846135485)) (node (node (lf 10330428900450345598996) (lf 14362992726) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 12953575583) (lf 9445746397716005191840) (lf 3162383)) (node (lf 35736342732817) (lf 119311039013061) (lf 128108608659657) (lf 3244363)) (node (lf 128104447402121) (lf 119861130461395) (lf 69826438324327) (lf 3408255))) (node (node (node (lf 1302673) (lf 136350985551916) (lf 1302673) (lf 1302673)) (lf 1556630) (lf 51132995575837) (lf 141304358887615)) (node (node (lf 50031738724379) (lf 131955623329876) (lf 50031738724379) (lf 50031738724379)) (lf 11806208975238779568176) (lf 130307766132933) (lf 3424537)) (node (lf 123705863905425) (lf 128657491869900) (lf 132506789159081) (lf 3539287)) (node (lf 102266259734699) (lf 1761367) (lf 1974385) (lf 15301640199))) (node (node (node (lf 14027202705) (lf 109964048269376) (lf 14027202705) (lf 14027202705)) (lf 1548349) (lf 1826911) (lf 141304358904001)) (node (node (lf 121506840682645) (lf 136354743648356) (lf 121506840682645) (lf 121506840682645)) (lf 11953940561512800755778) (lf 131407277777063) (lf 3424553)) (node (lf 1384613) (lf 8707854109071898083468) (lf 16040943787) (lf 3359079)) (node (lf 8707709976289488486540) (lf 999917878962077846) (lf 8892402629997261095088) (lf 125354526933016)))) (node (node (node (node (lf 73735) (lf 139648446742556) (lf 73735) (lf 73735)) (lf 62125695672361) (lf 136904298930329) (lf 2056411)) (node (node (lf 17044108140563) (lf 13893173320) (lf 17044108140563) (lf 17044108140563)) (lf 12684992669) (lf 1585320401457348640) (lf 3416479)) (node (lf 12819095703) (lf 57729259970569) (lf 66528037642341) (lf 3178821)) (node (lf 26940786647049) (lf 132505178579145) (lf 16175177901) (lf 3252619))) (node (node (node (lf 42334217805837) (lf 102266124582956) (lf 42334217805837) (lf 42334217805837)) (lf 8855301943827497320592) (lf 14967070931) (lf 15906611389)) (node (node (lf 119307280507029) (lf 15302516836) (lf 119307280507029) (lf 119307280507029)) (lf 12819325087) (lf 15504023779) (lf 3293455)) (node (lf 53328528744465) (lf 8560262142083443769480) (lf 132506789404841) (lf 3244369)) (node (lf 1044928033423917192) (lf 121510599237843) (lf 110621361578709332567638062) (lf 3539327))) (node (node (node (lf 1695903) (lf 109963645616186) (lf 1695903) (lf 1695903)) (lf 66524816023593) (lf 14832853205) (lf 1153061709118554302)) (node (node (lf 102265185861787) (lf 125358687682646) (lf 102265185861787) (lf 102265185861787)) (lf 11806208974138999439392) (lf 1062977070778040484) (lf 3162395)) (node (lf 8265006124671624773776) (lf 7315529805) (lf 9150666052578913616040) (lf 3318163)) (node (lf 26941055131661) (lf 188022327394326) (lf 13577312605488242360368) (lf 85772107743256))) (node (node (node (lf 1234000593027235859) (lf 117660629778496) (lf 1234000593027235859) (lf 1234000593027235859)) (lf 35738221912093) (lf 53332690001951) (lf 17248952545)) (node (node (lf 8117414155484147122316) (lf 139653412798566) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 125908377215173) (lf 1071984270166999238) (lf 3162411)) (node (lf 15369347237) (lf 778319) (lf 62129722712165) (lf 3539303)) (node (lf 7449600047) (lf 136903762043093) (lf 2056419) (lf 139648178307096)))) (node (node (node (node (lf 1122313) (lf 11274838056) (lf 1122313) (lf 1122313)) (lf 62126769446953) (lf 9150593986187843240088) (lf 17114816699)) (node (node (lf 10256777031044682629126) (lf 125357748158536) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 69823350956091) (lf 123710025212113) (lf 3547567)) (node (lf 18144022470681) (lf 12101532530700077006856) (lf 66527500738601) (lf 3342663)) (node (lf 89464347826477860678582308) (lf 132506252353737) (lf 8855504637150434525356) (lf 3473785))) (node (node (node (lf 95118293082253) (lf 11543371820) (lf 95118293082253) (lf 95118293082253)) (lf 1540260) (lf 9224371956933029675162) (lf 137454792966332)) (node (node (lf 7969714099905612644488) (lf 16643981391) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 17114325151) (lf 1876069) (lf 3195157)) (node (lf 123705863954589) (lf 876623) (lf 136905372803301) (lf 3424597)) (node (lf 32438747504683) (lf 121510599237781) (lf 140203907735783) (lf 11543085063))) (node (node (node (lf 1140957193) (lf 117660227125306) (lf 1140957193) (lf 1140957193)) (lf 34638576050203) (lf 15101305045) (lf 17249067257)) (node (node (lf 33537319477269) (lf 139652339056726) (lf 33537319477269) (lf 33537319477269)) (lf 1153027620096835744) (lf 1892455) (lf 3522845)) (node (lf 2886000675) (lf 14832771277) (lf 7449960491) (lf 3440993)) (node (lf 59926403915789) (lf 119311441748119) (lf 132507192107217) (lf 105563317338136))) (node (node (node (lf 46731190542357) (lf 131954281152576) (lf 46731190542357) (lf 46731190542357)) (lf 1548475) (lf 140202833862875) (lf 141303956250817)) (node (lf 2080595991) (lf 15369609413) (lf 1071983720075411622) (lf 3457327)) (node (lf 56628003282983) (lf 1827023) (lf 62129722662957) (lf 3506539)) (node (lf 16040468655) (lf 123709622509721) (lf 991333) (lf 105563585773596))))) (node (node (node (node (node (lf 1351817) (lf 116558702215196) (lf 1351817) (lf 1351817)) (lf 16040452263) (lf 136904298930389) (lf 140754200363224)) (node (node (lf 14295441557) (lf 14362001475) (lf 14295441557) (lf 14295441557)) (lf 12953559197) (lf 140202699579551) (lf 3187075)) (node (lf 10805829787) (lf 98531217785703672605851654) (lf 57731273498665) (lf 3375425)) (node (lf 15503581351) (lf 62128917192777) (lf 132507057873069) (lf 3375473))) (node (node (node (lf 11342585993) (lf 117659019165736) (lf 11342585993) (lf 11342585993)) (lf 132504104607917) (lf 6376104027) (lf 17249034429)) (node (node (lf 1253401) (lf 14227767375) (lf 1253401) (lf 1253401)) (lf 11732696719070832476190) (lf 141302345375905) (lf 3178765)) (node (lf 18143888220177) (lf 119311039013063) (lf 66527500509225) (lf 3539273)) (node (lf 92919941079177) (lf 14430150867) (lf 69826572574823) (lf 3416479))) (node (node (node (lf 647199) (lf 125355869110316) (lf 647199) (lf 647199)) (lf 12819161239) (lf 53332555767885) (lf 210015244632126)) (node (node (lf 1269787) (lf 123159530176596) (lf 1269787) (lf 1269787)) (lf 35738356228145) (lf 130307497681093) (lf 3326231)) (node (lf 123705863938193) (lf 1794255) (lf 128108474212521) (lf 3424599)) (node (lf 58827831894059) (lf 972894631594852500) (lf 8855513644349823500462) (lf 14227767303))) (node (node (node (lf 14026940553) (lf 136351925076026) (lf 14026940553) (lf 14026940553)) (lf 1126004373065261226) (lf 14832803997) (lf 141304358969569)) (node (node (lf 85837127663781805736230924) (lf 139653010145376) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 55530505183301) (lf 131407277777123) (lf 3227943)) (node (lf 55528357437477) (lf 15906611405) (lf 15906726059) (lf 3375461)) (node (lf 130303739125925) (lf 999917878962176198) (lf 141303419314353) (lf 116558433779736)))) (node (node (node (node (lf 1351829) (lf 126454307012636) (lf 1351829) (lf 1351829)) (lf 62126769446959) (lf 136903762026649) (lf 140754200363224)) (node (node (lf 14295474325) (lf 16643981379) (lf 14295474325) (lf 14295474325)) (lf 12684992669) (lf 1843297) (lf 3293443)) (node (lf 10671579287) (lf 126458200178887) (lf 66527500755017) (lf 3506497)) (node (lf 26940786663433) (lf 101553310987325458780586000) (lf 132507057823949) (lf 3482023))) (node (node (node (lf 110512261243017) (lf 131952670539816) (lf 110512261243017) (lf 110512261243017)) (lf 7084346957107568115856) (lf 14832853203) (lf 17248919773)) (node (node (lf 10330428896601853558792) (lf 15033172047) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 17114341567) (lf 9445746397716005126304) (lf 3211535)) (node (lf 53328528777233) (lf 8560262142083443769540) (lf 128108608659625) (lf 3342667)) (node (lf 128104984289445) (lf 1744981) (lf 69826438324271) (lf 3441023))) (node (node (node (lf 1433745) (lf 139649520484396) (lf 1433745) (lf 1433745)) (lf 1360022) (lf 12839352759550854397980) (lf 140204578824415)) (node (node (lf 50029859659795) (lf 136353669906516) (lf 50029859659795) (lf 50029859659795)) (lf 11806208975238779568160) (lf 130307766132901) (lf 3473689)) (node (lf 123708011454617) (lf 1679437) (lf 136904835670185) (lf 3359067)) (node (lf 128654538801323) (lf 52232641372183) (lf 13577312605488510992464) (lf 16107044871))) (node (node (node (lf 7674638256168252833928) (lf 12885549120) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 35738222026797) (lf 53332690034775) (lf 17249018097)) (node (node (lf 121508719763613) (lf 139653278580836) (lf 121508719763613) (lf 121508719763613)) (lf 11953940565911115702338) (lf 128108608413863) (lf 3457321)) (node (lf 15369314469) (lf 1695823) (lf 15772442795) (lf 3424615)) (node (lf 8707709976289488437388) (lf 999917328870719638) (lf 9445818464107209818288) (lf 126454038577176)))) (node (node (node (node (lf 188423) (lf 94569274638376) (lf 188423) (lf 188423)) (lf 35737416605713) (lf 136903761928345) (lf 2056379)) (node (node (lf 47830433718291) (lf 116561655005256) (lf 47830433718291) (lf 47830433718291)) (lf 1564735) (lf 1585320401457250336) (lf 3449251)) (node (lf 14966579351) (lf 12101532530700077023300) (lf 62129454227529) (lf 3195205)) (node (lf 57727112224777) (lf 132506252353741) (lf 15906676941) (lf 3375481))) (node (node (node (lf 1207006483456327693) (lf 105564659515436) (lf 1207006483456327693) (lf 1207006483456327693)) (lf 8855301943827363070096) (lf 16846151899) (lf 140754267504860)) (node (node (lf 88520954929289) (lf 15436734566) (lf 88520954929289) (lf 88520954929289)) (lf 17114325179) (lf 15772459235) (lf 3326223)) (node (lf 53330676293657) (lf 8560262142083443753096) (lf 136904835915977) (lf 3342673)) (node (lf 1044931881915957384) (lf 119311307530437) (lf 110621361574202983892762670) (lf 10200743943))) (node (node (node (lf 1695919) (lf 12482895930) (lf 1695919) (lf 1695919)) (lf 66524816023577) (lf 121510733455517) (lf 1153061709118423230)) (node (node (lf 119857371906203) (lf 126458199326806) (lf 119857371906203) (lf 119857371906203)) (lf 1153027620231151792) (lf 1044961022799544484) (lf 3375389)) (node (lf 8265006124671490523280) (lf 5167947789) (lf 1925227) (lf 3342687)) (node (lf 33538393350181) (lf 1540282755446259734) (lf 13577312604388730732592) (lf 92369177608216))) (node (node (node (lf 1220629) (lf 123158187999296) (lf 1220629) (lf 1220629)) (lf 12953559227) (lf 69825498701855) (lf 17248952513)) (node (node (lf 8117414157133615890572) (lf 136355548954736) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 14295834821) (lf 1071984270166999206) (lf 3391789)) (node (lf 1876133) (lf 909391) (lf 62129722712109) (lf 3359083)) (node (lf 91277957943850287122169894) (lf 119311441764505) (lf 2056403) (lf 92369446043676)))) (node (node (node (node (lf 22541666230281) (lf 109962437656616) (lf 22541666230281) (lf 22541666230281)) (lf 62126769446929) (lf 9150562459341049888920) (lf 16846250171)) (node (node (lf 10671562903) (lf 126457259802696) (lf 10671562903) (lf 10671562903)) (lf 69823350956079) (lf 123710025212065) (lf 3383707)) (node (lf 35736342749213) (lf 114912455614661) (lf 57731139051561) (lf 3375433)) (node (lf 89464347790445215167578120) (lf 132505178546321) (lf 1957999) (lf 3506553))) (node (node (node (lf 112710479126669) (lf 13892943916) (lf 112710479126669) (lf 112710479126669)) (lf 1540244) (lf 1810525) (lf 140753327849660)) (node (node (lf 972865490711134356) (lf 16644694136) (lf 972865490711134356) (lf 972865490711134356)) (lf 9371810785588751483038) (lf 59930162274341) (lf 3162391)) (node (lf 106113677910169) (lf 12175328519692063703106) (lf 132506789388489) (lf 3473749)) (node (lf 58827026571307) (lf 119311307415701) (lf 132507192058031) (lf 12482723847))) (node (node (node (lf 5435957257) (lf 123157785346106) (lf 5435957257) (lf 5435957257)) (lf 1414164371881812010) (lf 123709890928797) (lf 17249067249)) (node (node (lf 51131384569877) (lf 125359358771296) (lf 51131384569877) (lf 51131384569877)) (lf 565315) (lf 1612349146718330950) (lf 3440927)) (node (lf 1306066984232058915) (lf 15906513101) (lf 1630363545496281130) (lf 3473761)) (node (lf 90671650296583557193433100) (lf 122610110881991) (lf 132507192074449) (lf 10201096216))) (node (node (node (lf 1243039678521843730) (lf 136352327729216) (lf 1243039678521843730) (lf 1243039678521843730)) (lf 103916399599773) (lf 140202833862871) (lf 141303956119745)) (node (lf 6375596059) (lf 15369674949) (lf 1908841) (lf 3359035)) (node (lf 56628003266595) (lf 1958095) (lf 62129722466349) (lf 3162479)) (node (lf 11745452199) (lf 136903762043081) (lf 991317) (lf 10469531676))))) (node (node (node (node (node (lf 1613961) (lf 117658213859356) (lf 1613961) (lf 1613961)) (lf 16040583343) (lf 123709622493337) (lf 17181909224)) (node (node (lf 14295441557) (lf 15033172035) (lf 14295441557) (lf 14295441557)) (lf 1581245) (lf 8265145767599913156766) (lf 3195139)) (node (lf 10805829783) (lf 127008023060679) (lf 66528037642343) (lf 3408193)) (node (lf 126455515512999) (lf 53331750363153) (lf 15906726117) (lf 3408241))) (node (node (node (lf 13490135177) (lf 123156577386536) (lf 13490135177) (lf 13490135177)) (lf 132503030833297) (lf 6376087579) (lf 16846266589)) (node (node (lf 18143619768341) (lf 14228774996) (lf 18143619768341) (lf 18143619768341)) (lf 12953575611) (lf 9445746397716005191888) (lf 3195149)) (node (lf 35736342732825) (lf 128107668906183) (lf 132506789404901) (lf 3162443)) (node (lf 128104447402149) (lf 14698586323) (lf 62129856897071) (lf 3359103))) (node (node (node (lf 647215) (lf 126455380754476) (lf 647215) (lf 647215)) (lf 12752044182) (lf 53332555767837) (lf 210015244501054)) (node (node (lf 32437673631771) (lf 125358553464916) (lf 32437673631771) (lf 32437673631771)) (lf 35738356228129) (lf 130307497681061) (lf 3375385)) (node (lf 123708011454621) (lf 1925327) (lf 136905372803273) (lf 3473751)) (node (lf 10994736881380318601250) (lf 990909030104334484) (lf 9372026984762365821102) (lf 14362001415))) (node (node (node (lf 11879587985) (lf 139650460008506) (lf 11879587985) (lf 11879587985)) (lf 1126004373065261210) (lf 14832738461) (lf 141304358969537)) (node (node (lf 121506572230805) (lf 126459138850916) (lf 121506572230805) (lf 121506572230805)) (lf 55531042054213) (lf 128108608643271) (lf 3309863)) (node (lf 11611218085) (lf 14832738445) (lf 16040943843) (lf 3391845)) (node (lf 130304007577765) (lf 999917878962176150) (lf 9445818464107210014928) (lf 117657945423896)))) (node (node (node (node (lf 1613973) (lf 131951865233436) (lf 1613973) (lf 1613973)) (lf 35737416605737) (lf 136904298930377) (lf 2089211)) (node (node (lf 1745045) (lf 17046683715) (lf 1745045) (lf 1745045)) (lf 1548461) (lf 1585320401457348688) (lf 3326211)) (node (lf 12819095707) (lf 1646665) (lf 66527500754985) (lf 3522881)) (node (lf 31338833174537) (lf 101553901283135817486237712) (lf 132507057823917) (lf 3506545))) (node (node (node (lf 1155085) (lf 136350717116456) (lf 1155085) (lf 1155085)) (lf 8855301943827497320616) (lf 16846135515) (lf 17248919741)) (node (node (lf 10330428900450345598984) (lf 15034081376) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 140200686117039) (lf 9445746397715736690848) (lf 3244303)) (node (lf 53330676293661) (lf 7969930299079227113608) (lf 136905372803303) (lf 3178833)) (node (lf 792726454291169416) (lf 51132995510293) (lf 69826438291503) (lf 3473791))) (node (node (node (lf 1695889) (lf 105565599039546) (lf 1695889) (lf 1695889)) (lf 12752044182) (lf 123709890978005) (lf 140203773386943)) (node (node (lf 10404369013426501148690) (lf 139652204838996) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 11806208975238779502624) (lf 130307497435301) (lf 3490073)) (node (lf 7084274890716363292816) (lf 5436448837) (lf 8855486620552901755048) (lf 3195229)) (node (lf 128655344124075) (lf 188022797295686) (lf 13577312605488510992432) (lf 16643981319))) (node (node (node (lf 1543675923) (lf 13893107776) (lf 1543675923) (lf 1543675923)) (lf 35738222026781) (lf 69825498701915) (lf 17249018081)) (node (node (lf 8117414157133615939732) (lf 131956831289446) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 117111747322053) (lf 131407143526599) (lf 3506473)) (node (lf 15369314469) (lf 663631) (lf 9224444023324234498218) (lf 3457383)) (node (lf 7449468971) (lf 123709622509781) (lf 9445818464106941382832) (lf 131951596797976)))) (node (node (node (node (lf 319495) (lf 102265856147496) (lf 319495) (lf 319495)) (lf 62126769446957) (lf 9150593986187843240136) (lf 17114816747)) (node (node (lf 47830836387863) (lf 117661166649416) (lf 47830836387863) (lf 47830836387863)) (lf 35738356244527) (lf 1585320401323032608) (lf 3482023)) (node (lf 14966841503) (lf 12101532526851584983048) (lf 62129454227497) (lf 3227973)) (node (lf 57727649128457) (lf 123709085556881) (lf 15906676909) (lf 3424633))) (node (node (node (lf 1207006484530069517) (lf 11543273516) (lf 1207006484530069517) (lf 1207006484530069517)) (lf 12684927125) (lf 14967070875) (lf 140754267504828)) (node (node (lf 119307280507017) (lf 16107044943) (lf 119307280507017) (lf 119307280507017)) (lf 140200551866527) (lf 15772475619) (lf 3490065)) (node (lf 53330676293649) (lf 647245) (lf 136904835915945) (lf 3375445)) (node (lf 1044931881915941000) (lf 121510330785989) (lf 132507192090855) (lf 10469212167))) (node (node (node (lf 113261375897744) (lf 13893058618) (lf 113261375897744) (lf 113261375897744)) (lf 66524279021593) (lf 14832853149) (lf 1153061708313116862)) (node (node (lf 119859250970779) (lf 131955757547606) (lf 119859250970779) (lf 119859250970779)) (lf 1153027620231151776) (lf 1062975421309026468) (lf 3391773)) (node (lf 2617548835) (lf 7315496973) (lf 7449976939) (lf 3375457)) (node (lf 59926672416781) (lf 122610110882003) (lf 132507192107241) (lf 94568200896536))) (node (node (node (lf 15944596496403) (lf 125357211287616) (lf 15944596496403) (lf 15944596496403)) (lf 12685107373) (lf 69825364451415) (lf 17248821441)) (node (node (lf 1302559) (lf 139654083887216) (lf 1302559) (lf 1302559)) (lf 15369576645) (lf 1044962122311188646) (lf 3522861)) (node (lf 1368103) (lf 1712335) (lf 59930565189677) (lf 3441003)) (node (lf 11879702695) (lf 123709622509769) (lf 1859795) (lf 94568469331996)))) (node (node (node (node (lf 40134926016521) (lf 11274936360) (lf 40134926016521) (lf 40134926016521)) (lf 132503030849709) (lf 9150593986187843141784) (lf 16846119099)) (node (node (lf 14429659287) (lf 131954818023496) (lf 14429659287) (lf 14429659287)) (lf 69823350956063) (lf 123710025179345) (lf 3178761)) (node (lf 53328528793629) (lf 119310502125765) (lf 66528037642313) (lf 3424585)) (node (lf 89464347826474012186542088) (lf 132506252353681) (lf 62129856929895) (lf 3539321))) (node (node (node (lf 11611119757) (lf 116559775957036) (lf 11611119757) (lf 11611119757)) (lf 1343636) (lf 53332555817045) (lf 2089087)) (node (node (lf 972861642219094152) (lf 17046683727) (lf 972861642219094152) (lf 972861642219094152)) (lf 1581121) (lf 13134568226422339960868) (lf 3211543)) (node (lf 123705863954585) (lf 1695949) (lf 132506789388457) (lf 3539285)) (node (lf 32438613270563) (lf 121510330671253) (lf 140203907735727) (lf 12885426183))) (node (node (node (lf 82209907429036952849055752) (lf 125356808634426) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 1414164371881811994) (lf 15101305037) (lf 17249067233)) (node (node (lf 85835946946058649289785356) (lf 126458870415456) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (lf 581699) (lf 1612349146718330918) (lf 3277089)) (node (lf 1351717) (lf 14832738501) (lf 16040960235) (lf 3490145)) (node (lf 90673421238059478307651620) (lf 122610110881943) (lf 132507192074417) (lf 109961363914776))) (node (node (node (lf 10537345173) (lf 139650862661696) (lf 10537345173) (lf 10537345173)) (lf 12685107373) (lf 123710025162911) (lf 141303419248833)) (node (lf 4228112407) (lf 1630279) (lf 62129454243941) (lf 3522875)) (node (lf 10847144907794593103878) (lf 1712209) (lf 59930162339885) (lf 3211631)) (node (lf 12819226795) (lf 119311441666201) (lf 827477) (lf 109961632350236))))))
set_option maxRecDepth 524288 in
private def p2478313 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1ec12883cb12861c1c384870d0d261a5434c86d70e721b2c3af80e1076202ac47f80c701920bac04d87130f421af2261c893135a225412189c90c6a181c2ff889b08022414261893c939326b444a85ff1136090c30385431346224c2c38595099a13041a5893d0bf20ea44e3c9b1030e014410189c58146092a4e1c35f09a127064d688950bfe1d1444d49bf8c8626f64c187569377133411d49b9810e08f24dbc3f30c1126b64d6897a936b1ea43c249ad811e26b24d9c049067a1ab43d18728935b26b4143886a935b09ac121823f0c0e1824498815f02d60a3c4d684fd07e61f7c40e883904a2083c13d8853136205dc0cd86eb0d2a1c2416482950536092c45180a30c1e045432a49b1849209344d7c113014526b612182910ffe049c49887de93570b841e243b58bee0ed426a49a98a7618124d3c4650c7126963078636934714a430349a18926267e386899d8ec21d7a4cdc7a50eb1265e1d283e8931f023c11f44ed93061e12121c4ed048621ac2b6c2870e89090e27681750486228c32d88a10bfa22542b687df04aa197c44c81350cba227c276899709fa180c3cb86950e1208ec4a1c26b051e0b4c10b8838848713b44a188a10bfa2254121898f132f25544c6c2fd09b1090e2b687df1286228412a84ed131a13f4121889f0ce614fc44c881d026a180c3cb86950e120b44166820f04d620e43d3c1730475090e4a188a10bfa22542b687df0f4e049c3ff8291011a263c12147a78ada1f7c4a188a104aa13b44c6899702da14b444e85a50c8a1e9c34e8705059a2666135823a932f250c45084fd0ada1f7c12a84ed131a20744afc21b05a2255e4af8708928713b44c6856d0fbe19b43378957113e22642a18135103a09444a1495789da05d4276898d0ada1f7c3378899026a19b444f823b12ae09ac14784b3107222744cac21713271694167876d0c89263614d885312b709ec3a249438a52150c44e881d0b4a086c32282d10edb250c3d3470f8e1e256c32347658f321db22b6c56d131a21ac2768985010e05d444a823b0bfa09ec45088530cb60a6c451456d931a21ac3b288990ada228c32d88a10bfa2254043898f047d264617e83c6931f05d4276498d8ce222842fe88951313021c4a9c28704791d96276866f131115b64a98765114217f444a8087074a0fd42b6476592a613b43368401113e182c294889d0b4a19143d3869d0e0a1d924a9c953112d262e223812f0925254e2768953131322842fe8895130f021c4c2c175047d254e23886470f4e1a7438284ed0cda227c3b2c74504d60a3c14888390ffe085c09782ce8e8b05d411d44ed913617ec2ff88a1112a19b432d866f0ce2227c451889910d613b42fa83a512a6225c23887450fbe1034043823d047e18c4147827b02be0f2441c885305c215ec14d84bf0c8e1d944c1c7a90f4d1d1644b8471014a04d43a282950536092c42980a304f6043413347458c8e1e9c3d6869d0d2a1c143a283d1012209344c1881d043625ce12882d089db226c2fd88a10bfe22544b984ed0fbd25ce20680870adb0f0c1e286310022090a276c973113617ec450867110d619bc44c81350cb6228c336889f0bfe22542b6890304d60a3c41c8217059e1c14383869d0d261e9c3b386450c8e1694238889d112e0fcc276498382ee060c44e85a509be19144c0c76d0f321eb22b6c2950536092442981830c2a09ec13285f90ada12e24b9c89b0bf62284338886b0cde226409a866d113e207410d825112e625fe169897d84d625ee11d8979801a08f24b9c89b0bf6228433788990cb6228c2ff88950e0a1a743a087a712e60fcc44b84710c8e0f444bbc29512eb024412549738e0e1a4c3b387050d3a1e9c44d85fb114219c4435865b114619b4305854f09da191c14a829b0492214c27489718c2a17e2276c5fb1142182c4a9866f1132196c451866d113e19c42ff8895112611ac238889707ce0f9405084ed09ce09242fc86250c22184c30a86210c4608ec1a582bd0782057c1b181f903fe0b840f584bf0af620e24b7c7990f2d25b648b84b512d70bf426b4969896614b427a49678d3a1d041e8496588e2124a4b1c20f12c3049c169495f8d2a1e5c301495d811e09024adc69b0f652566232863a92af134c4aac62f0475254e27e88930bfe2254336865b113e145c27f881d113a182c1f9830912a3060c12484f709f212dc10385c6929f0f444a6c7ad12971e643a249498b2a0d2a4a3c3a70bf125162b8863692871ea43824941874a0f9249fc16d127b020c11f469f8092008c35587a10d3d24ee046824092731c6c35ac0490d221ad22c7c58f02e6134a49bc075047924d60e781ea92671e943834931881a1822493c16d124d24be0b8823e925b0ea4495c0d3087524a63d4876a924f14fc11481b700ca17c2482c9050bf124962a4860692470b34490c797123f1e64384491d81c20324063891b8002012434387a30d591a2e07280e1006e0324354868980021a2c34447698f1a1da248cc69b0e1d245e2298463069524560b684d892270aec02b49118f4a1ce2487c45108be0d2a486c58b02de134a485c07504812426000833d0d121e4c3954145850e18da09dc1450276015a483c533030606d2482c42d0696118c1d5490382d608ea480c45708ce0d2a47fc3830892125a47ec44108da124a47dc2f30781) (q (ReplayFast.packedGroup 6 0x4a409a881310fe240414582d706d203c408780d694c30a441e3836113950d662fa83588d3317d4203835989620d641e04391872208ec30785fd11f22abc4188aa310fe1a64451826b052218941478813109a083c56088e5025e298455e8abe9583103c3044ab982e221321c8c39115670a444bcc08904790e463078aaf10622a8c43f869911461854433881304de25e4312828f109a083c55e839111ca04bc55c8a60872318ac312860f154621fc34c88a3118227dc1c88ab2957f18242078ab911c92af612882530fe623e455dc4150c112ae627e8aa911f22ade2a08ab58bfe23b2559c625051e298427e860f155e20c4551887f109a083c30a886704de1a644518ab5081e2aca55ac60f0c4a0a3c53084fd155e20c4551887f109a083c30a886704de1824559c8f904a62762530c60f155e20c4551887f109a083c30a886704de181c47c825314c22762558c6970dd929863078aaf10621a6445188c113ee17cc27e851b11da16545304aaf8c1e1a6445185fd11f21534303862512052ab60c18a549557060c12443918232049c1c887f2955304bc4ecc9d90c052a9e0df8908954b19c43034aa3850e08ec1438978954305d426b46998d32189430785ff0e8a23b254fc91f03452a763cc86ea950f05b411d46998c1e1a643afc5fd11f11d0629384d28d9f01ec53846998c1e17fc47686990ada21fa34cc60f0bfe23b430386090a7623dc29488f30a8620c410d86cf04a21fcc209840111ca236c1c283010e8a09ac1488813025e111c24b87570ebe1a7434c87410e1a0f4c4bb82ce8d9f183c2ff88ed0c0e14ec47b85431062086c30486cf0fe6104c47283850e8a09ac1488813025e111c1698a4b933e125a367c60f0bfe23b446089f70c0e14ec47b85431062086c27e85950042292c13582911026049c03d8a55016205dc36781a10d321bba525c60f118208ec11e8a4b02be01d454388e4953719b44924a998cde239254bc1a305a2247e48f86ea952b181c312823c95270e1409a831b05a22a4648f871e951f0e1424b4a8984de2a22546c28712052a2e0b5893c8e571cac19e4a89824e0b32543c135150b086c1288021034602c4541c6ed0f1a1b32540c291102529fe006823a94cf16645334a658c22183c2f9860709e613dc3368a6494fb10543054a7b826a02aa53cc44714ef0b9c1d8490192020a2c31e4a75852a0922539c4010c1129c60948a6a94df0b841d84a6d8a821812535c021016129a6209860894cf0a24338863c94cb08142e34a638a5a134a530c2f109a1152e2a585f0872310441c84a5f84da0b2a52ec17709c1296e02081ec94b31d84367490f8be612d4487863494af0bdc26a4a55849a092404882950156294e1648a51923e1b2a003c16f0366001c26a4a4f8a460e1418c4a4d813e0932525c63d0c6e18444874a4982aa18dc1af89f69483114c5204a4788b610141e44a458f521d02521c2a704cd1c0621880d4854b012415286b10f021c024b6c5fb101605d42fd880b0bfa201417e85fd100a17ec40588031486135c2fb896d011e0f1a521ca43101a17ec405858b101e141c3014a438bfa20142fd880b100612cc17e8175011e135c2c385950696245c520c3a7078d28fe1438a0e947b12cc179852b09a928ee17e84d49473184c26882f1069528de2dc85830bcd28d62db84b709e528ce1d383c08443088402b4a318b0212d42684a2f8b76060c27a4a2d8b1605124eec60f13b928ae17783c084570a1c31c42238456088c02b4a298b062892513c39d00ad28962c8834a8e4f019c0fd80568d0b1a14393833c9447027c4ed4a218b4a11c43244a1f843a0e2c2ea4a1d861a14e41844a1b821e034a4fac55f0b8e081c100826482ab18f431c85830b2227d20a8c1510096055250cc37706fa17aa50bc8cb0ce6231239dc7990e75129608384a4942b0bcc2684a138b4a1732508c5f30c75283e33089a4941b1ca419e4a0b8cb618e2504c16d047d281e148823c940b197c501c47d0ca9280623283a507851a46362833d0d221cb24ffc4710c8d27f6140863893f70ad412549f9852a0b3a1c8c391096127de30889f58c260d2a4dac9b50ed527ce32d860493e312cc26849ef82e627b62cb84d28daf1e9436b49eb8b16134a4f4c571087a18d24f3c2bb049527961b0835f0c69278e0c181b293c30a3c11d49df8c1e18d24eec5bb0ca51c663c0871893b70c1c1f449d992420b4a278c4f10cb11296252815293af0ab432949d583f2274e084805693a30ddc1bc83328db71a6c36d47678f4a1d9a4e7c5930c6d273624b86950eb5272e31b863d0c22245a4e4c7070deb1e9437a499b892e1ce64cd87389383165c31b49ad8a82182a499c9330dad1836336860c9293105420588cc9287197c43a4905882a0ffc46c48818b0e2522261c24309861822349c5290c09130e4d6889513820a1c43582910ffe1a4c13d8853051e20e413585ff1136090c4d18607113a150c29d881d113e083c261860f11461f0614d89928d7b1db41674693824e04bc3ef84131131130e4d688950486272431a85ff1136270414887ff050e21ac35e84c30d26049c3ef46bd86860d2425a84690bf20fe41d54693935a225412189c90c6a10f42ff889b0c0e14ec44f8543103a270413d885305221ffc143886b04d6224c44087c1121e226426187df0832) (ReplayFast.packedGroup 6 0x4d41d74a37860e13cc50ec5f707c90ebe0108523070a29ac18d83af092d28363d48843109204d410d82d09217057c48547a9841e297a3c9c129088e1e4c36747a587fa1ffa3d1c021149d1e8614a846b0ca91e66338866f10e91e4e1c286cb14e91e3610985d48f17175454e87888efb085c2ea477b8ef61fdc13687f88ef709bc13988328ef319b4297860480bf00c41c3805e8eef05940d1477591ba146c413476f8bea0f0a3b0c5c1096e15ba3a9c4b50bf10d861b28361078d1d3e15a861b04c91d36012806c8e07184c51b45d986f22872186c2070bb10c2e1bc830c86130de4184430586f20c2a16fc37105bd0c0e1b8830285bf0b7c182430385be0c0a347c7030d1d1b1638186c480931d4c02440018ea60002372c7930dc91b063c986c08e931e8c50646878f461a1a391c7a30e9d1c563d187148d771e8c35d46a78f461a9a355c7a10d551c463d0877c8de71e8437946d38f421b4a378c7110de11bde38886f68e3f1e6438f40738f4a01ca02fc76100bd1c863b087488df71d8439146b78f1a1ada359c78d0d651be63c6878a8dc71e343b746e18f1a1c8235cc7a90d7110a63d4842883eb1ea40fa46af8f521aba2aec7770ab91b763bd855c8d731dd42ae46b78ef21572214c74d085107d637c81f48d671bec0fa415d8dc60572357c6e102b9040e36e810280e71ae4039405f8d6e017a024c6b300911aae35580488d1b1abc02440018d1a0002347c68f00011766325855f0bb2171a48ec27112392a162918a84867b0dd419e49cd8a3e273255fc273157d27d61be89f48d3f004c34f4a37874e2b1a252c65d146d05fe03484a4802f005c0bf4099802a02622d9c3750b650e3e1b7838e85d70b7417545b586ea16d223cc37308f10bb616e82ec85d30b7417440238026008a182c01906090c0e00c8302871b0dbc1c6409b802a026a574c37d15d51dfe15a877e8e4f0df439343a386ee0e8a1d0c377074117161be85c489130dec24445c786fa171a245c37b0915121e1bd84868b930df42e4470184022ba2073c0e70e012c6e156866b05b12c662d284de93ab0c1c27946b18d6201223bfc61b0cb11a1e34380008e53146c29088e88dff11ac32c46fd8e221bfa2d8c7a90df913c603389d4844f13c4127421f844e087c02b433d867a16c439487a30efd2c5e4c18794962b11ac1f24b138142092a588c42f085619520f5c36506ce07aa587c09f07d509f613e8b0d8c3a07241324b0b8b72194a584c35b06ca17b2583c61d0aca0992582c5c10ca52c0e2ce85d2895f0dec1bb84ae8f031a1438946b18f021ac2580c42f0862099a57fc85d10ce11c442d4afd8a6216ec2f7433380360cca57dc37d06f213e257cc42d08560f9257bc09107a12bd61af835b0659244e48985250a1a20aa489c81d0a1e22722b4c6570caa0df42b482490306171205cc2b91225001600280b895e70e142ea4af1896613ca577c53d09a12b7e2598ade95db024423583e695d712cc25a85c895d315ac0e64ae788da0f3a341c7a10d06000238bc7930e2d1e5e3cb87990f112b9604882ff07a52b8e04883d28d471e4c3514ae1856a194a56fc5bb09e52b7618a8adb879e291438e4ad987d20fac1d484888c1b15243064ad7878e0f241d2841e8e5b1cb419e4ad584ee0902569c10704952b460578a5105a52b3e2078acd8cde1822565c187049d2b261d283f107852b1e229843a958b0e1c18c49d3849a092c10189d29587000c002823e957b083c4ec4aaf8bfa233a4e6c3850c0627343cb4a758eb6125a530c02113ef0e1418d49cb88d60fb2480c3f90c111dae18084e08ddb04a424b46d1850608ea365c7990d950be604086210c1e23043088391119e245c4fb85f50be60be426b800d078d020630788c10c220e44467891713ee17d42f98081155e23b2040c60f0722233c04088e505de1a762fd88f88d371a6c3684697842e09544ec42ef880a1822040c0810c1e0e444678abd11f22b141778831158615342a185370a92228c47688f311ee0e144db890311b609ac143828f060221fc426857b042e17543c2878b0d3a1a5c3b5870b09c20b3c0bb8a748d5b1ab402442ef8c1e23043088391119e245c4fb85f505de0d841e386eb8c1e0e4404788ce85df2b1430789010fe602041c888cf118227dc4e5826b14c20bbc17c88a311da0084143828f10fe2134107825102ca1a560d186eb0dda1a5434b87090d9a0b244bb80ae94c3183c4608391119e272c5628abd11f224043f98611122e17d42f983c1078e102403a88a3158e29844764ac780420a1c148828f10fe204c426820f04a229c40b28a8303452b1627e8ac38c1e2af430388f8957f095410b8aa8957b183c34c860f118218441c888cf122e27dc2fa85f3155f165417c89cb078e298611b84d693130c0426e49018c1e23043088391119e245c4fb85f5010e0f0c1e3840d05f223e434cc5fb11d90da6043828b82d608fa040c60f118218441c888cf122e27dc08c828b0fe61a644728081102604bc4c4887e8103183c46089f70722233c308891705161fcc2fa808114c10a2e3078391119e0a2c43f812710260d66148808d04790a2e30786110c26185446089f70722233c48b828b11ca0d6414389ca86b3183c46089f70722233c308891702320d641f786130c520d7416b84ad022e122a145c1191182))) (q (q (ReplayFast.packedGroup 6 0x124a5a6c13504a208ec11e815f00ea2d34048824b049a0a540bb82d1123e066a5a6ca7b07a22a0652286c6933319bc42e8671109e04d425985290e8a09ac317829105a613443fc870705c201ec223891107611e66338884f0cde217409a82510436196c433879910c2142c2d283af10a62de44bfc5ff10bd0ebe1c285d30f221e243c7869b075d1e66427885d026a094410d8b4710a6293c4bf430d8ce202644cc8799164a0c3443c85a5150221cc23886430f621c841e880911683092c5bf824c950319c45408a9495cb028424483e495032c9433888790b4a142c3cc8b7910d60e140ba823b13c20a4441a87fb042604a42238a659682174a18fc99d0f1d0c363388a81152a2c943cc867110e611c433784b30a52182c20c830d0c861674279831f0f5705d426a430d8a5212cc592879908e219c443787ab0f62244439083cf07a20bfc0488a6509e6092c186863b09a20a441708b750ff52a065728671168e2a04010886a95cb19c40af823b13c218bc41a8b7d02ca21da540c67115022a562ff887695031e643388b4710d60e1429184b30a522d4430583e107b22d3412685f90e4a05dc31286f1047606740b982131069266604c82510436196c3378a9515ca2dec5b48a8102be08ec4f0823f0c5e01d44cc854116db0bdc26c4a818436094432d866f15020a5414d824b04922394479809102ee04d42858b829503086c32d866f16da2a04382850b1306237c46a89ff11e52b9610d8a9504a2196c3378ae502be08ec4f0823f0c5e01d45be899996ee04d44cc87050e12260c3658a7b0122092c14a8b8913fe23b40b2884c9713234c0b2884096fb12cc29484d295cb086c54a82510cb619bc5be8ae5052a0a6c125824911ca23b40488177026a145c5c1c19b0dde2ac452c870b14f60b4c03a8b6f84d608f2572c21b0cb619bc5b78b830a6a09445b687050e1229144c18a9d17162b945c488ec95cb27fc32288dd0b3a145c0cd8177049a2b9427c4b8b91a62e2628b819b170f05dc4d84b838cb619bc44b88991706228a5bec66f096614a45be8b8582ea295a5c1c29b08e21c3c5b64b7d8832182a54ac251043619bc54a8b7b16d20ff45bc860b16fa057c5bb823b047e04d413580751332295438486cb14f62e06048824b16ff080c0c34b7d89fa196c540829b15692a06128821b0cb619bc5b687050e12260c3658a9d033605dc126809116fa2d0c4728a7b00ea01ec540823c96fb237c53d807500f608f4148880c96f7094432d866f16de057c11d829116f60a6c472879310252dee10d865b0cde2db43828a4f130623945a188de96f315041fe860a96d3086c32d889d1146169414d86450eda2db254ac21b0cde2a545b4815f16ee04d44cc8a4f168e2dc24ccc25113320b4a5bbc15f11ba05944f08842949f1c344ce87090e3e1b2c1288a4e96eb01ec5b9c44707612dc60af889b02ca278441c4b69952a196c337867116de2da429a824296d32d1c5b44b6f84a2086c32d866f0042148c0d186ef1562296437d899d0e162db414d8a4f11c92db6128866f05960b44544826b026a2dae4bc880896d3094410d88991146226c09a829b0a2e182c1688709153a066c0bb824d049202841f082bd040e13e25b3c17313c12d9627984f7040a171a5b1c37f095a11ac5b0c643129b25341e74b5f887e11143964b5b85361c6616580f78eda2d0a04cc7d901321c6407b8b5995461f6a07bc60716b218245ad87e9081e1f7c3f3860709fa03dc2ff87eb13461fb41808b5f0fe60e4431a84c10bf226c41d5847b030e1944103865496bf0a6c2d28b430f621ebc39086f9079e174c5aec46b06fe12b25adc6070c12123420c854116a91c66303871916b31fbc5abc53b16a926ee1c3838116611c6630380f70bfe1fac38c87db050e26ec31e47198c0e13f430483fd0fbe0fe43f483850bfe1fac4d187ed0b961c641c886390c6a0a442b887d30baa111c0978b418f1e267424b4719857e18fc14d8b4081ef084c10d81e70fad02663ec86710cde196c33687db0fd21fcc3f7829b16ae1f9c23886470f661ec43d786fd0e42267437c83d1079e0244125824d04060af407b80990d83136c0c3409984360a6c3f087b516b2026436186c10e320b7c2918385092a174c09b85a90d192d66038825f04d609b411d81710fad2d5e338866d0cb619bc5ab8b418fb61fbc10d87f30fd216942858b430f5e1be42e985cf070a1f7c1fe860b0a821fac2bd8b4096af1fb454a8b558bfe1faa5a9c5a10e912a5625985290c162d441ec85f90c4a29fc54a4b518a5212cc336865b09ee13cc0c285c70abe2d3e0ba84d2969b0bfc1ec83150bf20b8431084d0969712cc37086f90baa174c2b8859d09a213cc1708b4985fe0c525a3c3fd168b14d43054b438b4a19125a0c7d7167f05c44f04b3d8e3e1e2259dc3fd14d92ce62228b30966f0a2459ac5930c792cce45e8ac6966311bc23a89b2965f007409980b0965b008429181a29657022412046af837e1aba594c44709250846108803103c52c9e41e8a2510912c96338865b10fd2c8e0d186f10e49079e147863d16460b6c0f389e0964721bc5634b2187fa1812549c0210436148c5494b1d963a02c258fc08901e92c7636686e1062d2bae1c189b2958f18e431e86110c2616641a543af8e3e26741d74a758cda297e2978606949f) (ReplayFast.packedGroup 6 0x18ec3088613069603c4408826f00f6111c54487070e1a1b5c488899d01ca0ec424b802f05c20dfc1b540f1851e18ec30888bd01e102b646680ad147317fc47546218b4a2d0c2e3c4ed0b9d03c6309834b00822c7a056c21b0fe2094443288bb0f9e23344468ae5109609b45b187050e0e1c2436b86cb01e2057c0b08a39015a0a44408812700f629ac450852b11e22d6c47c865f11c62cbc22380b1123a062c0dd82970b4e07d2056c4fd0fe2094410d87090e3e2a7436585cb117a23341208075169e188431d85f30c1e184c1c884d706962d6c17082f111e222840108317034202b417f81770122093c27d82070b8d188627e870b0df21c24365821b0fe2094445e85710c42165426084cb0baa17e41a5837f075210cc5b9852b11e20c2c5ad88f90cbe238c20d8135065e006c0584b738fe22334450841d149e12a44714b4f8c22161c31d4a39919a1fc4078815f04362d8c383891104da094451c862f0522134c26c881109660b8403d88f116b623e432f8b7311c528e646687f101e205840af8251043609b45b1870b0df21c2436588bd11761f3c446824100ea28e4478850b16b623e41c8865f0c76238c2b885950b0e287c53d85d50b9e0d2c1c185a70b3e108c39686b501261a3a51cc2410966131e00784d483c306e40f040f184a2086c1368b630e122a7459688a1098e14ac4788b5b14720e44408829101e218ea263c4c70c5e0a444088a3911e212cc5a74a3980f6049c10d8b630e122a7438386d704da094445d87cf111a142c5ad81a3033623e400e817b02f2197c5c744c784a2086c5b18709153a2cb445088bd01e218ec2f98611147103c610d8b630e122a7436587070dea1b5c1368251117a22ec3e7888d0ae218842ca858703c6077c1a581bf0376070407885f90966131c47882410a162d6c03a8089034623e4408801d0cbe049c5c7c8e3088e2472078c423005e094445d87cf111a0ea421c88d901e22044093807b042200cc0558b8d8e5a025c35a4b6384da09443d482d3053604d447c865f11c52b9614781730b2e090431d85f30f03003c26b409981321e02563c29b15111e063f2885915ca181c27e8ac7107e1e0446585470a762254463802102ca2d8c5b8caa310e12d8e563883f04a2083c13681a315621c2c16982cb024e0a6c4028b5d81022c7614886388f0321643f28ae5158e20fc304860709fa2294441897b04d60a1c148821310e22014128812705a61c1c384870d0dea1d9c3658a9d133a2dec01088950a820ff420788c7118623142bd816511fa23fc0ef84bf03821e041744ac7914e0a3c5634ae58ce219bc32d866d10e2231446788cb04a204d414d821b05a21c1438489830d962a745ba8b43118623245a388950042148c5bd4a7787c20932354c7170d5125fe437834a87d32b941f4430d89fa1504294885310c216941d74099861a079c04c435780f6111c4bf86ce81330264303897b050e21ec29d8a948133026412886090c0e13f453b897b04d60a3c1488b5d081e2d8c29d852f06ae083c422883910821fdc42382e70042049c03d830116390d5e5b1853b06ae049c5c14b639092203c107812706ad2d7620c85470a822bfe2ff88e894ef1824303825107f20ff44bd826b051e0a445068357041e210c42488390fee14ec367807b088e21144bfc6c9122229da1abc4fd04a20b4c38486cb153a2dec010889f0a762dc20f3c30d12fe02640f386090c0e13f44bd826b050e0a4441a87fb04262bfc1ab884e95ff0a1c0f38835042618243038aff081e21ac0108a95050e1824207886b10e6181c27e85cb134621e41808b770c6a02042d28b5d16c6174a5aec3010f0a1e24522871f079e2d7418c4b8b8b4a0c043b984dc97131bc434d8b7a96ef18a42ca84c10bf226c41d58433095a061c02683a295ff1064348c54115290d5e03d886d10d20f2c1fc83fd10ea21ac094844700420e1424b87630eba1b6c34d86f901c2039405485d50ba601c406380cb06ae026c2ab869092ff026410d825115fe181c27e8b770e121b2c54e8b7b0042214c2a0897e96ef094410d897b04d60a4416981270ff12bfe57f809896eb0a6c4ff4aff95fe25ec13582510436172c14886090c0e13f45ba87050e121c2c4c186cb153a1be45bd802116ee0e4431a85710b9e16745c4840f0ffe228c5b8812700f6194c15c89a3030e29525c4c251141a106429a8541170601ec0558b8114a92e0e2ff880a96ef181c27e860904a2086c14d8b5b16ee103c44e89a316e12dee0d181a102be05dc11f824d00ea02440564b7184a21ffc5b8812700f626625bbc4190a6a23544ff88de96eb0b2c16982950536049c1248391102618d432984eb040a2d362af85c495ff25ec135825104360a4430483f907fa283416987090d962bfc44c880900f629aa57fca4f0985283609a812710111e66128821b026a293c168430d813219c4337865b0cda0c34431887b11ee2384128829b0f32235c4ff87b312322cfc506479990f623dc14d8799113e238409a8251168e2de447788e90a0a25ec135828f05220b34424880f0e12083c0b2807b153a26660cd817714a91e66470813504a225ec1358291059a203c38486cb0d9d0c3632d866f0ce20264186884f10ba086c12881350f32216c57f85ff10be2664430850b169a09ac14882d30ff21c342238b69933a)) (q (ReplayFast.packedGroup 6 0xf4c27084dd05c60e2404a809702f22e925f4c59d09b92f9e238864297cb02bc058809117c701d45f0c24d047e05dc0af819897bf094403d812714d52f76207860a937f26fc2474bdb86de0dc45c98b3d06312f66146897a92c3086c4b0411b818e046c0704429819610a22c7c4b30b1d00ee01d80f497af16e430b865097ab05d41204bd38f6e1ff44d94bd1826a0b4a368c1730da116b62d68644979f1f4444789b2979b086409882d297970ab41254bc980420c625e3c36f06e6123a5e2ca6b05d60ec2537ca6f09ad2f0e259852b09a52e7e45888890f9626ca049c093015a2e7a5e0cb4f0c2616545774bb1842e20525cfc5fd10452cae1568656965329141e942ab85b60aac16b41578346055c0d04a61802e06824b1c2ad04911e9e0b88b2a815b024c5cf87e5015a1e9c28d85250a1e148446388951192232c5dd858b0966184430980f10e451e9e3f282570f4e180c3cf891904d60a1c147829110e220fc4b1880494b7049c34b47a78c7a18e430886130e461654226c5fb118d02b612b8859015a13f428d85250a1e148446388951192232c50b858b096603c433a865d10e2233c14d8135089a09ac166870513062dd432288c30b3a2752226cb4f0c76184c39140ad90b202b4135844d119e095c143828f10e22e8441f444d8cc2197c32e8871118a2ec446542f1826a0b32056c859089a233c12b80ad0c761844309872305e2232c50b867510e2180c14d81350f3e24645ce8ac705a220fc402820902e2296a178c63b0c22184c391825710b21e9c41f8b2910e219dc46285fb0c06231c3ce86fb05e205d41ec42f185c20bc453088949653233c12b8ba08f4f17ec3d388c6815b11344678257114a220c3e285710bf6231c5a785970b16165441f88cb0e46084c2118ba110e219dc46286030f2a1e6c4c186f9142202b45944ba192ae2e72391c8a70695113612b88a5114e1f1430786610cbe197443888c51196086c5d881351742180c136826f12be1e743cd883f052a0a5c4ce86f90c7615c42cc8589143e17542e786ad07061674391865908d6124c226842306952efe30986110fc60d2a5dec3910c712eee2c586349773083c5dbc12713b128965da8a24824b007409280b09767164c2cc8bb2976b162c2ca8bb391720d2a512c8e9116628925d8c52104ae086c5d7c13513b12eb6109821b10692eae00e813101612ca62ea8b2907161ab25d4c26f025e0b325d3c26f15512e9634386890d5a168c3954ba385221f4a5d0c2530532048c4af4b9f8bfa024a5cec29b0f5110fe21f84929737005400980ae9733057c1204b97850e0a443fd4b958cc219dc4724943928621fa5c9c36f06ea174a5c8c351069e0ec25c7c28f16ef0a443fb495f8a42257a5b9c36f06e612525b1c8bf0cc221b25a9c8ad0ce622da5a8cb5110fe197443d4b518cc219d447b4b458b2e18ea080c121020202aa214c43f08de10a259cc37506e6190a056c47501592ca62ea85cf07062d4a508c2a10b5219121ecca1109ad024e04983d9105d2bbe410834a8c4b05c411c43d990460f64416866d0ab3181c29d8b1e87b3205c41088230faa172c1ec86070c1215644be8ab30fea049c2ff88290a82268c59c83910c7218d426085950b0e17e41a583a916ee10622accaa310310f6640d87b9103e205c338866f0cb62064413883112fa04d414d8aef104a2ca440e83850bfe20a459c860b0ab22d441ec862496730a6c294882b14ca1ecc48c82cf042e2d9c40a45599056142453285a50f661ec43d789190dfa267437c82cf04ba125424b85590b99189625985f90c4a1d122acc21d041a156459c4b29904a2de458fc5ff10512bbe5ba84710f622674249844715661fd2572c29b0c8d299614d8b4285570aac1114a4f8436094409a8a4f05a51cb629a81868d8b04a4223838514c90a0e1418171047518a62078b448133103c53640938132024a0cac5a50c8502b615186468127219445e87f1119a02b40ca88f502aa09ac143828f052221f4425881104a2083c093807b05a61c1c38486f50d9629ac45080930be618443098629069628e42e8c2f115dd024e03d815504d622f445d87cf111a18d42b8858b0b061644475834b02ca108c0f181df042200cc0df81bb03821cb434786b5012602aa0aac8bd02a906560568865117a1fc446681950be618443098081069617441358287052218a443e881104a2086c14d8b5b024e01ec54488f10e121b2c53588a101e228e22e8c8cd0fe2219405681950c2222f4309834b0c7a165451c41958c720a1c1478291102228e443e821b0c7209ac093825105a61c344ce870b0df201ec31a8571117a16542c3834b032a23c42858b5b0b9e23e42ce865108d611ec59488e2832b21f4128821b05a61c243658a6b11421c2c37c87070dea1c144c1884b0b9622f4259852b0bf20ea421988d90162006c36288f90caa194415c80b90b3a08bc2e785d1032a0dfc0f1802f00d91b1614d8b750c8a238c2ce84ab095a0c9427940ad815a2a8c43e40f185e214ac26840ad90ca1fc44668251015a23d4339865d11c623e414d80f11096083c5b187050e0e1c2438689830dae1b2c4ce8b750d8a204414880890d9f090400580f48d8b09b409a825100f6111c3678a7b165e03840728497018e0324019838f01361b1439a40f1826a219445e828f0b26) (ReplayFast.packedGroup 6 0x27520d2c1a50661289e57e8c8b144d2b4e15682d705aa2b4c39342af88562c44157865095bf149c56f4c8b8b76194408b865288231044201809299130dfc2f74c8787e6182a642c3a507e60f0a641c5370a9a0c12640c76d05e131fe29a841898fb191c4de84928b8f171c3224c7b8baa2cf418d493b851a24ea63cc5a513062f9a63bc6630c0d31d6331892498e7150c3054c718a52182a62ac5a518a911b6239846d13652fa62358be898df023c11e45df855a088c2ef865713cf04544f34c6d8cae18642434c6b8a86181a634c54d18c5319e17a83c898cb16a42d089b298c710243054c61859a29440574a13870a14245094c5f8a6e13e262ec64b040e0af262dc08f051531661fe8bf8927310f403a893898af057c6034c55968626042714c538a120c0418c4c5189fe169426e4b1989fe2c62627c5a51311313609a821b04a20b4a2f0c6390bc218ea625cc1b07a931261c2849495b30fac56c81171625311e0b389e0988b092412682950122253c3244c4383060932620c1e716f91a9635586a5006930fe1d28bf0987b0c5426e89290e3930ee1d283c0987312dc2fc4c3188a60f0a575c38b15d530b614a82c8984b24a426e41fb8be2179c0fd85c89643151c5904ae98be2179c0fd8ae898471db44304c198a9a181a60ac5370c0d3006328865308d60a5424a8a83933e0b42507c46b0ca1270e1c285230ba525ce2bd85ce90c304d44b942af855e1712428c08304711ef633886088d2b1374264c7710e420f3a1c4c6110c6d0d7e33782ee861b042c24541e78022134204cc695184a219461888590bfe217c2648389013219bc54182370f0102661c48c3110b217fc42f869501121fe4612886518761f6461c88631846205c42e830d01320a1c50786d10c0e268c433883309fa1504430821310a616943624099813221741c484c9186221642ff885f0d2a02243fc8c3910c630ec3ec8c2510ca308c40b884f02a209440f3879308d2214c1af854109a10c3604c8c3b0fb21a5404487f910ba04a41c484c9186221642ff885f1872218c61288651846205c338865b109e0544433821b04a2079c18689c308d102666128865013230f46164389986221642ff885f0d2a022461d8c2510ca308c40b8c01013219bc60c4099986221642ff885f013215b442740999862216421185ff10be1a5404487f9184a219461d87d91872218c61188170f7a214442a8c3d0132305442984fd0a522f7c43089010d360e2261ecc3b1846205c15f8c3110b2184c2648695011230944328c3910c605440f38c33885a17e2264cc3110b217fc42f8c2510ca132426086071862216461d8c2510ca17fc42f84c90982305461188170d2a022460cc6710c5a054405644c9986221642ff885f0d2a022461c8863187630944328c23102e306433786711866054426481e70c6208ea60ccc3110b217fc42f84b310c217cc612886518761f6461c88631846205c42b890f0c6e2174143884f0c0e30642a088529867308c40b8c3910c630c442c85ff10be1a5404487f9184a219461d87d90cde19c432d885d109e219c097821b04a20c346194c3b81061a5261ccc2510ca30c442c85ff10be30de3368c358a76181a619c00d09b130c60478694984b309434a4c2f84a230ba52ec447070a04bc52e4a5b8ef6296a617c135043600841c2852301621b3436586f90e121d6c2e982d10c821252616c671109d2a061e88a810155308e34a8c2310ca30962fe8c2498570a1c5434c29874a17e2611c6951846150c6144c238d2a308c614c85f0bfe3092613c60f0bf1308e303816d184608ea612c08f10b1308e34a862f1843003c26c4c1f8cda181a524c58b0c6e29242f984d0983b0d7c26c4c1b8e421dc260cc50b0436094409a8799075e0a542ce85a510ce0e4460bc65b0ca51a5634a88590bfe261442f4c158bfa2194608c66f0c0d2ede38482c89507215c54186130c2230041a5845f0c792a0e31c863708a23002523c45b0cde18e23b9c51d0042068c54180ae8d2b261442f8bb710ca1dcc4a9884f047e08f40af826b051e0a4441987f902d6205c1078c110022291c1e4885d081a102409787d910a6094428e80210d29304e2e38be698230ecc6064a5d892e0c7c2ea47738ee60a2c40b4773976e219460183c5081a1f6420488530042261442f851d10ae29041e38463069618441f9885b12a617e411e884f096e0a3c128886110660c041078b8913621dcc52e4c0f847a303631886089817196c3044c098dc21d72603c25104362cb2602cbf505a5300e008823e97d32fa43284c0190ae220248fc91f03412ff625984f6953f2a7c1694bb78bf6217c5db829117a92ede2fd885f0ff2254c4278bd5051e20cc17e8a09102e05d41078253148209ac60083c7079217dc5fe84d50fb213f45db4c0190ae18cc23184d7096a0d2a5ffc08117752ff6205840710a621742928aa893d714fc4f54bfb82460b325fcc54d0c152fde16785d517eb1be4385439387e62502101c203040a194a1b5c39306d52fce0fe81cc844308a4110427782ce09dc11d4aed822a028a181c4df09ba05ec181493994b226740558aed09250c0e49c830297e30f045f7c00f0785246e04b809512352c2e30e8669056a2c2a5f6c5f707892fae32184ed0b992e962e186528713216c18080210e4a1d2c3b983170632)))) (q (q (q (ReplayFast.packedGroup 6 0x230432d86509a2f321c6318308830333040c080569a2b103c1fc83089a2720b439488f49a2303fc05544a38932128c3284c519046231c28d88cc962b24a44c18c51032a0bfc58a4d0f8c2a269a686c335065e14d41854d0b904e086c4704d0990ea21ec435887f199221e2632c827103a2094632882a9a0f341c28b85231135341e474851d113d341620084150611340e32d860f1a0318dc1b2863899ff21fc3328874958b23e4471866911e9007e00f8ac498cb20b46648830977b11845de4ad7878e2b5c29e8c6499fb16e42f64cfb8a762ba42684cf98b0618f23c1c133003a02ba024c0490f0533de2c084d28c3f187c068826699eb160c31b46c38d621b0c04d470f8e1e0bc2679c2530c0533c62a38c6299df19f41774bb7953a2eda3bbc51d0eed33b606880f299d707242c285b70add31962fb84d097db2854179840b17d9313e04084530c692e2e03f823c952714245c54a5b83a2296a157c619055d0f861288a92846b14dc1f0422f845e013411a43af8a460eba2efc5e50bbd296e06c8a5a93770dcc4dd42af86920aba5e9c37518c92bae1b78aea88db0dcc236491b802a246a598c3731661288e2fb8bf08d070b74341495f84a6257a096c80117a502b60c480ac80bf04b402f43ff87fe288a27fc4ff189d2f361288bcc975709445d5474189661d02078c4b301e117462c685d0964f2ecc5934afd8a622bf2646c58b19192ece2c48bb2976b161c5da4943972a250a3b0c6170ec12cde33a8b3699d320f41a54ce790ae0d2a672c8bd0695338e460834a99c30a1c5244cdf8a16086c0cd4cdd8cda273a66dc53b11ed26ae03a89aa99b30bcc1e24cd78b1218da66ac3850a120c52669c8f70a7623b2668ca510155333e38482d092c309444b04ccd919a0e9446c4bc183062f025fec43d091d0c9e1f6832707cd245e17e84d707b212d448b4bc18a5a2ff2521c63d178218e2153c5870c6d09d6153861504e906060c082b1049109d613a8a43021a092a665c025036d332628485a50d29266e09484471336331e03d8a78998b29141e743e187c2182a661c387026e125a3b5c5030ed533061268113049106a663a865b182a06a43044cbf834e26c265ec08910152b8630d8ae08abb0aec05141ab8b3e07042ae41a9805206a41fc83f30356127a2b4c75b0921127e30786550ca2081c2e283430692157c31a8637052211a20d5c60907e60fe43078c150c0e31ac1ef848307ae09342fc81a7097208ec1a18561052211a431a41a98516304c3078c9f182a182430385690576028c12681ab035202e404780090832127c32885c50692159c659c3ab0bf1127e250849f00d915a6609824b15da15a25fbc135070a2fda63cc59d141d31762ff87e48467194c3288117090d06c60d8864b0465304e0c082b904912f760af823e936b26d42e746b7830613d4124824d022631722d7c4ff0b4a304a14ec29d0b5e1912014cc590d6e1f9c014854d18f21fcc5ee87e912060a1c3ed8cb1852232ec09787d298f3153465246b78a9a1adc3038b250a9a182c2078c690d6e32c462c8cb310e621c443a890308e22e5c2238129016e124c43c8c790ead32ce2a68aa494ef022465a46b79962316401486b714ee1534634860717f2103c4628135016e232432d88cf197608ec0b68765118d29de63488c28d6f32c401486b718b22fe420788d10a9a181c09a897b0cb6236c135827b013202dc14d899311a91ade2a68ca5196200a435b8a77120609ac5fc840f179f09ec1488099016e283414d899311bd29de472840f17f11ade6588029061e32f448187d1111e22fc09a818904d609ec148828f0132204c05b884d00f6111c4798a77052a0a6414b824b01221adc36c86d70d961d640548cb3092d1ade45f80e101ca032c12d803100662f3c34f859f0aea1adc36680a894ef111c03d8135059e1c14383870d0b621b5c488899d023603941d888ff11fa00c42ff82eb04ba1c5c53b4cbd826a00a44818cbb84d609ec04c8b7505361af265cc61504f6099a65ac16b047132c62a68607194e32c465a866d0fdd32d62a6860b0a9a2f7465b8135196a11c42048cad0cda240c13d82910132203c14d8ca095ef111c2498af718f932de33688e095ef0a543ab824b148a2bda65acc590cda235a659c05d0d3d00a60b58028996319b4657c65b11ed32b633688ca988b196c426476588e21d942d28177188932ae4388217107d32a6142823c993b21dc10b88448ecb169426f8c9d0eca02443d6824b052a2882653c6710cda21ea652c65b0c0d00a6104854d005206da651c4711943111c63e4c9f86fa0dec3284c9d88e2169426f87710e420f4226fc4ff09bd219613d828710ca0a6c43e4c5f826a0944535410d821a028a53bc72b038a1a32483c47b0c321952325c1b100c606ca1f0c18314ee317a05bc5370c1630540c18afb049a092408980b707c2317c325820712a2015c1108025120d02de0c1824d0a6e182c4d880b702d6278a64dc80306953106259852916ca13cc2af8c40993314dc3054695860211c434a4c97874a32561f7845b17e1220645e8880945322f45144c9384e2097a648c44108de124a06ec09f07ea265a06dc0db01ba125a647c44108de123a341c6830e260ba2372c6e50d19277632e89dc991b149c4f8458f8a4e163a645c4670b2218ea57ec5b7096e) (ReplayFast.packedGroup 6 0x2304340829b19ce18540a1804f117a094c17c821b0a420d141a3833f04d60a045548c9a895f0dec1be84ae875f013c45e82f904a61484301879f123222bc10d837b06fa1f8c4308295075e12be3078658875f013c45e82f90436094c29088af0fc604d44ec826b0c061e7c48c8861052a0afc2e58345068e0cfc46086810536339c30a814384ce099430a80530c7218dc69980e703ca2b52075c37906f61004587404f809e0be41a28347067e03ac437821b12f609ac0a188b5052219bc32d827b193622bc4608857025e1f0218fc08d130908c603a823e828f020c49741438a9222cc4bd82f901d621bc10d804f06f20d141a3837b067e0a44337865b193622bc460812f197622e2075c671009f03ac17c814710de086c1188053009e0ddc1bd86070c1213f418f87e3029e050c4578901081e12b41d7889304d60084315827b193e247a0a1c14710de0cfc1a2834701d6326c11882f904360c7c3f181270c12181c27e8143075e09ac16987090d962a745bd8021112610242a08d25114d0ebe0a3886f067e0d141a380eb193608c417c821b063e1f8c09386070312015402984af0146224c396824c863f182430384fd067e0d141a38c9b05f229a44988415115e229c2348893025e111c1c28a5d092e15c43b1891905a609ac31e40eb8c1203ac141c07f140d03ae30380eb115e0be42e5837b050610243688535093e2302141c0eb115e051c43787e3026a181c27e814305f2086c118889308320084257808d04d61e4a0a1c2f9028e21bc10d823106f20dec1be8393114e18241fe840111261f8c29180210f3204d414a83af0cae2304320831f189103ae0a3886f04620ddc1bd828302861f8c4a98893081e129c07580ed0479254e17c80210a46046410d84af04d603a43c9cbdd153d12be11d823d02be01d4542428386ee0dec23084ac828f18240a387e3095e10544578af11125051e59588c10c12181c1a28347067e051c457828519361b4409482828da30be41fe8535115622d43b2854111650a0e19f8345068e181c1428c9b1656230417c8147115e13f4118837906f6224c0108793114e0e4c455828308e220f46248213063f2e243b14147965623043048189081e224c0108146846332a43f1825110de348418f88af19521f8c128886f1582224c0108189028f051c2a48952828f181c449890111560be42e58055009e22d42a78a930da21a6c1188d390232051a69cc28705b5051e67788a7068a01541a3833f028e326c03d80a90122061c1264ca9863e29a44574ac1863e2b044574af195e224c44534af194e622ac57882f9199222d42a48d24863f0de41bd86070c1213f418f88ab07260ff420088a711261f8c128886f165623046548d258bfe22ca654c2f9068a0d1c19f85490da222d441e85a504261b1464d8285850a29fc654431f863e2bc6460860f193d0c7e30382f9063e224c2a0853515e10c7e23882f90796181c27e8609199222d42a488b31a7a0be41c2830f091a0d141a3833f0fc61064128886f0506349441e8c9b042615ec09485d5063e3122578c8b30eca22d22f0cbf50ba515262948af0895f104c25742f985f2152443785e1115e34ec4a9c8b319de34e22f0c2f91a7622cc1bc837b0bc222e645583931a7117861e58d3f11720be41be83770bc21524437867b0bce151c246860908320a1c31e83bb12a534fe17c88b90a9221bc33d8d3b116634f64988d398bfe229a2a4c2f90bc222e41bb837d1a7a152469c4d3d857e34f248fc8c1057e01540298857057a0a6c12482cb02ee247a69ec2f90bc222e402a804f06ee0df433685ed167e08b269dc8b905f20df41bb85e10a7634e633685e685f322f42fe85fb114e22cc69d886f05f2095412987e310420efe0438a0885f334ec45e85fb1166178445c8055009e0ddc1be82f9051e0efc2f385ed0a7e08b21dfc5e1117a17ec45988b905f20efc3a088b5067e0d141a38291193609ec42b8d3b10de17f4453865d0ce62304457829b17521c244b78d390a7e136417988930a1a180a69cc5e1117a17ec45988b905f20efc3a088b5051e20f419f8345068e0a4464d826b1a7621bc4108a19841e143c55443bf917a17ec69c42f99a7621bc45e85fb116617f445385e111720d1402a804f068e0cfc17c86370c7619cc23288af19360efc410895d02e620f4116820f04e6286427e8aa8877f14fc0b68241077e136217cc8bd0bf622cc45c85f305f205b44f542f98be634ec45e85fb1166178445c8055009e0ddc1be882105f217ac4f7822c85f322f42fd88b305f234ec437861510ae13f4679879f12322e7459f883c9a7722f42fd856d116534e60ba88b29a6f020c11e4d3380aa0d1c6994d3584f608f2699c1cd04c934c60b98ad4943b287427d4d2f82e224ea696c08f125d34ae09b86b49a4f00441e34d25811a32a2690cb2b1181347603f8ca88bc317846934b2b86f60df45954c1f88b6129a5d9c66b165512be0a684ae8bc334940c48bb3117201540298c1f0a5e34842f0897b050e0af40c382488bc3185413d85e11a3a09a2694c003035d34964108d251a4f22f41a283470bf628924e8c02d13a1349654d88b895e30de41be8af09a470954165432d85e60cb2690c60f0cba327a68fc27b12053476073823c97670d1402a83471766073268dc66f08c218e268cc37d06f6)) (q (ReplayFast.packedGroup 6 0xa6c04c43af8c72340431b8813075e2132354c6a905d1241e4838ce4950b183c32f865094ef13ec2ec84f49493170425b84fa914f198430788a6944f115c2338ce4940f161c26b49f98cba18e24e9c4630695274628988e90a32227a289c51f0a26226a4e7c4b305e628545208587134f16541a54953821a093a4a8c46308a6338a48fc45f123d2516292851b113524ee231891f8b2a277a19fc2f3096614ac6468a1511ae2ed41d28453067d245e31c8d0108a63392487c45f08a23392460c5bb0a62179a0cbc19705a522ce10d88b2917b0a4c5a248b98a4a148444f48b58cba2eea459c52113b1121605c86550ca61214457c5bf00ad22ae1018186914f2b4c4eb489391461534418486f8102269a42bc5ff11b920f6462846110091dfe21e877e9043172c31b86390bae160c593842b0ca1200e4e788388f831f0467f47e391da199446e40ff81fe02ba3e1c4b302d213523e0c67d0cce239237fc2950dfd1e6632d8a988f27196c467477f8ae2277a396c21717a11c6e2dd84f48dd7118c4bf4569870a1e8c38f81290ad11346268881d0a0620aa268c51d0a0a22721dcc3b909a212d41a543b78bee0edc26b46e587221bac311876f119d06061d2833e802f005c0c04641802e3382313c017122d178600b8a268bbf005c56c4579802e177a2b9c0171491088600b82208557005c155434b802e0d2a278c01709e102e600b80b8843f005c10f44af802e274a111c0170445104600b890e87d3005c4a84057802e015a09dc01702750efe1d38ce2875f115c2c48ce286f7005c580834a800f14b400343798502343a0dac45308c63392003c4b3000d0196032806b03690dde29b852910510d4657e8531060e250457a842b19c90d1e25b861d19d50d1617f8996867f0fc447d432d8c22184c672405391e2236466688cd11420c1c029894107d210d42fc42f985e60f220e7c8cd08ca20420d2c49306a21252075c46508a6118c64d4055909623d430a85930c75014e2fb830707e225041f4842b1445005e02a88bd0822015445e80eb002e224c201832c802f015445e82f90a3e03ac19f867710de015445e8053002e180c2fd825511660efc3f140eb80aa22f402982f9039e1f8c0d28055117a03ac196c32d0bf622ca0e7c055117a073c00b40eb80aa22f400b80eb0fc6073e2fd83bf116503ae02a88bd05f2014c07588ab07e20696449851f039d03ae0528055117a014c00b83cb0bf6107c45981a50c060954075433f86ee0dec22d84a7080e100c3f1889300aa22f417c851f00a6073e00b86030bf6095445980eb985621ba02ac37706f60154457866f01d6229c2028c1e81d701544578c11002e150c6924055875e0be402a80eb1992224c0e78029002d073e00b854d082a2742075c8ab01d622ac0e7866f115e1f8c1bc837b0726229c02a82f9154621bc00b8c5911260ebc2d28509188e20f410b86c5100608361488a7683d3178416841cf86f20dec1c988a7002e31ac69241678ce231aa073c21d041a15cc2bc8b3080ab23043078d1880a72a8c02a82f90b96005c1a3833f188e014c42b861504f618ec11d816d0b35014e17c886f002e311c41e82170f3e24643ca898304b209b402984af1182183c64f865f115e04bc09a880305061f8a02acaa30f3e24643ca8983068a0cfc0b388a701ce07a402988c1193e197c318897908d1014e42b886f05f20154029863f039d07a642b82f910de1e544c1805500a6183c1c881cf857a299432088b481cf039c41e8277002d039e0e8827b0c2a01540298347047a0734073826882cf0be4437846508b6200c457812f0c4e059c30a827b0dc9059e401801705f201541a3885704de12bc1048217107a0a3c0b381cf03d1189e232880310de116c457812f05f2005c313885704de12bc10b8c47107912be25782ce8c4f189c3198465100621bc22d88af025e0be4372c6e5107a34cc10b827313f11b9600b816712b9069617c85070a2622d40d288b2895f0a5414d84af11811b464a285ce8d1f1a3c38d46419556005a196c01706f20ddc2a2832c8c5705b44c741a5802e14b457d837906ee0bcc0d28a3c875f0ebc45a4549811234c200bc017104112a618083ce875f005c41081830a6e2bea1bec28d1715099e10d82ca809f14843014017802e2a8c4374017868a01541a3833f002e0a5425788c10536339c30a804f04ca073414a8347068a0cfc25788c10536339c027861504ce014c3d380d486db036406a404f868e0d1419f829b04f6339a00bc04f117a094c17c821b0a42005c135814392ae0b2a00bc143009e22f412982f904360d141a3837706f60cfc1be83af0c2a1dfc46085490fc6257c08c81210262049c64d84610952005c31588a6802f013c45e82f90a42180c3cd86f90f3e1bc43e1836d080618ec44985710042173c0d081570b4a16a437280168c57013c2fe88bc8a93013c45e814305f2257c2a484070821152608c804f117a0ddc1bd84a908b610462fe88a6875f215c0a1804f117a094c17c821b0a4206241a2834706ee0dec19f860312be1e7c08c89190de20b2c3d4826f107a326c23084a90822224c5c587e3015a301c0af893a8287013c45e825305f2086c2908345068e0cfc45786030f3e24641d7814305a20b2c097826b1716326a0a1c04f115e0afc17c85cb068a0d1c19f8295095e) (ReplayFast.packedGroup 6 0x10f42238823139f00441e440bb817602cc69a8a19017a2c1412985fd1aaa08f41478d0f0bf6026414d8ba90e0a260c5ba88d5112e234c29589ce9a1f2164461883f16ea1db45ce4a199a6a02cc3ca879f1306246405e8a1899cf300c1e44a1984a60a0c11e8d4f04d60a3c0978d3f1a1d02ee05d887511c6020c41382530a1e180c1298ce6817702ec43e8a19010e307e2fe8870943302ec692887c895f17ec43b40bb895e02ec417808701662862191c23d050633ac0978810817712bc0438c1f095e136c05980bb050608f46a6828f0646205c41287f505362dd4238812f18fa253421e881d07920bcc651c5fb10510c8e28782531a9e04bc651832313b2083c4194ca384a6143c68c8840983f354c257c083095d2c5e13d823a895f02cc69a84af105e286614180bd047a204446c812f19d512be26d80b3050602f411e826b051e12bc4118a19100912be25788170fea209414d812f194512be26d850f04a6307c6ab8d4e817b027c030c0bf017a018425740bb813e02ea191cb75162e180a05dc997074a0c141f383c3078a10ac1918489021602ea6b1c2731a7d03ae0758804887f0dfc24b415388de10fa084c10902a60af26b0cb7506021ec43908d209abb26743ce40b3951602ca4a6c30112992486322829d0b562cc2059c9210166103446785ff1ab223b2059c0b3124223cc418887f11ca23e42878d5d119e021c11e826b04a60a0c14788131a3221326aec75f124302cc490887510f2357443e8401082a1034439886b10e2342466485ff10ee357e6538c349abb24846adc5fd10e2021c692c23f0bf605d443b49219a4a248420688c50bfe23746acc083130935460ba88dc9a4b248441380b311be238c129850f1a4a180a6a1c5fd11c5248605989211056350c4178401082a209440e847106020f3c4a587ad16ea34c404c4d438166248441585fd10460fd42058087104a207411e8471060225345ba89bb84f6205a490c0b312421804200840d1376350c69b8283051e201441f812f041e32ea4ddc415050634c404c829b137611c45ba87b10e42348469d8ca1825e32824ddcd3101320a6c1418415080235343e3888511aa225c403812f088e31f469b828f1082083c16787050e1a260c4ce829d0c8a125c2d589ba924302cc6a8828312420f2c6ac88cd1a8a021c0978ceb047935666a682531aaa020c11e828f04f6286420589130c06355e5548795041e260c6874d55850620146a78d53810e34d250cc2531192286441f4d4f92da2c5c3fc4921924223641fa88cc9243094c1418d311a9e2354403885b0a1e24826a8c0b3050617f4408812f1aa233ac69b4d5191b2353e04f8b409a9b09ac69b4d4b91c2342c5ad4d498b06351e22b834a961f18545874d45902210344024d4391b2103446142c38c8e0b0c2494d418c7618e42c586809a7b119c6714d3b901a34e618087fe99c309cc68c4019802a00641ea4c1f8c0617f428788c8920b162c29e84d2882f115c07741fd849e09940fe81868167241420b8c1f0bf621dc67080b31309307e20b8c1f104e094c69c86030a4a17f444c840b118934e620b825311ca34960418ce78f3e246411e828f04f634944214c1f8506105c60f883104a6339c30185250bfa228c20588ce99cf1e7c48c8813025e094c67380b3047a09ac1478d3f1099339e12582951a71307e20b8ce7050634ec6708091016608f413d8d3d104a307c40b4d3d81320a6c129896d0c0604bc29285fd1a721c144c189ff112e102c4614d3b882e339c141879f12321e544c18d3d016608f4135828f04f6343c3fc812f1a7634fe129820f05a534f63cf89190f2a260c12582951a621fe40978d3904a634ee4128b75102d34e60418b6f059934ce2fe88c4800b001411f4d3184f634da692cb9d10b909fe13f8b4497f70a7c5fd4d2188e20f3a490c29b0c0624845d447f9900e2dd43fc4d19841e2aa21d9c45308c60ecc5ee834a9a0b341431c4d0f90822dd44194d058c76164c3404cff8246124a61ccc8d0b1600443a04417882e24160c1824d01660a2a20bcc3911c621f447c8283102204bc20b8905129211c457b44179872238c43e8283102204bc47c882f082e23341fa8087047a2364675c26b10ca0a3c13d884b0132083c35e8b74882f0eb420b8ce7813e3386126824b030a020c11e823f000a09ec15e4c3994ea10346828c4118722a544384c399a0a10346208283185634142068c4118722ad44674c39882a130c20a8d05081a31042008c391186208c46588c7100a11c4683821b070a04bc624875d0df217542bd8ca9967e20fa61ccd05188210044a7c083047a09ec04c829b187202444a78c9f8bfe234a4a7c471129e27fa61cc23d04f608fc126824b030a0af4002c109000930ae42b88c4983f11c44a78b74982f0a6c5d48c118eda2dd25eec611187128060468a00978721cc12888249717021405f48c18cba2302035c58b00d52c162928cf2954f185c5824149829204f402b49d583822a9a2f3c58d0b0233921d0c61909061942035c4b30a4e32344ea85e70bd2279403583a093db05a44f64b2b91022f0a587c27f0c6d2bf62c4834a95f7183c60b4af585ea0f12578c5e700d617a222cc45919c9230656f858b191a0c2418e88c095b3015c05c8b1282a701340a94ad38aaa11b2560c99f05a52a6610d89c29527))) (q (q (ReplayFast.packedGroup 6 0x5ac11f80031a5606cc0db8177041235cc1674d2b8a862bfa597c27b1527024c41686310ab1265640a8a9b005202dc4248839108e2a3c4de8b428ff3111c03d829b026a2cbc54447a584f6026414d829104d604d45c787a504a21fd454d80b7101e265440647a5852209ec04c829b04d604d4166870513061fe413d8099053609ac1668709153a1b2c5c782910f4a2a6c05b880f1a5620323d2cb8f04f60a443fa8093041e2f9431880210f4a1822145c97b04f60a3c1488955026a35f403d84471526095412888bb10ca0264425882f18fa11bc6bd88f5051608dc610cc21017d35ce382870713061abc36b829d123a00c407241af998208840d74a93852209ec6be828f1ae62a4c667c44700f604d46674d7d8bfa20426bdc26f026a111c39782171a120b3c38287070e121c344c186d712221b2c4ce8a1101ca0ec41c1803105ba354c34f8015015135e61c2899a999f32dc597c05d02a71c344ce81350e5e054a10cc135165e08643658cce949702240a8405d8e121c34365899d00ba02c210ec21d0716292c168472f88ea31f20a9c49702a61c143838709130624443658b9b19b602c41d88b9105ba1cba6bbc903105d24ce13982d312660382397c3111aa616b61c787310e5e1d242d686aa9aeb083c3bb4d738bfa212a6b8c5fd11b135be2fe87ce94ff267c166495581661fa42fe87f11ada01d453f87d51536083401487ef0fa61f7c0978447151e1d6448883b114f20b843f5816d0a8631ac4aa84d894ff02cc2fe87f11ada01d46b287e914fe09ac148828f04f605443e987d7015a04bc650820f0c6618c423882cf0c121f9c383870d07fa24444ce87df14f21fac2238cfb8762125c54782e106fe33ec3f74a7f816617f43f88a7f1adb35943f48d6d0faa2a6c1068029196a1fbc3e987df04d60a3c09784471a121f5a6b6cd351aca1fa43da87dd047a09ac148828f02a21f4c3eb80ad025e111c1078c0f059e32ec382870d0fce32844c1899d07fa125c3ef838519860e043f7892114ea1fb2610c58b0a7e30826a4c2910cda35245df84671ad7164431e4d6984d60a3c1658d67841e1f5a6b2c29b0132356e13d8a7f1a6910c613d8cb90c6e18e46808431160e0d2a6abc5fd0fe135562ca863a93fb18544fe4d538c8a354c3234bed8c2a0a045f644458c7234045808468870711141c184969aa711d45e94d4788ce351a6a4c66d191618e46a486369aa3119c2cc863a9a9f11bc32342c388de0b0a6a6c15f097d34ee0ba8a3c9a6716446564d2b842e2d6a503c4b5140d30c61d38c309a4b14b426a490d8a662432690cd2117df0e941c98997022a12242298bef18753486641860a8efb14542bd83850ef9343e3ff8c59100d2436259890c99ff11d467f4d09842e34165478ce7933e0b3a66dc37506e6192220bc281082d32de097827305991dbe3b78d04995b160c1a540d584ca03541344c4b81ee2ea2087cbd30c89035608780d48c4b020c3124bed8c72340431b84570b061c8a50cc66d14312b560b88ad49587016c352405d80ba125a55bc45313a52a0e10d8a831891286629d857293c714ac25989ee9313083c13982ca8247048c695494f9a821a3e2fa899085bf1a3c16f45d1922623c428888a0882f034420b44f9899a18da1e2c59d077f05dc27c40bf94722332059c0bf06d202ca05dc011078902ce05f80bb10fe02cc41883bf065223e21dfc087047a09ac47282530506204c09788b311ee253c27e85250a1e146c45188f311da2fb425982f30ba216041df83c4929f094c1358aa9041e0a3c42640bf958602cc05d88cf129e02fc6388ab4817f02ec4678283010602ec4728813088e21fc097894f0166182c47980bf017a024446d8989156e228a4c4c30107a629142ff875711da2a3c66d860a929f02ec3af48ad8dc21e6a2efc5fd089902ee54580ba89bf17ec47342318a5a05bc4f140c182be08c205dc0c110ea209c05d80b30c12182c65b8283065220244628d3110ba137c638885689bf09bc14d821b09fa1f2445688df0b4a299431087b30f5e246437186f9059e174c095811d06a6177c1878541071a237439784df02f61aaa2efc8df0b4a226418285df1312234235ec4b50add04261258249012205dc62540c1817602cc304860b050619b41948d310212329c43886bd0a6a1504060887910ee1d9443946bd9a1231c454a4329810e303c6734109817602cc304866d0506182c69880990536253c29a85410182042423889ff0f661ec448c899d065204bc13782cf1316208c10d8cac86532034687880e82131af441240c18c16027c2ef824b06520424060494f817602cc69880990536182433682831a4231c450c894f08e227fc3d8899d1a4a0a0c5c18804929f253c4614d2185360c142ef8c650d7a11c44ff87b10e4226746908d25825e262c24a8cad070a2252690cd3b1a411af614d88d511ae201c532821b025e09bc35e4d09860a34242ef887298971dac1808c4a9a1f1d944054af784362d6a2efc09f0bbd1bae42088391992212205dc0bb11c634cc043823f0bf6354205dc0bb1ab621f2191c4530dd502ee05980bb105e286446c8af7010e0c8a57bca1911b211c44668283102204bc57b4a19810602f221cc439075502ee04180ba902f167432440bb816602ec05e882508e234d41418817047e1fd414d812f18fa) (ReplayFast.packedGroup 6 0x27f630a8a68934f19bc61a49938cde09ac610899301321dec13684611a362d3c31e861313331654674499384d618544fe8b98900718fc33786931332264c04c8cbd1006118468d8b4f0c7a184c4d34c21999e2704529c6110c260d2a4c9c61513fa18dc31c8d010b0e11445da899319352666148827b013232f4401c80f15ee203215ec42901d219bc0d382bd14a6308404c829b133209ac13688029333226c4cc897a964f16441a54803900620e43088613199e0d2a4ccc66f05220a3c3ff8839024e01ec107816505921c2454e860709fa2662529c0e9034e172c3378c210132294c137826d04d633442308d1b0c7a33e43098b2694a719bc6108099053617fc4bd8291051e202c422812717be083c52942bd857a130a57ecafd10710af621481a705793346135877b199e33445e7c639179e18da668c6110c26326a667c45f0b3218f265ecbdf14a22b1a15ec0211a0e17fc474821b16f61c246b282d11942049c13582bc9943086c62acb7f0595308630a827b0c6e18e46808c1b8b062ce6228834a8d272ce43494bcf8b12114464d4b998c6e18e4680858708a2326c1398ce894d32c5c13d84f893fb11844fe442981d219bc534842897132e243924b9191520dc41ba837316c12dfe5bd870894c3055c5304b7b8d962a745bd4b399a2a3102276cb3909da2e4a4c9cbdf14a2258215eccbd0479069e49a8255034e094441780e9075a0af447a872f017d0af612a8251105e0af411f816d14710af612a8251105e18fc1d682bf057a0954128882f188e212c10b8183011223c44088127058633440b680be85870a6c1378992857b0924660816b162e0af40fc8d288473064c11c41a781d219bc1618a9b18d62bfc0748acd081e130c49a80a501d219bc48082c318d6305430384fd136205dc0d38b1701322dfc5c0c5ff11cd2dfe14d8c550602327a161c0e9126a09443378559105a24d412880e9057e2b34207866f12022f0c30380a505862cee2ff83768587207441582c316fe26c2161c24b049202440bb82c28e5f05b43974a93945233944cac45f0c690e260aa845f08a2339451483888e5f19cc3974955842e25ca49ac5ad0bfa24866ac80e9075a02fc3e4c41315991e96139812b042a0b3a397c58b082227aa2d6cd5701d216b43378c6b16a916b6074842988521fb433789a316a910a607484290b5a1fba214c0e90cde24043f38acd081e1f7c180860709fa1cbc126809107a61d1c37184288e5f169426d81771702075238cc67914bd16b633c8c3516a910a618085a50a121372161c5a50a12075618083d31836138a0c9c16b105d054e0b587f481d3000c4bd863f057e02cc148880901d2209c0a981930e32350a0c9c29b04f621720a9c26b0fd209544718a9b11c2054c10b8bce82a70a3c42140e98006350c00182bf0c7e02cc3f483ad04a225544bd828f1086083c1358189052220240a88a0d00f61f22001c00312aa03a4214815303aa064c1618b9900050b0e2fe82c301d2221a161c5fd0852255400180e902a607546678219905e311c42541d5826a057c1d6825519a222ec4178c47047e08ec4258075052235f42238c7d08de35ec61088f482a710a407489550c7e0afc0598b6b02a6064e14782910bfa212c6678d7c82a7000c4aa80e908520afc31f80b316d6057c120807502a6111c2fe888682a7086409a8d6f03261cbc0a980b105e2218436386c90d96075410d898312221d6c66d82c30762125c24985fd05ba2e442d6884b11ea248417388f10b1e23aa214c2bf0c7e02cc0748d56832326f462440e981d224d44aa800302be0afc31f80b3032208ec1488151075a08ec3d28ca108de02641b9823f00ea04d422389e1132a35ec2148a9b001e2bfc63585430c5e1362214c3ad1525064607489350132255415f863f01660eb46b687d5011200a454d87d30fbe1fbc137812f088e342462387d681d324d40c8842912aa000c0af82bf0c7e02cc1d6823b047e09ac03a82f10432054c21e80ad01d20542214c2bf0c7e02cc3ee87b5032224d404c89550006057c1d6823b047e278413582911ad201d43eb87d302a21c143838165025e111c056898308521b5c3f5863101ca30d401880331aa61fba0c8c93512aa000c0af82bf0c7e02cc1d68251032235b411d807513c209ac14887d70fa605440b2812f088e02b43f58cbb059e18c431987e70e0e1c3459d8911133a33ec3ef4935926a000a4aac9550005334658b809896d7094412987f092ab0a6c04c893582be2c5a443c0891021064e10c819302a62182001c63f057e0eb400146c38e121b2c54e8be4802b0054361443f8dae1b22145c0210a4a068a0d9c43f0bd9000e0598955000606cc14580d9024e05446b2888704a2209c54d8c47016e238442188df042e09cc4c94887910e1c6662380b71536210c46f88e104e6085c38c41eb83d60d9c58482011269221e413807b024e2cbc139820f0f930b2438486cb14d622644bd827b10ba049c413820f04e60b2438386d70e0a260c3e488870126191421e86311266046c0728607019600c4019854717a62382597cb3f10850a2e001828a8ff3119c6aa428b90120a445b541b799a20b420d9cd4300072554059813512f609ac148828f04f60544145809905361e9403d844718fa0dcc23787f904a226546bd8b2f153602dc3e6888b11de)) (q (ReplayFast.packedGroup 6 0x28841078a4310861fdc60b8840948719b4304828f12e20eec11e4191943a290c412882d104e11c45ba81350321290e50e8779146f0d640108251141a28dc361c6c305a128de10d8d0b11ae305c4074a2184a22dfc1684a1d86be1de24b8c28f16691de605289e112e210643bc49ed857a23123bcc3bf0ef20af446188c51ac223221dfc9ab057a208c46188c504a20efa4f0c2bd11291dde1078bb70eed26ae15e88ca92e319bc4b882bd1046231c010851d1356290c14884610c22184c31e85910e4526ae4118251118e2014093826f110e32a24b8c66f091a356c05282bd1046231c46582511a0e086c0108971100a20f45218291015a18f4308861302321c8c1688599047220fa4b8c25104de32821dfc471026a2a0a0ccc9251195055e0b08157033213f41df85d092c3069c49acc5b1199221e0b288869267212c0938d2f10212486284850b1039242e010821b034122ce0108b7a8117022c07a431780421b2c38f8c5f13560c5a443c20f153d1eae5bf89608f03086c3d18a9110c11d4624a8c0906311a8e1f98bee89eb12d467b4459889e116213fc61504fd02160428c6688ef19cc5dd444b8966149c0f38740878317d417e83c08873187c1a543118b222efa11cc57b02ca1c1c384870b0ece2a7437c84bf03460c442ea421d843a08e42258439119a0da441744398872112e11c821d0c7e1f943f887d518d21f7c54d835f0fde02dc3f48ccf0fda33243f34443811e28243f54239843a18fc15f823908862334043823f089602cc22d89ce889718fc20380b2888708e421cc63f082f0afc194c7c901650ac62068328847308743f287f104721fb453a87ef04360ac41f9808f181e3212158c35f0fd21f9c0478cb1047908e61af87e904721fbc3368d49136e1f4c3f3812f011e08f41478d67197508e61af87e9043608e430584170fce0ac466487eb0a821f7a20bca010fa604bc16187d907ef023c69a42b19aca1f9c51087af0dc62e1c58c423987e610243f38cc90fbd07862868501113506de07d8071002904ee2fe803a824b1d443518022821f022411c403b857a2acc40881a7007503de5a188f0807724d415e803b105e03bc623884b042e049c03d827305a21c144c18b43155a23c2077c29b012f347c04c403d82ea2caa01dc5fd03c203a415e893504a2086c05283ad01ee00ec01e809710220a4423080ad023204ec16881850e0a1c244c186cb153a191c322846b0b3a03bc4508a6b12162cb2077c30707ee287204bc2bd03c203dc01d803d013203a449a825104362a2465e87050e1222844c18a9d060e0fdc323864508d6167451b83e509fa14ac2fb88eb09f605dc0cd815f02ca2784425403d813222343e780e9126a094410d80a5075a236401e881108c202b408c813b05a2061438289830c8a167451c84b309f6326c27a403d926a094410d8127151209bc03d81b70e0a1c1c384809713061b5c48886cb0c8e19140928477021e2f4c1d8835501c900ee07b82bd089609ec30a80f7057a078407488d90f020acc158805700b2110c4088461027618ec01d803d1102022420b403d83a2185413d863b0b960eb404480f501de00f421c8bdd0b35110e49a888d0f9e094410d812700f60b440db87050e0e1c2404b898312221b2c5ef88a1147214ac22182e1021e0ec23c0c2bd0c2a03dc1d68cb9087217e425980be81ef078407482bd126a094410d80a5075a23c407b809914ca2d6c3d9826f123220441688461023202b2134c00f048103de13d8615057a23c428581e101d2086c07b881108c218ec2b88620807720444258887007503de49a82510436049c07b82d083c30a6c04c81e1057a09a42fe844b84f628e4259817512e209041d488810f0109a62fe81e10c2a0eb414a8cb9087217e425982bd1471078614d8099052a09ec65c80c501d20af40f085fd0c2a24d4128821b11e2169428582691022049c225807b0c7610f422f845112663394586884a8897086c2b885970b9e212c3c8827312322582134c61508c2187c3fc8b4f19c9078615e85fd1471077613780e282570fe456640e3888e04bc68240df84f61854095803101be01d4120815f042207742b881b90c7609a421e80c501c5037e30a80e501be10f4062863b04d215c40f0444389661eaa087c4430896043a2d6c52d13d9087649085ac826f04dc10e48218c1e20821a8c3f106a11b960098ac28c83094c45941ab8aea06aa099c6750c81044e30786e4800b044c002405d82660172410c65d1041333e1f98d20871319cc1c44bed86f22fb2149c2931aa132fe2598d2493f3183c4fc47c38a5a1f0a2e8c1890ba1247e32f891e8dcb1b940404c9b8a560c224f6c4b313d930863f885210fa929a6093807b01550af615e8a6901d22e663378c6a94d30af4074866f0bfe2e644738a69124a23a25ccc0e90cde305415e4a698bfe03a433782bd034e24043e482bf0c0e311c5348845193a02641368b5a961f164c5874a69997e2c5a521c2911a351a4e2b084b8857b03a453489a714d20af40d380e90cde290c04c882d0c7e264c3498b991055290e30a827b148618dc68084510b0e2bba5cccb5b042e20541478c2094d30af458f49819686260427f42bd857a2b3c07444298b36159406a42bd885203a40d382bd100719bc31f8993134e1a4c401889d113e086c5ad80990c0e) (ReplayFast.packedGroup 6 0x87415f82511786209c147813519e2205465d8157842e20b2095c12b00aa27b410e825104d609ec04c8003057a230a095c2bd104502ee20489ac80bf10243044055959e000201dcaf717622d6a000c97b043a02ec450803b11c600041e588bb04d609ec432828f0522026442588110256055c02a8cb70e0a16c40cc87090d961c3409a8021041e29ac02f8ad100ee00520ccc0c71925005600a81bb04b9055e1288054825702ec01d80e91199015662d882e807700041e580bb00aa0e2447a813b00750436010831680ab02ec00083cb0076015408680bb0522204413d80991142087409d8cbd11ea1cbc417410d817603de10e825112c220ba02ac001192e04aa01dc8cd199a3252001c29b09a100060cc810d0132015431f80bb11b20afc00088e30006305c4668811039e0a44046894e8003015405d80f7071223d401d88cd08b60004425859702e62d1412083d9077a0f02000c0bb01ee0e2447a803b119a066408680990536228410e826d042e0b2c3848a9d000220440468903105e315c1204001817603dc086809904da00046bb40f7843a02ec1488811024e0a3c425826b0332043404c829b00aa0c24166870513060004417872f11ea2f0407b4001821a026414d80bb043a049c0cc82cd0e0a260c322859d0e122a7436580551142236418487cf111a00841078bdf02ae318405888cd012a01d422d80010dce067c47a868f08ed067e5a18a110a4629820ccc0550176087412881a7105e18ac4664191842e0b0a086c95b00ab015462d812a80ab087405d819111c604d4052841f0c7e04ac1d688a1105e008412888eb11b20afc675805501320a6c60b83171022073c425808d0edd015605d882f0322238c10e813511b233ac450812b08e2066447a80a5083e23ac28e802104a204340cf884b00aa164c0da834708e223ac450882f0a3a0084478855106021a543a8859d06fe17ac58682b3043d067e1078165152d043630a80bb105e087409a88d919d62284238819911ea008412880a5052a32e4086824f011e05dc1208c3102be28a40cf863b0dde10f45b44199843a04d405d882f04a222846178c49150601d43b1886504821bc462b4191817604ac450821d105e23ac22d819101320a6c0cc8673071209ac010825112e20a444258811024e1dda0ccc19101320a6c05d812b11d62284417851d043a0084128830911b223d42a9821b130223c40cc87a912660b420ccc7050e12260c54e8645078a06820c8c6150c7e02ec095845b11d62284417851d0612236413d83890c7627d447a85530ae2086c0c888f109e6023c2fb8d270481064627f85a5136904ae05d80be81d7234446a82f10eda2992073c27b1a6a0eec31c40bb8176316c05d821d01ce2e64635816d0cda2c5c04c82bd118a232c07588c9197e2df4317826881d708344028135057e0b0c6238caa81cf02ec6b2821d0c7e0afc075812b15360d7c0c882bd118e1f1444188c5119604d407388c9182a14dc11a83e909de1ada073c515070a16945a187b10f5e267437c8c491426039c2e94191857e09dc69a82bd118e2314465883f01121454655857b100a09cc5fb412b8176087405289e10832183464c89ab0076230c4648cc9118903ae05d8d650cde240460a89e1057a230c46388c91302066205dc191017603ac15e812b104503ae0c880bb01d604ae31f812b07e62fbc638830481d702ec61b821d032202ec09582511aca18fc1af8d5b013203ac46588c50436148c1c28781026a07a417f85a518822322075c251027632f4559880e817702ec0c8812b0c7e0af441180eb0cda26da075c3a507e6321c4db86a3068a153a05dc0bb0cda06444db83870176359410e89e101d602644f080210cda094415e88c7118a147409a82e5062e20fc4b88cdd085e18443918467100a2ea438486cb126e317a18bc26d0eed0b96135828f110e20fa075c66d0c2a09ec31b85830c72337415e802104a2231c4628bed107e03ac09a82730eed02ee10e81911aca0e1c05d80991a0e094431f82e507e6280418b8899113e1ffc625889d07e60e94351860b136e0d1627385f90c462fc218bc3f3140228341d2825100420efc470880f04de2ea4630870901220d1418b43bf80420fcc5008a0d04a2086c36140bb85ca0fcc1d28b17011e02ea172cd0706be26ac01082510276086c46387c5110623144308135070a0f843858a97150607a417284bd0df211d42378a1f17a50e1e095819086bf225409d889e8323359410e819107ee026461b838706be209c09a877886bf0af41af8822870f30dc2d58251077e205c4018387112d205e46b88e1182e0d6440748038b5628dc1dfc3bf13c116ae4d3825110060d7c184863f135631044c98af711910fde2d582bd07ee208a3bcc825104e11c440e83090c7e20b46328c490a5212cc27987571306205a2d5c61504f616ac63789e08b5728642d58c6f077d16ae128866f148e200c31c8d010c6e11442c387228323359410e8d5b03220262268cc8116e906463bc8191103a225c128835f1132305c1ac87fe870f086c1af889918462dd20c8c779143a06443368a211052207c3dc881b104a209c09a847116ea31f43d987b1087a2464390899d12e212540d28815070e09b4167820b14ea20ac26883010d2a2b9c1ea85ab171928861ac8021141a0944336860709fa))))) (q (q (q (q (ReplayFast.packedGroup 6 0x20bc1248c1300f61f3c44688bb02ee092c048803b072223645898ad902d6016411f86b500121d540cb88f5062e1d5c3b187590d361b6c48880a901ca24741d8869f06261abc0ed8a5c862f111c03d803b13162a3c23c869f084e0e64054419784420c5c0cb874c86a30dec471865f06a21952222c23b087e064a087c291021e10fe32d83e8807b25f401e412b8a16145c47889e311d500f601e812a88733294605854d083100f62fe803c87ef10cc2fc43e98ca618e458883c59a020f1431b43e18522194c58e8d010c6e115c1e2c55f069509f613d8444840315ac10085c4807b00ec1c883cb052a0eb4052827d068a22ec10c83c50cbe238c09a8bd10e0e1c2438686f50d9626741c1897714d202ac568881100ea0a4465a8241105e00f40af878301320a5c14c86e507c218ec2b881e310962d1405f43e18f9e223421e8a2715a6124a01ec13504b200f21e2c27d014a0a541e5803b07220d1410c8655078a238c24089c4878b00ec1c88653078a20440938bd1133e0a921ecc3ad123e02fa1e2c291163a18dc2af8a26877b04d403d8a69073310fc1df4293851e270213ec03b07220f2c14a80a50496024413e834511e909f601d839107960eb4052865d04fa0a4c32a881108d60e621ddc5f908660eaa1ccc12700f62a021c4c29117790dee50281f311c504ae14a803b014a0e440958d71068b196c1258aed0ca90a4e148829284fb19743298655068a182430384990bae18d2095c12b052a0a5c2fe827c8527197464589f90ca62c441dd427d80760e44502827d03e608644718bd10e121b2c149432d817e0a440c842bd8a2e05940cd42a58caa11ac249898b087a2c744084293849602445598a69102109f601d8391140a0afc05281f311c622ec44687cf11ea04d432e89dd090a195432988f100b2013424185b9145218dc4ef8291051e10f4408884b00f600e44178acb012229a436386c90dae24740fec16102f21aba0f9c65b0659065e32e85dd0ca504ae04c819704fa183c14a827b06f6196c09581351a8504ae307829504f60dec32d8903052617f401ec29519720314307803b043220bc5e88a4f0e0e228436b803d102201ec1df403d84322f4438586f90e121b2c14a827b04ca06e401e8075048224bc0af8175109604ac2bd88ea807b0a5413d861f105e22ec3e782bd071202ac152809103e607f4044803d125e23ac425851712a90a4e4718641104d09f630782950cbe09ec68086370c7209942b28b38832f0a541cc860f077a218c13d890306f6196c4168cb9018a238409a88f504fa203c03d8197077d09f613d8293087223d4416827d1092083c0c88d1313b10efe22380e0832f1b6436b86cb12de1c1c05881970c050a4e47a882d05261fe44248d1315790dee13286531a0218e42b5837a877b026430782950cba09ec4fc8d010c6e2c0465643bb8b720d2a1ccc60f0cbe280c46b885b04f6340431b8c1b13f10e2607c8d10862322a418843878cf230d455a421f843e17b21afc665120100e6589818919ca23d40c98221073200e4012823f149601b21a8c48101450d1e33486550ca6120445743458492092c32a86530c0e1824101811509d61064243854706921712196c24b0caa0c861ef8608862f2b640b58cca862322143e389b285cb186c329870104c90b46426884b0352205215ecbab14a22f32159c58b0c6d09de30a827b0c6d08d6309845108ed08762c685810695069e000803b0899067e188863c80a717ec000403b8bfa0002001c20f105d00064bd821d014a000401d819f0006069c179826b05222044029858b0a7a136450a8237096a06d456b41a785e6116c20181a711f60e9c4408aa0800700ec00180f79566204206fc0c508d61c0a001c03b11d609dc01d819f000634b44254003857a00ec471821d024e067c1d6800104e6037c07b8003120620bc10782d30e1a267411a843d12ca0b4211ac2b3046a18ea001c03b11c6067c1d68001043a09ec04c800305a33334161c08f15e9037e13985cb043a049c0cf803b11762234000830f07e2236423880f7182e026413d8903105e083c0b282d30e0a1c1c38689830dae1bd44ce80df092a32440d28493071e10f439881e90e9215c40ef855b0c850af60cf803b0c7e0afc34082bd10960a3c5998463036a0cb466b42bd84e625ec029c03b11c623d431f82d104320874093819f075a0004187827b057a0264161805285a300ec1688b3f10950b4601d819f00020fc446c8219043a049c139897b057b00ec432827b059e304404c42b3856628a210cc21b042e0862159c3a717e109de000819f0806116c0478c66846b17d4515832c83d3185413d863a833f000401d88cd027623d40f4853d0b16067a0f4c03b017d073e1a888f0834f100c2fb84b508b223ea0d0c08f15a903de01d80f6833f05d45b6419181122f52095cbd11392077a075c66d1641015631489c6807725ec000803b07fa2fe4075827b01320a6c15f8055043a02941488151141a0a3c000803b07fa09ac30586090a8e14d4318809318760c841c9846b02560944387412b902a1fd44168191105503ae02a821d04f60264000803b07fa09ac41382510c16151c29a8d4b11bd00ee000821d014a00a40cf80010256102402a826b043a09ec147860b1aca02642a38535102e00ec075800311bd067e09580550002) (ReplayFast.packedGroup 6 0xd5405f80910b16092c31b82b5051e026442580cb13aa0972001c3ad11ea098c47a800301f600ec07b810f0722238c15f80d9014a054431b81c317ae195432882b50172167404c81d719ca0a3c216884b0bf2083c41789270971070e21589e7090d03ee01d83ad17fe02fa001c8f5007603dc087839111c6111c45d807b024e00f41e5848500b2000c16487050e0e1c242d886d712221b2c1df80e5076229a406280fb00e20d5404d86bf0d4e00dc00a8099056a32e2001c03b01ee03641c888f503860eb400181d304c7162c05f41d3807603dc08783910caa0ad404c86510b3a2f5c10480d90386121402c88e3088e223445d87cf057e02940a8807b024e0eb431b81d719ca108c1d48263012229a41de86c914b2031c36b891101ca0ec41aa81d284c70f9c1f6831308420c942f841d784120164223888d11761f3c03d8127069a0d6c1b3806d003602c43648a590dae0efc072811b0196074e147884b0416075c0e986dd1365000e104803b01ee043c1c888f5090a0afc06c80a5075a120c51484690c6e0d0c584864f051e00e4001884a838718e44ef8a290752120c21d865504c6286a087c5fd038600ec07b839101b20eb418b810f08be114467283ab17b9043e01e80f7024e043c01d83910386172c31c89df064e19442e083d904320b2438486cb14d202441478c430b3620bc2598bdf114214ac5c24327864e277a18bc47d0ca21704487847d0ca2170450282b505760f644968ce482fb06ec0be86b28387223445d87cf01ee043c03d8127007a0c5c15a80b901320164196843d08be1144672855504320b2438287070b621b5c488811b01a203941d880c901960d54484825d038626ca196c317057200ec08783910b96277c1938b4d0ca10c9e1d6847b110202fa18bc31711b200ec07b839100f6049c32a846b12ea2a0218bc03b01ee043c1c885cb00f6049c01e83ad08fa281432882b90b8a157c2b38635087a08641648707017e05d44888a6e821f17f408742c181720d1a087c8f5046a03dc06c803b07220b041d68a93021e02fa11ac3ad046a02fa160c2c1064e11f45028bd705762a4c2288316864f2c2c15a8906862f0ea423e892a86270fb41938304858f160c3b042c18b22265213ec2c914a22f7a07bc2c10cb609f412a80f6858309f412a8251007602941c880f70352302c3fa8389163a0f84148846708ae0aec31b834b078a158432885f907ae121a13ec03d04fa0b0450683131022196c01d803d101228341898811057e02940a88391075a0b1c303880f059a1c2c38686f9133a0cb413d8b8f062e1fd40498a4f087a1ffc249853508d6127a18bc80908720f2c18b432d901e202431c8d01087a11a4547842b0ffe14d424f43179a1e31ac3be880a8627248c4b642c798ea181c3fa8c3502ba202c3ff80210eee2e3c41042c18bfa0b02162cbb5144a160c47442c184fa0eb4160865b06590b06148803b07222c7431b8d0107d210f422b82bb06960f142c185890ac219442fc846b090e0f5c30488e311ea212c09a89a10e5909f601d8391007a197c1c485fd102209f440782c1042e2b34303840f09fa1ffc16287f500423152162cb9917050b0632f8b8f0fee340c5e7427d8076197c1c48c351705096e2fd880a83e714bc63b41b78496093415c818682bb151c63b414394fe2a3a087c4b51965016e10d8521028500f602d803b007a06dc0f9405b80b60f2c01d803d075a0294087815d04a220c401485ff11da2e6420c8c7282bb09f412d81f30076043c01e829512f618cc0ae844711ca092c30486070492024420784fd02ee29a445186cd0bfe2ac44768c6b17fe20c448588f684fb07cc087803b007a0a543cc866d195e25ec147884d0e5a092c38480910d9629a212dc03b072218dc31a843d02bb07cc03d81270076043c01e888f117e1f4414a827b051e219c426829704960924048817714d21b2452c86d701a2039412d80310bfe2474476815d18d6058441841f3807a00ec559881283b70a4431b41b784de356c433405b80b606dc316862f075a0afc052810f0cde076c06c81511ab6240c04941db8076016c01e81b70c5e25e440941b780b600f401d88db057e043c3cc866f0cda32bc0db863112f506de6ad8391075a029431d8291102605440498c5902d6228c11f8385001e266c476854309b1043e01e803b0ebd0386148863a81a3049c03d80e080b700f401d810f11ca016c1288255106223e454d820d0c0e31ac47b8813112635e4476405b807600f41c8829511b617f447c86090c0e092c1ed82490bf213a402d84c10d25016e01e803b11b60e441d68295021e034443381b70bfa23e430483fd1146181c14b88e5026a22fc31b8635052210f4409807b00b61cfc3b18a79151e334a0dbc26b04da09bc1d7405b80f61a6c02d80b0821f00f401d88db12021d7a02dc07b024e1a6c36d8a6901c2039402d81b681a332e413d827d01a2340431b8b0719c500f601d80a5007a09441c882c505820b1c12a8295021e111413d828f01320b4414b8299032e07cc1a241978496024401d8391057e029440888bb111a1f3c417807b1556304c4788351091a111c0a8819703b6197447a83130eae1d8c522869b0db60f4c05480e5060200c434f4313888e262c47e849708d62bac32c85550b89076e15286550eae11ac4b34197888e)) (q (ReplayFast.packedGroup 6 0x239401288f70312008c1068812804704d401e82cd0e1a26741c187090d961c1c48886d70e0a00ec001888f117e01ec22383bf01ca262c0588101026e2a3c1d8842700461a7c35086a70e2a1d2401b82eb0aee06f42d186b8805f000c01d802511ee00c4418821b005e23e401e80a504ce1c2401c8055114500e629188b28063000c01d88f917322ad2017c003007623e4246879912010096001803b11f200bc01283ad014a19b430386090a8e1062017c03b000623e401788310cda00ec001802511ca04d401e8b21186a228c476802106ae1ddc4098bd9109900be01d8003153623e2012c00300760e1a00ac4350915001e219848a80070eb40528003000e094401280150062199459d8606802b000c01280a5007606a400a40258006001c05281a904a203dc1af8827004a20b40178b47103a0e144cd8377194900be00180a5000e06a4128802506be0eb40db865b093e0f7c60540258352198c2ac4007804a001c00183ad014a00bc018c65b0c1231fc303402f8006001c012803b075a02941c8834508720aec01840078006196c07b8025000600ec01c81f3016e2d1c0038447007a049c03d8607072200bc44f881d043600ac52a846b09d6194201cc0f700f6049c01e805d007206dc0488a7b0d961c24166403981ee009401c80030076196c06c83ad0c1231ac1c8849f09060f5c6138693097218d41a1846880bb000c01c8025007603dc02e800707fa2de430485ff0fc50176012800300761e6463588568073000c33189250c12181c0db853b07be0f6c5eb84b9184d00be2238127007a050c03d8127007a20b453883570d9623a438484b30a520b244f7820f1091001e44c8827000e2382015c9a1059900960018665007603dc03d8127007a1824303840f004a305438c852907222bfc015881d1136086c1648a550e1205dc2758a9d150a128c15e847b13be20e42cc8afc805703dc0018665004a305438c86070a522bfc58f8007824e00f400340258076000c332860709fa1824207835f01ee0294012802b07220d1415d802f0063028c0db402f9732311c57f84c30bfe01ec093803d057e327447382c914aa0c04382817712521382015c02500060d7c01d80f700f6049c05288d707220d1401581b7104a091410d8a5480572e6464f4025800619941af803b014a249400ac1b7072215741a24007843609f2001c5fd000603dc03d8127007a00ec1d680a51176001c128882f004a238c223865d188e23d416882191a120b3c45087050e0e1c2438685b10dae2444365899d01a203941d8898b092e031407e842700620b84235837f005e0ad405c80990056032400a83cb08360cd42ec832e802b005423c8125015100be093803d059e1c2c01d839101b232e41248659013205dc2ce819703761aca012c65f0005001e03d812701b200f401d83ad057e029416687070e121c3436b89110cba1b2c4ce88f50cbe05444718a690162262c47f844700ba0efc1c8809100e2006c23580e5151e125c1d8802f11420dfc17080071886009405c806d045e278c05f4025849e196411384eb0661001e47a837f059a1c1c36b80e5005e006c3848a9d0e0a16c444687cf057e23c40038189004a0ad405c809900da08bc0e8868b02f2337c0ac825c804b093c32c8205030d001e44687cf105e008c62386a113f6093442587150d0e02640bb82eb02c61aba001c00304aa09444178c1301ee00f415f800711c600940c18aab19820ad405c8099007223d4623821903ba228429c816b036100e62dd8533044201942f7402581ee000c12a800711c6111c128882f024e00f401d83ad057e02941c88c4705a2009447a849f042e11ac6738492804b00942c58a38804b20bc47888e301b20eb4052863500720aec05c822101f619442ce892711d6043c45080250a06331c46c873706023092087c39d0a9500964178421060a0fac0c98245004a06ba01cc5cb18262c4412586550ca604542dc80570072121a003c00304aa0944417803b057e0294087812b03060e444d8882f030605f448789df188e2aac05c8c43182611f45428193000e06c42cd84e5072e17e41ed84a682fb170425b8bdd149219441f18a768257000c12a810f04a220bc609803b075a0e440958b4d0ca211f423d88810d2632ca095c00304aa0294128882f091a03dc087803b072204ac05c8059056a026462382d111ea0864478888d11761f3c03d83ad0c6a10f422f845119ca15540be83b105c202fc208816d09ad05f603d8127007a1cfc39e86db01a2039408d80c9019600cc4d989090b4e05f2095c3510495043e001825504a220bc01d8391058208d41cf8229145233f454940038bfa000a07dc64f08562c242344003857e03dc06c80a5021e054403d8127007a00ec1d688e3088e0e4400185cb059a1c1c384870b0e1a1b5c36586f9133a039453480b1151e262c24b802f04320a94048801b114211ac1bf80b90ca2127c036859d188620bc117828f02561b42001c03b01ee043c1c888e3088e01ec093803d075a23d400189dd0b760ae4328846b01f60824164870712220ec41708c8d017d03ee2dd84470bc2228461c88eb198e0d5c39d882f0eb614cc6448490800723d401d80f7021e0e444718447111a22ec3e7807b024e00f41d6800305921c1438387090b621b5c48886cb077e03941d88a6900e2) (ReplayFast.packedGroup 6 0x11ce1f8838888df2a8c43a87e90006316c4624377956e2fc2185c8270a1e1dd417983b081bb184418583770add00b601682e501b90a06140895888cf0c941ad84598ca62bc405c406b864a01ac1ec42a985560b54154814888ab161c4ef406d810e01b2225c3f3190e320c4cb4445849602440578b290d8d07de16b81f7020e019c02b43e587e20f9207fc27b01fd0cb61ad818306590b0626d82c084c7136c131420189b60802017ca5f005d089e113802e887f136c4e340f981f200ba0acc159005d10ee38d802e8873136c5a6431389b60c4a032c4db00c906de26d81b6858f0b1c0174433946a00ba216c44b005d109e26d86928843310c017441b993200ba208c5ad005d0ffe69d802e87db243401743e989b617421d9c3b3005d08c6118802e87cf310401743e3987200ba1f0cbdd005d0f764b4802e80d701ac017433f867e00ba1edca75005d0f66460802e87af1f0c01743d187fe00ba1e2c6b7005d0f062c7802e83f7136c0fd42af89b60aba1dfcb65005d0ef64f8802e87731d0401743b1991a00ba1d7cc15005d0eae56f802e81e303c4017439d969600ba1ccc4db12250e5e51e802e8713276c0174185830a00ba183c307005d0e1e2de802e870713ac017437b8b8200ba1bbc5b7005d060e0c1802e86cf136c2a7435f8a5200ba1adc533005d0d5e296802e86ab14dc017435189b615421a3c535005d0d16295802e868314c4017433589b61712198c4fb005d0cb627b802e864f13cc01743258b7600ba18bc4db09710c2e25b802e860b12cc01742ef89b60c2a175c4db0b910b9626d830485bf149c01742d1934600ba166c66104550156291805517ea2f42160c2070b910af630782ad0cc2195215bc28919ad08ce32d823285672b0454742a58cc2275a151c1c103bd01b61d283f50785002e005806c854319744ef427d8a7a2852133c3fd0c11098e3048607082a153a045c4470dd900be01788f1011617f4464422f850e31ba054c2871a6d022e047802f11e2022c11f402b88d60a54015408b82ea137a017c97b0c02022c46f822f119233bc01780a8845f022c46f8263045e1822131c6650cfa19e44798879027623ba117c08b11be104c3f68003050e21e2045c22f11920a1c045419985460662117c601050e21e400088f30c1e196c09b89b7045e062403240a991e6000443c408b90f2000c3f6848d0c020004479826b0cb6302c6528283051e1054200880d108e22745c0853b18d623bc06880e3052a02a4124403f807e022a130c7950c0509163338654846b2d3c17e8a41069508be0d4882a84530f441e7809505bd089e2598a628433146428a820d820621f2016c02d07ea027c5c541ff8a8a2db20b0c1611211055633582b28073055401c8611036907d63078a0a83e7185c5d241ef895e21f20e2c57f03c60d5425f418795c60932087c5a702f6138a084c60b0212116c33783c10c6a043c2ca81868213302c08441878b0e132c3198a3312fd042630585290a8221d443f886b020621e41828cc917de21ca081cca710f624940f9860910f6071429d8877020626dc084410390f6071429d887702061014084c5ff10e1040e0f7886b038a21e44398b4110f614ec43b887502060424124818708d611c4102865710fd040e0be89ae818f11cc06383d51296040a0f9c87b0a8e07120f7ca5f10f500f629d803d1351075e1ee830883a714f42b941c5994e181a0e1c08f130905f60be8871026e0ca20bec17d152906f638b873280ab04d402a41b18216001a0d7cab70c71025e04b80ce832f00ec3f2418f850e08ea0c6c59f09b9062e097827305a505f60be854114f905f63e48875031a172c0c583ad10d602cc32d89a318d605f20c6cd5f10f5062e3e4828310ea111c3fd417d893e206443d838510f21424187846b0cb6182465284010a9e21cc4fe84a9060202643a587430e8e291437886e10dc61d5c629801f092213840c7818d06021efc436886905061fec08f817d033605dc0bc817b049a1ab4048868700f20324039417d831613820b1c001119e000c3f941598ec22a9c0abc26103fe072a0a1c40914d904de2068c0a82570a8412e81ef0c8904965a8886e821f18e431b8d0108a6161c4bf410186820d242cd40ff8c2a18e207ec3f31875035630e80d481f7084c15e40f98a6628ba07bc001109619c441a40d78c2a184c06b40e590ee20d40b2881881c3183c07040d1841e055a051c1070145033e05b881904ae1f6a05bc25504a61f52058c619087502a64d18187015201441028c6c8153268c455407b81f203fa024c375009216ca038c45315dd01b622a8cec80cb22ac4d8405d93963122012c65b0c1e09ec5238639087e114c15b802480ab0e145818c00807b24ec31f858b0062313c1dc403999ea245a01bc8c507e62342018c60f116900be33282ee80530ad41724025890e0f1432840238e720ec2001c97d007a00ec05280030046094412a883111f22a6c01488f7188e213410b8ab5041a204c4518b9901c62392011c5fd000600ec01788e5004a23dc0118831149e228c10d8135007a0b34386899d07061c2454e86cb0e0e244436b870511f2223c45f87d117ca007401888db1566204c03d8447077e262c53488fd14aa03f403885ff02ee2f1438986d30d561a1406781c50b4607d2018cb791569008e01d8003005e))) (q (q (ReplayFast.packedGroup 6 0xee610b851f17261e143c48a4512de0c64679881e86330dcc1b881830842293404883d5115108c619d8043008e011419b8339023e224400d8291025a0a1c436828f107609ac0938491046222dc28f8696846308c440f84910c02047c00d828710da000c45280a505b622fc307865d064a119c32886330b22160c1a583a7090611ec20f8bf08463047c448849106320cec0218047008a0cdc19c801b052204b4143886d024e0a3c41d826b0c8208c445b816507722e7a248c11f1122006c143886d0676010c0238045066e0ce4148812d024e09ac16d88bf11760f6c27d88b7103e148c1288490882310143044319823e224400d828710da0a3c41d82db117e0c6445d83db09f6329445b881f01a213f40108bda8633006c08f889102be0a1c436828f107614d4118c25506e20dbc2928021041e2c8c18c401b8462006c45d423185b622fc307811f11220cec19c8337008e01140218d0303ea196c1d78637103e08c445285ff05a22e7a118c43d06760ce419b8047008a010c1b983711372116c22984650fc20d2c096856909d9006e16d88bf0c1e14cc00d8d010c6e18e422985290695006e293811f11220b6c45f865d116e147c5b1841117262f6c3c4801b12de2c14118881e89db160c45b42e784a6095440f83690fc10b6e276811f11220dcc1b8836f0a8a22ec000886d050e19c41d78609154a00bc40f84fd116e0b9c2ff88a512621f840108bdb0ea2082408c82da85cf0dcc1b8836f080a0fe445288a905ce2b722a2c5fb09db0cec19c8337008e01140218b9f02ea0cec0218047066e0ce40228b9f0a8a207c08f8891077222dc291818f09da21b22a2c11f112205b41f68227116e15c42a288bb00020ebc338886c8a8b0dcc1ba836f0a3e2faa276c41109d914e633882d08823086c10b881f082220ea29bcc310786122422d43b1860a241400883b0877f0a0c400411f877e22942fe811e8a6b05ac40f453188b602121dfc11f06760ce419b8047008a010c2fd83ff173d047e08f886d117600041a388bf14fa27cc3f08409077d047e08f88bb068e2a92295c6130696117c6b5411f850e047c29886391a0214ac1a584530a6717f445245318c22184c1a584d10a4d14be31c8d010a5b11441a5452b823e0a1c30886370a53161c293c5fb1161140e261831188b618e208fc2bf16c613841b9837506de26fc21e82bf16c60cec19c8337008e0114021837306ea0dc42fd85fd16c22e7c45281810621031e08f80c6821b094408642398a2a08e21bbc40306ed13fe32d82d0821f142c08744fb814a06a2261c403098502162058084891b116c41e4469891a11a220fc48d083d10662468418895b12343404151891a0542244c48d0911121e2468486806f12b401b44ab895600da253c4a7006d12c625880368297052c01b413f827e00da0a0c141006d11462288036889f113c01b414d829a00da250c4a1006d0fbe1f7803687f70fec01b439f873e00da1cdc39b006d127624e80368937126c01b447f88fe00da240c481006d11ee23d803688fb11f401b4395872a00da22fc45f006d13de334803688bb117401b446188c200da24cc499006d13ce33f8036880f101c01b445b88b600da209c413006d13be339803689d7197c01b44e98cfa00da1fcc3f9006d1016202803689cf19bc01b44e58cca00da270c677006d100e201803686cb0d9460e44df8b0e285226dc37306ea183c32188be89a3165407844c980762292261c5f50c220dda25cc3bf0fc112de4568314881f103c01b44a38cc600ba24fc3830491124610d8c05172511e61ba837106de140c1738c3c88df0dcc1b8836f0042144456d8318887713241c643bf800622921dac13516e50e361b8837509b90d3e65588ca86170c9c1df855f077906f61a782e9037a0e32111c54514ad079e29f8581096a079c27a414385be0c1421d406b860a17e201ec5f902ea0ed201bc06b11c62a8c43a80010f321824551887500d60004471879906161fa400188c5027a20244728223007a2cfc421827311c206a441381431132148c0108d0b141a094401b82d116f60c04222870918590c2e6ac822380d6238c55188750002239446e82230fd204dc2ff88c485530a842eb8650844701ac4718aa310ea00043cc808104462a6c47280a500062314032c3db136e0192111c8dd00d6238c551887500021e6447288e1167e210c10b8c2b12621fa40d4882702ca094409e8a0d044609ec04c860908122264119c10d12ee1dca111c06b11c62a8c43a80010f3230ac472808103ea18dc55b84530abe26dc119413d852221ba074c11705ad02ce154813d044501ae0358aa310e901ae597846f104e094c03588e501d22314059885d04da0a6c5ce870912de0edc44c860300b60c2c47040b380d6239407488c508de0afc05987e90bf6237441382530c02185413d8d4108ca2adc2488587096a1c2431b896f0d0209f444c83b78a4a180a035c4a30bf623742378827096e1fa424f806b0a1e11e430788e10b1600c455b8175076e1d4a035c49f096e1fa42fd88dd08de209c03588e10a4211e225bc5fb11ba261c25144b381062f52035c60f0cba01aa1dcc58b0771128e2fd88dd118a000c6ac87e887eb0fd405e449f85060d643f48003118912464048a0d1ac51216192865088df2a2c23744799012283423bc2730d2d) (ReplayFast.packedGroup 6 0x12ca21ac253053609b402d43639ab21f9217bc4510e45049628786010312314429288950a42232c27e858b05ee0ef2082c3a7089e23ea07ac87f11ee2d44079c2cd1459035e107827313b1002e47c85fd119e095c47b829108ca023409e812509de090409a800b0bea184430983c719c60d8c07980f5020a035a005cc8b12b2164c2c58583109a23b4671820f0a36002c4ec826d10cd107e33688ed114623dc28a857b0f321df43c387670bfe233c4dc8087081a18c41e482e11a9a08fa1fdc5ff119d01a61d2806887ef0ba41f5c717066d0f965118c2887bb24ec22d845506950c66344831887ab167419343bf809a0bac2f6416182da00ec4114015802a05821dcc0151211048e00a8122876f00545af43b5802a1a921c6c01512350c0e00a830286ef00544d94375802a1a121b9c0150e910dc600a86b486df0054358433b802a1ab219cc0150d550cde00a872a8633005434642fb802a247217cc39509610b9e0c183dc830313840c042cd82ea294c2f9859505f6135a155c871100a1f945dc883e816702cc15542618fae000c41a4231860a0d5c0b684d5032b003c5044155860a05b41ab84d282770d1c305411f84ae0eda075c43507ed03a612b8a6a80d30c1c1f24045895601a4253401581d6055400a88bb0037139c304401581d221b40758015023e22dc5a9801b08b604ec26488bf008711f45eb401b81d603a44368015008611f445f84c901d221b40758015023e2d4c45b815500360e9461d82e705c2011c448850d0089011e1bb84c30b0618d2022c37106de12dc301404381d6047c5a988b702aa03a400a801b0956129c034839b05ca0fac0838043074a28041e18087029d010e075811f116e2d4c0aa84a70736224400d80e910da0cec19c8337008e011402188a508f22e7c2648bfe82ab03a443680eb002a0fec1f784b8827703ac099c45f0a59047e00d80eb002a172c08f88bf0c1e13ac23e86550ca2081c21c89df08b614ca08fc0e910da03ac00a813b114a0e9422d83ef17e103a600d80eb09c2055445b811f002a08c445d80e906e604cc0ca423187f218220aac0eb09c20a1c0aa86110a55060622f863c82ab03ac270828719ea14ba08fc0eb09c20a1c00a88bf010228fc23e852f0abe1942075c11f10da0a1c48180ea823f03ac08f80151176000445f865b09f629cc3f0411f81d6047c12a8a8b0fc1047e08f81550f3a26745b983b5023204bc3f08801052201fc3674155823e006c00a833b06720cdc02380450086180c2fe85fb0a1a22945cf81811121047e00d833b06720cdc0238045008610f45e385fd0eb622944b7846308a6180c2fd834b09fa14345cf84b509be2242075c81f023e0554129801b01d6180c3ca8929071905564368231116e047c143881f01d60dcc1ba81330c86136c45f81550a4d08c600d886d103e03ac1b9836f0266065413084db16c61e3c115899d17f904ce00d82310f5d047e40f80eb002a0dc445d8133116e047c436867114e6099c3f088910f461c7438f89830f12098600d837306ea0dbc0ca85cd117e15c451f411f81d622ec09988b706ea0dbc000821b117e174c59e811e826722ec00a866d186a26dc1ea40eb802a006c28785110a1622ec44880eb116d047e32d801506e20dbc1338a7311222f243f04015802a006c454838d0ee21c841b98371079d005627e8015117632945c888be802b006c19d8339066e011c02280430bfa229400a84fd0a1e14342838501103e224445b8b9f05e6162c48a4015802a047c43688a9063209843ab825516e61f8409783be823f22a400d837306e210ec074c01b0a0e22dc00d833b06720cdc0238045008604ca00ac8a9002a03a4436811f11760b34299413389fa14040998b9e859b138414382cc823f22a400a80e910da138408f87e1025b104c304411f90da138400d833b06720cdc02380450086047c2078405112222942378479103e31ac5cf411f90da138430440e981d222ec27386090826101425c40e98a66006c1ba836f08b603a408f84ab05ce0464166826b051e04b441d88bf0102277c2b882f9116e141c10b8c050b990be622d84a705b7176c328411f8036100c20388910fc2143412a826081d3006c5a9850705b50056454801b023e22fc074801509c22d4c436813b0a0e229416dc2e704c30c64130401581d2047c45f88a9002a21b409682cd0a6504b600d833b06720cdc023804500860dcc1ba829104f61324096885508b60a6c32487b3129a2464448840305b6021c3f08255158d0b6e17c8526859b116c00d83730a0618e4448894d09b5005608f801481d3047c45f88bb0002139c4368015850e0b3431c8015021603a2166c451093a03a4245411f89d6047c45d86090c1e104c20284990fc22294166800310d9047e23d848109d6006c454837306e2047c44882db08750c661b9837119890b6e00d84fd0a1e141c280881f116e0b14110839b0be1047e00d850d023e1d1c118c6e30719047e00d88a906e612a200dc2db117e047c45b83db1176197430783250ca208c43f0801b0676010c0238045066e0ce4148812d050e21b4147883b077211f40978b730eae1d8c52289191ac60c6440f43b985b622fc08f88b707b622ec1ec8526823f08c43f0811f1122006c143886d051e20ec16d88bf077222ec32d893105a20f5645285ff1161)) (q (ReplayFast.packedGroup 6 0x1ec06d83cd00dd04662ff877d02ca233c3c889b90de2301c3f9409b964a0c3c25d828f109a17fc46781db083e1fca003c30f0f3202041fd840508b601f431a8bf106ba0e941d1804b000e011203ec40508b62fc425884a7074e0e94186402f8cf600ba037c06f01361afc35d807c807f04643008277028e1fcc0b181271026117401f4277826a04bc3f9837d102500fe146803e83f305cc2cb828f0c4d076e0e98831041e008409a81db102602345b781d3106209441698ad10e12024454e8be083b704d40e98831041e0944010827303162b4438480910d962a745f18c5e8017172c0ed866d03a620c400582830fe5076e04081f90b06076a118c1d3106107e65ae84571a79074e0b58a8b0fe6074c001898f119d074e551887e837b116c31a41878df21da425f81bd0ba90566329839f017102262dc8bd70902087a027c1f910e2074c09888cb009e141c0148b3f107e0b3415187e502b209ec13b8d350c72161c0448187157e20120acc1d303f221c415187e504aa00a409888cb167e0d3c0278507107e21641368baf02b220140988b3f03f221c4465804f03a6141c52d883e84470a14438404f80520cac027815981b20b342468b1c809f0cac0e98131119600a459f883f100a013c44a851f02b2233c15187e50462296c4388287044628fa118c02904f609dc111c58708f1056609888cb03a6013c44a832b00522cfc41f82cd0462208c0ac845f08a20dd439187090b0e25bc31b811f050e10ea0acc029059a074c09888cb167e20fc115863910e209ec21a885881e31674173404f8052013c1118822809f074c09888cb167e00a4195804f0ae203c4166836504ee18d431b885908a209ac143872310e20564467829b00b5013e0e981311196148459f883f04260cac01482cd09a2013c3cf879b12321be42e7859d06ea233c0ac846686eb00a40e98365059a2cfc41f83750b0e1c8c228822b0c7221c413d8b9d10b10dd601481d306ca0b3459f883f04ee18dc42c8287173a21c2027c1d306ca04c402788ca82b30b342c381590c6d0d96129825710e202a43f2432b865600a418282cd06ca18e46808c330e450d960e98131119608c44118521167e20fc109826b050e0a44438880504a62aa2195c02906860d2416685870c6a18dc1488468844705b41114231846200a218ec4571639088e182822283a7074c43881f98ada00a20e9c8cd0052181c2a08895167e20fc09888cb18d6208c109860906be0a8c3f28251004212ac384817510461f94128823b04d61cb40cac3f9087d04c6014858b03a621c40ca88cf00522cfc41f81f909fa14ec29f88cd10460dd4107813100620c7419588051552117a195cb3f107e074c438802903f214fc411820f0a7623341ba84fd0656065446781310c6e0c744028aa908a21c8c0abc4b50b7215bc0ab865283f30cac0ca88cf03a621c40fc8029167e20fc3038459119a16e41ba813100620c7440283651046083c2878aa9030d0d960148195119e00c419584590b7205b4493836501722c44391432b832a183c467431d8b160b340ed42f78a7631da0cac19503a703cc01441958c7e00a4438800105ee0dd40ca853d076a216424881d305222014227882302c227ac27a84d906ca2ba40998723063a0cac60b8af91185113e43883b510b200a40008375167e20fc0928ba0876b0bdc13b4195805221c400082f706ea07e459f883f112a065441183b504ee21621dac0010a1a2e820cac02905ee05b429f819509b10dd612a836285ef162c01442a39ab200a20fcc3e3005107ce68f8858830f114422f8722826309b4139846f10b104860fc81f2805300a425b404988be18d2014c60100522a8c4388001119e04840ae8895005e29cc4618b3f107e31d4411820f118e1f140408d3105062164402877b0092080c3604049805e0c0463b84fd0c12104c0b285cb049a092404882950172031c02c81870e961d1c37b86e30ed613740bd80490aee0a8a090cb3f107e00a455188710c0200044678c751046083c46381650b96048409888950102208c3f282510c020004467837505ee0a4440281b7024e02443b9437584a204d43b98091036d04c601485470c0d0486017802996e2113c3f2844d0002233c46684fb1046231c4658517167e20fc0b2802910b209b410b857b0f8a220c0668239112a301c37486f50ece077c0f181c503760dd40868131024e04841da4375918e2cfc41f88cb089a233401488590002233c22787e509f6208c44187c5019a08e414a8afb0c0e0d9c24f4239881e1822066c2510a2e059413682170af604d45e888870e0a1c1c3858239003a16c437a87670df2077c0e284bf12aa06fc0e081bb0d060ba42ce871315f60dd419c8295019a097a227c8c7089a00a44668001119e232c59f883f0c12104c4a488950efa0e143c8878f12322674040844f03ea18dc680843d0b36123c2af8a0e889f2cfc41f885904da233c10b844f09a704bc1678c4901021e82014c27b0002233c59f802889932fd416740c98192032c1dc44b9851e269225bc44d119912ae30384fd16f50a4e0408292892300042268483859a2eea23ec2cd034d0bde4658a170c6e18e4680858305ed11e630784eb0c72340417b446f97da2012233c65108f61c8a22ac40f07f20c2221dc43b0fc9113e1488804887721c421a885904f6) (ReplayFast.packedGroup 6 0x1fac16f850d005609b4307858b0c6e055c14889270fa61f540678d1882af183c31f80310b160a4c228845f0c6e055c1a542df85be0f6404b42df864a0e84699860f06560b7c04b42c3874a06861f882c282e705cc0154197960a1e5c54c415582ea0d1452b40d793f2197467a8d46816f014c31f83c10fd6035c05b411d834200aa065c08f06c1014e0298001059a025e2fd87ea80a7065c22d80530fd610343f78001019615c42c385970b2a00ac1a58217074e04143ef851f00d600042d286210b9e0a6c3c4896f012e180a065c19708b6014c3f5840d0fde00043da87dd071607a4135828f05221f6401587d30536085c02d81550faa1ecc3d7816d12321bf437c8227059e1e9412f825d0b4a141c08e80cb038206ec2e985c706a60dda206c4ef17750fae4b8802a812f000415f80968783014c3f941b3887a18c40d940d78c56065a05bc7f30002180415f87d5016e035c1e0826b06f2162c147829100560fac3e943798fe600043008197057e1fbc256805b0c820a6c09787d906f21f4a1e0c2cd031a026c25640d78faa0b343f980010c02065c15f87b50fba10f42328ab70fa6155425a8587025e103431b84ad04fa1f7c58285250f2a1e7406b8983133a00ac661849719fe32441e08381053a0dda206c19708ca1f4c55b858704d60fac1fcc28f005505560008645059a065c1fc81bd09de1fbc2d2805b02aa1f521fcc19707d605b41138b430fde14fc4c643eb832e00043ea80b7041e2aa4287852504c21f7a1c5c45b0c750c5623182a08607169449489830c86142c2d28385071611c423a830285db0bb418a43e591ee000408143d591da000443b41cf87e2073c51143cd9a5a00aa0fac0030fd5048e32d81f515f6048c18843c3859a27020b4c16900550ede6418c868747094409a83a2876b05f43ed43a384360aca185c30506150e46307878507221dfc5794391870a1d5c3c2848f18f22a62122cbe90951080e33382ad048a19340bf848706920cd4101824882ff04545e541598cae05fc32940898b7205642c2808886fb15c42bd8637051200aa0a9c18902a6063a1bac2dd07d60bb21b2ca5303790d7630a827b06210d3e24b84250929045e2dc811717ad0cae1928458861b0b3423088bc85cf17ec43b862f0c62023c4c885f702ea25aa111c35904450a9e30882a685c70b343fc846501e50af63c58b2c85471854166885e822310dc088848684c30bcc1a283bc808713dc0214105880604120fbc571099613141ea85cc822f194c08b8486831b0b3431c418383ee0b5204ec10700ad01561d283f100a9005e1ab8183013a005a07bc5f908b613ac0de808f084e13141e3402b81ee00aa09ec45b0806319a09dc27b12b9043e235847108b6100c277839b094d00ae41f898f005605d42fd884481ef17f40154055860e0e2402a894081db102409d4055822a1222015caa3106a043c076881504a203dc0008081109621340c6802b04d604f441c826107b621245d6805484c3043c0c6813d10722a8c41a80ed102a008407b8001014a098441f82511096213409a89b710820c0422282b903bb1b044d8413d821e2a8c0528261107e03dc02f884a805703dc55188350002043c0528261107e04f4076881504a20204425884d031a04d40fa8d030c6e10f422981dd19d2160c2af84290ca22bec3bd802a851b181c142c2cd050e13e40c7418d954606320eec58713310636425883500022134272810f014a0984208883e821f03dc08741238ca2045c0ed410f851a212c142883f0fae2a2c40a810f05a20a8a087ca731082182420a88390c0e13f4186884d07220b9c1808849021e12a41e9846b01220af4328865513f620d45d68207052a20cc21c81dd16ee18da087c385060220dc3dd8747148a1b84371875719aa007c087818d05c611b418d8835091e125409183b686370a1c453430d8dd60b9e61a82a38bfe2112146c84b025a1f5a122c2ad048a195c30b8335040a0922142c7d7109603dc498427788a628ca07bc84b01ee3112076c84b000213ec426406181da01820c9c2ad13ae195c0bfc619090d018641780610fe221f4001893481db064c0c740c387de0f9205ac183136102760b7864a80c32a2c41740279062009c47c825300c2233c04389b9047e09ac04e8283051e204c426820f1552027e203845b139d027628d85250a1e23b41ff88a280b7094c02d40618ebe009e6ac88ed07f635640438931081a08fc04e8061004e030a030cd591262021c1fa823f081a018404e89b9057e02d42068011010a3434076817e813b107c55c4005813a092c0418004805b09dc04f8a8d02fa108443e802d183d09de49f88d30bfe0da446142358826139430441db8856121a09fc14b027e015a0a6c3ad08fa0e420a3c0b90ca9046624580368227100c1cd84b081e7023c11a40db8cea03ca060c27b050e213a04dc58b0c7501f6279814d05b101ee0438407078501be0bb824c807f00fc3cc4007880a044c22d84e700fa001c30285e30c6900fe118866d11ee2c94300809b0232213401f862502c500fe08c884d007e086c1c28515075a26e43f9802104a201bc2ea807b0e4a1d8c3d1831b151e125417084bd087a03f43b983cd11b501ee34d86f118be0304603406f84a2008410d83850f221e243c789190d361c7c4ce886105a6317c05787a3092a)))) (q (q (q (ReplayFast.packedGroup 6 0xa1c059401f8b96198c017810300fa0574032814918ea0b6c30482f70802128c63b811709fa056444d87cb111220a446983010c1e01bc36a871d003e0a0c698818f1016026414a82b9025e111c180819302ee05e40bd824d05f6024403c80c70631064e1d681930d821944126859d01220752037ca4512520f3c1e9846b012219442ce806f09c5064e18b83ba82b317fc0a4c0650cc624c4331804e80cb172c01781030cc6035c001804f0cc624943078064826318fc62783150695028e3ef8003112901f60178663025a30d420881f50bfe04c2017cc770af201f41568c750cc6092c0518963005e198c0c985bf0d8101f61568663029201f402885bf14e6056208bc349022d064e1908bb281472f2c0518b1b0af2181a08bc617022d05fe156819302fe195a104c20910590d162ca845f13bd0cd6228897e848f05cc12384d684470204111431b8006035a186c67110d507d60fa88c685bf05c412042db87f205c411d41f583ea21da0e8c171047d04e609c88f703a21fbc001831b10f507466ac8afe82730eb40f588f50c7e2a8c1f2402b827200aa080c1d102010b66186802a856f152401542af96ce00aa10fc21f00550a4e149802a85572c3c01541f983f200aa154c1d105550a961eb802a81cb0744072427f84fe00aa147c1d117e50a260e88bac83930724015427583a2166a116c1d1045907360e881cc839707440e54041808200aa0f6c1ed005509c62c9802a848f165c015417182e200aa112c30502a9081e1038334844719841158287055e059a104cc5b119604dc2fe88f483d717f44654137951a21ec30083e509f61fbc0008caf026e31ac57f88ca83cb0f0c015413f827e0be20dbc58b037906362b88597031a173a0a4c14905b106be22d83a5008d06661b88734831b084c01541678456340423441398b320a2433a822503d62cda06bc0b10fe2059c3ea81b7031a0794303802f0a720d1c3f787eb02721f7c10481af0c2218545df87d918ba0d343f981b70c0e13f415f80890f6a1f741d689b7156e088c3f387d308e2035c533802a81af0e142bd827101d62fac3c287910f1e16842d485b10dee26740cc821101ad06be04480b10fe206dc0c681e5005e1fbc30382090fe60d1c3ef838502ce14e409c87eb09fa0afc3ea87b50fba0df42ff87e5044626dc3e987e704ea11c43ec8beb0b4216a40d7802b042609c407587850f221e1c3c785b10dee1d9c4ce81990422071406b41af85120adc0d742098c1e0ab424f82a483cb02c43f881b7031a07941ed87ee83cb1f6c0f28ab30fa5079605887f1036e063430383470fbe0d7c3f5860909fa059c3ea821b016e02043f980890bfe1f9407383b30fb218d4137857115e607763c8878f1232267426941b78cb619c43f981a9816e1f6a0c6cb59031a059c05887f1011202dc3f980810c0e18240c782b903ba06dc1ef86510bae0d120c7c6090c0e2bec32a824b0bae0f7c08a81db0c6906360b387d50fde02c43f880890c0e063c3f585410fbe063413582870fb6086c1bc81c30fca06a457d829503c906a605887f10c1202243038541038610643f281670faa06343ef82cd04120a5432a83df0352091a104c21b011209ac0f2c0e3174506a610286c0831b02c43f88607059a06341538d010c6e0d2c2608c32831f02c43f886090c0e059c25d836707fa10fa0b3c0b10fe2059c0d487f282cf02c43f88a9b0fde022405b87db0ce21ef43038167075e15343f587df19921f9c1f98c5c8277084c4b940b181622d6209cc15f031d03ae2bd878c81af0e141b78b3106ee1b7c6248c8f027102c607580890c0202c43ea80d70fde308410d828f174e0a3c05887d501d6035c3f78601184202dc3f987d904f60ad43a782a900562c34104802b02762adc0f281e88553022406b87ef043609cc554428f8fa60d6410441578f4e00aa06bc0b70fe6197406b87d302ae0b7c0154157811202dc3f9865d041e062c384896f160a1f7c2fe85fb0fca1fac2c58483156e12d413e40d78c1e0a4406b40eb857e0a3a04bc31701d502261a982a90fe2014c04087f30112195423d82db07ba025a044c157050e0aa43f8829501120a3e06780b18bfa17ec22187e4811302243f7828f00560d4c0ab82870fb6085c15487f104f61f64135805301021fcc16587050b620d843f2845b037a17ec12f87eb018a16542c3834b08f60e9c05843618552355a0abc35305521fc40ab8096851f0d4c02980810fe612e414785890a5d014e0298b5886a713ac27087f300a61f6a154c4e7055210443f242a989ce2d5463584e705a2067e0ca860882af06341538132811313bc04487f300a61f6c0ab822b050e067a0abc0890fe6014c3ed84ef08be04cc5df858302890226277808902ae04cc2c185b9094a17a4578849b0242015c15d865682af13bc3078bbb0fd6055c2c88583069611ec15484a706a61fc42028c5c86a713bc3078bbb012d0b6e6ab87e4855316442c1834b08f6183c27782da82af13bc4ef408989de02240ab858313bd055e277860f01120aa4277808908f60d2c2c889de8113116c3f2808916ae1fc2044c3530fbe04cc2dc860f09de02240ab865286a7151c3f8845b041317f43f241b384d61e7c3ce8919133a0b4c10481b2868b16e429d87eb05422adc62e42df8b2612e20abc2ad0fb60ad43ec80b90bf6) (ReplayFast.packedGroup 6 0x2ee02184ef017604c402740bb8c1e13bc24280430b220d2c307804f074e03da031c0430c1e13bc20683450669010e30784ef0b72194430785830b72010c2778007090202ec25285ed0242088402b806301a2126407182c70ade0bbc25a8351065e003c60140e3890213bc2dc8583017617b4090821f15c2072a068c583054102ee2c1849b0541027e107828910f50236000887c80d70234012403b92f600c601d8823006220bc00382db04120a1c40c800101a2002c148865b181600942088409103a023c11f806b0efa05d4414406b801609ac0ee403180620a1c40c4031937600ec411803108b601ac1fc803104b2033401d88230412027c40e80bb0bf6141c1ff8828817700ec41180cd04b200c41fc809f103a082452d85310fa9027e104851f14b61f54038c087013e08fa035c4ef0906328a018cca307f201ac00580cd0076208c07183cb01d213f405d82f30062082428383fe806300c42c58315146201c2074c12f015209ac554860301a200c42c5831508a606cc2dc8aee81c701ac005860f0076208c412808f01c62074074851f09fa0e64104865d0b160caa074c3f900d6002c066812f015200ec411826b1552180c068865d0062162c0d985b90261038e1d283f119b101ae05480cd0076208c60b829b104a2ea41d287050e120fe42d8898312de2b9430185fb08d6324c41480c5059a1c0c3a9806b0696023c1cc8463159103361488024807717f401d40bb861202ea063c23500f900ee417800704120b6c1d6826b050e0a4406388190076009440e814d0006034400587d50cb604b4303812f088e0e1407184fd151e0a543ae86530df22c0a063c823050e206401d800300161f5432d8aba8177207428c83990a3e20a41d5820881530afc0678083130a328a03ec0a90651009e1c08376802b0edc1c9400b8016074c00a802710fd0056054800b802a17f400a80bb03a620c43f9800b11ee148412b80c709c2180c3cd86f90f3a267437d828700fa12ec46781f905c6084c012812911fe03344518021139a0e144e189f7088217542ab8374819b01f417980cd12a205d450340cd80fa031c14382cd0c76165407940c7802a074c41887f3001623dc290807d10fe000c46780c703f102ee00a81d310621fcc00588f70a4201f414980bb10fe000c46780c7863e009409384768177005403e82cd050e08ac1538951155d02ce03a808d01d2049c012407d80fa23b2014c2ab005101f62fd801591f200543f9807d0651005647c80a5002a02cc47680c702c602ec063831f004a0b6c13981d31062094400388f70426228c29180210f55031e43f87c1051902ce00a88f901661f0420883fa816723e400a80a502c6006e202801a802b0294551887f02c6005404ac35900490056551887f026a074c4188251014a058c47c800711ee0b6c109888f0fa209cc0c587090e161c343658a9d0df2267404083d50176228c291838507462bcc5388c07069e11242ba80148103084c128818b0e161be43848a9d0e0e1d9c37a86d704e6000c0b285170af61df40e284bf01f604ec0ef821105d207c40ad855b0e261a0c1fb86f3067201dc220811b038d01f6040807d1a3a0092040c4e9025901f606c82db000e0afc1438b25154a26e4040863702ce0404266885080cb0b843cd86f90f3a1bec5a481f6804b0094408825b00ca070c40240659afa0096003880f00ca0254012807d1026031c30380b310160d9c1338765100d02ce04a860700fa204c30080010165031e300807d102600043fd8025012a019400386070c12103c142836680fb009404a8065000e3294605807d0822103c209880506ce1f4c00180b3850a1fea03ecc0b0c7e009404a800700fa1ffc20a84090fa6201400180c680fb302c003880f00ca1fd4012850b012a18041c280b3100a35144db87d3100e01f401087fb18a6086c1288b888167001c012863f012a0eb405980c784461fea059c007101e0c3c30780650fea0094285809504360e440018a4512521f4c53988071a720912012c025100a02541688b82804b02544db8411075a0b4440580650fea001c40787fd0f6e0b6c49887d30166204c0408025013203343fd8b97147e340c091837b04e902ce300800115461fea04ac6010ce2196c04a407986be001c68b80788157001c272845507cd025640980010ff501f63338007040605fa03cc2fd061501960a987fb0c02000440984fb15161f4a015cb150f0900a613883f90c6e07940328029029a1844309800700f200ac1a540798bfa21f2032c27107f218dc308861313a60faa005c00711f217f400588ce803f0fc457a400b800e23e400581f90d31005603b801480170194476800711f2007c0e9883104ae172c00585fd01ea162c40988cf04e6083c554850f0a4a0984451406f812a01dc0554065800e1a7200fc01f000e23e42778081036e1a6201fc21103c6077c14c8297067600cc0e08372805f0fe4188401f919e1d7c003c5cb000e2a8c0814007803e1804000823100ca007c3008001005e058c67888a3057e30dc1ea87f30042094401f800707b6002c4db81351026236c18082db088a083c1398c2c80cb007c30082bf186e0f54000802f02c633c445187f30e122a74032883104a200846ba82da80cb007c300800103a500be00f85cb005e19ec20b8102805f172c00f84170206)) (q (ReplayFast.packedGroup 6 0xafc1298823009e0d5c00b83c480cb01b4466889500f201ec4118357011a07ac1c2851f0c061e6c1ce821702d20a940328226811b01e403d8823060a002407c800a80f701e41f18895013a01b44668b050f361be43ce899d0f3e1bc448c852500f6002400581eb070a086c57985710142062c2be8025011a066c07081d9087a0b2c37f848e814301e41828173048e0fe4134409d80da2334004800b0b3a0c940cb81ea811b01b44668b050f361be43ce86fb0a4a01e41828009001612ec0bb8143066207ac17f8385032e2bcc17681f10aae1c4c38885b480f70b3403cc44d119a01b60048793009d019e141802480ab13ac027404d856a002a004c009104601340f94009800218040048036801b094c006815f048201d462f8bab00a9003614581a3003a0152004c04d10b209ec0c882bf009a216402780010c0218fc00484ad00ce0094139827b001a094c25982a880cf09ec13f82b7026611440e480d48013013442c827b009e00b42c5863f001a00041298175032209040128009001e04bc30184d90f3e179448c8d6303d90136026826d195101360008601057e0964027829b0c7e019c256806d04aa013417888230e1225bc30180370b1605841f6850d03fe090a036c0b7034e01b40b0893c80db02dc000863f00ce094c006828319523464012406780ce069c0278d5906a5019e0008259009a208c0d3800104aa013c50b829b00ce1ecc48c8ac71a46009410b82d880cf013c50b829b0c8a2994078404d84aa216414d863f009e003403389570099019e42c826f004a09b41358156809b095469182f10436285a022c3f1074a0d040348307071211ac0488495015e0dfc19940378bbe02fa006c037001a011402680be80ab06641c74037800e2a8c026803710f6145c43b404d806e13f402680550c0e0c342918ca680ab25ec02683e909fa0c144c28237098d013627e804d060a2e12026c00d006e142c551820c808b003401b804d10fa0114282850b11d6036c47a4045809a0114006805511ea145c475830504c20b344a3888080ab00dc006804d10fa19d4143803880a7073c614404d808a13f4631404790f6148c4354045801a012c023804500f2228429188f4808f003402584fd000e0fa402382fd0779011e006804b000e0fa427e80070bce0c1402684cf074e011c2fc404d860a28ea025cd07000e228428e88ea808b06242888921113d003627e850f0a3614840258053008a0c1450a82c505e60e5c182800d074e01341e34047811e011a029c04b0a1e149401b8053044a21aa029c04b0a42036c0f5404d885e17e2025c0370a3621dc2fe822f118d010e22b8024806f002c27e80010a4a143c28d8521006e010c44d800b00830afc05c88e90082023c17a8a408083000401682bf0172043c1298d33008210cc30882ff079e1d2c4a589190f5a2dd442f811d0502083c0c5802480830afc699802d01720004129834b05ea118c1b581e910be2dd460b87b3004a24645ce80408087002c00085210a1e1494182804302aa227a021c00b00860002023c42f078d010e28783e2806f002c000850f0a3600dc469852111ae14941d88896806f002c000850f0a42146c29282bf008600dc022c3e3117100de000850f0a420cfc0928003016200dc0f54043801602e444d88e9074a00b41f8847300d201540508537001e09da01bc3d107520874216402d806e00b430984ef08a208aa01bc04309de001c005808d008e00dc277802d08a2184c31c831d004a03fc021848304d6002c003808d00da21dc42f825505362b1c38285b11306097c06f8ae4806f00b42288089006e0e9c03d4037805a13bc22880430016120c071402d80a600dc03384f1005a09241258185013900de0298043008a34cc27780d1037a17cc22d8365072a013401684b1006e0fbc0eb848b00a2012c196822d07d5014e01684ef0086002c0228d3301a20d941ca85f106b6001c046845b0bda0e1c07480cf00a613f431e80bb00520a44018802504d62ee425740e9880e04fa068c0430016011405d80b9008a0342016c02d017713bc02280430016001c241845b011a011e2fe804e805b010c277802d073602ec22d81130806011c25381af036102ee021800b000e011405d808c81c702e4068c04300db002c00385fb0119013626181bc805b011402180d1069616442778007005a013c0de85f5072a07ec1a881330c7a0a4407185ed05d6013402880f300da0fbc07440f3808a010c2778bf1080e053c08c40e3835a263a016c00709de0114021800b01a20d2c2c8839503f60d44099863d075a069c148802d07962a2c003841d01d100b62c884ef008604cc31e8291072a21cc01680e901c600dc23f83df044217b417582c1040a093a071c4ef008604cc31a85f50c7a0a440fd84a10626041c07140e9872a1644021813309de0be4253810b01c708841df814e81a3010c0058007011a13bc1a1858306ca02ee2fd80b9834e21da031c5010a1e20a2022c4ef008a160c3088144808b2c9c14381810695010e277860f008a08ac0318591008614b2031ca3f008b018c022845f0541018e2c8804580c6010c30784ef069611ec2288045028d018e021806308f62c9c03184990541018e30784ef00c60e7c0a340638c1e13bc32a80b900c6001c0f740b9817213bc02180bb000602240a58133006d) (ReplayFast.packedGroup 6 0x16e0758112808b03ac083400d801a000404580a8801b00340224051819a08f2006c051001a069c00080ab0166251405683f90c061e7c48c869b00b601a416f405b90a62ea4137802d00b6227a056c001128a02b2059c001016602d4384896f016e00b44e88602816f02cc05a870912de1c144c185b10002353c13981a70c0617ec04c851303c22744322864704be222412e812b08d603140dc855b067a1c0c05f834d069502ce00083f90bf6240c41440ab8156069c04780b2816b09cc65b82cb005a085c10440b3800209ec12085fb02d620a2055c051001a00044a280ab015b255c4c440ab823a069a028c00d01de069c0478045052a02ac69880b704f618541328cb9034e09040b8801114820db402881cd160e18dc1218001015a1e7c2fd811f105102b609380011232358c65140ab853602b400040698002021c05980b6808b02540d3400d81160032020c11b00d62b22006c0010bf6069c05e8829016a1e544c18001015602dc3cf869b0f3a2674065804100c60a7409a80d511d21bc448c87cb00d2069c0878b7512ca12540d282a3087a18ec138820f10c20a7c0064041826a035447481a70682011402040d58002180415f85cb12be046414a829b054610c442f40cb834e023c09e40bd8586234a05ac8290002069c30184fd0a42018c16180418082234a034c0ab016e0004135827b07f203340188127041e358c3828709130625bc2fd885f00d200b439489d880d32b94235829b034e00044ff860311a6018c03440ab8002069c2058087015602d4065827b019a00c40978d630e0a260c2fd885f017a0a6c4ff88d2819726e40d340b58a62069a056c5fb10bd02ae0d38093810e0742006c13513b209ac006408b98b6069a03cc003001101d607b810680bf17f405840479aba259201ec8770057003c2fd887c803701e40984015809a041a005c04d00160804132400b81be0134005400f808e003c0588103002a0424166840907e61014435887319920d7c182803c802b011c00780b10206001c02f84e700560c3c00d8cc910e60fcc00a83670c15006e0be8075003602d440c401b80ea21cc015801b10ed01d61da805f09ce00ac081838510ee086416d857b001e02c400383a507e6106c40c809f004231ec17080fd07c20c8a015c00f016221ac076800f0162102402f84e710ee0b6c0238103000e00ac03a8015103101d62bd809f0b5d00ae08185a5001e02c420482db10e60e945fc88190056034202fc00f016201d402f886a80eb21dc023800f0162040c03a89b710e633242084075801e02c403a89b710e501d61d7881900370ed416d8047001e02c4081801b070a11c406a878f133a25ec62481290199011e00780b10206001c59280dd00ea2064158808b10d6011c16d86070c12006c4db809310ee03941b3857b076618d4091810112fe032c4d885f707060482049c00f016226dc4398103070a1f6c01082d10602314c38e8a45125226c40bb84e309521674235811281172c94007805f016101d6007802398b602c200ac00f0162040c5fc886b199221cc00a844b022a045c2298c3e801f25ec5cb8023001e2a544bd817d075a036403a83af02da18bc113407586be05f413d86070c62024a011ca950156003e0118b25001e1a443034023876a008c08185a500ea022c4398471019a111c0948493137a2f9a045c0750046003c0be83ad07fa2fe440c80cd04f6036460680ac80eb08ec0ba8a948047139c11c800f80462a5400787c1011631ac40c400f952a008c1d6812d00ea06245928175047e182400382cd001e281c09883df0496093407b86c08263044c103810a825b05f420c8b250c11022e01187c1031205f40cf4075952a008c40c8b2518d5008e09683b510d6040c2ff88770a8631ac0b68a09150e01d427383850c5e2e5c26c844701160b84011412d800e04b4305813106cd04b640c817d032a0b6c003809f020616944358509076a17fc362812d10ed04c640c82db000e027c08185a510d614241da860909ce1b14096c0cd0e8902ae1af82d10156182a091c877024604962ff80b0824703b42af85610ac615c409183551a2e0c9a091c8771032039400d812190d61f6c0108007013e0864081838502420cc40bb878b03390486614830881b303640a840d381b2034a012c4610049046e232802480ff01fc01241198c7e12b208bc63f0911002e32c800a82271944005410b8caa002a083c653001503ee32b800a81f3170c00540f78572002a07ac2bb001503ce156800a81e316e400540eb864a002a074c65d0015038e330800a81c3196c00540df8c36002a06ec60f0015006600c822881b7001c13140d58a2e03aa068c517027501f627f807c8073001c01c40a18c22028205fc58301b902ee0038a288097251402540a984a602a205cc007026d02c600488708143161c35e409d9142001c44f407b8f9e001c3e6407988f6002a036c7f1000e1fba02ac88d000e222a027c4eb0015005e124818304950026654806d119a005c00488230a1e094c02a8079041e013c5d78362809f01e4135827303220092004c05500f61f9409a806d119a013c00b80790012002c0b7823b04d60abc32e81eb011b141c34b407b927e01e202ac00900aa002a00bc079060a055400b406584f2009200bc0090016005c0328054802f01e4182806d119a))) (q (q (ReplayFast.packedGroup 6 0x17a013caa30002009662d805e80232a8c000809500bd0036551800100be00b4551800303520004012825518b60f3401d8035001a00e4018850f19c100365518003079a00940d48c5b006a09cc006800104aa04d421e846308a60d2c008855500560e643018ce115521e7c3ce87b9103620741058215123226745fd8c91004e125a012caa30352000401d8033103200d4012800315460004287803b087a0c8c0238011185221ca01ac03b019a046c01c4033954600ec01a8323004b00e41738022803b0cdc0fe86888037000c1a4801a8033000c28385a50252180c3ca879f0f361a6c37c8b9b0606174a009c3a50032004c1f88938800700240018033004a00740074025804a000e0048041119a2a8c43e8003005e1fc2020c0091546017a00bc03b002e012201fc017003e0d2a002c0a1000900f60c6800480770b3400240398136001201bc105000900d60f38004806701f4002402f9ab20012015c27d0009009629c80048047120c002401f8b0e001200bc5950009004625a8004801b162c002400983860012000c001006d0016028800500022a8c01b40078122029c02e4005801a001c0158051003e0b6c00b8005000e0024008857b042e009401183ad0146145452e4025800a062403080e1183100460c48010803f03344818004803b0c6c0584013874a007a008c0b900c10026003812506d2001601d80070bf6001406e8017000e00dc001813501620024027801311ea007400883a50bf200942138634804b03741d2804f11ea00e413d809905b606d40788107052a04340d0809c8023037400b801101ba06d403380f101ea041a00ec0dd006e04d400180b10086013c16d88f5007209ec04c827302ca083c03d805504a2011414a810d05920274383870900b2014c37a86cb0ae202ec46c81e303be108c01981c1037e01a2009c00701ba013c16d8165041e094400b81350c121024073809d04660262004c005006e094400b8135000e145c10d802f02ca15ec00482730316221c38380130ece020416e84be801300dc2bd8517043609440b28009000602c405280dd019a046c025863b01c22284020801d04da009404c400b801632e200ec57b0a2e086c1288165001204d4001801c804b03340268b07004a020c65c402f800a00dc00183cd0161001600b8007007a015c0328005015200ba008c6350176160c01a4005807e013c036801700ca03740318087126223d401c827b000a0fd411f801101a6019c31a80bb0b06025c381406781ba06d40ed80f1022500fe01e805700ca09cc00b812f000e035c03182b1010e34d411e800507ea02640338631010a1f3c446857b025e0594450877d070a1e443c7803f133a0d3a033c0170b960374003806703b6121c0808634807f09cc10789190dee00fc1674067841e044c085859d052a13240684043819a0374027804b0c6e010c08d80bb027202c2032c06701ad0166075834100ea2bc411685e880af01fc058809301ad013e07080e911e900d618b8946802303740758107022603d40088a41090d00be28d8ce0803b313454f8707003a1bd43b381e3097e07143548034804b037c0328264802f005c143801701e603745ca82d7004a03ec24e8638804b0b5c16a81410e4d005e0318c5b0076001c2fd8025007a01c4044812700c601ac00383ad005e09cc047802f0112104404585cb01ba06f41ae809908b610443e7888d00d60eb400380c311b2013c2af827513ca015c00b88a080af15ec139820f02ca049c603810d0ee61ba414b86f50422077c0df838c809f15ec28b8273041e05940938075020e0a5407a82c9021a015c38380590dea1d9c0ef81c5097e06fc0dd81c10d0603241c6807700e500be06e804f005d023e3cc8ac50af6145c1078165110e0b4c00e8021030e1c2a035c06b16d501c60388062811700b447a407f8bfe001a031c125000d016e07c807480a317ec003402581ba013c012804b819a18e201bc00f10f9005606f801480170444005400d850e038c0064007800e2a8c43b40178806023c1e4400d81e6005a004c3850579001e00688eb00fe001c47482170002014413982bf009600243f581f5024e0b4c38586f900d60144093807f001a23ac00388e9042e000413980dd01c21824303840909fa226c57989e90565002600688eb000e23a40008051018e00dc097870d133a0022025c00d11d6001c474800100a2016c386899d0096031c0978009856203840048609088e2a3c20a889a80970afc025405b857e00dc025c7eb03ea09440454037801a23ac03f800711d2085c000805104e6031c09782cf052a2a2c12480dd01c2181c08380db07050036300803718b6014402587eb024e016c03f8273105234fc384896f023e226c00688d30033023c564400d80961fac4148051024e01fc1398d3f0e1225bc08f8705148a16c400680ab00b6222430180630e52037407580e9020e03fc089829510be11ac12e81bf0031012e055805b00fe0144139808718b620a4107823f139e102c203804b155102ae62d80a880b7116c02d808b98b620a202dc051087a01fc0978d630e1a26741298189001a338424980dd0e52018c23580e900b5020e147895280d710143cc860880a30afc035805080ff0afc0e883cd010607d2035c07f00d607d2014c0e9005101a603783b8808f095c09480470c05) (ReplayFast.packedGroup 3 0x1e744ce879f0d36000404a812918b620641e6800b074a004c172886b14e2008400380ae80172a8c001800f10fa141c301803b02521e744ce88ff0f3e1a6c2e587bf10d221cc47e806f001a213c060804d00150036001896f0f2a06ac00e40059546003c43e805f001a0004551887b00762d44011832301e2016c00a81cb00090036551887b005200065518003000206a40068011005600640938273011a2a8c00182550412027c28789d880332a8c0158011001a06a4000887b004e033c40c809f0032017c0018aa30002141c2d2802d007a00fc3c4803712de047c435402d954600ec0de82e7071500ae5518001079a)) (q (ReplayFast.packedGroup 1 0x6551800f10fa017c0018aa30002250c00b803b000a172c007887d005a007c00d834a80072a8c007887d00be000c55187db001e21f400285070c06) (ReplayFast.packedGroup 0 0xbc000800900f2035a000caa3001e21f40008025019d))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1.H2 := by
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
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
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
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
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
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
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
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
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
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
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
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
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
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
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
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
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3485 := (m.bitC 16 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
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
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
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
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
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
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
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
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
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
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h44 h58 h64 h66 h90 h91 h92 h123 h126
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := posOk (f:=f) (i:=66) ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mpr h66)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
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
  have u62 := (R u126 Z3158 126)
  have u5 := Z3893
  have u69 := Z3894
  have u89 := (R u121 (R u91 (R u90 Z1265 90) 91) 121)
  have good : Claims4 f s2478313 := ⟨⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u5 5),Z3969,(R (R (R u1 Z18 1) u2 2) u5 5),(R (R (R u1 Z18 1) u2 2) u5 5)⟩,(R u71 Z1171 71),Z2259,Z3052⟩,⟨⟨Z479,Z4079,Z479,Z479⟩,(R u126 Z1536 126),Z2418,Z3315⟩,⟨(R u7 Z723 7),Z1773,Z2649,Z3610⟩,⟨(R u91 Z948 91),Z2022,Z2780,Z3823⟩⟩,⟨⟨⟨Z161,Z3989,Z161,Z161⟩,Z1215,Z2275,(R u126 Z3186 126)⟩,⟨⟨(R u91 Z538 91),Z4111,(R u91 Z538 91),(R u91 Z538 91)⟩,Z1568,Z2468,Z3352⟩,⟨Z764,Z1847,Z2665,Z3656⟩,⟨Z995,Z2059,Z2808,Z3866⟩⟩,⟨⟨⟨Z293,Z4009,Z293,Z293⟩,(R (R u90 (R Z1339 u89 89) 90) u122 122),Z2333,Z3231⟩,⟨⟨(R Z597 u92 92),Z4131,(R Z597 u92 92),(R Z597 u92 92)⟩,Z1607,Z2568,Z3425⟩,⟨Z794,(R u101 Z1891 101),Z2687,Z3716⟩,⟨Z1032,(R Z2164 u122 122),Z2843,Z3915⟩⟩,⟨⟨⟨(R u71 Z365 71),Z4060,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1475,(R u126 Z2371 126),(R u126 Z3294 126)⟩,⟨⟨Z675,Z4149,Z675,Z675⟩,Z1712,(R (R Z2618 u49 49) u59 59),Z3477⟩,⟨Z865,(R u101 Z1937 101),(R u101 Z2732 101),Z3763⟩,⟨Z1100,Z2205,Z2896,Z3949⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z66 65) 66),Z3973,(R u66 (R u65 Z66 65) 66),(R u66 (R u65 Z66 65) 66)⟩,Z1182,Z2263,(R (R (R Z3101 u92 92) u122 122) u123 123)⟩,⟨⟨(R u90 (R u66 Z483 66) 90),Z4091,(R u90 (R u66 Z483 66) 90),(R u90 (R u66 Z483 66) 90)⟩,(R u126 Z1541 126),Z2432,Z3321⟩,⟨(R u71 Z739 71),(R (R Z1813 u67 67) u97 97),Z2653,Z3616⟩,⟨Z970,Z2030,(R u126 Z2788 126),Z3828⟩⟩,⟨⟨⟨(R u66 Z183 66),Z3993,(R u66 Z183 66),(R u66 Z183 66)⟩,Z1227,(R (R Z2299 u41 41) u61 61),(R u126 Z3193 126)⟩,⟨⟨(R Z568 u44 44),Z4116,(R Z568 u44 44),(R Z568 u44 44)⟩,(R u91 Z1584 91),Z2483,Z3375⟩,⟨Z771,Z1854,Z2675,Z3663⟩,⟨Z1003,(R u121 Z2102 121),Z2815,Z3881⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z4013,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R (R (R u91 (R Z1389 u89 89) 91) u92 92) u123 123),Z2344,(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z605,Z4135,Z605,Z605⟩,Z1627,Z2577,Z3433⟩,⟨Z801,(R u101 Z1901 101),Z2691,Z3722⟩,⟨Z1058,(R Z2169 u122 122),Z2858,Z3925⟩⟩,⟨⟨⟨(R u71 Z369 71),Z4065,(R u71 Z369 71),(R u71 Z369 71)⟩,(R Z1498 u89 89),Z2377,Z3298⟩,⟨⟨Z690,Z4154,Z690,Z690⟩,(R Z1734 u2 2),Z2624,Z3509⟩,⟨Z903,(R u101 Z1941 101),(R u101 Z2740 101),Z3780⟩,⟨Z1124,(R Z2220 u123 123),Z2907,Z3953⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z71 65) 66),Z3977,(R u66 (R u65 Z71 65) 66),(R u66 (R u65 Z71 65) 66)⟩,Z1194,Z2267,(R u126 (R u121 Z3136 121) 126)⟩,⟨⟨Z493,Z4103,Z493,Z493⟩,(R u126 (R u90 Z1545 90) 126),(R Z2457 u44 44),Z3328⟩,⟨(R u71 Z746 71),Z1831,Z2657,Z3620⟩,⟨Z981,Z2048,(R u126 Z2793 126),Z3832⟩⟩,⟨⟨⟨Z261,Z3998,Z261,Z261⟩,Z1231,(R u101 Z2311 101),(R u126 Z3200 126)⟩,⟨⟨(R Z572 u44 44),Z4120,(R Z572 u44 44),(R Z572 u44 44)⟩,(R u91 Z1590 91),Z2487,Z3386⟩,⟨Z775,Z1867,Z2679,Z3690⟩,⟨(R Z1018 u92 92),(R (R Z2139 u41 41) u44 44),Z2829,Z3885⟩⟩,⟨⟨⟨(R u71 Z330 71),Z4051,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1411,(R u126 Z2358 126),(R Z3258 u123 123)⟩,⟨⟨Z635,Z4140,Z635,Z635⟩,(R Z1631 u64 64),(R Z2588 u122 122),Z3439⟩,⟨Z807,(R u37 Z1907 37),Z2697,Z3753⟩,⟨Z1076,(R (R (R Z2193 u41 41) u44 44) u59 59),(R Z2883 u64 64),Z3937⟩⟩,⟨⟨⟨(R u1 Z398 1),Z4070,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1508,Z2388,(R u126 Z3303 126)⟩,⟨⟨Z702,Z4159,Z702,Z702⟩,Z1750,Z2639,Z3515⟩,⟨(R u90 (R u66 Z907 66) 90),(R u37 (R u7 Z1971 7) 37),Z2753,Z3791⟩,⟨(R u7 Z1148 7),Z2251,Z2911,Z3957⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3984,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1199,Z2271,(R u121 Z3143 121)⟩,⟨⟨(R Z514 u27 27),Z4107,(R Z514 u27 27),(R Z514 u27 27)⟩,Z1556,Z2462,Z3337⟩,⟨Z758,(R Z1843 u44 44),Z2661,Z3647⟩,⟨Z991,Z2053,(R u126 Z2799 126),Z3861⟩⟩,⟨⟨⟨(R u66 Z286 66),Z4005,(R u66 Z286 66),(R u66 Z286 66)⟩,(R (R u90 (R Z1335 u89 89) 90) u92 92),(R u101 Z2320 101),(R u126 (R Z3207 u122 122) 126)⟩,⟨⟨(R Z593 u92 92),Z4125,(R Z593 u92 92),(R Z593 u92 92)⟩,(R u91 Z1597 91),(R (R Z2537 u81 81) u97 97),Z3403⟩,⟨Z779,(R u37 Z1879 37),Z2683,Z3708⟩,⟨Z1023,Z2154,Z2834,Z3899⟩⟩,⟨⟨⟨Z334,Z4056,Z334,Z334⟩,Z1447,Z2366,(R Z3263 u123 123)⟩,⟨⟨Z652,Z4144,Z652,Z652⟩,(R Z1657 u92 92),(R Z2593 u122 122),Z3454⟩,⟨(R u1 Z817 1),(R u101 Z1932 101),(R u37 Z2710 37),Z3759⟩,⟨Z1094,Z2198,Z2887,Z3944⟩⟩,⟨⟨⟨Z447,Z4074,Z447,Z447⟩,(R u90 Z1532 90),Z2408,Z3307⟩,⟨⟨(R u7 Z713 7),Z4166,(R u7 Z713 7),(R u7 Z713 7)⟩,Z1755,(R Z2645 u123 123),Z3536⟩,⟨Z921,(R u101 (R u71 Z1997 71) 101),Z2765,Z3806⟩,⟨(R u71 Z1163 71),Z2255,(R (R (R u121 (R Z2945 u89 89) 121) u122 122) u123 123),Z3964⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u66 (R u65 Z63 65) 66),Z3970,(R u66 (R u65 Z63 65) 66),(R u66 (R u65 Z63 65) 66)⟩,(R u71 Z1172 71),Z2260,(R (R (R Z3077 u44 44) u59 59) u64 64)⟩,⟨⟨(R u90 (R u66 Z480 66) 90),Z4085,(R u90 (R u66 Z480 66) 90),(R u90 (R u66 Z480 66) 90)⟩,(R u90 Z1537 90),Z2420,Z3317⟩,⟨Z728,Z1787,Z2650,Z3613⟩,⟨(R u91 Z952 91),Z2025,(R u126 Z2781 126),Z3824⟩⟩,⟨⟨⟨(R Z164 u2 2),Z3990,(R Z164 u2 2),(R Z164 u2 2)⟩,Z1217,Z2276,(R u126 Z3187 126)⟩,⟨⟨(R (R Z541 u67 67) u73 73),Z4113,(R (R Z541 u67 67) u73 73),(R (R Z541 u67 67) u73 73)⟩,Z1569,Z2473,Z3353⟩,⟨Z768,Z1848,Z2666,Z3658⟩,⟨Z996,Z2060,Z2810,Z3868⟩⟩,⟨⟨⟨(R u7 Z306 7),Z4010,(R u7 Z306 7),(R u7 Z306 7)⟩,(R (R (R u90 Z1340 90) u92 92) u122 122),Z2336,(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨⟨(R Z598 u92 92),Z4132,(R Z598 u92 92),(R Z598 u92 92)⟩,Z1609,Z2571,Z3427⟩,⟨Z797,(R u101 Z1892 101),Z2688,Z3718⟩,⟨Z1034,(R Z2166 u122 122),Z2847,Z3918⟩⟩,⟨⟨⟨(R u71 Z366 71),Z4061,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1476,(R u126 Z2372 126),Z3295⟩,⟨⟨Z676,Z4150,Z676,Z676⟩,Z1723,(R Z2619 u59 59),Z3485⟩,⟨Z871,(R u101 Z1938 101),(R u101 Z2734 101),Z3764⟩,⟨Z1102,Z2207,Z2897,Z3950⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z67 65) 66),Z3974,(R u66 (R u65 Z67 65) 66),(R u66 (R u65 Z67 65) 66)⟩,Z1184,Z2264,(R (R (R Z3102 u92 92) u122 122) u123 123)⟩,⟨⟨(R u66 Z484 66),Z4095,(R u66 Z484 66),(R u66 Z484 66)⟩,(R u126 Z1542 126),Z2434,Z3322⟩,⟨(R u71 Z740 71),(R (R Z1814 u67 67) u97 97),Z2654,Z3617⟩,⟨Z973,Z2031,(R u126 Z2790 126),Z3829⟩⟩,⟨⟨⟨Z186,Z3994,Z186,Z186⟩,Z1228,(R u101 Z2304 101),(R u126 Z3194 126)⟩,⟨⟨(R Z569 u44 44),Z4117,(R Z569 u44 44),(R Z569 u44 44)⟩,(R u91 Z1585 91),Z2484,Z3382⟩,⟨Z772,Z1855,Z2676,Z3665⟩,⟨Z1006,(R (R Z2112 u73 73) u97 97),Z2817,Z3882⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4014,(R u71 Z320 71),(R u71 Z320 71)⟩,(R (R (R u91 (R Z1390 u89 89) 91) u92 92) u123 123),Z2347,Z3246⟩,⟨⟨Z609,Z4136,Z609,Z609⟩,(R Z1628 u64 64),Z2579,Z3434⟩,⟨Z802,(R u101 (R (R Z1904 u69 69) u97 97) 101),Z2692,Z3724⟩,⟨(R (R Z1070 u69 69) u81 81),Z2170,Z2859,Z3927⟩⟩,⟨⟨⟨(R u71 Z370 71),Z4067,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1500,Z2382,Z3299⟩,⟨⟨Z691,Z4155,Z691,Z691⟩,(R Z1735 u2 2),Z2627,Z3510⟩,⟨(R u90 (R u66 Z904 66) 90),Z1957,(R u101 Z2742 101),Z3784⟩,⟨Z1126,(R Z2221 u123 123),Z2908,Z3954⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3979,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1195,Z2268,(R u126 (R u121 Z3137 121) 126)⟩,⟨⟨Z494,Z4104,Z494,Z494⟩,(R u126 Z1546 126),(R (R Z2458 u44 44) u64 64),Z3331⟩,⟨(R u71 Z748 71),Z1834,Z2658,Z3632⟩,⟨Z982,Z2049,(R u126 Z2794 126),Z3854⟩⟩,⟨⟨⟨Z267,Z4001,Z267,Z267⟩,Z1232,(R u101 Z2313 101),(R u126 Z3204 126)⟩,⟨⟨Z576,Z4121,Z576,Z576⟩,(R u91 Z1591 91),(R u121 Z2516 121),Z3388⟩,⟨Z776,Z1869,Z2680,Z3691⟩,⟨(R Z1020 u92 92),Z2144,Z2830,Z3886⟩⟩,⟨⟨⟨(R u71 Z331 71),Z4053,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1412,(R u126 Z2361 126),(R Z3259 u123 123)⟩,⟨⟨(R (R Z646 u69 69) u73 73),Z4141,(R (R Z646 u69 69) u73 73),(R (R Z646 u69 69) u73 73)⟩,(R Z1632 u64 64),(R Z2589 u122 122),Z3441⟩,⟨Z808,(R u37 Z1908 37),Z2699,Z3756⟩,⟨Z1079,(R (R (R Z2194 u41 41) u44 44) u59 59),(R Z2884 u64 64),Z3939⟩⟩,⟨⟨⟨(R (R Z410 u25 25) u41 41),Z4071,(R (R Z410 u25 25) u41 41),(R (R Z410 u25 25) u41 41)⟩,Z1514,Z2389,(R u126 Z3304 126)⟩,⟨⟨Z703,Z4161,Z703,Z703⟩,Z1752,(R Z2641 u123 123),Z3517⟩,⟨(R u90 Z908 90),(R u37 (R u7 Z1973 7) 37),Z2754,Z3792⟩,⟨(R u7 Z1149 7),Z2252,(R u121 Z2939 121),Z3959⟩⟩⟩,⟨⟨⟨⟨Z141,Z3985,Z141,Z141⟩,Z1200,Z2272,(R u121 Z3144 121)⟩,⟨⟨(R Z519 u27 27),Z4108,(R Z519 u27 27),(R Z519 u27 27)⟩,Z1557,Z2463,Z3339⟩,⟨Z759,(R Z1844 u44 44),Z2662,Z3651⟩,⟨Z992,Z2054,Z2802,Z3862⟩⟩,⟨⟨⟨Z287,Z4006,Z287,Z287⟩,(R (R (R u90 (R Z1336 u89 89) 90) u92 92) u122 122),Z2325,(R u126 (R Z3209 u122 122) 126)⟩,⟨⟨Z594,Z4126,Z594,Z594⟩,(R u91 Z1598 91),Z2541,Z3413⟩,⟨Z788,(R u37 Z1880 37),Z2684,Z3710⟩,⟨Z1025,Z2156,Z2837,Z3901⟩⟩,⟨⟨⟨(R u7 Z335 7),Z4057,(R u7 Z335 7),(R u7 Z335 7)⟩,Z1461,(R u126 Z2367 126),(R u126 Z3291 126)⟩,⟨⟨Z664,Z4146,Z664,Z664⟩,(R Z1658 u92 92),Z2594,Z3458⟩,⟨(R u1 Z823 1),(R u101 Z1933 101),(R u37 Z2716 37),Z3760⟩,⟨Z1095,Z2200,Z2888,Z3945⟩⟩,⟨⟨⟨Z453,Z4075,Z453,Z453⟩,(R u126 (R u90 Z1533 90) 126),Z2411,Z3308⟩,⟨(R u7 Z716 7),(R u66 Z1757 66),(R Z2646 u123 123),Z3540⟩,⟨Z924,(R u101 (R u71 Z1999 71) 101),Z2766,Z3808⟩,⟨(R u71 Z1165 71),Z2256,(R u58 (R u57 Z2948 57) 58),Z3965⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u66 (R u65 Z64 65) 66),Z3971,(R u66 (R u65 Z64 65) 66),(R u66 (R u65 Z64 65) 66)⟩,(R u71 Z1174 71),Z2261,(R (R Z3099 u122 122) u123 123)⟩,⟨⟨(R u66 Z481 66),Z4087,(R u66 Z481 66),(R u66 Z481 66)⟩,(R u90 Z1538 90),Z2427,Z3318⟩,⟨(R u71 Z733 71),Z1788,Z2651,Z3614⟩,⟨(R u91 Z961 91),Z2028,Z2783,Z3826⟩⟩,⟨⟨⟨(R u66 Z179 66),Z3991,(R u66 Z179 66),(R u66 Z179 66)⟩,Z1223,(R u37 Z2278 37),(R u126 Z3188 126)⟩,⟨⟨Z546,Z4114,Z546,Z546⟩,(R Z1579 u27 27),Z2481,Z3372⟩,⟨Z769,Z1849,Z2667,Z3660⟩,⟨Z999,(R u121 Z2093 121),Z2811,Z3875⟩⟩,⟨⟨⟨(R u7 Z315 7),Z4011,(R u7 Z315 7),(R u7 Z315 7)⟩,(R u91 Z1384 91),Z2340,(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨⟨Z599,Z4133,Z599,Z599⟩,Z1611,Z2573,Z3430⟩,⟨Z799,(R u101 Z1895 101),Z2689,Z3719⟩,⟨Z1038,(R Z2167 u122 122),Z2855,Z3921⟩⟩,⟨⟨⟨(R u71 Z367 71),Z4062,(R u71 Z367 71),(R u71 Z367 71)⟩,(R Z1495 u89 89),(R u126 Z2374 126),Z3296⟩,⟨⟨Z678,Z4152,Z678,Z678⟩,Z1724,Z2621,Z3501⟩,⟨Z877,(R u101 Z1939 101),(R u101 Z2736 101),Z3775⟩,⟨Z1109,(R Z2217 u123 123),Z2903,Z3951⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z69 65) 66),Z3975,(R u66 (R u65 Z69 65) 66),(R u66 (R u65 Z69 65) 66)⟩,Z1191,Z2265,(R (R Z3104 u92 92) u122 122)⟩,⟨⟨(R u90 Z485 90),Z4097,(R u90 Z485 90),(R u90 Z485 90)⟩,(R u90 Z1543 90),Z2435,Z3325⟩,⟨(R u71 Z742 71),(R (R Z1817 u67 67) u97 97),Z2655,Z3618⟩,⟨Z976,Z2033,Z2791,Z3830⟩⟩,⟨⟨⟨Z187,Z3995,Z187,Z187⟩,Z1229,(R u101 Z2307 101),(R u126 Z3198 126)⟩,⟨⟨(R Z570 u44 44),Z4118,(R Z570 u44 44),(R Z570 u44 44)⟩,(R u91 Z1586 91),Z2485,Z3384⟩,⟨Z773,Z1865,Z2677,Z3670⟩,⟨Z1009,Z2117,Z2821,Z3883⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4016,(R u71 Z321 71),(R u71 Z321 71)⟩,(R (R (R u91 (R Z1391 u89 89) 91) u92 92) u123 123),(R Z2354 u62 62),Z3251⟩,⟨⟨Z612,Z4137,Z612,Z612⟩,(R Z1629 u64 64),Z2580,Z3436⟩,⟨Z803,Z1905,Z2693,Z3733⟩,⟨(R (R Z1072 u69 69) u81 81),Z2188,(R Z2880 u64 64),Z3931⟩⟩,⟨⟨⟨Z386,Z4068,Z386,Z386⟩,Z1502,Z2383,(R u126 Z3301 126)⟩,⟨⟨Z694,Z4157,Z694,Z694⟩,(R Z1737 u2 2),Z2630,Z3512⟩,⟨(R u90 Z905 90),Z1958,(R u101 Z2745 101),Z3787⟩,⟨Z1128,(R Z2222 u123 123),Z2909,Z3955⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3980,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1196,Z2269,(R u126 (R u121 Z3138 121) 126)⟩,⟨⟨Z497,Z4105,Z497,Z497⟩,Z1553,(R (R Z2460 u44 44) u64 64),Z3333⟩,⟨(R u71 Z749 71),(R Z1839 u44 44),Z2659,Z3633⟩,⟨Z986,Z2051,(R u126 Z2796 126),Z3858⟩⟩,⟨⟨⟨(R (R Z269 u2 2) u5 5),Z4002,(R (R Z269 u2 2) u5 5),(R (R Z269 u2 2) u5 5)⟩,Z1234,(R u101 Z2316 101),(R u126 (R Z3205 u122 122) 126)⟩,⟨⟨Z577,Z4123,Z577,Z577⟩,(R u91 Z1592 91),(R u121 Z2519 121),Z3390⟩,⟨Z777,Z1870,Z2681,Z3696⟩,⟨(R Z1021 u92 92),Z2145,Z2832,Z3895⟩⟩,⟨⟨⟨(R u71 Z332 71),Z4054,(R u71 Z332 71),(R u71 Z332 71)⟩,Z1413,Z2362,(R Z3260 u123 123)⟩,⟨⟨(R (R Z647 u69 69) u73 73),Z4142,(R (R Z647 u69 69) u73 73),(R (R Z647 u69 69) u73 73)⟩,(R Z1654 u92 92),(R Z2591 u122 122),Z3451⟩,⟨Z810,(R u37 Z1912 37),Z2700,Z3757⟩,⟨Z1087,(R (R Z2195 u44 44) u59 59),(R Z2885 u64 64),Z3940⟩⟩,⟨⟨⟨Z440,Z4072,Z440,Z440⟩,(R u126 Z1530 126),Z2392,(R u126 Z3305 126)⟩,⟨⟨Z704,Z4162,Z704,Z704⟩,(R u66 Z1753 66),(R Z2642 u123 123),Z3528⟩,⟨(R u90 (R u66 Z910 66) 90),(R u37 (R u7 Z1974 7) 37),Z2757,Z3801⟩,⟨Z1151,Z2253,(R u121 Z2940 121),Z3960⟩⟩⟩,⟨⟨⟨⟨Z158,Z3987,Z158,Z158⟩,Z1202,Z2273,(R u121 Z3149 121)⟩,⟨⟨(R u91 Z525 91),Z4109,(R u91 Z525 91),(R u91 Z525 91)⟩,Z1562,Z2465,Z3341⟩,⟨Z761,Z1845,Z2663,Z3652⟩,⟨Z993,Z2056,Z2806,Z3863⟩⟩,⟨⟨⟨Z288,Z4007,Z288,Z288⟩,(R (R (R u90 (R Z1337 u89 89) 90) u92 92) u122 122),Z2329,(R u126 (R Z3210 u122 122) 126)⟩,⟨⟨(R Z595 u92 92),Z4127,(R Z595 u92 92),(R Z595 u92 92)⟩,Z1603,Z2560,Z3422⟩,⟨Z790,(R u37 (R Z1888 u5 5) 37),Z2685,Z3712⟩,⟨Z1027,Z2158,Z2839,Z3907⟩⟩,⟨⟨⟨(R u7 Z341 7),Z4058,(R u7 Z341 7),(R u7 Z341 7)⟩,(R (R Z1469 u25 25) u61 61),Z2368,(R u126 Z3292 126)⟩,⟨⟨Z671,Z4147,Z671,Z671⟩,(R u37 (R u1 Z1666 1) 37),(R (R Z2615 u49 49) u59 59),Z3463⟩,⟨(R (R Z833 u25 25) u49 49),(R u101 Z1934 101),(R (R Z2722 u49 49) u61 61),Z3761⟩,⟨Z1097,Z2201,Z2891,Z3946⟩⟩,⟨⟨⟨(R (R Z465 u2 2) u26 26),Z4076,(R (R Z465 u2 2) u26 26),(R (R Z465 u2 2) u26 26)⟩,Z1534,Z2414,Z3309⟩,⟨(R u7 Z720 7),(R u66 Z1758 66),Z2647,Z3589⟩,⟨Z930,(R u101 (R u71 Z2000 71) 101),Z2769,Z3818⟩,⟨(R u71 Z1167 71),Z2257,(R u58 (R u57 Z2949 57) 58),Z3966⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u66 (R u65 Z65 65) 66),Z3972,(R u66 (R u65 Z65 65) 66),(R u66 (R u65 Z65 65) 66)⟩,(R u71 Z1175 71),Z2262,(R (R (R Z3100 u92 92) u122 122) u123 123)⟩,⟨⟨(R u90 Z482 90),Z4089,(R u90 Z482 90),(R u90 Z482 90)⟩,(R u126 (R u90 Z1539 90) 126),Z2430,Z3319⟩,⟨(R u71 Z736 71),Z1799,Z2652,Z3615⟩,⟨(R (R Z966 u67 67) u81 81),Z2029,(R u126 Z2784 126),Z3827⟩⟩,⟨⟨⟨(R u66 Z182 66),Z3992,(R u66 Z182 66),(R u66 Z182 66)⟩,Z1224,(R u37 Z2291 37),(R u126 Z3192 126)⟩,⟨⟨Z547,Z4115,Z547,Z547⟩,(R u91 Z1580 91),Z2482,Z3373⟩,⟨Z770,Z1852,Z2674,Z3661⟩,⟨Z1000,(R u121 Z2096 121),Z2813,Z3880⟩⟩,⟨⟨⟨(R u7 Z316 7),Z4012,(R u7 Z316 7),(R u7 Z316 7)⟩,(R (R u91 (R Z1388 u89 89) 91) u92 92),Z2342,(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨⟨Z602,Z4134,Z602,Z602⟩,Z1612,Z2574,Z3432⟩,⟨Z800,(R u101 Z1896 101),Z2690,Z3721⟩,⟨(R Z1049 u5 5),(R Z2168 u122 122),Z2856,Z3923⟩⟩,⟨⟨⟨(R u71 Z368 71),Z4064,(R u71 Z368 71),(R u71 Z368 71)⟩,(R Z1496 u89 89),(R u126 Z2375 126),Z3297⟩,⟨⟨Z685,Z4153,Z685,Z685⟩,Z1726,Z2623,Z3505⟩,⟨(R u90 Z901 90),(R u101 Z1940 101),(R u101 Z2738 101),Z3776⟩,⟨Z1115,(R Z2219 u123 123),Z2906,Z3952⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z70 65) 66),Z3976,(R u66 (R u65 Z70 65) 66),(R u66 (R u65 Z70 65) 66)⟩,Z1193,Z2266,(R u126 (R u121 Z3132 121) 126)⟩,⟨⟨(R u90 (R u66 Z486 66) 90),Z4101,(R u90 (R u66 Z486 66) 90),(R u90 (R u66 Z486 66) 90)⟩,(R u126 (R u90 Z1544 90) 126),(R (R Z2456 u44 44) u64 64),Z3327⟩,⟨(R u71 Z745 71),Z1818,Z2656,Z3619⟩,⟨Z978,Z2034,Z2792,Z3831⟩⟩,⟨⟨⟨Z247,Z3996,Z247,Z247⟩,Z1230,(R u101 Z2310 101),(R u126 Z3199 126)⟩,⟨⟨(R Z571 u44 44),Z4119,(R Z571 u44 44),(R Z571 u44 44)⟩,Z1588,Z2486,Z3385⟩,⟨Z774,Z1866,Z2678,Z3689⟩,⟨(R Z1017 u92 92),Z2135,Z2824,Z3884⟩⟩,⟨⟨⟨(R u71 Z322 71),Z4050,(R u71 Z322 71),(R u71 Z322 71)⟩,(R (R u91 (R Z1393 u89 89) 91) u123 123),Z2356,Z3257⟩,⟨⟨(R Z625 u5 5),Z4139,(R Z625 u5 5),(R Z625 u5 5)⟩,(R Z1630 u64 64),Z2586,Z3437⟩,⟨Z805,(R u37 Z1906 37),Z2696,Z3743⟩,⟨(R (R Z1075 u69 69) u81 81),(R (R (R Z2191 u41 41) u44 44) u59 59),(R Z2881 u64 64),Z3933⟩⟩,⟨⟨⟨(R u1 Z389 1),Z4069,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1503,Z2385,(R u126 Z3302 126)⟩,⟨⟨Z701,Z4158,Z701,Z701⟩,Z1749,Z2632,Z3514⟩,⟨(R u66 Z906 66),(R u37 (R u7 Z1962 7) 37),Z2748,Z3789⟩,⟨(R u7 Z1145 7),Z2250,Z2910,Z3956⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3983,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1197,Z2270,(R u121 Z3142 121)⟩,⟨⟨Z500,Z4106,Z500,Z500⟩,Z1555,(R (R Z2461 u44 44) u64 64),Z3335⟩,⟨(R u71 Z751 71),(R Z1842 u44 44),Z2660,Z3635⟩,⟨Z989,Z2052,(R u126 Z2797 126),Z3860⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),Z4003,(R (R Z270 u2 2) u5 5),(R (R Z270 u2 2) u5 5)⟩,(R u90 Z1331 90),(R u101 Z2317 101),(R u126 (R Z3206 u122 122) 126)⟩,⟨⟨Z581,Z4124,Z581,Z581⟩,Z1595,(R u121 Z2525 121),Z3397⟩,⟨Z778,(R u37 Z1873 37),Z2682,Z3707⟩,⟨(R Z1022 u92 92),Z2148,Z2833,Z3897⟩⟩,⟨⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),Z4055,(R u71 (R (R Z333 u67 67) u69 69) 71),(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,Z1414,(R u126 Z2365 126),(R Z3262 u123 123)⟩,⟨⟨(R (R Z651 u69 69) u73 73),Z4143,(R (R Z651 u69 69) u73 73),(R (R Z651 u69 69) u73 73)⟩,(R Z1655 u92 92),(R Z2592 u122 122),Z3452⟩,⟨(R u1 Z814 1),(R u37 Z1915 37),(R u37 Z2703 37),Z3758⟩,⟨Z1092,Z2197,Z2886,Z3941⟩⟩,⟨⟨⟨Z441,Z4073,Z441,Z441⟩,(R u90 Z1531 90),Z2394,(R u126 Z3306 126)⟩,⟨⟨Z705,Z4164,Z705,Z705⟩,(R u66 Z1754 66),(R Z2644 u123 123),Z3534⟩,⟨Z917,(R u101 (R u71 Z1988 71) 101),Z2760,Z3805⟩,⟨(R u71 Z1161 71),Z2254,(R u121 Z2942 121),Z3961⟩⟩⟩,⟨⟨⟨⟨Z160,Z3988,Z160,Z160⟩,Z1212,Z2274,(R u121 Z3150 121)⟩,⟨⟨(R u91 Z529 91),Z4110,(R u91 Z529 91),(R u91 Z529 91)⟩,Z1563,Z2466,Z3351⟩,⟨Z762,Z1846,Z2664,Z3654⟩,⟨Z994,Z2057,Z2807,Z3864⟩⟩,⟨⟨⟨(R u66 Z290 66),Z4008,(R u66 Z290 66),(R u66 Z290 66)⟩,(R (R (R u90 (R Z1338 u89 89) 90) u92 92) u122 122),Z2330,Z3211⟩,⟨⟨(R Z596 u92 92),Z4130,(R Z596 u92 92),(R Z596 u92 92)⟩,Z1606,(R Z2564 u49 49),Z3424⟩,⟨Z791,(R u101 Z1889 101),Z2686,Z3715⟩,⟨Z1028,Z2161,Z2841,Z3909⟩⟩,⟨⟨⟨Z360,Z4059,Z360,Z360⟩,(R (R Z1470 u25 25) u61 61),(R u126 Z2369 126),(R u126 Z3293 126)⟩,⟨⟨Z673,Z4148,Z673,Z673⟩,(R u37 (R u1 Z1672 1) 37),(R (R Z2616 u49 49) u59 59),Z3472⟩,⟨Z864,(R u101 Z1936 101),(R u101 Z2729 101),Z3762⟩,⟨Z1098,Z2203,Z2892,Z3948⟩⟩,⟨⟨⟨(R u90 Z478 90),Z4078,(R u90 Z478 90),(R u90 Z478 90)⟩,(R u126 Z1535 126),Z2415,Z3310⟩,⟨(R u7 Z722 7),Z1765,Z2648,Z3596⟩,⟨(R Z943 u27 27),Z2011,Z2772,Z3820⟩,⟨(R u71 Z1169 71),Z2258,(R u58 (R u57 Z2954 57) 58),Z3968⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2478313 ok2478313)
