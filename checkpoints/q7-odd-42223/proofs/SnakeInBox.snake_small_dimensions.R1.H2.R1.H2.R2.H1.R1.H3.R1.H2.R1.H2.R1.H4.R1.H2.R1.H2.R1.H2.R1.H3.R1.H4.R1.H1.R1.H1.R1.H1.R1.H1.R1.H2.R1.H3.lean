import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s2478315 : Store4 := (node (node (node (node (node (node (lf 548883) (lf 125359358771296) (lf 548883) (lf 548883)) (lf 89464347826477860678582308) (lf 117112149942421) (lf 1148555359906676926)) (node (lf 1187857) (lf 97318390276241) (lf 139103053717661) (lf 3547567)) (node (lf 84628054252200188107210760) (lf 139101174472877) (lf 1071984270166999206) (lf 12080701492)) (node (lf 88521223381137) (lf 125907840311429) (lf 1657385143260479536) (lf 13892943916))) (node (node (lf 11074084997) (lf 58827831877675) (lf 122060287918230) (lf 3449251)) (node (lf 14161191059) (lf 103915996995749) (lf 1843297) (lf 3359067)) (node (lf 102815008792731) (lf 69823216705583) (lf 15638257833) (lf 92369177608216)) (node (lf 11476967587) (lf 876623) (lf 827445) (lf 126455917625396))) (node (node (lf 22541666230281) (lf 130304007577765) (lf 14564368537) (lf 3424537)) (node (lf 99516071190675) (lf 11946737814) (lf 15369789603) (lf 3391851)) (node (lf 6936696433977169445004) (lf 17114325167) (lf 1941613) (lf 94568469331996)) (node (lf 95119098552483) (lf 7315496973) (lf 9372081034554964132026) (lf 116561118134336))) (node (node (lf 95118293049477) (lf 1450033) (lf 53332555767837) (lf 3391789)) (node (lf 7822122132367603810436) (lf 9224227824150619963546) (lf 1062977070778040516) (lf 3506557)) (node (lf 12819095703) (lf 1153027620231151776) (lf 130307497500845) (lf 102265856147496)) (node (lf 6641602578041397330052) (lf 6510223437) (lf 2089087) (lf 17047249022)))) (node (node (node (node (lf 1204357) (lf 126459138850916) (lf 1204357) (lf 1204357)) (lf 92919941079177) (lf 121510330671253) (lf 17249067233)) (node (lf 5435957257) (lf 864788446912544912) (lf 9298167940976811344028) (lf 3408201)) (node (lf 88520954929289) (lf 139100905971869) (lf 1908841) (lf 1695879)) (node (lf 123708011454621) (lf 1026937276495052932) (lf 1657384043480219696) (lf 126455380754476))) (node (node (lf 11074183301) (lf 129205167038635) (lf 1777753) (lf 3178765)) (node (lf 7748434236364146507923) (lf 103366241173668) (lf 12986944728738600452128) (lf 3408225)) (node (lf 120409073868947) (lf 106115691405471) (lf 7449976939) (lf 105563317338136)) (node (lf 15235080355) (lf 1794253) (lf 2097384) (lf 13087752250))) (node (node (lf 92919001325701) (lf 8707709974640019669132) (lf 14967087323) (lf 3195163)) (node (lf 117110136283283) (lf 35737953542169) (lf 8634112179769926238370) (lf 3441009)) (node (lf 8117414157133615890572) (lf 35738356228145) (lf 8389501029) (lf 10469531676)) (node (lf 125905692565667) (lf 15906611405) (lf 141304224768221) (lf 138551351017536))) (node (node (lf 647199) (lf 35737416605737) (lf 123709890978005) (lf 3473717)) (node (lf 10268893331) (lf 106115557187741) (lf 1062977070777794724) (lf 3408255)) (node (lf 35736342749209) (lf 581699) (lf 8523735147) (lf 11274936360)) (node (lf 11342766243) (lf 123159329751244) (lf 210015244501054) (lf 15301640271)))) (node (node (node (node (lf 1335431) (lf 139653412798566) (lf 1335431) (lf 1335431)) (lf 128104447402121) (lf 990909030104334484) (lf 141304224555201)) (node (lf 11879456905) (lf 12148170899) (lf 69825498701915) (lf 3539273)) (node (lf 972861642219094152) (lf 9298023808194401632412) (lf 7047274537) (lf 15301640199)) (node (lf 8264866511433774596240) (lf 5436399685) (lf 1859795) (lf 105565196386356))) (node (node (lf 188423) (lf 1053937981860438178) (lf 6510288921) (lf 3244303)) (node (lf 46730922074131) (lf 103366241058964) (lf 141302345490593) (lf 3514795)) (node (lf 10478164982626875818004) (lf 17114341567) (lf 15906726115) (lf 13892780056)) (node (lf 24741763391523) (lf 1794243) (lf 16980599019) (lf 125356808634426))) (node (node (lf 1155085) (lf 12819243183) (lf 14967070931) (lf 3227941)) (node (lf 99516071190661) (lf 172627486793770) (lf 130307766132963) (lf 3539313)) (node (lf 6375596055) (lf 1441187619047604256) (lf 8389500973) (lf 116558702215196)) (node (lf 125905692598437) (lf 778319) (lf 141304224653501) (lf 14228676692))) (node (node (lf 1433745) (lf 35737416572945) (lf 139103053766813) (lf 3522875)) (node (lf 10671546515) (lf 139100906021045) (lf 131407277777123) (lf 10200743943)) (node (lf 35736342700049) (lf 1859779) (lf 69826438324327) (lf 125355600674856)) (node (lf 15503532199) (lf 1794259) (lf 141304358887647) (lf 16913129596)))) (node (node (node (lf 873787397950718084) (lf 1044931881915957384) (lf 14564352151) (lf 3227907)) (node (lf 1812127763) (lf 12550824099) (lf 17114603743) (lf 3342667)) (node (lf 32437673631771) (lf 35738356244511) (lf 7047258153) (lf 16912539772)) (node (lf 8265006124671490523280) (lf 12101532535098593296392) (lf 1024101) (lf 13893009460))) (node (node (lf 1237127) (lf 11068532859376786292772) (lf 1843417) (lf 3211543)) (node (lf 46730922074117) (lf 12819161239) (lf 9445746397716005126304) (lf 3539301)) (node (lf 121508719730843) (lf 12819325087) (lf 16846282987) (lf 126454038577176)) (node (lf 55528357437477) (lf 5436448837) (lf 17114816731) (lf 12885450816))) (node (node (lf 9887797121270329483268) (lf 16040452267) (lf 1810525) (lf 3457321)) (node (lf 117108525670533) (lf 138001528610971) (lf 130307766132933) (lf 3219847)) (node (lf 14966595743) (lf 141300197744817) (lf 130307900350637) (lf 138548935098396)) (node (lf 99517413499013) (lf 1827023) (lf 1153060609606910140) (lf 15436636262))) (node (node (lf 1433759) (lf 97318524526761) (lf 139103322218701) (lf 3440961)) (node (lf 84626873552489231146975240) (lf 106115557138605) (lf 128108608413863) (lf 11274616839)) (node (lf 106113677910173) (lf 6778691653) (lf 1144045712696787118) (lf 98967589650476)) (node (lf 8486285992611741450374) (lf 6241820693) (lf 1153061709118554334) (lf 125358553464916))))) (node (node (node (node (node (lf 548899) (lf 126458870415456) (lf 548899) (lf 548899)) (lf 89464347790445215167578120) (lf 121510599237829) (lf 17249067261)) (node (lf 1140957193) (lf 106114751766673) (lf 139103053652125) (lf 3211591)) (node (lf 84628054252200188107194376) (lf 139101174472861) (lf 1044962122311188646) (lf 12483354682)) (node (lf 106113677893785) (lf 125908377182341) (lf 13577299093589848621104) (lf 116559775957036))) (node (node (lf 13221568645) (lf 10994736874783114616866) (lf 118761350283414) (lf 3482023)) (node (lf 10403111059) (lf 103915996995733) (lf 12986944728738600517712) (lf 3277149)) (node (lf 102814874558611) (lf 69823216705567) (lf 15638241449) (lf 94568200896536)) (node (lf 12013838499) (lf 12175328519692063703106) (lf 696373) (lf 138550545711156))) (node (node (lf 1677860873) (lf 8707709976289488486564) (lf 15101272217) (lf 3473689)) (node (lf 117108257235091) (lf 12752044182) (lf 15772475619) (lf 3285391)) (node (lf 8117414157133615939732) (lf 17114325151) (lf 7315742821) (lf 98966515908636)) (node (lf 99517145063587) (lf 14832738501) (lf 2072701) (lf 123158187999296))) (node (node (lf 112711552966797) (lf 3288719405) (lf 53332555702301) (lf 3522861)) (node (lf 7822230220957683957892) (lf 9224218816401005428890) (lf 1062977070778040484) (lf 3539325)) (node (lf 14966579351) (lf 1153027620231053472) (lf 139104127393965) (lf 105564391079976)) (node (lf 8412490009117514285188) (lf 794705) (lf 69826438225983) (lf 14227767375)))) (node (node (node (node (lf 1335429) (lf 138553766936676) (lf 1335429) (lf 1335429)) (lf 128104447402149) (lf 990910679573217476) (lf 17249067201)) (node (lf 5436219409) (lf 1482931) (lf 9298167940976811278492) (lf 3424585)) (node (lf 119307817394327) (lf 139100905906333) (lf 7047274597) (lf 14227767303)) (node (lf 106113677861009) (lf 1630279) (lf 2056419) (lf 138550008840236))) (node (node (lf 13221666949) (lf 102816082649251) (lf 6510288981) (lf 3195149)) (node (lf 1220629) (lf 103366241173652) (lf 12986944728738332016672) (lf 3440993)) (node (lf 981871590655615122) (lf 140200686117051) (lf 7315742763) (lf 10201096216)) (node (lf 15235113123) (lf 1925325) (lf 2097368) (lf 13893058618))) (node (node (lf 92919001391241) (lf 8707709976289488437388) (lf 14832853203) (lf 3277083)) (node (lf 86321931657349) (lf 31339638497305) (lf 1876069) (lf 3457393)) (node (lf 4228128799) (lf 11806208975238511067168) (lf 7315693645) (lf 13087506460)) (node (lf 125906229436579) (lf 15906480269) (lf 141304224768189) (lf 139650862661696))) (node (node (lf 647215) (lf 3288703017) (lf 139103322218715) (lf 3359035)) (node (lf 10671562903) (lf 139101174472891) (lf 1892455) (lf 3473791)) (node (lf 35736342732825) (lf 1614019) (lf 8523735143) (lf 13892911144)) (node (lf 127004935774371) (lf 1745107) (lf 1720444884026638398) (lf 15302516836)))) (node (node (node (node (lf 1335443) (lf 139654889193596) (lf 1335443) (lf 1335443)) (lf 792726454291169416) (lf 990910679573102740) (lf 17248821441)) (node (lf 11879587985) (lf 1532083) (lf 69825498701855) (lf 3195211)) (node (lf 972865490711134344) (lf 9298010295745849426076) (lf 7047274537) (lf 15301927012)) (node (lf 8265006124671624773784) (lf 5436383241) (lf 1859763) (lf 12080144436))) (node (node (lf 319495) (lf 1053944579064422562) (lf 15101272277) (lf 3260687)) (node (lf 29139004497941) (lf 12819259559) (lf 123709890961569) (lf 3539297)) (node (lf 10478164982626875768844) (lf 140200686117039) (lf 16846266603) (lf 116558433779736)) (node (lf 55528357404707) (lf 1925315) (lf 16980599003) (lf 126456320278586))) (node (node (lf 24740957921293) (lf 16040468655) (lf 16846151899) (lf 3227943)) (node (lf 117108257235077) (lf 172627486793754) (lf 128108474425541) (lf 3252619)) (node (lf 10805829787) (lf 11806208975238511067168) (lf 7315497005) (lf 123155772080156)) (node (lf 99517145063557) (lf 909391) (lf 141304224522429) (lf 15033983072))) (node (node (lf 1695889) (lf 4362477609) (lf 123709890928845) (lf 3350935)) (node (lf 1237139) (lf 103916399599773) (lf 128108608643271) (lf 10201653272)) (node (lf 53328528744465) (lf 1613893) (lf 69826438291503) (lf 126455112319016)) (node (lf 11745419427) (lf 1728659) (lf 141304358887615) (lf 17046683727)))) (node (node (node (lf 1089541) (lf 1044931881915941000) (lf 14967054487) (lf 3285391)) (node (lf 10134659219) (lf 12550824083) (lf 15101321375) (lf 3375445)) (node (lf 50031738724379) (lf 69823350956091) (lf 860201) (lf 17046683655)) (node (lf 2617548835) (lf 12101532535098593280008) (lf 1024085) (lf 116560312827956))) (node (node (lf 1368199) (lf 11068532859376786243596) (lf 15101272217) (lf 3277079)) (node (lf 46732801155093) (lf 104465551376534) (lf 9445746396616225063072) (lf 3359079)) (node (lf 103914654638229) (lf 17114325179) (lf 16040943787) (lf 138548666662936)) (node (lf 55528894308389) (lf 6241787981) (lf 17114816699) (lf 13087801408))) (node (node (lf 95117487743109) (lf 12819226791) (lf 53332555817045) (lf 3506473)) (node (lf 117110136348821) (lf 7010609527555859234970) (lf 130307766132901) (lf 3391869)) (node (lf 10671579287) (lf 141300197744801) (lf 139104127639725) (lf 139648446742556)) (node (lf 125906229502117) (lf 1958095) (lf 1153060609606779068) (lf 16912449603))) (node (node (lf 1695903) (lf 106114751783085) (lf 139103322218653) (lf 3473729)) (node (lf 84628054144109948558278664) (lf 106115557138589) (lf 131407143526599) (lf 11275395112)) (node (lf 123705863954589) (lf 6778560517) (lf 1144045712428351662) (lf 102266124582956)) (node (lf 1384489) (lf 12544200349672429617172) (lf 1153061709118554302) (lf 126458065109076))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 138553498501216) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 89464347826477860678582280) (lf 121510599237781) (lf 141304359002337)) (node (lf 5435957261) (lf 106114751733905) (lf 9298167940976811344076) (lf 3342663)) (node (lf 84122774184073) (lf 103915996946589) (lf 1071984270166769830) (lf 12886007872)) (node (lf 106113677893777) (lf 954875284410613892) (lf 1657385143260282928) (lf 123156845821996))) (node (node (lf 11074117765) (lf 102816082665643) (lf 122060287819926) (lf 3514795)) (node (lf 14161207443) (lf 99517816152213) (lf 106389051217826615441096736) (lf 3318163)) (node (lf 120407060603027) (lf 12953575611) (lf 128108541542568) (lf 98966247473176)) (node (lf 15235063971) (lf 1695949) (lf 17248887001) (lf 139650057355316))) (node (node (lf 2751668233) (lf 8707655931444491223180) (lf 6376104027) (lf 3490073)) (node (lf 99516339626131) (lf 104465551376534) (lf 15504007331) (lf 3375473)) (node (lf 8117414157133615939724) (lf 9371810785588751483038) (lf 8389501035) (lf 102265050841116)) (node (lf 125905424130211) (lf 15906480325) (lf 208915598770268) (lf 125357211287616))) (node (node (lf 918828891648401540) (lf 35737416622121) (lf 68725987057693) (lf 3391797)) (node (lf 1237015) (lf 9224227823600260169882) (lf 1044961022799544484) (lf 3359103)) (node (lf 14966841503) (lf 1153027620096835744) (lf 1067481769849749676) (lf 11274838056)) (node (lf 1368103) (lf 6510223377) (lf 210015244632158) (lf 14228774996)))) (node (node (node (node (lf 1597573) (lf 139653278580836) (lf 1597573) (lf 1597573)) (lf 97318121824393) (lf 990910679573217428) (lf 17249050849)) (node (lf 10805715085) (lf 12550840499) (lf 9298167940976408625308) (lf 3457353)) (node (lf 720660063086346376) (lf 7084401006900703232156) (lf 7047274597) (lf 14228185172)) (node (lf 123705863905425) (lf 12027736546106338197510) (lf 2056403) (lf 139649520484396))) (node (node (lf 13221798021) (lf 129205167055019) (lf 53332287332377) (lf 3162383)) (node (lf 15944596496403) (lf 99517749035156) (lf 12986944727638820388896) (lf 3473761)) (node (lf 981886983952621714) (lf 12953575599) (lf 1630363545496281130) (lf 13087473688)) (node (lf 8338730055520019054755) (lf 1794255) (lf 1900760) (lf 116560715481146))) (node (node (lf 684626317392527492) (lf 11879702699) (lf 16846135515) (lf 3391773)) (node (lf 99516339658901) (lf 35737953443865) (lf 59930162274341) (lf 3482023)) (node (lf 2080595991) (lf 1441187619047669808) (lf 7315693613) (lf 10469629980)) (node (lf 99517413531813) (lf 663631) (lf 139105067180221) (lf 1695939))) (node (node (lf 9961593105864873607174) (lf 4362477613) (lf 139103053766869) (lf 3391803)) (node (lf 10671562903) (lf 103916399665325) (lf 1612349146718330950) (lf 3506559)) (node (lf 53328528777241) (lf 1630403) (lf 7449927727) (lf 116559507521576)) (node (lf 11745435815) (lf 14698586323) (lf 141304358985951) (lf 15436734566)))) (node (node (node (lf 1597587) (lf 1044931881915957412) (lf 14967054547) (lf 1157564759124213952)) (node (lf 14027071633) (lf 1466531) (lf 15101321435) (lf 3244363)) (node (lf 972865490711117960) (lf 1564735) (lf 860261) (lf 15436144742)) (node (lf 8265006124671624773776) (lf 12101532535098593296452) (lf 1728691) (lf 13087703092))) (node (node (lf 581639) (lf 1417261) (lf 1777877) (lf 3293455)) (node (lf 46731190542357) (lf 12819259543) (lf 9445746397716005191888) (lf 3391845)) (node (lf 121506840682651) (lf 140200686117023) (lf 15906726059) (lf 123155503644696)) (node (lf 29140078370853) (lf 1925339) (lf 16980598971) (lf 138550948364346))) (node (node (lf 42334217805837) (lf 11745452199) (lf 14967070875) (lf 3408169)) (node (lf 117110136316053) (lf 1414164371814563866) (lf 128108474425509) (lf 3449251)) (node (lf 10805829783) (lf 1441187618644951072) (lf 59930162339885) (lf 125354795368476)) (node (lf 125906229469349) (lf 1712335) (lf 139104127525053) (lf 15301640259))) (node (node (lf 1302663) (lf 3288670225) (lf 139103322218709) (lf 3375425)) (node (lf 1302679) (lf 139100906021037) (lf 128108608643239) (lf 10469212167)) (node (lf 53330676293657) (lf 5704884293) (lf 140203773452463) (lf 138549740404776)) (node (lf 15503515811) (lf 1744981) (lf 141304358756543) (lf 17047347326)))) (node (node (node (lf 4630618117) (lf 1400875) (lf 14564253847) (lf 3326211)) (node (lf 10403094675) (lf 1482805) (lf 17114587355) (lf 3391829)) (node (lf 10404368998033204142098) (lf 69823350956079) (lf 15638257893) (lf 17046757502)) (node (lf 2885984291) (lf 647245) (lf 1024053) (lf 123157382692916))) (node (node (lf 1630343) (lf 97318390292645) (lf 1777817) (lf 3326231)) (node (lf 46732801187861) (lf 12752142502) (lf 15504023779) (lf 3457383)) (node (lf 121506840682645) (lf 140200551866543) (lf 16846250155) (lf 139648178307096)) (node (lf 55528894341157) (lf 5436448781) (lf 16846250171) (lf 12885549120))) (node (node (lf 95118293082253) (lf 16040452263) (lf 53332555767885) (lf 3522857)) (node (lf 117110136283269) (lf 9224227824150620029098) (lf 128108474179749) (lf 3416479)) (node (lf 12819095707) (lf 869299194305052832) (lf 139104127590605) (lf 94569274638376)) (node (lf 125905692565637) (lf 1712209) (lf 1139548160517701820) (lf 16913031292))) (node (node (lf 1695919) (lf 106114751783081) (lf 139103053717709) (lf 3506497)) (node (lf 84628054252200188107210772) (lf 139101174472885) (lf 127008828350631) (lf 11543830572)) (node (lf 106113677910169) (lf 125908377247941) (lf 7449747505) (lf 105564659515436)) (node (lf 31339370061861) (lf 121510599237843) (lf 1153061709118423230) (lf 138552693194836))))) (node (node (node (node (node (lf 1106053) (lf 139653010145376) (lf 1106053) (lf 1106053)) (lf 89464347826477860678565896) (lf 119311307415701) (lf 141304359002305)) (node (lf 3288473609) (lf 797232803100295312) (lf 8265136760400524181660) (lf 3375433)) (node (lf 119307280507029) (lf 139100905971885) (lf 1071983720075411622) (lf 1597575)) (node (lf 123705863938193) (lf 1026932878448541828) (lf 1657385142991847472) (lf 125355869110316))) (node (node (lf 13221601413) (lf 102815948431523) (lf 122059885166742) (lf 3547567)) (node (lf 12013756563) (lf 103915996881045) (lf 12986944728738600517664) (lf 3375457)) (node (lf 120409073885339) (lf 106115691405487) (lf 1925227) (lf 102264782405656)) (node (lf 11476983971) (lf 1679555) (lf 17181769944) (lf 105565599039546))) (node (node (lf 92918464454789) (lf 8707709976289488486540) (lf 1558297154291458074) (lf 3522841)) (node (lf 117108525670547) (lf 35737953542185) (lf 15772442787) (lf 3408241)) (node (lf 8117414155484147122316) (lf 1581121) (lf 7315742765) (lf 105563585773596)) (node (lf 99517413499043) (lf 13758931085) (lf 141304224768237) (lf 126456722931776))) (node (node (lf 647185) (lf 4362477615) (lf 105181121517887267174711324) (lf 3424565)) (node (lf 1252017190627065862) (lf 106115557187765) (lf 1062975421309026468) (lf 3383707)) (node (lf 1318945) (lf 565315) (lf 1957999) (lf 13087604776)) (node (lf 10847144907794593103878) (lf 6510223377) (lf 210015244632126) (lf 15034081376)))) (node (node (node (node (lf 1204359) (lf 138553901154406) (lf 1204359) (lf 1204359)) (lf 128104984289447) (lf 972894631594852500) (lf 17249050817)) (node (lf 10805715081) (lf 12148170915) (lf 1826911) (lf 3490121)) (node (lf 972865490711134356) (lf 9298023808194401697964) (lf 860263) (lf 15033491552)) (node (lf 123708011454609) (lf 1035941177349128326) (lf 2056371) (lf 102266661453876))) (node (node (lf 73735) (lf 129205167022243) (lf 5973385241) (lf 3211535)) (node (lf 29138736029715) (lf 846776247694688404) (lf 141302345490653) (lf 3490145)) (node (lf 1286173) (lf 12953575583) (lf 16040960235) (lf 10201194520)) (node (lf 1351717) (lf 1925327) (lf 17114833147) (lf 123157785346106))) (node (node (lf 756683911430455428) (lf 11879702695) (lf 14832853147) (lf 3522845)) (node (lf 117108525703317) (lf 1531963) (lf 13134568226422339960868) (lf 3506545)) (node (lf 4228112411) (lf 1441187619047669792) (lf 8389501005) (lf 13892812828)) (node (lf 95119098552453) (lf 647239) (lf 141304224653533) (lf 14227767363))) (node (node (lf 1302673) (lf 3288702993) (lf 121510733455517) (lf 3506491)) (node (lf 1253527) (lf 103916399665309) (lf 1612349146718330918) (lf 3539327)) (node (lf 53330676293661) (lf 1728707) (lf 8523735087) (lf 123156577386536)) (node (lf 127005338443943) (lf 14295916691) (lf 141304358985919) (lf 16912449615)))) (node (node (node (lf 1597603) (lf 1044928033423917192) (lf 14564352199) (lf 3195139)) (node (lf 7674638256168252833928) (lf 1466515) (lf 140202833862875) (lf 3260747)) (node (lf 1269787) (lf 35738356244527) (lf 7047258153) (lf 16912449543)) (node (lf 8265006124671624741008) (lf 12101532535097922191368) (lf 137454121795762) (lf 12080242740))) (node (node (lf 1122439) (lf 11068262641749675245580) (lf 14564368537) (lf 3326223)) (node (lf 29138736029701) (lf 12013854871) (lf 9445746397716005191840) (lf 3457381)) (node (lf 121506572230805) (lf 12819325103) (lf 16040943843) (lf 125354526933016)) (node (lf 24741763391493) (lf 1053962173398220994) (lf 17114816747) (lf 139650460008506))) (node (node (lf 9887797112474236461060) (lf 12819226795) (lf 9224371956933029675162) (lf 3424553)) (node (lf 99516339626117) (lf 105016045559979) (lf 125909316706469) (lf 3187075)) (node (lf 12819112095) (lf 141300197744829) (lf 139104127639781) (lf 126454307012636)) (node (lf 125905424130181) (lf 1695943) (lf 1153060609606910172) (lf 15302418532))) (node (node (lf 1433735) (lf 4362477585) (lf 123709890928797) (lf 3408193)) (node (lf 1253401) (lf 139100906021021) (lf 131407277777063) (lf 10470088732)) (node (lf 53330676293649) (lf 6778626117) (lf 1076488969238724782) (lf 139649252048936)) (node (lf 15503581351) (lf 51132995510293) (lf 140203773386943) (lf 123159530176596)))) (node (node (node (lf 10000343173) (lf 32438747504683) (lf 122060287918278) (lf 3350935)) (node (lf 12013707411) (lf 1387139475112755220) (lf 9371954918371161129118) (lf 3473749)) (node (lf 87421711769747) (lf 69823350956063) (lf 128108608659625) (lf 85772107743256)) (node (lf 11208532131) (lf 745551) (lf 827477) (lf 125356405981236))) (node (node (lf 1677795333) (lf 130303739125901) (lf 15101272277) (lf 3408153)) (node (lf 86321931657363) (lf 12752142486) (lf 15772459235) (lf 3539303)) (node (lf 121508719763613) (lf 140200551866527) (lf 9224444023324234498218) (lf 92369446043676)) (node (lf 88255274414894044227608580) (lf 5167947789) (lf 16846119099) (lf 13893107776))) (node (node (lf 112711552868493) (lf 16040583343) (lf 68725987057749) (lf 3309867)) (node (lf 6641530511650192507012) (lf 9224227824150620029082) (lf 130307497435301) (lf 3473789)) (node (lf 14966579355) (lf 1153027620231151792) (lf 139104127590573) (lf 98967321215016)) (node (lf 125906229436549) (lf 6510223437) (lf 1153060608667254972) (lf 17046683715))) (node (node (lf 927837191354318982) (lf 106114751766697) (lf 121510330736797) (lf 3522881)) (node (lf 84628054252196339615170568) (lf 106115557073053) (lf 1071984270166999238) (lf 12080021511)) (node (lf 123708011454623) (lf 117111747289221) (lf 1657385143260479568) (lf 13087637548)) (node (lf 89462576903014139050622984) (lf 121510330785941) (lf 1153061708313116862) (lf 139652204838996))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x621d9c3b30031 0x1fa40ac1c303a6 0x19920bdc18702f6 0x188433341878dba) (w 0x199e17e85d88c43 0xe8c30c86d30d29 0x11e41db4619800a 0x1b7434e469588d6)) (q (w 0xeda40cc677102f 0x19fa40dc46d08fa 0x1b3435b467f8c4e 0x207636a86788d6f) (w 0x78a40fc1a50991 0x16aa410c0090026 0x3cc1604823887a 0x7e404d82c0904b))) (q (q (w 0x1b9c35d48278032 0x20ae22085aa9053 0x1b6a416c4350b55 0x20c633b882f8dba) (w 0x8ca419c6dd0ced 0x8ce12582470342 0x1fa41ac0ab0555 0x187c31b483780ba)) (q (w 0x1a16342863780da 0x103241cc0db055d 0x18fa41dc0c307de 0x107a332c6650dba) (w 0x1b9c33a483d87d6 0x21061f68596907f 0x1382421c55d076d 0x10d42d6484586fa)))) (q (q (q (w 0x171c42283b6908f 0x206640c83fa908b 0x1414261825f0af1 0xa2c0f882bd0a06) (w 0x212e24085dc9093 0x1402426c3eb0841 0x16cc422484f897a 0x165a422c58b0b62)) (q (w 0x77c00c485187d6 0x5ac1aa48538396 0x215e2b5858090ab 0xafa42cc5b50b2d) (w 0x32440a485b8516 0xd4a40ac2a90556 0x1b9c372485d859a 0x11840b784a690bf))) (q (q (w 0x218e29184e290c3 0xafa432c0ef0845 0x21a6149886781de 0xaa2372c83f0dc9) (w 0xaaa41fc5930ba2 0x1b12435c2910192 0x16042f2886d90be 0x21c641786c690df)) (q (w 0x1394439c4070b59 0x21de1f5842290eb 0x1b6c43cc6dd0d51 0x21ee22085ac8db7) (w 0x21f62d284dd081d 0x19f4357c6b10d5d 0x103a440c4a710ff 0x14742d44883886a))))) (q (q (q (q (w 0x221e23a840c910b 0x1762444c4350819 0x12042ed488b8b5e 0x221e21f8886911b) (w 0xd52447c4770819 0x1b6434948918cfe 0x224e03683a30c5e 0x4aa44ac6e70d89)) (q (w 0x164c272489782be 0x226e26d82a89133 0x1a9a44ec28b0551 0x22862f2889f90be) (w 0x169a451c3c309c1 0x155c42148a58a3a 0x1fdc30487fe9087 0x1e4430787a2914f))) (q (q (w 0x22ae30287c29153 0x1ea63d487030031 0x1fa456c3ef0151 0x62457c70d0fca) (w 0x20cc32647d18fa2 0x22c62c984e29067 0x22ce14f81870ced 0x1a7245ac55f0bb1)) (q (w 0x21e6256869d90f2 0x22de14880c10555 0x198245cc2fd0555 0x1b6432446618dba) (w 0x214a45dc6390c93 0x22f615482ab0182 0xb7a45fc28f0551 0x70c154432b8656)))) (q (q (q (w 0x1ad636e86b49183 0x193a461c27d00fd 0x188c334464f8c4e 0x231e0ab807e918b) (w 0xcb4161425184a2 0xca403f48c983da 0x233619885fa9197 0x233e0f482950581)) (q (w 0x1fe2468c5bb05c9 0x175a469c5a10b46 0xc1c15448d58b5e 0xf141e185d691af) (w 0x236e1a182be91b3 0x235a326c6dd0c99 0x1dd43ae88dd838e 0x23862af84e291bf))) (q (q (w 0x1382471c1c7055d 0x152446f48e5897a 0x95c03f48df8a9a 0x23a62cf879e91cf) (w 0x1ff2475c8d30f36 0x1fa476c5a30b3a 0xc9415f48ef83da 0x1aee44a86ba91e3)) (q (w 0x225610c819f0435 0xcd6199833500fd 0x23ce24083030bb5 0x23d62d885b3076d) (w 0x176a47bc33b057d 0x55c47348f985ee 0x54c473c2df05c6 0x232e19388ca91f7)))))) (q (q (q (q (q (w 0x18f41d1861f0d31 0x12041f5840c8c3f 0xb8a067c0cf0c7b 0x12642fe48fd844e) (w 0x1fa480c60511ff 0xd5219ec33d067e 0x180c2ed433f9166 0x241619b82dc9207)) (q (w 0x222a349c6930745 0x162c2ee49078c0e 0x242e2b5857e9213 0xb7a482c2251209) (w 0x1fc19cc1210672 0x94c10c490d920a 0x115424f490f84ba 0x1bc0cc491182be))) (q (q (w 0xf9c2c441938326 0x1b6430b419984ee 0x24c129807e9227 0x245e29c8596922b) (w 0x102a48cc1c509c5 0x59c1a7491b87da 0x12541f8841e923b 0x75c1c184e4892b)) (q (w 0x16cc1be83b6923f 0x176a490c40b0b62 0xbf4483492385fa 0x249e1f68410924b) (w 0x1fa490c58d1241 0xaa2494c1590126 0xd8a495c2e7051a 0x4aa496c18b050a)))) (q (q (q (w 0x24c604e892f889e 0x24ce149832505bd 0x1a52493c46d124d 0x24d62ef85d90b62) (w 0x210c2d9846b0bb5 0xb02421c2fd126a 0xf8c1cc493781de 0x8c1c249398a36)) (q (w 0x85c27184e5078a 0x24f614582c09277 0x24ee48f81d71275 0x246625e851f1231) (w 0x24fe17a82290491 0xd2c4a0c81d0c81 0xc544a2c0fd1287 0x251e16082bd01ca))) (q (q (w 0x162c25f86950bad 0x252635886448d2b 0x1a5a4a5c15b0259 0x139a30dc3a30c36) (w 0x7a415e469786fa 0x253e2ae84e2929b 0x138a084c1090425 0x9742bc49518a3e)) (q (w 0x177a4a9c50309fe 0x16aa4aac3010c1e 0x11408149578886 0x169a4adc42f12b3) (w 0x5b44ac495d8872 0x257e411873c92b3 0x16a24b0c3150579 0x18344ab49638a46))))) (q (q (q (q (w 0x10ac1bc83fa92cb 0x16b24b4c46112cf 0x28c4a5496b887a 0x10b40ba80fc9297) (w 0x25be18a82be92db 0x254a4b8c1e50401 0x254e2d885af0b16 0x16bc4b9c5a30f49)) (q (w 0x25de21e873c92eb 0x25e632c86cd0c85 0xb3402282070206 0x25f60ba897b84e6) (w 0xd3a4bfc87912cd 0xf8c256498182d6 0x261640e868a9307 0xf8c0ba839b06a6))) (q (q (w 0x16a42e582aa930f 0x207432b49898b1e 0x81c4c5c353103b 0x263e3068806931b) (w 0x6bc055897d100d 0x163c15482ab126a 0x24d62d787f50fc2 0x191410286250cb5)) (q (w 0x2d44a3810303ca 0x24d4184875b02d6 0x14242ae858f008a 0x1ddc13985ab0852) (w 0x23d44ba85a90a46 0x167c40687e10fea 0x21fc25646258b5e 0x5bc23083550c8b)))) (q (q (q (w 0xf8c45e83090eb6 0x189439e8443100e 0x16ac214871d0b1e 0x16a4291877704e6) (w 0x167c40687e112ea 0x163c45e46258b5e 0x18941668976917b 0x16a42d585230eee)) (q (w 0x18962d7859f101a 0x1e40b2828706bd 0x26c213849f00de 0xaa4155885303b6) (w 0x18943e582fd1086 0x16a4291851d071e 0x1c742d9858f0b1a 0x20344ba87e10fea))) (q (q (w 0x2562312c5af0b3e 0x76c1574843816a 0x23d60ea82a890a7 0x22f4055897d0e79) (w 0x1c743f0858f0556 0x1b5432b48bd8a36 0x251e40e8206926b 0xaa245ec1af1179)) (q (w 0x22f43bb49778b1e 0x201c215897703aa 0x25d4307860d0f96 0x172c2d7859f101a) (w 0x96c15f46258c4a 0x4c04d88270582 0x183c2d448278b1e 0x25d60f882bc917b))))))) (q (q (q (q (q (q (w 0x19624c8c67f06a1 0x163c4b046238c46 0x264e031824892c3 0x10324cac0db0555) (w 0x10d42d349978882 0x199633281029333 0x16344cdc4350815 0x18943ff85b11036)) (q (w 0x26762d787e10fea 0x16aa317c62f00d9 0xb243e5499f880e 0x26744cf88889343) (w 0x18943ff881b0b1a 0x16bc3fa85b10fc2 0x267e21f85aa933b 0x2482313c6270c8d))) (q (q (w 0x1ffc40d88450b4a 0x1fd42d887e10c4a 0x2032323c99d0b5e 0x16bc323881b8b42) (w 0x1902422c5af0f4a 0x11410346418daa 0x195e33c86d50cae 0x145c1668273069e)) (q (w 0x6bc0cf877712c2 0x1f2c0b682a9102a 0x64306860f100e 0x32406e875b0e7a) (w 0x172c3ff80db01aa 0x26743128845101a 0x163c38e87e10c8e 0x21162188958902b)))) (q (q (q (w 0x260a490c2f90551 0x5b425649598862 0xa0c13d807e92c3 0x148c2a4880c84f7) (w 0x269621c85aa9347 0x231432c49a78c26 0x23161f1839a8cb3 0xac24d4c0230099)) (q (w 0x1aac25649ab85f6 0xab42ca840e935b 0x24ce2de8932935f 0xb0415f825b118d) (w 0x26c64a08354918f 0x145c10349b38202 0xbb415749b58376 0xfac20749b7851a))) (q (q (w 0xe8e34c83a29373 0x1ffa34cc27f06bd 0x2136214842b109a 0x108c21283f1093d) (w 0x26f611381ac9377 0x8c24dfc1d709c5 0x1c0c03f49c18a76 0x12341d484889387)) (q (w 0x123625e84fe8913 0x7be0f785750a01 0x1fa2bac3e30b11 0x15da4e2c3410686) (w 0x163c29c82bd03e2 0x14e62ff85fd07b6 0x1dc24e3c2851185 0x1fa4e4c1bd036a))))) (q (q (q (q (w 0x107a4e5c32f065a 0xaf24e6c44b0892 0x3a408649cf83da 0xf6c1eb850493a3) (w 0x113422782de93a7 0xb842c782da93ab 0xb86361863285b7 0x126e076849b0849)) (q (w 0x17ea319c5670b0d 0xb72361c5bd0a5e 0xa4c4ebc5bd0452 0xa4c17989d693b3) (w 0x270e3d589c293b7 0xaee01c803b0575 0x270e4e1807f0526 0x17f24eec0ef0849))) (q (q (w 0x38a4efc44d0892 0x163c2fe40e38016 0x278e07a82be93c3 0x17944f2c48f083d) (w 0x27a62de82dc93cf 0x9424f5c22705b9 0x1b9c33542518126 0x19c634086708cd7)) (q (w 0x180230bc6170009 0x244c31c46018b76 0xb840364639800a 0x244e24c84b685c3) (w 0x24c2488c3d91221 0x16bc40a4931826e 0x96612c89c0902b 0x13221c7c36d071d)))) (q (q (q (w 0xdc440f44c986e2 0x15ee1ed857a903f 0xe222bcc3db0af1 0xdac1c3438986d6) (w 0x127e1ec849e870f 0x7e22bbc3db0aed 0xf541f441f98076 0x13601b804c87ab)) (q (w 0xe12027c037009d 0xa3c46e438586d6 0x23761ec892887d3 0x26a248ac3db1229) (w 0xcec3004929806e 0x39e01880e68c03 0x79a1c6c0350719 0xa4c48240338066))) (q (q (w 0x24162ad893e83cf 0x1a5249fc293057d 0xa3c46f469586e2 0x23ee03d88fa91bf) (w 0x2432421c42b1085 0x3449d490d8526 0x25ee28d897a9277 0x25f2413c015104d)) (q (w 0x1874002497d8a36 0x1876318806c800b 0x1b2316c62d00d9 0x1a84223406d8c6a) (w 0x14b6360852c888f 0x1a32223c6e7088d 0x1b3435e46318d9a 0x1a3636686ca8c6b)))))) (q (q (q (q (q (w 0x19b2347c6b10d1d 0x1b74296466d8dba 0x1a2e36a868a8a5b 0x1972331c6810cc5) (w 0x1b5c316465d8d02 0x18ae36c862a8c5b 0x1a4a30bc6d90c2d 0x1b4c32846818db2)) (q (w 0x194e36986528ca3 0x12036c6a500d9 0xdc400c40058ce6 0xdae1b5801886e3) (w 0x621d3c3a70031 0xdb400c436f86de 0xec61d8801886db 0x62339c7cd0031))) (q (q (w 0x1d9c00c46938efe 0x1a963f080188d43 0x62358c7d70031 0x1f6400c46bd8e96) (w 0x1b2e3ca80188d83 0x62366c7bb0031 0x1f7400c46d38e5a 0x663e980188dab)) (q (w 0xeda00ac015076d 0x5c1db400d801a 0xede38383b6802f 0xda61e783690719) (w 0xe3a1c6c7090ce5 0xf41b6438f87ae 0xede38483b686db 0x1a82339c6fd0d25)))) (q (q (q (w 0x1c7435246938df6 0x1a9638986b08d43 0x1b02358c6f70d79 0x1c343e846bd8e2a) (w 0x1b2e38086ca8d83 0x1b4a366c7050d99 0x1c6436a46d38de6 0x6638780188dab)) (q (w 0x243236bc07511f5 0x3c41346d985e6 0x1b9e218897c8dbb 0x104237bc0150d99) (w 0x5436046fd86d6 0x89c114800d0e0f 0x4a41d8470d8fca 0x1cfc0dd87548e3b))) (q (q (w 0x1d2e2c6840e8e5b 0xb6a3b3c29905c5 0x1dfe465807f0242 0x25a195c5bb0655) (w 0x1c7416f4795808e 0xf14208471d8b7e 0xa641d847bb8792 0xcec46847cd8536)) (q (w 0x12fc2cb47d18526 0x1f5e2df84568fa7 0x1f6614d89d70029 0x1f7611389e9002d) (w 0x1f8614082791385 0x151613385451125 0x81a413c58d0819 0x1bc14348d18372))))) (q (q (q (q (w 0x138c1e2838491f7 0x25f625e890d89ca 0x9b42c449a98a3a 0xf3c34283689383) (w 0x162449a86c88d0b 0x275e13585889387 0xf8c4d6c6411359 0x183c30687c293db)) (q (w 0xc5424785fc93df 0x1c1e00b870693e3 0x177c2d885b30ac6 0x10c449c49f38bb6) (w 0x543584939808a 0x543d449f5802e 0x16cc2b189f7802e 0x27e62ed85df0b62))) (q (q (w 0x118421689ed1085 0x9a41a6484382da 0x5d4139835293db 0x16224fdc9ed0f0a) (w 0xfdc25649fd8a82 0x146c1f1895b0736 0x19ca1fbc42d008a 0xfda4ffc015002e)) (q (w 0xf742c44a0182ea 0x280e28485410976 0xfde34586af07ed 0x16c42d985630019) (w 0xaaa502c5db0bbe 0x64503c291018a 0xc2c3ce83e91413 0x27e650289f89417)))) (q (q (q (w 0xaac053828f0da9 0x71c15440a78286 0x26141cd4a0d851e 0x9cc28d8986941f) (w 0x1eac4fc4987808a 0x281400b86f693f3 0x177c2b1855b0f7e 0x235a37bc5db0b66)) (q (w 0x163c37b83650482 0x1bde18385df0bb6 0x284600b80150d95 0x28142ad85630b66) (w 0x1e6418089550bb6 0x1b32509c7911152 0x285600b8015001a 0x5c00a800d0d95))) (q (q (w 0x183c30187ca942f 0x27fe00689fe9433 0xc044f9ca0513e5 0x280c2d34a1b8fca) (w 0x11428d82069407 0x1040b98102943b 0x12442498892943f 0x88c08e82d49443)) (q (w 0x1b4170865f0c96 0x88e00689f680db 0x26aa325c45d1441 0xbec0538149004a) (w 0x29e05580b50eb2 0x1cda32fc68b0d91 0x15ac2f349f78b3e 0xdcc1c583949447)))))))) (q (q (q (q (q (q (q (w 0x15042b384e109fe 0x1a34512c5890b0e 0x2892513c4bd0c62 0x171c2704a25897a) (w 0x105c1ca859706e6 0x77c2714a298716 0x15e41f9836f0a5e 0x13fc2cb81f503ee)) (q (w 0x180c14589530a06 0x1c7a4a9c51d097a 0x1b4c1fd80c508c2 0xaa4270802906e6) (w 0x7d42e585c71312 0x107420b82c10b2e 0x16b4513869f12a6 0x1cc437984bd0a3a))) (q (q (w 0x1cd421583e30516 0x15a434046f38c1a 0x9cc37989f69457 0x183c39c851b0e52) (w 0x5bc32283508de7 0xaac184871f08c2 0xf8c21586f30156 0x9cc30687350516)) (q (w 0x161a379c60f0e52 0x1bac516c68d07c6 0x1cd42b585111446 0x28be39482730e7a) (w 0x183c301860d0de6 0x180c394873d0636 0x1c8a379c7270c1e 0x28c613582730dee)))) (q (q (q (w 0xd1c2f0831b145d 0x1b3c35784ac945f 0x1624230816f1467 0x175c18485410e3e) (w 0x10a451786250bb6 0x167c39b88850e72 0x16ac21c873507c6 0x177a517c5a90a12)) (q (w 0x28bc39482fd1136 0xa2c518859f0e6e 0x12e244dc7250b52 0x1bcc44d44b987ba) (w 0x2382379c7270e4a 0x288a44dc4bd0a3a 0x28be1a688e18dca 0x159c2c04a318636))) (q (q (w 0x11741d14a358a82 0x168c37943a388b6 0x140c12e85788de7 0x76c46b4a3789fe) (w 0xa2c18d89fb1473 0x28941f1879d100e 0x24d4347867b0d92 0x146c103865b0c46)) (q (w 0x180c3068045085e 0x289628e82cd04e6 0x1e743d2831b130d 0x138c1b985d1113a) (w 0x10bc51281af09ca 0x180c30684bd0a3a 0xb341a64a25859a 0xc6c50088069477))))) (q (q (q (q (w 0x1a3c357867b1476 0x81c32d86231292 0x180c30680450a36 0x2802347c2cd04e6) (w 0x19e43458641059a 0x1e124a4c67d0d5e 0x200414581b911ae 0xd52500c1af0f3a)) (q (w 0x28040ba8949059a 0x9cc3068a250d1e 0x179c3728a3a9403 0x1e943d0856b0636) (w 0x200a372c2730c06 0x252442f88071446 0x180c3068a3b0cea 0x210c3ad4a2584e6))) (q (q (w 0xc24512831b100e 0x183434781af113a 0x280437282cd0c06 0x12f428e84e28d1f) (w 0x280612d81f88dcb 0x1bca512c2bf0582 0x9ac3be468f8d1e 0x197444e820303b6)) (q (w 0x165c34881e50b96 0x107420b8a290582 0x12f428e89530b5a 0x146c14587050f7e) (w 0x1c164f7860f07c6 0x1c14514c59f0f89 0x6e43e247058c1e 0x235c2e8877d0dca)))) (q (q (q (w 0xa2c30781af113a 0x10b402287049477 0x1b32382ca3b13de 0x3cc5124a3b818a) (w 0xa2c0e581df0d9a 0x28f635786ce944b 0x1184519ca330b0d 0x1df43a3826b02da)) (q (w 0x289444e88d70612 0xa2c4f7842d07c6 0x183c3e3856b0a22 0x127c20f4a3f9432) (w 0x28fc5144a4181ea 0x1a3c45487050c1e 0x25241aa468f8de6 0x1c160ba82cd04e6))) (q (q (w 0xfda51fc7a70f5e 0x1b4436486cf0c4e 0x7e21fbc3e30b0e 0x290e160825b033e) (w 0x28fe307860d147d 0x802522c81707f5 0x28fa523c353103a 0xd4a347c6f30d1e)) (q (w 0xb3413981751292 0x5d45058752947f 0xb341a9898113f6 0x10e428480290cae) (w 0x16ac2d482ab035e 0x284232bc2cd113a 0x16c42ef8a050ac6 0x26063cc85db0b66)))))) (q (q (q (q (q (w 0x1e741ee84390975 0x1a3428d8a3f0b12 0x26043bc89ed0cf6 0x163c4ce831b0cae) (w 0x9cc2ef85db0a82 0x5ac3a94657859a 0x2d44ad498182ea 0x19e432089490ea6)) (q (w 0x16ac21c898106aa 0x27ee16682730612 0x1e743d2862511fd 0xd340ba83150636) (w 0xde41cd4a0b86aa 0x12ec45283dd0f3e 0x146c51f879d0872 0x28c43d08045085e))) (q (q (w 0x12ee16682730636 0x25243ce84391405 0x1a3425d86250bae 0x282c33c867b0d16) (w 0xb34139865713f6 0x195e29785768977 0xb0405580e501fd 0x8140d781e5055a)) (q (w 0x285a07fc28b040e 0x15742ab89498f32 0x12ee25d86f293f7 0x1ebc501c17506a9) (w 0x16ac16682730872 0x24d402280fe9417 0x282c508c6790c82 0x16ac2d484290a12)))) (q (q (q (w 0x9cc16684bb0f1e 0x252c0a244bb8de6 0x4c0cf80e10582 0xa42b281e30796) (w 0xaac2d885b309b6 0xa2c2ef85db113a 0x14a430f494b8b52 0x46408d83c101ce)) (q (w 0x3ec2c485870132 0x189c34681310266 0x12b435986ad0c9e 0x5b4230804507c6) (w 0x10a421c87c30233 0xf0605a87bd0f72 0x14a632e862701fd 0x1d1c13583c10f4d))) (q (q (w 0x252c17e83090efa 0x1bdc2d585a90a12 0x23aa1e0c4bb0de6 0x177c2ed85b313f6) (w 0x10e408c879c8c3f 0x2d421487970f26 0x142430f83030e86 0x1de42d585a904d6)) (q (w 0xf043c8878f1426 0x46634786f30976 0x18721e0c6f71295 0xcfa25dc31d063e) (w 0x15ac1fb461f836a 0x1a3e284851d0f66 0x2872379ca410845 0x344fa46f7836a))))) (q (q (q (q (w 0x27d63df8a148f73 0x282e0f280e50589 0x176c2a088571339 0x188c50e4a138bbe) (w 0xcbc13d4a158cd2 0x46250bc36506c2 0x10c407f4a418b46 0x190449a80450a36)) (q (w 0xc6c13983530cf2 0x1fdc3ff82cd02ea 0x183c30686030f82 0x1f9418389f29493) (w 0x284650883549497 0x1f043a882cd02d6 0x252c17e830904d6 0x16ac21485a90a12))) (q (q (w 0x1ccc5248a4b0f06 0xc242ed4a498f5a 0xf0617e83c09497 0x1f0413982cb1439) (w 0x226e44d87f8949b 0x6bc0da81bb0f06 0x1fec33c8935149a 0x9cc0ba8a3106aa)) (q (w 0x180c3e087f70ffe 0x2936165860f0c1a 0x1b944ce8a310ff5 0x234c0d7855f0bae) (w 0x1d44059816b067e 0x27ce3f289f30616 0xd540ba84390fed 0x287416586230cf6)))) (q (q (q (w 0x9cc4f98783036a 0x159c2fd4a4f8596 0x15041a68581062a 0x24d42eb867b0d92) (w 0x28744ce87ff0c46 0x229428487fb1462 0x1e0c0da8a4f0b4e 0x23ac165827313e6)) (q (w 0x3438349f38f36 0x1eb44f987328e0f 0x2cc181875093e7 0x61c364829f1426) (w 0x1fec50e8655126a 0x6d428482cb0a3a 0x23ac50d878304d6 0x27cc3e085a90f36))) (q (q (w 0x1ccc524879b149a 0x17724f9ca410f5a 0x1602509c5b10aae 0x17c1194a1b90da) (w 0x14442b5886e80bf 0x196e357865a90df 0x1792191c3230bd1 0x146c2ba4a418ad6)) (q (w 0x29362d187a29493 0xbe43c54a4f8ffa 0x294e18a885a94a3 0x72c52ac0c50da9) (w 0xbec44e82ab03be 0xa452a4a578516 0x289a52ac2ab033e 0x161c2b5880f0a3a))))))) (q (q (q (q (q (q (w 0xf8c25686ad0d1a 0x1d640b684610a36 0x10b42cf880b14ae 0x296639d8613100a) (w 0x114217851b01fd 0xd3433c8641126a 0x29643e482cd0636 0xf8c4bf4a598e76)) (q (w 0x1d640b6846112ff 0x10b440586d5018a 0x20140ed81d9038e 0x29c309889d0556) (w 0x9cc3c587c905f2 0xa2c39d8a5904d6 0x1f243828804814f 0x29c409860b0c12))) (q (q (w 0x10e440240a78e76 0x11841f18a3294b3 0x15ac52c8a3382da 0x221452b880f0eb2) (w 0x16a4284859f1016 0xd9252bc5ab0852 0x2946130826b14a2 0x2c0e580e10559)) (q (w 0x202c44281f90026 0xd8412782fb0b3e 0x204c1988363057a 0xa2c39d8a5114ae) (w 0x2962528c7fd014e 0x16ac52887c90e0a 0x1cec3fe8a4f014e 0x285a053c9f30f6a)))) (q (q (q (w 0xc6c51149f38602 0x5c00a869294a3 0xc6c2f44a57801a 0x29762d1876c94b7) (w 0x192a52fc0c50d25 0x14ae13b82670a56 0x1cfc1a884611031 0xdac3ae80c504da)) (q (w 0x13840ef81db06e6 0x171c4bb898903ea 0x10742cb82c10b96 0x1dac37d8953097a) (w 0x1dbc30787630516 0x15fa325c5a50c1a 0xb4425584ad0a56 0x19c4357868d06a2))) (q (q (w 0x1bbc37686eb0cfe 0x1dcc2878a510ad6 0xaac184873e85a3 0x1d72295c0ab016a) (w 0x19fc1a8826d1472 0x14743b98a510dde 0x105c32546718636 0xb443b586fb12a6)) (q (w 0x167c3b886710b5a 0x5d4216831b07c6 0x180c3b1876f0eee 0x1da43b0860f0c1a) (w 0xa2c29587650df2 0xf061e0876285a3 0xaac1f48a0514bd 0xa2c3b583091296))))) (q (q (q (q (w 0x3841f8800c8a57 0x155c15685970142 0x175c26d84d10aba 0x167c3b886710c4a) (w 0xf04295873f02d6 0x1db439082d10b52 0x29743af828b0ed6 0x76415842d18ec2)) (q (w 0x295a295c0d70783 0xb443ba464b8ed6 0x242427340a7814e 0xc842b785e685a3) (w 0x16041f08a2a8643 0x124c19146718b12 0xf4c1e885e48647 0x18e631c80e69033))) (q (q (w 0x111e22d8491088d 0xd3a484c55f0bb9 0x12aa4a5c1690632 0x165a4a9c3cd07a2) (w 0x1d024bbc36f06e2 0xfea4c4c3070612 0x161a1dcc3bb0772 0x1f2a1ddc3cd07a6)) (q (w 0x184440348ab9156 0xa2c1554a2b8c0e 0xbf418487469473 0xc4017810094af) (w 0x298622d84a694bf 0x298e3c281db1001 0x1b4a532c3090e3d 0xd3a533c0c501ae)))) (q (q (q (w 0xf9c3174a6982de 0x802338c5890ce2 0x1ea2535c1e5035e 0x1df2536c0c501ae) (w 0x2522537c26b04e6 0x13ba538c5b10b66 0x1f943834a7383ca 0x29d60ba834e8e0f)) (q (w 0x1b5253bc48f0bd1 0x1fc400b800d002a 0x282e505820494f3 0x1402019c0330409) (w 0x66c1024a7b94d6 0x1304273419b840e 0x282e505810094fb 0x40a30ec1710c39))) (q (q (w 0x1c444494a7f8086 0x15fa388c7e90faa 0x128a540c3cd07a6 0x1d02541c3cd07a2) (w 0x76c0e58673018a 0xa2c51c82a903be 0x2a1e0228398950b 0x1d4c06280d70031)) (q (w 0x9c40b883549513 0x2a3614886d29517 0xd32490c1db1241 0x224a132c265063a) (w 0x1b0237ac6f50e92 0xcd2547c0d7018a 0x2a461b083650506 0x2a4e3ab80c50d79)))))) (q (q (q (q (q (w 0xd82223c11b088d 0x182c1b04a959396 0x71c51d4a978662 0xa2c44e82ab0052) (w 0x2a6630585a89477 0x28ea42ac27310a9 0x197c1cc4a3b860a 0x2a6e1e683cf0776)) (q (w 0x2a4a54ec28b0559 0x19ca549c75701ae 0x165a54fc741140e 0x77c26a80e10dba) (w 0xa2c28e889d1472 0x77c0e58a9e9543 0x22842514aa383b6 0x2a4617c8a909143))) (q (q (w 0x244e30484391225 0xb3405a816b12b5 0x2a9e17d82aa954b 0x7fa554c3051139) (w 0xb0454e81e5035e 0x40408180e50156 0x71c5474aab8516 0xa2c18282ab113a)) (q (w 0x2abe32086aa955b 0x139c558c02b0f51 0xac42c98291051e 0x2ace49081db05f2) (w 0x2ad614a829706d5 0x2ade3a583c3104d 0x103455cc02b070d 0x189c4ad4abb8816)))) (q (q (q (w 0x288c4094abd8d66 0x147418a8331101e 0x259c072880b057e 0x217c313881701f6) (w 0x12b435386b30d52 0xa2c216804507c6 0xb2c16687a30f92 0x2afe230816d016a)) (q (w 0x10b4291897f1015 0x290e521885a9583 0x1dd455f8abd1305 0x5b421680b51582) (w 0x25fa55ec80508c2 0x11840b6842d016a 0x164315862e957f 0x1660988133029e))) (q (q (w 0x2af20a7c4eb0a49 0xa4c478462b934a 0x190433c885491e3 0x2b0e1668ac1954a) (w 0x19ea562c28b0579 0x7941a984ef0c6a 0xa2c42d82c1062a 0x2b2601480e0958f)) (q (w 0x18ac3098ac30f91 0x73444e462b957a 0xa3417682a8957b 0x167c4054ac3839a) (w 0x18ac3ba85231597 0x2b360d382308c57 0x2b3e14d812305bd 0x2b324f5c29913d5))))) (q (q (q (q (w 0x18244d2425584aa 0x96c12e85fa959b 0x2b4e21a883c95a3 0x19ea56aca3b0ef9) (w 0x2b662c48ad78d1a 0x9b42a88adb86a2 0x2b7e1c1836a95bb 0x1ea2570c0450735)) (q (w 0x11f41114ae383be 0x2b9e2ca840c95cb 0xfbc416887d108d 0x2ba60ef81cb0f52) (w 0x140a4a3c94706a9 0xa3c56f4aeb897a 0x2b7e15689af0522 0x88a574cae91539))) (q (q (w 0x2bb63d585570aba 0x220a577c5a50bad 0x7443b04af187d6 0x183c3d3830d0dce) (w 0x1c9c50985d70166 0x1d142d684410806 0x16743da85b115da 0x1eac1be82230f1e)) (q (w 0x2bce26e81af0f5e 0x2bc457984811111 0x1e3c2ce87b5110e 0x2bbc2064af395d2) (w 0x1abc4f284a895df 0x9cc0b783550cfa 0x2bd63d783e3058e 0x1e9c57bc60f0b55)))) (q (q (q (w 0x100c240874515ea 0xe3c3b08aef08b2 0x2bcc27186e50a46 0x16c45768703110e) (w 0x2ba43c7859d0f6a 0x2bc41be8223097e 0x2222443c3eb0f56 0x1ed444383ed08da)) (q (w 0x221e574878f0b3a 0xf0c1c3802d1539 0x16843c78435081a 0xd52443c8870f62) (w 0x9cc50e4ae995ae 0x18c43564aef859a 0x261e218898695e3 0x16aa579c6030b55))) (q (q (w 0x2be614582ab0ba6 0x1622443c8871105 0x221a57dc4ad147a 0x11ac576488787d6) (w 0x177a57ec5db0bb2 0x16c4576822308f2 0x2bf63d58afd0b66 0x9a455282cd1361)) (q (w 0x18342d449b182d6 0x2a7257fc59b0f6a 0x10bc4bd8b01835e 0xbf43d380b502d6) (w 0x1d8457e83090e8a 0x166c3da860d12c6 0x168c3c7859f0f62 0x1c9a4bdc8870f5a))))))))) (q (q (q (q (q (q (q (q (w 0x1ed4306897b12ae 0x25ee44387ad0b36 0x24f4581ca0110b5 0x77c0e587a901d2) (w 0x7ec2d1878f153a 0x1eb42cf87b10a3a 0x2b8c1584b05910e 0x22e417e8291051e)) (q (w 0x2c1e30185fa95c7 0xc543db86250ace 0xb3451f868f07ee 0x2c14393827302ea) (w 0x1e9c4bd87af0a12 0x1e3c2cf87b115c6 0x1eb42cd87b50b46 0x18945834b05910e))) (q (q (w 0xc542b3856b0f6e 0xb340ba8a3f07ee 0x29a584c51104e6 0x174c1848b0b8326) (w 0x7ec14585a90556 0x167c3d88ae312f6 0x166c3da85a30f1e 0x25ac58288870f5a)) (q (w 0x1744458497b960a 0x148c4b182b1055a 0x1ec44bd876103aa 0x168c2cf87b50f1e) (w 0x221e44387ad0b36 0x1a6c42f8a530bcd 0x26c3d6846107f6 0x1ea42b58429080e)))) (q (q (q (w 0x1ecc1b9802b0b5a 0x138c37284e90982 0x2ac18485d10e8a 0x1ebc30187b7110e) (w 0x2ac4272469b8c1a 0x221c2c9809f051e 0x1ea426088749163 0x166c3d680c901ba)) (q (w 0x22c4154869b0f6a 0x13a234dc88703aa 0x5d419f487590e6 0x9b406187270592) (w 0x7440e2877b0f52 0x22c605581af0052 0xfb44cd8873110d 0x22c443a85cf15da))) (q (q (w 0x183c30687a70f5e 0x16742d187b50f5a 0x16a4443869b0f1e 0x21ce2d785968d37) (w 0x21d63d5846d15c9 0xac1b8809b0845 0x1644381840b071e 0x21d444384bd0982)) (q (w 0x24402648b1897e 0x6a44bdc215042e 0x167c21a87ac94a7 0x1a6e2d6869b0f62) (w 0x1b1442f83eb13cd 0x1ebc2b583e30afe 0x16ac301860d0f6e 0xfa43bd854d086a))))) (q (q (q (q (w 0x1eb406480dd0f52 0x16842cf87b50f1e 0x1ecc3d8838f0b32 0x1a6c28485210a46) (w 0x88a34dc8870e06 0x16cc2d88aed0d2e 0xbf447a49e78f56 0x2ac621485ac91eb)) (q (w 0x101c26081cb09c9 0x16643d6878f0f62 0x2b8e443859b0b3a 0x16a4572c60f0f4d) (w 0x2c1634d8761059a 0x1ec43d98a270c85 0xf8c584851b12b6 0x1ebc3d681750b3e))) (q (q (w 0x2ac2d3895d086a 0x1d841398b05110e 0x178c255495d8d36 0x19e4355858706a6) (w 0x40c32186410d1a 0x9cc02283e30a36 0x1ebc3db8b0d82ea 0x1e9c4ae860d0c06)) (q (w 0x221c0558b05117a 0x2576558869b0ec2 0x25743da8ae30b59 0x13040e5890c92bb) (w 0x168c2cf878f0f62 0x1c9c43d800b0f5a 0x16c443a495d92ba 0x266a558c5d90bbe)))) (q (q (q (w 0x175c2c689e709ba 0x10ac0b78afa89bb 0x3824cdc46107c6 0x4c44383091046) (w 0x1eb42d1878f0016 0xa3c0e582a9105a 0x168c2cf878f0f62 0x1b1a571c82d0f5a)) (q (w 0x161c2308373148a 0xf8c215874509ce 0x1ecc18485d10ad6 0x13040e5851d0552) (w 0x167c3c787b1051e 0x142444380ab0b46 0x1edc30687af12ba 0x183c3d382730c06))) (q (q (w 0x2916571869b0ec2 0x79418a82950579 0x20a442f84ef0bce 0x14242b585870d8a) (w 0x1a6c3b0827312ba 0x10c41668b0c95f7 0x1e3c06a8727160b 0x1ecc28e87b10b42)) (q (w 0x221c05583e315f6 0x1ebc4ae869b0ec2 0x1edc30787a70c1a 0x29143d68ae30c06) (w 0x2b8e07280f8948b 0x215433c8641158e 0x2ac13982cd02d6 0x36c3a2869b0ec2)))))) (q (q (q (q (q (w 0x16743c780d50e4e 0x15ac2cd87ad110e 0x2c362478ad295f7 0x15441358b0f90de) (w 0x2bec3d389210ef6 0x1c9c02285990f62 0x221c2ce878f01aa 0x1a6c3b0859b0f5a)) (q (w 0x1eb4305882c95f7 0x39443b4b118b36 0x190408180f90852 0xb340b588550cf2) (w 0x1d140558b110f4e 0x354393804501b6 0x1eb4443859d0f1e 0x1edc34d87610b36))) (q (q (w 0x14743d9838f15f6 0x16643c787b1051e 0x1c0c52287b50b3a 0x1ea24aec95d0a12) (w 0x257444380c901ba 0xe0c01484e8948b 0x13a420388b095f7 0x16743da888709c6)) (q (w 0x29143c785a10f62 0x34406087a89623 0x1ea2589c95d110e 0x168c3d680d30186) (w 0x25744438b130f1e 0x16cc2d882228187 0x1eac270859706fa 0x27c050859d0f6a)))) (q (q (q (w 0x16843d88afb0f52 0x221c4ae85a30f5a 0x1ebc37387a68447 0x21d421f89550dcf) (w 0x78411184bf1162 0x2ac57d8b11035e 0x257434d8761110e 0x16743da80c30e4e)) (q (w 0x16843d885a30f5a 0x10d445842238f1e 0x168c3d6859d0f6a 0x1392458c5a10f62) (w 0x27c3d483830052 0xfb42d988b10b2e 0x2574443822315da 0x168c3d6859d0f6a))) (q (q (w 0x88e3c785a10f62 0x22c632a8187053d 0x221c055826b143a 0x1d8406187270596) (w 0x1b9a57dc78f0d36 0x221c055860d0c1e 0x30c393869b0ec2 0x1b9e3c7859d0f6a)) (q (w 0x10143d38af50e89 0xc2c22c83ff08ea 0x1b9c55884dd0602 0x221c57d877b0abe) (w 0x16743da869b0ec2 0x1c0c1c785a30f5a 0x16843d882230a3a 0x27c2cb44dd8f1e))))) (q (q (q (q (w 0x139c01584010f52 0x6d44f3877b0abe 0x1d8444384dd035e 0x16743da895d0d36) (w 0x16843d885a30f5a 0x1694205409f8f1e 0x12fc26988750bae 0x27c2c5859109a2)) (q (w 0x1ed43d687b10446 0x1e3c2ce85a30b42 0x2b1c04d87a8813f 0x15ac34784e90052) (w 0x1edc0b78273059a 0x183c30187af0f4e 0x1d1406187270c1a 0x1ed4443895d14da))) (q (q (w 0x1eb42cf87b10b36 0x1d84288809f148a 0x2c243d342238d36 0x1a542ec87af05fa) (w 0x1c9c34d87610f56 0x162c2cd87b50186 0x167c3d884bd0f66 0x137604f8a450f5a)) (q (w 0x135c08c85d31139 0x183430782230326 0x30c34d876109ba 0x221c4ae8a6d053a) (w 0x12f43d9859b0f6a 0x29143d6859f0f62 0x173c5854223813e 0x257453684dd8c1e)))) (q (q (q (w 0x134457f869b110e 0x1ed42cf87b10446 0x29143d680c30b36 0x88c26885a9013e) (w 0x29143d6859f0f62 0x210c3d74223813e 0x221c4ae8a6d0e8a 0xb3404f8a450f5a)) (q (w 0x30c393869b0ec2 0x2a82373c9a50d2b 0xbf449185a90896 0x30c34d86e70f4e) (w 0x1ec4443895d14da 0x166c3da85b30b3e 0x1b9e04f8a450f5a 0x2bb4373860d09b9))) (q (q (w 0x257453680c30d36 0x1ec42cd87b5110e 0x27c52287ad0b3e 0x1b9c34a8ae489bb) (w 0x29143d6859b0f6a 0x228c2434695813e 0x9cc16681190d1e 0x180c3d381930f6e)) (q (w 0xa7434d87610c1e 0x167c3d8859b0f6a 0x13741118a450f5a 0x29b43a287af02da) (w 0x1c9c443895d013e 0x210a08cc6950186 0x1a6c3b087a7059a 0x29b43a280c30e4e))))))) (q (q (q (q (q (q (w 0x29143d6888712ba 0x28ca111c7af013e 0x14243d9826b0ad6 0x16a444287b70ef6) (w 0x88c17e89071566 0x1d843d7842d0232 0x1d1406187270d36 0x1ed4443895d14da)) (q (w 0x1eb42cf87b10b36 0x46626e809f148a 0xc1c3d389b10ef5 0x4643068afd05fa) (w 0x166c2cf87b50f62 0x29b452287450f5a 0x25740618727013e 0x27e443869b0ec2))) (q (q (w 0x25c2061c60d1349 0x9ac50e41198c46 0x137617e8a388447 0x1a3e0c2828506c9) (w 0x272c0bc88c306bd 0x231234ac68f152a 0x18c64b3869f0c62 0x13b2199c3330aed)) (q (w 0x5d442e469b8d76 0x1aee4fc877a8d3f 0x161a373c54d0b01 0x17e2381c3e30a36) (w 0x21fc1a94745891e 0x123c18a84ab0ef7 0x16a23d3c5f90bf6 0x14842d447a98a12)))) (q (q (q (w 0x1ece4c886b28f63 0x73442ec3071139 0x221e016838490eb 0x442451c0b31089) (w 0x8e069840f0046 0x102a069c4c30b2d 0x6bc44e48c387d6 0x224644886b2918b)) (q (w 0xd4a483caf10729 0x1b924aec31d04ce 0x20a4343496783a2 0x140a4b8c39509da) (w 0x2b5c2c24991883a 0x157c4b349b186a6 0x279e18482aa92cf 0x15a4fcc3e30955))) (q (q (w 0x138202bc62d0c52 0x155c314c6e5110e 0x235a316c4bd0756 0x5944f14887839a) (w 0x109421189bb0b2a 0x29b643f84aa948b 0xe122bec57d0bcd 0x130427284e30aba)) (q (w 0x17742c584e2952b 0xe142ae83c31563 0x2b1e13d835e9567 0x22724f0c9e1057d) (w 0x3544d74ae585f2 0x2bb6247883c935f 0x2bd6285856b09d9 0x10942ca85f5057d))))) (q (q (q (q (w 0x102a57dc0ef10ca 0x10e42d64afd88b2 0x40405880e695ff 0x97c1a24b098206) (w 0x14842824b0b8be6 0xf8c287890a8a0b 0x7c01482169623 0x15bc2b488929627)) (q (w 0x2a9e1458aa6962b 0x40a58bc41b057d 0x272c56349ad935a 0x2782563c18502f2) (w 0x2b724f0c15502b2 0x2ac5804add82ea 0x2c6630585aa9603 0x16b258dc60b1055))) (q (q (w 0x148c2d64b1d8a3a 0x2c8642f8a22963f 0x2c8e511856b1435 0x2c962c4865f0735) (w 0x185e05880b90c2d 0x223a50dca1b0bcd 0x227c2534b2781b6 0xfbc4474b298bd2)) (q (w 0x2cb655781009657 0x4042c4868d0c85 0x15120b9c17304ea 0x8402642758a9e) (w 0x153e2858b228a8b 0x151610c85450429 0xcd41b088dd0a71 0xcd6142827d0c16)))) (q (q (q (w 0x17e2321c3eb1111 0xcce22489df0666 0xd841af89e11229 0x5e403f48898662) (w 0x126420f4915830a 0x2cbe07581128933 0x2cc6077843710ed 0x272c03f80eb0585)) (q (w 0x12b2599c28504fa 0xc1441c4b3588b2 0x22fe0e588be966f 0x2ce612b825b0359) (w 0x2cee2da85bf14f1 0x2cf602284310205 0x2cfe13982c70699 0x1ee25a0c5210b59))) (q (q (w 0x17cc42447b98e9e 0xb0415e841d0a0a 0x1ec40f889d30516 0x1fa5a1c5210b5a) (w 0x25dc0b0825f008e 0x164c26282c1057a 0x274c28285030b16 0x2d1601b81f10a42)) (q (w 0xa541b6893b11d5 0x2d1420e82c10b26 0x16b421a8b4303e2 0xdb42814b438a42) (w 0x12f40eb81c5168b 0x10742c982c083af 0x7c429085050a02 0xaf42f985788a0b)))))) (q (q (q (q (q (w 0xa22261c5930986 0xdb458581cf00de 0xb0c14a829306b2 0x130c281841d0582) (w 0x85c10c890f03e2 0x14143d881f11686 0x209210cc5210b5a 0x7c410c8825852e)) (q (w 0x130c48b85788433 0x97c2f982c1014a 0x130a052c297057a 0x1cca261c7b103e2) (w 0x85a05ec0bd0166 0xdb2048c2150122 0xb2c3944217852a 0xb2439045f3858e))) (q (q (w 0xe3a2f9c5f30ec6 0x7c089490f89f2 0x13c0894917821e 0xa540fa82c09687) (w 0x125c2dc85fc968f 0x2dc01f81029693 0x5d41668b3c807f 0x171408d82749697)) (q (w 0x13ba08dc2770262 0x6441b142758a16 0x1b2c16486cc969b 0x1e6416487be969f) (w 0x2d4e18282b096a3 0x1f225aac2910d41 0x26843d24b578592 0x2d6630185a89343)))) (q (q (q (w 0x8c25adc2c90f81 0x27bc4024b5d84ae 0x102c064836a93df 0x183c3fe4b5f881a) (w 0x16643cf4b618f82 0x24541ae4b638b3a 0x9b43c34b6585d2 0x9b43c14b678f8a)) (q (w 0x180c3c64b698f82 0x28643e44b6b8f16 0xac25b6cb6b04da 0xbc416f4b6f83a6) (w 0x1d525b8c5b5051a 0xd425b9c6a5018a 0x2dde4018b7591c2 0x1e0a5bcc2ef0555))) (q (q (w 0x35c5b74b7b955a 0x230614788c096fb 0x2dfe0e181d30d41 0x2e063e58b590f91) (w 0xaac0e181d31519 0x15242a74a8d8562 0x2e0e2af82308a9f 0x15ce18e85730bcd)) (q (w 0xc5415e89e311dd 0x23be040817706a2 0x2e163cf82c90f89 0xaf441481e504e9) (w 0x153c2c083150d8a 0x9d62b585490a16 0x1dfc0ad89330461 0x2d9413f828500fe))))) (q (q (q (q (w 0xafc15e81ed03d2 0x153e149832505d2 0xaf416081611615 0x1f1a3bfc1f10a02) (w 0x1e6a499c7a10592 0x5d41a84b0b96b6 0x7c41604b5b8636 0x3642c8841096cb)) (q (w 0xa544a64b87923e 0x11c0e7821a929b 0x166c58541cf8502 0x180c16487a3086a) (w 0x165a5c4c5ad0c16 0x10642bb85378a6e 0x180415e82bf03da 0x18062dd833b0526))) (q (q (w 0x182c2f0859d1701 0x2e065c4860b0f22 0x8642fa838f084d 0x3c050809b10b6) (w 0x2e2e2cd87f09713 0x216c46d89c5115e 0x1fa46dc28b0c06 0x236c07a88af1716)) (q (w 0x182c3018311039e 0x106c42d48db800e 0x236a300c33b0c02 0xaa40708b1303da) (w 0x236e14582ad1712 0x2e2e0f683410579 0x85610a80910511 0x7a4547859b0da9)))) (q (q (q (w 0x236c18280d7042a 0x2e2c30586030c02 0xa2c1568b890552 0x16b410c84350b5a) (w 0x1b542cc86a48513 0x216c2fa84268c03 0xe3c30080f307e6 0x70c301803b03e2)) (q (w 0x2b6246dc1d503a6 0xd441f1850f0a9a 0x203c4058b6b02ea 0x2b665b687c9100a) (w 0x20241f1850f15b9 0x16643e288010f0e 0xb04079860095bb 0x70c0e981d511b6))) (q (q (w 0xa26301828b0512 0x180625686db0b89 0xab236dc16d08ca 0x2e0246dc291018a) (w 0x17d441e42898512 0x2b7456c4b6d929a 0x82c0e682bd062a 0x182430586030bc2)) (q (w 0x2b7614585210a46 0x2e061f184310db5 0x32406e8b6d0d49 0x2a742cc859b0ff2) (w 0x2db436a4b89871e 0x25325b6c0c901ba 0x1b5456c8b8d862a 0x1d6446d830501ae)))))))) (q (q (q (q (q (q (q (w 0x2e245b687fd0c56 0x182c30185e1071e 0x148429185a50c12 0x236e56e889d153a) (w 0x2b6601c803b0581 0x236e144828b11b6 0xe1a56ecb570f45 0x2d5e207840d0786)) (q (w 0x148c3018b6315b9 0xa2646d860b0512 0x12fc23f846f0019 0x236e48f8383170e) (w 0x2c7a48fc43516ad 0x16743924b6d886a 0x11940b78600970f 0x70c0e9836e8c03))) (q (q (w 0x2e242ca82ac9713 0x166c3994b8f87de 0x1cdc29188471723 0x180c144873b0b32) (w 0x2e4e41687328513 0x1c925cac5990e6d 0x1a6c2bf4b978b42 0x1cdc2cf8b928d37)) (q (w 0x2e6614489631727 0xa4c10582450625 0x216c15f82c30bae 0x14ec21a841b090e) (w 0x15dc1d583b50a5e 0x1ec42d585a9119a 0xc4e198835f0a72 0x234189858f162d)))) (q (q (q (w 0x16ac1b189e100fe 0xb0a189c3310a72 0xa14107807f02c6 0x16a429c8313041f) (w 0x9f45a642858662 0xa12189c07100f2 0xcc4189853907b2 0x163c20d85fc850b)) (q (w 0xc4e19888c91716 0xa1448a820f06c5 0x14e41ec85a9134a 0x83e19885ab0626) (w 0xe4142c03b0585 0x83e198820f0627 0x83a58bc62b0ff9 0xf8c56d4b4d8512))) (q (q (w 0x3cc36a4b9b82ea 0x82c0e181d30582 0x15345cd4b9d8516 0xc143c5826d173f) (w 0x18ac3ac8b9d113a 0x10e421a88050ffa 0x14e25cec509062a 0x2e2c5ce885b0836)) (q (w 0x2e6456e87c90516 0x2d3414485a90b56 0x16ac21a88ea8a73 0xc2424385d695bb) (w 0x132444e83ab0a62 0xb042cb81e90416 0x258c20d849d082a 0xa2c2d787b10b52))))) (q (q (q (q (w 0x2d362d584350872 0x175c2ec8309090d 0x15dc1d583b50a5e 0x10d45a685f9173b) (w 0x2b741458b8b0872 0xa243d885ab12c6 0x97c5ce4add8b5e 0x2e762d785fd0bf2)) (q (w 0x1292318c3790c61 0x2b7429c44a58d56 0x10d45a68b9c8a73 0x16ac5cc8b850872) (w 0x258c29c880b0f62 0x83e144820f0512 0x17ea29ccb7d0719 0x83a56ec5bb0676))) (q (q (w 0x166c3fc4b4d8b32 0x2dca5ccc435170b 0x2e625d0c75501ae 0x258c2d5820f169a) (w 0x13444a420f8512 0xa265a88730809b 0x58616081610579 0x1cca44ac8990559)) (q (w 0x48c0a34899886a 0x5dc2564b4d85e6 0x14142d6417787ca 0x2a7400f821a87cb) (w 0x3cc213401f83a6 0x5741a24b5187e6 0x2e8e1d583869733 0x2e963a382c90e85)))) (q (q (q (w 0x118443c80b512d1 0x9f448a487982da 0x2aea5d3c35f06c2 0x2b4c37983a90892) (w 0x148c290838f1753 0x2eae42383eb086a 0x1de234cc3010d31 0x2ebe2ec8bad8602)) (q (w 0x15fc381854104d6 0xd7a5d8c51b07c6 0x2eb6130826b175a 0x176c2ec847113f5) (w 0x2eb451987430606 0x1b1442f8a23062a 0x15ac28d84311762 0xc0c24185de9763))) (q (q (w 0x2c8618a8b209767 0x28cc2568bad0d4e 0x2ecc3a1816d08c2 0x2ec42d98a7113f6) (w 0x15ac28d83e30862 0x20a453982bc9763 0x20b45d8879a976b 0x2ec60fd84eb0a4a)) (q (w 0xde45dbc4350f35 0x15042a68bae9773 0xf8c5dc8b24975f 0x21e4236879a9773) (w 0xf242ad87431292 0x27cc2ed85d9158e 0x2ee413587790602 0x1141f18431175e)))))) (q (q (q (q (q (w 0x16ac3cc87010a36 0x2ec43d088850f3e 0xb3445487910f46 0x158c02f49f38596) (w 0x1de419689cb0602 0x1c04130826b175a 0x9ec02f4ac78f32 0x15042a687790602)) (q (w 0xcb419789cb1772 0x2eda5d6c7990e02 0x10c45d9874310f2 0xd840498286975f) (w 0x2ebc2b185cd06be 0x2b1c5d682bd03ee 0x163c2d88a710b6a 0x1e84442879f13e6))) (q (q (w 0x22a43d185ab1762 0x1140fd83e30862 0xb2c16687910a36 0x27ce2cd879a83ef) (w 0x2b1e165859b176d 0x7da5d6c82909dd 0x2d8a563c5ab158e 0x114c3794baf963a)) (q (w 0x16945d7838f083e 0x12842f0858d158e 0x2ec60fb82cb0e02 0x117c3cd83830815) (w 0x123c22483b11142 0x165c20f86f3052a 0x2ede38084a10bc2 0xf8c5db83eb13e5)))) (q (q (q (w 0x102c22f879a976f 0x1bcc24784491142 0x2edc2c884d3083e 0xe3c2b58a4501e6) (w 0x12842f085250f42 0x1e6438081fb07c6 0xac04d8370976f 0x2eda5dcc40b081a)) (q (w 0xb2c21885a5175e 0x7de5638bb103ee 0x1e8c2cd88470f35 0xb2c1668791117a) (w 0xd242c341f783ee 0x1ab442f868d1446 0x2ac2563c56b0d4e 0x23ba5d7c1d10616))) (q (q (w 0x15cc04f8a210526 0x1b4442f867f14a2 0x9b42a385870d8a 0x11745d28baf0ef2) (w 0x12ac256845908c2 0xf8c218856b158e 0x1c0437f87930f2e 0x5d41a387a30f32)) (q (w 0x211c3cd859b1152 0x7dc3af89630a46 0x2945a248ef8a82 0x141425e89191276) (w 0x23bc499850583e2 0x22a41a38b1f0a82 0x148c423879b0b36 0x23be0fb875f12c6))))) (q (q (q (q (w 0x2c7c4b185230a09 0x16d417b85dc8a0b 0x11845288ba5013e 0x1b14256885f08b2) (w 0x1414499890b158e 0x5d41a383e30862 0x49c5ad809e8a0b 0x1abc255848f08ae)) (q (w 0x2e9436886cf0cfe 0x1de4136899b0b12 0x171c4fd855f07e2 0x5d447785050b9e) (w 0x166c45487a3068e 0x1e6c4b183e30862 0x7dc3af8523108e 0x171e2cf879a8a0b))) (q (q (w 0xa4c0f683370579 0x17845d588ea866f 0x7dc3af87010942 0x75c4be45058a0a) (w 0xf944b1893b014a 0x1e843cf81f1097a 0x14242878515108e 0x2960fb875f0a0a)) (q (w 0x1fa0ebc59d101d 0x203a282c9cb13c6 0x14bc31448ef8b36 0x12f427f8a370756) (w 0x18a62ce877489ff 0x246629188bd11d9 0x2464499c5a30f81 0x2941648523108e)))) (q (q (q (w 0xf403a89ba9233 0x10d45d580390e12 0x12842f0891911a6 0x183c4164709814a) (w 0x24662d0877091a7 0x25f62d885570bb1 0x26ee307882d14b9 0x134c1c18ab51081)) (q (w 0x2b4c379840b08a6 0x2976423843507d6 0x2974563c4490de5 0x26ec3144a5d95a6) (w 0x7dc05287090be6 0x147c57540a581ee 0x11b423e800c83ef 0xe0c27382d1097e))) (q (q (w 0xc9414982bc85a3 0x1c745ae82e28c53 0xa6c0098009076a 0x68411841298252) (w 0x2152193c32705c6 0x2df43504709859a 0xe1238eca071182 0x543504385887e)) (q (w 0x5a42ac7f5002e 0x17624ddc46908e6 0x28642ed4aeb8ab6 0x2d6e11482e2968b) (w 0x2d7606881d30559 0x406080897903fd 0x21524bcc2fb0e39 0xe3a42ac7f5001a))))))) (q (q (q (q (q (q (w 0x16f459d438f807a 0x243e01d890e9677 0x22aa4ffc78113fd 0x33453348ab9456) (w 0x299e06d8a8e9457 0x1a1236bc06f0dad 0x16fc0944685806a 0x2600486dc8253)) (q (w 0x278236ec2cd1515 0x2b6446343438686 0x1f7614c87dc918f 0x1bd24f0c1fb014d) (w 0x182c54846f58e9a 0x2a3e0058a949517 0x2ee243cc42f10f1 0xf445104a918b22))) (q (q (w 0x2a561e98b149443 0xe22199c3b50665 0x145431843899566 0x28ce2178a328c63) (w 0xfda529c1a514a5 0x148c55043f78a36 0x5ce1f381729543 0xf92094c00f0251)) (q (w 0xb344c343e58a42 0xcce2dc8332930f 0x2892318c42b0c61 0x2c5294a2583aa) (w 0x106020817294a7 0x5ce4ce846d0bad 0x23423ebc1270fad 0x7044de48d18a32)))) (q (q (q (w 0x1b524dec299098a 0x1b52559c1c703b2 0x2c5650388c116fa 0x267a5d2c19f0da9) (w 0xec42e04bab8c26 0xd125d7c9770766 0x58415e81ad04ae 0x2ede1398a029763)) (q (w 0xb86170863b01cd 0xb7a4f4c53513d1 0x1d9a5dcc5bf024e 0x18412547678b7a) (w 0x2ef60ed8b369777 0x190a5dfc38f084d 0x18942ed4bc18156 0x1f3447e4bc388f6))) (q (q (w 0x1f3617981270b7e 0x50c0a3808d00c9 0x1f2c30487c280cb 0x17641e485da91fb) (w 0x2f1e30185af178b 0x2f26059816b067d 0x1e8c5e5c5a11015 0x102c1be8b63179b)) (q (w 0x16d455b847f01b6 0x1f3417989eb0fba 0x165a3eec0110016 0x694128814505b2) (w 0xf0c1e38993048e 0x440058387078a 0xb6611382f30532 0x11fc09b8767002d))))) (q (q (q (q (w 0xbcc5ab82d90816 0x89c008800b0f9a 0x156400b41378fba 0x72420584e708fe) (w 0x57441b42d98982 0x5c2ac87670492 0x130459c82d906fa 0xa643ee81370392)) (q (w 0x4400587cd05e6 0x158400b4137844e 0x1d9e0e38b3685b3 0x1f762b1855b002d) (w 0x17400b85bd0db1 0x4400587cd00c6 0xb662ac82d88db3 0x20de28d85150ee1))) (q (q (w 0x4de1f58435026d 0x264e3928a1d0ebd 0x1a5a55bc2730edd 0x1d7a34bc1c90ac2) (w 0xb641244b3784e6 0x16643ba41c98392 0x16643e24b398ee2 0x2f462ce87a4979f)) (q (w 0x1ffa4dec1eb1379 0x7244754bd38b3e 0x4dc00587cd17ab 0x4436c8249038e) (w 0x1ff2124c2f3044e 0x94c2bc4bd78b3e 0x16f42dd857884a7 0x29041c589e48af3)))) (q (q (q (w 0x2796414885f15ea 0x9243ee8bd71015 0x89c36c81c9026e 0x2c17980110f9a) (w 0x2f5e30a85aa8493 0x2c3e6822717a9 0x4dc0e382f30022 0x22744754bd58db2)) (q (w 0x89c09b81c917aa 0x2c3e682f30db2 0x170c59c41c98022 0x1f364a080f88db3) (w 0x166c59cc5990ff1 0x94c038854497ab 0x105c2cb85bd0af2 0xa6454c85ad087a))) (q (q (w 0x7ac29085030a02 0x7145654545898a 0x2460f585210122 0x85409081a105c9) (w 0x16ec0f7833d00fe 0x26f426282990022 0x1ec2090c1eb13a6 0x148404881210c2a)) (q (w 0x14843fe8aff0a8a 0x16b420b85968123 0xa6442380910b6a 0x13140f585210a06) (w 0x4860e288628123 0xba434788cb174d 0x1fc4008854e83d7 0x714291821483df)))))) (q (q (q (q (w 0x18541e2838485cb 0x258c58f84e309ca 0x168440581c50a46 0xbbc46042e98016) (w 0xaf419d82e8867b 0x1e8c14c834703d2 0x7bc3e442e9867a 0x10fc2d341ef85d2)) (q (w 0x7bc2608bca85d3 0xaf20f7c33d0f46 0x16843d243858352 0xa6415e833b082f) (w 0x17e2281c1e9067a 0xf6c1ec87f50c06 0x17e420a85aa8a8b 0x131c297854f8b2e))) (q (q (w 0x17642ed8471002e 0xbdc14c8603178e 0x2a3a2bcc5b50a8a 0x15742ab80171082) (w 0x13040e2852309c6 0x15142818579101a 0x140e0f785b50532 0x8ac2bcc2e50ac9)) (q (w 0x11c417185dd034e 0x16d414c8017024e 0x171a0d3c1c905ee 0x2e34591422b8b42) (w 0x8ac5b388090a1e 0x1a3e19e834707d6 0x2e6c20f843d0e6d 0x2d9c40488010a1e)))) (q (w 0xc541a3838f0456 0x16942208a52937b 0xb8c48889bd0816 0x1a3c2cb81ab05ba) (w 0x17742a0855d078a 0xa645e284830c1a 0x178417b85b5067a 0x68f8392)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,15089733908562725355524),(4,1130529961582698643),(6,1053962173398220933),(10,1053962173398220947),(11,1053962173398220963),(12,1008895386771816544),(15,1044934631164813445),(17,7969952822022146015365),(25,49187399129987718734556306274326429704),(31,84628054252211733449089029),(32,2190757758042249769719333323456529),(38,70124191552760395320131716),(39,92368641532036),(43,1582216129874555527191914881269764),(44,25942680003083386629978382538154258800297690316804),(47,4787228084364564846807963481251985),(50,544755279439118144216222564484),(54,234972378682401629920674220171352545369729375154601990),(72,8523238028103803707516),(79,1523770),(82,810717758425079833),(83,66498742336053757865033852),(94,954846687443263509),(97,2072801),(103,1139529467276009625),(105,1126029114962755762),(113,7822230224806444441746),(115,152834129715218),(127,49187115366896639304656391275802730504),(128,14622643887426515758647871830887677960),(132,53198971810228306418278551),(140,128454530014980119596441636),(141,284375701607084907073009647046406994147816392953593862),(144,1062975421308805283),(148,986391685037916307),(155,7859240819739455676573),(167,128108406833255),(176,11946737823),(185,9445872506202085826686),(187,12986944727638820266001),(189,8301962670360853979270),(195,3416373),(201,1008911880453062808),(204,13577290084191100739601),(205,89464347826477860678557704),(211,5132029047929465021756727494992029),(228,927844339186688157),(231,1044930232648343685),(235,138553900974133),(243,1126003273486426285),(245,77378853383192179278848134),(247,9298001279199604875388),(251,1040457421292904614),(252,1035923583082487970),(263,140199075184697),(266,70124781871093701105991844),(267,109413420646532),(268,1892521),(273,10920724717956950687769),(277,14228553829),(281,584378427639960483573290868876),(292,7600900826617349382268),(296,927846538478362758),(297,139654017663153),(298,128654404575399),(300,131403183644834),(306,11806488200064675471401),(314,6567612916119666204720),(317,7600927850414807957638),(322,12751913095),(324,932350688062799929),(349,12752142471),(360,626468994951327847962184548485),(364,8744788135113588580515),(365,855787295844155546),(368,23575750718060684598444038),(370,69218087506382729224962211),(372,140753059455189),(393,1556615),(400,210015244214319),(401,1720444883153936415),(403,41543121430028463827984601657904504986),(405,9408708775686597656730),(409,9445881510102939951297),(410,77076621928289072277954694),(411,12550791337),(412,9224218816401005338781),(414,842272647463329949),(415,19647110842791150504640532),(417,140754602434719),(436,21878325319),(437,887298196832829572),(438,109412279795844),(439,950348591616016516),(440,1022406185653944452),(450,124807321895075),(451,125358017388676),(452,76473118334746932047806596),(454,113810326306948),(455,1884359),(465,123314344747336099095494722),(467,923326993851793540),(472,986377388634980484),(473,1058434982672908420),(475,128657491853447),(476,12544182333624384331796),(477,202317119479856),(480,846776247359012997),(490,15034097868),(498,15973802153),(500,139100369035427),(507,272376128230108035736081268761),(523,139650057355365),(547,124826276785104381853261853),(580,1135030266232471708),(582,1071984270167023814),(586,123709756735686),(588,1148541614534836422),(589,1013428676703019161),(591,1144037465621479582),(594,126940790151275311411101728),(604,9445746397716004733009),(605,119688341966159519812812806),(609,1076487319769694377),(612,1053968771944571042),(622,139101174407316),(639,9371990951566964850886),(641,6899843481525132705916),(642,7600927850964630765702),(660,8782731524110712790393974876741640),(661,846776247359086725),(662,1878061525001658410),(667,1126031314254446770),(668,62568847956073226741981330),(674,139104999825534),(679,9445881521099197137074),(697,1720444883556638767),(698,1657384043480358960),(699,131407344877742),(700,4807510493666132582235448227971235),(701,139654017630382),(702,1720444882080219185),(739,116560312967220),(761,864783497632882741),(768,37782916796574630708518941),(779,118780098020886115820675078),(780,2150158270771006118228631549427716),(781,14794766178158820032578),(782,980472087565787576298069237766),(783,160949132024145109882421641236),(784,3449141),(785,3481897),(786,139105066270805),(787,3547417),(788,12953542822),(789,9298208420038216753177),(790,9335110974768318030036),(791,14462598659850004201478),(792,3726679202636423659528),(793,1657456061491839024),(794,3481959),(795,15089787958356128956422),(796,19948530537359028045004804),(798,1139529467276009620),(800,3449113),(801,14765695124),(802,11843246595068828188704),(803,139105067114622),(804,3219739),(805,1053962173263708200),(806,3416349),(807,3547421),(808,3252517),(809,3252519),(811,131407546204334),(812,2531625),(813,2892073),(814,3547433),(815,3023177),(816,3416365),(817,3547437),(818,93392766444406249623814152),(819,9445872513899807908021),(821,3383611),(822,3416379),(824,4103509997918718048664726944687801635594027014),(825,774708206148550700),(831,3547457),(832,14499618272979467206722),(834,459406197741830160),(837,3449161),(838,3481969),(839,42041500831000064898455810677937266753),(841,756693807639068712),(842,77378853383192729034662022),(843,8449626716386507464867),(844,9445872482560639344809),(845,4058770142157374881862),(846,2892117),(847,96717644530288697490612249),(848,1144003375592931454),(850,1026909785281298532),(855,3514721),(856,729668911339962396),(858,3416421),(859,3481957),(861,77380587498732848811556908),(862,1035916984536039526),(864,954852191243370580),(865,9445881513952169935035),(869,810737003167514676),(870,864780198695960640),(873,729666712316706840),(874,1134996176338190460),(875,9224218816401005355167),(876,125355600879656),(877,37782916796574630708224025),(878,1441187617638129681),(882,129757876101284),(883,13577299091390623776813),(889,9371954915622247874758),(890,386269332112014665571836854288),(891,89462576925535985947975705),(894,544758000333823975430472908932),(897,1657385142521823273),(898,436895897461530649),(899,1053962173800874068),(900,1441187617638162457),(902,65894279507321682803384404),(904,564532698138107373520033136656),(910,9371792765691542872190),(918,8412471988114417819676),(930,1153061709118554207),(933,1130522268021588116),(947,7859128224800969089181),(957,13023694084103341473824),(959,636371306413636790925481361577),(970,62870636635070970534658181),(979,348491517940598320471259966793280332890144),(980,2097257),(984,17181761705),(985,1589806406750830624),(988,1053962173263609884),(989,1067470223769706644),(998,97018363203539180187713544),(1000,140200283291802),(1001,1126029114828538034),(1003,8191345281055680061597),(1004,539804124335263322627856769171),(1006,9335119974269313196195),(1008,62266690270133665270054970),(1034,139105066459262),(1035,3416405),(1036,25636626511),(1037,139653278580789),(1038,2629929),(1039,1053968771944571045),(1040,1026915284316102803),(1041,2097305),(1042,1360019),(1043,1130524467246309524),(1044,3383655),(1045,17181614233),(1046,2097365),(1047,3416445),(1048,3121473),(1049,2629917),(1050,103366241173525),(1051,15302197353),(1052,7859159751647963676829),(1053,990910679572750483),(1054,122060287942854),(1055,9482765994899797352612),(1056,1126024166355148978),(1057,3579051187057056784409),(1058,84628386293598462949924884),(1059,1900757),(1060,76775349875223930735075497),(1061,9335178530960543547549),(1062,9371945871033557065817),(1063,1071984270167023782),(1064,137454121820338),(1065,8449455562006669402260),(1066,1144042962843959422),(1067,13577375654783514107952),(1068,1139534964633067698),(1069,12752167062),(1070,139100369035428),(1071,3383679),(1072,106389051217824416216391709),(1073,1062975421308805284),(1074,118761350283417),(1075,12752142489),(1076,12752216217),(1077,117110606307475),(1078,3137905),(1079,4685959440113139580969),(1080,3121521),(1081,1148557008368713906),(1082,139100369035433),(1083,118761551610006),(1084,3726679198787797491737),(1085,15571001497),(1086,77682081124419699876339860),(1087,2892097),(1088,11843246596168608317472),(1089,117112082825364),(1090,17181761765),(1091,1139510223473844393),(1092,9445881515048862974086),(1093,1153061709319864508),(1094,9445872513898264363165),(1095,8302007727800892760212),(1096,1589806406348177440),(1097,2150158270771006118235229424582662),(1098,8560320682280187363476),(1099,1004422574141300882),(1100,119307212849176),(1101,76473081441245588878032980),(1102,12617949348),(1103,3137889),(1104,38387453493361539474456656),(1105,84628386293605060825030681),(1106,140752992379096),(1107,1157541660923265108),(1108,1157524068602740788),(1109,1157564200911634496),(1110,7859114700806403817619),(1111,954858789118541908),(1112,1337599879211679764),(1113,1445686270268571668),(1114,9445872513899338105005),(1115,103366240968851),(1116,1139516820744978580),(1117,2318615),(1118,16980443329),(1119,125906699329699),(1120,103366241099939),(1121,120960776315076),(1122,12617949221),(1123,927839390578950288),(1124,106114617516182),(1125,7600927858112328761478),(1126,1153061709118554305),(1127,11342733462),(1128,89464237146013418689732616),(1129,16980287681),(1130,1153061709319864540),(1131,1139510223473844388),(1132,1153060609606656197),(1133,70126147105814232777859205),(1134,1004400035360940166),(1135,6678478049037769285672),(1136,176480139927614),(1137,6936791021115491508372),(1138,1062977070912282820),(1139,5071112489035516588560464538108038),(1140,125356405858356),(1141,15302557876),(1142,16913170485),(1143,138553900974165),(1144,12953542806),(1145,9445872513898264404125),(1146,9335083931726721204393),(1147,140200283357334),(1148,9445872513898734117021),(1149,797232803100295327),(1150,1157530665806987328),(1151,1153061709118447806),(1152,1148557009979449534),(1153,1148557009979408572),(1154,9335110950025413558412),(1155,13023869738784070877252),(1156,9335178527112722612397),(1157,13577375654783514107984),(1158,8560320698774942154884),(1159,15637995687),(1160,139653010940059),(1161,140202833838240),(1162,7600927848764735201414),(1163,972865490711134341),(1164,125355600289832),(1165,990912329042010308),(1166,1441240395807178808),(1167,1026937827122905220),(1168,1031430429688086701),(1169,9445872513898734166197),(1170,1148557009039663285),(1171,1139531116543770772),(1172,108312097063049),(1173,106115422920868),(1174,9445602264932320223377),(1175,995382389537726610),(1176,121506639339669),(1177,116561117970485),(1178,3449129),(1179,11946737817),(1180,1477234008789426201),(1181,8560320698772056490117),(1182,12148064406),(1183,12752216214),(1184,2629913),(1185,10367362937489166041120),(1186,1785012996066870552296478654775316),(1187,257511175282179366483094929416),(1188,1053962173263806516),(1189,11806208973589243486233),(1190,12752068771),(1191,9335097462319832735908),(1192,8707903660214080315556),(1193,1585320401054588960),(1194,1139540462862344365),(1195,17181712537),(1196,1585320401322639385),(1197,84627943571740694122012692),(1198,11806488200064675471392),(1199,140754535039000),(1200,106389051208817216625811481),(1201,17181745321),(1202,16980385945),(1203,1139537714687090857),(1204,12544240887016877957140),(1205,1900697),(1206,693275741587177865995402526740),(1207,11946606655),(1208,33249297426088779391221828),(1209,139650057355349),(1210,127006345150633),(1211,9224173766658688598148),(1212,9371815283689679724670),(1213,8560050449808729768068),(1214,1153060608600219836),(1215,30528956027999236248567828),(1216,1008892082800304153),(1217,1585320401323098144),(1218,2695489),(1219,3578974630812603195417),(1220,1139514621720625180),(1221,10957658747847871692832),(1222,2109531549725297279084583215955976),(1223,1157564759190519904),(1224,8560329705974532456599),(1225,732914911117618367752728608804),(1226,959370086871089309),(1227,990909030103982228),(1228,17181769941),(1229,32644834489258216765390877),(1230,140754468954238),(1231,17181712597),(1232,9371810779537410039833),(1233,9371995421074818834541),(1234,2097377),(1235,1843393),(1236,1040457422232387716),(1237,869294244891959444),(1238,1967621539120760303886273182072840),(1239,7969952814327443783833),(1240,272379452591685075323450687520),(1241,217897094025047192737782349832),(1242,89464237146016167670128648),(1243,842272647731773588),(1244,118761551593620),(1245,8634089657922559262883),(1247,8707908163813707686021),(1248,13577290084189959888941),(1249,1337628469936914480),(1250,1148531167496110214),(1251,7600927850414539522182),(1252,1026913077574344741),(1253,927847638929375366),(1254,121510733480134),(1255,104465551450281),(1256,720660062952120456),(1258,8154447273364238590130),(1259,13577290084189959725097),(1260,1058450378654703789),(1261,1058450378587480221),(1262,122060287819929),(1263,1153061707172241598),(1264,66498742336049359281422377),(1265,12752142495),(1266,15237983497860846248037),(1267,1139510223473713300),(1268,8744815141316982169778),(1269,9224227824150619988131),(1270,11806208975238511042601),(1271,1157548257858814016),(1272,1153061709117382719),(1273,116560313163828),(1274,1053962173263904832),(1275,125354526810136),(1276,1585320401457315872),(1277,9335119980317432512564),(1278,1657454961980211248),(1279,1053962173263740972),(1280,1035932928931324066),(1281,11806353092075854364697),(1282,77380587498742744551366789),(1283,103366241001619),(1284,67706782689431552108036192),(1285,3300891437206259102345693868355311976250023944),(1286,103366241132707),(1287,11843278118066659557384),(1288,3671373656387890066311025749393433),(1289,1139539913710731452),(1290,11400340065522666471449),(1291,77378853383192729303122054),(1292,141304223744064),(1293,4685968450061844594736),(1294,10920724719606218129433),(1295,693275741697817789794676277265),(1296,2576128492272046993798200480104454),(1297,210015244574782),(1298,8486533703786325909568),(1299,1052319159613538025705380118576),(1300,125357211164736),(1301,815240603533221912),(1302,1914090321752105008),(1303,4685936901222134382640),(1304,4685936901221933056048),(1305,33249297399065530211737625),(1306,1657456070417514544),(1307,9371999959316109738182),(1308,12617949332),(1309,864790645868568640),(1310,3023201),(1311,3579051192006268493849),(1312,210015244574814),(1313,8486317523306758316182),(1314,9371954914522065059990),(1315,2109531549725297279084583350206496),(1316,1657384043010195497),(1317,9445872513898734067869),(1318,138550545711189),(1319,138552693653628),(1320,1720444883556638779),(1322,623978605991876633357194600572),(1323,1139514621720789020),(1324,138553028739168),(1325,1720444882952659003),(1326,628942759225260356822481027206),(1327,10330573028833030774791),(1328,106389051217826065685323808),(1329,8264956587270854148140),(1330,9334903781142609231896),(1331,815240603533221972),(1332,11806353092076257083421),(1333,89466672607154294797762601),(1334,11843246596168339816480),(1335,105564659392553),(1336,1139548708125704244),(1337,1612380483202383975),(1338,11806353092076257083417),(1339,210021687222334),(1340,1135035763589218428),(1341,49186263632001558428172425497808338985),(1342,1062975419295498403),(1343,84628054252200188107194385),(1344,202317388120143),(1345,1585320401323098191),(1346,1031427680907919388),(1347,99135754527527676284313625),(1348,8264956585624875040796),(1349,77076621928285223718748294),(1350,6936791016166279774232),(1352,68614657803417266240544902),(1353,8486317514509389709340),(1354,314470320990737138909272211462),(1355,140200686092448),(1357,468422745060147208),(1358,12148048020),(1359,56826192017950459277180956),(1360,576949277132525492164082499736),(1361,8449455562005795930140),(1362,10330559522982555000857),(1363,106115020071060),(1364,99517413490845),(1365,49187115366891802420750279395778961416),(1366,954862638415978580),(1367,2892057),(1368,76473265998789108605354148),(1369,9297974259800998035580),(1370,108313908920452),(1371,1008898681950707761),(1372,125358017388693),(1373,8412706208291128754380),(1374,103366241132713),(1375,454916894382858265),(1376,3136239257295480135705),(1377,102816485318825),(1378,12752167078),(1379,76775054691298201908691142),(1380,7822162666963474751634),(1381,138553766936661),(1382,2089185),(1383,9224227824150619857043),(1384,1153061709118038183),(1385,14899912902),(1386,864790644794064940),(1387,3023169),(1388,1458311),(1389,32644834412686027782488096),(1390,140754603065531),(1391,69218973125743600217522310),(1392,99135754527527676150095897),(1393,84630378541953475510697992),(1394,106115020202148),(1395,990910679572963476),(1396,1661864000386105376),(1397,9445872513899740758189),(1398,118761551609951),(1399,1333101226581327897),(1400,2892105),(1401,17114833112),(1402,1612358492500041798),(1403,16980312257),(1404,1139532216256602260),(1405,1157565306463895705),(1406,972894631594852445),(1407,1900769),(1408,12147007509),(1409,8486317517809133043862),(1410,4685909879622960619540),(1411,1148557009979556030),(1412,5679763010283814620371620072726536),(1413,7822284277342989131801),(1414,14295810143),(1415,64382605377148725752102953),(1416,1657394489109307489),(1417,1044928033423794309),(1418,9298005789396704665724),(1419,9298208468419345621017),(1420,17114529985),(1421,140202028310681),(1422,15504023768),(1423,15369699497),(1424,227061969969255),(1425,4685959440663499489328),(1426,32644834448723071541313544),(1427,8302007727800892956829),(1428,38386973864503724363726880),(1429,8302007727797335916691),(1430,106690950460167170545598472),(1431,972865491113812104),(1432,14295810201),(1433,62266800950595908302741638),(1434,12987503176741393399840),(1435,810740296265924657),(1436,125358553669716),(1437,138002401026172),(1438,84628386293598463151251476),(1439,1441187619047645225),(1440,15503917225),(1441,65288193085858804929790084),(1442,9335178522162772295744),(1443,15503483030),(1444,1153061707440677054),(1445,10330613566178083414036),(1446,66497819940297229112336524),(1447,58035080899032148666163225),(1448,14899789971),(1449,815246651317002388),(1450,9371761239394169684094),(1451,8412688192243149996164),(1452,17114833128),(1453,75566534542408513138040986),(1454,815249400431583365),(1455,544758907139085341769740632196),(1456,1157541660788949056),(1457,15302295677),(1458,127005539770518),(1459,1026926279700283441),(1460,954868685662224433),(1461,1157519670690938924),(1462,15369674921),(1463,846776247090577541),(1464,1139515171880214682),(1465,68915450169053607925415964),(1466,4685936901222134317088),(1467,569520122603078721712123412512),(1468,842272648067260564),(1469,954862637341638700),(1470,846776247090651269),(1471,9371761233896812986494),(1472,563009333559009305),(1473,76473302901284452192051362),(1474,125358553669732),(1475,98966248071192),(1476,7785341243557791547526),(1477,140199679353001),(1479,7859263334438789087366),(1480,116558434115608),(1481,140752790421528),(1482,125354527137816),(1483,98966247874584),(1484,9371810785588751483035),(1485,32644834489247221447786521),(1486,633902378470203585729769668789),(1487,257522057127265484929193320473),(1488,8412530538214551486492),(1489,129207918698628),(1490,9297911205006893154428),(1492,76775202269751642232078534),(1493,15101239489),(1494,1860047126223708198),(1495,628949709146599426510627586180),(1496,628941851350168897899961024675),(1497,9445872506201146138781),(1498,15237866386677207728231),(1499,11806353092075854307353),(1500,8080529691580627828893),(1501,71333560125763489279221893),(1502,8449568151997353664669),(1503,126458737082518),(1504,14765694997),(1505,77380587521250845002809429),(1506,1153060609606656188),(1507,140204712763580),(1508,19647110842791150504615961),(1509,138553766936629),(1510,138553767395452),(1511,125357211492416),(1512,139650057355389),(1513,139652204839013),(1514,15302557821),(1515,1144052858851360960)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2478315,get4 s2478315 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2478315 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa642da84c710a1 0x26f61a3868f034e 0x2d9c4008b9b0e6d 0x106411585ad0a12) (w 0xd1c0f482c1126e 0xcf42a08557137a 0xc5426385970392 0x1a3c0d3822f05ba)) (q (w 0xa642da82f7068e 0x15ee12f857a8457 0x1a3e306847b0bb5 0x26f60e281c10ac9) (w 0x25ea2bcc1e90af1 0x164420f89370b4a 0x7a42bc8227035a 0x1f41ec82990016))) (q (q (w 0xe941d789bd07ae 0x16d417b83470bb6 0x26f62cf87ea8af3 0x294e3f289d392c6) (w 0x8ac2bc84810b9e 0x8ae2da82f70d1e 0x5d421680bb12fd 0x4822bcc9370e62)) (q (w 0x7a42bc41218982 0x1e643f387e50fd6 0x15ec16e45798532 0x69c263822f0a7e) (w 0x120424181210af2 0xa6411585dd08b2 0x16d417b868f067a 0x24428185e1068e)))) (q (q (q (w 0x183c0f5409183de 0x7ae2d087c4834f 0x7240f4833705ca 0xcf400881a70f22) (w 0xb8c09a8364834f 0x258c2b2822704fe 0x1efc30785d90bb6 0x2440d383a5075e)) (q (w 0xa640f785b505ee 0xf5c1ec8ad28123 0x9a40da8238826b 0xb0404d838c834f) (w 0xf5c1ed848c83df 0x8be06a8ade8457 0x1f92172c3310bfd 0x4d43f2433d95a6))) (q (q (w 0x12364d287e6826b 0x140e2d5843d0e61 0x7e426084190b2d 0x16b4145885b057a) (w 0xe3229fc22b00fa 0xf6c17245798052 0x2b2451c42e587b2 0xe322bdc2fd113a)) (q (w 0x2a9a347c1c703b2 0x9a4501497f81b6 0x2a660ed89b6951f 0xa7a564c2f10555) (w 0x3a41604b8d836a 0x8ae28e822a974f 0x69a5eccad70b0d 0x30c3f34bdb8aa6))))) (q (q (q (q (w 0x2b4c2d187e497bb 0x15e25efc3d707b2 0xbec553889d117e 0x15ac1358a330f72) (w 0x8ac49087ed0f02 0xa2c1d683af074a 0x1efc17287f5137a 0x10f43f28731059a)) (q (w 0x16ac2848ad316a2 0x1e641eb83d90b52 0x3344d542e597be 0xb96172848c8af3) (w 0x22fc0d285070a49 0x227406b838d033e 0xf6c17d8a07154e 0x14a4359448d87ae))) (q (q (w 0xf64421833c8a53 0x26943f382e507ae 0x1e642d4848d0f72 0xeb41d781fb17be) (w 0x27e219ec503074a 0x17fc3fa85e30a52 0x28fc0ba831507ee 0x10f4398851b008a)) (q (w 0x2b4c3f285ab0852 0x1e641eb83d907b6 0x1efc13982e517be 0xb964d287e7067a) (w 0xf5c1ec8b510d1d 0x16643f5433d913a 0x7be0fc81ee87ef 0xa41fb822b117e)))) (q (q (q (w 0xa2c03e889d1472 0x1fb42848856891b 0x1a341fb822b0a7e 0x1ee423285c50dbe) (w 0xd5c17382fb0b82 0x1e041358551091a 0x7ec1d683af074a 0x183c3f886130fce)) (q (w 0xd5e172860b0fea 0xd5e1ab82f90679 0x16d417189310bb9 0x6840cf82bd068a) (w 0x2274155802903c6 0x159403e807b0516 0xd5c0fd83af074a 0xcf61728603067a))) (q (q (w 0x22fc15581df03dd 0xcf4115828b113a 0x1fc20f7c1fb00fa 0x7be0fd81ef091a) (w 0xf64569859f0fc9 0x8ae11587eb07ae 0x4d219ec0ef10b5 0xfbc1b741358b36)) (q (w 0x21f40e581df07ef 0x354220887b15be 0x140e18d8b74891b 0x1f9c3fa87ab02de) (w 0x183430182f10f72 0x1fb409a87f10612 0x1efc13981ef0456 0xeb41d783a506ae)))))) (q (q (q (q (q (w 0x10f44ee41ef85ca 0x27e2172c3d707b2 0x5d413982cb1122 0x7bc5ef879886af) (w 0x14a60668a3883df 0x14a2193c32705bd 0x8ac3f6453f860a 0x170621c8b1e8457)) (q (w 0x24722f1c61512c5 0x75454e468f862a 0x7be0f7876a90af 0x2c7a3b5c60b1045) (w 0x10dc1174891887a 0xaf42c98506845f 0x7bc1eb83db03e2 0x1fd418d87aa923b))) (q (q (w 0x4d43f885af0b6a 0xd1448e87ec937b 0x1f403d85e114a2 0x14a203dc7ab0f7e) (w 0x7542b245298612 0xebc1d28ac30552 0x1fc4178828d03de 0x16bc2a243a5826a)) (q (w 0x151609a87f10fea 0x99c2a1854b1441 0x18342d5426784ee 0x183c5698a528a87) (w 0x1fc40f783d707b2 0x274c0f7454b826a 0xf5c1ec8ad30fca 0x24765ec83528feb)))) (q (q (q (w 0x221c3ccc5a30f31 0x4d43f881ef0b2a 0x7c3cc49d38fca 0x1341c6401f83de) (w 0x274c37985a5003e 0x15142f083ad00e6 0x1fc43068ad30fca 0xf5c5a881ef026a)) (q (w 0xbdc16e401f87b2 0x25343d582310526 0x1d3c18a89bd0636 0x1e041368a33123a) (w 0x1fc40f7807d075e 0x1361f18175026a 0xc2c3578b350bb9 0x24743a786cf137a))) (q (q (w 0x7c1308a330b0e 0x10b40ba8545009a 0xf5c1ec8ad30fca 0x18343f383e30e62) (w 0x14e200fc1350fe2 0x28cc3a783091182 0xa2c443878104da 0x143c5a8801f014a)) (q (w 0x1efc0f7822b0ad6 0x2b4c3f285450a96 0x1f9c39883d707b2 0x4d43f887f50c1a) (w 0xa242af804c803f 0x1ec2cf83a50fd6 0xf8c2bf86c510be 0x1cc43df81350fe2))))) (q (q (q (q (w 0x2f74287856b0a82 0xf6c00f83e50fda 0x151409a87f103de 0xf6456987e50a96) (w 0x21ea00fc2e507ae 0xa2c47a404d8a42 0x1ee14982c080e7 0xc6c1a7407d81ca)) (q (w 0x7be32187fc826b 0x1204236847d0f71 0x11fc2378a788457 0x18f2144c7fd0eb2) (w 0x16d42ee42e5886a 0x1e0c48487f8871b 0x19f43578982874b 0x2bba1d7c355075b))) (q (q (w 0x22ec07343d78cb2 0xb02073c099023a 0xfc43eb43d99322 0xd6e1ad82be87b7) (w 0x202229cc4530b2d 0x1dc22a2c773163e 0xf622a5c5210a3a 0x148414983370986)) (q (w 0x2ae2261c1f107ca 0x1966205840d11b2 0x1cc6205802b0819 0x115e1f885b308ad) (w 0x25da3a7c48f0bd5 0x7c4ec87d9001a 0x341db89768f03 0x1e6600f89d5002a)))) (q (q (q (w 0xdfe06c837f0825 0x5040a4844f0259 0x5ee00f817a889f 0x212203fc01f00fd) (w 0x7c46547ab803e 0x1efe00f88e68f73 0x27123ebc01f118d 0x7c12847d9803e)) (q (w 0x1f9600f89ca84a3 0x1f8200bc01f002d 0x7c13d47e1803e 0x1f9e00f8a0484f7) (w 0x3200ac01f0029 0x7c545400d803e 0x1fb600f8a168fd7 0x29123f8c01f1229))) (q (q (w 0x7c19a47f5803e 0x1a5600f8694866b 0x1412424c01f11b5 0x7c5994505803e) (w 0xb4600f82d09177 0x92209bc01f026d 0x7c4dd4249803e 0xb6600f82d8918f)) (q (w 0x271a3eec01f0fb9 0x7c0e448cb803e 0x172441387fe803f 0xe1a0e4c625102a) (w 0x1774398840b0ac6 0x190a413c30b0902 0x116425448d988b2 0x16bc185888c91b7))))))) (q (q (q (q (q (q (w 0x5d4536834e91cf 0x196623a8658922b 0x24e4345816d0949 0x27d2252c3e30862) (w 0xc2c45a499188fa 0x1ff43c187510b5e 0x26f602282049377 0x1ff24e2c26d1405)) (q (w 0x20124e3c7ff0c06 0x204a4e5c6030c12 0x26ca4c7c9cb131e 0xdcc1cd49cb81ca) (w 0x184c305880693a7 0x20343048800940b 0x23f650288fc942f 0x156c502c4710e0d))) (q (q (w 0x26744464a458bb6 0x294e5e9880c911b 0x17f4444841b0509 0x1412142c331119a) (w 0x163c56c82bd049e 0x2a5c1af8093050a 0x2b440fc42858662 0x106c15f82c3052a)) (q (w 0x2332536c3310bfa 0xf421148899112 0xa4c2cb48cd8072 0x26c06f4a8b8b76) (w 0x23de14988f6952f 0x23521bfc47f06fd 0xdaa55cc47d0aba 0xdf41db8015002e)))) (q (q (q (w 0x340f0437d8706 0x3400b801883c3 0xdf44614ad1802a 0xdb441e4b338866) (w 0x10cc463800d002a 0xa5c10b443388e6 0x231e1f98596842f 0x11f459ac46d10a9)) (q (w 0x2f7623885da97b3 0x13925efc2f705bd 0xa225f0c5b906fa 0x7da115c3f50456) (w 0x1f4a0fbc1f1042e 0x155c27342898b6e 0x181c2d7888897c7 0x10ce23484329113))) (q (q (w 0x2f962d786050bf1 0x1fd2413c3eb104d 0x10f45f3c0ef071e 0x13e410b893697d3) (w 0x8e1f58b310046 0x1fd25f5c5250b59 0x8c4234bed89f2 0x13e4432402381de)) (q (w 0x14841c74bef926e 0x44a5f9c5ad17e3 0x165425889370422 0x16ac1c78865084a) (w 0x110c5a080ef0b5a 0x94401482128423 0x12c602489170222 0x1c0a5fac51f1275))))) (q (q (q (q (w 0x1f4c1be4bf784e6 0x2fee21e8af297f3 0x6525fec43515e5 0x2bec2d5419580e2) (w 0x1f644f14afb887a 0x16e41be4bff80fe 0x16bc5834c018b6e 0x300e17a85d8960f)) (q (w 0x1a92602c46f06f9 0x301e0068015002e 0x33a604c0150da5 0x5f403f40cf886e) (w 0x774273418b8316 0x16ec56744378706 0x30360f882c29817 0x1e02607c55909cd))) (q (q (w 0x16e400b4781876e 0x5c6044c118b6e 0xc0445a4c09801a 0x305623e8c089827) (w 0x164c0f88bf503ed 0x2fd61c78b3083ef 0x305e06480dd12ed 0x2fb60798bed1049)) (q (w 0x18f24fbc8bf13ed 0x16c40694c1981b6 0xab40e98b5681a7 0x71c0ec86a09837) (w 0x187e134861e983b 0x2fe05f80cb0da9 0x1762065c51d09fd 0x541b844ff8b6a)))) (q (q (q (w 0x165c1db800d002e 0x11b423e83fd01a6 0x307e0ef86d487fb 0x300a610c4710285) (w 0x280415f4c038b6a 0x24f2611c29300f6 0x15c45104a019402 0x1bf22b9c5e70ae6)) (q (w 0x74c36646fd86de 0x74c00c4c258386 0x6541a24c278386 0xa0403f419582ae) (w 0x7060e0821304f2 0x85e2ca821710c9 0x296a13cc49114c1 0xa4c210878f091e))) (q (q (w 0xe3c43b42818b2a 0x23c3eb4a5b81de 0x3bc047c111021e 0x30a617882a894c3) (w 0x2d1a615c2ed0f15 0x2d1c1b64c2d81ca 0x27b2617c0ef0fea 0x22ce16381b51166)) (q (w 0x2d1c06080d106d9 0xa2c0778a610fea 0x264623689909863 0x7c619cad912ed) (w 0x1fd261ac2930b6a 0x9cc5184c3781de 0x1bbc33f868e9873 0x1654210848f0bd2)))))) (q (q (q (q (q (w 0x245c16182c1062a 0x2fb461b8c2f121e 0x2f9c2d6843d01de 0x217c140468f887a) (w 0x243c1ca82c10d0e 0x14240778c370716 0x1e7c1bc842b07c6 0x2c7434782c70f36)) (q (w 0xa0621e85ad17ce 0x165442f8a770841 0xb0c1608687062a 0x30dc1c5890f072a) (w 0x10ac1f1850901de 0x2f9c2a5839586f2 0x10f42d682810eda 0x38e00980e28503))) (q (q (w 0x208a53bc27304e9 0x8c52d4bed8c2a 0x30be17a877894b7 0xa06140843d14b5) (w 0x2f9c58e83950f89 0xa043e0843d0b5a 0x2f9a140c43d14b6 0x10f414083959862)) (q (w 0x1c402781148503 0x58415e8345032a 0xb41f7836f033e 0x2b241568413081a) (w 0xa2c56c80d515f2 0xfbc5d7404f8a52 0xbb40ec81c716ae 0x1e74163868e832b)))) (q (q (q (w 0xe54140876f0f86 0x1ec1a24281887a 0xec03a80770626 0x12c41b6403b8072) (w 0x30dc4128c0d119e 0x2f9c01d81f101de 0x44203ac43d0502 0x6b203bc0c101d2)) (q (w 0x25342608bb105ae 0xdac20741ad83d2 0x2d7401c81c31712 0x44606a8111055a) (w 0x70c0ea83f716ad 0x12401b80d5055a 0xdc03b8110806f 0x1ffa03bc28b006f))) (q (q (w 0x30c403a811192e6 0x203203ac43d17d2 0x8c5f442818b3e 0x103a16bc075087a) (w 0x1a4a1cacb57005a 0x21621fbc1df0396 0x136c2ec4529851a 0x296e0938c208d1f)) (q (w 0xac445f8a07183d 0x2f9e1468ac89713 0x27e2013c027070d 0x12b23bdc2730ef6) (w 0x7641574be98112 0x3341468b78983f 0x774482800c96f3 0x2424238848300c2))))) (q (q (q (q (w 0x520eec5b505ee 0x48e14d812316b6 0x2d6e184830b0ef1 0x1e8428e851b144d) (w 0x30de06682aa9843 0xf024f3c0cd13cd 0xf8c48e43c181a2 0x260a61dc56b04e6)) (q (w 0x9cc2158703147a 0x5760ae812a947b 0x179a61ec42b1305 0x5bc5944c3f952a) (w 0x23845344c4188c2 0x2eb62b58bac91c3 0x1d0a621c29910b1 0xf142b24c4594d2))) (q (q (w 0xb740ae82e2988f 0xdfc114800c82bb 0xfb41f7836f05ba 0x4dc17985950b1a) (w 0xfbc1fb82ac826f 0x2b1c56942298b2a 0x296a1bfc643071e 0xf442f54a5b85ee)) (q (w 0x1ecc4c14ac787a6 0x15f42564c4984da 0xe24274457d86a6 0x157c0e881dd0713) (w 0x3445b741dd8a46 0x15341f189c096df 0x11b455d49c18a2a 0x2c7c0b1849f0752)))) (q (q (q (w 0x2fcc1f58ad310ee 0xab40ea8c1a9897 0x31360ac849e9837 0x1392627c6151059) (w 0x155c4df4c518a3e 0x12fc5f149bf897e 0x314e1368a3097c7 0x148c2af81d10711)) (q (w 0x315645b80188713 0xab25b7c8c116de 0xab262bc2910182 0x3443504c598b26) (w 0x77c1584c5b8182 0x6bc2674c5d81a2 0x2d4e0668b5298bf 0xc145a988b71839))) (q (q (w 0x65c0ab82da983b 0x296c0a3805d047e 0x158c2ee4197824e 0x2a54296423f8906) (w 0x12fc271452d9126 0x179c2b383e494b7 0x11c46044c6190be 0x124c54a4c638906)) (q (w 0x11741f084ac98cb 0x2f7c093878087c3 0x8fc00f829313b6 0x275424347818b6a) (w 0x2bba4eac5db178a 0x19e449a89db836a 0x2c2c3c187f7138a 0x130c3fd4c67853a)))))))) (q (q (q (q (q (q (q (w 0x130e4758a23163e 0x19d442f8c670eda 0x2c2c3c187f7138a 0xb5c2d18733053a) (w 0xf944ed876c98cf 0x27143fd8679126a 0x276e3fb829d1616 0x27c51885e70ace)) (q (w 0x19d442f8b6918ce 0x2c2c3c187f7138a 0xb5c2d18733053a 0x22bc116870698cf) (w 0x15c1c680810906 0x2f6c11b80b70a82 0x1c2c0da861f034e 0x198409781750fc6))) (q (q (w 0x2c2c3fb89c50cee 0x256205bc21d053a 0x8c44f4838d08b2 0x2dc3b68091066e) (w 0xce416f82dd024e 0xc7404f82930b6a 0x319c18a831b063e 0x2da44e2867d0d5e)) (q (w 0xa7458585c30f06 0x1fdc16b873302ea 0x144461d40b78b46 0x241450283a4834f) (w 0x16d411a81af0376 0x177428a89fc845b 0x260c0ee84590ff2 0x16d40ba843107c6)))) (q (q (q (w 0x11c4386824283bb 0x1fe41d2855f03a2 0x2bba11bc5b5046a 0xce4457805d045a) (w 0x8fc3b6829303ce 0x19e449a80b70b6a 0xa7458587f714ea 0x17616b85a30e66)) (q (w 0x8da0eec1dd0fed 0x8fc0ee82610b42 0x19ec34680b70b6a 0x1fdc53a867d0d5e) (w 0x168c399829d1616 0x2bba02ec05d05ae 0x2c2c09a8679126a 0x7763fb8175053a))) (q (q (w 0x8b60d781bb1135 0x217c52887fb03ba 0xa7458581350cea 0x1db20eec7f702ea) (w 0x1fec2b381dd07ca 0x19d442f8a510bce 0x2c2c02e809f026a 0xb5c3998175053a)) (q (w 0x17605b85a30fee 0xc5418d8781013d 0x130a02ec0b700ba 0x29a433a885f053a) (w 0x187c05bc76d0ea2 0x1d4405981750f06 0x1fea11bc29d1616 0x8dc05b822d034e))))) (q (q (q (q (w 0x29a433b8187053e 0x2cc0ba829d1616 0x284c11840b78ea2 0x4c419b894d08b2) (w 0x1db40de864d0ff2 0x271430f8bc90cee 0xa74585878316d2 0x45c16e80b302ea)) (q (w 0x69e2da829305be 0x6ec09884590749 0x9cc33b8bc90c9a 0xf52116c0b30e12) (w 0x11c02d80970752 0x1b04457812b0fc2 0x1db415f80f301ea 0x8d44f581e7045a))) (q (q (w 0xa4c16f8117034e 0xb3c2da80b7062a 0x1ccc0ba829d1616 0x11e3a881930fee) (w 0x260c006845908ad 0x26a4316855d0862 0x45c24781af0dca 0x1abc16985e9053e)) (q (w 0x1474335885f030e 0x19d433b867d0ff6 0xc6c53488e111d6 0x1d440598047013e) (w 0x5d414e8b0b00ba 0x168c3fb82d70e66 0x39421480fc808f 0x1fe43b682bf163e)))) (q (q (q (w 0x6f40da82930c82 0x27145e480b30cf2 0x1e0c5b48751062a 0x2c2c17a82f7016e) (w 0x1e0a02dc175053a 0x217c528830b13b6 0xa7458581350cea 0x1763fb873302ea)) (q (w 0x77447589670ed9 0x1fec2b3805d061a 0x19d442f8a510bce 0x16c04f831b026a) (w 0x5d414e8b0b008e 0x168c3fb82d70e66 0x31942f4404791da 0x16d447c405b8bce))) (q (q (w 0x11e023893280bb 0x25e291855f1561 0x1dfa05bc55d0bb9 0x28aa09ac4bd03ee) (w 0x1b4a0c3c3091182 0xaa404d819f0052 0x216c15e82f11592 0xc5418d809f0516)) (q (w 0x7761848a38834f 0x79e18481871519 0xc1c1a682690e45 0xd4421483ac83ef) (w 0x5bc230826915f2 0x64c38f872313c2 0x170c51c8309060e 0x8b65f381a70e6a)))))) (q (q (q (q (q (w 0x11842158c490e45 0x2a3438f830702de 0x1cd4116872103ce 0x27dc515422d834e) (w 0x16a42e489e0846f 0x13f427c85290b2e 0xb0412d842703f2 0x26c050848f10b6)) (q (w 0x1c7c0708c410026 0xaa401482370326 0x8b40d387350b86 0x11c392828b03f6) (w 0x118461e423785ae 0xc361a8867d0d5e 0x1c7c391816f04d2 0x1cd411b8309060e))) (q (q (w 0xb5c0238725034e 0x26c5818824834f 0x1cd421581a6846f 0x20fc27441a785ae) (w 0x754291896309ca 0xfec4b483730e6e 0x10ac61e86a9102e 0x79c38f816f08c2)) (q (w 0x8b405581a70e42 0x11c16b87250e6a 0x264c32d8c3c834f 0x5d416b8339966e) (w 0x69c16681fb0f3a 0x14b436343a5808e 0x39428b80410ce2 0x9544fd82c50f3e)))) (q (q (q (w 0x2f7c16e8127043a 0xe34149854113d2 0xc7404f85b50f02 0x28fc18a831b063e) (w 0xe9422c845d08b6 0x1e5c3c986ff166e 0x7ec023879d085a 0xce2020c1a7059a)) (q (w 0xb5c020874308c2 0x7ec023879d02ea 0x1e82020c1a7059a 0x144c3cf81e5109e) (w 0x81c46881ff0a12 0x24d42f38567008a 0x27b433a867910be 0x2d6c04f82690636))) (q (q (w 0x1620ffc2cd05ee 0x1b7400e83bf04d2 0xfec1aa834f04ca 0x193440b86790266) (w 0x2d4166863f0c82 0x1d0c2308aa5003b 0x10b43cb86ff03fe 0x11c3ce804102ea)) (q (w 0x11c41ed4041834e 0x1b2c14d88c680b3 0x120c4a484bf137e 0x7fe2da89fb0bba) (w 0x8760ba842d1305 0xe242af81d11775 0x984136877911d6 0x874359867f06a6))))) (q (q (q (q (w 0x7fa12ac0a502ea 0x148c2e1809100b2 0x2460e8809680b3 0x28c43d081350f61) (w 0x27c048877904da 0x2943af852300b2 0x23ac04bc79d091e 0x11640ba842d13f2)) (q (w 0x69c020875f04aa 0x16a0e8c0470f3a 0x217c33f835304ee 0x116c0e886a70d66) (w 0x1e4c37f825508ba 0x1043af80a502ea 0x746023879d034e 0x31120ffc4610439))) (q (q (w 0x1d0c0ff86b30cfe 0x1e740d380a503a2 0x16447441d1808e 0xe345c1879e80b3) (w 0x4ac4978879076a 0x24441f180590e86 0x253416f815b0146 0x16d416e82bf066e)) (q (w 0xc5418d809f0526 0x1d7c3ce81a703a2 0x1e8202cc0470082 0x2714518867518c2) (w 0x2d6c04f80a504da 0xd3a0e8c75f05ee 0x2940ff825590fe 0x7460ba81d10e86)))) (q (q (q (w 0x2944b689411405 0x1de407280b504da 0xbdc17a82bf0e86 0xc5418d809f0526) (w 0x1e74020805903a2 0x1aea020c1a7008e 0x4c202cc5db0b6a 0x28e20ffc3551066)) (q (w 0xd9c02d42658156 0x10b452f83fb0772 0x12b413c82650673 0x9940814389885a) (w 0x1abc25683890112 0x19f442f88170c82 0xd4c33a86770cf2 0xce2044c175085a))) (q (q (w 0x19e442f88170c82 0x12b413c86750cee 0x5d453a8389885a 0x19fc53a43a584ca) (w 0xe961d283ad8d66 0x26b21dcc4931651 0x9941d2808b010e 0x21e0ba842d0112)) (q (w 0x16c001c00300d9 0xf442b783e10ad2 0x179c59484930922 0x734148867280db) (w 0x230415882ab03a6 0x21d40148a9e8113 0x22e04488c1113a 0xd9e1b383751529))))))) (q (q (q (q (q (q (w 0x9dc1f3864506a5 0x1abc5f48102874b 0xf5633c867d0c82 0x30d21edc2650081) (w 0x115e39f875d018a 0x67c100851716e5 0x3f407282c103ca 0xd4c33c8641126a)) (q (w 0xa4551845704e6 0xa3451c889d0116 0x115e06b86928403 0x10b410044c3818a) (w 0x80604f846102ea 0x15a454a80010005 0xc8c2f3832114be 0x19ac42f8641158e))) (q (q (w 0x10b453a86750cf2 0x11841ed820102ea 0x104043845b08ba 0x99453f4001834e) (w 0x9dc1a986790c82 0x250a001c175085a 0x21e0ba8a1f04e2 0x69c02080030001)) (q (w 0xa40d089768003 0x28e404e889d0076 0x16d4001c2dd16e2 0xc5418d809f051a) (w 0x602080010403 0x19f435781750711 0x1574094801484cb 0x67c0f189770aae)))) (q (q (q (w 0x2274160803b0052 0x394094c28d0b6a 0x9c62da84590bba 0x288c16081f11525) (w 0xa3413282711182 0x3f4072867510be 0x10b405586790c82 0x7c403d427182ea)) (q (w 0x15ac09488c11526 0x11642ee85411362 0x39413883a507ce 0xd4c33c864101fa) (w 0x8d40ba842d04da 0x1ee51c80ab0b6a 0x2ac07e80e705a5 0x1abc19182791472))) (q (q (w 0x19f4335885f0c82 0x27c1a786750cf2 0x1ee0ba842d00f6 0x29a4073c3d504c9) (w 0x1ec05a84610253 0x41008175085a 0x28e2000c1a70082 0x1d7439f83e90986)) (q (w 0x167c3b8407b8116 0x1cfc06283f70117 0x2dca138cbe70403 0x9c446081d50b3e) (w 0x2f9c14682a90052 0x806166820084e3 0x80446083e51525 0x217c52885e70ace))))) (q (q (q (q (w 0x5d413683510cea 0x27c18d889d1472 0x1ee166807b04e2 0x1d740ed8abf0ee1) (w 0x8641c78b508403 0x118462442018402 0x804138c42d02ea 0x216c18a8c41091e)) (q (w 0x1ec09780e10136 0xb3451c889d0052 0x10b402082d70002 0x10b40944001834e) (w 0x118405a807b82ea 0x2a412d8b988253 0x9de0228aaa8403 0x2624184873f04d2))) (q (q (w 0x864629875685a7 0x19044c4830905a6 0xc6c1a78679126a 0x5d421682f1013e) (w 0xe261368b7485a7 0xb3439f82190eae 0xc240ba898905a6 0xb4e178809f0636)) (q (w 0x118405a831b00f5 0x260c44f8a2280f7 0x9c43ae82190f12 0x118403d82cd04e3) (w 0xbc404f831b05a6 0x10b40ba8001060e 0x2002000c041034e 0x2a240e583d58b3e)))) (q (q (q (w 0x1d4c1848a39113a 0x2de24180b687b7 0xf6e00083db0081 0x116e4608b7d1411) (w 0x79455b8517148d 0xa4070809b0582 0xc1c46b8a3914c6 0x130e145876f0f0a)) (q (w 0xd2c33c864112b5 0x5ac09784c304d2 0xa261c76f016a 0xe14585b505e2) (w 0x13e618a831b013e 0x1e14401826d145d 0x130e26188750432 0x8643c283891005))) (q (q (w 0xb34145876f110e 0xf6c0b584f90986 0xb5c0d380410002 0x10606b86d48003) (w 0x69e1f980f30841 0xce21c4c59b0f45 0x217c0ba842d010e 0x190433b88170cea)) (q (w 0x1abc61e43398cf2 0xb8601882e087b7 0x108617681db0551 0x20941f9820110b5) (w 0x77c0e58baf01e6 0x8061458ad9055a 0x1dd430a89631595 0x1cec1a382cd0987)))))) (q (q (q (q (q (w 0x1e2c210880a8a53 0x11408082690b3e 0xafc072842d02ea 0xa3418a82bd03ca) (w 0x2e92080c31b0f6a 0x2954154452d8052 0x2b2a2b7c28d05de 0xce2316c28d0842)) (q (w 0x1d6434f82ef106a 0x18b43c5812904d2 0x10b40ba8279095a 0xb5c39d85290202) (w 0x41c4828d0b36 0x17841a383f5008e 0x1cec2948101075a 0x41c4859b05ae))) (q (q (w 0x17841a383f5008e 0x9a403e89448673 0x2ac36a82490f16 0x281c15482ab0052) (w 0x11843ac82ef0ade 0x10b40ba828d0672 0xb5c39d85290202 0x402383890b36)) (q (w 0x1f62f0834707ea 0x281c01481c7175d 0x92618282a90556 0x19e432089351555) (w 0x5d419cc9ed04d2 0x14ac36a43ad885a 0xc141248a07051e 0x1c6402283ad0f16)))) (q (q (q (w 0x27c03d87590202 0x11c1c4852900fa 0x42cd82d70e76 0x1ee2f0834707ea) (w 0x281c01481c70da9 0x1f618282a90556 0x19e4320893504ed 0x1fc3ca86d48203)) (q (w 0x3cc028826107ba 0x4cc1aa84ad13c6 0x190432686790d56 0x1d6405a896d0c7e) (w 0x2534072856f0326 0xc5419b82bf057a 0x1cec21681750e32 0x11c1c482d70a52))) (q (q (w 0xfd4000807b0eea 0x1462cd85e1068e 0x142124c2ef1629 0x9243ac812908c2) (w 0x11c1c485290e76 0x166c03d877505ae 0x17841a383f50002 0x15cc1f2880e80a3)) (q (w 0x1c5c256817707be 0x19f435785e90fb6 0x179c2b38175085a 0xc6c53a867510be) (w 0x10c31d8b088253 0x203c2b885730c36 0x1fbc3ed871707ca 0x159c2f4842d02ea))))) (q (q (q (q (w 0x9e4094845d0bce 0x217c32086af0646 0x29d433a86790cfa 0x5d4028809f0636) (w 0xb5c294873b085a 0x42cd807b0eea 0xa2c2f0834707ea 0xfd400080470712)) (q (w 0x1c92028c5e1068e 0x15ac610407b814a 0x30f41f18a3d0d5a 0x18ac30a85a88253) (w 0xbc4177873b0eb2 0x6bc1a381778552 0xc6c2f0809f051a 0x9de1468c288493))) (q (q (w 0x17841a382d70491 0x5da124c59b00a2 0xd1c2f082d7051a 0x5de2cd8051035e) (w 0xc321d6c3db0cf9 0xc2438f830d82de 0xb340fe873b113a 0x6bc1a385e105ae)) (q (w 0x7f6124859b00a2 0x4cc029805500b5 0x118442f84470c9a 0x1c7c33a867702de) (w 0xc240fb80ab0e46 0xa2c44e8a9d11ae 0x27c1248051035e 0x1cec37881fd02ee)))) (q (q (q (w 0x178416b872b0b36 0x4ec0c94055868e 0x21c132845913c2 0x227454e80ab14ea) (w 0xd1c2f082d707ea 0x9242cd8051035e 0x1043ac405b885a 0x7f402d80548083)) (q (w 0x21d4391405582ee 0x5bc230842b1892 0x8b439081870e3e 0x178416b83f50e76) (w 0x154124859b068e 0xd1c2f084c280b7 0xb4c2308270810f 0xa2c44e808711ae))) (q (q (w 0x6bc02d8175085a 0x154124859b00a2 0x179c1b383fa80ab 0x1a9c354885f102e) (w 0xe945948491043a 0x39a02dc42d02ea 0x2c12043c42d02ea 0x1de43c08743016a)) (q (w 0x39e18a831b0f1e 0x5d405a846103fd 0xe3422c81288277 0x4ec3a1812713f6) (w 0x39c13481b90f3e 0x10b40ba82df022e 0x1e3c14985b5062a 0x26417040e78636))))))))) (q (q (q (q (q (q (q (q (w 0x7fc50f80fd0133 0x2d4230801d04d2 0xbdc17a87430ef2 0x5d43cb86ff01ce) (w 0x1e3c18f831d085a 0x21e43a1401d8636 0x6c3bc81bf0f02 0x16d416f80a30d96)) (q (w 0xf8c4a68293057e 0xe8c1ed401b8ebe 0x8c42c385270d9e 0x194400d823504da) (w 0x12ec31b83e30a1e 0xb740ad807f0102 0x1e4c38086ff05be 0xc7439281750f2e))) (q (q (w 0x253419b85b5063e 0x7c43d0856b057e 0x1e3c1498315057a 0x25b200dc75f0636) (w 0x1de405a89c51282 0x6c17b82f50e86 0xa4c00e82bf01ca 0x1c9418a831b0f1e)) (q (w 0x14451f801b80f6 0x166c3d182d70e4a 0x17841a383f5008e 0xee402d401d80aa) (w 0x5d437f80b508c2 0x29d4392405b885a 0x6c0ba83ad00f6 0x1e8c02882d70e4a)))) (q (q (q (w 0xd1c1fa804700aa 0x2522051c59b0bc2 0x11641c6855b032e 0x1d0c2da823f0146) (w 0x6c00e81d100b6 0x1c9403d859b0f46 0xfd4023805105ae 0x28e02a85e1068e)) (q (w 0x19b435786e90af9 0x4740ce82d50cde 0x257431786490c2e 0x124424983a50162) (w 0x39e21681751652 0x19ac42f86af00d9 0xe9407386750cfa 0xfe4058842d02ea))) (q (q (w 0x1bfc05580a3013e 0x6c02d87970f26 0x1c9403d859b0f46 0x11c3bc805105ae) (w 0x1542f0834707ea 0x21e0438a7480db 0x21c22c809111d5 0x6c00e875f03a2)) (q (w 0x1c9403d859b0f46 0x11c3bc805105ae 0x1542f0834707ea 0x124c4fc406d80da) (w 0x1e4c37f8087987e 0x1abc1f0827910be 0x6c53a86750cfa 0x1ec2cd80510f46))))) (q (q (q (q (w 0x1543928175085a 0x178416b83f5008e 0x6cc0024091868e 0x15a404b83a30f3e) (w 0x2441f385850956 0x1d0c3cb87930dfe 0x19ec346826d00b6 0x19f43578c3d08b2)) (q (w 0x740e8806d14ea 0x166c02887a30036 0x2c40ba842d00f6 0x11c02a87250172) (w 0xd1c2f082d707ea 0x1e7c2c58862800b 0x16e2a0854d0bba 0x140818043010d))) (q (q (w 0xf8461e845900b6 0x217c32086af04f2 0x29d433a86790cfa 0x743af81d100da) (w 0x1e8c02881af0036 0x5d43c986ff0b36 0x15403d8725085a 0x178416b83f5008e)) (q (w 0x67c00c4005868e 0x28e415e80290136 0xc5400dc89d10b6 0x1e7418d87af051a) (w 0xd1c1fa8047000a 0x166c402401d8bc2 0x1ebc00e82f10087 0xfd4023879d0636)))) (q (q (q (w 0x761a385e1000a 0xfd400280010085 0x1e7446285e1068e 0x17841a383f5008e) (w 0xc1c0214001800a 0x19e43208aa48087 0xc243a989810696 0x1e14134859b100a)) (q (w 0xb3400e80010086 0x1cd41fa80470f3a 0x141a385e105ae 0x10e0218784803b) (w 0xc244c0821916ed 0x9b42cd880509f2 0x1cd42f083470086 0x416b801d0ede))) (q (q (w 0xfd402380050f3a 0x1a4a000c5e1068e 0x163ae81d9038e 0x7340e181d30ce5) (w 0xbc46154005800a 0x10e0ea83f6803b 0x14639f81d30d61 0x1563b082ef0e7d)) (q (w 0xcf439382770e75 0x16e2cd831b062a 0xb7404e81a10da5 0xbc42da8b710052) (w 0xcf4393873b17ce 0xc6c18a828b00b6 0x170439b405b8b36 0xaf40f8873904ea)))))) (q (q (q (q (q (w 0x1c9439385f30526 0xc6c18a8001068e 0x27a02dc05b0692 0x16c18a831b10d2) (w 0x1b6061873a80b7 0xc5414988670002 0x16e02d831b013e 0x1b6000859b00d9)) (q (w 0x1492043c5a30e49 0x2772048c4eb0996 0x29cc49b4097891e 0x15ac51186eb0c6a) (w 0x16b4284828b00b6 0x16e000806d0886 0xdba051c1cd16a5 0x1b52058c0d10182))) (q (q (w 0x7d405840b98386 0x203c49b8a6117de 0x110c2d6803b0a86 0x42f0828b068e) (w 0x110c58f40b18b36 0x1b402d80b081cf 0x2c62218b1c80b7 0x1dd208bc44317d5)) (q (w 0x150c2cd87a3058e 0x16c000806d0886 0x1b4108800080b7 0x9b4373405b80b6) (w 0x47621c8b1c80db 0xb34094c59b0ee9 0x5de2cd8aca8277 0x5da0cbcb1312f5)))) (q (q (q (w 0x16c000813b0b82 0x2a202dc0010186 0x1cda054c0f1023e 0x3c639d873914ee) (w 0xa2c5f584430e42 0x6762cd873a823f 0xc541a68bad0ce9 0x166c4078273067a)) (q (w 0x110c2d6850903ca 0x4a4000805b033a 0xa2c49b819c8367 0x9cc51741b38366) (w 0x74618a8866837f 0xa7c15e81190cd1 0x9a445981b5062a 0x3bc0718c228233))) (q (q (w 0x4643c540e387ea 0x2ac07180bf003e 0x298414987a300b6 0x1444518809f0526) (w 0x1cec407844304e6 0x6cc02d80010b36 0x2fc2d1875e817f 0x2e8451c40bf8366)) (q (w 0x1d543c382ef003e 0x1d041778a8481c7 0x38e14980e30842 0x20945c488bf0081) (w 0x18ac3ac856f05de 0x167c4058a590b5a 0x27c2cd8a4d0942 0x16c00082731462))))) (q (q (q (q (w 0x1664404405b817e 0x28e454981cb017f 0x16c4774119913a 0xa3c22b405b8252) (w 0x281c00282a90562 0x520d9c75d060a 0x1b92091c1230b7a 0x7de28e84bd14f6)) (q (w 0x7f63728a350a01 0x3fe320893501fd 0x1063ac80c50081 0x1872019c19b0065) (w 0x47456541ff82d2 0x16e000805b0b36 0x16a10ec0ff0cf1 0x252202dc0010186))) (q (q (w 0x11ec02e422d88d6 0x2f142ad822c80bb 0xb3c2da8c0300b2 0x30c00040598ef2) (w 0x9260cf86a4845b 0x1cea132c55d13fd 0x14c42644271972a 0x166617805884f3)) (q (w 0x22720bbc22d02ed 0x316449d422d83aa 0x148c0ea897b032e 0x148c57f8000832f) (w 0x258a000c05b02ee 0x2d407e405b8c1a 0xbc4617417782d6 0x9e1e3802685a7)))) (q (q (q (w 0x230216ac28f0ecd 0x7244ce42e185fa 0xc7e21d849a8393 0x1a5a19bc0391521) (w 0xbcc09143498982 0xd9e25e8c508247 0x2a211fc30b047d 0x10f401140a9852e)) (q (w 0x70600881c08047 0x1e0200dc28b0035 0x1c258438d85ee 0xe9621a8c4a8747) (w 0x2ec209ac51f0269 0xa540d643b9852a 0x6561508194835b 0x10820e4c5af0391))) (q (q (w 0xb245e442a1851a 0xf6e163861e878f 0x6b21abc43106ad 0x76c0ca41ad838a) (w 0x71600282b0832b 0x18521eec50912d5 0x25da1efc8850162 0x7fa1f0c00d002e)) (q (w 0xb3450580330ca6 0x17841a384f88067 0x3cc014897683ff 0xaa415588c10626) (w 0xb243af4313857e 0x183402c43e7859a 0x2660a6809880b3 0x2e20a6c0ef0e75))))))) (q (q (q (q (q (q (w 0x77c15640b983a6 0xc545da43f781a2 0x15442c08a1b0d8a 0x18d453943f98ad6) (w 0x1b4c37584c10772 0x374064831b1446 0x76c1508a9d0e4e 0x15ac13983f90e46)) (q (w 0x17841a380f10a22 0x3c627585c30516 0xfe2210cb0d0bd1 0x1cca21dc2690a22) (w 0xd12078c00101e2 0xee40f98867063e 0x72c26082a1071e 0x9d421d87f90f06))) (q (q (w 0x34406086c104e6 0xb5c275828b01aa 0x47a0f9c5e1068e 0xb5c27585c303f6) (w 0x47e07885e1068e 0xdac36084410e95 0xc4461180e912ee 0xab40e581db03be)) (q (w 0x2b640f9811f0556 0x7ec1458001068e 0x4bc07884eb0b86 0x1e0c2208b2a84eb) (w 0x77c21d87410ce6 0x47c15681cb03b6 0xb5c145800103e6 0x9d42f0834701e2)))) (q (q (q (w 0xab41f5839481e3 0x10fc58e8b94823f 0x18544428b9483e7 0x170c2f0834703e6) (w 0x3c400087330e72 0x2f5406a8a6083e7 0x9d60f9828b0886 0x255c1ef848d0ff5)) (q (w 0xd1c13a828b15b2 0x3c42e180010bc2 0x17841a38bed03e6 0x150a078c1f30b86) (w 0x69460b41f3887e 0x9dc5f388590b6a 0x1c7c0b785030e4e 0x9cc21a83eb1832))) (q (q (w 0x7cc39a828b15b2 0x37406486d284eb 0x1c8c2a68ada863f 0x2be432143df87d2) (w 0x5bc1f183df063e 0x2c7438f85090e6e 0x9cc21a8c19108e 0x7cc39a82750e72)) (q (w 0x3c4399873b03fe 0x12345f542758002 0x255c22189650ffa 0x17841a384eb05ae) (w 0xf7e1458ad903f6 0x1ff422bc023101d 0x4078827507be 0x1fec21e8c3088bb))))) (q (q (q (q (w 0x126c220804e8937 0xd1c1ef845d12ca 0x3c40fd80010bc2 0x2c7c5ca40f184ea) (w 0xf7e390843504eb 0x1cec22ec1f30749 0x1784399872107be 0x2ce21efc0f10002)) (q (w 0xd1c3b682d701ce 0x110453040e78bc2 0xf7c07880e701aa 0x1d2073c28b0002) (w 0x1d62f087fd12ca 0x1dc3ba81f3009d 0xd1c07380750882 0xf7c07880010bc2))) (q (q (w 0xaac0ca82ac809f 0x81c1c9858880eb 0x1ad449a868d099e 0x6e433b86790cf6) (w 0x2ee460440e78a9a 0x656000889881e3 0x3022103c5a10e6d 0x13442ae85571082)) (q (w 0x1c9c14985b50bae 0x81c28e87391872 0x1ccc30684750b4e 0x3c21efc2c70002) (w 0x1c7c17b8a13016e 0x2cfc1aa831502de 0x16d438186d10cfe 0x15ac61c87270526)))) (q (q (q (w 0x1ce2078c2c704e6 0xf7c39a80f1163a 0x7dc39c40f1840e 0x2fdc28d85670ad6) (w 0x19e433d89350d1a 0x1c7c2ab816f06aa 0x11f423684811812 0x1cd4103827301e2)) (q (w 0xb1c000873307be 0x1c940ca8b870e76 0x3c413a872081e3 0x150c1d241f7832a) (w 0x6540fb873b0bc2 0x439980f10e42 0x43cd40f1809e 0x23b20fbc04f032b))) (q (q (w 0x17841a382d712ca 0x1e820fbc0f103ee 0x183441542078046 0xd1c16b85990f46) (w 0xb5a13ac79f0bc2 0x13ac2f08347022e 0x167413a411781e2 0x13e02780f103ee)) (q (w 0xb5a13ac4eb17d5 0x8462f083470422 0xb5c415860d08ad 0x13c08b85e1068e) (w 0x3c410880f103ee 0x45e2758bf4809f 0x16fc108c37d0815 0x165a1efc58d0b7a)))))) (q (q (q (q (q (w 0x2fd222bc40b09a6 0x17841a382d70162 0x13e02781f701e2 0x1ff2058c02d06d5) (w 0x7de00080f19672 0x299a24dc5990ff9 0x12c615882a9051e 0x12ee21a83eb1751)) (q (w 0xee2261cb8f1835 0xc1404441ab8356 0x1cc4063836a89a7 0x11dc44784f98816) (w 0x12ac57883988a3f 0x24e44c2869e8a4f 0x1cc45af452984e6 0x147e00f851e8a87))) (q (q (w 0xd1c3c38b6707f1 0x2ac57182c08adf 0x6bc1028a9d03ca 0x19e44a38641126a) (w 0x1d540b5870904e6 0x313c2d68b270a12 0xfac21a83470516 0x13c2f08045059a)) (q (w 0x1c4494457183ee 0x7a40e08ac3068a 0x230c2a1856f129a 0x2b4c07a84af0516) (w 0x14245f8880910ee 0x313c423882d1682 0x10d41f585710ee2 0xd1c2cc879f0e26)))) (q (q (q (w 0x7dc02780f70bc2 0x15be13489468383 0x32407c8c2d175d 0x190400e80ab01ba) (w 0x6e433c889d153a 0x1c644a38709035e 0x9cc166816b0516 0x15c6559878a81f3)) (q (w 0x7ec02280f917d5 0x3e62d685091016 0x1e2c00e81ab0489 0x1a341a8806d04c2) (w 0xf1437786eb0cfe 0xc5401383870bd6 0x70c4a681e91186 0x15ac24784af1182))) (q (q (w 0x3244078ad30daa 0x306c5a08bf101ba 0x1d640b580f90eea 0x16b44168b270a12) (w 0x17841a3828b189e 0x1e8c21a83eb1016 0x9e0fb804f0382 0x1b606380d90031)) (q (w 0xe6207cc1370a3d 0x9a017c035005e 0x3640a440358b3a 0x6ec1398946826f) (w 0x6ae27c840c8293 0x9e01380351795 0xd6166813b0ed9 0x9cc384881d1439))))) (q (q (q (q (w 0x38c21d81188277 0x1e6c3a882ef023a 0x70614984cb0002 0x1c2407280ab0f99) (w 0x1e6c022885b153a 0x5ac09d81af0002 0x43b641c18382 0xc542e080350382)) (q (w 0x6fc08e87fa8383 0xd4000876d0002 0x23b42e081c1006b 0xc6c2e08034823b) (w 0x9c027811d013e 0x1e0c13489b2806b 0x10c416682a101ca 0x1db4022885b02ea))) (q (q (w 0xc54000879b0fee 0xa8419c8782823b 0x1140ba8431059a 0x43cd87f70eda) (w 0x2ac100411d823a 0xd3c33c86411696 0x1fdc3b68175059a 0x27c18d80010f36)) (q (w 0x13c2f08347023a 0xd1c2f18035004e 0x11c01a80270bc2 0xd62f08347006a) (w 0x1dcc3ae826d07f1 0x2c741508509023b 0xa4c16683e70b5a 0x46417787568383)))) (q (q (q (w 0x19e438480e30876 0xa4c1398205126a 0x38e02780450996 0xd3433a885f0841) (w 0xc5408cc38f04e6 0x47407181e5057a 0x16b458e82a10a12 0x13c21f81c10526)) (q (w 0x7de2a88b0e81c7 0x217c100cb0d1481 0x3e43a187090cea 0xe3c3d081f70ef2) (w 0x252207cc701087e 0x16f42df83df08e6 0x3e418a81be83ef 0x12f442840f98f42))) (q (q (w 0x1d7c59b81f701f2 0x10fc0e0829301c6 0x38e01a8027009e 0x3e6022816b1365) (w 0x13c166831b0231 0x9c58e809f006a 0x130453983b88233 0x37406486350d26)) (q (w 0x288c0ed80750dd6 0x4643b9811d0ad6 0xa2c01d8b1d0a12 0x9c2f083470b5a) (w 0xee04f831b006a 0x8140d781e503f9 0x24d4346899300eb 0x19e433d851d097a)))))))) (q (q (q (q (q (q (w 0x30e428d834d0f42 0xf9c3af8b37008a 0x9c02780f70076 0x27c18d8035087e) (w 0x1d4577403b81c6 0x12f428e80450a36 0x2c7c01d407584e6 0xee01a843f004e)) (q (w 0xfac24a87d31665 0x10ca08cc3df01c7 0x165c2de83df095e 0x47625e88a507d6) (w 0xdf201dc59d0075 0x10d401a41bf8b7e 0x165c260836a806b 0x11242df88c30e62))) (q (q (w 0x21dc56986f30136 0x2334149838f06fe 0x233452e41c187d6 0x10c43ce41f787d6) (w 0x17841a38bd683fb 0x6201ac03b006a 0x1d201dc0dd0192 0x19e433d89350d1a)) (q (w 0xc6c61c834d101e 0x1f4a03ac273059a 0x4642398a791676 0xe3a08cc3eb092a) (w 0x27c1498119023a 0x10fc013804f00ea 0x1dd401a80010ffa 0x1ff421f8b1f006a)))) (q (q (q (w 0x9e01a80270002 0xd1c62780010ff9 0x9e01a80270bc2 0x130a01ac1b90add) (w 0xa2c5de407581b6 0x1ec061879c8233 0x1ee07b82c903fe 0xd402e816b0e85)) (q (w 0x1e7428c80450c1a 0xd208ec75f0f3e 0x1d7c3cf8519008a 0x1d5413483c6806b) (w 0x8162d089c90ee2 0xd608e81750069 0x4ea08ec665053d 0x1fe43b687510376))) (q (q (w 0x11c000860d00ba 0x1762f08347032a 0x24d4019805903f9 0x13ac38486790c82) (w 0x27642648743166e 0xb4c42c89eb071a 0xa4c02285190ef2 0x1e7c3cb86ff006a)) (q (w 0x311a019c5b50ebe 0x17744618c43098e 0x120401ac2f70356 0x23342da8235040a) (w 0x2d2a02cc43507d6 0x1904400813b8166 0x251c33c81bb0e5a 0x7f6022898106aa))))) (q (q (q (q (w 0x7f2102c60d0cb1 0xcda0fec83704e6 0xb140d380f5125e 0xb7c1c784fd1222) (w 0x12ec17a89eb10b2 0xfac102875d0526 0x8140fe85b5086a 0x69e2da843507d6)) (q (w 0x16d424088270069 0x69a01ac3eb119a 0xd41f5803300b2 0xc5402e84350bc2) (w 0xce0ff807b063a 0xd1c0ca80c3008d 0x6f41e340358bc2 0x8141d2405984da))) (q (q (w 0x7fc01a843507d6 0xce2da85e10066 0x38a02ec0b307b5 0x12f41c781c108ea) (w 0x10d42da829310b2 0xcc0ff803507d6 0x13c2f0831b013e 0x2cc08e4033804e)) (q (w 0x9a44c588d080f7 0xb3410e835281c7 0x4760da811c832b 0x16342d885b30421) (w 0x7060618026834f 0x124c24881991529 0x24741bb84cd0d1a 0x261c33d898d0ef6)))) (q (q (q (w 0x1a7c0ba843107c6 0x1fe438587cf0fee 0x114166800104e6 0x7f43ce41998a36) (w 0xe2c58641fd859a 0x7f4218852913f2 0x9cc1a9867d0d5e 0x1e120fec981059a)) (q (w 0x6bc40080e710ba 0x1144c08353131a 0x2aaa073c2cd04e6 0x190449a80e70862) (w 0xb3413983530cf2 0x11421a8c191302 0x2002073c51b0332 0x2c140ffc79d0b42))) (q (q (w 0x10d40fe863d0156 0x9c0e080e70332 0x2e6a073c04f0066 0x150c00288df04da) (w 0x20942e585c9113a 0x1494279890f0b2e 0x211c416828b0976 0x10d43b787710df6)) (q (w 0x43b6883707d6 0x9c01980c30bc2 0x1d7a002c0e7009e 0x1607380051232) (w 0xe2c2b580cb0ff5 0xf8c2948175123a 0x43fb82730a36 0x30c16680330bc2)))))) (q (q (q (q (q (w 0x39e0278027000a 0x7dc0cccb1d071d 0x1784061843503fb 0x1401380e7040b) (w 0x4102876c81cf 0x16002802701ce 0x2e7a073c53505c5 0x1fdc3c1851516d2)) (q (w 0xd1c56180010ff2 0x2c441338586840b 0x1bac357868d13f2 0xf8c2b58a230dda) (w 0x13ec3bf42118a2a 0x148414583e50f56 0x2304360421d8f62 0xc24122cb7d140e))) (q (q (w 0x84410e87fa84cf 0x1f3c3fb81750862 0x81400087f90e16 0x13c2f083470382) (w 0x2da2019c0050066 0x5d41a3850310ea 0x174401582b08383 0x1fec1b386e51352)) (q (w 0x27c00087f70382 0x16c4b181d504ee 0x14013804f0066 0x176a019c027006a) (w 0xd61788be7080a 0xca0e0c3e31229 0x9c2f0800508ba 0x9e02280e2800b)))) (q (q (q (w 0x305a019c013046d 0x18c09140e38982 0x16f40734063969a 0x48e2d9801481cf) (w 0x216a102c60911fd 0x67c350421181ca 0xaec4bb421d8052 0x35c60f423781ae)) (q (w 0xa7e22a88968527 0x2a3a150c0e11539 0x106c2d542c5859a 0x2a72171c85b0bfa) (w 0x25344bb823703a6 0x81215dc28b0576 0x83c1f342f5862a 0x16ec3da431b81ee))) (q (q (w 0x5c3cc431d8b5e 0x2f142ed849d0a76 0x180c16e85fd0bf6 0xce6178828d066f) (w 0xbd62cd831d05e9 0x3cc01481a10da9 0xb7442d8a39113a 0x84407e434d851a)) (q (w 0x1d6433c80b50c82 0xd3400e82ef138a 0x166c18a880502ea 0x741788336803b) (w 0xa342cd831d062a 0x252200ec09f05ea 0x180c5e385d90d86 0x271443f88608423))))) (q (w 0x84417b82d30e86 0x180c2fe848f093a 0x166c3d189010f3a 0xc7400e878f062a) (w 0x1d8b36 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,8523522113),(1,9372085505716045439157),(2,1040449),(4,1130529961582698643),(6,128657491853445),(10,128657491853459),(11,128657491853475),(12,1008895386771816544),(13,1008910782753579104),(14,5172232352070162212334049648082969),(15,102815948365981),(17,15503892633),(19,250083535267864044714592567321),(23,1477237858288402439),(25,1035927431373037715),(26,77380587633856782364270773),(27,7969952806080905289881),(29,8265100711259184210016),(31,84628054252211733449089029),(32,9297974253752610160668),(33,1031423831544315944),(35,9371954912322101698613),(38,127007888580761),(39,8523358232),(40,54709981492775205646696476),(42,6973684503757633945628),(43,1582216129874555527191914881269764),(44,3726535066005186781209),(45,139103590686889),(46,19647000126294062669209625),(47,4787228084364564846807963481251985),(49,66498963701488990584733843),(50,544755279439118144216222564484),(54,8265100700813488201824),(57,1139536612759609513),(58,65289853387414776134738054),(59,972894629648474265),(61,217894373831218552184621965320),(62,9297974262550314066044),(63,95668115996806),(67,98966247743512),(68,846776247090577452),(69,125355600551976),(71,972875386315784340),(72,128104379768933),(75,118760544608351),(76,351306061514465296),(79,1523770),(81,815246651652546713),(82,810717758425079833),(83,66498742336053757865033852),(84,945843343459516563),(88,887299847174111366),(91,9335178527111715979421),(92,9297974257601974780028),(94,954846687443263509),(95,126459139039334),(97,2072801),(101,1144041314314780870),(103,139102516387993),(105,1139539913844867250),(113,619039239021644250672329302150),(115,8744815140217403359386),(120,138553767657556),(124,217897094025047197685853134870),(127,8539342608866892745306607861309448),(128,794812212361430883398437830681),(132,53198971810228306418278551),(136,139652205281406),(139,14295441511),(140,1031441424804323485),(141,284375701607084907073009647046406994147816392953593862),(142,1784990710425674461423795825704968),(143,8412688192241204084884),(144,129757741392035),(145,1139548710139166867),(148,138549740085288),(154,9482666911307599921321),(155,66498779238544706290942085),(157,84628386334137457471365145),(164,257522055946633326866863489032),(166,138548599554072),(167,128108406833255),(174,619035913036677177452637946002),(176,11946737823),(185,9445872506202085826686),(187,693273021504083733080027897878),(189,1013405584475791494),(195,9334867745748857036824),(197,869290396399902854),(201,1008911880453062808),(202,30075892993129595644580851823545622536),(203,1031423831812915352),(204,15369699527),(205,89464347826477860678557704),(206,138548666343448),(211,9335183030712350212309),(213,66498890031626627358892166),(214,9371977419324921290915),(217,815243902067245096),(223,9261319493223376789691),(224,29319919509893120380043289),(226,6936791004621004177448),(228,139105067008126),(231,1044930232648343685),(232,11946631231),(235,138553900974133),(238,139100368904340),(240,579421832369809290518511001762),(243,9334867745748857061400),(245,125357210992693),(247,1135028062309548116),(249,16980386005),(251,9371977436918919635142),(252,1035923583082487970),(254,1144040214467641557),(255,125359359426656),(256,1720492168932483175),(258,140204511600830),(259,959365686944907316),(263,140199075184697),(266,70124781871093701105991844),(267,118759269539972),(268,1892521),(270,9371698181301932802174),(273,10920724717956950687769),(276,69218862436271958973906984),(277,1053963823134769180),(278,125906699329705),(279,8449568151996413976710),(281,584378427639960483573290868876),(283,619027450297644916822869450898),(287,1139548158436941981),(290,7822266263499940536404),(292,8412467489468834676836),(296,105015240040582),(297,139654017663153),(298,1589806406750896160),(300,131403183644834),(306,76473302901284455144849452),(307,9335007363935180660820),(312,138553767165976),(314,125358822457447),(315,139100771754148),(316,1067479570826682530),(317,869292046472691846),(320,139653278580821),(322,1153061706903593148),(324,1148547112965390514),(329,6936791021115491459205),(335,122606016749714),(336,64079746899606140114583684),(349,9224227820301121200274),(354,11806353092075116109849),(360,76473265985269511482540165),(362,959366238043398301),(363,139653010686105),(364,1067479020399337635),(365,855787295844155546),(368,1139516820744904867),(369,1153061709118161077),(370,139102516387988),(372,140753059455189),(390,3579051192006268551197),(393,9224227824150217375913),(397,1148516865388519449),(398,140204577882170),(399,7859128216003466666008),(400,210015244214319),(401,1720444883153936415),(403,5071181815188910778404036479852698),(405,9408708775686597656730),(409,9445881510102939951297),(410,9408708775685926494342),(412,9408979025749301747893),(414,12752167065),(415,19647110842791150504640532),(417,140754602434719),(420,1031441426414936227),(427,3579091724402310848537),(429,1157531219052994710),(436,21878325319),(437,887298196832829572),(438,109412279795844),(439,950348591616016516),(440,1022406185653944452),(446,1053968221517553861),(450,124807321895075),(451,125358017388676),(452,138550545391668),(455,1884359),(458,8412688192243150135444),(465,65289041676625739242455173),(467,923326993851793540),(470,1445708812874588192),(471,29319845722916825139118112),(472,986377388634980484),(473,1058434982672908420),(475,128657491853447),(476,76775128338643663489106083),(477,202317119479856),(480,846776247359053957),(483,2398315446753187569689),(490,125359358738517),(491,1391648021737144345),(492,8560329705974532554918),(493,2398315445104255696916),(494,1253481),(495,9261296970277639069883),(496,75566497784037700388667526),(500,139100369035427),(507,1031423832416788613),(510,76473782503115174597796018),(523,139650057355365),(539,8707894651364685750405),(547,124826276785104381853261853),(551,465521675725584822268471689356),(555,619040448021282386037536604338),(557,8264988121268969775200),(580,1135030266232471708),(582,9482657895311513690246),(586,123709756735686),(588,1148541614534836422),(589,138552693006420),(591,1144037465621479582),(594,29319919527910266259087385),(600,846776246755106900),(604,9445746397716004733009),(605,1144039664711803078),(617,6678500570337662631980),(622,139101174407316),(639,1153060608666992827),(642,869292596295499910),(659,257520848090868998546271764488),(661,846776247359086725),(662,9297911205007094595708),(667,1126031314254446770),(668,1017936126030790834),(671,99517413433497),(673,66498890031626628634001542),(674,1035946668396937256),(677,128108607602728),(679,9445881521099197137074),(695,257511175282165855684212817928),(696,9297974255401676275756),(698,1657384043480358960),(699,131407344877742),(700,869294244891959449),(701,76472380379406792505098386),(739,116560312967220),(761,864783497632882741),(768,37782916796574630708518941),(780,2150158270771006118228631549427716),(781,14794766178158820032578),(784,3449141),(785,3481897),(786,139105066270805),(787,3547417),(788,12953542822),(789,9298208420038216753177),(792,3726679202636423659528),(793,1657456061491839024),(794,3481959),(796,19948530537359028045004804),(800,3449113),(801,14765695124),(803,139105067114622),(805,1053962173263708200),(806,3416349),(807,3547421),(811,131407546204334),(814,3547433),(815,3023177),(816,3416365),(817,3547437),(819,9445872513899807908021),(825,774708206148550700),(831,3547457),(832,14499618272979467206722),(834,459406197741830160),(837,3449161),(838,3481969),(839,77380587633865579531042981),(841,756693807639068712),(842,9445602263832808628358),(844,9445872482560639344809),(845,4058770142157374881862),(846,2892117),(848,1144003375592931454),(850,1026909785281298532),(855,3514721),(856,729668911339962396),(858,3416421),(859,3481957),(862,1035916984536039526),(864,954852191243370580),(869,810737003167514676),(870,864780198695960640),(873,729666712316706840),(874,1134996176338190460),(875,9224218816401005355167),(876,125355600879656),(877,37782916796574630708224025),(882,129757876101284),(890,386269332112014665571836854288),(891,89462576925535985947975705),(894,66498779121444518171295876),(897,1657385142521823273),(898,436895897461530649),(899,1053962173800874068),(900,1441187617638162457),(904,564532698138107373520033136656),(910,9371792765691542872190),(920,990910679573217413),(930,1153061709118554207),(935,1720497661725753406),(949,17114341529),(979,348491517940598320471259966793280332890144),(980,2097257),(984,17181761705),(985,1589806406750830624),(988,869299743993495686),(989,1067470223769706644),(991,619026846056096037842839535750),(1000,140200283291802),(1001,1126029114828538034),(1003,97867340628112),(1004,140200551514246),(1006,1139541012483776675),(1010,106115691053190),(1011,9445872497403912102021),(1013,9408708771837367287942),(1014,9445602263833077088390),(1016,869290396399935622),(1018,1144037465151553686),(1034,139105066459262),(1035,3416405),(1036,25636626511),(1037,139653278580789),(1039,1053968771944571045),(1040,1026915284316102803),(1041,2097305),(1042,1360019),(1044,3383655),(1045,17181614233),(1046,2097365),(1047,3416445),(1048,3121473),(1052,7859159751647963676829),(1053,990910679572750483),(1054,122060287942854),(1056,1126024166355148978),(1057,3579051187057056784409),(1058,84628386293598462949924884),(1059,1900757),(1060,8560320691625230835845),(1061,9335178530960543547549),(1062,9371945871033557065817),(1064,137454121820338),(1065,8449455562006669402260),(1066,1144042962843959422),(1067,125906229469332),(1069,12752167062),(1071,3383679),(1074,118761350283417),(1075,12752142489),(1077,117110606307475),(1078,3137905),(1079,4685959440113139580969),(1080,3121521),(1081,1148557008368713906),(1082,139100369035433),(1083,118761551610006),(1084,3726679198787797491737),(1085,15571001497),(1086,77682081124419699876339860),(1088,11843246596168608317472),(1089,117112082825364),(1090,17181761765),(1091,1139510223473844393),(1092,1148557006153941126),(1093,1153061709319864508),(1094,9445872493555621273726),(1096,15369314457),(1097,2150158270771006118235229424582662),(1098,8560320682280187363476),(1102,12617949348),(1104,38387453493361539474456656),(1105,84628386293605060825030681),(1106,140752992379096),(1107,1157541660923265108),(1108,1157524068602740788),(1109,1157564200911634496),(1110,7859114700806403817619),(1112,1337599879211679764),(1114,9445872513899338105005),(1115,103366240968851),(1116,1139516820744978580),(1117,7121240442505805373574),(1118,16980443329),(1119,125906699329699),(1120,103366241099939),(1121,120960776315076),(1124,106114617516182),(1125,869292046204256390),(1126,14497235079),(1127,11342733462),(1129,16980287681),(1130,1153061709319864540),(1131,1139510223473844388),(1132,14295400541),(1133,12987503176741796053024),(1134,1004400035360940166),(1137,6936791021115491508372),(1138,1062977070912282820),(1139,9445881522746786422941),(1140,125356405858356),(1141,15302557876),(1142,16913170485),(1143,138553900974165),(1144,12953542806),(1145,9445872513898264404125),(1146,9335083931726721204393),(1147,17114292374),(1149,797232803100295327),(1150,141295700672576),(1152,1148557009979449534),(1153,1148557009979408572),(1155,13023869738784070877252),(1156,9335178527112722612397),(1157,13577375654783514107984),(1158,8560320698774942154884),(1159,15637995687),(1161,140202833838240),(1163,972865490711134341),(1164,125355600289832),(1165,990912329042010308),(1167,1026937827122905220),(1168,1031430429688086701),(1169,9445872513898734166197),(1170,1148557009039663285),(1171,1139531116543770772),(1173,106115422920868),(1174,9445602264932320223377),(1176,121506639339669),(1178,3449129),(1179,11946737817),(1180,1477234008789426201),(1182,12148064406),(1183,12752216214),(1187,257511175282179366483094929416),(1188,1053962173263806516),(1189,11806208973589243486233),(1190,12752068771),(1191,9335097462319832735908),(1192,8707903660214080315556),(1193,1585320401054588960),(1194,1139540462862344365),(1196,1585320401322639385),(1199,140754535039000),(1200,106389051208817216625811481),(1201,17181745321),(1202,16980385945),(1205,1900697),(1207,11946606655),(1208,33249297426088779391221828),(1209,139650057355349),(1210,127006345150633),(1211,9224173766658688598148),(1212,9371815283689679724670),(1214,1153060608600219836),(1215,117110941851805),(1216,1008892082800304153),(1217,1585320401323098144),(1220,1139514621720625180),(1223,141295700901984),(1224,9335106465120168443968),(1226,959370086871089309),(1227,990909030103982228),(1228,17181769941),(1229,32644834489258216765390877),(1230,140754468954238),(1231,17181712597),(1232,9371810779537410039833),(1233,9371995421074818834541),(1234,2097377),(1235,1843393),(1237,869294244891959444),(1239,7969952814327443783833),(1241,217897094025047192737782349832),(1242,89464237146016167670128648),(1243,842272647731773588),(1244,118761551593620),(1245,633902377584678750413574733852),(1246,89464347826477860678582297),(1248,1657380194719637549),(1249,1337628469936914480),(1250,11806353092075854340121),(1251,1157541660923494484),(1253,373884490630545322413180264456),(1254,121510733480134),(1255,104465551450281),(1256,720660062952120456),(1257,12101951378660568727560),(1258,42540427933784759116402915815586152604),(1259,13577290084189959725097),(1262,122060287819929),(1263,1153061707172241598),(1264,66498742336049359281422377),(1266,15237983497860846248037),(1267,1139510223473713305),(1268,8744815141316982169778),(1271,1157548257858814016),(1272,1153061709117382719),(1273,116560313163828),(1274,1053962173263904832),(1276,1585320401457315872),(1277,9335119980317432512564),(1279,1053962173263740972),(1280,8486362560952299438230),(1282,76473192162263870943240276),(1283,103366241001619),(1286,103366241132707),(1287,11843278118066659557384),(1288,3671373656387890066311025749393433),(1289,1139539913710731452),(1290,11400340065522666471449),(1291,1157550457016320096),(1292,141304223744064),(1294,10920724719606218129433),(1296,2576128492272046993798200480104454),(1297,210015244574782),(1298,8486533703786325909568),(1299,1052319159613538025705380118576),(1300,125357211164736),(1302,1914090321752105008),(1305,33249297399065530211737625),(1307,9371999959316109738182),(1308,12617949332),(1309,864790645868568640),(1312,210015244574814),(1313,8486317523306758316182),(1314,42540427933788688125379713754247438420),(1316,1657384043010195497),(1317,9445872513898734067869),(1318,138550545711189),(1319,138552693653628),(1321,139653279285374),(1323,1139514621720789020),(1325,1062978720246833316),(1328,118759202431124),(1330,9334903781142609231896),(1331,815240603533221972),(1332,11806353092076257083421),(1333,89466672607154294797762601),(1334,77380661420840224296542376),(1335,105564659392553),(1336,1139548708125704244),(1340,1135035763589218428),(1342,1062975419295498403),(1344,202317388120143),(1345,1585320401323098191),(1347,99135754527527676284313625),(1348,8264956585624875040796),(1349,140202900865211),(1350,6936791016166279774232),(1353,8486317514509389709340),(1355,6641530511650326749316),(1356,1031427131153162388),(1357,468422745060147208),(1358,12148048020),(1360,576949277132525492164082499736),(1363,106115020071060),(1364,99517413490845),(1366,954862638415978580),(1367,2892057),(1369,9297974259800998035580),(1370,108313908920452),(1372,9445881522747860492493),(1373,8412706208291128754380),(1374,103366241132713),(1375,454916894382858265),(1376,3136239257295480135705),(1377,102816485318825),(1378,12752167078),(1382,2089185),(1383,9224227824150619857043),(1384,1053965472738410592),(1385,14899912902),(1386,864790644794064940),(1387,3023169),(1388,1458311),(1390,140754603065531),(1391,69218973125743600217522310),(1392,99135754527527676150095897),(1394,106115020202148),(1395,990910679572963476),(1396,1661864000386105376),(1397,9445872513899740758189),(1398,118761551609951),(1399,1333101226581327897),(1400,2892105),(1401,17114833112),(1402,1612358492500041798),(1403,16980312257),(1405,17114382489),(1406,972894631594852445),(1408,12147007509),(1411,140204713033918),(1416,1657394489109307489),(1419,9298208468419345621017),(1420,17114529985),(1421,140202028310681),(1422,15504023768),(1423,15369699497),(1424,227061969969255),(1425,4685959440663499489328),(1426,32644834448723071541313544),(1430,106690950460167170545598472),(1431,972865491113812104),(1432,14295810201),(1434,76776124651994072762384510),(1435,810740296265924657),(1436,125358553669716),(1438,84628386293598463151251476),(1439,1441187619047645225),(1440,15503917225),(1441,65288193085858804929790084),(1442,9335178522162772295744),(1443,15503483030),(1444,1153061707440677054),(1445,10330613566178083414036),(1447,58035080899032148666163225),(1448,14899789971),(1450,9371761239394169684094),(1451,8412688192243149996164),(1452,17114833128),(1453,1139514620110077996),(1454,815249400431583365),(1455,544758907139085341769740632196),(1456,1157541660788949056),(1457,15302295677),(1458,127005539770518),(1461,1157519670690938924),(1462,15369674921),(1463,8264988121268969742432),(1464,1139515171880214682),(1468,102816485187737),(1469,954862637341638700),(1471,9371761233896812986494),(1472,563009333559009305),(1474,125358553669732),(1477,140199679353001),(1478,11363446580124294914068),(1479,7859263334438789087366),(1480,116558434115608),(1481,140752790421528),(1483,98966247874584),(1485,32644834489247221447786521),(1486,633902378470203585729769668789),(1488,8412530538214551486492),(1489,129207918698628),(1491,97867676197011),(1493,15101239489),(1495,628949709146599426510627586180),(1497,9445872506201146138781),(1499,11806353092075854307353),(1503,126458737082518),(1504,14765694997),(1505,77380587521250845002809429),(1506,1153060609606656188),(1507,140204712763580),(1509,138553766936629),(1510,138553767395452),(1511,125357211492416),(1512,139650057355389),(1513,139652204839013),(1514,15302557821),(1516,9372085528807870210174),(1518,9445872513898667016349),(1520,631425288764845945698136006820),(1521,1139539913710534820),(1522,1148557009174143198),(1523,139100771754132),(1528,15637995689),(1529,14497145001),(1531,1657385142521962537),(1532,75566313316601913243377842),(1533,17114833049),(1534,17114833109),(1535,1148515773192470662),(1536,1148555909058437317),(1538,8634107672321068671133),(1539,1053967671761666148),(1540,1053962173263577112),(1541,9408695264887715373203),(1542,127006345076886),(1543,8671001163216125796516),(1544,140204578537635),(1545,9445872513899338145965),(1546,76473192162267170082062360),(1547,75565722854139123649912966),(1549,65289853518020815200002196),(1550,9371761236095299428478),(1554,7084364968756828586048),(1555,8264956589474239889504),(1561,1125997774250328196),(1563,846776247694631065),(1566,1585320401323073568),(1574,1144037465621479585),(1578,67706782689431551839600736),(1579,99516809420947),(1581,9371761230047717007486),(1582,1031427680908812421),(1583,13134824933800324931652),(1585,9335106465116410019864)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2478315 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xce4102c2051009 0x844480879c8423 0x74216809f040a 0x762cd8315063a) (w 0x84651c852d1139 0x1d64188862b039d 0x2e2c15d86d517fe 0x3cc1088719129a)) (q (w 0x73e14582bd10b6 0x73c108c7050ee9 0xb3c18a8347040a 0x762cd87a3003a) (w 0x21e431584e51015 0x2a741f180410056 0x3cc4a680b90daa 0x2b34402821110b6))) (q (q (w 0x742c5859b062a 0xb8a00ec59b0f46 0x1431280b98c06 0x81600a83e0839f) (w 0x73a108caaf094d 0x258c47441cf862a 0xb8e382875e85a7 0x73c3ce860305a6)) (q (w 0x1400e86251202 0x18145e1401d862a 0xbd618388b4839f 0x2752102c3b70409) (w 0x14bc10242f785e2 0x277c18ecbc50bb2 0x252219bc5fb0bb6 0x180c5e385d90a5e)))) (q (q (q (w 0xd3610787748673 0xd3431283150171 0x3dc2cd801d059a 0x168c00e831b000a) (w 0x17644f48854803b 0xbc417b8127178a 0x26205cc28d16e2 0x5dc09881330106)) (q (w 0x2d40b586270c9e 0x20e05a86270206 0x1d6c04186b31879 0x17642eb830908b2) (w 0x201c21681750fe6 0x269405c87b7062e 0x204c31283f5062a 0x20e00e80050b36))) (q (q (w 0x6a404184d104f1 0x106415e859709ea 0xa2c2d585a910b6 0x166c4098625062a) (w 0x2032041c005003a 0xaec4b1875b157e 0xb3415f877701e6 0xa2c4d288070106)) (q (w 0x166c4098625062a 0x144b9801d000a 0x148c2744083803a 0xf8c0158879101a) (w 0x25345bf86a1153a 0xc243ad8193014e 0x18941fa80f70bba 0x216c07988130006))))) (q (q (q (q (w 0x227410e8a388133 0xaf407980990ba6 0x263c306828b10b6 0x166c4098315068e) (w 0x25cc041801d000a 0x8da04cc01d000a 0x28e415e8a07033e 0xc543ad828b113a)) (q (w 0x204c04c85d10c4a 0x14041859b003a 0xc18980a68173 0x2e409781930516) (w 0xfd41a380f70c1a 0x173c2e88625062a 0x7440980830132 0x744b980050b36))) (q (q (w 0xc2438e4003800a 0x20e1458ad8803b 0x28e40d080d712ed 0xbbc16e8acf113a) (w 0xa2c56c85bb0676 0x2a740f480408133 0x270440581d5032e 0x20144e2867b0d1a)) (q (w 0x1e2c07b8775159a 0x166c3ac828b00fa 0x10b4080834a8173 0x9a4566880502ea) (w 0xa2c03e878b0172 0x1f6001859b0eb2 0x1f603e859b1499 0x153a05cc48f0381)))) (q (q (q (w 0x11c4102831d0a62 0x189452585d9178a 0x180c1458309000a 0x27043aa410180fa) (w 0x11644c1410392c6 0x1d4a098c7530bb6 0x1c1439f41038206 0x1abc09889890206)) (q (w 0xd3c33d867d0d1a 0x2604216807d0c4a 0x180c00280030ea6 0x40603e8acd0202) (w 0x159c0bd84b90b05 0x125c5a48be50682 0x27ec474410388f6 0xb4c3af851b0206))) (q (q (w 0x1504380867b0d1a 0x2d6c136847b11aa 0x244a081c005039e 0xc081834b02ce) (w 0x73c5ad826d08f6 0x4043a1807d000a 0x16142b387a68207 0x1e7c4b182e28263)) (q (w 0x176c099cb5b1382 0x1d0c002807d0c4a 0x5d41a7867b0d1a 0x404081879d0006) (w 0x17e4099833882ef 0x116423884a7091e 0x19f434686af02ee 0x5d4216834f0cf6)))))) (q (q (q (q (q (w 0x189400181030f3a 0x4043a1800500fa 0x1f62d1807d0c06 0x17e4080c4150b2d) (w 0x1764102831d0a62 0x292c184848308e2 0xc6c579873f0516 0x166c1a68625041e)) (q (w 0x1f4166800501ee 0x180c2cd834c8207 0x3dc03e82cd0206 0x2c0cf82a080fb) (w 0xb041a081f90026 0xd3a081c28b10b6 0x2b043b741339102 0x5ee12a8c3c82ef))) (q (q (w 0x65e230816b0006 0x166c4c7896307a9 0x1f40bb8acd000a 0x11840bd4177959a) (w 0xc03e816b02ee 0x16ac20d8b9c82ef 0x40c2cd834d0c06 0xc6c566812f07ea)) (q (w 0x5dc10782cd00fa 0x152c5ac417b81ee 0xf8c2cd8879069a 0x1f4566876f02f6) (w 0x5dc07b820f059a 0x5de2cd898e80fb 0x5ee00284a1134a 0x18542e289a30b51)))) (q (q (q (w 0x201c1a385c308be 0x25ca0d0c00500fa 0x204c0cb875b003a 0xd3c33b882f0342) (w 0x5ec40381750006 0x1dda0cbc00500fa 0x5ec40381970e0a 0x204a0bdc07d000a)) (q (w 0x65e002807d0b36 0x1d6c02d830d100d 0x263c4d2405b803a 0x20342a6899b100e) (w 0x9b4408850f00b6 0x743c6875b0432 0x1ddc0cb85c310ea 0x1f40bd82cd1342))) (q (q (w 0xe0018005068e 0x2e7200ec69d07f5 0x2340a1405b8892 0xb64273407d828e) (w 0x5ee2388948828f 0x65e06b80c50d41 0x17120d0c609133d 0x99c3b641a991b2)) (q (w 0x4c20e0ca4b0902 0x143c2c441318d1a 0x1a8c23341cf87c6 0x27e44c184450c36) (w 0x8760ba80030862 0x2a7410a81e914cd 0x148c14581d51716 0x8562ce879a83d3))))) (q (q (q (q (w 0x8de001834703d2 0x95600187fd17aa 0x4943e8830f00f9 0x99e1f7841106fa) (w 0x99c23f846f15a1 0x1f4c5c5807f0462 0x641f782970152 0x203a036c70f00da)) (q (w 0x166440040a9839e 0x2db40d0880504cf 0x2b5c4e042a184aa 0x14242ba42bb938a) (w 0x19ec346826d108e 0x95415082d3938a 0xc11b87fc84ab 0x19f4357821c846f))) (q (q (w 0x151c2a987ef0fb6 0xd1c0368551138a 0xdf4270406d825e 0x1b42c585b90b6e) (w 0x48430482371092 0xd1c4b1852303d2 0x202a036c5410006 0x95403685510a9a)) (q (w 0x165c26b841080db 0xa2c06d82ad0452 0x48460084108243 0x16743af80db0452) (w 0x19dc41785c508b2 0x1db4566876f138a 0x48636c85510006 0x1dd20f4c59d0ebd)))) (q (q (q (w 0x1e0a036c06d0242 0x16643c3412196da 0xc3ae8121043b 0x15d2036c06d0f16) (w 0x8a633d81218d1a 0x150413681ff138a 0x23ac24081a10bae 0x2d6428486030b5e)) (q (w 0x8de416878283ff 0x180c001896303fe 0xba426c840a83ff 0x4c433d4255887e) (w 0x5d44e283e30862 0x9b41f682550ede 0x1db455c85570c96 0x180c2eb85410006))) (q (q (w 0x1d7c24089190b5e 0x7040ff876d0eba 0xc03685af0c06 0x4c62c58be080db) (w 0xb4a0e0c4350fed 0x1d443ac87410aa2 0x20c42e241ff8006 0x1fda12ac551138a)) (q (w 0x258c4d287f90576 0x18cc3d342a18006 0x1e0a15dc3e30862 0xb4e001876d0542) (w 0x229c171c46504a9 0x1e0c2f087fd05a6 0xb4e03680030ea2 0x1db416986030541))))))) (q (q (q (q (q (q (w 0x20b4150c0030f06 0x7fe0ff875285a7 0xb8c405854d0151 0x9b44e2867b0d1a) (w 0x16602c879c8153 0x306a17bc5491701 0x285a187c28b182e 0x1e1202cc0a900b2)) (q (w 0x1643c5878705ee 0x17d44a6830f03fe 0x2b4c58f88cd0bda 0x180c2f0843507d6) (w 0xa8410c838f0c12 0x1dba02cc06d05a6 0x1cfc3ae877505c6 0xb4c301860900b2))) (q (q (w 0xdf4273405980da 0x2a608d835480db 0x19fc327882f1296 0x11944c186b30d52) (w 0x1f8c56687f70862 0x5ac00187cf0e16 0x7fe2a487f88237 0x193441786790151)) (q (w 0x39407e863f0c82 0x5ac18a831910b6 0x2ab408d87508153 0xc3cd8ac3013e) (w 0x164001876d0b3a 0x2a7207ec0030ffa 0x16410a811b839a 0x3f405580030eda)))) (q (q (q (w 0x134a07ec0030ffa 0x11944c14215846a 0x123c5f88ad28543 0x2d8c3d142d3908e) (w 0x17b42fa894d061e 0x2c7c4668bf115a6 0x10d41f5882d108e 0x156452d430f81fa)) (q (w 0xc5e2ce8bca8627 0xc662078c050819 0x3f421a8b1f062d 0x38c54c430f861e) (w 0x1bec02c81e9051a 0x16ec07e83eb1516 0x1dd436c830f0eea 0x4640f440e3861e))) (q (q (w 0xc3c07e877500b2 0x2b4c05480b88233 0x2c74055838f0862 0x1da414581db055a) (w 0x119421a86f90eca 0x1dbc08c873f03d2 0xc3c3ba8059159a 0x1b6407e80e3013e)) (q (w 0x1762054c30f0eea 0x2e6185823f148a 0x156c383846b00b5 0x1ec45e385d90bb6) (w 0x16e30185af060e 0xc02d896311d5 0x164301882d0c06 0x2ff43b640598152))))) (q (q (q (q (w 0x16602c80a90006 0x16e0cf81a30579 0x22b2054c0db1471 0x10d418c40e381e6) (w 0x3ce14580db0512 0x3f61158599180d 0x4661458ad906e1 0x46454e802d1105)) (q (w 0x3f42db8597098e 0x4bc07980e30516 0x11fc237828b01b6 0x30ca016c0a90272) (w 0xfac01640e38516 0x3ce0e5836e805b 0xb606d802d0c85 0x2d5a079c1df01e5))) (q (q (w 0x16cc09640fd8882 0x183c3be41198b6a 0x324612412d800a 0x7a62d885968273) (w 0x1f14187c5990f91 0xc7621a88c28633 0x10c4592433986e6 0x102c1b9804507c6)) (q (w 0x7cc3e183eb086a 0x153428b80d50e52 0x72c3be8a6f0f8a 0xa406486cd038e) (w 0x72c18c81390ec6 0x4e601480c90d9a 0x15920f9c5b50bb5 0x27d21a5c3a9076a)))) (q (q (q (w 0xc6423e846d03d2 0x72c0d2813907fe 0xa415280c90d9a 0x25942d782d68273) (w 0xa962ce879083d3 0x1f7218cc8151689 0x116419c434d8b66 0x177c1a685da8673)) (q (w 0x11b42ab89f4869b 0xd3e2ed85d9178a 0xb5a1a9c44115e5 0xc39e43678c06) (w 0x1fd21bbc0050ffe 0x3bc57985ad121e 0xa2c4b2843d126e 0xe360b7835486ff))) (q (q (w 0x13fa1d2c46d1829 0x299c3a842eb85d6 0xaee0ba82ba87c3 0x17121f2c43d0225) (w 0x123441543e78aa2 0x10f41458a6087f3 0x166c1bf87c88843 0x108606a842086ff)) (q (w 0x6fa219c37f0f82 0x130448641bf8b7a 0x117614788e28877 0x26f2023c0470f95) (w 0x83c2f944678a26 0x124e1458a4288ff 0x129e21a8439008d 0x12be3068603008d)))))) (q (q (q (q (q (w 0x27d225cc0ef11ed 0x155c26c85d51236 0x131e57981fc8987 0x175c1a7855d0985) (w 0x131c23a860d034e 0x1784253434f8b5a 0x1eec0068386894f 0x16342d985b10822)) (q (w 0x16441687fe870f 0xefc26744c38006 0x102a1dfc5550476 0x3400a836b06de) (w 0x17ea1dbc3b7002e 0x306a263c5b70a6e 0x240a264c2910192 0x245c5a144cd8b5e))) (q (q (w 0x135e23283e689a7 0x6c60d881b70c31 0x107c24a849d05ad 0x12f44a841b787e2) (w 0x1ee0b6807a892b 0x16441f7814706dd 0xb6616c8a7c828f 0x1ce426cc20f00b1)) (q (w 0x249c00644f38ee6 0xb5a27cca130706 0x13ee307860d099a 0x1ce2030c061026d) (w 0x36c06687fb0006 0x13f62cd87fa826f 0x203c14582ad01aa 0x13fe00288110c06)))) (q (q (q (w 0xb3433c86411089 0x13fc39c85038e12 0xab409b87570156 0xb3450841378516) (w 0x2044220873909e6 0x10a42d48509000a 0x124a279c16f0b56 0xa408386bd1182)) (q (w 0xa2c15482ab116e 0x145fd881089ff 0x23bc3e380030e72 0x20ac24680be8a3f) (w 0x202205fc80f0e2a 0x4dc3c4859903b6 0x1194139825509e6 0x14408802d0eae))) (q (q (w 0x203c05f8739059a 0x15445c040bf8ee6 0x20ac2468524826f 0x1e2409b873910f6) (w 0x1f1c17d82f90eae 0x2fe4078715017e 0x1d5a03bc44100ed 0x1c542a282f700ea)) (q (w 0x1dc39c81fb0516 0x204400287c680eb 0x2fc21a807480ef 0x2ff44084075901e) (w 0x1d417e87c7000a 0x147c17e88ee80eb 0x1d603a87fb017f 0x1fec5d581a100ed))))) (q (q (q (q (w 0x1d603a8803017e 0x1f1c3078599101d 0x165c2f78811000a 0x69440483eb105a) (w 0x21ac35e805b117e 0x1d415482ab0052 0x203c27e80778516 0x22fc29240bf8c1e)) (q (w 0x1c543ab8a930d2a 0x1d42d4828b0556 0xb04105849289e7 0x13cc09780e10136) (w 0xa42d485ab09fe 0xa2c03a82a90556 0x23ba05fc0bf00ee 0x204439c84ff15e6))) (q (q (w 0x2fc3e380050006 0x1d603a80770ff6 0x4c0748a01057d 0x10040a340778516) (w 0x3044e840bf87da 0xd8419788ca828f 0x934118432f86ca 0x11844b04231847a)) (q (w 0x93606e82b0847b 0xc9a1f6c5250b51 0x9dc194893101ce 0x275a073c28d17ce) (w 0xcec2fe42778aa2 0xca61f58996864f 0x165a200c155127d 0x13f626084f3852a)))) (q (q (q (w 0x1ee21b3c60f06cd 0x13fe1b283610506 0xa8228fc2730719 0xc2c42542a182de) (w 0xd9e1b388228a4b 0x1e842d1882d0ff5 0xc04575452980ea 0x1e8430781d68a5b)) (q (w 0x75a29ac52900ea 0x1e8400288110c06 0x14d43e3852900ea 0x75e28485ac80eb) (w 0x4c14c829f05bd 0xb6c14d829e8533 0x17f414c825905ba 0x96619d85bb0bf6))) (q (q (w 0x21da14cc16309a5 0xe601e8039086a 0x1b0404185a30e01 0x4400780070072) (w 0x3e3038922800f 0x460ed84bf181d 0xe614682e70655 0xe3a01ec88500e9)) (q (w 0x12f403a408389d6 0xb76275881e8537 0x1d2173c4f500e9 0x140403a432b89e2) (w 0x12f62838074871f 0x7e2278c4eb0aed 0x148403a41f989d6 0x140628e807489eb)))))))) (q (q (q (q (q (q (q (w 0x1d20f8c1f100e9 0x13dc03a44c5898a 0x7d60fa807489ef 0x22283c8a500e9) (w 0x289c03a400989d6 0x148637280748a3b 0x1d2294c4eb1449 0x1ec403a4535963a)) (q (w 0x14ee51b80748a6f 0x1d2199c4eb0665 0xf6403a42198432 0x15165a0807487b3) (w 0x1d22a5c54b00e9 0x8c03a404d809a 0x153e47280748047 0x1d22aac4eb14d9))) (q (q (w 0x34c03a4573981a 0x15de5a3807481a7 0x1d2065c0cb00e9 0x4d403a43fd87fa) (w 0x15f64ba8074826b 0x9e22c2cb6500e9 0x13ac019427989d6 0x40e27581028067)) (q (w 0x195a2c4c4eb177d 0x125403a45c189d6 0x124e275849280eb 0xfb203bc4eb00ed) (w 0x8ac37e43ed89d6 0x1c1d980ab0166 0x14044b185548457 0xc042d485ab0aca)))) (q (q (q (w 0x13342d783a70766 0x1256003860311aa 0x1140ba811d0ce5 0x10fc06f801911ce) (w 0x8ac1db86fd0852 0x2d3c00180590d82 0x1b2c30184950d9a 0x170c1d383b10766)) (q (w 0x133208ec00701ee 0x1b0437e88730546 0x47400786cd0006 0x1c2d7836f06e2) (w 0x7ce17881f2823b 0xb40d0848b0639 0x170c1d3836b0762 0xc360859d0d96))) (q (q (w 0x68600380050d42 0x68436a85af01c5 0x220a071c0050d42 0x38c08e848101be) (w 0xdbc1b580050d42 0x1b040d086d501ee 0x14ea071c0070006 0xc431c411d8b4a)) (q (w 0xa6c28084e48063 0x85c07789168343 0x1fe003807e8457 0x23721b5c0070f7d) (w 0x1c3ec4495800e 0x946003825089d7 0xe9a29dc0070fc9 0x1c1b743a7800e))))) (q (q (q (q (w 0xece00383b286df 0xdc21d8c0070761 0x1c13d4371800e 0x17260038ade84f7) (w 0x1fb22eac0070fd5 0x1c55a45e3800e 0x17a600387f08bcf 0x141219ac0070669)) (q (w 0x1c5af4505800e 0x17ce00388ba8bd7 0x232a30bc007175d 0x1c1174619800e) (w 0x1236003848c845f 0x62a30dc007182d 0x1c444418b800e 0x187e00386fc8c3b))) (q (q (w 0x150a316c007171d 0x1c0d54543800e 0x2c600380b08357 0x2fa079c00701e5) (w 0x1c1fc40bf800e 0x13fe00384fe87f3 0xc72003c007065d 0x17a40a2432f878a)) (q (w 0x89c00f815c828b 0x24c03f415d8026 0x89e1b0824f02aa 0x21da0fbc43503ed) (w 0x17a621a884717e2 0x18be4ac8af11271 0x18de3c889a70f39 0x26ac154828f1511)))) (q (q (q (w 0x7042d546398ea6 0x18ee4c781c187ea 0x48a31ec08315a5 0x25542ed80190ac6) (w 0x66180834d0fce 0x18ec00289ef0381 0x70641187348247 0x48e09185a30fed)) (q (w 0xd8a0e0c0030381 0x1314279434d8a76 0xd742e9836289e7 0x18ee025811286bb) (w 0x48c3ce80d118a9 0xfde14583f68c7f 0x2a2420c84930aed 0x16ac51c828b0b2e))) (q (q (w 0x14c4097863908b6 0x1e7417e85b10bb2 0x11c4568860f0246 0x51222dc8050906) (w 0x6c0b0832d0232 0x2b4454483cb033e 0x163c2d985b11172 0x18e422d8a4b0bbe)) (q (w 0xbf4307812f140e 0x6e091879d100a 0x183c410882d0af5 0x309a08cc2fd0552) (w 0x6c08c820b104a 0x22f426d85b10032 0x177c2ed858f0552 0x48c3ce82fd0c1e)))))) (q (q (q (q (q (w 0x15dc31f4019900a 0x645b7810707da 0x22f426d85ab1172 0x177c2ed858f0552) (w 0x48c3ce82fd0c1e 0x234c4024019900a 0x1e7426e8804828b 0x5941b041618246)) (q (w 0x24942248c4d093e 0xbf401e84db0b12 0x2841ea860f0b52 0x6401480e10136) (w 0x1e740b0801b0fee 0x22740a288050246 0x2014091879d05fa 0x66402860f1046))) (q (q (w 0x144c781c10fed 0x136200dc0190f86 0x20b400d412383f6 0x643e18005131e) (w 0x130401d840e8033 0xa2c2f6859717f2 0x20c569849d0b56 0x6e0fe853507d6)) (q (w 0x6a01dc4070559 0x6e00c8267086a 0x6c3fb859b0031 0x51621e85348037) (w 0x103a0b0c08315f5 0xac42ca828f0162 0x22dc06a84410556 0x7f607584d28383)))) (q (q (q (w 0x165a105c08310c9 0x167400c42678536 0x10f40cc8afa8033 0x6400d879c8333) (w 0x6e14b8ba68033 0x1f603e836b0285 0x50e13f82f906bd 0x62c0f681091191)) (q (w 0xdae27a88468213 0x4e009800b01bd 0x7aa06fc6af12b1 0x1f2c25383cb869e) (w 0x10d41e543d5808e 0x18544168046880f 0x1664409404787aa 0x176c2ad8b3487ab))) (q (q (w 0x6d42b7445b978a 0x20c26584ba8927 0x129c0fb880c894f 0xb5c041800506ee) (w 0x173c2a741f7808e 0xa5c35087310706 0xfac280829b10a2 0x141bb84350392)) (q (w 0x10d40e484f31036 0x7dc16b837707d6 0x72602380051026 0x146c02281491019) (w 0x5d421a84c30a0e 0xa744d081c9000a 0xb5c1bb80190e7a 0x5260fb8047000a))))) (q (q (q (q (w 0x14040e4c5991019 0x129c4238376894f 0x1416b81f70292 0xf4c2764047808e) (w 0xc3f141f7879e 0x69e21a81a685af 0x143c34d44a791e6 0x129c02388d50a82)) (q (w 0x116425083d3079e 0x129e1e883cd0946 0x11e3078603008d 0x1d340b6882b0e5d) (w 0x11c2d087e9094e 0x129e3f789530942 0x10d42d3850903ed 0x20a43f784a1008e))) (q (q (w 0x1ef2253c4a70d4e 0x1a6a25dc0051756 0xba446a85090a82 0x183423a84bb0fe6) (w 0xf3c1e684a70032 0x1cba174c7ef07a6 0x400187f315f6 0x7da253c0830f7a)) (q (w 0x1141cc86871052 0x129c30788230e5e 0x7de1e783cd0a26 0x1f8c0fb88910ed1) (w 0x25c2253c7ef05d2 0xf3c1e6850d06f2 0x183c4b1437987a6 0x1cbc00187bd0977)))) (q (q (q (w 0x1da41bc87e9094e 0x1fbc17487e303ee 0xba600287bc83ef 0x11c215882b0fc5) (w 0xde60fb87ef0032 0xde61bc89650fdd 0x10c4061c0c30031 0x1fbc0fb83790e5e)) (q (w 0xba617487f283ef 0x1a6a1bcc6090c26 0x142429187e90a92 0x129e1e983cf079a) (w 0xeea261c8470fc5 0x7da1ddc27315d2 0x183c41141f78b3a 0xd9e4b2836689a7))) (q (q (w 0x1f8a24cc4990031 0x7dc02684d98b36 0x1fcc42f881889bb 0x1ef4541860b0d4e) (w 0xde400c800308be 0x1fcc30587bc89db 0x10b4276450d82ea 0x641b587e309db)) (q (w 0x10e400c456f86f2 0x1cbc2b785368873 0x52226ec1f709ba 0x2d6445e85a90c1a) (w 0x13d426e87ef0293 0x16643f444dd83ee 0x15be0fb843d0a6a 0x1fba27bc4f70579))))))) (q (q (q (q (q (q (w 0x1f8a1b3c56f06ce 0x15be3f4859f105a 0x622c4c1f7007a 0x1fbc261837909da) (w 0x1cbc2c48379008e 0x197c54044c386ce 0x14043f485491272 0x11c3f784c30a12)) (q (w 0xf3c2c483790032 0x1cbc26e876903ee 0x14344a9404786ce 0x1a2c42f86ab0bca) (w 0x641e883d30d0e 0x14044cc436786f2 0xb5e16b872e86f3 0x62261c6110031))) (q (q (w 0x183400c44dd8c12 0x6260c4801889db 0x6221fc43f0031 0x181400c450d8c26) (w 0x110e22180188a93 0x6223ac4750031 0x11dc00c447b88f6 0x11e623c801888ef)) (q (w 0x62239c4730031 0x12cc00c4497892e 0x11a623480188967 0x62235c46b0031) (w 0x63c00c417f82fe 0x6360c68018831f 0x6225ac4b50031 0x12842444019896e)))) (q (q (q (w 0x127e250849e8913 0x12120c9c4a10325 0x128424344858942 0x122e250848a890f) (w 0x18520c8c4a10321 0x3dc09144a18942 0x10060ab84008247 0xa120a4c5c30291)) (q (w 0xb2c45142858c16 0x1626301803c896f 0x13d22e7c2cd176d 0xb1c28f44a7894e) (w 0x147e305803c89eb 0x472013c2cd004d 0x183c01e411d8c16 0x1c4400287bd0bdb))) (q (q (w 0x1ac1ce839f00d2 0xd92302c3a100ce 0x2a6c293826102ce 0x1f8c415872f008a) (w 0x10a428484390b3e 0x14dc2d588bd0ed2 0x143de82fd0c1e 0x1e5c1e883cf079a)) (q (w 0x2272293c605008e 0x129437a460585fa 0x70423a84810e5e 0x1a403383d1079e) (w 0xe841cf839d00d6 0x129622c80470f2e 0x1f8c2cf803d0e21 0x180c29b8769094a))))) (q (q (q (q (w 0x1ac0348067099a 0x1fcc1d0839f073a 0x10fc2d544a58a4e 0x146c16683ba8c13) (w 0x149c3f981230ed2 0xe7c18486f502d6 0x19c0358069073a 0x129417e87bd0742)) (q (w 0x1fca033c0470f2e 0x19c397852717f6 0x1cbc2148a8680cf 0xf3c1e6882315e6) (w 0x144c03340698c06 0x161c32f806880d7 0xf3400282730fe6 0x2492034c06b07a6))) (q (q (w 0x29042bf87f30a82 0x1e5c1e883d3079a 0x217c364806703ee 0x1cbc49c86870d16) (w 0x1a43de860f1046 0x19e3b4806b079e 0x180c09188230e5d 0x1a603380050fe6)) (q (w 0x1ef430789630add 0x177a033c06700d2 0x10e42d5406988f2 0x19c0fbc4c300d7) (w 0x110c21f82d6873b 0xb5e1ce87bd00ce 0xb5c1cec4ed0b55 0x25425a406780ce)))) (q (q (q (w 0xfac55d40198032 0x143426e82e8812b 0xd9c41642d78c12 0x75c1e783cd0732) (w 0x16b20ebc435008a 0x1cbc0eb8769094e 0x75e21a80670fde 0x11641b989071505)) (q (w 0x21ec194840f0a12 0xf3c1e681d701aa 0xfac023879705ae 0xe5454e41d7886a) (w 0x10c439780d507f2 0xb5c1f5843503ae 0x1fbc26c80470f2e 0x75462b404780ce))) (q (q (w 0x12542e085fe80cf 0x24941af836104fa 0x161a0ebc2fd0c0e 0x1df2131c56d04c6) (w 0x2aa216bc7230006 0xc36982e9838e 0xb5c06b80c5019a 0x114429c4329819a)) (q (w 0x35c17486cc86cf 0x33416b8329018a 0x28e4004857a85d3 0x78600b81e08653) (w 0x183c41583a50639 0xe662d985b106fa 0xe661cc84d30e65 0x9ac0da8a151719)))))) (q (q (q (q (q (w 0x6bc03d439f8596 0xf0c23c84e70862 0x2f41cf878312aa 0x183c5d98751008a) (w 0x1c1c3b6855d0596 0x3dc2d985b10b16 0x1504588407b8732 0x1446986cc8733)) (q (w 0x5400b800d0743 0x10421ddc4e70aba 0x1634014800d08fa 0xe821e6c5b30b62) (w 0xf343238015002e 0xe862d885b306fa 0xeec1d0847d034d 0x16cc2d8858b06fa))) (q (q (w 0x1e447d41a78c8e 0xe862d1875080f3 0x18dc519843d0e49 0x25542b5877904d6) (w 0x16ac3a183c30a12 0x2ecc27384e30a02 0x27ec4a487910ebe 0x162c2e188a90f36)) (q (w 0x140d385b30b62 0xe0407043bb8c8e 0x2427381e913ea 0x2a742e682fd0612) (w 0x16cc2d8858b113a 0x263238005034e 0x227400485cb0079 0x22a44b140098776)))) (q (q (q (w 0x27d4291894e83d3 0x240f488f50703 0x16c42c7858b0b86 0x2632380050b66) (w 0x16cc2d8858b0701 0xe0625d8647000a 0x1f021ddc5a30011 0x69c1dd807b80f6)) (q (w 0xe040048647000a 0xe0630784ae8013 0x1c1c00088bd0d99 0x540068017034e) (w 0x191c00484db0aba 0x1a2000c5b10b66 0x67c0fc40698986 0xf3602386808777))) (q (q (w 0x15a1e7c0471125 0x11c0d84057808e 0x6c64118722808f 0x18da1e8c8230e3d) (w 0xf4e2b580051466 0x9ac1e988230e49 0x1d0c2d485090a02 0x1e443bc875f1766)) (q (w 0x170c0f085a31152 0x400485b30b62 0x210a0f0c647000a 0x208c39283d3814a) (w 0x1d7c5d984790e86 0x2554307864714e2 0x16aa0f0c1e10002 0x168c0f0440f8886))))) (q (q (q (q (w 0x11462d1879083c3 0x786323800503c2 0x69c0f0807b0f35 0xf203dc647000a) (w 0x2ecc17e88b70652 0x1c1c3e08b610d82 0x69c2d985b10b86 0x77c32380050002)) (q (w 0x786004807b0396 0x59403c815906b9 0x1a404d8427093e 0x1b12034c2fd074e) (w 0x4f438183611642 0x38203cc56b08f6 0x9ac03c84870886 0x20c034801513fe))) (q (q (w 0xbf401e85ab0bbe 0x16342c7860f1172 0x191c2d785b30b62 0x76c0ef8001034e) (w 0x1e6004807b0396 0x14004807b0a52 0xf642d643298c8e 0x1a4432e820303ca)) (q (w 0x13841c58373072e 0x10bc19485010196 0x29bc28d8729008a 0x162c0f0807906fe) (w 0x6bc0d385af0b1e 0x76c32380050002 0x1a203cc00900f6 0xbf401e85df0106)))) (q (q (q (w 0x1d8c325860f1172 0x77c0e581db00f2 0x16c42c6858f00f6 0x400485af0b66) (w 0x7a2000c647000a 0x40ea85230292 0x170c3238009000a 0x2621a834e8003)) (q (w 0x1a600288a7081d 0x52007c5af001d 0x1e60008a13016e 0x281a03dc28b0b2d) (w 0x11dc32140cb85f6 0x7861678311034f 0x7843db828d023d 0x167c3ff81c101aa))) (q (q (w 0x8d41a384ed0886 0x317c156411f901a 0x1034209859506e6 0x70406a84410ba6) (w 0x1b1c35a859f0ffe 0x153408f84a11382 0x47e40683470a2a 0x279c3ad81d10619)) (q (w 0x1ffc1a384a10516 0x16aa0e8c26d07f2 0x110c1fc87ff02ee 0x170c1f48b6a82ef) (w 0x1dc25081d10d42 0xfdc1a385ab163e 0x1de0a28177087a 0x21520bbc0b3073d))))))))) (q (q (q (q (q (q (q (q (w 0x7f20e8c47308d2 0x3b424f41e180de 0x16fc093807c81db 0x49e184875080fb) (w 0x1f403182930d81 0x7c179828d14ce 0x18e12b807e803f 0x1f6128815510b5)) (q (w 0x3fa0aac99d05e9 0x16a42d585090852 0x7f604e82aa81ff 0x1b0212bc5fd053e) (w 0xb7c12b82931816 0xcec17685bb051a 0x16ec22a828d02ba 0xa3416f85f105da))) (q (q (w 0x5762fb82ed0b76 0x7640e381fd0d81 0x4aa0fec28d05da 0x7e498809d003e) (w 0x57c00f81fd136d 0x143ff401f88aa 0x4ae17684fe813b 0x4ac0bf818f00fd)) (q (w 0xbb419282db044a 0x56427f412b803e 0xb7c2df812b093e 0xa341768039064a) (w 0x2743e0401f803e 0xe40ae8adc8073 0x2742dd8327003e 0xd7c200827a803f)))) (q (q (q (w 0xe619282ed09fe 0xa8200fc01f0f82 0x1c243b6409d8852 0x27403487330246) (w 0x19fc55685ab0ea2 0x27637086af0dc6 0x4ae1e088b70d81 0x76444e415985f2)) (q (w 0x17e41a084f082bb 0xd9c3ff85b90bfa 0x140426887c1000a 0x76c14585a915ca) (w 0x2f542b085590e0e 0xc1c1f4812a82bf 0xc1c0ae412b8ffa 0x21cc16e832a82bb))) (q (q (w 0xb9a0fec7ff0bf2 0x1c416085970776 0xd941af81570322 0x26c0fe80050f82) (w 0x235c44382ab0482 0xfa40ae86c10522 0x11ac22480b90abe 0xc1c2d985db0896)) (q (w 0x16a42b1855b0e0e 0x1c60af87fd0256 0x2e60ec82910d81 0x14ea031c15700c5) (w 0xeac1af832d00be 0x90c046806280bf 0x1144e540638496 0x1a4399810302d6))))) (q (q (q (q (w 0x17145ea84650a02 0x1db413987fd013a 0x1d442d584290b52 0xc1c445409d955a) (w 0x2744b18b388207 0x27603881030ffa 0xd7a095c2f91579 0x1754198834304f6)) (q (w 0x27604e87c105f2 0x11342d8805f0e0d 0x2f543fe85df0bb2 0xd7c1b2806303b6) (w 0x1f0417c8071003e 0x57604e87ff000a 0x283415880b90555 0x9ec03e85e28173))) (q (q (w 0x143e082f902ba 0x8ca03ec09d0ffe 0x23403d82470a7a 0x94419683bb05ce) (w 0x26c42d82c10fae 0x2b940ec86c10142 0x7ec14585a90bc6 0x283405c8071003e)) (q (w 0x18c1b2407b85f2 0x1db40e6814304fe 0x18e03882f900f6 0x1d4403dc3e30c01) (w 0x1ffc10780a300d2 0x1cca046c7fd000a 0x2343b682cd1046 0x1ffc08185ab0852)))) (q (q (q (w 0x1f403187c1000a 0xa0c3eb406380e2 0x1b0404d85e300be 0x163c38382a903b2) (w 0x7c2ec85b10b66 0x283405c80630a82 0x7e00287c105f2 0x17e273802b01c1)) (q (w 0x76c49085930522 0x299c00f87fd03fe 0xbe450680b902b2 0x18c2a080050f82) (w 0xa440ac805e803f 0x283405c84b10b26 0x17e0ed82f90552 0x1ff40ff81db1139))) (q (q (w 0x150400f87ff0206 0x1140ca407180c6 0x1ecc150407d82d6 0x1f4399806902de) (w 0x3e2034c2730ffa 0x3940838733059a 0x10a4034831510b6 0x9cc28885ab153a)) (q (w 0xc143a889630eda 0x148402f87c100e2 0x40c3fe81ff03b6 0x18c2a0801f0ffe) (w 0x17e1da8486803f 0x3c4928bc50aca 0x24c0c84063933a 0x7c03187fc80d3)))))) (q (q (q (q (q (w 0x186441040638ffe 0xd840c4817f0af6 0x1a038c89d06be 0x8c2003c53b031e) (w 0x16f416d892b1182 0xd8430c86d702a6 0x248a03ec28d06be 0x1ff42da82eb01ce)) (q (w 0x4bc12c408d803e 0x27404c8750813b 0x26600287ff003e 0x26604c82f10935) (w 0xd444fc899d13e1 0xd1c097816f0622 0x1ffc1368127013b 0x1d12051c01f0f06))) (q (q (w 0x11642b284a30a5e 0x28c26685d9178a 0x1abc5ea87fd133a 0xf8c36886cf0cfe) (w 0x16ac21484431382 0x143ff801f0f06 0x13da051c7f90132 0x2c1c14585a9029e)) (q (w 0x28c3998123062a 0x15a05cc0050ffe 0x9c0b8816b02d2 0x133c10f837b0172) (w 0x1ad411c823b077e 0x1c2c57786550cc2 0x2643d6826d0a9a 0x145c00f87830372)))) (q (q (q (w 0x1ffc091876d0ff2 0x126c0518733000a 0x121c03540278ff2 0x17645e28565076a) (w 0x6bc154858f1246 0x1ff417e8245003e 0x15e01387c117aa 0x142c2a686c50b01)) (q (w 0x288452040998ad6 0x26442f80a380d6 0x88410f83bd010a 0x1f3c33182390476) (w 0x7c3c1854d0e16 0xe4457a40858a6e 0x21435c86bf099e 0x142c00f87830a9a))) (q (q (w 0x14c05140858a6e 0x8ec1df8221043e 0x217c33186b50472 0x160c36286d10d8e) (w 0x153438587cf010a 0x1e0c12287510a16 0x14e29b856b003e 0x216485886d1445)) (q (w 0xd7c18a806b07c6 0x1e0c2a6805304c2 0x14e29b850b003e 0x3c19a84b306c9) (w 0x9143ff80631632 0x1f045ea87fd05fa 0x15c0294063804e 0x2f543fe82fd0ff2))))) (q (q (q (q (w 0x14e03180270f82 0x14c3d6808d00f9 0x1f045ea87fd05fa 0x93c5624053804e) (w 0x14c1b08093050e 0x1f0417e835f003e 0x15e5ea87fd004e 0xd92031c05307d9)) (q (w 0x61425e80d304a6 0x15dc29d841d0832 0x208c07080630c3a 0x78c0cf81a50b56) (w 0xaa445c88210052 0xbf402980570516 0x9c3e08bd50ffa 0x271421c4027803e))) (q (q (w 0x19e43b68733059a 0x1ccc166804501fe 0x1db413585ab1046 0x9c00f878312c6) (w 0x2a9c45f8a6680a7 0xfcc070405785f6 0x227451c8aa103be 0x15445c0806a80c7)) (q (w 0x1ccc03182fd0ffa 0x1d442d4801f0f06 0x1f04411802700ae 0x3174360401f80a6) (w 0x175a013c8bf116e 0x10ec350405388ea 0x7541fa852307ee 0x8bc3ff405780ce)))) (q (q (q (w 0x2a7202bc1d500ae 0x74c07e406381aa 0x15c06a862d00c6 0x19c02b8a5280cf) (w 0x2dfc12686a080af 0xbf4033c86b1182 0x15c09b873c80fb 0x234095878c811b)) (q (w 0x14ec4e78504811b 0x23447e806a8127 0x1c2046c75b0f96 0x1cc43a88ab000e) (w 0xeac02f400785fa 0x165c13c82dd0bba 0x28404d8585000e 0x1ffc2bd8a390c4a))) (q (q (w 0x1cc30282fd05c2 0x1f2c145805700fa 0x1c0468812800f 0x2032003c7cb12f2) (w 0x3240718599035a 0x19c1a38a9d01ba 0x1cf400380030ffe 0x10d4264405f80ae)) (q (w 0x17c5bf83ef00e3 0x1cf400380030ffe 0x2e6c4c7405f80ae 0xc5428a826d0a9a) (w 0x324071894d105a 0x1c00187ff01ba 0x21d43c680570e7a 0x1c2039c05f1026))))))) (q (q (q (q (q (q (w 0x1cc54e8b7f0c5a 0x1cf400380030ffe 0x6b4071407180ae 0x203442b80dd0192) (w 0xc3ff806700e2 0x15c39e8007068e 0x19045e08b4a800f 0x9a4166838d0cf2)) (q (w 0x190a02bc0070eee 0x15e02b875b01b6 0x19e280829b071d 0x1024429845d16a9) (w 0xb442ee8bd90022 0x76c000855f060e 0x6ac1f786a080e3 0xc1421f82d500c2))) (q (q (w 0x1cf460e875a80c3 0x1a82039c17502de 0x1f645b83c1141a 0x1a82046c1d91539) (w 0x316c087808d01d2 0x7841a2408d8886 0x41442d893d04b6 0x71c1568007068e)) (q (w 0x1f4176808d051e 0x3bc089408d8886 0x1cc0b38443011a 0x1d6c23b8060811b) (w 0x23439e837702d6 0x176a030c16700e6 0x28644ce852d17b2 0x116c2ec40738f96)))) (q (q (q (w 0x1674409408d933a 0x1a840ef89aa8133 0x28e45f8a07032e 0x1ffc02b811f0e79) (w 0xc1c2e9878d0b3e 0x16843d28a190996 0x1974577873c80af 0x6e43ff86d10382)) (q (w 0x2ba205cc59f1382 0x2bba073c2cd04e6 0x189c32e8b4b1602 0xe6c19c895881f3) (w 0x10c407c86910d66 0x14540e0873d008a 0x2e43c6806107c6 0x1f41bb40618f4a))) (q (q (w 0x1e9405c878d00c2 0x15e50c85a100ae 0x15c3bb8007082d 0x1862d2814880af) (w 0x263a05cc1b701d9 0xe9a02bc81300ae 0x13e2076c0c901ba 0x9f40c540f981ba)) (q (w 0x41612f85c081ff 0x1892087c4eb0bf9 0xfbc1b7411f800a 0x10fc1f58498824f) (w 0x42421e822a8287 0x54c10685f282a7 0x54c21e8b2e82a7 0x179a0aec61902fa))))) (q (q (q (q (w 0x1694089415f8056 0x42415b82b306c6 0x54c0ae82130436 0x86a0aec86702a7) (w 0x14ec1ac804b0b4a 0x54c49b415d82ba 0x3bc31d809282cf 0x5740b381ed0316)) (q (w 0x3fc084409382a6 0xae4496807e81ff 0x59c0f6809301d6 0x12c106834c81d7) (w 0xf940b380ff0126 0xb0a049c0eb01fe 0x24c104804b0a76 0xe9c24583b68127))) (q (q (w 0xf92075c3b30762 0x3bc46480930316 0x110c26e85aa8127 0x15cc2ca820a81ff) (w 0x42621e80ef10ce 0xe8c0c682b30fad 0x110c08480ef122e 0x12c0c6811282a7)) (q (w 0x59e04189dc82bb 0x5740b2c07f02ca 0x85c49b81ed03e2 0x424077844302a6) (w 0x7b40b281f082a7 0x245c0258217126e 0x12e08480ef0226 0x3bc15983a3042d)))) (q (q (q (w 0x2bec24f41138212 0x54c5f9886507e2 0x59c084804b02ae 0x10f4089893703e2) (w 0x23e145808e8097 0x10843ff80770501 0x4264c4875880ef 0x1032089c3071565)) (q (w 0x1e320a9c731152e 0x1e0a0aec0050246 0x16743bc41658b36 0x1e2c0968b6a82cf) (w 0x110429a821c825b 0x20ac3918117025a 0x6c409681650e46 0x25e04b88a082cb))) (q (q (w 0x5a628380830285 0x1e340b8c4dd0c11 0x59407b82d70f06 0x1aa0bfc77d000a) (w 0x5fe0bf818b8a1a 0x16aa0c6c55704c9 0xa2c08c418f8a1a 0xbf434786048233)) (q (w 0x11c40c641918002 0x418185d90bb6 0x20b44218782831b 0x16a40c887790596) (w 0x6343a0817f02ca 0x258c3ae85c3025a 0x1e0a0c6c5c3025a 0x6343c3859f086a)))))) (q (q (q (q (q (w 0x6362e1812d0b56 0x4b407b82d7046d 0x4b60b2818d0b86 0x636368867f0b9d) (w 0x4b43c5859b046d 0x4b42cd878a832b 0x1e340418200832f 0x2b820d6c1950c16)) (q (w 0x153c3ae83730a36 0x1a2c0d682190a02 0x1a9c355854110be 0xbdc4ac8b810f0e) (w 0x11940b6843107c6 0x1e2c0bf81650e82 0x6b60cb8783025a 0x1e0c0d6897f02cd))) (q (q (w 0x65e096878b032e 0x19f4357817512b1 0x5743ae81ad8b9e 0x65c3be817f02ca) (w 0x1d04016816682bb 0x12843c1815d08ca 0x59407b819705ae 0x654096878b02fe)) (q (w 0x576113835e825b 0x176a0b2c00104cd 0x3cc15741678002 0x65621f840c82ff) (w 0x6f4267419787d6 0x59c030834e8363 0x2a43c881eb0902 0x3641d385648153)))) (q (q (q (w 0xcbc00b40c7818e 0x23cc2d885b3018e 0x120430781670bbe 0xe1c47940c78152) (w 0x36624081670bbe 0x104403c801706dd 0x120427c8a13124e 0x31c30780d880f3)) (q (w 0x270c50e40a98152 0xa3c30f40c78a9a 0xdf426f81251072 0x36c07c807900ca) (w 0x212c2408a13016e 0x101c3c840658002 0x1e605483030612 0x7a054c4ed1059))) (q (q (w 0x281206cc8eb0c1e 0x40b380b712fa 0xc0c2e18b6101b2 0x12aa03cc0790f82) (w 0x12442f240b7888a 0x2de05b84ac81b3 0x21ac028824d0d61 0x182c41683a080a3)) (q (w 0x4962cf875081f3 0x1d0a0dbc3010259 0x7a0dec7550b42 0x295c02881cd8b3e) (w 0xd1c0fd860f05c2 0x166c3a840518eaa 0x7ae2cc875483c3 0x1460de80510eb2))))) (q (q (q (q (w 0x15a0decabd0259 0x1e8c30188a9000a 0x1bc0be829883db 0x8e0a7802280df) (w 0x5f63cf859903d9 0x7b621c81ed0b55 0x5d459b80e70575 0x39e3af85190636)) (q (w 0x125c2348019021d 0x1e6c00187248033 0x1e44087c435087a 0x1e7c5b181ec83e3) (w 0x16bc2cc87a283db 0x48c3cf81ed01ce 0x2bf41d740e78f22 0x16342db85b906fa))) (q (q (w 0x7b40c682ba83db 0x1e6c18d843102ea 0x20c0a1851b0006 0x1e6c2d380e70a02) (w 0x48c59b875f0006 0x2cb44fc40e78f22 0x2b4c43b848f01ca 0xc3cd831b0106)) (q (w 0x10c4091875f008a 0x19ec2e7414382ea 0xf8c0a185010a3a 0x39c0be84dd0862) (w 0x48c59b875f0a36 0x39e3c8810f0f22 0xe242d781fb0aa9 0x39c30584350f36)))) (q (q (q (w 0x171a087c0e70a3e 0x43e087879f086a 0x1e7c2cf882d0f35 0x1d7c073860b12c6) (w 0x2c64073410f821e 0x1dac39240e7821e 0x43e2d581f101ce 0x43e08786030711)) (q (w 0x1c9408782070f35 0x43c3cd811701ce 0x1482073c0e70e4a 0x6aa033c06714d6) (w 0x1164229815309fa 0x123c0b188a1093e 0x20c2b58ad310ee 0xfac416817d0a6a))) (q (q (w 0x39c3d283e3086a 0x5f2087c43101ee 0x166c0f441438a6a 0x210c43c875f0f3e) (w 0x1e9405283e3000a 0x5f6087879b01ce 0x5ea0c6c10f0b8d 0x25f40008167178a)) (q (w 0x22a4181818d0f3e 0x1e9400287910f46 0x166c0be874301ce 0x208a087c10f0f36) (w 0x1408787251152 0x27ca0bdc0e70f4a 0x5ec08787251056 0x50c22089f282fb)))))))) (q (q (q (q (q (q (q (w 0x5ec087872502fa 0x10ac22f80968287 0x15ac041817b07c6 0x39c3d28143087a) (w 0x1e6a04bc10f0e4a 0x50c04180971662 0x63c04bc10f0e4a 0x39c3d280050f22)) (q (w 0x178a04bc0970872 0x143417c85ab0966 0xe9c1d8848481cf 0x37420280ea821f) (w 0x50e17c85e281d7 0x4f415881d9021d 0xbe450681890196 0x5ec24480e682f7))) (q (q (w 0x43a073c143105a 0x283424480cb0a56 0x12c4075410f85f2 0x3ae43583f50562) (w 0xe9c1d8897f0915 0x43c43580eb03b2 0xbe450680e70a1a 0x1b4c07186cc81cf)) (q (w 0x122a075c1c110d6 0x247a087c3a70762 0x10cc394414387de 0xa9c0a1810e82f7) (w 0x76407380eb060a 0x12c2087c1db038e 0x1d1a0a1c3f5060a 0x1ca4087814305ee)))) (q (q (q (w 0x50e07387c90866 0x2a74245834901d9 0x1482076c0e71476 0x15045c0417d8c7a) (w 0x1124237874702fa 0x43c0a187c501da 0x39c21987290f92 0x50e06d821481db)) (q (w 0xf0c245849d15a5 0x110402689af0106 0x10142018894809b 0x1341388b1f0a46) (w 0x43c07681230286 0x13f42dc82d8809b 0xffc34982f70ee2 0x2a7406e80c90812))) (q (q (w 0x18c39041438eea 0x43c026873f0286 0x13602682350366 0x50e2cc80630e6d) (w 0x18e0a180630e75 0xffc27e83491821 0x18c1fc8a9d063e 0x37c33e4063821e)) (q (w 0x18c0ba84590b9e 0x1712026c0ed009a 0x18e2a8827710e2 0x22d206fcbf1108d) (w 0xf8c06340ed8002 0x43e2628370818f 0x4b20a1c0030e6d 0x143e2404d809a))))) (q (q (q (q (w 0x20c033417d901a 0x12a42b3848f107a 0x24d41f1851b0e06 0x1abc33d868d0cf2) (w 0x11942e285410cfa 0x9cc1aa8677105e 0xeb2033c72902de 0x6260b7835508ca)) (q (w 0x1ccc0338429075d 0x1ca40b782730312 0x2db4390406788ca 0x1cf2033cb9100ce) (w 0x25f41d24189800a 0x2424096418d82ce 0x46008812c8357 0x4b20f4c3e90259))) (q (q (w 0x154427381db83b6 0x292c38f41ed8a82 0xd7a0f8c45908c2 0xfac24341fd8a76) (w 0xeac1da84c70bae 0x16bc2fd84f10b82 0x2e2c2be83370612 0x7fe2d780c30516)) (q (w 0x61e18481871471 0x1cca100c54d13ad 0x1cdc21a82078b3e 0x143948af70976) (w 0xcc40eb8b968417 0x1cdc0ff8b9683af 0x82c39e860312c6 0x1c7c0b7813283ff)))) (q (q (q (w 0x1684392818703e2 0x10a42d7882d0e66 0x14dc0eb872915e6 0x30c39e820f0c06) (w 0x180c4b18737091e 0x82c39e81ff062a 0x16840f387248267 0xeac1da882d090e)) (q (w 0x17e42e084f10bae 0x1cdc0ff83410266 0x16bc30189630a6e 0x4ce061820b0e7a) (w 0x2420c3c3070259 0xd82048c5a90266 0x3d415a835f00d2 0x266c21385970e52))) (q (q (w 0x1c7c225844904d6 0x3024096854109a2 0x2f142ec873318c6 0x6340b3897d01da) (w 0x409987210186 0x168c39940698b52 0xbf4392882d01eb 0xc345328724831b)) (q (w 0x75e13980c3167e 0xb0c0f3c25d03f1 0x17f420a841b09fa 0x1b4433f81d7062a) (w 0x1a4000856717ee 0x4cc39085110106 0x16ac061882d0e66 0x1c7c184808683af)))))) (q (q (q (q (q (w 0x75c5838315061a 0x9cc0c4882d0e66 0x1cdc034818d0e52 0x144406180830122) (w 0x1ca2034c1330e42 0x180c307873d000a 0x175c24788da810f 0x15d42b385410bf2)) (q (w 0x19f434686af17ee 0x9cc0b784f50cf6 0x1cda048c3e30a36 0x21c03485a106f2) (w 0x1abc04e40f581ea 0x15d436886cf0cfe 0x13342eb83070a82 0x167c399803507fa))) (q (q (w 0x144ce873d0186 0xa2c099872104e6 0x1cdc2d584290a12 0x3d439285a90a02) (w 0x81a01ac08700d2 0x1cdc01a871f005a 0x3d439285a90a02 0x1439e808700d2)) (q (w 0x17b45c940358e52 0xd60438069006a 0x1a64918bc5090d 0x1e6a04ecc5b0561) (w 0x460940c3803e 0x4ce221818e81eb 0x2f72076c0ed0259 0xccc03441898b66)))) (q (q (q (w 0x636303892305fa 0x1aa0ebc25f09e1 0xbe409641f189ba 0x81e182812c83ff) (w 0x4b2105c2ff0259 0x71c09641d983b2 0x836176812c838f 0xc42109c55f0259)) (q (w 0x158c0964215846a 0x78e11a81e2842f 0x159210dc30b0259 0x1564096421d846a) (w 0x8862ad812c843f 0x29ba112c27b0259 0x24840964227846a 0x8be2f1812c8457))) (q (q (w 0x4b2118c6990259 0xb54096423395ca 0x8e629f812c846f 0x4b211dc23f0259) (w 0x46c096423f8626 0x90622e812c8237 0x4b2121c2351041 0x2fc0964245941a)) (q (w 0x46611a8118817f 0x4b2123c5250259 0x1c4096424b8782 0xe601c812c80e3) (w 0x4b2046c08d0259 0x10dc096415982b2 0x1f603e812c849f 0x4b20aac1550259))))) (q (q (q (q (w 0x40c096412b8256 0x1ce039812c8207 0x1e2032c23500c9 0x8d41a54079846a) (w 0x44e089812c846b 0x4b2073c0e70259 0x4142fc40f581ea 0x8d422489df007a)) (q (w 0x13345e385d9090e 0x4b61218c56820b 0x2904375863509dd 0xee40f28ad3091e) (w 0x20c2e480c90d9a 0x76c273824f037e 0x14442b580050b16 0x94e2cc817c84a3))) (q (q (w 0x2c7c129425184a2 0xf141e4840a84af 0x27d4229863c84b3 0x1d8c128853304b2) (w 0x1434002858d04ae 0x10fc29a4251887e 0x1f04128825304af 0x17aa128c50d000a)) (q (w 0x79454e83b90812 0x14340df838308ce 0x10fc166858d0b16 0x23f402f877704e6) (w 0x102c00881d0837f 0x20340ed8257037e 0x10fc33c89350b32 0x1cf43ff87770e12)))) (q (q (q (w 0x9443ad805f11fa 0x36c0ca40118b1a 0xddc3e0405f88ee 0x104c05882ae832b) (w 0x36c11b859507de 0x10fc103805f08ee 0x2c60e380b080bf 0x6fe28684ed061d)) (q (w 0xddc21f812716ad 0x5f40df800500ee 0x2a740ed81d9038e 0x13f412941bf8a1a) (w 0x32406e83eb1866 0xa2c28681950022 0x10cc3e48ad50b36 0x7460df850d09da))) (q (q (w 0x141fa807706ed 0x1304129425183a2 0x1a841f5828f0b2e 0x17c06480dd0022) (w 0x204c12887ff01aa 0x13b40df81d1000a 0x166c3e440118a1a 0x46008806a80bf)) (q (w 0x6fe39d862b0081 0x420a1c1430f89 0x354156401183e2 0xdf4098884083a3) (w 0xa6c0d08501047e 0x7c607186d28263 0x20b2098c1db0261 0xaf411fc8510bde))))))) (q (q (w 0x32408781f103ea 0xa2c0e88a9d01ba 0xa9c21a8394821f 0x7640e380eb024e) (w 0xd1c1458131021e 0x7645d182dc821f 0x164420882ad03b6 0xe142fa863c8263)) (q (w 0x180c02681310c36 0x20b42c5810f0022 0x11b411082048263 0x180c08184cd178e) (w 0x2102081c1870b5e 0x1f58b72 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,16980599013),(1,5704785945),(2,1040449),(3,139650124816510),(4,1139536614101876800),(6,128657491853445),(7,1148557007965921461),(8,12147490860),(9,810737553594581141),(10,128657491853459),(11,128657491853475),(12,77380661420834176915644512),(13,11141324947),(14,13023815695588877959188),(15,140751716917332),(17,1049464071798456473),(19,8449563652246218154068),(22,140202028212381),(23,1477237858288402439),(24,2435123356611209478148),(25,815243901531218023),(26,16979787800),(27,7969952806080905289881),(28,1153027620029767724),(29,8006846303024618815652),(30,17181745254),(31,84628054252211733449089029),(32,9297974253752610160668),(33,1031423831544315944),(35,2150158270166174178968100162125830),(37,1384601),(38,77078319154858387286269996),(39,8523358232),(40,1026926829255229468),(41,9445872513899808071776),(42,6973684503757633945628),(43,1157564750667677797),(44,1148453642865803289),(45,12752036003),(46,19647000126294062669209625),(47,138551350698048),(48,141304224489525),(49,4612154443371538391081),(50,76473007658781141145722925),(51,567034572040418869795382075416),(52,42540427933782945727687004670303371361),(53,2097248),(54,71335257464938191491080356),(55,8228220740508119720089),(56,76776124629471674430898220),(57,76776124557400332806127660),(58,1062975417483559014),(59,1144013821423108161),(60,1139497023025184813),(61,4612172460519363977245),(62,9371792765690468876332),(63,11678236816),(65,1630311),(66,4685959440663499636798),(67,141304223957016),(68,846776247090577452),(69,125355600551976),(70,77380624540853527964008492),(71,972877035583226004),(72,5192928284428645072017746498494493),(73,12953395353),(74,1026941675816788172),(75,1474612),(76,139654889193525),(78,76773726336542370765676670),(79,1523770),(81,76775239023612805891989630),(82,810717758425079833),(83,66498742336053757865033852),(84,16980287584),(88,887308643468460076),(91,12986944727089064575008),(92,628940945541301953357375791201),(94,954846687443263509),(95,69218862436262611849871404),(97,140751716122676),(99,2109620691986226748094580590411801),(101,106115020071059),(103,139102516387993),(105,1139539912435318886),(108,1720444884026663003),(111,14295818409),(113,729663412841750553),(115,1135028615085727788),(117,7859177769894965166212),(118,1153060608197230636),(120,138553767657556),(121,1031440325292630162),(122,1153060608197271596),(124,1148524018320973852),(126,8412674679791175237764),(127,17114013792),(128,1126024166623617202),(129,9408979005407732580396),(130,5192928284428645589999330523881517),(132,6973684497164993396764),(135,9408798843825149190188),(136,139652205281406),(137,6973684502114272772140),(139,14295441511),(140,626466575771378909315803054125),(141,99517144924204),(142,77682118004399246631510118),(143,139105065934913),(144,1914089222240477232),(145,140199074471961),(146,116558702354460),(147,117112149655684),(148,138549740085288),(149,106115020169260),(150,8412530541513355190317),(152,77077396781608312402092076),(153,12953264224),(154,9482657883766977273958),(155,563003282755395609),(156,7859177766045600620608),(157,84628386334137457471365145),(161,1026926278358106197),(162,15369183334),(163,815239503753142408),(164,16980443189),(166,138548599554072),(167,128108406833255),(169,544758907139085341219582312599),(170,9445872502351244279852),(172,64080189698028401410605100),(174,9445602264933595406487),(175,13221912725),(176,17114013799),(178,1139536613900435558),(179,1153060608197492924),(180,9445881509552848543840),(184,17114505312),(185,9445872506202085826686),(187,238715522013962265),(189,105565263495192),(190,139653279121508),(191,69218788545712873377267858),(195,139100905971756),(196,1153060607526142109),(197,1581152),(198,5172640922156740375221468658458721),(199,14497095776),(200,9445872504553489309877),(201,864779649611399265),(202,1144030866470797396),(203,120960574455904),(204,17114636441),(205,89464347826477860678557704),(206,138548666343448),(208,125907236061286),(211,117108525662304),(212,1711484966322282604),(213,9335178527112722612268),(214,436899745752227865),(216,107598382910851808959569965),(217,815243902067245096),(219,139101174472748),(222,103366241099820),(223,623992206407275232093960896597),(224,117110606307481),(226,6936791004621004177448),(227,99516876611628),(228,139653278580861),(230,140751716917349),(231,1657384043413250096),(232,959366238378950809),(235,131407344558183),(236,99516876365868),(237,125906229436460),(238,139100368904340),(240,116558702551068),(241,8412471993069535789101),(243,1076452681126789223),(244,139100368953388),(245,125354795573276),(246,8449626707039047622765),(247,1135028062309548116),(248,729666712316706881),(249,1153060607593242805),(250,1148542164492001458),(251,16980123744),(252,783718705347706983),(254,1153027620096835728),(255,106115557138476),(256,13577272068142182801449),(259,103915996815404),(261,106115556941868),(262,103916399665196),(263,140199075184697),(264,10367507070271844188192),(265,139104127590444),(266,9298023808194401501229),(267,139104127393836),(268,1384550),(269,139100905775148),(270,1067481769849749549),(271,130307900350508),(272,139104127639596),(273,10920724717956950687769),(274,106114751643692),(275,105556404969513),(276,1445714860993945648),(277,1031430429688086572),(278,125906699329705),(279,1153027620096704556),(280,9445872482560639311916),(281,106115020128300),(282,130307430506541),(283,959366237372260396),(284,99516339658796),(285,1139548158436810796),(286,106389051190801168848887833),(287,1148542164089168050),(288,846776246687924268),(289,1026913085091373101),(290,103366241050668),(291,9335178530960543293484),(292,8412467489468834676836),(293,846776246016712748),(294,959370086870974597),(295,8707894651364685422636),(298,37782510945674364967034905),(305,13577272069241694445613),(312,138553767165976),(314,125358822457447),(322,140202296746172),(324,1148547112965390514),(333,15369789542),(338,105565196886080),(354,11806353092075116109849),(361,14295572575),(368,1139516820744904867),(369,37782510824072226487377945),(370,139102516387988),(372,7084364962158684577836),(379,563005485268312089),(390,3579051192006268551197),(395,16913301557),(396,9335043396579147890752),(398,14765695172),(399,7859128216003466666008),(400,210015244214319),(401,1720444883153936415),(414,12752167065),(415,19647110842791150504640532),(423,9335083944373252522048),(425,140204712829081),(427,3579091724402310848537),(429,1157531219052994710),(436,21878325319),(437,14295572582),(438,109412279795844),(443,139652205051969),(446,1053968221517553861),(448,1157564206682734645),(454,11806353092075854364701),(460,1657454963523903585),(462,16980312160),(471,29319845722916825139118112),(472,120407396073604),(473,129203489095812),(483,2398315446753187569689),(485,9335025395927418929205),(486,1769972933713297474),(487,262470491963644309505084358662),(488,140747957567512),(489,54406347792548930938707993),(490,139654889193573),(491,1391648021737144345),(493,2398315445104255696916),(494,1253481),(495,9261296970277639069883),(496,7822234727855845703708),(499,208915598639149),(508,125908377051289),(519,17181122656),(523,139650057355365),(537,105565264224320),(540,1777760),(543,14564368480),(547,124826276785104381853261853),(551,465521675725584822268471689356),(552,105565196558400),(555,619040448021282386037536604338),(564,121510733455456),(569,121510330736736),(571,121510330343520),(575,1148523468296757301),(579,8154442781860312612961),(582,1157551012611268761),(585,257511175282201886680590581768),(591,1144036915529629793),(592,1157564759123951713),(603,10330613559581013680153),(604,17114292377),(605,139103590424745),(614,140204712886460),(617,16980123801),(619,1711436584387452957),(622,17249067104),(630,17249050720),(633,137453047668838),(634,11806353092075652980765),(637,1157564207220621465),(638,137454323122339),(640,15638241382),(641,3578961106817366827028),(646,17248559200),(654,1052319159539188098357608972336),(660,8449473576404305895488),(666,15369699430),(667,17181253734),(669,12953575568),(673,8117540287063797440674),(674,14496899174),(676,141304359002208),(677,128099950559272),(696,9297974255401676275756),(698,1657384043480358960),(700,869294244891959449),(701,76472380379406792505098386),(708,140204712960102),(743,1441205211434917913),(756,14295572630),(758,139103590424678),(779,76776087542309500306473092),(784,3449141),(785,3481897),(787,3547417),(788,12953542822),(789,9298208420038216753177),(790,959382731254734996),(791,3579082719951029796889),(792,3726679202636423659528),(793,1657456061491839024),(800,3449113),(801,14765695124),(805,1053962173263708200),(814,3547433),(819,9445872513899807908021),(831,3547457),(834,459406197741830160),(837,3449161),(838,3481969),(839,77380587633865579531042981),(841,756693807639068712),(850,1026909785281298532),(855,3514721),(859,3481957),(870,864780198695960640),(874,1134996176338190460),(876,125355600879656),(877,37782916796574630708224025),(891,89462576925535985947975705),(897,1657385142521823273),(900,1441187617638162457),(935,1720497661725753406),(949,17114341529),(980,2097257),(1003,97867340628112),(1035,3416405),(1041,2097305),(1045,17181614233),(1046,2097365),(1047,3416445),(1053,990910679572750483),(1054,122060287942854),(1058,84628386293598462949924884),(1059,1900757),(1062,9371945871033557065817),(1064,137454121820338),(1066,1144042962843959422),(1067,125906229469332),(1069,12752167062),(1071,3383679),(1077,117110606307475),(1079,4685959440113139580969),(1083,118761551610006),(1085,15571001497),(1086,77682081124419699876339860),(1089,117112082825364),(1094,9445872493555621273726),(1096,15369314457),(1102,12617949348),(1104,38387453493361539474456656),(1107,1157541660923265108),(1112,1337599879211679764),(1115,103366240968851),(1116,1139516820744978580),(1118,16980443329),(1119,125906699329699),(1120,103366241099939),(1121,120960776315076),(1127,11342733462),(1129,16980287681),(1132,14295400541),(1141,15302557876),(1142,16913170485),(1144,12953542806),(1150,141295700672576),(1169,9445872513898734166197),(1170,1148557009039663285),(1178,3449129),(1179,11946737817),(1180,1477234008789426201),(1187,257511175282179366483094929416),(1196,1585320401322639385),(1199,140754535039000),(1201,17181745321),(1205,1900697),(1207,11946606655),(1209,139650057355349),(1214,1153060608600219836),(1215,117110941851805),(1217,1585320401323098144),(1223,141295700901984),(1224,9335106465120168443968),(1226,959370086871089309),(1229,32644834489258216765390877),(1230,140754468954238),(1241,217897094025047192737782349832),(1242,89464237146016167670128648),(1244,118761551593620),(1245,633902377584678750413574733852),(1248,1657380194719637549),(1251,1157541660923494484),(1254,121510733480134),(1257,12101951378660568727560),(1264,66498742336049359281422377),(1266,15237983497860846248037),(1274,1053962173263904832),(1276,1585320401457315872),(1287,11843278118066659557384),(1292,141304223744064),(1296,2576128492272046993798200480104454),(1297,210015244574782),(1300,125357211164736),(1302,1914090321752105008),(1305,33249297399065530211737625),(1308,12617949332),(1316,1657384043010195497),(1319,138552693653628),(1321,139653279285374),(1323,1139514621720789020),(1328,118759202431124),(1332,11806353092076257083421),(1340,1135035763589218428),(1350,6936791016166279774232),(1358,12148048020),(1363,106115020071060),(1367,2892057),(1375,454916894382858265),(1378,12752167078),(1385,14899912902),(1386,864790644794064940),(1395,990910679572963476),(1398,118761551609951),(1399,1333101226581327897),(1401,17114833112),(1403,16980312257),(1416,1657394489109307489),(1419,9298208468419345621017),(1420,17114529985),(1421,140202028310681),(1423,15369699497),(1425,4685959440663499489328),(1426,32644834448723071541313544),(1438,84628386293598463151251476),(1445,10330613566178083414036),(1448,14899789971),(1454,815249400431583365),(1456,1157541660788949056),(1462,15369674921),(1468,102816485187737),(1469,954862637341638700),(1472,563009333559009305),(1474,125358553669732),(1478,11363446580124294914068),(1488,8412530538214551486492),(1506,1153060609606656188),(1507,140204712763580),(1510,138553767395452),(1511,125357211492416),(1512,139650057355389),(1513,139652204839013),(1514,15302557821),(1516,9372085528807870210174),(1521,1139539913710534820),(1528,15637995689),(1529,14497145001),(1533,17114833049),(1534,17114833109),(1539,1053967671761666148),(1549,65289853518020815200002196),(1563,846776247694631065),(1566,1585320401323073568)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2478315 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x3600a800d03e1 0x53a00ac1db00d9 0x1b62d6840b06fa 0x8160ec81c7024d) (w 0x10d42cb85b700d9 0x4c40fa810f07d6 0x1b60088103009a 0x9c2087c2071329)) (q (w 0x83c39d871f00ce 0x43c1a3806d0246 0x104a033c0110206 0x11040e8883b0162) (w 0x40c026806701aa 0x5f2026c28b0022 0x61c038808d00ae 0x13400283470b86))) (q (q (w 0x21ac0ec80e280cf 0x70439e889d048a 0x185a036c005009a 0x150a038c0dd0192) (w 0x6b439e40b1886a 0x81c3ad846500ee 0x1ddc033881300da 0x44002804d000e)) (q (w 0x7b434589d2809b 0x146c5c083e30d56 0x5b4218804512b2 0xaa2033c46502f6) (w 0x1304033406d83fe 0x40e17b817c80cf 0x40a033c17b00ce 0x1d1c033876312c6)))) (q (q (q (w 0x1b43e484a102f6 0x134008828f046e 0xa2c0388a9c80cf 0x83444e406780ce) (w 0x1284416406780ce 0x39c058406d8022 0x19c0e3820500da 0xac2036c8d300cf)) (q (w 0x7a407580dd03b2 0x19e0368067030e 0x1b64ac8aaf1679 0x1c658c81391139) (w 0x190c033804d086a 0x21442ca88828163 0x1c2075c5b70a62 0x1340588a39080a))) (q (q (w 0x7d400a407180ce 0x150426080bf0512 0x4417b8b810f8a 0x5ec0c387c900ce) (w 0xa9c15182070e8e 0x7fc06e80c90d9a 0x2a7200ac04d00e2 0xbdc3e2806783b6)) (q (w 0x1f240bd8747002a 0x1c40c381ff040e 0x17a00ac011009a 0x1f0451c804d830e) (w 0x9cc1864071802a 0x1c8445b81c48163 0x46c09440898112 0x1c40018089030e))))) (q (q (q (q (w 0x2fe01a819c8113 0x25bc05841038006 0x1664084811301d2 0xa2c51c8a9d0472) (w 0x1c404481030022 0x7c2cc89c68113 0x1c40448015000a 0x2260a187f880e3)) (q (w 0x40e038801500ce 0x19c40580151709 0x92c352410980e2 0x422087c241116e) (w 0x40c033810f030e 0x7fc51c406780e2 0x166c0ac406780ce 0x1c600a81ff048a))) (q (q (w 0x2f5203bc00500ed 0x5ec03b8199002a 0x202a038c0f700e2 0x5ec03b859f0332) (w 0x1c43fe85710466 0x19c06080f7002a 0x180c03b817a80e3 0x1c607b80710c1e)) (q (w 0x1f02081c19d0e65 0x6f40818123009a 0x17c3e04109802a 0x11940d6410f802a) (w 0x1ff43b68b7b0ea2 0x40c00a80110006 0x182c3018109021e 0x672081c071002a)))) (q (q (q (w 0x1c400a8733010e 0x23c41ad80a6810f 0x7642cd86d50136 0x19c1458233037a) (w 0x7fc12280e700e2 0x2f52073c60f002a 0x39c5b0828b0456 0x1c400a810306ee)) (q (w 0x76c55f817c81cf 0x2b5402682a90e8e 0x21c07381950516 0x44038810306ee) (w 0xc1e84071802a 0x1c42cd801e810f 0xd439d40e7802a 0x1c400f80030207))) (q (q (w 0x121a084c0e7002a 0x7a45e384cd0762 0x34400a8011030e 0x61c03e80670182) (w 0x1dd418a80b080fb 0xa3c3ac88cf057e 0x16ac083807d0daa 0x39c08480d10182)) (q (w 0x7c03382e90022 0x1f6002801500e2 0x19c1748abf0e8d 0x5ec02680ed0f8a) (w 0x1c400f807d0022 0x13603e810f002a 0x7c00880450c61 0x19c055801500e2)))))) (q (q (q (q (q (w 0x6cc55f873e80fb 0x4400a801f00fa 0x4ac026407d80e2 0x3064ce818c8163) (w 0x116422f8319037d 0x16ac0ff828481cf 0x1f2076c071009a 0x3dc2d480e70162)) (q (w 0x1341a381ff048a 0x19c00a8071003e 0x166c0df407d8022 0x1f4076880d02aa) (w 0x1c400f80670b52 0x1340ff8245002a 0x76c119407d81ee 0xc5411840b1809a))) (q (q (w 0x1d3a073c14f1446 0xf345a883150ad2 0x1a0c145857b057e 0x3ec1c5836901ca) (w 0x39c2a580450c5e 0x16a42cd84471016 0x217c09787d501ee 0xdd435986270d4e)) (q (w 0x2564354881707f6 0x10b4055816d00fa 0x7fc1228ba108c2 0x2c40088067009a) (w 0x4600a8071003e 0x1c40088039013d 0x1c40e64011809a 0x7a008c011002a)))) (q (q (q (w 0x4400a8071017e 0x32008c0711046 0xc3fe400d802e 0xc01a40158e76) (w 0xe60088096802f 0x11a01dc03b09c9 0x167404b4047815a 0x48c448871e809b)) (q (w 0x19e3a380050eb6 0x1d62038cb6d03c1 0x19e03380710976 0x2fec3ac405180a2) (w 0x48c38f87510b36 0x1443a380050eb6 0xd4c2cc875880e3 0x1d543ad81230e3e))) (q (q (w 0x1d1c002807100ce 0x544018405180a2 0x26cc0cd803f015e 0x11421883571696) (w 0x5d413987490a36 0x173c33c89350c82 0x1d1c04b80510e7e 0x211c3a840318e3e)) (q (w 0x19e28085a3007f 0x123c0a984591141 0x10d441e83eb10ee 0xa7404183e30862) (w 0x1d443ad856b0e3e 0x3e40c580670b46 0xb2c14e803080e3 0x5c4028873f0e3e))))) (q (q (q (q (w 0x14001875b0ea2 0xc638f80710e8e 0x1bc24f40718332 0x1be211842507e2) (w 0x208c041850d01de 0x1d6c0028747087a 0x144033803100e2 0x12340f0403183d6)) (q (w 0x16643aa8031012e 0x166c569875080cf 0x9ac437848f0106 0x442a880510e7e) (w 0xb12038c031012e 0x182c3a3807d8452 0x19c38f80710eb6 0x25c008855104d6))) (q (q (w 0x14439f85110062 0x1d6c002874680cf 0x19c26e850d00e3 0x19c41681e080cf) (w 0x1b7c3468a4880cf 0x9ac22f85c5015b 0x10e42a880510e7e 0x16643aa80670a6a)) (q (w 0xfc01880970022 0x16643aa80670a02 0x183c30180708063 0x20b401fc0310eb2) (w 0xfc01e8755024a 0x1c601f808680cf 0x1d1c06085a3012d 0x178401f83f500e2)))) (q (q (q (w 0x1c6018875900ce 0xfc038882d0ea1 0xc43ac8af30872 0x140fb874680e3) (w 0xc43ac80710eb6 0x25c05286f6810f 0x1b4438f865d0322 0x3d41358703087a)) (q (w 0x19c2b580510e7e 0x1d6c04380050e8e 0xfc2d585a900e2 0x16a40a780310eb2) (w 0xc6028803f00ce 0xfe06880490229 0x32406e80e3063d 0x1524029404981aa))) (q (q (w 0x65c27e804880a3 0x3ca029c3df07d6 0x2b426b406787de 0x1ddc038c26b0aa2) (w 0x272043c011000e 0x1a411a88bf09b6 0x22f40e0899d0bb2 0x21c40982fd1432)) (q (w 0x1a60978011068e 0x504227815b0219 0x68c0f180250042 0x3342bc80a3186e) (w 0xbec0658b790306 0x1c09980690062 0x2a9c01840218022 0x9406d8bd2804b))))))) (q (q (q (q (q (q (w 0xc417d80a3101a 0x183c17b8812804b 0x167c202801e80d3 0xbdc40982fd0632) (w 0x941a380690b56 0x21e0c885a880d3 0x21c04ec1371025 0x183c04e40878022)) (q (w 0x44034880d010e 0x4dc0084069804a 0x267434782b0810f 0x204c17e8a19117a) (w 0x204a043c347010e 0x21c40682f70232 0x1c012812f00d2 0x11a012c0f70022))) (q (q (w 0x2bbc05b84630a8e 0x6b42188575108a 0x1a34357851b07c6 0x19ec33e8641126a) (w 0x1f7c38d838d0cf2 0x1ddc166801104d6 0x943e58175000e 0x1961848064808f)) (q (w 0x194409855100f9 0x1c3bb826b0a36 0x77440940658022 0x36c032880d0b32) (w 0x1f2c1bb80470062 0xf52012c0f7004a 0x9407b83770152 0x1960c587ca808f)))) (q (q (q (w 0x69a023c025008e 0x1164029406981b6 0x20bc44e83e7042a 0x1c244a38677035e) (w 0x1142d584ed131e 0xb341a3826b0a36 0x4421f80070eee 0x194034803102d6)) (q (w 0x11c406806506ee 0x10ca003c0f7004a 0x1c39e802100ee 0x170c02b808c800f) (w 0x1cf402b882a8043 0x170c0108b8d0166 0x26d2010c0070f4a 0x15340d882010726))) (q (q (w 0x1e94406851704d6 0x13d44c74025800e 0x19e40128073011a 0x188431186b70d1a) (w 0x1c3d280210cd2 0x20aa010c80d0b86 0xb2c163873d1432 0x2f4c00387a50042)) (q (w 0x1c0884021901a 0x11e0b783da804b 0x42ed897d17b1 0x123c077884c80a7) (w 0xf8c4c1873d0952 0x19040b78459096e 0x13d433e86af0cf2 0x1cf2032c0070f4a))))) (q (q (q (q (w 0x19427d81ab00ba 0x14c50c898f02de 0x170c0108001004a 0x1e9404c80070f4a) (w 0x1c5e84021800e 0x17608b853480a7 0x196003813b0f49 0x1904032805d0e79)) (q (w 0x1e941ce84f50cf2 0xf1a032c025000e 0x175c39e8213036a 0x40328061087a) (w 0x116413980070f4a 0x10f402b85aa80c3 0x15e0dd83c70e7a 0x1e944098061101a))) (q (q (w 0x1e92030c273000e 0x15e139800700ae 0x203429a81170049 0x1b41ce405780ae) (w 0x15c39e80b302d6 0x1c3d282c71026 0xebc21f405780c2 0x10f439e837702d6)) (q (w 0x9cc03080570852 0x15e00387a5058e 0x257c00381770f49 0x15c3e58a19036e) (w 0x8601080531026 0x62442a855714a5 0x26742ec8bc5111a 0x15e3e583031432)))) (q (q (q (w 0x117c030c3e300c5 0x9ac2a88a4880c7 0xc402b809880cb 0x204a02bc0070f4a) (w 0x8402b405380a6 0x1a6003897280af 0xc403480cf0ffd 0x6aa029c0530042)) (q (w 0x26410d80010902 0x1ffc00387a50062 0x1c20b40698006 0x1a60348073901a) (w 0x146c24981750151 0xc3ff82c7008a 0x26439e80070f4a 0x15c029873d00d2))) (q (q (w 0x8600387a50042 0x522029c4770061 0x1ddc00387a50a46 0x722003c0730042) (w 0x204c01087770a46 0x1e0128847000e 0x32010c20b0061 0x37c56940258442)) (q (w 0x15ac51686de80af 0xfe402640698a22 0x128442380930046 0x8c43d40738b86) (w 0x1a426b80308047 0x1fe429a802705f6 0x24c3b6826b0b32 0x12842ce80970022)))))) (q (q (q (q (q (w 0x16ac00380730b86 0x1745e74027831e 0x9c3e08007000a 0x9e21e8007000a) (w 0x2bdc01380930ee9 0x13b441540698882 0x17a405c805680e7 0x1f243b18bf300e6)) (q (w 0x1c002844100d2 0x2d844114069804e 0x1c002806900e7 0x140394069804e) (w 0x5f2039c027000e 0x1c00287c9069e 0x9c02e880a80ef 0x1dc57b80730882))) (q (q (w 0x9e0398441004e 0x1cc03481fb0045 0x1ba011c0270996 0x20c07b8891029a) (w 0x1c00287c9028a 0x143e4880b0266 0xe042d54027800e 0x1c00284330f22)) (q (w 0x2bdc013802307ea 0x10f4011859b004e 0x1712011c0230b3e 0x1a34319402788be) (w 0x30f418a86ad0bf6 0x11841f1830d0a12 0x180c20785a902de 0xc13680070e42)))) (q (q (q (w 0x1d8c0028031023e 0x17600882fd0612 0x9b42ba83dd0e41 0x1a600885510006) (w 0x1b6c390876b0045 0x1a43b182fb0062 0x1b7c346842b07c6 0x442a8845f0b8a)) (q (w 0x1c8202ec05d0eea 0x14001800701fe 0x1bc0c5876280df 0x8c390405d80ba) (w 0x62c21a8b811632 0xbec018805d0eda 0x4417e87750aa2 0xb3c016821480e7))) (q (q (w 0x1d8c2e18005000e 0x1743b6801100e6 0x135c09086de805b 0x20b442384dd0a12) (w 0x154008855104da 0x1c016805d0eda 0xb60398763000a 0x1c0168bfd0ee9)) (q (w 0x1db40398763000a 0x143b1402d80ba 0x1764301860f000e 0x15343ba87710002) (w 0x1d8a02ac5410aa2 0x176003800511a6 0x22fc021824d0d25 0x1b64021c02d10d6))))) (q (q (q (q (w 0x17602e877500e7 0x101420180eb0439 0x1dd40078925178e 0xb458c804300e6) (w 0x8fa007c05d0022 0x2274024805b034a 0x3c3b18a390516 0x1db2007c02d00ba)) (q (w 0x2272021c00f0b36 0x4347405b805a 0x3c045876c80bb 0x1cc02e85a880e7) (w 0x10c3ba860f00b6 0x155c0454043805a 0x4142ec81890c96 0xb408f8603178e))) (q (q (w 0x14003806f0022 0x3c3b680430ec6 0x1b7c346806880b7 0x16c3ba845f0b8a) (w 0x154021876300de 0x3c3b6802d0022 0x10e06d8030801f 0x1f2202ac0650f91)) (q (w 0x14c0cb4015802a 0x16e05580b300a7 0x93a02ec4710061 0x25fc0184069843e) (w 0x1ce266817c80df 0x2cc05d80790061 0x1e617e82b080ef 0x1fe203ecbfb000d)))) (q (q (q (w 0x3c430180c30b42 0x162043c005000e 0xd1c399847f15de 0x1cca045c005000e) (w 0x1400381231122 0x664399408d810e 0x1b4433f82c50133 0x1c046876d00ca)) (q (w 0x26204ec087000a 0x1400380870b9e 0x28e0b085888133 0x2743fe8007010e) (w 0x19e449a808b000a 0x271c06181b50132 0x1db2045c005013a 0x2744e3808b12c6))) (q (q (w 0x26ea045c005010e 0x1a04cc007138e 0x16bc048409d8332 0x21c3fe89c70132) (w 0x443cd8005000e 0x1674046876d0116 0x21e04580110f36 0x1404388a700d5)) (q (w 0x22e1778030810f 0xa2c562815d057d 0x91c11d8024811b 0x2463018006804b) (w 0x10c41084099800a 0xc542fe848f096e 0x1c164805902de 0x190425b40a9800a)))))))) (q (q (q (q (q (q (q (w 0xb2402c8a690cf2 0x2a2056c005000e 0x180c2eb40a98132 0x2a4002800708b2) (w 0x140038051015a 0x9401880350442 0x11f404c85d6804b 0x36012800d042e)) (q (w 0x190425b843f0031 0x174401887090cf2 0xd1c2d080730436 0x1c02c800d08da) (w 0x84c01a82c9000a 0x6430181728033 0x16bc0068005000e 0x36001808701ee))) (q (q (w 0x66001831d010d 0x1a4144829701c5 0x4c53c8177097e 0x11dc23984690062) (w 0x16407b829d035a 0x116400282c9000e 0x64001808707fe 0x6b421f89b88027)) (q (w 0x16400c84590026 0x21c1648005000e 0x263c0b440138006 0x283a00cc007087e) (w 0x146c2e7843107c6 0x4c1b98019008a 0x21c164800700b2 0x167418b80050006)))) (q (q (q (w 0xc405980468027 0x1c02c8013001a 0x21c17282c9000a 0x6d419f80ab0006) (w 0x34164805904d2 0x5d400280070026 0x3402d8b8c8033 0x640098003010e)) (q (w 0xb24002800700b2 0xb2402c81b507ae 0x4c0028007001a 0x13c0518006801b) (w 0x4e0068035001a 0x34009859d0e75 0x34027809c8027 0x21c3e040138026))) (q (q (w 0x9658d80228033 0x8a023c08716c1 0x3fc011404f8972 0x1660cc802280a3) (w 0x8f2011c5890045 0x16540bf405b885a 0x26628b820080d3 0x1a04ec62d1835)) (q (w 0x182c00340a38b5e 0x2b619880068153 0x1a057c341000d 0x17ec00340b189ba) (w 0x2de2fe80068167 0x127a003c5f9000d 0x178425040b98bc2 0x2fe24180308177))))) (q (q (q (q (w 0xc2060c0cd0061 0xbec01840c3818a 0x3261818030818b 0xc2065c3090061) (w 0x60401840cd8902 0x36e0c28030819f 0xc206fc13d0061 0x4fc01840d781ae)) (q (w 0xc60bc803081c7 0x382072c12f0325 0x4bc24340e1825e 0x3ae097821481cf) (w 0x3b628084390b59 0x3be06585291139 0x16ac02f84ed1466 0x89c2b5850f02f6))) (q (q (w 0x1f22078c7630022 0x166c51987c501de 0x15ac287817b0b3e 0x1d8c21c8011044e) (w 0x16b4078814e81df 0x13b402f40ef81de 0x16c1b9801c81e3 0x174452b84e908c2)) (q (w 0x2ac07883e30176 0x258c0ea8857045a 0x10bc2cf87c50a46 0x17a00ec0ef02f6) (w 0x1d8c4b180bb9432 0x27d2077ca29003a 0x59c5e2897d00ba 0x2da078c00114ae)))) (q (q (q (w 0x7e2079c00703ae 0x106c42d82c1015e 0x2c0158be301e6 0x10cc00080f101c2) (w 0x2a7401985ab0516 0x7ec05d805f0a52 0x28a400e83f501de 0x166c0b287c88017)) (q (w 0x2c0e586cd0142 0x28e444e80290516 0x2c076401d9452 0x174c053402b9452) (w 0x10cc3e482f10b52 0x174403a40338a02 0x1f24019853703aa 0x10cc1fa80e50b36))) (q (q (w 0xac0058a29003a 0x1a3402a87628067 0x442a880270dbe 0x740198a570f92) (w 0x4d429b402b8056 0x28a4019808b0056 0x2e228800b003a 0x7615f841b016d)) (q (w 0xae21181630171 0x252019c16d00d9 0x58c05c83a908da 0x2c00c80570bd2) (w 0x2c416801880ab 0x264202fca1900af 0xdcc145831d01a6 0x1d8c1138045164a)))))) (q (q (q (q (q (w 0x641f584350a8a 0x1454008854d0016 0x13b421883e30f8a 0x9d2036c17b00ae) (w 0x13b4036843500aa 0x17c005801900ae 0x2600580190012 0x1e4400583cb0031)) (q (w 0x2c00c84350012 0x2c21a80188013 0x15429a8bce80ab 0x21ba02bc0090f92) (w 0x2e042d588fd15da 0x5ec02a800b0032 0x89c00487c90aa2 0x15e02b80830022))) (q (q (w 0x16ac54e806710f9 0x6402b80430b5a 0x1f245e780550016 0x2c7c5e7400b8012) (w 0x243e4800b0ec6 0x243e482a500aa 0x90c01480e08013 0x2ca005c2a91172)) (q (w 0x2b405b4029815a 0x15e001808680ab 0x208a02fc8c10091 0x3404b40678152) (w 0x1d612a880a80db 0x1f5a036c28b00d9 0x222043c10b019e 0x2b9a045c0c10086)))) (q (q (q (w 0x74c158803f01c6 0x2f5441781a8807f 0x1dc42a880650d8e 0x32c40580510022) (w 0xa2c1a3808b0556 0x824043814680a3 0x1a94074801b011e 0x6e1568b5d0386)) (q (w 0x1960e981c30d49 0x22c145801b00a1 0x10d404e401b868e 0x224145808b00a3) (w 0x1d2043c3470036 0xd1c044808b11b2 0x1dc400d8737059a 0x14c00885c3010e))) (q (q (w 0xd1c00d80890116 0x32c066807280a7 0x6c04480531016 0x4dc405401b868e) (w 0x22441680910162 0x14e00283470e6e 0x3ac06882490551 0x24dc0968a610122)) (q (w 0x12c21e8823009e 0x441a3828b00a6 0x1f1200dc0050036 0x1f12027c01b11a6) (w 0x232029c01b0316 0xc406d807f065a 0x3042e181f313c2 0x1943b8860f0086))))) (q (q (q (q (w 0xbf415488b90186 0x13ca039c01b0f8a 0x2c8c2d582c10832 0x40457b4075862a) (w 0x1d2003c60f000e 0x150429780070f52 0x301c1b085b10bb2 0x1cc02e80bf01be)) (q (w 0x67c0d2877104d6 0xaa40618ba100ca 0x183c17e80111172 0x1e145801b0f8a) (w 0x1ce4918bc501cd 0x1d600d84d30f89 0x22e4005840515ed 0x4433385df0b1e))) (q (q (w 0x1ca03fc60f05fa 0x8d4027800b0b1e 0x183c17e801100fe 0x1c029801b0f8a) (w 0x8d4073400b80ea 0x248c2ec8bc5009f 0x1ce30782fd0022 0x22f42b585091465)) (q (w 0x14c00f80730146 0x14dc03a8737000e 0x6c3e2860f0016 0x1a9406e807880eb) (w 0xb8403a886b00ca 0x6c3e282fd0016 0x2e45f884268017 0x26c05185b3117a)))) (q (q (q (w 0x21ac45c80730142 0x55c44e80650522 0x9ac1af83650ee2 0x14c003800b04c2) (w 0x1f1400882fd0c1e 0x2e040c540078036 0x154414882ab0186 0x1cdc00880071016)) (q (w 0x2e00d87c50126 0x2e00580651139 0x14e0038bd51015 0x9439b81370315) (w 0x1f1400580c500a6 0x44003880b0036 0x2c03887708017 0x1e003880b0022))) (q (q (w 0x31402980431471 0x62c00d87c5000e 0x7f2003c01b0f8a 0x8bc01880db044a) (w 0x6e056808c8017 0xc600385a30f3d 0x1fe2029c8230e6d 0x22c2018c031105a)) (q (w 0x183c018406580ee 0x1e7c00680528063 0x1f140028091000e 0x2a400540318062) (w 0xc5c3cf400b8042 0x20b2003c031000e 0x35c0f840218152 0x34007875e8063))))))) (q (q (q (q (q (q (w 0x1ae058806a80a7 0x6a02fc05f1471 0xb400d4071818a 0x1ce2cf8006805b) (w 0x167c00c40758032 0x1e62cc800680ef 0x354220814d011d 0x1e439d8075179a)) (q (w 0xe6006803880eb 0x1f2400680110f45 0xb3428b80c680ff 0x1c03f81b904d2) (w 0x1e403a87c900d6 0x1fc029876280ff 0x30c018405380ea 0x176402785da8063))) (q (q (w 0x208c01a404f978a 0x1d6029809100a6 0x1fe00c80911059 0x1d402980090006) (w 0x14c025873a80a7 0xe6004803900f2 0x25c006807d0069 0xe600480390022)) (q (w 0x1c03ac5a1012d 0x3f401f803680fb 0x14c021862d0882 0xde03e800700ee) (w 0xfe00c859b0029 0x166439d806d00a1 0x1f401b803f0086 0xfe0048053000e)))) (q (q (q (w 0x25c00680370069 0x1da006c009007e 0xde06580070382 0x32c54688c10061) (w 0xc02f80188063 0x3406580370062 0xe01f80530012 0x1fc006c5151335)) (q (w 0x1ac003854d04da 0x12aa018c0030072 0xf8c36786af05a6 0x5bc39d84311382) (w 0x9b42a6800d0032 0x1c018804b0b32 0xc01c806b00a6 0x35c1d940038012))) (q (q (w 0x19c001400d8186 0x2a4038807c8063 0xbf402740378006 0x1f4001806b0146) (w 0x1cec31585a88073 0xc403e801f0072 0x20b401b80030152 0x1c2cc80030152)) (q (w 0xde05485a88063 0x4447580210005 0x5243ba40038062 0xc6023801e8043) (w 0x279201cc07d00e6 0x2c4436283eb086a 0xc01c80070a9a 0x1f4007803906d6))))) (q (q (q (q (w 0xc00280090316 0x234c004403f80f2 0x1a12023c003000a 0x20404283230642) (w 0x18a418a853b013e 0x24e410181e5158a 0x1a2c023873b008a 0x1b44364885f0cba)) (q (w 0x941f180990d8a 0x242a6807d0072 0x9ac0dc8003000a 0x62c003803f0a2e) (w 0x1e400180050012 0x96015841e8007 0x57c461402b939a 0x14004403995ce))) (q (q (w 0x1c0088074800b 0x1e0ea80038006 0xa01fc5230005 0x135400140458982) (w 0x12e2748002808f 0xa027c4df0005 0x77c00140518396 0x17e28e800280a7)) (q (w 0xa033cb1f0005 0x22fc001407192c6 0x1d622b800280e7 0xa03bc1a10005) (w 0xa6c00140798a02 0x1fe2f6800280fb 0xa040c4bb0005 0x8c001405980b2)))) (q (q (q (w 0x600080028047 0xa042c97d0005 0x644001406980d2 0xf601e8002810f) (w 0xa044c22b0005 0xec001408b81ea 0xe00980028077 0x25a009c1b50445)) (q (w 0x4400480038006 0x23e03c8846811b 0xaaa049c0530561 0x47204ac2910186) (w 0x23b404b409986da 0x3404c409b811e 0x28e4039809500a6 0x16b403e80c5113a))) (q (q (w 0x18a006c0790b52 0x10e400880150a36 0x86400780790b5a 0x23c04d800d0032) (w 0x3603c85ad087a 0x1db423280a50065 0x23c05e87fd0e66 0x82019c097001a)) (q (w 0xcc2ce873b07a6 0x10e410c8097001a 0x1e42d685a90152 0x8603c85ad087a) (w 0xce3fe81370e65 0x3c135851b00bd 0xfec1b98077000e 0x256435486ad102e)))))) (q (q (q (q (q (w 0x1cec05a816d07c6 0x3401984610b36 0x10a421c808f0022 0x10f403c80210b5a) (w 0xf2010c0790b5a 0x1ea01ec0050162 0x6400a85510856 0x24046803d12d6)) (q (w 0x1e4047800d0042 0x62010c07f001b 0x8c0108009002e 0x1a2006c08f001a) (w 0x52c4fc401787de 0x9bc51183cf1442 0x161c13185530a8e 0x3641f18b11005e))) (q (q (w 0x1b1c374800d0ad6 0x3428786890d52 0xb0c14a81e68043 0xbe307808a8047) (w 0xac229803900e9 0xfac21a8847004a 0x34041802595a6 0x25c01788ec8057)) (q (w 0x4c325402f8056 0x2c44368865d0102 0x2145e2854100ba 0x183c06485d90bb6) (w 0x3405280970002 0xe604b859d149e 0x5dc01980810ed9 0xac04b80390b46)))) (q (q (q (w 0x25c2ce8103005e 0x2c015c0590316 0x2f1402e864a8017 0x406485db010a) (w 0xac05480710eea 0x4c03287fc805f 0x40c0da82cb0b46 0x2a404b8347105a)) (q (w 0x134017800b0056 0x2e01580a91046 0xa400e841b0045 0x16ac056807100aa) (w 0x4e006802b0152 0x4c0008b170e75 0x1340058823105a 0x2e01580a90b52))) (q (q (w 0x25436a80410125 0x166c1f0401380e6 0x1bc0628a3900e6 0x166c019401d8016) (w 0x170c005828b0112 0x340418025003a 0x2c0628012803b 0x1c1cc804a8027)) (q (w 0x1ab400783730d1a 0x2d402d826b07f6 0x4c31584611466 0x8401288170062) (w 0x15ac28783e30862 0x20c307873b0fb6 0x74005828b0112 0x18ac00f4021801a))))) (q (q (q (q (w 0x1cec009801f905a 0x7401085a9010e 0x182009c0590016 0x1424145808908ca) (w 0x314038802d006e 0x2c00980a90036 0x7400f873a803b 0xdc00d8087018a)) (q (w 0xcf4009800b0152 0x62c0058013015a 0x5c02784108017 0x10c06682af0bba) (w 0x12009c0cb0002 0x2c00440058016 0x44001c0030013 0x5e00382ac8023))) (q (q (w 0xb3400888d904a9 0x240368017001e 0x7ba00dc0030086 0x6c00ec1ad08b2) (w 0x10c0098017001e 0x2403683f50006 0xec02280488027 0x1c033803f002e)) (q (w 0x42003c0030012 0x3c166801305c6 0x24001806d000e 0x11c0938596802f) (w 0x2a742d4805100a6 0x1404880010006 0x1c00783f5003a 0x5c004800300da)))) (q (q (w 0x405585028003 0xc0098007001e 0x2362000c00900da 0x20bc26b85c50086) (w 0x1cec2a885750d8e 0x4136850f006a 0x3400880030012 0x1b7c34681ce8003)) (q (w 0x9b400c8551004e 0x3400480110002 0x15c01a40038016 0x52003c0090002) (w 0x2c00080070006 0x4002806a8003 0xb2 0x0))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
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
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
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
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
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
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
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
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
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
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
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
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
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
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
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
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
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
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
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
  intro h30 h36 h56 h58 h64 h91 h92 h100 h107 h122 h124
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u27 := (R u91 Z1341 91)
  have u37 := Z1871
  have u101 := Z1872
  have u43 := (R u107 Z2170 107)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u58 (R u57 Z2914 57) 58)
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u123 := (R u124 (R u121 (R u107 Z3028 107) 121) 124)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2478315 := ⟨⟨⟨⟨⟨⟨(R u1 Z16 1),Z4147,(R u1 Z16 1),(R u1 Z16 1)⟩,Z992,Z2152,(R Z3263 u123 123)⟩,⟨Z334,Z1220,Z2374,Z3620⟩,⟨Z571,Z1541,(R Z2642 u123 123),Z3904⟩,⟨Z795,Z1757,(R (R u56 Z2881 56) u64 64),Z4007⟩⟩,⟨⟨(R u65 Z64 65),Z1032,(R (R u107 Z2219 107) u123 123),Z3333⟩,⟨(R u65 Z422 65),Z1319,Z2435,Z3733⟩,⟨Z628,Z1568,(R u124 Z2682 124),Z3940⟩,⟨(R u65 Z843 65),(R u37 Z1880 37),(R u58 (R u57 Z2955 57) 58),Z4029⟩⟩,⟨⟨Z158,Z1115,(R u124 Z2265 124),Z3434⟩,⟨Z469,(R (R (R u91 Z1391 91) u92 92) u123 123),(R u121 Z2523 121),Z3803⟩,⟨Z699,(R u91 Z1597 91),Z2753,Z3961⟩,⟨Z891,(R u37 Z1915 37),Z3155,Z4070⟩⟩,⟨⟨Z290,Z1182,Z2342,Z3528⟩,⟨Z488,Z1497,(R Z2588 u122 122),Z3878⟩,⟨(R u71 Z748 71),(R Z1655 u92 92),Z2798,Z3983⟩,⟨Z911,(R u56 Z2025 56),Z3211,Z4102⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4153,(R u65 Z21 65),(R u65 Z21 65)⟩,Z999,Z2161,(R u124 Z3296 124)⟩,⟨(R u7 Z341 7),(R Z1232 u120 120),Z2378,Z3653⟩,⟨Z577,Z1545,Z2647,Z3920⟩,⟨Z800,(R Z1762 u100 100),(R (R u56 Z2885 56) u64 64),Z4012⟩⟩,⟨⟨(R u65 Z69 65),Z1058,Z2223,Z3372⟩,⟨Z436,(R (R Z1336 u92 92) u122 122),(R Z2459 u64 64),Z3759⟩,⟨Z644,Z1582,(R u37 Z2703 37),Z3945⟩,⟨(R u65 Z853 65),(R u101 Z1891 101),(R u124 (R (R (R Z3100 u92 92) u122 122) u123 123) 124),Z4052⟩⟩,⟨⟨Z181,Z1127,(R u101 Z2304 101),Z3443⟩,⟨Z476,Z1406,Z2537,Z3828⟩,⟨Z704,Z1611,(R u56 Z2764 56),Z3966⟩,⟨Z897,(R u101 Z1939 101),Z3187,Z4077⟩⟩,⟨⟨(R u7 Z315 7),Z1193,Z2356,Z3568⟩,⟨(R u91 Z522 91),Z1529,(R Z2593 u122 122),Z3882⟩,⟨Z764,(R u37 (R u1 Z1672 1) 37),(R u56 Z2808 56),Z3988⟩,⟨(R u91 Z945 91),(R (R Z2058 u100 100) u120 120),(R (R (R Z3234 u59 59) u61 61) u64 64),Z4120⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4161,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1006,(R Z2168 u122 122),Z3306⟩,⟨(R u71 Z366 71),(R u121 Z1271 121),Z2385,Z3660⟩,⟨(R Z596 u92 92),Z1550,(R u56 Z2654 56),Z3927⟩,⟨Z806,(R u36 Z1819 36),(R u121 Z2942 121),Z4019⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R Z1072 u69 69),(R u36 Z2241 36),Z3385⟩,⟨Z444,(R (R Z1340 u92 92) u122 122),Z2471,Z3763⟩,⟨(R Z675 u30 30),(R u91 Z1586 91),(R u101 Z2732 101),Z3950⟩,⟨Z865,(R u101 Z1898 101),(R u121 Z3136 121),Z4059⟩⟩,⟨⟨Z247,(R u71 Z1163 71),(R u101 Z2313 101),Z3491⟩,⟨Z480,(R (R (R Z1469 u25 25) u30 30) u61 61),Z2568,Z3832⟩,⟨(R u7 Z723 7),(R (R Z1630 u30 30) u64 64),(R u56 Z2768 56),Z3971⟩,⟨Z903,(R u37 (R u7 Z1973 7) 37),Z3199,Z4086⟩⟩,⟨⟨(R u71 Z321 71),Z1199,Z2365,Z3596⟩,⟨(R u91 Z531 91),Z1533,Z2621,Z3895⟩,⟨Z775,(R u101 (R u65 Z1704 65) 101),Z2817,Z3993⟩,⟨(R u91 Z952 91),(R u121 (R u107 Z2102 107) 121),Z3245,Z4129⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z1021 u92 92),(R u107 Z2200 107),Z3321⟩,⟨(R u1 Z398 1),(R u121 Z1279 121),(R u107 Z2414 107),Z3670⟩,⟨Z602,Z1556,(R u36 Z2663 36),Z3936⟩,⟨Z810,(R u36 Z1843 36),(R u58 (R u57 Z2951 57) 58),Z4024⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R Z1098 u30 30),(R u124 (R u107 Z2255 107) 124),Z3424⟩,⟨Z455,(R u91 Z1384 91),Z2485,Z3783⟩,⟨Z688,(R u91 Z1591 91),(R u101 Z2740 101),Z3955⟩,⟨Z877,(R u37 Z1906 37),(R u121 Z3143 121),Z4065⟩⟩,⟨⟨(R Z270 u5 5),(R u71 Z1171 71),Z2329,Z3512⟩,⟨Z484,Z1489,Z2579,Z3868⟩,⟨(R u71 Z740 71),Z1641,Z2786,Z3978⟩,⟨Z907,(R u101 (R u71 Z1999 71) 101),(R Z3206 u122 122),Z4094⟩⟩,⟨⟨(R u71 Z330 71),Z1209,Z2369,Z3616⟩,⟨Z567,Z1537,Z2630,Z3899⟩,⟨Z787,(R u36 Z1726 36),(R Z2856 u120 120),Z3999⟩,⟨Z966,(R u58 Z2136 58),(R Z3258 u123 123),Z4134⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z4148,(R u1 Z17 1),(R u1 Z17 1)⟩,Z993,Z2154,(R u124 Z3291 124)⟩,⟨(R u7 Z335 7),Z1222,Z2375,Z3644⟩,⟨Z572,Z1542,(R Z2644 u123 123),Z3908⟩,⟨Z796,Z1758,(R u56 Z2882 56),Z4008⟩⟩,⟨⟨(R u65 Z65 65),(R Z1046 u5 5),(R (R u107 Z2220 107) u123 123),Z3335⟩,⟨(R u65 Z424 65),Z1320,(R Z2456 u64 64),Z3746⟩,⟨Z631,Z1569,(R u124 Z2688 124),Z3941⟩,⟨(R u65 Z845 65),(R u37 (R Z1888 u5 5) 37),(R u58 (R u57 Z2956 57) 58),Z4032⟩⟩,⟨⟨(R u36 Z159 36),Z1124,(R u124 Z2268 124),Z3436⟩,⟨Z470,(R (R (R u91 Z1392 91) u92 92) u123 123),(R u121 Z2525 121),Z3823⟩,⟨Z701,(R u91 Z1598 91),(R u56 Z2754 56),Z3962⟩,⟨Z892,(R u101 Z1936 101),Z3158,Z4072⟩⟩,⟨⟨Z293,(R u56 Z1186 56),Z2344,Z3534⟩,⟨Z491,Z1498,(R Z2589 u122 122),Z3879⟩,⟨(R u71 Z749 71),(R Z1657 u92 92),Z2799,Z3984⟩,⟨Z913,(R u56 (R u36 Z2028 36) 56),Z3231,Z4114⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4156,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1000,(R Z2164 u122 122),(R u124 Z3297 124)⟩,⟨(R u7 Z344 7),(R u121 (R u91 Z1265 91) 121),Z2379,Z3654⟩,⟨Z579,Z1546,(R u56 Z2648 56),Z3921⟩,⟨Z801,Z1765,(R u121 Z2939 121),Z4015⟩⟩,⟨⟨(R u65 Z70 65),Z1060,(R u36 Z2234 36),Z3373⟩,⟨Z440,(R (R Z1337 u92 92) u122 122),(R Z2460 u64 64),Z3760⟩,⟨(R Z647 u69 69),Z1583,(R u37 Z2710 37),Z3946⟩,⟨(R u65 Z856 65),(R u101 Z1892 101),(R u124 (R (R (R Z3101 u92 92) u122 122) u123 123) 124),Z4055⟩⟩,⟨⟨Z184,Z1128,(R u101 Z2307 101),Z3446⟩,⟨Z477,Z1408,Z2541,Z3829⟩,⟨(R u7 Z713 7),(R Z1627 u30 30),(R u56 Z2765 56),Z3967⟩,⟨Z899,(R u101 Z1941 101),Z3188,Z4078⟩⟩,⟨⟨(R u7 Z316 7),(R u56 Z1195 56),Z2358,Z3589⟩,⟨(R u91 Z525 91),Z1530,Z2594,Z3884⟩,⟨Z770,(R u101 (R u65 Z1692 65) 101),(R u56 Z2811 56),Z3989⟩,⟨Z947,(R u121 (R u107 Z2093 107) 121),(R (R Z3236 u59 59) u64 64),Z4121⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4167,(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z1017 u92 92),(R Z2169 u122 122),(R u124 Z3309 124)⟩,⟨(R u71 Z368 71),(R u121 (R u91 Z1274 91) 121),Z2392,Z3663⟩,⟨(R Z597 u92 92),Z1551,(R u36 Z2657 36),Z3928⟩,⟨Z807,(R u36 Z1831 36),(R u121 Z2943 121),Z4020⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R Z1075 u69 69),(R u107 Z2250 107),Z3386⟩,⟨Z452,(R u91 Z1378 91),Z2474,Z3764⟩,⟨(R Z678 u30 30),Z1588,(R u101 Z2734 101),Z3951⟩,⟨Z871,(R u101 Z1899 101),(R u121 Z3137 121),Z4060⟩⟩,⟨⟨Z261,(R u71 Z1165 71),(R u101 Z2316 101),Z3501⟩,⟨Z481,(R (R (R Z1470 u25 25) u30 30) u61 61),Z2570,Z3854⟩,⟨(R u71 Z733 71),(R Z1631 u64 64),(R u56 Z2769 56),Z3973⟩,⟨Z904,(R u37 (R u7 Z1974 7) 37),Z3200,Z4090⟩⟩,⟨⟨(R u71 Z322 71),(R u56 Z1200 56),Z2366,Z3613⟩,⟨(R u107 (R u91 Z535 91) 107),Z1534,Z2623,Z3896⟩,⟨Z776,Z1712,Z2824,Z3994⟩,⟨(R u91 Z954 91),(R u121 (R u107 Z2106 107) 121),Z3246,Z4130⟩⟩⟩,⟨⟨⟨Z35,(R Z1022 u92 92),(R u107 Z2203 107),Z3324⟩,⟨(R u65 Z415 65),(R u121 Z1280 121),(R u107 Z2415 107),Z3707⟩,⟨Z609,Z1557,(R u56 (R u36 Z2666 36) 56),Z3937⟩,⟨(R u1 Z814 1),(R u36 Z1844 36),(R u58 (R u57 Z2952 57) 58),Z4025⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R Z1102 u30 30),(R u107 Z2256 107),Z3427⟩,⟨Z456,(R (R u91 Z1388 91) u92 92),Z2487,Z3784⟩,⟨Z690,(R u91 Z1592 91),(R u101 Z2742 101),Z3958⟩,⟨Z879,(R u37 Z1907 37),(R u121 Z3144 121),Z4066⟩⟩,⟨⟨Z285,(R u71 Z1172 71),Z2330,Z3514⟩,⟨Z485,Z1494,Z2580,Z3874⟩,⟨(R u71 Z742 71),Z1642,Z2788,Z3979⟩,⟨Z908,(R u101 (R u71 Z2000 71) 101),(R Z3207 u122 122),Z4099⟩⟩,⟨⟨(R u71 Z331 71),Z1210,Z2371,Z3617⟩,⟨Z568,Z1538,Z2632,Z3900⟩,⟨Z788,(R u36 Z1728 36),(R Z2857 u120 120),Z4001⟩,⟨Z970,(R Z2139 u41 41),(R Z3259 u123 123),Z4135⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4151,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z995,Z2156,Z3293⟩,⟨(R u7 Z338 7),Z1225,Z2376,Z3651⟩,⟨Z574,Z1543,(R Z2645 u123 123),Z3910⟩,⟨Z798,(R Z1760 u100 100),(R (R u56 Z2883 56) u64 64),Z4010⟩⟩,⟨⟨(R u65 Z67 65),Z1051,(R (R u107 Z2221 107) u123 123),Z3337⟩,⟨(R u65 Z428 65),Z1322,Z2457,Z3756⟩,⟨Z632,(R u91 Z1580 91),(R (R Z2696 u100 100) u120 120),Z3942⟩,⟨(R u65 Z847 65),(R u101 Z1889 101),(R u124 Z3095 124),Z4033⟩⟩,⟨⟨(R u36 Z161 36),Z1125,(R u37 Z2278 37),Z3437⟩,⟨Z472,(R (R u91 Z1393 91) u123 123),(R u121 Z2529 121),Z3826⟩,⟨Z702,Z1603,(R u56 Z2755 56),Z3964⟩,⟨Z894,(R u101 Z1937 101),(R (R (R Z3182 u30 30) u61 61) u64 64),Z4073⟩⟩,⟨⟨(R Z296 u69 69),Z1187,Z2345,Z3564⟩,⟨Z493,Z1499,(R Z2591 u122 122),Z3880⟩,⟨(R u71 Z751 71),(R Z1658 u92 92),(R Z2802 u120 120),Z3985⟩,⟨Z917,(R u36 Z2029 36),(R (R (R Z3232 u59 59) u61 61) u64 64),Z4115⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4157,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1002,(R Z2166 u122 122),(R u124 Z3302 124)⟩,⟨(R u71 Z362 71),(R u121 Z1268 121),Z2381,Z3656⟩,⟨(R Z593 u92 92),Z1547,(R u36 Z2650 36),Z3922⟩,⟨Z802,(R Z1791 u43 43),(R u121 Z2940 121),Z4016⟩⟩,⟨⟨(R u65 Z71 65),Z1064,Z2236,Z3382⟩,⟨Z441,(R (R Z1338 u92 92) u122 122),(R Z2461 u64 64),Z3761⟩,⟨(R Z651 u69 69),(R u91 Z1584 91),(R (R Z2722 u49 49) u61 61),Z3947⟩,⟨Z859,(R u101 Z1895 101),(R u124 (R (R (R Z3102 u92 92) u122 122) u123 123) 124),Z4056⟩⟩,⟨⟨(R Z189 u100 100),(R u71 Z1158 71),(R u101 Z2310 101),Z3452⟩,⟨Z478,Z1411,Z2560,Z3830⟩,⟨(R u7 Z716 7),(R (R Z1628 u30 30) u64 64),(R u56 Z2766 56),Z3969⟩,⟨Z901,(R u37 (R u7 Z1962 7) 37),Z3193,Z4084⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R u56 Z1197 56),Z2361,Z3591⟩,⟨(R u107 Z526 107),Z1531,(R (R Z2615 u49 49) u59 59),Z3885⟩,⟨Z771,(R u101 (R u65 Z1698 65) 101),(R u56 Z2813 56),Z3990⟩,⟨(R u91 Z948 91),(R u121 Z2096 121),Z3240,Z4123⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z1018 u92 92),(R u107 Z2197 107),(R Z3314 u120 120)⟩,⟨(R u71 Z369 71),(R u121 (R u91 Z1276 91) 121),(R u107 Z2409 107),Z3665⟩,⟨(R Z598 u92 92),Z1553,(R u56 (R u36 Z2659 36) 56),Z3930⟩,⟨Z808,(R u36 Z1839 36),(R u121 Z2944 121),Z4021⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),Z1076,(R u124 (R u107 Z2252 107) 124),Z3388⟩,⟨Z453,(R u91 Z1379 91),Z2482,Z3776⟩,⟨Z682,Z1589,(R u101 Z2736 101),Z3953⟩,⟨Z875,(R u101 Z1901 101),(R u121 Z3138 121),Z4063⟩⟩,⟨⟨Z267,(R u71 Z1167 71),(R u101 Z2317 101),Z3509⟩,⟨Z482,(R (R Z1473 u25 25) u61 61),Z2571,Z3861⟩,⟨(R u71 Z736 71),(R (R Z1632 u30 30) u64 64),Z2772,Z3974⟩,⟨Z905,(R u101 (R u71 Z1988 71) 101),Z3204,Z4091⟩⟩,⟨⟨(R u71 Z327 71),(R u56 Z1201 56),Z2367,Z3614⟩,⟨(R u107 (R u91 Z538 91) 107),Z1535,Z2624,Z3897⟩,⟨Z777,(R u36 Z1723 36),Z2850,Z3997⟩,⟨(R u91 Z958 91),Z2117,Z3247,Z4131⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z1023,(R u107 Z2205 107),Z3327⟩,⟨(R u65 Z418 65),Z1288,(R u107 Z2420 107),Z3708⟩,⟨(R Z621 u5 5),Z1562,(R u124 Z2675 124),Z3938⟩,⟨(R u1 Z817 1),(R u37 Z1873 37),(R u58 (R u57 Z2953 57) 58),Z4027⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z1103,(R u124 (R u107 Z2259 107) 124),Z3430⟩,⟨Z459,(R (R (R u91 Z1389 91) u92 92) u123 123),(R u121 Z2516 121),Z3789⟩,⟨Z691,Z1594,(R u101 Z2746 101),Z3959⟩,⟨Z882,(R u37 Z1909 37),(R u121 Z3149 121),Z4068⟩⟩,⟨⟨Z287,(R u71 Z1174 71),Z2340,Z3515⟩,⟨Z486,Z1495,Z2583,Z3875⟩,⟨(R u71 Z745 71),(R Z1653 u92 92),Z2796,Z3980⟩,⟨Z909,Z2011,(R Z3209 u122 122),Z4100⟩⟩,⟨⟨(R u71 Z332 71),Z1213,Z2372,Z3618⟩,⟨Z569,Z1539,Z2636,Z3902⟩,⟨Z790,Z1755,(R u56 Z2869 56),Z4002⟩,⟨Z981,Z2144,(R Z3260 u123 123),Z4138⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4152,(R u65 Z19 65),(R u65 Z19 65)⟩,Z996,Z2158,Z3294⟩,⟨(R u7 Z340 7),(R Z1231 u120 120),Z2377,Z3652⟩,⟨Z576,Z1544,(R Z2646 u123 123),Z3914⟩,⟨Z799,(R Z1761 u100 100),(R (R u56 Z2884 56) u64 64),Z4011⟩⟩,⟨⟨(R u65 Z68 65),Z1054,(R (R u107 Z2222 107) u123 123),Z3339⟩,⟨(R u65 Z430 65),Z1331,(R Z2458 u64 64),Z3758⟩,⟨Z635,Z1581,Z2700,Z3944⟩,⟨(R u65 Z849 65),(R u101 Z1890 101),(R u124 (R (R Z3099 u122 122) u123 123) 124),Z4050⟩⟩,⟨⟨Z179,Z1126,(R (R Z2299 u41 41) u61 61),Z3439⟩,⟨Z473,Z1405,(R u121 Z2532 121),Z3827⟩,⟨Z703,Z1606,(R u56 Z2757 56),Z3965⟩,⟨Z895,(R u101 Z1938 101),Z3186,Z4074⟩⟩,⟨⟨(R u7 Z306 7),(R u56 Z1191 56),Z2354,Z3566⟩,⟨(R (R Z519 u27 27) u43 43),Z1527,(R Z2592 u122 122),Z3881⟩,⟨Z758,(R u37 (R u1 Z1666 1) 37),Z2806,Z3986⟩,⟨(R Z943 u27 27),(R u56 Z2031 56),(R (R (R Z3233 u59 59) u61 61) u64 64),Z4119⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4160,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1003,(R Z2167 u122 122),(R u124 Z3303 124)⟩,⟨(R u71 Z365 71),(R u121 Z1270 121),Z2382,Z3658⟩,⟨(R Z595 u92 92),Z1548,(R u56 (R u36 Z2653 36) 56),Z3926⟩,⟨Z804,(R Z1814 u100 100),(R u121 Z2941 121),Z4018⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),Z1067,(R u36 Z2238 36),Z3384⟩,⟨Z443,(R Z1339 u122 122),Z2464,Z3762⟩,⟨Z652,(R u91 Z1585 91),(R u101 Z2729 101),Z3949⟩,⟨Z864,(R u101 Z1896 101),(R u121 Z3132 121),Z4058⟩⟩,⟨⟨(R Z190 u100 100),(R u71 Z1161 71),(R u101 Z2311 101),Z3458⟩,⟨Z479,Z1447,(R Z2564 u49 49),Z3831⟩,⟨(R u7 Z719 7),(R (R Z1629 u30 30) u64 64),(R u56 Z2767 56),Z3970⟩,⟨Z902,(R u37 (R u7 Z1971 7) 37),Z3198,Z4085⟩⟩,⟨⟨(R u71 Z320 71),(R u56 Z1198 56),Z2362,Z3595⟩,⟨(R u107 (R u91 Z529 91) 107),Z1532,(R (R Z2616 u49 49) u59 59),Z3886⟩,⟨Z774,(R u101 (R u65 Z1703 65) 101),(R u56 Z2815 56),Z3992⟩,⟨Z950,(R u121 Z2100 121),Z3241,Z4128⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z1020 u92 92),(R u107 Z2198 107),Z3319⟩,⟨Z386,(R u121 (R u91 Z1277 91) 121),Z2411,Z3666⟩,⟨Z599,Z1555,(R u56 Z2660 56),Z3935⟩,⟨Z809,(R u36 Z1842 36),(R (R (R u121 Z2945 121) u122 122) u123 123),Z4023⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R Z1097 u30 30),(R u107 Z2253 107),Z3390⟩,⟨Z454,(R u91 Z1381 91),Z2484,Z3780⟩,⟨Z685,(R u91 Z1590 91),(R u101 Z2738 101),Z3954⟩,⟨Z876,(R u101 (R Z1904 u69 69) 101),(R u121 Z3142 121),Z4064⟩⟩,⟨⟨(R Z269 u5 5),(R u71 Z1169 71),Z2325,Z3510⟩,⟨Z483,Z1475,Z2577,Z3866⟩,⟨(R u71 Z739 71),Z1636,Z2784,Z3975⟩,⟨Z906,(R u101 (R u71 Z1997 71) 101),(R Z3205 u122 122),Z4092⟩⟩,⟨⟨(R u71 Z328 71),(R u56 Z1202 56),Z2368,Z3615⟩,⟨Z546,Z1536,Z2627,Z3898⟩,⟨Z778,(R u36 Z1724 36),(R Z2855 u120 120),Z3998⟩,⟨(R u91 Z961 91),Z2135,Z3257,Z4133⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1025,(R (R u107 Z2217 107) u123 123),Z3328⟩,⟨(R u65 Z421 65),(R (R Z1309 u25 25) u30 30),Z2432,Z3712⟩,⟨Z626,Z1563,Z2677,Z3939⟩,⟨(R u65 Z840 65),(R u37 Z1879 37),(R u58 (R u57 Z2954 57) 58),Z4028⟩⟩,⟨⟨(R u36 Z156 36),Z1112,(R u124 Z2261 124),Z3433⟩,⟨Z467,(R (R (R u91 Z1390 91) u92 92) u123 123),(R u121 Z2519 121),Z3792⟩,⟨Z694,Z1595,Z2748,Z3960⟩,⟨Z890,(R u37 Z1912 37),(R u121 Z3150 121),Z4069⟩⟩,⟨⟨Z289,(R u71 Z1175 71),Z2341,Z3524⟩,⟨Z487,Z1496,Z2586,Z3877⟩,⟨(R u71 Z746 71),(R Z1654 u92 92),Z2797,Z3981⟩,⟨Z910,(R u36 Z2022 36),(R Z3210 u122 122),Z4101⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z1219,Z2373,Z3619⟩,⟨Z570,Z1540,(R Z2641 u123 123),Z3903⟩,⟨Z794,Z1756,(R (R u56 Z2880 56) u64 64),Z4004⟩,⟨Z991,Z2150,(R Z3262 u123 123),Z4139⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
