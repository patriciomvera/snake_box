import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1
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
private def s2021784 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 131955623329876) (lf 57349) (lf 57349)) (lf 8560118009301034123400) (lf 16846135515) (lf 3309863)) (node (lf 647185) (lf 170427993604118) (lf 131407277777095) (lf 3490145)) (node (lf 6715326495144419672198) (lf 55530236715013) (lf 1957999) (lf 16107233392)) (node (lf 123156108132496) (lf 53331750395977) (lf 16846250171) (lf 136351656640566))) (node (node (node (lf 872488965) (lf 16643981412) (lf 872488965) (lf 872488965)) (lf 11879702695) (lf 139103322218715) (lf 3359031)) (node (lf 10805715081) (lf 136901614280873) (lf 62129454243881) (lf 3285391)) (node (lf 101715631349897) (lf 44535120453641) (lf 13577312604388730732592) (lf 123155503644696)) (node (lf 2751766533) (lf 14698586323) (lf 7449862207) (lf 13423370312))) (node (node (lf 1122439) (lf 7583703081) (lf 1008928926708908190) (lf 3547567)) (node (lf 3556974613) (lf 12685099188) (lf 132506789404873) (lf 3187075)) (node (lf 6241296397) (lf 1044949476249731208) (lf 2056371) (lf 123156577386536)) (node (lf 88859811084653856798556166) (lf 52232775720983) (lf 3318163) (lf 16912449603))) (node (node (lf 92919001325701) (lf 169328347742228) (lf 1153045214564843680) (lf 3375445)) (node (lf 30238247673875) (lf 105015911309471) (lf 15906726059) (lf 12214255623)) (node (lf 1318945) (lf 5436448781) (lf 16712130775) (lf 12080414772)) (node (lf 89464347790445215167578120) (lf 53332287348761) (lf 3277079) (lf 15033172047)))) (node (node (node (node (lf 9518817198302440767492) (lf 14362116182) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 3959775267) (lf 14967070875) (lf 3457321)) (node (lf 1695889) (lf 9076653869361651925158) (lf 9076870068535266394278) (lf 3391845)) (node (lf 1253401) (lf 918844288368394372) (lf 7449960551) (lf 16912539772)) (node (lf 11208532131) (lf 62128917192777) (lf 208915598770268) (lf 109963645616186))) (node (node (node (lf 4630618117) (lf 138553901154406) (lf 4630618117) (lf 4630618117)) (lf 16040452267) (lf 139103322218701) (lf 3506487)) (node (lf 14027071633) (lf 1116994424628641944) (lf 66528037642341) (lf 3457393)) (node (lf 828750302635278472) (lf 99135754527523827993837576) (lf 141303419347121) (lf 136349643374616)) (node (lf 6778429477) (lf 8043744303020015894674) (lf 210014103650366) (lf 14362001475))) (node (node (lf 1122313) (lf 97318457376912) (lf 53332690018385) (lf 3424585)) (node (lf 46732801155093) (lf 4228341815) (lf 128108608430249) (lf 3359103)) (node (lf 1279072873855746060) (lf 1679555) (lf 1024121) (lf 136350717116456)) (node (lf 100617059377319) (lf 12617996333166656798742) (lf 3482023) (lf 116561655005256))) (node (node (lf 110512261177481) (lf 103916265447589) (lf 15772442787) (lf 3424599)) (node (lf 47832447000599) (lf 21475344416) (lf 1941613) (lf 13422878792)) (node (lf 6509830169) (lf 14832738501) (lf 16577650871) (lf 138550545711156)) (node (lf 97318121824421) (lf 53332287332425) (lf 3424537) (lf 15435874383)))) (node (node (node (node (lf 1597573) (lf 138552827412566) (lf 1597573) (lf 1597573)) (lf 128655344124075) (lf 53332555817045) (lf 3309867)) (node (lf 1695903) (lf 9076653868811560468630) (lf 9076870067985174806694) (lf 3359079)) (node (lf 10330573011789929414664) (lf 98530627489893313900199942) (lf 132507192090855) (lf 102264782405656)) (node (lf 15235080355) (lf 101553310987325458780586000) (lf 141304224653501) (lf 117660227125306))) (node (node (lf 13221568645) (lf 401455) (lf 53332690034775) (lf 3440955)) (node (lf 1812127763) (lf 172627486793754) (lf 66527500738601) (lf 3178869)) (node (lf 3959644179) (lf 110514274869385) (lf 9445818464107209818288) (lf 102265856147496)) (node (lf 98967120789636) (lf 121510330785941) (lf 141303956250849) (lf 819267))) (node (node (lf 22541666164741) (lf 12148170915) (lf 12986944727638820388896) (lf 3195211)) (node (lf 99516071190661) (lf 516127) (lf 136904835670185) (lf 3473791)) (node (lf 12819112095) (lf 1925327) (lf 1024101) (lf 12080144436)) (node (lf 127005875364007) (lf 1108003719927611542) (lf 3326217) (lf 126457259802696))) (node (node (lf 7379454313395251101828) (lf 846777897163571348) (lf 1892455) (lf 3359067)) (node (lf 84023517546408279781031942) (lf 565315) (lf 7584194661) (lf 14362001415)) (node (lf 2214797329) (lf 647239) (lf 140754200477928) (lf 109963377180726)) (node (lf 101716705222821) (lf 66526963769417) (lf 3195163) (lf 16643981391)))) (node (node (node (node (lf 1597587) (lf 136354475212896) (lf 1597587) (lf 1597587)) (lf 1351139265060569100) (lf 6510321741) (lf 3375413)) (node (lf 2214731785) (lf 101717107875993) (lf 57731273498697) (lf 3539303)) (node (lf 84122774184073) (lf 7896134315035445444742) (lf 1974385) (lf 10201194520)) (node (lf 2751766563) (lf 132505178546321) (lf 1153060609606910140) (lf 131953878499386))) (node (node (lf 73735) (lf 7583703081) (lf 6510338079) (lf 3440961)) (node (lf 7748434236364146507923) (lf 9224227824150620029082) (lf 62129453998121) (lf 3449251)) (node (lf 120409073868947) (lf 936859236700815496) (lf 2023651) (lf 11274936360)) (node (lf 56628540153895) (lf 117112082825364) (lf 3195139) (lf 16107044931))) (node (node (lf 40134926082057) (lf 12282388627) (lf 141302345375905) (lf 3342667)) (node (lf 810731505810817156) (lf 4228341791) (lf 1925227) (lf 10201653272)) (node (lf 14966579355) (lf 1053962173398220994) (lf 827445) (lf 13893009460)) (node (lf 1384489) (lf 66526426882133) (lf 3260687) (lf 14227767375))) (node (node (lf 630797) (lf 1499191) (lf 1612349146718330918) (lf 3375457)) (node (lf 118208171548823) (lf 1728707) (lf 139104396091627) (lf 819207)) (node (lf 123705863954585) (lf 1695943) (lf 140754200363192) (lf 123157516910646)) (node (lf 6789194545579406164104) (lf 6376104027) (lf 3473693) (lf 117661971955796))))) (node (node (node (node (node (lf 155653) (lf 136353669906516) (lf 155653) (lf 155653)) (lf 8560118009301034107016) (lf 14832853147) (lf 3326247)) (node (lf 9961593105864873607174) (lf 1396149973036613654) (lf 131407277777063) (lf 3514795)) (node (lf 7895918115861830975622) (lf 97926090784102505085681668) (lf 7584211051) (lf 16643981319)) (node (lf 123156108083344) (lf 62127843418185) (lf 16846119099) (lf 138550679928886))) (node (node (node (lf 1409359877) (lf 16912449636) (lf 1409359877) (lf 1409359877)) (lf 16040468655) (lf 139103053766869) (lf 3408183)) (node (lf 11879456905) (lf 136901614280857) (lf 66527500755017) (lf 3342703)) (node (lf 720660063086346376) (lf 44535120437257) (lf 141303419363565) (lf 10201366552)) (node (lf 6778331173) (lf 14295916691) (lf 25636487262) (lf 1695939))) (node (node (lf 1237127) (lf 7583703057) (lf 1004422578034032798) (lf 3178821)) (node (lf 5704458261) (lf 16912982202) (lf 132506789404841) (lf 3219847)) (node (lf 1279039888104259596) (lf 876635) (lf 1859795) (lf 11275108392)) (node (lf 88859811120685952352403462) (lf 1540282755513507910) (lf 3350935) (lf 16913031292))) (node (node (lf 110511187370117) (lf 103916265447603) (lf 1153045214430625952) (lf 3391829)) (node (lf 47830433718291) (lf 105015844126878) (lf 16040943787) (lf 12214919222)) (node (lf 2214846489) (lf 7315628109) (lf 16712130743) (lf 126455917625396)) (node (lf 10920940888539839889416) (lf 66526426882121) (lf 3326231) (lf 15034081376)))) (node (node (node (node (lf 1106053) (lf 126458199326806) (lf 1106053) (lf 1106053)) (lf 7181131819) (lf 14698569883) (lf 3506473)) (node (lf 1302663) (lf 9076653869361651925142) (lf 8781695141208057757862) (lf 3424613)) (node (lf 48929945346057) (lf 954875284410613892) (lf 7449960495) (lf 92369177608216)) (node (lf 11476967587) (lf 53331750363153) (lf 141304224768221) (lf 12482895930))) (node (node (node (lf 2483200005) (lf 136355548954736) (lf 2483200005) (lf 2483200005)) (lf 12819226791) (lf 139103053717709) (lf 3522871)) (node (lf 14027202705) (lf 1531963) (lf 62129454227529) (lf 3482023)) (node (lf 828750302635262088) (lf 99135754527527676485877768) (lf 141303419117745) (lf 138548666662936)) (node (lf 99517145063587) (lf 1744981) (lf 141304224751857) (lf 14362894422))) (node (node (lf 13745036271621) (lf 131953275027600) (lf 12986944728738600517664) (lf 3457353)) (node (lf 99516071190675) (lf 516155) (lf 136905372803273) (lf 3383707)) (node (lf 6375596059) (lf 1794253) (lf 991333) (lf 138549740404776)) (node (lf 127005875314855) (lf 1108007568553951430) (lf 3514795) (lf 117661166649416))) (node (node (lf 110512261243017) (lf 103916265447573) (lf 1053968771877191842) (lf 3473751)) (node (lf 47832447049751) (lf 175926021586976) (lf 62129722712165) (lf 1695879)) (node (lf 270353) (lf 15906480325) (lf 2039929) (lf 102266795671606)) (node (lf 101716168335525) (lf 66526963769429) (lf 3473689) (lf 15436734566)))) (node (node (node (node (lf 1204359) (lf 15033204832) (lf 1204359) (lf 1204359)) (lf 3288637453) (lf 6510321755) (lf 3391789)) (node (lf 1695919) (lf 101717107974313) (lf 1908841) (lf 3424615)) (node (lf 10330573015638421454856) (lf 98531217785703672605851654) (lf 132507192058031) (lf 10201096216)) (node (lf 15235113123) (lf 101553901283135817486237712) (lf 141304224522429) (lf 123157785346106))) (node (node (lf 11074183301) (lf 3288719401) (lf 6510338139) (lf 3350935)) (node (lf 10134659219) (lf 105016045559979) (lf 57731139051561) (lf 3252619)) (node (lf 6107389979) (lf 128106595147913) (lf 9445818464106941382832) (lf 11274838056)) (node (lf 1368103) (lf 121510330671253) (lf 141304157569248) (lf 1597540))) (node (node (lf 40133852209157) (lf 12148170899) (lf 141302345490653) (lf 3244363)) (node (lf 117108257235077) (lf 34638576148511) (lf 1080992019110232232) (lf 3506559)) (node (lf 14966595743) (lf 1794243) (lf 1024085) (lf 13087703092)) (node (lf 6715398561535624495238) (lf 1108007568553853078) (lf 3162383) (lf 131954818023496))) (node (node (lf 1155085) (lf 828761849185206420) (lf 61029942616103) (lf 3178845)) (node (lf 100615582834835) (lf 581699) (lf 8389533805) (lf 14362402902)) (node (lf 53328528744465) (lf 778319) (lf 1153058410315186360) (lf 13893025846)) (node (lf 101716168319113) (lf 53332287234073) (lf 3277083) (lf 16644694136)))) (node (node (node (node (lf 1597603) (lf 138553498501216) (lf 1597603) (lf 1597603)) (lf 1433647) (lf 8389402717) (lf 3391797)) (node (lf 3288473609) (lf 136901614297257) (lf 57731273498665) (lf 3211625)) (node (lf 88520954929289) (lf 8486430125394151096454) (lf 13577312605488510992464) (lf 13892780056)) (node (lf 29139809902627) (lf 8855378520966094717072) (lf 1153060609606779068) (lf 136351925076026))) (node (node (lf 188423) (lf 401425) (lf 6376054815) (lf 3473729)) (node (lf 1220629) (lf 9224218816401005428890) (lf 66527500509225) (lf 3473785)) (node (lf 102265185853586) (lf 8560226109437932765320) (lf 2023635) (lf 13892911144)) (node (lf 56628540137507) (lf 990909030104334484) (lf 3219847) (lf 16107724912))) (node (node (lf 79791760533807327459983364) (lf 12550824099) (lf 1153045214564942032) (lf 3178833)) (node (lf 954846693886673028) (lf 4228309039) (lf 7315742763) (lf 11275395112)) (node (lf 12819095703) (lf 1679437) (lf 696373) (lf 116560312827956)) (node (lf 57727649128487) (lf 48934106603545) (lf 3457297) (lf 14228774996))) (node (node (lf 13691363460) (lf 34638307581975) (lf 1612345848116068390) (lf 3408225)) (node (lf 118209782161559) (lf 1859779) (lf 139104396091597) (lf 1106020)) (node (lf 123705863905425) (lf 1827023) (lf 16980599019) (lf 12214632502)) (node (lf 8560118009301034123428) (lf 6241869851) (lf 3211559) (lf 123159530176596))))) (node (node (node (node (node (lf 286725) (lf 138552693194836) (lf 286725) (lf 286725)) (lf 1400875) (lf 14967070931) (lf 3375401)) (node (lf 1302673) (lf 101717107859607) (lf 128108608413863) (lf 3539297)) (node (lf 7896026205551489900678) (lf 117111747322053) (lf 7584211047) (lf 16644104312)) (node (lf 1335331) (lf 62128917192781) (lf 2072701) (lf 12482797626))) (node (node (node (lf 2483101701) (lf 131956831289446) (lf 2483101701) (lf 2483101701)) (lf 11745452199) (lf 123709890928845) (lf 3424567)) (node (lf 14026940553) (lf 136901614182553) (lf 66527500754985) (lf 3375473)) (node (lf 828750302635278484) (lf 57729796874249) (lf 141303419347177) (lf 126454038577176)) (node (lf 55528894308389) (lf 14698602707) (lf 25636487230) (lf 14227767363))) (node (node (lf 1368199) (lf 132503030849705) (lf 1843297) (lf 3227975)) (node (lf 29138736029701) (lf 16912982196) (lf 136904835915977) (lf 3391869)) (node (lf 1279072873855795220) (lf 12175328519692063703106) (lf 1728691) (lf 126455112319016)) (node (lf 100616656707747) (lf 1540282755513507862) (lf 3416479) (lf 13422420040))) (node (node (lf 92919001391241) (lf 101716973740181) (lf 15772475619) (lf 3424597)) (node (lf 30238650343447) (lf 175926021586976) (lf 15772442795) (lf 12483354682)) (node (lf 6509830175) (lf 14027432133) (lf 16577781975) (lf 131953475846196)) (node (lf 10920940892388331929608) (lf 48934106505241) (lf 3375385) (lf 819279)))) (node (node (node (node (lf 1204357) (lf 131955757547606) (lf 1204357) (lf 1204357)) (lf 10994736881380318601250) (lf 9224371956933029675162) (lf 3522857)) (node (lf 1433735) (lf 9076626847213796245654) (lf 9076843046387410583718) (lf 3506533)) (node (lf 10330320810210796666888) (lf 1630279) (lf 7449927727) (lf 98966247473176)) (node (lf 15235063971) (lf 62127843385361) (lf 141304224768189) (lf 13893058618))) (node (node (node (lf 10000343173) (lf 138554572243056) (lf 10000343173) (lf 10000343173)) (lf 16040583343) (lf 1135030266232520908) (lf 3359035)) (node (lf 7674638256168252833928) (lf 34638576050203) (lf 62129454227497) (lf 3506545)) (node (lf 1269787) (lf 99135754527527676485861384) (lf 9445818464107210014928) (lf 98967321215016)) (node (lf 99517145063557) (lf 51132995510293) (lf 141304224751841) (lf 15033172035))) (node (node (lf 22541129293829) (lf 12282405043) (lf 12986944728738600452128) (lf 3490121)) (node (lf 117108257235091) (lf 516151) (lf 136905372803241) (lf 3408255)) (node (lf 6375596055) (lf 1925325) (lf 991317) (lf 100067638165556)) (node (lf 100617059360931) (lf 999917328870719638) (lf 3547567) (lf 123158724870216))) (node (node (lf 6198790635083801870468) (lf 103915996881045) (lf 59930162274341) (lf 3490135)) (node (lf 84022336846697872777953286) (lf 175926021586976) (lf 68727060930661) (lf 14227767303)) (node (lf 6509830161) (lf 15906611405) (lf 206716307046488) (lf 12214362166)) (node (lf 128104447402149) (lf 53332287332377) (lf 3490073) (lf 16107044943)))) (node (node (node (node (lf 1335431) (lf 126458870415456) (lf 1335431) (lf 1335431)) (lf 1351106279309082636) (lf 53332555767885) (lf 3440941)) (node (lf 927837191354318982) (lf 101717107974297) (lf 62129454243941) (lf 3457383)) (node (lf 10330573015638421438472) (lf 98531217821735768159698950) (lf 1080995317913600174) (lf 13087473688)) (node (lf 8338730055520019054755) (lf 132506252353741) (lf 139104127525053) (lf 12483067962))) (node (node (lf 13221666949) (lf 401449) (lf 6510338135) (lf 3375425)) (node (lf 10403094675) (lf 7010609527555859234970) (lf 66528037642313) (lf 3375481)) (node (lf 10404369013426501148690) (lf 128106595131529) (lf 9445818463007429755056) (lf 13087604776)) (node (lf 30239321546787) (lf 120960574963908) (lf 141303889133792) (lf 15435874371))) (node (node (lf 22541666230281) (lf 12550856883) (lf 141302345474257) (lf 3260747)) (node (lf 117110136316053) (lf 4228341815) (lf 1117020816129196200) (lf 3539327)) (node (lf 10671579287) (lf 1925315) (lf 1024053) (lf 109963242962996)) (node (lf 8486285992611741450374) (lf 53332287348821) (lf 3211535) (lf 136352864600136))) (node (node (lf 139277) (lf 846776247694688404) (lf 61029808136231) (lf 3293535)) (node (lf 118207768879251) (lf 1614019) (lf 8389501029) (lf 15033171975)) (node (lf 6509830169) (lf 909391) (lf 140754200477880) (lf 116560447045686)) (node (lf 128105521160357) (lf 66526963769369) (lf 3391773) (lf 16912449615)))) (node (node (node (node (lf 873787397950718084) (lf 15435874404) (lf 873787397950718084) (lf 873787397950718084)) (lf 7449468971) (lf 8389369941) (lf 3424565)) (node (lf 5435957257) (lf 136901614297241) (lf 66528037642343) (lf 3178861)) (node (lf 88520954912905) (lf 8486466157489704943750) (lf 13577312605488510992432) (lf 116558433779736)) (node (lf 3557072931) (lf 8855446076609906966672) (lf 1139548160517701820) (lf 138550948364346))) (node (node (lf 319495) (lf 925745) (lf 105784551419033653416149022) (lf 3506497)) (node (lf 46730922074131) (lf 9224227823600260169882) (lf 108807751488355205487820872) (lf 3506553)) (node (lf 119857371898002) (lf 1044945627757707400) (lf 2023603) (lf 116559507521576)) (node (lf 56628540203047) (lf 120960574849172) (lf 3227907) (lf 16643981379))) (node (node (lf 79791760605864921497911300) (lf 12550824083) (lf 1013431976714698912) (lf 3211601)) (node (lf 954862087049461892) (lf 4228309023) (lf 7449960491) (lf 12080021511)) (node (lf 14966579351) (lf 5436448837) (lf 13724936103171109584948) (lf 117659824472116)) (node (lf 10920688686960707141640) (lf 53332287348809) (lf 3490065) (lf 14362001487))) (node (node (lf 253969) (lf 170428463505446) (lf 128108608643271) (lf 3440993)) (node (lf 118209782145171) (lf 1613893) (lf 131957302051020) (lf 15436144742)) (node (lf 88521290481808) (lf 1958095) (lf 16980599003) (lf 126456051843126)) (node (lf 8560081976655523119240) (lf 1558297154291458074) (lf 3227943) (lf 14227898452))))) (node (node (node (node (node (lf 548869) (lf 123159664394326) (lf 548869) (lf 548869)) (lf 3959808043) (lf 16846151899) (lf 3424553)) (node (lf 1433745) (lf 7010591510958326464662) (lf 9076870068535266394310) (lf 3375461)) (node (lf 7896026205551422750854) (lf 117111478853765) (lf 7584210991) (lf 16912449543)) (node (lf 2886000675) (lf 53331750395921) (lf 8389501021) (lf 13087752250))) (node (node (node (lf 4630585349) (lf 136354877866086) (lf 4630585349) (lf 4630585349)) (lf 12819226795) (lf 139103322218709) (lf 3473719)) (node (lf 11879587985) (lf 833265998702641304) (lf 57731273269289) (lf 3441009)) (node (lf 828746454143238280) (lf 99135754527527676485877828) (lf 132507057856689) (lf 131951596797976)) (node (lf 55528088969221) (lf 14430134419) (lf 25636356158) (lf 14228676692))) (node (node (lf 1630343) (lf 132503030800529) (lf 53332690051161) (lf 3375433)) (node (lf 46730922074117) (lf 1564735) (lf 136904835915945) (lf 3416479)) (node (lf 1279072873855795212) (lf 1695949) (lf 1126035161941164210) (lf 131952670539816)) (node (lf 127004935774371) (lf 1540279456911376406) (lf 3449251) (lf 13893173320))) (node (node (lf 110511187435657) (lf 103915996995733) (lf 15504007331) (lf 3359063)) (node (lf 47830836387863) (lf 21475344432) (lf 9224444023324234498218) (lf 1597575)) (node (lf 270361) (lf 14832771277) (lf 16577781943) (lf 136351522422836)) (node (lf 10920940892388331913224) (lf 66526426882073) (lf 3408153) (lf 1695844)))) (node (node (node (node (lf 1335429) (lf 136353804124246) (lf 1335429) (lf 1335429)) (lf 128654538793122) (lf 1810525) (lf 3195179)) (node (lf 1433759) (lf 9076653869361651826838) (lf 9076870068535266164902) (lf 3539301)) (node (lf 10330573015638421454868) (lf 56630687899719) (lf 110620845065368920025317422) (lf 100065759117336)) (node (lf 11476983971) (lf 62128917192721) (lf 139105067049149) (lf 116560715481146))) (node (node (node (lf 11074084997) (lf 138555109113976) (lf 11074084997) (lf 11074084997)) (lf 1450033) (lf 1826911) (lf 3391803)) (node (lf 1812111379) (lf 172627486793770) (lf 66527500738633) (lf 3539313)) (node (lf 3959676955) (lf 128106595147973) (lf 8892402629997261095088) (lf 100066832859176)) (node (lf 92370051022980) (lf 12544200349672429617172) (lf 141304224686305) (lf 15033983072))) (node (node (lf 40133315338245) (lf 12550840499) (lf 12986944728738332016672) (lf 3162443)) (node (lf 117110136283283) (lf 516143) (lf 132506789159081) (lf 3441023)) (node (lf 10805829783) (lf 1794255) (lf 991285) (lf 102266661453876)) (node (lf 127005875298467) (lf 1108007568553951382) (lf 3383707) (lf 13422592072))) (node (node (lf 7379382255801213173892) (lf 846777897163571364) (lf 13134568226422339960868) (lf 3539287)) (node (lf 84023517438318590189256710) (lf 21475229728) (lf 62129722662989) (lf 14228185172)) (node (lf 794657) (lf 663631) (lf 141303956299961) (lf 13087719478)) (node (lf 128104447402121) (lf 48933972287513) (lf 3522841) (lf 16107823216)))) (node (node (node (node (lf 1335443) (lf 131956428636256) (lf 1335443) (lf 1335443)) (lf 1351139265060618276) (lf 6510321749) (lf 3457325)) (node (lf 1187857) (lf 136901614297269) (lf 66527500755045) (lf 3506535)) (node (lf 88520954929301) (lf 127008023060679) (lf 1076488969238724782) (lf 109961363914776)) (node (lf 1351717) (lf 132506252353737) (lf 1153060609606910172) (lf 126456320278586))) (node (node (lf 13221798021) (lf 3288670225) (lf 53332690001951) (lf 3408193)) (node (lf 10403111059) (lf 9224227824150620029098) (lf 66528037642281) (lf 3424633)) (node (lf 102815008776339) (lf 1044949476249747652) (lf 2056439) (lf 109962437656616)) (node (lf 30239724216359) (lf 120960574963860) (lf 3187075) (lf 15436636262))) (node (node (lf 40133852274697) (lf 12282388643) (lf 141302345474209) (lf 3293515)) (node (lf 117110136283269) (lf 4228341807) (lf 1117024664621220008) (lf 10200743943)) (node (lf 12819095707) (lf 1925339) (lf 827477) (lf 12080242740)) (node (lf 8486322024707295297670) (lf 48934106603593) (lf 3244303) (lf 138551887888456))) (node (node (lf 106501) (lf 846777897163456660) (lf 1612349146718330950) (lf 3318163)) (node (lf 100615985504407) (lf 1630403) (lf 110016824881924623630630988) (lf 15033491552)) (node (lf 6509830161) (lf 1712335) (lf 136905708339384) (lf 117659958689846)) (node (lf 128104447385737) (lf 66526426767385) (lf 3440925) (lf 16913129596)))) (node (node (node (node (lf 1089541) (lf 16107044964) (lf 1089541) (lf 1089541)) (lf 7449468967) (lf 105181121531399715726983244) (lf 3506485)) (node (lf 82209907429036952849055752) (lf 101716973658265) (lf 62129454243913) (lf 3211631)) (node (lf 101715631349909) (lf 1646665) (lf 13577312605488242360368) (lf 117657945423896)) (node (lf 3557105701) (lf 14430150867) (lf 1153060608667254972) (lf 13422362691))) (node (node (lf 581639) (lf 3288670225) (lf 123710025195735) (lf 3522881)) (node (lf 1677893637) (lf 139100906021045) (lf 136905372803303) (lf 3539321)) (node (lf 2214813717) (lf 1044949476249747592) (lf 2056403) (lf 117659019165736)) (node (lf 88858040197222780681601030) (lf 1761367) (lf 3285391) (lf 16644595832))) (node (node (lf 92918464454789) (lf 1482805) (lf 1153045214564941984) (lf 3342673)) (node (lf 1237015) (lf 105015911309487) (lf 16040960235) (lf 12080701492)) (node (lf 14966841503) (lf 6241787981) (lf 16712130791) (lf 123157382692916)) (node (lf 10920940892388331929636) (lf 66526963769431) (lf 3211543) (lf 14362992726))) (node (node (lf 385041) (lf 170428463505430) (lf 128108608643239) (lf 3473761)) (node (lf 118209782210711) (lf 55530505183301) (lf 138554371817676) (lf 16107044871)) (node (lf 123156108132504) (lf 1712209) (lf 16980598971) (lf 131953610063926)) (node (lf 8560118005452542083208) (lf 14967087323) (lf 3260711) (lf 126458065109076))))))
set_option maxRecDepth 524288 in
private def p2021784 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x98e13288b9052e1dc4150873705461c5c131847f0f8e1e84482853f0f9e15443eb859b0b32211c270816711d60b1c16482b70f11172e31485cb0cda21ce21a83c48763216430242658f4221cc37480d7003a22e413289010f8e236c1d887cf0aa21f5c423857b11bb11a42a348db84c611fc46d853f0b36237246dc47f0f8e1e841da88db0fae166c2cf857b0afa0dac1ac490191720a5c3b882a30e2e158448087ca921318d4483c16705d124163d08275076e0ee41b48037061122e6131847f11be1f2c45c87170aea035429e827091bf15842ba48b98f421ba4439826302120efc45c88df0ee122e6126856304d209bc13881891171237e07482cd04fe18842e7860504c611fc37487a10aea15e429e855f092609bc46087d1032e1cdc0dc823503bd098e13180d50e2e237c2b085630f961dc4480c0e902ce2402481c6cb0d49240616688e691ff0b542d348df84c609ac46f48fd821e23ee31086cb0bc923e616588f7886a23d62d386d5109221b2479c083068a1754361865084c711fc131877111e30a5c2b1857484d30a24146815b0205098e23f82690a7a098c2ba48ef82ce238e07488e6916722cc310426991de09a413982a302ce1c5a134c47f04d21f3c2a887d711c614ec2ba48ef90e611fc37487a111de20fc13487370f9e15443eb82bf0f120b2442f87d10abe15d2477c27305460a8438b8737059a23aa476c84905dd23ae11a847f10be0b943e886350c6e157c2e785c50ae218843448493097e09fc3e787d301d2068c27887cb08de0e7c474c2fd0771239647282e491cf0ba4472c85b04fd21ce06783a3001a1e8446d87d710e610ac18483b890e7033c43948e382de1f34470c427076d237e2ba847f88fe23763eb88db8aa21f3a46cc1b910bb08d4166885d05cd235e31e86818d061a0246ac2a30aed234e1cf83d091a314742d188cf91021a92466c0d70771232e12980cf04e1232611e82ee918f18e417446c991661b2245fc505117d231643d85a4918710d444548bf8b4a22ee176887b90f61b2244bc4350c7f18fc44b85a68d271ae43494867849a093c43387708d0f14142d286c90b9e18d4343462b8b9a18aa458c23d05d5224e1ea888f882e05bc2254687847a19a60b782ea88ff224c3e785590a96155c3aa87d50f9216ac2d687d30f9a11fc29d853f0a8a0e7c1d1888f0f9610d4334871701aa09c41398593057e065c1de878905fa13c4165846f0b4e1a1c440c6cb0d9119a63e584350dd204240ba83e111161dc433482c705960a2c3c48103057e055415c466991161dc42d386c90d9e173c2e386350cd20f1406f828d117e1cdc12082ec88ff1f3c2a587d50b5a1f342d587d30aae1f242ac875511261e84458871708fe157c2b085630fa21f2c3b8850507c210d407482cd11021692458c0d5076e0ee42c9842b061200dc13b447f8f9e152c3ea85ad0f9a05d423f8771059a22c4459c5cf0c6a0ba223fc47f0f9e152c3ea85ad0f9a05d42d587d30ab21d5444988bb047a0bac31a86370b9e171436486890b4a169c28288b30fa123061378271019e20fa45fc1b303961f4428284790b4a22f634986b90d9d22ee12687a1058e0b2c1448789039607142bf82bf056e151c272846a88ff1f3c2a587d50b5a1f340ba85ab0fa61cdc120847f05dd22e6019801c916f0934145447f8c6e171434486350b9e1b243e7854b0faa16ac2ac8755112615dc26988b10ee2093445985a7058e0b2c144878908fe22d62bf8546916715643aa824d1126152c3ea8577111e16b43e685ab0fa6155c3e4842f086a1f2c1e5847d0a8e16342c5826f076a065c17e84f108dd22c63648621059a09fc2d380df01d210bc1e787ca912722643aa87cf0a96155c3ea87c90b5616b42b782a305420a5c3e987cd0e2e1cdc3b88241059a05d444982ec915b22b417748af85ce22b6427856c91571ae435b44738c6a18e42e785c70c421b2435b827d0b4a11cc2b648a984a6094400e48a782aa02dc080489581d208f4166827f112a1882452c5cf0cce0f12451c435089522862b6889f8d6e171c31c8235113b059c177489b8a860eda44cc5590f9d225e2e686d4912b173c31a82e6912718d42e786210d9209fc2d380df01d210bc3e58891873e0f3a447c4930aa215643eb87550b561f4c2568737111b0a842bb488b859a03a42d3827f11131b3c312c6b90c49221e12681cb051212342478465045a1452442c75511070a5c2bb4881878a21fe367887d8d7219a243dc6cb0c6921e61f387ca90ef0e7c1e54875819a21ce1d183b690e305ec04a486f8836112a436c17505d1218e266886290d71b1c31b46c58d8e1b12434c29d0ae9219e164878890cb0a5c2b94863854215ca430c6cb0d21217e11a81b905ca217613e885b8c6a2166365862090af003442ac017035d214e266857290a30ba4427c6b7109b1ae431c484b8012020c2dc86c30ba921262e6863e908f108c2158358908b037c13f46638d8e198a2dec009068a16f435986529087109c2cb48418d8e186a41fc1ab035a007241ec4c30396080241dc18b041e0d561aa801c886f06e423c40eb81d610dc1e24419870a10642284431882610c4225483990720f7c1f887ca9073201c1f187cc906f1fe41ef87fa906b20d440e849d103d20d62548497104920ce11e82e69063032c06881ab0039) (ReplayFast.packedGroup 6 0x244e1f68175021d24361638288921705a4481490587de240e02c81149203071414448c18a7e186a2f6c6830bd922a6146828901be0b1c438c10f10d70b94427c84d0bd120fe28f83270a020c34248483182f221c23d3c3f10ad91e8e25c838906551ade07d828c8d630fdc2b6469d8abe13140bf4691837209f2159c2b305851a2624d81b903bd0ad615b82b50b06055409e4673884e0ef2333c6cb0ccd199605a84030279196621f845a8caf144423284868cab0b34173464f87420ed2122c2450129188606983b88c3b018c183833c8c370c141da45b78b6e193c1a2451581f60c5c1e844098a0a10d42d4422984860e3c290418389be14541168229056d05fe18b80810a861232042c17f010a060a0acc1590812110230cc8010b5e1fea30ac6b90cc917060a785c08c230b5413f45ff872e11822f1c5690515170e328834486c7127417741438bc60d142e18658813710d42d34021854a13442bc40018002026c04c802300420d8c0a145f5899615c22f9c2010312080a2e7c9030d21171e2b185768b7f156c2aa8804855b1d9c2ad8802809b08543ad804b8aae1d82003c04705590006024804d01be001c025870b0002025c2df45c58a921d2a2dfc34311b616ee3a185570e79161e27885208003001c02680010e5914ae2a7872c883f153439e40978a961d0a027c6c70be9001e027804b000e1c5c04b84d1083d025e0258007012e107e394841d8a961c8a1d9c45b08c6092e0a9817c84430dac1b48596812f012c003871b0db21c540278717025a037c04b8049003e000438688a90542092c460841f0441092e38d86d90e2a0a841d98576844307fc10182210a56092a1b1c3fb05dd0ab60d88576842b15642ad87fc800f00040034081862e15941e84007800e020414f81bf8a961d8209ac54d0eb50206003854b000e037c024813480fb15343fe40078136013c01280270042001c03e80810fa901f626784c909a21854410400781be013c024801f00fa001a0d8c55f0ac20c7203ec9150dce011c36f86e911b60aaa003c04f0b76007c0248021004e008c04b804f0132037c15689150136009400385bf06c607a40df81290496023c1118181042a06c43b2818d120201f43b14215824e161c2bb8911042a157c20e45bf922a20c40934007803e012404b804f01be0ab448a81ff0442092c00381bf06c7155c1b141bf837e1d6429541bf91b606fc295c5790aee14ac2af856106820cfc17a831c800f20843f387b3000d0ab615685bb8eaa098c3ea42ad922a080c1008189008a0ab42dd85570b7d170622c81808b7f080402282030c361ecc2e345bb922a1d6c2c38126883f20fc13689048677071412b828c855b107c147c01d041b0bd417b833c837f0d1c3d1837706f20c2c19d41358a9a1d8446d87fc81db14f41474081899a131c3e787d312021f4203fc151012901f62af8488800f15e42bb852b0abe1584486400586ee0de419f40038d8e1a22000c1bf01360264025808100fe01f401280230042001c00280030002171413085ff0c32194432a86570b9e16ec2df85c10c42177c2f9861101da083413e82ad0269186e1018201031206c230bc1ab04dd18564158901104d107641489011059085627a841d042a08622fcc3a1076d0ece2af8561063a0aae19f833d06ca0c2a13dc3b308c508560a486170d5617e20dfc2ab00fa01fc025804d037e09ec04d8099004a008410a4613909e0bb210ac2e5042a183e31b85fb8d8e184a2e2c261042a171430e45f184a6032c13845c7907e032c09345c58d72185226dc86b0d11127613088410c6d107e066812687f721ac2fa43638ece236c40142ab81be06cc03e807f009601340df827b0002000c30780ef06c60efc04d8099009e025c04080250046009c0108049003e001c00282e50c6e18e42e285c70bea184c30d86b702920864130840f07f613a426d85f1068a16ec32786550bf616dc2df81c10ce61a7435885f308e204d4155849d120213d42ab841f088a152c3d387290e2e1c2c38687270e560a8426888eb8b5615e23d3c91311d624543d384cf09a220aa3d3c1290302023c10081ff049604a40938181011602442c3875305821da418e859f0a560cfa2c3c8db0356032c2aec7a7003912764858587093913de1cb833e893b13dc20f849d0ab923ae39e88eb0e59244e3aa88eb0f9112761ef849d0ad9242e20e84f70a3215343918743122a244c48587ce922b0a9414f8766922708040ff81270496023441849118b5a15e2418c7610f6620c2487c39708c5243618e833e920b0e8c05c490189e2125410c846f0c2a1a2e35c868a8f0f1e1c372801c86c7026c04c80250046008448085f50c2605241b182188c1f01fc00285df0b76183c10685f100fa01fc025804d037e09ec04d8099004600844828149120217d2485c4d11041241603e807f009601340df827b01360264012802106c6086430989018b8a18dc17248eb8686236e06a812686870a8c14f8748841b0d0c099820c8be319442f8808100fa001c001813504160d122ffc2610c3a171c2fb8615029208641b183fb09b60d120dfc0050006000407681bf0bc21a842ff48c5918a0b9a131c263117f1f242ab87ce91730b2c45f48678592217a423c8810cf109960ba885e84c722e415182a1052e1c5c39b877104ca098c433816711d5)) (q (ReplayFast.packedGroup 6 0x18d442c88670de61eec074898501ca038443c86e90b5a15c426287e90f6a24b24c2c55f0ac2202a43cc0c3082e11441d7836f05e224b239cc8790e621ce439987370e160b2448380c302ce18d431c862d0bd2043c08a805300ae221c4a5c209055d221e4968207055d21e63ec872b0f6e1ca23ecc0c302ce1f0e3e182c90f1208d402c82ef0f8b213c08a47c385d218d431c88590bd2043c08a805100b201543cf87c50f7f1bcc49687bb836a09f23dbc7110e2e08d416482e70c6a18ec31e88590c961a0434887250f561c8420b87b302de11441c487268f67157c2d587af897e15c23d5c55f0b5a118c2b8837f092612fc39185870e4d1c063c7880510061dd439e871d0e021d4e164890702ce08d431a863910be254442c86070ffe1fe43a987c90f43184413e876f81be06cc34e47538abe01641f987fb0b5a15c424987fd0e2b068c0f347018e7a1c7438082c9120e059c11a86350c7218f442f895110b217a430387ff0ff21bcc1d387150f92020439ac0df0c211c5602c86ef036a06640ee47018e3a15740c282c9120e059c11a86350c7218f442f895110b217a43ff87f90abe119c37986ef0f92131418b86a109191bbe3ec87a500b2045408986ef017e24b2379c1b704f91bbe03a85d306fe0e341c587fb0c32118a375c53f076d1ba63d687e10dea212a373c6e710f21c5a373c3e307ee1c7a36fc3cd079e159418d46db86da0dac1dd46cb8b061b2c15c405f80be02b236cc53f0771122e2458539091d1b2e09c83528d8f0bd41dd46c38ace221a003c379000d0076380801c8d831bdc36046b98e121ae2359c6d90d651aae38286aa8d531b8c35446958dbe1a522aec6ef0ab91a0e37986828cef1bf433b46758df619d2338c6db0ce118ce3748632881b15f420643598dd60d6217bc04705ed06c61bc81b0863b0de418e431986f20c6218dc37906350c561b8831486270dc4189431186e20c4218ac2f306290c4e179831286230bcc18843598dce0d6200dc01b06b100460088358803300641ac401d8f760072360c7af00391ae63e1801c8d671c5400e46ab8f7e0072354c76f00391a563a9801c8d071eac00e46778f6e007233ac7b3003919c639a801c8c671e8400e435386a6007217bc2f700390be617c801c86930d2400e42f585ea007217dc2fb0039180e31986028ba318cc2e846458cee19d22fec6b30bf9190635986448b871b0c2e140098d860022041c6c101051836320860c8c931ae4324462f8d8e18ba2e9c6830ba519b6341866c8c9b1a0c326409f8d56027a325c6ab0d51177635586948bb71aac32543fd8d9619c41fe409f8bb6027a2e9c5dd013d020e2e980828baf175c04148878526221a26fc96b09bd24b601d894a868b0dd41a242ab87d224b20c1c37d0305083610682aa927b109449e417f8aca05fa003c2f7000d10361d0840c8b8302a42e041c3807a070a0e0c03d03810e4e1b783928a1f0dd4287443d86e610f2181c2f10605017601c805c80b700e402d4315807e0c52189c03f06250c4601f831087230dbc1c840f1807603c2077c03b01dd22de2d8894c906f158c45b41b185ee06c2038c04100e101b6020806c80df0104037439b86ee0e6a1cec3770739040e0218102820f010c083410180860402082c0430209075602281d483a701140e941d7808a075a1ecc3d9106d11061bd844087530be41d4430985ea0c22235c2fb08d5110e1bd8442863b0bdc18e431985ee0c6228bc37d0a2d0c6e17b831a823b010408e415986f60562453c043114d260e2b28317090d176607483c48b73176404140098b72002234fc4b1096e207a316c6cb0c59194607e828a8b03160415b4345868a143c32886c30d3d260644086b492ff168c21783ca92fb15a407f828a92f7140424843d386f60ddc23043cd879a14ec1e946a1836609f2321c565062e0f4a2dbc5b70c85176635085d887b30fac1ec88068803100420182b892db1e4c21a879089bf25b426f430b85ea0c2a4bcc049067d25de18b83ca92eb0124093497381ea0f3a26fc5330a6a0db426f835892e30b1c28085a486cf0da41b3833692df06a40cf874292db0bd417b833692d70df41bb853289eb13d4279881e92d3037c1e7496781be10bc1e74647893e0c3c19383c30cce191a4b2c53709f6165a4b1c3d107a60e94220411d814200b408e806c92c30a8413b48fb91f6044a4afc47b10c21812475c4cd11d525762bb8575099616ca4adc1a5095a079a45bc297116d2566089884f05dd255e1cf83b6881b108c206407f851a0a2c115807e8a5f138c2974955846a22b24a9c4d100d60cf24a8c2c905ca253e42d8946929b132c2bc494b81ca03844254949838a09a24a3c0e904fd242e187847a8bdf0fcc48545e98d7217a22e6c5cd0bdd251611e88ac8bab1754041494387ea08f44984941861e11da49fc2a50ae924f629f846306ca0ed249dc6390c4a1a4249cc4c50ae118261f589308b9317243044937872624d6041865b0d82174a499c1cb051124c60b788ac925f21340f346078d72181a496c0c3121524ae46b845087630b240dc869107620792431c5ab10c524a60f3892785da21364268606924b0e240ba832d05da248e426864892430e24228491f81fa0a32329c6530689247608a891b8c121aac2f549198a7e14dc48bc0fb07a12456256804903cd) (q (ReplayFast.packedGroup 6 0x2082155c8cf0a3906160248114803f007c0c28775055601324dfc2cb120d26f6160859e937724ac3ff49b981820d8a44ec0590b6f068c11a81e70b9218ec44e42ab8f1e1c7415588f0860716dc18142ab852e158c2d685ab0ff620040ba82cb04820bb431a8639110217a430387bf0ffe1f0c3e4805909720fcc0884185803e061415582350192059c4db499d933a0f424dbc19f06c526c616782d10bad0aae00f82ab136201324dac2ef136718d444089a8936323c41f749af8aae207a4d6c241113926ae16585a693530b2c04d498d84822632350c7590d41044612681e703ca065c0d98273051a02ec06f8110934f0a24146815b115302cc08143ad8ee6006c00880190d510aae00f81850b5a16ac1d687990efe0b2c15587d3102e0fb40ba8765049a0a5c2b187c3104a207c24d82e90c7208d40d180c30c0e077c0d988a88557205c0ba82e90c7217a415543ad875a267a4d2c6810895268e42681de9343199c2f2499f8aae1e521d6c01f0759267607f844107951ab634086ac875b16b40c28241075a157c2b1877d0ef205d445c43ad830a0eb41f7499b845607524ccc1a3101126561658885886a18fc4c443ad848216b41d68885052e09342bb8995032e2664139817507da02ec17788a90c7217a448980df051608ac0ea8017001e036a4cac493059622141268297048216b44c486350c7222042f4860703be06cc14680df0f7e20540618912910b1d8c23fc5050596169443d8988875b09042d6847f133205d417783ad132a22124ccc1a310250eb631e86810c7219242f483ac932b1f0c14b81a30ec122160d187ce88ff265444284c508fd221644287c3052e01324cbc297049a09ba4cac24100b212e40f385c90c76264e16589888fb3026c3bb4185830a1f6243fc87f078526460b782ee931b0b2c173492b85962496173887b0f7d1f66387870d0fb223c243cc2970ae90e061c583810e691f663878711059616ac43c87270482141425087bf0da2192c3ec851c90f316ac39382410b5a1c8414b85630e4a1f0c38b838907d2105c0b787e992560baa3ecc4f10e451f0e26285768f7f14142d243138bae190418947b780221efa3d0c4c509111d4e00888788e6b10cc21c88f282e701540b981148e33016425c81e68e2708dc03a82188ddf006433a46a1803600640088694803f007c3cd82c90e52200c4c486350c72216444085e9128e1a44407882702ce030c35087c3021e0c5c06f87bb079906162ad871c803f007c402872b0f3a059c06186a103091ba602c82410972249236bc38511e5007e00f878f0e22059c0618735030b1ba43e1401f830a007c16487530b5a16ac377871d0e261b5c38c87210e4e262439a816f0c6a18f44c688590c5a1a04098813304fa0abc20c81b5041616f2377c2c90b5a262431a88590d22251c31682af0c2209f410480df03661e8437787f90d3a1ffa3a9c2c90ea61c744c487350f6e18d442c86910e4a1e2e2af89388ea70b244c48635110218b442c82af0c2216942d3820906ea10bc16489890c6a21643488947130a18e4303823508be15c437784c50f161ed43f446ef82ce0b244c4863510b21bcc31c85e90c7a264437783ed0fb11bbe11a87c90ea61bba4c8c7fb0d421f624c7c5ab097e15ca1d6c17507591dbe4a3827d04fe1dbc3c843ad87da016425c8389120a0cb41d68450931b08d417382b10c5e18da4c5c8590d21262611a82e6830b09e40c249878036006435947bf803600643c347a18186059c16489070c7217a4482863510b2251c348863d0d0218dc33185ad08fe1efc1f688070f4220523dfc0c3022a043c0288055130e105c22883af06de0bc43df49878f5a1f843df47a380b20fcc3d148878aae1c8a3d5c1b70f5521e600d80190d5519863308679075e114417e837f06811fa602a805110b21efa3d5c1b512591e2e24981e503721e2a380c6290cda0f1a0c2c701030a0fbe2ab877a830b061439a87310e161d2c3a482c9120e0fbc1ed83ed0c761cdc39f87410c9615842d6857108c6124c265874306fe1d1c2788739847a148239ac2350e6a1cac388872905920b9c31a863b10b2192c34887250f561c841f483d50e2e1e8438f4735846a059c1f783db07da0bbc31c86070d421e6c3ce87890f221e4c2b085ad0ae213143ca879703461a22350c23502ce0bbc31d864b0c72181c31a888110b20fb41ed83ef0592219c39c86a1101e209c18b87bb0e6a0f323ddc42f0b4d1a861ed86a110221e8441446a187b60fb4308898501be042c3c585710b5a201c40a86a102fd1e2e24984c503ce068c40e47398faa1f5c3e687d1130a16b423187b30ae20dfc3e984930b0e1f3a0c2c739030a1e162ab8742830b061439587110e261b5c38c8729046a0b2417386350c7618f442c862d1102192c34086910de61c943d587b30e421c9c20b816f0832114422582af087210cc2d2838f09ba23ca0c2c167018608d417786350c7218b42f48115021e014402a80df01d21ba43de87f10f36203c1648867110e209c0c28081074e1aaa374c2cd02ce030c11a82ef0c7217a408a805500a2043c31a862d10b21ba43e087f50f3a1eec44346e98186059c11a82ef0c7217a4087811500aa014431a88590dd21eec3c587850de624b2374c167018608d417786390bd2045402a8051021e18f434086370cc6) (ReplayFast.packedGroup 6 0xe7c4bf4321865a02ec2b185610ed61e4428282cd07ca0c841754889865a1e542a885590aae1e743a7878f054203543888577110624442b0876b12da222c3c8483f8f1a108c515432d865a1ede4cf878e8dd319b434b468f933620da346c2cd0d171a4444487be8c1b216416689468b230a8c2ba432d94521e6c3ca85510f3a0cb429f860d0b221e4c326c4270b5a166a2c8c7950ab21d3c1968a290f3616441518711073e1e4414b876b01d20a84398844502ea0f84326878900b228ca326ca290f361e542ac874f0b220a8c38882a10e620a5c3b585510f3a05d4345460d94521e6c3ca85590e9e16441518711065a0e7c3c882970ed603a415087310aa21e7429d81a3046a059c30684270b261e4c2b883e10926193402c8789098a1e5c344884d05dd18363ca85590e9e28a43cd859105421cc42a8879d065a08d40d182a30e220a5c3b5839f0f220e8429f853b0f1a0ef417e868d0f2616b42cb8571044213a424987b708de13e434787990c1a1a2438c89fa8d1b15643a785510f3a059c11a81a301d20f84345878909660164326468b859a28ea326c1e71236044a2c8c7950ab21d3c514879b0aa21e741968545073e1e441d183a10a7e14ec2a1878d04e609c40cb895f0e6208d437483bd05fa00dc2ba85770f0e16b42d58493031216443c987990f6e13c4182846f0f12134c346868b07ba0e2432686a7107d164639887950aa21e743c8818b0aea16b42d585910f261e6427384ad09e2140415585a28dd314ec374495f835a06ac3c3432d877228a43cd87950aa21e7447085590e9e0cb41db876f0ed62904398879302de0b344af8a3b0f321c4412082a305da18d442c88810d2227fc3e1879694830a8444684d10a7a15e42c982709477257c323879892bf1ecc42f87968edf158c126829704e21ba62c985748c8f0904176863510b2220432387bf0f2d191e262876f11061daa196c2fd14521e6c3ca85510f3a23843c985590e9e1e2432383b70f66103c1b48799061212ac01b89f10ed60cb42c9827712c20b3415187310e221b661f986e8865b0e242af85710aea131c15187310e2201640ba83f3065a11442edc5db0cfd191e514879b0f2a15443ce88e10f1a1b943cb831b1476257c3c886470af61b643db495f91c215841e583d102ba1102323c7890f2a126417e87930ab21d3c2a8879d14521e6c1df83dd061e191c3cc85ab04420c2401b89f10ed628fc39881a3037208d44af8688947f0a844754a3b8f2a154451d879c947b0e8451dc423076d191e3c88793071225b43234a39854a15da51bc1b9146b0c3c3804a338226179433385d89463037c21786de925f24bc1774a2f8a8a0eda516c8490ca928ae21587b68bb31e444b685d89453152c3ca4a278f2e2896166885e93ff158c2b0876b12da27fa511c16505d1037606e8126911b13444464a2185d614843e2c64b0c7503162b08876804b03141b182ef004a1f12123c225031e083a122c2470489287e2d88571097e132c18d484b861e10d423b844f0d021a5a029c05310952876166827e864318d431c863b10c217a43258477022a0c8428f4a1b8d5a17a431c89ac943310bc0b0845e921b06cc48646998a0a11e434c862b0501285e2f68681021e259c2254a15829e0402509c3b514230edc507c03506112836212839508c51b6636c83690dd502fe02880bf0229282e1268295051928262b480fb11a5039e12b825905e9038e07380e31095281e0d18a058d12262c3024a0388f61a6431586909403150c1dc49ff859a169a4fec5e90cf927ee3c484c50f2d168e21a85a293f3093414b8113022a037c05d828d13e206cc0cb81dc93ef15842b848658ac621924fac5b1121d1ab606186ac8e031c0414048838ac6220a4f9c0fd074e02024f8c297049a09ca4f7c25304a21aaa0b1c12f02c605124f6c09b13ab22244a343fd8eaa13143b142d382660ff2072c0e505a50b6e2e182db13aa23ca4f5c233059e0b9a4edc4c1130f159c23381cf0911142e28585a4928b140c2d249438fca1ec437c88f2803f117420f801e926b059c4a2489f84fa1eac13f41a780a2069c0f3445d803e1174428c54d10090b4e169827e8d6324d41c8445d803e276c3c7871d08ba214438e89431002227c2b686b107ea1f2448787fa92870b2c4c989430c6a1fec44087bb08bd117622e885189621ff230cc501130511763c7845d0c320fd42b682cb02ea214222ec51908ba13c43fe445d847215ac16589930b6a18d431d88810c96169c290842f06fe1172377c57d0af61c6c00889868bab207c3f384fb0036004437742dd836611e216dc2dd05b617524c3c71b0af615f44c349e982da11424f3c16f05d11046208844a93cb00ec01c8112855309d413b824d0551278e1af835d075d184e25b82410c2615b24f0c2f905f6151a4efc36f06e6113a4eec05502e204524edc54d003d0ff6208843307f927661ba83730b450b6621c82d893af0b5c4eac5070b49007e00f85ba939b1cec4e649d38a0212224e8c9cb139f1b54458c84911612736008801b003219c24e5c2cb0f7d007e00f89c9900a271e2ab88228d931b244d446ad82ce24122fec6ad0a3d070e2fe81c2803f007c4e049c58a0a168a275c50309d6147216cc2d90b4d270e3f9859f0b3613e427d857d0ea52346250850511a1270640188cf8aae)))) (q (q (ReplayFast.packedGroup 6 0x252600a8948928312544a04a1f87ae2972230c4cb08c1160e0238a1e8273160c09c4ab1853629e248bc569122d2abe2d885f4891f157c24749398ac224e248fc569123d260e26089828ea71fcc3a941b1808e06c218ec04706390c6e023831a955b063c0ea491b8226246c0ee45fd809217f2555c0d1155306b41394aa79112041e539810691d302ec47445c180d604ac19f85c1024d22ce459827c954b06bc13a4aa3899a16c42bc4a35837228d2550c75515361d72365c7cf15362022202c803073e203a107c15f080a110209cc13904ba005c00683570d96083c15d431984b21aaa134c569016d07fe37482688147011c18c406f814601bc0ff42df84aa072416f8288953f0ed41db803501660bea16ec86105ba0a2254ec54507952a6e24f85050b412a662b085769293005c4a44a9782ae0b8a4f4c38b13d12a561c5844e92171264485430185fe0c042de4a93886a0f0a0adc28d02b60a22548c17507122882547c3a3151a15141394a8d835606b417c4a8b87720edc1b483088dd3010c022828c878f1ba41e3494984ae2522480c2571201173e2e7851c8207072c14640b7816e040a286c2cf0a1a1692535c16f136913b62768a6a8c2f094430b49b5857e26d408e4a898afe093c15f82b892c306b44b04a87903616ac40b4a85900a16ac4004a838aaa2a062a887608be70edc1da80cf05e9083e113820e83af17cc0eb4a7f882e298223cc49508f10f6e53f83db0ff60f843fc43db87da0f6c4034a7f8e3a1c841ea871e8f3701a41014155857e0b2c3cd410382aa040a185c257039e0a32018c031061529f612b82f6814707ec05181fe94f71d842a88768923f096448f4a798abe131c2bb428784820b9a076c0ed050d168618783dd086a1682509c39f084e284a53bc7f309f613e43a94a758032004406c4413882610cc2254a738256053c09349838a2211944c14a718a2211942444a6f862e282204cc09d0132113a536c63510d929ae24a8a5894d3021c03747c38abe1f0a51ac0e907ca28d226fc8490cdd114e51d8453076d11862d88397066e0cfc018806d0142028c4fa846107fe137a533c62b128d29960ba809b0226298e2e686d494c3169c423844a94bf0e7c2b080c511a628ec0ae83b707fe110252ec0e9061e0f1a52dc0df0dbd280617e8a0085570aac2d240bd817a031c0044a598f7e14141554a578ac2293252ac55f0f5d21a62b1886890a7158c14d885294a70b3c528c2d111e5141e283850311e5293e174884f022505a60b4886e891f131c2474a4d89a215da525c3cf051a08ac0af82e2949312fc2bb4a47892a141423b49418a0a2502522c2570ace073c14845258b3614942ce4a438dd20f22520c389089d23f647e827e94770f441e5815d0166040251bc8810f7d23b64768684946723b436a4a2b85de289e46b844e92c70f341e889630a8a057c4be49ff81aa0eda4fdc2cd04f9267e11e851e82ef0e3c0bb45fd81be04a20bbc177048617f4227497f873e0ed24b6c17705d919a636a88490cd1247634986cf0f7d2396315827e911711942a3488981a60ee401881268c430c1c31046d7871e1b5a425c235125d088e29a852d0446145a41fc23505dd1ede26589f68f2f0f8443688a50c691e462af84c70ae51e3607482cd11c91e1e46b82ec8e330e2434b46e589e2147234cc0d505811a5e1f484508c8f21244c845ff82ea0bba2ecc17505d9168623b86970cda0f0a196c57b0b310c8611e8654850308d4503427b88b608e60a98442823b1edc13d811d065a033c06b8786823b212c08e8888821b037c086411d823a124c1908731065a08e42d587990482267c3c782810f1213143ca87970ab214143a780d50e2213c44d687c50a390a064cf878f047216b43c985ab0f320c84398832d01761e542ac874f01aa1c441f985a084731edc13d85d90f3204743ca83210e62068c11c832d01aa1c4414081670aea0a5c3b585ff0f12131451345ff86421cc438c86070c7219522ecc11d09260c84398832d0176132c3ca87890ab2155c3a7878f01aa1c4402c85d904d6237c0d18167046a1e440f383e5123917663c685d909f613e441f801b0afa166a2ecc5990b3e15ec41f411d865a047438887b701aa09ee3a785590f290476425888904f61e6408e83210e620cb405d85d90b5a1e4c0ba85a10f1217fc44186470ed517fe084800f002e036419645a182ea090402c8389097204542f585e90c9618e433e851f05da168422745d98ae20a0619087310ac6157c2b0876b0f2e1e4407484a103721a6213dc11d13f61dac4ff83210e620cb405d855f0ac21e5c3c881b901d20a0451b86290f1217b4336810f078a17640b0842f0b6217fa08ec321065a1b94445878914521e6c4b6878f12fe1e644ff856103621e441f087930b620e5c19f8337023a09ea4ffca290f3615c42d5888893f7158c44185710e9e16ac2aa879c92ff04240078017065a0364445878911061dac0b3864786421cc4166864692db154c1f683db0f3a1e4c3c8895f8b5a27da445c3f707e60f943cd87930f2227dc2d688898f3a15443ca43218642212e514879a8a370944149894886430cb437288890926131c26684d10f2e1e543cc8789063615442ac85570f3a1d3c3c782a101aa1c442788167047a0c842ba85ad0f2614141f983890a36212c35287911102) (ReplayFast.packedGroup 6 0xfa43e54afb8ff20f743e4406780ce025257cc4c709a20c6a35bc0fb15320e7c5048889090a29f435b4651863219443554a9f88562a7a25ac4a9103e12bc3e944a9896a12a43e74a7d84b229f255bc0110032006c3414a9f8032004400d86c094eb12ec25887ce94cf0d64531c01900360bd251cc30705e907fe0e781fe941f09045074a2d860e0ef2513c01b0c650c6612b8318941f12dc4564a078086011c1e849b580860114076499f8aae204a4b5c23d0bfd258e21387da91db1f441f2880a915f0e844e6483182ea289c17447f7873e2adc1e84005800a29d23f7c00512c509160028244802300140084019800a006200dc005003501fe002807e8fd7001441846c3800a1b0a04ac00501291f9e0ac83ce805b00b41de47e3876a00d41db47df884610ac3a947db876a0edc1108a0e8403029405582008f8f1d143e8829b14990a161a3831705091ebe18688d28ee715ec2be87528b9317240f1428591a60a142464407880e207a3acc5b10f5d1c6e3d7882c880f155c40040e7904e203c3c0840510061f540408317068e010c43b899d080e0ffc2a383b5076e00d40734363833e0d8a247c57f0b390d8e0608175046a0d8a1bec44b06be113a1bdc2cb05d10dde12a828c868f119c2a18317010221dc4ce804307fe2972124c827099a2092002cafb15fe1fdc1bb837b000a1f8c2d68b0312d61f6a044ca1f14ce19ba002c089000a1fac12483790e35092600287eb068e1dcc3ef83e101d209221bcc4c70abe28e2124c0050fd60d1c044837906fa123c0d987df0b961d62002c7df011209241bc837715361f1c26880050e3605d41f0833f0b8e01243b980e9059a044c53184088b8f0a6c2e340058112134400247df86f20dec3ef80c516061f6a28fc51f05d91d664fd87728e7716b42ba46af893e0e244cf466585920b9a1e9c03706110d4636b844e8113022439d434f861e0f0a1a3c0890e76072c2638a9e84d30a2413480ec8203090425b88ae8113022457d409382ea09044768a408113022457c875881230e8c17c40898fce0244124824101120de41bd8aff0fee16b43f1816f136a0d3c3ef409181222bfc3fb4091811216b43f18249048204040ec87e7095a13c40488773059a281c3f58afd098a1f1c1c48521145a1aba048c351068e092428c84fd0126024414b824d132e09c401981af0316062414482e30afe0aec332859c8203158c3b9855f0fde1faa044c24916121dcc044855f0d1a1faa044cb090ee60b34124824115f21d6404487e302021f7c58385910e35022657c8759012202242c8817d07a52c2657c88f10eb12c1e4a785d8960b21644a34b038aae1f9a080caf90eb215841bc837b0aea0f2c14b82a30201074e0c781d282030de4048837b02012c060cf8acc8a3f1f1428f4af98ab21f9a3f7c68d049104061e683a7020114b644b85d8869f031457c42498fce2bec1a787ef06ee0df412484cd0a5a16ac2a887f684932bfc12487f695ff15443f3424995f60d3c3f7809301120ddc1be85ab049214c2579c24d052a09c2578c53903292bb611a89308fe70afc1384689846a1a2227fc1b905050d3e27f834f0fe525ae213845a89ff13fc3f344df89be0f0a27fcaed0fde0d441a384ff0b5625ac579856310f22bc2579c4bf0fd608d4579877292d70d441a384ff0b560764049808912d52bf61bc809306fa157c2438a9f08ce074a576caed0e750d3e1a783510a92152c2ea87f6800b01ac0024afb8fe6152c3f34aed95da1fbc1a783510baa152c3f98a3f15e12be62ab87da95ef059c4a8496b849225aa57ac23515e70b345034af18ab21d62577c2bf15cd2bb61a8834709fd2b2e4ee8aca95d32ba4575c5590ebd2ba62ac8aa08d972074365881295cf0a8430b4ae58ec21cb4258876695c7154c570c5510ff90d06262834095bf1cf43fe84b110051e862af87a095bb21644408a1d15b7259c2d346b78ac60a7435b41c3838626c256cc7430aa21d2a19cc3410672131418e4ad78eca09043964ad58e82090440b4ad38a3212e4255874295931d0439b873f15921d12568c7650f7e1d8a3ecc7d90ef12b3e5678ad1103a128440f4ad1893612b44124acf8e861d1c24a874489732b3c25684b90f9d2b3e40f84b30fa52b36060816706c52b2e071810e8f230a843c8436d8b320db42cd4ac995361d1a00ac2d504f9002e00580150c652b1e211842b07592b1643f809a958708b4298458189c21602560c4f90b3125ce1d38972957f0b34165876b0afe2af63c18abb8aa22ae2078c5b90bc203c255cc2cd0ef515764008a850be9106e20d816f086a0f7453042b3852e158c13680d501a2032c12682b2844f056c1448195044e0b8a159c2b30d72154c2ae42b3839e119c14482b30329280e0dc849b14051c5625987148f5f15843d789f7099612fc18d882313921da42ba82a3052e2adc2ab8804956f0e7c43b8a3b02ba2a2c00681009393156441147af8ac217d42b087af11a627223d7c5610f5e0c6a4e9c1b313a52ad61528aa28a37005428d45158ad214522c1c1b10b0504e6009813895670e7c4704a9f86f20df424542db93b20b6a4fcc56313f11e5e21a879686030bc4180438186e60e02283c3750a0d1b5e1b786d681c700ec071473586e61cd252ec543153d146e00b851a88bb076422e499d8ad2267203fc6e900fd)) (q (ReplayFast.packedGroup 6 0x2c9c3fc43318ac60a7407d87ee8143028411b430b8a9e2062107c295049a159c07d807f0fde0c2c06580d105ed0286050820f104e1d24198824d052a102c407841f01aa09c430482e0883f102c4078435052a09342b3880302de105c1ea8b2288170a5412680fb00fe0c2c59643d9852a09342b38a23057e15fc1378017001e119c0c583d90753151c15d840b07510cc65b3820f8662083c28a80d5083d1456295820f866202845b180cb01a203544288295041e15343ff851507b3159c07d87ef06160bda107c2bf0bae153458787ff0f92083c56f83d915d9171628085a887d718fc4f343c58a9a2d3a198c0a106621d141f5824d052a01fc39f83df0b8a093414a807f0e7e10d42b386e90fe61cc413982cb135205bc3698a610cda103c20b873d077a0edc01b83a305ea0f1406f830a87d714ac198c3eb0662093414a807f0a96047416589e70c6a22042d1c9a9101114563c789950ff10fae12a8331052a1fcc4d843318142175c2a787630a9a1d6c587875514de1d741ef8ae50ad9083e18b891901f6095428a864302b2083c15c40a1814208de5ab8818839b0df421888f2813308dc04c40dd8ad203ec3f7807f024e29f418d40a196ca028406e81cd023a0b2c19880d306e22c7c407433188e20eac5b541cd81ba02845b2833101aa034c0e683718ad203ec1cf891714960a2a198c0a108e2048c04b84a502de2d441ef8954839b153c3ae874f06621cb206ec0a101ba03540e68b690e91073605080dd01aa264405080dd01aa14ac06e80bb0142035406980cd16ca06440e683df1681073639f8b610eb906462bf82550ad203ec1cf83770dd227840c888b481bb03740e682e1905e07862a88820839b2d9412a80dd0fe62d9a06ecb6501ba171412a807f16820f7c5a440dd96ca09543f9852b16ca09543f9807f01ba0f7c59c40dd894a2d9412a87f300fe15b435a86bf0d7a199c424868116720bcc21a8b3713d60dc42a7875710fe05bc49b8930814302845a98803023a0374407843507aa21f206ec0a116ca2d4c08e82cb10061d242b480fb169a0934505828b03662bf40b78129046a012417586391042181c24d81a303c102860508b2f10a202864e0847116ca019c05083d90a9a1cf42a78b450eb5019e12a856901f61fbc4cd837705160c6c00b800f039a0624170806701ba04d615f826e81432d9409a85a301420fac5974331894a0cc22d1cb2f04aa01fc1ec8b470b46154c3a545a384aa01fc2388b350b462d22597cb2f100504d65b280a1026a0fac3a48767049a01fc138880f0c1305bc59843eb88e20fac126807f07b218245a1873c8c131824398873f05962d2a304c4a50c110fae238872d0eb60fac599413584aa1fcc3b382550fe604d22d1c4350b4529f60318a7c8143097c2a782ac80ff15a407d8127024a028403f4b6b823a0b2c40189e70c6a22044d48123101d2da60b78767017626da5b2cb65052a2d9e3b389818ab2208243fc3dd10fd048e07d812286630f7c4d489810ad9048e2b488d3073e0c6c1e783b707720ffc198844102a6048a5b2c29516c7153c0df4b6182de26da0c7c255031d10462198410922f151453e89168ae713342b94aa195421d9257ec15115fa0b8a5afca9b00392d76365881e96b72024574880c96b306ac0d686c096af152c4094b55835606b4341487d90fa26a25a9c54d0a961ff22d1c5a30d792d462a5880894a3152c40e487d8da6168e340888e82db0c3c21a83c910fa1b3c333867902de104c0b6837d0b46169c286850914a121fe21a830f10fe10d418783c302de10d43378667109219e41748371082605b41be82cf11e614242d14b4f8a9e1d6a363c2f90d8d2d361d5854d05592d2e21a8a7f82de29fa5a4c54910212d1e2a48804968b03545a1c7ff168312945764b3f8a9a2cba59ec55510352cee40b8ad512552ab62a98768933709541bb899b0515137e0b7823509be0bba54ac2251559026604c81e6831f063c54a4b33966a1afc4248b329673153c3ae4b37807600fc1e44609846a1822033c04100cd2cd62b6854d094a1ffa2ebc6bf1092175a0c7c291031e0ada599c9e7059615343c74a9585220adc11281d490e721cc4084a938a9a1fea428c54910a1288e14a824d0dd20afc2bf8af3141f032c06889e0936315242a5882282db05b454a4937941e0df4227823f126d0dc61688a2286270dc418942f385e62a4c3d449918a9e15243b445d7846a2642119c5d7136208cc176430b8ace0c2a0b2c16508952c8e22586790cce22041e280df16452cc60aa82bf023a08d445d89a8965f154c4174b2d819603443554b2b8f0e2482590cb210ff52ca64cf87fa8cff05bc520867f0c96161a593c55710112c965708804938f154c4e34b2385160b1c04d4b218aa6206a2b9c5ab0ae52c7e4d989e6936f08d44db4b1d8c6a279a58dc1ab035a1aaa58cc273035a2a2a58bc297110615d425f85b28fcf09641d380fd0fce02e258ac2930396093423381ab044d2c3630b8271161a09ba445c57b11152bfe2338afe83ff005c0ff4b13897e16ac4324b11819e035c4f04a0981f6282444482f69617004400d8b0a961f12ec3d34b0d80661aaa18cc3190d56073c1444b0b80321aca584c0110032006c33a483d848a20f2581c3070771237646e875295ff073c2464afd810e060257dcafb07aa) (q (ReplayFast.packedGroup 6 0x22043dd87ec874b05bc512878085b70fac1d2806505b60b342a78885101d13be12f8555132220ba224c5550f050e961d283eb8a9e1d221d2c06500160b6c166839f0a9e05bc17488b30c6a06e442c8881104e28742d3856512cd0b6e2a787808507172c13f400b801616ea023c5070b49002e03e86d70016271c592400b859a0fac21a800b13ce1fe431d85610c9600f43ad82a3050615dc4008047092609043ff84c50f921ff40a1c3890b0d00f62ac87fc80170fac21a842f02de105c2ad887f008e1a2c4d78435130a0a8c2bb816f059a105c12082ed0c7a1a0438c800b0f961314405400b82de0b3412082ed0c7a1a0431d864b0c6a22043168859086a26141518577092610e42198373085e04244b982db098a1f3c3cf800b09d60e9401e811d089218441588521026213bc0a180ee85b71ed440e84eb007a11242c3403d807a10e4219841908a20e3c16d468b859a1d8c3ae885115ae0bb431a863d0c861a0438c8754808f10d421782cd03721a2c3b2880d054615844b98889079a011c1d2811d0d6a279a444c0df09fe216458e487f859a0134141c5ab054616442bc856109962bec14146ff8c6a26221f5c2cd07d51b5e032887f0ee91a5e3b686e105d618d431e88810d021efc2d289d70efa140c3e186d70d2e1dc21d2c57f049e0afc37f826f031a062c2a382b705760e940abc157027921fe03283ee90fb062c354486f8b56253242dc8290abe1da441482a3066521463b187b30ec91fbe29e87ec8c87216432147ed8a8a25a413f4643908a190a3e3c09d08a11ee629e8a9c8f1f0b344c4478788462a7a3b7c2cd11091dae120878714811cc62a5877a8dff093c2bf8a0f0fe51ad642d80148cd3153440c416b847e05ac176452b85460cc228ac54d0e910a0e14187f9083f225c4f3428382de105c2ab8a61086a202201ec03b007a0a0a1eec06504910f662af898e8663093c3f942ad849e22d2113c2cd044d0a663c085490f05096616682cb0ed509263c0854d0ee9089e4c586b480cf2a2c01b83b880cb019c14c806501ba089c2b1888d1562220c18d8575099a0cc42d98b5d0b0a2ca412482590aae1ffa12cc5570f922a6c54242498aae1fe206ec24d0532024406e81f6844f019412680670532089c03e809180d6018402080d504e606ac0488a8a844f019412680670532037403e81f781aa049c1398aab008606ac54682f5077107be21a889282db2d4c401407d80fa155c2a5880282332a4c40c40f78a9619d206ec0cb01e6049a069ca51104d01f603e882080cb019c1568ab100ca0f6414c8563102620542bb8a4d099a2ba440b406580ce0a641568563008a034c030806500d60c6c198804d0aee13340f781f701ba03cc07b8119012a2a2c16f85430a8a089c17c40dd86760a3412c851481a7019c14c82ad0ac6034c0b68577149a03742668b5d04920f743e88ae90fa5092614c8563149a15dc266866882db0a641ec831d083e2bea069c06705320ab42b1856b03b201342bb8a4d01ba13345ae852b01be03cc334843501a605b43e382490cee0e240b78901089e0b1c458868481a70a642b18a4d0aee13345ae852b0cd210d406f856b03b2034c095816102da1f1c1248a41114a19e20b6cae90fa61bfc3dc87ed02d919a65ad880a8a570a64093833b019a034c28ac6830c662d7c33b441f804213444a985c1006a08321ecc2990ac60cc457c857681bb0a642b480fb01ba0e7c19d80cd14110f162ac876686ef133c1cc42ad855a15642a58766855b20842a78760811b0b1c562408b878a0ab2022c043008a022c04689b506ee0b8a050caa10ec5019e03380a110360ea62a88812866714542ba40a180ce0284199807116510cce033820f8ebe048e2ac881280cf02842b1829d0246220c2ba8067162e16cc265831b06620a741078435075215443e7833307ba05bc333867910dd0ea621a874b1052208c3eb816f046a0cd416388bb0b4d0cd61268563106e0a2406f81b30a550cce40e87cf061e0f741e1420f902204a62a8880880cf0284091806700e3158c14e824d0dd2220c06a876f0fe609cc1de83b7006e0e8c17c818902b60a241718afd010e04ac19a807080cf02842b1829d024615d42d585851106019c08e82cb041e13140948333086a026c36a86d310921a040b782eb11261cf41208a8486670ea439f412991060a7407d8331106e0ccc57e8128841f02840918067023a0b2c2b1829d0aea16ac2c28669041e2bec1ec841e8cd30b2c18d833115922bec1d483d9886a026c369868102de223c2278a8507121f221d4c2cb101620344e582410cd1019e1268563053a0f6451182bf0afe019c00b8997031a062c1d44123824619fe53d863f8ab218262aa88228a57242c1ee830f1485048e09183718e5a06462ac874282470284026812310d216ac29581910eba2b5c21a88690b561d942388563053a15dc1fe838902461d741ee8761092619fa0c8c0a1009a048c29588690b56175c0508123053a158c2bb84c506e210d412085590f9e0f740c8452b90d216ac29587630eba2b5c3b284350ec213c446844798a0a21844408479121a10222ebc559103d14ae43485ab06e210d42ac881d103e09044e2816f14650dc62ac880883230e240b78a2a82470a7407d839f0d6e048c44480cd03220dc228aca490b650e661cc833e883f) (ReplayFast.packedGroup 6 0x19404f800901aa0a7c00980cb06f20c740c0853d0a7604a60948b18830324fc0c088d48253008426885c081970a64101854903c1004e14f80d5073e0ee41db836903ae10b41ff80130252032a0ebc39f077209dc13888cb0c2e06b429e8a0705e9002604f8a7b0012002c04f82a50236075c2aa820381d620420ebc09f00ca112208dca990302237a004c09f001213bc04fc001001601940eb811b054a0de447580070402027c05080d503ee14f42a2893f076e019c2c9827683ef035404881f707462c620dfc9e7163e18d44058a371019046e0df800101aa002c14f806505b60b3408d806b11b604ac0b6c0df02c2239a092c85904fd046e0df800101aa002c14f83310082019416d82cd023614ac407411b859a05bc1748639115618d44408859014620e42b680eb09261f2c2d2827d094614040d9848b1015010614f80d5073e0ee41db84230082049400980cb0a7a09443dc83cf140e0bd408d81ad0c4205b40fc831b090a080a065c29f012207da009c013019504960a9844080830a7c06a812b024a0104030809101ea0e920dfc1d7037e1d9a0ebc001001601940eb82a506f223ac0038201013e0b4c16689e70c6a220404d82cd13ce18ec32588eb101620343e585050d5d0b4e3be877f0eee2a6c3b8409f854a01ac2688953067e0c1404f4201800e0e7c2b08a57018a234c0ae84410696108c0f7ca1112fd075e2a789808003002c00081ef168e200c15282d30eb6075c03584d10401075e0f780650eea0b34000880500162d1c40182d30eb6075c3fc841b0f91075e152856103ad0b4e00085be841b158444682c48403223429e81b1155608320f7c001138d075e2c88577030313342d9416d825629cc05381808253093c16140098ed215243b3400182520024166800100160a94475880114f21ffc28289e70c6a21644408a1d0b52102406f842f0ff20f34003caf9000d02ae03584d112a60cfc1b2809f873a021c05581d704010026000800b054a04a4166809f00120f541f488eb14f205bc2ad816d057e047416c856114ae15dc3e987d109260b4a004c09f02520b340058001054a05bc2ad88eb14f207bc0048a7f057e10d408e82d9901a274440540098eba1d94004876283df0a9447582cd0ac2295c2bb849303de1f4c3e882d38f9e082e11e820789e229620f7c41702de0b3418989ae81df12ac27883890e71027e000800b054a03bc1ea83e90ab605b457385f1013e1a0c52b863282db1d7452b875481df04a4166800100160a940268ae70be2027c17b8a7f085e10d434185610f720f341e5826f00862a3204fc0d112c10026204884703dd00060b68129169a0b34005810906660afc2a687f10f7a1c0c08e816f163e279c31a863b10b218b444082d30c220ac415782d90262081c104820b01de177c2f085c3001216e403c8387000208ec04f4333853e15341994165887205921b9c1ad04ed0cce30b8b2d04ee09c41298b1a862708f4595423786ea0dcc2d44129801601943ba83dd054a08dc3a68129023a0964475877f047a105c0b782eb0c6a220416982d90d2d08de032855b0ee9032e14f80cb074e03d4093806b0dbd04a614f82bf049e185c3f98aab01961aa2066c1ab035a1aa2005c06500161de43a081290ebe033440d854910320a8c19988d910290336066800b02521d7c06a874100ca1de411b841f0f2608d415182cd1026264c0d186350c72216430386910c22205406f87b3024e245440b4237801608da094c00b024503360058b28807f019c139400b80ca0f0c066803f001601941f5862b059a0c4c3c78635110219b404d81288cdb262c42d431380ca18ac166839f0ac20c4a315c7830b7715443bd43338abe0cca1f5c0cd00ca11241668065019a112401f800b13ce18d41f5844d873e158418840cd80ca03341e1c72f001600fc1e1844d0e7d14ae58f811c889b03ac39743c3859a0e7c2b089e702870c4431a40cd819a00fc00580650786113408e82590a56161c58f875d1016261446a823513121ecc24984c50c76203440487cb0c96050a2c3c69110b218d44c9452b963e1dda226c41f0eba03ac3a6441f81aa14aa1e1c0cd07860b3437f83eb8ab20b34440809b1011055e15b815705750f0e03281b6819b00fc00580cd0ac20e7c50380d5054616444ab83b90b2609dc4658271006e0e9612882f4819b002c01f8561073e01941d2874d059a05bc4f386350c7a2164440898b0d021d8c42882270eaa0e241e189570fc6033434a825b023a2b6c30843c3873e103c211842b089a1a8421787ed11150e96005803f0ac20e7c03281b7059a0c4e37f8311859a2b7212dc46702d506de2ac877a82d7096c45a40eb859a107a01fc16b062200fc075876f101d03ae18882cd007e152c40486f9086a0f7c04d86d50da61b3c424862b0cda22ac13e869101d60f0c587856d036e0c4c0ed896c8623019416dc7310f0100fe01f89b105c108ce51885a6844f2114040403f807e05ae04b8748807f002c1cf83bf05b601941d2854b0ef60b3401f8761103a03542b283b70772108c2158b091116094c128867513ce0c1c31c8a750f9e22ac3d3403f859a06e425282270d222c3c31388590c4a05bc2ee86350d9e11ec0b589d90b4e00fc18884390c8208ca1d2c39f0f021d9c16680d5076e1f7c1d288270aca222c4f3863510b2))))) (q (q (q (ReplayFast.packedGroup 6 0x1484099814b071a0e0c28340e58da2192c063c23d0dc9030e2bb85750b62134a05ec7c30e761f5a058c997056627c2055c4cf09ed022e2798a58810704dc04a4047936a09342b188370512164439d80fb01e6220c0c485b103da1ae4068802f025611643f581d1008d017658d8748808f06bc2698037067100ee2b38932805300244cf402790b2220400a89d30b4900261d58027011600041d58215004e1c342a980090ed200ec01480010756085400480270aa61da401d870d07da030c023403b8e1a0b1c16582cd0e9e1d3412a856300761cb414d805c80770b4416782cd07da05d43ab87510186105c14c81a1046a06640c28173021e02c4071803a804f07f40138164808f0bdc4368417008d01ce4238a40804f0b2c08e80010012154c0138073059a0eac041851505260922041c0090aa60b1c0008027030202ac20b8197049e0afc13a80bb151204b40ba8235030901ce165811d032e02ac028c24f0269009e16682cb058e047401382a1052e1cbc0d18ab8804f093c0cb827304de02ec15f872b0f06059c41b841701be244c2f385e9009e18e40a4821305dd00261d58215004e0394556855300a20a8414b800900bf0b343c140518756009c2a980010e5608545568051049e0bc2028c3ab004e154c000872b05e20eac013855300021cac0b284170aa60eac01380510e960394000872b07da05d438482c7059a1e0c2b182df0516240406f80850186244c2f285e70bd2199c02786390cfa21cc0a482ef08a225f407e8073045e0dfc04a805f0d7101461d58215004e0394556855300021cac0b282c705960b343ce8783049e158c14580df0186105c48989fd05961e7412782c7059a1e0c2b1828903660a2c06f83ed02ea112c21a881100a21f5c02c8235123500ee01d80f080a315844ae400981ca08540138aad036a105c3a582970f0601444168241001101463e08707052e1e0c028856b0a3208d4041405182ea0fb433c868510b2220442485cd0bb2014411f801280a3031c028408387da0b6c0ba845108220bb431a863910b222043038083018e004c02a89e90179020e31c85e90c6e198c31a888102ea0fb417b8082836b009c00085530e55042e1d380fd079d03960138b3e815715344174027800207f40268027061602140b1810b054202ac11e88eb102d02ae0b382e90c6a2204316885901561de415081d9147e205c0da82bf01c906d60b382e90c6e17ec31a88810c5a21640ec81b501cb1e4c00a80e5055e2bdc4e589d70562169c1048133038210f43228600836b15fc127833104de2d6405a8813057613c410282168157158c55888630155058e16382cd05961de4092c11d049a15fc15f8a89036a0ada085c74102ce04943bc823505ca059c06186390bd2241431a88590f5a1f8408589dd017e227a085c10b07b504963a080c302ce08d417286390bd224143e68125057e1e4c0b38741046a0b9431b804f0c6a220437a87ad0b0a007c2d2840f0b2606140b1814910ca04cc03a80790996141c40b412583ae265c019885501b5042e3e686350c72181c09280df021607740d981b90d3a2052185c0270cd10bd61268273035a06ac58d865101fa0e9c48f80b904562a5a178c16504870b2c08e402783fa05d41f6804d02ca0b1c165811d151204b40618417030a051411e82350bee013c2f486150cf6045401383ae836b075c05a830a82cb05d41f680c3082e279c17a80478c7a1a040ba83ed036a0bc2009c237113d00261f6817505da18f43408013082218e42f489e50c6a2204121816508961c642178435008e1ccc004404791021a3402387a90f3e190c3da430b8ac60a5c4cb80450066062c4f042f782ea05cc11f886a85eb18e431e85e90d021f1c08a424384860e3c3f442f187da114420886350c6e18e444086630bd2020a16dc175036b10e453040bd83ce07740dc81b5017a1a6c2ab84bc81070fb44f28237022a0ebc4f182f101050b661268293066202d4586418585de0fec0a24083864600241c9865d0cb6170c285808280bb15cc145876501be030c11e8913109e17fa014c72d02ea00a43b2805d11ae0ba2014c417018605d41f6851905d218dc31c863d009e198c2f48681029200a41d7405d882e030c0ba83ed08220594228801312420e3c3aa84d100ba17940c2866080bb1d4436e8881008d00a6014805c804f009c02e42d389f214ba14cc5e90c7220fa141c0b30d1e247a13bc1ab035a1aca129c5690fcd080e346872483fb000444341d7849a0a5c138418180021534394409d8a06194a02ec3ed075e114408a809d13c60c8c1c9805d02db174432f40098b4a00242d340cb8c6a18e442c85e904fa04540d9804903f901460288114812303a4141404189a2171a009c415070a1142004c4390a0d001e21985a68003019400580010dee001c40d804100121d7c06a829f00262a3c2a4881906f2032c18e8128808300040038b208013000459e800780ca00043bc800b00121d7c003829f01aa0b3402080cb012204ac0b681268233037c47340cb853e1bdc06a8a8f04a609443608061154d002600080650ef20b340058009054a0de447580ab902a205c51b863510650026000830a800f00040328779059a002c00482a511d6001c40b8a79102a02ac3e6849f0416204a055c2a50155027e11e892a80130464000c0010016) (ReplayFast.packedGroup 6 0x218c0b6872715621c84100872515361c7a017c24d03da07641c1838f008e200c382882f01aa09c4139833102aa07a409e8827081600042138875077a226c01b802f0632056c171822d0922122419780a283d308d406a8001084e28f437588210936081c058c82b0b5e29dc2cb4047871e07642b180470e76002a023c25f03da0e0c1c78047049a158c37481d9100a0e1c41480d510d22354416829d04e616cc24984c5104609040518067016200bc2a184f105561242023c24d0ac600040f4873b11062014416849301aa09041398823008e13c41638a58871f07b41c1871d0e521cac092816d0e420e3c39283d90e4e09041ce8a990f86124c38b8723074b05bc1c484f114410e760b68721049a1c7c0ff839314d609c21c9c0d7019e1aca1c7c563071e1c9c2d58574871f05b4390824d0ac61ba4250824107260e3c3914393873e05bc45c871100a20cc445a857f07230634588438f8a0a158c126871f08f20e1635280c6870707641c182f1027a0e140f0838783d2002a09ec56302790e1617881d900160bc41c181e1049a1ba40ec888309262b8c06a827300fe154440f881d04821f0c03380a30a8600bc279828909220b1c155c50105550e0e1788001070607a40f043838706158c0f04383849a0dd40a543778b6215d21bac4a104820b7628284f30a3a0aac35282c705b9087e25184970f9d070642c862d1102005415785a5043e13740e0850f0c061a8a1b7c1671191040e149856702050d9e14983670ad209bc1388617136a03f401989e086d313940c9846a848f15fc15f824f056e2a24149824704de09c430b89b5006602d41aa43678526178a123c293048e03b21b0c643044e10bc2a186190b510d1e58285e485b30b1c165811d05b22a22092c2c70596049219fc2c7059a0964544824f0afe0afc0288331056e00cc05a887c8383070400a433990b21bca0f6c04b119d04de0f68136850b159c142403986de00e2049c3f3012507fe2b381fe853b0a7435b41cd93be07320dac3e114c904de0e58136807300e40da41bf859606fa16cc2bf05b107de14f81f68667159c58a43198ace0c62196c567068d03ce2d780f286430b2c58f41ff84ae07fa034c06906ed010e0218a5c821715a408542db884e1e1a112c56715fd088618f8ad283a708940e9417380961534467413d8ace209a068c2550afe0afc544829515e60adc2f889b500a203440c58353027a023c41d40ab8e7e1a343bb408993aa1efa025c04b00520eac4e385ad0aae02ac40e8089103e2ad426688530e46257c3bd8ab910120c7407480310f9e287c472866e8157155c01489c70b5a012c3c8855b0ec102260b985570052271c2d6804b0542237c18988090f9e088439180ab0ef62ae404440ab8542158c43280ab05b508862d688690ef62ae451b8635064100c626685ad006102ae12680510fe607b44d34031872e02ac55783370a6e0884018431389a22442185c7170b221d5217bc505092a031a178c5510e450b7e0a5882c85b7027c08e421392de08f456641218f7e22f44a0404b80961e12064c5ad0afe0afc2cd859906da1084159404b938e00a402580c9021207441d58213023a00a42d6878b0aae04820b6c563052e1cea090c81d08fe207a064c02900960eac06481d10b060482064c9c70052012c16d855b023a16b43c5831f019205b412442db8756084a124c5ad0e46207c40e88690d1a1dea064c76508fe03220b6c235059616b422281a300b61c9c43485910efe157c502882480b7068c11a82cb095a13c44c486370c7218ec2fd86070c961c4c10c81e70a4201dc1b0805b02da0e42109c5ad0afe084c2cd859906da108412442b389fa138411f424989fa1384026823f849e0aec0ab800d002e02d45524213857e0132064c3fd0ec6157c2b8404b8096059c0258213019226da109c04b021200a44e385ad0756084c11f8755045e04741658248853300640088a2684c7269c0198189035d09262d68167046a0b9431a885911e21dc434887b30fa108fe01489c7075601341d585ad021208bc101811c845f15fc15f824f0b3616641b6842109f20064008801b035e036c13a42138426098c3aa42138096155c50d881e84071ab442789be82c30b1c12c857f049e2a2415b859b0b320db420184e10759012e2ad804b110e271c3d981610aae20720b0c02904060b340b082810f9d05860148557094e16b43b082a30b22237c29b880907ae0c3c10982bf02c20472109c5990b360db427c84211611058611a81b910ce0ec40b085fd0e01080e2d6886907dd012e2ad804a83fb1c9c101870e809707f401489c70b5a221c109855f0b22012a109c4d312220a8c3b2874d0d1a1d8a0fec029138e16b42b1886910f21c320fdc759102107a62d8886882430e5c26588b7066e0cfc090803106ce27d20e8c58308c1044608886388393253c17341118bd2181c08840b18ed20a8c16382cd0f06011c05841c1855e061c0e041b580aa016435841a18e9620b40ccc8290d1a1e0a0c2c2cd127505c60b8805712b106064e4876882e70eac0264165848224920a5c551103d04de0e481e90a6614d427c8516826b133c1228135039207ea09ac4cf048a1e6c04a40fb8aa21d0a017c1d1039e1fac0d7802f025503ce4e1842908421d4c53b832c81e30aac31a863b0c5a220432582b10b4e)) (q (ReplayFast.packedGroup 6 0x22e04488230ed2022c40d87d7102200040ba84b300b2030c163879701be068c0c240c3800205d414b824d0ac612cc02c83e5106e0a2406f81a3036606c4089408b81121f5c000881107ca208c2598769052e158c02c81d90186018414e882c8113016c00081090aa21d84044856101161d0c150811b153229e41bb849315f2207440f82a50299022e02d8089073e1f3c37d800102120164086877b15720534045881307e605d40f6408b8f9e00042c1881f097226b412086350672022a086c7cf00b2158412682970386220c1bb8493103e059c4d682410c7224bc2f48607032e07944f881b30176043414640899012000415187430112204c21a8169157223d20b4c80900020a8c3a1808910261f3c21a83e502d22ac433c881d0cce0d3a044c2a110122a8c53c881f103a0aac3bd8ab901110aae1508a79103a1f3c551881f093e158c152c24d047a0b72151c7cf0002016440483e50546204c0ba843500e223d43bd82c7106e037c11a895885471f3c000805910120f940b382a30ef62ae40748a4e8547158c14b888306ee124c40f829d848204444d642878b96251a13bc7e30be509c612087a312461762124c44f0bb60caa116c74104171cfc461872e83fb1d743a688c30ebd07de0fb8ab100c21d1a0fbc1f70eca1cb42d8885283ef158c1268297008a030c1bb8949003a2a3c58c401d81ae033c00e41ed91ea28c452741e98f521db403887ac83cf12cc44e41e18346212a0e1c56302562c5c18d41b18b9217aa0c2c563049a0a5c41b828d058e06cc174884d03c505362b087f682570e7c062899d06960ffc0f7412987e60f94403411f80961d6a038c2cd01d206d202dc04b1649002e2bf82c0800300040058b6680430b3c0e1400180b6008400081290256208c0388743054a02f2038c12b0042016c0008129104616b44348ab90ef6109c038881d0abe1ecc3c5873b103e12e412082870c6a18ec42c864b04fa06cc09f857b0afa1bac584811f127904fe21388430fb613a42a1839f0a3a028c4bd40718016008402d80710256000409488230b5a21a43bd8ab908e21a3434882490c462104317814d023a0ac434886231082067c42f813f04c105362bf884309f2067c2ea8261017628f205ec5ad084e0c4c05e873a8257002c010805b0ab201c2094c00b0042016c2aa80718ec200042a887690b5a109c03882a5062624fc05ec53b0a6e1f6a038c0010aa21da42d688690e9a1cb4038876310a2157c3c5830b095a02c612081dd0ca901c600085ad10d21cb457a874c80c316c452a405b80160132010c00b004100fe1cf8ab30ac2257c57c8a3a80431c342ac8722801707b4005802110061ca406a82950686000401f882b05c2011e51e84270b5e29dc3758842807f20843c08001059a03542a8882f084e0ef401bc2fd005f12b40d184f11312136c237402185461c7415180370e42008439582970e1e0b34150870b005e1c9c4f387b3030a1c92017c2a30e460a8c01780370e420a5c150870b0a3207f4120870f059a05bc1768637000612b40d184f1007e2804237402f854600dc39080210e560a843858297072609ac02387270b5600bc21584230dde2b04585404782de1c3c1668519048207f41768467007f18ec32586390c0e12b412081a303ba031c0ef87170a0206cc3d040378546008439582a10e160a5c38784450b5a109c017826b057e2384388853b0ae21c8c1668281007e1c9425f8726805f166c2cf853f0dde0dac1da402185460bc2005c1ed005e00dc00588030e0a1e0406a8001088a00844178427066228f41db86eb023a2a3c3a48821016200fe11a84ad0caa077402d402183c2002e01b802f008e002c01f800101aa053438480210e9500fe00080d5007e01c43a380bd0aea29340fb8545076e018422b812a817b035429e853b036204a2038cabb00e203ec06a83790dfa008654783b700c204ac22b8591004214f40fb406180d601845454071807e03542a887bf0e861bec3668a8f0d8a0edc20784f50b11002e01b8047005e0764038800b00be035401f814d0f0620b434688290abe1f0c05e8823097209044c481dd89e2068c31b86390c76000c303864b08de079c1918520829b1cec29d88e080bf0cfc02f407183b200dc0058037008e00bc01f8071007e052c01f8abb048216ec2a88655103a18d43e1833909721f3c045c6550c6a22042d285030b4e18ec32586370d8a216427985890a420fe41af838d04fe05344a1403f81aa0ddc45b853d0a7600fa038c037008e03540178abb00e21dfc0dc82350b0e0b9c3cc86350c72093c42c860704e613fc0cb80df12ea0772038c2410942022a032c68d048213b43bd404783da00dc0178775059a0004023873d156a29e440087fd0ffe125410540478eea00041668ae1100a1cec2af87ff05021ff201bc02f03da1c74394870f059a00dc3858a790e4a0bc439588eb008e1c9c38880650e4208040df40658b5a0c4c46f87230e2e048438f404780a20cc40678276806f1c3c16682f10e5600dc39283d90abe1c9c12085770e761c8c24984c50e420e9438b40378e1e0b341408722805f07b40178037008e200c06e8748808f00dc01781ed008e019406e874b02da01c2032c563100a1cec032404783da00dc0178ae101ba03ea01bc02f03da1c74394870b0ac6293438b82f10e56) (q (ReplayFast.packedGroup 6 0x1cdc3e5806106421f32030c23502da2bdc3b8402b80c200ac039873f01171d040ba86c880e70164094816700e60a8c1908a4f01d21de2039c1670b56158c14b8865092608d4088402b80c204a4015873f0e8e1d0421a89a902ea01ca015c061025212e402c8167066a24a4176810d0c6a18e431e88810bd2181c3408237022a27e40f2802b03d2022c3ec87ab01d20e342e988070282114219ac24115aa0c84406411182220bb2151c1a91011022e3a3880d0efe01641f280e902ce23ec3084061811605b416e8059054601840b389bf065618d41f288ed10b21a443bb432b85d2109c2d686350c7222042f485a7022a10bc05d845b0ce628f437583950612210c27c801085bb1cfc39789bf01d218d442c8610854712e402c816d05460f9440681670482266449442a380b20b74406877f01d20a8a16ec059015309040b384270b5a0bb431a8639110217a42d38115085e02ec22f845b0ce60d94054839a8117022c14542ab80961fea145c04b0f91098e02c8167035308d44938714833f012c400408b80961cf43fe805909661cf42db87fc808b01140d4804502ce0b740c8819f011506a639b81698eaa05a43e7413f834a2b32038c75d0ebe10d40ba876a800b15fc08485ad084e210c18c853b07460e842b8807109f613e41ac80050022006c36340718926134c09f80710eaa06743e7413f8e8e1d940b4881e80e315fc03882130e5901c602c824105ce18e431d86070c9607940d9813e808b06a42bf8109057e093c3268129008a098c03885ab06da16642cd816709f2108c00c8011139a006c55b863300b203a411a810c80e315fc15f81a90c9a0424127804504c601c439b87cb0fa61f341208b0680e315fc15f81a90c9a0424127804504c604a4038874115aa201c02c80e902ce0432038c28b0e8e203402c80708517088414580910e7d0a2e0ba805904821dac49484351331098e3bd872f0ee21de4259805902ea0782022c563052e265c0eb8045134e062458841a9809a04240d4804b0e7a1fe43ba87c9146a0f9407480590ffe098c3fd87b302ea10d43b5880084c71cf408485ad045e20040b38241021906a612782bf0ac60a5c4cb826303ad015e04480010596015c08e41858636297a0acc0c1136d015e2bf82cd021205640c280570ac201341cf831904020a6c3bd874d0fee0c6c3d9877f033b08f40d48acc80af05640c282cd058e0cac02b889881c71dd4429880080af0b1c1668159030a0aac19582cf033a015c07181b70ac6214c166877f101a0a2c40b40578afe0c6405e853b053615c43bb84cd07ca059c02b877e833b0b1c1668159030a0cac16785850b5a16ac0ce880d150e1dfc2b1828b85360954558828b104906762d680e382ce04a402bc23d05de009431c85e901822b3408a810f0352067402b87b10fca038c404432b8e9a158c14d82550ae600ec050873b0ebd0aae0c282618096079e01e875a830b1614150812500bd056608482ab02b2079c39b87550f9e069402587c9065216ac0c287d283cf04241558159042a09840f343298afe0e7c18c856111be15c41538255025622d423e831a864b16ac2eb42c18442090416043198b5a258a160c05902ce0bbc4978639034a17a440980c10bdd09864b7839f0ac215fc10982c10e8e059c06085ab04c21f6c191861f081e0fcc50b4215842a079a0acc2cd058e049454483190dc6229c2d6815900961b7c1cf877486471d043a3842710861f6c27d84f9115d0c661668125057e0582185c77b05e315643a642ab85560bc439b8755046a2c02178c2ab03ce15644b782c10e850b763968761096601640f041e78e5a079c3b042c1846a2b32155c2cd024a0afc39787710eee05841f285ad0b56058c3bf8175086a09042ff88d714810a9648380008547059c527429d91962c32044c08905c10a36025880482870e7c0a182e885170c3c21a83f302ea0b1c144828b0366037c1e4866f0cd6199c2e685dd0cf2044c227832508f508ce166809083f71d541f9875e825304a43e6812907c21f2a0fbc39f0ac2031422989f683db03a40b38870838720943bf82cd131624220d8c42f018905c6025873c811302240b889c8830b090456641718aaa02220b4c1a50115053617e897e81cb0e8c545408d93ca268459b408b82ce030424e82e88113016c000810901121da4045808d029a0c6c072874b054229e2072c0010212016c04580890ed202340a6830d0f060b341cf87d7104612cc072881b02ea231c08dc3f300b217a432485ef11d20ca2072c7d70966000416683bf03f620b4120816703ba0bb2061c88110b208cc308408d8ac20e7c1df8823049a0a5c0e1888303f6124c416808d0e962c645588af901ae033c41480c50d7214142178901058e03942d4408d9106124c3eb882300b209040b381a3125d022e04487d710461da4000881101161d2c150808d0f06017c07480c30f2e206a061caa314f220b40908828811b02243b4808b0e9620443eb88230186206c000843505420f945588829061e023419a40c38112022c3a588110fae208c02d8001021207dc55884ab10520c3c2828a4710c20e12045c0890fae0004408805901161e0c06180711035030e3eb8811146a20a407482cd07ca1f043fa882300c220b412080c2821b21ac08940c389660b9c0b886350c72216430381a7113d) (ReplayFast.packedGroup 6 0x8f40b38005101e0004149878d0f0101460028821078a00140288819101e015c048c3210239015e002874900a2206400081750faa010c41084b300b2015c045c235034624a202bc24f011215fc0028749000205d44078b310faa0f9421a8057105601643828109058e0b3416882cf15121e0405b808b0ace29141488b1103660aa451e819714ee078c2ce860b081e2692045c0890afe00143a4800102ea2cc421a87d500b20f9438187bd104e063c18785a10a76046c12485090cfa0e2c0e64057800200143a480930fa9014600287d500021d244108051023a0b2c1314051800a20841e280890afe0014021842710421f543a484b300020164051880f02120afc12780f30b3a060c41584d709d209040288827091606cc0f280570c0a18343c04057904e1c1409e8225090e2c442a182a907761b6c1e94051928214142e74043938200160008109011200140458091007e080414d8a5f06361ecc18680510ac20e7c02b8043023a02a4091886d017b18d418881b681531d843ab86dd0eaa1d943af80c90e99010e0b38043028606da021c167073e096c2bf87550eca07ec3af874d07120e7c50382e9106218d431e842f10b21a0436f87ef1242151c2078042807f16b446f829b007d0286403880b10da21ec4e5409180a2001402b8089000202f409480910b56214c0fe830b01520182048c12901422ac40868111101a205c048877e821b04343b84111956201841078175086a290433c8881160a1f62086c1290f9602443e640a196ba2bac2ac80a0817b0144045800500ae022400085ad017a0a6c090810d023a044426685710a7614dc18c410d8b5a15fc0868319099a14ec2b841218abe131c2b84111884e04840888770824316b4090894700c1048642c86250c6a1b3c2d38a1906f504463bf87770ef604843be410d817a0a6c2d6857f063214ec2b884c7061604343aa87cf033a1f4a086c10d101a1d941f280a981d202a2086c0e307ca03a408680a90ec104361f2810d033a1d8a086c30f078e2502071c809033a1d72028c08b000a022415080b1040202240028a3f00a102761c08301064d01460448005011602c4028809d008a047204ec2a115de007419840518112001404580b100ae0004028811d013a1f2c3e689a902ea273a04ec0b102520434071847102220c84404838902ea0c8448387dd0f521bc43bb88310c6a18f4064843311021a0418a85a50832190404e4111900e23bc3bc410d8146038c26386c281c71b2c25584f1047a081c548881480a302c409482a1057e2bbc02888cb035a2d645aa810d0c6502c615080bc8117022c13040a982ce030447e408b800a015c0448001011602c42b08863015222fa064c4ab07120fcc48386350c7220c442c862d1102192421980150c220abc2d2832701c2061c28183008153012c3fe87fb100212ac05440b1800a0a84044828b147e29e40cf81730ff21ffc54d87fa811700141508057011200042d688df0f220a2c02587f90ffa1ffc09088ef01c500ae3ff88010d1a1dd2002c08b06e2022c000808900ae00ac00285610212012c39e80b10b561ecc46f831b052e1fda058c7370e8e08843a08743015313c411e8a90800b16b4054804b000a1cf2054c5610e7616b40648170811700ac04480010212022c2d580a9022202c446f87b3054e0c6c09541118152022404585ab0056000408480b111be1ecc14b8184816302a402b80010516012c02c87fd0ff605d40d440a98112022c2d5802b00ae0004054804d000b001408840a9811200ac4af849301161ecc2b0873b0b56000408480c9052e012c3e4822f0ffe1dd402c811d046a0ec2045c0010056015c04480a902820474058807303d206c404540b189721584058839f140e05a43e687d30d0e279c3e886350406030c3b842038f9e15841cf8297049a04ac44188df08fa00de2a3858b006e25fa0b4c167073e158402c8169102e0fcc4f38a4f0c72037c3d7811a82d301640b3810904820bb431c85e90c0e05a41f9827113f20c3452f41698482059c17681dd102502c625c88bf0162080c4004141821205040f4832902d206c419287648363059c12082ed0c7a1a0410a83f304e2290418681b0842b0b043af41e9897222fc0588406828315fc2b08109049e05041cf82ad140e07a41c8806683d315841cf8a07049e0afc2bf899704ea297c588825b0635050625c88bf033e02c602c817304821ff437687a50ff617640ba83f307121b6431d89290ed6147c17f846d0c9610e421982290a0d02a60158089000216b405480b1009a04461cf8a13084e0ed41b589bc8163158439d85ad052e02c4064c39f1566284c21383b504d60dac2cf40b1809612e445f87750ffa02c440040a98b5a04240648329042a22fa038c8070ef208d457b4045901a0c8440b402b80ae02240008045023a00ac038808b91321d52038c04b00e202a439f873d011616ac28c8445084e0c8c2bd857d02222732054c02b0152059c0a0837b0c6a22042ac88091352204a0a0c75d06421d7a08ac059035104461ca827b127902a602c80710056013403083e502ce0caa038c02b015204a403980710e7e1d04086c389086a20c2038c06100b201c4120898d0c6a18e444086071352256c40940a980560dc40158059009a01841f280a900e7175c3b24061901215643ae402b8056)))) (q (q (ReplayFast.packedGroup 6 0x4028802703fa048c03088c3036d009e013803d057e0a8408e8045147e29e40df40458002002401e8167057e04740288027100e1de44a88a3f047a0112028c0050082009e00480010112009c0fe80510132082a028c0090245009e0028051007a002400082bf023a096403888f910da0b743bb86350b0e202c4c284c50f16009c2bb859304d6226a038c0710e81024e3a1819d0e8d02260498563011202440c8809986c60002049c00500a2158c0448091000205d41d5803d063e1cb43ae87610eae1d441f08435034608d417786350c6e18e431d863d1102000c2f486070c961a0405f843106fa024c2b885ab0eca12b427884eb060611ba049c235034610d43a886dd0eae0c7c24984cb07fa02643b2840909d6294a048c03d001200043a088130ebe069404985710b560242049c0090e82069400280010996024656a8acc8113001401e800900020afc4418125023a132c2628045013e028447c8814810708f43a3405184c200241558001007a0afc08e88f900961fe201ec009000a000401e84d100a2206c14685c70f060b34461886d1022113431a4051800a00f41068005007a13442e3800100a200241d4407b911a0982037c77f11862032034c2cd0391015e3ba82cd10da23d431a842f0c86262c3ff403d807a015c4e44059898a0a1202bc03d0aa2182201ec001001200f402c80570ed2206c38d88f100bf2044461878280af0164540800911e2015a02cc001000a002402d85b3099601643b4881b0e96220c3c182cd10da18d442c88c310220e7c4c58227105101665408005001216cc265888300af014c00080050012016c0848a5f062e0ea407d855115722074132877a80a700041d480518aa22ae447b8808807b18fc0028001007a134400485190b6627dc2bc85c7054207f201ec63f001214642d9800500021e2c28c85b302ce29ec478803105d218d4440805303321d2a018c2cd1579002601e800500ae16b43c5800900960144268895f063a00c42138005000204242eb839700d100c62d6878b09a2257c18e80311001014601e80050012000408481d10bad00f600280570b5a1e2c0008009021200f402c803f0082097c18580e3059a251c31286cf0ab2014202cc0010426002201ec009009600f2004c0050002042400480570b5a109c02c805f0eca0e5c0e8858300d301a41d9405f800a015c2d6878b00b21d8c3b08505092a000406387c506dd0166004800500ae16b43c5842700020424058816d057e00a408e825900b220943a3877f02ce219a02cc09f103a1d143be823d15ee00bc0a6880a80af0b14161824f0002010e0b380010212001401482df0002001411e82ef0c6a220402182a10082295c3e1805300be1e0c582881080a7154455c80518f7e2072021c005047a0bbc31d864b0c6e000c31a804310461d2c27884ad0346078429080c708de01241bf850505fa0d0441440439102216400080050aa21d0c0218ab90ef61efc2d38947103a10bc32188088087158c14b83750f862072004c00500020424004811d023e00a402d85ad00961e2c400823d137500a645b82a103a1002602d82bf023d00160028b67000a2084004811d000a015c021802901521e0416681d900a220643ea87f10e061ef400082a50c6a18e431d88810c92192c2d380ef0866014a004c00500ae010c014824f053a02242bf80a90f020b3400087d500a220641f9817500121c1438187bd0212279c04286390c7618f42f4864b0d0203bc4158059081e10ac3ef844b08a21364217837f0702086c0378275035a2c6c0fa81f103e601ec16980ad01060aea037c39f0176296c0874059849e02242bf800500ae010c01480a90f020b340ec80010faa014440c83f302ea270c2ce852514ee14a409c805d04ea02ec0654057800a1f54000874900b2014440c8175104212cc0f04029800a014401488028087001404482bf023a055400087d500a220641f9817500121fc438187bd1042010c4f381150c6a18e431d863d0e9217a4324864b0d02104c077805700a61e0202bc2930ad20bd405d80d7019e043c35580df0675014e44085a50b4e21641f981c1002a184424c850d08ea14240dd80e1013901460028009077e022402980f3105605cc2028803084e0ed4509836b0b3a15fc08e82cb0002241c31a87d5104212ac382823d03ba1d24054805080a70014044815500121c1400081091042241c31a88810086109c1cf8a1304ee0ed41b282fd06d6014c41585af141a0ecc22d80a7085e17142984053800a022415f811d02aa000448386351102002438287bf005e209c3a4833300a3030c3c04009800a20841e28051000a1f54000880f07ca022402988190012200c02b82bf0121015e00080a904661e02029c08900a200143ea8001101e0f943f887030f7a042402b811d0596010c049816700de1e040748951128e08c411d86250c5218c42f682af0562044c0878209025e02bc029406f8b5e109c382824d052601bc5478273077606b418484fb12ca0e5409b828902b6091456182e280df0a4c12685af01e6035c067826d0d56146c0e285390a6e0654037884309c2149c1088a6903f1024e02b811d000a024c41540a9849a0a4c14e4093800a0b2c3ea882109561c0c3de8001047a13c40b380f105d5015e0448051000a000412782bf01e620ac0b98803053a) (q (ReplayFast.packedGroup 6 0x5c186839f0056004c00ec81f0efe280c4124013959e09042ec86350c7221644408a370c0e1ed43be80131039005e0198816801f007c01280050052010c2b0803d0012000400e80170e821d143a38175006e0e7c0008109004e003c4e8811c806f15844788297132e09340eb88cb00aa035c338401d80b21f0a00bc001007a001401480250086007c1cf856100120424013801d041e003c08e80730482176431a888113960244568400f873e095445a82550afe00dc2358017001e064c06c8a3d02ad00de12a835709ca055c15d80b504a500760048029003e00942b0839f004e001401e8043000223c414b8997049a075c46580d700a6015400e80370ce901561cf818d0a8e15ec2be858b1182006a01bc39f0482176431a88810f7e19dc0c6803680a700040b3881715aa2054360818d02d622e408e4027858e0b2c08e857f04aa22d41b482b6804b00140008109004e009415387c3000a00a40008109004e0094153886f007a08b402982cd05e22ae2012c0250e86009c01285590e59009600280290ac601c40138073004a015400082410bb218d4440809b00aa00041208175004e019202ac563000a00f40148071004e015400040258002001401e80270052158c038805502ce01cc167824100ca0f8402b87b10fca1d840608acd135a00940cd86390bd22b2a02bc3e1086a023412082cf05a217fc25686350cce0bcc02b40658eba20240d289b880ab2b543af8acd034a204a029c20f00e6000412085d90c6a220404d87bf1015009e002803d005200240008109004e08b402987b300ca01a403689ed101a090458382410bb218e430386351102216440487a9048205d42568013834e004c02a808a80db00043bb877f048214b2034c001021200140048027007a08b4029806500521ecc4038ad503921de2032c01f0052002400282c7059a096455f86e3049e0adc0e98065158e119427187a080cb093c3d98045091e060c3d0405f8bfe183c10b4057886a18ec31e864b0d0213ac218835080a7000408480050012009c01e802900a6000400f8029001200142d580710a6e16642cd836d09f2108c16d8ac711862ada029c167159e014c16682d1059e2ae40b187770dc21db43bf877d07c210d41208505135a05dc31d863d0c961a0427581cc80a70ba431a888100a6201c4a7877880a701bc029880b11861df2029c409015500ce40a868d0ef100ae0148009058e0b3419f8259157e058412782b70ade0da4156401f803e00cc130401f807a0014014801f0086158400081710b0a012c01587fb0eea157426282cd0482176431a885911020d82021c5ab0f6d00ce002801f001200040848297132e075c3e1803301b60a5c00b8282803f00040148171007a00241558261003e012c3fc8775059a08d4583401f82e204242b18297132e049412681d7134e007c0c481d51626067c02582410a5a1fe201ec02900120014000810903a216b43c5803102e200ac47882608063109c326853f0af615f4016c7e3076a0c1453340298052060400080290e96001401e8109005a206c0328783059a012c43688050c6a297c4c58317105100b60148005007a000408487590096201401681a1049a010a014ca83000a00f40008109005201940188a5f062e03ec2a88813157220743bd893b13cd00c60008005007a00a4032804b0e7a015c3fd402d8ac20e7c50384c50f160c5c040802d03ee089407e8a3880532a0c002803d000204245718029098a0c5c44181f68053000408480050052014c07d80310385014e002803d15c6000408480290ac2002414b88cb00a603ec2a8881f02ca2072029c24d052e002416382cb106e0a2408e8a95056900f6029803d030100b619e8337014a01b422a802c80a72a0c01ec005007a0194000805300be206a032c563052e2572022c54308ce09da01ec00102120014004802715b200040848005005200f4408882d0f060904034403d8002042400280290296090400085bb059a154432a894f101100c601880650aa22072013c563132e0a5c12681d7134e062400f87c303a9007e14b8563049a269c047822b115220da004c00500020424004803d004e158400f84d10b8e22344fb804b0b5616342c981e712ae25fc1cf8a5f060e0c5c1078175008a021408e80bd06f5021606c801704ba02d40598547079e11ac1ab84e50882057c15e40458e9a1d8c3b282cd146e29b200fc005004e00f400480010212007c02581e7008a0a9c52f88df1532164c197897e808b001401e80270ac2007c004804b03ce01c40228001010a0474165807310da18d444089cb0112169c2178877062e02462ac881c81130c7c3b183fd050a1f0a042c39f000205d40028255116a0cb4567808502b2024a042c7610ec61d944b587c500a314140634045804e007c2b08090803f00140138561007a00240008109057e0474165804500a221b431a88591102007c1cf8a5f062e169c2d2842f079e037c308877d0a0a1dfc038c5ab0be9007e02880090002042401e8085057e009c2c2800502e2007c2c987b7127200ae025802a80a3011401e82bf023a0b2c00480010212021400280270b0a220c4788593003e25fc19780c5085e23d2022c0090002042401e8085057e047400280270ac216143a0804513ee15dc2c9826b12ae1172022c4cb098a2cec40a40278012) (ReplayFast.packedGroup 6 0x29c4020408393e60102040c987008101ee0bf804080f302040204077838e010203ac1cf008101ce18b804080e3144c020406f89060102036c511008101a6233804080cb072c02040618902010202fc56500810176261804080b71324020405988e2135202bc56700810156260804080a71244020405189160102027c48d00810136238883480971194020404788e2145a021c0010a961bea00bc24d01a215fc54482b7002e2a5413440418012034a01fc3a701ea0f4201ec1170166285201cc307060a298a01bc2d5018500ce2b2839f0a8e094413b40318c8e1afa004c56b001100be20e800080570b5c157821d0b4900a61a5835709f900962bf859a8043041c093401f846a020a00ec24d05262aa200bc25505720d9c05b8246802b0a4c09a40138a960002002cb530001000e4d880018012208400e8005001200040018781059a004c00b8427103227b41d5840502ce103c00a89e70c6a18dc31c8859009e181c00f882700421d240128149028e02ec09683b9060e00a40608766805327bc13a8b1b108a02e2012c009000a00741d580030f0200041668013084e20644f689e70c6a216400f88270fe21ef403a807704fa09fc0de81bb125900860d18688802f00241e28013003a005400480050002000c3c082cd002e20644f6880f12fe0c143b9859d0b3616d4294852514ee0eac20283b7017605d406789e70c6a216400f882705021d2402e8637009e18d444085a7019610bc223840d025a051200bc013002a0074002800901e620ac0018781059a0eac11e86550c6a18ec42c864b05ee209c00b801f901e101411340178002002400188950f01005600483c50012000c3c082cd000200741d58013057e047400a87df084e163c2ca8819118621b440784050c6a216431688810c220abc2d285a701be0814280842f003e139a00ac00900061e0400982bf023a0b34000801d07561c1400b8819118621b440784050c6a0edc13b88590c5a220413682670c22005415785a701be06cc102842f032a007e29c83ce802f007400480030f02004c15f811d059a00041d58705137e18d442c862d1102184400a8947055e169c06f81b3101e1014102842f156609dc3f783cf04da2bc2007c12d085e1032001c0091042003c1e28017049a002440c800102ce004c00e83ab0e0a001400f80a90e9208d40d182ef0c6e18f400186810042103c21587df0ee6009440784050ad2151c2348b1104a60ee418386aa804b0f84451402181521d244e1802100521672010c70509d229dc29183a104ee0ed44ed82fd104e126c237401f849a002440c8013003a0eac38280050002055415f82e9023a18d447c8881101e10142b485a7085e042c1e780ff0276103400f87df0b1e151c23486ab16222c0a00fc70512fe09dc182877311b9005e0048819105608f413c801d0fe21c0c3de800109e2005c054896b0e9218d431b86390c76068c25688810bf6181c325871300be08640ef84eb0a3a014410e818700f21cd401085a6802f002440c882b002608f4000816704f200741d58005063e0afc00b811d101e22e42b480e6802f004c0048155057e0bac4d9811c801f00040b380091042004c00e80050212109c015800f1056011c2d7839701e6210c48783b308b6005c53b8153010e0e841e28001021222a4009801d00121c14002826b04da055415f8277026a0b8c0ff874901da209c11a81a30366126c4d182e4801f00240008821001e06743b3400f847a00040b380091042007c17686370bf60014009801d0056109c012800f0239009641084f1057e02a43a481a3005e085c17e8205076a0e8411f400f8002059c00f82ed0c6a220412680050012004c00e802b084e11141d5870513ae272c2d285a7104e04f4280842f008a151c00783a3087600944c38b11145a1b1a015c427005314fc30d8772801f003c40740278afe0afc2ce402589e2059c174863b0c96124c26485210e92068c017892f06ba00e200fc24d0026002400082c70596055416c811d0e9215fc11e84f1034626b415b8637040a17ec10b401d8012270200bc5af14ee165432c401380120b82007c40512ed0026004800100261584012800f073e007a007c001000a042400780090ac222340098041003a00fc0388a5f061a0c5c0138016804b00040028109001e00242b0888d0026010400e803f00e2297c1868317036e005e3b187610e9a1d941668016803f0b3447a886d085e18d41e7885910890076002800f00121584446867e8027003c004856100f60012004c0250002002400982cd13da0182009c0130ef600941784009804a0014004801d003e00c43af8027800a00240188122804b0014004801d003e00c40098001001e0a84465888d0a7a09bc5ac80cd11862d5200fc01d003e009441185550ec1009600f85510ab21da200fc005001e00241508ae71196223429e826f035a19d42a886b8803b004c025800102121dd43fc82cd01d2016c00e82ab07b60a1a00ec005001e0c4c150804c80270014020800f800a00040848029007a007c0128043001e297c18b80130e821cbc3a28747059a1a1a00bc91d148d004e00280250002042401e801f001e297c18b830d0052010c00b802700261dfc166801c802705d41208013059a2ae409f874c804f000401e8029003e001401281670086003c0848a5f062e))) (q (ReplayFast.packedGroup 6 0x14400280d50002007c014caf30e61007e00280d5017a226c01481110012007c04a8001057e033451489930c6a011c44089cb00bd011e00086351102152c08e800f05960a5403a88c5008e1404197805280a3000413c80cd0a96003a027c17507ea22b201ec0bb02ce00f2006c00d01c9003e007877a80970b34027404784ae020201ec3f71205007606b801c807314fc054403589f2012a018c3f701f900a629d89fe804b0e7c02a808700e601e421780df089e044c1bf8978801f15ac11a8085001e002440f854f0ec200943ca80ef0cca0b2431a810110b2220403e827f017a00a44048033073e00b401b4029878223fa012c085001e002440f854f0ec208d413c81d90afe0afc55c807b000a02f4019803f101200a4159804f0159003e0078235004a153c3b080310f2a093c04282bf022a0764587854d0ada1f3c3fe83df07ea2024391839f015e0354310842304ea06bc42b818b02ad00960778665059218d431c8859115609fc13e8b0f0a9a037c01c87cf0ffa15b41ef80c510110066086839f0106028a007c493000212ec25284b1096e006400787cf16c600044d8801b800a207c02b801b074215f421180b10155006e000800907be0014083801b01220c3426f401b80c6002400280110856009c190879480330064007c00f0072217200cc0010962202400084a5096e12c425d801900ae00143e7881f073e002403c8087021a036404180ff01c2040c01a809c803300042588084801f0004258877a801700e44fd400980022d8c002800b01720024063802500261e5416589bf0c6a18b444082b1001e26aa005c0b90012031c0178005074202bc04480c0801302e40318005017a006406180090016029c00d824b0169006e03180b9000a03c42bf80bd0b3e1a64375400b80c602e400280bd00360062004c00116c6002405c8063000a0064061853500ba000405e853100e2024c017806100de124c2cf80f10afe2594069800b019a011c028808b007a234c02c403d829e00f44ab810481170a24135895700b31b9c450405182a2039a023c0b900c6001405e80090032030c29a805d019a00042988071012600bc24980511141002605c80f9001202e400884fb000a002e01680f0801302e407d8011017e13ec2cf800501e2002c07d801109f602e4004800501e214fc061808b00b202fc05080af008d028605c80c0808f030c27d80bf0172006c05a81530142011c0be40fb817203e61a684f900320012076c497094a1d0a074c51909f61754257829881a715042cb40cd80261d0a065c0cf01ae0102062c39f00f103061da87e306120d2c06180c10472034a059c0e907ce0d1c0874099801220ac02fc54b103d016e02f80b300e601ac02d80770c3a026203dc50500f5028e08b86748127033400d407b859a01ea044c0c5017202f406a80fb016a28f40658442810b1524411407b8d22129431385dd086d01a615f824f004a0db42cc84010b022c22031c4f909f60042028c0d301f6030c07686e6807f02f42ce4039800200fc002803901d602f44d84039800200fc2588a75000a09e455c869f03b6124c0dc81b300a22d8c02783b7077a14ec042803880a317e45b1804f8176035439183e703d900fe00081b90366022425884930d3e29d439188090146017c0278051007e01ec03480710cea03e40318399012502260dc800104f2152408484b10ad6076434f8a751012208c0b98adf016e0222051c4b114ea01cc404406d810a01b402f80a300a1027e034809e803300640784017857e005a064c2b11296032208ac57f0f2902de1cf80b7147a045208bc3071199045602f80d8822303541de40d9873e0362054c39f074614ec1268293014a09cc06a89490151025605e80ab012a0ef2086c07500d201540274107885e10d405e80b9018a02d203bc05b00ed0366039807910ee057406c41038846193a047c24d011d03f62a587ce819b03340658092812b0e8c183809480ef01a403b804e81f7031406940f5817a21d2079c2c911c503c605e859681df0b242c340c9826204cc06440e780e20b8a05fc0c7017e0042044c39f00be01cc1e580550111038e12680570a8d021e02f839f01cd00ce0228032808f021c02385308193038c2de401b8186034a00cc57d0af6004600c801b00220102044c0c5019201cc0448039066d03b61cf81ee8183030c06080b481cf01cc1e540e38002152c3f240e1947a0edc06c80bc81b711142da40d9888a110205ac45b0169034e23180b4819b05ec05a40cb82f202d2064c43f0169031e21080b4818b0e5c05a40c3872a02d2060c425016902fe21480b4817b109c05a40b98b5e02d2016c53f0af615f4016404f80be01cc02740b780be01cc51d40b596ae0002059c073007d00b616d802c809715ec025806d09cd02c6034805704ae151a040c075010225c414440af81aa255a056c36b0779010e1cf805f0a8d00ce02180328073010c01c4037808600da00ac0430029011602180448157010c13b408d80860232054c043162102960218a8c8143010c122409f80860bea04ec04306a50266021828e812b010c17c409380860252020c04306920d4c1aa800901ee1d4a012c2bf0049005e2388016806700cc0204045808a0102048c6570081023e0818040807700ec020408d907a0102045c471044502264c18040810b) (q (ReplayFast.packedGroup 5 0x1b409c801101d210ac013400d801a019c1cf80a50e7e0f8c39b4019802a002c00bc003000a000453a89890c7217a4455854b0ada1f3c1f883e3002e02f44ab8808802b002c0018001059a005439882c70002090c068802f0062059c04b8a7512a9005e00080d5007a00ba00ac2cd0006000439882cb058e0a4c126803b002e0472005c003000a002c00d801900420a4c00f82bf0486000400280dd005e007443686350a96220404d87bf0b4e202440f842f0ad2042c44880f701fe06ac00a40218006002c0098019003600143bd82cd004205bc14f806b0232236a010c77b059a000401783f510da0b3423980008033006c002801900261dec075880900b602da007c251001d007e30b88cb01960dcc02040198002152c149824d00760b1c04780df000a0374017806500ae056c00d801f103e023400c8049036a202200fc7b10df205d400083f5052608f417688710c6a18e431e80bb0c5a22042f4868106622514089879500461064064401b800a000400480bd005a004c00f804d008a006c01c80e28037001401680bd00662024000877b059a00840178167016602ec00d82bf01e61e52010c29f01aa01ac07a8020803f00140098009013200b405e8001003e0afc3ca823d059624ac17380330c6a18e44048859110222ac2d3856d07ce0f04017861101ba1dea00fc0050026002404c801b0196185c149877b059a00140658001047a0b9c0258635101222043df8076803702f404a8a2f001f06ac13a400b800600042a5874300160004007802f0d7e173435e8681003e006c0768235009d006e00083f502ea00a440f800500aa009400d8808805300042b585190c26036c16382cb022a01a43ca401f80161aec3258743003e003c01780050002002405e802d007e1a7c40f84e904821474282803310120f9c49a400b8e86007c007802f000a000400586a7008e002405e802d007e1a7c40f84e90ada090428e83e70a0a00a2023c743001e00bc000800507ea15b424984b701da1a7c00d8809003202da00dc0eb00361dea005c743001e00bc00080050c4a1a4c02383f50ada124c25b80ed00161a7c3bd801900362022023c743003e003c0178001000a002405e802d007e1a7c40f84e90ada09041f38809006601ec28288d10ef611dc2178569061a21da00fc00f005e000400282bf019a059c11a883f0c6a18e444088ab0a961e54165801f001202f4016869f103e22b40b283e7005300cc404401f935610bc165800500020fd404d856d101203b4043400f8002001406a801f00520afc066816f107e18d4440854b001e1e54126829500fe168a014c051000a03540148000803f) (ReplayFast.packedGroup 3 0x8b63002a002c001800d002e0014000800f0c7222ac0038009017a12d42b6801300621f3c01783e3015e2022003c00f0c7222ac31a88810c5a0014000800700620fc41ef802f0f121cdc3e580dd073e00dc3b840078002001c002856d0a960474254821f096a16942d382b10f620abc015842f025a081426e8345081a00d41ad8010801b005400580030032093c2bf80050002003c31a8639110222ac00680d701aa033c01780310ada087c25a854b013e002404d80431011003e4f382e7001208f404c400d8002001415f824f04ea0034198856d0926087c25a854b0e86003c0d681eb0082))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2021784 : (runProg 6 (evenMask 217) (s2021784,get4 s2021784 0) p2021784).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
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
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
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
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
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
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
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
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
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
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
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
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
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
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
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
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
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
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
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
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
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
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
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
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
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
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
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
  intro h14 h22 h28 h32 h58 h63 h64 h108 h114
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u78 := (R u14 Z652 14)
  have u86 := (R u22 Z1076 22)
  have u30 := (R u32 (R u22 (R u14 Z1514 14) 22) 32)
  have u96 := (R u32 Z1606 32)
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
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2021784 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4136,(R u1 Z3 1),(R u1 Z3 1)⟩,Z1021,(R u101 Z2310 101),Z3505⟩,⟨(R u7 Z306 7),(R (R (R Z1365 u25 25) u28 28) u59 59),Z2626,Z3762⟩,⟨Z540,Z1728,Z2806,Z3932⟩,⟨(R (R Z808 u78 78) u96 96),Z2022,(R u121 Z3149 121),Z4047⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4155 u114 114),(R u1 Z36 1),(R u1 Z36 1)⟩,(R u71 Z1161 71),Z2358,Z3572⟩,⟨(R u71 Z365 71),Z1435,Z2654,Z3823⟩,⟨Z589,Z1825,(R Z2885 u64 64),Z3953⟩,⟨(R u22 Z876 22),(R u121 Z2096 121),(R u63 Z3231 63),Z4080⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R u32 Z1200 32),(R Z2432 u127 127),Z3620⟩,⟨(R u14 Z452 14),(R (R (R Z1547 u78 78) u86 86) u96 96),Z2679,Z3866⟩,⟨(R u14 Z670 14),(R Z1870 u108 108),(R u121 Z2941 121),Z3992⟩,⟨Z940,Z2177,Z3326,Z4099⟩⟩,⟨⟨Z181,(R (R (R Z1309 u25 25) u28 28) u30 30),(R Z2486 u108 108),Z3707⟩,⟨Z496,Z1591,(R u101 Z2736 101),Z3905⟩,⟨Z758,(R u37 Z1909 37),(R u121 Z3028 121),(R Z4028 u114 114)⟩,⟨Z993,Z2230,Z3427,Z4118⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z4141 u114 114),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u22 Z1028 22),(R u101 Z2317 101),Z3512⟩,⟨(R u71 Z322 71),Z1389,Z2642,Z3776⟩,⟨Z546,(R Z1761 u114 114),(R u63 Z2817 63),Z3936⟩,⟨(R u65 Z840 65),Z2028,(R (R (R Z3182 u30 30) u61 61) u64 64),Z4053⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4160,(R u1 Z42 1),(R u1 Z42 1)⟩,(R u71 Z1171 71),Z2369,Z3578⟩,⟨(R u71 Z369 71),(R Z1445 u96 96),Z2658,Z3829⟩,⟨(R Z597 u108 108),Z1842,Z2900,Z3957⟩,⟨(R u22 Z882 22),Z2112,(R (R u63 (R Z3236 u59 59) 63) u64 64),Z4087⟩⟩,⟨⟨Z141,(R (R Z1229 u86 86) u96 96),Z2440,Z3654⟩,⟨Z456,(R u32 Z1554 32),Z2683,Z3880⟩,⟨(R (R u14 Z678 14) u30 30),(R u101 Z1890 101),(R u58 (R u57 Z2947 57) 58),Z3996⟩,⟨Z948,(R Z2195 u59 59),Z3335,Z4105⟩⟩,⟨⟨Z186,Z1325,(R u121 Z2532 121),Z3719⟩,⟨Z503,(R (R u32 (R (R Z1629 u28 28) u30 30) 32) u64 64),Z2753,Z3916⟩,⟨(R u14 Z771 14),(R u101 Z1936 101),(R u121 Z3041 121),Z4032⟩,⟨Z997,Z2234,Z3434,Z4122⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4145,(R u65 Z23 65),(R u65 Z23 65)⟩,(R (R Z1073 u69 69) u86 86),Z2330,Z3524⟩,⟨(R u71 Z331 71),Z1393,Z2646,Z3784⟩,⟨(R Z570 u28 28),Z1787,Z2833,Z3944⟩,⟨(R u65 Z853 65),Z2033,Z3199,Z4057⟩⟩,⟨⟨(R u65 Z65 65),(R u32 (R u22 Z1184 22) 32),Z2383,Z3593⟩,⟨(R u1 Z398 1),(R (R (R Z1470 u25 25) u30 30) u61 61),Z2662,Z3842⟩,⟨(R u14 Z605 14),Z1848,Z2909,Z3983⟩,⟨(R (R Z915 u86 86) u114 114),Z2150,Z3307,(R Z4091 u114 114)⟩⟩,⟨⟨Z155,(R u121 Z1270 121),(R Z2461 u64 64),Z3663⟩,⟨Z480,(R u63 (R u32 Z1563 32) 63),Z2693,Z3884⟩,⟨(R u71 Z739 71),(R u101 Z1896 101),(R u58 (R u57 Z2951 57) 58),Z4020⟩,⟨Z961,(R Z2220 u108 108),Z3359,Z4109⟩⟩,⟨⟨Z190,(R Z1337 u122 122),Z2594,Z3733⟩,⟨Z519,(R u37 (R u1 Z1666 1) 37),(R u22 Z2766 22),Z3923⟩,⟨(R u32 Z775 32),(R u37 (R u7 Z1971 7) 37),(R (R Z3099 u108 108) u122 122),Z4038⟩,⟨Z1007,Z2240,Z3443,Z4126⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4150,(R u65 Z32 65),(R u65 Z32 65)⟩,(R (R u22 Z1102 22) u30 30),(R u14 Z2344 14),Z3563⟩,⟨(R u7 Z339 7),Z1428,Z2650,Z3792⟩,⟨Z574,Z1813,Z2859,Z3949⟩,⟨(R u22 Z865 22),Z2056,(R Z3206 u122 122),Z4061⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R u22 Z1195 22),(R u63 Z2392 63),Z3616⟩,⟨Z436,Z1496,Z2666,Z3861⟩,⟨Z644,(R Z1866 u108 108),(R u121 Z2936 121),Z3988⟩,⟨Z926,(R (R Z2167 u108 108) u122 122),Z3319,Z4095⟩⟩,⟨⟨Z161,(R u121 Z1277 121),Z2481,Z3670⟩,⟨(R Z487 u78 78),(R u63 Z1569 63),Z2700,Z3896⟩,⟨(R u71 Z746 71),(R u101 (R Z1904 u69 69) 101),(R u58 (R u57 Z2955 57) 58),Z4024⟩,⟨Z970,Z2226,Z3386,Z4114⟩⟩,⟨⟨(R u22 (R u14 Z267 14) 22),Z1341,(R (R Z2616 u49 49) u59 59),Z3758⟩,⟨Z526,(R u101 (R u65 Z1703 65) 101),Z2781,(R Z3927 u114 114)⟩,⟨Z791,(R u101 (R u71 Z1997 71) 101),(R (R Z3104 u108 108) u122 122),Z4043⟩,⟨Z1017,(R u37 Z2278 37),Z3455,Z4132⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4137,(R u1 Z5 1),(R u1 Z5 1)⟩,Z1022,(R u101 Z2311 101),Z3506⟩,⟨(R u7 (R Z317 u5 5) 7),(R (R Z1366 u28 28) u59 59),Z2627,Z3763⟩,⟨Z541,Z1734,(R u63 Z2808 63),Z3933⟩,⟨(R (R Z810 u78 78) u96 96),Z2023,(R u121 Z3150 121),Z4048⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4156 u114 114),(R u1 Z37 1),(R u1 Z37 1)⟩,(R u71 Z1165 71),Z2361,Z3574⟩,⟨(R u71 Z366 71),Z1436,Z2655,Z3825⟩,⟨(R Z594 u108 108),Z1831,Z2887,(R Z3954 u114 114)⟩,⟨(R u22 Z877 22),(R u121 Z2100 121),(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64),Z4084⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R u32 Z1202 32),(R Z2434 u127 127),Z3632⟩,⟨(R u14 Z453 14),(R (R (R Z1550 u78 78) u86 86) u96 96),Z2680,Z3868⟩,⟨(R (R u14 Z673 14) u30 30),(R u37 Z1885 37),(R u121 Z2942 121),(R Z3993 u114 114)⟩,⟨Z943,(R (R Z2191 u41 41) u59 59),Z3328,Z4100⟩⟩,⟨⟨Z182,Z1315,(R Z2487 u108 108),Z3708⟩,⟨Z497,(R (R Z1603 u96 96) u127 127),(R u101 Z2742 101),Z3906⟩,⟨(R u14 Z759 14),(R u37 Z1913 37),(R u121 Z3029 121),Z4029⟩,⟨(R Z994 u28 28),Z2231,Z3430,Z4119⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4142,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u22 Z1032 22),(R u101 Z2320 101),Z3514⟩,⟨(R u71 Z327 71),Z1390,Z2643,Z3778⟩,⟨Z555,(R Z1763 u114 114),(R u63 Z2821 63),Z3940⟩,⟨(R u65 Z843 65),Z2029,Z3187,Z4054⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4162,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u71 Z1172 71),Z2372,Z3579⟩,⟨(R u71 Z370 71),Z1447,Z2659,Z3830⟩,⟨(R Z598 u108 108),Z1843,Z2905,Z3958⟩,⟨Z892,Z2117,Z3301,Z4088⟩⟩,⟨⟨Z152,(R (R Z1232 u86 86) u96 96),(R Z2458 u64 64),Z3656⟩,⟨Z469,(R u63 (R u32 Z1557 32) 63),Z2690,Z3881⟩,⟨(R u7 Z720 7),(R u101 Z1891 101),(R u58 (R u57 Z2948 57) 58),Z3997⟩,⟨Z952,(R Z2217 u108 108),Z3337,Z4106⟩⟩,⟨⟨Z187,Z1326,(R Z2537 u114 114),Z3721⟩,⟨Z512,(R (R u32 (R Z1630 u30 30) 32) u64 64),Z2754,Z3920⟩,⟨(R u32 (R u14 Z772 14) 32),(R u101 Z1937 101),Z3052,Z4034⟩,⟨Z998,Z2235,Z3436,Z4123⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4147 u114 114),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u22 Z1088 22),(R u14 Z2333 14),Z3528⟩,⟨(R u71 Z332 71),Z1422,Z2647,Z3787⟩,⟨(R Z571 u28 28),Z1788,Z2839,Z3946⟩,⟨(R u65 Z856 65),Z2034,Z3200,Z4058⟩⟩,⟨⟨(R u65 Z69 65),(R u32 Z1187 32),(R u63 Z2385 63),Z3613⟩,⟨(R u65 Z415 65),Z1475,Z2663,Z3854⟩,⟨(R u14 Z609 14),Z1854,Z2910,Z3985⟩,⟨Z917,Z2161,(R (R Z3314 u96 96) u127 127),(R Z4092 u114 114)⟩⟩,⟨⟨Z156,(R u121 Z1271 121),Z2464,Z3665⟩,⟨Z481,Z1565,(R Z2696 u114 114),Z3885⟩,⟨(R u71 Z740 71),(R u101 Z1898 101),(R u58 (R u57 Z2952 57) 58),Z4021⟩,⟨Z964,(R Z2221 u108 108),Z3382,Z4110⟩⟩,⟨⟨Z247,(R Z1338 u122 122),Z2601,Z3742⟩,⟨Z522,(R u37 (R u1 Z1672 1) 37),(R u22 Z2768 22),Z3924⟩,⟨Z776,(R u37 (R u7 Z1973 7) 37),(R Z3100 u122 122),Z4040⟩,⟨Z1010,Z2241,Z3446,Z4127⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4151,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1129,(R u14 Z2345 14),Z3564⟩,⟨(R u7 Z340 7),Z1429,Z2651,Z3794⟩,⟨Z577,Z1814,(R Z2880 u64 64),Z3950⟩,⟨Z866,Z2060,(R Z3207 u122 122),Z4062⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R u32 (R u22 Z1196 22) 32),(R u63 Z2401 63),Z3617⟩,⟨Z440,Z1498,Z2667,Z3862⟩,⟨(R (R Z646 u69 69) u78 78),Z1867,(R u121 Z2937 121),Z3989⟩,⟨Z932,(R Z2168 u122 122),Z3320,Z4096⟩⟩,⟨⟨Z163,(R u121 Z1279 121),(R Z2482 u108 108),Z3689⟩,⟨(R Z488 u78 78),(R u63 Z1571 63),(R u37 Z2710 37),Z3900⟩,⟨(R u71 Z748 71),Z1905,(R u58 (R u57 Z2956 57) 58),Z4025⟩,⟨Z977,Z2227,Z3395,Z4115⟩⟩,⟨⟨(R (R (R Z298 u69 69) u78 78) u86 86),Z1358,(R (R Z2618 u49 49) u59 59),Z3759⟩,⟨Z529,(R u101 (R u65 Z1704 65) 101),Z2793,(R Z3928 u114 114)⟩,⟨Z802,(R u101 (R u71 Z1999 71) 101),(R u121 Z3136 121),(R Z4044 u114 114)⟩,⟨Z1018,(R u37 Z2285 37),Z3500,Z4133⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4138,(R u1 Z6 1),(R u1 Z6 1)⟩,Z1023,(R u101 Z2313 101),Z3508⟩,⟨(R u71 Z320 71),Z1375,Z2630,Z3764⟩,⟨Z544,Z1749,(R u63 Z2811 63),Z3934⟩,⟨Z811,Z2025,Z3158,Z4051⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4158,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u71 Z1167 71),Z2366,Z3575⟩,⟨(R u71 Z367 71),Z1440,Z2656,Z3826⟩,⟨(R Z595 u108 108),Z1837,Z2896,Z3955⟩,⟨Z879,(R u121 Z2102 121),(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64),Z4085⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z1215,Z2435,Z3645⟩,⟨Z454,(R (R (R Z1552 u78 78) u86 86) u96 96),Z2681,Z3874⟩,⟨(R (R u14 Z675 14) u30 30),(R u37 (R Z1888 u5 5) 37),(R u121 Z2944 121),Z3994⟩,⟨Z945,(R (R Z2193 u41 41) u59 59),Z3331,Z4103⟩⟩,⟨⟨Z184,Z1317,(R u121 Z2525 121),Z3710⟩,⟨Z499,(R u32 (R (R Z1627 u28 28) u30 30) 32),(R u101 Z2745 101),Z3908⟩,⟨(R u32 Z768 32),(R u101 Z1932 101),(R u121 Z3039 121),Z4030⟩,⟨(R Z995 u28 28),Z2232,Z3432,(R Z4120 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4143,(R u65 Z21 65),(R u65 Z21 65)⟩,(R Z1049 u5 5),Z2325,Z3515⟩,⟨(R u71 Z328 71),Z1391,Z2644,Z3782⟩,⟨(R Z567 u28 28),Z1765,(R u63 Z2824 63),Z3942⟩,⟨(R u65 Z847 65),Z2030,Z3188,Z4055⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4163,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u71 Z1175 71),(R Z2379 u78 78),Z3589⟩,⟨Z386,Z1461,Z2660,Z3831⟩,⟨Z599,Z1844,Z2906,Z3981⟩,⟨Z904,Z2135,Z3302,Z4089⟩⟩,⟨⟨Z153,(R u121 Z1265 121),(R Z2459 u64 64),Z3658⟩,⟨Z470,(R u63 (R u32 Z1560 32) 63),Z2691,Z3882⟩,⟨(R u7 Z723 7),(R u101 Z1892 101),(R u58 (R u57 Z2949 57) 58),Z4017⟩,⟨Z954,(R Z2218 u108 108),Z3339,Z4107⟩⟩,⟨⟨Z188,Z1331,Z2560,Z3722⟩,⟨Z514,(R (R u32 (R Z1631 u28 28) 32) u64 64),Z2764,Z3921⟩,⟨(R u14 Z773 14),(R u101 Z1939 101),(R (R (R Z3077 u28 28) u59 59) u64 64),Z4036⟩,⟨Z1000,Z2236,Z3437,Z4124⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4148,(R u65 Z26 65),(R u65 Z26 65)⟩,(R (R u22 Z1097 22) u30 30),Z2340,Z3530⟩,⟨(R u71 (R Z333 u69 69) 71),Z1423,Z2648,Z3789⟩,⟨(R Z572 u28 28),Z1791,(R Z2856 u127 127),Z3947⟩,⟨Z859,Z2051,Z3204,(R Z4059 u114 114)⟩⟩,⟨⟨(R u65 Z70 65),(R u32 (R u22 Z1193 22) 32),(R u63 Z2388 63),Z3614⟩,⟨(R u65 Z418 65),Z1494,Z2664,Z3858⟩,⟨(R Z625 u5 5),Z1860,Z2911,Z3986⟩,⟨Z919,(R (R Z2164 u108 108) u122 122),(R (R Z3315 u96 96) u127 127),Z4093⟩⟩,⟨⟨Z158,(R u121 Z1274 121),Z2475,Z3666⟩,⟨Z482,(R u63 Z1566 63),(R Z2697 u114 114),Z3886⟩,⟨(R u71 Z742 71),(R u101 Z1899 101),(R u58 (R u57 Z2953 57) 58),Z4022⟩,⟨Z966,Z2224,Z3384,Z4111⟩⟩,⟨⟨(R u22 (R u14 Z261 14) 22),(R Z1339 u122 122),Z2613,Z3755⟩,⟨Z523,(R u101 (R u65 Z1692 65) 101),(R u22 Z2771 22),Z3925⟩,⟨(R u32 Z777 32),(R u37 (R u7 Z1974 7) 37),(R (R Z3101 u108 108) u122 122),Z4041⟩,⟨Z1011,Z2242,Z3452,Z4128⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z4153 u114 114),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u7 Z1145 7),(R u14 Z2348 14),Z3566⟩,⟨(R u7 Z341 7),Z1430,Z2652,Z3810⟩,⟨Z583,Z1817,(R Z2881 u64 64),Z3951⟩,⟨(R u22 Z869 22),Z2061,(R Z3209 u122 122),Z4063⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R u32 (R u22 Z1197 22) 32),Z2404,Z3618⟩,⟨Z444,Z1499,Z2668,Z3863⟩,⟨(R (R Z647 u69 69) u78 78),(R Z1868 u108 108),(R u121 Z2938 121),Z3990⟩,⟨Z935,(R (R Z2169 u108 108) u122 122),Z3321,Z4097⟩⟩,⟨⟨Z164,(R u121 Z1280 121),(R Z2483 u108 108),Z3690⟩,⟨(R Z491 u78 78),(R u63 Z1572 63),(R u37 Z2716 37),Z3903⟩,⟨(R u71 Z749 71),(R u37 Z1906 37),(R u58 Z2972 58),Z4026⟩,⟨(R Z991 u28 28),Z2228,Z3397,Z4116⟩⟩,⟨⟨(R u7 Z304 7),(R (R (R Z1363 u25 25) u28 28) u59 59),Z2623,Z3760⟩,⟨Z535,Z1712,(R (R Z2802 u86 86) u114 114),Z3930⟩,⟨(R (R Z805 u78 78) u96 96),(R u101 (R u71 Z2000 71) 101),(R u121 Z3137 121),Z4045⟩,⟨Z1019,(R (R Z2299 u41 41) u61 61),Z3501,(R Z4134 u114 114)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4140,(R u1 Z7 1),(R u1 Z7 1)⟩,(R u22 Z1025 22),(R u101 Z2316 101),Z3510⟩,⟨(R u71 Z321 71),Z1388,Z2641,Z3775⟩,⟨Z545,Z1753,(R u63 Z2815 63),Z3935⟩,⟨(R u1 Z823 1),Z2026,(R u58 Z3175 58),Z4052⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4159,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u71 Z1169 71),Z2367,Z3577⟩,⟨(R u71 Z368 71),(R Z1441 u96 96),Z2657,Z3828⟩,⟨(R Z596 u108 108),Z1839,Z2898,Z3956⟩,⟨Z880,(R u121 Z2106 121),(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64),Z4086⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z1227,Z2436,Z3652⟩,⟨Z455,Z1553,Z2682,Z3875⟩,⟨(R (R u14 Z676 14) u30 30),(R u101 Z1889 101),(R (R u121 Z2945 121) u122 122),Z3995⟩,⟨Z947,(R (R Z2194 u41 41) u59 59),Z3333,Z4104⟩⟩,⟨⟨Z185,Z1320,(R u121 Z2529 121),Z3716⟩,⟨Z500,(R (R u32 (R (R Z1628 u28 28) u30 30) 32) u64 64),Z2748,Z3914⟩,⟨(R u32 (R u14 Z770 14) 32),(R u101 Z1933 101),(R u121 Z3040 121),Z4031⟩,⟨(R Z996 u28 28),Z2233,Z3433,(R Z4121 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4144,(R u65 Z22 65),(R u65 Z22 65)⟩,(R (R Z1072 u69 69) u86 86),Z2329,Z3519⟩,⟨(R u71 Z330 71),Z1392,Z2645,Z3783⟩,⟨(R Z569 u28 28),Z1773,Z2829,Z3943⟩,⟨(R u65 Z849 65),Z2031,Z3194,Z4056⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4165,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1182,Z2382,Z3591⟩,⟨(R u1 Z392 1),(R (R (R Z1469 u25 25) u30 30) u61 61),Z2661,Z3832⟩,⟨(R u14 Z602 14),Z1847,Z2908,Z3982⟩,⟨(R (R Z913 u86 86) u114 114),(R Z2139 u41 41),Z3304,Z4090⟩⟩,⟨⟨Z154,(R u121 Z1268 121),(R Z2460 u64 64),Z3661⟩,⟨Z476,(R u63 (R u32 Z1562 32) 63),Z2692,Z3883⟩,⟨(R u71 Z736 71),(R u101 Z1895 101),(R u58 (R u57 Z2950 57) 58),Z4018⟩,⟨Z958,(R Z2219 u108 108),Z3341,(R Z4108 u114 114)⟩⟩,⟨⟨Z189,(R Z1336 u122 122),(R Z2564 u49 49),Z3724⟩,⟨Z515,(R (R u32 (R (R Z1632 u28 28) u30 30) 32) u64 64),Z2765,Z3922⟩,⟨(R u32 (R u14 Z774 14) 32),(R u37 (R u7 Z1962 7) 37),Z3085,Z4037⟩,⟨Z1006,Z2238,Z3439,Z4125⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4149,(R u65 Z31 65),(R u65 Z31 65)⟩,(R (R u22 Z1098 22) u30 30),(R u14 Z2342 14),Z3531⟩,⟨Z334,Z1424,Z2649,Z3791⟩,⟨Z573,Z1799,(R Z2858 u127 127),Z3948⟩,⟨Z864,Z2054,(R Z3205 u122 122),Z4060⟩⟩,⟨⟨(R u65 Z71 65),(R u22 Z1194 22),Z2389,Z3615⟩,⟨(R u65 Z424 65),Z1495,Z2665,Z3860⟩,⟨Z637,(R Z1865 u108 108),(R u121 Z2935 121),Z3987⟩,⟨Z922,(R (R Z2166 u108 108) u122 122),Z3318,Z4094⟩⟩,⟨⟨Z159,(R u121 Z1276 121),Z2477,Z3668⟩,⟨Z486,(R u63 Z1568 63),(R Z2699 u114 114),Z3895⟩,⟨(R u71 Z745 71),(R u101 Z1901 101),(R u58 (R u57 Z2954 57) 58),Z4023⟩,⟨Z969,Z2225,Z3385,Z4112⟩⟩,⟨⟨(R u22 (R u14 Z264 14) 22),(R Z1340 u122 122),(R (R Z2615 u49 49) u59 59),Z3756⟩,⟨Z525,(R u101 (R u65 Z1698 65) 101),Z2774,Z3926⟩,⟨(R u32 Z778 32),(R u101 (R u71 Z1988 71) 101),(R (R Z3102 u108 108) u122 122),Z4042⟩,⟨Z1012,Z2243,Z3454,Z4129⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z4154 u114 114),Z35,Z35⟩,(R u7 Z1148 7),Z2350,Z3569⟩,⟨Z360,Z1434,Z2653,Z3820⟩,⟨Z584,Z1818,(R Z2884 u64 64),Z3952⟩,⟨(R u22 Z875 22),(R u121 Z2093 121),(R Z3210 u122 122),Z4079⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R u32 Z1199 32),Z2409,Z3619⟩,⟨(R u14 Z451 14),Z1533,Z2678,Z3864⟩,⟨(R u14 Z653 14),(R Z1869 u108 108),(R u121 Z2940 121),Z3991⟩,⟨Z938,Z2170,Z3324,Z4098⟩⟩,⟨⟨Z179,Z1288,(R Z2484 u108 108),Z3696⟩,⟨Z493,Z1590,(R u101 Z2729 101),Z3904⟩,⟨(R u71 Z751 71),(R u37 Z1907 37),(R u121 Z3027 121),Z4027⟩,⟨(R Z992 u28 28),Z2229,Z3424,Z4117⟩⟩,⟨⟨(R u7 Z305 7),(R (R (R Z1364 u25 25) u28 28) u59 59),Z2624,Z3761⟩,⟨Z538,Z1724,(R (R Z2804 u86 86) u114 114),Z3931⟩,⟨(R (R Z807 u78 78) u96 96),Z2011,(R u121 Z3138 121),Z4046⟩,⟨Z1020,(R u101 Z2304 101),Z3503,Z4135⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2021784 ok2021784)
