import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s2478461 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3285391) (lf 155653) (lf 155653)) (node (lf 102815948431523) (lf 138553766936676) (lf 102815948431523) (lf 102815948431523)) (lf 7315628109) (lf 59930162339885)) (node (node (lf 1695903) (lf 16912449543) (lf 1695903) (lf 1695903)) (lf 7084346957107568115856) (lf 136904298930391) (lf 1007699)) (node (node (lf 119307817394313) (lf 109962706092076) (lf 119307817394313) (lf 119307817394313)) (lf 12684992669) (lf 53332690001951) (lf 141304224751841)) (node (node (lf 11208532131) (lf 15033983072) (lf 11208532131) (lf 11208532131)) (lf 55530505183301) (lf 57731273498697) (lf 3277119))) (node (node (node (lf 13221568645) (lf 3473785) (lf 13221568645) (lf 13221568645)) (lf 103915728511147) (lf 1827023) (lf 9298240007368016167084)) (node (node (lf 14027202705) (lf 123155503644696) (lf 14027202705) (lf 14027202705)) (lf 30239992635415) (lf 8265118743802991411352) (lf 25233924200)) (node (node (lf 12684861581) (lf 12214460470) (lf 12684861581) (lf 12684861581)) (lf 106115691405495) (lf 1585320401457348688) (lf 3227907)) (node (node (lf 15369281699) (lf 123158724870216) (lf 15369281699) (lf 15369281699)) (lf 8412670170696942895236) (lf 62129453998121) (lf 3162443))) (node (node (node (lf 40134925950981) (lf 3473791) (lf 40134925950981) (lf 40134925950981)) (lf 7449600047) (lf 132506252353737) (lf 140203907735787)) (node (node (lf 14295441541) (lf 1695900) (lf 14295441541) (lf 14295441541)) (lf 1531963) (lf 53332555767885) (lf 1711436586065690684)) (node (node (lf 10671579287) (lf 13893058618) (lf 10671579287) (lf 10671579287)) (lf 9371810785588751483038) (lf 6913040483) (lf 3244303)) (node (node (lf 88859811084653856798556166) (lf 16107044943) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 110514274869385) (lf 136905372803241) (lf 3359063))) (node (node (node (lf 86321394720901) (lf 1597575) (lf 86321394720901) (lf 86321394720901)) (lf 62125695672337) (lf 186923151433810) (lf 13577312604388730732592)) (node (node (lf 118209782161559) (lf 109962437656616) (lf 118209782161559) (lf 118209782161559)) (lf 1423172670715281452) (lf 123709890863261) (lf 1720444884831944766)) (node (node (lf 123705863954585) (lf 117660629778496) (lf 123705863954585) (lf 123705863954585)) (lf 106115557105825) (lf 129757943210180) (lf 3326251)) (node (node (lf 128104447402149) (lf 123159664394326) (lf 128104447402149) (lf 128104447402149)) (lf 1695949) (lf 130857723322538) (lf 3391845)))) (node (node (node (node (lf 1204357) (lf 3441009) (lf 1204357) (lf 1204357)) (node (lf 1053944579064422562) (lf 138553901154406) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 14832738501) (lf 139104127639781)) (node (node (lf 5435957261) (lf 92369177608216) (lf 5435957261) (lf 5435957261)) (lf 3691405347) (lf 136903762043033) (lf 2089209)) (node (node (lf 50031738707987) (lf 123156845821996) (lf 50031738707987) (lf 50031738707987)) (lf 1564735) (lf 105784551419033653416149022) (lf 141304224555201)) (node (node (lf 1351717) (lf 16107044931) (lf 1351717) (lf 1351717)) (lf 55531042086981) (lf 62129454243881) (lf 3522881))) (node (node (node (lf 1613957) (lf 3219847) (lf 1613957) (lf 1613957)) (lf 130304007577765) (lf 62127843418185) (lf 9298240007367613317292)) (node (node (lf 1237139) (lf 136349643374616) (lf 1237139) (lf 1237139)) (lf 12282290327) (lf 6241869907) (lf 141303956185305)) (node (node (lf 1302559) (lf 123157516910646) (lf 1302559) (lf 1302559)) (lf 106115691372719) (lf 123710025212121) (lf 3350935)) (node (node (lf 125905424130181) (lf 136352864600136) (lf 125905424130181) (lf 125905424130181)) (lf 98530627489893313900199942) (lf 132506789404873) (lf 3342667))) (node (node (node (lf 92918464454789) (lf 10201653272) (lf 92918464454789) (lf 92918464454789)) (lf 16040468655) (lf 8265082710607389065360) (lf 140203907735727)) (node (node (lf 1745029) (lf 15302099044) (lf 1745029) (lf 1745029)) (lf 94905178115550791936065562) (lf 12839366271999406669900) (lf 141304224653501)) (node (node (lf 14966579351) (lf 125356808634426) (lf 14966579351) (lf 14966579351)) (lf 35738356260897) (lf 6913024035) (lf 3211543)) (node (node (lf 100617059377319) (lf 16912449615) (lf 100617059377319) (lf 100617059377319)) (lf 119311039013001) (lf 8855486620552901755048) (lf 3490135))) (node (node (node (lf 918828891648401540) (lf 1695879) (lf 918828891648401540) (lf 918828891648401540)) (lf 106114751783085) (lf 14832836821) (lf 132507057856689)) (node (node (lf 7896026205551422750854) (lf 117659019165736) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 139101174472891) (lf 139103053652125) (lf 1153061708313116862)) (node (node (lf 106113677893777) (lf 131954281152576) (lf 106113677893777) (lf 106113677893777)) (lf 1153027620231151776) (lf 1062977070777794724) (lf 3178801)) (node (node (lf 97318121808009) (lf 136353804124246) (lf 97318121808009) (lf 97318121808009)) (lf 1794255) (lf 62129722712109) (lf 3539301)))) (node (node (node (node (lf 1335431) (lf 3359091) (lf 1335431) (lf 1335431)) (node (lf 59926403964965) (lf 138555109113976) (lf 59926403964965) (lf 59926403964965)) (lf 14832738445) (lf 132507057823917)) (node (node (lf 5436088337) (lf 105563317338136) (lf 5436088337) (lf 5436088337)) (lf 1548453) (lf 136903762026697) (lf 2089191)) (node (node (lf 837756402579759250) (lf 136350985551916) (lf 837756402579759250) (lf 837756402579759250)) (lf 69823350956087) (lf 140202833862871) (lf 141303419248833)) (node (node (lf 55528088969221) (lf 16912449603) (lf 55528088969221) (lf 55528088969221)) (lf 117111747322053) (lf 66528037642341) (lf 3211591))) (node (node (node (lf 188423) (lf 3441021) (lf 188423) (lf 188423)) (lf 8707709976289488486540) (lf 62127843385361) (lf 69826572574823)) (node (node (lf 1253523) (lf 11544002604) (lf 1253523) (lf 1253523)) (lf 8120705079) (lf 14967087323) (lf 8389615707)) (node (node (lf 6375596059) (lf 136351656640566) (lf 6375596059) (lf 6375596059)) (lf 140200686117023) (lf 123709890896033) (lf 3547567)) (node (node (lf 8412490009117514285188) (lf 14228774996) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 8486466157489704943750) (lf 128108608430249) (lf 3293521))) (node (node (node (lf 110511187435657) (lf 11275395112) (lf 110511187435657) (lf 110511187435657)) (lf 16040452263) (lf 5704933395) (lf 1974385)) (node (node (lf 47832447000599) (lf 16912711804) (lf 47832447000599) (lf 47832447000599)) (lf 104466222637226) (lf 139103322218715) (lf 140754468700348)) (node (node (lf 53330676293663) (lf 138550948364346) (lf 53330676293663) (lf 53330676293663)) (lf 4362575905) (lf 13134568226422340206628) (lf 3391779)) (node (node (lf 8486322024707295297670) (lf 117661971955796) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 8560226109437932765320) (lf 7449976939) (lf 3318163))) (node (node (node (lf 9961593105864873607174) (lf 14362402902) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 106114751766697) (lf 1761367) (lf 132506789224625)) (node (node (lf 10805780631) (lf 131952670539816) (lf 10805780631) (lf 10805780631)) (lf 103916399599773) (lf 9298167940976811278492) (lf 141304359002305)) (node (node (lf 123708011454617) (lf 13422362691) (lf 123708011454617) (lf 123708011454617)) (lf 565315) (lf 13208364209916567371814) (lf 3424567)) (node (node (lf 1044931881915957384) (lf 126458870415456) (lf 1044931881915957384) (lf 1044931881915957384)) (lf 1925339) (lf 68727060930661) (lf 3457383)))) (node (node (node (node (lf 873787397950718084) (lf 3375481) (lf 873787397950718084) (lf 873787397950718084)) (lf 59927477723173) (lf 778319) (lf 139104127590605)) (node (node (lf 11879456905) (lf 10201194520) (lf 11879456905) (lf 11879456905)) (lf 3691405335) (lf 123709622395033) (lf 1892535)) (node (node (lf 103914654638235) (lf 105565330604086) (lf 103914654638235) (lf 103914654638235)) (lf 69823216705567) (lf 9371954918370892693662) (lf 9482770506746634698944)) (node (node (lf 95119098552483) (lf 13422420040) (lf 95119098552483) (lf 95119098552483)) (lf 125908377182341) (lf 66527500738601) (lf 3408201))) (node (node (node (lf 1237127) (lf 3359103) (lf 1237127) (lf 1237127)) (lf 7449485359) (lf 101553901350691461298487312) (lf 69826438291503)) (node (node (lf 10537345157) (lf 1278019) (lf 10537345157) (lf 10537345157)) (lf 4362412057) (lf 1810525) (lf 8523833403)) (node (node (lf 10805829787) (lf 12482797626) (lf 10805829787) (lf 10805829787)) (lf 140200551866527) (lf 9445746397716005191840) (lf 3326217)) (node (node (lf 56628540153895) (lf 15034081376) (lf 56628540153895) (lf 56628540153895)) (lf 12101532530700077023300) (lf 136904835899593) (lf 3391829))) (node (node (node (lf 7379382255801213173892) (lf 12483354682) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 62125695688749) (lf 102157552558725185994768402) (lf 62129722499121)) (node (node (lf 84023517438318590189256710) (lf 102265856147496) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 1548349) (lf 123709890928845) (lf 69827243663455)) (node (node (lf 10625612834976808763408) (lf 109964048269376) (lf 10625612834976808763408) (lf 10625612834976808763408)) (lf 106115691421857) (lf 13134568226422339960868) (lf 3227943)) (node (node (lf 2751782921) (lf 131955623329876) (lf 2751782921) (lf 2751782921)) (lf 647245) (lf 109412288176133265261609002) (lf 3440993))) (node (node (node (lf 1695889) (lf 15436144742) (lf 1695889) (lf 1695889)) (lf 106114751733905) (lf 1540282755446259734) (lf 9445818464107209818288)) (node (node (lf 119307817394327) (lf 100067101294636) (lf 119307817394327) (lf 119307817394327)) (lf 16980123837) (lf 53332690034775) (lf 141304358904033)) (node (node (lf 2885984291) (lf 14227767363) (lf 2885984291) (lf 2885984291)) (lf 1614019) (lf 1071984270166769830) (lf 3522875)) (node (node (lf 58827831877675) (lf 139653010145376) (lf 58827831877675) (lf 58827831877675)) (lf 6241787981) (lf 68727060930605) (lf 3441003))))) (node (node (node (node (node (lf 286739) (lf 3309935) (lf 286739) (lf 286739)) (node (lf 102816082649251) (lf 139653278580836) (lf 102816082649251) (lf 102816082649251)) (lf 14027432133) (lf 132507057873125)) (node (node (lf 1695919) (lf 16912539772) (lf 1695919) (lf 1695919)) (lf 8855234388183685070992) (lf 123709622509721) (lf 811091)) (node (node (lf 972865490711134344) (lf 13892943916) (lf 972865490711134344) (lf 972865490711134344)) (lf 16980091053) (lf 69825498701855) (lf 141304224751809)) (node (node (lf 11476967587) (lf 15301640259) (lf 11476967587) (lf 11476967587)) (lf 55531042054213) (lf 57731273498665) (lf 3350935))) (node (node (node (lf 1155205) (lf 3506553) (lf 1155205) (lf 1155205)) (lf 130303739125925) (lf 1958095) (lf 8855504637150434525356)) (node (node (lf 7674638256168252833928) (lf 125354526933016) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 11437260579116744491030) (lf 9150562459341049888920) (lf 17249018089)) (node (node (lf 14832345229) (lf 13893025846) (lf 14832345229) (lf 14832345229)) (lf 106115691405487) (lf 1585320401457348640) (lf 3252619)) (node (node (lf 11611218085) (lf 125357748158536) (lf 11611218085) (lf 11611218085)) (lf 8412670172895966150788) (lf 66527500509225) (lf 3195211))) (node (node (node (lf 40134926016521) (lf 3506559) (lf 40134926016521) (lf 40134926016521)) (lf 11879702699) (lf 123709085524113) (lf 132507192090799)) (node (node (lf 1745049) (lf 14228357204) (lf 1745049) (lf 1745049)) (lf 34638710399027) (lf 68725987057749) (lf 1711436586065559612)) (node (node (lf 12819095707) (lf 116560715481146) (lf 12819095707) (lf 12819095707)) (lf 9371806279240076607646) (lf 7181475939) (lf 3260687)) (node (node (lf 88859811120685952352403462) (lf 16107823216) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 119311039013061) (lf 132506789159081) (lf 3408215))) (node (node (node (lf 95117487743109) (lf 13422362631) (lf 95117487743109) (lf 95117487743109)) (lf 62125695639569) (lf 186922681647172) (lf 132507192107217)) (node (node (lf 6715326495144419672198) (lf 11274936360) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 12953559227) (lf 139103322218653) (lf 1720444884026638398)) (node (node (lf 123708011454623) (lf 123158187999296) (lf 123708011454623) (lf 123708011454623)) (lf 141300197728433) (lf 129757943210148) (lf 3440941)) (node (node (lf 97318121824393) (lf 125358687682646) (lf 97318121824393) (lf 97318121824393)) (lf 1679555) (lf 1941613) (lf 3424613)))) (node (node (node (node (lf 1335429) (lf 3457393) (lf 1335429) (lf 1335429)) (node (lf 1417261) (lf 136355548954736) (lf 1417261) (lf 1417261)) (lf 15906480325) (lf 139104127639725)) (node (node (lf 3288473609) (lf 94568200896536) (lf 3288473609) (lf 3288473609)) (lf 3691405331) (lf 123709622493385) (lf 2040039)) (node (node (lf 1270064574955216914) (lf 125355869110316) (lf 1270064574955216914) (lf 1270064574955216914)) (lf 35738356244535) (lf 105785658228184424664121374) (lf 141303956250849)) (node (node (lf 55528088969251) (lf 16107724912) (lf 55528088969251) (lf 55528088969251)) (lf 55531042021381) (lf 66527500755017) (lf 3547567))) (node (node (node (lf 13221798021) (lf 3375485) (lf 13221798021) (lf 13221798021)) (lf 130304812916909) (lf 62128917192781) (lf 1957999)) (node (node (lf 1269907) (lf 138548666662936) (lf 1269907) (lf 1269907)) (lf 104465886920854) (lf 8255152219) (lf 140754200363224)) (node (node (lf 2214846487) (lf 125356540198966) (lf 2214846487) (lf 2214846487)) (lf 106115691372703) (lf 123710025212065) (lf 3416479)) (node (node (lf 11611185285) (lf 138551887888456) (lf 11611185285) (lf 11611185285)) (lf 98531217785703672605851654) (lf 132506789404841) (lf 3178833))) (node (node (node (lf 92919001325701) (lf 1277959) (lf 92919001325701) (lf 92919001325701)) (lf 11745452199) (lf 8855446076609906966672) (lf 8855513644349823500462)) (node (node (lf 954848893111255172) (lf 15436316774) (lf 954848893111255172) (lf 954848893111255172)) (lf 94905178124557991190806554) (lf 12839492374438441861196) (lf 141304224522429)) (node (node (lf 14966841503) (lf 126456320278586) (lf 14966841503) (lf 14966841503)) (lf 4362592305) (lf 1876069) (lf 3227927)) (node (node (lf 127005338443943) (lf 16913129596) (lf 127005338443943) (lf 127005338443943)) (lf 128107132035209) (lf 9150634525732254580904) (lf 3195229))) (node (node (node (lf 647185) (lf 14227767303) (lf 647185) (lf 647185)) (lf 106114751783081) (lf 14564368581) (lf 141303419347153)) (node (node (lf 1253401) (lf 123156577386536) (lf 1253401) (lf 1253401)) (lf 12685107373) (lf 9298167940976811344076) (lf 141304359002361)) (node (node (lf 123708011454621) (lf 136352327729216) (lf 123708011454621) (lf 123708011454621)) (lf 9445602264933595480224) (lf 1892455) (lf 3309873)) (node (node (lf 792726454291169416) (lf 138552827412566) (lf 792726454291169416) (lf 792726454291169416)) (lf 1925327) (lf 68726792478821) (lf 3359079)))) (node (node (node (node (lf 1335443) (lf 3391859) (lf 1335443) (lf 1335443)) (node (lf 33538393350181) (lf 139654620758136) (lf 33538393350181) (lf 33538393350181)) (lf 15906480269) (lf 139104396091597)) (node (node (lf 5436219409) (lf 10201096216) (lf 5436219409) (lf 5436219409)) (lf 1540260) (lf 119311307448473) (lf 2089175)) (node (node (lf 981871590655615122) (lf 138550008840236) (lf 981871590655615122) (lf 981871590655615122)) (lf 69823350956079) (lf 140202833862815) (lf 9482770506747171700960)) (node (node (lf 55528357404677) (lf 16913031292) (lf 55528357404677) (lf 55528357404677)) (lf 125907840344261) (lf 62129454227529) (lf 3227975))) (node (node (node (lf 319495) (lf 3473789) (lf 319495) (lf 319495)) (lf 8707709976289488437388) (lf 62128917192721) (lf 62129856897071)) (node (node (lf 14295441555) (lf 12215091254) (lf 14295441555) (lf 14295441555)) (lf 3691323417) (lf 14832853147) (lf 8389615675)) (node (node (lf 4228112407) (lf 138550679928886) (lf 4228112407) (lf 4228112407)) (lf 105015911309487) (lf 123709622460577) (lf 3383707)) (node (node (lf 1368103) (lf 14362001487) (lf 1368103) (lf 1368103)) (lf 1646665) (lf 136905372803301) (lf 3342673))) (node (node (node (lf 110512261177481) (lf 11543830572) (lf 110512261177481) (lf 110512261177481)) (lf 16040583343) (lf 6107619411) (lf 62129856946257)) (node (node (lf 47832446984211) (lf 17046929534) (lf 47832446984211) (lf 47832446984211)) (lf 104466222637210) (lf 123709890977949) (lf 139104060407996)) (node (node (lf 53328528744465) (lf 139650460008506) (lf 53328528744465) (lf 53328528744465)) (lf 4362477601) (lf 107598382910851810972958756) (lf 3227941)) (node (node (lf 1384489) (lf 123159530176596) (lf 1384489) (lf 1384489)) (lf 8560262138234951729288) (lf 7449960547) (lf 3342687))) (node (node (node (lf 1187975) (lf 15033491552) (lf 1187975) (lf 1187975)) (lf 132503030833321) (lf 1540282755446358086) (lf 9445818464107210014928)) (node (node (lf 10268893321) (lf 136350717116456) (lf 10268893321) (lf 10268893321)) (lf 139100906021021) (lf 9298154428528259072156) (lf 141304358969585)) (node (node (lf 123708011454609) (lf 13423370312) (lf 123708011454609) (lf 123708011454609)) (lf 581699) (lf 13208337187768711561254) (lf 3473719)) (node (node (lf 1044931881915941000) (lf 131956428636256) (lf 1044931881915941000) (lf 1044931881915941000)) (lf 1053962173398220994) (lf 62129722662989) (lf 3506535)))) (node (node (node (node (lf 4630814725) (lf 3408249) (lf 4630814725) (lf 4630814725)) (lf 90673421238059478307651620) (lf 909391) (lf 139104127590573)) (node (node (lf 14026940553) (lf 13892780056) (lf 14026940553) (lf 14026940553)) (lf 4228309031) (lf 136904298930329) (lf 1761463)) (node (node (lf 12684861595) (lf 12214362166) (lf 12684861595) (lf 12684861595)) (lf 69823216672815) (lf 9371950412022486253726) (lf 9482770504547611443392)) (node (node (lf 11342749859) (lf 13893173320) (lf 11342749859) (lf 11342749859)) (lf 8412670172896167502018) (lf 57731139051561) (lf 3424585))) (node (node (node (lf 1368199) (lf 3383707) (lf 1368199) (lf 1368199)) (lf 7449468971) (lf 132505178579145) (lf 110620845065368920025317422)) (node (node (lf 1286297) (lf 1597596) (lf 1286297) (lf 1286297)) (lf 8120705065) (lf 53332555817045) (lf 8255135803)) (node (node (lf 10805829783) (lf 13087752250) (lf 10805829783) (lf 10805829783)) (lf 7084410014100092207262) (lf 9445746397716005126304) (lf 3326221)) (node (node (lf 56628540137507) (lf 15301640271) (lf 56628540137507) (lf 56628540137507)) (lf 12101532526851584983048) (lf 136904835899561) (lf 3424597))) (node (node (node (lf 7379454313395251101828) (lf 12885426183) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 62125695672361) (lf 1744981) (lf 13577312605488510992464)) (node (node (lf 100615582834835) (lf 105564391079976) (lf 100615582834835) (lf 100615582834835)) (lf 68723839311931) (lf 139103322218709) (lf 69826438225983)) (node (node (lf 106113677910173) (lf 12885549120) (lf 106113677910173) (lf 106113677910173)) (lf 141300197744829) (lf 130307766132933) (lf 3309863)) (node (node (lf 89464347790445215167578120) (lf 136353669906516) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 745551) (lf 16040960235) (lf 3490145))) (node (node (node (lf 1302663) (lf 16107233392) (lf 1302663) (lf 1302663)) (lf 132504104607913) (lf 999917878962077846) (lf 9445818464106941382832)) (node (node (lf 119307280507017) (lf 102266124582956) (lf 119307280507017) (lf 119307280507017)) (lf 106115557073053) (lf 69825498701915) (lf 141304358904001)) (node (node (lf 2886000675) (lf 14228676692) (lf 2886000675) (lf 2886000675)) (lf 1630403) (lf 1908841) (lf 3244349)) (node (node (lf 10994736874783114616866) (lf 126459138850916) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 7315529805) (lf 62129722466349) (lf 3457387))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3375473) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 1053937981860438178) (lf 131956831289446) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 14832771277) (lf 139104396091627)) (node (node (lf 927837191354318982) (lf 17046757502) (lf 927837191354318982) (lf 927837191354318982)) (lf 8855301943827497320592) (lf 136903762043081) (lf 679987)) (node (node (lf 1269787) (lf 116559775957036) (lf 1269787) (lf 1269787)) (lf 16980091037) (lf 69825364451415) (lf 141304224686305)) (node (node (lf 11476983971) (lf 15302418532) (lf 11476983971) (lf 11476983971)) (lf 46734143692805) (lf 66528037642343) (lf 3375425))) (node (node (node (lf 13221601413) (lf 3539321) (lf 13221601413) (lf 13221601413)) (lf 130304812884139) (lf 1712209) (lf 9298240007368015970476)) (node (node (lf 1204243) (lf 126454038577176) (lf 1204243) (lf 1204243)) (lf 105015642742935) (lf 1794139) (lf 17249018073)) (node (node (lf 14832607389) (lf 116560447045686) (lf 14832607389) (lf 14832607389)) (lf 106115691405471) (lf 1585320401457250336) (lf 3285391)) (node (node (lf 11342749829) (lf 126457259802696) (lf 11342749829) (lf 11342749829)) (lf 1630279) (lf 128108608659625) (lf 3244363))) (node (node (node (lf 40134926082057) (lf 3539327) (lf 40134926082057) (lf 40134926082057)) (lf 11879702695) (lf 132505178546321) (lf 140203907735783)) (node (node (lf 1286277) (lf 14362574934) (lf 1286277) (lf 1286277)) (lf 94905178124558541550665770) (lf 68725987057741) (lf 14020088513050138345532)) (node (node (lf 14966579355) (lf 117660227125306) (lf 14966579355) (lf 14966579355)) (lf 1581121) (lf 6778806307) (lf 3293455)) (node (node (lf 100616656707747) (lf 16643981391) (lf 100616656707747) (lf 100616656707747)) (lf 119310502109321) (lf 136904835670185) (lf 3424599))) (node (node (node (lf 95118293082253) (lf 13422878792) (lf 95118293082253) (lf 95118293082253)) (lf 91880723694654925561987088) (lf 186923151433796) (lf 141303419363505)) (node (node (lf 7895918115861830975622) (lf 13892911144) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 106115557187757) (lf 139103053717709) (lf 14093884496544365527102)) (node (node (lf 106113677893785) (lf 125357211287616) (lf 106113677893785) (lf 106113677893785)) (lf 869299194305052832) (lf 127558718357668) (lf 3457325)) (node (node (lf 128104984289447) (lf 126458199326806) (lf 128104984289447) (lf 128104984289447)) (lf 1794253) (lf 62129722712165) (lf 3457381)))) (node (node (node (node (lf 1597573) (lf 3482023) (lf 1597573) (lf 1597573)) (node (lf 26941055131685) (lf 138554572243056) (lf 26941055131685) (lf 26941055131685)) (lf 13758931085) (lf 139104396091621)) (node (node (lf 5435957257) (lf 100065759117336) (lf 5435957257) (lf 5435957257)) (lf 3959840803) (lf 136904298930389) (lf 2040023)) (node (node (lf 102815008792731) (lf 126455380754476) (lf 102815008792731) (lf 102815008792731)) (lf 35738356244527) (lf 105785658223678075989245982) (lf 141303956250817)) (node (node (lf 55528357404707) (lf 16643981379) (lf 55528357404707) (lf 55528357404707)) (lf 97926090784102505085681668) (lf 66527500754985) (lf 3178821))) (node (node (node (lf 1105927) (lf 3391869) (lf 1105927) (lf 1105927)) (lf 6936768500368374268044) (lf 62128917192777) (lf 62129856929895)) (node (node (lf 10403111059) (lf 139648178307096) (lf 10403111059) (lf 10403111059)) (lf 4362526761) (lf 6376087635) (lf 8523849851)) (node (node (lf 4228128799) (lf 126456051843126) (lf 4228128799) (lf 4228128799)) (lf 140200686117047) (lf 123709890961617) (lf 3449251)) (node (node (lf 15369347237) (lf 139651399532616) (lf 15369347237) (lf 15369347237)) (lf 127008023060679) (lf 136904835915977) (lf 3211601))) (node (node (node (lf 110512261111941) (lf 1278087) (lf 110512261111941) (lf 110512261111941)) (lf 12819226795) (lf 5839167571) (lf 9372026984762365821102)) (node (node (lf 1237015) (lf 16107405424) (lf 1237015) (lf 1237015)) (lf 105016045559963) (lf 12839492372788973043788) (lf 140754468831452)) (node (node (lf 8191210140627843104918) (lf 131953878499386) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 4362592289) (lf 55531981545509) (lf 3195163)) (node (node (lf 127005875314855) (lf 17046683727) (lf 127005875314855) (lf 127005875314855)) (lf 8560262142083443769540) (lf 9150666052579047833768) (lf 3277149))) (node (node (node (lf 647199) (lf 14228185172) (lf 647199) (lf 647199)) (lf 132503030849705) (lf 14832804037) (lf 141303419347121)) (node (node (lf 2214797335) (lf 125355600674856) (lf 2214797335) (lf 2214797335)) (lf 12685107357) (lf 8265136760400524181660) (lf 141304359002353)) (node (node (lf 106113677861009) (lf 138551351017536) (lf 106113677861009) (lf 106113677861009)) (lf 1153027620231053472) (lf 57731273482311) (lf 3326257)) (node (node (lf 1044931881915957412) (lf 139652339056726) (lf 1044931881915957412) (lf 1044931881915957412)) (lf 1794243) (lf 59930565189677) (lf 3408231)))) (node (node (node (node (lf 1597587) (lf 3424627) (lf 1597587) (lf 1597587)) (node (lf 59926672416805) (lf 139654889193596) (lf 59926672416805) (lf 59926672416805)) (lf 663631) (lf 139104396091565)) (node (node (lf 10805715085) (lf 13087473688) (lf 10805715085) (lf 10805715085)) (lf 1499191) (lf 136903762026649) (lf 2089143)) (node (node (lf 981886983952621714) (lf 139649520484396) (lf 981886983952621714) (lf 981886983952621714)) (lf 69823216705591) (lf 8265145767599913156766) (lf 9482770506747171700928)) (node (node (lf 10773096719422698307588) (lf 17046683715) (lf 10773096719422698307588) (lf 10773096719422698307588)) (lf 125908377215173) (lf 62129454227497) (lf 3342663))) (node (node (node (lf 581639) (lf 3506557) (lf 581639) (lf 581639)) (lf 3288719399) (lf 101553310987325458780586000) (lf 69826572574767)) (node (node (lf 1286291) (lf 12483526714) (lf 1286291) (lf 1286291)) (lf 8120623145) (lf 14967070875) (lf 8523833451)) (node (node (lf 6375596055) (lf 139650191573046) (lf 6375596055) (lf 6375596055)) (lf 105015911309471) (lf 9445746397716005191888) (lf 3211529)) (node (node (lf 56627600613411) (lf 14362992726) (lf 56627600613411) (lf 56627600613411)) (lf 44535120453701) (lf 132506789388489) (lf 3195219))) (node (node (node (lf 110512261243017) (lf 12214919222) (lf 110512261243017) (lf 110512261243017)) (lf 1450033) (lf 5839151123) (lf 62129856946225)) (node (node (lf 47832447049751) (lf 94569274638376) (lf 47832447049751) (lf 47832447049751)) (lf 855787295844155546) (lf 139103053766869) (lf 1153060608667254972)) (node (node (lf 53330676293657) (lf 12885450816) (lf 53330676293657) (lf 53330676293657)) (lf 11806208975238779502624) (lf 13134550210374361710628) (lf 3326245)) (node (node (lf 26940786663461) (lf 125358553464916) (lf 26940786663461) (lf 26940786663461)) (lf 8560262142083443769480) (lf 8255299691) (lf 3375457))) (node (node (node (lf 1302673) (lf 15301640199) (lf 1302673) (lf 1302673)) (lf 106114751766673) (lf 1540282755446358038) (lf 9445818464107210014896)) (node (node (lf 14563877015) (lf 138549740404776) (lf 14563877015) (lf 14563877015)) (lf 12953559213) (lf 9298167940976408625308) (lf 141304358969569)) (node (node (lf 8264866511433774596240) (lf 1597519) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 680003) (lf 13208364209916567142438) (lf 3506487)) (node (node (lf 1400875) (lf 136354475212896) (lf 1400875) (lf 1400875)) (lf 1679437) (lf 62129722662957) (lf 3539303)))) (node (node (node (node (lf 1122437) (lf 3424633) (lf 1122437) (lf 1122437)) (lf 90673421238059478307602444) (lf 1712335) (lf 139104127393965)) (node (node (lf 11879587985) (lf 116558433779736) (lf 11879587985) (lf 11879587985)) (lf 4228309015) (lf 136903761928345) (lf 1144050660230742198)) (node (node (lf 14832345243) (lf 13087719478) (lf 14832345243) (lf 14832345243)) (lf 69823216672799) (lf 1843297) (lf 3187075)) (node (node (lf 125905424130211) (lf 116561655005256) (lf 125905424130211) (lf 125905424130211)) (lf 7822338331541218279556) (lf 66528037642313) (lf 3457353))) (node (node (node (lf 1630343) (lf 3408255) (lf 1630343) (lf 1630343)) (lf 4228243495) (lf 132506252353741) (lf 110621361578709332567638062)) (node (node (lf 14295474329) (lf 13423050824) (lf 14295474329) (lf 14295474329)) (lf 8120705049) (lf 68725987057755) (lf 2072701)) (node (node (lf 12819112095) (lf 109963645616186) (lf 12819112095) (lf 12819112095)) (lf 9371810785588751548590) (lf 9445746397715736690848) (lf 3162383)) (node (node (lf 56628540203047) (lf 15302516836) (lf 56628540203047) (lf 56628540203047)) (lf 12101532530700077023240) (lf 128108474212521) (lf 3473749))) (node (node (node (lf 1155085) (lf 12886007872) (lf 1155085) (lf 1155085)) (lf 35737416605713) (lf 51132995625029) (lf 13577312605488510992432)) (node (node (lf 100615985504407) (lf 11274838056) (lf 100615985504407) (lf 100615985504407)) (lf 68723570860077) (lf 123709890928797) (lf 1720444884832075870)) (node (node (lf 123705863954589) (lf 13893107776) (lf 123705863954589) (lf 123705863954589)) (lf 141300197744817) (lf 130307766132901) (lf 3326247)) (node (node (lf 97318121824421) (lf 138552693194836) (lf 97318121824421) (lf 97318121824421)) (lf 876623) (lf 15906726059) (lf 3514795))) (node (node (node (lf 1433735) (lf 16643981319) (lf 1433735) (lf 1433735)) (lf 132503030800529) (lf 136903762043093) (lf 9445818463007429755056)) (node (node (lf 10805780617) (lf 105564659515436) (lf 10805780617) (lf 10805780617)) (lf 139101174472877) (lf 53332690034719) (lf 141304358772929)) (node (node (lf 3422871587) (lf 14362001475) (lf 3422871587) (lf 3422871587)) (lf 1613893) (lf 62129454243941) (lf 3277117)) (node (node (lf 96218878664867) (lf 131956697071716) (lf 96218878664867) (lf 96218878664867)) (lf 5436448781) (lf 68726792429645) (lf 3211631))))) (node (node (node (node (node (lf 1106053) (lf 3408241) (lf 1106053) (lf 1106053)) (node (lf 1053944579064430763) (lf 136354877866086) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 15906513101) (lf 132507057873069)) (node (node (lf 1187857) (lf 10470227992) (lf 1187857) (lf 1187857)) (lf 3959873587) (lf 119311441666201) (lf 1666398938913718322)) (node (node (lf 32437673615379) (lf 117659287601196) (lf 32437673615379) (lf 32437673615379)) (lf 9298023808194401632412) (lf 69825364418591) (lf 141304224686273)) (node (node (lf 93469629776035) (lf 15436636262) (lf 93469629776035) (lf 93469629776035)) (lf 55530236715013) (lf 62129454243913) (lf 3408193))) (node (node (node (lf 1351813) (lf 3187075) (lf 1351813) (lf 1351813)) (lf 97318390243469) (lf 53331750395977) (lf 9298226494919463764140)) (node (node (lf 1812127763) (lf 131951596797976) (lf 1812127763) (lf 1812127763)) (lf 12819292327) (lf 6376104027) (lf 16712016089)) (node (node (lf 8117414157133615939724) (lf 117659958689846) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 140200686117051) (lf 1585320401323032608) (lf 3326211)) (node (node (lf 15369314469) (lf 131954818023496) (lf 15369314469) (lf 15369314469)) (lf 56630687899719) (lf 136905372803303) (lf 3260747))) (node (node (node (lf 79790579942186610048679940) (lf 10200743943) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 12819243183) (lf 132506252353681) (lf 132507192058031)) (node (node (lf 1745053) (lf 15033663584) (lf 1745053) (lf 1745053)) (lf 94905178124558541550665754) (lf 68725718556749) (lf 1711436585126035516)) (node (node (lf 12819095703) (lf 123157785346106) (lf 12819095703) (lf 12819095703)) (lf 4362592317) (lf 7181492323) (lf 3326223)) (node (node (lf 127004935774371) (lf 16644694136) (lf 127004935774371) (lf 127004935774371)) (lf 128107668971721) (lf 9150666052579048063176) (lf 3473751))) (node (node (node (lf 918820095555379332) (lf 1105999) (lf 918820095555379332) (lf 918820095555379332)) (lf 91882494582086001678942224) (lf 121510599237829) (lf 141303419347177)) (node (node (lf 7896026202252887867526) (lf 116559507521576) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 106115557187741) (lf 139103053717661) (lf 17114718399)) (node (node (lf 123705863938201) (lf 126456722931776) (lf 123705863938201) (lf 123705863938201)) (lf 1153027620231151792) (lf 129757741613220) (lf 3522861)) (node (node (lf 128104447402121) (lf 131955757547606) (lf 128104447402121) (lf 128104447402121)) (lf 1925325) (lf 68727060930667) (lf 3506533)))) (node (node (node (node (lf 1204359) (lf 3506545) (lf 1204359) (lf 1204359)) (node (lf 33538124898341) (lf 139654083887216) (lf 33538124898341) (lf 33538124898341)) (lf 15906611405) (lf 132507057823949)) (node (node (lf 3288604689) (lf 102264782405656) (lf 3288604689) (lf 3288604689)) (lf 3959840787) (lf 123709622493337) (lf 2039991)) (node (node (lf 120409073868947) (lf 131952938975276) (lf 120409073868947) (lf 120409073868947)) (lf 69823350956091) (lf 140202833862875) (lf 141303956119745)) (node (node (lf 55528357437477) (lf 16644595832) (lf 55528357437477) (lf 55528357437477)) (lf 97926681079912863791333380) (lf 57731273269289) (lf 3227973))) (node (node (node (lf 73735) (lf 3416479) (lf 73735) (lf 73735)) (lf 8707709976289488486564) (lf 53331750363153) (lf 69826572574827)) (node (node (lf 10537345171) (lf 11275567144) (lf 10537345171) (lf 10537345171)) (lf 4362526745) (lf 8255168603) (lf 8389615723)) (node (node (lf 6375612447) (lf 131953610063926) (lf 6375612447) (lf 6375612447)) (lf 140200686117039) (lf 123709890961569) (lf 3514795)) (node (node (lf 15369281669) (lf 14227767375) (lf 15369281669) (lf 15369281669)) (lf 8486430125394151096454) (lf 136904835915945) (lf 3244369))) (node (node (node (lf 92919001391241) (lf 11274616839) (lf 92919001391241) (lf 92919001391241)) (lf 12819226791) (lf 6107603027) (lf 9372022478413690945710)) (node (node (lf 47830836387863) (lf 16644276344) (lf 47830836387863) (lf 47830836387863)) (lf 855787295844155546) (lf 123709890978005) (lf 140754468831420)) (node (node (lf 1318945) (lf 136351925076026) (lf 1318945) (lf 1318945)) (lf 4362575921) (lf 13134568226422340206660) (lf 3178785)) (node (node (lf 8486285992611741450374) (lf 17047347326) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 7969930299079227113608) (lf 1925227) (lf 3211615))) (node (node (node (lf 647215) (lf 14362001415) (lf 647215) (lf 647215)) (lf 132504104607919) (lf 120960776315076) (lf 141303419314385)) (node (node (lf 1677910025) (lf 126455112319016) (lf 1677910025) (lf 1677910025)) (lf 16980091067) (lf 9298167940976811344028) (lf 141304359002337)) (node (node (lf 123705863905425) (lf 139650862661696) (lf 123705863905425) (lf 123705863905425)) (lf 1153027620096835744) (lf 13208364209916567371846) (lf 3359031)) (node (node (lf 1044928033423917192) (lf 125359358771296) (lf 1044928033423917192) (lf 1044928033423917192)) (lf 1925315) (lf 68726792478765) (lf 3424615)))) (node (node (node (node (lf 1597603) (lf 3252619) (lf 1597603) (lf 1597603)) (lf 59927477755949) (lf 647239) (lf 132507057627309)) (node (node (lf 10805715081) (lf 109961363914776) (lf 10805715081) (lf 10805715081)) (lf 3691405351) (lf 136904298930377) (lf 1892567)) (node (node (lf 10805813403) (lf 102266795671606) (lf 10805813403) (lf 10805813403)) (lf 69823216705583) (lf 9371954918371161129118) (lf 9482770506747171569856)) (node (node (lf 10773348921001831055364) (lf 17047249022) (lf 10773348921001831055364) (lf 10773348921001831055364)) (lf 125907571875973) (lf 66527500738633) (lf 3375433))) (node (node (node (lf 1122439) (lf 3539325) (lf 1122439) (lf 1122439)) (lf 4228259887) (lf 101553901283135817486237712) (lf 69826438324327)) (node (node (lf 1745043) (lf 12886179904) (lf 1745043) (lf 1745043)) (lf 8120623129) (lf 122060556427418) (lf 8523833435)) (node (node (lf 6375858207) (lf 105565599039546) (lf 6375858207) (lf 6375858207)) (lf 140200551866543) (lf 8302034753247350751392) (lf 3293449)) (node (node (lf 56628003282983) (lf 15033172047) (lf 56628003282983) (lf 56628003282983)) (lf 57729796874311) (lf 132506789388457) (lf 3375445))) (node (node (node (lf 6198790635083801870468) (lf 12482723847) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 35737416622125) (lf 6107586579) (lf 62129856716849)) (node (node (lf 84022336846697872777953286) (lf 100066832859176) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 103366643761306) (lf 139103053766813) (lf 2089087)) (node (node (lf 53330676293649) (lf 13087801408) (lf 53330676293649) (lf 53330676293649)) (lf 106115691421873) (lf 13134568224772871192612) (lf 3211559)) (node (node (lf 22542605918217) (lf 126458065109076) (lf 22542605918217) (lf 22542605918217)) (lf 8560262142083443753096) (lf 7181459499) (lf 3408225))) (node (node (node (lf 1433745) (lf 15301927012) (lf 1433745) (lf 1433745)) (lf 132504104607917) (lf 1540278906820018198) (lf 8892402629997261095088)) (node (node (lf 88520954929289) (lf 139649252048936) (lf 88520954929289) (lf 88520954929289)) (lf 12953559197) (lf 1826911) (lf 141304358969537)) (node (node (lf 1335331) (lf 1695939) (lf 1335331) (lf 1335331)) (lf 811075) (lf 13208364209366475784230) (lf 3359035)) (node (node (lf 32438613270563) (lf 138553498501216) (lf 32438613270563) (lf 32438613270563)) (lf 5436448837) (lf 68727060930637) (lf 3359083)))) (node (node (node (node (lf 11074084997) (lf 3449251) (lf 11074084997) (lf 11074084997)) (lf 97318390292645) (lf 1695943) (lf 9298240007368016167116)) (node (node (lf 14027071633) (lf 117657945423896) (lf 14027071633) (lf 14027071633)) (lf 3691307031) (lf 9150593986187843240136) (lf 2039929)) (node (node (lf 14832378013) (lf 109963377180726) (lf 14832378013) (lf 14832378013)) (lf 96111964126363120197550110) (lf 53332555735073) (lf 3195139)) (node (node (lf 11611185315) (lf 117661166649416) (lf 11611185315) (lf 11611185315)) (lf 8412634141899923931268) (lf 66528037642281) (lf 3490121))) (node (node (node (lf 1122313) (lf 3441023) (lf 1122313) (lf 1122313)) (lf 7449468967) (lf 132505178579089) (lf 132507192090855)) (node (node (lf 1253509) (lf 1278031) (lf 1253509) (lf 1253509)) (lf 8120508441) (lf 68725718605909) (lf 1711436586065690716)) (node (node (lf 14966595743) (lf 12482895930) (lf 14966595743) (lf 14966595743)) (lf 9371810785588751548574) (lf 9445746396616225063072) (lf 3211535)) (node (node (lf 88858040197222780681601030) (lf 15436734566) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 12101532530700077006856) (lf 136905372803273) (lf 3490133))) (node (node (node (lf 1207006482650996740) (lf 1105987) (lf 1207006482650996740) (lf 1207006482650996740)) (lf 62126769446957) (lf 1531274456545771588) (lf 13577312605488242360368)) (node (node (lf 118208171548823) (lf 13087604776) (lf 118208171548823) (lf 118208171548823)) (lf 68723839311917) (lf 139103322218701) (lf 1720444884832075838)) (node (node (lf 106113677910169) (lf 116561118134336) (lf 106113677910169) (lf 106113677910169)) (lf 141300197744801) (lf 130307497435301) (lf 3522857)) (node (node (lf 92919941079177) (lf 139652204838996) (lf 92919941079177) (lf 92919941079177)) (lf 12175328519692063703106) (lf 16040943787) (lf 3375461))) (node (node (node (lf 1433759) (lf 16644104312) (lf 1433759) (lf 1433759)) (lf 132504104607889) (lf 123709622509769) (lf 1007715)) (node (node (lf 14563877001) (lf 13087637548) (lf 14563877001) (lf 14563877001)) (lf 139101174472861) (lf 69825498701911) (lf 141304224751857)) (node (node (lf 87650737709102135901454371) (lf 14362894422) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 46734412161093) (lf 66527500755045) (lf 3326269)) (node (node (lf 102816082665643) (lf 136354743648356) (lf 102816082665643) (lf 102816082665643)) (lf 6241755205) (lf 68726792429613) (lf 3244399))))))
set_option maxRecDepth 524288 in
private def p2478461 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2d5e0a2811496ab090c1034b538d421f845884b51834e0a4a5a7c555155e118a3d2c7a507bd2d364568b4b8176234a542c5410a9d20462a0844d08c62a143db883b10212d261c185930ab12d1e2aa8b458d06118a5a1c38315292d061c18464967f16942b140f781ee07aa59ec5c30cf91e9e3e6872587be1c943d34b3b872e15921ccc399035207bc2b18565081600841ce4b398b4210b41de4ae78d660c5457386c0966f01dc13a834306d92cd62d281ec96671ab427f84c30dc22b943614b318aa219fc3604b2f8c6213fc32f8473165b20143e0c83b0f812cae19082d2965302ac593c4b3022520060b6827906d91e0617182928e871d0c4008780964b16442f88b238d4228c43604b21835207ba58fc13f163b02740424b1b8186221a57cc2f915f10e660d483990ac92c6606188c28b97172c3bb4b1784da021258ac60d14311e8613f826f01091c7638e87a107bd2c4e31884ff0dc52c462a08550961f10cc3304b0d8d5a1b02585c44d08e92c261dd808d07711a163428462960f1ae41624b0593b21c144e94b0384a209240f84b0190621eee40f87ba866707fc1994aff817622ba57ec3950ac12bee318865a95f31bc43674af7834e228a57ac89d15e7031c4434af18f460f7a199c33305a12ac61918ab095df13fc3704adb82720b4c16b813d15b52bb60e4833305552bae2e28adc95772aec4b14ae9915e02ec44444e789ce0bfc3684ae78dc22b9652e882a95c70cbc198808494df07c40c081f28fd729bc3f54ae1840208ba56fc26d03e12b7624e86aa95b709340424ad9833a07ba56bc03d15812b560cf8ac895a718342b14ad18bc612e43664acf834609cc0f94acd90121cb6396881d0d412b2e20584090d992b261818292958f126c5404393954a0f4c1ea839308951cae3958ac590361a82561c6ad0bfe1b0251dca3b0ae52b06345868d07610e461c88a988ecb08743b286c0957f20344194abd872a15921c8c3d507a60e442254abb950225b255cc5410afe155255bc1710936040a55ac37906f60f4a559c22d045e104c0334ab1864a0212557c7e5101a1ef2556c1c9154d2aae0e282aa9553091c09e8084954f0ca41554aa5883a107c1ea4a2f893a29fa3b2c833101a1d923f0ca2f0fc12a8e13580849543201c54fc82f0fc12a760cd8292953718543674a9987aa0f4c20183a2952f1cb43ec4a95889a118a3a6c8290e992a4e13881a303d52a46548827104e625a2548c8fd04f6243a547c61b0d9d2a363dc881a9517068c4854a8989221714543c6ff0d5525ee4bd8018950b11343434a8388820f52540c7010d5529fe38186aa94fb21b44d880848fc7207c3f1493b9276216400c4a7b91c2268c2db89a694f309ec0f84a778b7a069c0f74a7584f619ea539c5bb0d551906320835494e329743ea4a6f90762012536c3150dc129ae03883df0e7e20a43d147db8fba1f6a534c52314cf20b441787d694cb29144034a638cba1b74530ca5d100920e636482928c83190441c47ef903e1fba52fc5bb0ac5297641d883894b71fbc40f883e94b3207c40e4a578ae2295651c881894a713fc2914771907e207c3b84a51907e1e1640f87c48e6706e42b8464190761e12082c1050c81172e41d882a820b1ccc47081050c8a172c2bd89a50afe268c0d38a4b92e6030c05f85650ac6102c1ce4733820a19142e589a50b1a190634489a88b9719044d581050c8a21944cd86490c561a5448f868913520ad415b82b111c2225c4ac827b0e660cc404285cb0d411efe40886868e67292c1b645cb84fa013c40d872b0fc2206439987eb134a21942e581b303a215c40cd854103e616dc4d145cb934a07c40f585cb120206240d389a30a821efa527c4b90d7d293603282328e8f1e54394c0710e521d1a525c15f02da0212524c04f112d291e0c281d08c2318440d685628f7f17fc2a8472f8e5e1efa3c3c787148b20bc4164a43912e290605d88bc947f031c45e4a1f85f20d9a320c1050c821b4418288bc8c8319044cd8973143d28f62a0818f037215442b88a3b8fbe28e641d87ea8edf20ec3b74a338012004c0d84723800a01c438f88290e7d1c8600287230e411e2640687e48e631cc43c44a1f943e22f23dcc82f0f71041634a891f0d1226a408282b112b128b600283df0e42205c3d245e18e561ee42304105820a26ac34a891f0d1217844d44a1985f21b3a2f0c86512e60ad415b88e1112e0be450c443f87e213ca082c689135228b44808695123e1ba4184869110ca266c4b98a3312b20cc41978327010a24f413f82870d660b7451c86a11032206c399872b0eee20b416282c70d821b0c0fa81050bc612e433c85e1096e10fc1f94a39934a21942bd858d0cf6238404d81f103e606040e84a378d661b0251ac44704fa19ea519c68913521a54158891e8e4f00143948726945b1a5448f8689145a26a2518c82d145f20bc40d47698e7a209c3b445cb834606b42e54a2d85620ad44ac88e114570bd4514c1a30525178632085e0944f16ac0e681f0944b24f44a489430706117a511c183040a0fbe1f780189443034423b4a1f89ae13a41f941bd837a18cc2b84a1d872a11ba50bca17057a0ac415d891d111a286446b4a05940a27ec2c289fc940b16442bf8a04943724c415682af11e622a450cc293016202fc0cd8018942f215442e82b110fd) (ReplayFast.packedGroup 6 0x22aa5fac7410f260eaa5f9c5410ae52b5e0068ad697cf2f9c5f84ab5801a2ad25f8c2b311512fbe27d850314d52f9e4c582b317cd2fb6481890f0c262bc60068af097d700544064be9802e0054006881e97cf25fc4484be585fa1b425f1c8cf15aa2f8606280b510512d262fa8b4897bf01c4401850c97bb067c1494bdb816a20ba5ecc0b510992e6e2158a6a95e3005400b87f895b70624149476194ba1b7a0fdc76103f52b5e00b801512752b0600b801510250e4e00b8392956b005c00a8828948f1c0c3808962943717d451e4a17926e25fc4a8499785f21b424c9c25b0cc1263e12f866093170ab41578888930f1a2c34689e4930b15942b1898188160e724bfc2f912f71c0c368497780ea0a0a0ccc201033207140c3497586420b944ba836504d22d8c06e897292eb09c41b2497385561a641688201039d255e2a2833e923b12cc16b410f821e0fb21c9c01510990e461c9839091ff01ec56d48df90fe286a44ac41f15ad21b634f8a16803321ec00c486990e6225241dc883107520be424882e905321fc414482790aa209a40fc85d103d2136436897a902f21c440b481590f22052409c84d1025203643b880c9017221440547fb90a21fea3fcc8530ff11f7643287dc87e721a41f9478390ce1e0a1bdc03d06f522ee20f8ac090c300ec52343b1883e0ec21d7c41f075d1f4643487d08757105c1d543a9882e0ea21d5c37307550ea61b983a887e721841f94017802e0fca006c00d07e5005600a83f28033262c00c48959302006241dc993003120be44a80189053263c00c4827923a006240fc9570031205e4bf8018902b261c00c481391760062406c9850031202e4cb80188ff7237c00c47f991fe00623eec97300311f464bb80188f0725d400c43ed87da00621bdc37b00310f8e1f1801886f30de400c477f8f061dfa3b6c7830ed91d863c187608ebb1e0c3ae47558f061d5239dc7830e751ce63c1873880e31f4403847b18fa21ec239bc7d10e6d1d6640b87588ea7205c3a9474b902e1d2a3c9c8170f25116641484588f9720a45784005905200123c5c8290f951cf6413873c8ebf1e2c3af47678f161d9a343c81f0d0d1e6e40f879a8f6b20bc3da417f905e05fa3e4c7dd0f911e7e3ee879e8e8b20343a247f7901a202a3f8c80d0fe11e76406879c8ea320ec3a84687902a1a1a3dac8130d0d17663fc85d88ea31fdc2ec47458ff6176222cc7b508b105fe3a8817e80e31d14038473d8e7a01c23a0c74100e10e4655a8390873300341cc4b3780ea2cda1efc41b07bd2b6e0408ada95332ad454c4a3d8b0628f250dc98f14352b5e1bd8ad6942f0d1450b4b118b862e6a53bc57f162118f602a8a76838700cc0e141bf806606fa06bc03101ad070601981c088b30dd422c463b883618f221bc415086d0e3e1b8838e8a1b106c31d450b88321432284c4190a110e3620c850a808f0dc41c6402f805e011a1d5c03507550ea601a83a8886b105421a4439882a10e206cc03101b12dce3858b72963f108458f4ac186f62b021cec3790739016e01b805a80af00dc02b4059806e0162224c41d0891112e20e844a81cb00e407240e9807203a2071c03901c5291e1258a46839f00ec0e7464b8846192a0e8c03b03a1145e210851687370de41cd439f86f20e7a1d0c37907411936211864c8a37108428d45158842145228cc4210a310ec61bd83b08c9f108c32743af86f60eba073c03901cd2e1601b8b8481fb00dc07e4b29823a2ca25ebc32d0df60db25eac6310a8215c25e9cb710d851d0e22680d108e90c7e3a1831e8e3f0f444cd40058e3e00125e8c5990b3e27f2554c65b0cc218bc1318a6a8f7f20843c485588ef31e2c3bc477790761dda04ec09d15511e8e2c586a0867f20ec3df433d867e01fc19e43df87be18ec3d188290ff92f3e52e88188823103c2088230979b038423d4b9d92822e725e5ca310d7d1016202840f0cf12f262c286a0978f141c2828a6a978b14841da8472978701c40ac873d104e1d3a5e0c62b0ce92efe03b807506852ef6210841d0a792eee51886c2977306e43188574976f1ab436147438e8601c25dac4b305a52ece4a3895309fe25121d1c37907452ec62268460905b06cc0f6472b8e5620b25d7c5b70ad12eb60b2817109dd0b3e17382ce97570cac194808497532ea42d1858b11dd2ea6470858d13492a8e13c8aa2974f03840814ba5809e028a21fc3e7087d2e8e211841d0cf52e862268476973f17fc2fc89fc89eb10b433044ef89ea0f942774b21809a2c825cec85901092e6e13e8b9980a607c25cbc45309f211ca5cac8310d7d2e4e35686e08f1f205c3c74b918b221a825c7c05503e1207640e881f10112e361dc8b8b88e62a5e3e087968f8b2a5c3e24b898c261b3207ec097003a03f402b4b8784e20d9a5c2c097003a03f402c4b83947220aa543c5c1150d1ea63d483de9703135425b4b7f885e0ef25becb7516021b0a5bdc7e50aa12de6226838308c62abc2a74b7785da0a4a5bac4c308c12dce2df84970d552dc63408460950b0e0c5424b6f86020a4a5b6c37d0bc6159a5b5c6c5160211825b4c7e30a9d0b3e192810d059d2d9e2dd856496cb0e9c2b94b6384ea09a4042476984ca1da40384b618fca153a55fc6bf0fcb2afc3f24b5f85ea0a4a5aec5f10d811cfe39f807096b70e9c5acc5410add)) (q (ReplayFast.packedGroup 6 0x1b04532865a998b119461d837f14d5330e36188310f762d02660c6ab0d1a128265fc27705ea0dba65ec5ff183d32ee41887bb195932e62a7868308bd2c8e17a8b22996f06bc3fc4cb59916321a64bc8cb018a325a659c8b3018a209a658c0c50fb932862618ca10d7d329e1808ca6995f0acc15c89188ba7174c19f4cab8be216540228383195532b62268b749957130c2168ca98d7e0efc3cd8830994f0a4c013819f18293296318865d03aa15c25a2cb450a9d0f1e29d83c70a71328e52286c2994320c43dd8464800300042c682bf114a0ad434c888c993f234c05a880a993b206c64dc7b91529326641887bb08bd31ae15f8c6a992f232c05a881484c70bdc45a40018002098a64ac543183d2c8e1b4836f04ea2b8a000c15300020afc635889b1092325c59188a7110e0bdc6208c929647226c42486b3164617e444582f51929325e44d884905b20b744458c959852324e15a888c825704ac09a852298df0bdc4614bd9818a2f625a3c28f08a21ed2554c5430a9d293634185728f1b02d406287828e3b212c45c8a6a80030004131454d96e21afa1c7c8fb060222d2000c153057e227463580010d4107ee0d68b5e820f222c4438bdd18d10006359881b148a000436086c30986221c45082f70e22229c2f885f9190e228a000c2b5111a226c42482d905ba222c4438c87114631a40bb819f0002178c2f888a704ee29341b24001856a0b6416e8c87114620843fb881b148a20943af881914ba226442388930d661afc26184bf098e228438886fd114e22b46378c510f5207ec3d487b900021c9c54f87b9071606445a340018e3a1e343d4875d14ba31443bb8001051e11440838463067e2aa45358093011a10c432e838f0c6215340e181da820f0a3c18c8107059531be44382d91036291454f881914ba1acc2f386bf0986228437e88ad0c5e31bc36f4c91862a1b7a647c30111a5323612a865c8f4f18bc36f44c98f4e1322645c2f705ea22c2644c8c7016a03144344c87852632160d781ad0342320e3fc80b51161320620a84190a4130de1ba837108bd25fe22784608a8b105420d865a831715140c541599376260c43a8a6a82a725fc0ac88d9111223d40a982bd056e236c46b89970e0e23c42c2869911dd054e44488f502a60af44cb88da82a7239c44488f5109e238c15e82b711b60be437887090e0e23dc47588f10d42206440d882314ba1ee454f87db18a230dc61d8c8302a63202641c8d7190610cc29284ff0d3623a2641c8e71876213c4718c818e7e22bc46e88e3052602d406281890ff617cc0d088ec98ff18b42b74a4d949a2eaa620c36f18820da263ec5b5073931ee062883a82b325fc0ac8c79857e22aa5f1c2f711a117ce61e8be30be61f2a632c9cb002e003400a883a82b325fc0ac82bf11390e4e4d8839282b325fc0ac8c650da20aec17c889098ef18343664beb98e62faa63acbe90c2625a2636c6150c3a31b2639c60d0c3231b64e18017001a005400c4beb93fa26f43098017001a2faa600c8cd0c1a23220acc97f02b2098a0c5c18b0aa11d3e05a80c51275098e15f888e82b325fc63282bb18da224438488a10e0e229c2cf86a110361ee461d889105f21c244508707114e167c350881914ba30dc62888210fee208c3ed881b153e1ae444c88471126221c63786e10dbe18bc6398c0104c6195c39e8bef0e9e13040ac852698e70be4638c5e30da530063308c0108661cfa637c315111a0a4c6348189033e068444588a30bea29dc62ac6991149132e62a846118be132a636c8ad0de231ae15d889098d302d4062882e98cf12ec2914c65857e25fa631c303060a22c24abc7a90e3a1c9c3c6828d12ae0e3a630c9cd0de2256a62fc46107fe118a265c7250f9a132a62ec30917f1316e1ba837108c526de4db87051381316662c896f0dda25a262cc6f10e0e283a62bc9190e1224a262ac44f094e1182097c12d025e1b82629c41b08321b7261bc6b90a0630da600c6610cba10ac6004c518d720c5c31a86de97c730f42ac83890f9525fe5f188f511e61a3c4bf898b11ad311e4728c4692ff25fc46d4c4f90821fc42b74c4d8d0e20fa625c0c50ff531262f987a4988f003400b80150ff531161878c0a988718c46044be785fa30a25f1cbe717c624cc3478a1098830cac3d04c11907602d44684be397ce30445f14c3f8c621b723d8c4350f621d6a61ec5e50a86154261dc44f0976118261cc62f0bca197261bc3190dc12f8e5f18c330da12f8e498894f186e25ac17c86f10e121c1c50989f514161ae45f1891104b61b4c2f1869b0d3227a450384ff14c716243188a62986f0ae44544c3594c21972619c305119d30c65f088ce985f1a3c4924393801a0e4a616c3050da130ae18288c298530dbc1b4832b16c5309e34788f8984b1a3c48f4be992ba2fa2560c00d1581308e344868f126930465f38c110d1e308a3ccca9f0f31304e17c8c12984725fc48c4c218d720c3c5774c1f831e154260ec923002e003400a882698370c1445a4c198f72119260bcaa10cb9305605a881e98270c1445b4c118572300a607c6b915dd3036009800b0195302e35c8bf898131b7452884728c9709243254c0787061552602c4bb09821ea2601c68f1119300631787ca97ff06245fec29317f70c144434bf98c621b7a5edcbdb110d2f9e5f38bf78566) (ReplayFast.packedGroup 6 0x11c43db87c11a9f11cc3448bb29a9b152c2a08d130ae6352e3f887bc9a93098c49b4d478a9e351633f86be9a87179c35786c09a8318d43178a6a94d329a4361402b804200ac0f74cd98ab633644a84d3f836615d269ecae5161934ee5fc8a5b0ae934e62f88b5b1a6f2e0c5864b7d889a130c5be4d358f762dd2699c945089a251c261895317661ab4361882b106220d43e087bb1a631f6c5e2845e94cf1afc53385208f8b1f142394d2d898634125acc57d0c622d625eac57d17a92d6e3188b5a97972f2c3504d018ab62544696894709863402696c70f06ce0c2436f4d238b661592683c37d0a9d339e3188cd4965f1ee45ba4a258ae6216667e84788d472fe433f856e8abb195c5cd86b50dbd156e51286eb12a61bfc4a6855d126e156c42c868f0d161a3445d86a30d4a34b448b894b17662cbc15682af062218c4371893d11b2223c42080551a0e1fdc1ea88fb084a097c32f4b2f9a460d342c38947085a254c31889451a460e9c673834b0d062cba568cad10ac134be21685249a5b15ec51286ff129a157449b868f0d16245c4a582ad0afa23644a48839834e20e42b14d258d6a3492695c44d08e531261dc856f14721e5a2f2c5e5189134a606681029a4f18c45fc86e30d6a2fba692c6b714d5348e4a98631128e25145d98b13074e210c42087c90fe211cc690c6830add347e35b86dc973710cc5cd4a258aba24dc5128d1e8aaf1a0c2ab4d178b6615842018b2d8cfa19cc124864e944b2cb44a68a25127a2e362df8adc944b33dc596894d0aba24dc5128943092a2a1c6874a2587662cb44a6845b144a25242d9860d0ac2158c5658ad180560e720ebc5810a82075a512c3830b02152c2ad894708b60ecc42b8939127e1a243468953176625141d3844d171a11cc21387c31a2e2a7c5128ad115092cb659688d90aba24dc690825f11f62b260d18ac89a43156c4a3855d126e348449e842d0d16252c2c386890d1e1a344a98917128a18c4188865f14c329845894d21965a23642ae893715d6347e447868f055e245a68dc5f50cb9343605e88b49a170ab449b4b2d8aba343449b4a218bc21f5a2aeccf70aba342c46c455d8d1a251417c87030d9e178c510894d0aba223c50d857b0ab6251c2e2893d085a0e9c59647eb8fd615ba596c9450d1e245c34480d112a62ecc57d8b2d08f134563dc8bb09a23178c3674d0b8aba223c67ac68f0566245a2e4c68b0b91288617c868d128a15744478a1b0af61c0c2e085b30b7e169c46c8949127a252c02283a719ea250c22683830d1e0eec48b87970f82288267ac6cf0c0a33d2683cad51a0d075e3e187c7153e1e743f885550776075c2b94d098ade1fcc3f787c9107e11cc60dc68119911576381868b1296156c34686891766254c3478917128a286c4a38c1b11b20be414989970d9e02fc05d80c3016206242ae84b9081e178c4a1893b129233ac276819f127a0fc42df8622983715ec2dd85c10b8a25244a6893d0a8218c41d3856f0fe61fbc3e4883f08f20a745894be582d209e41b74b79889a118450b847294371c0c34789170ab60be453f86890da21a2c34684b9129625145d984691286113423087b70f821d0c239888f074e127449e4a178f721f0a2adc55b1a16252450d8a7f092e1a2c49e8a170b02252a50dc57b0e02156c5bc88fb1a16252434789170d121a2c4a9894b142e17145b988d9129a18c450d4b7992822f9417e84df09a2346c3674a178d16252c34489531a16252450b89430e021a344a2844d0ab6215c49c893f127a2de41c185e30d9e1b3417e84b911f628943008d16942f156c35e834509b6285a2adc7010ab6306c4a1848d0d55306e60d8cf78d16252a60dcc1b092e24f468a87010bc61a344a28b791a1225225bcc58116f1306e540855b9a2a178c49b87010af61a344a2855b1286306c67b89490d16252c5bc8d1112793476557845e96f315045bc455b9a2a24dc24684db08de156c20580291a220e7a68dc60b15ad346609f851a9a2f1ef43c4879d0f6e28e43e08541074e153c239856f1612174431c8bc69a2b1c0460d86ce9a27113422d8a249a231714687c8d91a1b1a3c15689169a171c04684cc1b19ed341e05f80b1127533d667a86d09a0b030c4a14d0385f22d4267ac94109aa33d2680c943018e22d267fc60d0d9d33f63e487f299ef1b4436784d119ed33ee61a8cc899f306940cd893a99ef2504304861915ad33d62728ad699e716dc5694cf1922e1acc4994cd385b6334a677c2d905251e1e12f85f906aa1e1c3604ca7916e329c47e4ced8f220ea2675c3830b362d04557855899d3092c0c28204962f09f458b4ce7874e13fc2b785250fb61fca672c3830a820e9c5bc8a950f6e1ef451c879d0ade194c1dc4ce383460bac1494ce1804e032a3a3c3a90f261e9209dc5710ade06dc3a383a881c704ec0714cdf8fe21dca66ec029073d32562f68c9499b7114c22a8a2c85130a24145800499b317e42f888fb03f62522655c42d008a17c465583830cfe153c3cc83be99af1b74530865a994b1ab42bd85b90b5a25244a585f10a821afc4158831106628e43f187f7194a154266acb0d14ca197254bc5390a7e13dc2128473152e0ef2669c2d905be23ec45a8293033e1d3a668c3010526067c5ec4ccf8e1a32fa666ccbd0bfe332e3c488330d81332627f86dc998f))) (q (q (ReplayFast.packedGroup 6 0x25845b9896305260b64543896d0d5a2df46b9c95f1943031c45b4be38d1a1a2c34782550b8a07b40d981f317c624644b0829301a20b646c1851d092e2aec5408d7312ca15942b18abd06fa178c4af844d1941360e34689610d16259c328868912c635e44b285650ac60f1435586c90e312f8e345868f0b8a09540f9804d03da06cc6ac8be30922125c3528d8185260bdc065801303a201fc127817506d935de5228ac297c71a34345868f0b8a310c53f8a5b0aca158c55e837d0bc635c45f189f713c2274c149844d05b232865868b0108c52f8e5f189eb13a21ab46504be39aee2f8c1494d778d5a35dc3db8d7d1aff1134261845e9afb230c17b82929aef13fc3e08a5d0e86332431889d69ae3249c4948933124a1ab469bc4c315cf32ec35f4a5b94fe1a34345868f15ce24b449389291266296c4954ae794fe1a2c6bb8d7115ce27dc69b89f09ae31a344c38d711af718c44158a391ad52b9e34580d109fe35e450482930be20b641718ae7025535e627f86311ad61fcc3f787c9107e306c23a4d7785260bdc4644d75850e0c541514d7392da259c69bc5f10c620a4c6b582d91a6d35c64f582930be235be16c8b0c9adb1aac44888ad113e22944518c430e1a29fc45088a71156296e31886ad1992296c6b5c5410afa15c26b4cc430e1a112a6b3c3e1083a107c6a683cc9acb249406388b29ac723e412f892e9ac31a3c3468927055e227a6afc2930602221a6aec5c51ab701540f94d598b8a355e02981f297372e6c32b87509aab0bbc17c894f061e25aa6a9c6950d36284c27f89e8828305040724d5180b6040a6a7c01d02051d863568631161a3354415834b0ec1353601083a2813307b404c81ee958323045604d09874e13fc684867f0d06302253ac70714e92c7609c8b1c9a77271c3098605156934ce0408083068534b60d082929a271abc2f586c09a1f06cc0f54d0d8c6215c25bdcb7b15851f863f085509a0b03740814d0189d2184c369408d82d2023267bc27b03d902360ad80848117022c04686608e9f05941b745ef949a11ca131ca550ae904ae347891702560abc13189368ab71abc2f786c084c7098c2ad88d9116a0a4c0cd874e99eb007402c4cdf8afa13e266cc01f00b132963f28b0c98871c3c3554c3586fa11ba5d9ccdf0ae52ce650b8bb094e31e14356883f0dc1254e3708a710a45215e06883a717411f1661a86de8deb20f454f854e8ab733d409544f997f218c461a412b825624dc27c8d0e825734ec27c88d9025624f434789170ab6254435686f50af616fc2dc85ad129a25244a585f1037218c42a08ca50ae21fb451c87ef148a201441f86c10cba0b6412a8d008deb223c095893d15ba13e446c868b12961a3c48b81b90e1a25342c486310d1a251438789470ab625443568cc910821fc42b8854112921b5c5d98cd903f6298c12d88fa89f3223c095893d093a156c4a88aeb09f2251c37a86890d161a344a9894b128a1ab43e28d2d0e1a1afc4a6882b0c62297466447c5928a254c4a3868f122e156c4a8893719a60c446868b3312851bd627c894710ae223a27cc12b127a223c57586f512a61a3c48b870f126e0c442ad895119a61ab45b9894d0b8a1f12095c88f09f223640958b3897bf29745fc412b8256251c24d8c430b7625242e0894d0b5e252c2bd849b0ab62544344895317be34e2621c68f122e156c4a886ab0dea1c3c3858953126e25343568cd306221f163458d3312961b045728bf8825733dc3468d05128a0e9c689851d0ab62544226812b129a1a244a2895317661ab4621412b8b7614742ad89510d1204ac3e286aa9a271a3c48b83b30ab625444a485810d1a25141d38d0d1286130c6898d4d0f6e0a7c3e08ba09a771a244a947998a9e1e641dc4d338bc617e42f888fb1292335e0d1856297bf156c4a88cd3126e335c5ef8d2d99b225342e0870d0d552f7e2ad89510d5a2f7c35f4cd7905620cc51c87f71aa12f7e2ad895119a624dc35684b910ae251c38781710a7e1aac29c84250af617046a784f719ae253242bc55b1a5a25422e8c1b3031207b2095cd530912251424a8943089a156c4a8849b128e130c4a98d3b0d1e245c3568857127e1edc3dd87c114ba20c43ec8b0b08e62e4c36e86bf1a6604ac1d3831b0ca617442178bde9aa712244a28495128611342ad895109362dd44a34d518d161a344a58945074e35443558a730b8225245ac894c9aa31c34387894d128e10b42c38cd915f5353e2d785c1129618c44a64d3b8912126c5d94d33928e156c4a88489092a2ecc4a184c30a41342e3f687b908bd13e644784f916731a344a24a978d5a1afc5328afa89f313e467b47c58e1a34cc669893689f31a3c48b84f91a1517863188d3a89f334143e283a70b1e1a3c48b81b908e2113427c89470e1e05c42f084b9152e14e445a803f156e02bc0a480e88bc31aac22683a7076635344a485b3129a1a244a986310aea17843f644f9889a0e9c2c7868f122e06e423883b30ab6254428e84c31a9a25246a8845f06fa0dfc27c87c71a9d1f1624d8947092a250c226855b12a235445ba44f9928e0e9c2c7868f122e06e4238855b12a2215c49c893f0f3a1fc42b985750cfe151c27c894d0b661a242b08bb30bc611cc35f8a450f8513e61d3842d167218cc02184f90f8a148227cc50109f229aa6a8c44d074e) (ReplayFast.packedGroup 6 0x22aa6d3cd95055e1a3c6d3892e9b2b0e545998b73055e36546d8c68f12513656385868f125d2dce4538b7311412cce35684ff1b62130c6d98d950346222c16f8b331b6b0d345344db382aa36a26d8caf5055e36be3478d649b5b0b7c5614d958d5a36541494dab82aa13fc6d4c4c31a290e563468d6107290a5e34782969a2b148c68a87d69b4b19dc1e88d9788160e8a6b4c9130dd624526b1c95f04be241269ec5f11b321f9c3f1872f10621532652c5f91a792bf62f88ca51b31287e50f870d0e06283250fc9690dfe25b250dcd9712de1bcc4b446578e161c3c4b44655942e2c2a1cac9610e1a279a1a9c5c5072a2bf450e83d3079a103c0298d68852f287c2e282551b42286c32b819b034a068c14b8655068a0d2c1a982af1ac624945b986ff0d1212444948933191235844fc84ff0d5a12e44a94655852e195c0d2819b143e171412a8da10caa261c05b881f0e0620ea4c3c95f0e06277232ac6550e1e207c05b895e8cab19542488d8c8cab1a2434689870caa274405b88168cab36344fc84b90caa02dc40546558caa2e7e05b8ae7903e1c3400c49f988de02dc1bc498793a602dc43442978cae068c0d38a1f143606242e2845b1b521a24345868d1b4a2bdc6b58dab0e1a261c57382971251261e3468689130e27844f1890713da279c2618d99173e1ab455f4297834e068c6d58189089a2b9c6c989f113de0a5c4fc4ae7834606940cd8ae69b57258c4b0891912ca23f464484c30bfe1ab435f8be3105535ae621870b12c224644b28c8912ce25a422682978d5a15046cc86310fbe28e419f82971ad536961a782af1ac62dcc37f8da5126536a63528a1e9b4f1bfc4994af794ce1c0c57b88b69ae3291c4fb4d63855e358a644c96f055e24d2608c81f016a22da573c44d0d7a116c37b870d16ea327c6088d71125d287e2e28a1b0cae1aac2488497090a287c573868f191136462ff8b6a991309546d08d910256066c0d281a319113696344834b055e35844928929166624d2644c6b3190602d45ec8c8905ba2df440b4d919b222bdc0cd81a5055e30526c8c2e71b222f941b389b1156136461738be506ce0c241938ab1139e26d46c889b89b4300dc01d81f09b3b0c841b34ae7943e195c2e286ab090a125c24881a70346231c34488c30986234c46488c511621ab42ff8ae698231eec41887b709861ab45f186c30d7e085c4834a1f943630446d082af116e304432b85c50d56124424b868904aa1a3c533819b034a068c50f82f91b3a032c36780ab06460b5c2ee82049b4330446cfc68f1165367650f82f9177e0dbc09e81749823195c3478c110336069460ac0b5104d304632b8a1b04aa299c1578af705fe1b4408f836e95ef066c0d28c1494cf066c0d28c109437286c34488ac9437195c2e28a1b1b3e22ac3568a67113a1244345868d114a227c57b883d1b422284621870b1b3936865778cc9069618c4448870d114d2bde533889d0d16229424885c5109222ec32b8a1b1b3e22ac0c48a9f148a2bdc448870d114e3664451839515fa0f341e98407013635a26ccc5f11b452bde1a781a70346228c561888a94cf195c50d8d9f1156299c4538b730e1a2284448834b069e2ccc6b04a678cae2bdc32b8a1b0d1e22346cf88ab1b32224438788a10986299c35685f90d7e20ac52e8da09b4715042be85509b431b5c2e281a70d161a344528d6d05362fe26cfc7030dfe367644888a71b33097c57bc1a31115299e24b84851142227c2618655114e1c34448834b069e2cca50dc68f143528861b3836f177e04f4042824f04a607c41e4867a9437171444686ab0922227424b88a1090a227c53388ab14361a2c45284ff089a226c424865704aa2bdc35c812b1b3222441a982ef0da212e451085229b330ba41b38ab10646014c6bfc1f114de074257bc4ff089a2bbc41e88430f922c2c14c87b50a822bda50dc25506120d2c18a889114360ba41b34be389fe2f8a533c4ff04aa130c3568655114e299c5f1c7c114ba2c2c14e8aee94cf1f5441585210d7e10942f1867c8caf09542e281ed03e606cc5f18d99114e35fc35583c5092e1214450889f0d1222b4347888d0d1622942b28631114635ac6bc87ef053a20fc58946558d5a13fc6ce8cc90cae19545334d9d907a210c52287db0d7e19642904d7f8d4a2f8c3468d99114e09542e281ed036635fc448825f1abe222a6bfc3450dee1c0c38788ab11421a2c44f88ad0d5a17144528d6d0c62332441e8abd0aca1ee444e837d1afd35ee2f886ad1af5366e51c8bd49b332f8c2e2825503e607b45b988a11b321bcc38686ff115a2244455834b069e35845998af49b33171435583c90d121a2c6c34d978dee1c345074d9585b22df26c9c9630e1a27ca6c8c6ad09862bbc68a883c9b1f257c38689d89b1b213405a88c29ae335c42fc88f88ee3034418a8d750ee22bba5c1cb830d7d35ee6bd86be97c71a245f18c23055e25bc6c5c2931b130bdc4694be38d161a3c34485c504aa07cc0f68be306960d3c1578d610526362c4978d890d560f246c34d8b8d1e097c47c8301116536263478b730dfe24a44998b331ac92f8e2e2825503e601340f68d5917c636246c5870d05260bdc4664d8b8d161a3c3558491092e36026c4c68b0d1217140f981ed12d2360c1e486a51b0f19f433d82511b0b176c3274d838d1a)) (q (ReplayFast.packedGroup 6 0x112403b8d7e84a335f433e8d8100ee094466c4d818c9e0f9c2248d7f813635fa6bec5db0cc6193c6c3807719b32c0c66c81ec9ae31ab436e4a358cea19ec203809f0891007e13d8d7103da07c400f805900ee28d4223864f0bb619f26b8c27b1b0e14cc223836d049e0744005805914dd2dce46480c516e535be06488129adb1b0441887bb152935ae4b382af125905fe1438541037607dc0c6857302fe1fb26b0ca9d016a03143e84d5986de0d9c197808c9a6b258415789269a2b24a4157896299f72494157895e99bf0f9c6ac4ccb81de11e25d9c7c90fcd0a8e5d982a290b30e9c06888590add313636288310f761f8c65c4b9f918a0bec4834b33816e032441747eb8fd6196a532c4c314ca2a12540ccd305be338c4454a658fca1b1a52dc933055e25b2526c959055e247a45dc1ed01320a1241cc5f1199636620a0ca4d08ed02b605681408f8b299435f46538afa18c467d45778a8228e43568a6b0e8217ac31b87510eb215dc0bd81be86270c4c31c86de809b01341cac1a903e50a5e41c829711560d4e5fd8b388537125c540429790721a244568395052e1714356829b1142125c621868f112222343458311114a2fe441e8a4506a6228c0d385630526178c6b743538d5a17c466f429b90721a2445686ad0d7a1a3444f8849072a194414b85c50a3a194c44e84910d561a3c45d868b0e3222341a988a5068a228c318857d1ada17c414d87c48ca7113469a84c309fe1ab441887d9107e1afc2908653199120e634788391666296c344896e94b71a2450fcb9f1b1520e659983950d1a0a5c2e28839143e2464493885515ee24a4076892509221aac45d868b06a624b449586310afa34546778d36943f20e45998395052e171450f8c4d1ac22bdc6be84910d562af4149836303da06cc52d4af78b8a2bda6b0c1a50336329405b80c7102532965ec88c2989b17144af868b12ce31340cd81a5016e207a626c631157a0a4c4b282d9157715f469b4a1f90721b5c59983950d1a171450f896101da1a2c4b18497189a2aec45b4c4d8d5606240d38d6a95771a2c4b38b77052604ac16c8301062a302c65288fc943f17143468af7143e299e4638a6185ee02d40628a9d10d1287e07688c505ee02d40628a9d102d03b627f80ec90730e545998a210ca20a5c2e28a1f14ce20e453f8497189920e65338ac90b8a1a34345896112be259c47e80d1092218c43558abb107225942be8d790bea0a6c530865c989b1714381899705f229fc68182930d9e12440cd81a3081e2f646ac862294cf1a2c34685c513d627744b688831412034424888bb0c621aac62183531ae228042be8d7905362c4c42087f70cba17d45158912943f2ccc510868d0b8a287c4b68a6713ee2bde24b8c4294cf27ac27f8a670e861e043c2812b107e2abe18a8c0e943f171459983951442287c3558af718260a4a50fc45b0d16194434684970d4a358450f896313e2265c17c84b905261b3c2f18c4d155e2ec26b0c961132e0be468182930d9e009c0cd81a3081e205c31180b51ab30fc42764b33855e2ccc6d74d378be2335268ac19b034a335e05b882699a333444614b339666358264fcce30526009c0cd8c82989b06240d38da313dd2cce15783951666308c62682d9055e1714347868b125224b424b8a811266327c2f185f90be223e466b892a993f1ab415786c10ec220c42be87bb1256069c2b2837d152931362e2868f0d160a4c494892d0312069c0d18497150224ac47c893305be2bf2599c2af1666308a5cfc19b034a327a599c68f1665190616c82ef02563084187864096e7203405a88c8966713fc6d982af14431dc4499482d85de0b4a3b8c8b3060a195e45980b50526066c65943958b8a0e54355868f0922125c3448657068a35843b8882d055e32244948dab124920b63b886571ac21a245b98b3311591dc62e283950cae358434486ab092e1244345868f0ee2229c5b988ab115a2234452889d089a20b44518541144204ac1778b398526066c569cc69110d288635c8c2114370a1c6264771868a0abc6448929124a24cc27f81550ee23452416c1a715a51dc625c8c2d1165195e2e283950d56125c248868f0d1a20b450d86570ee225844b1896d12be246450fc4ff0e861f0c3dc8bb1182612e436847718b8a1aac24b84910d1e1a343b889e7141a27cc49789d909fe265c3a184b91671286e45387711121195e1ca85c50d56125c248868d14361dc44b089630cae257a3b8c5c50d121aac24b868b0d1e1dc250dc5c50d56125c248868d13ce27cc32b89d8905b171434486ab092e1a2c347896f141e1dc613d87710336286c0f88b11079219ec33e85db0c9e01fc129882c9437361c0e8844500fe093c416c36d06ce0bdc0ba477184f61714355849709221a2c3478cf71ab207cc0268d808caf171434486ab0d161a3c07684ff12de283c4e788851b1209ec14983671442066c558832303a22c4232ac19b034a36321cac3951b2a286c50f86571b2613fc3b8870d112203b46c784911b06066c0d28b9e81db11346d480ed0caa2dd23b8cd950cae364c50d8a1f0d5a1af436b8395114e1c6469b878102561714347892f05261dc41b1882c9a6f195c50d8a1f1b261ab40cd81a5034e068c00c89fd121e17fc69b80b71b1d36566ca83450d1222b43478c889b2b36546d388a70dfe) (ReplayFast.packedGroup 6 0x21b643688de98db1a3c6a94bd9818e2f62634c0bb18d12d363058c6c95e318246394ad792062bc255ac94115ad253e4e38ab4876300f41d843af807a0eba00ac12b129d00364e7800d00291c9e22784510e4e2d320e7c185039d2d363ca87a9075231fa50fc689169a25bc6ca8a1f11ed308e17b8d06969b308c1578b4c9b2b308c1598b4c9b271bfc54d4d8d8962146a6c5c0a9020536261c186cf0da2178c25c8d1d1509352e6a584629b0f015454c4b4f889a15042c08383169d360e0f9824503a12d363448b4c9b030cfc3ef4d7f817e2a626bec7b708c535de2e086aa99b70e9c3ef87e70f8233643cf84770c5a0ee42148cda9ad716e455e4d358c161b3a691c2730ced34863f286c49737170438586aa8e4701043914015939e005c00a880a8cb319645cd4d07816a2a74062880a99eb15042c0855099df0c8c16b8183040933662c383a719971f0451c8d2108ed330e13c8d56991312e42904c358bc6341a5f9c69b01592f7e5288cc88e8f13fc27d8746964316f45904bc1948a1afa5c5c5f504b219725c3c6090d9d2a063f7883f181529361848bde944b0bfc27486d48aa70bf45c3404984f201240f9417b86ce0da4135808c81df007c3448297149a32240bd85530d1635ac48d8d7f01de34544c0868d1a6903be2c386310d1a34d45ad87ed0fe62a7c522879f0f92289467d8a81091a30d40774a818972136c52d86ad0be21afa077c3a70a82161c62483bb084a03bc23c84f70a6a153c26d85f114b528961c18bc09303161c3188d08923716ec53981a70fd215942b1846b13011fa601485648aa7289400f8689052e154c3f4891b1afe1a246448a5b003e05ec14b8a4d1502207c54e82d90b261a3469a868b1a7235aa48dc2970b76069c48d866495cb2b94605491b8aca158c06389808fd30a5c344801f0aa62a0440f8c131539154e0bd8c89055e1fa448d855296cb0bbc54e491b949a1c0452d8cef123635fc2dd868b0ac635ac2f185870ec1246e15785930be21d8448d4a2187062d123f4c2af02f632240c481a71afe332c3f48d150e02296c57e891b8d1624b23f4c2af0a3a154e3b8871882f724bc1578968803f1a2414b8651003e039c37f870b02f61a3c5268c8914b634543f48cfb144235fc48d82d9153a28942a98a81816a1992512c0c50cc928862e081a707ea00742e08d230ac6183c1ce491b89861ab466147e9818e19923b1cd771079199645982af116d154e41382af15cd114e2c08bf2885f07342bc866503d9046e04c811a87fb10bc0ab8526867b16042a08b6482f71a3c0bd868b114905ee34488ad003e224407386ff11561c2c45082970b8205ec45181a707ea2bcc446831115021ab444e84c30d8620ac52e8b930dbe0c4c27d85030c6e0cf21fac1f30cda158a19ec1a7003a224c423889900b2021c53583f5073a348a0bdc2970d1222b4446801f1122039c37f88ab0d5a1c2c450889702f60946346889e82f715042c0831109fe2bbc1d3884310821f243f88479053e15ca073c01f0b821a2414b86ab04a2095413e82730d1e1a2c346815d067a2c5c09480e70366046c0c4819b034a069c0bd8897113e2294446882f11460e9c14f85810a820ff4229848d113a28945d04453816e12821fec383016e22720bdc68d0d16293469a8c891ad635fc67a88f9104e05ec1c18cd882f7332c3458d6b1afe15042c0868d1a6a0e9c229856f0c6e05ec30085530fd21f9c3b3879f043a0ff41dc44538fda2a7c2aa417b9996246c490868b1ad635fc2c0868d1a6a0e9c01981d30c72114c0df8b8b02f61d8c10d85ff1441332e16c865697171e6c3c28b0907762f1c66544538eae1d6c3e580710a0a114c5c58b0899eb0abc40f8a7119b302dc67d4cc1982625b264dc381070e28b2538c5410b020e0c42b8a259766155219ec85d10aa0abc424415d92ba226c157892281cf170400f868f0d1a1a2c128827304fa1aac34482970252039c08d8189034e05744518897115a227c4528891111a16042a083a7062215cc3f687f30fde2a7c3e4883f04da22842468c07113909b627f8aef0d0211ca0aeca4d1a6a32246b583a71afe16042a0814d0ae633ec3f687f30fde123454f879f0f9220fc68a8b9709fe11cc23c868106ea00c407780d10aaa15441de8921123223e41c085ed085e0c4c535414d874e0e0c2c085411935046e67a81ee81cf170400f868f0d1a1a2c128826d0d561a2414b81d103ba004c0058a9d01ce29c45268d35191235ac1d38a251982032c67d82ed02ba046c226833d029a13dc23987c30f722a541be83830aca35fa512c3a7091a11ac0638d150aca13fc66c8965123216042a080d11449336615788b294e3039c44b889f114a0e9c5798891115a22341888cc10196227418282ed02ba046c22688ab067a053427b8a7108e5326e2b98bc199361fb2128c68b0b821aac344829704a2123466c8425087a2f040d3856500520e7266cc67d1afa19ea5e0c5c10d560944240848d003e0a5c3478cd9149a34d467d8d6b178235fe4b282af12552f061c183a70b0215043cc8c490bc62f0266cc897113a228c44f88a519b20e0c1d385810a8218ac3cc85e30ce9336644b889d1146227c4528383074e16042a08c4884a3170434482970d1e094200fc5c10d120a5c386827b0d561a2c347801f04a3094433a867b080e)))) (q (q (q (ReplayFast.packedGroup 6 0x77453a829281cf0fac1f086bd0c4e07a4073895c83d31c3455e40e787d60f8435e86270d12273c345890301060b7c0d3868f03a2002c0f483f512362bac07341e98d1a26d40d385c100f2107421181e30cf61c2c4dc8629136235ac061805880af270c02b89cb12060fac1f081e90c4d0cee15e889a844b16dc0d38cf683d336ec4df81e9067625740d38224867707a433685b7083e01e420e82df0676271c50f868d0e161a944da89b9073207c40f68629033a157c4d887d1079a02cc02c433b8b6e0cea0f4c5b7157a25740f489c706770af41cc889b034e18f4061898483d316dc0d383c50ac9015e4e18dbb137e015c1f4808301020fac210842317d636f44a0872f12ba29d46e1892306760a1c43686d11b7e1ba44e389cf0b821a3435c8ba3136a1704306841f083a2a1c14981e9034a11a44d88d9710220f441c1899a90db1bfc4364dc58562271a6e1ca751b7626fc2f1868f138e2b6c5a9c57f16a52b1654f8ac49b83030c44d4dbf8562257253ac3e107d20fac1828ac08e5f36ec4df85e3083a108c3838a750af6170c17c899b0a821b4425c8a9d052606240d285510fa21f9c05b872f168226c26dec2ef0526066c16b8293034a02ac3e8405787d2020c1f58057169a081c1028183041136ee2d5873c84130bbc149405787d60f8410480570c4e0fac041820507d20fac1f08d2d05da2b021e2c5b303da07bc336891b078a29ca6dcc2d91a592af62db827b174508962f1866d0cce1bec388870d139e26e44e386ad044a20c452c8d95157a26c40c2858d03da23926cac7a31335089635683e907d60f8435f84c31b29015e11282230525007607f801d00ad36de06487d09b4f02c405f87d09b2b26c40638ac08413020c1f58209040e060c11282929ab30afc6a9c89b17cb02ec560417b85ce2f94558817a94bf067452f4d3791b6235c15888f297a323c45e88a0a982f305c6d142f1833e0bc4149464d857624c2124c2490c99341e3188d3699e327fc50585f1142132ce1eb83cf0b5a0ec262bca0f141a2dfe3568aee96d717c42ac49298dd6195e367840f0da1010e0218b7e845b08b4683441389861a84167cda7103508b6011892f016a0a4c32b80c51966235c6ca81831a5a23e4495825b0bea08b44948413125224d41678023125e0d1416882d706122ca462b89330d5a2dac49a4c5798ae1b425b5c59509f224b43458dba92530c9c1684413859e24ac011892f0b2a23e42fa825b126a0b4418482d71652104c27c892d0d161a5c498892717222f3c57744138cfe1ab460f8933153e1b4440d87030d4224c2116c0b5196634b4495865711ae008c4978293018a365447c8917045a2dac0b5811f1252104c3688932982f18c460b4b6b804624bc05a82930cae235c0628d9511f232cc696892b045a0dbc1b4824705062efc3448dba88270b742ca85f50d66104a116c9170b2a17d41168db912621c0c4998cf105ba104e2618ccd0d062daa116c917068a24a462b870f126633c449882dd1649008e42a89230046053c0b581691252104c1848ab115c6245c49a86b91aa624cc1168931018e2494261895309fe289634689268827008c491885502b61e842098366845b008c0b2822c8ecb19ec203867488cb28c45614023804609dc3b2418589862f2a011c02304fe1d92034c5971441017626184648047061442a892300ba245c5588db706ca049c16a826f004601a41f3820503061e0202ec05d0ecb0dbc209c70d126202ec116c22d1119017649188551ab224d435c88f9030a095413d87a111ae36f41b48143024e01740118069081a104c512893305ba1d944958dbf1b751d962ff818f0ec936fe2d985609b7b1c346ddc9311b730afc05d888c9b6f2ac408687a106c928963838a249b67181436a4d598df635646d5815b0f4136be37082410db9200e03888029b570dbc1b4827f15c536a624d86aa9b4f1ee4522854c98fb09ec1b74c158ace158c2048c7c830b061447c811f0972031406380bb016a22344138d53182a08b44984d91857e235a60ac933124a2154491870d06de0da43d08325122e33c416e868d1a5a249c495844d1b2108b615f865711ad08063018562830b048c13b80c50402305430a8cf1030a08b46cac0b5033e209a0c2c6151266178c13b811f0972088c05d80b5199e22344138931030a1afc4188a590d420afc2bd81ed11ad30560628277024608c411981831829080606282770246365410082309b2b103c3038c1d123a08061008c149acf135c3684d538e0e265c3678d0109ae35063028c1c9a2f18143674d07818e2492672c60f0c063192655c0b5153a31ea5cdc49b1735157620a855c8997316c2654bc58c1e345a3c3c2df0f0d1eae2c98caa8e8f0dcc3a3473d883e108c2bc462989861ab4361882b14ba33243e0844d09fe11cc41887bb08be20d43ed8bc515de09045858133083600c4291852101221d043c983ab07ee1cf43d58631086d188631083e70c51255e1b8895699b7161c66d4659882a1962662cc371989132e20c84ca87eb16dc1fa4c9b86e2326a532c58114c931fe20d8d40978f10645e34bef88322fba1c8caa507211d1e20c87469643161c672471d917e1c721cccb2107312d6e2be8b5a98e71c1c4cb4a858b022a125f6cd67154901362de804c81df03ac07748ff969a2fb246fc07511fd) (ReplayFast.packedGroup 6 0x20e5428aa10cb5020604081e113961c0c50c408183c2272c38181e9003a19441f583e10102154c68186228103039c50f86d701060204347834281cf07844e588e50c49015e07389c70cda039c4e3805714e91896381833b85d21b3a02bc0e7138e287c00e805713720cec4918631103229743e081e1139613fc6648b13130219fc188899b0c4a257453f8a2f0922226c3a189b080af0cec491801d01ce271c50f863103c2272c40c81e90e021a344da86a515ee015c4cd889b01a23362352c1e11396039c4e3868d136a0cec491801d143e18c440c8a5d12ba0c4436f867f0c4a2b1c0ae4625803a039c4e38a1f0c62206451c81e90af6171438f856e8677039c34789c681cf18944ae86a501ce0cea472c1e113960bbc00e865103d20fac1f08ce311c9039e0f089cb003a19440f483eb07c22b24073894105de1b4c472c293034e188a073c81914ba0b0407346a58c4a257440c8a5d0d4a0ac449180e781ce25044ae801d188a1a644df46a583d2239410581e113960bbc0f4808301020fac5b282050d49107e0f485b1083d1d16317874491832d44564862291770334155473d83d207844e582f9153a369a0f0c1e112ba189646082f71ac207a21f4c5f10b220612185c42d0b0e130c54b41e1803a0c2c481825f0c4a271c55a81e1137a0fa44df857d1a0e287a1f4c6250d16271a185cab503d218944e383e9124607844de801d0be2338c4a0830b0d661b044158a5d003a1a2c50f8bf9137d189655a873c83c307a44e783e9124637140f481a707d20d1435e862503c20a4a312c68b03d216ec00e865101060fac1f086251176297c0e84ab583d2273e66982df11cb338c48141e983d2239239ec3e90675107e0f488e5039a1cf21f4c3eb07d20f845de8ab50d2a273c0f488e5003a1a3c34c8ce3138e26fc48185850c62097c20f4bbd803a1a3c34c8695138e26fc4e785850e5a31125d1c3a708e52c06244847a957f17dc3634abd818a2b02552c5f90d8128ee67782d2938706e45ea486d981e1cb6396883e902329645e441e987d20fac1f08d5303d20afc4e3467797e60aaa313c681187d108e05a8ac0883f17e466a41e98d1e248c159862683bf0e0c2f8845f00f32c0435f4057893607a200ec0571386107c211841d003a19dc4ae870d0ce61704472889b0566204202bc9c3083e007433b895d0e1a015c50c89ca80af270c20f8423083a007433b895d0e1a19cc2e088e500f226f433c82771206169c4df85410b7e266c2bd8cbd0fbe28e402b8923037215cc1d38a7480af01e44de841f1386108c20e801d0cee257438686730b4e26fc2a0867904ee240c2e088e50af6015c0ef8ccc83af0e0c22684ff074e075c23946f3819a11e233bc3eb07d20f844e1841f0cee170447282b91aa519de20f89c30846107400e86730de6273c38589b90dfe272c33b8079137a21b44728273120636b44158a5d147629d634689b494771ab45778311102121b615688118d1e248a3e8c351068e254a03cc079003a270c20e8423083e16cc33b80830ce61c343e8861105011f464e1841f003a16cc397c1a70ac510be0d38cf2883f271c00e89c3083a108c20f8677085e226c15f82bd11ca09ec4ae471f874e266a183c0bb060d0bce17986d4883f271c20f83e907d60f8415e8d528cd3055c394441f938e00744e1841d0846257420f88e50b6e16ac2e1827b137a26fc4cd86790df61c4438389cf137236544e5881b0f722914472895d0cd226c438f80b7153a36da38fc2d905ea2b0c481466989862d0220fc41f138d189e44d842f87d20fac1f08be480af0fa41f583e105b20b745608ab502ca0c841b4401d803a271c02b841f87d20fac1f08d5883d305c45de401d80ae270c1f483eb003a26f45f58ce50d1e248c34489cf0b660ab44ae870d0d561a344da841f136210bc31489b91b5207a2217c3e907d60f8416c8db905262b0401380b50fa1107e24a81e8803b015c4e183eb07c2152c2178627003a19a4347841e8d4b2ca416b441f9246107c156895c883f248c37f83e901020be41b783670566226c058816502260fac344829319de34ca00ec54b07d60f8431386ff03a6178c20f808300f21074211867b05021a3c491868b137e160c0dc86ab0d1a26d44cb82f9052611a4013801d1362365c333871e885f015c4e181e1085e19b634589be885f160c3478923037210bc1598dc0885f1a344da854b0bc626c4333842f1335199e2a083a714762a12217c41d084616fc5f686a50cf608a414943f5957e2a120f4c2b31135015e4728057145207861f483eb07c20c0456041df8d5a039e34a89ce80af23944e1805701ce271c0f083f512ba199c33685e307d20fac0f489cb0c1a2fac364842f03bd157e02a8aa483bf107c20e8423057a0ac444d8923039a26fc1498d9503be06940618da4885f257440d8a9f0562248c0e68adb14ee26fa0f4c95d0cce19b44e389030bc60fac1f086bd05be189c0f4881b148a2c344e7869506770ac449141e9834e25744e3833b1336069c20f86a10b160ac40f4433b9ab60cea1fac3eb07c21c1c31381a707d20fac1f0829305ee2b020f4c9bf085e248a0f0c05713860fac20e83e1084607a44ae827b157a19ec31381e1078b0be414941e980ae039c4e382bd0562226c49181c51b4d039e02b89c30b82039c4e586ff1746)) (q (ReplayFast.packedGroup 6 0x2c405f8d618176204a133cd61128d08e6293823904cd35866158d37953a365a64cc9471932328e6098c29953a30a264ccae105622d8a610c0b110252bb620d84190dc52b861108771128d282642188410bdf1f243f8858f074e17ba4fdc6311bb51e6e3cd8b0893e70b4414980b1017e060c413476b833e204a2aec60507250d463568351068e36d21a8c6ad1726254c41e83511945099e04980710aba1dac1334909833e2b820c8c191121127c60d081af105127be05d88b2937313544dc49e183720cf24d0c8b3055a22ba4a3c0bb116e02ec45780bb04420ab4459466982a219a248bcd370c9b193448c82b512d51936156864c8ab310042ac490d8da2195c36784d70c0a311a0f0c7bd0cfe0782047c08f1b7d24261c585548fa306bc0d087fa8de70c44187891687a70e0c55c422196961a3c6ac80c30d32358411080b10d360154025803f0fa21bcc5b183d319de24244eb8815134a2a742cb82d9121a02ec5648b1c921313fc2bf8d3119311f4634d80550096069c4c28dd903ce02ec07982ab06121f444fa89f113e62bb45e489471032297460547d1918a375c46546f393ea27c44e989a113c227bc2bf83a707061a841dd86278f3a20821e9cdd513f5088606186990441092e40c86a084431f446b080b10de61a6c1d880bf072e15ec2e185bd049621a44f989ef13ea27c46dc81c5153a18c40f5818717920954110882112121fdc68d424b876202fc1cb85c30af633bc5b183d30d42092c4eb43d389fe02c435088190f82297412589d9109a2c4c31381c5061222ea125c81914ba308427f80bb0496282445a439781620f4c54c863d14ea0e5c01d83789bb728e452e85710cfe30fa379cd611aa61a6c3798cef1b4a375e6eb8a408de71a6c6798dd90de6281c4fd89d7134a32762cb8c9c8de73754379857f0b0226a2379c6f3193313fc4d486a1103202ec64c46f389fe0e9c37987b7168634c44ed4dd9834e16dc05f89849baf13fc4c08d31141532761c18c9d0d4137564ff89e31b96268a313c62708e9374e3508bcf187d34c62c583a71a6137466aa86a0823b047416b4c99917a32642c586f29b97162c6e54dcf818220a252aca550d41373652a85729b970e9c27f8d318d421bcc40c49039a62230a379c7c10de6240a6e4c8cb119a260445e4dc783ea061a099c13308e9371617589129b8715042c18cbc9b832d8c05d82bb115d36fe049852498cf13ec63347d18fa22d2a6dec72b0d8536ee3fe863a9a9711341c18d4b16b51f4634787d11aa536e60cd81a510d12bb657688730096013c4348085066a2aaa6dbc0050eae06fa481ca5d12051f463e88d589b5715fc3954da7833606944264d558fb6208a3e8c7d116c5252e6aa8a108fa31a644a587d11b4b02ec4654d97816202fc42647d19ac21a6c3e884ff19dd365605880bf102d1f462498d950d422f242bd857f017623143e88c010e5e23223e8c8c311a21ab426187d10c51365640c8a5d1b2a02ec5ba4d958176231450488c30497208c3ed881914ba092c4684a0985de2a745f9494b8d36030c24f490d93ca24344fd86a11032206c52e8a45184236b44a582ef1411240e3e08a3908e61a0434186e1120615ca4dfc95d137e0aaa6b0ccdd1ab302ec45b4d1d8a820e0c68e85549aa702ec4634d338186239a66ecaff0d1e3372698cc9917c9342e05d88c29a0f02ec4684cc58c6e3312679c69b19df02ec4624cdd8176335615d88ce849718a42618cd4839f092c0e74cd597260d24291497d86e60dd44be84ff08e50036274800c9933232c63ac3a7117900c6018803508f1297e01b8a5e988316643504c29816202fc40f4bf589fe2c2a5f9c0b117db02fc4094be78dbe1b8c35684ff13d5027604e81ea97cb13fc6954bbd882e2fd25d5c031006a2e844374b75918a308445a4b638176233a591c0b1017e20a258ec62911a1294627f8c0f14a22c2a58bc8e90c52239a1efcdaf07be1b72571c44d107a210c3dc87c91a612b660cd81a510512ad654e8ab505252b2e1dd8b09005d2a3e17e8a8e95432af400b8aa0956b009c4144ab182da057c0424aa389121aaa550c423105d2a5e55e8423002e2032513c6a5144d29d60e28ad894bf014404249cf99322eda4e5c6ed0da126e627289b8938f271c4fe8597134d271e2ce8591134526fe0e48084937b2af42118017102d26e62118abd002e21a24dac4250cf126c621b85209337005c3ee497592d2181463a4079898601e24aec03900760aaa4a0c9d309c6230a491c0cd120706cc285c309055505ee3e9850a803b00740bd48e5803a2a8a44dc01d1b551e8600e8b1c811b0074046473d803a30a238fc01d16451a9600e8b168cdb0074620455f803a2f9a2a9c01d16c5005e00e8016884300744ba441f803a2eaa04ec01d0139107600e8ae287f300743d043eb803a2ac2042c01d01090f86014846e83d311bc5658cdc83c31e242a7407980f22dd20aec09b014207c2073c5bf0d5502062ca855080af148c1fc8524803b007402b8081138e1a845e4859d137e266c20f8923056e0ac444d873d12b9020653a83e11372039c040868f02b9039e0f089cb0e02287c0f4801d083a108424d80e7158e1a2c29a899b0b7626fc25c84db074e26f44d88b590706113468543e18cda29d450f81e9003a26044cd829701cf07a42e2849d0abd) (ReplayFast.packedGroup 6 0x10dc44481f50d96229c34d825d0472029444b85c30882035c45181a70526221c176830118d2071416d81ed030e180c5aa40d78d5a15fc35088191036297452286df0d8236b431585e31a46222a052c89f0d5a22644498847052a34c42c583a70a0a141c35088191036208c3e08a5d148a1e7c5d086df06261b0c3608637098e178c3e58bc70e922c2406b837d070602944518a25175d1b2e356868f115207d41c7c5850e5a2fe2183c4bf0d85098e698858b074e1b6c13186a0840b18c455d41f586220c240fa82050de6223449982ef13e508160fa838f04160c3c18483070d961a3c14880b1040a005467c82bb11b10816058895d004e02ec4a582bb1276066c41d83ef07da20b4168811300fe081249dc93b0ff5252e591893b83060b42365c88f11560bbc416802705a202ac0c1882e860f07d41c7820b061e0c1c34782930612257418782390dae0d144a582bb16de254446c80bf016224ec0e28aab0d3603d406e80f101e6061c0f586a516aa090c14280a107e2146c29b86cb0a792dbe17788f504071a6c4ae80bf016220ec0e28aab01ea037407880f3030e07ac10186a5050a1c54050853d1b1a14fa4f8c3a7174233f42ba49ef831e17d460b4307911e082445541f583ea0c1c18889ee860f07d41c7830713e22dbc05880bb0fa22a744574c1f95b223ca5b7c307052527c6058834705760a4c34789f113fe2b0c41887e31b8620de34c8a06860f0a4418347e5958617fc3f28a768fa322bc0d288128ccb069c3e8434b8a82160c60f430783ea1af41c7820b068a0c1c0fa838f05da1a3c66a88af0612257405f80b11026071455580dd01e607ac0f786a50af60d1c46686990bf21d8446541f5871e0c3c447866503e9086e5a488a283eb0c3c4478311111a0d1c1a58309052606243478437115222240d388a3158617fc41b88310ece1f8c10d8a7703ea229416a81cd0ced1ece1778dc4871f1ecc187838f14d30bac17688b08f670c443d98a69052602c45b782bb18db31b40d1819b034a1fe2636c8d50356067c3fd4b6f9222067c5914a69861e0c443d9888f111610dc67188888f670a4c0138c0301621a3c413819f11f108e611c83450dae088445083451a2a0af434789f485b706842b142398dae0d1411c82db16de29a411081890f661e1a5caccab11a12dbe5b78a69068a0abc6ed4a6985b608e40c483450dae08845344b6f85b608e40c483450dae088415c8a6997fa22aa52dc30f14a306243c647b385260c146ef478d8f0e082444782bd00291e1e45582bd142110de15c82bb11510d463c688be85b710dc16d82bd09860d441578c6d12610b6e21b84c3068a1b5c11088a9056222341a884ff05b510de21b83450dae08843d9466585da221a11cc6d7068a088433282390f0e22ac1a2868f14b5254e0d18b6e8f0f1b5c1a2823904421e1c3d9c25d0c5209423c3c6d7068a10dc11c434d85b20b7c66982931896009c1a64437868a37721a6cce3153a320a12ec88705be294466942398cca088411c8311069a0d1c12e82bd142224c435684c318da29a212ecb95115508e638b823918f6055415e82b9138a263443e8a1111e61ab426182df12a61e1c5db8503141620ac41b883514ba1cc43ed86df06aa149c315825504ae097421284370f6619ea63dc239044222ac45482df05622e56314888d05b71a6c44f423985b6055415e82b9138a263443e8a110d5a130c4a984fb0a060bc411c801485e30bc448842db844222a444582bb1112068c6af423985b62edc4158837106a297439887db0dbe08e41aa47b38b6e27fa2abc0b518f50bc617888ce886f1ca43d984c30d5a319c293855714d610dc2f583831a521afa2abc5fd0aae2e52178c2f117c1294644582f118d119965288cc50cca34026f0c1a503360062332c3050d1e1992680ccc5060a34026efc2bd119d33165288cc51bbb0abc15c8ddb8d1e375e07788d69b931dc446b490d91e222bc37f890c9b6b02d40628018989722bc46a82f1016a312a662ccc51a03233c15e8a50998b294466282bd016a2ad2662ca51198a0af44794cc5857229422abc3f707f6155a528c22113620884156888d14a21a3c4544a5184420aec4d84a258336069441749b186a622224a3c1a115a521be3948bef0f6626c211ec23d0ae11ce639c87b28e5f340436886cf09ae15663028aa087ff0ffc2ac422184422d2a38cc0b1017e202a351c79f077919ae3188a3914ba1a8a110c2211aa5099e6e488c48443088422d8b19017a088668582671b6a0b64528822112da18a434689608443251c528826704422bac38c85c500aa12745758895017e0f5454c866b0e5d08865288db505b2099c11083110d1a289435684c30c522edc43789b3133e0d444158831106a140c52e87bb0fb61b7c1fe868b13ca0c4c6624a258d1a27ac05d8b1c844308844998629144937564888dbf8602233a694c5571061326612782d08aaf1f8c3dd855708bd2dd654e8d9495c302fc058883a94a308846ac890396c60ac44f74641817622c2133c2671206190460949038c8230a44a346419b6a2b8418889471932240c543868b16ea0c1446288cd11960bbc631825f130204ac32088bd14a2053c02a8d2896eb1a3464c49038912127418282ef118a2dd442187c90d16240a4c7c5930bea10b44c74db98d1a23126dac947153a))) (q (q (ReplayFast.packedGroup 6 0x1d2668388aa8de7131c2fe86be8db31dac458434f869e22f208dc5bb034e046a365cda511490a6e2e2829a8d0f241c4a988c48c9b1d640df4619953a36d22abc6cb1145142630c8ad68997108c55e899a878f0f9c5e243979366113420b841b083230221bbc2b312550d3e05a8cb0869b155c468434786e20ddc2a742818fa6142211cc8af0457235418080b518da0a4a0fac25d114d035e2c489ee813b17e448040518472014415e81f50456027406b42458cf619f4302864e81af07d402882bd055e24c41158a0b106e0af415c88f31592244435e80eb048a097c4ff85f50afa305c52d80d6813b1c14619809c848b069c61982928457014415782bd03ea24c415c88f301d61e1c356822b141609140d385b7069a1a6c2b1856513d2178c1be8d6c848b07d402882bd055e24c434c8051057a07d44ff8a0705020912189c5c30d4a0a140e481ec850b170c3528d57010909160fa8051057a0ae4479824505090a7e0e281ec850b014407581f50f0e0af44888dad10621eec415822b14160ae447989a90b86150435682af1262271443e869b13d2113454a8bb10d0e317c1c584bf119e02d45f08ad9038a061c5bb81ed16aa00542e7828f12ad0a0602882bd03ea281c075878700a20af40fa89ff057223cc3268911048b068c6df82928457014407581f50f0e0abc15e8931057223cc11589a9048a16f441b82bd057223cc0d38293069a1ab414086c110562974622801505da233a140c5e305b630c2122c1f500a20af432880eb0f0e0abc49889ff19e220dc2be834f068e1d82115c051055e0af40fa8931106e014407581f50f0e0af415c88f30b0e08ac0d3834d05261d842fc8dd48457161c328805101d607d43c386ad057a27fc678834f068e1d220fac3451bba0142052cb631151027636884d11a761b3a028c051013a02940fa890284370d1418941f58d160272052c88d05621a2c454409d80a2086c04e89028057360c015409d84360a0402881f504722e6c24d845b068a02741158245134a02944d342458b8a015444a8d7e84572e6c24d81a70b76132c6ae8563112a015431e824516a20f5411584430509029604e8239072e1a3424d80bf08b60ec4052844d053e247c4d589a3078e150435c8a1b18150a7e2e28d86814b267c4f585c5158d027611c868d013a3694052829e8997069c2dd87e909950a7e11c8b9b04b902961d383b308b6161c318866b100a02fc2658397053e1ae409580a5140202c437940a58b0e2d3c05281890f660a4a14fc587074e2fe414f884112561fc45ad464d9b5a17fc41887e315090e5e1a786ca813b0ecc5cd869f08b62dd44f389e50b0e02fc2658397100a027452e82ef18160052265c1a70b7626121cbc9e70c62278c052809d1592241a10dc28100a207d411c888d114a0ac4454801f052e229c44b85870d1a227c1d3866b0fbe0a7c35686b91156223c3808ce30412246c445818904350a7e5fc85e110860a7c3e48ba0850301441cb82808627193418982b111ad0e5e05d89a086271934479428193162232052c25f1a3502764f589e3069e279a028c0a500a21a646d24051814a07d411c845b068a15ac347831309962d8c15d809d00a21a6c0d380bf076202c41408577072e24f435c86d8872f126402a85bd072d1b661c789f2850326ac41d81c50c7901462b586d711c223d434d83b10aee236402886b9071e23c2028c4990e0a183422085b5165a18441ea867d0ce6014432182808aef08240588664813b08e45b182bb0ad60d146e0869b07621b6435c809d017602fc1e3849900aa02c42bb8a050d42206c54f86f30f1a082445a478d831231b46f085f514ed1bce4068b6512910f1e49e82ef0162080e54e87dc813b1ae42b586d70d360ec450089ab12a215fc24c80550d4215dc40c881b141a28e452e87b90c622f5437181b309ee02720ccc19b1075027624c80550aee1c54058888308b602fc5b88397107612e40cd8199078e027410146d98ad608e41d880bb117a126402a8577140a1a8440c8a5d17f22332265c313014a07d44a5869b0b161a8440c8a3919de34c41d384cb0cfe1b642b744cb8b161a8440c8a5d10361ee411c851d0dbe18dc22684ca86271a3c05281f50de624ec189878c93e7152c53d8a4a8f1b15ac11c8a410932015412e85770d360ec22bbc5c315050c4e49d81f5014a1a3c379845b07660c4c05d8dd911990c4e2b583b3075e24ec0e986ad014a0a540fa82391296162c35088191036208c3e08a5d153e1e7c5768b93062613dc3c68bab0176232445c88c507062a141d385050a0e17f4584857692971a3c5b180a492773374052478d89062f323a4c6c110621f8c52c8a850d4227fa379c6ad17f220fc52c8bc916c50d3e2be85f1069d1b2e05d88c8869f1ab43b0834f09f11a162268ba284bb02ec46640a598aa0294455868f086e222412e88a70d0a10bc451468584721a3c45480a504ba229c0fa88ab086e2224564888b0d0a225c22085c30afe1c14350881914ba1b2c2f186730d9e18ac17786df0d72223a365c8a90afe1a8440d8a9f0a8222ac5ff85508d870214129867a8d0b15fc1c186a11032206c3bb87b9153e2ae45428189043208443c68685160d09764548437111222ac564888b03ea161406b88a3034e2ff206bc25f0bea13e460b86b914a1029662a868f1152) (ReplayFast.packedGroup 6 0xfaa1e4c5c304f60d9c1b783c914de2d340f843c9827a025c1e486c2872b111403b85c30cf6361459e404b80960e523d9c1c5182d1bb624a86aa8b971bb4366410f9196043c2e544bd8d6212f435f47758bf2264a365c6b914d90c9616e8aa4821f1ecc3ba892d0d96232c05a8815021d0b5e104832516520b5c51d496782d61c441b748ef84de0d9a40ac0c5153a20520e7c0bb0001043e15988ee815b043c41682d1015a073c33b48a586de0da419588e490d71eec6744775992e1a3c5038da5114a286c3ba80130016032c17b8a9d057e23ba3d9c2f711951dd64b388cb017627dc45245cb8b9602ec45245cb93ee259a163c2c70b961b023b9ca5b10351d1605d8c6a8e4733944b5440d8d7207e43a241a9896a2d5a012c025081a0e8a024c1a90091166e37d8cfe86971dd46e1430386de0d9c0b683ea82ff28d43b9870d0186239c5c6899d02fe275434585b30d1e275c3d98689143e1a3449289d3078e27440dc84ff15a228243068b7f13b905fe473868b13ae05fc386868b13ae1a244ef8b8d133a1a3434789d1124a27843f687ef153e20fc5cd817113a62dfc4ee82f906061b3c48285e3069505fe13b890511ce1a244ef870d171a26742cd854102fe0b6417c89dd0d5a33320bfc27f04de29f40af812900f609dc482825511ce1a244ef870d171a26743368369124a0fac0a3894302fe1b966a78d5082ff1ae40dc8541031e166c4358979135e126c24489d313a217bc27f83a713c235d4372817f0fea1fcc06986390ebe1e7c0ed80430e452e6e386836f199e0be44828dc313b91d8e3b18b7e954732ac3bac5ff1a411dce55189d88bdf13fc3b985ef0ee928d660a80c314692a8e05e88cc946b0d146c789d915d609ec2e08b9b146a1d9433d844900ee05740278a6f0d161a3c0e84a3595d609ec2e08b9b1b4228d44e98aa30c561a2416c89d113ba277c5f3883d148a277c2e0899d0d16275c684858113aa2c341e385e315a130563818aeb0186276413d85c11736368417c8a348dcb313c3724a3586ce0dbc5588253146903c600581a11829038e07880a901c5341e15b89189a030ac44464cfd87e6005c55e842306f211ba319c633036e15d2648c6b9192133e631d8570887710ec5964cdf8922125c66f4ce98fb2294a672cd5911221a3c0774ce381560b4a66ec4ff089a1d0c59787c299ab0bb445b40ef92320acc07788da96c32d8435f4bd3837205323d7c6af0bd61afa3c7c78f0f5d296e3dc8a4517a50c6627f847882630c6416381310dc1131636384c50f4918b63168a5a99a7356444843178cbe27dc456423b862e0b1411d86de998b0f941f8862288fb11f42374cb18bea24f223ac47508e603544844a47948e1b3a657c6dd0dc608dc6924cab8b3632f2015c65f12221c0c47e4021804200aa64fcd130ab6242a641c57f101931f663e88db057e224263ec2bd0576222263dc1a70b6e07ca5ddcbbb17910d261a48bc298ab0e9c2c585729007106c401863a98a70dcc1ba8476986717c44ea4c17833a07b25f5c6d7143d2dd617680b50526031c6d349a1818a320a056c2d30d3602b44d04b4d849e074247fcb4d11fe181448749f796ea27dc15e893a967b111459e4af195e22fac30289fc871b04d41c64bff84fa069c2db81f3013619ea5fec3050d9d2f860a689a693ef1a5415744e191a213844fb4bc588322f1250bcb43142e1a125e2c4171a5626ca49dca1f1425028e35280a2855f0af4157893b12612ef66d889f4975f29a464f4b7b990603144584abf898e2afa183c6b1060d0a3662986ad139107de14681f7160d028e02980a296ef108c0654b75857a197a568cad10ac52dbe1828d3696cb02ec44e4b638b2e1a82567c0b1153a02ec45a87d104111dae02a85c301762b3c4584113801e001c417410f92ba02ec177882d0ed602c454e80bf021e268406e811295b3342c44e49458d36251256bc2ef0da52b1e54e8ca48deb15f437a4abb834e35aa541ca8311e5177606280b5153a213216bc5dd05ad288651088e695730acc4594ab58d56119c2b044c9819202dc4144401961a2edc2ad84010991197e32f805114f52a0e05b8ab494f7276c06388ce9447288c4ee4a5b8a8e15ba528c0c7116124ee1a282af1275292e17688c2944b02dc064883a9447031c46849f987c227e236cc0c7016e032436c49ef816e35ba32fc68f0cbe27bc511834501de27ba511c2af11ad288606388ae9437031c465465f857227ba2fbc5ff16f5179e0598dce886318c43568a390fde201441f865d0cbe30fc2f385f708622f1a14dc70109b60a6c0f449f38c2635024f7c9a5018627960288d0b13490c0e1818d929373030c4ee49a580a22bd20ccc1a5033100d601a80330ae503864f580e11155268617782d1105a26841498a9d12ba009c05583ee93432b2467482aa93371ee454f8a208fd31fa44c24727889a1c9a4c5c5811b11035e12d80d692e7160468e49538e0e2c52437cc8110dd252e2c38d388f1b074c3c6493d8afa305a041c5870105199e2c086668003074c000489b8df6226a49dccaf1bad242601a8bbc85d70bac48449038e1a31f2116c2f70459225626d89b8906f0be454e47d38c1a33923d9c70f1b511dae05d82ef105a0b44058895d041202fc0c183ed022601fc06e897314451bd65fc85410de91d8605d8ce31161)) (q (ReplayFast.packedGroup 6 0x130c2c983830be20784340868316c1001e01c84010022003c003802d10d215ac01b85c50fba01f401d8011000e003c504880a806f01f401c856b0022001c007802d10d21004504880b006e1f7401dc98100f500de0e7803b005a01cc01c88490896100401e8037093a0f520e7c011000e003c0168869007215ac504880b080201f4346881713020a5c3ee407d8236100203dc68d102d00e6008800f000e2154008800f000e1a42016c401039e0044003800f0072126c417802d05661fea016c4010022003c0038039093620bc039807d00f6123453e89f7103e1c3c24b8481102e00b42b540398022001c0078a5b007215ac200803b0022001c0078af71886217c3ee85bb0b5e205c406839f14762fac14d880b107611bc5ad85f10d5a12e45c14691946a1fea2e4c5c90d5500e634880070022003c3fd81cf0022003c0038401007200dc55b82b3105d1a460038011001e296a200c40110fd15ae424887a884315ac21043c98ad60f221cac56b0729192e2b5864a815b15ac056410f967e043a010c56b004109162b5824484cf15ac133468b944e043a327c56b16590f1e2b583c68c8f15ac5d44645966a043a0e5c1cb021d071e0e3810e875b0eb4087463f8c8e043a310c63f021d07360e6810e8c2f1a4408745cd8d2e043a2d5c5ab021d16962d2810e8b5f16bc08745b18b62043a2e3c699021d16b62d6810e8b5316a408745a78ad621820e8c56b03a115e62bc810e8a2f15ac502447d8c8a043a1d8c56b076110ee2b5864e880f15ac2e343af8ad60eba201c5a7021d0d062b585cc82371a2c08741138ad61a7201dc4010022001c007803b109221442038a09068210ea01dc11b0076100443f8011000e003c43d8403093612342408113109a21c44fb885d0e1e101c0168850880f004401d840110fe126c53c4403880221fc0088007001e219c1a0c00f00760d04203840f080221fc387853f02d625fa08dc03b0682101c205840110fe00f401b8497079d00ee1a084070816100443f81cf007a00dc439803b10ca0f442e2840280770044003800f10d2046c200887f00e601f403d803b14fa0d04207840b08fa21c4200851710fd046e0e788731092100a01dc011000e003c43483410bc600ec43d88490c26183c30b8851110621dc429818f098633aa01dc3410022001c007886910e6046c01d8883080221fc4fb885d10ee10b42f188130d160bfc0878929010618c4442403b90ee19444fb885d007600dc35e87ab0c422a4c428411b90e60ecc075840110fe073c01d811b08070acc42841e18706130c0ef81e108bd0e4632f8a1e8683001c201887910a20d04200887f00e600f401b8a1b10ca17141c8849d052d286e201885f10e2100443f8011000e003c43483410a2f1a2443d840110fe22144c0851690bf1004346887e8807100443f868d10f221441a0887b080221fc0088007001e21c442f840310cf286c40f4403880221fc24684d907ca01ec3878beb0a3611bc201853490bf100443f8011000e003c4268a3b092e126c08989f710ba1c3c016c9f710ba073c0688865080221fc01d803710be219c016868b12362a4c087887710a629c41c185f50326063466d8a84947700440078007109a100443f8a3b10ba2bdc62188650b5e16ec0878b2110ed286e32f8689101521e651a8872909310040088007001e286c504843b903e197c44243418802073c03e807b00e62824442865f10ba286c428843b14fa0acc1a0443b880221fc21d85178d1621e221dc40110fe282400786510022001c442865f15ce15ac21d886510ba0f9403d8aa5087a145c42483c710ed212650d8851039e06e4200887f007a00e40a68a3510e22c044244aa59412100443f800f0ca2004400388850cbe2b9c2b5843b10ca21741f38a1b10a2073c0dc8b2d0b6621dc0a6868d10e110ee1f385bf087529e60898a358566073a50dc40110fe170401d803714f12826200868910fd25fe00880071025259e25f897e92bb31a440948738022001c0078855902600446344401800e003c00888130176004408982b7039d0fce2f8865a8683030c42441cf90aa01f451a82c10d2a01ec0e7834112b9073e50d82f710aa1a64087868f10fe0fcc4418a350d2a221435c803900760aac184838f10f6286c504881914ba2e4c34d887115de21cc0b5850510362914160885f10ce259c13d827710a2214c16e8401176e116c25c81ce94132154347887f154a1a821f9ca1b146a215434a88850d721a6c438868f10fe1a640878011000e003c17f83f30e121c1c434887b09fe28221f9ca3510aa1a5444286b90d3621c4347887f0d32043c0088007001e1b3c368865709c6135c43483f309fe181443d8a0994122f2254dc70715352a9642a868f10fe1a64087803b006e15ec2c68a7910a128265e78a0894db27dc4f24a3590aa01ec039807d173a0044003800f146a0c8452dc81f14770044003800f1026004405d89f7022528d64ae885494370044003800f1025282661f869910f1281e2ce86a093c3229c47882b3125d06a605581a893af0ba4181836904f20faa4e9c6b306491086129864e86670bf42108333156125ee19082d0925b0bf469a40f9956203e455648ef98fe32bc32e4487890e2e9a465c36f06d209d41f5481585d225ea173c2e70d8605a404683eb11dd1b0e1b4836f04fe) (ReplayFast.packedGroup 6 0x21dc20c8417119626bc4fb844d113211cc3e387c10fe220645e489c103b2266422086a1136e126429a853d09a2058444a442f89b614d4220860d03d10ef61de89cd10ca10bc3848a30885f0ef44e6842f12b6296c4fc8a6c885f0ef42174865877a27344e2865f0e02256c217c2f90da2134429588650a350ef636b83bd143e27121dec50f0a261bbc4d9842f133222541de489b8832105c44d43bd8dde106420b83bd0fda1fcc54f87c91a5611cc4d786830916136c50e86cd08de30d44dd489590ee15ec2c685850afe238c4e08af1083e110433e43bd90ee0f741ed83d900de01b4035841b082e220c2ba8541036605641de895b05760af4471863d11310ef637783bc885f21dc4d9858b112a092a1dec2f915f2182449441d9882a21dc2c58417112a1e5c1de83dd07b60f64037806d00d6106c450857502b210bc0ec88e2912b10643e08a39112a2e8a52dc3dd00d601bc03683d907b60c1438e4a3b935e031c38e4a35882e10542cb83830772189e31386a09463256c4658a6c944f289c0b8816302e6226411082b706ce0fac4904a2786de107413d8921056a238a2a2c2f91a221512396c72d0db9286e15a89c494130ac449048cb8186232a503c05112b521de43b895b13ee281644c83dd07b60f64037806d00d602ec38e48cb857a226243bc8770236271243bc3dd07b60f64037806d00d6232c43b8a05138227d64a9815891970be44fa88cb0da2106420a84b91ba21482502c4191196105417c89f50da212e429087d514ba16442cc89c111c6185c13d89cd06ce0c2457648cb93ea0be446589298da2195c2688928919727d417c86cf0bc618144e08877119527e626d86d093eb1c1c4e088770e121a8441189f90fb612e4640487785f20f741ed83d900de01b403589f48f0721dc3c149f98e0e270417c8c710a8b0f741ed83d900de01b403588210fee15144fac59f0b22238c5a8815893af14d429f813f02e625fe04282210c7e19ea477c49902e214fa1a4c54511dd0b1e35982c684771ae411d412d825a0d22098c6b90261258e0198db68c671624319494183a62b3a051c075014522162e188848d3b05b434e485f8e1a2e32389c4db1281147628e87128e2f147438b449f8a3a127a0bac51d02e913c628e84f089db147427644eb8a3a13aa250c51d09411c6e28e871a8893147422445158a3a145228cc51d0a3113be28e84ee8a7b14f442f45378a6e217a29dc53b10bd14e629c885e8a6b14d442f453f8a7e217a0b7c16f10bd05ce0b9885e82c3058442f416382c6217a269c4d310bd1346268885e899f133c42f452f8a5e217a0b8c17110bd120e241885e88ff11fc42f44998932217a298c53110bd14b6296885e8a6714cc42f4447888e217a221c44310bd1106220885e8a5714ac42f45138a26217a287c50f10bd1446288885e887b10f442f44d989b2217a26fc4df10bd1be637c885e89bb137442f416782ce217a271c4e310bd14a6294885e8e231c4442f470b8e16217a247c48f10bd136e26d885e8937126c42f47058e0a217a377c6ef10bd1c3e387885e8dfb1bf442f44818902217a246c48d10bd05ae0b5885e8e031c0442f47098e12217a245c48b10bd24a600b8423157a1e0a475c2e90e0e09ec18148e585d21b4a465cacd0a89231e2618c80892f125c42f48c18cbe256a452c41b082e10542a0858107063122450c5410b02220a44dc7c1147211cc44ac6831105221613d8b8e9107105c20d856e90ff358c4ec44c59a26131236dc6db0a451b0e17286c286470b9434b815b011a0fe4191836690e709dc326c6fb10e503de33681c901ee2ab2316c5410b0e18b4229856f0f4a08fc326487b8b86356a3c7c19b038e16ac67b404787ee011c3c7843490f319fc3f086a090bf21e44758d531142217c15f89f490f3231c6a988a110be27d415e8a6112c50c9635983251462281a43bc5bd167521ce2af836702da0a6a438c2e3060511962328b6290d315046c08cf490bf21a442f44f98d5a16242fc825b09f121a6434869f05662ef2434c9f712c6299c475486785f21c0c08d868f07921b3c32b88c090cb052c1b4485390a621860af822090bf354c45046438c86021242ec707171121560e782d28aa7090c2a94853883a0d9c194866c90a30ba4181484987d60db23d5c219042619723d0c35d0ad61cf606e82aa805b28e43188585074e34fc016471f874e2e845d98a8482831f0451c81408d871a5c181815f07f11a9605f80b100311a7613c8ba4800f001c4524699800e275a199c007066503e600380f88d2f001c46542e7800e0b9a348c0070d850f2600383c88607001c18140a3800e028a142c00705091a2e00389f88627001c189466d800e2ac22c9c0070d150076003801c8ad7001c472455f800e226a2a9c0070f410236003808c8a17001c39e444b800e1c7a20fc0070d491076003866c8803001c2af43f9800e154a1bcc00706f10fb600383ec87df001c1f743e3800e0f8a1f5c007083d0a6e003841c8443001c1fc41e1800e2c7a0e7c00707d502160038084825f30cc4ec4023923222cc011892e80fb140c097852280e71a544134039800e0d144fb882f0dae08841f183ed07de00e44f2403d85de1b4201dc9f7105d00e628e848f112a33f201bc25b0cb900b61d3858b0c623364066850b0cd5004617c836e801f))))) (q (q (q (q (ReplayFast.packedGroup 6 0x226445805f93ee23f2024c00b0766069c22d89850b4a2f2441087f7103629143dc88250ece16740bb80130a96074c0658b5105b201246458761116e22d453686b311a61b042f1856706fa2a5434986868093012c16c8d4318b6259c55f87a90eaa1cec2fc89d30d8222d434082e308c622dc1c2825f032e0874330808900bd00fe0d38159053609e4197832d009202640f981d1007e025c04d8a9d06b60bdc2b2898506fa11b4235853f0dce2ffc09288cd085a0efc3cf88231791049648f82b70249056614d8279065e0cb42bd858b0b0a05640d38cc303e6269c04d86fb0dce19ea0acc57f0b1615ec28b89a319862c440cd81d0824b09e46618a4903e5038e13d836681bf069c545406f8d2a01b611688b280d7130c3b986a08097105420c806b00da01bc1ec83db07ba05844e48877135e22544e2804b01be130c44d85210af615fc2c687d702b2238c3dc8a45034e0e6c1be85690bc6153206fc0e312b6105c20c8895138a012c43b89af01be26cc69587c110321c545e489c1117e0bdc51340e382c222544e28417083221dc4d780df136634ac3c2883f051a23044e640df82c2037c28889cd051a21043f8854500960f74035806f07b20f6c0368895138a21940ac80e311c607845a840e387421a6c49040df912a271402580df13320ebc071895b024a238c15f83a1113224842418bcc824b0f74035806f07b20f6c0368877135e22544e2804b114a05642c5841b082e10540d3880f1382089413d81b318f615d401f86a30fe5038e02583dd00d601bc1ec83db00da21dc4d78895138a037c4cc88a502b20ebc38a89f71132120c5e6847b12420ad447180e316a214e409288be81bf22544e2869b1242037c158895a81bf1a6c490847f009622544e2871502c20f741ed83d900de01b403583970742238c06f829b139a0a3442087f110ca22fc0ac82f716a10e8644a8a1a81bf1c5434d8921112a271406f82b71131037e23f805502e2040c1b680df0ad50e5e22181730a7907861ee806b00de01b41ec83db05ee1c72025c895138a012c4dd81e1110627020f0c415112a271402589bb03c226642cb8877135e0e0c20b83b90f2e1f042e68877178a26ba0f0c1e110ee26bc0b089c90832106c22088c70faa1f0452e8bc51ae2160a0f0c877135e05844e481e1075a0e844cc8617139a1ab4146839710860f343ed88c68743012c1d089ba875b012c4dd85a913320e8644a89c510ee28d44d741e1809621dc1be839b03c216a401483a0873705844e48877135e130c4638c190fad07860258715112a271443b81e107363534204867b075a126444c89f712b609ec15f88e2875b058443b89af0832105c1ea83ad13662284695440990ee26bc0b089c908fa273435685cd072d078602589bb0e2a22544e28877135e05844e48409081619cc33e847d0c7e27343568397146a266423f853f03c214d2450c785107e0a3430b89cc913722544e28161139221dc4d78dd1118d1e0e28986e8879b0eb423f83cc8b3700a44c2404b8b36266443b8895138a171c49082b705620ad444c895b11c616940d38985101e012c13d89c08b3722544e2859b11320adc2e389208b37166c2e3892101621e0a2cdc5c7124222544e282b50b351e0e44a89c5056a238c33281c70f051c5644a89c502c2272443b89af1142226c4e087150dfa2734356828d072e20fc52c8bc90b991c564ad8895138a0584450889b0e2a230634a8a08914305844e48877135e231c3ea87c114ba2f141468582913721dc4d786f90e22281c4e6480f912a27142ce880e912b1a344d98877135e11340b089c90832106c20b8a1f0d5a3022441c591159a220a432c57f10c9220e0b089c9083610542f885910cb521de06388be90cb1504441480f8836105c20a86a1104620843cf87f707722db432d4351887a136429a416182c20d442c1459b8c7a238a1a8c3510a8b256c1ee83db07b201bc036806b00a228ea1a8c3510e12166c4e081610d1a27142a288948dff137c36a459b86a21c2417c8d171251160e34989cc86a3166c2c1895b106e0d422c1c8a10b05166e47185830576256c40789c10e0e160c17c88e310ca1bfc20c841b11821b744e689970b3612e44dd8c811aaa3102407c8770b06256c47188650dfe106420a88c1187e226c630880f132e1f6c64448c1907e296444a489b90ee106420d8415187e196c4e685e315f1160e2c189c490cb058443b858d0d1a271237fc67f10ee220c51c88190b06271415d889512b5160e346816190ee26cc2c1816111361f5443289c50832105434489cd0cbe256c29087030972265a2c1c865138a21dc46589c10dfe1a3c46089bb0b02160c4cc88e315d61a24543831712b6304c1e448c1919623044e048cb919626bc43289c510ee0f741ed83d900de01b4035857d0b12056447181a70d1208244e6893f0d720e5a465c865138a21dc1ee83db07b201bc036806b119627042c3857d0b1226640ac8abb11c5232e43289c510ee23044dd85810b06266454488e2918321944e28a1f12a62302432c86512b6228615e8a0490cb26cc43b88651136206444a486590ee1614432489590ee2f243508865938221dc1ee83db07b201bc036806b0afe27d21dec70903b30be44fc416193660ef40b0895b0e12106420b89970972136c5bc89ae82c305841c889c482c3) (ReplayFast.packedGroup 6 0x16dc098827b0ac60e4c39489db162a03646ad827d009a22745a882b705ee032c055892507d60c4c1b68163027e13bc25b4131812e257c32f813105760af4473889d0b6e02fc05882db109904c64af865f01b2025c66889050bc618344ee82df161a20c452c813103831e8c4ce4131812e257c32f82bb11ce16dc15882bd124a227405f80b100aa29d442640d995b2046c1d089da812f0fc44ed83f7012e11f44af40a785ba230c1738942812f0fdc1f889db05060e8444e809711ce0ad44928c6f0131025e668890513aa0a0c1f889db07ee025c1d0889d03a616ac13d85c710e224944a180a70c2e277a053c6b305ba0a1c2ff8651062a2b0c163882b0ede1ddc52e823b03ee0b143658c91026207e4315850d0cf61ffc3a58759038235d405380d908ca13fc42943a1856e0e8204bc3f707e2276c14189dd08fa257c17c87150b26227404b87ca8b27277414183f113b60fdc23e895f05f21d8404c881f11cd11f615883a18b8e249204fc2f90741025e14183f70b56277413d82f90bba00441b3807700ea025c04f88bf0b2619ec23e83428e2b194438a43f787e2276c685889d057e342c44e83f113b60fdc15b873f8d2a24922fbc29b18de0d9a1fbc8e71a1622741fb899d07e2276c141827d0bee1ea22eec9dd05f200442ee8367027a05d213ec27d072917de4ef83f7133a0fc44ed89d50afe15041418cd1120a1cfc3aa895f04f60fac441836d0bee058c0c483128eab342c44e83f1057a276a39fc9df1a1622741f889db13aa15fc66889050d42206c4118a450fb61d544af81551b5a1da425c8a530e7d1d5614189d519a2241413d83eb06ce0b6417c8ac313b917de16c82f90bee27723a0c0b11b4d0fde14183f7124a1e944af874111ce1e5c13d8c6f0ea91e5e1fb892507e21e5c4ed489585ba28da3d2c3f7124a0fc415889da87ef0fdc39fc69b13a10fde1fb889b07ee0fc44ed873f0f4a0af44af47a587e2276c1fb82831b961bfc461473f87e2276c14189d519a2241444e89e512be026416c82f908ca27721fbc3f113b627541418cd1120a249415a88e707ee277c3d2895f04f60adc44e876110e2119416e894287ef0fc44ed8925056a0fdc473440d83260e1c2aa43f7924a0fc44ed828305620adc4af889d04f631bc32643f185061ca44af869f11810a0e668873f13b622544af83f713ba0be420688c711c60a4c519802705f21a2434783f1177e0dbc123828291c70fdc4ee889512be0be4668840d06d20a4c519802707e30be44cb86cf0cae047c31180cb07e213b40b848df8b8a203e24b86aa881b22544af83f713ba0be456343f78e7e276c4ea8cd1120a27642fa880f13be1ab4463894305ba274c4158831106628e452e87e3023615042be863115fa339c5ac8c3f0a9e1034663819304c20ed41fb8747008d231e4ec880f13be1cfc4ed89d519a2241446388e71197035c08d48c796ea230a407c73f101d230632f868913bd225639f865f13be203e34489da8e7f1cfc4a18895124a0ad4473880f003a230a45fccd113ba0cec16b899691430d9c1b488df0ad5225639f894313aa27646688905112a22841908d9d06d2237c2b5869511ce277c452c0d70b8d22864af86950f4a277a44ac73f1496250a39fc89513b227542c88cd1120a228449286a11036291415889d30e7e257a450c9d9112a27542c88cd1120a171c35088191036297452289d313ba0be44af8c4511371a544ef4895912a2b1c473489987d605cc0034895857e2b62441c36706d2058c2b54877857a2272432c62307e213b20f6c1a3039a16ac13981ec90a711044ce4095846608bc04a860f827a183a40fc2b51249203e158895e8faf16ec48d8add052d1f2e15f88e68f530adc492461f87ca0fc430f47678ece230a3d2c2bd13c91e5e15b889c8f0b365c44e477382c605cc042408d811a230a3b4c9dd185a230a2aec6130ab91d9e15e8b648e2b276458286cf0da2195c30287148ec3277417c8d368733069c2d2863d073226123aac74f11850f5622083d48e831ca415a89da8e7f0be44ee464f816202fc696884c87870f0c327473b888e14cc42447298e1a1a3c492868913be1944394873b11ce1d044a1831502fe1cfa3a0c2e30d220d9c46f82208e7f0acc44e473b8e1a1a3c492868913be194413d836705c6250c18a817f003d1ca634789250ca20c240bf889d0566007c473472785662492307c24d01090e4e301860f07251c96172869706ce05cc0e7471d8576257a38ac4d107251bfe17b816b08391a8e388817302c625fa10dc7710435131626c84cf1839012e02584c48c5b012c31645e580961792096c04b02591a1e0258a2c8cd3012c692463f809619a218fc04b063d17ce0258bc28b07012c393454580961da223dc04b193511b60258c0488c7012c693413b809604ea20dc04b14d510660258956882f012c2f9441580961c92205c04b0f95102602587a887bb012c39443db80961cfa038c04b00e10f6602587a4879b012c3a043af887a14fa1d6c38f121d0e8638486fe87370afc445428d857e324a12fcc5b089a317c5e3422582e60faa10ec8f3115207861598930832f0afc443416180fe25da092c2f90da900e65f48423002e2af401c409990a61072044c0b5018a02ec044830101322f7440f40998176022405d89f7018a02d4417830117b9)) (q (ReplayFast.packedGroup 6 0x3d407f81f281eb0d6c34d869f0b8e16dc1e780f504c6159c384846b093d038606680e113560e9c62a868308ed0f3e2db835b0b8e1b2407a82638d361a7c34a82ab0a3a06cc24789df13ba26744ec89d10d5a098c1c743b7941a28544d5802d13d50d4e3228499080d0c460f580f7009e2122179c58b0b8d05be0b784430a790b2e29d85390882128a14ec48b088214fa14cc3e5087a14ec0a5851a85071a8c29d4049809207e615b88868093012415888b68093012415a8139816222bc41b8bec8093007446886ad05620ad445b88af02e2030c05f80b11026066c024849900aa040c06681391a5a18f42de80ab038e356c18a827b071e233209cc01d119204e423e8b9104f6233209cc8c91186206440d88210f821ee43fb8ba1152a0e941be8a9903f20f3c2bd85b1119a109431883f28093230c45e8049193a2322024c8bd0336230c02489850b6e2332089c27b18f5042e6968bf280631104339401d8062042c18a8311061213fc36b869f01561b2c22682b7053a0edc58587c3165e22ac4b6895111a2059400e40e38e8a22da055cd4905c63352048c26b0cd9007600e836504f61472047c2e90da20cec5da8af08063042c18a831106120adc15a8031011e024446c88f111b61c1c1748c73016220b405d8b2702721a42048c10b06120c4418a82b7056a00c40478091033230a2048c10b06120c4418a82b7056a00c404780910332038a048c8eb05d223340b2828306c9023e448888f1112229c1748707114100c604886a110421fdc41187db056e044c085831b063a0c5418884ff0dae1a7c3288031011e015c21984b90cc2178c05589370e360bcc45b40ab8bc623942f188b505fe1b4a048c2b5056e042c18a83110612066404880e3105a082416881830156009c4ae40e391b224dc4a6870701c502462c882cb11120a6446c40578122148a018c4ff10321f04018847112fa208c3ed8a5d06a6242423a8b97183631fc2f9805686a713fc40c87c10062208c3ed85f31a5d044e36b869f052a11c408942998aee23b2085c10b0d95066617782f9126d042e1a9810b056e0ac427f86d7052a0edc0cc86a110321f0452e8685155e2dfc5898c5712a225b445589ab04f6170c44282e300aa29bc0e885a7193106661a982b7056a0ac40cc844d021613fc577883d10861f245858be5053215b43da43b7856e0ad45744353856e0ad457482b1056a0adc38a82f9089a042c27f846110321a841db883d10861f245858be5053215b41a987b4876f0be41db446185620ad415b871505f229741dbcaaf0595042e15882b5056e042c0cc810b0d721b2c15882b5056e1c5417c82cb15d1042e08586cb05620ad415b84ff15de2f8c42187b70faa20643e486a117ca2ec42eb871508c20be468189c704f61c1c008814f0a4a0edc44b874f1179118635088e116c62b8c2ce88ed098623c44a988f482170ad415b8ae905620ad415b86cb0e2a042c52e8be3155e066417c82ca82170adc365844d0f6e042c23085d789861d220ccc6ad0d7222ac058819882170ac415a82b70d961c5417c810b06a71ae4165c94106a5042e15882b5056e1b2c38a82f90f6e0ecc22684ff08e22bbc422883d10861de43e4897d16162f9406a80d305320eac3da8d030f221d3423084bb0982102c08585d70a860b2c4a088a28e2b236c4488c2905b218a466046cb856e19ae56c80c315e5193e3b0889c833323d44b681990f022542325cd331111024604885208c8b1c440b8836c811f13fc04745f797ba27ba2eec2bd163516ae35c86a11032297457788c5071e17322cdc8af0d2a234c2bc86a110421fdc2cd881914721f041b38707119a1a6c2e388c517aa13fc0d988bb1615166e12a827b04e2233445885f50b27197431885c68af31c24003889902c615ac1b3450d84f6143438883668a1b1c4444c44b3945622ba23ec2b70d42221c2bd85971ab622f21e0c3c11229119621e839c87ef16242a0818f0bea1f8462043f18e1e1c921ebc2e509de058c0b983f9039e02140ff841105aa12cc27943c18d3e0c5c64780b1017e2f74405400d801a194462c89f7072702ec456400d801a18145fe42c7849223da006cc2d09ae0032162c7110e750a160d38200850715ac13c810d10a909be54f87b90b2217c45a2424991a62d2c45689f7184625ba11dc711197d07e62e1844107ad072e0e58ade83ef1ee454f8cb883df102c6dd40a789b61b3204bc6311472332c33589230ae901360268cd101b221fc4af8905012e277416f89d90bf20234053858519ce277c158873e812f023406c895f10ee025c615864e838318c461f865b027f13dc2128534821f192c3c1856a814f230c046810f11ce1c740538096821f013408780968263135c616410f826226740d385a50aca043c09f81ef078215e430b85db0492191209fc1c7194904c60d385a50aca0ecc2cd408d93b602341c8895e811b04c43c2813f11ce0234393413f93b61f5c04b4131812e31bc69640d9812e230c053c2f71a5a2f62046c68f13b501360468925009a226a046cad9052a33ec02689df011a31bc2af403f834e16dc13d836d065e00fc1988284811b029c137808c814f01344ef85f702d2230a026cad902621ca44ed87cb02621ca44ed8097162a277406c8cd1120a069c2db80a70ac6178c586883114b2070404b86d7034e) (ReplayFast.packedGroup 6 0x80648881e90e1e081c355857b03e6079410088d50b7616bc48585f10a821a3c3468a1f11f2241c356863116b60e9c3f588590fda109427b8a45149e14d2103c1e9196a07cc48589110902241c2468905092e2404590811a840324440f282b3184d07ce48781f311aa24440f488b102d6322c48141f3921e24440f4870f03e623e437f88b083e70acc0f241e980be07920f3ca51120903e640a8625081e2192066c0cd0fe61b9408187c9013603e434241c1837217c42ca86ad138635ec51c87ef0972201441f81c08083163c1d381b9089a117c3db87bd0f8228e40a0879d172e15cc06983b9077615242a3842700821a1a0f2c6411115078e26a81e883bb18c435683a70aea1784184831b06da0954218402b9222244c0158d68835b136c0f441a58c1a16cc1e38ad0833b16f40f9414d8e221dcc1b6412187d60d6c13e40a387d60d7c22280a281ff0b9433b82d281f72b944e940f78cf619f42ed842081bb037407b8c1e81f313dc29e40dd81ba0a4c17b88ce81ef02d446740f593ee25aa079c32b07d615ac5cc40b98b8602e2070c6ef0da103764b5865f0d2a284a06dc0bf035a06843fc40c18cbe2d2a05cc05509320f52059c3a51b9902765e4881d131d018e2bd85850b1615fc4d389a300c602c405f87dc80c707140ce81870f66090c20f827301ba0aac19a8201040d001e05980b100c6027406085c7000e074c05c866519062b140e98665101a06243c683d3110a1f72031c2a7000e072433681dd00c503664628b1d11a5030600380c30e8102e60d280068167066c003409d8d1e0272057c4c31a7902760e980070162307a04bc5410b02301a031c29106c901861f783ed07c613c467e401984ce234a003c0e1038a00646ca809d01b603d4081800701c207142448b22800f1a6c003402d8b0a03da003c0630b8e00b400c80db013a03d408180e1038a018400382d9133e279c05784990b0a274403583c513d5018e04b85c7005a006406d80e1038a06cc34a80610766162c34d89e7015e1a8407b8819061228e41b6806303ca1fa2057c0b30182205a04bc695049100b603080db01c209ec153836c803303e407081c50d4a006406c80db0b8e038404e809701e606cc016814d117900b607a806101b6001c2e3869501c20274081809701e6126c247802d06ae07cc2db88c9003303e403080db000e171c34a80e1013a03d4081809701e6126c247802d06ae0fac0e280b9024202bc34e82c50031036607a806101b602740818097091e036207cc0f501b6038404e8103012e126c0e28b2301b6027404b80f301ea018400385c70d2a0384081849b091e00b41ab81f30af60c240d9824901ef18c41c786a10cfe295a016c1b306da09ec0f287e901ee03e44ff89a314061614016824a81f303dc06c857d029a26a452a83ce81ef269c4ec814d13f903d607080db00c2013c0f1884881e7015424c8102812f171c04e806101b6001c16c8695012e03cc02a8aeb0206124c07a836d04f6283c4ec8629078a283207ac30907d60c841ab83951986283c505894d0af621b2079c09708e2027407081b300c2036c00385c7018603cc07a830907d60d5c027810303e6127c2e0817f17c227f207ac09d01c2036c030880106da26fc0f1868f093e3412079c09d01c2036c347849f0206353c0f38984813b03840e480610139038603080db000e0c442b583570e79027606e82a51002021204bc68f01b61a5403085c7013a0c441b681b3038a0fac0708096813b018406d80070d2a171c2b5835701ba2aac15581b3013a03862c286a110321c6427f89fa813b036c2b580dd00c2001c1ab82ab03c6027468240db812203da04ec0f906da15ac06e8aab1645025e2e38695142626044d4805500c209e440082a703d5018604b82a9012e072433680611a9e071404e40978f4207ac02783eb01e60aaa030c09700aa01843d081ea80c3018404b849d01c1025e030809707d60d7402781eb03e607143548b22812f036c0e2869b012e018434785e7093d025e03085c70936120c37e87110e1226a44f48a13141628441d386ad0b0e025c06d80e1838a2c8a06dc7a1055603ec0f540978b8e0c241f5835d0bc2013c687406181f2171c34f8061012e1c4424c80db06ca0fac02781f316a2101a06dc0970e12123c24c87110dfa120c2e3856b0f420d7406e81b303ca098c3f485c70a2e1a8440c881b14721ee41e780631686036c50140978d3e025c34d80c3093d02760588d60812f025c13d887a812f1a7c34a83c50a39018e4f3806313d901861b18061093221ec34a869f05f21472031cbd513c501861ad869b06c60b642e3869f00c2116c24f86fd0c8a1c2403189a7135a26ac4cf85851792206440d8097148a31d458682fb0139018e34d82d90b8e0bcc350881910361f041db8a4500c62c3406d89e70bf22e7a06dc7c10b8e0e9c0168ba1119a033455580b9015e0062031c30713da283c4ca8685074e2afc6a1840b17421f3c1c6406186b61a6c1b182d90b8e1a7c07c80eb01ea0fcc06d80dd01f607ac0f981b3039207142bd8353080e02145eb87070cde2e9407f86a100c2018c40c881b0f8228e452280e1118a11844d189ad15862402230c33d1b96280a1f9c35b0d360d8c34f85c70186127c322870904c50f3e4d389a317aa26b207fc8170fba372c40540f586c6))) (q (q (ReplayFast.packedGroup 6 0x5440ab83cc839b0734293420f8d42206c5228a9f14b215042f685d914ee083c2ad81ee8007165c35088230fb6150440c8a39006a00bc1b883830702012c04e856f076a05ec15d8571070e08f419f824108b2000c10b417b8f16086c20586af0d6a1334293852102a218fc0bd4241895a12a4290423d82fa0a240df421b895e12ac290421589f6347a04ec2bb013907362538524813b02742cb86a1005e0dc41c18381103629140e6804b03df0ac415e821a839b082c2a585ff1b5a0b7c25e8c9f03dd012e01783710a82165c35088191472206c5228a9f0f820e9c5cb81cd1b8617fc15882df14ee012c0c6875903e507362cb86a1103228e419e8541074e15bc11f87c1172e00bc1c0838306e200d441187db10362a7c52e809d042a32542cb86a110362a7c04e88190f82297441187db0a8228e401a802f06e20e0c1c083a70ade2e5c19e823f042a17b453b818d070e08f43c58005099a11541fe81cd051604d211ec23f0eae085e15881be842b102c20a84090ffa1f3431f863b099a1b6c1364213842e084c53b4135874e15bc11f803503e6258c3ad845500e211dc084c135174500be2a085970d42206451c803510362a7c3dc87c10aaa153c0c78193031a17fc2f6860104c604240aa802f0816001422b823d042a0e9c5cb423d8976117a10ac64b0422340458c80c716de2772017c15502ae1a8440c8a39006a208c3cf881b0f721cd4565802f074e0efc28f82b1042a086e10882199b9224ca10ac45f08a2113c343421199e62bd2104c241047904262a085970d42206c54f854f0bda17fc2aa8219042a06340c9818f0312206451c88230f3e2094398809d0d3e0d5415882bd04de0e9c10d81090eae1ff4104830f061a06fc67c41098d3e165c350881b153e15042aa818f0a9e17fc10c82b1103228e4411879f0326063415e826f074e086c13186010bda08440c480350eee102c00282090d760a3c08482c884371e1c679893284131a7c10d8209128909be0f98acb0e6e1d6a131c5ff0bc6165c35088230f3e206c54f88250e6202742a0837306e226244c885550772063c10a821911ba098c25c851f0b962b5c1aa8249061e24e2131c5970d42206c3dc8c371172031c4bc424b8a8200d4229856f047e2fbc31d88030ffa13f420542438d2a1a4c49341e9888211920f3c261161d024e31883a90f2a1e4c0f38afb0cba024c21583dd063a118a0f3c5e90bf61d1c68f83d883cb0374498409181221a620a2c4b5028a14520ecc6511522170c33a41cd8baa174a0cec4e31859060602a819c81c3138c07040df8e121b5206dc759079902ce2cb82e50d4102a6137881a81471974125865a804b00940f24053951a0172015c16b06dd009601288f9056e00aa012c02512020a9c01580530b46165c051405381520a940158053004a2404153818903ce07a4350881b153e02cc46a850d0af2037c487891307062daa059c39b005502a615281e90056009448081e7000e1a6c46a89070b461a8406d881a80a7014c34a89148147037c46a4053804a240401585c70d36372c483402583ca00941538053055606045bd4053854e07340e980a918d900960f483eb054a0bcc0f483290656090c012805301460cb448a832111f61ae41f5830900560dbc162827f0759028e336830680a700ac0f4832d122a0c8447d8309120e303c41f8a59054a1a8417d82731116235404c859f121d0096015824303d20cb448a832111f60c241538025120e303c41f8a5905f609cc44588d5016231040ec402583d20d7c1968915064223ec35c802b07d60cac1948309054e079c22d8307058a0e3c48784450622037c0d382630146014c2e18b110a821a8401283d1036602ca162c2c511150c4644581cd839a00aa183ca5f090d0b160f4802b01e60732121c69b048507660ec890a8487190444582c510360a9412182fb805609cc0e6424383d205bc487802b04861a82162c9070c820a9c0c481e703d21ee454f82a5176212e4162816f121e0bec1b48709122632144858d990b8d0bee0f4816b11610b1601581e708b607a4184832d06520c8448a877311f6000435c88d501e614341d6416f8e220da41628366814305c424c869b06d20dbc196832b07d602840b78d8d0a7d0bce0b488b085cb2a345a042c582c60882154cb2b0aa625ea153c293054b322c0f4427383d200ac350826305e62402131c57b07d603cc661857f01bd073615f88d481e707342d880f28497024c2a24243805616142e342078e1227e2100c5410c622d642a783b50cb507ce2b78573047e06fa0ecc1a1196d036e3dc82930162036c5a1890a838313ec35b8c671b5e015c03e85f280bf16245dc402b83ce244434689070056244c0e081e51222309c66e8a1e8057079402f88b103b200ac46a41d9906e2682015c1e50d7a00ac488868d120e07cc47c80d103820be40ec890b0236287c3678131037235e447f41f38d1e24420ecc6bd005622c417f86cf0da2135c0f941c19222046c48881e90e1e079434788f90d1a241c06882010bc6081c48581c1120a1c7c48088df056623520e0c1c1122624440f4870f03b1081e0f489110382244c387820103e613444cb42018382244c48881e9068a0be452341f38c1214220e0c91103d21c3c0f982070d56080448085c50b7216b446a890b0e1e1a3c50f81c111f1) (ReplayFast.packedGroup 6 0x974497833d0d1e282a12ec25d114e0c6c15988f080bb1ee402e433d867a07d20cec70903390cf618d82bf11e10cd65af8024863b0b8c43888a104f2073a175c2eb0049043e0b886fd072e0a6c10d8539087e043a18dc8cd063a0c6c4b4431d817627dc453424b874e113426183830b02117c3db87bd0f761f0451c879d0f1220c43428b0907722a143d783fb04950c6e17b861886232a045ea41ff83fe0092048c09110a10c3e31885850e590c36350881b0f7230ea183c6b50f4d08ee11d802485fb13442878216811f023c4b242238bc6186c11142658cda0db2047c08f1291088e01b802481f30a4c07c8625102a1874111891d09d9024e2a086311032208451c8a5d0fee2d640de82150752024c3ca87930eda179432d865d0866099217dc88705fe1cba179cac900490b7e2fa8992858b01dc03f8174854b161427f86b91ba509f6383827d0b8d03865fd82a101c222b2150c2df058a269444882f905420a942bc82f30a16058c0b983f905eb0fac1b342f39112228c45388a500490a9644682a511520ad44d842e58b222b145a442df8dde1c2445682c9934a2242152c2a51122269450f42a58e020be415286d085431b445c382a0858b1c1415388ad134a22441628996824311042d486a281e7048407942c5854e22b44d288910e0a0a84155c60514310a9e1528bfb13950a9627188868543134426f8aa0851f0a3c41740e181c2221a147c00b15a500e63028613007106de56a802482771624318842d086610ac3e08a3914ba085409d89fb0dc61b740db867f0d021ad4334856f081604cc676413b8b1218c42168433085613fc281813b0a8e2fbc3a38632811f28044fe8707011d0a2e69686a4801b003446942898e52276213bc31505ba1d8a139c44111dd09b635685ff0d89098e26884df129d095e4fb88a2849b1844012423184f607444d5823109fe1a143e187c7153e1fc4126891b1401093619e85d1012d08c62d785c1130228320fdc45b09fe07444d5868f126611c4075874309421f1c5398d770d561fc45008a0d16b616ba0e8caeb052d05762dc88bc823f18ac07ec67b0eca026e224815d00ee026c033ca6f03a1018617a8bdd00c21c3c03380b7052606ac1f183ed018e13c2033c2f517ba098a030c2f50972095c030804d175a047c27783d70d1e1a340b181730ee614c4297812b07f20d9c08d8a1f049a0a4c0fd86b9082206240d181ab01fa0e8c0338cb30462178c136889f111a228c44b844d050e21a2136c26d04df0acc036426d91d22384476844d12e5018606382f504ae09b41b380b701862f7410580c9166601841f7868f02e613143078ab3056631b2136c2f5016e2f741fc816302b6018212bc2f517ba082c2858257018602dc14980c918da2ccc159882680c30324234806084c713bc05a80c507c60fb4275425785ea142c12b836f04e2082c036826304570acc1154263856622ba12bc26309de095a131c2f517ba31a212bc2f517ba31a417a8697089604e459b836f04e20da41fc814b110e040e24d81030dca14f41e586aa8483090426f84e0848331942718ac0847f17e432e423d9b562b0a10dc1710dfa0db2099c5010265085e22086f90a6908461438315160d083e2a481b51a19033e067834883e7100401241ef89861afa0cac277004905e6272885c827f1ab44188809107e1afc32d86dd097204fa0afc1790329052603a815f02921b920efc0571b5e21ba073c70d01cd05f635687b70f76297441887d90dbe1afc293862b0bc626d209cc36906de2efc0a382470109036e17c81710e120da2015c70f005502b606d81be811b074c45c88c9015a233c04688d10be21acc09c870f11be1a3408d88bd118a15042be83a703de230c3338383150a11343ef87990e3e077c19f8a39085212fc150817d0c5907be46f88bd0236073450f82d9129504e6056808d11a21acc46488cf027207bc34488d283df1acc0e682d916ba20ac52e81ef062a367a0f7cb7f1b71073654e89ee827323242f888c309861afc65d8db8811b233c1a28703106e304c4f7808d0d9e074c09c88870e06046c1a28c131192178c0e688df0d1a15e445e88c51166034438f41cd8e0619444cb883713de103c2768ac9198905ee2f185f502af1b3c0aac2fd004905462a083830712160a056c8c9015a234435981d309662c9416e802481531a841c180a881f70c5407d40ad83a6232405681359166042615b8139110d02b62c8834503a620dc1e28c130fa21a542bc80b711a6230c2cd8591061216aa017c321013a171a001c5410b2e000c562802e800715042cb8003158a1552001c3a70a82165c0c7818d000602b43e3879d05620af41374003874e000c2a085970fda1fcc51c8a9f0f3e20642a783b916122f2430082bd08721ce456540ad874e165c0568627161102b619e85970a8206340c782b1074e15bc11f803503e604d43ad837518a60424038409d85de02b2025c0c3124900be2cb840c8007165c35088250e6200bc1c1804b0006095c2a088191472082404e815504220ac46b2409d86aa0aec16f81ee8007012c01783830a82165c35088191472206c5228a9f013a15c415d80030eae07bc2ff82df16620ac40c681be8007165c350802f103228e42a0809d0ade0aec1da804b07020e0c1b8803510461f6c0bd80030eb21d741078409039a)) (q (ReplayFast.packedGroup 6 0x29944cf408f81120b8c1a9830304fe073a002c0c30096022408d868d00b61a24328828901d2280c4d18875130623b44f1858f037213fc1d385ef0d0a1f1c3ce87f1008615cc2ba85490a8e18e40478d7501aa034c1ed83dd000a11b41c28040811f0be400986bd068a04ac047803d05ae1892074c08900b6046c32882890d1a1a2407488e911ee0d7447040e98ca20a2452080130d1a0c8c08d408980961a2434f8ce50cbe23dc1568ce480b71a7c02d80618722339202dc49b00960a5434481710d56100c0a4864506de030c02d8447177e14f429f82e705d212c421f84f30842101202dc49b0d5605243228171028e012c14a86e500b61a34074405b8012016c6c5404b8d121944025870b09362e340448d770d56100c0a48645061205fc16383eb1256247c46b80610d1a053c49342c78096126c3858b8d011205c46bb86ab029219140a38689088e14f429f84b10d1a146a0a3c075028e1b920a4c171044219c40a4853c81131a24044404b82361a24328804b058e1c3442f868f126a24ac48f88d71aee12542448289124e0d7627f8a16858f1a7c025868919ca197c163435386d22184181404b8d12012c386808981123392025cb8d143e1a3c346892b123e249c0eb804a8647063c5a78cee84af1a344f541b5837606d446b4239871a3382115c9f7115508a651e801283e327dc44b417d8b66170447641758566225a0a7c18f169d019e03381f0827b121407341078566221a07bc0f706d9040e18d88f081f3005c11c407b8afe16440f6833c80270f34645839b002631a45f983cd19160e6c569801380260f34645839b076d004e2a58a1f079a322c009825702061a7c03d813d020e1ae400a832301f1041e09e8a1f00f60974083814e82af368c49e87df04aa297462e8366829f004c1e68c8b02361b3c19a85410afa0624114855106ce29343ef413d8206095c009807b04ba01341e6868f02360cd40c481a3015e24cc09cc2b311e901ee1e6801300f6287c36b80eb1916040c08d819506e616fc073813906ce1a3c1e48353027a108433d844502ea08ac11641078bc6041c12e813980f6287c36b83cd1916004c08d819506e616fc1b3867d0cea04f422286430841041e2f183cd19160e6c2f8834d079a004c0ab407b84ae004c026807b0a96287c08180eb079a322c1cd868d066a12840d185c9072a06541b9834d06ce053c2618309027205f45a0899e80f70f343478335196a24ac159837080271a7c03d8107062e004c653413990d62ec2009c01307a1041e03d86f7194e27dc09c4095923227dc446407b81d601ec38186eb0112334a03dc0bb11a203ac03d809481131a7c060407b817e02c412b8103068a322c37b8335196a02241cd87190312365c40686ad0749004e009807b012b0ee4669407b80f6004c645839b18d23084645810680f7004c06280bf110d004e009807b13ee06ac19a835d0525004e12b80b5118602544fb80eb0026025c1ae8c868027025400983b7996a2dca04ac10313ee02d41db84c30112025419a81891a7a046a1e7ccdd11890ede4fb80b5116e004c381834c876b256438189aa81133394386825c80f703ac12b810301960c041cd8bd901121bdc381880b1076337403d43a5898617c435f811b10621f8c6d14371990a068c4764151871605421aec301116d095e36c833519421a2434f83b48473108c55e803a840f2fdc499419d9572221a0a5c0c3166504fe4998bf711e904e6044888682071a24030409784ae259204ac9f7116d01861db83cd19160f4c14a82930346018404a8171074a0da409c836f06ba0d8c0a5810280c308e41e68c8b0736081c030868a812b08e41e6809501ce322c1db8293004e287c1cd8097033a097409f834c833b322c1cb86d10cae06742688b76812b0f3464583b704720a4c0d180970236287c34683d30736152c1b885c9072a01841e783d9012a0f5a1ecc3c1112d0f5e44f82b311d10f5624b80e68473125c11c43d3879a0f46347806c827f17c4355857b02360a4c3188189027e1f8c6cc43cf891a1a2a1e6c3b9194d025e1dc8ce519160e6c1db809711be125c355868f0b7224ac4768293004e203405882b31145025e1db8097196a23b41b883cb8d1e0dde1bb88a286e3126c0b883710b9108e624d823887830acc470424f91d20acc49342398772329c1db83c10472025e64581a3110609c41b78773170a093c0f54095809a2d0c3de87891916352c542809704ba178c0c4819506e602540b743c199160e6c56983bf8d1e09ba1dcc69f07210ede34f870f076e197c04488d2876f1c3c65343b58cbe0f021d6c65f116d0096547802480c3018401240ff81fe00921d4c3f10049082e2fb802483db07b40124095812a00920b0c20b02c10c8e1918024874b1b0c01243a390e600921cdcbdd00490b5e10582d6872f24b40124333866600921caca9b00490e361058a32870f28a401243818a1600921bac44b00490dce65f802486e3333c012436387f200921afc20b16a90d7659b802480cb019401241fd83fa0092113c2270049087e10f802484d309a40124229845200921adc60b00490d5e105862284e309c401241b1841606c21aac61d004908be1178024846708cc01243538c0e00921a4c6150049067e0cf8024835706ac01241a38346009213ac27500490c06180802484bb) (ReplayFast.packedGroup 6 0x2a84252805b06fa251c2b2405b8372163c2268893108e35f41d3844d147205042b98575139e2c3406a85470c72131c418879b0835013e5e98c02803f001400f404b808233940308729018e012c0208ce50e1a1a34015805b0236160450f83b3000a2314684862b00ea013c45785c10d1e03f203ac04119ca001413d8067809e22ba030c11b001a016c50f804b0d5a00ac26180130bfe0fd202dc11b0d1e287c006804b00561ab41d9804119ca1c34002805b02fa1aac34684a1018e0ecc46288b3115e0e9c068827b01fa0c643158bde80b71a340028377009600ac1d980050082339438685b30d561284063819c80970104672870d000a012c394848d0d1e1aac2d9805b06ee05f202dc04119ca012c39486890e1a00ac1d9868d091a1aac2d9805709b2133c25c857b1aee1a3c08d8043143e003400985410d5a17fc1a5826d11ae311c42788e9105620c42e783a701a21f0451c87e308a611e423b854f036a141422a847a80af11bc1f0839f07ca10f41a88d190a7d012e006802b00823394386804b0d56120402b80130bfe1a3c08d8a850fbe01b43e082b310ae23a402d88c480af0104672868f00da0acc01583b30082339438680571192016c4764057923622bc17b80b50cca0a4a025c04119ca1c3400285b30b82012c47683770dfe2322025c02b0706100c2e0857b001a0104672870d00261a342ff8a850fbe1f9c3e0879f009623a445788570dfe08b2025c04505660eec03683a70dfe2312021c00d0082339438682d9028e05bc09581cf02e61a42015ca1f0ca20104672802b01ce1244144804b027a0034002868f0086221c1e7806c808719440208ce50e1a046c34780130096003435680e709220a24261813d0d3e0b9c17b80b5002a0f240a38b17018a2df41a580671a5a205a015c04119ca1c34002802b0086268c2d9868d0d5628fc2504043801a1a7c0208ce50e1a1a244d688bd05ce00540a3801305ee02d408d8ac310621f8c6e188e1018a080a015c6510082339438688bd02d6001417b86ff12060f64011400d808233943868689001a012c01589ab0d1a22f40b582ff09c6359c0b78db30532132a015c04119ca1c34002802b1aee015c02188f480af19440208ce50e1a00ac35584031aee015c2a5800d00960014070868f0d1a06b41448075049d00ae002802b0d1e081c0208ce5001a1a3c002826f01c100ae08d804119ca0034030802b115e138c639402b801a19440208ce5091a0a2424080570e1a09ec03a88c505fe00aa03ac44d05f2262a030c8d111ea016e0b582f71205015e006804b0082339438680050d12046c02b85b30d1e1aac24681a500b5015e328804119ca1c3403a8a00809701041ea8ce4801b19440208ce50e1a012c02b800d00c201d646482ff1ace2bc43674067800a0f2a030c04119ca046c38686890b66069463b8cff0c1a1aac17f856119be0f0a006c6510082339402b8289001a046c386800511561a3c346893313d608c409c405780823394025870d000a015c50085b30d1e1aac248805b840e246c47a405780823394386804b000a018402b805b0d561a3c2d9837680b7012c328804119ca1c34273805b18020494672405b8096018402b8651000a13542338af10d1e1a9c2b0837680af0104672870d11da05f463b860d1569012e025805b00ae0104672872900c21c3427388ae80c30104672811b0e1a001434485c11aee09ec347849109ce05e404d80f7058a091202bc04119ca046c2a0870d0d1a015c025800d11ea27ac2e0827b0d1e074427f89331356160408f885880b7015c025800d00823394386805b11ea07ec12b405b88b60104672870d000a046c17c805b1aee1a3c1e4868d0941016e328804119ca012c17c890c80af0104672870d000a015a025c04119ca1c34002804b00af0bec455404f8d1e0672025c041077e3392021c68f040d0036344800d1429010634480050d3e0c5a002c6890d3e016c00285b30d121944386885f0dda0a2408d868f0d56069424d8a1f078e2b44301804b009e0884094805711ea24cc12b89ab11022644632858f037213fc1d384a50d0a1f1c3ce87f1008615d431c863707ba106c236837f0081015e34480050b661c3442f811b0d56126c1e386ed15a2178c50f868d0ca20a2407586ad09861afc41588350f8229743ed8bab19de130c35684ff0c522bbc29180571b5e04b2027c0050b661c34376885f0d12046c1e38ad10c06287c355849b034a1a3c34686510512013c224807700ea05b4132851906861a4417382cd05b213bc25b87d30c5226f2027c689000a16cc386885f02361aac24d83c70dda2b44301868d034a194414480f70cf60594210836705b20362025c27b013603dc33d866d02022c0a002c6890d3e012c14a80050b82092432f8ce50e1a217c6bb827b00c2046c24d82650cda09ec03380f7009e11241f384210ec90186002870d1aee126c13d885f0b82012c14a806106da04040e58b0301f90186002870d1aee126c13d885f0b82012c14a825301fa046a002c69f000a217c03040058d121a7c002870d00b70304672400580961a2434f865100b60224002808f002a03a406989ab04ae23d450a831502fe075c08d40d3828e004c34680d3023503a65018a01062a05fc074814785ba004a074c6290d1a278a069c6510bfe287c18a827702fe)))) (q (q (q (ReplayFast.packedGroup 6 0x22d446687110d2100be010801f0032234401286ad0016233c645810b119215fc0c2817104762334014c6310d420e3c41083090fee32341b240218016233c4438021110e0d1422d8029116a02ac190802f006e232414981af19c6032a01bc01f0032234401286ad0016233c2bf823d030a1a840b7881b1042233454f87f70c621eac6cc402f910e00a445a8321068a02ac00588cf003e006446880250d5a32d407f88c9036615fc0c286a102de20646cd88cc8053002c467801f0032234401286ad109600a40178cb5119215fc2a086a11032206c52e8a9f148a2d1c542854f0d821afc379838b08ba12fc19f8419058618dc36f402f8016233c16e823d057e23245a888ae8053002c467801f0032234401286d705b2322c586823d1062232415f8a59115e1a845e481a70af6162c4668cf7117a09ec07981c9029a1a6c06c401f8032234400f8c8b0bfe23242fc88cd0bc6002c4678291005200bc0588887057e22bc2db85628053002c46780bf0052221c2b485b7006d00be00f82910032234464585ff119217e446682d90bc6002c467802508b6032c409856705b603c42bd85b70b6a01ac45788bd073a1c440b881e9056a0ebc29d88b3090613dc69888c4803f0064468801f119a17e401f401f803e00bc464800b119e221c5a88036805f007c00c88d10bfe002c46788870526068c01b401f8bc6006446880250d5a002c46783451172212c075810b119215fc2a085ff0bd617f405f81950162204c0bb819f05d608bc45a81fd0cda08ec26186a11032206c411805314ba2d1c3ed838b003d009600c88d111a60094261802f110e010402a804b0bf2015a02ac3450016233c16c80ab0d662eec6de88cd0b1615fc2c688bd119222bc02a8112809700bc44388d30096015e466855f10c21932025c00b119e234c012801911a2130c1678bc8808300bc443800b119e234c012801911a2130c64583a303ea2f2440d87b9148a153401fc5f1196a2322017c8d300de002c15b88ce804b013c00588cf03f2002c46786fd02e20dd401282b5115d009601288cd0dfa0064468800b119e116c18e88b5011a0c940d388bd030212642b58513021d009637e801911a2002c467802f064e0a6c19688b502e622cc359823b056a0a1c16e88af02b200fc46480250d4100be017804e806f0afc457402f8016233c15a88af04f6086c0fc40259036291454f88190afe15042ff854f067e1174362401980320d1400588cf182600bc58a80250d9e23342f185850d4220843fb803711660ad408440378016233c2c28d030d2a22bc4698631006d00be01788b50016233c38386f10e12233446982a50d7223141c783150d3622ca017c00b119e00bc45782b511660c8404e402f85d22d4400cc02f115e010400c88cd04f61c1c46483450016233c60989970d2a0d9c25c83eb016609f445e40418016233c09a802f80322334383800b119e116c15a88b3001a074c383834518260f1404c8238803323242a0800b119e15fc45c884b00321bc438488d30c621a8440c881b104228e452e8a9f0fee085401788b5011a1ae44578b470276083c0c887210bca2bea017c00b119e232401783f7056a0afc4598333110d00be00588cf005e04d200cc00b119e0064457808d116a0244017888700430adc45940198016233c00c82b5116500664648019110e008412d818f19621a54469402182aa07cc336832904d20d9a00cc00b057e233a005c005119a1a2446980210d3e197c45b811b0c62002c457804b00822344347868d1166006402b88c90b7228bc08340218d3e1a24469865f116e012c02088d100421c4c4cb40218082234434f868911a6197c45b868d118a0014466811b0c62002c45785890096008424d817114fe1a3c45981b900ae23242dc88bd18ea27c4066805e80af05ec114404b8082234434f87030dd6016a020c11b00ae1a2402588c911a61a3446280410041016e1d688d280af001446680130bf2002c457825b0d12234c3568a6309fe36e2027c6951165012e00288cd001622bc009811b01ae287a021c5c700d9010600588af0d1e22cc0dc869f0cbe22dc00288cd0b1222e4425849b0e1e05c435581dd02b90086033800b8086046c00588c9000a233404688b50042012c2fa8a1f0e1e237c45e83450d1a23145ad87ed153e2a14020404b84e20ea2010c0210236287c002868d04cd0106461802b81560732010c11b000a233400588c9004217c42e28db90d12234c35686310056332412a883d10822a7c3f88da30ba22f52010c00b000a233404688b511a21c0c0488296801700142dd81a700861a24005804111a21a3408d8019145e0a5a005c5bb0e1e237c08d868f14e612345b3898500160082020c043068a069c02788c30096051c020404f8d12069c002868d023635ac00c404b8d12234c3148db880871a7c1c888b6808302ac149402b8d5a17c4329401f83821a1a006c34918c61b3a002c68d000a012c449802b07660034328804119ca1c3444f801f0086116c25086ab0b66100c12588a2808700140258af4803f012c002801f1112003450f86ad00560ecc0208ce50e1a1a24021804f113a123408d86ab0b66228c02b854109722a8c009404f8086012c002801f11121a2444f800d143e00ac1d9804119ca1c3422d811b009e228c2d9868f111a0f1c56885e30c06) (ReplayFast.packedGroup 6 0x8600280bd004223cc0518168817b001415c82bf017905a615f88d7011202aa0aac0a31b222232051c2b5056e222200bc2f9002e1c1c04f86d0802f005c0aa87071a2e028c21140178e0e345c051801682ab1c1c0aa8d1701462af20aac00507de20a41f185cd000626f400e85c71839028e309815702aa1b52038c29519ca25ac2c886a110421fdc52e8c5114721ae44aa885b0c62302c1878bd5026e06fc3ad87590d3601c44b085050bca028c130865c82cf25a4001896c82cb019400540318b5200c20aec04901b1056e04d8c10824f0354669400b824e002a032c0650015048e091800a822f045c005415982d2002a0abc2ff00150556274800a821b0434005414f8dae14720a4c6d70e2d051e36b834282871b5c21d41418dae146a012c6e9004904f637e802482770cdc01241398672009209ac331004904c61978024825b0c9c012412b865a0092094c6490049049637d8024823f1bc4012411d8dee009208cc6170049044e349802482231a54012410f85d20b5a085c711050504262ca82de81e70cb407941078d5a1b7a082c31b13c104061b082a880c7018c32340ff8c9e036207ec2e3114103de2db828481e3004c17840cd89a20332077c2e316a103a618d8bd0818f031c4c340e7800a34ea06ac2af01a90366063895e81ab246407782b712d5034e4548005114d03363848996818f031c3b389da81970bb400540c794da287a062c01313b502ee1a2800b0176025a060c301001502f64b5803f03c102d63c08014815f056c005403f8e2200fa055c711083a08940b740a789a6002a04fc4d70015024605b80c9102d01d6138836480e7032466b406f8092013201cc22b12d9000e001870500e9000e001802500de00e4382809d0d9901be38282ab000a01bc69d809f129d01be039870500de0492039c003004a01cc1508613057e0adc62389f305f21432039c1710c261c1417c841d06de27cc13d82b5188d000e3828003132e02ac268806e804327dc46d40038006172c055802100df1af41204021800613442e54003800602ac382861300e601bc0538be90a1e10bc10b853512be25642128021015d01ce0018705000a34ec28784d1085e085c29a80af13b602444d4406f8c26183400180ab0e0a0af415d82b101c201bc039850f09a2078c0828535015e0134048c425004101ce00b8abd084601ca037c0ab05fa005c55e842301f2311c1bd80b880431a54048400381561c14002865100421444287852918ee01bc309834912ea26f407c8499091e132c2ae80030c2d01be01085290b950086382806f084a110429686950042123c08280af009a02463828c770c2e001437386cd0122178c1d380b513fe24ac1588964816b15042c083830f31000e4a78003152d02be37486630d99008615380050042341c4b540218d2601bc21e80ab01f21c142968533000a0b2c0108b810cc61ba40a189f9185a0bbc05b811080df02ac35e806f09a20902037c705015e27dc070806f0a7502be38280ab014e14ec5c489cb17d212dc08c800a814f134426f8be880070e0c00140918e0a1a4c05786e9014e258414d8173088e09fc29d86790c0a0242057c50f0d2602ac04889bd0c26172a055c605013a172a053c0050d2627a41588242813b138c005409189a2137c4de408f92d6038c46d408d8cbe25aa045c8f3004f001408140198d3e006404588da8033287c002810300261a7c0448027002a0064696829311da062404688f505ba023a046c7030112006469688ed0526062434f8027002a1ae4009808d000a02440814019813a006404c86648033027400c8012813b0224149409b818a002a047cafd0235009e0448293004e023c3fd8099816a002a047c0890526062401b804911ce3034696818311da1a3c46b808f013223d408e803c8133012447380890526062469688ed0d1e235c0478013011a001408186ad0123055c08d408f806e222400281030e061c3c47a80af19ba1734474408d800a040c34f85e30bf223d436786eb0e06009432f88da81170e44479408980ae020e46d89f715d101de01b8c7c80eb04c4005406f82ce002a035c20d0a061962033c631010501864d5898113d5016e138815506dd015e17b800a80ab02f4005405389ba002a020c25b0bf20102027c30500150096005893b0492009447b404b82d6002a024c0c7001501062d084f4807f1bfc00540378176002a015c1db011610d2012c2bf0725006601381b080170064461800b119e00dc00c88c31636002c4678025068a006446181cd18262344015803f056e22cc02088cd13a620c440885c68083002c46782b7116600941a280191186073460988d1005600fc02488c90082171a024c02504f6006446185b7016e03243d98812808317fc2bf872b112900fe01280191186322c1054037915e030c0cb4025916e0064461800b0bba233a010c6ef014d006600c8021004a22ca017c591133500a65228a9f197a17fc6a240258016233c30b85cd11a6012446240218b8e006600c88b708b629b4469800b119e0ac4027401f85c21dfc20440198016233c00c88d1004200a4464810b003e162c2c28055117a233425c84c30e2209ca00fc00b119e00644688025003e008401488c902160b643958b0c805300bc010801f0032234401286ad0016233c2bf818502e208f416c82dd0052)) (q (ReplayFast.packedGroup 6 0x5c00380f3012e059a069c0170275014e00b800701e6059c0ab810f002f014c00b833c811720dc0a54017802e034c045805300921f2a045c08b00ae005c0248ac681a7005c335408b82ba005e00380170d5a02ec2ff805308b6130c0c28a6d005215fc0458057006e026404d80d3056e171c01140d391121e3c417408b8d3e00dc2e38008802f001c06980e7002e014c045834d0f1e05ea073c0e70116034c1a6805300ae2a740bd40e780a602ec06980e703120f12073c70700ae34445a940d3800e03cc4b6804f00a6022c075815b153a31f2045c05900ae00dc4558707132e195c50c809f0ab1016600380370591014e12e800514f6016400380530d5a02ec2ff81ef10621f8c6e1808b0b8e04d2045c059006e01de15980d280b3001c32f87230116015c00280ae80a7001c32f872302ae0be438380e6802313043008190800f001c08f8077056605da003c00700ee014c08b80110176016407481030be2104c0248c8b0132026c1cd884c823f001c02980110176047c09285f1006e054c2cc81a8824b00440a98159023d01761c1805c823f001c029801102a601dc05d805901d2040c2f884130cd501666458125032a0162029c053002201dc645839b0699014e0088077023e322c02c827500a60d8a0b5c11d023e28420acc077056a0d1402b811100450046008811882af28440028a0c822f01dc09c805702b20474057ca9d1861014e02980af02ad004603b80bb0022045c0c0818f035e05ac1fb8a0c835f015c1a28651022205fa0c0c117017601dc01b80110302040c2fa81a502ee02ec2bf8007056e06a62098af4834b015c0cecb9511e9060609281590222060208bc0bb000e01dc01b8011033a045c088806d02fb0acc0a24117820604e402b8159023a263443e8a1103ca2a0c4ed84c302fa005409682d3021a15ac08b836482fb15f42fa854105ba274c359828702fa20ac41c833f147206340a8415980ae056413c856b00a602bc1b4419d806e1944069819d0ca204441598134833b01dc092813904f6056602b805986ce05641b74011806e04440ce828d00ee0be408f8657143200dc0ce801106ae044402c818183022222008c111051a047c50c860505f2195c4cb809f188e09ec008836702b30564029419d80ee044401b814504de01dc08f813903370be432b8a1901ce0d5c02cc83701320162073c6cf0da2027c073416b8bfe2d4a0abc11f02ae0da2053c5c7123101de01b816b014e01dc3918037009e2a7401d40a7814e066c01b82b1022202520cdc0a7006e224415b81111231029e03b819b063600dc053419b80921c8c05d800700ee03644fb8037115622a4007829703e1065e6318c2883230e240fb417d8d8e3134418867f16d105ce20980d8829b1dac059895881070d54041413d836e056a01dc099007504263fb8108826b24c4002892e81d31a7c05d859101d1049e0d48164800f001c093813d0299001e0b98127027a04d42b5800682f70afc47a417382f605cc0be82b70222235a0c1c47f11d1060615b88d682ff0ad4011417d82e60afc0bdc17b006e0444446417b95d20ad40b9417989b20eba0b9c12702e605de088806c82e7287c479803717e1045608a861f04650216096808482a7004c0524127824e00dc0a9816b822205a634f800882a727dc0a2ca1f1151049e088812680d31ee454f806881070d6c623407780ee020a09cc01911e501de03b8138827700dc07041398e4600dc50f843681c30384455403b813600ea00fca450d8e291454f8d470d7e1ebc1c486b10d66007a018c70f11bd000e22085a90062000c4eb410f8e1204ea01ec03d021e0cea098c09d02a5044e1c0822502d50036383800c817702ec2ab408580ae04c409c8363010a05641b54025804a044c0a241638b0a18c45e4881d047d02ee05d8163052502ee05d89ff16e6066c0b4416f90aa0434042416d870202bc0ac836305e905ae1b3836904d21dca0b4c2bf11d904061908d9d02020da205dc0bb11da00dc1e5414d8096015c1b440bb8176259402b814c82c702ec02b8964829b2a745b941418e0604ee17c809d0da104e609c8140826304ec098414194d20434169407d9032297441187db00fa077a098c1ff05a104ae15b88aa82530b8c07cca9d144903d60cd829e81e7012453640e593ee269206ecc8b0155029e002865101ea034a01fc0370011000e001803f000a00dc00480978e2209ec003c04b000d014e09a81310109002606a8891111a0ac4454400780ae0dba001c5c7000e002420780030c06029c04b4003807e074c00280dd0006001c00480530bc612e4079857f01c903ce45182bd12c9039608880638d5a2f2a02cc09b07dd014e3c3896c8013018c003803f04f603e4004832b00a612c434d814080a700fc286800700c600241ac83eb088e1c4429e80f3000a1a6c02984a2801309ec388836d029a05cc0b181c9154e0c4c0f5805900121a6c07240f98e2204ac1b6814d0a5604a40124063807e018c148850c817322ac3f288a2812f03e45f440638312001c01f81d3000a03742f181a7012e01465a985c6800f030c01f8007097203642e38cf303a6001406e8471000e178c00183b10172018c08880510d4225b440d86ad178100a62cc80291036310201fc037007d02f6051816918f900fe00280211152028c63e803f00d9) (ReplayFast.packedGroup 6 0xc32880bb0bea003c0748011006a00c201fc0070006194405d85f5001e03a40088035001e00fc16c804b0086171c03682b7001e004400380030ca203a401f82d905ba012c02186a1103620843fb803d0f72206452e86ad108e223c2e6889f00a20d9413c826b02dd014618481cf060e1b84043825e8087001c00886ad0006003c03c8a5d17f20c241b2825502c500fe00380110d5a000c0078b25017500d635686bd0d3e06140a7804c804300dc001800f01762e4440d8a9f003a171c0b4401d800e0044356800f0176000c592821302c500460018007001e02ec008802103a6063c15f80d705ca007401a80e1007e26e201acb63085a042441040218022008401a8a22804300dc00e8011001e02ec5b180210086028c023c5c711ad010e00780bb000617d40088b63103600bc01080470086022a023c00f0176000c2fa801116c6206c017802101fe010e02185c700a5010e15b800e807b000c003800f0ca203a401e80ba804320843fb881b153e206451c8003000e003c32880e9017617d4100401d800e03cc00880351ae500460078011003a008415f80e08043008405d8003000e007406b81d3002200fc0198060807f000c32880070b8e010a010c00701e602ec001801d01ae00cc053401d80220074010803f11c223d404488d7077a1c2408080a1026100fe0108011007e24cc2e38a230176150400380030c62003c32880e90bea2e4440c881b10422d4c51c8a9f0fee06345ea854f0cba196c5c581bf071209843d8403f803a008400882f90af21dc2010c011001e00dc15b80e0803b001c079801d1232003c00180bb1722206440d8a9f0b8e001c079896d000602ec2fa8da3031a2b6c0388198803b003c34f8295007d004600880bb0006001c06b85c70066008405d8003000e035c2e689268023001c0798011034a25b2008c01d0006003c05d85f50022014402388d680a720dc039892480a3003c00180bb0bea1dc4023c3c503120142008c01d000e03cc46d891919460b246b98003017617d4328800f01d2001c35088210fee079c40c8a5d0f82206c079885b12aa0c34008869b12c213fc0678bf4807b18d45c5401d806e001c007801d008e00f415b889e808f0adc423403d800602ec2fa8651001e03a400386a110362a7c1a3801d01e6024c2e640358006003c05d85f516c601a440d4033856a003a018c007001e02ec001865101d21a8441087f710362a7c2fa86310a822d4c32e80470cb5008605d800f0006001c06b818f0ca203a42fa84ff172221e440c881b10421cb43e08a5d153e1fdc31a8aef0102079c341847302662422007c02100a60084003865f0e46000c05d813900661ab4007870f023615042be80791472297401a8bd517f230fc1848209026e220c07e82d9002a20e410280fb031a0984056400f809200cc0108003017600c40078c2f0042046c05d8003006600c40078139000e197c39180fb015d00c60108031133a309405d80030bea001c01986ad03de00c44b88863004201ac08d40338272001c32f8723004200c400180bb00661c3c3468037023603842a0857d00ce123401e868f016e06b407c80c902520a444f5893305b220ec00a8b5b074e034414383150fea0a8c3bc81b31b8e0842033c0bb00060084019811b0d1a01640338b21017227aa033c033006202e44d54033804200cc08d40618b8e24ca019c0070cbe1c8c0188021027200cc001868d007a26040308837012100f64d58837016e03243ee4033804200c402c803d0066309201ec003004210b408d80bb000617d40338006806704e401080070cbe1c8c01889ab12e20ed44ce811b0066005401e80fc81730084003865f02821c8a021c709017200f406d40338176000c0038315062200cc02140478a9e064c130804681731c2417c817101b60dbc0b08247028d010e05d80030afa150414380070d7217d460583110dea20f442081bb0f6a1fc40a84031800e197c39180030176010c0108031119604e203cc0bb000615f400386310bea1f7c402882b00f1010e0218003000e02ec4658043006e0a5c09c40af802a02ae32a878080f336643d58b0c808701240018043000e1ab405d85f513b607bc41887e30156165465e868300f102ae00380bb000617d402186ad13b607bc41887bb10fa26340f2806b195a17344f4406b800e20cc3fb88310fc620ac52e8a3900061ab405d85f50c6215042be8d99187e06f432e865b042a01aa052c0070cbe025600b872280b3031c02640438042010c09c80538006001c46580ba8087001c32f872300ae2a741a680070cbe1c8c381819a804302ec00180070cbe1c8c00b80d7006e22a41598042802f015c05781388007097400b8053000603ac04b802080a7000c02985c7000e001404680eb056e0252029c0070176001404680530bfe08f45a982d915b5000e05d80530bfe029406980371112063c2cc8003112e02f43354003815600dc00b80590e22048405c804d09160a740018179099e188455040b9802e016405585a90882029405d80d3006e22242cc889300a6001c35680290d4212e425f84c71032206c0858a5d153e13dc64a83de815702ec06980371112063c0298007014a01641a286bd002e02e416c82b50156008a069c017012e0162052c005014902f61c187bf0d41014e029833d00a6005c06980eb017a))) (q (q (ReplayFast.packedGroup 6 0xc54e834e805b00cc2fc86ad02c60e3c187806304b2098409b84a707ba0a0200cc033046a08dc01640058066161435685f90309000e019806b0d7a00bc00280030e061a3417c8a19132e29fc50f80430cae12e4248849710ce016400c825d0b1218c40298805100e29743dc8b711992027c4de40718566005a035c037005e000c035870f101d01ae017800504ba1a3c01a806d00d62fdc00c406b943e015c01480990d1a004c01a80190066096c2fc86ad14c613fc04d881680cb015c032829280cf025c0aa402f806e0046017801080b7015c00e81548067046c019401180ae004414940338b8e00ca017c057052600a404c809b00ce00ba019c119006e00cc10e803300b60232034c02915c100ee01d815a80cf0afc4174065813200ba00dc01b001e0df42f18ca880c301042fc87c480230044618405d8566054a02dc1d3002d00ce02a891700aa00cc0044055806a01b40aa82b515fd00d602b801c806700cc02480350162001c0e3801b017e0de2005c00b06350006077800080a7088c0004051990a0002023c28b0001010e5c38000807f254c000403d81ee000201ac399000100ce2d28000805f1994000402b930a0002014cd2d0001008648d8000803f340c000401d96a2000200dc565000100460d08000801f158c000400d849a0002005c5b70001001e0d38000800716e4000c00102ba001c00180330015001e0038049000200843e5400b8002000c06240078cd60006001800b000e116c5368001027a25b2000c00d001e116c0058001003a00dc63c400d8002000c006825c8003001c005845b14da000c00d800111b60bcc4b640018036000c00083c5013231b2000c00319160044328800f0d3e0004003814f02d9004600d8011001e002c15b82188037003c15f80118016001c22d8a6d0006007c00d8010803f003c003845b14da038c00dc00b000600dc45583c5036e06ac5ed401191b60044164400f8006004c001800708b629b4391800b14220f140cf8c308017000c009800f03a6001c22d8a6d011e00dc00d800f057e000400380bb001e310435684c310361ee461b859900c617f42f583e9108e017403e84ff113e1a6c005800e8037000c645839b1861003e00386ad08b6000405d800f07d200a2005c001000e02ec35684c30b3236f416c83e908b629b40bf40018006000402480c50006004c003804914da00043918003003600040528001006e22a41598931000603c40058001002a263400386ad0d7a012453687230096000c64580bb01ba282c67885950d7e007c41888070fc600aa005c001002a1af4003804914da1c8c0258003191603745058cf100161f7c402802b8b8e02ec2ca80070c62366432e825503aa0d9418483108017000c003804914da000439180dd141612e400a804b0b8e297451c80031916001c05d8c0b17aa0c240d983650cee002c11382928037004c6458a110e120e5c13186d08003000400d82bf0cd5006e000866b0092000406c800311ce09c40258c8b06de1c44074802b13ba04bc00382b7124a006c01a80428037000c5d74001800200bc00340018036000c645804b056a01b401b800106420d941b1810d05aa087c19a40018092006c0018c8b056a01b40898711067a02ec15f813b0be2001c0258599000200d625c80628037001c00d802f800601245368ca68037000c025801b0476040a00dc0370096000c01a8007007a1ab401f80bb0be2164432880c1009229b45c88063164a206440d8821097212fc2638a5d153e00bc3fb801b05c20b04628804311c2011c1b282550b25011e42780bb0be216440038b9110361ee440c8a5d00c612e4025800306120fac5c98307010e110c093825f030614da021c003018209c40d1807501320fac1958065022a059201fc003018201b415b8b390145006e05d83470006001c3bd877d0ea610542a18c3d155218bc3a8801b02bd00f6001803d006b027401a403d800603040ce40359916033406f82f3010500ce645801307361322018c65f0e4500ae384805a805300740078029006e222405188d7000e1a6c07688e8805300a4010c003004100a600e84c3001e001c08180bb14da236c05980030346001c5368a9100520b2434f86bd0292130c35680bb12b20adc48c81ed00f60c4c0b98dbd00fe178c16c81d9045e177c0a140298986000c0a680ba803b040c0038a6d0006007447a800d11b50076001801d0043322c1c3401d80062a44081896d18c60d240d1823302461b4a008c19712d9003e0018013000e29b404a40038006116c010805515e9000e05d801d031e000c007865101d217d401b8021113a02f40084021801e0afc00e4011806e001c0018651017617d400780e9002200d400e8c4110421fdc01e87750052063c40d8a9f07fe062c1a388250ebe035c12d889d097e00cc20b87570f5a070c015401d8022000c007865101d202ec00e802101522882010c049004200740088003001e194407480bb0bea0c94350881b005e02ac4a1401d809200dc010800700221ab4001800f0ca203a405d85f5006a00c446e884f0112239c4448b9100c62c9402588191036208425f84c705ba1f0452e87b9153e1fdc46c801d007a00fc474805106ca095461c840b0f220eac5d080d1008d00fe00180bb001e2e4440d8a9f003a1732018c00f007e22741d0803f000e) (ReplayFast.packedGroup 4 0x10403088050cfe1acc51c8733002a18ac096800e802700cc2c781d300aa0004001801300a2054c0428341008a0054359801a804b014c03240238046019200ec06500aa000408e8bf0801f00941694001806e01b400e800f0002009c0e9802b021e04fa015c03300462604015868d0566227a015c0711151009e00e80350271007600e888d057e0004499801f11ad0076000812b003e0552007c001003a003c015802705f20ad40ab402780d200fc023400f800200740078157007e041200ec92f007e24ca007c001051a040c01f812a800300dc0368033001e000400e85890c62008c01380510bf2096c32e88051472017c15983a704a222a2013c001003a003c02e803309f20c5405a4023800605d200ec0370002003c03b8134801f0a34000c037001e005c0368001004d005e001801702721c3c01040018046012c02b8001003a00cc2c38631109e22240168bc901a2336440c40018066015c3568001071e0c2418a807511b100060008c4a804f003c013810300ce005a011c003005e2382007c0370066010c03281d30046003c2fc830b00da0acc335400f8066194435e8003002601440a78341001e178c185806e8047015c03283450046014e02d807680572bfc0038003001602fc061802a8087000c48f80031486000c1e0802f80ae)) (q (ReplayFast.packedGroup 3 0xc0a2400180021a7c0028008800f000444880d5000b0444001c001000631f4018400380020b244fb8001000e000c18d800b0592012406c80050072013c1494005800200cc01885850d42206c522881914ba216c31886ad000a058c016810713a61cb400c82610a0e0adc18f400b800203946534003800200c463e8001007a194400580070592003406a82930076032c0e280f506be061a000c03700021a3c0084001806e01b4000805500ae005c04c802905660a3a000c00f00aa000c09c800102f9000e02a800102d6000c010801f1421003e019801d00920134261806500aa000402b80230b1e0094328842d0026) (ReplayFast.packedGroup 0 0xdc003800113ee))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2478461 : (runProg 6 (evenMask 217) (s2478461,get4 s2478461 0) p2478461).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.H4 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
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
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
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
  have Z440 := (m.sepC 9 (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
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
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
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
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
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
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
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
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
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
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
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
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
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
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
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
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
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
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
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
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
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
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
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
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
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
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h14 h28 h44 h58 h64 h74 h90 h122 h123
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u26 := (R u90 Z1288 90)
  have u92 := (R u28 Z1394 28)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u59 := (R u123 Z2999 123)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2478461 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3823,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1054,Z4156,Z1054,Z1054⟩,(R u37 Z1913 37),Z2772⟩,⟨⟨(R u71 Z331 71),Z3935,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1229,Z2255,(R u57 Z2924 57)⟩,⟨⟨Z590,Z4005,Z590,Z590⟩,(R u90 Z1543 90),Z2389,Z3302⟩,⟨⟨(R u65 Z840 65),Z4090,(R u65 Z840 65),(R u65 Z840 65)⟩,Z1724,Z2650,Z3610⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3862,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1104,(R u101 (R u71 Z1999 71) 101),Z2801⟩,⟨⟨(R u71 Z370 71),Z3953,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1355,Z2271,(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨(R u74 Z695 74),Z4039,(R u74 Z695 74),(R u74 Z695 74)⟩,Z1580,(R (R Z2456 u44 44) u64 64),Z3321⟩,⟨⟨(R u90 Z899 90),Z4107,(R u90 Z899 90),(R u90 Z899 90)⟩,Z1762,Z2666,Z3661⟩⟩,⟨⟨⟨Z157,Z3884,Z157,Z157⟩,(R u7 Z1149 7),Z2054,Z2834⟩,⟨⟨(R u74 Z481 74),(R Z3970 u14 14),(R u74 Z481 74),(R u74 Z481 74)⟩,Z1447,Z2340,(R (R Z3180 u58 58) u64 64)⟩,⟨⟨(R u71 Z742 71),Z4055,(R u71 Z742 71),(R u71 Z742 71)⟩,Z1603,(R u57 Z2490 57),Z3385⟩,⟨⟨Z940,Z4124,Z940,Z940⟩,Z1848,Z2691,Z3716⟩⟩,⟨⟨⟨Z284,Z3914,Z284,Z284⟩,Z1198,(R (R (R Z2140 u10 10) u44 44) u58 58),(R Z2885 u64 64)⟩,⟨⟨Z529,Z3987,Z529,Z529⟩,(R (R Z1521 u14 14) u26 26),Z2370,(R (R Z3234 u59 59) u64 64)⟩,⟨⟨Z791,Z4071,Z791,Z791⟩,Z1646,(R (R Z2588 u113 113) u122 122),Z3525⟩,⟨⟨Z1000,Z4140,Z1000,Z1000⟩,(R u101 Z1889 101),(R (R Z2748 u113 113) u125 125),Z3776⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3828,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1075 u69 69),Z4160,(R Z1075 u69 69),(R Z1075 u69 69)⟩,(R u101 Z1936 101),Z2784⟩,⟨⟨(R u7 Z338 7),Z3940,(R u7 Z338 7),(R u7 Z338 7)⟩,(R u57 Z1250 57),Z2259,(R u123 (R u121 Z3026 121) 123)⟩,⟨⟨Z618,Z4010,Z618,Z618⟩,Z1553,Z2404,Z3306⟩,⟨⟨Z864,Z4095,Z864,Z864⟩,Z1729,Z2654,Z3619⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z3868,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,Z1115,Z2023,Z2805⟩,⟨⟨(R u74 (R u65 Z415 65) 74),Z3957,(R u74 (R u65 Z415 65) 74),(R u74 (R u65 Z415 65) 74)⟩,(R u123 Z1387 123),(R u37 Z2281 37),Z3095⟩,⟨⟨Z705,Z4043,Z705,Z705⟩,Z1584,Z2462,Z3328⟩,⟨⟨Z906,Z4111,Z906,Z906⟩,Z1787,Z2679,Z3670⟩⟩,⟨⟨⟨Z179,Z3896,Z179,Z179⟩,(R u71 Z1165 71),Z2059,Z2841⟩,⟨⟨(R u90 (R u74 Z486 74) 90),(R Z3974 u14 14),(R u90 (R u74 Z486 74) 90),(R u90 (R u74 Z486 74) 90)⟩,Z1472,(R Z2351 u14 14),Z3199⟩,⟨⟨(R u71 Z749 71),Z4059,(R u71 Z749 71),(R u71 Z749 71)⟩,Z1609,(R u57 Z2503 57),Z3424⟩,⟨⟨Z948,Z4128,Z948,Z948⟩,Z1862,Z2696,Z3722⟩⟩,⟨⟨⟨(R Z296 u69 69),Z3920,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1210,(R u74 Z2156 74),Z2898⟩,⟨⟨Z545,Z3991,Z545,Z545⟩,Z1530,Z2375,(R Z3261 u125 125)⟩,⟨⟨Z798,Z4075,Z798,Z798⟩,(R Z1655 u92 92),(R Z2593 u122 122),Z3545⟩,⟨⟨Z1008,Z4144,Z1008,Z1008⟩,(R u101 Z1895 101),Z2757,Z3783⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3833,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1083,Z4165,Z1083,Z1083⟩,(R u101 Z1940 101),Z2792⟩,⟨⟨(R u7 Z343 7),Z3945,(R u7 Z343 7),(R u7 Z343 7)⟩,(R u90 (R u74 Z1331 74) 90),Z2263,(R u123 (R u121 Z3036 121) 123)⟩,⟨⟨(R Z646 u69 69),Z4014,(R Z646 u69 69),(R Z646 u69 69)⟩,Z1560,Z2414,Z3310⟩,⟨⟨Z880,Z4099,Z880,Z880⟩,Z1749,Z2658,Z3644⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3876,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1126,Z2030,Z2811⟩,⟨⟨(R u90 (R u74 Z469 74) 90),(R Z3961 u14 14),(R u90 (R u74 Z469 74) 90),(R u90 (R u74 Z469 74) 90)⟩,(R u28 Z1401 28),(R u101 Z2304 101),(R u57 Z3111 57)⟩,⟨⟨(R u7 Z720 7),Z4047,(R u7 Z720 7),(R u7 Z720 7)⟩,Z1589,Z2476,Z3339⟩,⟨⟨Z913,Z4115,Z913,Z913⟩,Z1817,Z2683,Z3694⟩⟩,⟨⟨⟨Z185,Z3900,Z185,Z185⟩,(R u71 Z1174 71),(R u57 Z2074 57),Z2859⟩,⟨⟨Z503,(R Z3978 u14 14),Z503,Z503⟩,(R (R Z1495 u89 89) u125 125),Z2358,(R (R Z3207 u122 122) u125 125)⟩,⟨⟨Z768,Z4063,Z768,Z768⟩,(R u28 Z1618 28),(R Z2563 u58 58),Z3479⟩,⟨⟨Z969,Z4132,Z969,Z969⟩,Z1867,(R u37 Z2703 37),Z3756⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z3924,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1219,Z2170,Z2904⟩,⟨⟨(R u74 Z573 74),Z3995,(R u74 Z573 74),(R u74 Z573 74)⟩,Z1534,Z2379,Z3294⟩,⟨⟨Z803,Z4079,Z803,Z803⟩,(R u37 (R u1 Z1666 1) 37),(R Z2616 u59 59),Z3575⟩,⟨⟨(R Z1021 u92 92),Z4148,(R Z1021 u92 92),(R Z1021 u92 92)⟩,(R u101 Z1901 101),Z2764,Z3789⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3858,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1094,(R u37 (R u7 Z1973 7) 37),Z2796⟩,⟨⟨(R u71 Z366 71),Z3949,(R u71 Z366 71),(R u71 Z366 71)⟩,(R u28 Z1344 28),Z2267,(R u123 (R u121 Z3040 121) 123)⟩,⟨⟨Z681,Z4035,Z681,Z681⟩,Z1569,Z2433,Z3314⟩,⟨⟨Z891,Z4103,Z891,Z891⟩,Z1758,Z2662,Z3653⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3880,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u7 Z1139 7),Z2035,Z2824⟩,⟨⟨(R u74 Z477 74),(R Z3966 u14 14),(R u74 Z477 74),(R u74 Z477 74)⟩,(R u28 Z1411 28),Z2329,(R u57 Z3118 57)⟩,⟨⟨(R u71 Z733 71),Z4051,(R u71 Z733 71),(R u71 Z733 71)⟩,Z1595,Z2484,Z3359⟩,⟨⟨Z926,Z4119,Z926,Z926⟩,(R Z1839 u44 44),Z2687,Z3708⟩⟩,⟨⟨⟨Z189,Z3908,Z189,Z189⟩,Z1186,Z2086,Z2875⟩,⟨⟨Z515,Z3983,Z515,Z515⟩,Z1500,Z2366,Z3225⟩,⟨⟨(R Z779 u14 14),Z4067,(R Z779 u14 14),(R Z779 u14 14)⟩,Z1635,(R Z2567 u58 58),Z3501⟩,⟨⟨(R u28 Z978 28),Z4136,(R u28 Z978 28),(R u28 Z978 28)⟩,(R u37 Z1873 37),Z2722,Z3760⟩⟩,⟨⟨⟨(R u71 Z322 71),Z3930,(R u71 Z322 71),(R u71 Z322 71)⟩,Z1225,(R (R Z2195 u44 44) u59 59),Z2909⟩,⟨⟨Z579,Z4000,Z579,Z579⟩,(R u90 Z1539 90),Z2383,Z3298⟩,⟨⟨(R u1 Z817 1),Z4085,(R u1 Z817 1),(R u1 Z817 1)⟩,(R u101 (R u65 Z1692 65) 101),(R Z2643 u113 113),Z3596⟩,⟨⟨Z1032,Z4152,Z1032,Z1032⟩,(R u37 Z1907 37),Z2768,Z3805⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3824,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1060,Z4157,Z1060,Z1060⟩,(R u101 Z1932 101),Z2780⟩,⟨⟨(R u71 Z332 71),Z3936,(R u71 Z332 71),(R u71 Z332 71)⟩,Z1231,Z2256,(R u57 Z2926 57)⟩,⟨⟨(R Z597 u92 92),Z4007,(R Z597 u92 92),(R Z597 u92 92)⟩,(R u90 Z1544 90),Z2392,Z3303⟩,⟨⟨(R u65 Z843 65),Z4091,(R u65 Z843 65),(R u65 Z843 65)⟩,Z1726,Z2651,Z3613⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z3863,(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,Z1109,(R u101 (R u71 Z2000 71) 101),Z2802⟩,⟨⟨Z386,Z3954,Z386,Z386⟩,(R Z1367 u59 59),Z2273,(R u123 Z3083 123)⟩,⟨⟨(R u74 Z696 74),Z4040,(R u74 Z696 74),(R u74 Z696 74)⟩,Z1581,(R (R Z2458 u44 44) u64 64),Z3322⟩,⟨⟨(R u90 Z901 90),Z4108,(R u90 Z901 90),(R u90 Z901 90)⟩,Z1763,Z2667,Z3663⟩⟩,⟨⟨⟨Z160,Z3885,Z160,Z160⟩,(R u71 Z1158 71),Z2055,Z2836⟩,⟨⟨(R u90 (R u74 Z482 74) 90),(R Z3971 u14 14),(R u90 (R u74 Z482 74) 90),(R u90 (R u74 Z482 74) 90)⟩,Z1448,Z2341,(R (R Z3181 u58 58) u64 64)⟩,⟨⟨(R u71 Z745 71),Z4056,(R u71 Z745 71),(R u71 Z745 71)⟩,Z1605,(R u57 Z2493 57),Z3386⟩,⟨⟨Z943,Z4125,Z943,Z943⟩,Z1855,Z2692,Z3718⟩⟩,⟨⟨⟨Z285,Z3915,Z285,Z285⟩,Z1201,(R (R (R Z2141 u10 10) u44 44) u58 58),Z2888⟩,⟨⟨Z540,Z3988,Z540,Z540⟩,(R u90 Z1527 90),Z2371,(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z794,Z4072,Z794,Z794⟩,Z1647,(R (R Z2589 u113 113) u122 122),Z3530⟩,⟨⟨Z1002,Z4141,Z1002,Z1002⟩,(R u101 Z1890 101),Z2753,Z3778⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3829,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1076,Z4162,Z1076,Z1076⟩,(R u101 Z1937 101),Z2788⟩,⟨⟨(R u7 Z340 7),Z3941,(R u7 Z340 7),(R u7 Z340 7)⟩,(R u57 Z1251 57),Z2260,(R u123 (R u121 Z3027 121) 123)⟩,⟨⟨(R (R Z621 u5 5) u14 14),Z4011,(R (R Z621 u5 5) u14 14),(R (R Z621 u5 5) u14 14)⟩,Z1554,Z2406,Z3307⟩,⟨⟨Z868,Z4096,Z868,Z868⟩,Z1732,Z2655,Z3620⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3873,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1117,Z2025,Z2806⟩,⟨⟨(R u74 (R u65 Z418 65) 74),Z3958,(R u74 (R u65 Z418 65) 74),(R u74 (R u65 Z418 65) 74)⟩,(R (R Z1388 u89 89) u92 92),(R u37 Z2284 37),(R (R Z3104 u92 92) u122 122)⟩,⟨⟨(R u7 Z710 7),Z4044,(R u7 Z710 7),(R u7 Z710 7)⟩,Z1585,Z2465,Z3331⟩,⟨⟨(R u90 Z907 90),Z4112,(R u90 Z907 90),(R u90 Z907 90)⟩,Z1788,Z2680,Z3689⟩⟩,⟨⟨⟨Z181,(R Z3897 u14 14),Z181,Z181⟩,(R u71 Z1167 71),Z2061,Z2855⟩,⟨⟨(R u74 Z488 74),(R Z3975 u14 14),(R u74 Z488 74),(R u74 Z488 74)⟩,Z1473,(R Z2353 u14 14),Z3200⟩,⟨⟨(R u71 Z751 71),Z4060,(R u71 Z751 71),(R u71 Z751 71)⟩,(R u28 Z1611 28),Z2541,Z3425⟩,⟨⟨Z950,Z4129,Z950,Z950⟩,Z1863,Z2697,Z3743⟩⟩,⟨⟨⟨(R u7 Z306 7),Z3921,(R u7 Z306 7),(R u7 Z306 7)⟩,Z1213,(R u74 Z2158 74),Z2899⟩,⟨⟨Z546,Z3992,Z546,Z546⟩,(R u90 Z1531 90),Z2376,Z3291⟩,⟨⟨Z800,Z4076,Z800,Z800⟩,Z1656,Z2594,Z3550⟩,⟨⟨(R Z1017 u92 92),Z4145,(R Z1017 u92 92),(R Z1017 u92 92)⟩,(R u101 Z1896 101),Z2758,Z3784⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3835,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1087,Z4166,Z1087,Z1087⟩,(R u101 Z1941 101),Z2793⟩,⟨⟨(R u7 Z344 7),Z3946,(R u7 Z344 7),(R u7 Z344 7)⟩,(R (R (R u90 (R Z1336 u89 89) 90) u92 92) u122 122),Z2264,(R u123 (R u121 Z3037 121) 123)⟩,⟨⟨(R Z647 u69 69),Z4015,(R Z647 u69 69),(R Z647 u69 69)⟩,Z1562,Z2418,Z3311⟩,⟨⟨Z883,Z4100,Z883,Z883⟩,Z1750,Z2659,Z3645⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3877,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1128,Z2031,Z2813⟩,⟨⟨(R u74 Z470 74),(R Z3963 u14 14),(R u74 Z470 74),(R u74 Z470 74)⟩,(R u28 Z1402 28),(R u101 Z2311 101),(R u57 Z3112 57)⟩,⟨⟨(R u7 Z722 7),Z4048,(R u7 Z722 7),(R u7 Z722 7)⟩,Z1590,Z2479,Z3341⟩,⟨⟨Z917,Z4116,Z917,Z917⟩,Z1818,Z2684,Z3696⟩⟩,⟨⟨⟨Z186,Z3902,Z186,Z186⟩,(R u71 Z1175 71),(R u57 Z2076 57),Z2862⟩,⟨⟨Z509,(R Z3979 u14 14),Z509,Z509⟩,(R (R Z1496 u89 89) u125 125),Z2359,(R (R Z3209 u122 122) u125 125)⟩,⟨⟨Z776,Z4064,Z776,Z776⟩,(R u28 Z1623 28),Z2564,Z3491⟩,⟨⟨Z970,Z4133,Z970,Z970⟩,Z1868,(R u37 Z2712 37),Z3757⟩⟩,⟨⟨⟨(R u71 Z319 71),Z3926,(R u71 Z319 71),(R u71 Z319 71)⟩,Z1221,(R (R Z2191 u44 44) u59 59),Z2906⟩,⟨⟨(R u74 Z574 74),Z3996,(R u74 Z574 74),(R u74 Z574 74)⟩,Z1536,Z2380,Z3295⟩,⟨⟨Z804,Z4080,Z804,Z804⟩,(R u37 (R u1 Z1672 1) 37),(R Z2618 u59 59),Z3577⟩,⟨⟨(R Z1022 u92 92),Z4149,(R Z1022 u92 92),(R Z1022 u92 92)⟩,(R u101 (R Z1904 u69 69) 101),Z2765,Z3791⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3859,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1098,(R u37 (R u7 Z1974 7) 37),Z2797⟩,⟨⟨(R u71 Z367 71),Z3950,(R u71 Z367 71),(R u71 Z367 71)⟩,(R u28 Z1346 28),Z2268,(R u123 (R u121 Z3041 121) 123)⟩,⟨⟨(R u74 Z684 74),Z4036,(R u74 Z684 74),(R u74 Z684 74)⟩,Z1571,Z2434,Z3315⟩,⟨⟨(R u90 Z892 90),Z4104,(R u90 Z892 90),(R u90 Z892 90)⟩,Z1759,Z2663,Z3654⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3881,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u7 Z1145 7),Z2049,Z2829⟩,⟨⟨(R u90 (R u74 Z478 74) 90),(R Z3967 u14 14),(R u90 (R u74 Z478 74) 90),(R u90 (R u74 Z478 74) 90)⟩,(R u28 Z1412 28),Z2330,(R u57 Z3124 57)⟩,⟨⟨(R u71 Z736 71),Z4052,(R u71 Z736 71),(R u71 Z736 71)⟩,Z1600,Z2485,Z3380⟩,⟨⟨Z932,Z4120,Z932,Z932⟩,(R Z1842 u44 44),Z2688,Z3710⟩⟩,⟨⟨⟨Z190,Z3909,Z190,Z190⟩,Z1195,Z2117,(R Z2880 u64 64)⟩,⟨⟨Z522,Z3984,Z522,Z522⟩,Z1504,Z2367,Z3231⟩,⟨⟨Z787,Z4068,Z787,Z787⟩,Z1636,Z2579,Z3505⟩,⟨⟨Z993,Z4137,Z993,Z993⟩,(R u37 Z1879 37),(R u101 Z2729 101),Z3762⟩⟩,⟨⟨⟨(R u71 Z327 71),Z3932,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1226,(R Z2218 u105 105),Z2910⟩,⟨⟨Z581,Z4001,Z581,Z581⟩,Z1540,Z2385,Z3299⟩,⟨⟨(R u1 Z823 1),Z4086,(R u1 Z823 1),(R u1 Z823 1)⟩,(R u101 (R u65 Z1698 65) 101),Z2647,Z3601⟩,⟨⟨(R Z1046 u5 5),Z4153,(R Z1046 u5 5),(R Z1046 u5 5)⟩,(R u37 Z1908 37),Z2769,Z3806⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3826,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R Z1072 u69 69),Z4158,(R Z1072 u69 69),(R Z1072 u69 69)⟩,(R u101 Z1933 101),Z2781⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3938,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1232,Z2257,(R u57 Z2928 57)⟩,⟨⟨Z599,Z4008,Z599,Z599⟩,(R u90 Z1545 90),Z2394,Z3304⟩,⟨⟨(R u65 Z849 65),Z4092,(R u65 Z849 65),(R u65 Z849 65)⟩,Z1727,Z2652,Z3614⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3864,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1111,Z2011,Z2803⟩,⟨⟨Z387,Z3955,Z387,Z387⟩,Z1384,Z2276,(R u123 Z3084 123)⟩,⟨⟨(R u74 Z697 74),Z4041,(R u74 Z697 74),(R u74 Z697 74)⟩,Z1582,(R (R Z2460 u44 44) u64 64),Z3324⟩,⟨⟨(R u90 Z904 90),Z4109,(R u90 Z904 90),(R u90 Z904 90)⟩,Z1765,Z2677,Z3665⟩⟩,⟨⟨⟨Z161,Z3886,Z161,Z161⟩,(R u71 Z1161 71),Z2056,Z2837⟩,⟨⟨(R u90 (R u74 Z483 74) 90),(R Z3972 u14 14),(R u90 (R u74 Z483 74) 90),(R u90 (R u74 Z483 74) 90)⟩,Z1469,Z2343,(R Z3183 u58 58)⟩,⟨⟨(R u71 Z746 71),Z4057,(R u71 Z746 71),(R u71 Z746 71)⟩,Z1606,(R u57 Z2497 57),Z3388⟩,⟨⟨Z945,Z4126,Z945,Z945⟩,Z1859,Z2693,Z3719⟩⟩,⟨⟨⟨Z287,Z3916,Z287,Z287⟩,Z1203,(R (R (R Z2143 u10 10) u44 44) u58 58),Z2894⟩,⟨⟨Z541,Z3989,Z541,Z541⟩,Z1528,Z2372,(R Z3237 u59 59)⟩,⟨⟨Z796,Z4073,Z796,Z796⟩,(R Z1653 u92 92),(R (R Z2591 u113 113) u122 122),Z3531⟩,⟨⟨Z1003,Z4142,Z1003,Z1003⟩,(R u101 Z1891 101),Z2754,Z3780⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3830,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1077,Z4163,Z1077,Z1077⟩,(R u101 Z1938 101),Z2790⟩,⟨⟨(R u7 Z341 7),Z3943,(R u7 Z341 7),(R u7 Z341 7)⟩,(R u57 Z1253 57),Z2261,(R u123 (R u121 Z3028 121) 123)⟩,⟨⟨Z628,Z4012,Z628,Z628⟩,Z1555,Z2408,Z3308⟩,⟨⟨Z871,Z4097,Z871,Z871⟩,Z1734,Z2656,Z3632⟩⟩,⟨⟨⟨Z88,Z3874,Z88,Z88⟩,Z1123,Z2028,Z2807⟩,⟨⟨(R u65 Z424 65),Z3959,(R u65 Z424 65),(R u65 Z424 65)⟩,(R u28 Z1399 28),(R u37 Z2287 37),(R u57 Z3106 57)⟩,⟨⟨(R u7 Z713 7),Z4045,(R u7 Z713 7),(R u7 Z713 7)⟩,Z1586,Z2472,Z3333⟩,⟨⟨(R u90 Z908 90),Z4113,(R u90 Z908 90),(R u90 Z908 90)⟩,Z1799,Z2681,Z3690⟩⟩,⟨⟨⟨Z183,(R Z3898 u14 14),Z183,Z183⟩,(R u71 Z1169 71),(R u57 Z2067 57),Z2856⟩,⟨⟨Z493,(R Z3976 u14 14),Z493,Z493⟩,Z1476,(R Z2354 u14 14),(R (R Z3205 u122 122) u125 125)⟩,⟨⟨Z754,Z4061,Z754,Z754⟩,(R u28 Z1612 28),Z2551,Z3443⟩,⟨⟨Z952,Z4130,Z952,Z952⟩,Z1865,Z2698,Z3746⟩⟩,⟨⟨⟨(R u7 Z315 7),Z3922,(R u7 Z315 7),(R u7 Z315 7)⟩,Z1215,(R u74 Z2161 74),Z2900⟩,⟨⟨(R u28 Z552 28),Z3993,(R u28 Z552 28),(R u28 Z552 28)⟩,(R u90 Z1532 90),Z2377,Z3292⟩,⟨⟨Z801,Z4077,Z801,Z801⟩,(R Z1657 u92 92),Z2597,Z3551⟩,⟨⟨(R Z1018 u92 92),Z4146,(R Z1018 u92 92),(R Z1018 u92 92)⟩,(R u101 Z1898 101),Z2760,Z3786⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3837,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1089,Z4167,Z1089,Z1089⟩,(R u37 (R u7 Z1962 7) 37),Z2794⟩,⟨⟨(R u71 Z362 71),Z3947,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1341,Z2265,(R u123 (R u121 Z3038 121) 123)⟩,⟨⟨(R Z651 u69 69),Z4016,(R Z651 u69 69),(R Z651 u69 69)⟩,Z1566,Z2430,Z3312⟩,⟨⟨(R Z885 u26 26),Z4101,(R Z885 u26 26),(R Z885 u26 26)⟩,Z1752,Z2660,Z3651⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3878,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u7 Z1135 7),Z2033,Z2815⟩,⟨⟨(R u90 (R u74 Z472 74) 90),(R Z3964 u14 14),(R u90 (R u74 Z472 74) 90),(R u90 (R u74 Z472 74) 90)⟩,(R u28 Z1403 28),(R u101 Z2317 101),(R u57 Z3116 57)⟩,⟨⟨(R u7 Z723 7),Z4049,(R u7 Z723 7),(R u7 Z723 7)⟩,Z1591,Z2482,Z3352⟩,⟨⟨Z921,Z4117,Z921,Z921⟩,Z1819,Z2685,Z3699⟩⟩,⟨⟨⟨Z187,Z3906,Z187,Z187⟩,Z1182,(R u57 Z2080 57),Z2863⟩,⟨⟨Z512,Z3980,Z512,Z512⟩,(R Z1497 u125 125),Z2361,(R Z3210 u122 122)⟩,⟨⟨Z777,Z4065,Z777,Z777⟩,(R Z1630 u64 64),(R Z2565 u58 58),Z3496⟩,⟨⟨Z971,Z4134,Z971,Z971⟩,Z1869,(R u37 Z2714 37),Z3758⟩⟩,⟨⟨⟨(R u71 Z320 71),Z3927,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1222,(R (R Z2193 u44 44) u59 59),Z2907⟩,⟨⟨(R u74 Z576 74),Z3997,(R u74 Z576 74),(R u74 Z576 74)⟩,(R u90 Z1537 90),Z2381,Z3296⟩,⟨⟨Z806,Z4083,Z806,Z806⟩,(R u37 (R u1 Z1677 1) 37),(R Z2619 u59 59),Z3578⟩,⟨⟨Z1023,Z4150,Z1023,Z1023⟩,Z1905,Z2766,Z3792⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3860,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,Z1102,(R u101 (R u71 Z1988 71) 101),Z2799⟩,⟨⟨(R u71 Z368 71),Z3951,(R u71 Z368 71),(R u71 Z368 71)⟩,(R u28 Z1347 28),Z2269,(R u123 Z3050 123)⟩,⟨⟨(R u74 Z685 74),Z4037,(R u74 Z685 74),(R u74 Z685 74)⟩,Z1572,Z2435,Z3318⟩,⟨⟨Z894,Z4105,Z894,Z894⟩,Z1760,Z2664,Z3656⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3882,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u7 Z1146 7),Z2051,Z2830⟩,⟨⟨(R u74 Z479 74),(R Z3968 u14 14),(R u74 Z479 74),(R u74 Z479 74)⟩,(R u28 Z1413 28),Z2332,Z3158⟩,⟨⟨(R u71 Z739 71),Z4053,(R u71 Z739 71),(R u71 Z739 71)⟩,Z1601,Z2486,Z3382⟩,⟨⟨Z935,Z4121,Z935,Z935⟩,(R Z1843 u44 44),Z2689,Z3712⟩⟩,⟨⟨⟨Z247,Z3910,Z247,Z247⟩,Z1196,Z2122,(R Z2881 u64 64)⟩,⟨⟨Z525,Z3985,Z525,Z525⟩,Z1509,Z2368,(R (R Z3232 u59 59) u64 64)⟩,⟨⟨Z788,Z4069,Z788,Z788⟩,Z1641,Z2580,Z3506⟩,⟨⟨Z997,Z4138,Z997,Z997⟩,(R u37 Z1880 37),(R u101 Z2736 101),Z3763⟩⟩,⟨⟨⟨(R u71 Z328 71),Z3933,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1227,Z2252,Z2911⟩,⟨⟨(R u74 Z583 74),Z4002,(R u74 Z583 74),(R u74 Z583 74)⟩,Z1541,Z2386,Z3300⟩,⟨⟨(R u1 Z825 1),Z4087,(R u1 Z825 1),(R u1 Z825 1)⟩,Z1712,Z2648,Z3602⟩,⟨⟨Z1050,Z4154,Z1050,Z1050⟩,(R u37 Z1909 37),Z2770,Z3820⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3827,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1073 u69 69),Z4159,(R Z1073 u69 69),(R Z1073 u69 69)⟩,(R u101 Z1934 101),Z2783⟩,⟨⟨Z334,(R Z3939 u14 14),Z334,Z334⟩,(R u57 Z1248 57),Z2258,(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨Z611,Z4009,Z611,Z611⟩,Z1550,Z2401,Z3305⟩,⟨⟨(R (R Z859 u89 89) u113 113),Z4094,(R (R Z859 u89 89) u113 113),(R (R Z859 u89 89) u113 113)⟩,Z1728,Z2653,Z3615⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z3866,(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,Z1114,Z2022,Z2804⟩,⟨⟨(R u1 Z398 1),Z3956,(R u1 Z398 1),(R u1 Z398 1)⟩,(R u123 Z1385 123),(R u37 Z2278 37),(R u123 Z3086 123)⟩,⟨⟨Z702,Z4042,Z702,Z702⟩,Z1583,(R (R Z2461 u44 44) u64 64),Z3327⟩,⟨⟨(R u90 Z905 90),Z4110,(R u90 Z905 90),(R u90 Z905 90)⟩,Z1773,Z2678,Z3666⟩⟩,⟨⟨⟨Z162,Z3895,Z162,Z162⟩,(R u71 Z1163 71),Z2057,Z2839⟩,⟨⟨(R u90 (R u74 Z485 74) 90),(R Z3973 u14 14),(R u90 (R u74 Z485 74) 90),(R u90 (R u74 Z485 74) 90)⟩,Z1470,Z2346,(R (R Z3184 u58 58) u64 64)⟩,⟨⟨(R u71 Z748 71),Z4058,(R u71 Z748 71),(R u71 Z748 71)⟩,(R u28 Z1607 28),(R u57 Z2499 57),Z3390⟩,⟨⟨Z947,Z4127,Z947,Z947⟩,Z1861,Z2694,Z3721⟩⟩,⟨⟨⟨(R Z295 u69 69),Z3919,(R Z295 u69 69),(R Z295 u69 69)⟩,Z1205,Z2154,Z2896⟩,⟨⟨Z543,Z3990,Z543,Z543⟩,Z1529,Z2374,(R u123 Z3255 123)⟩,⟨⟨Z797,Z4074,Z797,Z797⟩,(R Z1654 u92 92),(R (R Z2592 u113 113) u122 122),Z3534⟩,⟨⟨Z1006,Z4143,Z1006,Z1006⟩,(R u101 Z1892 101),Z2755,Z3782⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3831,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1081,Z4164,Z1081,Z1081⟩,(R u101 Z1939 101),Z2791⟩,⟨⟨(R u7 Z342 7),Z3944,(R u7 Z342 7),(R u7 Z342 7)⟩,(R u57 Z1254 57),Z2262,(R u123 (R u121 Z3029 121) 123)⟩,⟨⟨Z644,Z4013,Z644,Z644⟩,Z1557,Z2411,Z3309⟩,⟨⟨Z877,Z4098,Z877,Z877⟩,Z1735,Z2657,Z3635⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3875,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1124,Z2029,Z2808⟩,⟨⟨(R u74 Z467 74),(R Z3960 u14 14),(R u74 Z467 74),(R u74 Z467 74)⟩,(R u28 Z1400 28),(R u37 Z2290 37),(R u57 Z3110 57)⟩,⟨⟨(R u7 Z714 7),Z4046,(R u7 Z714 7),(R u7 Z714 7)⟩,Z1588,Z2474,Z3337⟩,⟨⟨(R u90 Z910 90),Z4114,(R u90 Z910 90),(R u90 Z910 90)⟩,Z1814,Z2682,Z3691⟩⟩,⟨⟨⟨Z184,Z3899,Z184,Z184⟩,(R u71 Z1172 71),(R u57 Z2070 57),Z2858⟩,⟨⟨Z500,(R Z3977 u14 14),Z500,Z500⟩,(R Z1494 u89 89),Z2356,(R (R Z3206 u122 122) u125 125)⟩,⟨⟨Z758,Z4062,Z758,Z758⟩,(R u28 Z1617 28),(R Z2562 u58 58),Z3469⟩,⟨⟨Z966,Z4131,Z966,Z966⟩,Z1866,Z2700,Z3752⟩⟩,⟨⟨⟨(R u7 Z316 7),Z3923,(R u7 Z316 7),(R u7 Z316 7)⟩,Z1217,(R (R Z2164 u105 105) u122 122),Z2902⟩,⟨⟨(R u28 Z554 28),Z3994,(R u28 Z554 28),(R u28 Z554 28)⟩,(R u90 Z1533 90),Z2378,Z3293⟩,⟨⟨Z802,Z4078,Z802,Z802⟩,(R Z1658 u92 92),(R Z2615 u59 59),Z3572⟩,⟨⟨(R Z1020 u92 92),Z4147,(R Z1020 u92 92),(R Z1020 u92 92)⟩,(R u101 Z1899 101),Z2762,Z3787⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3854,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1091,(R u37 (R u7 Z1971 7) 37),Z2795⟩,⟨⟨(R u71 Z365 71),Z3948,(R u71 Z365 71),(R u71 Z365 71)⟩,(R u28 Z1343 28),Z2266,(R u123 (R u121 Z3039 121) 123)⟩,⟨⟨(R u74 Z679 74),Z4034,(R u74 Z679 74),(R u74 Z679 74)⟩,Z1568,Z2432,Z3313⟩,⟨⟨(R Z888 u26 26),Z4102,(R Z888 u26 26),(R Z888 u26 26)⟩,Z1754,Z2661,Z3652⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3879,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u7 Z1137 7),Z2034,Z2817⟩,⟨⟨(R u90 (R u74 Z476 74) 90),(R Z3965 u14 14),(R u90 (R u74 Z476 74) 90),(R u90 (R u74 Z476 74) 90)⟩,(R u28 Z1404 28),(R (R Z2325 u105 105) u125 125),(R u57 Z3117 57)⟩,⟨⟨(R u7 Z725 7),Z4050,(R u7 Z725 7),(R u7 Z725 7)⟩,Z1594,Z2483,Z3357⟩,⟨⟨Z924,Z4118,Z924,Z924⟩,Z1824,Z2686,Z3707⟩⟩,⟨⟨⟨Z188,Z3907,Z188,Z188⟩,Z1184,(R u57 Z2083 57),Z2869⟩,⟨⟨Z514,Z3982,Z514,Z514⟩,(R (R Z1498 u89 89) u125 125),Z2365,Z3211⟩,⟨⟨Z778,Z4066,Z778,Z778⟩,Z1634,(R Z2566 u58 58),Z3500⟩,⟨⟨Z973,Z4135,Z973,Z973⟩,Z1870,(R u37 Z2719 37),Z3759⟩⟩,⟨⟨⟨(R u71 Z321 71),Z3928,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1223,(R (R Z2194 u44 44) u59 59),Z2908⟩,⟨⟨Z577,Z3998,Z577,Z577⟩,(R u90 Z1538 90),Z2382,Z3297⟩,⟨⟨Z811,Z4084,Z811,Z811⟩,(R u37 (R u1 Z1678 1) 37),(R Z2620 u59 59),Z3589⟩,⟨⟨Z1028,Z4151,Z1028,Z1028⟩,(R u37 Z1906 37),Z2767,Z3801⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3861,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1103,(R u101 (R u71 Z1997 71) 101),Z2800⟩,⟨⟨(R u71 Z369 71),Z3952,(R u71 Z369 71),(R u71 Z369 71)⟩,(R u28 Z1349 28),Z2270,Z3052⟩,⟨⟨(R u74 Z691 74),Z4038,(R u74 Z691 74),(R u74 Z691 74)⟩,Z1574,Z2450,Z3319⟩,⟨⟨(R u90 Z895 90),Z4106,(R u90 Z895 90),(R u90 Z895 90)⟩,Z1761,Z2665,Z3658⟩⟩,⟨⟨⟨Z141,Z3883,Z141,Z141⟩,(R u7 Z1148 7),Z2053,Z2833⟩,⟨⟨(R u90 (R u74 Z480 74) 90),(R Z3969 u14 14),(R u90 (R u74 Z480 74) 90),(R u90 (R u74 Z480 74) 90)⟩,(R u28 Z1414 28),Z2335,(R (R Z3179 u58 58) u64 64)⟩,⟨⟨(R u71 Z740 71),Z4054,(R u71 Z740 71),(R u71 Z740 71)⟩,Z1602,Z2487,Z3384⟩,⟨⟨Z938,Z4123,Z938,Z938⟩,(R Z1844 u44 44),Z2690,Z3713⟩⟩,⟨⟨⟨(R (R Z269 u5 5) u14 14),Z3913,(R (R Z269 u5 5) u14 14),(R (R Z269 u5 5) u14 14)⟩,Z1197,(R (R Z2138 u44 44) u58 58),(R Z2884 u64 64)⟩,⟨⟨Z526,Z3986,Z526,Z526⟩,Z1515,Z2369,(R (R Z3233 u59 59) u64 64)⟩,⟨⟨Z790,Z4070,Z790,Z790⟩,Z1642,Z2586,Z3515⟩,⟨⟨Z999,Z4139,Z999,Z999⟩,(R u37 (R Z1888 u5 5) 37),(R u101 Z2742 101),Z3775⟩⟩,⟨⟨⟨(R u71 Z330 71),Z3934,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1228,Z2254,(R u57 Z2923 57)⟩,⟨⟨(R u74 Z587 74),Z4004,(R u74 Z587 74),(R u74 Z587 74)⟩,Z1542,Z2388,Z3301⟩,⟨⟨Z833,Z4088,Z833,Z833⟩,Z1723,Z2649,Z3604⟩,⟨⟨Z1051,Z4155,Z1051,Z1051⟩,(R u37 Z1910 37),Z2771,Z3821⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2478461 ok2478461)
