import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s2478301 : Store4 := (node (node (node (node (node (node (lf 1161964990027055108) (lf 136349911810076) (lf 1161964990027055108) (lf 1161964990027055108)) (lf 16040452263) (lf 123709622509721) (lf 17181909208)) (node (node (lf 1728667) (lf 13893173320) (lf 1728667) (lf 1728667)) (lf 1581245) (lf 140202833862875) (lf 3293443)) (node (lf 8117414157133615939724) (lf 116561924391109) (lf 127008828350631) (lf 3408193)) (node (lf 55528088969221) (lf 909391) (lf 15906726061) (lf 3506545))) (node (node (node (lf 79791760605864921497911300) (lf 17046683688) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 132503030849709) (lf 9150562459341049888920) (lf 17248919773)) (node (node (lf 14295474325) (lf 15302516836) (lf 14295474325) (lf 14295474325)) (lf 11732696719070832476190) (lf 1585320401457250336) (lf 3211535)) (node (lf 14966579355) (lf 12101532526851584983048) (lf 66527500754985) (lf 3539273)) (node (lf 89462576903014139050622984) (lf 132506252353741) (lf 69826572574767) (lf 3473791))) (node (node (node (lf 112161730035853) (lf 12482797626) (lf 112161730035853) (lf 112161730035853)) (lf 12752044182) (lf 1810525) (lf 141304358887615)) (node (node (lf 10330428900450345598984) (lf 125358687682646) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 1581121) (lf 15772475619) (lf 3424537)) (node (lf 35736342700049) (lf 647245) (lf 136904835915977) (lf 3539287)) (node (lf 102266259734699) (lf 119311307530437) (lf 9372026984762365821102) (lf 17046683655))) (node (node (node (lf 3288473609) (lf 116561118134336) (lf 3288473609) (lf 3288473609)) (lf 1126004373065261210) (lf 15101305037) (lf 17249018097)) (node (node (lf 14698127515) (lf 139653412798566) (lf 14698127515) (lf 14698127515)) (lf 565315) (lf 1044961022799544484) (lf 3408169)) (node (lf 123708011454617) (lf 5167947789) (lf 16040943843) (lf 3539301)) (node (lf 8707709976289488486540) (lf 122610110882003) (lf 8892402629997261095088) (lf 136349643374616)))) (node (node (node (node (lf 78582687194285503361908741) (lf 12885426216) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 35737416622121) (lf 136904298930389) (lf 2056411)) (node (node (lf 46731190542357) (lf 125357748158536) (lf 46731190542357) (lf 46731190542357)) (lf 12684992669) (lf 140202833862815) (lf 3416479)) (node (lf 4228128799) (lf 56630687899719) (lf 1044962122311188646) (lf 3522881)) (node (lf 25841275035683) (lf 1958095) (lf 16175177933) (lf 3424633))) (node (node (node (lf 24740957921293) (lf 109962706092076) (lf 24740957921293) (lf 24740957921293)) (lf 132503030833297) (lf 6376104027) (lf 140754267504860)) (node (node (lf 1252047977422446598) (lf 16643981391) (lf 1252047977422446598) (lf 1252047977422446598)) (lf 12953575599) (lf 123710025179297) (lf 3326223)) (node (lf 1318945) (lf 119310502125765) (lf 66527500738633) (lf 3342667)) (node (lf 89464347826477860678582280) (lf 8265082710607389065360) (lf 110620845065368920025317422) (lf 10469212167))) (node (node (node (lf 9961593105864873607174) (lf 116560715481146) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 12752044182) (lf 53332555767885) (lf 1153061709118423230)) (node (node (lf 972865490711134356) (lf 139652339056726) (lf 972865490711134356) (lf 972865490711134356)) (lf 11806208975238779568176) (lf 13134568226422339960868) (lf 3162395)) (node (lf 87045020344130017658339344) (lf 1695949) (lf 136905372803273) (lf 3318163)) (node (lf 33538393350181) (lf 121510330671253) (lf 13577312605488510992432) (lf 102264782405656))) (node (node (node (lf 10805715085) (lf 126456722931776) (lf 10805715085) (lf 10805715085)) (lf 35738222026797) (lf 14832803997) (lf 17248952513)) (node (lf 14698373275) (lf 55530505183301) (lf 61029808136231) (lf 3522857)) (node (lf 8265006124671624773784) (lf 15906513101) (lf 9224444023324234498218) (lf 3506535)) (node (lf 7449468971) (lf 119311441649815) (lf 2056419) (lf 102265050841116)))) (node (node (node (node (lf 581639) (lf 1695784) (lf 581639) (lf 581639)) (lf 62125695672361) (lf 136903762026649) (lf 17114816699)) (node (node (lf 1253525) (lf 139651399532616) (lf 1253525) (lf 1253525)) (lf 1564735) (lf 8265145767599913156766) (lf 3547567)) (node (lf 4228112407) (lf 127008023060679) (lf 62129454243941) (lf 3211591)) (node (lf 15503581351) (lf 62128917192781) (lf 15906480301) (lf 3539321))) (node (node (node (lf 9887797112474236461060) (lf 117659287601196) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 1080961229026328720) (lf 16846135515) (lf 140753327849660)) (node (node (lf 1302679) (lf 117661971955796) (lf 1302679) (lf 1302679)) (lf 140200686117023) (lf 9445746397716005191888) (lf 3195157)) (node (lf 35736342749209) (lf 119310502125705) (lf 66528037642281) (lf 3342673)) (node (lf 32438747504683) (lf 1745107) (lf 140203907735787) (lf 12885426183))) (node (node (node (lf 1433759) (lf 126456320278586) (lf 1433759) (lf 1433759)) (lf 66524279021593) (lf 12839352759550854397980) (lf 17249067249)) (node (node (lf 1269787) (lf 136354475212896) (lf 1269787) (lf 1269787)) (lf 11806208974138999439392) (lf 130307497681061) (lf 3522845)) (node (lf 123705863954585) (lf 1925327) (lf 1925227) (lf 3473761)) (node (lf 90673421184014633310388236) (lf 990909030104334484) (lf 132507192107241) (lf 10201194520))) (node (node (node (lf 14027071633) (lf 13422362691) (lf 14027071633) (lf 14027071633)) (lf 12953559227) (lf 53332690034775) (lf 141303956119745)) (node (lf 51131384569877) (lf 55531042086981) (lf 13208364209916567142438) (lf 3457327)) (node (lf 2617548835) (lf 15906611405) (lf 62129722662957) (lf 3162479)) (node (lf 11879702699) (lf 999917878962077846) (lf 991333) (lf 10469629980)))) (node (node (node (node (lf 22541666230281) (lf 15301640232) (lf 22541666230281) (lf 22541666230281)) (lf 62126769446953) (lf 136903761928345) (lf 17249034461)) (node (node (lf 1745045) (lf 14362992726) (lf 1745045) (lf 1745045)) (lf 69823350956079) (lf 1843297) (lf 3178765)) (node (lf 10805829783) (lf 1646665) (lf 66528037642343) (lf 3375433)) (node (lf 31338833174537) (lf 62128917192721) (lf 69826572574827) (lf 3359103))) (node (node (node (lf 112711552868493) (lf 131952938975276) (lf 112711552868493) (lf 112711552868493)) (lf 1540260) (lf 14967070875) (lf 210015244632126)) (node (node (lf 18143619768341) (lf 131955623329876) (lf 18143619768341) (lf 18143619768341)) (lf 140200551866527) (lf 9445746397715736690848) (lf 3277079)) (node (lf 53328528777241) (lf 128107668906121) (lf 136904835916005) (lf 3359063)) (node (lf 58827831894059) (lf 1744981) (lf 140203907735727) (lf 15033171975))) (node (node (node (lf 1187857) (lf 12885450816) (lf 1187857) (lf 1187857)) (lf 1414164371881811994) (lf 121510733455517) (lf 141304358969569)) (node (node (lf 1270064576834289691) (lf 136354743648356) (lf 1270064576834289691) (lf 1270064576834289691)) (lf 1153027620231151792) (lf 128108474179749) (lf 3506467)) (node (lf 123705863938193) (lf 5436448837) (lf 1630363545496281130) (lf 3391845)) (node (lf 103915728511141) (lf 188022797295686) (lf 132507057856721) (lf 123155503644696))) (node (node (node (lf 1269909) (lf 16107044931) (lf 1269909) (lf 1269909)) (lf 12685107373) (lf 69825498701855) (lf 3187075)) (node (lf 85837127663781805736280076) (lf 117111747322053) (lf 131407277777063) (lf 3522875)) (node (lf 1351717) (lf 1695823) (lf 16175177963) (lf 3408241)) (node (lf 11745452199) (lf 136903762043093) (lf 206716307046456) (lf 123155772080156))))) (node (node (node (node (node (lf 872488965) (lf 139648446742556) (lf 872488965) (lf 872488965)) (lf 16040583343) (lf 136903762043081) (lf 16712007896)) (node (node (lf 115459056910484) (lf 116561655005256) (lf 115459056910484) (lf 115459056910484)) (lf 106115557073053) (lf 123710025195679) (lf 3326211)) (node (lf 8117414155484147122316) (lf 125358017413317) (lf 131407143297191) (lf 3440961)) (node (lf 15369347237) (lf 1712335) (lf 16175177957) (lf 3539313))) (node (node (node (lf 110511187435657) (lf 102266124582956) (lf 110511187435657) (lf 110511187435657)) (lf 132504104607919) (lf 9150593986187843141784) (lf 17248919741)) (node (node (lf 1237015) (lf 15436734566) (lf 1237015) (lf 1237015)) (lf 12953575611) (lf 1585320401323032608) (lf 3244303)) (node (lf 12819095703) (lf 12101532530700077023240) (lf 57731273269289) (lf 3162443)) (node (lf 89464347826477860678582308) (lf 132506252353737) (lf 69826438324327) (lf 3506559))) (node (node (node (lf 647185) (lf 109963645616186) (lf 647185) (lf 647185)) (lf 1556646) (lf 53332555817045) (lf 140204578824415)) (node (node (lf 10330428900450345582600) (lf 126458199326806) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 35738356260913) (lf 128658297356515) (lf 3473689)) (node (lf 53328528744465) (lf 745551) (lf 136905372803301) (lf 3359067)) (node (lf 128654538801323) (lf 121510599237829) (lf 9372022478413690945710) (lf 85772107743256))) (node (node (node (lf 5435957257) (lf 117660629778496) (lf 5435957257) (lf 5435957257)) (lf 1126003273486385306) (lf 15101304989) (lf 17249018081)) (node (node (lf 120409073885339) (lf 136355548954736) (lf 120409073885339) (lf 120409073885339)) (lf 581699) (lf 1062975421309026468) (lf 3424553)) (node (lf 123708011454609) (lf 7315496973) (lf 16846282987) (lf 3359079)) (node (lf 8707709974640019669132) (lf 119311441748167) (lf 9445818464107209818288) (lf 139648178307096)))) (node (node (node (node (lf 73735) (lf 548904) (lf 73735) (lf 73735)) (lf 62126769446959) (lf 123709622493337) (lf 2056379)) (node (node (lf 46730922074117) (lf 126457259802696) (lf 46730922074117) (lf 46730922074117)) (lf 1548461) (lf 140202699612375) (lf 3449251)) (node (lf 2080595991) (lf 98530627489893313900199942) (lf 1071984270166769830) (lf 3547567)) (node (lf 56627600613411) (lf 1712209) (lf 16175177901) (lf 3449251))) (node (node (node (lf 42333143965709) (lf 11543371820) (lf 42333143965709) (lf 42333143965709)) (lf 132504104607889) (lf 1558297154291458074) (lf 140754267504828)) (node (node (lf 1253527) (lf 16644694136) (lf 1253527) (lf 1253527)) (lf 12953575583) (lf 141302345474265) (lf 3440913)) (node (lf 18144022470681) (lf 128106595147973) (lf 66527500738601) (lf 3178833)) (node (lf 89464347826477860678565896) (lf 8855378520966094717072) (lf 110621361578709332567638062) (lf 327687))) (node (node (node (lf 1302673) (lf 117660227125306) (lf 1302673) (lf 1302673)) (lf 35737953443865) (lf 53332555767837) (lf 1153061708313116862)) (node (node (lf 972861642219094152) (lf 125359358771296) (lf 972861642219094152) (lf 972861642219094152)) (lf 11806208975238779568160) (lf 130307766132963) (lf 3195163)) (node (lf 106113677910173) (lf 1794253) (lf 1080992019110461640) (lf 3375457)) (node (lf 59927477723173) (lf 990910679573217476) (lf 13577312605488510795824) (lf 105563317338136))) (node (node (node (lf 10805715081) (lf 131954281152576) (lf 10805715081) (lf 10805715081)) (lf 35738222026781) (lf 14832738461) (lf 17248821441)) (node (lf 981886983952629915) (lf 55531042054213) (lf 1612349146718330950) (lf 3391789)) (node (lf 8265006124671624773776) (lf 14832738501) (lf 1941613) (lf 3539303)) (node (lf 7449468967) (lf 999917878962176198) (lf 2056403) (lf 105563585773596)))) (node (node (node (node (lf 1122313) (lf 14227767336) (lf 1122313) (lf 1122313)) (lf 35737416605713) (lf 136904298930377) (lf 16846250171)) (node (node (lf 14295441557) (lf 14227767375) (lf 14295441557) (lf 14295441557)) (lf 35738356244527) (lf 9371954918371161129118) (lf 3383707)) (node (lf 6375858207) (lf 117661570236615) (lf 66527500755045) (lf 3227975)) (node (lf 15436464295) (lf 62128917192777) (lf 8855504637150434525356) (lf 3187075))) (node (node (node (lf 9887797121270329483268) (lf 123156845821996) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 1080969475564863632) (lf 14832853147) (lf 2089087)) (node (node (lf 1761431) (lf 123159530176596) (lf 1761431) (lf 1761431)) (lf 12819325103) (lf 8302034753247350751392) (lf 3162391)) (node (lf 53330676293663) (lf 128106595147913) (lf 62129453998121) (lf 3391829)) (node (lf 32438613270563) (lf 14698602707) (lf 132507192090799) (lf 13422362631))) (node (node (node (lf 1695903) (lf 131953878499386) (lf 1695903) (lf 1695903)) (lf 1531963) (lf 123709890978005) (lf 17249067233)) (node (node (lf 32437673631771) (lf 139653010145376) (lf 32437673631771) (lf 32437673631771)) (lf 141300197744829) (lf 125909316706469) (lf 3440927)) (node (lf 123708011454623) (lf 1925339) (lf 7449976939) (lf 3490145)) (node (lf 90673421238059478307651596) (lf 990910679573102740) (lf 141303419363565) (lf 13892780056))) (node (node (node (lf 14027202705) (lf 14227767363) (lf 14027202705) (lf 14027202705)) (lf 12685107373) (lf 69825498701915) (lf 141303419248833)) (node (lf 85835946946058649289785356) (lf 97926090784102505085681668) (lf 131407277777123) (lf 3178801)) (node (lf 2885984291) (lf 14832738445) (lf 62129722466349) (lf 3285391)) (node (lf 11879702695) (lf 999917328870719638) (lf 991317) (lf 13892812828)))) (node (node (node (node (lf 40134926016521) (lf 15435874344) (lf 40134926016521) (lf 40134926016521)) (lf 62126769446929) (lf 9150593986187843240136) (lf 17249034429)) (node (node (lf 10537345173) (lf 15033172047) (lf 10537345173) (lf 10537345173)) (lf 69823350956063) (lf 1585320401457348688) (lf 3195149)) (node (lf 12819112095) (lf 40136939708425) (lf 62129454243913) (lf 3424585)) (node (lf 31339370061861) (lf 101553310987325458780586000) (lf 62129856929839) (lf 3383707))) (node (node (node (lf 112711552966797) (lf 136350985551916) (lf 112711552966797) (lf 112711552966797)) (lf 1540244) (lf 14698569883) (lf 210015244501054)) (node (node (lf 10330320810210796666888) (lf 136353669906516) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 17114325167) (lf 9445746396616225063072) (lf 3326231)) (node (lf 35736342732817) (lf 7969930299079227113608) (lf 128108608659657) (lf 3424599)) (node (lf 58827831861283) (lf 51132995510293) (lf 140203773485287) (lf 15301640199))) (node (node (node (lf 1140957193) (lf 109964048269376) (lf 1140957193) (lf 1140957193)) (lf 1414164371814563866) (lf 14832853149) (lf 141304358969537)) (node (node (lf 10671595675) (lf 139653278580836) (lf 10671595675) (lf 10671595675)) (lf 1153027620231151776) (lf 130307497435301) (lf 3227943)) (node (lf 123708011454621) (lf 6241787981) (lf 16040960235) (lf 3424613)) (node (lf 130304007577765) (lf 188022797295638) (lf 141303419314353) (lf 125354526933016))) (node (node (node (lf 1728661) (lf 16643981379) (lf 1728661) (lf 1728661)) (lf 12685107357) (lf 69825364451415) (lf 3195139)) (node (lf 85837127663781805736230924) (lf 125907840344261) (lf 128108608413863) (lf 3277119)) (node (lf 24741763391523) (lf 663631) (lf 132507057873069) (lf 3441009)) (node (lf 12819226795) (lf 119311441764505) (lf 141303956185305) (lf 125354795368476))))) (node (node (node (node (node (lf 4630585349) (lf 11543085096) (lf 4630585349) (lf 4630585349)) (lf 1450033) (lf 136903762043033) (lf 2089211)) (node (node (lf 1220629) (lf 117661166649416) (lf 1220629) (lf 1220629)) (lf 12953559213) (lf 140202833862871) (lf 3350935)) (node (lf 8117414157133615890572) (lf 125358554316997) (lf 1071984270166999238) (lf 3473729)) (node (lf 15302230181) (lf 1695943) (lf 132507057823949) (lf 3252619))) (node (node (node (lf 13422952585) (lf 105564659515436) (lf 13422952585) (lf 13422952585)) (lf 106114751766673) (lf 9150593986187708924056) (lf 17248788669)) (node (node (lf 47830836387863) (lf 16107044943) (lf 47830836387863) (lf 47830836387863)) (lf 106115691405487) (lf 123710025212121) (lf 3260687)) (node (lf 14966579351) (lf 12101532530700077006856) (lf 62129454227529) (lf 3195211)) (node (lf 89464347790445215167578120) (lf 123709085524113) (lf 69826438324271) (lf 3539327))) (node (node (node (lf 647199) (lf 12482895930) (lf 647199) (lf 647199)) (lf 1556630) (lf 53332555816989) (lf 1153061709118554334)) (node (node (lf 119307817394327) (lf 131955757547606) (lf 119307817394327) (lf 119307817394327)) (lf 35738356260897) (lf 1876069) (lf 3490073)) (node (lf 53330676293657) (lf 876623) (lf 132506789388489) (lf 3178845)) (node (lf 128655344124075) (lf 121510599237781) (lf 1974385) (lf 10200875032))) (node (node (node (lf 5436219409) (lf 123158187999296) (lf 5436219409) (lf 5436219409)) (lf 1126004372998013082) (lf 14832804045) (lf 17249018049)) (node (node (lf 12550660251) (lf 139654083887216) (lf 12550660251) (lf 12550660251)) (lf 1613893) (lf 1062977070777794724) (lf 3457321)) (node (lf 7084274890716363292816) (lf 14027432133) (lf 16040943787) (lf 3424615)) (node (lf 8707709976289488437388) (lf 119311441748119) (lf 9445818464106941382832) (lf 10469310492)))) (node (node (node (node (lf 188423) (lf 13422362664) (lf 188423) (lf 188423)) (lf 35737416605737) (lf 136903762026697) (lf 17114816747)) (node (node (lf 46731190509573) (lf 131954818023496) (lf 46731190509573) (lf 46731190509573)) (lf 1548445) (lf 140202699612319) (lf 3482023)) (node (lf 4228112411) (lf 98531217785703672605851654) (lf 1071983720075411622) (lf 3178821)) (node (lf 56628003282983) (lf 53331750395977) (lf 15906676941) (lf 3473785))) (node (node (node (lf 24740957888517) (lf 13892943916) (lf 24740957888517) (lf 24740957888517)) (lf 864788446912544912) (lf 14967087323) (lf 140754267373756)) (node (node (lf 10671562903) (lf 17046683727) (lf 10671562903) (lf 10671562903)) (lf 17114341567) (lf 141302345474257) (lf 3490065)) (node (lf 35736342749213) (lf 119311039013063) (lf 57731139051561) (lf 3211601)) (node (lf 1400875) (lf 14430150867) (lf 110621361574202983892762670) (lf 11543085063))) (node (node (node (lf 1433745) (lf 123157785346106) (lf 1433745) (lf 1433745)) (lf 66524816023593) (lf 53332555702301) (lf 1148555359906676926)) (node (node (lf 972865490711134344) (lf 126458870415456) (lf 972865490711134344) (lf 972865490711134344)) (lf 11806208975238779502624) (lf 128108474425509) (lf 3277083)) (node (lf 123705863954589) (lf 1925325) (lf 1117020816129425608) (lf 3408225)) (node (lf 90671650296583557193433100) (lf 990910679573217428) (lf 13577312605488242360368) (lf 10201096216))) (node (node (node (lf 11879456905) (lf 136352327729216) (lf 11879456905) (lf 11879456905)) (lf 33539064438813) (lf 8265136760400524181660) (lf 141303956250849)) (node (lf 1286173) (lf 46734143692805) (lf 1612349146718330918) (lf 3522861)) (node (lf 8265006124671624741008) (lf 15906480325) (lf 62129722712109) (lf 3441003)) (node (lf 7449600047) (lf 999917878962176150) (lf 1859795) (lf 10469531676)))) (node (node (node (node (lf 22541666164741) (lf 14362001448) (lf 22541666164741) (lf 22541666164741)) (lf 62126769446957) (lf 123709622395033) (lf 16846119099)) (node (node (lf 1286293) (lf 14228774996) (lf 1286293) (lf 1286293)) (lf 35738356244511) (lf 9371954918370892693662) (lf 3178761)) (node (lf 86441664369572614550798358) (lf 126457663258823) (lf 57731273498697) (lf 3260743)) (node (lf 22542605918217) (lf 53331750363153) (lf 1957999) (lf 3219847))) (node (node (node (lf 95118293082253) (lf 125355869110316) (lf 95118293082253) (lf 95118293082253)) (lf 12684927125) (lf 14967070931) (lf 69826438225983)) (node (node (lf 14429708439) (lf 125358553464916) (lf 14429708439) (lf 14429708439)) (lf 12819325087) (lf 9445746397716005191840) (lf 3211543)) (node (lf 18143888220177) (lf 128107668906181) (lf 66527500509225) (lf 3473749)) (node (lf 58827831877675) (lf 1761491) (lf 140203907735783) (lf 1695751))) (node (node (node (lf 1695919) (lf 136351925076026) (lf 1695919) (lf 1695919)) (lf 34638576050203) (lf 15101305051) (lf 17249067201)) (node (node (lf 50031738724379) (lf 126459138850916) (lf 50031738724379) (lf 50031738724379)) (lf 141300197744801) (lf 130307766132933) (lf 3277089)) (node (lf 123705863938201) (lf 128657491869900) (lf 7315742763) (lf 3514795)) (node (lf 90673421238059478307602444) (lf 1761367) (lf 132507192107217) (lf 116558433779736))) (node (node (node (lf 7674638256168252833928) (lf 15033172035) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 12685107357) (lf 69825498701911) (lf 9482770504547611443392)) (node (lf 85837127537679366701088780) (lf 97926681079912863791333380) (lf 128108608643271) (lf 3359035)) (node (lf 2886000675) (lf 15906480269) (lf 59930162339885) (lf 3309935)) (node (lf 12819243183) (lf 123709622509781) (lf 827477) (lf 116558702215196)))) (node (node (node (node (lf 40134926082057) (lf 16107044904) (lf 40134926082057) (lf 40134926082057)) (lf 91882494582086001678942224) (lf 8265118743802991411352) (lf 16846266557)) (node (node (lf 117108525703317) (lf 15034081376) (lf 117108525703317) (lf 117108525703317)) (lf 69823216705583) (lf 12986944728738600452128) (lf 3244301)) (node (lf 14966595743) (lf 44535120437257) (lf 62129454243881) (lf 3457353)) (node (lf 26940786647049) (lf 101553901283135817486237712) (lf 69826572574823) (lf 3408255))) (node (node (node (lf 94568470151309) (lf 139649520484396) (lf 94568470151309) (lf 94568470151309)) (lf 1343636) (lf 16846119067) (lf 1720444884026638398)) (node (node (lf 10330428900450345598996) (lf 139652204838996) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 17114325151) (lf 15504023779) (lf 3375385)) (node (lf 53328528777233) (lf 8560226109437932765320) (lf 136905372803303) (lf 3473751)) (node (lf 129205167038635) (lf 1531274456545656852) (lf 140203773485231) (lf 16107044871))) (node (node (node (lf 5435957261) (lf 12885549120) (lf 5435957261) (lf 5435957261)) (lf 105016045559979) (lf 15101305045) (lf 141304358904033)) (node (node (lf 102815008792731) (lf 131956831289446) (lf 102815008792731) (lf 102815008792731)) (lf 1153027620231053472) (lf 1062977070778040516) (lf 3309863)) (node (lf 106113677861009) (lf 7315529805) (lf 15906726115) (lf 3457381)) (node (lf 130303739076749) (lf 188022327394326) (lf 9445818464107210014928) (lf 126454038577176))) (node (node (node (lf 1269911) (lf 17046683715) (lf 1269911) (lf 1269911)) (lf 12953559213) (lf 69825364418591) (lf 3227907)) (node (lf 103914654638229) (lf 125908377215173) (lf 131407143526599) (lf 3350935)) (node (lf 24741763391493) (lf 647239) (lf 15906726117) (lf 3457393)) (node (lf 16040452267) (lf 123709622509769) (lf 140754200363224) (lf 126454307012636))))) (node (node (node (node (node (lf 4630618117) (lf 12482723880) (lf 4630618117) (lf 4630618117)) (lf 35737416622125) (lf 123709622493385) (lf 2056427)) (node (node (lf 15944596496389) (lf 123158724870216) (lf 15944596496389) (lf 15944596496389)) (lf 12953559197) (lf 123710025162911) (lf 3391749)) (node (lf 1302559) (lf 1630279) (lf 1071984270166999206) (lf 3506497)) (node (lf 1368103) (lf 1827023) (lf 132507057823917) (lf 3375481))) (node (node (node (lf 1155085) (lf 11543273516) (lf 1155085) (lf 1155085)) (lf 132504104607917) (lf 1794139) (lf 15906611389)) (node (node (lf 1252017190694215686) (lf 16107823216) (lf 1252017190694215686) (lf 1252017190694215686)) (lf 106115691405471) (lf 123710025212113) (lf 3293455)) (node (lf 14966841503) (lf 114912455614661) (lf 62129454227497) (lf 3244363)) (node (lf 89464347826474012186542088) (lf 132506252353681) (lf 69826438291503) (lf 10200743943))) (node (node (node (lf 647215) (lf 13893058618) (lf 647215) (lf 647215)) (lf 1360022) (lf 51133398294557) (lf 1153061709118554302)) (node (node (lf 720660063086346376) (lf 136353804124246) (lf 720660063086346376) (lf 720660063086346376)) (lf 96716463925156082222497824) (lf 59930162274341) (lf 3522841)) (node (lf 53330676293649) (lf 12175328519692063703106) (lf 136904835899593) (lf 3195229)) (node (lf 1417261) (lf 119311307415701) (lf 13577312605488510992464) (lf 94568200896536))) (node (node (node (lf 82209907429036952849055752) (lf 125357211287616) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 1548349) (lf 121510330736797) (lf 17248952545)) (node (node (lf 14698143899) (lf 139654620758136) (lf 14698143899) (lf 14698143899)) (lf 46734412161093) (lf 1892455) (lf 3506473)) (node (lf 8264866511433774596240) (lf 14832771277) (lf 15772442795) (lf 3457383)) (node (lf 7449485359) (lf 122610110881943) (lf 9445818463007429755056) (lf 94568469331996)))) (node (node (node (node (lf 319495) (lf 647208) (lf 319495) (lf 319495)) (lf 26941055115281) (lf 119311307448473) (lf 17114816731)) (node (node (lf 1243039678521843716) (lf 136352864600136) (lf 1243039678521843716) (lf 1243039678521843716)) (lf 12684992669) (lf 140202699579551) (lf 3514795)) (node (lf 6375596059) (lf 98531217821735768159698950) (lf 1908841) (lf 3227973)) (node (lf 10847144907794593103878) (lf 44535388905489) (lf 15906676909) (lf 3506553))) (node (node (node (lf 42334217805837) (lf 116559775957036) (lf 42334217805837) (lf 42334217805837)) (lf 1080969475564880044) (lf 14832853203) (lf 137454792966332)) (node (node (lf 14429659287) (lf 17047347326) (lf 14429659287) (lf 14429659287)) (lf 140200686117039) (lf 141302345474209) (lf 3178773)) (node (lf 53328528793629) (lf 128107668906183) (lf 66528037642313) (lf 3244369)) (node (lf 25841543503907) (lf 14698586323) (lf 132507192090855) (lf 12482723847))) (node (node (node (lf 1695889) (lf 125356808634426) (lf 1695889) (lf 1695889)) (lf 66524816023577) (lf 51132995575837) (lf 17249067257)) (node (node (lf 972865490711117960) (lf 131956428636256) (lf 972865490711117960) (lf 972865490711117960)) (lf 11806208975238511067168) (lf 130307497681093) (lf 3391773)) (node (lf 106113677910169) (lf 1794255) (lf 1117024664621449416) (lf 3440993)) (node (lf 90673421238059478307651620) (lf 972894631594852500) (lf 13577312604388730732592) (lf 109961363914776))) (node (node (node (lf 11879587985) (lf 139650862661696) (lf 11879587985) (lf 11879587985)) (lf 35738221912093) (lf 1826911) (lf 141303956250817)) (node (lf 33537319477269) (lf 55530236715013) (lf 1612345848116068390) (lf 3359023)) (node (lf 8265006124671490523280) (lf 13758931085) (lf 59930565189677) (lf 3539307)) (node (lf 91277957943850287122169894) (lf 972895731106496662) (lf 16779067602) (lf 109961632350236)))) (node (node (node (node (lf 40134925950981) (lf 15033172008) (lf 40134925950981) (lf 40134925950981)) (lf 35737416572945) (lf 136904298930329) (lf 17249034477)) (node (node (lf 14295474325) (lf 14362001487) (lf 14295474325) (lf 14295474325)) (lf 69823350956091) (lf 9371950412022486253726) (lf 3326217)) (node (lf 10805829787) (lf 126458200178887) (lf 57731273498665) (lf 3342663)) (node (lf 26940786663433) (lf 62127843385361) (lf 62129856929895) (lf 3416479))) (node (node (node (lf 112710479126669) (lf 126455380754476) (lf 112710479126669) (lf 112710479126669)) (lf 12617810068) (lf 16846151899) (lf 210015244632158)) (node (node (lf 1253401) (lf 126458065109076) (lf 1253401) (lf 1253401)) (lf 17114325179) (lf 9445746397716005126304) (lf 3227927)) (node (lf 35736342732825) (lf 119310502109321) (lf 132506789404901) (lf 3539285)) (node (lf 32438747488291) (lf 1794259) (lf 132507192058031) (lf 14227767303))) (node (node (node (lf 113261375897744) (lf 139650460008506) (lf 113261375897744) (lf 113261375897744)) (lf 1414164371881812010) (lf 14832853205) (lf 141304358969585)) (node (node (lf 1270064574955225115) (lf 131956697071716) (lf 1270064574955225115) (lf 1270064574955225115)) (lf 869299194305052832) (lf 130307766132901) (lf 3359011)) (node (lf 106113677893777) (lf 1679437) (lf 7449960491) (lf 3539297)) (node (lf 130303739125925) (lf 52232641372183) (lf 132507192074417) (lf 117657945423896))) (node (node (node (lf 1237141) (lf 15301640259) (lf 1237141) (lf 1237141)) (lf 1548475) (lf 53332690001951) (lf 3162371)) (node (lf 85837127663781805736280084) (lf 97926681115943859833552900) (lf 128108608643239) (lf 3391803)) (node (lf 1306066984232058915) (lf 8707854109071898083468) (lf 132507057873125) (lf 3375473)) (node (lf 16040468655) (lf 119311441764553) (lf 2039929) (lf 117658213859356)))) (node (node (node (node (lf 79791760533807327459983364) (lf 16643981352) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 106114751783085) (lf 9150593986187843240088) (lf 16846135485)) (node (node (lf 14295441557) (lf 15301640271) (lf 14295441557) (lf 14295441557)) (lf 69823216705567) (lf 1585320401457348640) (lf 3162383)) (node (lf 12819095707) (lf 12101532530700077023300) (lf 66527500755017) (lf 3490121)) (node (lf 57727112224777) (lf 132505178579145) (lf 62129856897071) (lf 3441023))) (node (node (node (lf 112161729937549) (lf 105565599039546) (lf 112161729937549) (lf 112161729937549)) (lf 12617810068) (lf 9224371956933029675162) (lf 141304358985967)) (node (node (lf 10330428896601853558792) (lf 123159664394326) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 9371810785588751483038) (lf 15772459235) (lf 3408153)) (node (lf 53330676293661) (lf 8560262142083443769480) (lf 132506789404873) (lf 3490135)) (node (lf 129205167055019) (lf 121510599237843) (lf 8855513644349823500462) (lf 16643981319))) (node (node (node (lf 2214731785) (lf 13893107776) (lf 2214731785) (lf 2214731785)) (lf 1126004373065261226) (lf 123709890928797) (lf 141304358904001)) (node (node (lf 12550643867) (lf 136354877866086) (lf 12550643867) (lf 12550643867)) (lf 1153027620096835744) (lf 1062977070778040484) (lf 3375401)) (node (lf 123705863905425) (lf 5436448781) (lf 15906726059) (lf 3506533)) (node (lf 8707709976289488486564) (lf 1540282755446259734) (lf 9445818464107210014896) (lf 131951596797976))) (node (node (node (lf 1728663) (lf 13422420040) (lf 1728663) (lf 1728663)) (lf 12953559197) (lf 123710025195735) (lf 3252619)) (node (lf 8117414157133615939732) (lf 125908377247941) (lf 131407143526567) (lf 3375425)) (node (lf 55528357437477) (lf 778319) (lf 130307900350637) (lf 3482023)) (node (lf 12819226791) (lf 136904298930391) (lf 17181909224) (lf 131951865233436))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x127a474c2fd0795 0x128a475c44508e2 0xd52476c391089a 0x15a477c45b08d6) (w 0x1bca0a6c159029a 0x98a0acc69f0f26 0xa0431546f381c6 0x19f43c2872691e3)) (q (w 0x8fa479c001068e 0x11841aa48f5810a 0x1e5c39948f788aa 0x203247dc70111f3) (w 0xd5247ec88b0a42 0x1c2247fc45708ca 0x1dfc3ae49018d22 0x433f867c8ebb))) (q (q (w 0x3ec019869d0cfb 0x19ec3ca86a08cff 0x34c481c0010092 0x241607d80f7005a) (w 0x1e24483c78b0e05 0x8f2485c2cb1213 0x17cc447490d830a 0x2cc055841d0c02)) (q (w 0x243e4418193048e 0x64c488c077048d 0x24563cd87629227 0x180248bc0ab048d) (w 0x1e5c38049198822 0x24760e281e09237 0x137a48fc0850475 0x1aa2490c5870306)))) (q (q (q (w 0x1c5c354c0490d0a 0x2496050823e9247 0x8434f87930d29 0x57c02b46958092) (w 0x24a61d883cc924f 0xeb41f5492b8126 0x24be3cd86fe925b 0x17ba498c56b0c55)) (q (w 0x16341aa4933875e 0x24de17f84dc926b 0x1e7c49cc78b0e75 0x18dc49ec3db1277) (w 0x221c04184750146 0xfe420483c7110a 0xbfc1aa843d0c06 0x17ac2f4888109ba))) (q (q (w 0x25061008242927f 0x24fc2e985c10406 0x165431f85631122 0x24dc1aa463f9102) (w 0xfe4301493f8c2e 0x18fc28283131287 0x18fe2f485ff1102 0xb1c47dc8fb0779)) (q (w 0x1fbc0a2824b0896 0x25410c82690f9e 0xb9440688290122 0x137404282970306) (w 0x221c42d884309be 0x185c44688910476 0x186c33186650c16 0x18fc44186610c9e))))) (q (q (q (q (w 0x203231fc5e90bfe 0x2516330888d0a4e 0x251e26f86230471 0xfb24a4c4690c5d) (w 0x182449f494b875a 0x1e9249fc5e90c0e 0x26411f494d8d22 0x1a2c3c485f8929f)) (q (w 0x254e09b82d092a3 0xec42f74955841a 0x256623a849e92af 0x20a24adc78b0f11) (w 0xb940f084c90ae2 0x5e41b781f503f6 0x8e41aa82bf0796 0x182430586170c32))) (q (q (w 0x90c2f7861b0c0e 0xfac05a84fb09ea 0x11bc23a888507da 0x19942fa88831102) (w 0x193c4488661111a 0x180c4a28663110e 0x17ba27ac5f1111e 0x210c27b89458c16)) (q (w 0x18ec14882970486 0x1984301854b09ea 0x199442d864f1122 0x1e6444485f1111e) (w 0x1a243ac86ff0d26 0x28c12244f58e02 0x18ec1ed895d8522 0x13d41fc888508ea)))) (q (q (q (w 0x1bfc34987390f32 0x193c44885f51106 0x17c44478663110e 0x1f412244f59112) (w 0x182c4b0c26112bf 0xa4414b884312c7 0x13d416882cf04ce 0x223440682190496)) (q (w 0x51432788910cc2 0x199442d8663110e 0x13d644485f1111e 0x25963b2878b0f3d) (w 0xf341e784650605 0x25a6208809f12cf 0x220c4b484f50f9d 0x22242f8888f0bea))) (q (q (w 0x25a612582ce89eb 0x13d24b5c79b0f31 0x22242fa88830762 0x25b603d823a89eb) (w 0x1fbc10a813f0599 0x99c145828d1052 0x1984446896f92da 0x18ec3cc86930dfe)) (q (w 0xec4441497188ea 0x25c64b8888f0be6 0x25ce04180d104b1 0x8ec13382771086) (w 0xf6c04f80a312eb 0x221444785f31106 0xf34312823a92ef 0x25ee208809f12f3)))))) (q (q (q (q (q (w 0x25f6225813f093d 0x28c4ba809b0fde 0x25dc4bd888307b6 0x1bdc3cc86930e96) (w 0x1a2c39d879d0d12 0x25c423a863b0f3e 0x2bc1f746f7910a 0x1e6434986ff12de)) (q (w 0xc54445859d0c72 0x101444686030a72 0x1bdc27a88810cc2 0xeb41fd897892df) (w 0x223c2f98883013e 0x24a237bc6f712de 0x220c04f845d0816 0x25be331888f0be6))) (q (q (w 0x27c4b8c2810475 0x223c2f9888312eb 0x254438149778cca 0x99c4bcc2c912a3) (w 0x14c410c823b12f7 0x27c4bfc80d049a 0x223c44685f31106 0x1bdc448864f0ca2)) (q (w 0x25dc42d896f110e 0x25be05582448def 0x1bde37b89778522 0x18ea3b2c78b0ec9) (w 0x1e62384c709129a 0x18e4167892f925e 0x222c406859d0432 0x1e4130494d8a72)))) (q (q (q (w 0x182c13b89609303 0xa4414b88431307 0x98c0ff81c2930b 0x1e425f8247048a) (w 0x25b40c185ef00ee 0x182c13b823b0472 0x26264978638930f 0x8544c5c59d059a)) (q (w 0xa2c25e88291116 0x223411c894704ce 0x198c44381450cc2 0x13d44c286f70f9e) (w 0xed431f85ee931b 0x11d44458885097a 0x1e6431c863b0b3a 0x9a416486ff0d26))) (q (q (w 0x2034414824b0432 0x261c421898d0306 0x198444684f5130a 0x1bdc3e78663110e) (w 0x2034125894c8c7f 0x18fc4468887028a 0x1bdc3e786610cc6 0xb3a31fc4f5130a)) (q (w 0x20343ccc21912a2 0x1bdc3e7824f130a 0x253631f888f0a1e 0x4dc3f780a112fd) (w 0x261437b87cf129a 0x18fc44785f31106 0x25fe0c18238929b 0xb2c10682671052))))) (q (q (q (q (w 0x1e243458703059e 0x221c40681450bf2 0x143c4a6888d0cce 0x223c12784f5130a) (w 0x253637b87cf0c7e 0x17ba4c2c0990479 0x18944c3c3d109a6 0x261404c83b10476)) (q (w 0x17cc441894d127e 0x220427a863f111e 0xb4410a882889eb 0x242431fc2670516) (w 0x264298823b0bf2 0x17cc1278883101a 0x221c447888d028a 0x2244329864f0ca2))) (q (q (w 0x13d637b87cf09ea 0x220c37bc0990475 0x1994140888f0be6 0x1dda27ac4f510b6) (w 0xeb41f7493f92d6 0x26363cb874c929b 0xf3a4c7c4110c05 0x1d4a4c8c5fb09b2)) (q (w 0x265638389938eaa 0x14e42ff4997893e 0xf4430f85ee9333 0x6142ff84d9099a) (w 0x1bdc0e3823d09ea 0x17fa4cdc0990762 0x266c414499d8a86 0x18aa4cdc6f70516)))) (q (q (q (w 0x11a4316499f8c0a 0x268e2a185fc9343 0x1c924d2c45f0799 0x1241a386a10f2a) (w 0x26a63cd8776934f 0x8e24d5c3f90c01 0x13d430049ad89ae 0x13d44d6862a935f)) (q (w 0x26c644185f51112 0x18dc4d9c96b0e95 0xfcc237849f136b 0x23dc443841d0272) (w 0x18c43f787cf0882 0x167403b80950122 0x181c11c889109ae 0x13d444089b10c0a))) (q (q (w 0x220c2fa888912da 0x222c2a1888d0476 0x22044cc85ff062a 0x220c2fa888909ea) (w 0x13724b6c9af1336 0x1ec2f749af86d6 0x8f24dbc23d1363 0x132c4db49b98122)) (q (w 0x13d42ff89b789ae 0x266c44185f51112 0x9140ff890e9377 0x22244cc80ab048e) (w 0x26ec31488f70bea 0x22044cd888309ea 0x1c343c986b2921f 0x34c01682f50152))))))) (q (q (q (q (q (q (w 0x3ec1de80bd11da 0x1ccc360875301ee 0x1a24345868f0d9e 0x18fc38087030e0e) (w 0x1074044824b07aa 0x23dc443890f0f9e 0x99c44088710f66 0xa0442d828b1052)) (q (w 0x9dc421828d0fde 0x150c446880d12da 0x11042fa88890bfe 0x220c27a89bb0c52) (w 0x7fc0c9463f9336 0x91c359c2450d13 0x12fc2f7807f0f67 0x18fc09b87ce90e3))) (q (q (w 0xa0442d8871121e 0x26644b6828d0fde 0x220c27a85f51112 0x105c443463f9336) (w 0x21c609b813f0f9e 0x262a487c92f0599 0x181444889bb852e 0x2034446820d0c7e)) (q (w 0x26642ff888b0a86 0x99c2fa888909ea 0x9dc421828b1052 0x216c14687ef10e2) (w 0x266c441896d0502 0x21c629c85fc8c7f 0x18fe27a863f0c01 0xb2249ac57d1269)))) (q (q (q (w 0x194c432496d9312 0x1d6e3c5875a9313 0x15a4cdc3b10105 0x103c45d49bd912a) (w 0x246c36749bf8832 0x270613e82389237 0x18aa4e1c5470c05 0x263439949c58b1e)) (q (w 0x24411d47338946 0x271e04c899a931b 0x1c04375c7970dd5 0x1ad43ca86ca9393) (w 0x272e20c89c28d97 0x18ac318860711fd 0x273e345874e939b 0x18aa4e8c4190c05))) (q (q (w 0x1e5c3ac49d38b16 0x1b4634886d08eb3 0x7d44eac11b00ad 0xa9e153805693af) (w 0x19324ecc2ad0c8d 0xec41e745038a06 0x277648482d093b7 0x9924efc31107dd)) (q (w 0x1a343c642658c22 0x1c563b9871493c3 0x18a24f1c5b50c8d 0xa2c11c49e58c0a) (w 0xdb41b5862893cf 0x27ae15e824493d3 0x27b62b584410c51 0x137a367c7970d9d))))) (q (q (q (q (w 0x13724f7c1830b1e 0x193c2fe49f1897a 0x1d8e4d4876293e7 0xac615782b100ad) (w 0x181c4d4c60906a9 0x27de15b824493eb 0x18ea4fcc27b0c59 0xa9415349fb88ea)) (q (w 0xd1c3428728854b 0xeb41e642a78d76 0x1214324468588d2 0x160c43549fd8ca6) (w 0x193c31649ff90ce 0x280e13982609403 0xfca392c725068d 0x19544cf4a058622))) (q (q (w 0x28262f4862e940f 0x982505c2fd09b9 0x22ca06ec0dd056a 0xc7a506c8b90cce) (w 0x124a507c32100c6 0xb3a508c1210872 0x178202fc06100be 0x5ba509c3830712)) (q (w 0x26a20b4c1690096 0x18c431685790b12 0x80c0fe825e82df 0x173a4d4c55b0b82) (w 0x18f250ac21b0732 0xd1a50bc59d08ea 0x15a33cc6790e46 0xd5250cc06f03ee)))) (q (q (q (w 0x28762bc8a1b8b12 0x287e115822300ad 0xf2a510c2810c59 0x18144f14a2385f2) (w 0x14142f4864693c7 0x12fc26e4a25855a 0xebc1e54a278aee 0x16bc26085049453)) (q (w 0x28b62bc85dc9457 0xbec1aa4a2f8b62 0xd52518c60909ba 0x1382519c60905fe) (w 0x138625e82fd0a76 0x17e251ac281140d 0xbf43f78a378a6a 0x1fd42f887fb0fca))) (q (q (w 0x181c2f74a398be6 0x26451c83d111fe 0x17cc3fa87f30762 0x28e62f887fb097a) (w 0xf4251dc3af07a1 0x14842fc4a3d8132 0x28e651c87fd0fca 0xa8435287730df5)) (q (w 0xa8c13042a18092 0x28fe3cd87388df7 0x1a6251dc4571475 0xd1c01887230f26) (w 0x17fa391c3910732 0x290e2a18a418cde 0x5bc315836b13e9 0x18ac30388f6948b)))))) (q (q (q (q (q (w 0x11543164a478c62 0xa0452389350c12 0x14cc1c983229493 0x249e0a889269497) (w 0xb1c526c9070d81 0x28c14880bd149f 0x18a2528c2470486 0x23de2f484bf11ee)) (q (w 0x1e3c529c7550d89 0x295e2fc80bd14ab 0x6aa52cc2690591 0x112c4694a5b82fa) (w 0x297e10085c094bb 0x298614286650c61 0x30a531c4170c01 0x151c2fe4a65803a))) (q (q (w 0x29a617283bc94cf 0x1802535c13914c9 0xa1c3184a6d880a 0xbac1de48ef91de) (w 0x2f2538c44b14df 0x198452f4a73828a 0x17a42ff85050a12 0x298252fc6070c0a)) (q (w 0xa344014a758b22 0x1b943bf86c294ef 0x740d580c314f3 0x51453dc2190496) (w 0x29fe09b82ca94fb 0x29fa393c727068d 0x2cc1234a7f84d6 0x2a0e22083bc9503)))) (q (q (q (w 0x2082542c2811319 0xe4c2514a878496 0x2a2e483871a9513 0xe4c0a28325059e) (w 0x17fc30d823a951b 0x241e48386e2951f 0x234a548c1ab059e 0x29f44694a938cc6)) (q (w 0x8ec5238179010a 0x291e30288af0472 0x1b140d4868f0dcd 0x22452880c3030e) (w 0x99c1468803026e 0x143c2c6801d148e 0x150c47288210432 0x236c45789f50bfe))) (q (q (w 0x128a362c6050bea 0x112c1688a47932a 0x99c1468803027e 0x105c4698393131a) (w 0x86430086c50fc6 0x17fc2a188e51042 0x1b1630285f511b6 0x1c1c1ee895d0599)) (q (w 0x1d4c349868f0e72 0x4fc22584a30e96 0x2634133828d1006 0x234c46483930612) (w 0x92c3f18417080a 0x238441082190d8a 0x18042a188e50a72 0x18142fa88db0bfe))))) (q (q (q (q (w 0x49c11882d88d1f 0xfcc249804b00a2 0x263420e818300ee 0xa0452482390476) (w 0xc54300868f10de 0x17ac2ff85390a86 0xc641dc88af0c12 0x1a3e30285f511b6)) (q (w 0x239a349c08914d5 0x181434786c58be6 0x1ce629b84de8d1f 0x1f8a3a9c183047d) (w 0x8ec4c6808514fa 0x1e2c3714a498a66 0x2a5648381aa94fb 0x8e441081791491))) (q (q (w 0x198c43788e511a6 0x17cc47386650cc2 0x1a3e347861b0c0a 0x1b12524c0770475) (w 0x163417d84dd0a8e 0x224445789f50bd2 0x236a347c6050d1e 0x18143478a978bea)) (q (w 0x2a660c389108d1f 0x247254dc6650bfd 0x7fc1224a9d809a 0x2a7e03b8913048e) (w 0x2a8e2ff8aa18a82 0x4fc4eec9dd0bf1 0xa440c38242954b 0x8ec5508602954f)))) (q (q (q (w 0x1b92554c4031543 0x151c54b4aab8d1a 0x2abe2098600955b 0xa34558c0950475) (w 0x27864f086e49567 0x2ad625d83650795 0x2ad255bc5eb0816 0xdb44e64ab58bd6)) (q (w 0x41255cc28d07a2 0xdd455dc10100f2 0x200c43788ef050e 0x4a44578139028a) (w 0x12dc0938496850f 0x182430e836905b6 0x23fc0948ab507ea 0x27d434788bd0c0e))) (q (q (w 0x27321bac605115e 0xa1c46983750502 0x27d434788bd11fe 0xa1e3028607115e) (w 0xa341bac0a10475 0x21bc09b880311df 0x181434788bd050e 0x17ac04e8ab8850f)) (q (w 0x181c47f82870fc6 0x22bc4fa868f117a 0x27c11d409d8c0a 0x4fc4ba886e956b) (w 0x2adc469809d1006 0x27d409482870fc6 0x181c34788bd11fe 0x236a04ec605115e)))))))) (q (q (q (q (q (q (q (w 0xbfc47382878be2 0x27c1e683d10822 0x22f447f89f50bd6 0x181445786070d1e) (w 0x2ade18484ea92eb 0xf4455cc23509c5 0x2af62c682ff139a 0x23fc4fa85eb0bd2)) (q (w 0x22bc303868f117a 0x2afe30282870c0a 0x2b0612782151549 0x14b446d858d126d) (w 0x17f420688911042 0x22bc4fa85e90a1e 0x2afc473868f117a 0x29e40d549378c0a))) (q (q (w 0x8341258a6b02fe 0xa2c4378803107a 0x2b0e00e8281051a 0x22445618ab911b5) (w 0xf2c1e8840d010a 0x181c47f85eb0bd2 0x2afc47389750fc6 0x1a3c45e89cd126e)) (q (w 0x30255cc605115e 0x1c0c36182c712ba 0x1b8c372868b0d1a 0x834125817f0356) (w 0xa04145886f107a 0xbfc44888db003a 0x27341338ab905f2 0x1a3c45e88af13ea)))) (q (q (q (w 0x18144ba87e3013a 0x26445e409d926e 0xf44345c6050d1e 0x27d42f5809d06da) (w 0x181c34788bd11fe 0x12204ec605115e 0x274410468d8d42 0x1024300409d8c0a)) (q (w 0x85412789dc8d43 0x1a4634886c68dc7 0x1a84363c5f111cd 0x1a3c45e809d11a6) (w 0x2641e6409d8c0a 0x27455e88da8dcb 0x23fc4fa85eb0bd2 0x22bc303868f117a))) (q (q (w 0xbfc51e409d8c0a 0x22f447f89f50bd6 0x181445786070d1e 0x1b063c586c091ff) (w 0x15a0acc1590091 0x13ba10fc225043e 0xffc30049378612 0x273623783f292eb)) (q (w 0x2ae600e83930649 0x128a55ec187048d 0x8344ee4abf8e9e 0x9140ff89d49587) (w 0xe5419149d5848e 0x2b1e22b843e958b 0x2b261d683f70799 0xb42565c56b0c5d))))) (q (q (q (q (w 0x2b3e0608acd949a 0x8fa568c1190489 0x1ca41a34ad384e6 0xf4c1d68422868f) (w 0xecc249472987a2 0x1cea56ac3ef07e2 0x28fc38c473b939e 0xc244e7c31f07b2)) (q (w 0x16d42824ad78a36 0x2b6e15b864695b3 0xf7256ec0a307b9 0x1dea56fc0a3060e) (w 0x1c3a3c4c7890f16 0x19dc000470f8f0a 0x11c41ec46778f26 0x2b8e2b281c295c3))) (q (q (w 0x2b9625e84bf0b85 0x2b9e051846f07d9 0x191256cc4bd15b1 0x151426e4ae98b6a) (w 0x2bb625e850495d7 0x15a577c3930b9d 0x206a578c2bb057a 0x23f647e85350a3e)) (q (w 0x2bce15582a900ad 0xcfa57ac5950c71 0x11d4425433f8026 0x1a9257bc84d10ae) (w 0x19e438646a58ee6 0xe1c1c184b88ee7 0x2bee2ca85cc95f3 0x139257ec5bb0c8d)))) (q (q (q (w 0xdc42f14aff8b0e 0x16c4323436786ce 0x184c0de825e9603 0xdc41b981e09607) (w 0x10c4216864883c3 0x2c1e05a8244960b 0x1e1a584c46f07d5 0x184c12f4b0b92d6)) (q (w 0x8a41108056961b 0xe8c1fe84b08443 0x140c1244229890a 0x2c3e05982448a07) (w 0x1bd24ebc06f13ad 0x1c2c37c46f58f36 0x1932588c2590df3 0x14c446b4b1388de))) (q (q (w 0x19ec0004b158a56 0x2c5e308864c8cf7 0x1412352c6a50091 0x16742764b198622) (w 0x28461c38a109637 0x170a571c1fd15c5 0xe1c24a45c38712 0x12461c38490892b)) (q (w 0x170224bc387092d 0xe1c24945c18712 0x16fe1c485be8927 0xeaa1d4c3830751) (w 0xe2450c43ab8706 0x2c5e15b8b169433 0x2a2572c38915c9 0xdec1cd40a9801a)))))) (q (q (q (q (q (w 0xc2e008830a8737 0xc3a186c0110619 0x2c00f430f8022 0x860058020803f) (w 0xbda179c2e105e5 0xe042d642f785c2 0x16a61c085a88b5b 0xe7217ac2e105e9)) (q (w 0xe042d5439d86f6 0x29e00680a68b57 0x28ba007c00f031d 0xebc563418f8ca2) (w 0x1a560058694945f 0x2b024d4c3891351 0xdec3914ac184de 0x29ee2998a7a8e47))) (q (q (w 0x1702482c26d1209 0x174e320855b0ba6 0x2341c6830001 0x1a1c00440018d02) (w 0x1a0635180488013 0x122343c69f0091 0x1ab403340498d4e 0x19e35580668d3f)) (q (w 0x5da08ac6d30229 0x1b640bb46a38dae 0x1a9e37881ee82ef 0x10aa0f7c6ef03dd) (w 0x1dbc2ac442b8e86 0x15663b685588d57 0x7ba351c79b0d45 0x1e6c21541ef8f36)))) (q (q (q (w 0x1ab63bf871c8857 0x1df2369c77f0ecd 0x1dfc35346d78efe 0x1b663aa871e8d4f) (w 0x1a7a377c7550e7d 0x1e5c004469f8eaa 0x1bc63c5871a8013 0x1ba2376c70b0dd9)) (q (w 0x1e4c36446e98e16 0x1c2e3c987708d93 0x1a6a343c7930d0d 0x1e54358469b8f2a) (w 0x1c6e3ca87468d63 0x1c9233dc7950cf5 0x1e14389471d8f2a 0x1ade3c286b68e27))) (q (q (w 0x236dc7850db5 0x1d2402440018e92 0x1a5e37e86968093 0x1a0a35dc6fd0d75) (w 0xb8c18546838dfa 0xc36171830c8617 0xc2a171c2e3061d 0xdf4186430b86fa)) (q (w 0xb8e1be82e2861b 0xc4a187c3850629 0xe1418b4313870a 0xc5e10185d2862b) (w 0x98a2e9c609145d 0x97a37ec61501d2 0x98238fc2b70c22 0xf42392c61501d2))))) (q (q (q (q (w 0x9921b6c37106da 0x12fc2f74265856e 0x1d0e30a843e8e7f 0x1d1e2dd84c10ad1) (w 0x205a3a4c5eb0799 0x6123aac8cb0a56 0x5fc0d5476789ae 0xa41ca869e8edb)) (q (w 0x1dbe02582308d3f 0x1dc6330853d0bf9 0x1df6135826f1045 0x1df43f382690fd1) (w 0x1dfe10a85ce8efb 0x1e162e78a7d0ef5 0x2afa3c5c2110b9d 0x1e561c987938d82))) (q (q (w 0x21923cbc1b11205 0x19223cdc6650cc6 0x22517c29108de 0xb4176801702fa) (w 0x16441aa4009811a 0x18b431886070c12 0x23600e8a4a802f 0x1a4a525c4030fdd)) (q (w 0x1e5609c844b0f2a 0x23d252cc20d14b1 0x86416748f582f2 0x29644198839028a) (w 0xc941dd84a2957f 0x74299839314ca 0x2b1e2f683ea8777 0xeea58ec3110a0a)))) (q (q (q (w 0x14f42ff4b1f828a 0xeea591c6611643 0x269a1ddc6f11326 0x1ab41904b258722) (w 0xa3c5584b278d86 0x2c9e59380c29653 0x155c02487750b51 0x7a631c825b03d2)) (q (w 0x7410c85331519 0x16a620185fc84b7 0xd52546c847002d 0x16442c08b2b90be) (w 0x2cb631686090c62 0x2cb416f81db13cd 0x1c82597c28b0c62 0x21ba598c1ab0dd2))) (q (q (w 0xd52599c6650c9e 0x2cd631686091142 0x2cde4168a1b1071 0x2ce6107802903a9) (w 0x1a8a59dc44b093d 0x14cc0d54b3d8366 0x50c0614b3f803a 0x11e44d34b418032)) (q (w 0x22ac00b4b4388e6 0x2d1e2c58630968b 0x11245a14b49850a 0x2d362018a669697) (w 0xc325a7c6f10ef5 0x1f6a389c6810e26 0x167431c4b518bea 0x100c2a0860296a7))))))) (q (q (q (q (q (q (w 0xb94183831e96ab 0x15ac2ca84dd0a0a 0x1b5c5abc5cf0b9a 0x2d5a5acc4bd0d5a) (w 0x185c26e4b57897a 0xf8c18f85ef05ca 0xed42f74b5b860e 0x14e425e8a5f16bb)) (q (w 0x25422587c296bf 0x2a3c26e82e5077a 0x2d7c1f185ef0c2e 0x14e43018b590e6a) (w 0x1f7c1c987d3097a 0x1f643308b550f9e 0x166438e4b598cc6 0x8645ac8b5096c3))) (q (q (w 0x1f3c3ef85330f96 0x199433087dd16aa 0x4fc52382cc96b3 0x99c14687c30896) (w 0xe4c5ac80850476 0x1f643ee8b550f9e 0x19843ef82190cc6 0x8ea5acc6650f96)) (q (w 0x2d961458b63953e 0x151c3ed85710f8e 0xe4c3e784030c06 0x1e8436b85cd0b92) (w 0x139c2ce851d16a6 0x1f7c10c87e30fb2 0x198c5ac8b678f96 0x2d6633286610c9e)))) (q (q (q (w 0x17340a385a10d01 0xc3429983930942 0x29c35c86b70e2a 0x1c5610c87d10f4e) (w 0x1c545b4c4e70325 0x91c0ff82bf020e 0xf6c1ec80a3048a 0x1e8437789930dae)) (q (w 0x1f5c23a863b0f46 0x1f8c3ef829716b2 0x193c33087cb0fb2 0x41e3e486650cc6) (w 0x84410c8b2f0f8d 0x18cc14b8b668e2b 0x264c2514b598582 0x112c09f8b678f02))) (q (q (w 0xa342b587c30b9e 0x2d64347862d0c52 0x1f6c4cc87dd0b8a 0xffc3ec83930bea) (w 0x143c30084030f9e 0x26b43184b598bfe 0x1f6c5ac87cb0502 0x26b62ff87150bea)) (q (w 0x2d661ca838d1685 0x1f7c5b5c54316a1 0x26b62ff89ad16db 0x126420e854716a1) (w 0x12da5b7c5ff0c02 0x17345b8c46f0716 0x1e8437786d707b2 0xa5c2ce8b530f46))))) (q (q (q (q (w 0x1a3c4db862896e7 0x1f741848b7316eb 0x1c542fa87db1332 0x1f3c3eb85ff0a1e) (w 0x18045b787d90826 0x8e238ac5ff16da 0xa045b6c6310ece 0x26b438a87cb165e)) (q (w 0x41e3e481070bfe 0xb2438ac92f16a5 0xd1a5b7c297135b 0x16fa5b9c4430892) (w 0x24ec1ec4b7783ee 0x11bc5bcc6371277 0x17025bdc38b096e 0x2df628285090402))) (q (q (w 0x2afc5bfc18313cd 0x2d5c1c988d3052e 0x29f436c87050ef6 0x14cc0d586e71556) (w 0x19843278663003a 0x2d5e29c824b0432 0xef422580950fdd 0x23e426e808505ca)) (q (w 0x17bc3808617151e 0xa5c30183e3059e 0x221c4488b5f028a 0x12f432786631102) (w 0xed44ef4b818a72 0x2d5c0bc89469707 0x12f429c8b551702 0x142a4a3c24b0432)))) (q (q (q (w 0x2d41f482bf0406 0x68c0c382470486 0x180c167870314fa 0x22240a282970a4e) (w 0x92c10c88871122 0x51459487f896af 0x2e0655f82cf14fe 0x2e1612586610cc6)) (q (w 0x2e1414b8b1f11a5 0x294c36c89930e0a 0x14cc0d586e71556 0x8643278663003a) (w 0x2d545ab4b878496 0x2d5c2a084f496af 0x193c3318665170e 0x279c41444f5928e))) (q (q (w 0x2d5e0bc888902fe 0x2245c4c44b0779 0x1b041258b1e9717 0x1c1c4c987030de2) (w 0x5fc4f38832963f 0x8e25c6c1791196 0x2e3e12582d104ce 0x2e3c58f8b5516ad)) (q (w 0x13d40bc8b8d028a 0x13d610c8663128e 0xa5c31c892f1709 0x193c44588910b3a) (w 0x100c30149478432 0x2d4c4664b918a8e 0x1bfc58f896b11a6 0x8643278663170a)))))) (q (q (q (q (q (w 0x234c3ca88029727 0x8e41468b93052e 0x193c3318b8702f2 0xa343fe4b938496) (w 0x29cc04280890476 0x29dc11d4b95919a 0x234c53980850112 0x91c0518b9516a6)) (q (w 0x1b0453e81a3030e 0x2e1437f870312d6 0x92c10c864f0cc6 0x29dc14b8a9694ef) (w 0x1aca5cac50f0c9e 0x1b045398b978146 0x2145c78a510e06 0x8e411e814504ce))) (q (q (w 0x180c5ca8179171a 0x2e4c4a384031722 0x92c10c866309ea 0x251e20e860289eb) (w 0xa5c23a87091709 0x297c19484dc9727 0x2e5603d85ef0c2e 0x91c0ff82bf00a6)) (q (w 0x21453980a3048a 0x14e430184bd0476 0x25b25ccc64f0cca 0x137419485050b2a) (w 0x25b625e82670c46 0x8ec5cc889d1729 0x198c29c8603097a 0x22452e83bc972b)))) (q (q (q (w 0x1374172896d1006 0x1b045ca8623051a 0x2e14380870311f2 0x14e430184bd0496) (w 0x17ba4b6c64f0cc6 0x9143478a5d80fe 0x251c4b68291052e 0x251e33184bd0a72)) (q (w 0x22144438b931121 0x6124b6c64f0cc6 0x8f411d8b938516 0x61c12380771733) (w 0x23045cdc5270346 0x91c56f850a973b 0x165429381a3030e 0x2b7e4fd86391196))) (q (q (w 0x2e7456f8b9b11b5 0x1c0c51f896b14fa 0x15041258b850dfe 0x193c3318b8712da) (w 0x99c11d496d8432 0x29cc168808515bf 0x1b9c5558a530e0a 0x5142938b878346)) (q (w 0x234c46d80a3030e 0xa4414b82450486 0x193c331894712da 0x251e10c84f50496) (w 0x25b625e853909bd 0x2e6e460817f1061 0x27ec46d817f1079 0x28c12282911736))))) (q (q (q (q (w 0x1c0c4b586c114e6 0x2e340a28b8f0dfe 0x8f4311808512da 0x251c0bc823913ce) (w 0x13d4125864f0cc6 0x27ec47049478432 0x14744b588cd1186 0x198c5c28a770dfe)) (q (w 0x2e1a53bc2190c9e 0x28c0c381450a3a 0x91412188d311c2 0x198c53b8291052e) (w 0x29de10c824b0c9e 0x29dc0bc8a9f0479 0x13d608384f5128e 0x6940c182111049))) (q (q (w 0x61c30d86e90472 0x2d6c12385ef0e42 0x2d7c30183e907c6 0x14cc42f84bd0a72) (w 0x19945aa885b0726 0x17d443349478f36 0x251e332894714ef 0x20944b6817f10cd)) (q (w 0x5e411c89e70c46 0x7442d4b5b8cca 0x2d6c3328b55128e 0xb945c587ea928f) (w 0xc5c31784dd051a 0x28c52f8505048a 0x1bbc1ec83db060e 0x217c3ce87a311f2)))) (q (q (q (w 0x2ccc3cd84750cca 0x297252fc539097a 0x141419484dd0c2e 0x18dc1488595048a) (w 0x180c20e8a5f13f6 0x11d433184bd0a72 0x2ccc3cd866510c6 0xca6332894714ee)) (q (w 0x1e024a3c0b30f65 0x2d9c2e64a5d9326 0x2d424983ea94bf 0x2d6e1488b0e816b) (w 0x1bbc1ed80a30f65 0x218c23a86370f46 0xca4434859d128e 0x41c27a879b1666))) (q (q (w 0x2d6c16743298cca 0x8645aa8843163e 0x20fc42681450496 0x1e0434883ba89eb) (w 0xe4c2e687830ef6 0x198c27a89468777 0x1df416844f58cca 0x60c5298707012a)) (q (w 0x51411c823b172a 0x199441f8663109a 0x112c47c83bc96b7 0x1fa438082e50112) (w 0x188c14682d109ba 0x180c20e8b5b04ce 0x20fc0a284bd0a72 0x2d6e331884d0cca))))))))) (q (q (q (q (q (q (q (q (w 0xf6c5b3ca3f0d79 0x241c0d14b8594e6 0xa440c38907859e 0x2e140518245048e) (w 0x8e411d8179010a 0x127a5c2c1450496 0x1c1c2258b879326 0x99c14682d10fd2)) (q (w 0x2d6c428851d170a 0x212c57b85f5109e 0x864125814509ea 0x41c194883f109a) (w 0xca632786630cca 0x2afc27acb290ffd 0x294c3838abf94fe 0x92c11d808514ca))) (q (q (w 0x1a4a5adc8cf028a 0xb2c3ff87030d82 0x92c5ad8267051a 0x2afa5adc8cf028a) (w 0x61c5284abf8496 0x17d446b4b858346 0x2d6c4468b911717 0x2d6e43588e5052e)) (q (w 0x27ec3d28901157d 0x233c14b8b5b118a 0xca4429886b11ca 0x1994331864f0cc2) (w 0x2c7c1674329820e 0x2afe1258219028a 0x29ca5c0c24b1701 0x61c44382470146)))) (q (q (q (w 0x29f40d581a3003a 0x2145c087030d82 0x5e41ff84030a1e 0x8e430085ff0476) (w 0x18b404e82970496 0x1fe25c0c2190b8a 0x18fa5c6c145026e 0x2245324b8f963e)) (q (w 0x1b045c788870ff2 0x100c5c682d10e06 0x864146860107fe 0x2e065c082670496) (w 0x17d441a85911669 0x181c318824b14b2 0x2cd6316809d052e 0x1c0c53e8a990345))) (q (q (w 0x5e426b850f166a 0x86411c85ff0476 0x16fa54cc6310496 0x13e41008b358ab6) (w 0x1a3c40186290c8e 0xa4414b81370486 0x23325c7c2c905a2 0x10742a088c313f6)) (q (w 0x4dc0448b84972b 0x2d5e12587ef16ae 0x91c04280a3017d 0x6a40bc8187047a) (w 0x26645ab4b9b8356 0x2dbc5ca84131116 0x18041258219052e 0x1fea5cac5ff0a1e))))) (q (q (q (q (w 0x2e5c5284b9d8bea 0x151c5ce8089017a 0x92c5c6841d0a82 0x26640c98a50973f) (w 0x4dc04486470576 0x104c3f7889116ae 0x15ac2e48595173e 0x745ca868f0c52)) (q (w 0x1b0453e86d71736 0x1bfc381870512d6 0x18042ff850f171e 0x92c10c85c5051a) (w 0x2a665c08a9904ce 0x41a5c0c29713f5 0x2a345b64a999532 0x4dc3f44b8f8bfe))) (q (q (w 0x2e3c133828d05a2 0x213a5cac24b0432 0x7442185470bea 0x1c0c3608a7d1736) (w 0x2a642ff850f172a 0x2a6608382190496 0xa9a5b6cb6d0bfd 0x3541b180a90aa6)) (q (w 0x2ec2e785cd01a6 0x1a4436b80f701f6 0x128c3ab87510da2 0x4e4225801d0726) (w 0xffc201886510b6 0x22442e885907aa 0xd8e2a38a76854f 0x18744db4b95883a)))) (q (q (q (w 0x1ba43488b9a936f 0xc243b584ea973f 0x2dc41914ba18b3a 0x1dec51f86f107b2) (w 0x17325b8c3090eee 0x2742ce8b7116f6 0x21a418489b70c52 0x218c2ff850f1332)) (q (w 0xa04300841310b6 0x104c42d801d14ee 0x84430085ff172a 0x26de1408b2f104a) (w 0x8444db82a7107d 0xa0414688250fd6 0x17fc2878b6d04ce 0x2a640838b2f0c02))) (q (q (w 0x162c0c242a78652 0x214a4dbc2c116b6 0x135c4db88471436 0x8e430286070c12) (w 0xffc2ff86310c5a 0x150c5ab49b78c02 0x29f45cd801d111a 0x92c16887030d82)) (q (w 0x23e45374a998a1e 0x112c41a8b5b8d7e 0x1f9c2a186930112 0x83441988391052) (w 0xa2c1468b8d1532 0xffc20189b704ce 0x26de30085ff0496 0x2dc620e85491715)))))) (q (q (q (q (q (w 0x9ac59b858b09e9 0x2545ab44f584d2 0x1c0c53e81ab003a 0xd525abc24b0592) (w 0x162c2c88b7b914e 0x83459bcb37172b 0x2dc420984f516ae 0x2740bc84d7052e)) (q (w 0x2e3c11d86070c12 0x1804318862d0472 0x13d64db85ff0a1e 0x10742a485471715) (w 0x83409b8a9896af 0x2e725b8c8390ffe 0x2dc42a18a99026e 0x2241848b269533))) (q (q (w 0x20dc175801d026e 0x20d441488310fce 0x150c29e8a99041a 0xa345ab841316e2) (w 0x26dc27a82670516 0x92c30085ff0a1e 0x2cbc5b64107820e 0x21ac2a18a7689eb)) (q (w 0x41c2ff84f50502 0x112c5ad8692820f 0xa9c08349b78112 0xa6c34041078652) (w 0x16741dd43298532 0x151c29c884310a2 0xec55d4a998a1e 0x2c9e303860906aa)))) (q (q (q (w 0x1a7205ac0b507dd 0xaac10f469d8e1e 0x2e6a597c2df05b6 0x2d54441801d0a66) (w 0x2e045a988b1116e 0x1c0c4b586c114fa 0xa5c10c82cf0dfe 0x22f445c824b028a)) (q (w 0x193c33088611166 0x5a5abc6650cc6 0xbca00bc8950516 0x73c26481b50ee6) (w 0x15c40bf88eb11da 0x104c45a88b11166 0x7444185470806 0x29f44c98b9b002a))) (q (q (w 0x1c1c37587590d82 0x4dc16887010e06 0x84443087f50496 0x2db41338281051a) (w 0x17fc287889310e6 0x2d5c00b882f0c02 0x18b23b9c8490faa 0x2db604e8b5b851a)) (q (w 0xb2409b82970fea 0x6ac555870505a2 0x20bc125820d04d2 0xa0427a4b71802e) (w 0x5fc5b8886109eb 0x150c44188b5003a 0x20bc3b988b90a92 0x2d5c2ff850f002e))))) (q (q (q (q (w 0x29fa00bc7d51092 0x41c00b4773852e 0x7940f881c4802f 0x138c1aa836f03c6) (w 0x18bc2f486070c12 0x22ac14581830b1e 0x239c32988d0820f 0x29641688297028a)) (q (w 0x1aa20e2c2690496 0x2f40f1c347014a 0x4dc0448b39005e 0x10ec46381011002) (w 0x22a43df887b0766 0x40621380270496 0x7c6468844b1209 0x200400c8653026e))) (q (q (w 0x21404a81ab11ce 0x237c11f851d16de 0x4042f784bd09a2 0xd540d981b1036a) (w 0x16342be81d5039e 0x1efc43d856b0c2e 0x9a412588ab1152 0x1b0438086eb0d9e)) (q (w 0x8640e2870314fa 0x17a43038a308203 0x223c45581010c5e 0x7143818a7d167e) (w 0x269a1a3c24b0432 0x64223844f0362 0x30c1de8257014a 0xd541488551017a)))) (q (q (q (w 0x1fc1db88c7048a 0x17bc17282fb076a 0x22a43df887b09ba 0x7c2518c0891156) (w 0x640c6818b0ca6 0x2dbc0d581a311ce 0x22a43df887b0a3a 0x1c0436782690496)) (q (w 0x8640e2870314fa 0x28c20f8c089026e 0x4dc0f888df097a 0x186c311828d1002) (w 0x1bfc37a8269068e 0x223c360870111f2 0x7143818a7d167e 0x18ba1a3c24b0432))) (q (q (w 0x1a3c400828d0202 0x14ec46f8b6f03e2 0x29f459f888f068e 0x86413481c50e06) (w 0x6b40e941018496 0x137c30b89b083a7 0x23ca0f8c23f097a 0xd541c88597084e)) (q (w 0x16342be85cf0b92 0x194c31788d10ad6 0x14745b788e70d1e 0x1efc43d81f111be) (w 0x1c1436b88ab1152 0x92c10c8269038a 0x4040be817b02f2 0x23420f8c8bb0fc2))))))) (q (q (q (q (q (q (w 0x2dbc47386531712 0x12f4172808911be 0xa3426f84e51002 0x9a412581f10c46) (w 0x8640e2870111f2 0x22ec3f0810102f2 0x181c2be862e83e3 0x2c7c25988d0868f)) (q (w 0x1f8445d888f0842 0xcec00980c28c47 0x194c468841f028a 0x237c18a8b6f11ce) (w 0xecc21a86230a76 0x173c2f783550716 0x185c2c684cb09aa 0x1f8412588ab0ad6))) (q (q (w 0x1b5c38186c10432 0x170220fc50f0e0a 0x28c124850d0406 0x6a405f8307030e) (w 0x237c447801d0642 0xd545b782e505f6 0x1814304868f09c6 0xd1c20f862f0bd2)) (q (w 0x22ac45d823f010a 0x1bc453e86c10b8a 0x1f8412582190e06 0x167c0f740bf8a1e) (w 0x24140ca81b10526 0x23445a0844b0186 0x237c5b788e70ca6 0x224532888f0a76)))) (q (q (q (w 0x2fc1468801026e 0x4040bc817b03e2 0x1c0438186cf0d82 0x20ec13481c50dfe) (w 0x1efc45d887b020e 0x1f8412588551152 0x24fc2e440bf8432 0x41e2ce8b530203)) (q (w 0x23620f8c8ab164d 0x22ec05f841f8bea 0xa2c0f8862e817f 0xb941c5837683e3) (w 0x3ec1de84a3004e 0x1c1c36788f91326 0x2242258a7f0e02 0xd540f8880104d6))) (q (q (w 0x162c31786070c12 0x51442a88ab0516 0x188e2c1841e83e3 0xe7405486bb0e61) (w 0x3ec25180d3005e 0x1a4c5398b4101ee 0x51412580890896 0x188c317469384d2)) (q (w 0x13741b78aba8c47 0xc3c21280b48d77 0x109635d85370a8a 0x25435dc185047d) (w 0x182430b8355084a 0x188c2f485eb0c0e 0x231c3498801051a 0x1b3c36089931702))))) (q (q (q (q (w 0x1c04381870712d6 0x20ec10681c50dfe 0x2344473829703e2 0x2fc47186670ca2) (w 0x22ac3f088bb0496 0xe448e40bf90aa 0x8e40c1841e8073 0x13442f741c58502)) (q (w 0x8ec317807b030a 0xbec44741f18472 0x1096287853309ba 0x134617d853b09b9) (w 0x69425189930dcd 0x1344447801d0726 0x6141238187084a 0x4e42258077153e))) (q (q (w 0x185c1aa80951002 0x7c42f486070c12 0x5e40e2883b0422 0x8ec11c88d111c6) (w 0x21b4140866b0cd2 0x22ac3f088bb017e 0x12dc1968504817f 0x18e44688595096a)) (q (w 0x1d20e2c2971702 0x67c1c581d5004e 0x165411785c90b96 0x192432282bb15e2) (w 0x30c00981c511ce 0x17bc1d98435118e 0x171445584bd0a76 0x1bac37f896b1076)))) (q (q (q (w 0x223c38286d70e02 0xb4438186c114ca 0x67e436824b0432 0x11bc2408b3b11a1) (w 0x172447385950c8a 0x67c46f851d16de 0x22ac2c6857d06aa 0x1b5c04486290ad6)) (q (w 0xb4438389930e0a 0x18b413381370496 0x200420f886d0432 0x18b4140828b051a) (w 0x18c42c6841e833f 0x181c455860906aa 0x1f8442a80bf033e 0x134420f41c59176))) (q (q (w 0x1c0c3608a65111e 0x4dc0448a7f11be 0x92c10c829716de 0xa3430e886d1002) (w 0xd540e282670502 0x17a43038609013a 0x22ac3f088bb033e 0x5ba0cfc0bf10aa)) (q (w 0x6d4479416f9156 0xbc01681c58366 0x5fc21381d5039e 0x15e42c488d906aa) (w 0x21ec314856b0b06 0x99c45588a90f7e 0xbec57541f182de 0x18741aa841f065b)))))) (q (q (q (q (q (w 0x7c42f486070c12 0x1bac3608a65111e 0x22416887010e06 0x2004125820d026e) (w 0xa2c146886d1076 0x238c0b782670502 0x1f8445d80bf033e 0x18ea05fc8551156)) (q (w 0x167431b419f853e 0x5e00b80be83e3 0x2ac205fc41314cd 0xe4c52f442584fe) (w 0x64a30ec1390896 0x2c7c16846238a82 0x1a4e10c824b028a 0x2d4a155c2ab143d))) (q (q (w 0xa5c31d4a31852e 0x112c55987e494bf 0x11d43d18993093e 0x17d440c4abb9702) (w 0x2c7e40a8b9115d7 0x8ec593c0950fc9 0x2d5e133826b1677 0x86c10585551695)) (q (w 0xb3422588fa8aab 0x201404a82150fca 0x2a3c26e818305ca 0x17bc30d86170472) (w 0x205c3328809097a 0x171a47dc5fb0cc6 0x95c25084a30aaa 0x1be44c986d7059a)))) (q (q (q (w 0x1e943d187a11202 0x206c28d8a310b3a 0x8ec14687e48aab 0x201237cc0850112) (w 0x2404166821516fe 0x14e440d8a310f4a 0xf8c47d4b4b852e 0x180c2aa881116be)) (q (w 0xe4c2fa88191696 0x2aec40a8b1f101a 0x20845ab8145052e 0x198c3278809102e) (w 0x1eac40788070cca 0x20221f1c6f91016 0x2d2c5ba44f589ea 0x1f9409b85f51032))) (q (q (w 0x17fc27a8b571566 0x201c40987c507c6 0x17fc2a18aea87c7 0xf8c40e866109eb) (w 0x20441aa43e39026 0x5c1f1881e8aab 0xf8e50484e2802f 0xa7614e85a10c71)) (q (w 0x173c2e4839116c1 0x67e23c819e8df3 0x23ee35286b90151 0x28261c0837f0c6d) (w 0x10ae22184730855 0x2aee10b8141059d 0x239258fc58f0c5d 0x21aa5a5c6550cd2))))) (q (q (q (q (w 0x2d7e5a5886f0ca2 0x2d8644d86671149 0x2dc6456865510b9 0x2dd61bd837f0941) (w 0x235a3ccc5310f31 0xa343f34b7f8b1e 0xef25c7c28b1713 0x17325d1c35b06b2)) (q (w 0x21ba5d2c37b0702 0x19ac46949899312 0xa343f54ba78caa 0x2c0604ba98502) (w 0x110c24f4bab801a 0x2eb614b8a588887 0x2ebe41981831195 0x93414a81330f31))) (q (q (w 0x2ece14687c29763 0x19f4346859b0e4d 0x9ac552467b8cf6 0x9ac09f82ca8e4f) (w 0x1be41cc868c976b 0x4f425146f98b9e 0x27d63e989f4976f 0x30a5dcc5f3002d)) (q (w 0x20925ddc0190282 0x19125dec2110432 0x5144ee4bbf88de 0x14c412882191783) (w 0x2cb659688249787 0x2f163ff85830ff5 0x2f1e41c85831069 0x2dfa5e4c3a3096d)))) (q (q (q (w 0x228450d4b7f8b16 0x16345bd4a1b91ae 0x4d40614b7b8b06 0x28c55e41358032) (w 0x83e10781aa957b 0x277250dcb7b1435 0x2f361068bcb826e 0x18b25e7c5830c51)) (q (w 0x109c1aa4bd18d1e 0x1934237849f08a2 0x1a341c885950e36 0x160450a85cf0b92) (w 0x1b5c317856b0b22 0x20bc14882931326 0x9ac3cc878f0f1a 0x5145d885f904d2))) (q (q (w 0x22cc45c82191786 0x1954329865110c2 0x224c44a87b70c0a 0x22541aa471b84a2) (w 0x2f4e4a88bac9763 0x1b5c14e819f0df1 0x17e43c3878d12d6 0x2f4c430866b1166)) (q (w 0x22e45d88211084e 0x163c2c1858d105e 0x15ac2f888b5068e 0x94444988730f6e) (w 0x22d237cc71b117a 0x2f4a5eac5f112fe 0x220a5ebc8bd04a2 0x2ae617282fb1572)))))))) (q (q (q (q (q (q (q (w 0x14ec33e818b116d 0x5400c88830d02 0x5e40d181ab167e 0x67c55c83e309ba) (w 0x25ac37486d9053a 0x22d43c387910f1e 0x19ac45985f10bf2 0x20bc1088bd710c2)) (q (w 0x21cc3db884917aa 0x17a445e82511126 0x18bc30386091762 0x20bc59487f49573) (w 0x1e444808bad0ee6 0x22e433488610bf2 0x22f412886f91572 0xb2a37cc8490e36))) (q (q (w 0x2f0c45c471b828a 0x194c32888611166 0x2f4c4174ab98caa 0x944140828b10c2) (w 0x1be41338ab9117a 0x18245d846f99092 0x2c6255cc3470c5e 0x2e0431c88b10b2a)) (q (w 0x99c16586ff12d6 0x22f414b81451572 0x1344334865110c2 0x22e45068583097a) (w 0x14c445a8883116e 0x143c29585350a42 0x1be612888490df2 0x163455cc5f11169)))) (q (q (q (w 0x18b430386091762 0x4dc3714bc38c62 0x20bc4aa87f497ab 0xa04145828d10c2) (w 0x17e43c8890104ce 0x25563ea82511786 0x181c30484d11761 0x22e45e78583097a)) (q (w 0x14c445a8883116e 0x255429585350a42 0x5c5dc87d50df2 0x255604a823e8df3) (w 0x90a5dcc2ad0489 0x1f41244bc3855a 0x2f6600781a897af 0x5c60d581710351))) (q (q (w 0x60600a81810355 0xb6a52dc01514b5 0xf72155c2df0556 0xab43254bdb947e) (w 0x2f7e2f9881297bb 0x20125f0c3b30bdd 0x24241644be3842a 0x18242c6855497cb)) (q (w 0x1be45ef4be7868e 0x1eec4d34017802e 0x25525f4c89f10ee 0x2fb60c18beb8512) (w 0x30c1de801505e9 0x7419142f594ca 0x2fc604a87f897df 0x2fce10b814105a1))))) (q (q (q (q (w 0x27022d2c5a50c71 0xa6416449c18306 0x5141684bf58412 0x1ea43f689a697ef) (w 0x16c4306864497f3 0xb7c11282b097f7 0x2143a942b185b6 0xd601a810497fb)) (q (w 0x1772490c4bd1241 0x3542154bff864e 0x30061db85ee8857 0x300e156865b05b5) (w 0x4ae069812b01ed 0x1cd24a9c21912a5 0x2d3c19147358d5a 0x30161bd837d174a))) (q (q (w 0x1f9a5c1c0b31705 0x14e45b14c079562 0x301e0c18c069813 0x180a4dac9b50935) (w 0xac2605c5470826 0x4dc53242b184fa 0x8ea606c24b0112 0x60c57f4bf197e2)) (q (w 0x61c0bc81a095ff 0x214607c247047a 0x30406180a31823 0x305623a86369827) (w 0x1d3a60bc59509d5 0x62c33d4c198d82 0xbb41738397014a 0xc8c1ee84ef09d6)))) (q (q (q (w 0x1c843a0876b0642 0xe5e4258309003a 0x171a33dc5bd0c8d 0xf3a3b5c637127e) (w 0xadc5804c1b8bda 0x240a580c6130cba 0x21c0614c1d814a 0x8042df4c1f802a)) (q (w 0x91c15481929843 0x248c1854c23848a 0x2f4573849e8617 0xc2a491ca531326) (w 0xc2e27684eb031a 0x434019869b0d19 0x1c12086c0f701f6 0x61c16784ed0da6))) (q (q (w 0x1a3612282470522 0x70a34dc0df04c1 0xe7c1bb4ae783f2 0x7fc1008646984b) (w 0x30a61fc892c984f 0xb2a615c6d70e09 0x13641e84c2d8266 0xf42547ca8f0c3e)) (q (w 0x133426985ff0c4a 0x2a3e1d88a8f0bde 0x30be1e884db0c5d 0x28ce6178a3307a1) (w 0x14d45524c31868e 0x103c2058843109a 0x2a94426845d1252 0xbf4421824d0a6a)))))) (q (q (q (q (q (w 0x30d604e8bce9867 0x14d46198bcb0f91 0xbf4421824d041a 0x1cfc1aa4bcb900e) (w 0xec41e8861f08ca 0xa2c4118bcb1476 0x25c441f823b04ce 0x17c442788470fd2)) (q (w 0x8fc1d88a329797 0x2f2c234828d068e 0x28ce42385f1109e 0x1cfa5e5c8471861) (w 0x115c23283550c0e 0x2a3c1d888471796 0x304a519ca3310aa 0x2a3e38186c114fa))) (q (q (w 0x8f254aca9505a1 0x211c49a4a339466 0x305e60b86449797 0xb42618c9e90605) (w 0x86459f4c339856 0x1ab43a84c378496 0x30ee32786009873 0x8ec61ec6250c01)) (q (w 0x28ce5198b98987f 0x31062518a5d0b9d 0x302080c1011829 0x14b400e81ab14f2) (w 0x1174331862c94f3 0x18ac22a8bca9887 0x11843184c458c5a 0x18243038bcb06aa)))) (q (q (q (w 0xb1a622c847188a 0x92c5664c478e06 0x2b3609b820d181a 0x17cc42a86630bfd) (w 0x312e0bc823c9893 0x151c429884314f6 0x22409b8c490a86 0xa343f48281107e)) (q (w 0x213c3318807188a 0x21242f988550bea 0x298c3e44c4d9466 0x17cc42a8663189a) (w 0x1eca626ca331092 0x215429c8c4f8156 0x21242fa884f0be6 0x193c3234c519466))) (q (q (w 0x215c347859518a7 0x2afc54c83bb0522 0x1f2410c81450496 0x151c429884318a2) (w 0x3134426850f0a86 0x17d44278971107e 0x28cc42485f310aa 0x215c3478c5298a3)) (q (w 0xeec14885950b3a 0x8641258145157e 0x1bbc3b44c558a3a 0x31660b486f898af) (w 0x17fc11d8625051a 0x17cc42a8971189a 0x316e6288a331092 0x18ac52285e909b9))))) (q (q (q (q (w 0x19842ff4a458b06 0x1d2c4b589fa98bb 0x4fc12284a10522 0x2bdc3f480ab0726) (w 0x101414688431096 0x214c301823b0832 0x17fc327866110ae 0x31344268c5118b6)) (q (w 0x17cc42a8971107e 0x212e4038a331092 0x17ba519c6050bdd 0x2d9c05e4af7875a) (w 0x199441f4b6787b6 0xb3c31a84a0989b 0x1b5c381874f0b9a 0x14cc06186c30d82))) (q (q (w 0x51410c801d0726 0x2f563be8bd498a3 0x112c1c9813f1881 0x31461258c509883) (w 0x212262dcc2b0b91 0x317e42585f30132 0x2672630c0991095 0x17d44278c638cc2)) (q (w 0x317c42a8c611092 0x319e048884a98cb 0x92c2ce80770d19 0x20fc42b813f0432) (w 0x198c332864f109a 0x317c42a8c670f92 0x147442580950fd2 0x1a364038c6510a6)))) (q (q (q (w 0x17fc62a85471085 0x18ac4268281107e 0x214c403884711ee 0x215463387c918ca) (w 0x12f442885e918be 0x318442485f5109e 0x213c25e88510d1a 0x1a3663088490bea)) (q (w 0x1886332862118b1 0x3124403884b012a 0x17d4427868d0996 0x21246338c5f10aa) (w 0x1a3426585ff18c2 0x17d44278c5f10aa 0x17ba346cc611092 0x5a41538c55885e))) (q (q (w 0x317c42a8c6510a6 0x1824346884b012a 0x201c1608c611092 0x1a441cb4c5998ce) (w 0x14e4606885112ea 0x2fc62488430a1e 0x1ebc420884518b2 0x1f246328853100e)) (q (w 0x1fa462f885518ce 0x17d4427884b012a 0xe5e6308849084e 0xa043d7cc090bfd) (w 0x21541cb883f1083 0x21242fa884f18be 0x198c310439798c2 0x21544038bcb072e))))))) (q (q (q (w 0x212c04a8c6718be 0x318442485f5109e 0xe5c62c8c4c8c43 0x11b21cbcc5f10aa) (w 0x92c1538a99135e 0x20fc0b488570432 0x215440386650c9e 0x213c632885318be)) (q (w 0x1a3463088490bea 0x1fa442681390c42 0x319c3e4884b012a 0x151c26e4845872e) (w 0x11b4421836b135f 0x5a412582a70f2a 0x317c42a8807107e 0x31944298c670f92))) (q (q (w 0x213c42580950fd2 0x1a3463088490bea 0xa9e1cb884d0c42 0x844421859d0c39) (w 0x208c287854710a2 0x27042ff899910ae 0x21141538281140e 0x31944298807109a)) (w 0x317c42a8c670f92 0x213c42580950fd2 0x188463088490bea 0x54f))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1823994135250518020),(4,126033652970105136648265733),(7,1324114368627269666),(11,990908478737612952),(15,9740205143287027277828),(16,9740205152083120300036),(26,66497856833787026402869393),(28,4787228084364564846807963481251985),(36,14942214005766452543494),(47,11806208975238510813193),(51,126940162754778232313184264),(70,99136086609449551411879961),(78,17181925502),(83,152834129723415),(84,152837887868951),(90,76775054668777454925660358),(95,1153058409174278345),(110,1126003273486295197),(128,314470926191660845255535288368),(131,38387564223371075928965168),(134,212522434585259103273066868442397856799337966311882756),(138,126940679326662691903455254),(149,703177749821822150881258446868),(154,84626873593023827017891857),(166,1013423177534283933),(172,11252865191024542220294),(180,1008911880453062808),(183,9445849990952794947704),(184,89464347826477860678557704),(187,1927563732809187363),(192,732891939054749633958316810245),(199,1148550411903107280),(207,1720444883153936415),(226,1825610005946804666110940771565572),(233,90675745743992145096056844),(240,8154384221869138354346),(241,144294679154193265947890597661805279051782),(244,4259869748675968034267925013380245883357102086),(247,124825649438156246720266278),(248,1720444884228038750),(263,732891937394493123879929782280),(271,927847637990088862),(272,1085480771773636766),(276,77380661380305079072645321),(301,2292152467645665379608441160802329),(306,140200283291802),(323,139653278580857),(334,1720444884227678255),(336,311984466277949301900057903110),(338,927847638929727632),(339,15033909306),(341,9445818446512137928864),(344,9445881496906920992928),(369,179227241136199),(377,11953868503918762827780),(378,3791567736222743791548801064851199639081394196),(379,11953940565911115702276),(389,487302628425351562695454515688255405555718),(390,179227241021511),(391,15436677319),(393,14362935495),(394,15436792007),(395,141303285129407),(404,119688341966159519812812806),(406,8892393618949312979145),(415,8560262142083443769353),(419,129207985995964),(433,9187527997934338220096),(435,9445818464106203160752),(438,1067470223769706644),(442,14295728285),(461,12396644407632368042000),(462,12396716465226405969936),(468,1008921229187940496),(469,1080978823225868432),(477,153825908842817012918459981443684370743321),(497,8707894648065010139300),(527,136354743648341),(530,1581213),(533,124826276785104381853261853),(545,12986944728738533384224),(584,1008928926708973726),(585,1144037465621479582),(586,1144037465621446814),(587,1144036915530088606),(616,8707903660214080610505),(624,1040457422299799716),(634,1153058409978437672),(641,77078245412923037732814998),(682,128657491853352),(684,1891572323883769898),(722,1720444883825049647),(724,1153058409375523017),(725,13503584177088541573166),(726,13503584176538450182190),(735,1080995317913796782),(736,1144046262788374702),(737,1144045712696983726),(745,122060489269402),(785,1121524413810196647),(799,16711745608),(827,1751936541212590084),(828,14352044320389790793794),(829,9445881521098995515567),(830,1787965338231554052),(831,25942680000359466098763960092179430352503907074052),(832,14610172612439680614406),(833,1842008533760000004),(834,972895731307487380),(835,14351918195407746891782),(836,15436603559),(837,16845545598),(839,16845357141),(840,3547417),(841,279803768465896887926265290777),(842,193140408490553001469529890820),(843,3350793),(845,1126004373065261213),(846,2662669),(847,8701393902398855273724337151156232),(848,140754200305877),(849,1860009738398629923),(850,14794640053176776130566),(851,128452426897000134244384806),(852,15089787958356128956422),(853,1945615519412215850),(854,3481929),(856,3219733),(857,15436406934),(859,3252503),(861,125356943442068),(864,3449113),(866,139654620758101),(867,139654620758117),(868,3186971),(869,2318615),(871,3416349),(872,3547421),(873,3481959),(875,3481969),(876,3514697),(877,3252519),(881,299615645498681674095508324377),(882,120960776315090),(884,3547433),(885,3416365),(886,3547437),(887,3514711),(888,3449161),(889,9224358428539813707933),(890,3383611),(891,1745084),(892,8117522257818525302825),(893,1126006022332702874),(894,120409141239978),(900,176480139853886),(901,3187055),(903,3252549),(905,252563344724350988826827685894),(906,1445725306958438462),(909,96717644530288698296041497),(910,14499618272979467206722),(911,140200350539946),(913,2292174757820739162940198795452420),(914,120409275465915),(915,299612925157333123598914027549),(916,614085967448973804700899147924),(921,1535780805421957152),(922,2793801),(924,8892393620049026105508),(925,2892119),(927,137454725931218),(929,8191345281055680061594),(931,9408965507256858501290),(932,1130524467246309524),(937,125906699264148),(938,1026943868463816800),(940,3416421),(941,3449189),(942,3481957),(945,3023207),(946,3449191),(947,130307765665957),(949,38387564232380474274332752),(950,732891939054749633958585376776),(951,1080961229026328735),(952,136905372786904),(953,96718751334931471333040153),(958,837764099160416317),(959,111225344855152482161532973),(962,10957874945921974403120),(964,3088753),(965,111225344855152482161369129),(969,1265564827779727392),(970,279803768465896882977187799065),(971,12961311744027297408778765592730583044),(972,36574175300271255291502624),(973,141303955062848),(983,140754200338620),(985,1884310),(1056,140754200338625),(1061,12483461178),(1080,1153058409308528856),(1140,8449599696438547857609),(1141,12986944727088997072925),(1142,12987016787980898795549),(1143,1745053),(1144,140754267504833),(1145,262470492037476332791580901380),(1146,12616769557),(1147,9445795941160666800334),(1148,3416405),(1149,25994783020972103023329286),(1150,126457259958377),(1151,16846200958),(1152,3547457),(1153,193138595101796557928003584004),(1154,25942680003081725013854013281011702741382419578886),(1155,2109531549725297279084583350206496),(1156,3088705),(1157,13909137799641668452384),(1158,15302230164),(1159,14130498728526183006240),(1160,1360021),(1161,15436464277),(1162,3383655),(1163,1360025),(1164,140754200207513),(1165,2629917),(1166,584378427639960483573290868876),(1167,1540117),(1168,1085495069049135277),(1169,71284232806818191522604224705951113236),(1170,117110606168221),(1171,1013423177534283929),(1172,120960776315028),(1173,120960776315033),(1174,999917878962200774),(1175,3137857),(1176,140754267111533),(1177,137454121869525),(1178,130307497607374),(1179,13208337187767973388326),(1180,3449175),(1181,210562785665094),(1182,210562785665046),(1183,3137905),(1184,16040575151),(1185,136904768676053),(1186,15168323771),(1187,1884375),(1188,1126029663510429853),(1189,999917878962200726),(1190,972895731307823254),(1191,14295728292),(1192,176479737282616),(1193,792315779695394465558586171417),(1194,12617810077),(1195,16779067605),(1196,12987079838376689066016),(1197,3449209),(1198,516119),(1199,1556635),(1200,137451705696443),(1201,12752224443),(1202,3137895),(1203,8412688192243150422164),(1204,96716463925149484145967129),(1205,3383679),(1206,1121526065091354788),(1207,1556633),(1208,1581204),(1209,94908425147880660353384507),(1210,140754200305879),(1211,1253439),(1212,36573843258877928788131888),(1213,57126209557267165752000560),(1214,12986944728738130567197),(1215,15369470125),(1216,1126004373065261205),(1217,1556667),(1218,1745060),(1219,75566313325609112497856660),(1220,1157530665806987328),(1221,314470925933212750347397103648),(1222,1540249),(1223,136904768659609),(1224,636376444422170651739676778644),(1225,3514721),(1226,2892097),(1227,1445708813008863264),(1228,140754200355045),(1229,117108324352148),(1230,140754200436965),(1231,140754603049148),(1232,1153058957856047261),(1233,1153058409979617496),(1234,8302007727800892760212),(1235,2150158270771006118235229424582662),(1236,76776013998561125484429499),(1237,140754200223957),(1238,314470925933212750347397169200),(1239,9187541524128665772228),(1240,16779067541),(1241,3137889),(1242,4685968444013859799120),(1243,250093207523047756379608817689),(1244,1343641),(1245,314470925933212749247818367008),(1246,954858789118541908),(1247,977391630326628436),(1248,15369511085),(1249,136904567357641),(1250,1153058958929789101),(1251,14295449750),(1252,2629933),(1253,136904567234713),(1254,968389381894357087),(1255,31435539689723368883929156),(1256,136904768561305),(1257,1153058959735095469),(1258,113260503416976),(1259,113262516904097),(1260,1153061709118554305),(1261,118761551593620),(1262,36573843258876829008003104),(1263,8523368657784919367830),(1264,3088681),(1265,1153061708514517182),(1266,140754603049180),(1267,1417380),(1268,140754267250885),(1269,17114062998),(1270,140754266464349),(1271,127558718603437),(1272,1062977070912282820),(1273,140204444549336),(1274,138002400739352),(1275,17114292374),(1276,1153058958325801117),(1277,1720444883154165822),(1278,1148555359034204350),(1279,1067458672320086080),(1280,1148555360644858044),(1281,1126004372998037658),(1282,8523395679382683590806),(1284,25636626511),(1285,8707908163813708046537),(1286,1157541659983741012),(1287,12101532526851584983057),(1288,139653010940059),(1289,1085497268139319472),(1290,111225344855152483302383633),(1291,115457101755155197662519358),(1292,131403519107230),(1293,1067481769177907300),(1294,132507057733838),(1295,1085480772847411358),(1296,140754267373761),(1297,8117540287063797637321),(1298,77380661366798129219289281),(1299,1085496718383685828),(1300,990912329042010308),(1301,1085496718383702214),(1302,9445818464107142906064),(1303,1153061709117382719),(1304,14093884491596093202491),(1305,17114611922),(1306,17114693825),(1307,1693419985244192809),(1308,1693439229918904348),(1309,120410819035284),(1310,120960574963908),(1311,3383639),(1312,136905372795073),(1313,136905372770497),(1314,9445818460808205156540),(1315,1445708812874547232),(1316,1540247),(1317,9187455948034465660956),(1318,2629913),(1319,84929437183913447769112608),(1320,411015740301176505805303914516),(1321,3514649),(1322,3088665),(1323,36573843218329037118291988),(1324,96716463925155532466659369),(1325,732891937394506636878170759173),(1326,3023201),(1327,1720444882952659003),(1328,1121526064352862381),(1329,140754200305817),(1330,84627500849882925092773908),(1331,1153058409174204617),(1332,1531332181376016404),(1333,693275741144415467583658205204),(1334,140754200223897),(1335,12544240884268099248148),(1336,102762421346442267177754644),(1337,84628386334139105665007636),(1338,1121517267253207213),(1339,125357211164736),(1340,2048704126141286925042070294044694),(1341,279796514172965306069961351188),(1342,3449129),(1343,96716463925155532466528281),(1344,1761446),(1345,1531345375045648404),(1346,1581209),(1347,1143983578947199001),(1348,12987016787981905764384),(1349,2695489),(1350,9445723861023888613434),(1351,97018363275605570989793288),(1352,2109531549725297279084583215955976),(1353,1157564758922084448),(1354,2109531549120834369277268628602888),(1355,139653278580821),(1357,16712007873),(1358,584378427639960483573223530636),(1359,1884309),(1360,136903694819516),(1361,140754200109205),(1362,299612925157333124148669841437),(1363,516135),(1364,136903627710652),(1365,3481897),(1366,9372067513858262024277),(1367,140754200305865),(1368,1540253),(1369,157),(1370,14295728281),(1371,13208364209916567281737),(1372,125358553636948),(1373,96716463925153882192420881),(1374,319511),(1375,279803768465896887926399508505),(1376,299615645498825792032363225113),(1377,299612923976718983233360175136),(1378,99135754568056224639754248),(1379,1022439175701061830),(1380,990910129817329812),(1381,137453718962285),(1382,210471871973069584016936771609),(1383,160950341060645181805954252808),(1384,12752003231),(1385,102815948374164),(1386,628941247772833425907936116886),(1387,34155954856778657451024452),(1388,9408924972660920459462),(1389,1153061709118554299),(1390,188026622500934),(1391,1212477),(1392,1540284404982276166),(1393,16040427691),(1394,1144045712361414830),(1395,128654404575399),(1396,9445881521099398504670),(1397,15301517352),(1398,1071984270167023814),(1399,111225344855152483302449200),(1400,140201558532240),(1401,113262651236496),(1402,210022760964158),(1403,137454121836757),(1404,1153045214162182304),(1405,13577880060690558484528),(1406,9445881521098995851454),(1407,1085495068914647213),(1408,1148550411903049915),(1409,1058450378654703789),(1410,1153061707172241598),(1411,14429962399),(1412,972895731106496607),(1413,3137913),(1414,1058450378654703786),(1415,1761470),(1416,1950092727538901018),(1417,1148555359906414687),(1418,1080989263015518249),(1419,140203706269883),(1420,8781695141208057897161),(1421,13208440776058102145062),(1422,71939646596774211337511113),(1423,1126025815689494701),(1424,140754200436967),(1425,16712081639),(1426,153825244086824920865670534109678828388358),(1427,9999548444),(1428,1417373),(1429,1053962173263904832),(1430,9445723863223045193772),(1431,9445660813378018713760),(1432,99437985838298551369891848),(1433,141303955308608),(1434,1080995318115123374),(1435,1067481769177907244),(1436,742796666782169733297973993489),(1437,12616794140),(1438,15237276342003666550819),(1439,732894658104826098746225098777),(1440,84628386293598462681448465),(1441,21103644608692609047026881621257224198),(1442,9445849979405775249528),(1443,1153054010523484333),(1444,1153054010523525293),(1445,141300197212272),(1446,1153058409174196425),(1447,3023177),(1448,125354526810136),(1449,1720444884228038718),(1450,136904701567177),(1451,35738222026792),(1452,21103644608692609157716357112402395142),(1453,140754267373725),(1454,16779067607),(1455,141295700803648),(1456,141294761148495),(1457,1884348),(1458,1884333),(1459,28412966746631784064270356),(1460,11678310503),(1461,9187564044320858873880),(1462,140752253591678),(1463,314470925933212749247818432560),(1464,141295700533312),(1465,123314344747336099095494722),(1466,193520556695584),(1467,1080995317913796785),(1468,572017632124526662),(1469,1067481769916973168),(1470,76775645036654204836135110),(1471,130303738642532),(1472,14093884482798926438459),(1473,127008090284233),(1474,402911603716841538615788654583819077361684),(1475,1932097572764876832),(1476,103915391909916),(1477,131956697071701),(1478,1008892082800304153),(1479,12683935772),(1480,136904567349449),(1481,15302369445),(1482,1067481769178407024),(1483,15436406807),(1484,1867924),(1485,732945131901493142084261191688),(1486,125354795245596),(1487,130870057148278909912162312),(1488,130568674500338612504813641),(1489,1531270607986597908),(1490,1657386792259280944),(1491,141300197212256),(1492,12684099612),(1493,1261038684137005063),(1494,96718751334931471333171241),(1495,1008897032951955500),(1496,1053962173800874068),(1497,103914049601560),(1498,96717644530288698228932637),(1499,12986944727638283100177),(1500,17114341526),(1501,84627205701977745270145041),(1502,864785694038827049),(1503,1153061709118554207),(1504,299612925157333124148669841433),(1505,17114341542),(1506,1067438881110786076),(1507,1067447677203808300),(1508,77380144799411771899715744),(1510,2454429073217281910647686554689561),(1511,1153058959735431388),(1512,1153042463503401045),(1513,314473343821745466103629717545),(1514,30908039862724988564840992136554061849),(1515,12752044187),(1516,49187399129987718734556306274326429704),(1517,227054990180374),(1518,1153061708313116865),(1519,14228070440),(1520,137454121869527),(1521,774681262677172264),(1522,13909137799641668452400),(1523,9261333004022728589352),(1524,564532698138107373520033136656),(1525,11611177117),(1526,15369347229),(1527,99135754491495030974652441),(1528,123157919563804),(1529,96716463916146682937679889),(1530,96718751334932021089001513),(1531,96717644530287598515912729),(1532,3164318368661698062457567396986896),(1533,1153061708514549982),(1534,125906699264021),(1535,633898146676459638310772990149),(1536,16779067611),(1537,1148554807130685600),(1538,4169432578455213834248),(1539,1031427679834177564),(1540,136904835899580),(1541,136904567431369),(1542,84627943648315082530856985),(1543,89466045341268206191714312),(1544,89466044926932641957191688),(1545,732945130130569678362230595592),(1546,1720444884026662999),(1547,886442448789753112646438936646),(1548,2892057),(1549,1022435876964696212),(1550,14456936645532034035208933836733857796),(1551,84626873593025476553809925),(1552,1080995317913796775),(1553,15436619926),(1554,72846488485888830138253452),(1555,1153061709118038183),(1556,1121518367436087494),(1557,3023169),(1558,96717644530288698296041503),(1559,619039238763389849583985402004),(1560,1153058958862778565),(1561,13613989893362535497760),(1562,1153054011127726206),(1563,89464679944441726964629529),(1564,2892105),(1565,17114800344),(1566,136904030486717),(1567,136904030486676),(1568,2292179711696774761222180664901661),(1569,1126036811141521596),(1570,9445764413761634385978),(1571,126939609415521811590152224),(1573,1212453),(1575,1884313),(1576,314470925711887851907893633044),(1577,1148555360645005502),(1578,137454121885915),(1579,2941271),(1581,11843318662559813140528),(1582,16712081640),(1583,12483239994),(1584,14295711802),(1585,16712081637),(1587,12483502138)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2478301,get4 s2478301 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2478301 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa2c41f8acd1045 0x311442182670502 0x213c1538663017e 0x31843f488490bea) (w 0x215463387c9012a 0x2fe425880718be 0x1a82153c11d092d 0x80c2df43978cc6)) (q (w 0x1886303862a8c3b 0x1a363b486ef07b1 0xabc2df484589d6 0x212e0a28968855f) (w 0x18b2429ca8d1045 0x17224b4c60908ae 0x14cc2e64a078ae2 0x26541674a8d8726))) (q (q (w 0x11bc14884a11533 0x212a566c6450c8e 0x7dc5724bcb925e 0x16a2572c5e70bba) (w 0x7dc2e145a98a92 0x30522e1c5e70bba 0xa441634c459366 0x2c961cc8b249893)) (q (w 0x17ba626c4570799 0xeb41e54c598982 0xa6410582ce98bf 0x13ac48a87188417) (w 0xfa42844c61863e 0x1426133898c87d3 0xc2632c28b1319 0x1372633c6870d32)))) (q (q (q (w 0x24f431e4c698602 0x90c12382910146 0x2b540938b06927b 0xdac1824ad587e2) (w 0x31b61c984a098d7 0xb42637c21f05b1 0x31c60a282190496 0x2ada639c0b31299)) (q (w 0x144458d4c758b3a 0x14442ce84ea9637 0x1cee39d83d898ef 0x31e628d83090645) (w 0x248a63dc179186d 0xc92491c441010a 0x293406047358e6a 0x16644d34c7d8596))) (q (q (w 0x10343014c7f8b42 0x25e04b89289903 0x11ec2ce830916f1 0x1e4e3c980c29907) (w 0x55c0a58af318dd 0x192c09289ea8297 0x55e1568a1f0bae 0x305a2ebc0770489)) (q (w 0x11c44d34c1788de 0x196c3004c6f88ee 0x321e29c8602990b 0x2492644c6570bfd) (w 0x2d3c1924c8b8512 0x26cc24f4c8d8b9e 0xec44d24c8f8c76 0x32462a0841c934b))))) (q (q (q (q (w 0xf32649c92f0e35 0x27aa64ac3ad07f2 0x101c00b49eb815a 0x19743224c97882a) (w 0x14dc56c4c99890a 0xbde00282f695b3 0x10b458282af0c89 0xb645688a18855f)) (q (w 0x326250cc2ad05b6 0x16243174c998b6a 0x14dc4904c9b88d6 0x327629b89f09243) (w 0x1a024f1c65113c5 0x1c3417946db8db6 0x11cc24d4c9f8cee 0x3c42514ca1888a))) (q (q (w 0xfec4a64ca381de 0x11cc24f494d815e 0x9b412c4445888a 0x2f863078be0994b) (w 0x24d250ec8ab1439 0x11d442249359156 0x1fcc1aa48458612 0x120430786488fe7)) (q (w 0x5141258a64994f 0x215414b886c9953 0x1f1a42ac2770502 0x14442764cab842a) (w 0x1da437783da89db 0x32b623a859d09da 0x32be1c483870c89 0x70a658c64f0bfd)))) (q (q (q (w 0x19944304cb383f6 0x1994330886a996b 0x9141488a16996f 0x32b43b280a30f3e) (w 0x8ea3b2c59d09da 0x8544174cad84fe 0x61c49e4cb990c2 0x1d9623a87650b3a)) (q (w 0x22e249ec64f1079 0x193c4724cbb8cc2 0x32fe33088ce997b 0x982660c4410c59) (w 0x1fea661c60b04ee 0xa5c4874cc5812a 0x99c13b80bf1702 0x332613a823a998f))) (q (q (w 0x18e2665c13f0f85 0x402666c2990b4e 0x1722080c5110b3a 0x49c24847638ec6) (w 0x2efa667c6470c8a 0xa342364cd18b2a 0xd4c2ad86290c56 0x191410185bf069a)) (q (w 0x29ba669c6050c92 0x1cd617583930e6a 0x1562537c74f0939 0x2b6a2acc597036a) (w 0x48c1214adb8c22 0x145449b4cd5848e 0xe540a384a2926f 0xed405983f299af)))))) (q (q (q (q (q (w 0x336e51f83d899b3 0x29c266ec30307a1 0x4e422587330112 0x146c2ce88448e67) (w 0x9c44af86fa94e3 0x1bee03b83cc84e3 0x257e5798b0700ad 0x2df41a6855b18d1)) (q (w 0x9c2583c4bd0a0a 0x2d4a138c2a30c16 0x15f4315479f8f3e 0x18c45f3862c99bf) (w 0xfcc19783ec97cf 0x3386220849a865f 0x98a671c30917b5 0x3a41a987251966))) (q (q (w 0x22ec1d688c68e4b 0x254e12589529967 0xd52672c703059d 0x293405e4ce7915e) (w 0xe4c28d831e99d3 0x33b62c0862a99d7 0x18b2677c2fd079d 0x6f41314cf19666)) (q (w 0x33d62a188e499e7 0x68a67bc66113a5 0x291267cc51d0432 0x22ac1aa4cfb8502) (w 0x33fe423835499fb 0x2d22680c82d06a9 0x18343a34b498cd2 0x2dfe5bf8bc68e8f)))) (q (q (q (w 0x2dea4c4cba71311 0x16045ca4b7b8afa 0x2f1e2c18c9c972b 0x1342196c5850659) (w 0x12f439c44d1897a 0x1c9630a87248e73 0x2fca5ddc24b1775 0x92c55d4bf38496)) (q (w 0x327615e8ad09577 0x1a7a288c51118e9 0x1fc45fc413d827a 0x1e6612687988d3f) (w 0x327a158c65b0561 0x17b437d47f185c2 0x2d0e1bf8b428df7 0x31ba5fcc00d1839))) (q (q (w 0xdec5924c1d86fe 0x31be1c08c7e964b 0xaba0a5c2830295 0xdfc5ac42af86a6) (w 0x1cd6292873496b3 0x55a5eac0ed17a9 0x14cc1dd41578bb6 0x8bc02682328777)) (q (w 0x8ce125825a845f 0x2f5212dc60f055d 0x146c5d042af838e 0x27422b86288bb7) (w 0xbf42078c1a9743 0x17b426e4bd59416 0x1d0e071874298eb 0x6f42bd85af0ad1))))) (q (q (q (q (w 0x1db6296876c98ff 0x1a8264fca7d188d 0x15246404d038ce2 0x332604d8cc89a0b) (w 0x17e2683c475191d 0x1c2438d4d09849a 0x34361d886e49a17 0x2c32687c5790c55)) (q (w 0x38c1304b0d8abe 0x1243ba46158c2a 0x50c00c80c08093 0x34462bc86308eeb) (w 0x2b962a18ae509b9 0xf44394854518e9 0x2f462318bd098eb 0x14c42fc89e1167d))) (q (q (w 0x40c034803e93c3 0x29c4410403f81fe 0x6c5624d13903a 0x234432e88e2958b) (w 0x19644324d1591ce 0xdc43164d1790de 0x193c3028d198c56 0x101420c83129a37)) (q (w 0x235c296888c9a3b 0x149c29988889a3f 0x344c40d4d1f9a3e 0x344e40b880d102a) (w 0x216c4378a7110d1 0x233a690c86510d6 0x2682691c8170432 0xc1c5844d258c16)))) (q (q (q (w 0x24544b58c7703e2 0x22d429588ba9613 0x12ac3224c779026 0x44405e44ab894a) (w 0x104c1ff83129a4f 0x250c64083129a53 0x198c231862c9287 0xd445ca81c29a57)) (q (w 0x8ea696c34f00aa 0x19446574d2f80f2 0x93c1644d318c0a 0xe141c48aec9a67) (w 0xd442f88a1a95db 0x139c5b14d35869e 0x34e61a78b949a6f 0x98a69dc1930491))) (q (q (w 0x34be30582771a5e 0x131469ec1850471 0x35060c982429a7f 0x34bc69f8281057e) (w 0x34e462e853d1a62 0x34b4453805500a6 0x2bb402a8d409a5b 0x34b450d4d2f857e)) (q (w 0x2be2696c34f06a2 0x197c5ee416182c2 0xe1c1c48bdc95f3 0x34e61d883d097bb) (w 0x34b66968d351155 0x226269acbdd115d 0x2846564d3f99b2 0x35061268810995b))))))) (q (q (q (q (q (q (w 0xf3426c83350605 0x51c354433587a2 0x2b1e563850c9a87 0x97a6a2c18315a5) (w 0x9dc11d4d478386 0x1541a88d469a93 0x1f4c66487f29a8f 0xd441a48145027e)) (q (w 0x11d469f4cc9869e 0x18bc2208cc9093e 0x34b41c283870c16 0x34fa664c28b113a) (w 0xe1c66488471702 0x34c4457889d070a 0x26c11d4cc9914e 0x352e04a8d449a63))) (q (q (w 0x1bda6a6c6f71129 0x17cc44a8d4f8502 0x1c9c3f94d519156 0x81422e8469113a) (w 0xd241c485e30c62 0x34b41a783510706 0x354442f85f3112a 0x354e45588a70a1e)) (q (w 0x264c5d68cc91059 0x1e443c7896b1202 0x354c3338d090f0e 0x182c42388a70a1e) (w 0x228447f8d5110be 0x8b2664c8ab0be2 0x204466485e113de 0x15402783830712)))) (q (q (q (w 0x17c44508d2d114e 0x33262f48d511156 0x9bc509850f1549 0x60c416822d041a) (w 0x22743f98811129e 0x18ac317866708d2 0x13c1a883491992 0x34b4453834f00aa)) (q (w 0x17c445085f3112a 0x33266a8885f1156 0x178c1d886250669 0xe2411a822d1426) (w 0x15402783830692 0x17cc44a8d2d114e 0xcd6455828b1aa2 0x204410685211549))) (q (q (w 0x1fcc1338d5110be 0xd241a78351051a 0x1ce4451828b105a 0x22844538cc9066a) (w 0x227469688ab0be2 0x178a19ac8a70cce 0x33241458335045a 0x15402783830712)) (q (w 0x35046a88d2d114e 0xcd64558d5110be 0x60c11c82731a5d 0x19bc116865700a6) (w 0x150c2f080550bba 0x229c1c18389066a 0x8b2029c04f1a5a 0xe2433085e316ca))))) (q (q (q (q (w 0x229c02a804f0706 0x177429e83351a5a 0x229c1c183890cc2 0x284e16083351a5a) (w 0x24645b2c5f51129 0x19bc02988a11993 0xcd44538a1310be 0x35061e289709a5f)) (q (w 0x180420e82810c62 0x19bc2ee85490932 0xe0c6968a1310be 0x34bc45383350712) (w 0x30a45b248a787aa 0xe1c4538d2d9132 0xcd402988a1070a 0x22846818b64914f))) (q (q (w 0x217c453889d00a6 0x582029c3351426 0x14e45764161882e 0x229e61585cc866b) (w 0x284e45087651145 0x8ec4c680990839 0x29746364aed84fa 0x8442b881390b9e)) (q (w 0x2bb4656882d0fe6 0x1f4c20e824b10be 0x12641a783510692 0x332402983930632) (w 0x29c445183351142 0xf542ff850f0c02 0x284a52ec47500a6 0x297444085470a82)))) (q (q (q (w 0x32ba509c5ff00a6 0x284c52ec8af0c0a 0x284e1c283871a7e 0xcd45b2c5f51141) (w 0x14c53888a3195b 0x2976536889914ba 0x297652e89191129 0x32be5098aaf1139)) (q (w 0x33265098a631139 0x2ec0518193048d 0xd240ad87f30112 0x22541a7805506a2) (w 0xa0416f415b9a06 0x34bc094815a9a5f 0x176c4e086910462 0x15402788a30a96))) (q (q (w 0x25d444c80530b8a 0x7465685ff1102 0x2254657804f9102 0x1f4c125885f1a06) (w 0x34d4509889d1992 0x33243e9824b10be 0x104c027889482b7 0x2f7445786011a06)) (q (w 0x8c65cf8756809f 0x11d44168c6d0422 0x2254614889915da 0xe1c440801d0f2a) (w 0x2274287815b070a 0x2f744578053009e 0x17fc30084250fe6 0x176e1a4834f06a2)))))) (q (q (q (q (q (w 0x228c3b285471141 0x14c20185411132 0x1e5409c85da8f2b 0x13c44e84250fe6) (w 0x17fc1a783510692 0x13e5ee88af0c02 0x106444e8a5d1101 0x180402787d302c2)) (q (w 0xe1c23184b6809f 0x21453d41618706 0x176e11c823b02f2 0x3f444ccc4b1529) (w 0x4a410c85db04ce 0x284e029801d0a66 0x1f4c5098aaf1101 0x217c0ad816102aa))) (q (q (w 0x8c46364155809e 0xeec32588af0c6a 0x7455f81450522 0x101444087d30a66) (w 0x30a444a86010806 0x56c1c283870712 0x14c027885f0432 0x284133889882c3)) (q (w 0x220420e801d0bb6 0x584029821902b6 0x1f4c0a285ff0a1e 0x55444e804f10be) (w 0x150466988ae82c3 0xe1c0b0840d0f2a 0x55444e80530b8a 0xa3411d41558bfe)))) (q (q (q (w 0x554118c09b02c3 0x99c31841558c02 0x15ac3ab890105a2 0x112c1c98c410946) (w 0x22542368881027e 0x298c48c8419113a 0xd3c1a887f300a6 0x18042ff850f0692)) (q (w 0x220431182468777 0x15411d85db00ee 0xeec3e981370bfe 0x1fcc0ad80530432) (w 0xd241a7835102aa 0x22522edc04f10be 0x10342a3862396ca 0x29f45cd801d1102))) (q (q (w 0x99c16887030d82 0x18042ff850f0bb6 0x8641dd87d3026e 0x5543f9815b00a6) (w 0x217c1a4834f06a2 0x556332804f809e 0x8ec0c180990c45 0x8ea0adcd3d0472)) (q (w 0x1540ad83351226 0x4fc6638d2c82b7 0x193c3f9889d115e 0xe1c1a4828d0cc6) (w 0x13c1c2834f06a2 0x14c0aa885f0432 0xcd619a88a102b6 0x26421c2c0850479))))) (q (q (q (q (w 0x27c4c7823d0762 0x211c09f89ba8777 0x9dc3f9889d115e 0x228c14686630c9e) (w 0x8640ad8267066a 0xd441a4815510be 0x13e0278053069e 0x351c03c81d715a5)) (q (w 0x98412f860b0c56 0xa5c67f860b02ab 0xd441a488af0cea 0xa4416085c5069e) (w 0x17e43c889011096 0x1f4c0a289dd04ce 0x8641268531113a 0x56e02788ab00a6))) (q (q (w 0x56c19ac6050c99 0xe243e9884b0522 0x240444e8219070e 0x93429885f90f22) (w 0x56e02788ab00a6 0xcd61c383890669 0x99c13d8aa50fe5 0x14c41a783510692)) (q (w 0x22ac12680530432 0x33fc3058155009e 0xcd44578675052e 0xd3c1a883490522) (w 0x227416080530b8a 0x34c43f94155809e 0xb3c164813f04ce 0x1e44480815b02aa)))) (q (q (q (w 0xd441a4889d0bf2 0x14c10c8531069e 0x55602788ab049a 0x1be461b81791915) (w 0x325c4408d310fa6 0x20b43f984630966 0x1ba41648a5904d6 0x1e643c881291202)) (q (w 0xe0c1c383490bf2 0x864298834f06a2 0x13c455824d00a6 0x22520adc84702aa) (w 0x12cc22e85db8be6 0x13c4558383070e 0x102c2ed46238252 0x55402987990c46))) (q (q (w 0x22aa2edc04f1156 0x3a311c04f0be6 0x5c42ce85a10db6 0x15ac00e85c90352) (w 0xde4203862f1102 0x1b5c3c886e90f6a 0x14c29885f90f1a 0x2252007c04f1156)) (q (w 0x12cc00783798c46 0x50409b87f308c6 0x1f4c3cc81290262 0x182c58b88af0bb6) (w 0xe1c1a4838902b6 0x8641a783510706 0x13c455824d00a6 0x864298897b02aa)))))))) (q (q (q (q (q (q (q (w 0x13c455824d00a6 0xa5c13b8cfe801f 0x14e1a8834f0692 0x18bc0e181d7129d) (w 0x97c02a835108ba 0x33fc02983790c16 0xd2419a88af052e 0x5541488351069e)) (q (w 0x17cc6a6400f801e 0x217c140804f1156 0x3bc24f400f801e 0x14c42fc404f81e2) (w 0x3e007881080a7 0x1c5a02ac30907b1 0x24c42e440ef8d06 0x5561cc8bb681e3))) (q (q (w 0x1a520adc1450dc5 0x198c3004335800a 0xd3e45382ce8693 0x24b405a842d0df5) (w 0x17b418883f713be 0x182c2c5862e86a3 0x1fca1bcc83b11c6 0xe0e234845708ca)) (q (w 0xd6e24f835b0941 0xe1e45d84691001 0x2844249812704c1 0x1ffa1c4c61306a6) (w 0x10dc2f744b38cc2 0xc441a8892d016a 0x231c65988bb111e 0x165462d40b591be)))) (q (q (q (w 0x35c36580a886a3 0x176e3038cec886f 0x2d14230845519fa 0xfa61f482468c47) (w 0x33f231ac3b30e85 0x23a2341c6070c12 0x184c63f46cb87ee 0x14e440c44c18982)) (q (w 0x1bee61883ca8db7 0x1c5e22b846519f9 0x20ea3cac27b1a49 0x11bc31e46238c46) (w 0x1f4e50883ec8f6b 0x532408c3af19cd 0x3c02b414d801e 0xa9600782a480af))) (q (q (w 0x23da416c00f124d 0x3c50f4847801e 0x220600789d490bf 0x2bc2110c00f0441) (w 0x3c4eb4895801e 0x22760078af29133 0xd5210fc00f043d 0x3c1554355801e)) (q (w 0x22860078a448557 0x2cba158c00f0561 0x3c0ab48a3801e 0x229e0078ad482af) (w 0x257a0a5c00f0295 0x3c67d48ab801e 0x22be1d686ca801f 0x1a2c30c87491179))))) (q (q (q (q (w 0x12fc1aa48f78d1e 0x222a489c3c309ba 0x206a493c52d0a2e 0x249e493880d0a2a) (w 0x234378813914dd 0x1194595492d8726 0x257e2da85069263 0x27924bdc21517ed)) (q (w 0x193c45e498f8ad6 0x26ee3278a929323 0x9024eac2911625 0x275e05181870522) (w 0x284e338865b11a5 0x232a50fc1110181 0x345a522c8db0cb2 0x16042aa4a139426))) (q (q (w 0x274c4144a5d88b6 0x2cdc216864494df 0x18ac31685d10af2 0x11044c74a938b8a) (w 0x160422d8bb0931f 0x118c3fa4aaf8c5a 0x2744d04ad39166 0x52e0a588a29343)) (q (w 0x22aa50cca1913b1 0xb64037824303e6 0x64a455c2ad1806 0x16e402b4ad5984e) (w 0x1924323848f15db 0x14c44ee448f912a 0x2bce3288bce95e3 0x2c4e29a85311119)))) (q (q (q (w 0x17ba597c28f163d 0x28c0604b658c22 0x2bc610c8af0976f 0x2f762da853f0bb9) (w 0x18b468c845719f9 0xeb422b86ca9807 0x2f1c50588c516f6 0x1b2e17e84bd0a76)) (q (w 0x1194618c58d13c9 0x312e17f83549883 0x316e29a852b1111 0x339a618c4611861) (w 0x18b263fc46508ae 0x16341aa4c8b88b6 0x28ec656c57d192f 0x32be25e82fd1416))) (q (q (w 0xd52664c2b70491 0x19443164cfb88ca 0x345e306873e99ff 0x33f2692c57d09c5) (w 0x2862696c45b08d6 0x33f250cc6550c0a 0x194c3224d318b02 0x329c67e4d358c0a)) (q (w 0x1a7634e82f29a7f 0x2a326a3c297017d 0x12443264a8d8432 0x354601180569a9b) (w 0x30726a9c99505a1 0x1cfc6254d558aa2 0x5ae026816a9aaf 0x2f726acc60f1895)))))) (q (q (q (q (q (w 0x160c5e38313064e 0x1cc2ef432795b2 0x314a6aec5dd1ab7 0x16041aa4c538c0a) (w 0x20126b0c8331abf 0x18aa52ec7e514ba 0x1cc1d44d6384f2 0x2c642ee85df13d2)) (q (w 0x1ce25e8537178e 0x3596307848b0c89 0x359e2c2857719f9 0x5760ae814f00ad) (w 0x19326b4c6110d35 0x2bf26b5c60f0916 0x14d46844afd8c1a 0x15fe2bf84e29adb))) (q (q (w 0xc9a039c58300e5 0x92c40a43278ca2 0x2843424d6f90c6 0x31663038c588d0b) (w 0xed405987d30105 0x20c5088cd88fa7 0x18ba6b8c3b50166 0x24bc5c04d73943a)) (q (w 0xa5c6bbcbb51aeb 0x2c1e29c8b069af3 0x232a5ccc0911731 0x35f64598d7b8bea) (w 0x12c08d8025018d 0x8344878b809aff 0xa2c13b883b017e 0x27ea6c0c26710aa)))) (q (q (q (w 0xf6c05182450522 0x127c3a58a3f12d6 0xc045e343db8896 0x3616099849e9b07) (w 0x361e317858b0ce9 0x36264188b811045 0xd526c3cd870c59 0x115c23283bf18b2)) (q (w 0x362e1b58d82877f 0x1a041948209059d 0x36361068aa48653 0x363e3fb8b810fd1) (w 0xf62389c37d0e25 0xa6c6164d9188ea 0x364e13c8b1e985b 0x3656096813b0d01))) (q (q (w 0x26326cbcbad1099 0x17cc4594d9984ee 0x36762f988bc9b37 0x367e126820d05a1) (w 0xa2c13b8d971065 0x17042824d978476 0x27c425e8bc70afa 0xcc419c8337030a)) (q (w 0x8f46bf80c70516 0x46c12381910476 0x366415f8091048a 0x2ac12382450322) (w 0x36860fc81928b83 0x3fa6d1c24904be 0x151426f4da588b6 0x441ef4da78b06))))) (q (q (q (q (w 0x9bc6c64da9801a 0x36b618487ee9b57 0x11ac6734daf8ffa 0x18b42c186749b63) (w 0xb1424f4db38c5e 0x10443fa42c58c76 0x182c6b14db59002 0x161c11081e49ac7)) (q (w 0x36de22d835483cb 0x348c5b74db98af2 0x2c2c6c74dbb919e 0x27c6a44b0b9472) (w 0x36f611887f51616 0x2d0a2e0c5c1189d 0x36fe31c8ccd0b46 0x1e3a49dc3091275))) (q (q (w 0x5ac15f4dc19326 0x11cc221416b8236 0x370e1c584a28887 0x367a1c1c3830fe9) (w 0x1ac4404dc584de 0x2bc6e3c0cb0192 0x372e2738c4e9b93 0x20026e6c2770471)) (q (w 0x373e1188d81027e 0x276a6e8c0ab0191 0x367c6c449db85fa 0x2c2c133828b027e) (w 0x372412682310476 0x1e1c3c8896b1202 0x2eb2585cd490b82 0x22c44178b81125e)))) (q (q (q (w 0x14ec6574d899092 0x2e0446188851182 0xa5c5da86ff12d6 0xa2c6c485f1017e) (w 0x9342f98dbd0476 0x35245858dc91ada 0x204a585cdcb0b82 0x323c220844b1252)) (q (w 0x201c3f28297027e 0x205423a8d490462 0x2c2e2e08b0b1b92 0x2c2a657c5950c79) (w 0x2446e44b0b8122 0x200409f83da9b13 0x231c23a88bb0462 0x25dc16643db9b12))) (q (q (w 0x27c6e7823a92ef 0x207c6c488c707b6 0x24c21edc5c11616 0x31641e6893188ae) (w 0x17cc430809f0762 0x17041ed886910da 0x2ac4cd43db9b96 0x1bd414b825901a2)) (q (w 0x365c6a486ff109a 0x8ec1338817049a 0x21944688d9b013e 0x29c441c43db87b6) (w 0x229a585c8311052 0x8645b748a7815e 0x36f63b287fa9b2f 0x25ac2768aa7142d))))))) (q (q (q (q (q (q (w 0x218a553c59d122a 0x34861878d21114e 0x86409f826b121d 0x230c46287f71462) (w 0x301c11c490f852e 0x36466d78d909b9f 0x128465d83931105 0x264c6c8813f12fa)) (q (w 0x11d44fd87a30dde 0xc3c4538d13121e 0x321c5cc4d91852e 0x180433082311b22) (w 0xf6c2e08d99017e 0xccc0b580cc9733 0x180c05788a7048a 0x3364878814815f))) (q (q (w 0x5ae3fe8dbd0ffd 0x25f440982191975 0x5ac09f826b059a 0x1e943d189011326) (w 0x2bc066847513f6 0xa5c5cc85410a8e 0x8c43018d99017e 0xf6c2e086010cc2)) (q (w 0x27c61f8928819b 0x34846438a7682d7 0x219c3b28862921f 0x15042a380af10d2) (w 0x33465b8861121e 0x8c4330816b1b32 0xf6c2e086010c06 0x33625f8568815f)))) (q (q (q (w 0xc3c4538ab7117d 0x243e466859d110e 0x1cac276818d0d0d 0xc642a3839b1196) (w 0x4ec096835d121e 0x1b4c36b82cd0b9a 0x41c3d287a11202 0x226c466859d1462)) (q (w 0xa5c10c850f0f72 0x321c6bd412d84d6 0x22cc6cc884d025a 0x32fc118816b0ff2) (w 0xf6c2e086010c06 0x2be0578865102e 0x34b2096c1790709 0x9ec316862b161a))) (q (q (w 0x24405580ca86bb 0xe162f98ab88197 0x1b121edc6ad0f19 0x33d430144ed815e) (w 0x17d43a588db1512 0x226e18483dd147e 0xc3a487c5c10195 0x366415f43338666)) (q (w 0x91c0ff80250096 0x224444d80a3048a 0x112c437813f11c2 0x229c46482311006) (w 0x13b448786030666 0x2bc46988bd0b82 0x22f42768603155a 0x2a5a199c0af0b82))))) (q (q (q (q (w 0x13b42e08333190e 0x20f2199c0af117a 0x99c552820d0516 0x20441e744ed849a) (w 0x12f417e832d0aee 0x224447088db17aa 0x143c29a85210a56 0x4fc57888e509da)) (q (w 0x234c12682311006 0x13b604f823b04ce 0x2084276816b11cd 0xccc057886f0b82) (w 0xcce20f88ba815f 0x142a276c28b0ea5 0x17062ca850b830e 0x18ac22d85790aa9))) (q (q (w 0x18aa408c62d1a32 0x38c6d2489b89ae 0x237c291888e914f 0x3bc186490f91fa) (w 0x182462583d081df 0x36cc1a385eb061b 0x4ce0998d429253 0x2ab6106826f0591)) (q (w 0x2ade29d84bd13dd 0x31b25ccc5431141 0x33ea54cc2191532 0x18c2514bd588ae) (w 0x32fe50e86749977 0x3d267ac47512f9 0x2e6202ec4a300ba 0x15044e84b998cc2)))) (q (q (q (w 0x116c2bc8bb09a43 0x350e3168d190c56 0xc2a6c8c6611345 0x1bfc1c98399122a) (w 0x11d423c82cf069e 0x18e26d2c59d0432 0x4fc6474daf98de 0x115c6254dbd8896)) (q (w 0x37562bc83549ba7 0xb2a3a4c7491b0d 0x229a6ebc13f04de 0xdfc31e48a784f6) (w 0x2654166463d8702 0x376e10a8dd99512 0x51c16780650945 0x361623c8d84828f))) (q (q (w 0x14942b883930efd 0x377608e84928eff 0x3492626c3af1899 0x16246ea4d25897e) (w 0x377e4b58b529bab 0xb126f0c2891319 0x11cc31d42c588e6 0x182c13d869a9bc7)) (q (w 0x379e3ab84a29bcb 0x11ac6f4c5910c5d 0x18b46dc862a9bd7 0x1f726dcc6611936) (w 0x11ac6db496d92da 0x37b623c8c6e9b6f 0xe4622483910945 0x18b20acc1590439)))))) (q (q (q (q (q (w 0x876220844b0966 0x77e2c081bd03bd 0x11265e78d8b178d 0x350a259c51d1b49) (w 0x30a6a1c60b04f6 0x37b431d4d8b802a 0x182c4fc4da58c72 0x1a5e34b873093f3)) (q (w 0x2e8c18e839d0042 0xef425180c300c6 0x37b62c6862e8043 0x99c1458cab0591) (w 0x37be2f987e09957 0x34642198b0d06a9 0x9dc661862b0c5a 0x37ce0578dee9be3))) (q (q (w 0x376c3eb8b4d0f9d 0x5c09f8d770c4a 0x5a43e187c7017e 0x99c146828b04ee) (w 0x37cc05787d90476 0x160437e83549beb 0x182c3158d1903ae 0x23b459c8da49bef)) (q (w 0x15c44b586eb1326 0x1c04383813f0856 0x1f0c3e380bf0dfe 0xa3414582771956) (w 0x1e9c3e6823b04ce 0x1f646fa87c50fb6 0x2d543ee4cab815e 0x11d425987cf0fae)))) (q (q (q (w 0x4fc1378dbd1bb6 0x60c3e380950f86 0x2bc3ec87a70fa2 0x365c313896c8967) (w 0x9dc0b480bf002e 0x12cc11c8267051a 0x37cc0578b51015e 0xb9c6d744b39956)) (q (w 0x2bc25987c492db 0xa5c4c180be8967 0x5843e14cab8522 0x1f6465584b30896) (w 0x112c3e18095015e 0x2bc3ec8cab0966 0x12ce10687c682c3 0x37d6133828b0592))) (q (q (w 0x11ac6fcc5890c61 0x36e63308db913ea 0xe3429e8dbf0fb9 0xe2c3e785dd19ae) (w 0x18e425185a90b2a 0x25ac4c98c8f0fae 0x1c1c09f8d770c4e 0x1f0c05f86f90dfe)) (q (w 0xa3413b8df502d2 0x1f643d387cd0476 0x36e26bbc6611956 0x2e645a84db9851a) (w 0xbc0148b429bf7 0x18e466680fb0b46 0x1c043ee896b0d9e 0x1f1c5918dbd0dfe))))) (q (q (q (q (w 0x37ec133828b1bea 0x1e9c3e68d77010a 0x1f0c225813f1956 0x37cc3e287d91b72) (w 0x58605781610fbe 0x2bc6bbc24d0f89 0x2c8c3ee416182c2 0x335c1c687df1b7e)) (q (w 0x100c25187cf0726 0x1f5c6de896b1326 0xb3466386ff0e0e 0x4fc225820d187e) (w 0x5a43e187c70df2 0x8ec133828d0516 0x32ac3ec87a70f9a 0x1be26f9c7c51a92))) (q (q (w 0x25142f785ff0c32 0xfcc0c9850109f6 0x91412387d703fe 0x1dc03d846f08ea) (w 0x2540b487c31b7a 0x1f846f98cab0fb2 0x1f7a0b0c0af02c2 0x2a24172838b15ca)) (q (w 0x2a0227dc3bd0946 0x1f12359c0770d66 0x4320b0c0af02c2 0x2fcc0038361041a) (w 0xef416882cb17ea 0x1b3c47c870301f6 0x22412586bf0d82 0x18d622d863495cb)))) (q (q (q (w 0x1efa5f9c9950595 0x36fc46f4bf58be6 0x178429b85f310f6 0x37ee5fa86390b2a) (w 0x20ea6fec5f3118d 0x8343b64dff8be6 0x1c742d286869c03 0x16961ce872d0e56)) (q (w 0x35ce30586351ae5 0x176e5a285db1a59 0x2362701c31d0b49 0x207c10289b71bf6) (w 0x1efc43d88a90b4a 0xb3c41d858b0b8a 0x51c6c2897d0886 0x51422584a30716))) (q (q (w 0x237c66686a49bf7 0x28c06c8a050d9a 0x1a4436880bd01ea 0x11b44478737085e) (w 0xd5c1c6835f1746 0x51c23788c71bf6 0x25f467a8d850946 0x2243df88a90886)) (q (w 0x20043b981450896 0x237c49083328e6f 0x33d63df887b1b7e 0xbc446c854515fd) (w 0x56400e8cf5111e 0x323c31c847903ce 0x30c1de805f05ca 0x1d5c3a6869111f2))))))))) (q (q (q (q (q (q (q (q (w 0x2fc3058d870e6e 0x22a40a282cf0ee6 0x112c0b080890f7e 0x17cc41d8ab11002) (w 0x2e8c70142f18b8a 0x110c6c284a300c6 0x1b044c983bd0186 0x1c04381870711f2)) (q (w 0x21ec454814505e2 0x112c0b080890f7e 0x171455885f31002 0x1cac104868685e3) (w 0x2e8c18e839d0042 0x36142518147000a 0x264c16780c3077a 0x1e8c480869111f2))) (q (q (w 0x171417887a50f3a 0x2243df88a9028a 0x17cc400844b02c2 0x86440f40219562) (w 0x1cae0a282cf05e3 0xe4431c806318dd 0x30c2218d850946 0x1c0c38386c11326)) (q (w 0x1efc43d81450e56 0x200422581610112 0x17cc01088e31562 0x2a2410c83348e57) (w 0x30c1de8d85028e 0x23e44c982cf0416 0x1e743d189010d22 0x84471872b0f4a)))) (q (q (q (w 0x58404488a9028a 0x2ac42f988010896 0xc746d285a48043 0x128c1b080290417) (w 0xef406184431b0a 0x23e4360899301f6 0x1c0c383896b0d9e 0x9bc6eb86ff0e02)) (q (w 0x21ec45481450042 0x112c0b080890f7e 0x8655885f31002 0x8419ac24b103d) (w 0x6aa010c1610be6 0x23645558921121e 0x7465489b70d86 0x3d2395c3190112))) (q (q (w 0x1a443688c1f0066 0x1cac1618ae48067 0x22445481451952 0xe740198de68587) (w 0x1aa434387310d32 0x1b3c3a7805c8067 0xcc09a86bf0d82 0x19d42e2881f0586)) (q (w 0x20041ab8d190112 0x3442198d2d08da 0x2c0c3058cc31b0e 0x17cc45480bf1076) (w 0xa6414d82970522 0x5840a28bf50042 0x18b430588528067 0x2fc6f2880080bb))))) (q (q (q (q (w 0xa44019844b0be6 0x2002019c021052e 0x182c04482c38d36 0xb4448d80f68d33) (w 0x1a64161872b84de 0x182c66180d1028a 0x17cc05f881f041a 0x58401082970522)) (q (w 0xc63340338066 0x18bc0718cbe8587 0x20043058cc306ba 0x110422585f3017e) (w 0x8414b82910066 0xce12783348043 0x82a010c1610042 0x30c1de8ba305c2))) (q (q (w 0x247c105cbab0c7a 0x30a34cc4a30886 0x128c34c8063123e 0x23e436089931b0a) (w 0x1c04381870712d6 0x18e0a282cf0dfe 0x25ac47c86c10415 0x110c37f87010e06)) (q (w 0x3364462420b8946 0x1ecc4a28b230a02 0x86403b807b048e 0x20140c18aea8d33) (w 0x127c23784750d32 0x1cde11d8239028a 0x79c34a896d02b1 0x18e423784730d32)))) (q (q (q (w 0xb840028c8f13f6 0x23e431e80c3077a 0x1d5c3a6896b0d22 0x247c0a287370e96) (w 0x323a002c0630476 0x8643de415988f2 0x182c3d68cf70f56 0x1cde60c80c28d33)) (q (w 0x1403280610f25 0x18c48f81590d32 0x247c1054005828a 0x323c23c87071326) (w 0x7a45d18dbe80c3 0x1afc37a896b11f2 0x2a406b8a730d7a 0x11d423c847306fe))) (q (q (w 0x23e41de82e10d6e 0x1b340548a730d7e 0x86419486a50d6e 0x11e41bf8b570412) (w 0xb3c38d8c8f08ea 0x2fc0a280610ee6 0x5142518005123e 0x2f40f388fa80c7)) (q (w 0x1d5c4b586910c72 0xdfc48f80630e96 0xb3c647847508f2 0x1ea2031c14500c2) (w 0x1843b980631562 0x1600280bf028a 0x86c1cc8a47059d 0x264c65d80c280c3)))))) (q (q (q (q (q (w 0x18e38187070d82 0x18c02f8737028d 0x160a28005123e 0x20e40eb86f31729) (w 0x331202fc60b043a 0x91c0c381a30a4e 0x1b0453e80bd0146 0x2c9c10c82cf0e06)) (q (w 0x51411d8239180e 0x17c5f540658896 0x18bc032821d1072 0x2fc02e860b0cc2) (w 0x2540b4405d8882 0x8ec12980af002e 0x14220891f00ba 0x3392002c1610042))) (q (q (w 0x5145a082170d82 0xa5c4b180be80bb 0x16002805f8522 0x20743f286611021) (w 0x5140ac820a80cb 0xd5206bc7071326 0x6142be858d0e4a 0x51e220862f0472)) (q (w 0x79e04280d70c16 0x7440d6807904c5 0x16c220862f0ad6 0x1b0406181e700c2) (w 0xb3c38087030dd6 0x182c0e38145042a 0x35a030c23b010a 0x19410682cf028e)))) (q (q (q (w 0x21430581c7028a 0x182c030806500ba 0x962030c23b010a 0x8ec04280bd086e) (w 0x264c0cf89fb0886 0x1c1c37a896b0d82 0x9a416586ff0e06 0x1860a28061017e)) (q (w 0x375c032c06301ad 0x184044844b028f 0x584002805f028a 0x92c59d40058042) (w 0x35bc2808cd880bf 0x91c03d89450f66 0x1cca030c23b00ee 0x206440681d18726))) (q (q (w 0x64c6b7818316aa 0x2c8c40e41e7900a 0x2ea0f3c19303ce 0xb846d28695001a) (w 0xef41c8802d0052 0x1b044c9829d01f6 0x1c1c4b586cf11f2 0xb3437f87010e06)) (q (w 0x112c0ac82151bb6 0x20720f4c26b028a 0x71c0f481851732 0x11d403080bf03ce) (w 0x36f4237837f08e6 0x914123829103fe 0x8e4042805f00ee 0x84002824b0476))))) (q (q (q (q (w 0x17cc400400582c2 0x2240a281468043 0x37fc6a3805f8896 0xa3413b80210516) (w 0x18600281610066 0x189400e8a4b0c01 0x1f9400b820d1826 0x1b045c78277051a)) (q (w 0x99c165870314fa 0x363c13b80bf052e 0x51416586ff12d6 0x9dc05f829704ce) (w 0x92c3f24147851a 0x29fa0a3c28d028e 0x22414b814500ca 0x189427a40658896))) (q (q (w 0x9dc0f3c017103a 0x194125880503d2 0x112c647837f08e6 0x2fc14b81470112) (w 0xa2c13b816900c2 0x2bc0a28005051a 0x17cc468400582c2 0x2fc2032c00500c3)) (q (w 0xb3a105c7f9051a 0x11ac6f6421b99d2 0x82e002820a843b 0x233c6918527120d) (w 0x7fc0c381931646 0x2ebc03b8245048e 0x20cc14589e70476 0x186400b4329902e)))) (q (q (q (w 0x17fc25e89450bde 0x91c2a381ff0326 0x1dc03d8185048a 0x233a21bc23b0472) (w 0xa4017854918de 0x4ac07d85ff01aa 0x18e422086250e56 0x25ac3dc8875002e)) (q (w 0xb1c38086cf0dfe 0x4dc40b820d04de 0x71c21b8277109a 0x1c0c3608a65110e) (w 0x9bc1068437858e 0x205c04481370652 0xd9c0fe891c8653 0x205a0f0c1e106e6))) (q (q (w 0x5a465583290496 0x14032820b01da 0x178a002c0af02c2 0x14d40d540659b86) (w 0x35dc3f04161803a 0xed405983ec8417 0xd9e13a8ab08653 0x1f92045c08b1b15)) (q (w 0x3447d437384ea 0xfb6139897e801b 0x18cc16083b90009 0x67406b884a800b) (w 0x254400419d80ba 0x14060bc8dcc8887 0x1f8230cc297017e 0x1234ac24b049a))))))) (q (q (q (q (q (q (w 0x140400246198c32 0x264c27d87ce8a03 0x1c043838b4d11f2 0xb3431286270fae) (w 0x112c37c87db198e 0x1f0c0b4817f027e 0x279c133828d0f8e 0x66c6f98239010a)) (q (w 0x18cc05783b90496 0x186400281790582 0x36943ef419b8a02 0x3ec4ce8029005e) (w 0x10ac36787db0c4a 0x4fc22586f912d6 0x5a437f870102fe 0x37d404287c70f86))) (q (q (w 0x8f44f38267051a 0x140bc83b90472 0x66c28080bf0c32 0x18cc05787cd0f4e) (w 0x3f40b444fb8582 0x17406b84410df2 0x8f413380850e36 0x18cc05783b90472)) (q (w 0x186400281790582 0x3f6280819b09f6 0xb0431980af0f89 0xee40f3419b81fa) (w 0x2144f3880503d2 0x11cc05f837f047a 0xee411c81471b7a 0x66c11c828d02d2)))) (q (q (q (w 0x5e41608633015e 0x3f42808619000a 0x51e4d98c6c81fb 0x18cc05780fd1bdd) (w 0x248446c419b8582 0x238c6df82eb11be 0xb845d185a51076 0xef4251849f0be6)) (q (w 0x23e43a7863d058a 0x1b040e4821912d6 0x1c6c42586bd0d7e 0x6740ac80d70186) (w 0x17602e814517ea 0x17422585f30885 0x1a540bc823f010a 0x66c1608633015e))) (q (q (w 0x176002861901fa 0x17cc41d805f0041 0x1a5402e828b051a 0x186431982c1015e) (w 0x3f440f819b01fa 0x2924122405d8be6 0x9dc06bc29100bf 0x140bc823881fb)) (q (w 0x2e340448436800b 0x99c14687f902d2 0x141458833041a 0x1f641dc824b0c32) (w 0x1741608633015e 0x17440b805d00c2 0xf7462b84f0800b 0x260c3e440618612))))) (q (q (q (q (w 0x56614b829112de 0x66e2ce851b00c1 0xc242ce851b09d5 0x19b44ce8b50833b) (w 0x79e3368b208393 0x139c0c38b9700c1 0x1b4c0ce40618b3a 0x91c05183dd0e7a)) (q (w 0xc242ff850f00c2 0x1f5c1a484130f9e 0x186002866312ea 0x1403081c90fbd) (w 0x251403d8d4880c3 0x1f744cc8b50833b 0x82c002866300c2 0x82e20b834883d3))) (q (q (w 0x207a162c00503d2 0x19a170c51f0a46 0xb9c00d8a0f0de2 0x1a946ca802b071e) (w 0x1ad435c86b70e3a 0x11ec23e80a70b46 0x336c1ee8639199a 0x6e1848a3f12d6)) (q (w 0x12c0c382bf0481 0x4c01281a5009a 0x1bfc1668129018e 0x2ac00d82c10dbe) (w 0x18cc6a4823d02f2 0x1efc43d82e10632 0x9bc40f820d1152 0x8c44008c651076)))) (q (q (q (w 0x3622015c8c70122 0x1401580678802 0x17cc16281e902b2 0x7cc0fa82428057) (w 0x33f450e85b30bc6 0x12e42308455105a 0x2202053c6670962 0x2ac06580c90046)) (q (w 0x17cc44784150122 0x7a4162802b000a 0x35fc0c882be8047 0x35240558247048a) (w 0xb0410588df0122 0xae18c80050c66 0x2b46a840cb8be6 0x105441680c9019e))) (q (q (w 0x33c0c88916819f 0xb1610588de819f 0x223c067c091019d 0x14162820b071f) (w 0x33c40d42c58196 0x14162824d101a 0x8e0f480230196 0x32e46f8c0b1115)) (q (w 0x32c1c78417190d 0x33e10a8a068197 0x115467e8a1d0c41 0x125a0f4c16f08c2) (w 0x18a425b82c58c12 0x11f62308628886f 0x66a25cca1d19fa 0x91412180a3030e)))))) (q (q (q (q (q (w 0xf7449c879e8337 0xa4434482470146 0x203440d83090336 0x13ee2fa86da8337) (w 0x25d46b785ff0336 0xb041a484130cc6 0x2074011824b000a 0x8c125866309ea)) (q (w 0x36c041419b800a 0x9ac4c540db8162 0x27a41824501852e 0x93c0cd881e860b) (w 0x26b2011c0230496 0x331411d419b8432 0x303452689528b4b 0x186659488048b67))) (q (q (w 0x1886504893f1749 0x2c1a31ec01d0351 0x29f45cd46899a52 0x5c45ec46998d82) (w 0x19b453181c88d6f 0x1ae634c87028393 0x2d42366cb9f0e41 0x18469487dd160e)) (q (w 0x18cc1dc8a630c02 0x27e2030c0050cc6 0x9dc44d46f388c6 0x9bc680472b9b9a) (w 0x34642be84550fe6 0x1fca39bc62b0c5a 0x21c23a7c58108aa 0x11541aa46898d12)))) (q (q (q (w 0x18ac3168d190af2 0x1823c9c60b04ee 0x17fa030c0050392 0x1433184e70a96) (w 0x2fc27b819c8393 0x1e7614882970486 0x8643cfc6b90591 0x4dc13385a48f73)) (q (w 0x1c0c3ce82cf0f72 0x235410c85ff0d32 0x347c33185f511ae 0x29343b945a5803a) (w 0x1644318479d981a 0x18243f9481188c2 0x1d3c315482d8c0e 0x2044416874f8c5a))) (q (q (w 0x1692416c2670efa 0x18401180050392 0x67427b89108393 0x357c41445a59a92) (w 0x21c6304835490a7 0x293a0e4c1c90c7d 0x20d409b8c0d041a 0x2d8c146828b0ff6)) (q (w 0x2fc14b85f51646 0x2cda31fc6630f26 0x34ac3188d110c12 0x9a4133882d08c6) (w 0x1e4c05f863f04d6 0x1401185c50cc6 0x17fc2878b848c7f 0x5fc163870314fa))))) (q (q (q (q (w 0x20a409b8089041a 0x198c146828b0fde 0x21d65918b62905b 0x181c304881106a9) (w 0xd5247dca6f1052 0x20b443a49078b12 0x9a447d482d9112 0x2fc14b882d04ce)) (q (w 0x8c0e4863f0f26 0x72603080050cc6 0x18fe3ff8d970ff9 0xa3413b80bf0f3a) (w 0x2dec2d987f28f27 0x18b468c857d08aa 0x16ce30586f30c56 0x2044423830109c5))) (q (q (w 0x325a408c58f0306 0x34ac1a386310c12 0x2fc3ce863f08c6 0x198c34487930b66) (w 0x1cda2d9c3b90c66 0x18fe133860b0de6 0x1824379c58d1a01 0x118c69583470c62)) (q (w 0x18fc05f877d04d2 0x18fe33182671022 0x1caa39bc6631339 0x2dbc05f85ff0c16) (w 0x16cc445888d0432 0xee431f87370d12 0x7242d9c6630c66 0x18603080050046)))) (q (q (q (w 0x157c13180790d75 0x1a5c1cd41c98b26 0x173c016835f003e 0x1b5c59c81d50356) (w 0x1c0c38286eb14fa 0x149c2b88a590e02 0x7e0bf820d052e 0x1841afc4130691)) (q (w 0x25942884061800a 0x184575469796a6 0x201414588108e57 0x15523c9cb6f042a) (w 0x18ac68c84550afa 0x2046305827717ce 0x18fc34487931035 0x204405f881d0c66))) (q (q (w 0x141dc8c0b0cc6 0x1cdc39580610046 0x130a030c0050e56 0xa3469546898aba) (w 0x4dc044821a8e57 0x20462c58d628f27 0x20b66d1807d1405 0x2f247dcbed1075)) (q (w 0x263248dc1370112 0x4ec168493f90aa 0x18449f87e092c7 0x3a60748354927f) (w 0x20ea4b2c0611bdd 0x36644b2496d98ca 0x1f8429887c492ff 0x26b611888009317)))))))) (q (q (q (q (q (q (q (w 0xc0a4fcc53b0625 0x23dc04e4a0386de 0x28263298c3091ef 0x1c4a507c60519fd) (w 0x9e40ef40118022 0x1c4e1478dea83bf 0x350a1b8c37114b9 0xa3c2ed4a478f2a)) (q (w 0x7a633381e88bb7 0x35fa4f0c25113c1 0x16c16141238246 0xb0e5c78b3a80b7) (w 0xd72524c6511525 0x50c031435d8c16 0x50e13d8d7280c7 0x3a47bc60511ed))) (q (q (w 0x15b42ac400f8cd2 0x292e1268af08ab3 0x292202dc00b00b5 0x7c46c4a498c0a) (w 0x184015896d0196 0x66c4b280050932 0x25fc05f826b02b2 0x17cc030881f0046)) (q (w 0x259403089ac803f 0x36ba00fc5f3003e 0x24d2065c447089e 0x9dc4f881598e4a) (w 0x98c2b581d28337 0x3cc22080d10c5e 0x3e2079c60b01f6 0x18bc131844101a2)))) (q (q (q (w 0x2ce40e6856b035a 0x3cc042823f02f2 0x9dc305813b0052 0x3e625e8b5c81e7) (w 0x376209dc26b100d 0xd220e9c44b027e 0x9ac0e9444787fe 0x36845eb8cc2889f)) (q (w 0xa4413b860b04be 0x107a4b2c297017e 0x2042f784bd00c2 0x259430582911986) (w 0xed44a249658be6 0x2fa4bfc41f097a 0xb3a4b2c29712ca 0x92c10c81370e2a))) (q (q (w 0x110c01a4715803e 0x41a01ac8011076 0x2004231862f0ad6 0x259400282190e2a) (w 0x182c03088df0a3a 0x4a437c471584ee 0x240440082cf08c6 0x28c45b787a504d6)) (q (w 0xee446f8715017e 0x7c1258219016e 0x1c564b2800500c2 0x17bc527c4bd0665) (w 0x1c541dc8cc30102 0xef252ec0610c16 0x14ec0cd82e50196 0x3034447841f156e))))) (q (q (q (q (w 0x2944b588f90d82 0x86c37f87010e06 0x86409b8089059e 0x7c43d87bf0496) (w 0x20462c85928337 0x25408280ff006e 0x182c13b862f0b8a 0x2544534037838e)) (q (w 0x18bc01a8037126a 0x66c4008463029a 0xad4159805700b2 0x259400288c714ba) (w 0x9dc305871500c2 0xd638a806112fe 0x31bc1de836101f5 0x18e409a847b0196))) (q (q (w 0x1b3c47c86c10c76 0x1c0438180a512d6 0x9ac044821b0dfe 0x92c10c813714fe) (w 0x27e42834037803e 0x165420f84bd0a1a 0x64437f896b0c72 0x1be4094814d059e)) (q (w 0x231c01b880108c6 0x92c10c80b70772 0x21ec3df8005003e 0x279c41d4037817e) (w 0x61c0d1817902fe 0x14ec2f688d90a1a 0x165458e83eb0a1e 0xff431d863908de)))) (q (q (q (w 0x223c4b58a7d0622 0x29fc3ce86ff0e06 0x1400f824b0432 0x1c5401a8037017e) (w 0x2b1a052c06112ca 0x2cfa065c31107fa 0x32c4478a6511ea 0x18ec31c846f0b2a)) (q (w 0x1c0c4b586c114fa 0x53416781910dfe 0xa3423186f90252 0xd401b80a51002) (w 0x86405b83b90e2a 0x14030801f0496 0x207a00fc5f312ca 0x130a00fc01f00c2))) (q (q (w 0x17cc00f40358ace 0x254c5f182d0806f 0x42c00640a5826e 0x3fe4b787e08197) (w 0x238c002827703d1 0xe3a085c061006e 0x18400284e70056 0x1efc170801a8057)) (q (w 0x83446388a910f6 0x18440f8a590dfe 0x1054053401b8046 0x11bc00d888f0746) (w 0x296437f896b0c76 0x238c0028023103e 0x237c03087e1006e 0x26b44b6806700c2)))))) (q (q (q (q (q (w 0x24fc08580bf0056 0x6e03087e1000a 0x2432011c0ab1b8d 0x29c43e7402b813e) (w 0x19e1fc840d0fae 0x61c14589110475 0x1b4c0678b1b0f8e 0x285c55387a10eee)) (q (w 0x29e2ce8cab0fae 0x1f24067c0991a91 0x1a143e1813f0a02 0x1f6c2a387ce8217) (w 0x42c3eb80a714e2 0x147410c80670c06 0x331a033c3970fb2 0x26411d828b0966))) (q (q (w 0x26ac3e187d7027e 0x19c3ef86611b72 0x331a033c3970fb2 0x26411d828d1996) (w 0x29e1cb87d90fae 0xfe404c8c3f1929 0x2c8c3ef8219014e 0x1f543f080670fba)) (q (w 0x10440b540678036 0x42e10580ae814f 0x19c319814d8582 0x66e22e892a82d7) (w 0x86e319840b015d 0x22ec10d819b015d 0x18cc160806702d6 0x5ae3e280678036)))) (q (q (q (w 0x19c00d80a71025 0x6e033881f02d6 0x173a033c28b19ed 0x1b5c26481ab063a) (w 0x1c0c382875914fa 0x5ae2b8817f0e02 0xf2a0cdc58913e9 0x85c4b1421b9896)) (q (w 0xb863338bce842f 0x261218ec60b1b25 0x2844d2438f82f2 0x128461c832287fb) (w 0x234545884a882b 0x1ae44a9441f8432 0x12ce1068a9488f7 0x159e00e82190351))) (q (q (w 0x1c5628d851d1019 0x12ca453ca0307a1 0xec445344b382fe 0xa2422f80a1020a) (w 0x229e09481371002 0x1cfa49fc3f50dc9 0x142c48749638c26 0x5ec0b881a10a1e)) (q (w 0x180c331841c82e3 0x1ecc0c285a51bee 0x9dc11c823b00ee 0x2a620d0c0cf016e) (w 0x1ee2285c475028a 0x20ba2d2c24b04d6 0x2ec4167859102d6 0x18c430386090252))))) (q (q (q (q (w 0x2b4c395828d0df2 0x86400e85a50fea 0x22d445c824b1a3e 0x68405b80611026) (w 0x21d22d2c6630932 0x9ac259882f0516 0x92c45a87f5026e 0x16245d847b39026)) (q (w 0x118c30386090c62 0x14b43d9872b051a 0x18440988b5003a 0x22e22d2c6630b4a) (w 0x327c3b6472b80c2 0x184441476d841a 0x22cc125850a8f67 0x1cac03088131162))) (q (q (w 0x11d449d8b808a17 0x18445888b3116e 0x22ca3b8c50b0ee2 0x10743b847b980c2) (w 0x169605b87b30b4a 0x16923b8c28b168d 0x1ae4167493b872e 0x35e43ff46b98496)) (q (w 0x259610c8d23118a 0x2e344b28a8f059d 0x2596477801d0496 0x51a4b7c93b0b4a) (w 0x205c23a8b81028a 0x24ec4b78815103a 0x1dc41e2823a828f 0x25be33086010516)))) (q (q (q (w 0x20cc3f38d791061 0x143c35c820d12de 0x2e3412586610bfe 0x78a35cc8ef003a) (w 0x211457083df0b46 0x2c8c40d89270612 0xe5413482cd040e 0x1dc4250835b100a)) (q (w 0x110448086ef1326 0x2e0464787a50f46 0x205440b814508ea 0x206440787ab1016) (w 0x24ec0a386610d72 0x2f2c5c041478b4a 0x78e10c8397110e 0x221c6bc88ef0fdd))) (q (q (w 0x2034442824b072e 0x2e020a3c5a5028e 0x51c05f43959926 0x51e655801b0342) (w 0x18ac22a857d1761 0x310c2d9862d1a32 0x142a0d0c24b0cc6 0x6865cc81a10dee)) (q (w 0x9dc0d086f70f65 0x25ac65741a18c16 0x14e425e85050e96 0x18cc40e8d1318da) (w 0x205c23a880d0626 0x33c40945a5902a 0x22da0d0c1a100c2 0x1cac583863f1b2e))))))) (q (q (q (q (w 0x16cc1cb83130c66 0x1eca2d9c7370496 0x16cc4b2850b8a16 0x35e447787fe8c7f) (w 0x221235cc8c5119e 0x142c35c863f03c6 0x78e63185b30496 0x17ac30386090435)) (q (w 0x1841cb88128437 0x205c0a285a4872f 0x2fc63181e3072e 0x32ac00d81470342) (w 0x220c01b888c828f 0x78e22381468343 0x11e42398a1518dd 0xd3c17484c70dae))) (q (q (w 0x8cc3828a911532 0x22cc42581450726 0x86445a87b710e6 0x1cac00e824b006e) (w 0x259a119cd1f0342 0xba61fc83ad0132 0x51c65581e30466 0x9bc3b642338036)) (q (w 0x291c4178383028a 0x7412588b51166 0x15e43168cf700c2 0x198430582770c56) (w 0xa2c259882e8707 0x9a43b6439784ce 0x1b0448f8ca888e7 0x11ac3fa8bb50e06)))) (q (w 0x33dc21886071762 0xe5c239882f0ee2 0x22d4459852d028a 0x74330824b00c2) (w 0x1ecc1c180bf0f66 0x78c1198cab0036 0x8cc33081471356 0x3c7))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1823994135250518020),(2,123153825833025),(4,126033652970105136648265733),(6,3173191286739758669840),(7,132506722279617),(8,3763460089245669244944),(11,990908478737612952),(13,69827041959960),(15,572023130957717569),(16,136349911523356),(17,14496768148),(21,125358621163673),(25,136343804387353),(26,126459139874987),(27,69826572361793),(28,4787228084364564846807963481251985),(31,66498447197157976588894356),(36,13540261456164526620678),(39,12986944728736519659541),(41,1693419987928547369),(42,1540287703718486089),(43,11678236816),(45,23576857594766550171230217),(46,1008876142029611073),(47,1556668),(48,136897721180225),(49,97019876106786244644732945),(50,7140042078632064448836949919891488),(51,137455665553581),(57,633900866870243242320051568855),(69,84627943571740694122012677),(70,99136086609449551411879961),(75,120960776315037),(78,17181925502),(82,792333613122143732613196783641),(83,16711852185),(84,152837887868951),(87,139653010686105),(90,5152346125294825268646064251633736),(95,1523770),(101,3173191286739557343248),(102,9224444023324234522794),(103,1745083),(107,1540159),(109,115459392512148),(110,1126003273486295197),(116,128656552190107),(119,30830265051111517839212548),(120,911201249390713994307447881776),(121,49851810509271004259419612685262888977),(124,137454457495767),(126,1531967),(127,136352193511448),(128,314470926117851349313292787760),(131,38387564223371075928965168),(133,139654688407705),(134,212522434585259103273066868442397856799337966311882756),(138,126940679326662691903455254),(145,900824939506114708),(149,703177749821822150881258446868),(150,303125),(153,123616244075262640916799494),(154,84626873593023827017891857),(157,837705268912783389),(158,1062181872851422762905601449992),(161,614091105457525676612854718584),(163,9187442428987300577345),(165,1153027620096811165),(166,139654688088129),(170,12987016787981905403921),(171,1148550411768570033),(172,74962145604225628470870136),(173,299615645498825792033369989145),(174,106114550341785),(176,732897075956465328004574511129),(180,1008911880453062808),(181,6510933288656862583106005081890857),(183,9445849990952794947704),(184,402935533329969194661401588685411203702792),(187,1927563732809187363),(192,732891939054749633958316810245),(199,1148550411903107280),(205,1130536013527187480),(206,1851579),(207,1720444883153936415),(208,8855392028461273514049),(226,1825610005946804666110940771565572),(228,619042563936650639016216453292),(232,34155881083312061513179161),(233,2292152471272627305893066048929821),(239,1058448728581841060),(240,42540184510210216843025164645447368877),(241,75264044887098030197055529),(242,72846230087339015459291276),(243,136905372786913),(244,1117025213840064632),(247,124825649438156246720266278),(248,1720444884228038750),(261,16711950489),(263,732891937394493123879929782280),(267,96716463916146682937712657),(269,1130529415317094613),(270,1126025814682861725),(271,106114751766686),(272,132503030833310),(276,77380661380305079072645321),(279,131954281685164),(280,1286297),(301,77380661375804228291485889),(306,140200283291802),(312,1581243),(323,139653278580857),(334,1720444884227678255),(336,311984466277949301900057903110),(338,106115691405456),(339,1144036915530088609),(341,1153054008711544992),(343,460550268789637375551762309145),(344,1148554807130562720),(353,2953117724),(354,1144052309028421790),(368,1126032413363544284),(369,179227241136199),(372,1121521665970970824),(376,1116958685869383729),(377,11953868503918762827780),(378,3791567736222743791548801064851199639081394196),(379,11953940565911115702281),(386,1153058958862876869),(389,487302628425351562695454515688255405555718),(390,75868729288489752025776276),(391,15436677319),(393,14362935495),(394,15436792007),(395,141303285129407),(398,125908846862509),(403,1148550411634647254),(404,14899937495),(406,1085493419445952713),(407,8597182655677521797270),(409,136354744402040),(410,1116958682648092697),(415,8560262142083443769353),(419,129207985995964),(420,16711950552),(423,2292184663456304623366733671301152),(424,11843886117762129264688),(426,15705260236),(429,1585320401457225760),(430,9445849962913033592952),(431,16711950537),(433,9187527997934338220096),(435,1532061),(438,1067470223769706644),(440,1067474610674794524),(441,103916398510108),(442,14295728285),(444,74961518230278983371325484),(450,15302557817),(451,1117014211676504092),(452,9372004458517153415355),(455,1744933),(456,12987016787981436035104),(458,2576106206327918440218564340678681),(461,12396644407632368042000),(462,12396716465226405969936),(468,1008921229187940496),(469,1080978823225868432),(477,1157562008801550489),(479,127008425844949),(493,3088713),(497,8707894648065010139300),(500,8560329705974532858022),(502,15369461933),(510,123709555384477),(522,257520848090832965900962103304),(527,279803768023161519358488158233),(530,1581213),(533,124826276785104381853261853),(539,5192925803409709984716015415853214),(545,136349442048028),(546,12987079838376621506589),(547,16711950551),(548,77380476912867641115967688),(551,2292152471272627305893065981820957),(569,16782984223636575101623001793100513288),(573,18777454972011057539135551994618650632),(574,1153058959399854285),(583,9445881521099398373520),(584,1008928926708973726),(585,1144037465621479582),(586,1144037465621446814),(587,1144036915530088606),(597,9408965508355698958553),(601,2109620682314967801158933888106504),(604,633900867128511171799866359928),(608,1085496718316232877),(616,1062976521022054601),(624,1040457422299799716),(630,15369347220),(634,1153058409978437672),(637,1121524415822733352),(640,314470925933212748697324224541),(641,77078245412923037732814998),(644,1253437),(648,108203546837467422882717769),(682,128657491853352),(684,15495773987504701005869),(691,6003873048564537768810398576066585),(703,8671001163216125796516),(724,1153058409979502793),(725,13503584177088541573166),(726,13503584176538450182190),(735,1080995317913796782),(736,1044962120431427623),(737,633902075796053851399440351440),(745,122060489269402),(747,1556629),(749,1153057855659810936),(778,986392784616775837),(780,10536452136),(782,1080995317913796799),(784,572019282062991408),(785,9445849982154553884716),(794,999919528229429405),(798,732891938021731965830582026265),(827,1751936541212590084),(828,14352044320389790793794),(829,9445881521098995515567),(830,1787965338231554052),(831,25942680000359466098763960092179430352503907074052),(832,14610172612439680614406),(833,138005353955448),(834,118761685950621),(835,14351918195407746891782),(836,130307564798179),(837,16845545598),(838,197368646131782),(839,16845357141),(840,3547417),(841,279803768465896887926265290777),(842,1116976274834137129),(843,38387564200851427451019326),(844,127243279689435022388043784),(845,1126004373065261213),(846,9924726655810712150020),(847,386269332112014665571836854288),(848,140754200305877),(849,1860009738398629923),(850,14794640053176776130566),(851,128452426897000134244384806),(852,15089787958356128956422),(853,1945615519412215850),(854,3481929),(856,3219733),(857,15436800149),(859,6004321182859828947089392855752712),(860,4868332966699390986487285921833016),(861,125356943442068),(864,3449113),(866,139654620758101),(867,139654620758117),(868,3186971),(869,8523427203479958847574),(870,99437985838298551369801736),(871,3416349),(872,3547421),(873,3481959),(875,3481969),(876,3514697),(877,1121524415822856232),(881,299615645498681674095508324377),(882,120960776315090),(884,3547433),(885,3416365),(886,3547437),(887,3514711),(888,3449161),(889,8744810659159844683820),(890,3383611),(891,1745084),(892,8117522257818525302825),(893,633900866390546823362899493064),(894,120409141239978),(900,176480139853886),(901,3187055),(903,3252549),(905,137452712206493),(906,109958746939495),(907,1117021365281136760),(909,96717644530288698296041497),(910,14499618272979467206722),(911,140200350539946),(913,2292174757820739162940198795452420),(914,120409141239980),(915,299612925157333123598914027549),(916,614085967448973804700899147924),(917,9187559529174681911361),(921,30528955996469640005132313),(922,279804977834523939713377796104),(924,1085497268072390820),(925,194070111248454),(927,137454725931218),(929,8191345281055680061597),(931,1148547663124029610),(932,42208019458416421068842992970526728340),(935,633900866279794285930756669468),(937,125906699264148),(938,1026943868463816800),(940,3416421),(941,3449189),(942,3481957),(945,13245271212161739063344),(946,4685981958111746596951),(947,130307765665957),(949,38387564232380474274332752),(950,16782984223636575138516489940519616520),(951,1080961229026328735),(952,140753663393965),(953,96718751334931471333040153),(954,84628386293598462681464849),(958,837764099160416317),(959,111225344823623436009480237),(962,10957874945921974403120),(964,3088753),(965,111225344855152482161369129),(969,210469454010731877566282670102),(970,140751784075421),(971,12961311744027297408778765592730583044),(972,4464621008333893345312),(973,141303955062848),(974,2576076491535735208927765536677913),(975,2109531549725444889069818537517064),(983,140754200338620),(986,1720497661725753406),(988,9187487471580643852353),(1001,1144037465151692948),(1016,25390246441303525124259844),(1017,1053962173263609884),(1032,140753663123629),(1046,9224407969235293659309),(1056,140754200338625),(1058,38387453524891685003911241),(1059,1153051262348714209),(1061,96717644530288697490612249),(1065,8744738587820702629932),(1066,1116996619960516671),(1071,132504104607902),(1080,16846241996),(1082,16712081596),(1088,10805756048),(1098,17114325136),(1100,12819243169),(1101,9445858993754607157413),(1102,12953575568),(1104,1153054011329126588),(1105,1153027620096811168),(1107,41210692815859424998667099744558653465),(1109,9445881520547897548988),(1111,1031445275377049801),(1140,8449599696438547857609),(1141,12986944727088997072925),(1142,12987016787980898795549),(1143,1745053),(1144,140754267504833),(1145,262470492037476332791580901380),(1146,12616769557),(1147,16846094462),(1148,3416405),(1149,1117018612206338092),(1150,126457259958377),(1151,16846200958),(1152,3547457),(1153,193138595101796557928003584004),(1154,25942680003081725013854013281011702741382419578886),(1155,132507057864922),(1156,3088705),(1157,13909137799641668452384),(1158,15302230164),(1159,1117019164847710249),(1160,1360021),(1161,584377824689841339382474907852),(1162,3383655),(1163,1360025),(1164,140754200207513),(1165,84627943612281336904228886),(1166,584378427639960483573290868876),(1168,132506655170733),(1169,71284334221343605186022511657191997465),(1170,117110606168221),(1172,5152346126806278141490522819625108),(1173,120960776315033),(1174,2292152473993411412333976445231129),(1175,3137857),(1176,1053963823135326272),(1177,137454121869525),(1178,1117023015085490296),(1179,13208332683068834390054),(1180,3449175),(1182,1157562004975632428),(1183,1013430876867567826),(1184,16040575151),(1185,136904768659655),(1186,15168323771),(1187,1884375),(1188,1126029663510429853),(1189,999917878962200726),(1190,118211795796121),(1191,14295728292),(1192,176479737282616),(1193,96718234826097956214775833),(1194,12617810077),(1195,16779067605),(1196,12987079838376689066016),(1197,3449209),(1198,516119),(1199,9408924972660920434854),(1200,137451705696443),(1201,129207985914043),(1203,8412688192243150422164),(1204,140752186941628),(1205,3383679),(1206,136349710483500),(1208,1581204),(1209,94908425147880660353384507),(1210,140754200305879),(1211,11806605293655255547936),(1212,36573843258877928788131888),(1213,792315780876008606474164346905),(1214,12986944728738130567197),(1216,1126004373065261205),(1217,1556667),(1218,1745060),(1219,75566313325609112497856660),(1220,141295700672576),(1221,1116976278055755800),(1222,1540249),(1223,140754602008669),(1224,1157562007659987028),(1225,3514721),(1226,2892097),(1227,1445708813008863264),(1228,140754200355045),(1229,117108324352148),(1230,140754200436965),(1231,140754603049148),(1232,1153038615212957822),(1233,1153058409979617496),(1235,2150158270771006118235229424582662),(1236,76776013998561125484429499),(1237,140754200223957),(1238,136349710483484),(1239,9187541524128665772228),(1240,16779067541),(1241,3137889),(1242,4685968444013859799120),(1243,250093207523047756379608817689),(1244,1343641),(1245,141303955308640),(1246,954858789118541908),(1247,977391630326628436),(1248,15369511085),(1249,136904567357641),(1250,1153058958929789101),(1251,14295449750),(1252,2629933),(1253,136904567234713),(1254,968389381894357087),(1255,31435539689723368883929156),(1256,136904768561305),(1257,1153058959735095469),(1258,1148555359905636415),(1259,4228177943),(1260,1153061709118554305),(1261,1031443076219478164),(1262,36573843258876829008003104),(1263,8523368657784919367830),(1264,36574175336292354722398233),(1265,140203907670206),(1266,140754603049180),(1267,1417380),(1268,140754267250885),(1269,17114063001),(1270,140754266464349),(1271,127558718603437),(1272,1062977070912282820),(1273,140204444549336),(1274,138002400739352),(1275,17114292374),(1277,1720444883154165822),(1278,1148555359034204350),(1279,1067458672320086080),(1280,1148555360644858044),(1281,125357748953229),(1282,8523395679382683590806),(1283,111225344864159682825420845),(1284,140203102314701),(1285,8707908163813708046537),(1286,1157541659983741012),(1287,140203907580092),(1288,139653010940059),(1289,1157562001888378944),(1290,111225344855152483302383633),(1292,17114341564),(1293,1067481769177907300),(1294,1117025214645616760),(1295,84627131914996503032307720),(1296,140754267373761),(1297,8117540287063797637321),(1298,77380661366798129219289281),(1299,1085496718383685828),(1300,990912329042010308),(1301,1085496718383702214),(1302,9445818464107142906064),(1303,1153061709117382719),(1304,14093884491596093202491),(1305,17114611922),(1306,17114693825),(1307,1693419985244192809),(1308,1693439229918904348),(1309,120410819035284),(1310,120960574963908),(1311,3383639),(1312,136905372795073),(1313,136905372770497),(1314,9482747975546706886752),(1315,1153054008308637780),(1316,1148550411768528940),(1317,4464621008333759127584),(1318,2629913),(1319,1117019716416340088),(1320,411015740301176505805303914516),(1321,3514649),(1322,3088665),(1323,36573843218329037118291988),(1324,96716463925155532466659369),(1325,732891937394506636878170759173),(1327,1720444882952659003),(1328,1121526064352862381),(1330,84627500849882925092773908),(1331,1153058409174204617),(1332,1531332181376016404),(1333,693275741144415467583658205204),(1334,140754200223897),(1336,4685981958111478079561),(1337,84628386334139105665007636),(1338,1121517267253207213),(1339,125357211164736),(1340,2048704126141286925042070294044694),(1341,279796514172965306069961351188),(1342,3449129),(1343,96716463925155532466528281),(1344,1761446),(1345,1531345375045648404),(1346,1581209),(1347,1143983578947199001),(1348,12987016787981905764384),(1350,111225344864155832655814697),(1352,2109531549725297279084583215955976),(1354,2109531549120834369277268628602888),(1355,139653278580821),(1356,2292152473992710400025981423525920),(1357,16712007873),(1358,584378427639960483573223530636),(1359,1884309),(1360,136903694819516),(1361,140754200109205),(1362,299612925157333124148669841437),(1364,136903627710652),(1365,3481897),(1366,96716463925153882460987421),(1367,5192915900191147469159667030270036),(1368,1540253),(1369,157),(1370,14295728281),(1371,127008962584749),(1372,125358553636948),(1373,11806208975237504245777),(1374,319511),(1375,279803768465896887926399508505),(1376,299615645498825792032363225113),(1377,299612923976718983233360175136),(1378,99135754568056224639950865),(1380,990910129817329812),(1381,137453718962285),(1382,42540468498608193416865814371235135520),(1383,160950341060645181805954252808),(1384,12752003231),(1385,995412072324562972),(1386,1153061709118488743),(1387,34155954856778657451024452),(1388,1148550411634647238),(1389,140754603065531),(1390,188026622500934),(1391,1212477),(1393,16040427691),(1395,128654404575399),(1396,9445881521099398504670),(1397,15301517352),(1398,1148550412170936464),(1399,111225344855152483302449200),(1401,1148555360108060892),(1402,210022760964158),(1403,137454121836757),(1404,1148550412104351937),(1405,13577880060690558484528),(1406,1153061708111863998),(1408,1148550411903049915),(1409,1058450378654703789),(1410,1153061707172241598),(1411,628948804444721803117698023622),(1412,1022603762377029074485538250853),(1413,594275903767804233058056151084),(1414,1067482317055295675),(1415,1761470),(1416,1950092727538901018),(1417,1080973869852729385),(1418,1080989263015518249),(1419,140203706269883),(1420,8781695141208057897161),(1423,1126025815689494701),(1424,140754200436967),(1425,16712081639),(1426,2292174757820739162940200003551238),(1428,1417373),(1429,1053962173263904832),(1430,9445723863223045193772),(1431,1126025815689371805),(1432,99437985838298551369891848),(1433,141303955308608),(1434,1080995318115123374),(1435,1067481769177907244),(1436,742796666782169733297973993489),(1438,15237276342003666550819),(1439,732894658104826098746225098777),(1441,2576128492272046993798200480104454),(1442,9445849979405775249528),(1444,132505916678317),(1445,141300197212272),(1447,3023177),(1448,125354526810136),(1449,1720444884228038718),(1450,136904701567177),(1452,2576128492272047016320048250077190),(1453,140754267373725),(1454,16779067607),(1455,141295700803648),(1456,141294761148495),(1457,1884348),(1458,140202900865211),(1459,28412966746631784064270356),(1460,11678310503),(1461,9187564044320858873880),(1462,140752253591678),(1463,314470925933212749247818432560),(1464,141295700533312),(1465,123314344747336099095494722),(1466,193520556695584),(1467,1080995317913796785),(1468,572017632124526662),(1469,130307497607280),(1470,76775645036654204836135110),(1471,130299644903468),(1472,14093884482798926438459),(1473,127008090284233),(1475,1932097572764876832),(1476,103915391909916),(1477,131956697071701),(1478,1008892082800304153),(1479,12683935772),(1480,136904567349449),(1481,15302369445),(1482,130306759041136),(1486,125354795245596),(1488,1153051261677510782),(1490,1657386792259280944),(1491,141300197212256),(1492,12684099612),(1493,1261038684137005063),(1494,96718751334931471333171241),(1495,1008897032951955500),(1496,1053962173800874068),(1497,103914049601560),(1498,96717644530288698228932637),(1499,10330856755609555116040),(1500,17114341526),(1501,10330469437794794242065),(1502,864785694038827049),(1503,1153061709118554207),(1504,299612925157333124148669841433),(1505,17114341542),(1506,1067438881110786076),(1507,132506655170756),(1508,77380144799411771899715744),(1510,2454429073217281910647686554689561),(1511,1153058959735431388),(1512,9445746379020078923861),(1513,314473343821745466103629717545),(1514,15705284821),(1515,12752044187),(1517,227054990180374),(1518,77380661380311127124738249),(1519,14228070440),(1520,140202900938967),(1521,774681262677172264),(1522,13909137799641668452400),(1524,564532698138107373520033136656),(1526,15369347229),(1527,99135754491495030974652441),(1529,13023694084103609974816),(1531,96717644530287598515912729),(1532,1764762774112797123438590556241924),(1533,1153061708514549982),(1534,125906699264021),(1535,633898146676459638310772990149),(1536,16779067611),(1537,77380476944394486701064312),(1538,4169432578455213834248),(1540,136904835899580),(1542,84627943648315082530856985),(1543,89466045341268206191714312),(1544,89466044926932641957191688),(1545,732945130130569678362230595592),(1546,1720444884026662999),(1547,886442448789753047775185723462),(1549,1022435876964696212),(1550,2150175607069896720337866078683142),(1551,84626873593025476553809925),(1552,1080995317913796775),(1553,15436619926),(1554,72846488485888830138253452),(1555,1153061709118038183),(1556,1121518367436087494),(1557,3023169),(1558,96718751479049958212435999),(1559,619039238763389849583985402004),(1561,13613989893362535497760),(1562,1153054011127726206),(1563,89464679944441726964629529),(1564,2892105),(1565,17114800344),(1566,136904030486717),(1568,1153061707709063373),(1569,1126036811141521596),(1570,1589840494832918615),(1571,126939609415521811590152224),(1572,96721112518173455911616544),(1573,1053968221517553861),(1574,120411020501140),(1575,1884313),(1576,314470925711887851907893633044),(1577,140204444598462),(1578,137454121885915),(1580,15772475602),(1581,1026930674324283433),(1582,16712081640),(1583,990910679707459780),(1584,33249297426084380874948676),(1585,16712081637),(1586,1417369),(1587,1582216129874555527191914881269764),(1588,71335183677961896250147016),(1589,125359158362309),(1590,12987016787982039982112),(1592,96718234970215894344867865),(1593,118761685950662),(1594,41210956514423789923594871479932747924),(1595,1117018066141388884),(1596,99136086636478846428848136),(1597,89466598585973777509982233),(1598,160950945671164970507236982792),(1599,1144042963045359742),(1600,136904768659657),(1601,4685981958111075426377),(1602,140204444418241),(1603,136904701681880),(1604,140204444623080),(1605,1153058958258700445),(1606,279807093712908632553433726984),(1607,4685909895569302077472),(1608,616564568016516616730908983448),(1611,130307833241818),(1612,9408965510005369086167),(1613,1126032411752628381),(1614,17114079391),(1616,12987079838376621899805),(1617,12986944721039938265109),(1618,11584834533905108541466),(1619,1153061707440677054),(1620,84628386370172851560062996),(1621,8523358271),(1622,15906676954),(1624,17114800360),(1625,1117008714118381652),(1626,1157562007659642944),(1627,141303955193920),(1628,7822284272946888998961),(1630,1157562009539035248),(1632,140754267111517),(1633,12752216218),(1634,125354325606428),(1635,57126430886682947704193056),(1636,140200283259030),(1638,1720444883556638767),(1639,77380661420844622813020374),(1640,1153061709117513823),(1641,77380661375804228492837076),(1642,1360031),(1643,12986944727637813633041),(1644,14899929286),(1646,68916889244808478203642004),(1647,1153058959332778172),(1648,1585388571379613776),(1649,1860043276791914518),(1651,1144042962843959422),(1653,99136086636484343517200452),(1654,1153058959332442285),(1655,8449581680390569533588),(1656,9224493554120887615552),(1657,9224430486133851660442),(1659,1126036812215058605),(1660,732894659211671279963491057700),(1661,128657693294805),(1662,1117021365079736440),(1664,1053962173263740972),(1665,136904298897601),(1666,136905372639433),(1667,4685909894469454905376),(1668,1693419987324641321),(1669,314466089897892898503926415385),(1670,14765719765),(1671,1153058959735480508),(1674,9482743415871583944800),(1675,140203505000658),(1676,140754267250876),(1677,140204444328124),(1678,136903761911961),(1679,1080989268317118505),(1680,136904701452441),(1681,1080987062314213425),(1682,129207985799332),(1683,84627131914996503032307732),(1685,1126036811141316765),(1686,1117021365280678008),(1687,140750441808032),(1688,9150652533532083462264),(1689,96718529974004236354453529),(1690,140203706294494),(1691,1540199),(1692,120960574849172),(1693,126456589303958),(1694,15302361260),(1695,633902378285754159939731308664),(1696,121510599237825),(1698,125906632155284),(1700,1532052),(1701,125906632155293),(1702,631424986680928959785380331678),(1703,1745089),(1704,905319193217540233),(1705,13023694083003829846048),(1706,4766606445940962205027061494579206),(1707,9224403481030506987717),(1708,9408970009756571443397),(1709,77380144857966264442298513),(1710,9445818464107210014865),(1712,8744765617115316879404),(1713,140753327579309),(1714,1153061708313092311),(1715,9150670558377631498360),(1716,1148522371202113693),(1717,1148548761561784510),(1718,1693419985244266537),(1719,963875879145381913),(1720,1144037465084444820),(1722,11843381705806361141307),(1723,684613668176338968),(1724,38386973832963681618952221),(1725,125359358738517),(1726,125359359688800),(1728,5030505561428286567121993750356000),(1729,8892371100950236594376),(1730,12987079838376688885791),(1731,628949106971293081807808331949),(1734,2454429082888872953025903139823645),(1736,136905372770520),(1739,314470925933212749247818432553),(1740,1532057),(1741,123159530381408),(1742,139652204839033),(1743,96718529974003135836135456),(1745,9224407969235293659286),(1747,1085493419445919908),(1748,188022797295623),(1749,299612925157333121948908331037),(1750,7379400247656378327068),(1752,9371999953267922804862),(1753,628949106971315602006847520956),(1754,8006589573652508475420),(1755,15705284765),(1757,4868332940401195986535457963335736),(1760,3088737),(1762,96718529973994889230417949),(1763,118757524684948),(1764,118761685459092),(1765,1253479),(1767,125906698207260),(1768,118757994471572),(1769,1053968221718880453),(1770,16175177946),(1771,96717644530288698027515933),(1774,1144037465621479585),(1775,1860056472676524094),(1776,11611119769),(1777,1720444883154198590),(1780,1126020866880536749),(1783,136349643087896),(1784,140754267127995),(1788,1153054010523623612),(1790,136353803845717),(1792,732891031327407791653662302216)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2478301 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x51c03082e91025 0x23d454841e383c6 0x8642998c51028a 0x9dc03088b91166) (w 0x1ffa119c01d0496 0x92c01b879d1566 0x167458388b685d3 0x107c0a2834f060e)) (q (w 0x22cc10c85330726 0x8cc05f82e91172 0x92c65586330342 0x6c0a381e3088e) (w 0xc3a0d0c1e318c6 0x8ce1fc8c73190e 0x6860a381e30342 0x68403082331025))) (q (q (w 0x18b20a3c14703c6 0x68613b8d49078a 0x230c38d892f1461 0x51c19941e3917e) (w 0x14442ce87628467 0xf441b6830285d3 0x237c28280990bda 0x153c2b5821905d2)) (q (w 0x7a431789a911c6 0x14b418988c704ee 0x117446c888f103e 0x182c31981470466) (w 0x18e42e081a885d3 0x1bfc381896b14fa 0xb3c453883a8353 0x1a5c46f81a914b2)))) (q (q (q (w 0x231c471854f0432 0x6c00e824b0626 0x2364447881f0a5a 0x2fc14b81470466) (w 0x4dc3b641a985d2 0x1dc4146883b1002 0x7a4133801d0496 0x2fc14b81a90cce)) (q (w 0x207c46c845d05d2 0x51c119888f0036 0x8fc3748c7a8353 0x2a64042875710aa) (w 0x92c4478c5118da 0x6c0a28147103e 0x1b9c2208b8685d3 0x5e450e81a70c5e))) (q (q (w 0x2640c3823f189a 0xa44661807d0492 0xba4471801d0496 0x231c6c0888f08ea) (w 0x51c40f801b028a 0x5fc548434f8c16 0xad4110436d841a 0x16541c585e11606)) (q (w 0x15341848845082a 0x207c296801d11be 0x130423a88d9111e 0x20ec1bc858b0e2e) (w 0x74125834f06da 0x2dc21188d90a5a 0x8cc23a82e911c6 0x5144638d81111e))))) (q (q (q (q (w 0x207c0d488d10036 0x2843a442e9828e 0x11cc40083871076 0xba405f82971af2) (w 0x236446382c11b02 0x223c40f801d0496 0x108c31982330772 0x6a44688145016e)) (q (w 0x6a0d4c01b028e 0xba60a38233866a 0x117418e81590c5d 0x7a4471801f1176) (w 0x51c30581a904ee 0xd3e106881e82b3 0x2c0c41d826f05a2 0x127c3ab89010522))) (q (q (w 0xe0e00d814508ea 0x81441d818303bd 0x24041c182cf1bae 0x1c5c1c3849f0eae) (w 0x22ec13b8db30882 0x234402e814508ea 0xb0430582e902b2 0x51c00d88c70c66)) (q (w 0x85428041598352 0xa7429986b683bf 0x181c186429d96a6 0xa7447182e10bd6) (w 0x21422e80010dba 0x307c0b880c31176 0x21ec00e820d181a 0x6a444783130f7e)))) (q (q (q (w 0x16543818a7d0d82 0xb2c37f896b0c72 0x51c00d813705d2 0x207c0ac80bf052e) (w 0xa2c41d82670003 0x5c60a3828d1002 0x56405f82690001 0x31ec11f4001828e)) (q (w 0x440080a1103e 0x854164870314fa 0xa5c447801b04d2 0x22ec1748159017e) (w 0x5c40f488e3003e 0xf1c10d4001828e 0x60c58f823f07c6 0x1174000883b0b1e))) (q (q (w 0x7a4471801f1176 0x60d4814702e2 0xa3400fc0a11251 0x35e445d8801070e) (w 0xb0400088d100ba 0x6a43198147118e 0x61748159017e 0x207a02ec2970729)) (q (w 0x2fc447801b0f3a 0x51c146880104ee 0x117449f415985d2 0x5640b8c8bb1966) (w 0x5660a3800107aa 0x5c20d4c01d08e5 0x5640f488e3006e 0x56600083d5028e)))))) (q (q (q (q (q (w 0x5c600681b104ad 0x2b3a14ec0d31949 0x74106813d02e2 0x1bd414e8707028a) (w 0x207c09ecdd70dfe 0x2fc41d8801066a 0x9dc42a828b051a 0x41ea88a904ce)) (q (w 0x51c447815911a2 0x1445d41718036 0x19d2174c14702b2 0x330c1ae8a110286) (w 0xa4405f8801070e 0x12cc1b6826904de 0xc3c6b841438582 0x98c33a80790982))) (q (q (w 0x1c5c2c081bd1ac6 0x25ca186c60b1b0e 0x1bd43608a65010a 0x31f437f87030146) (w 0xa5c1d6826b0ee6 0x50c41d830d017e 0x223c00e83b90a5a 0x23440a28233103e)) (q (w 0x40ac817105d2 0xb04319801b028e 0x5b41028a9c86bb 0x5e40828a9101b6) (w 0x8fc30386171406 0x2842ed8d870e52 0xa5c1ae8801070e 0x50c41d830d017e)))) (q (q (q (w 0x18cc16088d90a5a 0x5644688145016e 0x207c00e81710466 0xee40a3888f0036) (w 0x36e00082e9075a 0x182c6d989630e2d 0xe1c00f4143875a 0x299200fc3b91002)) (q (w 0x4f4360883b17fa 0x7c53f826b0e06 0x36c0a180bf052e 0x18cc160881f05d2) (w 0x41ea888f1152 0x564468801b028a 0x60a381710466 0x36e6cb8be316dd))) (q (q (w 0x180209ec35f0001 0x10344e14143881a 0x5660308812828f 0x2fc02e80611161) (w 0x6c125826704ee 0x5c60ac813d0f72 0x331c174c2151039 0xa2c0a28d05100a)) (q (w 0xb041258d6f102e 0x5c409e80010036 0x78c02e88cc861b 0x15242a086b901b6) (w 0xa2c3018cab017e 0x4f4133801b04ee 0xc340008171081a 0x5c602e80be81b7))))) (q (q (q (q (w 0x15242a08dbb1199 0x99c40b824b0c06 0x2fc00080db0806 0x78e09e801b04ee) (w 0x1f9440e81df1035 0x92c68541df900a 0xcac614846f03be 0x1504312801718be)) (q (w 0x99c30186010a92 0xa2c00080db0806 0x2dc1468169171a 0xa5c160813d0036) (w 0x36e0f18277017e 0x77e48881ff0bad 0xd520f1c5ed0dc9 0xc361e581ff85f2))) (q (q (w 0x22c442584750e11 0x2c8c39580610432 0x8ec48881df0326 0x36c3dc81591956) (w 0x2aa2030c01b027a 0x186000806101b6 0x73a09ec6610b51 0x2a820accbf71392)) (q (w 0x4030840d01b6 0x18ea06dc23300c3 0x20020efc32908de 0xec4474435d87fa) (w 0xe5604c89da86db 0x10da1cbc0610665 0x23e415f8b0f1506 0x8b4380804b00de)))) (q (q (q (w 0xb0442a8277058e 0x22409b80db0c66 0x7dc10282670036 0xe8c2f381d90bba) (w 0x13741728da703d2 0x15142c18667108e 0x18445d803711c6 0x22ec00283970002)) (q (w 0x1a0c17041d980c2 0x199c4238463065a 0x76440080050b06 0x22ec01b88e3072e) (w 0x18ba0ecc00100c2 0x1a0a0f4c60b04ee 0x11740fbc5eb1446 0x78c4ab42bf880e))) (q (q (w 0x76415f840708ba 0x1b9215fc00100c2 0x35d405f4397875e 0x18442a8277059a) (w 0x182c660849e878f 0x17438380bf1326 0x9bc1e38233014a 0xbc400d8137038e)) (q (w 0x41fb88c708ea 0x358a052c06103b2 0x35e438b80bf0b02 0x20ec1458233168a) (w 0x41fb88c7014a 0x2d2052c1d900c2 0x9dc1e380bf0a02 0x7641dc80010632))))))) (q (q (q (q (q (q (w 0x294178801b026e 0x238c31982c10cea 0x1fc2052c06111a2 0x68c52d8175005e) (w 0x29f40ac81d50992 0x5fc29386eb0eb2 0x25ec40f87010e06 0x6c13785710466)) (q (w 0xee43df80010632 0x234447182f103b2 0x1a0c67640b580c2 0xa2c5a284650e2e) (w 0xb0433a80b51076 0x2d60ec80610c66 0x15ac0e785570c6d 0x110439681e90e3a))) (q (q (w 0x11141ad849f073a 0x1bac4c980f30942 0x1c04383896b0d9e 0x8340bf82d10dfe) (w 0x36c6bc80bf103e 0xc641fb88c708ea 0x184454887b0002 0x171400d813703b2)) (q (w 0x77c46340f384de 0x2fc37f805d12d6 0x6c42a82770596 0x28720acc06111a2) (w 0x7dc31741df872e 0x2643e941df83be 0x11044ac8397918e 0xb44383899303be)))) (q (q (q (w 0x36c0ac881f041a 0x4319826f01e6 0x234400d813703b2 0x323a06dc0b500c2) (w 0xde422087170706 0x231c23a8d79017e 0x4dc0ec800107ee 0xa2c11985c50036)) (q (w 0x361a079c0611076 0x341c463415983ee 0xe2458182910652 0x77e41d88d10c66) (w 0x2fc135805d072d 0x564220871703be 0x20ec145823301e6 0x18cc16080b501b6))) (q (q (w 0x6c09b81d90002 0x236415f806111a2 0x101c1ae80b580c2 0x36e000806103b2) (w 0x31343a183f70929 0x7a433a8a1d075e 0x284305879501ba 0x231c1fb868481e7)) (q (w 0x3cc05f826900ba 0x6c31982c10466 0x7641dc83870002 0x200406d828d11a2) (w 0x309202ec061016a 0x185c34182f90076 0xa3c2ed8d870cea 0xe1c06d805d1076))))) (q (q (q (q (w 0x18cc16080b51002 0x7641dc80610002 0x1174203836c80bb 0x12fc38b8c74816b) (w 0x15142728a0b046a 0xa3440080a50b06 0x17405a82fd04ce 0x2dc000806103b2)) (q (w 0x182c0b840a58036 0x18cc4578db3118e 0x76402e80b511a2 0x184160801b0002) (w 0x1a0c659873e81b7 0x1104232871712b2 0xb44383899301b6 0x8cc137881f041a))) (q (q (w 0xee431980a5003e 0x17405a88d1028a 0xb0400d800103b2 0x1c5c1f1401b80c2) (w 0x163c14581831a4a 0x17417e801b1076 0x6e0ec80610002 0x17c400d401f8be6)) (q (w 0x2960cd863080bb 0x2d600d801f1571 0x36e304845505c1 0x3ce30582770c55) (w 0x21c20acc61319e5 0x160c31541718c0e 0x7660d982568337 0x25820efc6111041)))) (q (q (q (w 0x35a20efc1df06e6 0xf9c30041f784ea 0xafe12286490467 0x12442a483530b7d) (w 0x309c09284f9083a 0x192432385ff0c02 0x2bb2170c243048a 0x197432486470912)) (q (w 0xd76525881485f3 0x6121b6c65912e9 0x8842f142898512 0x19b44ce8a9686e7) (w 0xe0e0848d2686f3 0xe1e132808116c9 0x15c18d80590021 0x46237848907b2))) (q (q (w 0x3da18dc5b106a9 0xa440fb43898896 0x2004044838883ef 0x2fdc38086cf03ee) (w 0xa4466180d105e2 0x3f607e80be83ef 0xafa1cbc48b0c69 0x62c59e42bf8c9e)) (q (w 0x1b3c48283c782f6 0x28c48d86bd0d7e 0x20ec044881f1a76 0xa3414584411002) (w 0x122c50e862b13ca 0x192446f8059009a 0x51432889e3091e 0x22a443d87bf11c6)))))) (q (q (q (q (q (w 0x1a3c4fe82bf11a2 0x2d6c40043cb803e 0x11bc24f897d0882 0x5fc0d143e38c92) (w 0x12fc5ae43fd8a4e 0xccc146821d19fa 0x2814610441f8772 0xd4c2458d6b0766)) (q (w 0xafc2e28249083e 0x207c349888f0166 0x1a3c15f89fd11a2 0x4d406543b3803e) (w 0x224225891b01ee 0x1b0440f83b31002 0x51438087030d9e 0xbc446888a917ee))) (q (q (w 0x1a3c4fe83cb057e 0x2c1418d43b3803e 0x194464d8a0f0c8e 0xa4c2f983b28637) (w 0x18a207ec0fd0522 0x18042ff84a50ba2 0x1944323864905c2 0xc6e146831a8767)) (q (w 0xee405b83b31bf9 0x1d9a1e5c01f0d1e 0x8ec11e86290516 0x17fc3248077094a) (w 0x193c12282e10c02 0x107e3298bd085c3 0x107c45f814506b9 0x1a3c17088c7051a)))) (q (q (q (w 0x231405b83b9003e 0x4dc1ae44378796 0xb8446384370fee 0x1a3c07e83cb118a) (w 0xa4400f83b9016e 0xd761468bd081fb 0x11bc09b808916cd 0xecc18d86491002)) (q (w 0xf541dc80b70ca2 0x238a18dc01f0d1e 0x914051831b05c2 0xf5414883b9016e) (w 0x271218dc01f0d1e 0x156c69643b38516 0xf2e1468b5b0c56 0x10de1dc8a090665))) (q (q (w 0x10dc67e8afd0325 0x7c3478c27194e 0x2fdc4ca83e2888f 0x191c1e58801026e) (w 0x922239c01f0d1e 0x7c34782e1088e 0x2d9a223c0b70772 0x2344223c4470146)) (q (w 0x200409b808908e6 0x1924323846f0796 0x7c34782e105e2 0x2dc1dc829107aa) (w 0x110437c43cb8636 0x124424f811d01ba 0x5140fb447388de 0x122e10e833283ef))))) (q (q (q (q (w 0x16ec0c9448f99fa 0x11cc3268201091e 0x207c383899311a2 0x1a4221810288e7) (w 0x3b421c848d02da 0x2fe40dd86aa891b 0x16542e58399164a 0x5c2b5848d0c9a)) (q (w 0x11cc213845b0c5e 0x21ec45482c1051a 0x23440a282f10f7e 0x240405b83d505c2) (w 0x28c12487050dae 0x5ec35141bb817e 0x4d4086890504aa 0x2004044844b0712))) (q (q (w 0x7dc05f82930376 0x9240c3881f0116 0x21ec45480a30222 0x1c0436786ff0f7e) (w 0x264c1c887030d82 0x5141788bf70e0e 0xb841e5865311a2 0xc6c1ea801f0d1e)) (q (w 0x43605b83b90522 0x11046968d55093d 0xcca088c7bf10f6 0x15ac0ea883b163e) (w 0xa5402d81110c5e 0x5e43ba80bf0526 0xa3411f881f03ee 0x2f45678801010a)))) (q (q (q (w 0x264c1c8810d1236 0x1c0c38386eb0d82 0x23440a28bf70e02 0x22a417883cb0ca6) (w 0xee405b831b05c2 0x7c34783d50522 0x15940fe85be80b7 0x70c3898354817b)) (q (w 0x97c30a856503fa 0x156c1aa410d851a 0x3464315845b026b 0x6ee146864716b6) (w 0x4d668c81350c55 0x70e323862d160a 0x92202dc5f300b5 0x16c07e41f795aa))) (q (q (w 0x3f610e835480b7 0xa4402d82671ad1 0x4360868d4c83fb 0x149c46f8ab711b1) (w 0x193c0e142958a3a 0x18ac22d8a1c8637 0x128a1e5c65102de 0x44622081110732)) (q (w 0x8fc0ee80e10205 0x18bc2c08355012a 0xee45f6833288e7 0x7f405f82691076) (w 0x99c148868f0636 0x4320fec01f00b6 0x7f206ec0dd0c2a 0x194c311410d8be6)))))))) (q (q (q (q (q (q (q (w 0x99c40088d104de 0x2d945278da283fb 0x2fc661807d0102 0x99c1dc880104d6) (w 0x4342f9801f0d1e 0x16c13382910636 0xb8202dc01f0d1e 0xa441dc881f057e)) (q (w 0x16c125868f049e 0x27c202dc01f016e 0xe1a086c9e90b1a 0x9e40fb8ae309fe) (w 0x193c6298cc90386 0x9e4571826483ef 0x314c0fb81c300fa 0x22407b41f78c9e))) (q (q (w 0xa3431740f7826e 0x16c00f86c484cb 0x9ac4c1885684f3 0xe1e146862a857f) (w 0x7c246cab31005 0x5ec410448f80b6 0x954014890502ee 0x294c36780f701f6)) (q (w 0x28c0c3891b0d7e 0x20f414982450486 0xa4413b828b10ae 0x16c43e88ad0f82) (w 0x123c0448137003e 0x18ac31484410053 0x246a0bbc01f0d1e 0x91438180a30d82)))) (q (q (q (w 0x35c145883d12f6 0xa444dd8661197a 0x123c13c801f00b6 0x20842b388e484ab) (w 0x17d455588db186a 0x61c48d88910d86 0x90c05184130a1e 0x234c12286010bfe)) (q (w 0x35c31380290896 0x7c13c805b0522 0x2a1c12a8177091e 0x123a014c01f00b6) (w 0x7c02d8291057e 0x108425a40298052 0xadc34d405b9792 0x864298897881af))) (q (q (w 0x9562b08b5c82ef 0x35a13cc5b10aa9 0x7042b440d78c22 0x322215fc577097e) (w 0xaec0c9448f8a92 0xbe224ac245048e 0xbe667e88950c1a 0x3222114c65d0451)) (q (w 0x17c43fd44e58a7a 0xd744ce8b9c89ff 0x1d3a280c01f0ca6 0x194c5c787e71a36) (w 0x1f9400e879e8a17 0x17fc209850f0fde 0x1ffc28582150692 0xd742f988010a02))))) (q (q (q (q (w 0x7c34780290ca6 0x5144cb897a8693 0x180446888e31076 0x17bc237849107c2) (w 0x15e42c0855d0c8a 0x116c15e8355026a 0x18ac68c81c30882 0xa3400f868f16b6)) (q (w 0x7540bd88f28a03 0x173c2e485970e46 0x12f460045118a3a 0x109c28888df0a9f) (w 0x23443178acb126a 0x238c3df887b1152 0xa34327881f0ca2 0x34940428a688a23))) (q (q (w 0x6bc0e64557847e 0x444238872311e6 0x155c0bc83b5118e 0x127c2a884bf0bde) (w 0x14442208d2d0946 0x22c3df887b1152 0x23441c8828d103e 0x23ec328864f11c6)) (q (w 0xa3423941af8c9e 0xa344aa41cd8e26 0x6260c488f288e7 0x1b5c4c981af0665) (w 0x1c1c37588f90d82 0xb2c38087030e0a 0x2344471814505e2 0xee4280864f0ca2)))) (q (q (q (w 0xd2400f868f0052 0x286c2bc88d6835f 0x17cc0d7450196f6 0x1db45c78a48835f) (w 0x123c3fd87ef003a 0x14462ff87e5133a 0x334a2abc90b1471 0x2a2421687ef0a82)) (q (w 0x18b468c844108da 0x334a2b0c7ff0ff2 0x1fbc24f854108de 0x1f9400b86930882) (w 0x1c1c4c9856104ee 0x14442ff87ff0596 0x2dc0b4868f0772 0x2e342ab88010582))) (q (q (w 0x193c00f80290ff2 0x6bc5c685571002 0x7da0d7c0290692 0xadc0e141f7856e) (w 0xcc0d7427b84f6 0x17bc1f084908693 0xd5409a855d0c8a 0x11ac22d82bd0c56)) (q (w 0xd745ad81bb051a 0x1a3c40f8c3b0fca 0x6bc127824b003e 0x6bc3278348835f) (w 0xb1c5268c0c835f 0xd262c4847c8377 0x33621f0c5790e8d 0x32642428229061e)))))) (q (q (q (q (q (w 0xd3e1a7883a8453 0xcbe1f9832f061d 0x11ae58082b71a7d 0x2fec25c84550451) (w 0xc1419e4229890a 0x175403584b10842 0x16c32288950ba2 0x36c2408ca713ca)) (q (w 0xc541dc80b708aa 0xafc199405b8452 0x12c1d385e30442 0x12e417c85b1009a) (w 0xd2423583b9143a 0x16a035c01f0d1e 0x1a3c035848115d2 0x2f8202dc01f11c6))) (q (q (w 0x164a035ccd909fa 0x17cc02d40db8a9e 0xaec12a85be80b7 0x171424289fd0c8a) (w 0x8a600f805b0d1e 0x4dc324846f088d 0x7c0d7868f0112 0xcca114c229118e)) (q (w 0x9561dc8481126a 0x279412a8b350c89 0x7c02d868f0b8a 0x269a15fc2290576) (w 0xd844798257036e 0x3ec1de80d5000e 0x1b3c47c812b01ee 0xb1c37f87010dea)))) (q (q (q (w 0x115467e855105e2 0x16415f844108c2 0x8a415b8895017e 0x16c04481370052) (w 0x21ec45487bf035e 0x10dc0358cfc8453 0x1ae24286450b76 0x36a12ac25513c9)) (q (w 0x16ec21b8cfd0516 0x18b44f282550c8a 0x7c34782290b8a 0x6dc00840db80b6) (w 0xc12b836111e6 0x4ac1de80c301aa 0x23e436080f701f6 0x1c0c37a8a3f0d9e))) (q (q (w 0xbc416386ff0e02 0x191415d82b7017e 0x33f42a885bb15fa 0x36c220846108aa) (w 0x4dc014806b118e 0x6bc02d868f0112 0x21ec45487bf003e 0x462f9822909ce)) (q (w 0x16e315828b069d 0x16a035c2b71985 0xd3a02dc01f0d1e 0x16e471805b0b16) (w 0x20ec06a81c504ad 0x18ac15b828b017e 0xccc0518583048a 0xef448d8361000e))))) (q (q (q (q (w 0x23e4360838901f6 0x1c0438186f50d9e 0xee402d82c70dfe 0x1efc04481370052) (w 0x2344225887b1152 0x7c0d780110d1e 0xa54078400791c6 0x165440f822f0516)) (q (w 0xe2c44a864500ea 0xf8c009888f08de 0x25f4251802705e2 0x264c07d80c31512) (w 0x1c1c36786c10dae 0xb2c38087030e0a 0x112c34780070b8a 0x4dc014801f11a2))) (q (q (w 0x2dc00881690112 0x17cc16081af01da 0x8040c940078066 0x95a008c2490c9a) (w 0x19fc0c58cf902e6 0x2fc03a822f038e 0x207c00882b7112a 0x21ec3df82c111be)) (q (w 0x1c0c53e86ff0dea 0x3ec00180270026 0xe2c16587010d9e 0x13e419e400391c6) (w 0x46124864d0a06 0x1d41178ab70665 0xb940018011112a 0xef4013888f0716)))) (q (q (q (w 0x11bc07d8a890946 0x18c34780a30026 0x30c4be88ed0896 0x194c0b488d11236) (w 0x1944360899311c6 0x1c0c38386cf11f2 0xb0405b82cb0e02 0x3b4014801f0772)) (q (w 0x6bc19a8089026e 0x6ea001c5f3000e 0x1dc48640078432 0x150c24a88750516) (w 0xce00186590bfe 0x8f403f84cd1465 0x152c24a805b80ee 0x17fc30084130066))) (q (q (w 0x1a019c0030cb2 0x2bac003c1370052 0x79c2ff85391716 0x6bc00186590066) (w 0x20a42c8885280c7 0x12ac1fe848113ca 0x61c27c8a7d1a6a 0x8641638a510e06)) (q (w 0x2e2c031880d1112 0xcc0f385390d1e 0xa430085ff0826 0x7c0d78089026e) (w 0x1072019c0030cb2 0x265c1654063891e 0x205c00388ce81ab 0x2fcc54440db910e))))))) (q (q (q (q (q (q (w 0x27bc106883881e3 0x1c0c25e8539058e 0x29ac4db86c111ae 0x22409b8029103a) (w 0x112c09b802901e2 0x3de2618a3281e3 0x150c1f383e517f6 0x195c30085ff092a)) (q (w 0x17d452240fb8006 0x36c2018b910c02 0x3ec019801f035e 0x1c0c16540fb8006) (w 0x12540518a730d82 0x22409b802901f6 0x13e432240fb835e 0x86406a8a5108de))) (q (q (w 0x1a3c078888d101a 0xa409b80890bfe 0x13945aa80db0896 0xcc001801f01f6) (w 0x36e001864f035e 0x2dc32b80630c01 0xcc06d80030772 0xd4c21a80f680c7)) (q (w 0xaf420e85470922 0xb8461d8cb119a6 0xee405b868f0c9e 0x18c06d8033003e) (w 0x32442ff40638006 0x18c078c64f0c02 0x36c00183b9016e 0x195c27a40338066)))) (q (q (q (w 0x334c1f38c3a80c7 0xdb41dc84950c9e 0xc019824b00c6 0x1ccc36d8cb081b7) (w 0x36c5aa880d0726 0xdb440b8063103a 0xc019824b035e 0x104c02d854a81b7)) (q (w 0x18c32c86010bfe 0x5a02dc4950496 0x7dc15e8491085a 0x1a3c32782e119a6) (w 0xee4160805b02d2 0x3b400f80db00c6 0x2dc019824b035e 0x13ec2ff405b8006))) (q (q (w 0x36c02d80f10cb2 0x2dc00180330496 0x1c6419040038772 0x16e21a84968067) (w 0x18e001801f06f1 0x1db44018b291079 0x224446d801d136e 0x51401485a9133a)) (q (w 0x7c001806311a6 0xc47388210cc2 0x152420e40db803e 0x2dc33085ff0c02) (w 0x239c06d80630772 0x2242031c003003e 0xd74401800706be 0x239447388211376))))) (q (q (q (q (w 0xc00f849900c6 0x36e5c88a96800f 0x3640dc859b03dd 0x1c3436486870cf2) (w 0x43c2fa818705ea 0xe244be88eb14a2 0x2acc40180890896 0x304c00c80db1192)) (q (w 0x239c43e88ad0f82 0x1c0447c86cf0dfe 0xe443818a7d0d82 0xa416587071326) (w 0x1a4c4488219028a 0x234c03188e51042 0x17cc001801f000e 0xe00f8003150e))) (q (q (w 0x2fc30882b712c1 0x18e32889d2800f 0x3660f4855f0e3d 0x11bc38f8565162d) (w 0xd5406c8441093e 0x1c1c4c983b90916 0x238c0148219059e 0x51440f868f0796)) (q (w 0xc133841f11a2 0xcca06cc397003e 0x20ec04a823f0306 0xee406c80bf04d2) (w 0x37206cc00304ce 0x6240d140db856e 0x127c0bc855108e2 0x11042398d2d0222)))) (q (q (q (w 0x9a441d8295039a 0x36446380db017e 0x29f44c9808b0722 0x223c38187070d82) (w 0x51410c8abf059e 0x107c1e588d111c6 0x1a3c00182670052 0x21ec45487bf003e)) (q (w 0x44416408b903e 0x4c237838b056e 0x30c4be84a305ca 0x23e43608993077a) (w 0x28c38087030e0e 0x2afc3c982cf111e 0x7f4471844b0432 0x9bc05f883b00c6))) (q (q (w 0x200409b826b0112 0x99c014881f0116 0x4600f868f0006 0x1a3c008864f04f5) (w 0x4d43224063803e 0x20e2045c4910113 0x30e5ca8b370af2 0x264c24f846f0111)) (q (w 0x30c10c82cf0e0e 0x9a41b88d61028a 0x346c0148063017e 0x34ac076862b0882) (w 0x99c327862d08b6 0x4400f868f0006 0x4415b831a80c7 0x7c347800304ce)))))) (q (q (q (q (q (w 0xb3c1a886448113 0x2e3410c8527085a 0x1f943ff87fb0fe6 0x33dc4e285810a16) (w 0x2fc3be826904d6 0x15ac3168d1b0052 0x99c008864f0c56 0x18c00f868f0006)) (q (w 0x77a008c5f30112 0x9a41614029856e 0x1a014c029017e 0x44125802904d6) (w 0x1e0018267003e 0x4600182671561 0x9bc41e83ed152d 0x7c00888030006))) (q (q (w 0x9ac2464011800e 0x1c001801110ae 0x19643504003803e 0x463028af2800f) (w 0x261a014c6571339 0x22fa031c23d0762 0x300a044c8b307f2 0x2e8448940c39a1e)) (q (w 0x310431985830022 0xe4c57d8acc81b3 0x115c15c808a81b7 0x9dc621862d0636) (w 0x31b2045c64f0c0a 0x26448640dd939a 0x3de6768c0281e3 0x34c207dc3f7061d)))) (q (q (q (w 0xebc1aa410f8b22 0x1c4c557862a8223 0x115c2aa412b851e 0xe0402485aa826b) (w 0x4260848a1e8093 0x219a0b9c60f087d 0x24740c241898be2 0x6be1278d768327)) (q (w 0x6bc40482510f95 0x8f414483748373 0x345c1aa41bb8142 0xec423384590376) (w 0x73610682e8838b 0xf4468b8d590bdd 0xd1c0888c2e83bf 0xa3449280a1043a))) (q (q (w 0x7be44a86488223 0x77a0fbc1851249 0x7140dd84d30762 0x71469c80a1047a) (w 0x181413241bb8142 0x20ec3328824838b 0x1e6c31541df8036 0x8a610883fc83fb)) (q (w 0x18b2124c3f918bd 0xd4c2c942558c16 0x1e40ac42658696 0xa263458cf084f7) (w 0x346422b857d1655 0x2682147c62d0c56 0x104461d429596be 0xafe2068a668573))))) (q (q (q (q (w 0x7ee12e81fb0381 0x345a12ec74715fa 0xc3f142c38762 0x13ba170c01b117a) (w 0x6344814195832a 0x4bc0ca81a30316 0x217442c82310fd6 0x6640cb83090f62)) (q (w 0x31e4562849d09de 0x1ba435686d30e96 0x1d0439e8a3f05da 0x218c02a830915ae) (w 0x11bc3278601080a 0x21ac1c988690a36 0x1faa0caccd31012 0x82c11888650896))) (q (q (w 0x21ac65b899c832f 0x193c4cc81948333 0x65c1dc885b015e 0x82c43281990b8a) (w 0x120469a41959396 0x4fc13782d0832f 0x82e2cb84ea8333 0x329a174c2810471)) (q (w 0x1f520cbc1970c3a 0x6bc00d42f1803e 0xbe65ea862c85eb 0x36a182c11d00b5) (w 0x1c3c39740db828a 0xd261dd8918867b 0x42a0cac19514ed 0x42e0ca88610572)))) (q (q (q (w 0x17fa1a7c4310bdd 0x79c54f4351996e 0x32dc30041e790d6 0x42c359841c86bb) (w 0xd7404c85ff0a7a 0x32dc435831903ce 0x21ac2a4835083cf 0x17fa0f3c1e710b6)) (q (w 0x148c31e435d8a92 0x150c06c89a286bf 0xf7c49c811486db 0x2e4a08ac47701a6) (w 0x8f411d886b0a86 0x218a0f3c35103ce 0x21a41878a7118e6 0x2194437885b03ce))) (q (q (w 0xd4630185390a8e 0x13543138a291655 0x30ec1a843718afa 0xa3c2c6837086a3) (w 0x1174331821b0c52 0x13c210dc60306a2 0x91a147c59f031a 0xd84264435195ba)) (q (w 0x21b21b0c57503aa 0x183433d43718312 0xde63028a0086eb 0xe2645c86651231) (w 0x28921c8c66f1231 0xe5e337853d0b6a 0xaaa1ddc66f1a5d 0x88c4de814f0cde))))))))) (q (q (q (q (q (q (q (q (w 0x308a111c2810456 0x88c30083bb018a 0xe241c8866f1642 0x95c0698796818b) (w 0x181c38b40d384b2 0x66a061c16f0186 0x5f4479416f8cbe 0x79c436417b82f6)) (q (w 0x88e294852502fb 0x2352077c0ef07b1 0x196c324422b8be2 0x142409f8a4a8713) (w 0x237446f82310ffa 0xe46466881b10d2 0xa4413386050635 0x1a64381884b05a2))) (q (q (w 0x206c445824b003a 0x2384208840d0fba 0x17fc28785f70036 0x1f7218dc13f0c02) (w 0x21a400183bb989e 0x238400d88688797 0x9fe0dd827f07bf 0x193c40d820d0635)) (q (w 0x20dc434801b11c2 0x9fc3fe828b0502 0xa7c14e427f8bee 0xa7e14083ca853b) (w 0xf7a13fc27f116e 0xa7c45b8d03000e 0x2d8c2fb827f119a 0x292c133894e800f)))) (q (q (q (w 0x1ff409f865111ba 0x9fe00388df0376 0x21444a280350e3d 0xa2c0c1826b0762) (w 0x1f7456088371496 0x194446e83910a62 0x4fc24c800711be 0x206c13f81bb0ffa)) (q (w 0x9fe43483cb116e 0xd543cc857911b9 0x34640e184570522 0x306a14fc62b0c5a) (w 0x36417e8a0b0132 0x23f429588d50b06 0x23741068aa50a1e 0x99c1458a4b106e))) (q (q (w 0x237c127881b053e 0x6ec3fe8145000e 0x23843ee8003116e 0x238413f8c4f013a) (w 0x24a411540d990d2 0x264319828d08d2 0x237c06c8005116e 0x9fe4348499000e)) (q (w 0x3ee6b880fb0fa5 0x17c441b84ed11a9 0x237c3ab89011b8a 0x361c0c2429f800e) (w 0xa7c4ac8441185e 0x214413b860b047e 0x1ff407d88c31af2 0x206c04c83b104fe))))) (q (q (q (q (w 0x5141278005116e 0x1c46f80af0fba 0x21a406c86330932 0x1c11588de81b3) (w 0x5e413b823e81f7 0x1ba45d6816110a2 0x23f42fc87911202 0x20dc203820d1116)) (q (w 0x233422e84ed079a 0x237c12788e101b2 0x3ec40d83b1000e 0xeec00188b70132) (w 0x65c1aa40fb90d2 0x282400886290afa 0x233422e86530c0a 0x237c11580fb01b2))) (q (q (w 0xf2c45b4007800e 0xa045b14007800e 0x100c3004007800e 0x3ee1088a5a81b3) (w 0x27920cbc5451415 0x38c01f422b8ca2 0x6d40e740e38696 0xa7e32a89d884ff)) (q (w 0xb7c16d82250549 0xa966a98a88844b 0x33b218dc64f199d 0x19543244391850a) (w 0x97a1ddc605055a 0xf2e308864715c6 0x14cc06d8c2b17ed 0x60c25f857e81b7)))) (q (q (q (w 0xf8e2bb85dc87bf 0x1a1f2c999000d 0x139c18743ed8a6e 0xc562738314861f) (w 0x130a1fec4bd000d 0x13dc003440589ce 0x107e27980068823 0x1a210c5b5000d)) (q (w 0x141c00344358a0a 0x10fe2868006886f 0x1a223c4e70b7d 0x14ec00344678a7e) (w 0x11c62a0800688d7 0x1a239c4e70a99 0x139c2a5447d8a72 0x12362d780068917))) (q (q (w 0x1a24ec5bb000d 0x16dc00344ab89f2 0xc4618880068973 0x1a0c8c191000d) (w 0x138400344bd93be 0x134e2738a9e8987 0x1a26ac4e711f9 0x134400344e18e8e)) (q (w 0x1396273894689a3 0x1a276cb83000d 0x321c00344ef95b2 0x13d65e3800689e7) (w 0x1a27bc739000d 0x2c6400344f996fa 0x96e273825a89f7 0x1a27ec4e70b85)))))) (q (q (q (q (q (w 0x130400345039242 0xfa61f480068983 0x1a282c6db000d 0x2c8c0034327864e) (w 0x14265ee80068a0f 0x1a285c9f1000d 0x1cc003450d8d96 0x144662c800680e7)) (q (w 0x1a29bcd83000d 0x2adc0034539960e 0x14f62738da28a77 0x243a1dfc3bf000d) (w 0x1124003453f89ce 0x150627386888893 0x1a07cc0f9000d 0x434003454b9456))) (q (q (w 0xf861f08006821b 0xcba24ac4e70929 0x139c59a432f89ce 0x153e4af80068a9b) (w 0x1a1cbc397000d 0x3484003425d84ba 0x1e59080068aaf 0xd205ec4e70179)) (q (w 0x139c5bb403589ce 0x95613b825489cf 0x13e22aec3f707d5 0x34a2afc66f0bf6) (w 0x1bc02b40d384da 0x158616d81f30232 0x28c0608bdb0d79 0x30e40464565848a)))) (q (q (q (w 0x164443845679512 0x15d61428a610c5a 0x279217dc2fb135d 0xaa40ae457f8afa) (w 0xc9a0aec2ab05b2 0x2252039c42100e6 0xb722cdc6471aba 0x34a16bc2d70c4a)) (q (w 0xbf427a40d383b2 0x76640b85210eaa 0x1b8a186cbd50619 0x1fe45c685a584de) (w 0x16ae21086448b53 0x16be3fc8b8d1b89 0x6ec3ec80031165 0xfec6e445b38462))) (q (q (w 0x13de2c184f68b6b 0x1ce302865100e5 0x372c2dbc3fd0bdd 0x18142f888cb0762) (w 0x14c42d445bb9b36 0x232c40b8073119e 0x16cc2dd87d90be2 0x441618bd480e7)) (q (w 0x1cc29085a9119e 0x205c2dd87d90b66 0x1ce6cd85f11196 0x19d40cb8a37110d) (w 0x12fc381862b12b6 0x11a45ea85af0afa 0x17dc30582771b66 0x17c44658817049a))))) (q (q (q (q (w 0x22cc16080af0fb2 0x2be03988d3000a 0x17e40bb81d9119d 0x1c0c4ad8a37110e) (w 0x21341348297175a 0x234c00288b3015e 0x1640b824d00e6 0x22cc0018c650fb1)) (q (w 0x2be002883300e7 0x26411f85f1175d 0x2bc00288330516 0x146a78864800b) (w 0xfb400740059b36 0x5740a7885e815f 0x5761408d3c829f 0x2a6c26b86070aea))) (q (q (w 0x1994318862d0472 0x766140800511a2 0x49c16d45759a82 0x28d42168ddd0926) (w 0xa041f284d7065e 0x1ec6bd86650bfe 0x25c445981d900ee 0x15d400288d1083a)) (q (w 0x23420ecc2810472 0x11c2197c0051536 0x764140832f1a6e 0x1994300800511a2) (w 0xa044c6800511a2 0x358422b807283b3 0xa2c1bc8d1b0c56 0x26ec04e88d3038e)))) (q (q (q (w 0x23440ec88650036 0x17d44594073800a 0x15d614689a0865f 0x115c2ad89ab0635) (w 0x2741bc862b17aa 0x6c4dd8d7d11a6 0x1446881d910ca 0x6a44ae8a788637)) (q (w 0x180420688870b53 0x2e3418d8277017e 0x205c0bf824b0aea 0x8546be89190fb2) (w 0x26ec46780731066 0x23440ec88650036 0x22ca18dc8cb000a 0xc6c033800301e2))) (q (q (w 0x219400d89bb013a 0x3c600288d103b2 0xc6e11585d10c89 0x3c43ec82b9065d) (w 0x219400d88d31196 0x3c600288d103b2 0x3c415ccdcb07c9 0x764432801b1376)) (q (w 0x3122197c00511a2 0x1a6418485650e06 0x2e34125808907ca 0x221c299801d1a46) (w 0x9bc4678817057e 0x3c41b680731066 0x22cc2ba87f911a6 0x26ec19787d90006))))))) (q (q (q (q (q (q (w 0x2194002801b11a2 0x6c4dd860103b2 0x1446881d910ca 0x92c34c8c46800b) (w 0xfb41fe854e80e7 0x3c620789da8113 0xd64179833d0735 0xafe5b4824283b3)) (q (w 0x2c3c54082a916d1 0xcbe30785ee85e7 0x1bda19ec3fd032d 0xab416e435984fa) (w 0x3474279439b8cb6 0xe7c284454f8a72 0xf0c5138ce6873f 0x30d42a1846508ae))) (q (q (w 0x156c28543c39b22 0x22e227cc43509f2 0xe0427545099972 0x5145ba45af86fa) (w 0x16ee00188928b67 0x31822dfc68d0b5d 0xdf41bd851505d6 0x30cc5d245158702)) (q (w 0x12ac12145c18432 0x104e20980048b87 0x1f421edc3db063d 0x182418645cb8b76) (w 0x224a2e8c5eb0c0e 0x163426845d7803e 0x181431b88ac8bb7 0x282a309c37f0702)))) (q (q (q (w 0x123451646158afa 0x101e20380048c3b 0x12311c66b0009 0x198c00246358cb2) (w 0x102620480048c77 0x121ffc3ff0009 0x194c002463d8ce2 0x194e33380048c7f)) (q (w 0x1220bc4170009 0x102c002445d88ba 0x196633980048817 0x12252c4a50009) (w 0x117c002446388c6 0x197632e800488bf 0x12230c4610009 0x121400243a18742))) (q (q (w 0x12062408004890b 0x12241c4830009 0x121c00244898912 0x129e2538004890f) (w 0x121d1c3a30009 0xe9c00243a5874a 0x12b62568004874f 0x12200c4010009)) (q (w 0x12a400243f587ea 0x114e22980048953 0x12257c4af0009 0x11fc002445588aa) (w 0x54e0a9800488ff 0x120a8c1510009 0x57c002416382c6 0x12ee25d800482bf))))) (q (q (q (q (w 0x12258c4b10009 0x12dc00244b5896a 0x124624c8490800b 0x5a2249c4990925) (w 0x12641d441698932 0x12de24c86748753 0x108a20ec4990839 0x126423644238932)) (q (w 0x5b624c816c88db 0x106a0b3c49902cd 0x1174569441b8932 0x174620385d08933) (w 0x2b421b6c66106d9 0x196c455465f8236 0xa3e28e828e8cc7 0xc32333c64f07c9))) (q (q (w 0xdb41e1430d880e 0x446234811086db 0x5aa071c45901c5 0x92c0d4416b8a4a) (w 0xf0e32d855e8353 0x34a08ac12f0229 0x12e42f240d384da 0x225a097c05710be)) (q (w 0x17c45f488af16f2 0xe041be85f31126 0x11c022804306fe 0x2dc41a283430682) (w 0xdec4da84410582 0x2dc4311837f0702 0x117431644598582 0x17962f8889e8abf)))) (q (q (q (w 0x181c315866b8afa 0xd52336c4590502 0x18b468c867188aa 0xd542ed85e48ce7) (w 0x224a33ac6070c12 0xd5422b86798be6 0x19d43168d190cda 0x37e222cc28108b2)) (q (w 0x19b6304835508c2 0x116445484711535 0x1f4420685ba88b3 0x11c445689d113e6) (w 0x116442e88a90036 0x225c39d85b28b77 0x103c1fb84070fa2 0x2fa22d9c37f06fa))) (q (q (w 0x11402185f1072a 0xd141a18341008e 0x116442e85bb0b66 0x116622e892a872b) (w 0x16ea2d9c24d101d 0xe561ca88930be6 0x152c2ddcc4b0bad 0x203a33ac4f507da)) (q (w 0x19fe310867b8432 0x433a88a50a5e 0x188233ac39510fe 0x18864e0882b0422) (w 0x14cc40780af114a 0x217405788a5101e 0x19d61ca887f0cea 0x1882341c66507c9)))))) (q (q (q (q (q (w 0x21fc05788a50a66 0xed42884621872a 0x19fc45284f50b76 0xc4c43f80010a6a) (w 0xd0c0228be90cea 0xd1402180470682 0x188442e4001872a 0xd0c0228be90002)) (q (w 0xd1402180470682 0x18246004001901e 0x10c5f483fd0002 0xd0c1a08047008a) (w 0xed62f88001868a 0x273a2ddc89d05b1 0xffc449889705d6 0xdfc1be837b0812))) (q (q (w 0x81409482de8c43 0x1f4400e8c05082a 0x18842fa88931232 0x1c407850f114a) (w 0xa0433286011536 0xed4454801b10ba 0x21fc1bf837d06f6 0x2292000c001072a)) (q (w 0x35b440743b58af2 0x19ec5d2877b12b6 0x1944452852f16e2 0xe5443f8001115a) (w 0x115c3358354882b 0x105468c862b0c5a 0x445686050cf2 0x1a7c49683b4882b)))) (q (q (q (w 0x115c23487d106aa 0xdfc1be898d08ba 0xd0402380450086 0xed622083450686) (w 0x224c2fa83e517d1 0x193c315880f076a 0x1140218d1b06f2 0xd141a18341008e)) (q (w 0x22b4302839510fe 0x105445443b58002 0x2cc419143b5876a 0xdec29a801d041a) (w 0x203c20ac24f06fa 0xa0442e828b1056 0xed41ca887f02f2 0x143c00e8c048c43))) (q (q (w 0x32c4452880f039a 0x22b431088a90a0e 0x2174145882b0002 0xe5443f83b50502) (w 0x19ae20486008c43 0x203c299824b0b81 0x99c4548507114a 0xd0c146869f026e)) (q (w 0x10c02380450682 0xed4140885d068a 0x2fa22e0c39510fe 0x1054452817f09ee) (w 0xa2c41582671496 0x1a7c140885d026e 0xd041a183b5051a 0xd140218047008a))))) (q (q (q (q (w 0xe5443f85c10c42 0x34244074415901e 0x14bc5d2877b12b6 0x17d444f44f7842a) (w 0x24641f285c19126 0x22b427b88a90c9e 0x2174145882b0002 0xe5443f83b50502)) (q (w 0x17921cac4150fa2 0x229428388a9064e 0x105600088ad072a 0x1d5c4808dc5101d) (w 0x1054242813f16ea 0xa0442e828b1056 0xd041a1828d0d3e 0xd140218047008a))) (q (q (w 0x18142108645076a 0x229428388a90ca2 0x600088ad072a 0x16fc0008521101d) (w 0x444b837f06fa 0xed62ea8644872b 0x2fa220ac6230c01 0x10c2878513001e)) (q (w 0xd0c1a08047008a 0x14644528001068a 0x1474407400f8002 0x317445244f78002) (w 0xe54454850f09ee 0xdfc1be83d8872b 0x225c2d787690dde 0x1f421cac3950002)))) (q (q (q (w 0x364536887f17de 0x193c1ca837d06f6 0x21fc09e88a487b3 0x1484291851d1152) (w 0x170209ec3950002 0xe54330899d1356 0x2d3c1ec44f79152 0x6c10c88ad0b9a)) (q (w 0x13dc452838106f6 0x28d21ecc13d1152 0x7c42e388ad0ad6 0x41bf838106f6) (w 0x1bc44b5877b0b7f 0x1f4443f808d0e32 0x21743328a6d01b2 0x22a427b88a507b2))) (q (q (w 0x203c09e839506fa 0x1e8436985ae87b3 0x264c67044f78002 0x184c5b887811442) (w 0xdec27b81f10b7e 0x2174407813d06fe 0x5bc2f245bf8002 0x13dc31b8613115a)) (q (w 0x203c09e837f0702 0x16fc45283d90502 0x24542d7416f90ba 0x409e85f90f0e) (w 0x203c1ec816f049a 0x19cc2ad8644827b 0x22b404e8a35090a 0x4f43118281072a)))))))) (q (q (q (q (q (q (w 0xa04687867282df 0x18c21ecc13d0c46 0x181c33645af88c2 0x4f4311828107b2) (w 0x16fe1ff860087b3 0x3c1bf84f703e1 0x5bc1ca85bf1152 0x4f431183d9114a)) (q (w 0xfd4372400f8002 0xdc44983ad08ba 0x3c42e813d072a 0x24042d982c8806f) (w 0x20ac10a85cd0f06 0x153431582670516 0x192432282910406 0x22b4302863f090a))) (q (q (w 0xdec2e28519006e 0x217409e83950702 0x19c201bc001001e 0x7c609e816f88c2) (w 0xe5420083f50b95 0xdfe007885d027a 0x14545f485d71869 0x11c02280431126)) (q (w 0x21741a283430682 0xe8c43f8001001e 0x22945b0837f0962 0x592021c13d006e) (w 0xeb434283cd013e 0xc3c1f881190086 0x12d425880710746 0xdfc00783950002)))) (q (q (q (w 0x4f401b8b61114a 0xdec1ed85f88087 0x15e4314404586fa 0x112023c30d0ba2) (w 0xb94023887f0a3e 0x41d68c5f0b66 0xdc5b088a506fe 0x4f41ca804308fe)) (q (w 0x22b42eb800f10ba 0x21741ca8043090a 0x2fea000c13d001e 0x175c4568043890a) (w 0x2d84000845d03e2 0x4f41ca8037114a 0x1802000c00f10ba 0x4454800f8c76))) (q (q (w 0x12c2000c13d06fe 0x157201bc4b500e2 0xff450540458622 0x944532407188d6) (w 0x5961288a36827b 0x180a0f8c3f709d9 0x143c301430d88e2 0x1f1c00188248683)) (q (w 0x10ec21e85ee8687 0x53e0a782aa868b 0xdee3048607192d 0x312c0b884651479) (w 0xdf630485eb0c0e 0x1f2a1bfc21113c1 0x94411c82810122 0x2f344174381849a))))) (q (q (q (q (w 0x17cc43087f50faa 0x8e44f382670502 0xdf41c080950122 0x5c42c684df0a1e) (w 0x7c40443818bd2 0x8e4140838111fe 0x8f41c0837d1026 0xe56028876e8703)) (q (w 0xf921ecc4d30479 0x21b411c83d90c36 0x23fc1c0801b05d2 0x5c16a805e8703) (w 0xd544c6836b0c62 0x181c30585e909ba 0xa041bd837d0c12 0x22e469b83ec80bf))) (q (q (w 0x60c417817906fe 0x204c140898d0faa 0x11aa16ac38106fa 0xb54441837f9a6e) (w 0x17c140837d1176 0x17cc1bf888e85ab 0xdfe16a805f0502 0x1b8437a800901a5)) (q (w 0x16410881a50dbe 0xa4444e818711c6 0x110c122824707da 0x143c11d807709a6) (w 0x1f8400e87bf10f6 0x20ec000881f131a 0x60c0bc860b017e 0xb5402f82810702)))) (q (q (q (w 0x2616a85f306fe 0x12ea02fc6230b5d 0x415040d38742 0xb5600086808543) (w 0x1a921bfc0010d0d 0x435443db8002 0x1006000871c87e3 0xc2a21dc001134d)) (q (w 0x45fc430b8002 0x110e0008c66887b 0x4ca25ac00116e5 0x400641338002) (w 0x32e00080ca801b 0x5ea26fc00111e5 0x24245d640018002 0x2124441882f1ada))) (q (q (w 0x13441be860b003e 0x23fc00d824d06f6 0x18241aa83810306 0x7c409417b8c0e) (w 0x746e582f089db 0x29f419681ab1106 0x2eb45b787031172 0x2124417820d04d2)) (q (w 0x5ec2908183003e 0x17a400d84ed049a 0xe040bc837d0c16 0x181c30488ff06aa) (w 0x13de2f9886c89db 0x13b4004837d10c2 0x14562f9886089db 0x13b41bd85e905f5)))))) (q (q (q (q (w 0x157620b860085f7 0x182430382fb06a9 0x218465a884085f7 0x17dc47f806106fa) (w 0x47416b45af89da 0xfcc2498127072a 0x17c4c68077083a 0xc3c1aa811d8502)) (q (w 0xf9452186010c62 0x17ac33289710502 0xdf430286090c0e 0xbec0c184ed06f6) (w 0x2af427842d78702 0xfce184891519c6 0xb1401e80690009 0x61c1c58cd506ee))) (q (q (w 0x1b7c38c81a518f2 0x29c42ff84d907e6 0x218c30d861f051a 0x167426984e50476) (w 0xd541bd81790c0a 0x60c5de86070c12 0x1f2c00e81e70a66 0xbec16b885b032a)) (q (w 0x17dc47f80610702 0x180a01ec5af09da 0x1ba40d2818707d2 0xc4c17283210e42) (w 0x11f429c84dd060e 0x14cc3e5801d007a 0x65442d85c5177a 0x17a42d782d703ce)))) (w 0xdec0bc837d0c0a 0x13b42fb88ff00c2 0xf61c082fb0306 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,262470491963644308956066914310),(1,5704785945),(2,9445732885816805687392),(3,140754200436838),(4,138005354160321),(6,387334858734755856),(7,16711876704),(8,140203907653852),(11,990908478737612952),(13,8523808833),(15,8523522113),(16,136349911523356),(17,14496768148),(20,140204444623077),(21,125358621163673),(25,15200585531234789654536),(26,125359560679527),(27,9445732885817342435424),(28,4787228084364564846807963481251985),(30,16846200873),(31,66498447197157976588894356),(33,9445881516151193395296),(34,8191322759759008440422),(35,633898146012295776419179995232),(36,311994743918519630106273644550),(39,12986944728736519659541),(41,1693419987928547369),(42,1540287703718486089),(43,11678236816),(45,1144036915261628574),(46,8523653185),(47,1062962224954835040),(48,136897721466945),(49,1126025815689699476),(50,7140042078632064448836949919891488),(51,137455665553581),(53,17114292378),(56,1062975420436652134),(57,2109531549725444853037172623876104),(68,1148550411499913318),(69,1148554808540176571),(70,99136086609449551411879961),(75,120960776315037),(78,17181925502),(82,77380513806349738469163032),(83,16711852185),(84,152837887868951),(87,132506520658022),(90,125358553686081),(94,131957435752551),(95,1523770),(97,9445849990952325185656),(98,1121502420355907668),(101,387334858533429264),(102,9224444023324234522794),(103,1745083),(105,77380144776890474221011040),(106,240188780772618394743259725856),(107,140200350539933),(108,140754200223945),(109,2854842514966846140095571163919164011796832281),(110,7139940558178191818770932753309728),(113,66196547783655893411012756),(116,128656552190107),(119,6936836652629852321274109764878340),(120,1031441426146336916),(121,17181802683),(123,77380476944382940151128184),(124,137454323163238),(125,732894659248524229666949767173),(126,9224426005076293157021),(127,136352193511448),(128,314470926117851349313292787760),(131,38387564223371075928965168),(132,10330460438842279403528),(133,136902083813440),(134,9445858993204851482726),(135,1117023014346924152),(136,137454323146909),(138,240186664340763817448887787542),(142,190087290087958005515162193673497073418628441205735573),(145,900824939506114708),(149,9445858982205976715348),(150,303125),(151,633898146454972587193329123430),(153,15089873537195483340806),(154,1053963823135424552),(157,837705268912783389),(158,84629271813875194875027476),(161,140754200207561),(163,136904567333065),(165,1153027620096811165),(166,139654688088129),(167,1153054008711544985),(168,88521357598816),(169,106113677910112),(170,12987016787981905403921),(171,1148550411768570033),(172,1058449279075852442),(173,299615645498825792033369989145),(174,15302402220),(175,88520954880096),(176,732897075956465328004574511129),(177,106113677795424),(178,1693419985244069913),(179,5940563246247708852321),(180,864779649611399265),(181,794791661102189346211097845801),(182,7084274890716094791777),(183,15705284704),(184,2056396),(185,9408839397670125191322),(187,36574175300271255560060969),(189,1130529407397011497),(190,105561170247744),(192,732891939054749633958316810245),(196,125357211459648),(199,1148550411903107280),(200,11745419366),(201,4787228091315888309592081235746956),(203,8892393618949313044681),(204,96717644530285398955761693),(205,1153058959735431356),(206,1851579),(207,1720444883153936415),(208,1153058958124687547),(212,2048704128861886609078791503609881),(215,83571004416057),(220,105563317805113),(221,17114505373),(225,1153061709118161084),(226,140203572035741),(228,619042563936650639016216453292),(230,131945757810733),(232,34155881083312061513179161),(233,2292152471272627305893066048929821),(236,29017319088586640263872516),(239,1157519670758015020),(240,42540184510210216843025164645447368877),(241,124809335472341),(242,72846230087339015459291276),(243,136902083477568),(244,15839494331),(247,1153061709118423184),(248,118211795820646),(251,1026937825646706845),(253,105016045437099),(254,9224493562916980392000),(255,1053962173867958469),(261,13208377722364784074822),(263,732891937394493123879929782280),(267,96716463916146682937712657),(269,9187509991783576109120),(270,1126025814682861725),(271,106114751766686),(272,132503030833310),(273,864748859594186816),(274,9445602263834016719008),(276,89464680070537568997154854),(277,140203907711196),(279,131954281685164),(280,1286297),(281,1153058408771543191),(292,1121517267924459716),(298,17181671611),(301,77380661375799280354730087),(302,77380661357792576413204582),(306,1080994217999425708),(312,1581243),(316,9408924976508338536488),(317,1058449279075852437),(319,742796668516231240117492490276),(323,139653278580857),(324,9187469443989471477824),(327,13208377720163478659113),(330,7859159738450334056512),(334,11585127267880887640093),(335,140204511707329),(336,38083487868848175575072774),(338,2292152473388247490217567324602400),(339,1144036915530088609),(341,1153054008711544992),(343,460550268789637375551762309145),(344,1148554807130562720),(348,140754200338585),(351,12752109671),(353,140203505000661),(362,1783450743219552262),(368,1144030863786180673),(369,179227241136199),(372,1581220),(376,954846692409614360),(377,14429986919),(378,83571407069241),(379,11953940565911115702281),(380,1153058959265538236),(381,16846201033),(386,1144036915261628577),(389,59485184133954048180570436418668724230),(390,136903694819430),(391,13423403111),(392,118210990497894),(393,14362935495),(394,14362927207),(395,141303285129407),(397,77380661420846272684474588),(398,125908846862509),(403,1148550411500306534),(404,14899937495),(406,1085493419445952713),(407,140202900938962),(409,136354744402040),(410,1116958682648092697),(414,8892393618948440531046),(415,8560262142083443769353),(416,16711876713),(417,864785696656367660),(418,15168397467),(419,129207985995964),(420,136904567333017),(423,124259646791890),(424,188027629133894),(426,15705260236),(428,14295769261),(429,1585320401457225760),(430,140754200436937),(431,732891635790277062173288349721),(432,7221280614359363798183568682098724),(433,9187527997934338220096),(435,1532061),(438,9445854494553026502782),(440,136354744238144),(441,77380144857966262831390878),(442,1153061708111528111),(444,140204444451004),(445,16846266597),(446,16846201045),(447,1751925545827958790),(448,16846200996),(449,10330460438842279403540),(450,15302557817),(451,140754267504797),(452,9408965514402811355326),(455,1744933),(456,1153058959332483245),(458,131953275011231),(459,9408961006403526860902),(461,1148554807130587296),(462,12396716465226405969936),(463,77380661380311125379850342),(464,132505178579040),(465,132505178546272),(466,114912455172192),(467,132505178087520),(468,941364485729419361),(469,1080978823225868432),(473,140754267447469),(474,77380661420846272952910033),(477,17114579137),(479,121510599237734),(481,636376444459050631286431948902),(483,15237474508084322050083),(485,9445881488110492541100),(492,1343591),(493,1805968741356404742),(495,129207985799341),(496,1148550411902599270),(497,77380144857965714686648528),(498,140754200338534),(502,132506789388390),(504,1841997538375368710),(506,119311441764448),(510,15369789542),(511,136903762042976),(512,1769972933713297474),(514,128658163130471),(515,119311307448416),(516,136903762026592),(517,119311307055200),(520,128108339716198),(521,136903761928288),(522,136903694753888),(523,136903761535072),(525,9150562459341049888865),(526,8006850814871858249825),(527,131407277744230),(528,140203907735654),(529,9150562459340244189281),(530,1581213),(533,124826276785104381853261853),(538,1071984269831225446),(539,1071984269830963302),(541,262470491963644309505084358662),(542,215421515808933400127878594564),(543,1071980969417031782),(545,188180789725234124029280960516),(546,12987079838376621506589),(547,1080995317913337959),(548,77380476912866540463390822),(551,2292152471272627305893065981820957),(553,121510733455456),(554,14832853088),(556,118761551241312),(558,14832803936),(559,121510330343520),(560,14832738400),(561,14832345184),(563,132506789159014),(565,128108474212454),(566,8154442781860312612961),(568,136904835670118),(569,1117020815994978407),(573,18777454972011057539135551994618650632),(574,136904835899494),(575,122610245099616),(576,140202699612256),(577,122610244640864),(578,140202699579488),(579,122609976205408),(580,140202699120736),(581,1080992018976014439),(582,132507192090726),(583,140204444623049),(584,1004422578033639521),(585,1144036915529629793),(586,17113989223),(587,1144036915530088606),(588,121502478008348),(590,140203773485158),(594,122610379333728),(595,122610379268192),(596,122610110439520),(597,131407277252710),(598,141302076940384),(599,141302076547168),(600,9445732885817342951520),(601,2109620682314967801158933888106504),(602,15053020599040051159106),(603,9482770504547611181153),(604,132507191599206),(605,9445723876418527690848),(606,7969961829224621981798),(608,1085496715363328102),(609,1031441426146426982),(616,1062975419899781222),(617,1220711),(618,109959283810407),(623,32039854976030798694629380),(624,1148547663123529830),(626,1761383),(627,1080995317913362535),(630,16846356709),(631,1148550411500175462),(633,136904567357542),(634,132506520682598),(635,136352327442496),(636,628946084066470756173240369254),(637,8781695138458540515430),(638,633902075796053851399440171111),(639,125354795540508),(640,130306758541412),(641,132506520494182),(642,1121524407165812776),(643,16712081510),(644,8855392024066247000113),(645,1062977070777794662),(646,8449568162988040175702),(648,15772303462),(650,116561118437440),(667,8892362084404596113510),(668,628948804444712786571789123686),(669,125907571679334),(670,9224227824150619799655),(671,1117002665797935145),(672,130307430572135),(677,1085496718383431782),(678,1080995318114664551),(679,628948804444712786571788755046),(682,128657491853352),(683,136902687793254),(684,15495773987504701005869),(686,140754199715936),(687,1153058957856047200),(688,77378373754336014241161367),(690,57427186480446473649725448),(691,279803768724151307705702940697),(698,140751783829630),(703,1153061708111847644),(717,77380661420846273020133608),(722,299615645498681665848298676249),(724,137486206760023394685270405791279044886553),(725,9445881521099398430822),(726,13503584176538450182190),(730,118211795427476),(731,137454323122278),(733,1153027620096835728),(737,131407277441126),(745,122060489269402),(749,125907840344166),(778,8671014675666288943305),(780,10536452136),(782,9445818462457673941094),(785,17248559200),(794,141304358969440),(797,17249017952),(798,141303955857504),(799,17249067104),(809,17248952416),(812,141303418986592),(814,141304358903904),(815,1319071),(817,1148554808607121596),(819,140204444524646),(821,140754200207456),(824,128657693180000),(825,1153058959265333344),(827,1751936541212590084),(830,1787965338231554052),(833,136904567169126),(839,16845357141),(840,3547417),(842,1116976274834137129),(846,9924726655810712150020),(851,128452426897000134244384806),(854,3481929),(856,3219733),(861,125356943442068),(864,3449113),(866,139654620758101),(867,139654620758117),(870,99437985838298551369801736),(872,3547421),(873,3481959),(875,3481969),(876,3514697),(881,299615645498681674095508324377),(882,120960776315090),(884,3547433),(885,3416365),(886,3547437),(888,3449161),(889,8744810659159844683820),(890,3383611),(891,1745084),(892,8117522257818525302825),(893,633900866390546823362899493064),(894,120409141239978),(901,3187055),(906,109958746939495),(907,1117021365281136760),(909,96717644530288698296041497),(911,140200350539946),(914,120409141239980),(915,299612925157333123598914027549),(922,279804977834523939713377796104),(927,137454725931218),(937,125906699264148),(940,3416421),(941,3449189),(942,3481957),(946,4685981958111746596951),(949,38387564232380474274332752),(952,140753663393965),(953,96718751334931471333040153),(958,837764099160416317),(959,111225344823623436009480237),(962,10957874945921974403120),(964,3088753),(965,111225344855152482161369129),(970,140751784075421),(972,4464621008333893345312),(983,140754200338620),(986,1720497661725753406),(1016,25390246441303525124259844),(1017,1053962173263609884),(1032,140753663123629),(1056,140754200338625),(1058,38387453524891685003911241),(1061,96717644530288697490612249),(1071,132504104607902),(1088,10805756048),(1098,17114325136),(1100,12819243169),(1101,9445858993754607157413),(1102,12953575568),(1104,1153054011329126588),(1105,1153027620096811168),(1140,8449599696438547857609),(1141,12986944727088997072925),(1142,12987016787980898795549),(1143,1745053),(1144,140754267504833),(1147,16846094462),(1148,3416405),(1151,16846200958),(1152,3547457),(1155,132507057864922),(1158,15302230164),(1160,1360021),(1162,3383655),(1163,1360025),(1164,140754200207513),(1169,71284334221343605186022511657191997465),(1176,1053963823135326272),(1177,137454121869525),(1178,1117023015085490296),(1179,13208332683068834390054),(1182,1157562004975632428),(1184,16040575151),(1185,136904768659655),(1186,15168323771),(1188,1126029663510429853),(1189,999917878962200726),(1190,118211795796121),(1191,14295728292),(1192,176479737282616),(1193,96718234826097956214775833),(1195,16779067605),(1196,12987079838376689066016),(1197,3449209),(1203,8412688192243150422164),(1204,140752186941628),(1205,3383679),(1206,136349710483500),(1208,1581204),(1211,11806605293655255547936),(1213,792315780876008606474164346905),(1216,1126004373065261205),(1218,1745060),(1220,141295700672576),(1221,1116976278055755800),(1222,1540249),(1223,140754602008669),(1224,1157562007659987028),(1225,3514721),(1229,117108324352148),(1230,140754200436965),(1231,140754603049148),(1237,140754200223957),(1238,136349710483484),(1240,16779067541),(1241,3137889),(1244,1343641),(1245,141303955308640),(1247,977391630326628436),(1248,15369511085),(1250,1153058958929789101),(1251,14295449750),(1258,1148555359905636415),(1259,4228177943),(1260,1153061709118554305),(1261,1031443076219478164),(1262,36573843258876829008003104),(1266,140754603049180),(1267,1417380),(1268,140754267250885),(1269,17114063001),(1270,140754266464349),(1274,138002400739352),(1275,17114292374),(1277,1720444883154165822),(1279,1067458672320086080),(1283,111225344864159682825420845),(1285,8707908163813708046537),(1286,1157541659983741012),(1287,140203907580092),(1289,1157562001888378944),(1290,111225344855152483302383633),(1292,17114341564),(1294,1117025214645616760),(1296,140754267373761),(1299,1085496718383685828),(1303,1153061709117382719),(1304,14093884491596093202491),(1305,17114611922),(1306,17114693825),(1308,1693439229918904348),(1309,120410819035284),(1311,3383639),(1312,136905372795073),(1313,136905372770497),(1315,1153054008308637780),(1316,1148550411768528940),(1317,4464621008333759127584),(1321,3514649),(1322,3088665),(1323,36573843218329037118291988),(1324,96716463925155532466659369),(1325,732891937394506636878170759173),(1327,1720444882952659003),(1333,693275741144415467583658205204),(1334,140754200223897),(1336,4685981958111478079561),(1338,1121517267253207213),(1339,125357211164736),(1340,2048704126141286925042070294044694),(1341,279796514172965306069961351188),(1342,3449129),(1344,1761446),(1346,1581209),(1348,12987016787981905764384),(1350,111225344864155832655814697),(1354,2109531549120834369277268628602888),(1357,16712007873),(1361,140754200109205),(1362,299612925157333124148669841437),(1366,96716463925153882460987421),(1369,157),(1370,14295728281),(1372,125358553636948),(1373,11806208975237504245777),(1374,319511),(1376,299615645498825792032363225113),(1377,299612923976718983233360175136),(1378,99135754568056224639950865),(1380,990910129817329812),(1381,137453718962285),(1383,160950341060645181805954252808),(1384,12752003231),(1389,140754603065531),(1391,1212477),(1393,16040427691),(1395,128654404575399),(1397,15301517352),(1399,111225344855152483302449200),(1402,210022760964158),(1403,137454121836757),(1404,1148550412104351937),(1405,13577880060690558484528),(1409,1058450378654703789),(1410,1153061707172241598),(1412,1022603762377029074485538250853),(1413,594275903767804233058056151084),(1414,1067482317055295675),(1415,1761470),(1416,1950092727538901018),(1417,1080973869852729385),(1418,1080989263015518249),(1426,2292174757820739162940200003551238),(1429,1053962173263904832),(1430,9445723863223045193772),(1431,1126025815689371805),(1433,141303955308608),(1436,742796666782169733297973993489),(1439,732894658104826098746225098777),(1441,2576128492272046993798200480104454),(1444,132505916678317),(1445,141300197212272),(1448,125354526810136),(1452,2576128492272047016320048250077190),(1453,140754267373725),(1454,16779067607),(1455,141295700803648),(1460,11678310503),(1461,9187564044320858873880),(1462,140752253591678),(1471,130299644903468),(1472,14093884482798926438459),(1476,103915391909916),(1477,131956697071701),(1479,12683935772),(1486,125354795245596),(1488,1153051261677510782),(1491,141300197212256),(1492,12684099612),(1493,1261038684137005063),(1494,96718751334931471333171241),(1496,1053962173800874068),(1497,103914049601560),(1498,96717644530288698228932637),(1499,10330856755609555116040),(1500,17114341526),(1501,10330469437794794242065),(1502,864785694038827049),(1503,1153061709118554207),(1504,299612925157333124148669841433),(1505,17114341542),(1506,1067438881110786076),(1510,2454429073217281910647686554689561),(1511,1153058959735431388),(1513,314473343821745466103629717545),(1514,15705284821),(1515,12752044187),(1517,227054990180374),(1519,14228070440),(1522,13909137799641668452400),(1531,96717644530287598515912729),(1533,1153061708514549982),(1535,633898146676459638310772990149),(1536,16779067611),(1540,136904835899580),(1543,89466045341268206191714312),(1544,89466044926932641957191688),(1546,1720444884026662999),(1547,886442448789753047775185723462),(1550,2150175607069896720337866078683142),(1551,84626873593025476553809925),(1554,72846488485888830138253452),(1555,1153061709118038183),(1558,96718751479049958212435999),(1559,619039238763389849583985402004),(1563,89464679944441726964629529),(1565,17114800344),(1566,136904030486717),(1568,1153061707709063373),(1570,1589840494832918615),(1572,96721112518173455911616544),(1573,1053968221517553861),(1574,120411020501140),(1577,140204444598462),(1578,137454121885915),(1581,1026930674324283433),(1585,16712081637),(1586,1417369),(1588,71335183677961896250147016),(1589,125359158362309),(1590,12987016787982039982112),(1592,96718234970215894344867865),(1595,1117018066141388884),(1596,99136086636478846428848136),(1599,1144042963045359742),(1600,136904768659657),(1601,4685981958111075426377),(1602,140204444418241),(1604,140204444623080),(1605,1153058958258700445),(1606,279807093712908632553433726984),(1613,1126032411752628381),(1614,17114079391),(1616,12987079838376621899805),(1617,12986944721039938265109),(1618,11584834533905108541466),(1620,84628386370172851560062996),(1622,15906676954),(1624,17114800360),(1625,1117008714118381652),(1627,141303955193920),(1630,1157562009539035248),(1633,12752216218),(1634,125354325606428),(1638,1720444883556638767),(1640,1153061709117513823),(1642,1360031),(1643,12986944727637813633041),(1644,14899929286),(1646,68916889244808478203642004),(1647,1153058959332778172),(1651,1144042962843959422),(1653,99136086636484343517200452),(1655,8449581680390569533588),(1661,128657693294805),(1664,1053962173263740972),(1666,136905372639433),(1670,14765719765),(1671,1153058959735480508),(1674,9482743415871583944800),(1675,140203505000658),(1676,140754267250876),(1677,140204444328124),(1679,1080989268317118505),(1682,129207985799332),(1689,96718529974004236354453529),(1691,1540199),(1692,120960574849172),(1694,15302361260),(1698,125906632155284),(1700,1532052),(1701,125906632155293),(1703,1745089),(1704,905319193217540233),(1707,9224403481030506987717),(1709,77380144857966264442298513),(1710,9445818464107210014865),(1714,1153061708313092311),(1715,9150670558377631498360),(1718,1693419985244266537),(1724,38386973832963681618952221),(1730,12987079838376688885791),(1734,2454429082888872953025903139823645),(1740,1532057),(1742,139652204839033),(1743,96718529974003135836135456),(1748,188022797295623),(1749,299612925157333121948908331037),(1750,7379400247656378327068),(1752,9371999953267922804862),(1754,8006589573652508475420),(1755,15705284765),(1760,3088737),(1762,96718529973994889230417949),(1763,118757524684948),(1764,118761685459092),(1765,1253479),(1767,125906698207260),(1768,118757994471572),(1769,1053968221718880453),(1770,16175177946),(1775,1860056472676524094),(1776,11611119769),(1777,1720444883154198590),(1780,1126020866880536749),(1783,136349643087896),(1784,140754267127995),(1792,732891031327407791653662302216)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2478301 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x290c318830f0239 0x25c4140860107ca 0xf440485550cca 0x181c2f5818305f6) (w 0xe041be86050c12 0x17dc47f806106f6 0x15fc1aa403d89da 0x2bda030cc4108ba)) (q (w 0x1464560406983c6 0x1161d68044823b 0xbf430a8a3b06a9 0xf41a380fc832b) (w 0x78e24683e281fb 0x15f42f783b706a9 0x2a6c43742c5807a 0x19842a742d788fa))) (q (q (w 0xb5c170855707ca 0xd242fb8dcb11ce 0xbee2fa88bc85af 0x71c2fa802b1179) (w 0x9a442b402b91b6 0x83429580e313ba 0x15e441e88db19ce 0x326c4a4858b0b06)) (q (w 0x134037819281c7 0x40c082811702da 0x18241e88ce706de 0xf430b860b0c0e) (w 0x8fc0a280e30bd6 0x15d414a8b4b0ca6 0x2dc14684690142 0x17cc45e825111ca)))) (q (q (q (w 0x9bc4ee40e391ce 0x160c4784105841a 0x23945af8117807a 0x114c474416d90de) (w 0x54c0974193875e 0x11b2097c65902c6 0x9dc0f4872506ce 0x22c42ca84fa852b)) (q (w 0x1bfc4b589fb0c72 0xa544248297175a 0x9342c1853b105e 0x22e4196850f10c2) (w 0xff429a88830a62 0xc8629085f718ee 0x18741a4c4551761 0xd9e01e8653179e))) (q (q (w 0xff419683210746 0x14d463b88b91106 0x17dc28785210a62 0x194c08683668643) (w 0xd9e1f683a3007a 0xd9c01e86530891 0xdbe13b8aca86cf 0x5da1b3c3671571)) (q (w 0xdde126829704d2 0x21841bb8d991091 0xdf614687f486f7 0xc4a1bdc37b0fa9) (w 0x2ec21c0c41307fe 0x2ec21f1c5770b0a 0x2b421f4c6450902 0x217c15583f39132))))) (q (q (q (q (w 0x2a0420e44d98cde 0x2274300816316d2 0xb7c062854f8552 0x1c2e284d905b2) (w 0xa0452085490cde 0x52e141814a818b 0x66a141ca470fe9 0xd220cdc28109da)) (q (w 0x181431f862d1a32 0x34642bc834889b3 0x22e4506862b0c5a 0x15de12688128693) (w 0x12c22bfc4ed179d 0x15fc55c447f88fe 0xeca2c2c01b0bee 0x18440e143b3813a))) (q (q (w 0x16045d841c384e6 0x70a2d7c62b1a32 0x182c2d741c3856e 0x2ae445d45af84e6) (w 0x54c0b180568b67 0x18244e280b48b7f 0x70c45e82730b5e 0xb6432f821e8387)) (q (w 0x8961518273044a 0x22ea0e1c1c310c2 0x163c45a85f10bfe 0x28cc202841e8547) (w 0x104220fc8bd0c8a 0x13412385ef16d2 0xb7c16c811b02ce 0x1dc20f801b10c2)))) (q (q (q (w 0x163c4f3823b03b6 0x10bc22a842d0256 0x2ec414586090c5a 0x319415185910b02) (w 0x1de2c788b50be2 0x18ac2fb84ed1571 0x204a095c28b00ee 0xe444e41db8a62)) (q (w 0xe61a682d90552 0x1dc151c28b133d 0x327410f82d88553 0xe45d84411855a) (w 0x18c431584310c0e 0x218413e80770386 0x4ac15488bd0036 0x87c1f988a28073))) (q (q (w 0x6c430827d0072 0xe609582a9117a 0x1ca03bc48507d5 0x22ea039c137003a) (w 0x18345d8412b8aee 0x119c1cf859b0c1e 0x9a40ad41c38842 0x7b60f682a082b7)) (q (w 0x22f401c82b70795 0x28ba13ec2770036 0x4fc1668c6d013a 0x22f410a837d0543) (w 0xe4417884904d2 0x126c2ad8bbe8553 0x18ac68c84410b26 0x264c04e82a906f2)))))) (q (q (q (q (q (w 0xe4c3c187811202 0x105c4df88830efe 0x22e401c882f0c02 0x9f445d801b117a) (w 0x1fc2154c8b51572 0xd8426482cd8366 0x543758759039e 0x2fdc259870102d6)) (q (w 0x9a410a8571028a 0x5ae125852702fe 0x170a1bec4130c01 0xa4462985ff0916) (w 0x204c3db816b06fa 0x6c45e82a90faa 0x2ae445d827d1092 0x22d401c882f1172))) (q (q (w 0x4dc0988442873f 0xbbc1cf81a90282 0x7541b084c90362 0x1b843758759039e) (w 0x5ac1be8883186e 0x9a410a85710f6e 0x20bc0bf827d1092 0x22d445c85270072)) (q (w 0x1f5455c88bb1026 0x84440941318552 0xa0401c8d3c8283 0x1c098c13110c2) (w 0x9f61ae81308363 0x51453c80a30929 0x28c53c42a98496 0xa343fa8495026e)))) (q (q (q (w 0x6c45e82a90692 0x204c3ea824b0bee 0x6c413e8883013a 0x83445a817f0b8a) (w 0x21842fb801b1026 0xe44178131018a 0x1242b7827e8363 0x1b4c49b84eb031a)) (q (w 0xd443a0873d0dda 0xa4444a811500b2 0x171412382430146 0x143c300841702fe) (w 0x12600383091912 0x1df40248c2716d1 0x366411888490fea 0x83445a87b7013a))) (q (q (w 0x22c401c882f1026 0x123c441800714da 0x218400d88bd0362 0x1262fb8131018a) (w 0x16ca08ac4610c51 0x7d41ba40498092 0x9bc14188488263 0xa0469b41b184d2)) (q (w 0x11542308bb083eb 0x9fe140805e84fb 0x13bc1f68bff0a15 0xd9463442838842) (w 0xfb40e1850b0bba 0x70e210804907fa 0xaa612880071175 0xb841b383211781))))) (q (q (q (q (w 0x99c1068283117a 0xf445088610892 0x204c1548583015e 0x1241f68039105e) (w 0x3140cd40af816e 0xf8a154c0490507 0x10840e183131aca 0x1612177c04909de)) (q (w 0x160c2858c6906d6 0x218402483fd07da 0xbbe17788bd0552 0x22841468c0108d9) (w 0xfb41b38585007a 0xff419682a910c2 0xbbc2ab88bb0092 0xcba057c0af0faa))) (q (q (w 0xff40e183e3076e 0x2bc45e41c38092 0x160c02440af8386 0xc845e941c381e6) (w 0x6c2bb8039105e 0x204c43081c31092 0xe1a0e1c0490506 0x22f2141c583007a)) (q (w 0x9f2177c1c30c0a 0x204c1068521154a 0x6c400882830fea 0x166c45d85b10aee) (w 0x12401c882f0bfe 0x22f41548861015e 0x191a057c2ef0386 0x12fc2d8856903f6)))) (q (q (q (w 0x2a9422a8bb1065b 0x6c431582830fea 0x143c17781c3117a 0x8342a188bb0aee) (w 0x218402480af1026 0xbbe01c882f0552 0xbbc3fa8aa508c1 0x8340d880110506)) (q (w 0x150c45d88130aee 0xe441780af0a1e 0x21840e188bd0092 0x2be02485830552) (w 0x2eda0d8c2b90091 0x92c3fa8495026e 0x294c55988130faa 0xf640bc81ab0dce))) (q (q (w 0x6c43ea824b003a 0x11f4287801b117a 0x2bc45c88130422 0x151c4418039105e) (w 0x6c645d80490bfe 0x8041cd84a90c95 0x1220e1c2ad03e6 0x22ec0d888611082)) (q (w 0x7ce22d8b5a8363 0x18a4315828d08d9 0xd341a9803d0afa 0x93455242838092) (w 0xa0414688610fea 0xe4417821104ce 0x2bc45c88130a62 0x31545d842a98362))))))) (q (q (q (q (q (q (w 0xf4154862d1a32 0xa0e141804907fa 0x9444308a850fa9 0x97431542a9849a) (w 0x22e2177c03d0afa 0x6c415480af00a6 0xa045d6886080a7 0x20bc079862b1092)) (q (w 0x6c4154803d0072 0x2eb4424432f8092 0x2884316886104ee 0xcbc2be8bb108aa) (w 0xaa401e8039105e 0xfa2197c0490362 0x165419788bd05de 0x1e3448086d70b92))) (q (q (w 0xf42ed80530f22 0x20bc10882830092 0x2bc45c85310072 0xa5c0bb40538362) (w 0x2ec443082ef117a 0x212422a82670502 0xaa407986290c56 0x14c2b584d1007a)) (q (w 0x22e401c80490506 0x14e40981b1015e 0x218413b83771091 0xe44178a210c5a) (w 0xf40d880af1172 0xa041bd43498092 0x15f44ad862b02ca 0x11541978bb10e06)))) (q (q (q (w 0xf4409834908c2 0xa0c0248039105e 0x22e40d880531106 0x15f426c432f815e) (w 0xd26024827701e6 0x240416482a91025 0x165414885c90f06 0x2ec424086450c92)) (q (w 0x9f44f2856b0b1a 0x9b414088610a12 0xd24177884909b2 0x12401c882f007a) (w 0x220c29787f50506 0x6c405788b900a6 0x2d6a029c32f117a 0xaa6076803d0932))) (q (q (w 0x14e024828300a6 0x2762141c42510c1 0x15f4057805309ce 0x12401e82810c56) (w 0xbbc08388bc85df 0x15ac0298519040a 0x22e4024803d0c56 0xa0414881b1015e)) (q (w 0x22f40a0810685df 0x13422389d90522 0xbbc16f811b02ce 0x14c28c8039105e) (w 0x6c405788b90ad6 0x34645d881f3131a 0xa04315857d04fa 0x136024803d1442))))) (q (q (q (q (w 0xb6c037839502cd 0x9f401c804d05b2 0x15f45d881f3015e 0xf45108d190c56) (w 0x1360248281131a 0x6c428c82af105d 0x13443088b900a6 0x14a083c0af0072)) (q (w 0x41c3fa411b9b96 0x21241348bc10552 0x14240298519105e 0x12405788b90072) (w 0x218408d87d5049e 0x1fd2083c1b1009a 0x15f404a827d1582 0x9dc0798d490c5a))) (q (q (w 0xf408d87d5020e 0x14640248039105e 0x6c405788b900a6 0xdca01cc04d10c2) (w 0x1362d88bfb0912 0x14e32383a71129 0x2f6c6ef89d709e1 0x173a057c59d122a)) (q (w 0x1b5c3ae84c903b2 0x41e22e862881e7 0x1b941e884070605 0x116c6d8411b8132) (w 0x15e41c3414196da 0x1f8a0a0c09d0282 0x198441080e30462 0x32a2071c5c50282)))) (q (q (q (w 0x28c3608a7d1822 0x9bc0cc8acf0e06 0x2084106824b003a 0x29f46074141828a) (w 0xb4456787030146 0x28456f88210496 0x740a281411006 0x1d4a0a0c821041a)) (q (w 0x18bc63f83df0792 0x59e01e858f0516 0x200a04bc409012d 0x51409f87e31bc2) (w 0x105c0488dd083b3 0x25a094c1d90252 0x4dc401809788be 0x76409487e305c2))) (q (q (w 0x10142f741298bee 0x1ad4358808e83b3 0x19bc00340a98152 0xebc1d682a683e7) (w 0x117437d84bb0962 0x16c01b427d8812 0xda41d683ab0096 0x117413e86290df6)) (q (w 0x26ec04e82fb0812 0x1f8a02dc319098a 0x17d445e81410056 0x2ccc262828b107a) (w 0x1ba461b87e28057 0x1dfc0bf8783131a 0x328c1eb80a88283 0x60404684a10212)))))) (q (q (q (q (q (w 0x212c1688ca90182 0x1a4437486f11326 0x1e0c3bd87811202 0x7410c83930a4a) (w 0x4b461b40a98496 0x4b634886e91952 0x92453c83d71191 0x128417284c70882)) (q (w 0x1d5c04683251512 0x2a42e7812d0e42 0x26343f1801d0496 0x8641c985250772) (w 0x2a60a0883d0252 0xac054898d05c1 0x19844728b330bee 0x1764314402b9042))) (q (q (w 0x18ec13e805b0bfa 0x23dc22e8319098a 0xac4dd405b8812 0x2a62c1862e8057) (w 0x4a613b8281107d 0x2f3a096c6690335 0x102c22c4141807a 0x101c1d184ba8337)) (q (w 0xa9e101854c84fb 0xee4347803d0169 0x57c0a880568553 0xb6e216849082a3) (w 0xb7e20b86350c01 0x2202049c0931335 0xc5c01c42ef8096 0x367405a84dd003e)))) (q (q (q (w 0x47c04185ed086a 0xce420782451b96 0x32401283370662 0x12c04882ef018e) (w 0x155a012c9eb015a 0x244091408396d2 0x2b412280510106 0x9400d88e719aa)) (q (w 0x29c17d402593d6 0x371a041c2d711b6 0x5da056c0ab0122 0x20c36240c7849a) (w 0x236c07888908193 0x3c604f852b0a6a 0x20f41068aa50335 0x3c4118828b1006))) (q (q (w 0x32445e8ab504ce 0x208404188e7049a 0xd2c2198cdc8193 0xec46e380eb081e) (w 0x27c0dd80ab138e 0x3c655a802504ee 0x372c1d8817b0b6d 0x106c23040f181e2)) (q (w 0x279412e83550bb6 0x176c20d4123995a 0x48c270863f06aa 0xec41db8667195a) (w 0x371c2f78b5d03f6 0x372c05583fd048a 0x48e302823b0516 0xca034c3f500d1))))) (q (q (q (q (w 0xce28d8309015e 0xb720bbc5410bdd 0x12420bdc6590b7e 0xab44ec864b0c1e) (w 0x20ec0ef893c83f7 0x1f1c41d891903bf 0x18344a0844684bb 0xb5e15683890c96)) (q (w 0xb7641d855d0f8d 0x2674177c5f51069 0x2862192cb0b062f 0x4cc25a432f8502) (w 0xcbc412849b0942 0xa3c10582e7183a 0x1b4c3a58ceb158a 0x1eb439e8a3f0d5a))) (q (q (w 0x4ce1c98309104e 0x15342278b890c55 0x2ef410182911046 0x191432489f7104a) (w 0xf7423780a30776 0xc2441c813300aa 0xc9441e868f062e 0x106441485ff0a1e)) (q (w 0x4ce53688310c02 0x201409983e505dd 0x20ec12e882f0f8e 0x49c16d413385ba) (w 0x77c099420b8c8a 0xd0c335882e8267 0x20f431a8133016e 0x97641d88250036)))) (q (q (q (w 0x1bca147c83b082a 0x135c17442dd8afa 0x20ec12e863d0bfe 0xa3c204882f05de) (w 0x9fc680428f9076 0x97414786070c12 0x9fc14081fc84ff 0x20ec12e82c1051e)) (q (w 0xa0444d82e884bb 0x77c420427f807a 0x352147c15d1076 0x314c3be846f0522) (w 0x15e42ad81c90c8a 0x110422b82dd1a02 0x5141bc8d1b0c56 0x27441d883d04ba))) (q (q (w 0x20bc2ba88050496 0x6c09980b70686 0x3560ef828f104a 0x20bc0ef81431075) (w 0x4cc14780b70686 0x20e44ce81848393 0x8f414880730432 0x20c418480990aca)) (q (w 0x20ec0a285231356 0x20bc2ba87e70496 0x77c00d80b70686 0x201400e80d504ce) (w 0x724414828f104a 0x36a039c13304ba 0x1cc2838839177a 0x35413381c91052)))))))) (q (q (q (q (q (q (q (w 0x27441d883d04ba 0x201412581df0036 0x1ce14788250266 0x1ca06ac40d0619) (w 0x35e40cd40db8be6 0x2e3c0788823107a 0x16d44188ab504ee 0x1cc402824d013e)) (q (w 0x8f44ed818481e3 0x1852099c09f081e 0x340441c84bf0a8a 0x28ec1e884651496) (w 0x8f4133818505fa 0x1cc1d880990dee 0x23bc3f38137100a 0x1a9a0e4c82f0f8e))) (q (q (w 0x169c0c682090532 0x194c1d184b083bf 0x11bc23a845d080e 0xa3e15b853c84bb) (w 0x343214cc277129d 0x72216ec45d080e 0x209406d882f0266 0x7263b988228267)) (q (w 0x16dc177c5f11069 0x3218bc073061b 0xb2c06081090412 0x99c00e8217154a) (w 0x240409b823f100a 0x93c2fc87910d22 0x2af40d3400d80e6 0x1cc127801d0182)))) (q (q (q (w 0x1a440dd87e7026e 0x3440281790dd2 0x1e441ea81bb0fce 0x1cc127851f0bf2) (w 0xfd403b400d8132 0xc3c4a687c7001a 0xf42006c829062e 0x41c04c8541099e)) (q (w 0x1de2f7845d0c7e 0xf3c6268d5712cd 0x2dc03b84230132 0x36039800d0bee) (w 0x34078c0f10f8d 0x2e3a006c073061a 0x93c31781e90392 0x9dc35d410980e6))) (q (q (w 0x11a43f387731046 0x36c41785410212 0x147c2fc87911202 0x209412781331052) (w 0x1194680410980e6 0x9dc14c8c2f0e4a 0x1cfc3f387731046 0x240404c81090222)) (q (w 0xc5c28f85f90f22 0x3441e8829049e 0x17bc41280730266 0x20bc07880db105e) (w 0x20bc1d8882501b6 0xbbc039400d81b6 0x2a32006c00d007a 0x353c41740db89d2))))) (q (q (q (q (w 0x46402b400d801a 0x4262b082d881e3 0x3603985f30019 0x18b2039c03d0b6d) (w 0x18fc6204111807a 0x4ce20381928233 0xf32021c65d0085 0x12420c9c3ad07ea)) (q (w 0x213a0d3c4390242 0x3f20e4c60b007a 0x2cfa07ec4691476 0x38462542178f0a) (w 0x87405080fd007e 0x3f601e8469068e 0x7da165c60719bd 0x7de146828301fa))) (q (q (w 0x186c312809900c5 0xea2031c5f110ce 0x118c59742839ab6 0x10842cd42ef807a) (w 0x128c21484a0861b 0xc9613b855e862f 0x32198c171020d 0x15c43158337850a)) (q (w 0x7e421b43398ad6 0x1320fccae30382 0x1362d880530af6 0x2ee2029c2270019) (w 0x309c1214125824a 0x4942488353088e 0x196c15682d70c86 0xd1e60b80548687)))) (q (q (q (w 0x1ddc24d8cd11519 0x2bba1a4c3930e96 0x18143bb8349131e 0xd761fe84f88693) (w 0xf0c21a85630e7d 0xd9e1e085fb07fa 0x11220a5c14b03ed 0x11fc02341f7807a)) (q (w 0x86415243698746 0xdde08587ca86eb 0xdd6125814506e9 0x157a1bdc03d1389) (w 0x193c1bc8c530416 0xe1e00187da8417 0x179c002848310bd 0x219a097c659025e))) (q (q (w 0x79a1c4c8db0036 0x22e21cac8e50036 0x374c0fb40c5818a 0xc7a0fbc4f50afe) (w 0xc2a17bc32305ee 0xe4c1cc847508f2 0x25ac31b851d0b3a 0x692185c59d122a)) (q (w 0x8aa0d2c51d0316 0x1174317431f88ca 0x101c22e8cdc8647 0xe6e2c3800c8733) (w 0x148429a80710f9d 0x1f140d7820d154a 0x1f121cfc2f10036 0x41c32987df018e)))))) (q (q (q (q (q (w 0x6c01e82f1073e 0xeae145800c8753 0x2f542be8267073e 0xede17884690f86) (w 0x140c1c68ccd0875 0x335c2518d85088a 0x4144b58993001a 0x35b429a87870f1e)) (q (w 0x18ac25b81970f9e 0x12fc2be813f076e 0x11a45ea87c30aa2 0xb043d387cd0882) (w 0x1f8c00d85f705e2 0x12da082c7c5007a 0xede01e81110152 0x4fc3e487950f85))) (q (q (w 0x12dc0638a4b052e 0x17dc17882c10fbe 0x1f0a1ddc7e30036 0xa2c146800d073e) (w 0xedc13383bb0b06 0xb043e281af020a 0x4163f1801b0bee 0x196220862500c9)) (q (w 0x2f3a1cfc7710019 0xff44ab43b78ca6 0x1f0c14b83a88783 0xa2c14687c9001a) (w 0x1f6c19181e904ce 0xea6178845d00ba 0x1dec4ad82f50bf1 0x16dc00d859d0b92)))) (q (q (q (w 0xebc09987cf0a5e 0x16340068355042a 0xea42b5857d0b1e 0x1f6c1db87df0036) (w 0x176178845d00ba 0xf4178c5f10fb5 0x1f6a02ec05d0036 0x6c31985f1020a)) (q (w 0x6ec3f1410580ba 0x1f520ddc7c3020a 0x6ee0dd82f58be6 0x283c3288d0f1b6d) (w 0x35b43c48a8c8753 0x60e0c1800c8787 0xbc21e4c46709f5 0x3754302830d07da))) (q (q (w 0xbc21e5c4211aca 0xd521e5c3cb064e 0x1154230862b065a 0x18cc00885830766) (w 0x17d43ea432d8c0a 0x1f140dc8d8c87af 0x18ac196828d0f86 0x3413486050b06)) (q (w 0x17c43ed83cb0a3e 0xab43e582b70f92 0xb441028064865b 0x1e443c789011326) (w 0x117417a406584ce 0x191a1e5c5490fc2 0x1814329804d065a 0xf2c3e7816f0b62))))) (q (q (q (q (w 0x1345b587e0809b 0x2792026c45d0faa 0x13424083550b12 0x1814026831b0ca6) (w 0x15e44f2431b8ca6 0x136329804d0636 0xed218dc65313c9 0xd5424086050ca6)) (q (w 0xbc2196c5890af2 0xed63298605179e 0x1f841e5c40907ad 0x120419684b1076a) (w 0xc6c2c4857906aa 0x194c3028bcf0fb6 0x63c2538bfa8637 0x194c026831b02de))) (q (q (w 0x27d42bc88f0809b 0x1f2c329846102de 0xc6e02687e300ba 0xc6c51082810149) (w 0x1343f1805d0f96 0xb2c0b7404d8ca6 0xf2c20a40a58222 0x1f6c14080a48223)) (q (w 0xb12088c63b0222 0x345a162c4cb0b1a 0xb14314816f00fe 0x2743f185ff092a) (w 0xf9408887cb020a 0x1f52088cb510c76 0x44631d81110cd6 0x1f2a01bc03703dd)))) (q (q (q (w 0x18fc31187e300ba 0x58c10f85ba858b 0xba40c288a302a6 0x1743e58281014a) (w 0x1604339405d858a 0x2743f182a30516 0xbc20a9c2c500ba 0xb1408887e1014a)) (q (w 0x58e0888dee814b 0xd5424083af02e5 0x1f6c068858d0afa 0x117408385f104b2) (w 0x1bfc37a81630faa 0x17404e87e30592 0x1f8413b87c904ce 0xa043e582150222))) (q (q (w 0x54c00682c5014a 0xa440dc804d0fbe 0x29414081110fc2 0x29617a87e0809b) (w 0x1204052806105e1 0x2743f1804d0c92 0xb1408887e100ba 0x181414683a8809b)) (q (w 0x2f5425f819680c3 0x1f543ed85830afe 0x1f3c2fb85f30be2 0x664381895b1ada) (w 0x4143f18651041a 0x162c15140a5809a 0x1843e180a5001a 0x18608287e30ca2))))))) (q (q (q (q (q (q (w 0x1f7c10c826f1549 0x7a2052c04d00c2 0x3414c8bd503ae 0x2940068b0305ea) (w 0x1f2413b82b70e3e 0x17dc4c581050fc6 0x1f140d780610fbe 0x8640dd87270376)) (q (w 0x1f1403087df1316 0x1860d7804d0bee 0x1b546368ca10291 0xe4c1ed8b430876) (w 0x1846a787ca814b 0x4462b8878a80c3 0xba208bc669022d 0x18417a414982f2))) (q (q (w 0x54e1088a0680c3 0x1314245840d07ad 0x1843f086010bfe 0x1843d787e082c7) (w 0xb0c5ea862882e7 0xf404c823d09ae 0x6ee1008b68835f 0x1843f081af0bfd)) (q (w 0x75e0e98bb2835f 0x80610c804d04ce 0x19241f381bb0481 0x1f3c01e82010522) (w 0x10743ea87c502e6 0x1342ff8547035e 0x6ee03087e10c02 0x6ec629829103ad)))) (q (q (q (w 0x8641dd81af0faa 0x5cc13382810f96 0x58c3ed85470f9e 0x1843f0804d0bfe) (w 0x1f820b1c7c50fbe 0x5ce0b18061133a 0x19c0d7c4d31219 0x1f84082809d02e6)) (q (w 0x1f2a033c16300c2 0x1f2a033c06703ea 0x19943f18163820a 0x264c15041738c9e) (w 0x6ee3c187811202 0x18a4135856b15de 0x1f540d083bf0f92 0x2743f1804d0bea))) (q (q (w 0x143c3e28219020a 0x1f3c23e87db0c02 0x5cc03385ff08e2 0x1f0a0ebc0610fc2) (w 0x75e3e581d71566 0x19c0eb85070fbd 0x75e03087e102e6 0x181415685c3053d)) (q (w 0xa141c882f883eb 0x2ce41b080a48403 0x1bb43ac8993053a 0x1e0c3bc87810dea) (w 0x84413681110eee 0x16642d08201001a 0x9c423a87c90ed6 0x52c4d587c30fae))))) (q (q (q (q (w 0x1f3419c85f50faa 0x143c16087c50f4e 0xe4c34181490fb6 0x7d43f184710f9e) (w 0x75c0f987df0bfe 0x1843f0817300ce 0x2ce40524201809a 0x1bd43768993053a)) (q (w 0x1e0c3c085990b42 0x9b4088876b0eee 0x32052c3930ae2 0x1f0c23a80a514ea) (w 0x26ac5ea814b0fae 0x1343d387cd0772 0x5cc2ff850f0582 0x1f241eb83570fc6))) (q (q (w 0x804303860b13ea 0x1f6c0a487cf03ea 0x7cc34184710fbe 0x5cc03381d70bfe) (w 0x19e03087e10f8a 0x19a411381e11691 0x11b2052c591050a 0x98a0a4ca211a32)) (q (w 0x320a5c945006a 0xfc439841738422 0x11741d6836883af 0x163c0b985c883c3) (w 0x27fc0cb41738ad6 0x7d6262885b10d6 0x34a100c583020d 0xdec00640d382a2)))) (q (q (q (w 0x89e3048c8a843f 0x522120c3650a15 0x1954510828104b6 0x80e10184468293) (w 0x16fa12cc5f31171 0x64107425b8322 0x9b6139800c841f 0x32138c58f0019)) (q (w 0xec00642738b16 0x7060e381c08077 0x612116c1c70459 0x71c2c94185838e) (w 0xa2e2c0800c850b 0x320eec1dd0019 0x71c02041bd837a 0xa66581800c8083))) (q (q (w 0x1df2110c2210019 0x71c5de429d838e 0xa864e0800c853f 0x32151c2b10019) (w 0x71c57342b19146 0xba60e38724858b 0x32117c1c7045d 0x79400642f19a8a)) (q (w 0xbd6632800c83cb 0x3217cc31d0019 0x43c006415982b2 0x3de07b800c821f) (w 0x3201fc1c7007d 0x14ec006427b84f6 0xc76281800c8637 0x32196c4c10019)))))) (q (q (q (q (q (w 0x71c0ae433986b2 0xd660e3850882bb 0x320b3c1670019 0x20440064225844a) (w 0xda61d9800c86cb 0xa521bdcde90019 0xdcc0064295838e 0xe46208800c86e7)) (q (w 0x3f21d4cd4b0019 0xbbc00640fd838e 0x9960e3826485df 0x6ba0fcc1c703f1) (w 0x29400641af838e 0xa046048a9a801b 0x238c3198395014b 0x71e5c583b904b2))) (q (q (w 0x2c141f282a70c89 0x18ac2368265085a 0x238a132c3791a36 0x26e2153c2590572) (w 0xee415382b9830a 0x238c0e38cbd05ea 0x21aa153c3b904b2 0xa9c3ef8003065e)) (q (w 0x21820e3c1c711ca 0xa2c0fe42a785c2 0xeac596816f0c0e 0x180420b82e083fb) (w 0x2442197c5f70cd6 0x18ec15884d304b6 0x96e19b823b066e 0x96c31d832f03f9)))) (q (q (q (w 0xac61c3886683fb 0x105c11c81830bea 0x18d433586010072 0x7f61d5825b03fa) (w 0x26412dc3ab0475 0x6c4c88038865f 0xac445a43878bee 0xe56332885a8563)) (q (w 0x8e40c185f50711 0x193c33282a70756 0xa9e19785f705ea 0xe41d9c00300cd) (w 0x96c048832f054e 0xeac10f8a76876b 0xed419782a70072 0x14c2a782d8876b))) (q (q (w 0x2394029c2ab03e6 0xed419b82a7065e 0xcdc00e87350cc6 0x7f41da80d9016e) (w 0x21419782a70072 0x292440e42ab84b6 0x18643f2882103a2 0xcbc01c83370556)) (q (w 0xed415385ff03fa 0x744331889083a3 0xed415380d9066e 0x52604e814883a3) (w 0x96c0fe8aa30839 0xa9c30080b7065e 0x74422082888557 0x96c1da82c1066e))))) (q (q (q (q (w 0xe4415141d18556 0xa8e15383b5066e 0x744151836911b5 0xa841da41d1854e) (w 0xa442cc87b48547 0x1c44122840119b2 0x2ec18382e30146 0x122c282801d0ace)) (q (w 0x10741ea85ff0856 0x25ac43b80b70c02 0xb9c3ab86910e96 0x2a243a688f9077a) (w 0x21446b813903a2 0x7f412d8cc50896 0xa9c01c82a31112 0x89405f40bb865e))) (q (q (w 0x14c1da82a70176 0xa9c05b83b5066e 0x17d401c4053865e 0x14c19782a70177) (w 0x14c551825a80a7 0x2443ed4053854e 0x14c1da825b0542 0x14e19782a70176)) (q (w 0x7460c1827109c5 0x27920fec4551655 0x7ea112c58d08c2 0x9c616b8343024a) (w 0xab40fd81250c95 0xe5c2dc82be824b 0x123c1568313024a 0x7ee1198af8824b)))) (q (q (q (w 0x195c0fd85b916d1 0x5ea0f9cbc303e6 0x2f0c0f981250386 0xab432b8c85048a) (w 0xd52092cc8902ae 0x55e3198ba1063e 0x14a0bdc0b307dd 0x18cc1b68007035e)) (q (w 0x19c00180390cae 0x171409281e70cae 0xa415c8052800f 0xa040a74007800e) (w 0x1714003814d03ce 0x19bc0a681e68053 0xa600385c50052 0x92c00e8e0100a5))) (q (q (w 0x1f8c3818a7d1042 0xa41708d051122 0xb0463183890036 0x3122092c0070bee) (w 0x14c2b2820d04de 0x51440188c90612 0x16c28380e31356 0x1f8c00e824b0056)) (q (w 0x22441608c630712 0x6c01482e11a0a 0x208409280070bee 0x1e00385f70036) (w 0x14a014c1850479 0x1824510402b82ba 0x1c01581e680b7 0x1b14003cc630b8a))))))))) (q (q (q (q (q (q (q (q (w 0xeac2af4125917a 0x2741008286829b 0x49400388e70ca6 0x53e00386c6824b) (w 0x148429a80711121 0x22f4137820d154a 0x17cc0b685831006 0x208412885c501c6)) (q (w 0x236c00388e7024a 0x59c14340e3829e 0x22f400388e701c6 0x38e00388e70be6) (w 0x181c3048cfb073d 0x49613983ab0c56 0x1c27b800d06a9 0x12415486070c12))) (q (q (w 0xeac315821f024a 0x2c243bb400d84e6 0x4961b3835c8093 0x53e32d800704e1) (w 0x5b6401801b0fd5 0x104c20483810a71 0x4920d7c0070c6a 0x13cc23e80071286)) (q (w 0x193c0b6412587ca 0x1faa0b6c5f70cca 0xf942fb801b02ba 0xa120e1c16d00a6) (w 0x28d468d820b093a 0x2fc0b587eb1752 0x70c401809d0116 0x1ea402989190f86)))) (q (q (q (w 0x1fec3f280070ffe 0x26ac33583b907ca 0xf945ce408b82da 0x22e04587f502da) (w 0x29b43fb8dad068d 0xc51f89150f86 0x14740b682190692 0xc6430287e50116)) (q (w 0x1faa0b5c0070ffe 0xee40b581498292 0x1c045863302da 0x86412586cc82d7) (w 0x53c00e87eb18f2 0x36d44d587c30fee 0x17dc1c9816b0fea 0x1f94045851d02da))) (q (q (w 0x53e61d80070ffe 0x1f0c3fa80030291 0x53c3f78419081a 0x18cc045816d000e) (w 0x9fc3f541499876 0x122c3e18003029f 0x19ac20984170fea 0x1c6588c3b0292)) (q (w 0x122a0a4c08b02da 0x17fc300841304fe 0x1fac045816d000e 0x17dc0a488030036) (w 0x17dc00d814e82d7 0x5b42ff81491006 0x3643b287f6829f 0x17fc0a787fb0916))))) (q (q (q (q (w 0x22c0a4880302d6 0x22e00387ff02da 0x9343f240218042 0x8ea06cc08b1002) (w 0x5261fe803d1362 0x33e01080cf0fe9 0x90c0c3838f0345 0x1fd42988a590522)) (q (w 0x1e4437489010042 0x22c400824d1472 0x53e06787e9041a 0x1fec5e2833d0fdd) (w 0x5e40d1852b0a6a 0x1fd40c38099047a 0x28e43c886e90042 0x8340458801049a))) (q (q (w 0x1fac3f2814f0ffe 0x9345f28a38829f 0x5ae106808b1002 0x5ac148814f0485) (w 0x1f943f580cf053a 0x33c5c786f6819f 0x41a067c0210fea 0xf403b414f8c7e)) (q (w 0x4642be87f3075e 0xf401087f5029e 0xdbc3f44119819e 0x25ac36b8a310b92) (w 0x36451c87870f1a 0x85408c88030b3a 0x12641db87ff0a32 0x840458801007a)))) (q (q (q (w 0xe0a08cc7eb019e 0x19dc16a86af011e 0x83c4258a5b0cfa 0x6340c58dcb0f86) (w 0x1fb43d481790346 0x1a4448081190042 0x36451c87910dd2 0x33c04588010a42)) (q (w 0x8f43f587e5041a 0x23e01087f50132 0x1844130807d051d 0x60c5c7823e80fb) (w 0x2643fa408f811e 0x23e04780218042 0x13fa067c3f50651 0x22e0458801011e))) (q (q (w 0x86045802112e1 0x82045c1850471 0xf140d8408f884a 0x180414082890bea) (w 0x36647382c10cca 0x239c06c80a511b5 0x27444d8236814b 0xb041408b331536)) (q (w 0x239c02980a502ba 0x73c0ba87f0813b 0x6041b084c90452 0x5fc29385710efe) (w 0x1d64375826f0006 0x1b5c3818a7d0e02 0x84412581990e0a 0x11342b68000814b)))))) (q (q (q (q (q (w 0xdd45778c37062e 0x51c44885330726 0x1b5c4c980a50712 0x1c0c382870714fa) (w 0x21f43e0826f0332 0x1c47280530422 0x92c05b82e111ce 0x27443781451042)) (q (w 0x36614680fc8003 0x407ec8ef0041 0x2dc04e886f05c2 0x3e204800e8003) (w 0x239c00080b705c2 0x284c33582fa813b 0x27600088e7013a 0x4664378a131081))) (q (q (w 0x2244299801d08f5 0x92c00388e50422 0x84029826f1042 0xb840a38119012e) (w 0x404e88db0232 0x1f8a000c8e7016e 0x647380010106 0xd9400640838be2)) (q (w 0x20e04188da801b 0x28409e81370041 0x4dc2d24097810a 0x59c06c8021013b) (w 0x20c4378003117a 0x1f8c07188e50a62 0x22f46a780011042 0x2a14000c0010be6)))) (q (q (q (w 0x20c064886e8107 0xe3421d40018002 0x2dc54283768107 0x2de00085f70036) (w 0x1552064cb110f49 0x2b40dc40d99a32 0x13bc40e40ad8582 0x14a426a852f1032)) (q (w 0xa5c06440e3901a 0x4068847514be 0x48c40a80ab0126 0x27c20583fb100e) (w 0x204c40c8d990276 0xb040dc85f30be2 0x8c40104093815a 0x24e16081b90126))) (q (q (w 0x1802056c5f11031 0x43e2864f0832 0xa04404801f0006 0x1b5c57d40c99026) (w 0x2a2414887510c8e 0x112c1c981d30a1e 0x193c2ae85ff027e 0xc0e680010f8a)) (q (w 0x7c010880d0552 0xa0414680c91012 0x207402983b904ce 0x1f12064c81f000e) (w 0x6c001800105be 0xb7c05b4119903e 0x3262f980c88277 0x82071c31301c5))))) (q (q (q (q (w 0x1194564413d851a 0x16dc1aa809909aa 0x34401e85d30e7e 0x17c42378ca51032) (w 0x25ac4ad8a5f0bf2 0x1bfc38183ab0dea 0xa5c40a8bb5075a 0x4f406488131af2)) (q (w 0xfdc67740d18126 0x16c40ab4147875a 0x1944008858300ca 0x99c55285f9039a) (w 0x4fc04980c91026 0xeac0688001027a 0x19442c1830c82cf 0x14bc28784d5103a))) (q (q (w 0x2640a3880d02ce 0x18140648813102a 0x1920b3c0d10002 0x160c18f845704f2) (w 0x2a942fc81cd0022 0x19609f809304ce 0x160c18f8a270269 0x8d40ca40118022)) (q (w 0x146426185db07fa 0x38c17e8011103a 0x59c1ea80650a1e 0x409e80c91026) (w 0x4605683ab01a2 0x196329857f0159 0x14bc157819b0f89 0xb7440640d1903a)))) (q (q (q (w 0x94c00883ab01a2 0x1940648813027a 0x324409801108ba 0x9dc40340118bee) (w 0x26401440118022 0x4414088088053 0x413381ba8023 0xb0c620855480cb)) (q (w 0x1dfc2b588191742 0x20341c980650b9e 0x84335850f081a 0xa343278cb11876) (w 0x202400d81cd0002 0x1c029881d0502 0x3244098011103e 0x8e2032c6f70023))) (q (q (w 0xf444d40c98022 0x3240c2805281a3 0x38c06885fe81c7 0x32600886650192) (w 0x89c2aa857d15d5 0x193c68d82650c56 0x1c02980110552 0x17dc00d80010232)) (q (w 0x19440980c91012 0x286050802080cb 0x21aa064c01b10d9 0x8aa068c20d053e) (w 0x8aa071c579094e 0x2b6c0e041198af2 0x38c2f1813106e6 0x122432985b10af2))))))) (q (q (q (q (q (q (w 0x11cc635833a826b 0xf842b48315097e 0x1b408c84a5026a 0x63c2f1813100ae) (w 0x194c003848901c6 0x15e40a785b10086 0x194c2d886450c0a 0x8940fe40438c0a)) (q (w 0x10c3028653076e 0xe41d7807680db 0x10c2c483550c0a 0x1de30286530b56) (w 0x194c03b81570071 0x5bc00240778086 0x1dc001804d02be 0x1de44a86530086))) (q (q (w 0x1dc036800706e1 0x1b630286530c92 0x194c03683a703dd 0x1294115406d8c0a) (w 0x1b4240890700da 0x115401b406d8086 0x181432983550902 0x162401bc06d0086)) (q (w 0xdc230822a80db 0x1b651a803780da 0x1b42c480430ce1 0x194c30280371442) (w 0xa0402f8354806f 0x181c4784043920e 0x10e32980430af2 0x17e28985211031)))) (q (q (q (w 0x322036c0b510cd 0xdc00080070be6 0xd342bc83310072 0x11cc27e40778ca6) (w 0x1dc1aa85890742 0xdc00380430ca6 0x1c2f880c880ef 0x1b2071c0370002)) (q (w 0x10c08cc0c90be2 0x4c601b8001000e 0x11c25881e10609 0x4c422e827d080e) (w 0xdc32980770746 0x3242f98038808f 0x4003857f08ba 0x1de3298043006e))) (q (q (w 0x10c0714047808e 0x4021807700da 0x102c06940e3806e 0x99c5e6818881a7) (w 0x3414680110042 0x174287863100ee 0x178c25c80d30372 0x179c00380c908ba)) (q (w 0x375407183310742 0x194c01b80010086 0x8b41cf405d808e 0xfd424b80510096) (w 0xcc41d084bb000a 0x375432980e308ba 0x1602e80370086 0x90c122819101e1))))) (q (q (q (q (w 0x140378899008e 0x6d426f400580ba 0x297c05f40438366 0x11e6cf86ff12d6) (w 0x15fc1a583af0235 0x194c0028455000e 0xdc08c80008097 0x194c00284550afe)) (q (w 0x288201bc0070096 0x14304865308aa 0xf41e04005806e 0x7e00f8320806f) (w 0x2222025c01b0582 0x146000806d03e2 0xb04028803d01f1 0x6c290852b0a6a))) (q (q (w 0x143400f40518002 0x14c429a88850582 0x148429580511182 0x2c4a00fc0010036) (w 0x148401b4051800a 0x17bc21883d0806f 0x6a02ec3b10132 0xde000804b006e)) (q (w 0x844808bad0075 0x213c5c08d790f4a 0x7fc2328c2503d2 0x1b400d824d06aa) (w 0xee1608dd5000a 0xec025c3b10a21 0x8201dc2c100da 0x18bc427828d1af2)))) (q (q (q (w 0x9dc023406f83d2 0x2dfc0c2823f04ce 0x103c030814500de 0x182422b86e50132) (w 0x1412e803b075e 0x1b446b801b049a 0x2224000803b8582 0x14ac298801f006e)) (q (w 0x400d85350a42 0xde22d8020803f 0x19a4140808b0019 0x14ac433853111ae) (w 0x4b412c4047803e 0x912030c5f70a62 0x1b64c680ab05a6 0x7c28a8061008d))) (q (q (w 0x1be1fe81f480c3 0x140417e83fd00b9 0x78a03bc3fd1416 0xbfc045c48d0506) (w 0x19a427a858303ee 0x1bc03b8b1300a2 0x14ac298804700c2 0x143c2fb85350a42)) (q (w 0x1c544464047803e 0x14b446c40518a46 0x18668f8007111e 0xff44c284db00b9) (w 0x1c29f80071ace 0x271a02ec04700c2 0x108a037c3450166 0xd3c372406d80da)))))) (q (q (q (q (q (w 0xec41fe806f00da 0x8ec1698b0e80db 0x142c625854b0626 0x17140be806d0132) (w 0x14fc287805d003e 0x1b60238061000e 0xf3405580b30845 0x17bc1a28431138e)) (q (w 0x14fc04c83b107fa 0x1be003804700c2 0x1b4037808b1895 0x14fc02e850b05fe) (w 0x11c030850f000e 0xc4c24380ce80db 0x12342ef843510be 0x196428583fd1896))) (q (q (w 0x39c05889c680df 0xe9c21a84b900ae 0x114c0c9812f0626 0x5f404c806d00de) (w 0x1741fe801f0b8a 0x18428780070a7e 0x14cc471405d808e 0x49442d406d911e)) (q (w 0x144036801f0a66 0x1be023806100ba 0x7c037812502f9 0x144023806d00c2) (w 0x14cc42d405180ba 0x143c640405d90d6 0xa04061406180a2 0x11c030886d0cd2)))) (q (q (q (w 0x24cc49a406f803e 0x23641fe8071007a 0x11c03788e30a4e 0x238a028c06100a2) (w 0x145c28e88d9025a 0x7c030886d00a2 0x4b40be4051808e 0x11c28e88e3003e)) (q (w 0x31400381c680c3 0x7c28e817d00c2 0x2a6a030c051008e 0x5a437c406f8a1e) (w 0x1ec11d828d0c4a 0xf42ff85ef033a 0x14403083fd0a1e 0xd02038c06f016e))) (q (q (w 0x25c2038c0710826 0x7c43685ef00f6 0x1841fe8071008e 0x11c00f886d0012) (w 0x43429b400980e2 0x144287803d0cd2 0x1b400f886d0a7e 0x32da030c0470012)) (q (w 0x1842ff83950a66 0x2600f850f0012 0x7c435852710cd 0x7e003806f0012) (w 0xcca030c1d70739 0x7c02380510012 0x7e14185dc8013 0xe22023c3850665))))) (q (q (q (q (w 0xcfa028c8d906f2 0x28c25080c10716 0x11418884bd08de 0x1b61fb83ad08ce) (w 0x34cc38d82191419 0xd5c0b8406f849e 0x1c622084510c5e 0x15142d18b591105)) (q (w 0xe2c2f0838507da 0xdfc3a280710946 0x212c2ca82050412 0x18e40cf8de31576) (w 0x25ac480899314be 0x17e43c387910f1e 0x9645068273028a 0xa5c01c88730f6e))) (q (q (w 0x99c3198009049e 0x1c6424826b04d2 0x171425b82ef1571 0x9ac134802100e2) (w 0x18cc2fb82c10072 0x254403740719092 0x18cc01c800900e2 0x204c1278849052e)) (q (w 0x1c600d825300df 0xa5c50680c71025 0x8203bc01b0072 0x2411882f51b1a) (w 0x6c3198077049a 0x94c0378813020a 0xbd4082406f8036 0x1be037826900e2)))) (q (q (q (w 0x2400d824d1b55 0x32a038c0050c66 0x1b444c980f512b2 0x1e34013805903be) (w 0x15c0d687910f1e 0x98c2fc8a5703ca 0x1e408282b50566 0xc7404280911302)) (q (w 0x4fc03882f10306 0x18cc004801b049a 0x9dc05480050882 0x9e03788490c16) (w 0x841d4821d0529 0x182c0028583004e 0x9e037884904ee 0x25406f8463007d))) (q (q (w 0x9dc30583a9043a 0x1d415a8056807f 0x1c0c53e81ab0026 0x98c14881bf155a) (w 0x4e13b860b1986 0x5e400980811289 0x2400d824d047e 0x1bc42482770c66)) (q (w 0x2f3402640138432 0x12fc02080130122 0x5bc23084af095a 0x8bc1748cad0c5e) (w 0x24126860b04de 0xfc010825904ee 0xb043198027096e 0x212401c801b0bee)))))))) (q (q (q (q (q (q (w 0x9ec0b7400980de 0x9dc00482f905e2 0x9c25b806f1092 0x6c2fb82c10c66) (w 0x6403040098072 0x182009c1610356 0x8fc0428ca91776 0x4e126801302f2)) (q (w 0x6c2fb8009008d 0xadc00040099026 0x44c0278382804f 0x13e31f8038807f) (w 0x22ea02cc0531175 0xf4030cab9070e 0x99c552813c80df 0x1634271836b0c5e))) (q (q (w 0xe1c45d81a302f2 0x1c6037806107fa 0xe6c1f682410bc1 0x81410c820d04b2) (w 0x1de1c388bb00c2 0x154c386870b0b59 0xf0c57782f703d6 0x10fc12c83070726)) (q (w 0x426281870112 0x14d403083fd0012 0x1e3436b878f0db2 0x1e61c388bb1ada) (w 0x1ba429a807700e2 0xe1c45d8d6d0f22 0xf0c12c407186ae 0x2400085950842)))) (q (q (q (w 0x74203bc3871176 0x1c403083fd0602 0x126a042c88300ee 0x72c22082c913aa) (w 0x8403c81a3038a 0x15ac04281990ae6 0x9641c9821915de 0x14d403780090002)) (q (w 0x264c3c886e91202 0x35b43c686d70f1e 0x220c03b83871176 0x18403b80710a6e) (w 0x4aa038c8131106 0x1c40274077870e 0x1c6004800100ee 0x421083c9064d))) (q (q (w 0x1c403083fd0012 0x8404d812280f3 0x1844bd81990faa 0x2400080390c7e) (w 0x76c2fc408584d2 0xd64042870312b6 0x212403c82590636 0xe1c45d80610582)) (q (w 0x1aa038c07100ee 0x1ae1fe85ef0102 0x1c203bc2750041 0x184004800100d6) (w 0x13c000406b80de 0xadc03e404f8012 0x35c010406f84da 0x99c134826f1092))))) (q (q (q (q (w 0x1f52038c0090002 0x8340388bc11b96 0x204c290824d009e 0x1c61c388bb00d6) (w 0x13c5e082f50fa9 0x1c40358521049a 0xe1c45d82590432 0x9ac6e7404f9026)) (q (w 0x4328804f04ce 0x212403880610012 0x4038806f0072 0x2c92004c06b0012) (w 0x16a01cc5970b3e 0x424122404f8c46 0x18fc000405b8486 0x1ae232837a80c3))) (q (q (w 0x1be43d800710f1 0x1ef2038c4810001 0x223203cc7bf000e 0x33203ec88f000e) (w 0x2443040818afa 0x2261268092810b 0x2872045c05312d9 0x11540274093800e)) (q (w 0x2063038080809f 0x2da04ac0070185 0x182c192409b8cce 0x2de00381f68163) (w 0x442061c52702a5 0xa040a440c58a4e 0x336305814a8197 0x2067cda901dd)))) (q (q (q (w 0xfdc4a540d38c0a 0x37e308800081af 0x2071c64f0001 0x194400040e78caa) (w 0x3c6320800081df 0x207ac4210001 0xab400040f98b62 0x44615e80008213)) (q (w 0x2089c2bb0001 0x191c00041198b7a 0x48e32480008237 0x2092c6450001) (w 0x18cc24940018c9a 0x4b631984b68257 0x82070c0e10041 0x118c010412f88d2))) (q (q (w 0x8608180208263 0x102075c0ed01d5 0x3b40b4404181da 0x3b6076846c8207) (w 0x11f41f281af0c05 0x21142728862826b 0x216c28d86010c76 0x10720a4c1e70b3a)) (q (w 0x52e08583b909ca 0x34940bc81a509bd 0xf431d862902de 0x219c2e4856b0ada) (w 0xb9c17686df0eee 0xcc05782e505d6 0x146c42c87b11906 0x1c06881e70b3a)))))) (q (q (q (q (w 0xc241bb801d00a6 0x216c0a583ff10c6 0x2da2019c1491012 0x1fc12282470226) (w 0x8f42ff84cd0bde 0xcc01e84d31426 0x2ccc300407f94ee 0x48a057c10b083a)) (q (w 0x2ba091c1250406 0x1fc01983b909ca 0x1fe31d837d0067 0x9dc0818c3d0df1) (w 0xee42018809027a 0x34dc03f80330216 0x4e4622849e815f 0x218c23a813d0896))) (q (q (w 0x79c2ce8d37015e 0x17fa03fc37700fe 0x1fc599803306c6 0xcc03d80728067) (w 0x14c11c81850476 0x29dc019813480f7 0x17fc312801680ff 0x40c23e810b04ee)) (q (w 0x29dc03d810b0772 0x1ec5d4807f0066 0x5c0a18084802f 0x11bc09240339666) (w 0x61c27880550b2a 0x1c6451f891506a2 0x741f2830918f2 0x218c0f383930f96)))) (q (w 0xa400b80851356 0x216c02e8053001e 0x34c40480a70066 0x5c04280071666) (w 0x67 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1126030763626053758),(1,5704785945),(2,1974368),(3,2040049),(4,14227767361),(6,17181843500),(7,16711852128),(8,1548328),(9,14865893445090785302323521651645483627436504319804173105438726),(11,136902083256384),(13,8523808833),(15,633898146676459638310974324833),(16,8117414153834476961820),(17,14496768148),(18,10671562817),(19,12819325054),(20,15302565933),(21,16711975105),(25,136902083592256),(26,125359560679527),(27,14832853020),(28,2292187139034779041122569016295430),(29,4624887079915900882389613389815849),(30,2056421),(31,7140101456226163492341786528161817),(32,112159648751645),(33,222852179097177082285734805508),(34,999917329072070758),(35,16644866260),(36,913665038919915610294415319141),(37,15772328038),(38,10201333784),(39,14698422368),(40,8412706195095310762084),(41,2039852),(43,11678236816),(44,116556286296108),(45,140750441922748),(47,125352446599271),(48,17248010336),(49,9482585826173140279360),(50,2039848),(51,1245208),(52,1126020867551830112),(53,1126017018589839404),(54,479164100493126921691644311217660494086169),(55,8053981251),(56,122610244370528),(57,15369650278),(59,12685107228),(60,8053981191),(62,109959216758856),(64,130857656164522),(65,17614238560735380040744109782501294086),(66,14228652116),(68,8120705081),(69,10268639276),(70,99136086609449551411879961),(71,1581084),(73,132507057733752),(74,1153054010053722232),(75,693310802797382142603957706777),(77,136904566841446),(78,36574175475913289288097817),(80,14295408668),(82,2292162378419423809790433913151494),(83,16711852185),(84,1126032413363503292),(86,15301812264),(88,140751784075360),(90,125358553686081),(91,9445818461907716735078),(93,17181605989),(94,131957435752551),(95,1523770),(97,13577312605488040747049),(98,13577312600538829135913),(99,4464621008333893500969),(100,136352327786616),(101,15369511014),(102,8412661156899946971239),(103,846781817947980019686780977156),(104,1080969466973888553),(105,2056318),(106,136903493492838),(107,999917329072070806),(108,9445858994303624773672),(109,7464206539726112064183526400270375),(110,7139940558178191818770932753309728),(111,16845856894),(112,14698111004),(113,17249017982),(115,17248559230),(116,128656552190107),(117,981886983952621597),(118,8154442781860312129565),(119,17248952446),(120,141303284752510),(121,4739062180264293245549874890880678384057319428),(122,132507191197798),(123,77380476944382940150693932),(124,132507192090750),(125,732894659248524229666949767173),(126,1744924),(127,136352193511448),(128,314470926117851349313292787760),(130,83571407069208),(131,1153058959399755872),(132,12953575550),(134,9445858993204851482726),(135,1117023014346489900),(136,12819095678),(137,12819226750),(138,1153058959399690336),(139,16175112385),(140,131407411535998),(141,1153058959533785214),(142,299615645461932303884944121881),(145,77380476908365690285572199),(146,1153058959534047358),(148,12684099642),(149,1004422574275289185),(150,9482743478548578689121),(151,14832803868),(152,14831845404),(153,1031444725486919776),(157,16711360608),(158,1548316),(160,140753663467740),(161,140754200207561),(163,1031442526463664276),(166,1153058957855293484),(168,95668317397088),(170,12987016787981905403921),(172,1058449279075696684),(173,299615645498825792033302880281),(174,15302402093),(177,105563317854232),(178,1693419985244069913),(185,111229920192623266858074153),(187,1126030214273056871),(189,118761685926086),(194,15302172717),(203,8892393618949313044681),(205,14295441504),(208,1153058958124687547),(211,122609909063777),(212,2048704128861886609078791503609881),(220,105563317805113),(222,129205167022124),(224,102266259726381),(227,16107044949),(228,16845144122),(233,2292152471272627305893066048929821),(236,1126028565005615207),(238,130303202009132),(243,136902083477568),(246,38085258778803846898647046),(248,118211795820646),(252,8560307165983075516461),(267,18777536198214840466400313523868827673),(269,9187509991783576109120),(272,132503030710316),(273,864748859594186816),(278,864788446912315437),(279,131954281685037),(292,1121517267924459716),(298,17181671611),(300,131955623403632),(301,1212460),(302,8892290020758075990103),(313,16175177772),(319,140753126596801),(322,8855504637150434525229),(325,15906725932),(332,1058450378654703660),(336,15369510956),(338,2292152473388247490217567324602400),(344,1026937276159164516),(348,15302074413),(354,128654337433645),(357,140753260814524),(358,1703910595355922362895970749956100),(365,1004424227301081185),(366,14295834720),(377,14429986919),(389,1022576860013924956294701457414),(391,13423403111),(397,125907571097644),(401,1126029663510429792),(404,14899937495),(406,1085496715362746412),(407,1744940),(410,1116958682648092697),(411,12953559084),(412,14295769132),(426,15705260236),(429,1585320401457225760),(431,732891635790277062173288349721),(432,7221280614359363798183568682098724),(442,279803768724151304958199013401),(443,136902083084312),(460,68916778564344035945906272),(466,114912455172192),(469,1548332),(473,10201243713),(480,137454323146854),(483,15237474508084322050083),(502,132506789388390),(510,15369789542),(515,119311307448416),(516,136903762026592),(542,215421515808933400127878594564),(546,12987079838376621506589),(558,14832803936),(563,132506789159014),(565,128108474212454),(569,1117020815994978407),(581,1080992018976014439),(582,132507192090726),(594,122610379333728),(597,131407277252710),(601,2109620682314967801158933888106504),(618,109959283810407),(623,32039854976030798694629380),(648,15772303462),(672,130307430572135),(684,15495773987504701005869),(724,137486206760023394685270405791279044886553),(731,137454323122278),(749,125907840344166),(785,17248559200),(797,17249017952),(821,140754200207456),(840,3547417),(842,1116976274834137129),(846,9924726655810712150020),(851,128452426897000134244384806),(864,3449113),(875,3481969),(881,299615645498681674095508324377),(884,3547433),(885,3416365),(888,3449161),(890,3383611),(891,1745084),(894,120409141239978),(907,1117021365281136760),(927,137454725931218),(940,3416421),(941,3449189),(953,96718751334931471333040153),(972,4464621008333893345312),(1061,96717644530288697490612249),(1141,12986944727088997072925),(1142,12987016787980898795549),(1144,140754267504833),(1152,3547457),(1163,1360025),(1169,71284334221343605186022511657191997465),(1176,1053963823135326272),(1178,1117023015085490296),(1192,176479737282616),(1193,96718234826097956214775833),(1195,16779067605),(1196,12987079838376689066016),(1197,3449209),(1203,8412688192243150422164),(1204,140752186941628),(1205,3383679),(1208,1581204),(1211,11806605293655255547936),(1213,792315780876008606474164346905),(1220,141295700672576),(1222,1540249),(1225,3514721),(1229,117108324352148),(1237,140754200223957),(1238,136349710483484),(1241,3137889),(1244,1343641),(1245,141303955308640),(1262,36573843258876829008003104),(1268,140754267250885),(1270,140754266464349),(1277,1720444883154165822),(1290,111225344855152483302383633),(1309,120410819035284),(1311,3383639),(1322,3088665),(1327,1720444882952659003),(1333,693275741144415467583658205204),(1336,4685981958111478079561),(1340,2048704126141286925042070294044694),(1341,279796514172965306069961351188),(1342,3449129),(1346,1581209),(1348,12987016787981905764384),(1354,2109531549120834369277268628602888),(1357,16712007873),(1362,299612925157333124148669841437),(1366,96716463925153882460987421),(1370,14295728281),(1377,299612923976718983233360175136),(1399,111225344855152483302449200),(1402,210022760964158),(1403,137454121836757),(1414,1067482317055295675),(1418,1080989263015518249),(1436,742796666782169733297973993489),(1455,141295700803648),(1472,14093884482798926438459),(1491,141300197212256),(1493,1261038684137005063),(1498,96717644530288698228932637),(1515,12752044187),(1519,14228070440),(1536,16779067611),(1546,1720444884026662999),(1550,2150175607069896720337866078683142),(1551,84626873593025476553809925),(1558,96718751479049958212435999),(1563,89464679944441726964629529),(1581,1026930674324283433),(1590,12987016787982039982112),(1592,96718234970215894344867865),(1606,279807093712908632553433726984),(1622,15906676954),(1625,1117008714118381652),(1633,12752216218),(1638,1720444883556638767),(1670,14765719765),(1674,9482743415871583944800),(1692,120960574849172),(1703,1745089),(1704,905319193217540233),(1710,9445818464107210014865),(1743,96718529974003135836135456),(1749,299612925157333121948908331037),(1760,3088737),(1762,96718529973994889230417949),(1764,118761685459092),(1765,1253479),(1784,140754267127995)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2478301 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0x1bdc63681390279 0x11d406287811326 0x2140f3800f0726 0xddc0298033002e) (w 0x218a02ac809001f 0x5c04280551356 0x50c42d405590ce 0x15600b808500aa)) (q (w 0xeb440480490185 0x214206805310c6 0x1260f3859d002e 0x20242b880d10201) (w 0xcc0f380070092 0x15431d886700a6 0x5c042885b01aa 0x92428889308093))) (q (q (w 0x34400e8c8d05ca 0x21400383ad1012 0x88c0298571002e 0x1240f3839310ce) (w 0x1761bb80550c76 0x218c024800f10cd 0x180a007c80900ba 0x29c443183f90916)) (q (w 0x18ec0248319001e 0x2140f3800700aa 0xf02007c033002e 0x102442d886314e2) (w 0x86c01e840d07f2 0x5c04281e7001e 0x9c000400f8066 0x2f412f400181be)))) (q (q (q (w 0x46a000c0270002 0x1c40914017804e 0x434246801e8067 0xf405b858307da) (w 0x37044ac401f800a 0x156089811a8093 0x4a02ec0030011 0x4e0a289dd04ce)) (q (w 0x2d4038c09f04b5 0x1fe2f8884e80f7 0x2d2057c2dd0169 0x27ec46040b7956a) (w 0x17c44278dc9052e 0x4fc6e286ff12d6 0x2dc13b813d0022 0x103c04f807b015e))) (q (q (w 0x11203dc01b016a 0x27ec2fc88c100be 0x11bc14b80b50036 0x2c544ee404594be) (w 0x17c44278045000a 0x1bfc381896b12b6 0x4409b820d1b8a 0x99c13b83ab027a)) (q (w 0x11603d81050036 0x7c401dc03b1181 0x2d42fc853100be 0x213a05bc8190036) (w 0xa4414b81c91be2 0xb042e28799025a 0xea05ec01b0bee 0x2f446b80b500da))))) (q (q (q (q (w 0xa6c009403b828a 0x18bc139820d1096 0x12841ad81c90882 0x2d412e8b8112b2) (w 0x1ba448087bb008a 0x33340a280bd11ae 0x264c057803b00be 0x4143c886910f1e)) (q (w 0x1e1c4b5801b00f6 0xca2009c819016e 0xd437e80e50256 0xeb442785ef019a) (w 0x343201ac0b51182 0xd2036c773025e 0x23041fb806d0392 0x264c057803b0026))) (q (q (w 0x1e443c789010d22 0x41405a8819016e 0x6c2f8804500f6 0x27c04b81048027) (w 0x1fc00d40358036 0x1ac074403b852e 0x9dc3058cc30532 0x9dc05a823f030a)) (q (w 0x2d404c82910076 0x97c0de80e88077 0x11613b860b1986 0xe2c2398af50bc1) (w 0x4b4251832d0442 0x47c315896b1326 0x56414587870f1e 0xd5422085f9027e)))) (q (q (q (w 0x259c51d8d390732 0x316c01d85f70132 0x4c18183b10036 0x182c13b806b008a) (w 0x2ab2022c2c1016a 0x316c022806d92a2 0x11601d80130036 0x11403dc0ad0035)) (q (w 0x6c62d806c808b 0x14063888c80db 0x1fe4218bb504d6 0x1a4403f80350475) (w 0xeac2fc87911202 0x11403d8c5b00da 0xec00980b50036 0x4c07e80b48027))) (q (q (w 0x46a009c01b0112 0x3d4092403581ea 0x307c52a85f88077 0x1b61fb8d0c808b) (w 0x94409c80490bf1 0x36077800c8093 0xac2010c0e10041 0xb0412d832f0122)) (q (w 0x180203fc2b900f7 0x142048c4091376 0x1fc158813d025e 0xb145eb40518582) (w 0x97c58680979986 0x1e640ad8291109e 0x3bc0a288d7162a 0x4bc317862d00c2)))))) (q (q (q (q (q (w 0x1f6c00980d3027a 0xb04028807f0562 0xea028c81900f6 0x2c5402f846f01de) (w 0x4c6d5849f01a6 0x37143838993049a 0x144220807b027e 0x33a01dc45d1032)) (q (w 0x213c23782570366 0x46c12a81250522 0x2c5406980f501de 0x21dc2fc8c1f00be) (w 0x1bd400980890076 0x59436086ff147e 0x9bc6cf870312b6 0x2064028813700f6))) (q (q (w 0x2302009c07f0fb6 0x594444801300da 0x20646cf870312b6 0x4dc01d807b04de) (w 0x11c028807f0fb6 0x4fc4bb40138bee 0x854028826f0276 0x236403d800711ae)) (q (w 0x92c40c403b8026 0xee01d805f8fb6 0x112c54484191111 0x29c07180090c02) (w 0x264c02f813b027e 0x6c028803b0e0e 0x4c46c800711ae 0x2bbc4f682a48013)))) (q (q (q (w 0x17fc206850f1112 0x9bc06980e30c02 0x1c46b82150036 0x4dc03d801311b2) (w 0x1c1436b809100a2 0x1f6c158813705a2 0x9bc160800900fe 0x235c10a801b00a2)) (q (w 0x4c46c807b000e 0x1c0158866800f 0x4e1c982168013 0xf4a015c10900b5) (w 0xaa01dc4070132 0x39c01540518502 0x11a02fc28100b7 0x1c43389710132))) (q (q (w 0x69c00040078012 0x2601382988003 0x21b200bc0df002d 0x4f43164047801e) (w 0x34c030813100f7 0x2262f8800680ff 0x207a04fc11900a9 0x17c402340a780ca)) (q (w 0x17d404240ad800e 0x17d400340af800e 0x2de0cd80ae816b 0x1a5205ec00511c5) (w 0x3cc38240c38122 0xb4400c801d002a 0x149c106817f0966 0x3164dd8d150ae2))))) (q (q (q (q (w 0x31e06980610299 0xd8426480fb0599 0x1bac3ac8a7d039e 0xb1c0d487010e06) (w 0x5fc09b811b0522 0x15c4293826f041a 0x73c0d9843c819b 0x29ec37580871672)) (q (w 0x6a453c86e10526 0x8340bf8137186e 0x223a043c57104de 0xa144f480870076) (w 0x1a446380cd0ab6 0x21ec06183b9000e 0x2fc22e866b0f7e 0x171406981070162))) (q (q (w 0x31c026866b017a 0xee4063826f018a 0x4dc05780c3000e 0x1fc05680b7009a) (w 0x19401dc0070be2 0x194044881e80cb 0x22c3f0403b8076 0x2ec003406580a6)) (q (w 0xaa034c03b174e 0xa401d8ba7066e 0x1dc12f402980d2 0x354403a402b81be) (w 0x1a74018403b80ae 0x1d640ea84c906c2 0x1c0400c80150dd6 0x238a00acc71152a)))) (q (q (q (w 0xd5200cc0e301de 0x8fc14581dd0042 0x1ac09780a10c5e 0x1c403340218756) (w 0x177a018c0b5010a 0x119c02a8d5d045a 0x71c042405581ea 0x18ac01b812f0126)) (q (w 0x4f4069801900f6 0xc415c8066806f 0xb6c07c81248063 0x1c5a034c0d30e2e) (w 0x7b2025c0530096 0x172450a826b007e 0x264c3bd82d1059e 0x1d7c3ad89010d22))) (q (q (w 0xb940bc84c90ec2 0x15ac04c8d39047e 0x514069804b0c5e 0x1efc00180850756) (w 0x1a9a01fc04700a6 0x62c01c8293036e 0x128c26f8477183a 0x23ac4768155093e)) (q (w 0x1c1c3608993183e 0x9ac4a987030e0a 0x1c5c2a88009017e 0x86412581450882) (w 0x14c3df887b0756 0x43c1d781d88073 0xfc01c862f0516 0x1c29380290496))))))) (q (q (q (q (q (q (w 0x34c01083ab0432 0x11c0298003010a 0x48407540398062 0x2cc447899b01ae) (w 0x2fc04c826b06ea 0x110422b87170012 0x18ba004c0530756 0x17bc01f80090a82)) (q (w 0x8401c8cb3118e 0x34c01483ab00a6 0xc400180850496 0x11c10c80070a4e) (w 0x2c3404b802a8013 0x52010c13d004e 0x5fc00981450006 0x15c429382190496))) (q (q (w 0x60008cc28027 0x4c1348021017d 0x34c09e812f0c5e 0x4e0238003010a) (w 0x9bc259800b0149 0x1c29380090026 0x11c1258029028a 0x14c07b40098062)) (q (w 0x16a405f400b8756 0x180420681a100fa 0x8341258029028a 0x34c00c800b02fe) (w 0xbc0214013800e 0x7540e78427005a 0x154375856b0126 0x6a4163807d0e02)))) (q (q (q (w 0x1bc12580350522 0x9bc0bf820d00f2 0x238c04a8277017e 0x21401b80190016) (w 0x34c02381450006 0x3e4088811a802b 0x86069871700d2 0x18a404983af02ed)) (q (w 0xae06980290042 0xfdc1e7832b02f5 0x6a402b807d1aba 0x49404c8291024e) (w 0x189c07c809f0236 0x9dc05f800b0e2e 0xeb400c88e3012a 0x1504314400b81a6))) (q (q (w 0xac1d685ef0016 0x6400988e3002a 0xc0a280850012 0x34c0148007008e) (w 0x17c405380890062 0x372003c05f000e 0x11a004c0a30172 0x224003801b02ba)) (q (w 0x4e002881c8017 0x11a00ac00b0671 0x5404480198036 0x2d402c4007800e) (w 0x1e0058089000e 0xbf4003400b8a8e 0x6e2c18006802b 0x1a014c4bf000d))))) (q (q (q (q (w 0x1634003402b899a 0xbe26b8006805b 0x1a018c57d000d 0x50400340358e7e) (w 0xe649a8006806f 0x1a01fc4dd000d 0xff4003404388d6 0x12e2ed8006808f)) (q (w 0x1a029c197000d 0x4cc00340558136 0x17e054800680b3 0x1a034c117000d) (w 0xb2c003403d807a 0x1be039800680d7 0x1a038c27f000d 0xa840034073995a))) (q (q (w 0x1de18d800680eb 0x1a03cc173000d 0x32c003407b828e 0x1fe040800680fb) (w 0x1a040c5b7000d 0x202003c0ef003e 0x3b200fc03d0762 0xb408a4081885e)) (q (w 0x3004039402d807a 0x17cc0424087807a 0x22e00f807d0113 0x9141aa80f100fd) (w 0x11c0fc80ab1802 0x12c03b8043007a 0x21c314404384ee 0xfe043803e80ef)))) (q (q (q (w 0x18a425584a50249 0x8d401789170046 0x26e4030803d131a 0x1da011c301007e) (w 0x11c02580430102 0x26b4064806f007a 0x21b400187e1131a 0x22c00f88bb00fa)) (q (w 0x21b400180fe805f 0x22c00f88bb00fa 0x1c0e988e2807f 0x834064802f111e) (w 0x1f844d6826f103e 0x1f4436800300ca 0xa44045801f1176 0xe9401d4007807e))) (q (q (w 0x104011815100ae 0x14030822f005a 0x9401f8113000e 0xc3f08065135a) (w 0x22ec03e80c910da 0xe00f80470116 0x1f400783b30109 0xe00f800300aa)) (q (w 0x1e60a89b312b1 0x1b403d83f71245 0xd438b401f875a 0x2eac18585cc8047) (w 0x1e443c686910dae 0x167409c85f90f0e 0x844012c0030a32 0x2f7c033825117be)))))) (q (q (q (q (q (w 0x23c6a7825900ea 0xa0402d802f80d2 0xee1798002806b 0x112c01d8007118d) (w 0x238c2ce808f0272 0xc6a788bb00d2 0xa0401a87e100b6 0x13c03988f0800f)) (q (w 0xf400380358c46 0x2c54d4007950a 0x29c44634007800e 0x25a403580d88017) (w 0xd4c019403f807a 0xec00540338006 0xbc447806911c6 0x1994003c003000e))) (q (q (w 0x2c03885fe8017 0x1e0018dcb000e 0x1e003805101ce 0xd2005cdcb0005) (w 0x17a003c007007a 0xbe01e813d025e 0x1240148af710c5 0x148401e84411262)) (q (w 0xd600180070032 0xd402f8063006d 0x6401e8809005e 0x128a01ac00702c6) (w 0x264c61684450106 0x203410382131202 0x1e443c787ab1016 0x13542fc8dab154a)))) (q (q (q (w 0xd54014855100a6 0x514220846508ae 0x9bc00d8019049e 0xcbc01a8163005e) (w 0x36aa00dc0070006 0x17c008803b8a42 0xcbc01e802f0036 0x58c00c8035049e)) (q (w 0x22400280070006 0x22200dc0070032 0xbe003801901fa 0x1c00c832f0111) (w 0x106197805c806b 0xf408380630645 0x59442d4043800e 0x1cc3bd805912b6))) (q (q (w 0x14642ce804300f2 0x22400180070032 0x6e440480d1004a 0x6c0b1801910d6) (w 0x960038035005e 0x2074068852113b9 0x11e0038003049e 0x9bc02385190dc5)) (q (w 0xbc01a8025026e 0xc00c81630036 0x21ac0068019800e 0x70403f400d800e) (w 0x24c407c809f002e 0x21ac01e8b5f006e 0x2240068019000e 0x36003800f10da))))) (q (q (q (q (w 0x1e1c2ac83c709bd 0x200bc00312b6 0x5c41f8129004e 0x1ec442c886311d6) (w 0x1e3c4c988ed0b8a 0x17e401e8139008a 0xc007886d0a32 0x240604001800e)) (q (w 0xc3c42d8a6b003a 0xcbc00083ad003e 0x6407e81391012 0x1e3c4c987910d22) (w 0x21b400685190bf2 0xc00387cb001e 0x1c007886d0112 0xc401983548003))) (q (q (w 0x1714007886d0086 0x2624016803d001a 0x22400080070032 0x6e4003800f10da) (w 0x6003800f10da 0xa004c0ef006d 0x474001400d8076 0x44077803e801f)) (q (w 0x34007881d0032 0x19c07e8001065e 0xc28c809c801b 0x4c2908ac2801f) (w 0x9bc09b800d001e 0xc00080fd065e 0x3c006804c801f 0x3e02e8066801b)))) (q (q (q (w 0x6e400680118002 0x1040324007800e 0x2006c0070002 0xf42009c007066a) (w 0xf400383b10046 0x8200ac0150132 0x2438b802915ee 0xf4003801901de)) (q (w 0xd7c06d808c8013 0x1c1453e86f10dae 0x24471897b0e06 0x5444780a7041a) (w 0x400980fd04de 0xe001800d000e 0x8f42ff802b12ad 0xc00c80e3007a))) (q (w 0x400780670132 0x41c01980388003 0x6401e8061000a 0x640488001000e) (w 0x580110002 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1.H2 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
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
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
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
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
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
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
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
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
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
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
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
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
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
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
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
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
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
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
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
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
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
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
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
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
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
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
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
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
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
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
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
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3485 := (m.bitC 16 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  intro h44 h58 h64 h73 h84 h90 h91 h92 h123 h126
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u73 := posOk (f:=f) (i:=73) ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mpr h73)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u73 (R u65 Z21 65) 73)
  have u67 := (R u73 (R u65 Z25 65) 73)
  have u81 := (R u73 (R u65 Z31 65) 73)
  have u97 := (R u73 (R u65 Z32 65) 73)
  have u7 := Z300
  have u71 := Z301
  have u9 := (R u73 Z387 73)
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
  have good : Claims4 f s2478301 := ⟨⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u9 9),Z3977,(R (R (R u1 Z18 1) u5 5) u9 9),(R (R (R u1 Z18 1) u5 5) u9 9)⟩,(R u71 Z1174 71),Z2256,(R (R (R Z3101 u92 92) u122 122) u123 123)⟩,⟨⟨(R u73 (R u65 Z431 65) 73),Z4104,(R u73 (R u65 Z431 65) 73),(R u73 (R u65 Z431 65) 73)⟩,(R u126 (R u90 Z1539 90) 126),Z2411,Z3325⟩,⟨Z702,(R (R Z1760 u66 66) u97 97),Z2636,Z3615⟩,⟨Z880,(R u37 (R u7 Z1974 7) 37),(R u126 Z2788 126),Z3831⟩⟩,⟨⟨⟨Z164,(R Z3998 u84 84),Z164,Z164⟩,Z1212,Z2273,(R u126 Z3198 126)⟩,⟨⟨(R u90 Z485 90),Z4121,(R u90 Z485 90),(R u90 Z485 90)⟩,(R Z1579 u27 27),(R (R Z2460 u44 44) u64 64),Z3384⟩,⟨(R u71 Z746 71),(R Z1842 u44 44),Z2656,Z3660⟩,⟨Z991,Z2051,Z2815,Z3884⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z4051,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,(R (R u91 (R Z1388 u89 89) 91) u92 92),Z2329,Z3246⟩,⟨⟨(R Z571 u44 44),Z4141,(R Z571 u44 44),(R Z571 u44 44)⟩,Z1606,(R u121 Z2525 121),Z3434⟩,⟨Z775,(R u37 Z1873 37),Z2681,Z3724⟩,⟨(R (R Z1070 u69 69) u81 81),Z2145,Z2856,Z3937⟩⟩,⟨⟨⟨(R u7 Z340 7),Z4070,(R u7 Z340 7),(R u7 Z340 7)⟩,(R Z1496 u89 89),(R u126 Z2369 126),(R u126 Z3301 126)⟩,⟨⟨(R u73 Z632 73),Z4161,(R u73 Z632 73),(R u73 Z632 73)⟩,(R u37 (R u1 Z1666 1) 37),(R Z2591 u122 122),Z3509⟩,⟨Z803,(R u37 Z1912 37),(R u101 Z2738 101),Z3783⟩,⟨Z1126,Z2197,Z2908,Z3957⟩⟩⟩,⟨⟨⟨⟨Z61,(R Z3984 u84 84),Z61,Z61⟩,Z1187,Z2261,(R u126 (R u121 Z3137 121) 126)⟩,⟨⟨Z453,Z4108,Z453,Z453⟩,(R u90 Z1543 90),Z2418,Z3331⟩,⟨(R u7 Z713 7),Z1773,(R Z2644 u123 123),Z3619⟩,⟨Z918,(R u101 (R u71 Z2000 71) 101),(R u126 Z2793 126),Z3860⟩⟩,⟨⟨⟨Z261,Z4005,Z261,Z261⟩,Z1224,(R u37 Z2278 37),(R u126 (R Z3205 u122 122) 126)⟩,⟨⟨(R (R Z519 u9 9) u27 27),Z4126,(R (R Z519 u9 9) u27 27),(R (R Z519 u9 9) u27 27)⟩,(R u91 Z1584 91),Z2468,Z3390⟩,⟨Z758,Z1846,Z2661,Z3670⟩,⟨Z995,Z2059,Z2829,Z3897⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z4056,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R (R u91 (R Z1393 u89 89) 91) u123 123),Z2340,(R Z3260 u123 123)⟩,⟨⟨(R Z595 u92 92),Z4146,(R Z595 u92 92),(R Z595 u92 92)⟩,(R Z1628 u64 64),(R Z2564 u49 49),Z3441⟩,⟨Z779,(R u101 Z1889 101),Z2690,Z3756⟩,⟨Z1087,Z2161,(R Z2881 u64 64),Z3944⟩⟩,⟨⟨⟨(R u71 Z362 71),Z4074,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1502,(R u126 Z2374 126),(R u126 Z3305 126)⟩,⟨(R u73 Z644 73),Z1724,Z2613,Z3515⟩,⟨Z807,(R u101 Z1934 101),Z2748,Z3791⟩,⟨(R u7 Z1145 7),Z2205,(R u121 Z2939 121),Z3964⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z3989 u84 84),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1195,Z2265,(R u121 Z3144 121)⟩,⟨⟨(R u90 (R u73 Z469 73) 90),Z4113,(R u90 (R u73 Z469 73) 90),(R u90 (R u73 Z469 73) 90)⟩,Z1553,Z2430,Z3339⟩,⟨(R u7 Z722 7),Z1799,Z2648,Z3644⟩,⟨(R u91 Z961 91),Z2025,(R u126 Z2799 126),Z3864⟩⟩,⟨⟨⟨(R Z269 u5 5),Z4009,(R Z269 u5 5),(R Z269 u5 5)⟩,(R Z1231 u84 84),(R u101 Z2310 101),(R u126 (R Z3210 u122 122) 126)⟩,⟨⟨(R u91 (R u73 Z531 73) 91),Z4132,(R u91 (R u73 Z531 73) 91),(R u91 (R u73 Z531 73) 91)⟩,Z1589,Z2482,Z3413⟩,⟨Z764,Z1853,Z2665,Z3696⟩,⟨Z1025,(R u121 (R u73 Z2100 73) 121),Z2834,Z3909⟩⟩,⟨⟨⟨(R u71 Z330 71),Z4060,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1414,(R Z2354 u62 62),(R u126 Z3292 126)⟩,⟨⟨Z599,Z4150,Z599,Z599⟩,(R Z1632 u64 64),Z2574,Z3458⟩,⟨Z791,(R u101 Z1896 101),Z2700,Z3761⟩,⟨Z1099,(R Z2168 u122 122),Z2886,Z3949⟩⟩,⟨⟨⟨(R u71 Z369 71),Z4079,(R u71 Z369 71),(R u71 Z369 71)⟩,(R u126 Z1530 126),Z2383,Z3309⟩,⟨Z671,Z1729,(R Z2619 u59 59),Z3540⟩,⟨(R u1 Z814 1),(R u101 Z1939 101),Z2766,Z3818⟩,⟨(R u71 Z1158 71),(R Z2221 u123 123),(R u58 (R u57 Z2948 57) 58),Z3969⟩⟩⟩,⟨⟨⟨⟨Z158,(R Z3993 u84 84),Z158,Z158⟩,Z1200,Z2269,(R u126 Z3187 126)⟩,⟨⟨(R u90 (R u73 Z476 73) 90),Z4117,(R u90 (R u73 Z476 73) 90),(R u90 (R u73 Z476 73) 90)⟩,Z1562,Z2435,Z3372⟩,⟨(R u71 Z736 71),Z1818,Z2652,Z3652⟩,⟨Z978,Z2031,Z2808,Z3880⟩⟩,⟨⟨⟨Z289,Z4013,Z289,Z289⟩,(R (R (R u90 (R Z1336 u89 89) 90) u92 92) u122 122),(R u101 Z2317 101),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨⟨Z547,Z4136,Z547,Z547⟩,Z1595,Z2486,Z3427⟩,⟨Z771,Z1864,Z2675,Z3716⟩,⟨Z1038,Z2117,Z2841,Z3925⟩⟩,⟨⟨⟨Z334,Z4065,Z334,Z334⟩,(R (R Z1470 u25 25) u61 61),Z2362,Z3296⟩,⟨⟨(R (R Z625 u5 5) u9 9),Z4155,(R (R Z625 u5 5) u9 9),(R (R Z625 u5 5) u9 9)⟩,(R Z1654 u92 92),Z2583,Z3485⟩,⟨Z799,(R u37 Z1906 37),(R (R Z2722 u49 49) u61 61),Z3776⟩,⟨Z1113,(R (R (R Z2191 u41 41) u44 44) u59 59),Z2897,Z3953⟩⟩,⟨⟨⟨(R u73 (R u65 Z418 65) 73),Z4095,(R u73 (R u65 Z418 65) 73),(R u73 (R u65 Z418 65) 73)⟩,(R u126 Z1535 126),Z2392,Z3318⟩,⟨Z676,Z1749,Z2627,Z3596⟩,⟨Z864,Z1958,(R u126 Z2781 126),Z3827⟩,⟨(R u71 Z1167 71),Z2252,(R (R (R Z3077 u44 44) u59 59) u64 64),Z3973⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z36 1),Z3979,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u71 Z1175 71),Z2257,(R (R (R Z3102 u92 92) u122 122) u123 123)⟩,⟨⟨(R (R u73 Z436 73) u89 89),Z4105,(R (R u73 Z436 73) u89 89),(R (R u73 Z436 73) u89 89)⟩,Z1540,Z2412,Z3327⟩,⟨Z703,(R (R Z1761 u66 66) u97 97),Z2639,Z3616⟩,⟨(R u90 Z908 90),(R u101 (R u71 Z1988 71) 101),(R u126 Z2790 126),Z3832⟩⟩,⟨⟨⟨Z185,Z4001,Z185,Z185⟩,Z1217,Z2274,(R u126 Z3199 126)⟩,⟨⟨Z493,Z4123,Z493,Z493⟩,(R u91 Z1580 91),(R (R Z2461 u44 44) u64 64),Z3385⟩,⟨(R u71 Z748 71),(R Z1843 u44 44),Z2657,Z3661⟩,⟨Z992,Z2054,Z2817,Z3885⟩⟩,⟨⟨⟨(R u7 Z306 7),Z4053,(R u7 Z306 7),(R u7 Z306 7)⟩,(R (R (R u91 (R Z1389 u89 89) 91) u92 92) u123 123),Z2330,Z3251⟩,⟨⟨(R Z572 u44 44),Z4142,(R Z572 u44 44),(R Z572 u44 44)⟩,Z1608,(R (R Z2537 u81 81) u97 97),Z3436⟩,⟨Z776,(R u37 Z1879 37),Z2684,Z3733⟩,⟨(R (R Z1072 u69 69) u81 81),Z2154,Z2858,Z3939⟩⟩,⟨⟨⟨(R u7 Z341 7),Z4071,(R u7 Z341 7),(R u7 Z341 7)⟩,(R Z1498 u89 89),(R u126 Z2371 126),(R u126 Z3302 126)⟩,⟨⟨Z635,Z4162,Z635,Z635⟩,(R u37 (R u1 Z1672 1) 37),(R Z2592 u122 122),Z3510⟩,⟨Z804,(R u37 Z1915 37),(R u101 Z2740 101),Z3784⟩,⟨Z1127,Z2198,Z2909,Z3959⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z3985 u84 84),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1191,Z2262,(R u126 (R u121 Z3138 121) 126)⟩,⟨⟨Z455,Z4109,Z455,Z455⟩,(R u126 (R u90 Z1544 90) 126),Z2420,Z3333⟩,⟨(R u7 Z716 7),Z1787,(R Z2645 u123 123),Z3620⟩,⟨Z921,Z2011,(R u126 Z2794 126),Z3861⟩⟩,⟨⟨⟨Z262,Z4006,Z262,Z262⟩,Z1228,(R (R Z2299 u41 41) u61 61),(R u126 (R Z3206 u122 122) 126)⟩,⟨⟨(R u91 (R u73 Z522 73) 91),Z4127,(R u91 (R u73 Z522 73) 91),(R u91 (R u73 Z522 73) 91)⟩,(R u91 Z1585 91),Z2473,Z3394⟩,⟨Z759,Z1847,Z2662,Z3689⟩,⟨Z996,Z2060,Z2830,(R Z3899 u84 84)⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4057,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1411,Z2342,(R Z3262 u123 123)⟩,⟨⟨(R Z596 u92 92),Z4147,(R Z596 u92 92),(R Z596 u92 92)⟩,(R Z1629 u64 64),Z2568,Z3443⟩,⟨Z787,(R u101 Z1891 101),(R Z2696 u84 84),Z3758⟩,⟨Z1094,(R Z2164 u122 122),(R Z2883 u64 64),Z3945⟩⟩,⟨⟨⟨(R u71 Z365 71),Z4075,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1503,(R u126 Z2375 126),(R u126 Z3306 126)⟩,⟨(R Z649 u69 69),Z1726,(R (R Z2615 u49 49) u59 59),Z3528⟩,⟨Z808,(R u101 Z1936 101),Z2753,Z3792⟩,⟨(R u7 Z1148 7),(R Z2217 u123 123),(R u121 Z2940 121),Z3965⟩⟩⟩,⟨⟨⟨⟨Z141,(R Z3990 u84 84),Z141,Z141⟩,Z1196,Z2266,(R u121 Z3149 121)⟩,⟨⟨(R u73 Z470 73),Z4114,(R u73 Z470 73),(R u73 Z470 73)⟩,Z1555,Z2432,Z3341⟩,⟨(R u7 Z725 7),(R (R Z1813 u67 67) u97 97),Z2649,Z3645⟩,⟨(R (R (R Z966 u67 67) u81 81) u84 84),Z2028,Z2802,Z3866⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4010,(R Z270 u5 5),(R Z270 u5 5)⟩,(R Z1234 u84 84),(R u101 Z2311 101),Z3211⟩,⟨⟨(R u91 (R u73 Z535 73) 91),Z4133,(R u91 (R u73 Z535 73) 91),(R u91 (R u73 Z535 73) 91)⟩,(R u91 Z1590 91),Z2483,Z3422⟩,⟨Z768,Z1854,Z2666,Z3708⟩,⟨Z1028,(R u121 Z2102 121),Z2836,Z3915⟩⟩,⟨⟨⟨(R u71 Z331 71),Z4061,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1447,Z2356,(R u126 Z3293 126)⟩,⟨⟨Z602,Z4152,Z602,Z602⟩,Z1636,Z2577,Z3463⟩,⟨Z794,(R u101 Z1901 101),(R u37 Z2703 37),Z3762⟩,⟨Z1100,(R Z2169 u122 122),Z2887,Z3950⟩⟩,⟨⟨⟨(R u71 Z370 71),Z4085,(R u71 Z370 71),(R u71 Z370 71)⟩,(R u90 Z1531 90),Z2385,Z3310⟩,⟨Z673,Z1734,Z2621,Z3545⟩,⟨(R u1 Z817 1),(R u101 Z1940 101),Z2769,Z3823⟩,⟨(R u71 Z1161 71),(R Z2222 u123 123),(R u58 (R u57 Z2949 57) 58),Z3970⟩⟩⟩,⟨⟨⟨⟨Z160,(R Z3994 u84 84),Z160,Z160⟩,Z1202,Z2270,(R u126 Z3188 126)⟩,⟨⟨(R u90 Z478 90),Z4118,(R u90 Z478 90),(R u90 Z478 90)⟩,Z1563,(R (R Z2456 u44 44) u64 64),Z3373⟩,⟨(R u71 Z739 71),Z1822,Z2653,Z3654⟩,⟨Z981,Z2033,Z2810,Z3881⟩⟩,⟨⟨⟨Z293,Z4014,Z293,Z293⟩,(R (R (R u90 (R Z1337 u89 89) 90) u92 92) u122 122),(R u101 Z2320 101),(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨⟨(R Z568 u44 44),Z4137,(R Z568 u44 44),(R Z568 u44 44)⟩,(R u91 Z1597 91),Z2487,Z3430⟩,⟨Z772,Z1866,Z2676,Z3719⟩,⟨Z1041,Z2135,Z2843,Z3927⟩⟩,⟨⟨⟨(R u7 Z335 7),Z4067,(R u7 Z335 7),(R u7 Z335 7)⟩,(R (R Z1473 u25 25) u61 61),(R u126 Z2365 126),Z3297⟩,⟨⟨(R u73 Z626 73),Z4157,(R u73 Z626 73),(R u73 Z626 73)⟩,(R Z1655 u92 92),Z2586,Z3501⟩,⟨Z800,(R u37 Z1907 37),(R u101 Z2729 101),Z3778⟩,⟨Z1115,(R (R (R Z2193 u41 41) u44 44) u59 59),Z2903,Z3954⟩⟩,⟨⟨⟨(R u73 (R u65 Z422 65) 73),Z4097,(R u73 (R u65 Z422 65) 73),(R u73 (R u65 Z422 65) 73)⟩,(R u126 Z1536 126),Z2394,Z3319⟩,⟨Z678,Z1750,Z2630,Z3610⟩,⟨Z865,(R u37 (R u7 Z1962 7) 37),Z2783,Z3828⟩,⟨(R u71 Z1169 71),Z2253,Z3095,Z3974⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z39 1),(R Z3980 u84 84),(R u1 Z39 1),(R u1 Z39 1)⟩,Z1182,Z2259,(R u126 (R u121 Z3132 121) 126)⟩,⟨⟨Z440,Z4106,Z440,Z440⟩,(R u126 Z1541 126),Z2414,Z3328⟩,⟨Z704,(R (R Z1763 u66 66) u97 97),(R Z2641 u123 123),Z3617⟩,⟨(R (R (R Z913 u66 66) u81 81) u84 84),(R u101 (R u71 Z1997 71) 101),Z2791,Z3854⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u84 84),Z4002,(R (R (R Z190 u66 66) u67 67) u84 84),(R (R (R Z190 u66 66) u67 67) u84 84)⟩,Z1222,Z2275,(R u126 Z3200 126)⟩,⟨⟨Z500,Z4124,Z500,Z500⟩,Z1581,Z2462,Z3386⟩,⟨(R u71 Z749 71),(R Z1844 u44 44),Z2659,Z3663⟩,⟨Z993,Z2055,Z2821,Z3886⟩⟩,⟨⟨⟨(R u7 Z315 7),Z4054,(R u7 Z315 7),(R u7 Z315 7)⟩,(R (R (R u91 (R Z1390 u89 89) 91) u92 92) u123 123),Z2333,(R Z3258 u123 123)⟩,⟨⟨Z579,Z4143,Z579,Z579⟩,Z1609,Z2541,Z3437⟩,⟨Z777,(R u37 Z1880 37),Z2685,Z3742⟩,⟨(R (R Z1075 u69 69) u81 81),Z2156,Z2859,(R Z3940 u84 84)⟩⟩,⟨⟨⟨(R u7 Z344 7),Z4072,(R u7 Z344 7),(R u7 Z344 7)⟩,(R Z1499 u89 89),(R u126 Z2372 126),(R u126 Z3303 126)⟩,⟨⟨(R u73 Z637 73),Z4164,(R u73 Z637 73),(R u73 Z637 73)⟩,Z1712,(R Z2593 u122 122),Z3512⟩,⟨Z805,(R u101 Z1932 101),(R u101 Z2742 101),Z3787⟩,⟨Z1128,Z2200,Z2910,(R Z3960 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z3987 u84 84),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1193,Z2263,(R u121 Z3142 121)⟩,⟨⟨Z458,Z4110,Z458,Z458⟩,(R u126 (R u90 Z1545 90) 126),Z2424,Z3335⟩,⟨(R u7 Z719 7),Z1788,(R Z2646 u123 123),Z3632⟩,⟨Z924,Z2022,(R u126 Z2796 126),Z3862⟩⟩,⟨⟨⟨Z264,Z4007,Z264,Z264⟩,(R Z1229 u84 84),(R u101 Z2304 101),(R u126 (R Z3207 u122 122) 126)⟩,⟨⟨(R u91 Z525 91),Z4130,(R u91 Z525 91),(R u91 Z525 91)⟩,(R u91 Z1586 91),Z2475,Z3397⟩,⟨Z761,Z1849,Z2663,Z3690⟩,⟨Z1023,(R u121 Z2093 121),Z2832,Z3901⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4058,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1412,Z2344,(R Z3263 u123 123)⟩,⟨⟨(R Z597 u92 92),Z4148,(R Z597 u92 92),(R Z597 u92 92)⟩,(R Z1630 u64 64),Z2571,Z3446⟩,⟨Z788,(R u101 Z1892 101),(R Z2697 u84 84),Z3759⟩,⟨Z1097,(R Z2166 u122 122),(R Z2884 u64 64),Z3946⟩⟩,⟨⟨⟨(R u71 Z366 71),Z4076,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1508,Z2377,Z3307⟩,⟨Z652,Z1727,(R (R Z2616 u49 49) u59 59),Z3534⟩,⟨Z809,(R u101 Z1937 101),Z2757,Z3805⟩,⟨(R u7 Z1149 7),(R Z2219 u123 123),(R u121 Z2942 121),Z3966⟩⟩⟩,⟨⟨⟨⟨Z155,(R Z3991 u84 84),Z155,Z155⟩,Z1197,Z2267,(R u121 Z3150 121)⟩,⟨⟨(R u90 (R u73 Z472 73) 90),Z4115,(R u90 (R u73 Z472 73) 90),(R u90 (R u73 Z472 73) 90)⟩,Z1556,Z2433,Z3351⟩,⟨Z728,(R (R Z1814 u67 67) u97 97),Z2650,Z3647⟩,⟨Z973,Z2029,Z2806,Z3868⟩⟩,⟨⟨⟨Z287,Z4011,Z287,Z287⟩,(R u90 Z1331 90),(R u101 Z2313 101),Z3231⟩,⟨⟨(R u91 Z538 91),Z4134,(R u91 Z538 91),(R u91 Z538 91)⟩,(R u91 Z1591 91),Z2484,Z3424⟩,⟨Z769,Z1858,Z2667,Z3712⟩,⟨Z1032,(R u121 (R u73 Z2106 73) 121),Z2837,Z3918⟩⟩,⟨⟨⟨(R u71 Z332 71),Z4062,(R u71 Z332 71),(R u71 Z332 71)⟩,Z1461,(R u126 Z2358 126),(R u126 Z3294 126)⟩,⟨⟨Z609,Z4153,Z609,Z609⟩,Z1642,Z2579,Z3472⟩,⟨Z797,(R u101 (R (R Z1904 u69 69) u97 97) 101),(R u37 Z2710 37),Z3763⟩,⟨Z1102,Z2170,Z2888,Z3951⟩⟩,⟨⟨⟨Z386,Z4089,Z386,Z386⟩,(R u90 Z1532 90),Z2388,Z3315⟩,⟨Z674,Z1735,Z2623,Z3589⟩,⟨(R u1 Z823 1),(R u101 Z1941 101),Z2772,Z3824⟩,⟨(R u71 Z1163 71),Z2250,(R u58 (R u57 Z2954 57) 58),Z3971⟩⟩⟩,⟨⟨⟨⟨Z161,(R Z3995 u84 84),Z161,Z161⟩,Z1205,Z2271,(R u126 Z3193 126)⟩,⟨⟨Z479,Z4119,Z479,Z479⟩,Z1568,(R Z2457 u44 44),Z3375⟩,⟨(R u71 Z740 71),Z1831,Z2654,Z3656⟩,⟨Z982,Z2034,Z2811,Z3882⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z4016,(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,(R (R (R u90 (R Z1338 u89 89) 90) u92 92) u122 122),(R u101 Z2322 101),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨(R Z569 u44 44),Z4139,(R Z569 u44 44),(R Z569 u44 44)⟩,(R u91 Z1598 91),(R u121 Z2516 121),Z3432⟩,⟨Z773,Z1867,Z2678,Z3721⟩,⟨Z1058,(R (R Z2139 u41 41) u44 44),Z2847,Z3931⟩⟩,⟨⟨⟨(R u7 Z338 7),Z4068,(R u7 Z338 7),(R u7 Z338 7)⟩,Z1475,(R u126 Z2367 126),Z3298⟩,⟨⟨Z628,Z4158,Z628,Z628⟩,(R Z1657 u92 92),(R Z2588 u122 122),Z3505⟩,⟨Z801,(R u37 Z1908 37),(R u101 Z2732 101),Z3780⟩,⟨Z1121,(R (R (R Z2194 u41 41) u44 44) u59 59),Z2906,Z3955⟩⟩,⟨⟨⟨(R u73 (R u65 Z424 65) 73),Z4101,(R u73 (R u65 Z424 65) 73),(R u73 (R u65 Z424 65) 73)⟩,(R u90 Z1537 90),Z2401,Z3321⟩,⟨Z690,Z1752,Z2632,Z3613⟩,⟨Z876,(R u37 (R u7 Z1971 7) 37),(R u126 Z2784 126),Z3829⟩,⟨(R u71 Z1171 71),Z2254,(R (R Z3099 u122 122) u123 123),Z3975⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z42 1),(R Z3983 u84 84),(R u1 Z42 1),(R u1 Z42 1)⟩,Z1184,Z2260,(R u126 (R u121 Z3136 121) 126)⟩,⟨⟨Z451,Z4107,Z451,Z451⟩,(R u126 Z1542 126),Z2415,Z3330⟩,⟨Z705,Z1765,(R Z2642 u123 123),Z3618⟩,⟨Z917,(R u101 (R u71 Z1999 71) 101),Z2792,Z3858⟩⟩,⟨⟨⟨Z247,Z4003,Z247,Z247⟩,Z1223,Z2276,(R u126 Z3204 126)⟩,⟨⟨(R (R Z514 u9 9) u27 27),Z4125,(R (R Z514 u9 9) u27 27),(R (R Z514 u9 9) u27 27)⟩,Z1582,Z2463,Z3388⟩,⟨(R u71 Z751 71),Z1845,Z2660,Z3665⟩,⟨Z994,Z2057,Z2824,Z3895⟩⟩,⟨⟨⟨(R u7 Z316 7),Z4055,(R u7 Z316 7),(R u7 Z316 7)⟩,(R (R (R u91 (R Z1391 u89 89) 91) u92 92) u123 123),Z2336,(R Z3259 u123 123)⟩,⟨⟨(R Z593 u92 92),Z4144,(R Z593 u92 92),(R Z593 u92 92)⟩,Z1627,Z2560,Z3439⟩,⟨Z778,(R u37 (R Z1888 u5 5) 37),Z2687,Z3743⟩,⟨Z1076,Z2158,(R Z2880 u64 64),Z3941⟩⟩,⟨⟨⟨Z360,Z4073,Z360,Z360⟩,Z1500,Z2373,(R u126 Z3304 126)⟩,⟨⟨(R u73 Z638 73),Z4166,(R u73 Z638 73),(R u73 Z638 73)⟩,Z1723,Z2594,Z3514⟩,⟨Z806,(R u101 Z1933 101),(R u101 Z2745 101),Z3789⟩,⟨(R u7 Z1139 7),Z2203,Z2911,Z3961⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z3988 u84 84),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1194,Z2264,(R u121 Z3143 121)⟩,⟨⟨(R (R Z465 u9 9) u26 26),Z4111,(R (R Z465 u9 9) u26 26),(R (R Z465 u9 9) u26 26)⟩,(R u126 Z1546 126),Z2427,Z3337⟩,⟨(R u7 Z720 7),Z1791,Z2647,Z3635⟩,⟨(R Z943 u27 27),Z2024,(R u126 Z2797 126),Z3863⟩⟩,⟨⟨⟨Z267,Z4008,Z267,Z267⟩,(R Z1230 u84 84),(R u101 Z2307 101),(R u126 (R Z3209 u122 122) 126)⟩,⟨⟨(R u91 Z529 91),Z4131,(R u91 Z529 91),(R u91 Z529 91)⟩,Z1588,Z2477,Z3412⟩,⟨Z762,Z1852,Z2664,Z3691⟩,⟨Z1024,(R u121 Z2096 121),Z2833,Z3907⟩⟩,⟨⟨⟨(R u71 Z322 71),Z4059,(R u71 Z322 71),(R u71 Z322 71)⟩,Z1413,Z2347,(R u126 Z3291 126)⟩,⟨⟨(R Z598 u92 92),Z4149,(R Z598 u92 92),(R Z598 u92 92)⟩,(R Z1631 u64 64),Z2573,Z3452⟩,⟨Z790,(R u101 Z1895 101),(R Z2699 u84 84),Z3760⟩,⟨Z1098,(R Z2167 u122 122),(R Z2885 u64 64),Z3948⟩⟩,⟨⟨⟨(R u71 Z368 71),Z4078,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1514,Z2382,Z3308⟩,⟨Z664,Z1728,(R (R Z2618 u49 49) u59 59),Z3536⟩,⟨Z810,(R u101 Z1938 101),Z2760,Z3809⟩,⟨Z1151,(R Z2220 u123 123),(R (R (R u121 (R Z2945 u89 89) 121) u122 122) u123 123),Z3968⟩⟩⟩,⟨⟨⟨⟨Z157,(R Z3992 u84 84),Z157,Z157⟩,Z1199,Z2268,(R u126 Z3186 126)⟩,⟨⟨(R u73 Z473 73),Z4116,(R u73 Z473 73),(R u73 Z473 73)⟩,Z1557,Z2434,Z3359⟩,⟨(R u71 Z733 71),(R (R Z1817 u67 67) u97 97),Z2651,Z3651⟩,⟨Z976,Z2030,Z2807,Z3875⟩⟩,⟨⟨⟨Z288,Z4012,Z288,Z288⟩,(R (R u90 (R Z1335 u89 89) 90) u92 92),(R u101 Z2316 101),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨⟨Z546,Z4135,Z546,Z546⟩,(R u91 Z1592 91),Z2485,Z3425⟩,⟨Z770,Z1859,Z2674,Z3715⟩,⟨Z1034,(R u121 (R u73 Z2109 73) 121),Z2839,Z3921⟩⟩,⟨⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),Z4064,(R u71 (R (R Z333 u67 67) u69 69) 71),(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,(R (R Z1469 u25 25) u61 61),(R u126 Z2361 126),Z3295⟩,⟨⟨(R (R Z621 u5 5) u9 9),Z4154,(R (R Z621 u5 5) u9 9),(R (R Z621 u5 5) u9 9)⟩,(R Z1653 u92 92),Z2580,Z3477⟩,⟨Z798,Z1905,(R u37 Z2716 37),Z3764⟩,⟨Z1109,Z2188,Z2892,Z3952⟩⟩,⟨⟨⟨(R u73 (R u65 Z415 65) 73),Z4091,(R u73 (R u65 Z415 65) 73),(R u73 (R u65 Z415 65) 73)⟩,(R u126 (R u90 Z1533 90) 126),Z2389,Z3317⟩,⟨Z675,Z1737,Z2624,Z3591⟩,⟨(R (R Z833 u25 25) u49 49),Z1957,Z2780,Z3826⟩,⟨(R u71 Z1165 71),Z2251,Z3052,Z3972⟩⟩⟩,⟨⟨⟨⟨Z163,(R Z3996 u84 84),Z163,Z163⟩,Z1210,Z2272,(R u126 Z3194 126)⟩,⟨⟨(R u90 Z482 90),Z4120,(R u90 Z482 90),(R u90 Z482 90)⟩,Z1569,(R (R Z2458 u44 44) u64 64),Z3382⟩,⟨(R u71 Z745 71),(R Z1839 u44 44),Z2655,Z3658⟩,⟨Z986,Z2049,Z2813,Z3883⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z4050,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,(R (R u90 (R Z1339 u89 89) 90) u122 122),Z2325,Z3239⟩,⟨⟨(R Z570 u44 44),Z4140,(R Z570 u44 44),(R Z570 u44 44)⟩,Z1603,(R u121 Z2519 121),Z3433⟩,⟨Z774,Z1869,Z2679,Z3722⟩,⟨Z1064,Z2144,Z2855,Z3933⟩⟩,⟨⟨⟨(R u7 Z339 7),Z4069,(R u7 Z339 7),(R u7 Z339 7)⟩,(R Z1495 u89 89),Z2368,Z3299⟩,⟨⟨(R u73 Z631 73),Z4159,(R u73 Z631 73),(R u73 Z631 73)⟩,(R Z1658 u92 92),(R Z2589 u122 122),Z3508⟩,⟨Z802,(R u37 Z1909 37),(R u101 Z2736 101),Z3782⟩,⟨Z1124,(R (R Z2195 u44 44) u59 59),Z2907,Z3956⟩⟩,⟨⟨⟨(R u73 (R u65 Z428 65) 73),Z4103,(R u73 (R u65 Z428 65) 73),(R u73 (R u65 Z428 65) 73)⟩,(R u90 Z1538 90),Z2409,Z3322⟩,⟨Z701,Z1755,Z2633,Z3614⟩,⟨Z877,(R u37 (R u7 Z1973 7) 37),Z2786,Z3830⟩,⟨(R u71 Z1172 71),Z2255,(R (R (R Z3100 u92 92) u122 122) u123 123),Z3976⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
