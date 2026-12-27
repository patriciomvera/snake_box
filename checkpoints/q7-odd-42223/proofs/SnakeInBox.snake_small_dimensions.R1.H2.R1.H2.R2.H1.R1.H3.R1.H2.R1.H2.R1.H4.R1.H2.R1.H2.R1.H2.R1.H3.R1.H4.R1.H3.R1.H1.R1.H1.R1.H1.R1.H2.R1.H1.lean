import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1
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

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s1661476 : Store4 := (node (node (node (node (node (lf 141839281831940) (lf 103916399665325) (lf 3318163) (lf 141839281831940)) (node (lf 120409073901723) (lf 15570960580) (lf 3408249) (lf 120409073901723)) (node (lf 125905692565637) (lf 15772459235) (lf 125905692565637) (lf 125905692565637)) (node (lf 12282388643) (lf 2056439) (lf 12282388643) (lf 12282388643))) (node (node (lf 148437157003280) (lf 35738356244511) (lf 3178785) (lf 148437157003280)) (node (lf 2080595991) (lf 1794259) (lf 3539327) (lf 2080595991)) (node (lf 10994736874783114616866) (lf 8781695141208057757862) (lf 10994736874783114616866) (lf 10994736874783114616866)) (node (lf 1396149973036711974) (lf 16577781943) (lf 1396149973036711974) (lf 1396149973036711974))) (node (node (lf 10403111059) (lf 105015911309471) (lf 3359031) (lf 10403111059)) (node (lf 1319069) (lf 9224371956933029675162) (lf 2064508) (lf 1319069)) (node (lf 7449485359) (lf 9224444023324234498218) (lf 7449485359) (lf 7449485359)) (node (lf 1515701) (lf 17114816699) (lf 1515701) (lf 1515701))) (node (node (lf 1237139) (lf 7121298999747529801888) (lf 3342667) (lf 1237139)) (node (lf 55528894275589) (lf 192420910940190) (lf 55528894275589) (lf 55528894275589)) (node (lf 12953460909) (lf 1135037413930401964) (lf 12953460909) (lf 12953460909)) (node (lf 68723570860085) (lf 1720444884026638398) (lf 68723570860085) (lf 68723570860085)))) (node (node (node (lf 2483200005) (lf 139100906021021) (lf 3482023) (lf 2483200005)) (node (lf 85837127663781805736230924) (lf 1925339) (lf 3539321) (lf 85837127663781805736230924)) (node (lf 11745419427) (lf 15772442787) (lf 11745419427) (lf 11745419427)) (node (lf 1482805) (lf 2056419) (lf 1482805) (lf 1482805))) (node (node (lf 1187857) (lf 69823350956087) (lf 3309863) (lf 1187857)) (node (lf 12819095707) (lf 1531274456344330260) (lf 1277980) (lf 12819095707)) (node (lf 129205167038635) (lf 7047274597) (lf 129205167038635) (lf 129205167038635)) (node (lf 105015642841255) (lf 8523849851) (lf 105015642841255) (lf 105015642841255))) (node (node (lf 1946329093) (lf 140200551833775) (lf 3359035) (lf 1946329093)) (node (lf 12953329809) (lf 8389369933) (lf 12953329809) (lf 12953329809)) (node (lf 16040468655) (lf 68726792429645) (lf 16040468655) (lf 16040468655)) (node (lf 7010609527555859234970) (lf 1711436586065690716) (lf 7010609527555859234970) (lf 7010609527555859234970))) (node (node (lf 101165808402580) (lf 9445602263833815416992) (lf 3244383) (lf 101165808402580)) (node (lf 15369281699) (lf 17114587295) (lf 15369281699) (lf 15369281699)) (node (lf 864788446912544912) (lf 140203773485287) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 35738221977629) (lf 9445881521099197104318) (lf 35738221977629) (lf 35738221977629)))) (node (node (node (lf 882795696851353733) (lf 103915996946589) (lf 3211535) (lf 882795696851353733)) (node (lf 8117414157133615939732) (lf 100344827939109294114897932) (lf 3391869) (lf 8117414157133615939732)) (node (lf 15503581351) (lf 9003074085041039229092) (lf 15503581351) (lf 15503581351)) (node (lf 1387141674136010772) (lf 9224480056518695862450) (lf 1387141674136010772) (lf 1387141674136010772))) (node (node (lf 11879587985) (lf 69823216705583) (lf 3522861) (lf 11879587985)) (node (lf 35736342732817) (lf 135254024700054) (lf 1474612) (lf 35736342732817)) (node (lf 90671650296583557193433100) (lf 1908967) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 9076626847213796245654) (lf 8523833435) (lf 9076626847213796245654) (lf 9076626847213796245654))) (node (node (lf 12147925139) (lf 9371806279240076607646) (lf 3375425) (lf 12147925139)) (node (lf 8338730055520019054755) (lf 14832853149) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 16040583343) (lf 139104127639781) (lf 16040583343) (lf 16040583343)) (node (lf 9224218816401005428890) (lf 9445872513900345131228) (lf 9224218816401005428890) (lf 9224218816401005428890))) (node (node (lf 12349341844) (lf 13758931077) (lf 3178857) (lf 12349341844)) (node (lf 12148121765) (lf 17248788641) (lf 12148121765) (lf 12148121765)) (node (lf 3557187619) (lf 1007699) (lf 3557187619) (lf 3557187619)) (node (lf 68723839311901) (lf 141304359002305) (lf 68723839311901) (lf 68723839311901)))) (node (node (node (lf 95118293082253) (lf 9298023808194401632412) (lf 3227927) (lf 95118293082253)) (node (lf 2214846491) (lf 15906611405) (lf 3539325) (lf 2214846491)) (node (lf 127555698213028) (lf 1892455) (lf 127555698213028) (lf 127555698213028)) (node (lf 9002857885867424759956) (lf 17114783975) (lf 9002857885867424759956) (lf 9002857885867424759956))) (node (node (lf 1812127763) (lf 140200686117051) (lf 3424565) (lf 1812127763)) (node (lf 1319071) (lf 14967087323) (lf 139650460008506) (lf 1319071)) (node (lf 8707709976289488486564) (lf 7449960491) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 12953526455) (lf 16980599003) (lf 12953526455) (lf 12953526455))) (node (node (lf 810733704834072708) (lf 1441187618913386528) (lf 3547567) (lf 810733704834072708)) (node (lf 55528894275619) (lf 16980353181) (lf 55528894275619) (lf 55528894275619)) (node (lf 1369121227842879504) (lf 139104127590573) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 35738222026797) (lf 2089087) (lf 35738222026797) (lf 35738222026797))) (node (node (lf 10404368998033204142098) (lf 14027382981) (lf 3482023) (lf 10404368998033204142098)) (node (lf 15369412773) (lf 140752388227232) (lf 15369412773) (lf 15369412773)) (node (lf 12550840499) (lf 2056437) (lf 12550840499) (lf 12550840499)) (node (lf 106115557187765) (lf 3162371) (lf 106115557187765) (lf 106115557187765))))) (node (node (node (node (lf 1335429) (lf 139100906021045) (lf 3350935) (lf 1335429)) (node (lf 981871590655615122) (lf 181426532859980) (lf 3424633) (lf 981871590655615122)) (node (lf 1368103) (lf 15369789603) (lf 1368103) (lf 1368103)) (node (lf 12282388627) (lf 2023651) (lf 12282388627) (lf 12282388627))) (node (node (lf 1302673) (lf 69823350956091) (lf 3178789) (lf 1302673)) (node (lf 6375596059) (lf 1728659) (lf 94568469331996) (lf 6375596059)) (node (lf 10994736881380318601250) (lf 9076843046387410583718) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 1396149973036711958) (lf 2023607) (lf 1396149973036711958) (lf 1396149973036711958))) (node (node (lf 1220629) (lf 140200551866551) (lf 3408183) (lf 1220629)) (node (lf 12953329809) (lf 1810525) (lf 2080894) (lf 12953329809)) (node (lf 3154468903) (lf 1941613) (lf 3154468903) (lf 3154468903)) (node (lf 1581241) (lf 16846250171) (lf 1581241) (lf 1581241))) (node (node (lf 12282224791) (lf 9445602264933595545776) (lf 3457357) (lf 12282224791)) (node (lf 10773348923200854310916) (lf 1827035) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 11879686289) (lf 1135037413527748780) (lf 11879686289) (lf 11879686289)) (node (lf 33539064438813) (lf 9445881521099734106334) (lf 33539064438813) (lf 33539064438813)))) (node (node (node (lf 13221601413) (lf 106115557138605) (lf 3514795) (lf 13221601413)) (node (lf 121508719730837) (lf 15705260236) (lf 3187075) (lf 121508719730837)) (node (lf 12282290339) (lf 1876069) (lf 12282290339) (lf 12282290339)) (node (lf 33538661720085) (lf 2056371) (lf 33538661720085) (lf 33538661720085))) (node (node (lf 2214731789) (lf 69823350956079) (lf 3195179) (lf 2214731789)) (node (lf 12819095703) (lf 135254830104774) (lf 102266124582956) (lf 12819095703)) (node (lf 102816082649251) (lf 197919140266084) (lf 102816082649251) (lf 102816082649251)) (node (lf 7010591510958326464662) (lf 8389615723) (lf 7010591510958326464662) (lf 7010591510958326464662))) (node (node (lf 3557007381) (lf 140200551833759) (lf 3440955) (lf 3557007381)) (node (lf 2617548835) (lf 8389369885) (lf 2617548835) (lf 2617548835)) (node (lf 12819226795) (lf 68726792429613) (lf 12819226795) (lf 12819226795)) (node (lf 9224227824150620029098) (lf 1711436586065690684) (lf 9224227824150620029098) (lf 9224227824150620029098))) (node (node (lf 10738647188) (lf 1613893) (lf 3277151) (lf 10738647188)) (node (lf 99517413499043) (lf 17114587355) (lf 99517413499043) (lf 99517413499043)) (node (lf 1466419) (lf 140203773452463) (lf 1466419) (lf 1466419)) (node (lf 68723839311925) (lf 9445881518900173848766) (lf 68723839311925) (lf 68723839311925)))) (node (node (node (lf 1155085) (lf 139100905971885) (lf 3244303) (lf 1155085)) (node (lf 8117414157133615939724) (lf 14027432133) (lf 3416479) (lf 8117414157133615939724)) (node (lf 15503646887) (lf 8707908163813707907236) (lf 15503646887) (lf 15503646887)) (node (lf 103915996881045) (lf 16980549861) (lf 103915996881045) (lf 103915996881045))) (node (node (lf 936845490254913676) (lf 69823216705567) (lf 3178801) (lf 936845490254913676)) (node (lf 1297054836638056464) (lf 135254830006422) (lf 1490998) (lf 1297054836638056464)) (node (lf 90673421238059478307602444) (lf 1908965) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 9076653869361651826838) (lf 8523833403) (lf 9076653869361651826838) (lf 9076653869361651826838))) (node (node (lf 10537312389) (lf 1581121) (lf 3408193) (lf 10537312389)) (node (lf 1351717) (lf 139103053766813) (lf 1351717) (lf 1351717)) (node (lf 1450033) (lf 130307900350637) (lf 1450033) (lf 1450033)) (node (lf 9224227823600260169882) (lf 9445872513900345131196) (lf 9224227823600260169882) (lf 9224227823600260169882))) (node (node (lf 32437673631771) (lf 15369543813) (lf 3228009) (lf 32437673631771)) (node (lf 11611185285) (lf 140752388325584) (lf 11611185285) (lf 11611185285)) (node (lf 3557187603) (lf 1007667) (lf 3557187603) (lf 3557187603)) (node (lf 68723570810925) (lf 17249067201) (lf 68723570810925) (lf 68723570810925)))) (node (node (node (lf 95118293049477) (lf 9298010295745849426076) (lf 3293463) (lf 95118293049477)) (node (lf 2214846487) (lf 14832738445) (lf 3359103) (lf 2214846487)) (node (lf 127555698294950) (lf 61029942616103) (lf 127555698294950) (lf 127555698294950)) (node (lf 9002839869819446395028) (lf 2089207) (lf 9002839869819446395028) (lf 9002839869819446395028))) (node (node (lf 10134659219) (lf 140200686117039) (lf 3473717) (lf 10134659219)) (node (lf 12953329823) (lf 14832853203) (lf 1572928) (lf 12953329823)) (node (lf 8707709974640019669132) (lf 16040960235) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1515703) (lf 16980598971) (lf 1515703) (lf 1515703))) (node (node (lf 1237015) (lf 106115691421873) (lf 3162443) (lf 1237015)) (node (lf 29140078338053) (lf 139103053652125) (lf 29140078338053) (lf 29140078338053)) (node (lf 11879702701) (lf 139104127393965) (lf 11879702701) (lf 11879702701)) (node (lf 35738222026781) (lf 1720444884832075870) (lf 35738222026781) (lf 35738222026781))) (node (node (lf 102815008792731) (lf 127557309087940) (lf 3359091) (lf 102815008792731)) (node (lf 15369281669) (lf 140752254009504) (lf 15369281669) (lf 15369281669)) (node (lf 12148170915) (lf 2007267) (lf 12148170915) (lf 12148170915)) (node (lf 106115557187757) (lf 3195139) (lf 106115557187757) (lf 106115557187757))))) (node (node (node (node (lf 1335443) (lf 103916399599773) (lf 3416479) (lf 1335443)) (node (lf 981886983952621714) (lf 1794253) (lf 3449251) (lf 981886983952621714)) (node (lf 56628540137507) (lf 15772475619) (lf 56628540137507) (lf 56628540137507)) (node (lf 12550824099) (lf 2023635) (lf 12550824099) (lf 12550824099))) (node (node (lf 1433745) (lf 35738356211759) (lf 3211559) (lf 1433745)) (node (lf 12819112095) (lf 679957) (lf 102265050841116) (lf 12819112095)) (node (lf 102816082665643) (lf 9076870068535266164902) (lf 102816082665643) (lf 102816082665643)) (node (lf 1396146124410372118) (lf 3080296) (lf 1396146124410372118) (lf 1396146124410372118))) (node (node (lf 3556941843) (lf 140200551866543) (lf 3424567) (lf 3556941843)) (node (lf 1319057) (lf 8389369947) (lf 1319057) (lf 1319057)) (node (lf 7449468971) (lf 68726792478821) (lf 7449468971) (lf 7449468971)) (node (lf 94905178124558541550665770) (lf 16846119099) (lf 94905178124558541550665770) (lf 94905178124558541550665770))) (node (node (lf 1302679) (lf 9445602264933595545760) (lf 3490133) (lf 1302679)) (node (lf 11611185315) (lf 2089183) (lf 11611185315) (lf 11611185315)) (node (lf 106114751766673) (lf 1957999) (lf 106114751766673) (lf 106114751766673)) (node (lf 68723570860061) (lf 9445881521099734106302) (lf 68723570860061) (lf 68723570860061)))) (node (node (node (lf 11074183301) (lf 139101174472885) (lf 3547567) (lf 11074183301)) (node (lf 6936696433977169445004) (lf 7315497029) (lf 3219847) (lf 6936696433977169445004)) (node (lf 15503515811) (lf 13134568226422340206628) (lf 15503515811) (lf 15503515811)) (node (lf 1387141674136125476) (lf 1859795) (lf 1387141674136125476) (lf 1387141674136125476))) (node (node (lf 3288604689) (lf 69823350956063) (lf 3326251) (lf 3288604689)) (node (lf 1318945) (lf 122059885166742) (lf 1409068) (lf 1318945)) (node (lf 1417261) (lf 15638257893) (lf 1417261) (lf 1417261)) (node (lf 9076653869361651925158) (lf 8389615707) (lf 9076653869361651925158) (lf 9076653869361651925158))) (node (node (lf 3556941829) (lf 7084410014100092207262) (lf 3522875) (lf 3556941829)) (node (lf 6644080675) (lf 68725718491165) (lf 6644080675) (lf 6644080675)) (node (lf 16040452267) (lf 68726792233005) (lf 16040452267) (lf 16040452267)) (node (lf 9224227824150620029082) (lf 1711436586065559612) (lf 9224227824150620029082) (lf 9224227824150620029082))) (node (node (lf 12349259924) (lf 5167947781) (lf 3342687) (lf 12349259924)) (node (lf 125905692565667) (lf 17114587295) (lf 125905692565667) (lf 125905692565667)) (node (lf 3691421747) (lf 131407344877742) (lf 3691421747) (lf 3691421747)) (node (lf 35738221912093) (lf 9408965512754617893054) (lf 35738221912093) (lf 35738221912093)))) (node (node (node (lf 42333143965709) (lf 139100905906333) (lf 3260687) (lf 42333143965709)) (node (lf 8117414155484147122316) (lf 14832771277) (lf 3441021) (lf 8117414155484147122316)) (node (lf 101166882275492) (lf 9003056068993060733092) (lf 101166882275492) (lf 101166882275492)) (node (lf 6936804533563976614036) (lf 16980549813) (lf 6936804533563976614036) (lf 6936804533563976614036))) (node (node (lf 1204243) (lf 106115691405487) (lf 3375413) (lf 1204243)) (node (lf 10805829789) (lf 6376104027) (lf 105565599039546) (lf 10805829789)) (node (lf 130303739076749) (lf 8255283307) (lf 130303739076749) (lf 130303739076749)) (node (lf 12416639157) (lf 17114833147) (lf 12416639157) (lf 12416639157))) (node (node (lf 12147990677) (lf 1441187619047702576) (lf 3440961) (lf 12147990677)) (node (lf 29140078338083) (lf 16980353229) (lf 29140078338083) (lf 29140078338083)) (node (lf 35737416622125) (lf 139104127639725) (lf 35737416622125) (lf 35737416622125)) (node (lf 1548349) (lf 9445872513900345000124) (lf 1548349) (lf 1548349))) (node (node (lf 32437539397651) (lf 125358017388676) (lf 3178861) (lf 32437539397651)) (node (lf 15369347237) (lf 122060556337312) (lf 15369347237) (lf 15369347237)) (node (lf 3959873587) (lf 1666398938913718322) (lf 3959873587) (lf 3959873587)) (node (lf 68723570810909) (lf 17249050817) (lf 68723570810909) (lf 68723570810909)))) (node (node (node (lf 112710479093893) (lf 1564735) (lf 3326235) (lf 112710479093893)) (node (lf 4228128799) (lf 1712333) (lf 3383707) (lf 4228128799)) (node (lf 127555698294948) (lf 9076870068535266394310) (lf 127555698294948) (lf 127555698294948)) (node (lf 9002857885867424645268) (lf 17114783927) (lf 9002857885867424645268) (lf 9002857885867424645268))) (node (node (lf 10403094675) (lf 140200686117023) (lf 3506485) (lf 10403094675)) (node (lf 10805813393) (lf 14832853147) (lf 1867876) (lf 10805813393)) (node (lf 3288719403) (lf 16040943843) (lf 3288719403) (lf 3288719403)) (node (lf 12953526453) (lf 17114816747) (lf 12953526453) (lf 12953526453))) (node (node (lf 152834129715218) (lf 106115691421857) (lf 3195211) (lf 152834129715218)) (node (lf 55528894341157) (lf 1135028616763637916) (lf 55528894341157) (lf 55528894341157)) (node (lf 106114751783085) (lf 1135037413930598604) (lf 106114751783085) (lf 106114751783085)) (node (lf 68723839311931) (lf 1720444884832075838) (lf 68723839311931) (lf 68723839311931))) (node (node (lf 102814874558611) (lf 15570878660) (lf 3252619) (lf 102814874558611)) (node (lf 99517413499013) (lf 6913040483) (lf 99517413499013) (lf 99517413499013)) (node (lf 12148170899) (lf 2007251) (lf 12148170899) (lf 12148170899)) (node (lf 106115557187741) (lf 3227907) (lf 106115557187741) (lf 106115557187741))))) (node (node (node (node (lf 10872832132) (lf 139100906021037) (lf 3449251) (lf 10872832132)) (node (lf 1286173) (lf 1925325) (lf 3473785) (lf 1286173)) (node (lf 1324114368627269666) (lf 15504007331) (lf 1324114368627269666) (lf 1324114368627269666)) (node (lf 12550824083) (lf 2023603) (lf 12550824083) (lf 12550824083))) (node (node (lf 11678236816) (lf 35738356211743) (lf 3227943) (lf 11678236816)) (node (lf 10671579287) (lf 761877) (lf 105563585773596) (lf 10671579287)) (node (lf 102815948431523) (lf 1908841) (lf 102815948431523) (lf 102815948431523)) (node (lf 11437260579116744491030) (lf 2056315) (lf 11437260579116744491030) (lf 11437260579116744491030))) (node (node (lf 29139004465157) (lf 140200551866527) (lf 3522871) (lf 29139004465157)) (node (lf 1581217) (lf 68725718605853) (lf 1581217) (lf 1581217)) (node (lf 12819243183) (lf 68726792478765) (lf 12819243183) (lf 12819243183)) (node (lf 94905178124558541550665754) (lf 2072701) (lf 94905178124558541550665754) (lf 94905178124558541550665754))) (node (node (lf 1499287) (lf 9445602264933327044768) (lf 3211615) (lf 1499287)) (node (lf 12148056227) (lf 1826975) (lf 12148056227) (lf 12148056227)) (node (lf 12953460881) (lf 69826438291503) (lf 12953460881) (lf 12953460881)) (node (lf 35738221977645) (lf 9445881521099733975230) (lf 35738221977645) (lf 35738221977645)))) (node (node (node (lf 13221798021) (lf 106115557073053) (lf 3162383) (lf 13221798021)) (node (lf 8117288054694580748428) (lf 7315628109) (lf 3375485) (lf 8117288054694580748428)) (node (lf 12282355879) (lf 9003074085041039229124) (lf 12282355879) (lf 12282355879)) (node (lf 1387141674136125460) (lf 1728691) (lf 1387141674136125460) (lf 1387141674136125460))) (node (node (lf 5436088337) (lf 69823216705591) (lf 3457325) (lf 5436088337)) (node (lf 35736342749213) (lf 135254830104726) (lf 102266661453876) (lf 35736342749213)) (node (lf 59926672416811) (lf 15638257893) (lf 59926672416811) (lf 59926672416811)) (node (lf 9076653869361651925142) (lf 8389615675) (lf 9076653869361651925142) (lf 9076653869361651925142))) (node (node (lf 10537312403) (lf 9371810785588483047582) (lf 3350935) (lf 10537312403)) (node (lf 2886000675) (lf 16980353243) (lf 2886000675) (lf 2886000675)) (node (lf 12819226791) (lf 13429720636300764741676) (lf 12819226791) (lf 12819226791)) (node (lf 9224227824150619963546) (lf 1711436585126035516) (lf 9224227824150619963546) (lf 9224227824150619963546))) (node (node (lf 12349341846) (lf 15369609413) (lf 3457381) (lf 12349341846)) (node (lf 125906229436579) (lf 14832771233) (lf 125906229436579) (lf 125906229436579)) (node (lf 3959857203) (lf 139654017663150) (lf 3959857203) (lf 3959857203)) (node (lf 68723839311917) (lf 17249067261) (lf 68723839311917) (lf 68723839311917)))) (node (node (node (lf 95117487743109) (lf 7084401006900703232156) (lf 3326223) (lf 95117487743109)) (node (lf 8117414157133615890572) (lf 14832738501) (lf 3473789) (lf 8117414157133615890572)) (node (lf 127555161342116) (lf 9003074085041038983332) (lf 127555161342116) (lf 127555161342116)) (node (lf 9002857885867424759972) (lf 16443547829) (lf 9002857885867424759972) (lf 9002857885867424759972))) (node (node (lf 1543675923) (lf 106115691405471) (lf 3391797) (lf 1543675923)) (node (lf 12953329823) (lf 6241869851) (lf 1523770) (lf 12953329823)) (node (lf 6936768500368374268044) (lf 7315742763) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 12416639157) (lf 16980599019) (lf 12416639157) (lf 12416639157))) (node (node (lf 12147925125) (lf 1441187619047702560) (lf 3522881) (lf 12147925125)) (node (lf 55528357404707) (lf 14832738461) (lf 55528357404707) (lf 55528357404707)) (node (lf 35737416605713) (lf 139104127590605) (lf 35737416605713) (lf 35737416605713)) (node (lf 35738222026805) (lf 9335178535360133824700) (lf 35738222026805) (lf 35738222026805))) (node (node (lf 50031738724379) (lf 1892551) (lf 3285391) (lf 50031738724379)) (node (lf 12148056197) (lf 140752388325536) (lf 12148056197) (lf 12148056197)) (node (lf 12282405043) (lf 2023669) (lf 12282405043) (lf 12282405043)) (node (lf 68723570745373) (lf 141304291885248) (lf 68723570745373) (lf 68723570745373)))) (node (node (node (lf 112711552966797) (lf 35738356244535) (lf 3522845) (lf 112711552966797)) (node (lf 6375612447) (lf 1712273) (lf 3441023) (lf 6375612447)) (node (lf 1400875) (lf 9076870068535266394278) (lf 1400875) (lf 1400875)) (node (lf 1499191) (lf 2023655) (lf 1499191) (lf 1499191))) (node (node (lf 12013707411) (lf 105015911309487) (lf 3522869) (lf 12013707411)) (node (lf 12953329821) (lf 14967070875) (lf 1884262) (lf 12953329821)) (node (lf 3288719399) (lf 16040943787) (lf 3288719399) (lf 3288719399)) (node (lf 12953526453) (lf 17114816731) (lf 12953526453) (lf 12953526453))) (node (node (lf 12282159251) (lf 141300197744825) (lf 3244363) (lf 12282159251)) (node (lf 55528357404677) (lf 1826911) (lf 55528357404677) (lf 55528357404677)) (node (lf 12953460911) (lf 1135037413930598572) (lf 12953460911) (lf 12953460911)) (node (lf 33539064504349) (lf 1720444884831944766) (lf 33539064504349) (lf 33539064504349))) (node (node (lf 120409073885339) (lf 15570960582) (lf 3375481) (lf 120409073885339)) (node (lf 125906229502117) (lf 15504023779) (lf 125906229502117) (lf 125906229502117)) (node (lf 12550856883) (lf 2007219) (lf 12550856883) (lf 12550856883)) (node (lf 139101174472891) (lf 3252619) (lf 139101174472891) (lf 139101174472891))))))
set_option maxRecDepth 65536 in
private def p1661476 : Prog := (q (q (q (q (q (q (q (q (q (w 0x14402b80e7000d 0x12fa262c1970332 0x1a263c4bd0652 0x10ca264c0e701ee) (w 0x840ac840f0916 0x10ce249843682b3 0x124c24044cb8902 0xf2c266c3a50922)) (q (w 0x13461d783ca899f 0xb72269c4070871 0x11f422f44d58512 0x135e000828307fa) (w 0x136601180250499 0x136e16782d50515 0x63a22bc40d08ad 0x11e423744dd82da))) (q (q (w 0x41ff83fc89bf 0xfec246841087fb 0x11021fdc0010042 0x110622883ff893a) (w 0x63a270c4930921 0x134c24a44e382de 0x139e06e818c89cb 0x10dc20284810749)) (q (w 0x842018416880b 0x105e06280268807 0x123a21bc2cb0799 0xdd41e6847b093a) (w 0x11ee206843e86eb 0xb4616b82d10515 0x127c16bc4850889 0x127e0c18006888b)))) (q (q (q (w 0x120a1edc2df07b5 0x127424d4483890a 0x111e20684468937 0xa0c208848d08b9) (w 0x3e408c44118042 0xf72274c3330382 0x31c03744eb8636 0x13be19383a489db)) (q (w 0x114a215c48d0855 0x58425d44f18866 0x1440cc44f3895a 0xe6c15744f582fa) (w 0x9f4149827489ef 0x100420d427584fe 0x39e07381968527 0x9a200c1c10989))) (q (q (w 0x11e4217441b82be 0x1036206841e885f 0x51c20fc0a5004d 0x6ce1c381b2898b) (w 0x68211bc237004d 0x6040d8438782da 0xdc41e644f98216 0xebc1e642a98552)) (q (w 0x9dc1cf82b086e3 0xe94204848689f7 0xe4c1e8440988de 0x130426183b506b2) (w 0xe54109819687a3 0x121e089811888df 0x46227ec3590621 0x61400344ff81d2))))) (q (q (q (q (w 0x49c09c4501830e 0x43e08780268273 0x140e11d823d004d 0x14161db83b90515) (w 0x4c409983370245 0x4ce12181ae8247 0x8da0adc15b004d 0x3040354235846a)) (q (w 0x141e09381d0846f 0xf9a0c0c181093d 0x9a24fc2e50736 0x72a284c245048e) (w 0x1174141450b847e 0x1436181831088bb 0x732285c1250a15 0x142c013807b0482))) (q (q (w 0x143e11781a28483 0x102c24a84650551 0xaa621c843d080e 0xc8a203c3b30389) (w 0x102e13b84fb071a 0xc3221ec4850929 0x75c0c642fd85fa 0x70c133430d82de)) (q (w 0xb8c15082aa88cb 0x7e40bc8196890b 0x119227dc397037e 0x20a232c0c302ce) (w 0x7cc0c642bd857a 0x132e265818c8a23 0x6560ca837f0339 0xe7c13b832d0645)))) (q (q (q (w 0x2e420b419d85fe 0x81c094813a8173 0x2160538084865b 0x6ba20bc3b50985) (w 0x6b2289c0670376 0x19c0d74515843a 0x21602080848a2f 0x65a22fc45f0505)) (q (w 0x63a28cc0f9037a 0x5740134405880a 0x784271415d82ca 0x14661cb851889c7) (w 0x107a1b8c1e106e1 0x6c60d881af029e 0x63a20fc16d0349 0xa0a28dc16f03ae))) (q (q (w 0x6f40ca446188c2 0xe6418383908a3b 0x147e089811a8723 0x148624583f90001) (w 0x4da291c3a907bd 0xf3209bc0e5024e 0x10e60c78439087a 0x10f6088836b063d)) (q (w 0xc4a292c34b0979 0x1352189c31706f6 0x140c1334317850e 0xe041f444d58386) (w 0xb9417c438187d6 0xfae174802687d3 0xfa625d80c707d1 0x57c2768065004d)))))) (q (q (q (q (q (w 0x13560e182ef09aa 0x1c411c808b0435 0x13540b3846504d2 0xf1c0c482ef0386) (w 0x86e1f484bb025a 0x86e10d83f30975 0xbe2177c06700dd 0x92c01343e9853e)) (q (w 0x59c20d42498492 0xf6e1b283da8497 0x9ee14b829504f5 0xaee15d82b90555) (w 0x19c02184dd0965 0x31c0e1806f00e2 0x106e24c8459087e 0x12ec26183a9079a))) (q (q (w 0x86e10d81f30586 0x43a21fc00d00b1 0x6be0d781ad00c6 0xa2a232c061055d) (w 0xb4425244d58786 0xa6c00c82dc85a3 0x64046429b8066 0x14a606981168a4f)) (q (w 0x7260e7838b0391 0x9820e7c4770829 0x1056063838b8386 0x13b4038803b00b1) (w 0x5c15c82f904be 0xa7c019829b0032 0x6241e38235018e 0xe7c13b82b2802f)))) (q (q (q (w 0x78420d83708067 0x5e00b82c3096e 0x7d412fc3a90799 0xb0c1b882d10972) (w 0xab41c282b28537 0x5c107838a855b 0x1204277420f818e 0x12440798493023a)) (q (w 0xfcc01d829b00b2 0x70c133807109da 0xf1c18b80c70312 0x5c107841503f6) (w 0x7d40258438802f 0x12b40b0801680b3 0x940118250802f 0x86c00b84ba8047))) (q (q (w 0x103c2458420802f 0x19c15640258042 0x6e403384ec82c3 0x83e14f82f48373) (w 0x72a10dc3c30395 0x40c0d24251824e 0x11d41a7429b80b6 0xa0e141845b0916)) (q (w 0x38c1fc848b0845 0x58c0ad40018002 0xc601884c482b7 0x1132159c49d0891) (w 0xb2c02c42b988b2 0x73e0e7802080b3 0xc72168c27704f9 0x143a18ec39f04ee))))) (q (q (q (q (w 0x5fc285434f82ea 0xbf619482fc870b 0x10f2196c3550659 0xe7c20543558732) (w 0x9060bf82408717 0x820d7c1bb035d 0x118c14840218826 0x1164218429188f2)) (q (w 0x102e246845c87f3 0x109a207c47d0831 0x11f4239441388fa 0x1066227841c882b) (w 0x90220dc44f0859 0xd240714241840a 0x14841fe842308be 0xc841c1832481c7))) (q (q (w 0xc960b681a28643 0x117a1a4c18503a1 0xf2c16382cd0756 0x5cc1fe42cd879e) (w 0xf14160441d82e2 0x63c21984428583 0xa2a210c16d064a 0x11b210dc1270436)) (q (w 0xb8401684038806 0x9541e6809f056a 0x115c270852304ae 0x11fc24484810936) (w 0x16c03542b58752 0xaaa0d2c103034a 0xe341574423871a 0x10b60a4836c884f)))) (q (q (q (w 0x10c61ab83510515 0x8b6115822d0041 0x146c11184f104ad 0xedc1a883d68873) (w 0x10e60eb843886a3 0xf7a07ec0fd0329 0xf5a04ec09d013e 0x12f204fc3590726)) (q (w 0xfbc261443d86b2 0x110e1ab828a87df 0xf72008c01b0021 0x67425f4449845e) (w 0x26604c81c6833b 0x11361d781e5086d 0x266110809904ad 0x1182110c37d061d))) (q (q (w 0x71c19b80790832 0x8040cb4079838a 0x68a20cc0f102f2 0x1082227c16d0452) (w 0x116602581e90452 0x116e0c3807d0399 0x1a128c18504a1 0x662076c0ed0202)) (q (w 0x3c4237419980aa 0xf5c1c4831088bb 0x11b60f7825488c7 0xf32237c00f0231) (w 0x5f40034473875a 0xd1c1e5447582f6 0x5b40c643478756 0xe840dd81ac88ef))))))) (q (q (q (q (q (q (w 0x104c01041ad8226 0x6ec031806e8827 0x11e60dd848680c7 0xdae1b5823b07c9) (w 0xdaa163c2c708e5 0x40c08a436b8732 0xeac1a283ca87cb 0x78e0f181c6868b)) (q (w 0x52e0a5814f01a1 0x6aa0a7c3c50515 0x8bc0d341ab8366 0x8440ca41b382ea) (w 0x39e0bd80e68423 0xf720bdc0fb0239 0xaaa115c22b06ce 0xd9e13b831d07b6))) (q (q (w 0xc42187c333061d 0x7421c1c38306ee 0x3dc0cd43ab8252 0x4940e543db80ae) (w 0x53e1e1814e88e7 0xd4221ec43d0959 0xccc0bd43518726 0x118e1c9846282f7)) (q (w 0xd9a10dc1850435 0xa1c1b14367873e 0xe34110428786be 0xb0603f82c08443) (w 0x1192012c0250165 0x1fc0e640b38546 0xd261e1834886bf 0xbf21b1c0db0839)))) (q (q (q (w 0x1404283446589be 0xf16102807f078a 0x8541ac83b907ad 0x11f6023841c86b3) (w 0xd02243c22f0341 0x93c0a58151026a 0xd241e180a90482 0xa2c11a85090612)) (q (w 0x8140c2801f0032 0x660938003078a 0x1ec09ac15b026d 0xe940b684ca8297) (w 0x7c00c821a82b7 0x6600183c5040a 0x24a10dc14906dd 0x52c1a440938532))) (q (q (w 0xf1409380190516 0x722001c2050006 0x81409380190296 0x72627884dc8297) (w 0x4d409d807b0125 0x52c09b803101ca 0xc10281270032 0xca420482fc8007)) (q (w 0x1ee232843a8033 0x24e0b682290341 0x121a072c1570821 0x3c428e413582ea) (w 0x4ee1d18516826f 0x25a0a5c0570329 0x642120c01b00a6 0x6c04a42fd88fa))))) (q (q (q (q (w 0x32e06583fa812b 0x144a07bc0f70295 0x9520a5c3a302fe 0x81c1eb4309843e) (w 0xd2621e83d68683 0xb021b7c43d0981 0x9c416842c18542 0x4ce0bf813284e3)) (q (w 0xf1625a81df094d 0xf140f481d70949 0xc40068114878b 0x13fa006c06f00da) (w 0x9240d740318216 0x45605e80268217 0x13f20d7c26f0629 0x421fdc39301ea))) (q (q (w 0x2dc013401180a6 0xefc14544098186 0xfac1f343bf877a 0x1196029800687d7) (w 0xc8c19083050435 0xb6c00e80968437 0xbf617e818c803b 0xc1605780b10041)) (q (w 0x63412a816b0a29 0x11e408d80d302a6 0x6ec08983a10662 0x14402b80068237) (w 0xc861e284ae82d7 0xe8603e8527004d 0x452087c10f0355 0x2f403440b5816a)))) (q (q (q (w 0xb40aa802480d3 0x1b208ac25704aa 0x80c0cb41ab80ce 0x76c19043c5872a) (w 0x17c027806c8643 0x9cc080801088f3 0x93e052824e8023 0x4d223ec04b09b9)) (q (w 0x14c04a44418882 0x9d4007827c812b 0x12c0e48256801f 0x3ac09c41c983d2) (w 0x404196828a81d7 0x27c16982db0036 0xa2a04fc3bb0412 0x4060c3807d0756))) (q (q (w 0x24400f82d30515 0x4a4092824f011a 0x61c03e845b03a2 0x7e1dd8209009e) (w 0x20a046c05701f9 0x9cc18940a98152 0x72c05481d081fb 0x144030806c8153)) (q (w 0x54c294406d8382 0x24c12a84770206 0x12241ff845708f6 0x662092c22908fe) (w 0x1a094c3950382 0x39e07384f501ee 0x1fe03f82d30129 0x45204ac16d00b1)))))) (q (q (q (q (q (w 0x134c15984550132 0x1440cd40f7886a 0x1114227413982fa 0x95c08a809b013a) (w 0x13ac04941878452 0x66611483ff0936 0x123c26e82a704bd 0x4fc065419b886a)) (q (w 0x95412b8387005a 0xde0048325006e 0xf5a065c0550421 0xc42108c2db06b6) (w 0xd1c072424f8602 0x9ce1ab83d681cb 0xb8213ec2d30581 0xb6c13942c18806))) (q (q (w 0x80407f819684e7 0x65e0bc83c481ff 0xf32077c0ef0a19 0x7c421b42c5858a) (w 0x32e07880ca85b7 0x19c0d584f902d5 0x3e40cb416b8746 0xd5e05c80708357)) (q (w 0x5a21adc0b900dd 0x4740ca81110426 0x3c14f805708de 0x9dc168827f04ea) (w 0x154038400f8662 0x26c01b41118182 0x40626a810084ff 0x53e0a7835f0515)))) (q (q (q (w 0x24400d807d000d 0x41a03ec003012e 0x10940834091819e 0x70406541078816) (w 0x5ae0da816a8197 0x9520dac2290966 0x474254815303e2 0xc9c03684c90222)) (q (w 0x125422b8483074a 0x6d60e081b50932 0x12a4088c1c10221 0x6d61d481b505b6) (w 0x115c12a81410569 0x11fc24d83dd0912 0x52c25942b58752 0x8741118229096e))) (q (q (w 0x1641b182fc86bf 0x274012802102b2 0x95412b8141005a 0x115c23d835f07ba) (w 0xea424784990936 0x860da84b103d6 0x54c06981bb0239 0x9540c884b30283)) (q (w 0x126c22b847b0336 0xbdc16f85230942 0xad41d28327054e 0x94c1fb80c106be) (w 0xea416d84a907b2 0x7ac010825f0586 0x11da010c1b50962 0x113c12b84dd04fe))))) (q (q (q (q (w 0x12241ff845708f6 0x84260419b88fe 0xaf415f820e8043 0x18c01e8083004e) (w 0xe140e680b906ae 0x6ec0bf83bb040e 0x1140b9818e80c7 0x20e1c98272808b)) (q (w 0x131a0b9c2ff07f5 0x6d60dd83270a3e 0xdba09bc20b026d 0xe7409941cd8616) (w 0x3be1cb80ee8267 0xf6a105c2d306b1 0x814080420f8382 0x3ae10080ea8203))) (q (q (w 0x842139c0870641 0xe5c07f4211842a 0x9fe06283e881ff 0x39a138c33104e1) (w 0x81403f42b58382 0xafe10283a080ff 0x39203ec20500f9 0xe4c10540e583de)) (q (w 0x82e129827283df 0xb4207fc17901fd 0xe7408542738662 0x3960aa80e48217) (w 0x128a01bc18b006d 0x5ca0c5c209040e 0xe542004173865e 0x7a426e42d182f2)))) (q (q (q (w 0x15c23a42d38096 0x3c4109845d032a 0xb6e25582138382 0xa4e214829300b9) (w 0x76c0f682db0415 0x2741b981a283db 0x5e4094409d8136 0x13240ca420b8412)) (q (w 0x4a402a81c102fa 0x5f6171827c8253 0x56213ec3bb0681 0x404003422b8456) (w 0x5dc0db813a8203 0x1f6232807c82ef 0x12b4060845b04a2 0x5dc25841b78952))) (q (q (w 0x6b42634251843a 0x37403184ac835b 0xe94244847b0322 0x7a4043817f035a) (w 0x18e10e82510096 0x8b400981570261 0x10c02683fd012e 0x6340c8804502e2)) (q (w 0x79c06e847b07f2 0x72c0db8489023e 0x30416c8209074a 0xeec10e84a9035a) (w 0x5dc03184b102fe 0x12dc25e821d0042 0x4e11484b30446 0x30403381bb00dd)))))))) (q (q (q (q (q (q (q (w 0x44c13b821a80c7 0xe8c19384c7036a 0x8ac25f4113874a 0x2bc08d80dd06e6) (w 0x95c0c8818f0162 0x12c402581e904aa 0x46c03184a88237 0x122423d845702d6)) (q (w 0xf64089847f0936 0x12cc031c4bd0026 0x13240cb84b68227 0x1c402d8051069e) (w 0x95c0e080ad00de 0x66c1ff84570962 0xca41d2847f0912 0x94c0e0800e815b))) (q (q (w 0x24c081838a801f 0x137402d843507fe 0x3c258804b08b2 0x44c05684bf0662) (w 0x12c2007c0130042 0x7540f481ed05a2 0x452007c021001e 0x126c22b8257013a)) (q (w 0x27623f848907fe 0x25c04782090109 0x9d4029800b046e 0xe7c13b8273090a) (w 0x12fc04e83a5064e 0x12a406082d9015a 0x3c01081130026 0x9dc12082748017)))) (q (q (q (w 0x66c1d28327098e 0xb6410a80cb0962 0x2c25484ad0182 0x3c01081130026) (w 0x12c410584b68017 0x4e0f381d90952 0x12dc00f800300f9 0xb6409484b103ae)) (q (w 0x94c25484ad0182 0x3c005801303aa 0x12f403183d90042 0xbf40aa83048017) (w 0x115c23d825504ae 0x107406a8510801f 0x36c0c8401387fa 0x61a009c013009a))) (q (q (w 0x66421a845108fa 0x53a00fc125074a 0xb64104808306a2 0x12dc1dd817f0952) (w 0x87411182290966 0x11e40bd800680c7 0x12a419981bb0062 0x95404e81530966)) (q (w 0x115c010800b00c6 0x5f421840318912 0xe4c1dd820907ae 0x7c195407d85b2) (w 0x14840dd84710966 0x10c02680d500e2 0x3dc022851b061a 0x1f425b83b302de))))) (q (q (q (q (w 0xc9c06081110962 0xc2c01883a50952 0xc6005802100c6 0xb6410a80f508c5) (w 0x10f419984a9095a 0x84005830b0062 0x1360e081aa8063 0x3c259814104a9)) (q (w 0x3e244819b08ae 0x52c033823f06b5 0xb841f040638376 0x7c18d846b0762) (w 0x40c09f819d039e 0x126c22a809304aa 0x134c04d80b107fe 0x11f422c81c9086a))) (q (q (w 0x3c1d280630966 0x136a007c0310016 0x12b41fd827d0602 0x134258800f087a) (w 0xccc1c9830b06be 0xb02007c00b0042 0xf7c12a8077027a 0x126c22a81e3080e)) (q (w 0x134c05880af0566 0x12c28d8439086a 0x7e1d9822302de 0x12cc0a984410611) (w 0x7040b58103023a 0x7c25880f909d2 0x8ac12a401f8666 0x2c4057849b08aa)))) (q (q (q (w 0x146c21c843509a6 0x84c25f84b10096 0xecc00f84ad02e6 0x2c00784b70446) (w 0xeaa007c0310042 0x424068401f8786 0x1361d682c48063 0x18e164834d079d)) (q (w 0x135a03ec21f0965 0x5341b64083809a 0x2941264085867e 0xa8417582ae811f) (w 0x2760eb84b6812f 0x2961b884e509c5 0x11b2056c353049d 0x562057c22502aa))) (q (q (w 0x26412a813d025e 0x12241598457038a 0xebc1d284cf08fe 0xf401f801e8163) (w 0x7140a283dc803f 0x28c1ef403d8462 0x112201fc233038e 0x30c11a40a38766)) (q (w 0xac2061c26904c6 0x3f2030c2a300c2 0x13422f40cb8666 0x462068c34700c6) (w 0x11404140db8662 0xb420980908107 0x6840e28099027e 0x111c15c830904ae)))))) (q (q (q (q (q (w 0x3de10f817508ae 0x56401282c701c9 0x95c09f802d0136 0xf2c1e6828f0612) (w 0x6840d183af03ba 0x41a07ec21f02ea 0xadc0a180cf066e 0x114415981c7038a)) (q (w 0x87c0ba81a101fa 0x12641e583cd051e 0x33e1d781dd01ee 0x17c0c180690215) (w 0x57c131405f8376 0x3de121814a80d3 0x41e1cd850307d5 0x8d2084c1c30185))) (q (q (w 0x42e134826502ca 0x30c13281670469 0x1c2088c1c303fe 0x26c12b4113818e) (w 0x139c06e807a8237 0xbfc25f407b82da 0x47e18c84c681bb 0x12fa092c323097d)) (q (w 0xcc425f4129863e 0x4c61cf84be825f 0x12fa0a0c399097d 0xda425f4145860e) (w 0x53613b84be8297 0x12fa086c10d097d 0xe4425f414f8716 0x5961aa84be82af)))) (q (q (q (w 0x12fa0b5c31d097d 0xd9c25f417186d6 0xce01984be82e7 0x12fa0bbc271097d) (w 0xc6404240db81b6 0x5ee18c842c810b 0x12b20bec2cb079d 0x7d40f984a90006)) (q (w 0x49c00180a882ff 0x4ac0184005800a 0x2dc0ae4031830a 0x12da054c10b0186) (w 0xda05bc1e102fe 0x88415740378236 0x7fc08440c384f2 0x8ec204806e8213))) (q (q (w 0x70c10e842100b6 0x1860a680608217 0x46e1c083bd02f5 0x5f2095c1e109a1) (w 0xa54140415d83ea 0x4bc0b9417b852e 0x5f608680da82e7 0xd141e782c90105)) (q (w 0x7ac23b80d90012 0x115c01b81a28107 0x101423f848907fe 0xde0b683a502b6) (w 0xc220adc1bf0119 0x3b4056417f83ba 0x7ec054401f803e 0x4c40a681248153))))) (q (q (q (q (w 0xfe1d9803e81db 0x2c201ec3b30079 0x43407640b183ba 0x3e409c4125828a) (w 0xa7c06482f88273 0x99c032824a828b 0x41a0c1c0c700de 0x92c0af82ed0236)) (q (w 0xedc221410782ce 0x274258411b8772 0x9bc187409d801e 0x46c1c4839302cf) (w 0xb4058411b8a0a 0x122422b817f04ae 0x2c60ba83a5043e 0xaea00cc34b0031))) (q (q (w 0x2c20bfc131029a 0xa241ae40b183ba 0x7941634185850a 0xa3c1948282830f) (w 0x61c1e683a5066e 0xacc2708483038a 0xebc228845308aa 0x92a0c3c21f02ea)) (q (w 0x2ec1254191847a 0x6f413182650177 0x92c0648268832f 0x69a064c23d0a06) (w 0x1c402d819307ca 0x87412e825b00de 0x66e26683ce8333 0xda0d0c0c100e1)))) (q (q (q (w 0x11400941a7843e 0xe5c0e081388027 0x20e07180828273 0xd2206ec0dd0251) (w 0x2a071c3bb0316 0xff418241298726 0x45402380d502aa 0x63c0c6825504ae)) (q (w 0x47c0a7404783ce 0xfec08f40d5864e 0xf8c145814b067a 0xc9c20b82d5059e) (w 0x26c0ac41158986 0x95412b8029027e 0x8742848325070e 0xf3425b83a7093e))) (q (q (w 0x45426081eb01fa 0x115421a83ff095a 0x12041d284d3092a 0x130c172839b0866) (w 0x22c00f409b8586 0x1ac16e828b023e 0xab41be817b029a 0xe6c19384f7012e)) (q (w 0x10405382bc803f 0x14040e581d3040a 0x67407a80850196 0x53413d828a8083) (w 0x10408f814b02fe 0x68c081821d07da 0x5b400f805b083e 0xd0c1d3839b064e))))))) (q (q (q (q (q (q (w 0x3f41e783cd096e 0xfbc17884c103d6 0xffc25682c30136 0x134c24a8455086a) (w 0xb942198481074a 0x16c20f401f8986 0xce07680330206 0x32c254834302b9)) (q (w 0xaa2020c0f50022 0x12c19a8283051a 0x12a404a82cb02ba 0x2cc02080070006) (w 0x7ac256830b009a 0x10d41ff80fd096e 0x106269849508aa 0x47c0a684230065))) (q (q (w 0xfbc1e84033864e 0x7c01980410982 0x12b4261839b05ca 0x12041d2843507fe) (w 0xe0c213401f8866 0xce19380f507f6 0xd9418d813101b9 0xca020c103064e)) (q (w 0xea416f84c1039a 0x35402083dd07c2 0x113c049805b0206 0xffc256801f0452) (w 0x12041d284350936 0x2c261401f8866 0x53409882ab05ca 0x52c2614033823e)))) (q (q (q (w 0x5ac0bb828b0016 0xe3415082a3000e 0xc9c08f8033024a 0x91c05e82be8067) (w 0x13c22d8509048a 0x69a020c3c1040a 0x3cc196408583ae 0x25e00f82d28127)) (q (w 0x2f405a850908e5 0xa2c108801d06fe 0x14c03f801b0126 0x2c2618041000e) (w 0xeec04b84a90006 0x21425b84ad040e 0x114041401b8066 0x36426e8345009a))) (q (q (w 0x5b40f5818d01c2 0x1204270801b0982 0x7c25e8033074a 0x8440f781008037) (w 0xc08d8393013e 0x1040088006803b 0xc00e80210986 0xb4c254801b095a)) (q (w 0xa941ba4003803e 0xebc00080cd054e 0x600481d702da 0x8440f780ad0515) (w 0x4260811b0726 0x21402280d3064e 0x12dc0eb851b061a 0xc2c16984a90006))))) (q (q (q (q (w 0x6256801f0036 0xb9413f8249093d 0x14240a8808e8007 0x261f183e70492) (w 0x23a008c29f004d 0xc13f82f70a12 0xf8c0a8849f05ca 0xddc172801b893e)) (q (w 0x76261825307aa 0xdc1e98393023d 0x874259833b0296 0xb9424f800307c6) (w 0x136c25481e90736 0x76261801d05b2 0x1424000812d042d 0x127c001827f0966))) (q (q (w 0x94c0c482d905ca 0x6a001c01d0986 0xc26182530736 0xf4a001c4c305ca) (w 0xc2c0ea81e7087a 0xc005800f0252 0x105c08d800a8007 0x12a416c80e28037)) (q (w 0x4a418581e903ce 0x624005809d001e 0xe00d800307de 0xe7403381bb09f1) (w 0x8426180010966 0x13c02f400b8006 0x16425480210986 0x5bc00184c1075e)))) (q (q (q (w 0x1c029806a803b 0x16425480c10016 0x130400e816f075e 0x425980670006) (w 0x130c0dd81328017 0x425980030042 0x12ca005c00b096e 0x6005800100ce)) (q (w 0x11ec270801301a1 0x5a2005c4890902 0x941f680290292 0x11b412c821d044e) (w 0x34c0d2811702a6 0x137423b80af0086 0xf0407b84b302da 0xe94193812d04a6))) (q (q (w 0x130c00582e50736 0xffc06080870042 0x34424c8457091e 0x13040f580010026) (w 0x6ec03e401d8006 0x2640218071008e 0x12dc0b783af0a36 0x12641598457003a)) (q (w 0x11400980d1091e 0xc26081eb0002 0x30c17a40138182 0xd0c292806702c2) (w 0xdc409584b30586 0xe6c1d2832701fa 0x7ac000800b05ca 0xc01084c30982)))))) (q (q (q (q (q (w 0x115421a83ff0182 0x7600984d3092a 0x9e41e782c305e9 0x3a418883150686) (w 0xe341be8053000e 0x2cc15682af00d6 0x524294401f8182 0xa401580270246)) (q (w 0xfb4072841104b2 0x8741138103020a 0x16c0328325083e 0x2bc185832b003e) (w 0xf0407b84b30066 0x118420d801d096e 0x18c0688347082a 0x10bc22a8495009a))) (q (q (w 0x10d421d84d307fe 0xe6c1d283270026 0x7ac000800b05ca 0xc01084c30982) (w 0x3a407d80068027 0x9ac0ae83430626 0xcc26982a9092a 0x12dc07b84b305a6)) (q (w 0x12a4165804b014a 0xe6c17280b30026 0x400583a5064e 0x130401081eb0986) (w 0x3140d840018006 0x314087400385de 0xe3c157806f05ce 0xe8c03381bb0276)))) (q (q (q (w 0x3140d481b08017 0x19c0dd806f001a 0xa005c00b0746 0x19c0dd800b0302) (w 0x102413340038746 0xccc08e400b87e6 0x1bc14d8118801b 0x70400640138666)) (q (w 0xadc1478078801b 0xf340508039030e 0x77406781c70796 0x114c27082b3075e) (w 0x5d422883ff0346 0xba4008401d843e 0x4620482f705f6 0xb9424f81450a05))) (q (q (w 0x9605d8110803f 0xa6132819104d1 0x8c0558147004d 0x1a2011c26504d2) (w 0x70c01484090476 0xae174824a8053 0xce0ba822f080d 0xde06383f304cd)) (q (w 0xfcc005802b07cd 0xae17281448017 0xe60408031004d 0x1061cb80f9035d) (w 0xacc16b848f01f9 0x4f40ac40458896 0xb402281c50132 0xebc00e82570612))))) (q (q (q (q (w 0x760ba821f03ba 0xb61f980c9032d 0x116037803b00e1 0xa2023c0b7000d) (w 0x14409b402987e2 0x960128108809b 0x94011c02300dd 0x6e405f83f50052)) (q (w 0x15425880010976 0x16c03740298342 0x130402380598842 0x14c02780430052) (w 0x12ec0dc84b3017e 0x68402a84b10002 0xa40ea80588053 0x12cc05f8043043a))) (q (q (w 0x12c400084bb0372 0xda014c1a100aa 0x130c1f9801102be 0xffc037805b069e) (w 0x7f40c784b7086a 0x2fc02181d50116 0x12ec0dc84b302da 0x68402a84b10002)) (q (w 0x19403740118052 0xa400882610496 0x12c400084bb017e 0x12ea008c1a100aa) (w 0x7040e184b10002 0xb9417b40118022 0x10e00184b28053 0x130410c812d003a)))) (q (q (q (w 0x7625d8011096e 0x2401380ab00dd 0x127c1f184d902a2 0xfbc001839b05ca) (w 0x3c261801d0036 0x4425484b703b6 0x425881c10976 0xe5415a40038976)) (q (w 0x12c2004c0010962 0x33a00dc001056a 0xffc02180b1023e 0x6c1cb844d091e) (w 0x4425480090982 0x12dc00180010962 0x12cc0dc80038976 0xfcc01585028013))) (q (q (w 0xfcc08380368037 0xc0de801b0006 0x5c06380288037 0xfcc129801b0962) (w 0xbca00bc4c10006 0xefc0b3829d0532 0xb9400f838906f2 0xfcc00f401b87e6)) (q (w 0xf6400b84170006 0xffc0cc8182802f 0x834260844d091e 0x240ba80110952) (w 0x7600181c3096e 0xc0e180c70045 0x5c004819f003a 0x77c0258058803b))))))))) (q (q (q (q (q (w 0x31c0e1801d0962 0x8bc00180110952 0x12dc00480170986 0x2240178290803b) (w 0x484024826d069a 0x540d9810507fa 0x10ac20581cf00ba 0x11a4233846b081e)) (q (w 0xce403a807705c2 0xfc01e80a307be 0x126c2068033038e 0x126424b83ff0566) (w 0x794165844d091e 0x4425483f50982 0x8bc1d981750006 0x12dc00480170986))) (q (q (w 0x6f40384015803a 0x5f40034017818e 0x14402b84c9003b 0xc0de8015002e) (w 0x12a41d78094802f 0x5c25884b70022 0x42c24f401f8012 0xa4a011c3f5076a)) (q (w 0x50c048807300ea 0x4d41a78033038e 0x8c26183b3045e 0xacc1ff80150006) (w 0x12c0ef818f086a 0x240ba80110952 0x130400b84b1096e 0xea404a4003803e)))) (q (q (q (w 0x6e425980110952 0x12a2004c0010976 0x7d420280110096 0x12cc0b680110952) (w 0x5600084bb0372 0x125400d825f0985 0x47c165847d09a6 0x12ec0dc84b3002a)) (q (w 0x44254800103ea 0x56c0758006802b 0x149425684f3009a 0xd0c12981f90a32) (w 0xe200bc00302f2 0x1407581d102c6 0xde40288007024e 0x23420c819506f6))) (q (q (w 0x5e40e0820101e2 0xccc077401b8006 0x4e41cb820f000e 0x5e400d84ad0a4a) (w 0xc1a180150962 0xc9c077811e802b 0x8e165819a803f 0x9e00a80110952)) (q (w 0x44254801f0045 0xff4166401f802a 0x120406f80d709c2 0x7dc00a83a50032) (w 0x12f408f80110952 0x8a00cc0350272 0x541078397023e 0x12a40fb800302f2))))) (q (q (q (q (w 0xb9417a40238022 0xd840b48317053e 0x2e42618041001a 0xc40138327001e) (w 0xa1c27d83030976 0x13240118007003e 0x12a409681f70032 0x361e380030022)) (q (w 0x6140288005000d 0x106400d819506f2 0x80407880ff011a 0x7040bc800d095a) (w 0x130a002c3c70006 0x425d800907e6 0x12b405480050962 0x425d81c30006))) (q (q (w 0x4a006c0050962 0x44c1ff803b087e 0x11f421a80c700de 0x5b4006807b097a) (w 0x12ec0e181b90966 0x14258800103ea 0x1600884a9002a 0xc25d83f50049)) (q (w 0x400284c1001b 0xe5410182b48027 0x130400984b1002b 0xa002c003000a) (w 0x242614013802a 0x36000800c8013 0x5041f981710015 0x130400483c10472)))) (q (q (q (w 0x425d81c3001a 0x5ca000c0050006 0xea41e4848f0936 0xdf4165802d0986) (w 0x7e400b80e706f6 0x70400280110952 0x12c400984c10006 0x4c01040098002)) (q (w 0x1a005c0010962 0x5041e0815700c2 0x2425d800b0986 0xc0bc820f000a) (w 0x72006c0010962 0x2e403880450326 0x704002812f02ca 0x341c680010962))) (q (q (w 0x130c0bc82b5041e 0x12c400484bb0016 0x12c2001c0030002 0x1c2005c00100da) (w 0x43405c800700ae 0x1409780db02ca 0x425884c90382 0x7c400784c30016)) (w 0x4425480090976 0x425880130982 0x306f6 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok1661476 : (runProg 5 (evenMask 217) (s1661476,get4 s1661476 0) p1661476).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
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
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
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
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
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
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  intro h28 h44 h56 h58 h59 h60 h64 h84 h106 h120
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u37 := Z1871
  have u101 := Z1872
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3931 u56 56) u120 120)
  have u67 := (R (R Z3932 u56 56) u120 120)
  have u33 := (R (R Z4095 u56 56) u120 120)
  have u97 := (R (R Z4096 u56 56) u120 120)
  have u39 := (R (R Z4124 u56 56) u120 120)
  have u103 := (R (R Z4125 u56 56) u120 120)
  have u42 := (R (R (R Z4136 u56 56) u106 106) u120 120)
  have u43 := (R u60 (R u44 (R u42 Z2226 42) 44) 60)
  have u48 := (R u60 (R u44 (R u42 Z2235 42) 44) 60)
  have u36 := (R u60 (R u44 (R u42 Z2237 42) 44) 60)
  have u12 := (R u60 (R u44 (R u42 Z2239 42) 44) 60)
  have u76 := (R (R (R Z3956 u12 12) u56 56) u120 120)
  have u100 := (R (R (R Z4110 u36 36) u56 56) u120 120)
  have u107 := (R (R (R Z4143 u43 43) u56 56) u120 120)
  have u112 := (R (R (R Z4149 u48 48) u56 56) u120 120)
  have u68 := (R u100 (R u84 (R u76 Z187 76) 84) 100)
  have good : Claims4 f s1661476 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z1531,Z3326,(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,⟨Z641,(R (R u100 (R Z1870 u68 68) 100) u108 108),Z3859,Z641⟩,⟨Z909,(R u121 Z2519 121),Z909,Z909⟩,⟨(R u121 Z1276 121),(R u121 Z2935 121),(R u121 Z1276 121),(R u121 Z1276 121)⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z1556,Z3469,(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,⟨(R u7 Z716 7),(R u121 (R u107 Z2102 107) 121),Z3886,(R u7 Z716 7)⟩,⟨(R Z1046 u5 5),Z2643,(R Z1046 u5 5),(R Z1046 u5 5)⟩,⟨(R (R Z1363 u28 28) u59 59),(R u121 Z3040 121),(R (R Z1363 u28 28) u59 59),(R (R Z1363 u28 28) u59 59)⟩⟩,⟨⟨(R u65 Z424 65),Z1591,Z3572,(R u65 Z424 65)⟩,⟨(R u112 (R u76 Z797 76) 112),Z2325,(R (R Z4163 u56 56) u120 120),(R u112 (R u76 Z797 76) 112)⟩,⟨(R u7 Z1139 7),Z2748,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u84 (R u76 Z1434 76) 84),(R u121 Z3144 121),(R u84 (R u76 Z1434 76) 84),(R u84 (R u76 Z1434 76) 84)⟩⟩,⟨⟨(R u107 (R u76 Z523 76) 107),Z1653,Z3670,(R u107 (R u76 Z523 76) 107)⟩,⟨Z884,(R (R (R Z2404 u39 39) u43 43) u48 48),Z884,Z884⟩,⟨(R u84 Z1219 84),(R Z2803 u120 120),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z1507,(R (R Z3236 u59 59) u64 64),Z1507,Z1507⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1536,Z3335,(R u1 Z43 1)⟩,⟨Z678,(R u101 Z1901 101),Z3864,Z678⟩,⟨(R u84 Z944 84),(R u121 Z2532 121),(R u84 Z944 84),(R u84 Z944 84)⟩,⟨Z1288,(R u121 Z2939 121),Z1288,Z1288⟩⟩,⟨⟨Z334,Z1560,Z3505,Z334⟩,⟨(R u71 Z745 71),(R (R u42 Z2142 42) u58 58),(R (R Z3976 u56 56) u120 120),(R u71 Z745 71)⟩,⟨Z1058,(R u60 Z2649 60),Z1058,Z1058⟩,⟨Z1378,(R u57 Z3106 57),Z1378,Z1378⟩⟩,⟨⟨(R u42 Z458 42),Z1597,Z3589,(R u42 Z458 42)⟩,⟨(R u112 Z804 112),(R u42 Z2346 42),(R u112 Z804 112),(R u112 Z804 112)⟩,⟨(R u71 Z1165 71),Z2770,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z1494,(R (R Z3179 u58 58) u64 64),Z1494,Z1494⟩⟩,⟨⟨(R u76 (R Z593 u68 68) 76),Z1658,Z3753,(R u76 (R Z593 u68 68) 76)⟩,⟨(R u84 Z894 84),(R u112 Z2418 112),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R Z1232 u120 120),Z2843,(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨Z1512,Z3261,Z1512,Z1512⟩⟩⟩,⟨⟨⟨(R Z87 u68 68),Z1543,Z3384,(R Z87 u68 68)⟩,⟨Z701,Z1931,Z3874,Z701⟩,⟨(R u84 Z950 84),Z2589,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R (R Z1314 u28 28) u58 58),(R u121 Z2945 121),(R (R Z1314 u28 28) u58 58),(R (R Z1314 u28 28) u58 58)⟩⟩,⟨⟨(R u71 Z368 71),Z1568,Z3534,(R u71 Z368 71)⟩,⟨Z772,(R (R u107 Z2220 107) u108 108),(R (R Z4030 u56 56) u120 120),Z772⟩,⟨Z1097,(R u100 (R u84 Z2683 84) 100),Z1097,Z1097⟩,⟨Z1391,(R u57 Z3117 57),Z1391,Z1391⟩⟩,⟨⟨(R u76 Z469 76),Z1605,Z3614,(R u76 Z469 76)⟩,⟨Z859,(R u112 Z2359 112),Z859,Z859⟩,⟨(R u71 Z1175 71),Z2784,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z1498,Z3205,Z1498,Z1498⟩⟩,⟨⟨(R (R u76 (R Z598 u68 68) 76) u108 108),(R u100 Z1751 100),Z3793,(R (R u76 (R Z598 u68 68) 76) u108 108)⟩,⟨(R u84 Z901 84),(R u112 Z2477 112),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u57 Z1244 57),(R u57 Z2924 57),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z1516,Z3294,Z1516,Z1516⟩⟩⟩,⟨⟨⟨Z287,Z1550,Z3425,Z287⟩,⟨(R u7 Z707 7),(R u101 Z1939 101),Z3879,(R u7 Z707 7)⟩,⟨(R u84 (R Z1020 u68 68) 84),Z2594,(R u84 (R Z1020 u68 68) 84),(R u84 (R Z1020 u68 68) 84)⟩,⟨Z1337,(R u121 Z3036 121),Z1337,Z1337⟩⟩,⟨⟨(R u1 Z398 1),Z1583,Z3566,(R u1 Z398 1)⟩,⟨(R u112 (R u76 Z791 76) 112),(R u101 Z2304 101),Z4064,(R u112 (R u76 Z791 76) 112)⟩,⟨Z1124,(R u37 Z2716 37),Z1124,Z1124⟩,⟨(R u76 Z1426 76),(R u121 Z3137 121),(R u76 Z1426 76),(R u76 Z1426 76)⟩⟩,⟨⟨(R Z491 u106 106),(R (R Z1632 u28 28) u64 64),Z3620,(R Z491 u106 106)⟩,⟨Z873,(R u112 Z2371 112),Z873,Z873⟩,⟨(R (R Z1205 u20 20) u56 56),Z2797,(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨Z1502,Z3211,Z1502,Z1502⟩⟩,⟨⟨(R Z621 u5 5),(R u100 Z1845 100),Z3830,(R Z621 u5 5)⟩,⟨(R u84 Z905 84),(R u112 (R Z2486 u108 108) 112),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u121 Z1268 121),(R u121 Z2931 121),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z1527,Z3317,Z1527,Z1527⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z1533,Z3328,(R u65 Z22 65)⟩,⟨(R Z647 u69 69),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),Z3860,(R Z647 u69 69)⟩,⟨Z917,(R u121 Z2523 121),Z917,Z917⟩,⟨(R u121 Z1277 121),(R u121 Z2936 121),(R u121 Z1277 121),(R u121 Z1277 121)⟩⟩,⟨⟨(R u71 Z320 71),Z1557,Z3488,(R u71 Z320 71)⟩,⟨(R u7 Z720 7),(R u121 (R u107 Z2106 107) 121),Z3961,(R u7 Z720 7)⟩,⟨(R Z1049 u5 5),Z2644,(R Z1049 u5 5),(R Z1049 u5 5)⟩,⟨(R (R Z1364 u28 28) u59 59),(R u121 (R u107 Z3041 107) 121),(R (R Z1364 u28 28) u59 59),(R (R Z1364 u28 28) u59 59)⟩⟩,⟨⟨Z440,Z1592,Z3574,Z440⟩,⟨(R u76 Z801 76),Z2329,(R (R Z4164 u56 56) u120 120),(R u76 Z801 76)⟩,⟨(R u7 Z1141 7),Z2753,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u84 (R u76 Z1437 76) 84),(R u121 Z3149 121),(R u84 (R u76 Z1437 76) 84),(R u84 (R u76 Z1437 76) 84)⟩⟩,⟨⟨(R u76 Z525 76),Z1654,Z3675,(R u76 Z525 76)⟩,⟨(R Z887 u20 20),(R u112 (R u107 Z2409 107) 112),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u84 Z1220 84),(R Z2805 u120 120),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z1508,Z3258,Z1508,Z1508⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z1537,Z3337,(R u65 Z68 65)⟩,⟨Z697,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),Z3866,Z697⟩,⟨(R u84 Z945 84),Z2541,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1305,(R u121 Z2941 121),Z1305,Z1305⟩⟩,⟨⟨(R u7 Z336 7),Z1562,Z3519,(R u7 Z336 7)⟩,⟨(R u71 Z748 71),(R (R u107 Z2217 107) u108 108),Z4001,(R u71 Z748 71)⟩,⟨Z1060,(R (R (R Z2670 u20 20) u36 36) u56 56),Z1060,Z1060⟩,⟨Z1388,(R u57 Z3110 57),Z1388,Z1388⟩⟩,⟨⟨(R u42 Z459 42),Z1598,Z3593,(R u42 Z459 42)⟩,⟨(R u1 Z814 1),(R u42 Z2348 42),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u71 Z1169 71),Z2771,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z1495,(R (R Z3180 u58 58) u64 64),Z1495,Z1495⟩⟩,⟨⟨(R (R u76 (R Z594 u68 68) 76) u108 108),Z1712,Z3754,(R (R u76 (R Z594 u68 68) 76) u108 108)⟩,⟨Z895,(R u107 Z2420 107),Z895,Z895⟩,⟨Z1235,Z2850,Z1235,Z1235⟩,⟨Z1513,Z3262,Z1513,Z1513⟩⟩⟩,⟨⟨⟨Z247,Z1544,Z3385,Z247⟩,⟨Z702,(R u101 Z1932 101),Z3875,Z702⟩,⟨(R u84 Z952 84),Z2590,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1331,(R u121 Z2977 121),Z1331,Z1331⟩⟩,⟨⟨(R Z386 u68 68),Z1569,Z3545,(R Z386 u68 68)⟩,⟨(R (R Z780 u12 12) u48 48),(R (R u107 Z2221 107) u108 108),(R (R Z4046 u56 56) u120 120),(R (R Z780 u12 12) u48 48)⟩,⟨Z1102,(R u100 (R u84 Z2689 84) 100),Z1102,Z1102⟩,⟨Z1392,(R u57 Z3118 57),Z1392,Z1392⟩⟩,⟨⟨(R u76 Z477 76),Z1606,Z3615,(R u76 Z477 76)⟩,⟨Z864,Z2365,Z864,Z864⟩,⟨Z1182,Z2786,Z1182,Z1182⟩,⟨Z1499,Z3206,Z1499,Z1499⟩⟩,⟨⟨Z602,(R u100 Z1754 100),Z3795,Z602⟩,⟨(R u84 Z902 84),(R u112 (R Z2482 u108 108) 112),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u57 Z1245 57),(R u57 Z2925 57),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z1518,(R u112 Z3300 112),Z1518,Z1518⟩⟩⟩,⟨⟨⟨Z290,Z1551,Z3428,Z290⟩,⟨(R u7 Z710 7),(R u101 Z1940 101),Z3880,(R u7 Z710 7)⟩,⟨(R u84 (R Z1021 u68 68) 84),Z2601,(R u84 (R Z1021 u68 68) 84),(R u84 (R Z1021 u68 68) 84)⟩,⟨Z1338,(R u121 (R u107 Z3037 107) 121),Z1338,Z1338⟩⟩,⟨⟨(R u65 Z415 65),Z1588,Z3568,(R u65 Z415 65)⟩,⟨(R u112 Z794 112),(R u101 Z2307 101),(R (R Z4075 u56 56) u120 120),(R u112 Z794 112)⟩,⟨Z1127,(R u101 Z2729 101),Z1127,Z1127⟩,⟨(R u84 (R u76 Z1428 76) 84),(R u121 Z3138 121),(R u84 (R u76 Z1428 76) 84),(R u84 (R u76 Z1428 76) 84)⟩⟩,⟨⟨Z493,Z1634,Z3661,Z493⟩,⟨Z881,Z2375,Z881,Z881⟩,⟨(R u84 Z1209 84),Z2799,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z1503,(R (R Z3232 u59 59) u64 64),Z1503,Z1503⟩⟩,⟨⟨Z628,(R (R u100 Z1865 100) u108 108),Z3833,Z628⟩,⟨(R u84 Z906 84),(R u112 (R Z2487 u108 108) 112),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u121 Z1270 121),(R u121 Z2932 121),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z1528,Z3319,Z1528,Z1528⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z1534,Z3331,(R u65 Z31 65)⟩,⟨(R Z651 u69 69),(R u101 Z1891 101),Z3861,(R Z651 u69 69)⟩,⟨Z932,(R u121 Z2525 121),Z932,Z932⟩,⟨(R u121 Z1279 121),(R u121 Z2937 121),(R u121 Z1279 121),(R u121 Z1279 121)⟩⟩,⟨⟨(R u71 Z321 71),Z1558,Z3500,(R u71 Z321 71)⟩,⟨(R u71 Z739 71),(R u44 (R u42 Z2121 42) 44),Z3964,(R u71 Z739 71)⟩,⟨Z1051,Z2645,Z1051,Z1051⟩,⟨(R (R Z1365 u28 28) u59 59),(R (R u60 (R (R (R Z3074 u28 28) u58 58) u59 59) 60) u64 64),(R (R Z1365 u28 28) u59 59),(R (R Z1365 u28 28) u59 59)⟩⟩,⟨⟨(R u42 Z450 42),Z1594,Z3575,(R u42 Z450 42)⟩,⟨(R u112 (R u76 Z802 76) 112),(R u42 Z2335 42),(R u112 (R u76 Z802 76) 112),(R u112 (R u76 Z802 76) 112)⟩,⟨(R u7 Z1145 7),Z2758,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z1469,(R u121 Z3150 121),Z1469,Z1469⟩⟩,⟨⟨(R u107 (R u76 Z526 76) 107),Z1655,Z3713,(R u107 (R u76 Z526 76) 107)⟩,⟨(R u84 Z891 84),(R u112 (R u107 Z2414 107) 112),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1222,Z2806,Z1222,Z1222⟩,⟨Z1510,Z3259,Z1510,Z1510⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z1539,Z3339,(R u65 Z69 65)⟩,⟨Z699,(R u37 Z1911 37),Z3868,Z699⟩,⟨(R u84 Z947 84),(R Z2563 u58 58),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R (R Z1310 u28 28) u58 58),(R u121 Z2942 121),(R (R Z1310 u28 28) u58 58),(R (R Z1310 u28 28) u58 58)⟩⟩,⟨⟨(R u7 Z342 7),Z1563,Z3525,(R u7 Z342 7)⟩,⟨Z758,(R (R u107 Z2218 107) u108 108),(R (R Z4013 u56 56) u120 120),Z758⟩,⟨Z1076,(R u100 Z2676 100),Z1076,Z1076⟩,⟨Z1389,(R u57 Z3111 57),Z1389,Z1389⟩⟩,⟨⟨(R u42 Z460 42),Z1600,Z3596,(R u42 Z460 42)⟩,⟨(R u1 Z821 1),Z2349,(R u1 Z821 1),(R u1 Z821 1)⟩,⟨(R u71 Z1171 71),Z2773,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z1496,(R (R Z3181 u58 58) u64 64),Z1496,Z1496⟩⟩,⟨⟨(R (R u76 (R Z596 u68 68) 76) u108 108),(R u42 Z1730 42),Z3757,(R (R u76 (R Z596 u68 68) 76) u108 108)⟩,⟨Z897,(R u107 Z2427 107),Z897,Z897⟩,⟨(R u57 Z1239 57),(R (R Z2855 u103 103) u120 120),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z1514,Z3263,Z1514,Z1514⟩⟩⟩,⟨⟨⟨Z262,Z1546,Z3386,Z262⟩,⟨Z703,(R u101 Z1933 101),Z3876,Z703⟩,⟨(R u84 (R Z1017 u68 68) 84),Z2591,(R u84 (R Z1017 u68 68) 84),(R u84 (R Z1017 u68 68) 84)⟩,⟨Z1335,(R u121 Z2979 121),Z1335,Z1335⟩⟩,⟨⟨Z387,Z1581,Z3563,Z387⟩,⟨(R u76 Z785 76),(R u37 Z2278 37),Z4050,(R u76 Z785 76)⟩,⟨Z1121,(R u37 Z2708 37),Z1121,Z1121⟩,⟨(R u84 Z1422 84),(R u121 Z3132 121),(R u84 Z1422 84),(R u84 Z1422 84)⟩⟩,⟨⟨(R u76 Z478 76),(R (R Z1628 u28 28) u64 64),Z3616,(R u76 Z478 76)⟩,⟨Z869,(R u112 Z2369 112),Z869,Z869⟩,⟨Z1184,Z2788,Z1184,Z1184⟩,⟨Z1500,Z3207,Z1500,Z1500⟩⟩,⟨⟨Z605,(R (R Z1763 u97 97) u106 106),Z3810,Z605⟩,⟨(R u84 Z903 84),(R u112 (R Z2483 u108 108) 112),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u57 Z1248 57),(R (R (R u57 Z2929 57) u58 58) u59 59),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z1519,(R u112 Z3306 112),Z1519,Z1519⟩⟩⟩,⟨⟨⟨Z291,Z1553,Z3449,Z291⟩,⟨(R u7 Z713 7),(R u112 (R u100 Z2048 100) 112),Z3881,(R u7 Z713 7)⟩,⟨(R u84 (R Z1022 u68 68) 84),Z2641,(R u84 (R Z1022 u68 68) 84),(R u84 (R Z1022 u68 68) 84)⟩,⟨Z1340,(R u121 Z3038 121),Z1340,Z1340⟩⟩,⟨⟨(R u65 Z418 65),Z1589,Z3569,(R u65 Z418 65)⟩,⟨(R u76 Z795 76),(R u101 Z2311 101),(R (R Z4154 u56 56) u120 120),(R u76 Z795 76)⟩,⟨(R u7 Z1132 7),(R u101 Z2738 101),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u84 Z1431 84),(R u121 Z3142 121),(R u84 Z1431 84),(R u84 Z1431 84)⟩⟩,⟨⟨(R (R (R Z515 u3 3) u12 12) u43 43),Z1635,Z3663,(R (R (R Z515 u3 3) u12 12) u43 43)⟩,⟨Z882,(R Z2380 u106 106),Z882,Z882⟩,⟨Z1210,(R Z2800 u120 120),Z1210,Z1210⟩,⟨Z1504,(R (R Z3233 u59 59) u64 64),Z1504,Z1504⟩⟩,⟨⟨Z631,(R (R u100 (R Z1868 u68 68) 100) u108 108),Z3854,Z631⟩,⟨Z907,(R u57 Z2490 57),Z907,Z907⟩,⟨(R u121 Z1271 121),(R u121 Z2933 121),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z1529,Z3321,Z1529,Z1529⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z1535,Z3333,(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,⟨Z652,(R u101 Z1892 101),Z3862,Z652⟩,⟨(R (R Z940 u3 3) u20 20),(R u121 Z2529 121),(R (R Z940 u3 3) u20 20),(R (R Z940 u3 3) u20 20)⟩,⟨(R u121 Z1280 121),(R u121 Z2938 121),(R u121 Z1280 121),(R u121 Z1280 121)⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z1559,Z3501,(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,⟨(R u71 Z742 71),(R u44 (R u42 Z2130 42) 44),Z3965,(R u71 Z742 71)⟩,⟨Z1054,Z2647,Z1054,Z1054⟩,⟨(R Z1367 u59 59),Z3105,(R Z1367 u59 59),(R Z1367 u59 59)⟩⟩,⟨⟨Z457,Z1595,Z3579,Z457⟩,⟨(R u112 (R u76 Z803 76) 112),Z2339,(R u112 (R u76 Z803 76) 112),(R u112 (R u76 Z803 76) 112)⟩,⟨(R u71 Z1163 71),Z2762,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z1470,Z3158,Z1470,Z1470⟩⟩,⟨⟨(R u107 (R u76 Z529 76) 107),Z1657,Z3752,(R u107 (R u76 Z529 76) 107)⟩,⟨(R u84 Z892 84),(R u112 (R u107 Z2415 107) 112),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u84 Z1225 84),Z2824,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z1511,Z3260,Z1511,Z1511⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z1540,Z3382,(R u65 Z71 65)⟩,⟨Z700,(R u37 Z1913 37),Z3873,Z700⟩,⟨(R u84 Z948 84),Z2588,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R (R Z1311 u28 28) u58 58),(R u121 Z2944 121),(R (R Z1311 u28 28) u58 58),(R (R Z1311 u28 28) u58 58)⟩⟩,⟨⟨(R u7 Z343 7),Z1566,Z3531,(R u7 Z343 7)⟩,⟨Z761,(R (R u107 Z2219 107) u108 108),Z4018,Z761⟩,⟨Z1080,(R u84 Z2677 84),Z1080,Z1080⟩,⟨Z1390,(R u57 Z3112 57),Z1390,Z1390⟩⟩,⟨⟨(R u76 Z467 76),Z1604,Z3613,(R u76 Z467 76)⟩,⟨(R u1 Z823 1),(R u112 Z2358 112),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u71 Z1172 71),(R Z2776 u56 56),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z1497,(R (R Z3184 u58 58) u64 64),Z1497,Z1497⟩⟩,⟨⟨(R (R u76 (R Z597 u68 68) 76) u108 108),(R u100 Z1750 100),Z3780,(R (R u76 (R Z597 u68 68) 76) u108 108)⟩,⟨Z899,(R u112 Z2476 112),Z899,Z899⟩,⟨(R u57 Z1242 57),(R (R Z2856 u103 103) u120 120),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z1515,(R u112 Z3293 112),Z1515,Z1515⟩⟩⟩,⟨⟨⟨Z285,Z1547,Z3390,Z285⟩,⟨Z704,(R u101 Z1936 101),Z3877,Z704⟩,⟨(R u84 (R Z1019 u68 68) 84),Z2593,(R u84 (R Z1019 u68 68) 84),(R u84 (R Z1019 u68 68) 84)⟩,⟨Z1336,(R u121 Z2981 121),Z1336,Z1336⟩⟩,⟨⟨(R u1 Z389 1),Z1582,Z3564,(R u1 Z389 1)⟩,⟨(R u76 Z790 76),(R u37 Z2285 37),(R (R Z4061 u56 56) u120 120),(R u76 Z790 76)⟩,⟨Z1123,(R u37 Z2710 37),Z1123,Z1123⟩,⟨(R u76 Z1423 76),(R u121 Z3136 121),(R u76 Z1423 76),(R u76 Z1423 76)⟩⟩,⟨⟨(R u76 Z480 76),(R (R Z1629 u28 28) u64 64),Z3619,(R u76 Z480 76)⟩,⟨Z871,(R u112 Z2370 112),Z871,Z871⟩,⟨Z1196,Z2796,Z1196,Z1196⟩,⟨Z1501,Z3209,Z1501,Z1501⟩⟩,⟨⟨Z609,(R u107 (R u100 Z1799 100) 107),Z3823,Z609⟩,⟨(R u84 Z904 84),(R u112 (R Z2484 u108 108) 112),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u121 Z1265 121),(R u121 Z2930 121),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z1520,(R (R Z3312 u120 120) u124 124),Z1520,Z1520⟩⟩⟩,⟨⟨⟨Z293,Z1554,Z3458,Z293⟩,⟨(R u7 Z714 7),(R u112 (R u100 Z2055 100) 112),Z3883,(R u7 Z714 7)⟩,⟨Z1023,Z2642,Z1023,Z1023⟩,⟨Z1341,(R u121 (R u107 Z3039 107) 121),Z1341,Z1341⟩⟩,⟨⟨(R u65 Z421 65),Z1590,Z3570,(R u65 Z421 65)⟩,⟨(R u76 Z796 76),(R u101 Z2317 101),(R (R Z4158 u56 56) u120 120),(R u76 Z796 76)⟩,⟨(R u7 Z1135 7),(R u101 Z2742 101),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u76 Z1432 76),(R u121 Z3143 121),(R u76 Z1432 76),(R u76 Z1432 76)⟩⟩,⟨⟨(R u76 Z522 76),Z1639,Z3665,(R u76 Z522 76)⟩,⟨Z883,Z2382,Z883,Z883⟩,⟨(R u84 Z1213 84),(R Z2801 u120 120),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z1506,(R (R Z3234 u59 59) u64 64),Z1506,Z1506⟩⟩,⟨⟨Z635,(R (R u100 (R Z1869 u68 68) 100) u108 108),Z3858,Z635⟩,⟨Z908,(R u121 Z2516 121),Z908,Z908⟩,⟨(R u121 Z1274 121),(R u121 Z2934 121),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z1530,Z3322,Z1530,Z1530⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p1661476 ok1661476)
