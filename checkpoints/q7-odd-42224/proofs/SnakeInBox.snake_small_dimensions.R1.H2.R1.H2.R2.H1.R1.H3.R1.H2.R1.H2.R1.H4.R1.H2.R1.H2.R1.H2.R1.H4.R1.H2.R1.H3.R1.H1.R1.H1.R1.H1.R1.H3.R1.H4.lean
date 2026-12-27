import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s2478461 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 102266124582956) (lf 548869) (lf 548869)) (lf 62126769446953) (lf 136903762043093) (lf 69826438225983)) (node (node (lf 150634838016019) (lf 16912449603) (lf 150634838016019) (lf 150634838016019)) (lf 1414164371814563866) (lf 53332690051153) (lf 3473689)) (node (node (lf 53330676293663) (lf 138555109113976) (lf 53330676293663) (lf 53330676293663)) (lf 96716463925156082222497824) (lf 128108608659657) (lf 3375445)) (node (lf 89464347826477860678582280) (lf 128657491869900) (lf 69826572574767) (lf 12482723847))) (node (node (node (lf 22541666230281) (lf 12214362166) (lf 22541666230281) (lf 22541666230281)) (lf 1548473) (lf 9150562459341049888920) (lf 17114800353)) (node (node (lf 100615985504407) (lf 14362992726) (lf 100615985504407) (lf 100615985504407)) (lf 16980091067) (lf 59930162274341) (lf 3506473)) (node (lf 1400997) (lf 55531042086981) (lf 132506789159081) (lf 3473761)) (node (lf 12550774955) (lf 909391) (lf 62129856716849) (lf 109961363914776))) (node (node (node (lf 112711552966797) (lf 12482895930) (lf 112711552966797) (lf 112711552966797)) (lf 35737953558569) (lf 53332555767885) (lf 1135043461647171776)) (node (node (lf 1270064574955216914) (lf 123159530176596) (lf 1270064574955216914) (lf 1270064574955216914)) (lf 69823350956091) (lf 13208364209916567142438) (lf 3178813)) (node (lf 1876133) (lf 117661570236615) (lf 62129722712109) (lf 3342703)) (node (lf 130303739076749) (lf 132505178546321) (lf 1024121) (lf 12886179904))) (node (node (node (lf 2214731785) (lf 117660629778496) (lf 2214731785) (lf 2214731785)) (lf 136901614297257) (lf 121510330736797) (lf 3227913)) (node (node (lf 6375596059) (lf 131956428636256) (lf 6375596059) (lf 6375596059)) (lf 106115691372719) (lf 62129454243913) (lf 3375433)) (node (lf 15503646887) (lf 8560262142083443769540) (lf 139104396091565) (lf 3219847)) (node (lf 12819226791) (lf 990910679573217476) (lf 17114816747) (lf 102265856147496)))) (node (node (node (node (lf 2483101701) (lf 13892943916) (lf 2483101701) (lf 2483101701)) (lf 91882494649641645491191824) (lf 136903762043081) (lf 1720444884026638398)) (node (node (lf 1745053) (lf 116561655005256) (lf 1745053) (lf 1745053)) (lf 1126004373065261210) (lf 1585320401457348640) (lf 3244315)) (node (lf 53330676293649) (lf 11806208975238511067168) (lf 132506789404841) (lf 3424599)) (node (lf 8560118009301034123428) (lf 7315529805) (lf 110620845065368920025317422) (lf 15033171975))) (node (node (node (lf 79791760605864921497911300) (lf 116560447045686) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 1499191) (lf 6241869851) (lf 16980582641)) (node (node (lf 117658348617879) (lf 15302516836) (lf 117658348617879) (lf 117658348617879)) (lf 12953559197) (lf 130307766132933) (lf 3522861)) (node (lf 1859755) (lf 125907840344261) (lf 7449976939) (lf 3391845)) (node (lf 15772115115) (lf 1958095) (lf 13577312605488242360368) (lf 117657945423896))) (node (node (node (lf 647199) (lf 123157785346106) (lf 647199) (lf 647199)) (lf 66524279136297) (lf 123709890978005) (lf 3252619)) (node (node (lf 119857371906203) (lf 136353669906516) (lf 119857371906203) (lf 119857371906203)) (lf 69823350956079) (lf 127008828350631) (lf 3350935)) (node (lf 15369347237) (lf 44535120437257) (lf 68727060930605) (lf 3457393)) (node (lf 8707709974640019669132) (lf 14430150867) (lf 1024085) (lf 1695900))) (node (node (node (lf 82209907429036952849055752) (lf 131954281152576) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 16711688377) (lf 53332690034775) (lf 3244303)) (node (node (lf 10805829783) (lf 126459138850916) (lf 10805829783) (lf 10805829783)) (lf 140200551866543) (lf 57731273269289) (lf 3490121)) (node (lf 26940786663461) (lf 8560262142083443753096) (lf 130307497500845) (lf 3359103)) (node (lf 26941189365801) (lf 188022327394326) (lf 16846119099) (lf 11274936360)))) (node (node (node (node (lf 73735) (lf 125355869110316) (lf 73735) (lf 73735)) (lf 97318390276241) (lf 136903762026697) (lf 17114718399)) (node (node (lf 30238247673875) (lf 126457259802696) (lf 30238247673875) (lf 30238247673875)) (lf 68723839311931) (lf 8302034753247350751392) (lf 3178785)) (node (lf 123705863954589) (lf 12953526433) (lf 136905372803301) (lf 3195229)) (node (lf 8560118009301034107016) (lf 15906513101) (lf 140203907735783) (lf 16912449543))) (node (node (node (lf 109961364504713) (lf 126456051843126) (lf 109961364504713) (lf 109961364504713)) (lf 1396146674501730326) (lf 16846151899) (lf 16980517057)) (node (node (lf 1261038683667218440) (lf 16107823216) (lf 1261038683667218440) (lf 1261038683667218440)) (lf 16980091053) (lf 1062975421309026468) (lf 3408183)) (node (lf 55528357437477) (lf 125358017413317) (lf 16040960235) (lf 3506535)) (node (lf 33538393350157) (lf 62128917192781) (lf 16175177905) (lf 131951596797976))) (node (node (node (lf 1433745) (lf 136351925076026) (lf 1433745) (lf 1433745)) (lf 66524816023577) (lf 121510733455517) (lf 3350935)) (node (node (lf 10805813389) (lf 125358687682646) (lf 10805813389) (lf 10805813389)) (lf 69823216705591) (lf 1044962122311188646) (lf 3473729)) (node (lf 56628540153895) (lf 12101532530700077006856) (lf 132507057873069) (lf 3252619)) (node (lf 7449468971) (lf 1744981) (lf 16712016089) (lf 15302099044))) (node (node (node (lf 14026940557) (lf 13422362691) (lf 14026940557) (lf 14026940557)) (lf 136902151184553) (lf 69825498701855) (lf 3457297)) (node (node (lf 12819095707) (lf 139653278580836) (lf 12819095707) (lf 12819095707)) (lf 7084410014100092207262) (lf 66527500738601) (lf 3244363)) (node (lf 57727649128487) (lf 876611) (lf 9298240007368015970476) (lf 3473791)) (node (lf 62125695688745) (lf 122609976631495) (lf 16980599005) (lf 123156577386536)))) (node (node (node (node (lf 1122313) (lf 138550008840236) (lf 1122313) (lf 1122313)) (lf 7084346957107568115856) (lf 136904298930329) (lf 17114833137)) (node (node (lf 47832447000599) (lf 139651399532616) (lf 47832447000599) (lf 47832447000599)) (lf 12953559227) (lf 15772475619) (lf 3260711)) (node (lf 8265006124671624773776) (lf 46734412161093) (lf 136904835899561) (lf 3342687)) (node (lf 58827831894059) (lf 15906480269) (lf 8855513644349823500462) (lf 100065759117336))) (node (node (node (lf 42334217707533) (lf 139650191573046) (lf 42334217707533) (lf 42334217707533)) (lf 101167352037526) (lf 9224371956933029675162) (lf 16711950529)) (node (node (lf 14563877015) (lf 16913129596) (lf 14563877015) (lf 14563877015)) (lf 1564735) (lf 57731273252903) (lf 3522871)) (node (lf 1384613) (lf 98530627489893313900199942) (lf 16040943787) (lf 3211631)) (node (lf 90673421238059478307651620) (lf 62127843385361) (lf 2056419) (lf 11275567144))) (node (node (node (lf 1695919) (lf 109964048269376) (lf 1695919) (lf 1695919)) (lf 12416639129) (lf 139103322218701) (lf 3482023)) (node (node (lf 1302559) (lf 138552827412566) (lf 1302559) (lf 1302559)) (lf 69823216672799) (lf 62129454243941) (lf 3178821)) (node (lf 12282306727) (lf 128107668906183) (lf 139104396091621) (lf 3473785)) (node (lf 12819243183) (lf 121510330785989) (lf 17114833147) (lf 16912711804))) (node (node (node (lf 11879587985) (lf 15301640259) (lf 11879587985) (lf 11879587985)) (lf 1531963) (lf 140202699612375) (lf 3277079)) (node (node (lf 14966841503) (lf 139653412798566) (lf 14966841503) (lf 14966841503)) (lf 9371810785588483047582) (lf 62129453998121) (lf 3440973)) (node (lf 57727112224777) (lf 1925325) (lf 69826572574827) (lf 1277959)) (node (lf 35737416605713) (lf 999917878962077846) (lf 16980353213) (lf 136350717116456))))) (node (node (node (node (node (lf 548883) (lf 105564659515436) (lf 548883) (lf 548883)) (lf 62125695639569) (lf 119311441764505) (lf 210015244632158)) (node (node (lf 1286297) (lf 17046683715) (lf 1286297) (lf 1286297)) (lf 105016045559979) (lf 53332690051105) (lf 3490073)) (node (node (lf 35736342700049) (lf 139654620758136) (lf 35736342700049) (lf 35736342700049)) (lf 11806208975238779568176) (lf 128108608659625) (lf 3391829)) (node (lf 89464347826477860678565896) (lf 1679437) (lf 69826438324327) (lf 12885426183))) (node (node (node (lf 40133852274697) (lf 109963377180726) (lf 40133852274697) (lf 40133852274697)) (lf 1515685) (lf 9150593986187708924056) (lf 17114800321)) (node (node (lf 118209782161559) (lf 15033172047) (lf 118209782161559) (lf 118209782161559)) (lf 103916399599773) (lf 13134568226422339960868) (lf 3522857)) (node (lf 1859749) (lf 46734412128261) (lf 136904835670185) (lf 3490145)) (node (lf 15772000427) (lf 1712335) (lf 13577312605488510992464) (lf 10201194520))) (node (node (node (lf 112161729937549) (lf 13893058618) (lf 112161729937549) (lf 112161729937549)) (lf 35737953558553) (lf 68725987057749) (lf 3187075)) (node (node (lf 102815008792731) (lf 125358553464916) (lf 102815008792731) (lf 102815008792731)) (lf 35738356211759) (lf 128108608643271) (lf 3195197)) (node (lf 11611218085) (lf 126457663258823) (lf 68727060930661) (lf 3375473)) (node (lf 6936768500368374268044) (lf 8855446076609906966728) (lf 991333) (lf 1278019))) (node (node (node (lf 3288473609) (lf 123158187999296) (lf 3288473609) (lf 3288473609)) (lf 136901614297241) (lf 139103053717661) (lf 3178765)) (node (node (lf 4228112407) (lf 136354475212896) (lf 4228112407) (lf 4228112407)) (lf 105015911309487) (lf 62129454243881) (lf 3408201)) (node (lf 127005875364007) (lf 7969930299079227113608) (lf 132507057627309) (lf 3391869)) (node (lf 16040452263) (lf 1761367) (lf 17114816731) (lf 105564391079976)))) (node (node (node (node (lf 4630585349) (lf 116559775957036) (lf 4630585349) (lf 4630585349)) (lf 97318524526761) (lf 136903762043033) (lf 17114816751)) (node (node (lf 14228357272) (lf 117661166649416) (lf 14228357272) (lf 14228357272)) (lf 1126003273486385306) (lf 12986944728738600452128) (lf 3277083)) (node (lf 10625612834976808763408) (lf 11806208974138999439392) (lf 136904835915977) (lf 3490135)) (node (lf 8560081976655523119240) (lf 7315497029) (lf 110621361578709332567638062) (lf 15301640199))) (node (node (node (lf 92919001391241) (lf 117659958689846) (lf 92919001391241) (lf 92919001391241)) (lf 34638307581975) (lf 6376087579) (lf 16980582625)) (node (node (lf 1253401) (lf 15435874383) (lf 1253401) (lf 1253401)) (lf 16980123837) (lf 1062977070778040516) (lf 3178801)) (node (lf 124256223805604) (lf 125908377215173) (lf 7315742763) (lf 3359079)) (node (lf 1053944579064430763) (lf 1712209) (lf 13577312604388730732592) (lf 123155503644696))) (node (node (node (lf 647215) (lf 125356808634426) (lf 647215) (lf 647215)) (lf 66524279136281) (lf 139103322218715) (lf 3285391)) (node (node (lf 119859250970779) (lf 138552693194836) (lf 119859250970779) (lf 119859250970779)) (lf 69823350956063) (lf 131407143297191) (lf 3375425)) (node (lf 1368103) (lf 12101532530700077023300) (lf 62129722466349) (lf 3482023)) (node (lf 8707709976289488437388) (lf 14698586323) (lf 827477) (lf 14228357204))) (node (node (node (lf 9731940489) (lf 136352327729216) (lf 9731940489) (lf 9731940489)) (lf 12416524441) (lf 69825498701915) (lf 3260687)) (node (node (lf 12819112095) (lf 131956697071716) (lf 12819112095) (lf 12819112095)) (lf 140200551866527) (lf 66528037642341) (lf 3539273)) (node (lf 22542605918217) (lf 647245) (lf 139104127393965) (lf 3383707)) (node (lf 35737416622125) (lf 1540282755446259734) (lf 2072701) (lf 13892911144)))) (node (node (node (node (lf 188423) (lf 126455380754476) (lf 188423) (lf 188423)) (lf 132503030833321) (lf 119311307448473) (lf 17114587327)) (node (node (lf 47830433718291) (lf 131954818023496) (lf 47830433718291) (lf 47830433718291)) (lf 68723839311917) (lf 15504023779) (lf 3309861)) (node (lf 88521223381137) (lf 565315) (lf 132506789388489) (lf 3211615)) (node (lf 1400875) (lf 14832738501) (lf 132507192058031) (lf 10470227992))) (node (node (node (lf 109962438312073) (lf 131953610063926) (lf 109962438312073) (lf 109962438312073)) (lf 11437260579666835849238) (lf 14967070875) (lf 16980385985)) (node (node (lf 10330428900450345598984) (lf 16643981391) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 16980091037) (lf 1062977070777794724) (lf 3424567)) (node (lf 55528088969221) (lf 125358554284229) (lf 15906726115) (lf 3539303)) (node (lf 59927477755949) (lf 53331750395921) (lf 16175145169) (lf 136349643374616))) (node (node (node (lf 1695889) (lf 138550948364346) (lf 1695889) (lf 1695889)) (lf 66524279021593) (lf 139103053766813) (lf 3416479)) (node (node (lf 12684894365) (lf 126458199326806) (lf 12684894365) (lf 12684894365)) (lf 69823216705583) (lf 1071984270166769830) (lf 3506497)) (node (lf 56628540203047) (lf 119310502125765) (lf 139104127639781) (lf 3375481)) (node (lf 7449468967) (lf 186923151433796) (lf 16712016057) (lf 15436316774))) (node (node (node (lf 10805715081) (lf 14227767363) (lf 10805715081) (lf 10805715081)) (lf 136902151184537) (lf 105784551419033653416149022) (lf 3490065)) (node (node (lf 14966579355) (lf 131956831289446) (lf 14966579355) (lf 14966579355)) (lf 9371810785588751548590) (lf 57731139051561) (lf 3260747)) (node (lf 57728185999399) (lf 12175328519692063703106) (lf 9298226494919463764140) (lf 3506559)) (node (lf 62126769446959) (lf 999917878962176198) (lf 16980598973) (lf 125355600674856)))) (node (node (node (node (lf 22541666164741) (lf 139649520484396) (lf 22541666164741) (lf 22541666164741)) (lf 8855301943827497320616) (lf 136903761928345) (lf 17114833121)) (node (node (lf 47832446984211) (lf 14227767375) (lf 47832446984211) (lf 47832446984211)) (lf 139101174472891) (lf 1892579) (lf 3375401)) (node (lf 8265006124671624741008) (lf 55530505183301) (lf 128108474212521) (lf 3375457)) (node (lf 1342130966160048171) (lf 663631) (lf 9372026984762365821102) (lf 102264782405656))) (node (node (node (lf 42334217674757) (lf 105565599039546) (lf 42334217674757) (lf 42334217674757)) (lf 855785096552431766) (lf 1810525) (lf 16175079617)) (node (node (lf 119307280507017) (lf 17046683727) (lf 119307280507017) (lf 119307280507017)) (lf 35738356244535) (lf 1612349146718330950) (lf 3359035)) (node (lf 15369314469) (lf 98531217785703672605851654) (lf 15772442795) (lf 3260783)) (node (lf 90673421184014633310388236) (lf 62128917192721) (lf 2056403) (lf 11544002604))) (node (node (node (lf 113261375897744) (lf 12885549120) (lf 113261375897744) (lf 113261375897744)) (lf 16711622839) (lf 123709890863261) (lf 3547567)) (node (node (lf 4228128799) (lf 139652339056726) (lf 4228128799) (lf 4228128799)) (lf 106115691405495) (lf 66527500755045) (lf 3211591)) (node (lf 15503532199) (lf 119310502125705) (lf 132507057823949) (lf 3506553)) (node (lf 16040468655) (lf 14295916741) (lf 16980599019) (lf 17046929534))) (node (node (node (lf 14027071633) (lf 15435874371) (lf 14027071633) (lf 14027071633)) (lf 1414164371881812010) (lf 8265145767599913156766) (lf 3375385)) (node (node (lf 1318945) (lf 136355548954736) (lf 1318945) (lf 1318945)) (lf 1581121) (lf 66527500509225) (lf 3457357)) (node (lf 89462576903014139050622984) (lf 1794255) (lf 62129856929839) (lf 11274616839)) (node (lf 62126769446957) (lf 999917328870719638) (lf 139104127525053) (lf 138549740404776))))) (node (node (node (node (node (lf 1161964988953313284) (lf 109962706092076) (lf 1161964988953313284) (lf 1161964988953313284)) (lf 62126769446929) (lf 123709622509769) (lf 210015244632126)) (node (node (lf 14295474329) (lf 13422420040) (lf 14295474329) (lf 14295474329)) (lf 855787295844155546) (lf 53332689952801) (lf 3522841)) (node (node (lf 53328528744465) (lf 139654889193596) (lf 53328528744465) (lf 53328528744465)) (lf 11806208975238779568160) (lf 136905372803303) (lf 3359063)) (node (lf 128105521225897) (lf 5436448837) (lf 69826438324271) (lf 14227767303))) (node (node (node (lf 40134926016521) (lf 12214460470) (lf 40134926016521) (lf 40134926016521)) (lf 1548453) (lf 1794139) (lf 17114734785)) (node (node (lf 118209782210711) (lf 15034081376) (lf 118209782210711) (lf 118209782210711)) (lf 139100906021021) (lf 130307766132963) (lf 3309867)) (node (lf 1400999) (lf 97926681115943859833552900) (lf 8855486620552901755048) (lf 3514795)) (node (lf 12550791339) (lf 1695943) (lf 13577312605488510992432) (lf 13892780056))) (node (node (node (lf 112161730035853) (lf 116560715481146) (lf 112161730035853) (lf 112161730035853)) (lf 66524816023607) (lf 68725987057741) (lf 3195139)) (node (node (lf 120409073885339) (lf 126458065109076) (lf 120409073885339) (lf 120409073885339)) (lf 35738356211743) (lf 128108608643239) (lf 3244349)) (node (lf 125905692598437) (lf 126458200178887) (lf 62129722662957) (lf 3408241)) (node (lf 8707709976289488486564) (lf 8265082710607389065360) (lf 991317) (lf 13423050824))) (node (node (node (lf 5435957257) (lf 125357211287616) (lf 5435957257) (lf 5435957257)) (lf 12953526441) (lf 139103053652125) (lf 3162383)) (node (node (lf 6375596055) (lf 138553498501216) (lf 6375596055) (lf 6375596055)) (lf 105015911309471) (lf 66527500755017) (lf 3424585)) (node (lf 1035927981531660455) (lf 8560262138234951729288) (lf 139104127590605) (lf 3416479)) (node (lf 16040583343) (lf 188022797295686) (lf 17114816699) (lf 11274838056)))) (node (node (node (node (lf 4630814725) (lf 117659287601196) (lf 4630814725) (lf 4630814725)) (lf 132503030849709) (lf 123709622493385) (lf 17114816703)) (node (node (lf 1237015) (lf 123158724870216) (lf 1237015) (lf 1237015)) (lf 1548349) (lf 1585320401457250336) (lf 3326235)) (node (lf 10625756967207516225552) (lf 12953575609) (lf 136904835915945) (lf 3539287)) (node (lf 8560118005452542083208) (lf 100344827939109294114897932) (lf 110621361574202983892762670) (lf 16107044871))) (node (node (node (lf 110512261243017) (lf 123157516910646) (lf 110512261243017) (lf 110512261243017)) (lf 1396149973103861798) (lf 14832853147) (lf 16980582593)) (node (node (lf 18143619768329) (lf 15436734566) (lf 18143619768329) (lf 18143619768329)) (lf 139101174472877) (lf 1062977070778040484) (lf 3309873)) (node (lf 1351717) (lf 125908377247941) (lf 7449960491) (lf 3424615)) (node (lf 1417261) (lf 53331750395977) (lf 16175194349) (lf 125354526933016))) (node (node (node (lf 9961593105864873607174) (lf 126456320278586) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 35737953443865) (lf 123709890977949) (lf 3293443)) (node (node (lf 10805813403) (lf 139652204838996) (lf 10805813403) (lf 10805813403)) (lf 34638576148527) (lf 1071984270166999238) (lf 3408193)) (node (lf 30239724216359) (lf 12101532526851584983048) (lf 132507057873125) (lf 3506545)) (node (lf 3288719399) (lf 14698602707) (lf 2039929) (lf 14362574934))) (node (node (node (lf 10805715085) (lf 138551351017536) (lf 10805715085) (lf 10805715085)) (lf 16711622825) (lf 69825498701911) (lf 3293455)) (node (node (lf 14966595743) (lf 136354743648356) (lf 14966595743) (lf 14966595743)) (lf 140200551833775) (lf 62129454227529) (lf 3162443)) (node (lf 57727112241189) (lf 745551) (lf 9298240007368016167116) (lf 3408255)) (node (lf 62125695688749) (lf 119311441748167) (lf 1711436585126035516) (lf 116559507521576)))) (node (node (node (node (lf 319495) (lf 131952938975276) (lf 319495) (lf 319495)) (lf 132503030833297) (lf 136903762026649) (lf 1148555359906676926)) (node (node (lf 30238650343447) (lf 136352864600136) (lf 30238650343447) (lf 30238650343447)) (lf 1423205656064114732) (lf 15772459235) (lf 3211559)) (node (lf 123705863938193) (lf 581699) (lf 132506789388457) (lf 3277151)) (node (lf 32438747504683) (lf 15906480325) (lf 140203773485287) (lf 92369177608216))) (node (node (node (lf 1155085) (lf 136351656640566) (lf 1155085) (lf 1155085)) (lf 104465954168998) (lf 14698569883) (lf 16712081633)) (node (node (lf 1261038684137005064) (lf 16644694136) (lf 1261038684137005064) (lf 1261038684137005064)) (lf 139100905906333) (lf 1892455) (lf 3473719)) (node (lf 1315106069726666756) (lf 1630279) (lf 15906726059) (lf 3441003)) (node (lf 59927477723173) (lf 62128917192777) (lf 16175145137) (lf 138548666662936))) (node (node (node (lf 1433759) (lf 139650460008506) (lf 1433759) (lf 1433759)) (lf 12953526455) (lf 123709890928845) (lf 3424517)) (node (node (lf 14832345229) (lf 131955757547606) (lf 14832345229) (lf 14832345229)) (lf 69823216705567) (lf 1071983720075411622) (lf 3522881)) (node (lf 10847144907794660253702) (lf 128106595147973) (lf 130307900350637) (lf 3424633)) (node (lf 11879702699) (lf 119311307530437) (lf 16711884985) (lf 16107405424))) (node (node (node (lf 11879456905) (lf 14362001475) (lf 11879456905) (lf 11879456905)) (lf 136901614182553) (lf 105785658223678075989245982) (lf 3358995)) (node (node (lf 12819095703) (lf 136354877866086) (lf 12819095703) (lf 12819095703)) (lf 9371810785588751548574) (lf 66528037642313) (lf 3342667)) (node (lf 57727112241161) (lf 1695949) (lf 1957999) (lf 3539327)) (node (lf 35737416605737) (lf 999917878962176150) (lf 16980484317) (lf 126455112319016)))) (node (node (node (node (lf 40133852209157) (lf 102266795671606) (lf 40133852209157) (lf 40133852209157)) (lf 8855301943827497320592) (lf 8265118743802991411352) (lf 17114833089)) (node (node (lf 84023517438318590189256710) (lf 14228774996) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 12685107373) (lf 1925347) (lf 3424553)) (node (lf 8265006124671490523280) (lf 55531042054213) (lf 136905372803273) (lf 3408225)) (node (lf 11745468587) (lf 647239) (lf 9372026984762097385646) (lf 105563317338136))) (node (node (node (lf 1207006482650996740) (lf 12482797626) (lf 1207006482650996740) (lf 1207006482650996740)) (lf 104465886920854) (lf 53332555817045) (lf 1144052859925168320)) (node (node (lf 7969822190145161576584) (lf 17047347326) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 35738356244527) (lf 1612349146718330918) (lf 3391803)) (node (lf 1417381) (lf 98531217821735768159698950) (lf 9224444023324234498218) (lf 3285391)) (node (lf 90673421238059478307651596) (lf 101553901283135817486237712) (lf 1859795) (lf 12215091254))) (node (node (node (lf 1187857) (lf 13893107776) (lf 1187857) (lf 1187857)) (lf 106115288719529) (lf 139103322218653) (lf 3383707)) (node (node (lf 6375612447) (lf 125359358771296) (lf 6375612447) (lf 6375612447)) (lf 106115691405487) (lf 57731273498665) (lf 3227975)) (node (lf 100617059377319) (lf 128106595147913) (lf 132507057823917) (lf 3539321)) (node (lf 12819226795) (lf 14564368581) (lf 16980599003) (lf 94569274638376))) (node (node (node (lf 7674638256168252833928) (lf 16107044931) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1414164371881811994) (lf 9371954918371161129118) (lf 3408153)) (node (node (lf 35736342749209) (lf 138554572243056) (lf 35736342749209) (lf 35736342749209)) (lf 35738356260897) (lf 132506789404901) (lf 3178833)) (node (lf 89464347826477860678582308) (lf 1925327) (lf 69826572574823) (lf 11543085063)) (node (lf 62125695672337) (lf 123709622509781) (lf 1139548160517701820) (lf 139649252048936))))) (node (node (node (node (node (lf 872488965) (lf 11543371820) (lf 872488965) (lf 872488965)) (lf 91882494582086001678942224) (lf 136904298930391) (lf 210015244501054)) (node (node (lf 1745049) (lf 13893173320) (lf 1745049) (lf 1745049)) (lf 1126004373065261226) (lf 1585320401457348688) (lf 3195163)) (node (lf 53330676293657) (lf 11806208975238779502624) (lf 132506789404873) (lf 3408215)) (node (lf 6789194545579406164104) (lf 6241787981) (lf 69826438291503) (lf 14362001415))) (node (node (node (lf 40134926082057) (lf 13893025846) (lf 40134926082057) (lf 40134926082057)) (lf 12617973924) (lf 6376104027) (lf 17114603713)) (node (node (lf 100066162573463) (lf 15301640271) (lf 100066162573463) (lf 100066162573463)) (lf 12953559213) (lf 130307497681093) (lf 3391789)) (node (lf 1859751) (lf 117111747322053) (lf 1925227) (lf 3539297)) (node (lf 129205167055019) (lf 1827023) (lf 13577312605488510795824) (lf 116558433779736))) (node (node (node (lf 647185) (lf 117660227125306) (lf 647185) (lf 647185)) (lf 31339772715033) (lf 12839492372788973043788) (lf 3227907)) (node (node (lf 120409073901723) (lf 131955623329876) (lf 120409073901723) (lf 120409073901723)) (lf 69823350956087) (lf 128108608413863) (lf 3277117)) (node (lf 15369314469) (lf 1646665) (lf 68727060930637) (lf 3441009)) (node (lf 8707709976289488486540) (lf 8855446076609906966672) (lf 1024101) (lf 1278031))) (node (node (node (lf 5436219409) (lf 126456722931776) (lf 5436219409) (lf 5436219409)) (lf 12953526425) (lf 1826911) (lf 3211535)) (node (node (lf 86441664369572614550798358) (lf 139653010145376) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 140200551866551) (lf 66527500754985) (lf 3457353)) (node (lf 1384489) (lf 8560262142083443769480) (lf 139104127590573) (lf 3473789)) (node (lf 1450033) (lf 188022797295638) (lf 16846250171) (lf 109962437656616)))) (node (node (node (node (lf 9592613182895642705925) (lf 123156845821996) (lf 9592613182895642705925) (lf 9592613182895642705925)) (lf 132503030849705) (lf 136904298930389) (lf 17114718431)) (node (node (lf 17044108140563) (lf 125357748158536) (lf 17044108140563) (lf 17044108140563)) (lf 35738222026797) (lf 1585320401323032608) (lf 3522847)) (node (lf 88521357631641) (lf 12953526449) (lf 128108608430249) (lf 3178845)) (node (lf 8560118009301034123400) (lf 14027432133) (lf 132507192090855) (lf 16643981319))) (node (node (node (lf 92369178460297) (lf 125356540198966) (lf 92369178460297) (lf 92369178460297)) (lf 1396149973103861782) (lf 14967070931) (lf 16980517089)) (node (node (lf 1261038684137005078) (lf 16107044943) (lf 1261038684137005078) (lf 1261038684137005078)) (lf 12684992669) (lf 1044961022799544484) (lf 3359031)) (node (lf 24741763391493) (lf 116561924391109) (lf 1630363545496281130) (lf 3457383)) (node (lf 33538393350181) (lf 62127843418185) (lf 16175177937) (lf 126454038577176))) (node (node (node (lf 1302673) (lf 131953878499386) (lf 1302673) (lf 1302673)) (lf 66524816023593) (lf 139103053766869) (lf 3326211)) (node (node (lf 14832345243) (lf 123159664394326) (lf 14832345243) (lf 14832345243)) (lf 34638576148511) (lf 1071984270166999206) (lf 3440961)) (node (lf 56628003282983) (lf 12101532530700077023240) (lf 139104396091627) (lf 3539313)) (node (lf 7449485359) (lf 119861130461395) (lf 206716307046456) (lf 15033663584))) (node (node (node (lf 11879456909) (lf 139650862661696) (lf 11879456909) (lf 11879456909)) (lf 16711622809) (lf 53332690001951) (lf 3326223)) (node (node (lf 10671579287) (lf 138553766936676) (lf 10671579287) (lf 10671579287)) (lf 140200551833759) (lf 62129454227497) (lf 3195211)) (node (lf 26940786663433) (lf 876623) (lf 8855504637150434525356) (lf 3441023)) (node (lf 35737416622121) (lf 119311441649815) (lf 16980599021) (lf 117659019165736)))) (node (node (node (node (lf 581639) (lf 136350985551916) (lf 581639) (lf 581639)) (lf 132503030800529) (lf 136904298930377) (lf 17114833145)) (node (node (lf 47830836387863) (lf 138551887888456) (lf 47830836387863) (lf 47830836387863)) (lf 1423205656265465900) (lf 1876195) (lf 3227943)) (node (lf 8265006124671624773784) (lf 1613893) (lf 136904835899593) (lf 3318163)) (node (lf 58827831877675) (lf 13758931085) (lf 140203773452463) (lf 94568200896536))) (node (node (node (lf 24740152582149) (lf 138550679928886) (lf 24740152582149) (lf 24740152582149)) (lf 104465954168982) (lf 16846119067) (lf 16712081601)) (node (node (lf 12416393367) (lf 16912449615) (lf 12416393367) (lf 12416393367)) (lf 9298023808194401632412) (lf 61029942616103) (lf 3506487)) (node (lf 11611218085) (lf 56630687899719) (lf 16040943843) (lf 3162479)) (node (lf 59926403915789) (lf 53331750363153) (lf 8892402629997261095088) (lf 139648178307096))) (node (node (node (lf 1695903) (lf 12885450816) (lf 1695903) (lf 1695903)) (lf 12416639145) (lf 139103322218709) (lf 3449251)) (node (node (lf 8117414157133615939724) (lf 136353804124246) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 69823216672815) (lf 1908841) (lf 3547567)) (node (lf 10847144912193109417990) (lf 119311039013063) (lf 139104127639725) (lf 3449251)) (node (lf 11879702695) (lf 14564368595) (lf 136904768684216) (lf 16644276344))) (node (node (node (lf 14026940553) (lf 15033172035) (lf 14026940553) (lf 14026940553)) (lf 9150449853405433495704) (lf 123710025195735) (lf 3211543)) (node (node (lf 14966579351) (lf 138553901154406) (lf 14966579351) (lf 14966579351)) (lf 9371810785588751483038) (lf 66528037642281) (lf 3391821)) (node (lf 26940786647049) (lf 1794253) (lf 62129856929895) (lf 10200743943)) (node (lf 62125695672361) (lf 972895731106496662) (lf 16980484285) (lf 131952670539816)))) (node (node (node (node (lf 40134925950981) (lf 105565330604086) (lf 40134925950981) (lf 40134925950981)) (lf 8855301943827497287824) (lf 9150593986187843240088) (lf 17114800369)) (node (node (lf 84023517546408279781031942) (lf 14362001487) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 12685107357) (lf 1876069) (lf 3457321)) (node (lf 1368229) (lf 46734143692805) (lf 136905372803241) (lf 3440993)) (node (lf 102816082665643) (lf 778319) (lf 1974385) (lf 10201096216))) (node (node (node (lf 95118293082253) (lf 109963645616186) (lf 95118293082253) (lf 95118293082253)) (lf 1515577) (lf 68725987057755) (lf 1144050660901912768)) (node (node (lf 1269787) (lf 117661971955796) (lf 1269787) (lf 1269787)) (lf 35738356244511) (lf 1612345848116068390) (lf 3522875)) (node (lf 15369347237) (lf 127008023060679) (lf 1941613) (lf 3309935)) (node (lf 90673421238059478307602444) (lf 132505178579145) (lf 16779067602) (lf 12483526714))) (node (node (node (lf 1140957193) (lf 116561118134336) (lf 1140957193) (lf 1140957193)) (lf 101717107875993) (lf 139103053717709) (lf 3178761)) (node (node (lf 2080595991) (lf 126458870415456) (lf 2080595991) (lf 2080595991)) (lf 106115691405471) (lf 66528037642343) (lf 3342663)) (node (lf 127005875314855) (lf 119310502109321) (lf 139104396091597) (lf 3187075)) (node (lf 16040452267) (lf 14832804037) (lf 16980598971) (lf 100066832859176))) (node (node (node (lf 1812127763) (lf 16643981379) (lf 1812127763) (lf 1812127763)) (lf 11584834534455803985946) (lf 1843297) (lf 3424537)) (node (node (lf 53328528793625) (lf 139654083887216) (lf 53328528793625) (lf 53328528793625)) (lf 35738356228145) (lf 136904835916005) (lf 3211601)) (node (lf 89464347826474012186542088) (lf 1925339) (lf 62129856897071) (lf 12214255623)) (node (lf 35737416572945) (lf 119311441764553) (lf 2089087) (lf 100067101294636))))))
set_option maxRecDepth 524288 in
private def p2478461 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xba4175805a938321942ac8868937f052c09549bd85a221ba4ddc1a1051526e6163885485bf0b7416f49b788da181a4d7c289051603ac4d749b58f72020c3ca497981121e9a245c5db0bba0e02214c42b0852122a395c9790e5526ce0ae805a936306840e249af83ba016a4d6c13b031926ae24984aa935305244d3c5670959269609e899c9347124c25749a18ab212b24cfc15f03192676158822693370cfc1fb4999923e0c2a4cbc32b095d26560ac823885bf0b7c02d499383b203ac02d4991891e195e32b871e931f247c184498d8cee1a1e3b086868d4f1d94353498b810e217a4c4c5170bad261e30d8862930b2304466862111911a6639e86989307258c18149818ed20c1a4bfc60312fb245c38d497b892e12ba4bcc76b0e8525de16886068d5f1abc3b5867a92eb15fc2bb8973809a0dcc33387610ddd25c611a823901ea02a21eac5bd07aa12ba4b7c6d30e471c94391495d84de256e20a85d6925f0f241fb41c7838e225c2e4892e922b169430183d9922e1d0a0e3c3d9038e245442c893185561ca248ac1c70282245444c8617112a24c43d082510c36223408386191126071c1ec895b09ae173c3aa86570d9e089c14682b1061607ec402495b892e257248ac915112a1714497491587b2071c4ad89310f4218a4315896f1126223428c81070fce093448a496f838e05041ec81c712b624c43d0862b111a041c3148893044e257414682b109262014448896b83f625962be830712c71da4302495b858220fc4a7c2a10e5125162368958922b13fc28c88910fce15f4100860506121da64a287688dab1b544b186068e5b1d5c39646b98cb61ae2394c141044d071e1ec888f0b86172c44a88890c52185c315862d112622644468859038e16ec1e4895b0e52245248bc76b0ed11ca6445846d0156041c4ac88230e520ae41608237107e02a415080ef05111ca64ac88230c0e1da43b7865d0cae1b2c38483e7011a08e44b287e70402194e1268308838f223c2e58889010e071c3d044c3929e18120e3c88f0b86225431688590c56223430b88990b9622241ec81070986071c41182c70486194c32e86cb060a0a344b3465384860b1c3578917045e100404c888a838f130c44785c3112a18b442c862b111a041c30b88990c52224c2e5888907b2131c4b3828d056220140fd83070d961b3432e86530ed21ca430286070afa11b4448888b0802071a4b3c139044d25960a5815f112215f425e860512bf1cb43ab876e898f0ae4262c1590469130e44785c3112a18b442c862b111a041c30b88990c52224c3f38201049a130c1858309051a0ae4160883f0bbe0a1c09485be8987223c2e188950c5a2164315888d0c2e22642e5888907b21b2c32e87050ed2130c200888b08da181c1f382b9058e023411b882289871b3432987290d9619743b4888f0b86225431688590fce093430b88990c520f642eb8525122e208c0e3860705720b0411a883f098a128e2ef85be838f0f642e188950bae256c315888d0c2e226431488930c5a172c444888708ce11b444583f507e6029426384c3046a16fc2f985db0bba177c2f785f1044e0e0417b83e1025a0e5c0ec81dd062e071c25185451009245e3b486af058e08bc303808d0132119c1fa888a87b308fc1ec888f0b86172c44a88890c52185c315862d0baa09bc136825b1126226444688590f421f9c4118201058e041c4af830887b3221c1ec88950b8a222448b896712d625924b6c7570ea925ae1ec88950b8a222423187c492d31cac25e49618926140c26743d987b2208c11f86290c2e18ac31685d304de09b44498899111a21643d087e7058e041c100896092cf0f64411823f0ab2159c4498805125a22242e288950c2e18ac31685d304de09b444c888d10b21e843f382c7020e07ec4b0c309128a25824a4c9290ea524ae07780a687b3221c12d88950b8a22241ec89178b72176c2ee85ef07020cb411184b087b3096c44a85c51112221c4a483d9092a245c4b243d98b8a22242df814109620f6449585fc92cb08842fe49498b8a22242a984971291258e32d877492c31abc3b4822d0c0a052c0a885751122124c267495f8d9619743578769045e181c046809908ce222c1e483f492bb12b42fb822692b7135c44385c70b96225c44486290c2e18ac31688931132223442c84ef09b21f9c448826d0bae105420087a111160d0423689551046256612182c70132181c11789578ede1ace3ab86b292ab057c11a84d109a612640f2859a92a7096c2eb495187ba175a4a7c3e7129b1dbc4a5c7570e11252644385c1112e15941c08947879616fa4a2c76b0d95250e1e483f29283013401486650ebe197a49fc099015d24f60a584bc8cdf1b7c328c04d0ca219ba49dc55d029212b249cc5c9111124de0e58121038d24d636687638eca1d8a499c7a11263020c3e2492f911224b604487c492570acc3e249298ed61caa493c22d124b1b2c491c76b0d5d2486182891f8eaa24763ab86ce9237001402686450ec2199a324c0050c8f192432349198cb61b5248bc44f08be0e02381c7650e05245604387a0922700141b986470ea21bc2327c0050ca2193a488c6af045d1aae02682070cca1d7c3554111822a044402d490f82a212f2486c09907d1054e0a9857f0979242e19583e09213214440b88fb051e0aec483c1fb0605) (q (ReplayFast.packedGroup 6 0x1cec531474993b608b439ec08d0296278a39dc14d04591cde2ca84cc8e6b1fa43f2891a8e5f194438c472583421bbc1c047178bd210e2388c4950b7d1c2e17385e5050d10b621685e905151bee15189c28d9307945544345874a0d121a0c3a506810d0e1d28342867b0e7419e433b873a0cea19cc39d06710cf618a833c86770c5419d4339862a0ce2346c6c90d19013638b804c800b1c5c00246f98e7a1cea34bc7510d2d1b763a886dc8def1d844e346458ec21912374c7610e211b0e3b086c28cab1d7c32a46d78ebe1cda073c6d701cd1a8e36b86a28d531b5c354400f8eae003a372c7570dc919a63b286688d7b1d9435e46658e4a1992373c7250e151a3e39286e88cdb1d2c33640698e9601a233ac74b0e9119ce3a5872e8ce31d2c37340818ed60202297c7350a5d0e3637c838c8cdb1bec1c646698dee0e32073c68f01cd020633a808080d319c403446658ce601a2026c66d00991956332804c8c9b19a4026400f8caa003a002c64d00092aa630885310b5a166a4aac25712a9028612f80a0946713e45194a638026298a518c4f914610dce1d08372932313d44c849e587522792219c5e908652506008894093c710244f14157802a055a0aac01502a9162e1d0858a877b0e6c1de4589874216222c6c3a10b1911d61cf847488e70e7c239432586260c92014c01100510cf600b833c8677005c19d4339802e0ce204fc013013d0276009809c95470b9c55143c587460f121e3c3a3078d0f0e1d183c28b330ea42cc447d874e11f22cdc3a90b3516761d4859c88f70e9c23d49f9819e27e24efc3a713bd2a9e19f84cc954b02641f3466b8cd60132551c5e50c292a8605f80d68c8b19140024a9f863a0d3254ec4f109ee23aa54dc1a303892a6623386148d7f1b5c35f46bb8ed61aea4c9c0791325085624b812a841b0854106805a8e73068414346ef8bce0a1a323c1a302550bd606080050c8e1a22179c2f500aa0bca1b9c3730b121bbc3b08738952f0fd42de84ce952b029411b4a938aba12ca348c6910099042e026810b0d2319943af86909523052c1164a8f867e0fe2335c73d0cd526ce424885508da211a4b4c76b12d1028611b8235014226ca546c5750c092a2e54584fb09ca1fd2545c7e709ce2242177c2ed05de016a544c7050ea52a1e1da85aa950b124c2664a838a2612aa540c08d08ce0fd253fc1a1025511a623483e48eab1d543ab874694fb023419a83e88cc31d443304709893616fa32bc4890cae1c2253dc3f707f20f3423e46f58dea0dca53cca5b124a0c1253bc26d0bad29d62eb851d0c7929ce12d823694e302cc506830a94df14fc2fe4a6d876e0d3a535c5390b6d0d6e1fa835b07f526461da85cf13221d52534c71f091d299e12182bb060229964928a5a86cf0d9c269801914bd298e04a80911235298601383b506a1297e0a5818094bb05644b84a5b813208ba33fc7570cfd1a1605a865b8cb61a1252cc1fb04a22662333c6670099295e2ec8a4b14ab2334488c0890fb5197632e80991221294e36786b314091a7e02081c88cb3196434f4a5182be08d24ccc9990b9d292e2ec8a4b149f172c4784a4b8bb2292c44c88bd091616e42b283290956145c50c4a4b8bb2172c47885f3149608fc3944a4b8be6176445e848b0b9623c42b285df10aa1714481862d0c5221bc47f8a4d0292051c40d87fd03ea292a526c5b9095a174c1134a4b89f204b40a4881b051e1ca412d826f10721edc15d8027060624740c1469d8eae1a72524c14704ca089a523c3970961291627e84ac948725bc2474a418c56239a51fc1830612247648e869c947b0ed40838351061228ee48e86e494730ed424746f18de20dca51bc7b7146b020c3ed4a33820e28c6100824d004e060c05a8a2f8d3e1d2c3404a2d85661f6a515c41b0bad28a608380ae944f0c741e94a25862e0f4a511c0270169288628184ac943f15942564a1d865a12c250dc12f030528662e289028de70a3c181464b86e6192c3794a178082072a166c14d059a08b250ac5bb064e0ffc1f04a1381de032a508c5cf015e1d6c341c7250d05283e11c8235011a0ae40578301141b247433f4a0b89f20ed41a74a09814608e2503c493067e140426849e38a16278a502c1510459280e28181889403004c00a823093ff0f6c19749fd89ba05440be49fb89fe133a142c287050a17a407780c88e0b1dac38249f9885a03224fac299044d27c62e187d1028227d42e287cb0b861f444f887d306561f1427285ce93ef021c3c949f58b861f444fa8497096127d64f887d30b861f442e087d90ab21f5426f85ce93e3170c3e881410b861f4424989f10b9d27ce249832b0a0212ba4f8c5c50f96170c3e885c10fb2135c25784ad065615643e284f50fa927be23b83cd07e527b604387ca93d70b1c181420f841e016a376c4950955190e32186ed06e527a62be846d0c11279e10283bb0b5510ce14484330c292796298859b03ca077c14349e3867e266c2de84d0823b15f4271890e822f045c027811c93c3018c030830893bf03cc219847c93bb231c31788c093b70b4411749c39386016c4ecc0c305ca0a224e1c19f1385275e04187b893ab0cac25549d38afa168a4e8c5b90bf9273e19f83fa939b1e9c4e5c0890f25272624b84ac938f1bbc1b949c5853a0a224e1c2e3050d0bae147885285d3) (ReplayFast.packedGroup 6 0x804566409b8b7a133200fc3670f4e0ebc31487b10402185c3db862b0f561e943d187770f3e0aec15a89c70452007c35889230d661af438186cb0ede0c243028607021204042ba85810afa15e4233846d08d6120c32887af0dea1ea41c1809b06d22b6404e4369817e24ac14083f907ea2b840c984c90b76155c29e409d8706035c01f83d3005e0f1c18b831906d21e8204dc6290f62185c3db86050afa1ebc2ba89a50936174c267401f8c521ec410086170f6e18ac3d587a30eee1e7c15d81ad140a276c11687af011a052c0a68adb0eea1dcc3b889190d7e1a3c373867506120424080804d0cd6194432686a50cf21b7c04e809b08da19241f2833b09f20ed400f831f06a1027604687a9013a278c03f87a1050213e41da819b0a5616aa56dc6170f6e18ac3d586050c0e15d4233846d15b61ea21b3c9c706ce0ebe2ea89a486cf18a430b862b05760ad40d683af14b60d9c45083a7074a22f41fc8ad5811a276a1d7c2bb0d621ad435b89230d661af433886830dce1b2c3b78ad5075e239c51988fe875f0aec302860707420ebc083847108d60c240ff81ef04021e34575c04d0cd61a943458ae505022ba6296819a95cb030404880ae875f0e8415d878910ee238410085810afa15e418480fd0206013433586510d4a1c5436f8add08e61bd404c83e90676009c27c8319075e0d4256ec42b03360a0256ac8c11466231a1b3c6290c2e18ac15d8a5b140a2b5446688db11ce23e447f8a4b020e08042fe83090a7e159c36786d111e219fc34e867509de169451185ab0aea22641d5833f0a160d9a56ac2bb140a296c314862b13b608b4500808d012a052c0a68ad515ba2b94083830903fe08040b8816f155622bc43e88d511e62aec4f1889315cf02d418f86810ce20d32572c2bb045a05340a589db012a02345008a0514b621dc45188cf11be23844f18201111a0c2401384f915bf040c3a5866b15560c7c38a834d0dc21b8c48b87030c0e0f4c213847295bb18a436586cf0da2245c33f86e50cea1814303857508ce2b74083846b15be17f42dc85bb07ea234c51184cf0a16222a56fc3a10a7e155c2b5856715be08042bc8ae110ea234427785ab13ce2b8e1d8897295c30fd41e6838095bf235447988eb13c60fe44498335004e13cc54f4add8c56233c46f8adb87ea16f42678ad98ba6269256ac8c1118e22fc46281070402278c18488890d961b3c01389170dca181c5058467066a0fe2562ca6506111d263df87930c52185c31582bb138e1f3c3ed87d5020e080418486cb0d9e248c33f8a5b140a276c1168a230f9a1f4c046814b13c61f12384c7490e120dd4029805706f6010c15980cb01ad1c264e3870910021e6c56282c7159f185c42a4ac583ea18ac30b862910922154427810715991c264e382bb0e121e5c56786f28e131c244e382b3057618ac30b862915621b2c36786d112461aec48b867f14b62b5456286f9100a203c56bc10714452b5646d88e70812041c51188988df30aec39d8a0514b6276c50086050c0e024404a86f895a31b3c33f8a228e13271c3848ad095a704b41134ad18f2e1e6c0fa828f05760c0c567c6cb1246245c31587ab0c2e1edc4ed8607158e0394236846b131b01fc060898d01391c264e3862b0c2e18a438488011092215442781f5020e0b1c566c3090d961b3c49189290cfe04744268a230e7a20fa565c4cd159316f41f9473d94b608b4117873d108d1c2615982bb15621b2c36786d112461aec48b867f0e122b1447388bb1106041c55f4ac58576281452d89db140208b43028607011a024404a814b029a1be440689e310251be61d081f5051e2b1c13d80bf0856065c06b80c1006a1a2c34386f90cd61c4c2c48021020601a41dd84728e130aec55886d10cea1b2c49182b3158a1c24525881b11ce226447f85fd03ea0ed427c853f0b552ac6379880f102a28ce083820106111c2615d89db14b608b4046814b0e12203455888ce8e131c242dc85bb0bb617741fa846708fa181c02a877503562464095812d0de628ca384c2b30bfa14fc38485bd159214d42a9812b025a2b2c2e58810959707d41478ac7060602fc36680d70d4e00d40df470987ee1c241a14ac98b7a0f341c0839901ae02fc0658055035604ac0968ac7146720144078a3310292b1e0fa828f060609f435e86cc958b202c4608ab1851e2ac2561c92314091bce0fa86f292c70c0c2ba89628e9308a43a4474b85a2091c3a589da9583102444b4abf816a02bc00d80210e952af60138a0a957705345314ab1820e1d42344c68901811d263a48ab0957318b43158862956f008400d89230e952ad62e5886495632ac43eb4ab381621abc4ed4ab18f822abe31687d8955b1adc37383e894d319fc53441e9804e1a6c370834f06a20c541ce831f14c605340f4818095570e74337833c8e931ef44e189c70e912aa60fd85aa938f0904121879493871eec3b5c28f0f7d1d263b587bb0f7e1f5c3c987b90fb207d415d83030d96248c52d8a050f9a1f4c30b87490fb51dae3dd87bf0fae1e4c3dc87c50fb207d414782bb004e0c0c36586cf12461a7450287d30c521f5427c8183025a04c43e8876589fe124c3b0c4af095a1d7e1ca832e8ea31d4415d8801107e07d4013830b0eaf283405a4751860a1b2c36789230cfe02bc05a801b004e008443888850e97))) (q (q (ReplayFast.packedGroup 6 0x16ac2d4853f0aea12ac2668317071b0cd41a5433b85661e4a14bc4090073142c2eb401f8afa1812007c01f0072232c3da800f10a507a632686dd0675066e372874682f3054425f4037888201a2007c90110da09a41238623120a0b4431b88fd0df218e447288b711021e440bc819b14b628144ed822d11b223dc04680910296278c44b84f9076a07a448b86070c0a11ac2bc800f006e152c03441e9848e19ec01d81e8833707dc45b88810f221ad435b86b30cea1a0c3b7803b0c0e1814236857911b201a42a583b10b56135c27c8ac10bad05e6436863911ca188c48282d10c6e23f412388b70f2220640bc8a5b140a276c11688d911ee02340a589e3112e009c26484f9076a0d4437086e30ce2245c38186eb0c0e120c1e94179848e0b4437c86b70d661a0c3b7803b0c0e11c432a804d0d821a9414b87488073007c01c883b0c5a214204ec50b099d00e600f809d10d600e4168861d12050386026866b0d4a1a2c0cd80c1050100e646487b310d618cc471861d120618c447d82470556192c01c853f0a8a15042a585fd11da16ec0708923122e296c50289db045a181c46b88f5011a052c2338a0708460fd2070c2470cf61b8401d82470df222cc3c7887f00d2181c3ba86b914b628144ed822d0e96235c47a80950296006c5558a0714162252034c46b08e225ca01dc021020a02d201cc2470df222cc3c7887f01c2248c48b86070c0a11ac2bc800f848e276c04880370e9604bc007403783ee008408283bb016a1a040348039006e244a007c24713b602543a5865100361bd41d8844100760c8c007838c81c31d0c33d81f7048e1be4459887f0dbe04bc07081050e96298c3598ab30ede05e430384850b551b7e34d82470df2172c47686df0eea1ae452d8a05045a235c47a814b140e225442bc02709f2060a36fc7430d3619ec12388b310fe181c302846d0aea15f446b88f509261b7c0c185ab0036121407046df89ae13e4266833f1129192e43588170c961f5c15585fd0bba176c4d2830f044622d4362ca170701192e40b856706cf172c47640e1848e02d4057802114c5027600f80e101390206048808081c3192c07041b78c5a185c43740e181c2091c3168ab90c2e18a43c1880310d221bc0fb86f90d8a1b7c52d8a0513b608b44308867011a052c4f18859004e13e41da83670dd6196433a8069030606dc2d546eb8d02288a36fc6b70d661a0c3b78a230c0e181442c846708da15d42be886110ce102419f850b15951b1612386f903ee216c42b878301fe041432886c514b628144ed822d0e9621845558867011a02b40a5812f13c6216427c8a0b03061a8c37546c583ee216c42b86b50d6619d43b786070c0a11ac23684850aea15f42bc886110ce1bd42a585ab09ae13e4277885910ca0cfc54240e181c2192e3168617137903860d682b10c5a217c3168ab90c2e18a443788690d8a1b7c12386f910b6215c3c187c101c2296c50289db045a2184433808d0296278c42c8027076a0d9c1018a230cf61a0435d806904fa00d45504367804e091c4ed809515560d9a070c6b10d6e1acc32586bd0d061dbc345827d0c0e03842158ae48dbf091c37c885b0f0603fc082866b009a194434586a50dbe1d2452d8a0513b608b4430833d10ce023404880ad0296278c42c8a0b0dc21aec48b827d0c0e10ac06047498d621acc35e876f04f62ba430246c5848e18b430b886f0c5221a437c8ab910b61e0c3a48297048e1be442d88570f061b1436386dd0c96296c50289db045a218419e8867011a02440a5864913c6006c42c8367816a0d9c505464b8d6e1acc391876f0c0e1814238846b0af219ac32583bb0882123a3a4c0ff020a0a5c36186668df305342c0822d12ae181204ec62d0f39007e00f88510f6624044e3809d102e1f5c15d86f30d9e19fc36589170d76248c36888b310fe0acc37c89030c36238c08382bb08e728a455b80b4813b007c480822905f609dc4d2401f938e007c429809d103211cc3da47198b9623ba239c2bb0de61b2c4918a5b122e1d244728621120a276c56386070122025421580c108e61a3438c474985761bcc36589230d9e19fc08388b711022afa04dc3f907ee183c04d409d813a232a384c027040213e451e44c9862e0c7447784ff0292268a1e3c75706110ebe302828103a214b4026873f0b1102763ec82af013a17541b4c13d044d02760d682bb0f6a22dc44089c7013a0da448286210c3e239447e810704020c24367867f157d0da615d8a0511ee296c46c88b711021e444ed822d011a052c0a689e3112e0da4472863511fa080427c83af15a20c221d7c027012a0aec56f4369857608b40a589db011a17fc17d847f020e18f4282836906121b2c48b86050c0e15d42338a9686d3009c15d822d029a276c04a8a0514b607fc0b8874b15562b9a1b3c6710d01027615d87b512461b2c04e89050c42187c4728a3311f90276359876f12461b2c35b86e70d6a19c435886bd05761ed445b88810f2218143038467013a239431a849111fa0eac10085810afa15e418480fd0206013433586510d4a1c5436f8add08e61bd404c83e90676009c27c831906a10276359876f0576181c30289230d961adc34186b10d7a1ed445b8791020e11c4235830903fe07bc575401f938e1c243a4801f0f3618ac30b8629109221544278107058e) (ReplayFast.packedGroup 6 0x135c3d9824d04021b3c372869d0cfe167c45a88c916120d8c2fe85b90bb2177452584b10702268c18b832911ea2254013834d030202c419a814b011a08f426a81e50b350d8e26b86d10cea1b3c33f82010f66093445a853f0bde159425284a90b5616fc1c083ab079a10bc586850111ea0d144d189030c36238c20f810706c6006405a4b0d8f6622542108ae70922238a584c5db0aa617f2327cb0b11921ecc582812f025a0934100828f16061b4433a86cf0cfe1b3435388b511661e3c43f8b0911ea138c4d189031496186c2fe88e30a7e15942a989e7145216ac2d28381076215fc2bb84250dea1944047864e961322d424984af095a0e5429f85ef0aa616fc1c084350116035c0b080350256064c0de4b05849a08041478b030d9e1a7442b88951612140447a89a314961f5c1598b050bf92c265848b0b85661f5a584c24d04022c0c367869d10ae225445a8b050bfa16e42ed85dd09560ca41c04b0584022c0c36686a7051e22d429f85ef0aca154c0df8381160a2c1e24b85be960b00d421a80d70fad2c0e147824d0de60c2c16081071206186c4714aff916a0ac40a485670bfa16e42ed85dd09620e041cb81c90396075410f804f0196035c045441d801e107441487a715fe2112580c2b30f952bfe12d862d0c56185c314885f11822334463824d020e0b0410083090d961b3c48b867f0d3a2bcc00f88bf118a0a5c4448643804e13e456f41b9837e06e401e81970c86198a57ec85d0701258e4b183f695f71b2c48b860895f30b24165864c95ef1c0c5134af5804e1f12325c2ab0c952bce16089b695db172c3e84adf8302052c11c808d01612ac629885988dbf041c3e746a1904e0e02341c24d0402041c5738308883b003c36f862d0c56185c314841d109e20cc43488ff11c2096c160868311aa26dc3ba89190d411a0e43488ff05821a0c449825b15b6172c47546a1849a1a8248ec2b30fa91a0e470810704b6093451186830da61a864d28ab0883b185c315862d001e1b7c20e881d1076212435088471366247456f884a923b08042778acd020e096c1268acb025a2bac046823704720ae40a58309123a05f2575ca2915d30f9c572c7050cf52b7e5788acd85661efa560c70307a51a86316883b0c562124083825b049a080430b88550d422134271857d158220fc56d85cb10952b061da85a90e9e196c51146a190762124083825b049a080414b883f15ce2bcc184441d8c5a003c20e881f0c5a1a8455a4963814a11f41f946a18c5a0504565864b85661f0220ec6df049a080430b862b1582192c12d841d15ca2b34350812d159626742fb896314fb145c4e446a18402096c12686170c5629f415c82c114e608d447388f9011a052c27186a094fb185c3158adf15da1b2c271891711be234c4db88f8883b0804325825b049a185c315841d025a2b2c4ce85f70cb2258e574810715d61b2c36789170cfe28a404682370572258c4db88f10262206a4b1c8d10262203232cc49309fe12b220ec2010c96096c12686170c56107432c82b9058229cc11a88e711e202340a584ef0d4305f4350868314511966100825b0c2e18ac32c89630a16093456f86cb0d9e1c1448b869d15ee29f457a88f094fb26dc30288dd0aea13bc0be814b047229f42694af791a22bd6277817d15df052c4b849638c2e18ac445888d15de226220ec25b0c5613fc20e896315e70ae40b0823492c7096c30b84ff0bae093457882b30fb6124c14685f709560d4c4b184cc95e305045654aef858211b436a8ade883b10744a9464b8c96096c5728acd08122b6c2eb8aef025a1b845654aef89ae185c57682c1149d2bb612d824d0402185c3158adf0d961b3c48b867f0d3a05f40a58239011a2bb400f8a2911cd2bb651488de95cb185c32c812d15960acc57282c10fb52b9630b862b15be1b2c573891711ce007c46f4adb8a2e10242eb4acd8c2e224444c857d058218143b48ade8c970804315864b159a04b4574810715d62b9c56d8ae495d70934185828d15952ba609688dd04b604c44ce880e95cf1b3c33f8ad7849a2b5a572c12d111e096c098899d10092b36325824d0402185c315862d0cb22b3426b85d30a16223444c810705820c24367867f0d3a05f40a5823915c302345144acd95b62b3232cc24d0402185c315802709f2060c35086590d061b4456f82c115ae239a56fc24d0c5218ac5588add84b6269256dc25b052d2b361268201111a2264447825b020e0b0427785d706121b3c34e817d029608e411a80a507de0bdc0f284d29597096c1134ac782922672560c24d0402185c315882d1072041c16083090d961b3c48b867f003e288c4188823158226dc4154ac18a1618a430b8ab3157f172c4174ab7899a13440f1859a95670cfc2498a07099a078c2cd8531023e12b2550c603152f25341f24a3d887a110437a4a338a7e15d42d249a385821d261818769003d1bae1db83ad00d11b7e3cc825b0f3618b431586170f3a1eac3db82c10dbe1ea423686070ee61b9c1f3808d0472047c11386e18566022a36fc62d0c52185c31586df0f3a1ec410087b70f56096c2be84e3003e1dc433a85a90b4a0ed43d084090bae145c3d68545134a1e5a36fc7af0c961b062e587ac8d4b15e437b464b84b613fc2eb84c989920fbc0b08238899313fc249816109a1120e24986710cea)) (q (ReplayFast.packedGroup 6 0x2d25adc2d1045a296c0a58a0711b12d663248a1b8036286a5abc0c104f92aee1168abb045d2d56081864c96a71b7419c84be8307144c1974133803604cc0c14037800a00dc5a8c5c511952d3e15487d882af055c0c04b31859e08ba530c8b9070100de0028b31006e1e9a1cbc6e90aca0afe2e188c2806f094c422803709ae13c427d84e709ee230c44488c5118e27742ac8493142618c430c885f119a0b0408382bf051a0c14365891715e6181445f83298aea2a9a15fcb090bfa17743744037960200da02ac107060900de42282bf119a094c5a885fd0bb617743748037118e2774318885f0b9e0b04083875d12322cdc184880b0f96079c50b8223134900de2fe85db0bba1ba4129884500aa202c1cb885f0c6623042e185cf11861d6c3478329028200da194c317065229844444397919a094c5a740558bfa176c2ee86e90b72015442f85c3118605242588227072e0c3c0e540558b3e0bec3e586e9113a010406b80cb00aa013c10f86c496a30afc4668253113621cc3c2853f0b86230c58485670ab2159440588c70dd207dc2128b4f10be18cc46085cf0ea61d6448b867505a60b543524b4f966e2d0e59386ce8dd322741c042bf84a6226c44e87850bb2187430d861910be230446382011686041c15f85cf051e263c3ad875910160ae415e87230cea17f429f856b0aae279c2d585a50cce0ec42ba86e90c2a119c2448447084a0e025a4cb4d16912d2e2b0856b16952d362ac8565169722c41c04b4991d622a42af8380965315845944b47902a15644084b458faa15643e84b4389ee094c1008b41820e266259fc1f70402200a59ec255044d2cee01081030169122e3d2848a8d4b16ac35283bb0ccd1b1609e86c4967305f400481808af7191432486670af61bc215fc24f057e04044c74b3785821bca59ac43d09112cce009801101652cc62e28004965f187431988e6930f261c4374b2d87360e842d44387870e0e141e94b2b85620acc3dd4b298ace23aa4c7c4f70402263c2e74b2792da173a592c39b073e1232591c01b001a060a343c8bb0c3a216a33bc07f013e19dc34380c0964328141d74ab38a022aca58fc8a30c5e22ba58ec1ef057a0c0a58dcb1b10de18644344b1b8c3a18c447f4b178ace17f2348c1ff02060c22072c0fd01ca02ba332c1050cc90436348810c93a30e841cf86028ccb008410183bb0cc90b5623882d48d4b16ac2d283b10d490b4e16985810c0900de4e884b0800b00143f087ed0ff61fe401b8b170fbd2c663f58380962f1e54316862b0c2e18a43f187f10ffa1fdc4e381070f721a64159828f0fba29345074b158aea133a526c1490ace29342fe4aeb93b62b9e3578a28958f02642368aea8d330aec18286cb12461aec48b89db045a09f400786070c0a024404a81d3085603040aa86990d1500de01b86938c521fda264c2b30f7100de3f6879504b61f943bd87e90fc218b431586170fc61fc43fe8b13020e0b0434987ef15ce1f9c1da85cb0fe62b1c2eb84c9006d2b1e16084ff0fea003c3ba8919060e07ec56387dc806f1fd4270800f0afa1dd43b9877112321afc3918675060e09ec246848f006e168a264c25b099100de10281f30a5600da589c25b051e2bfe4d287dc95cf1fbc56d8a0f8b961fca349c25b15e611b43b986e707ce023411c87b905660d8e08f8aca86af0b04303400f8582007a002c00f06c620dc3da88531202001447e863710da096c1268b0f06ae225c30f8635120a2394160841d820e2b4418243578a3a18d42eb88e50c3e1024083890511b20b0457987690609001641b8853000a232a10dc201049a041c573830a826b009c56f40058f6a107448286230c4221b4472824d04022c3c083830b0d961b343678ae70d761a9c33f869d112e2c4c12d88ef15b6236428b85d70c422394311886d020e2c3c100824d117222dc4408791141e28a405a803b0296023404b80930032006c53982b905da1844177821b04f6001432486930c9a065409a421b90da08042cf817d09c623dc24984cd06ae0d4c25784ab029214fc40c821b15fd2c4e4368201161e0934083830b0d9e1a7412d84ef141e052c0be812d02622b2c588c819055e1f6220ec41d03ee080440c886d054e190e09e8aca883b17fc12d859f0f6a1074436863d049a0b04587830313461b3c47b867f0d3a00e432188968073105c01c4b0f851a0a3c565813d103110762e588ef0fb20aa45784363801e10741b14b0d8afa180a582c48d0b421822581c08d015d12162d484850c110b5616a860695070ca4541408f811e02ba57fc1bf006a01f21b1c83506c621ac15582551229284e1948501095524562f782268c9f138c2be89148bdf23240a0836686c720d442888b511661e3c3d988c910fe09341b188fb0c5e186447189030582284c40b81f516061b2c36789170d3a2bcc46b87d705662bfc2dc85bb0bb617742f7838107062c1447681310c9e23d426e86050c0e060c2c18587004201a2327c1610c9e135c2838183004e2252582cb0509fa144c1a1842312c52c160a084ac95ff17f42ac8366942715843eb82b10bfa176c45a85dd0702269402080d70446284c065869f01e2049411e4363906a23241b183668c9f2a3426744a580aa013c10f441f87b216921b1c2010b3e1ecc17d885111922bfc40b828f16062c14096864f1616) (ReplayFast.packedGroup 6 0xacc32581fb0f7530f611f8be9044e0aa40454b4f847e18b45a74c398a4608fc61c8c3d186730cc1134c3d8b3e08fc437824303f620e440d8acb056230ee2eb84170c7930e629181e7047e062430b862317d22ea442f8c378b9221b25d4c24302b22ea261ac5c9106d30ce15487da9863217c617c0890f8130b62e4885e969f2d3c1134ba9906e1724414473188da15f46158ba90e6130ae26c84bc985302243de4c2781de02a25f0c4cf06b2135203ac18900ea06321f7c15f17c20fbc11c40bb8a1a175c0af823901760fbc24d84d08177057c11c850d0bae25c405d8139133d30963e483808ea30cdc2368750978722d45e1455f916a157c2a783809847177c2f48a60984307740f0812a96c7178c5b14a478732291a60fc551153530761da8486933f097c4cf4c1b89fa26aa5c3c4fd170d3066232855f0bf9285e1098a16864b002c1924c178802175a60ac4d917ed304e1368ba098232fe43864c0f8b0625ca574c76900a911be07f846f15d202ca48dc14d12352ab604c8aac981b0cfc04d4c0b92321c32604c3c9014d2ff60a88bfd003d301e35c8a5a980b041c4db80b30cb61dd2601c60712fa1222600c3c917ff10040534bfd92ae08ca5fdc08d07e92fe632d80b0883f107c3024bf7803e15f420f4bf58a162f625f9c51717b12fc648b801e97df14642eb4bed8a1a175a5f5c4ff0bad257e2be895e8e0f1d8c3834a6994d202d25f4c52317cf10442eb4be58b0215e44b94be3941a02ca4e9c3b509c2274a5f0c50d09a52f7e30881e505ed2f7620485230bad257e00f895f09812f6e0838201049a0c2a5ecc26f14550fae303894d07d52f5e288897a97ab0a4c1814bd382c208f25e7c32f0aca0e4c5e6c5fd0b7212b21fbc497095e12b42b2832e814f0fdc1f980f7014d2f062d08604952b25bc2464a7b87f229ec07c8a9495cb050c4ce44c3846a08e415c808d09852b8e24983790aa6198e19784aa807b1954331803c959b0ed42464a3186122edc2d349b3859207cc184485187920f82427c6670d860a52340c6810f35211e24c85be90830eec571483f80aa1b2c38283e6907b25bc1844781876a13e42d44653820e194a3a8c4bb0e7b1cc437383e48d6f090410082c714a627aa1ebcbd3179e0f5c5e64601849a18021ebc3d70ba6172c39e884a87af0f5c3cd808707ae1e6c35b8851108a17242e58853109609bc39ec141159a089a35bc5c50d03021c42243d797a62f3c3a8884f07ae1f843c086b70c5a20ec315861710922154083883d0c0220fc4a9873d103918060838201004e0ed427c80b50d0219fc33a86cf0e3e16a41848601091920f63158849020e02ac1eb87e10baa1004204808b107e0acc5698a308f030f5c3f0824d17811ade4238751109e0f5c3f08781107a210435b881d0c2e2154315862d109226cc41d8107040226e457286030eea246432d8309016a2cec164801b17592b962ba857d16f221324dcc3e715ca02ba35bc617108e026442a89b90d6e08bc1638bc18c5a20ea4dcc6e70c562f023a8c751137218a442949b98b92171c422884b07ba125c0a084ae8ea30f5c3f08bd512a6207431486350c6e214c424883b0b92171c0838845109626e40448b9713861d424dcc9b910a2175c31488530b8e088c4258497132d2f5611f85d69373170c2e2884b108a125c0a089968e7b0f5c3f0861713721cf21ebc3d717a721442e28bcc97a30aac524495984ae29721ebc3d70a32212c2e58bcc87af09b42eb8bd11096172c422826d010e04e45ea85c710a6089c155883b0f3610041eb840f108e2f4c42a89b312b2297440e4bd5824e175c0c4818d082201d40184bd184da2f425e9c5d90b7d25464a884b297a3051c1138acd179f214c2e48bcd908a02243df4bcb922e26da5d3c337174d2f265028925924a0c22337c4e3040215f43374acf8dce1cc239ec201049a0c243658923122e1cf4426801f159d1cf6285873d12a620725e3c6710e412f16126820110ad2f0e2a9856507012ab619b8aac9783211c4d98aa4977f14544d04ba185222e825dec52314ed2eee1838bb98b562ede33a86d0928710044a1421784da2eda107c217041d2ede0a1829d044d19be0a882c70cdd2ed653982390572052c337c309097a19cc368414f897a12ec0a7866f06712ece0f185989763096411c4baf835204aa5d6c0970126246a4fec13113fa2b0c34d4bab8d6e2ea637383e6974f13a40a882410e6712fc39986b914092e9630183d90b452e8e33f871e97430a34149836910012e7e1578642973b11b43014b9b848e2e425ccc149055e2b2a549c14915252e5e24b893a8a5709f403f827b04fa14ac060868d0de92e5628b841712a52ab6556823092ff25fc243419b87360e74596819b069d2e4e123824d103d25d62d585a507760ec44ba4b9185a22e3e4db8b8d92ae296a5c5c2d1171328144ab801e970f124c49d4b85866a0d3a5c1c89311aa281c4794b31812a2cc25c0c7790f8625ca5bfc1f516fb041c1854b7b8a0e2de624d8161099d2dde2e0800496eb0b441404b738b0a18125b8c1ff02060c2a5b7c2af0fb52db615482a70f752dae06f827c96d30e6c1cf8486940328043bf4b6189261404256478b914e21e43c58972800b001401b8b6096cf247c1814b6583f61f725b1c3cd0b7d2d862e287ec96bf047c11a4b5d8046)))) (q (q (ReplayFast.packedGroup 6 0x93c2e74ca198b208d409581dd05ed327e58789a2993714745f34c818ab615345304c1b84b620da53fc29f0fb11cce0a884dd0e6504de24d813714fd2c5605986af0465158e0a58b148aa3158c2a88a608e2f031438b4bb584b62ed234cc2430d3119be120866e8e13093438443ef8a1a0fba5d7c49d175d2fb62f285e10bc6326a4bacb2d12e92d661238b588af70e842bd4abb848e2aea5e7c515190120fe236883e8dd70e7c3754333979e0cca5f2c3a117c921061cd88409237005448d4bad80262eb25e4c24117911b1615786c495d7090c5754069873e01a24c7c24f131d2e063e38b80806f059c01b4b1396262c3a39ac77b0e690fbe13083ee942f158c50b4a4d85622932348c24d0d212dc61268b709677093459d4a9b8aaa2a6a556c24715592d361308bec8177098405d475f81561d7a522c4931489284e2498a129507156c5414b0f85222c3a555c01715552d2e2ac8c1a968f155c5a54b2f8aa62d324c3cb2f130d2ca65948b468e6f126439b4c9d90120e0264dc8430701326645a83809847179c6114a9b827e2a6a64bc5cb119901de03b802e992b28340574aad82a22ab2649c44908aa0e02648c8bd0701323e4478ab911a1322e367830881f303e4217847c990b0484145494d929a2e721acc3fb06b20fd263ac32b0ddb146c37646638926133455b83790a62198a0aec15d05c608d25ddc929127a08d255cc4e10afa1d423afcbbb18ea2ae417f8519028e322424b84af095a02243af4bbb898e30e45dd823f0c96259a629c49b02b6133a5ddc23f0486321411f862b18ea171c62985190b922eec20785d6990b31ac31e4c398c6e18a461c8c8518ea322c2e48bba991b051c28f849717ae12b42ad832e99170224644c7bd04861f02643c70507c9321628f82ff047e04e40ac803180ea00c21f7c3ef0bad320e1db8109091d32060c885b1139131fe325886c98ef11b41f240318062063262cc23901ea08d2629c865048620ba297c577032e14ba628c89d01121f225ddc8290486217a5dcc3cf0b7d25e608383b51775131e11f86170c46131c3da85c70f5a31443c982af053e1ed415b85c912f1131e62982ff047e31dc62c813915960a3428685190c42188c30b85ff18fa1f6415784c7177131f62e385c9118631ee04487d098f3171c3e84c598bfe316428c861f18c931de62985190c46185c63a8ab9957230b2629c6230c2e08fc2eb8c5318ea04e463b8c2d985e30b263bc2430b8e20bc2e4882907ba25ea55cc243157131d641b824310d9314e09c8c749773314c436889711ca23dc4778731020e0c1c1da84e10a8a2ee263ac5d718ea100452e4c75844e31bc30f862301160abc638c159043b062403a821c98df0574176823498cf231c62fc0890fa930ee0af823897bf057c2678235047203d45ef45438afa150c26c8c150b4a0ae43a182351252052c61545878592161c30242ff847e0bfc61d87b50676259a628c147044d30562a18c1498770bfc11f8c5e98670a3411342ff847e317417f491d8b8e237217fc2ff123a30cc62886230c5a2412619c91d05fe08fc61d8c2d0c4604e46194c3b847e2fa255cc5c7105d247655c891d047e319c61d813917d21f2c1548226987717ac2ff859f0a4630ea633c5c915730bfc11f8bdd18de2ef420b8ab90272316c43688d9047e11b409c8aa513ea252c1eb876f05a226da62dc64b044d310e2e588dc85ff08fc12182ff17d231744144965973e1f2a17fc91d047e0bfc6218c5b17ba2ef420b88cf020e259c4b28c638b9223624b2c61711b60a3415083d701760b044b288d29887090c11f8c430c2e17246314c4384860bec48e859f05fe148c11f8c4318e2319c1468bbd1876105c15082b3105a0f5c05d86df0582259446f4c738b8e20da633cbbd082e319c4164c7191ce105c5de4c4385f624742cf8523047e31c46218c3b145a319a638c91d020e0bec2cf823f05fe148c6388c3b18ce260614682a107ae2bcc160898098e317241218c6f847e31ac41b4c6d8bbe0a841444c6b8f7a31a615989669343051c4d0491d847e247462585c917d23102632c5c711d531262e488c6923b312448e87b10c521ed248ecc49048631943148833123a319e09c8aca98cb090c11f8c6397ba256441b4c618c522382624c23f1892317e2e48be90f4d3126121823f18ba17246244c5d97ba256262dc23f04862f744154c5998ae18a430f890498af23f430b88fe98ab232c31488c698a71cc40fd8c51836e21b2398c8190c2e206a261c46d0e6215f40a584c2989f217c0fd880a989b171c4f4c5c911851cc62be8c2b0e621cb4046876f046e0ae44f44c4b989618dc31688fc989721a4314886c98932fa44144c4590be18b446542ff82720bfa55ccab911c9310e4378243107130f62e487ca969f171c3d642ff969e2ef420887a705fe18b462342ff969e2ef420b87ab08221e9c29181e7047e06441af8c430f5230f40c4814b0f3a0bfc622815b0f5d31163d8879d03f61e5c6228617188f17243da4c458f6230ec3db857d13d21dc43398c2b0f5a159c2594c43847e2f7261ecb4f187318a43da85c913992ea62e48904969f148c11f81e718722fa40c48c3d175231042e48b4f10d9310642f8637118d30fe0ac8828987b18b43148869048605644194c39847e148c2cf8c390bfe30f461d8227133a) (q (ReplayFast.packedGroup 6 0x596231844f08be3092029c05302ca22d23f5cc070e191f262368baa875309842eb4053875222e402987c90f4b0acc65643a387460c220b2c1650f911cb60fd828f0c851cae00589408c87091415d83028ae7041c52c45518496296a242c00912810ea62e48c5080a7014c3f5437d84020c0a1bdc91b04610dd618689f480a70dec1be8375184a014c45a8165811205921d3c53f03750d7e5a1830282cb171444e405789ee173a029c37b06fa0dd40298cd900a60dec1be837519aa17ac02988430b92227402b805981120ada02bcce500a7015c45c83a9108621740b28057117220241498059104e09040298201074e22c202cc25b0e55015e02b8af100a6015c1af88ad0c2e22f431588a51086217441385510f4a041c33740578c2e22f431588a502ca2024029884310ba080445484ef0a8a015c4138241058e27f44568ce70a16221c1da85ab0e9e2464329857280af0df41ba80530b3e15bc02c805704b62b2c090811f046a0bdc2ef8ce10515059632181651172185c45e862b114a014c421885d0402016402b882705f2090416388a1115a138c0a88b8b0afa0f5c2ef89c5149a22a4615872d0ede1212526c9f9149922860b288b915b2339a0b2c05310862174100816700b2190c4138241199e0d7c456816511421adc458c8bd17da294c18148a182920a441eb81a10429210e31688b906f60df41ba8c8d04d21cae3948cce875322b41af8cce874f15f427181f70a921694395890e874b299432943a3976e16a21afc4ff19bd0866674865280a7210c45886291172333c029823f19c5014e029835f11620e8c1d488430a2216dc02c8637179e086430f88bd10ba18d445281e7074a0e9c67185d504b624ec13788270b7a1e9416383f3020e0c244508ce997961b2a671c05306be22c41d183a9108614442db80590c6e2f3c10c837b06fa0dd40a48ce3044d2f3e458884306be144431488b904da051c4a88bce99b70b1c36a4843916a171444e8ce910ba210c1288cda908722d4421837506f60df42e08cd999b222e2421c8b50b8222e42e2889d06be0dec1be8375108633ac2fe4843916a170c45485c1117222c42dc8843199b051c5df48438b7233a445a85c31152170445c835f1162016402983a307521fac42185b713520862421c8b50b8622a42e088b914ae33a442e85df10860b0445884d709fa22b43178ca30ea61d744918919140a2cdc4138ccd101133ae2318c2499d322d42e088b90c6222c25f6c3a706ea0ea45f64ce193f217f2666c8b11172186445e88b90562229417d835f06f6015c029837d06ea333442182c1184a04f44ce808904b2095c3d2811b0fd6194c00281e701aa24da666c2b106be22c42da89b1827a26c2640cac909a9302e15c83029693054411949278ea6173a2b9c7a50aa30dec1be837519990d7e670835f11620dec1be855111522d242ae8c81101215cc413861f117a144466f88ad02a2249c31b885c924f07d41498241058e249c4f545738a22337c45688090c6e21740fa82930c6a187c45288bd04b615cc12687a512ba2f3a2b9c3a5074e172444e894312ba2f9c45087a5110e0cdc2368b7d18160f922a8c8b106fa0dd424f85510c5215ca673c3a50752126c26645518aa222c2672c37b06fa0dd4671c2af18490d7e458835f0aba22a42a8c37b168e171c2a8435f8fd60d7c670c8b506f60df42e085c3169222e2646c2a918490d7e458835f0c5222e21afc26d06fa0dd42f58573028e0d7c5eb4bcf8b9222721afc14717de2f3c1ee835f1919337e1d283a915093376128830297db0ae415d8bed0c29336e04387a499b30acc6124cd7854232b266ac29f1849334e134822699a302441184ccf8b8e22a2666c0831849332e232845307010996132896697f302645fc4c8f91d2323c46e4cc9982e2f9c1a0415d98b2057402d4cc5882e101c1a04cad84da259a071c0e3015d30862e388c297c72f8c1844a2f8b921fb24ddc5c70fe51bee0e085c700810a8e0138181145e02c2020c1c101120a8c4dd81a100821bec4f440b782c22f4c05b8234943b1fb446184f1119128260ed859a8e4b098c50444858d9e1d1c2428308838304f404482a31376068402086fb0392331c38c88ca808326ec151804103821c9209bc15b026d1bee09f81e5039115a609f856914390b7e3f8820111c107962aa8cc4838306844dd82a3008200fc1c082df05d2127465685e701e21bec17c8c2103ca070429e4cc78ad6155c1c043eb8fe21f9c3f787df0fea1e54236833701320faa662c5690701330e6618cc511d2138c4754cc589ba13bc4794cc38fe61fdc26c87f49983330427784f9111d330647584f311251cfe205841b0681162e1d08667009a191439f8b390402162a65fc8f10c3e23aa536c02514d932f6168822c9977113c22f86a099730ad42b38cb78bba17f24ddc2a3018a17a44dd4cb58bbe2c2465a85fc8af7025c049857a996b15943504cb386222dda658c1a919590b7606280d6834f179c16e81a7050d32be24a8996830712c42568393030532b62f3828a8a9b153425646ef8bd2031414445358a6a1bba655c089105132a616382c1103a177c2f385e90d4217fc17d85b908fe32a44178a830c7932a616382c1103a177c639467980ca02d204fc66b0cf2027a653c8f1058e20ba36ac6d500a9329622285ec9947) (ReplayFast.packedGroup 6 0x1f143e68cf70ee61dc437386751a0234f431487d10faa2aa62768545076a2aa26a5c7c517ba1f326a4cd0b195a02e26a0cd410171268624989a09a8f12542a984ac9a8b0acc5d8410188e204026a1c309091e073c103410982120c24033848e9a1702e46858d4196023496135896699ff05142b382b519fe333c24a8bbf0c7d346e1d0839f0c1133fe5e685150c7d2e2612082c717111d062368c1c8b1327ec1eb40c9850e032414543b38c5220ca1b9c8410b120dcc3a083b30ca12a06540860695ab2b541fa499b99fe266a675cbd5166e214a400c8190522200205cc08701712bee27f84931a762adc2a9865892d315f44b440b98172346254bc50b013a13442ba8335152e18224ebcbe50c0902e605c89d6819303c4064414f8afa0804236847106120e8c36583b5077624a40a74403840215f457d83088173346c20180b901061f2c6758241058e09bc31487d517121f4c5f58aec93f732f44ab860687f3276c65e808d02960fe41fa83430b7a27ea683c62911d52f061a08d30897b054427384bc840f019c0268bc10d5a081a0fcc10903f20c22547c923151e33fe046822e974f074c11640f9951e266c4ef80f8817302e404187bc80cb01942474413867e14042498ab31a7633fa201c0830f9e020c3e08ba70826100c1e880830172341a41ec201107a2b32683c7bd1a0e1ee43e687c5058e34946514d3f8a02124c4d44ba781061f0404187b9010602e468d873f0836102c2e687bd1a0e1f343e282c7174e1f4c6988aec895733ac3e543c59522133a1c7c4ab071e0f12698c4ff1a6134f6314866295172a2c47a84e911292f560fa8bd49a77047c2684d318926134408f87649a4b2f2c3a9481d858e0b0440e4d1786ce2322688c8350b8a20a2371c6e3069902e605c8a348ce319c43ac4ca18b8a0afa4cfc5c5118d141628285cb0b8623224aac5c511810a0e0ac84c5092e3284141812a8a0b23b42e288c28987140c09d899e86bb033c14542639a62204a075c5050bad02e605c8ce8817b125429e40b99a2202e44a980bd0c7a14440438d3a817b020c04387c11a22098c05c86290106254c6928d170a16145c05e87cd0fa6130c3ea40bd92a6098c051895514e60d7407580bc9a2f344405c8d2507ae098c0418d1717d634ee0418d2f95da1f2a68bc2c1068625543e68d17136d349613182a10bbe34945658123024234ba69cc8d31a66235269bc7d30faa2ae43e24d358402150a261c4c30fa134ce10089a292ab098c05189549a6320344028ab9102927f622789fc9a5f16fc1458d2d886a0f3a07cc0f9051134ae195851306c134a668688c89a4f020c67c4d1b9a3633ba692c0a30472348e08f8d218542089a68fc1650f952cd62358b34823315840e540eb81d6046417b4d1d8b82170c4774d1b8106044e2e287ca821f043c08945878c0a161c2c180688e0f1c1c1f440b9946a02e468cc0830f8102e605c8ce981061f3a20ac0870fd902e66748d11082a344c05c8d15810633aa05cc41b010602e41eb8d1515e6345e3b986e71a03340463b4d158106102c3e64d1381061f2a688cd0b010627b2687c0830fb134362e489009a17020c5d8c5c50fad02e612c82a1044e02e408f8bb09a13238416f89a29a0f1f5c20a87ca9a0b049411a42fd8c0e0bf42444d038bfa156431f4d018fa60cdc3e24cff8ab2144c2564cfd847a04941434cfb8b822d420f4c39d03d133e62e087d899ef1f3457987be95f3193457c81ef061133d646c8af310a533ce2fe85610c7d0406080848899e30cbc5a54cef81061f5a676c089119133ae2e487d899d302e40b08bb08cc713fc3314b6b8b760f342af85fc8a572dac29545af92a61416282863c877f0efc2d78cb7996e3262673c7290d813396430824d0fdd165e2f085e307010bb62cb82ed0c29338e2aa84b0994713ec6514ce18bc611e430a4cdf999e1f5a4d3c145134d044e089805a85df183c1f940a185de02824d6c1591359046602881188f0308043c04cd98a1a148c1a14cd589ea0d2a564c4050a1e0cfc56484d0999f114c2328c989997154c25841c38502064c0e14cc7892616fa228c3d102ca1142649c2a50511323622f844f192131461fe832d10a130ae1e68438980f13ec278888e865b0cb41c048a58656124c2808b4b13aa235459783c9089e22925f6c16112e126661008998979f0ad458b4bb789f613dc449499989ee26625d5c34307e52b66460845d0f952a662498145095d2a5615c8a9894832a545208904952b185c31088e494f7233430b88ca949b07ec5be4a038b22133a4fec45f15f926fe4df818093eb041c54a8304884f123c2138474938b0f24452405380a6332a0aec05302b91bee02986fa8083014c02049af80a6331a0f2c05303c9264e0298c928383014c0e0495580a629ea107c053041d1b1602986c48703014c1c0490b80a6264a177c05305dd0ba602982e88143014c050420d80a6083245ec053135d22e6029895480b7014c02d411180a6044245ac13b140522c61e68bc2806304ec01848ad83be166a052c0a5047922a621885be914b0ffc48548a18bb6177464c4717879a1c5a44ec90111ca101c46c488786fe113c228485d965220642ae88fc9087177c2fe48278c521f52404c8f511ae225450388ec88c7202c58b88c288c31024547445191961f64230845114c1))) (q (q (ReplayFast.packedGroup 6 0x1814235854f039e250438086aa8abf2b2c0838b25077e01542a787dd0292283a2a7c2790a4317ac0f7884e877f123c59a86cb0d9a1b3c48b87030cfe06c200ac0130022005458a43bd820e0e9e2388c02871f1f7c1aec20107650d26083830902031b2c36686cf0da6245c381867f0e4604042478679091e2cd40d843219a36275c01e41b19666346c05a83d3070e0c4c0d8403d87662aec3494007800e00f20fcc5df050e17f40c983a680f701ec16082b90b8a0f5c2ef8c6d0fae031431f855f019e17f20f5c25715c901ee03d8bb083630d246a685b280f718fc03d81b1047e259a0d8c07b036210ec2e28a971a2d06fe0df805f016906ce0a18cf3142e22820d8c333020e2c1403d859f03621dd43b6877312321c0c39180550612042459281010912123c2e281e7036622541df881703d6195437e8387077906ce23688d710fe119c342838f102d06c6199810700f619b41ae87270e3a246402a83090b8a079c44a8521077e205c0fc828f036206cc0f583d70bbe30642a7860708ce11b446b87170abe326430285750b6e0eac334831706421bb4476454f90fe041c5828c03136e119c03488d70a4e1c5c64c43bf8a42050c2b0854f0396307c06a83be86bb041c2cf8b350202123c1ae86cd0d9e1c0c33f85c5070e21fc68d8107160a19e42d9454f8286084c2b08a17038a153c6678cb686bb041c24783ab091211b42338101166a346c582859f00aa0c2408481e70b8a21fc44a88d70b6614841c186c3051e0f5c2ef87170abe32642fe854f06b91b0e0808d1b02ce34da336c333020e2c1403d86e30e4e1c7439089190e06015418485c50d0a205c0d881b303f2300c36183ad063219b2371c333020e2c1403d8489091e320c1d685c50d8721fc2c388f508fa345a342ccff144e23b21c7c28f03d60f5c37585df0e2e149c60c8c9880f701ec1c2c5c50ff109fe0808d3680f70ccc083824d160a01ec38d87270e3a245c48c8703061217140fa81ef03fe205c13f8895070a10ec2208cf30d0a181a1c2c8950666041c5828085071e181c233846d070a353c476438f902e158443f8c030d0a01a42fe8527199d09fe199807b071e1c9a03dc333049a2c1403d86cb0d9e1aec48b867f0b8a2b5c361843b088200ec0e8c89510fe181c233846d11ae2dac34285fd19e6157c40b871708720f5c05f828f04fe18140cb81d100d11a1623688d710fe16e430285870aea1a1447a46c38666093403d86cf0b8a041c24781010d96245c33f8ad710fe1b343818b35164a2c142cf8387007616ce1de86ff0dfa1bdc5b98654870b225428988170b6624ec06cc495199d01ee1998107049a2c1404280550612079c0fa81ef03fe0e1421d844100f603642e2887f102e01a42b08cf30a4e177436246858a0e2a9a2d9cd03161216e42dd85dd0b66144c541893b193916ce211880511162e1c5d540d9964a167c2f5848d077a1bfc37e86c30caa0a5406c8279006e046c03685c5102e158449b407b86660e14220843b00f621e21c7c65b15ad01ee0428347004e17ac2ac8d031aba16e42ef860719ce00dc2d9807b071d0e16083824d061207fc0f78b25160a167c0808489091e19541d586fd0d0a0ef41c286e310f3171468b46e383ce156437185130b6e15d43028ac10ed91b8e2e288948d0b041c12683090756009c1d68ce70d0a1b8c43f85c310f11b8e3028575075a009c58281ff03de0eac23681f503ce161c5558d5f0ac216dc26b85c511da0c7457b86e29abf171440b4ce7820e093418481ff03ce15646738d5d849a041c342c6850ee9339e58286050aea16dc27e85c510fe161c47a4b058b8a1e3a535c309040a2c122a7c54f14d51c5e22987168667021419d8085066608fc6734d578be200da199c08506661ec43148d56952f15640a385151799162614682b1060607d43cb4333810a355c3c987a50f2a02143d58d5706661e4c159843b0d82122e6ae859f16121ca40a0849704b61e645c487af0cb22bec3b28565067e122c1c087a90b7e11b454b84350296049414585889abb0ae416382c10f32356e1eb825b1a47348c11a4d59823e089a6a4c33b15950cce6ab8085066631de3ca87a50f251c0618c89d68667355c04286c102ce02143d585eb02820ccc14682b30542045c1eb80051a6617ee2fd8d488667167c565879917121ebc27f8afb09260cd4257831707a60ccc3808ab30e0a31dc3d44d57810a35562e287b29aa715ac57e4d478aca17f267bc5191a8d14b6060852d19ed35363028d4d0c0d354600d80b4829f100c271814e8a47148c1d442dd88a60b726a7c32107a50ec622083b1091d2c1618489d708e22c126a6c47117c9352632c87ae9a8712542564d4188ca15ac2fe4d3d9246245c11686050b06055269bcd430c09342e235860685fb11ac17e4085810a28d2674c753122e003a665c2b30f9d2bb60fd89a2957312546654085810a33a24d0c503095d147e28f8c16924334dc3e640b9924227c2042c0b907a227b404280b888fb14244d04331906220cc4158ab9104503de5768bdd128624bc5f780f708fa0ddc227833110a102e668980b91a2934060608cf78d1a28f228fc51f0c7902e605c8d4095db33642eb40b99a9202e4325441b8a8a107a205c54517ed02e605c8d0b04ea35242058bef05662bb2205c40b08361cfc15982a11656) (ReplayFast.packedGroup 6 0x2e2446f82df062a03ec08180fd040e0a541408302852b1f3c407862911c21e2445185eb0c0a15d42c0866b0d8e0a5413c800508a611941c085db0aae12640d1853c840f1dd43518206862b2e2446f830905031b3c34e820790ae223469f8c4283f3000c03dc5c511c5000e199808500060acc08b807b01770a841eb82c105660a340838b2b0182093464487b90c5202ec3ea896b0fa5030615987790f861f1c59582a107ae0b041468107060a1b2c36989230d76245c39182d50c0a2cd40fc87bd13b632f4048827b04fa074c0cb80c10d161a343358a3d00c507e615083d7051a2cac15981f30c5202ec3ea8aed0fa507ce15085eb0bf2001203dcd450005005662c820f030d000e199807b0006090c12680ef159632b4126801481df1d7c3ef40158282283a005ccad15fd000e03d83330016000c15c82c705820f5c2ef828718da03bc08487bd018a32d455f4003820e00541eb828f060a1b2c36786d30d76245c33f872305aa26dc59a8003045202bc33b827c8007041c14783050da61c8c59a86cf0cfe2ccc36589170c0a26dc16a8d1b0d76248c00183b313b632f413d827d03a6065c04880c1016a1a2c346866b00c600ec0118a3d0fca21d443881d984da2f72001c107051e0c143698723166a1b3c33f8b330d96245c30282d51a361aec16983b1000600ec34c87df04da31aa001cbe50cd6000c3458b56802b07cc00a8cad0d2600ec0c7c10703ea0c2436586cf1246245c33f8d1b016a006c314887d157500560f989450452177c08381fb06121b3436786d10d4e19fc33a80b5015e00640468015007a0eec01d802300be10ec0fc85fd0a7e279c51881bb09ae15f40c9828b01e20be40f081d9040a09b40c742058fde1f9c14087f4802b041c367867f015e0254369872307622cd43658917002a275c1b88cad0b9600043f286f90e521e2a0f9c1f3076632b4083869303ea0c24367867f040e02ba0f9c10703f60c24367867f015e02340a7803b195a07cc3ef414f820e1b3c33f80af0da61c8c1d88b3516661b2c48b8cad0bbe023468d810703e620843ef814f13ae1a0c418809710460a0441540658da61c8c08383a7077d000608386cf0cfe02bc04a86d30e460ec459a86cb122e346c3728923002a177c2ea89d7062a00043f28abd0cde01920e6cd1b1575002e03d800b05720b1c16083d70237177c14381090e721ffa084c121159503be06789f90f7a03bc539400b80f60ccc005811b0212071401d8cad0d2500ee083803b03fe19fc64541c5820e081418486cb0d9e245c33f89b7001e181c23380b5015e00ec011808d195a1f9c3fa84610fdd04261eb8629063210ec2ef85fd0a7e041c10283bb061228c436586cf0da615f433f8723091a119c2368109016a00ec0118cad0fea1f7c3f787e708122a3a08dc085066601ec005843d088210ec0e680e1195a09e42f58085000a045c06681c30d96245c4db81c500f2046c31484a48387021408b8693020e0c240f381c307662e440e287750cb61ae405a816f197907163038467038a0c842ee85db168e1b12190c5fd0c522d1c61588d483872e7c0e240e1820e070c36586cf0d76245c33f8d1b05aa18141698b330af22f9400180e08387041c2f58055061226cc0f38201064232b413c80050ef61f7c3dc87dd0fca1fa40688aeb012a02446a6866b0eea1a2c09e86bf0182070a190ccad162507361eb8629039a0c6641386fb102907361eb85df020e04240e783090d961b3c48b867f166602bc0e6808d087a1104341827f128a02545c489d710f621d44388281881203e213fc7ff0df61ef20e7c3d70402073665680668213096c5658cad00ce080418486cf0cfe02bc04681cc80cf1ee437d87dc80cb296c1178abb011a21d443880f910f5002e083800b00c62784290810880c71b3c369867f0e46019405a403d840a0eec52183088017041c005877d002a2b743bf400b80c60f5c08380670612300c238846b073e00f438d87270e3a248c48b865b0e06181405a80af07a6073c00583130c9a198410380290d561d2c1ae40298626002c1008be5063200a2103c08d03e7096c56581cd823e08e201eccad020e123c03183d700ce0c246018471073e081c0f9803d0fbe1aac0e781cd0c0a255c65e403d820e019c6018471073e041c18481ef0cd61a2c235838f15d60244060803d003602d433d89230d76245c59041f3820e0c24601839f04021f7c13f8aeb0eea1db4048865b0e0607cc05a800b07a5081e0838067061201545898201159604f40e2c629102900f634981c5020e0c241c781e708e211ac1cf81ef15f219ac34580c100790716314887c807b1b742368471073e00f448d86b10d6a1acc35e86730ede0ebc140858703260eb419c84bf09ba341c59486290abe071440a41f38612300c23881f304021cd2033cc0308e21b4c39183be80c7041c1a483a70642081c033806314d114865d180b486431df410b86290ef608043c64207869209e42a78cad020e0e3c103871b0e4e1c7449189170cb61c0c68d80b507a60c4c1904207820e2c9424783bf00aa148431487f703e628e410387750eda196c38180b50e560f4a190c00b1806181423581cf0642193418c8661157600a22afc629029220522a7c349195a041c2af871b0e4e1c7448b89190cb61c0c68d8055016a0f4c189800b1806)) (q (ReplayFast.packedGroup 6 0x17240d885ff0076053c314816d0002209c0c781c1102905b6314827900aa194c0d781cf063100360838349001a02d41898ac10cf9053e07080bb047e046c01d816904b609b42ff816d029e0eca0b6c38f0ca505a607080bb04b608fc08d85c90362220445b883702da0f5c083803b037e194c0bb8169016a1abc65e416d8b9202ec11f80e10236096c41b8107110222dc0d8803b0fb206fc37d80550ca606bc40c400d8076041c1a48065016a194c33d867d1246245c38181ff001a0f4a070c0bb04b609b411f811b0b9206c409682fb0bfe02141e887b50f2a1e6407082a10b120ac415986cb0f2e045c4918131006e28142fd87ac81c30bec2ff80850176096c3cc826d0f2a172411f811b03621e4c07083d70f6a18a43d88b890f5e080409683d1093605b418486f301f61e5c01b81c581aa114c02989af034607220b6c6f917121ebc3d1879f0eee1b2c3678923122e1b944ed8cbd15e60b543028607011a052c0b6816b0f5215d42bc846b13c613541b98b850f41038617d85ff010a02ec12d879904da1e542e487b50f2618a43d88b890f5e08fc0d8812d07a207043cb81310f5a19642a98053091502ee0d8812d0176089a069c97d1599030621d81c5087a110407040bb8b92046c1b883d701a602ec17d85ff010a0e1429683d1018114b644088b70ff6153c41b8b8f077a23645ee889712ce0a3402a855f0d9610f449186bb122e276c13d827d0c0a0244296454f961e01544ca86cf011a0cee33f8a288177034c2e481b1025a0bec2ff808507a20cec12180ef1596153c15981170175153e17d85ff07de18f21c2cc770f69034e1b883d7023617240d882fb0bfe02141e883850676041c069854f051a015436786d30cfe1c8c5998d51166a198633080c18566045c0604661851a0154365891705aa1b3c34e86bb124622043ec883703fe0abc4ed8cbd103209f4048816d16b21a222a7cad30361034e08d85c9036204b417d85ff010a0f44565828d00aa00ec032843b006e034c08b433b8b9206c409682fb0bfe02143da833b044d0e162e481b1025a0bec2ff8085049a09043da8d490f310dc62e4854f0361046e16083d70362172408d8661058e0f441b8838504ae34421b8c5ff0362172415c811b052a17141508c6d0bbe0bec1b88817026223b43eb80cf1a0519be3918b248cdb351411346698f6a0944480466185820f5c0968d2105291946126824f0f65046e16382c10bfe0f5c2a7826d04b620dc3ef87bd05420ae463680c5019e046c65a8131194d153e096822709bb0a8453f43ef8f6a093461c87fa869300ec0bb80650ca506c62ff82fb07a2000c1a485c907de08fc136825b036211ce163883687df17fc17d83d10006172426e87fb010a0d2423987b5020e22dc440854f07ae0b043ec852b10320a3c02a86cb0d9e1b4c49186bb122e19fc3918cf505aa2cd40dc88970abe11041f789db04f609f404881971a010fbe30285750c0e041c4408791106e0fbc47b8b5d0b0d157e16080550da61c8c64180648a9f17fc17d83d10006172426e87fb0fb2148614f896689bb17fc17d808507a2000c1a485c908e61ed426e87d90a4214ac40c452187ae148408385ff05f61bcc36586cf122e19fc67a80b50372009c44b452b855e0da226ec5ff05f60f4400183490b9202143da84730a42041c45b88810fb2137401d81c1103207d43298281037e023411c88368a430ae416082c710a620dc11a87d909bb0a7c6ac44738f6a0bec12687fb187218f204fc29d0292089a009c013013d0ebe14682931742259c03341b9881229d20d8c3490006096c1d788810ff620dc0d881070e361c9c49189171232196c3298d5103fd06c61a485d3000618f412d88370ff622dc44083af020e021459a847307ae06c421d8441000a06e401d87d910320abc2cf88b71102041c0df865303ce172c477885d029203440e543bd9662255c16a41bf8d961b3c1de867f1aa106e60fa8ceb051e1b2c36686cf12461aec353867f13b614ac6a881bf037106c60d881f51032172c5cb88ee83ff07fc0e6447380060d2412d88370fb21bec45b8881020e20640fa83090d961b3c33f8472877b248c55d41b1877a041c2478b3506121b3c33f86cd0e061b2c48b8107007606c20fcc1f90f250ebe00183ae83f30a4c0fc8ba08857094468643bf86e2205a1d7c085188d0dc637d87d686bb172414a4349800633ec68643338b821f5a191c29107ad0a562e28900840f1e4c3cd829303f31bec3cb40b385720b1c1608d5b1059000e0fc800306661f3c1598207195a1fc412680b2840f0acc15c82c7058220b41eb85df0207042414340b3800607e41998085040e0a5441687f103ea1f3c3c48877114617ac05980fb020603f41a48849000a0a3c379843b08a6119436586cd0702248c35d89170e06149c166874b04fa181c1e9865108560c8c37a43498fe207d441687cf0166040c6308b8911be310c630859f0bbe20b43f882b310ee228c57d8493066a128c1908349119e026418a83e900361c3435c8aba869313fc20983cd15c60e02190c4651a8d0c5604c817b98220fa2059c87711460c2436586cf124619fc34e80b30042006c55d40b3816605ec04680990296054446788df13c6223442b8c60852b1f3c1598acb0282310a140cc950611081e3f8880f0c5223844d2825b105a) (ReplayFast.packedGroup 6 0x1b2c0c481e713d50e3e13681390f5102de020826d02da000409c87b10f52138405b833715de257a0b6c16d000102de0208261057202dc11b40e184c203821c3cc790fb10106000862b00810e1640a8d3310250dce3ea8d330fa50d2652d87cc8083000431a80408547227c1ce83a1073e2a8207ec7d30df6204a051c0fd16a901061a485c90ff6028c2e681bf000211fc2ff83d105460dcc41b85cb11de13fc1c286cb0d9e248c38289170d3a0e1c02083d716b618143038a5b178215d4233889d07f10e1e249883711fa1fec0968d3b178a0cd444b8ab3121a23621c2c5ff11de0bf405588fd0ff6080418480fb0fb20e1467580051032113422d814914c2155432c4385844601063ec88ef092613fc32c84af072a308c3b280410b7e2acc2b8837f079d0dce1e8825b05fa1c621b8c67f0d3a2b7a151c8fd040217fc1e882b9058e20dc12d8a73046a0bf401c808d0296225c66082a28693172468a87b4863b196451984ce86330a4c148881507ae1bec3ea431390222e7c3e842fd97d6070c6628662844b297c26740a3814617243fd88fd11ee2e2460d4213804e06020cfc1cb0392067c10f420593a20f6459640a3814617240d8c7fb11fa23dc5c4883680071f741578003044d028e0d880a303ff172447b41d19596050409ac5c711d1028e05181bf0002074447e81ff07ae0b043ea8b9f102a07d43798c650d9e2e5433f869d112613a409a41ff98ca073c3ea41d1837e080464f83d70b92172c47787d9039f0a7c39441c3882e26220e0c11b013e1eec0a7c29f15e1046e3e886fb1021028e00080a302362e54499410184021d22051c001068e053c4da8729000206fc623841912a6135c14682250b9223f447b8d3301460ae4080414f829e10643ca87b50f621ebc69a87ac837f06fc08c81c107a2094412687f9047e345c0a38b0b044d070608c842b037f0004315811903660bec126824301de17fc11f811b028e0a0c56540b7846a02340a580b6836709340d8c5c90ff5063e5cc87b882ef33bc3d9416d8c56046a0b5c8f509c205a631788fa829f175c31a8524827310645f741198b8a035608c8cef01a9046e2e487188233000406a862b1a2904062be80010c56007c3b886730182236449e872481ab03546aa40e182be2d34203897081ab00042e4862b0f69030619b857d09c212ea05bc57d09c20302051c3d714e6106456582a1046a175c04680a3029618d426b88d911fa02dc47b857d0182225c5ca871881830cdc1f48acf098102163f0829f0f7100f614e829f0f75000e09c813d0fb90006000803d0005018e0a58cbc8007000403d8001000632b43f840038002000c01ec5c919962392001c001000601ea014c0cf1961000e0008003007a04c446e85ff05f604b4565882d005202143d5824d0b92239463086291712237c32c84ff0926154c2b2838100c60f5c05dc6f30d9601964918917197a158c30240638bba128c4f28435099e0494145403d807a00042e488e5101e17fc17d83d1000604b4565882d005202143d5824d02ce0f5c3e7862911c20b7c5c488df038a00dc07d83090d961b3c491867f13b632f452d8a23011a052c46789e3111900f600085c9101e070400087ce807705044e4402980020b04424800d00020b1c41682b9001201ea006c29f0f9d000e00085ff05f60f4400185c911c9002612d8b5f159500062e48001052a17146a285ff05f606c42e4811b00020034014808500760a540838b05025a21fc45987f90fae259c12b8835007a205c03186cb0d9e019448b867f087a110405780b50122002432286490d2a1bc430285851a790196083810080c7041c02a81af061100f631f8561042606cc06a81ca807704b411f866d0cd100a600085c9052a35142ff82fb07a206c42e4811b000200340428651052a041c582803b005210ec21e8441007a00dc08b80d100c61b2c36786bb122e19fc51185c510fe07446a688fa80c704b402a865303ce06bc10085c5102e046447d403d8362046c000800d05f617fc04286510b920a540148441087600ec0838b050c7e00f436586cf0d76245c33f8a230b8a07443eb403d80aa194c0d785c5077d00a601d8107160a0d241d38065016a0154329867b0cfa19fc0d78201122e1c0c38f8d1b05fa0f4c24784890b8a0c4c1c385b3102e23ec2c3831d11ea2e1c476400d85f617fc0428d550003172405d826d001a1fec264800d017609b4070823f00020f5c12d87df077a1fa43f2877b0b921fec083811b03620bec2ff808507a21a4c34c8029051e0302000c0bb047e038408d825b04da00343ef8b8f0b921fec08385ff0bbe1a4c03381fb05020c2404686cf000219fc03183bb016a10ec01185fd040a14fc2be8a308053041c01e80651366195432f8309180611ac0a7871b0e4e1c7448b865b0e06181405a802907a5053e083803d00ca26cc51c83b114d61dd432d84850169003607081070176096c11f811b0b9206c417d85ff010a0f44006828d00aa1b3c369867f0e462ccc6a88b3509ba19841eb400d81c202ec11f814f07ae05a4083825b04da046c2e481b105f617fc04283d102da003421d8037022e03340bb86cb0d9e248c33f8cbd02d602d20bbc5ff05f6194c3798201038505b601d877f10420ecc10086530d96019448b843d088235320a7c16901c202ec136823f0236))))) (q (q (q (ReplayFast.packedGroup 6 0x228c3b981070cdd19b648b89231502276a32fc65f0a5e198604487d88cbf171c63d852e8caf080455e8a3b0ca5153e044865682df153c3e483a502de08ca32bc24d0f7a1f143e78651804e153a234c469087e195a324c48d178e0d3a2fdc28d0bdf096c08fcacb023e25c22d9c7f10fde1f7c236824319b516261638099107d161e1638c288b0b02243dc457981121f4a2b7c5af068515ae04487ce8ad311b436a456381121f322afc143055e089a2a7c2c7013230122a6c8450a831bec3e5452f8082308446544d9892a153223bc20111a6107c41544738b76179c2f4832d07c1107e163849309fe0f164f586cb1246245c1e28604880b26bc2fe43c58aea0f121f6c16308e503561f6808701a90fe635b8201182a20ba06ac0d51a260fb21f8c08711950fb606a89cc87a707d427183918afa15242d2841f0e860ae45dd42078522081a11dca53166d05ae14689071655055612b8c3a82231714088413984ae259a08cc5df05420a1c12b812504750446088813907a201043fc816b023207ec1f641198bfe167c08c813907f2010408887f9106a0004297816b0fae0acc20c839107ae1174163824302aa1dd43b989190d721a3c484830913b632f414180ad011a052c47683d30aae15ac64c8477079a2b241fd8895066a13b454f43d3856617f41e985db0bba282436241558bfe167c08c813907f2010408887f9106a0004297816b0fae0acc20c839107ae12d41e882d302aa0fb640b82831a2d0f4e15985fd0bb617741e98c5282ab0f5c12188b30f1e167c0d6828f12121a6436580a312461a5c0aa43918fae117415985df077e17f40d689e50722045406688bc8723088c22e82b30bbe17f4202849b02b6128c26a8baf07e20fb42b7839109210ca6547899b08ce16f41948608880b124c2818147094622c4256416b827204441fc80410fae0acc20c88350002117447a811904861fe42cf83d102d60f5c00787751232242468b814305662c242b3844d179a0f4e0c286c482d704e41fc8041106a00043eb845d056623d42be852f058e046412185df0bfa14fc1df81fb003e1dd43b889190cea0c242d285a701f605ac26c83ab112a23b420283d3178514be1fc8041106a00041638119048604443fc81390b3e235c04c852f0fae11742a083d713b6248c365890905060d9a2a0c7d70566167c2ff85df0bfa279446b809902b6150428784d3066a1fac1f445418682134c28183668a5f010446b83f9008220d408c8243058e0f3c47a441992ce1fe21fcc041027204443fc83bd84ae0b9663487d685c70ae41608d5a822317140884163857220742ef82a1077904460008111023209341008167027217ac05583d105f6010441a8277058e2e2447a82e311ae1f5c22e816307ae00dc07d83090d961b3c49189170cfe32f4303860502961062171c111008220d41638119049a080409c85eb01560f4404c87d708ba0b8c1eb803713b603ec49242e38272010408c81110156059c17d827702c70f442f78d20822317141fc8001008204641268201027217ac05583d10a820b8c17287d708ba00dc07d81110612058c36586cf122e19fc30386050833119c2ba84191446225220cc33f080a3202172c0010232093410081390bd602ac1e887d708ba00dc07d81110612058c36589170c0a15d41b3849309aa106426742e38082000409c85df05420b8c3eb845d0bfa172c2a788ec85c704e415085df0a82010400081190156167c2ff83d10a5e0b94171805b0fae117408885fd13ca0d9c2498bc309460a942178071092205845f084208a5f046409c8541015614ba2a0c3f90002010408c824d040204e42f580ab07a223d42a083d7001e1dd448c87d70612117407d80368a9f2f0c23b87168a8304e415085df008223d427183f9000208043eb845d0bfa14fc5fb452f98da309c5e943f985820f5c15c81390542000402083f90b8a04e43eb85df08ba1bbc1908b0919310fe602085c506cd05560aa8cbc845f248c39d40df9246037c11742838a060fe2008c13b0505001e00880068a5b093c4cc45218a8214ba1d2c243074902ce05988e689bb059c659446f812e11ba005cb2b001503de16889fa80bf100407b400780be001a264c16716ed071615a81c4898309b429042dd856a3502152c2a505b903be5c980ee83d3124c4d04017802e07a2245c29d136112162ef8c9288b7140c54c444d88a632e2220c4970ad110f60b38a8a886b0f44443442b8556099220cc50106810fe624989a687b31ecc27b8794830f00ac0c343d388ee12421dec287071f048469041f981fa21320dfc2911a6505b668787b4827317240208294816f1fbc5c4882a8083000431a80010c5602dc020816d000209b41e885ff05fa07fa05bc0010c6a0004315804102da146400080b7080e29da05bc001008205b405b81f90272318c1c783bd037e30d41e7cb8d003d0e3e0fc82c7104609b40e1413984da04e462341f98a3209841d48139080e256205bc04102da000405b840704da2fba05bc0b701560d1c0b6804103f2318c1c7803102960e9c1dec5c911f900c628c826d00610e9e270833712bd0e3e1638c3483f302dc055804104c2297205bc04102da1464000826d016e062620385d6816f0104136816d0a3206fc00080b7071e0cdc09c87b50f621e640fc814709c20b1c4af8bf10296) (q (ReplayFast.packedGroup 6 0x98c40742c98bd609b417183ec82c702ac16482c7057217fc1718c6d02c624ac31585d513be01041fa83c910510b26164828d0682177c16382b90bfe0b8c0b182870c5618a42e9812501660cc426884d30a7622b2164c2c9058e17fc17187df104620ac3158629016620cc083846d04022df44b78acc85930b8c1e9427f87f624ac21c400d801a089648081c18b9203aa0c7c5c711d903ae46480e181121f5a05bc0411195027e0a58030801b0034031c0410cc2232a006c65f01aa17fc17d80e1016e027c00683d7182603ac0c782fb0ebe0b04055856b00aa1b54365846d124620ac0318030831f09b428f400d85f603ac3af851902ce17fc0068107028e09b41d7863d12a216c40c88019016a19fc367858700a900360a3826d001a089a075c0ab0bfe0bec130851f14b9027e05b80e10cbe035405585ff05f6027c07583d705820a440c783d3038230041a184ff092618f45c380bb00aa1b2c36780650cfe1f7c56b882281770b0441687f10176203a0e0c3d3052217fc17d83410b6609fc112418f8bfe0bec0e0856f029f0f244a1896308622c1a075c0ab0bfe0bec0a7818f079230041a184ff092603ac2df85e70bd20cb411184ae831f053c2ff82fb0682063c13fc4ff0926133469d863d0b5a19620c7c0ab031e0fac18e83d30ac611b44db86d50eea0a4c35c8a5b04fd063e33782c705960b243ef882310421dfc415882d1062009c083818e829f17fc17d814f0b5e0cde1e4834312c617a4583414f8bfe0bec1a0814f09fe124c266863d0b5a163c4d5832d0bd2251a0a7c14f12a602242888920813f02dc070865f01aa100404f81c107ad089614882c1063a015436a86cb08da248c4158a0511a507062c28291049a0b042b5810700aa1b2c36789170cfe2bcc511888a813f10041a0809f038202ac11283eb013e153c2008562863b2234467882d155a237a112c4010cde0d0416382cb05921f7c41188210efe20ac4168027020e063c41881c189fe124c2668d3b0cb20f5425785310b7e06fe2f4832c831f11b419b84e908d219243a883ad076e303a04fc401013e053c04480ab037d027e15c8089080202ac3dc825b0bf6027c53987bb011a063a0dfc7b90f9a17ec1268568831f07d412686df15ea29c207bc40f181103061e489ef0e22314205bc0e10cbe035405b82fb081e14641d4875f015600c431a826d02962fac04487d50fa61ef4163801f0eea1ae411640b781c2197c06a80b707ae03042c28291058203dc31a8c5f07a6080418186cf0da21a7433a8189083e208a0c4c201092613fc01384f903122f1207bc3d305220b0420783430c6a03dc41888f3040227ac365892313b6296c046892f08ed03de1e98291037e0d0c1e988331126054455680f7072234e2060c0b701c2103c31a80c083130604096814b0639030632f825b12a62fac26b80c1031e0702060c65f04b62fac4a984d707ae0a4406a824d01820e145cc83728183093412d8291058207d459b83a70d9e0dc444940b781c2197c06a8189016e0a4c614822501fa03040334225881e13fc2498225077302243dd40c1971218d462f40b78c6a0f4c20780b709fe124c11280c10fba1fdc3ef81fb058e0f12060c40f09fe124c11283d3018220cc40a82c703ea0c0c3658923122e181c30284670aea1334267834102960f245fd8232818313fc1e980c0844b052425783db07be11cc2df40c18402124c2c383030d9e071c4c1869d004e13e42ba8224816f0f4c05b87f70fea1f7c2be82c70c0a1dd448c89eb03f6019a05bcc5f07a6080405b80c11122204c418802709f205244f586cf0d3a068424b89be81832e2408087ff05720a7439c84410bce17a435040b784020f4c2a480b7112222ac43d883109f20b1c4f586cb0d9e1b44491869d0cea286c2d583b9157502de2a4820106862e24271857d0c9e208c2d284670e86250c49480c1016d0f4e17d824301dd0626070865f081e18d412d895317d6027c26b818903810e9e12d820102020c0c44886cf06e3009c1b8439188ce250a0e0c1c10fed062624f867704b606241e981d1053e1f4a0e0c7f50fba07ec1c840e181c2197c06a80ab0bfe0bec0e08041118200c40a3826d020e18f40a58c3318720e9c1eb82c1060a1b2c4918cbd187d0e9e1368147044e0bf614f87ca8383038432f80d503820f5c16082910082222446083a70fd907060e08041111223043f68027020e093417e86850a220e9c1498b9710150e9e126841c85fb093412d809f10161d5c5ea414f829e1f3a0e0c2b9058e010444488c10fda20a4013825b14e6041c126809f011a202c14981f514e1062612d81c081c3197c06a80e107ae0b04148818903660bf402087ed105219f431a88c685fb18d402086790fd90386070867b031318d428c80ab0bfe010444488c7006209b40a582fd031223141d388be8cf703840d9867b0d121a2e02087ec8d1318d4342c0411052231c33e82930a831504405467d84021adc20f88c48cf718d433d87ed0cf619e412d8293013e202a33dc1110ced19e62ff88c704b6040417e88c481c30b1c07080411051038605582fb0cf2098407086350082222446388c5042e13844058c4f072119e633c87ed022218d43fb4679893e17fc31a867702221f2c12d829f05fa07041e981d08cef053c3ea41b3849a06cc3f6466f93a2) (ReplayFast.packedGroup 6 0x30a41638b8f0ad5034e12d8a748073003405b80d30072045c08dc22313e5045e08b80b70cc20a4414983d70b8e046a08bc0d5015600bc2f780b70b0a03541e98635022e236447e883704020e1a08bc63518be080406a83d318520b1c2e389eb14ca2342069c0d50156003401785ef07a618d405b8411068a045c06980778a2e0cac1b2807706c1045e0d880d505220a4c1eb8c2903f2158c163809906322ff403340d3836226ec63280bb83860fe409a40b781aa02dc05d83d3008222fc3f68829058e0264069816f06e1034e02088290fda03541e98635063a08045c488c5189a107c3428322817700bc06a8059815617ba017c00d017610245de800d01761024017828d01aa02ac15083d70582034c0b183d300aa1b2c491891700b20f24600833f0c0e181423383f5011a276c418857d0765016617d805901aa02ac01782b3022e07ca0ecc0410709058e01782a107ae0354159800d0176102414689530a3a142c3dc824d06e5034e02c80d5005e0a841eb800d0176102414687f1049a034c11085d681a714742858d0911bd02ee00680d5015602ec17f802f051a0d1c15082b304da0f5c06981631a95034e06a8059005e0acc36f82a107ae0ac40698041051a233c460882d101e299c31481fb18bd034e00680d5015602ec17f802f00b20a34291862908220c741b88111054222fc0b183d6817702ec131800d03b200bc02c828d01aa0a8415882b307ae20743e781630f722034415823b11a6142c1108be68177098c00681d9082200bc02c828d01aa0a84158895305c60f5c28e850b18be034c05d816311bd098e0ec802f00b2003406a82fb047e093467287f10562041c64d87dd130207ec3fb41d98d1601641b880d5049a00bc14682a105660f5c0b187cc805f003401781d908222ef20ecc00d01aa02ac01782ff03b20bf2017c00d05ca00bc1108ada805f003418d841105960b9428b8263051a0354055839107460e9c017822119910e9e419858911a90e8e208851712a500be1958d2b06ca0f040174391801a0cac208851700b20a3406a87f1119e23845498953101e20b40fa8387858e2994181431b85960b9402087ed00b2230400682fd08122b6c14680d504b60c1e41482c700aa1b543658467151e2b0c46242fd80b20a3406a8041117e23040b182fd07ad0b2e1318059001a03542ff824d03121fdc20882ca85cb17fc06a800d00b214bc2088189051a0bec31e851d05ca23943fd8953106e0b1c02a86cb1246162446c83c91586266c47b42e5801a17fc02c82fb0c7a147429784110312254c17285ff001a016417d822103710b9614680d5123a171c2ff8ca70ad22342165c0d50156093451783ee84c717fc02c82fb0b3e18f20e1c5ff058e31cc653418985f608fc53a40598c560162069cd3316ca268a02cc0d3001a016411081c280b301640c48b108367022463c41898b8e204415787d080b3062417d81ad00b1062614f838682d7171c3ec4169801a0354055824d05fe1fcc2e387fa81a718ac06a800d0c6a034c1eb82c1051a017c020852f118e2e54414867d0fda09b45ee8039117e0f3c46240d3853e01043e5405f801a035405582ff03650036069805f001a0004464416385820b2a0a7c2e50ff10036069800d00be23240888168826307d40988a3e81a7017c07040c1876a27d205dc8cf11a601543b4800e80bf030405d800d0bfe09b4315805f001a02ec060862b0bfe0d040698519028e18a467b8089029e124c55b414f92421f3a069c00d0c52030462f800d01760304315816301aa0bec66b83d701a6222c4468af3020e1dd448c814f03d6201414781fb060d053e3af8b911045034e31580d3029e0bec3af826d18d62e442b1414f85f61d7c467882d0cba1b2c0b58cac81a70d042ff81eb01a6143445c40d3991e098c276828f0a8a07ec205897911bd030605d800d00821e943e540bb8722034c18d800d074618a406a824d02c602ac2ff80890c5603041eb814f18020d0c27f8493135202ec4e180550d961b3c36880650d3a19d441181891065053e200825b029e2fac1a140c1879203042518c0109260d0a1d1c00d0c520354006831b0c5609340b185ff074e010446388c1040213e41da8657020e0e8c19a857d0cc623121c2c8c5118e2e24414431b8722003431480d502c60ea418d8089070a1f1218dccc1074e0c74013824d02220804461878510e623043298107076a1c243688a3f107a0e8c18d84a10cea11c423589e717c90ea6315800c874f2224088889287230104164c5850fd9034e0b1800d01aa0b2406983d685972ba457940d3859624b4314862b07221fbc3fb87f108da2bcc08380d2872318ac16583858112009c12686df078e08043ea43378f9a1ef455687d285970cdc31582ca86e3010446042cb8c520c7402087ed117e230412682ca866f0104444431d8082231a165c46d020e20f2164c629054218ac05585ef05960b243f3888b1126223410083a485930a84164862b015617bc16583d3063a1fc416f88cf004e02645f1833181121b7a18ec31d0fee194446a431d8c022e3c3f742cb87a61f7c411882b105a041c236883d07650b2605582c907a601043f688bf111218ac4608629020e11b441e88c685930a842f740c1879210042ef84a309260d0c19b84570181058e06a800d05820f5c164816284c7))) (q (q (ReplayFast.packedGroup 6 0x292c15c80c30c2e186c41a88e305760b0c16283d705420a1c0c987d70dde06a43eb81071166333c64c803907060b7429f8817149a07ec3668a710d4e001c0de40d38542034a061c099023102fe05985c90c32315c47d40818b8a17240338901010217243ec85c91202096c15c80b314e6023430f88fd148214ac40c81171499020605985c9106e0aec04c81350c3e23f452087d9020e172415d8853058a220445b82b909820a7c3fd8289040202fc5be8a7101fa1b2c00d892301020dea033c0c30202030c03382b905761714084416382920712066c479079a033421c41098212046430b87d70166292c30b861b11c601045be86cf0cfe0ef43fc821b112a041c36687031606185c2cf823d02c60dfc23c8ce1079a273c5d9416387a2345c1598321178632642fe843b026705045128ab88233185c41a41098c2e186447d40c38b8a172403382bb106e0ae448080c314e6187c04688fd02121fec1008b7d022f0cec3674109906e04cc48040c391ca1884480407b88f21c5a033c3d702c6172415c80ab02d2030c03388d9119e31b40838c27023229cc3f7852d11ad019e0b485c9026a042430b807b0b9204d408482b90542185c09c811702de14b415087b90dde019c52c84d709be13d427587f50fce1fcc19f83210e6e2c620b7c5c9026a01045be86cf0cfe0ae415080af011a33f208bc8e30a5a1fc2084c5c9057229fc14381090b3e0bec32040c38b92030c46c81018b8a185c46b40c382c605a40b78617018601ee083807a8187058c0b782b90b9204d41508617050e0bec05580c304ee0e3a061c16302de172409a861702d2171415c88e3106a0b0c16288b302ce0a84143819318da1f5c08086ef018629340fd89f90d9a1b3c0d4838114de1a9c33f8383022d05be0b485c9026a29fc2e488e5106e0b1416188b70f220ae40558287051224ac14a816f024a1fec10d820101fa225c5be864d13c61b2c36e88f712520ce4271817882df13043ec41698b92188430d829482c71724059816318ae171447d41638c3e18641ae41358bb2179442940e381b6038a08dc89f023504ce12d84c4826309345bf411b90ea1e1c4b94085847e046c0428d05050d021613c829f010a1f6c26387d68247094412183d31069046e2f287fd098a20e208bc1bd000e02d2080c067007a32b41df40fd967628345b840f790020a4c17540e1840e1ed206ac0b3013902de2e1800081671714000409d9a261e9a02ec5c11195000601780e10001010610081fb0ff207ac40b40398bbe0a842fe4001805e232408888fb007218bc0004039805e038401788c91a1a00be01c802f195900e60208585001a0274020803900ba2b6c4e282230bea29f202ec0d5016e00e4020800d0822027404486df0c5202cc0558c01067e03f419a83d3079200bc07b81010402017432983d70d96248c48b8bf10c0e20c42338ad4820323ac419873311e5017666182fb0402194c36586cf0da21b4c491891717e21a7433a887b106223a409981cd00ba008433289e7026228fc01a853f102604b40cf40fd81fa2382059c02f0072010404e800d15960f2409185bf0bb617742f88a15070102760068041016e00e401780d5015617bc1e98117020218a42858be7013a02cc09a8b8f11aa046c10083a50402194c36886750d9e1a74365891712461b4c46888750402041c17d84ef0266073402e80210cca279c0988a3f006a14fc406812d0392072c0ea821e826b0354415883304020862059c0d5015600bc02085ef016e0f4c08b8101013a00e431488cf05be20b453283310611027602080b7007200bc00685ff05720b1c059881d19520a1c09281351976126429c809c826b18a424d884313ca027208bc7f10fde2b1c3ef4101807218a4020808901aa02ac01785ef07a602dc01c86df022e040409a816311aa23cc04c87c91691058e1008b890ca629944694135905620cc418846d0805045e2ff83d3119e02cc16f8ac5105901de208807682030b1c3de40fd91be2e2441640f7816e00e4017800d0bfe0ae4059881d1952034e14380598252128a020c0d3016e003401c80590c52102406a868b049a17ac02081d9118220a462a850b058e080432986cb1246245c19440d3801a016420480390d1617ac06a80ab04b60b8c4a98adb052e135c045804118aa230c4628b9f040215f420d880a80b3035401c868b016e00bc1b88059008222fc41482c7074a0804314831c816f18ac01c406387c2017e19383808073018c02f800d007217fc17d80b7036606e4195863d04462f5a05dc33f014d02de05b829107ae0a4c0208540816f17fc06a800d0072102402f818905f6034c02087ed060e230202fc00d007200bc06a80ab0c6a02dc148829306320f5c02f811701121f443dc8201017630a45c480fd067e03da05dc25b0a860a5c0e8405f8c6a02dc18c811105220f5c14987ed00be202c3e58b9f0d0a313205bc00d0072102406a80ab016e02ec285833f12a603da05dc00d0c6a00e405b8117020202ea08bc51715b627144c98223195d02ee4dd80bb18bd040600680b7011218d45ca8169022e26ec2e388eb020223a208bc25b005e0ae41608a73046a0f5c0928284816f01040068635007217fc3f688c7016e23145598c4c816f1adc2e38829172a230a01cc00d0bfe0bec05b84110072062406980d50ac6) (ReplayFast.packedGroup 6 0x23c0b38037051a001c30d800911c620d4020811911ad01060b3808f006e0a34004809b0166292c17d80ab01b2205c1df814305ba010430981030bea155c64c83cd087224ac078835b06b20bc40f081168207050c07e404185ba050c0b380090c32040c6678c990bfa0f3423c804119c210e419f892b15620d6c1ac81e3022f082c0c541038286155c07e40d98166023c01b828d1496026c1e8828f07ae01ec68b81470a362f0c06c409b82ce02cc0478a4b006e0a3404d83d7051e205c3eb814308320d9c16e8567089a036464c81851535026e04788950166292c01b828d000e0f4430d8619077e238c47d81fb020e0ed418486d10da619d43918aa9147223b421d814714de026c2d540b9879a11e41fa408f806e0f4405585c91202023c58783d70206022a047c5c91202023c47e8037051a001c41b8cad0ff6080405c88d914b6248c36586210ca6239205cc8fd0ff6080441b80070c422394083868306122f2444b86cf11ee102433f850b15c2303204bc2011791023e2e4861f120100de0598037011e093412880970ff9023e2e2808e81271bec40d408f806e02cc04988e7011e23fc05c87fd0436226448180ab0b92241408b81330fb6047e12d82b3023d04ce12d8adb149d045e05980370b92241404988e7011e23fc05c87fd043622640838007060a1b2c491883902d2296c47c88db0826293a07ec1c50bf902e60598037012f024c0478903012e24143d287da812f00dc17d85eb0c79024e23f80370166240c2e48a40811f02cc01b8903016600dc2e48629120901f649a85ec806700cc03e4037815600dc12680930c2e023a049c03704a2093411f80ab029e023e2e4806680830f3423c827e806f024c0038097006e1b7c05c80fc806f171404982b3012e02cc525800707a2045c30b861911c623ec00481070082086c18288950d9a1b3c36886d30e0619fc33a87231a2e185c1598037102e05240e28b16806f186430b88fb11c60ec415980091aa20f4401b843b0266333a01bc1ad0566185c004861911f61e3c43f88b311c617ac05585fd161229bc5e18425011e23d4249850116c616fc01b82ed028205845bc812b0c2201640d5408f89c625d42d28577011e244a08bc09305660f4417d80ab0c2e045c13b8914822f025c049861711c60f4468b8007012602cc52586190c2e23ec08383050da61c8c367867f0d96248c41a82b3028e045c44a851b01b217d45e1816302f205bc46b4179927e20d20b7c0ab079a10e449583fb07ea0d4c4bd416388f2296c46b40d98bfa03642564117828e041c15980b31496001c1e88347147210ec2fe8b170a7e205c0fd89790137135c1fb40978c36024e00380ab06ba17243ec809b04b6040c29588531032045c0fa862111ca041c18086cf0cfe02d401388970c3e23f4049829717d9024e00381f5020e0c04367869d0cfe02d4013889700421b2c35d825b11021e4405988f709c6172c4778adb11b2058c0468097012608e40a5827b176a065c0ca858a82c7041c0fa80070501045e2e487d901360d7412d852b103202ac3fd861f11fa045c4728a4d0da219d462e8897155223bc0ac8030822f18841ae409b8b920d7400388370c422394083811702c623f43418305112e1b2c491816911ee142c52d88d908120cfc04d808d0466052c503871882d3001c50241638c3e0d7208cc09915ce296a08bc5c906ba18844728107106e001c3fd83050d96248c38c826d14b623645ee80ab152200c2081c5e505ce0a7c081410198222a92061c20109ee0d7a004c7f904ae1062003c0b30b92001c48280c30bee0404059800705721f6c00480b30b92001c4828a4b057220e415d88550dde14d46488321149d04262e188f08187001c05985c9120a0ae408080c304b608d408485f906c504264828a4b145a17f2080c00701662862067c2b30bf9030e00380b30b92241415c8839057621546368039019e1f6a040cacd00460202003c0ab0b92001c126806704a208fc07e82b30c2e1062033c669098e1fea003c0670c2e2ec42e280b300ce001c1468a4b0c2e0f4406183d7051e205c16e81010702113468b410187a2155c2fe81631a2d034e58b8d16818702cc15c80671496030c1f183d118da34b406940c380ce030c2e280fd8c2e1f5a061c00700ce0a340618279051e0aec0598a4b0b9203f42e2861707a202ac46b88170272033609e81c50bfa001406689ae81fb185c1e88d1081870f5c0038067051a185c2e282b90166292c63686ef07a2033c2fe8bc31a2d00de217803680cf171403340818e5e11d2033c0070b9224040338135161e0aec41b40678b922404003828d0fb20ae400482b9106e0aec42982870e321bbc033853502420e040948729072a174c25740678076174c394400780ce02042e2800680b30acc63682871a5a016205fc53903be1662003c0bf000e185c020861b11c6041c5be86cf0cfe02bc1e882b9017e02cc52580070c2e186c471810700822df4367867f0b92023411b82570ff2354406183d7057a1f5c046823704ae08f4368867501560f8c30b88e3020e010443f88b3056603f422985fd0a7e040430a85750b4e0eec5d64101885e049c2df40fd8ff21b4c39188e3006e185407e8537177103f664c80ed8642345a061c10704f205ba01bc46708f6122407689d9087600da003c0bf0166)) (q (ReplayFast.packedGroup 6 0x65e0b38196878f0f14471862d11c90f162b589548783099c26e43bf89f6173a1dec55906350eee24b8ccc876f059403143b3824e08d219cc15f06710ec62a98c74835f06d40d785a4875f068437d80c8875b0f242df43a983c2098425743a78c6e174419143a587fe0fca1d1c1f70b490e4615d8bc8817f12d405f419988c206621c7cbf5033106260c481988137026c0cc418d831a0662054c0a9033103960728198870f280c0cc4337896a0cda032c06503310e16629819882ab05540cc437b94a20662141c283033107a60f4819886e712d4490437188fa06621b3c4b508790d96261819886c734ec0cc43619a7e06621afc66303310d6e698819886b333c40cc434997da06621a2c96103310d0e4528198867f331c0cc433b88b6066219cc8b5033104de09b819886632f7c0cc432997c20662193caa703310c8e55b8198863b30340cc431b948a0662183cb4b03310c065f5819885ff284c0cc42fd96c20662178c65903310bb65bd819885d72de40cc42e58e6e0662171c48303310b7e5598198859727cc0cc42bd940e066214bc4cb0331056e0ad819882c305840cc4295867e0662142c593033109fe2ca819884fb163c0cc427b893606620afc15f0331098e25a852484c313fc0cc423b8a12066211cc503033108de2878198845f142c0cc421b8a02066210cc5070331085e26a81988427134c0cc4207899e06620ffc4d1033107e6266819883e716440cc41eb896a16720f0c4930331076625a834483ab12d41a141d189fa06620e6c149092a338a0e1c4eb0b5106fe00380d4837b0ab458b4037852610ec01b41b98a2627520d9c147096506c616b822e833f17ac6ab4199833223d42bc85c5118901061e583db008106660cc8579118a18b40ff41998332219a0c3c25f02b2061c05041998fa6022404188c5000e1eba0cbc4c7001501062de8040832b1704436401395560544009418d805a143c0c64189892628820c2c10310d5060e0a0818282f316f424e806282df170c3e84169840606020b1c2d10cd9053e2ab8d5282671714435411f8b8221aa08ec4e9042504663af8b930fc5045e4a3832c820730b462540fd8b92312a07cc5e7037d03de2e0800081e3272c06a40ed9a321e72075c2b1027a26bc0e540e98002233400387b681cb142450140d988022142069c5e70191033e494811c819b000440b862d100503062ec80ce81770aec50240a9828227ca04fc0e90151026e2f08846812f178c21c409384aa08d2040c2bb0aa100c6005800700b9002e0058617001300242c2803080fb0f2c1c040678aaa350a004c00b006202ac004826114ba098460b8cd900ce250a004c00b001201f4040408581321f32040c0850fb101f60058031001201f41eb80810c42021436f8c130f7a023e15d83050d96248c1a4408584da157a040c0ab080209b460b8cd9181101f60058217001100c600388cb0fda002c00480070bfe09b430f8143042e231c61983d7006225944144031800e0aec01888bf14b6248c3658305020e2612018c2bb000e21cc3c2889b07c62f744448985020e0ed406083050d961b3c36986bb0cfe1c8c13e827b016a0394247842908ea1114040871303321bda005c00701d5002600487b90016002431086170062187c3ea40678c261312018c0310f9d00de2a4807d149900c600387cb0fb21eec149854903f62934368826d0cea2fa43e283b5155216ac2d387d109ae13842ba8cc9150a1f4a005c7d70013002430b8031000e002a018c089000e232c0188009189a0bec130861f0a32051c6378c70806300c430b8008806300c40038caa806300240188007006e02244054037800e00dc04488ca806f001c01b810705260c143658923011202ac3f6826d0b8e296c46188bf045a2f7404f403785760f5c260800a8063001c004800b09820f5c07b80310c4220b2018c0070156188447288c1101e0aec136861f17d223840fd85c706062374365803112462a42005c0890fd900266768007816600dc1468009000e093412887fd195a240a003c5c50166002401b800b10aa0a4448287db000e02ac48187a50c52290462b87fd0d06226404280b3001200dc0058855052224143ed87a50ffa292c5208107000e0a343148c5704020c2436589230d062264147881b015620e452d809711b623e4204850b067e02ec2de83cd1a7626bc07e400b801202cc3ed85c50166002400380ab1206002c52587a50c561ff4473862911fe1a0c44c8067010b04cc08f40678166002447381070ffa23fc100800706121b2c4918683113200dc14680ab1072025c52d88f911b6142c19f8409017603e42de892b19622ada005c009016600dc48282930125002601b80b301560024121824d04a2048c11f808507ae0a4414780670016053a042c2e7010900262e2800880b30a443df404183ca12c2004c08f0c2e1f5c00487f90166023c5258037051a001c1e8861b0c32238c47d810704020c2436589230082235c52d883500b20f5c147881701a604f40e2405985ce0162020c0b3011e00dc14685eb149600241e880ab00820f5c14780cd102d0106047807b016600dc146861b11c6041c00487f91496186447d800704020c24369872307a20bec0768381008210ec244846701361c2c29c8aa281370f440558277039e345a020cb091a2d002604786170fae) (ReplayFast.packedGroup 6 0x34531409f82be0d12008c14114ae004400085dd0bb616e404f8bd110d62bf428c8a1e813f0294008809f0bbe03ac155822719a6099c3fc8311033d03ae2ef801107ae295c00085dd0bb621ac57e87e3103e040c68c85650f3a0bc45c98b8a814b295c0088001014a21ac2f98aca814b0aac59e403f85a60b541da834b06a2009455540118b8a02942b285b9002208fc01f84ad09ae027c52b85df108a1fb45df8bd10312231c42f8ce90b9d004601f85b9014a159404f8a570bb2177c113899d051a0aac2e288450fda217c5df8189118e0fcc4d18245002220a201fc5c5014a16e42b284b10726295c04f84ad09ae03ac08d85df04420f040b38a470bba211442f82c10b9e1d7448c86f31016072c2da803f0f95046e11382b30f9606fc32540eb847e093c62d40a5813e17742ed85c50dd1027e04f85db0bba0cb42dc81410961027e2ee85db0aca0e0203cc5c9103101260418049055e066c09e8133044e04f404183d10346046c3f1813d01060abc1e880d100f2167c081886b04ee06544d780eb0392242c1068125014a027a03cc079029e30da0d1cc370df60714002c5eb0009046e55a844d186d032e21788a880f303440e580790391027e2cf810310d61bec157812503460e0436280cb032a17f40cf809f121608f2065c465032900fe24b86fb094a032c01f8381148e1a7c03c80d6807f191c0d181d7039200fc10f40cb886e032a03cc4a500f2046a099c19b010601241578cad0265067628a8b968337020c02483d1000e03543db813d0b921ed42ec81c5179e1b0208dc19d00b501263cb80071005003600688b70092172444d40b3845e175a04dc253077d012e1e4809b03c20f52024c0890f8d011e1298a2280330a541d2400d801a2c7c0068019085222ea00cc01910b60dbc1b6836b0096012402381110165006620b800d80320034215885a801b11f41b7836d06d6012c0248047001a094420587a2801b00343ad872307ee120a006c19b001a046c1b7836d06d6012c02480470b9e17142e184e511361e2c4e28884833700341b7836d06d6012c024804708762da42e2871f113625b422f844f0b9e170c1c084d709ca1e2c24a8413110900663f481c30032093c006819b0b9e1d4c49483f48033216c0d988af0fd2066c1cf83a10032180c31288ba8367216c3f4819b0366006600680190ee1070e459847d073506ce006839f161a187445d419b801a139c27188b30c5222ba08dc11b1166185c15188ba823700341b7836d06d6012c02480470b8a226c08d84d709ce139426f84db0fd22214457878b065615640d9411b8336216c44f811b04a2120a0cdc89f001a0e7c1ce83f9001a137c31888ae8237249c1cf839d190d006633983f4801b003400c88b28167226c0448b80801b003423d401988ee02cc442800d1176186445784f508521a1c08d8b2d03361d1c3a6801912da1c8c2e78ca307ee09143f487a306ca2092006c40d0b860dbc1b6836b00960124023878b02820dbc023804b06d60db4024878b08fe0dc43f4800d016622141de88af09f2081429f84750386216a23ac5dd055611d42fe447f9166000442d826912610dc60598885028e0dc40c488af0a7e0814206c8b300020e6e316885a840b0e7c1d0839b09ea2e92006c36f008e012c1b5836d00921e2c0f0800d0fd208e40a384af03120e542a98380801b02cc1b7804700960dac1b680490f1622141ce839b001a216c3188931115e08fc134826709f20812006c0b306de011c025836b06da01243c58885001a13ec0e188af046f05041de420591661e8c01385cf0ce20d3a0e1c205023708040fd87e90506201a059c40d10b611fc1d0839b0166135c10c8237043622bc3f488a7049e070c59387468167046c059889b08fe02a423b40b3881a02cc42d411b881a216c08d889b000e120e3d1836f06da0dac0258049008e102e0418b808237021c45d87a30852103442d83f70e361c1423f836f06da0dac0258049008e0e7c1ce85c307ca1e2c08d81e105fe2714209840a88ff103442d847d9166000423dc61711751036206862d116511d6227847488ef170c45344758b8a226a206c2fb0d0e105c1cf83a1073625fc21d82fb0d0e0dbc1b6836b00960124023839f07420e742e2889b0b861e2c4e28aa1113d0e9e31183a680270e740094131852604c20cbc0ab032d0ede20683b688e710f456c446988fe18f2211c47f0845118623f863e88bb11fc32043c388fe0f0a22dc47f08f50f1624883c48897112c1e2444988920f121fec3fd0789115622a83c488b311641e24115822a0f1222bc45d0789114e31d83c4888b18d41e2443d88ae0f12218c62f078910a630d83c4883f18e41e2441d8c4e0f12203c4070789103e20783c4883718ac1e244198c420f1220bc6330789103620683c4838708040e144138aa62752205c44f07010bfe2b282fe876f16ec2ed85dd076d100e14a81fe87ff105c1e243f98e7a0fd21fbc10716490fd61ce83a109750fce62788c687df14c401d406585a20192108c27312b5082e108820b00b50fb614a80a687d7144c4cb40e584f6056c07243db82c204aa1eacb6306590f4e0e881e1070d0d6e180873f06b50f3e120837c878b15ac46085c907890f1e13d8947075d045e0f0826103f20d8c172860b022e12ba1e2c3c710c60f140008a4111c5)))) (q (q (q (ReplayFast.packedGroup 6 0x5160a2807880070a9c09e861f053a0f5c0018089045e1f543ec810708760a442e38bdb0d9a1b4c3b187230bda28e429f81c714fa1f42168c82f111e0aec384400385a20a9c2e681ad05b6000c043823f0017002c3ca42db8f720b462e682a7032e08ba14ec29d0bca068421683ae854f0a9c61742438f6a20dc047c1070486023a153c2a704d20da2165c8410b450b0e19182b18a6207e2156c26103b906ce16c81b304610a96494890e853317b449a83ce850b1f440b7816b0c5a1f5a12ec2ad00f1083e1e4820e8483097416d8d22843b11ac301420f87fa058a0edc01108ae2f3a0dcc27b02c20bb40dc407d802201f419f40638822018a0c8c8bf006620a207fc5df0022212a04ac0ff05b20252079c0f308b5054e10d803a81cf0b0c5d340df9252054a04ac09501be11c4073402d84d600b40c841c38a7e12a425381c30b4501e603c85c503b505761c5838906a101d612f823902be057409d8074835f125c0d741dd83c207e419183630a620bc2059c4110165033628b8be680f3076c03c85eb0199076e1dc880a819b205c40c80cd0e61064628d8190839b2cac3ec41b98682085a061c24f018506960008a34822706fc45f40c786e61f6a02fc05f03a9026e17386ee80b733e4019805b082e1f0202dc05b0f26092c4f88753058e197202dc0870225011621587b8806700cc0ed82d1058e11b42e085c507ae347443688cb053229243fd82491a4e1ed404c820f07ce1c143a9809b0152225a019c1db05a20f5c2e685ff05720b1c2e281cd0b8606e42cf84610536177c2368287008a00cc01c81a902c90116461837117a21e9c3f6824b013213dc1f38a890b9d00ce0ed82d107ae17342ff82b9058e17140e685c30372167c2308c7b010e0a6c29a85df050e31b45e885670aca02241c080c7008a1ca40a081a5061e0c44165805b078600ca0dcc5df07c6087443488651382217c0f081d1037200e40ee834113fa0a1c13e8125042508763188c6684130784256412f841204bc32241cd839a092c04c820f88da0f9c386870512961ae43a9876f0462173c25b8b9c839b076c16882c7041e09240a884e70b9e1d4c4b485c507ae087412082850b860732107c5c503b60b1c16883e305721a042ef81dd18da0a1c09485bf041e34b2142c267129d090631887b083bb0a84155883a83b7077412282490496076a11ec5c918fd08be04389ca841f021c3ce842b0f29076e2e085c30b8a083c0ed821d93161e720edc1db082a1e520edcbd103b507762368b8f17961d4c2e285cf09ae26dc3ba87730d721b9c11683e502960cd425c81dc841f0fc43da41dd83ba07840ff41f18ab217f20eec5c303b71eb40e6c087118502c612889f680c302bc03080b08213077440d40139072220c0f8820300260292048c5c11209004e44c81090132236c27b801b0122025402b875d0eb61a8c34781db029a004c1a68a0b062e2c8c18f81f7119a206c1e483fd039a08f41f041db89ee2ce40fb881b0b82171448281db119903ae04c809516a603aa0eec5cd03ba244407441dd84de2dbc1b441db8022159c15885fd191a0f7c0e641cb84c207841034169804205a20ddc22f0b3e2c6c00380830f6d06be28d89968333057c04f8239067231640ed820f041604ec10e418d857629e2069c1a901a5062e52a8a350f6e001c43787db055209920adc08d0132066445f4149848208c2090c29305220d9208ac30b1191043e1bc832f1571035e12a80d185521ca2065c251006101ee02e88c880e7051c135815b031900c60b3803080e32c04465406d851e15ca035c14905f9014e14281f305ed014614882bb0482294c1be404f919609644d240438b82232201ac37706fe15b2002c0c50dde17a401a8005117a0a92002c035051a001440582931196010c068802901ad010e465828b009e014417d890b021e04540398043024a014c0908039044e01ac03d839680d700e42e682e708c2156415f404383520a2a01ac00510160a3c42282931196177c146803500da22f201ac28d000a202c14788450526232c2ef828b035200d4146800510160a3c42282931196177c14581dd0326173415c812500a604840948039044e020c29f83990d9208fc3d380430dd2013c037807100d601ec1738257119a1fb425180cb03ea0c2c1e685cf0eba1d6448c86a90cea194c0dd83c513ba06bc210857d065101ee3d3823f0b9a0bec414827705f2062c214807b09ae041c1cd40d1854a035c23286e8800b1bec14682b9108a0a444658083134a04f40e2823f05e6095c3f6800501f6242c06881cb0ac2263c46342f38f4e06b417d882905e6176430c84290c26118c20288c7020e10e41e684eb0737284404c88be86e3099c394436f83521ba21b6c3ff080e0d021b5c2a114dd0d962a6880a861b112c22c8380861717340b38a1d09ee231c26b85c111960a8e2ac803a8307125c0c1429f810e1eda11ec4550892324210fc21f045f0224466421f800e2c6a106c38f04de0d6a017c2770fc6173401742058bbe0aac6428289061a348200cc3c90031075e100830a80530a7c01441c38aea07e2030c0610219028e1238b8a801b0034051410b801a042a0d9c00d1235068e00686a4821b0034086419f801a2aea0cdc00d0ded053e006866a82670034333404d801a013208dc00d0ca903ae006864c814b) (ReplayFast.packedGroup 6 0x9243a98923037a004e0a887530492248c65e804d012206ec0a882490ea6248c65e804d0f6e08c404c87db09ce24a450282cf04522804166875b0e461d74351821f02d2053c38a806b033602b40c08013068e03aa035c15102d20ed4075404d809a05d44e5804d82a209243a98923046202642738929011a281415c80bb01e615d4026846700d618542dd83fb066a12fa035c8610c3a01aa026c1bb049205443a9892319a2139c4948a05059e08a45008231197a0b3405d875b0e461d7435182790b9a08340ca8625009a139c3ae875b0e4609243a9892303760544118822914020b3435189290406170447e404d81e60544273824901f60414056804d026606040bf86ad042221f409742118b42121c21d84c9011233e2106c15102ce08a430e8b1b04ee1f0410180ad030205fc59f812d056a089a101c15102d22b3407541bb8b82054412487531246281465e80bb0376083420b89048377080c0dd420d84921d4c49180bb02a232f42e08203930e107443641dd80921f02042c0850f2507061248753124602ec68c41bd82a232f451a41bb857626f20cdc427091903ce27382490b9e0a943a940578afa092425e894900ad02fe1448287017e10cc0798614804b0ed45368203004a16aa0b8c7b30c2e18b40b84177837a01e20bac5c50f4d05ce150813882e31edc078879c82db0864193415d99461d543c0414d962e01e2089c55d00f1040621e85fc81670d3c192834a804b0cf455586db004a05740cd4017802e13c40808113153a02cc4788033029a114c432414d802e04042788113016623c40b385cd029a022402d414d837e2872059c01702262a7427880b30c3223ba089c0170b8205440f08101002e13ec26b814b02262edc44b8387113200cc218411382a2005c27b84d7022623f44cf801103c22754597811587960cfa089c15103c2040400b85cd09ae052c1c3814d02262414019845301520454003886c829b05b4089c15103c2052c26b83870202005c218803303761f6a080c01709ee13c427d815102960a741538101170602cc0a6888b11b20d0c089863110c1053615e8237112d040627884d7180e234413d84028167170400b406b8b82236200bc1510202135c0bb82690bae107c31b80b305f605c4035817502e6052c00b8c4105de13bc20481c1117e2fe43ba4017820205dc316806b17520544080817703ba0d1c20f817102ea05cc0a6820d013211b423789b902f6041400b420d8202135c0bb82690bae0774204862d18c50776080817705f603f607e84f9038d070626b88c3119a0bbc0f081cb080615d45ce88be816705dc0a8810100d602cc13484d70c6e33240ee8cc0816705dc080815104d202ca0bbc171020201ac0bb81030156063e0748001122105de0b880ab02a20404035817502e6052c2cf84ef09f2063c156833502ee000442c82bd062a21820bbc86f113202a4074417180d605c40bb81c1053d063e478800110c905de080817102ee054426b82110f6213bc27c87ad01521e820b8c1770202135c0a8818f000205c43d8810304e628ac1ad8cc082e3063c0bb8151020201ac26b814b09de13e4106841f02e21eb46608273145505c60e582ad0aea05c4139873f0bad05c615683350f420b7c0b887a8841b063c0e0c00101d9063e0bb8151020201ac47f87b709de0834478417782a20404035859f02ee040c00087b709ae2f644ae8899041a13cc65f41778c6e04020b8c46d1541040608088ed09de23ec0358903000221ac0c78631120104060e0806b1206000443589010c62127c480806b12060004435817502e605440a5816711f613e4404817108da099c1ec8099020105c64808001082e21aa09fc44d00f101ae0a8814b042601ac1e988fb09f2225409f80a911920386003817680d704fc0a8814b09ae084c0f081ff066a081c1e985ff02ea05c40b984190c2e183c13f85d704de056c00387b10f6a038427c87a1057a1ea4115853f0a9201ac03c422b88860a642f6822b0e0d056e0a884d70bae09bc0a581e1040e182c30781ff08320f4c2ff817502e205cc17980a902b61e9a179c1e106820eb4177c8c709f222220adc107015229ec0ad812114e109fe26b873f0baa332413f88c70f4e29ec09084f9020e29c40ad888884ff1cfc0038c46827f084c09f862304fd0b9e3e284f90fa909fe0a884d7029607840ff833502ea05cc08184f910b20af4430831501d904fe0a884d70296084c0f0820704fe0f4c47d886b09f2225417387b305de04fc480826784ce24c209fc4d70bd617241bb81e11192054c4cb813f0ae10bbe0a884d70296084c0f0820707a623ec27c889504fe326417780a911910bbe44a82ff1a190b9e0a58213093e05441e988fb09f2202404c84d703c207fc19a83e90296084c24f815107a623ec27c8809013205d40b98c108427054426b814b05ce13bc10988fb04f60e1a109c14b02a2135c17384ef09e60bcc30f82f711aa100c14a84090b7a0bbc10942f785ce13bc27982f30c3e17fc0ba817102e6188c081841918ae0bdc3d8810701320c6453842f782a20e3a001c00300f10bce30f889285cf23b4173862310c90b9e476861f198231ec0a888c3000e0e3c3d642db800e1eb214ec4fb09ae0a7444788d1153a0a540f98212854f236c47882bd11310a761e98b82845f11b42be894d1549)) (q (ReplayFast.packedGroup 6 0x1f0401b87d700a608fc4f88753124601343e580770f7209ac12b87930f7a04dc3df85c101021f643e683c904f616fc2ec8a5708c2083a03bc0370faa014c02687cb02ce01dc111808704ee09ec0b483da80ef1f0401b87d700a61efc006828d04221f640b7804d0f960784008800907be053200cc60708ce01343e580190f9a26dc1db8100801b080401b87d709ee08fc4f8875d0d46246402687cb0ef2075c3218b1d0f7a09643c9800d0d2e055c01387c500df02a40b74053806e1f5c02980770389014e02987b90f8201bc3df876b01160ae415d87bd02c208d2045c1f5006e1f5c1278b6713e101be01b87d700de1ca40b7406f806e01bc3eb4053806e1f5c4b3805300df0a8467c40538f82259c037808b0faa08ec3df813d011e1ef41bd815f02aa03d4029827b040d023e02687cb12ce0a3404380370fae091415d89f10eba24643c98305020e10c2045c0370fae01de2e081cc80df00dc3eb816f0f8200dc3eb8967051a051c02887d9039a34840fd87bf03321ef41228643123e27c2031c0510fb1017e5558abd0215016609d823903c21f5401b87d703d2062418b855306460cd414a87c5076a3352028c037066501365d88037806e1f642e6862d0c2e016201bc0370b8e1f44026826100c601443e58cc9022d014600180370b8e1f4402680630c461f04149830100be012c3ea854900a21ee40fb800708861e4c2f6838f0ece1f141738675150d018e2e387d1009a00dc61e826100963324156405f809610641ff840f06da0d7a026c5cd009a106420f805983b61f6a026c04b0faa01443dc84e30b8e1f44001854903ee00dc026879300b21f6c31187c10262001c36887cb0cea2a1c06687c480b3171c3e8804b0faa000c2a480510f7207dc01b864f08ce11b43e68adb03aa17244a187ca809b021c61e403784de096c02c80370fa2185c0b54037806e01643c980510f72012c3ea86230832185c3e087d9000e000c09887cb0d9e045c372833501522af43e2403780b21e4c11f805100961f5400182690f82001c3e586170fb2171c3e8804d00ee0cac20c81d9006e0362026c0510f7201340ea8c0080b317343ed800104d21f02028c0590f82173400087db032e1e4c04380511a5d0166142805180a2107c5578c3d00a209c428c8623028e012c60b8cc900b22fa4063405983c20c041d382b105e1014628c85cd0f8200043ed81970f2609d44ad86170955012e2cf85cd0c3e014408180010fb6167c02881030c3e012c2e6808901d10146134859f00a218dc08140518006187c02585cd00021edc2228629120a03a464d8899020e1734000818b0ffa093456881308097187c2e6859f0c6e069408140498f6a001c465403d8a2a1362004c141025e12c2001c003001209bc1348049007a185c001861f0122002412d826f04d200d4110826d047e084c02588cb10be1fb4083820100a222fc04c818d05020f5c15c85e50329014610980030012096c13482230ba600f430b861f0122012c465826d0fda217c100810704de00d43e581ab07ae171c1c888c303c22d8c0d0404b801209a400381dc807b000c004826f04d2173407481dd041900d640f8829000e1e62004c03d000600d4004804980921e9a004c00301061f2c01e803501da002430b8d14807b02ac001808b015a0712001c00304d200d65b681c4800730bc00180098b9a0422001c0870b9a0224037803d000603ac020861700a1000e01a80590c2e00f410980030c3e00242df85e10096174407581a100a31f642e383128097018c4a983e1065a098a01ec03500b200f4109861700060024028804a807b179401e85be80a301641e4840101b216fc05385e100bd012e2e680510016187c30b80090096084a01ec5bb007a080a037c1970f2501662f1894680a30bec4e380ee809b1f1419b8792806b002410986170006021c01a840101b2013412d83b312a6184c4a1835503a9013620085bd17fe07540bc8479017224ac04b40358b72173400482130c2e049c094849701d6021c044861f011e08fc12d826d0442002c02580bf01920ba401a804d00de050a025c7d907ae01643de804b00a21ec2047c213038a25c4146803d07ae090c5a7804b811e1ef2004c00904b6021c13d8161069208d430683ac8013084c10f85eb0006084c10f85eb0b9a02243de80870f26041c091800904160f5c0c687cd0c3e0f2420080d90faa0fb418b804b0b8e0b42105c03d04150636148818c843f185c33042138832084a105c5e504150126024879284330b6c43242138b9a084c0008a550b9a107c109800100921f6a109c41f1a3217340ee8c2f041903be077879884230a443e04109800204220d0c1a109590836074885e83b700043e0407983b601e2027c04f00f106760ce807884170f1c03c4203875e01e20d6c1ad07e50796105807883930cec03c4041808201e20e2c36900f104de09b807883830d8403c406780ce01e20dec28300f106ee0e2807883670b7403c41ab8df601e20d0c1e500f1066e54d8078832b1ce403c4181888201e20bfc1ad167d05d60d6857082d3068403c414f835a06aa0a1c1c900f104f60d682b68267158403c412f8ace01e2075c13d00f102ee0a18078815b0abc03c4091989223f2035c1b30465013624580788027139c12485cf00260134035861d1a4d01ae0e08012809b) (ReplayFast.packedGroup 6 0x1724436807d069200d408c8b9107ae073c006407d847e096c01a8b91171e0f5c00682b9094634b4242407784d203440064063804e016402884e3030a018c037c04b0c5a0242031c05909c623ec0288185004e232402dc6311a190166013805909ee014426b805b10d2018c151886c80c7173408f405b89ce016427b84fb004a135c4cf805b00c601dc037803a80ef13dc4cf863116a101be0f085c90b5a05b445f80331052035c00640638c6224e444b405b89ee114c4cf405980a213c443284f711d618c468e4051804a00042788059004a0bec013805080b3009400084f709ce13ec26b81e100c6016c02c889311fa0bfc209807c80b30094031805b0002139c05484e709f6225c02c830680d30064078406381ee009202dc001037e0c2a02cc32b038d0126024886c80a722fc04c882880a321940df88c2809b07d40bf8868808f207c4148111106500be000886a801700bc137800a808b185c012402f804e1fb40228729141d002e2e6823f04b609a401787e300160092022c2c900821f8c00389b480830aa4006403f8a8e3292011c1f70a92008a01bc2b30019009652a85c5146e02ac012818f10dd009e044800c804b240c134800d05521ca44788089192d008e27c8a868033020c006c0370fae05bc00682fb00a21f643258018803b0c5c3ac86750eb61a3c1c681c2803300943df80510fb201343e5801d02ca008c008849f006e1f5c00c89f10eb219d43a9891712da00343e18779082e17f430e853f0aca2d143ed8c2505aa0b4c212802709be15f429082ca804f01343e5801d00a21f6400881650bfa159408a8c24804b01443ec804d0f9600740b28011093e00dc3eb801913e21d6433a875b0d1e003414d861d082e17f40f887db0a7e2d1401287b904821ef402d87cd138a1f144e98058804b01343e5801d00a21f640088165001a0a6c2fe8565184a0f2c24f8b450a7e008c30e87db006e1f5c00c89f10eb219d427b83a30afa0cfa00ec02300a21f6402687cb006e1f5c00c89f10eba1a8c2a980530a72018c3ea80250f8a0cac1d8815315721ee426f812d03ee05f400e8046804b018c3ea80530326003402887d9082e149c01180370fae00644f8875b0e461a3c3ae86a30ea6245c35d89230f861de402084f5004a1efc155861d004e2c243ed87bd08761d0416a857d008a25dc4ed8b7503ee00fc235807f05ea2c8c4c64025806e1f5c03187d509ea01443ec80230a4e01040068417003227c43ac86750eb61c8c34782fb0f861de414d861d16121f6c21d87410b0215f44c88c1d0f9a037423580590f72009402f406380a21f64318800c80a7003402887d90022154c24a8527004614f42ba80530f8a010431887d480a7125402887d90022154c29e8575009a1f2c01b87d70762054c3dc80f3008f009c3de4041801a105c01b87d7003227c43ac86750eb61c8c3a989170f861de427a83b50b4616a42a581fd03da18743ed821d00d22e0456680db0c11009e00682551261008e02887d9001a0974011830f0389008e02887d9009a1f2c008800d02ee114412e819a803b052c0a881e10436081a00cc04d0f9600dc3eb8019006e1f5c00682fb047e259c3258cf880331ee404382530f25003601b87d702de00dc3eb8019001a04bc67c400d80321f0402687cb006e1f5c006801d0fb6125c0a08053010e12c4256804113e21e4c18b832b07be0f7426b87530eba1d6c3e289170cb61a3c01187bf001e0b043ea819d0c0e119c3dc802715ae011c1a880fb07560f12011c0f90b7d007600c8497009a1f2c0a080410302165c2df401980de1ef401b87d70f82014c4f8875d0cb61d4c031800d009a1f2c3e1808700321e4c0a087b9020e17040d780b5015e1f643e283bb09ca007401187d501be0292037c0370fae1f0402989f10eba196c031804d0f96021c3c98107015e023400c87b904ae265200cc0370fae018c02687cb010e1e4c3e08141092e014c4f887590cea1d7432d8919001a07d4098865315ae1f6407187c506560fac25880190fa9018e03187c1001a013401b87d7002211cc21887d509be07ec21487db0afa014c4f887530eb2245c33a800f0b4a0dac3df4053809a1f2c01b80b10fad006601b87d709be1f0c3bc853f0aa615942d285ab184a15f42bf8577084a1f6c4208428801b1f0401b87d700a608fc4f88753122e003400c87b904ae08ec07287bd0fb60b1c54683848033006413d800d006e1f5c02687cb0f8201bc02887d90c32177c3ed83ad0f9a016c3de81b904fa16b4228803880df00dc3eb806f19f1006613d800d006e1f5c029823f13e21d7432d8753122e1f0407580770f7202143c9827702c204ac0b487bf00a21f640e681330c3210c43ed8ad7058200643e24085809a27b203bc27b006e1f5c11f89f10ea6095c09b823b01ca1ef43df80650fb501be3df876b01160b0430c87da801b014402982210f821f5403b800d0f7e01343e587d900de347c21a80d280df1f0402987d500ee00343df85df009a1f2c0438793006e1f5c11f808f044207ec4f8875d0cb6246401c806f020e0c2405782b9011a021467e87bc80df177c3e6822104f601343e580370fae10a44f287db00b61ef40b0821700de0d02006c0370fae08fc4f8875d12320a3c396800d0f7a095c3dc408f84f601343e583ad0022295c05b87d080ef))) (q (q (ReplayFast.packedGroup 6 0x1ba437780051815007e15080291611005600b88c900ba007c016849f001e00942ec8619002a0a34231800d028206ea00ac0150fda005c464899f040217ac00f801b09ce093c0188b41009e1e9a00fc0171192006c00a87ed09ce093c01881f5003e2d0404e401f805a003c012828d051e048442288cb026a0034385809b06420dba00ec5d9027e06cc03386e8802b00543d3802d003a095c3708728802b00c400b82fb0046003c012802d014200ac12f8c6f003e056409d89ad042a005428d814f021e1172011c017119205cc02e401d802e232400780cb0049006e00b88c9001e009401680230036007402e81e10b7e086c17f82a1008634b4636828b0c220494103401d803600740118017119200b40078025108a00fc4cf803d1196070417f8043117e011c36586cf124625b42e784f70fda051c03981890f4e17dc0408059044d011e147800f004a10a4526809c8087086c14a82e50dd20f34583403f802e232400780250c32017201ec0170085006e00e801b0063005c464800f004a10a402e401d805a078400b88c905f608fc127824504a21fb441487a7047201d4198401b802e2324444802d007a1fb411c801b133e0ed427a85cf0eb20b8c0fd8145039200740c4401b805a00f43f68239001e009430c803100361e9a01ec889002e2324016803f007a011c1ac805c808f222401f80171192328c3ac86750eb61c8c3ae86a3123213ec011800f004a0bec4cf83b504022a1c29f845d00a2152c006804702fa03040da843b06062a542434051802e0bec444803f08ba00f401681e1065e002201fc0171192003c012857503e605744cf403d8706005c4648ca30eba1a8c27d803f007a011e00b88c919461d6433a875b0d1e13ec01681e1001e009424f814b07a6085c4cf8335076a057454380b303a614a436c86d70b1900fe00b88c9005a08040fa899f0226074401d403d804600b40f0801705f605f4096803d08ba15942588393006e17f201ec55b0635008e00b88c9005a004402e4017801e17344c28003001e29ec01e87ed0096231c00b888900461d3c48c81310139005e02588c7008e1d8c2a482930bda10fc01f803d0fda0bec0d6802d10e61e1428b8bf30f4e005c4a9825b081222fc02884e3069101465ed86d10cea1b3c34e86cb0e0a09342d585a513ce286c240857b07cd005e02588c7052600f43f6802d008e2fcc3d38bdb0da219d4367869d0d96248c3c28873049a15243b185ed087e0bec0d68829002e16944f38a1b0aea039c0cf80a5058a05244ba814b0395005e414824d002e0144118840900a50146414824d005a145c02588c7001e00940ad84e30462023418e8052808f00f43f6804b118e00b436687450262008c3d38bf3111100f600780250b9a065c04e402d857e23240078c4d14f5007e12f80bb02b2061c62c81e4801f03dc007401b828e125c01d87610b6200b2007c0011196016c218899f00a2006c3f6800f108a177c2ff82a1008e02dc4618147007a348401c825713ca20a402a86cb1246245c00f822d02960d1202ac8cb001e211415080b711860bec00d87ed00b600f458480390aca0e0469280f1086201540d6800d001e21144658001000a1bbc15c8cdc80b700042e68505119600042e682fb0bfe118400d83bb0fd9011e465800f108a0a8400d80470fd9016612b882880ab003c1b240518002094406a4047858e04e4414401b8002173428288cb0002003c42285cd0bfe0bec150801b133e118401e803916121594374800d000a1bbc15c80c2807b0a84186844b08ae034a00dc00f108a232c15085df0ab2060c0f8400f81aa0004007828f001a0bec13c828d0b9a232c00d87ed017614142ff801100f204fc1908461007a0e02007c0010b9a0bec13c88cb0bfe003c230806900361fb41dd8504801f035446580010b9a09e400d87ed0a0a00044ee82c1001e1dd448c8cdd001a07ec03c400f8002094421882fb13ba0b04302800f0aea06f411c81e1013e07ec023830300ca1b2a00dc2511196211416085ff003601545a1805080ab232c42285ff0b9a0bec147800d00aa167c2308079057d0156422828f051a17fc00d825111960b044398785133e277409981070b9e1d4c3ae875b122e246439183570c0a0b5468586910ca615d40f381ef02361c3c02a848f075616dc65081d10a26160c375888880ab10ec22385fd0706176c2ee838080a3094466e80550402277201ac2fb001a00d40418218806b0224461401b80b2006c01a80271a2d00d602580350036014443484ef10c900d600d802700de18b4277802193d223ba00dc02700a2006c010804b01fa0bba010c01b06ce009c26b81e102821d8200dc05909ae018c01a8061106a005c02d8019106a1ecc03f807703c2009400d833503f1006e04c824710fe0fa40bd870d0042006c35c8cd100d501de03b81e303be050410a407f83c20d1c24f88d710120c9c0f1807787de166a02dc059006a009c464805100b621aa030c4d70076135c03182eb09ae018c0f08061058600d402c805110d60a5c298859b05c2024a030c4d700c600ec2d682ec806b018c02582df00a201dc031886100fe0ffc0128301047e009c02880190f3a1e0c02584d712a600d4156801701320cd41f4870d0cb61ae411982d905ae018203fc07700a2218400c879d004e217c03181e1004a) (ReplayFast.packedGroup 5 0x16ac1e681630e85001e00885fd004a00340034033805e00cc01e802d040900ce01c800d04f600d425189ff0049006e00e802f004210ac3fc883500921ecc12386310086006c46b8b9b171e0f5c15c8c6d005a00f401d403181c221aa010c0271a520076013802b003a008c023401f8082099200ec0270056011c00e823f055600fa00ec0470556007c01385c50039007e0238027003e344200dc02100350026025804d0011007e17d82ab004e18c44cf842b0b8a007a004c2ab002217f413d80090726001a00fc033004e21cc3c281910f4e1fb427b85cf0ea61d743ad87590362025434787230cea007c29f8031006e012c37481f7084a068a00fc0270fda1e1400885fd003610ec4448a39020a007a023c02719f5008613d80430041006e13d8043052a0d8c02340138026006a004c009003501360e0801a809704bc00d404984ce006a008c0110035007600e801a808f0bf400d40438436006a01dc03b003500fe394801a807b2f0c00d40378aa6006a01ac141003500c62b2801a804b12c400d4001800200d200dcc7d0035008619380310806078c012401b804e1414010801a80170104132800a8043172c01040158b8a005200bc0170b920122005c00b0ff100d6001886a806314cc29883268043008401385048043009c01080350c5a2192003c3df065d001600380048057171400b4015804e005a001cc3100562ad400a80ed1a320f4413081e104120ea41ca832f00060a541a988610602172443680370835000e0f082610006012c01881f9036e14c40ba403780fa06da00ac037047a0054565802b82822ad200ac03d020603b4015881f002a08bc4308409177a1f8c2e48b8b0b9621b407f886515b6088c53e85650aa62c1c1e68afc805700ac01bc1b7186d00ae55a803704da012c0a38227007a192c015403d883630da01bc7e3007a172c2e4886510da00dc578403d90b203b4001804b009a040c40f801502a20474067869a80630784130804b03fe07e40f183ef00490036232800c805b0314006402b8bfe11a2014c5ff03d500962ff859a80471874012401f80be043200ec371002d004e2ed80128037001462240158246005200bc00510bd005640f8119049621aa009c5530179003e2148024800b005c464805d006200b400a8829002e232400d8005108a004c3f6801f1a4a1e9c0838147048a127c00780250bb218644cf84df0b9e01b43ad84630e4610ec51c800d1112146c00e401f807a01c2002c01700f6003c0128017119200544148245003618644cf84df168600140d5800c800b005c464800f004a18644cf82a10bca00544148245005a07ec0068321003e)) (q (ReplayFast.packedGroup 3 0x431888fb0556002c05183d7000e00f401c8cdf034e00a40d48012801f00340118009001a18c4013899f003e171400087ed00ae20a2006c00d06ba009c03d4007808217a40168c8506ea0a22000c0070b9a004400780010089004600c8027002e003e003800d808209a401f4007801a009c46480310012001a006c007004e00ac004c255008200fa003c0070012003c00640098012001c0178417001b0894004c007008e105c00a4007800e008400e80271192008c01840078042007441a802704f600bc31888fb00920aac21580090f661fe412381f70036225421183b509f200cc1eb8b9111ae00d4003853f007a) (ReplayFast.packedGroup 1 0xc8001004e005c0018007004e00140b8400780020052001c001000600544354001801a18b4000804900190006006800f0f66008c004800d106a))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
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
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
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
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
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
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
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
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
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
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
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
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3332 := (m.bitC 1 2 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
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
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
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
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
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
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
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
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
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
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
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
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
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
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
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
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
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
  intro h14 h44 h58 h64 h74 h81 h90 h123 h128
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u81 := posOk (f:=f) (i:=81) ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mpr h81)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u81 (R u65 Z22 65) 81)
  have u67 := (R u81 (R u65 Z26 65) 81)
  have u73 := (R u81 (R u65 Z31 65) 81)
  have u97 := (R u81 (R u65 Z33 65) 81)
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u17 := (R u81 Z811 81)
  have u26 := (R u90 Z1288 90)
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
  have u89 := (R u121 (R u90 (R u81 Z1270 81) 90) 121)
  have good : Claims4 f s2478461 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),Z4001,(R u1 Z7 1),(R u1 Z7 1)⟩,Z1200,Z2252,Z3231⟩,⟨⟨(R (R (R Z410 u10 10) u25 25) u41 41),Z4099,(R (R (R Z410 u10 10) u25 25) u41 41),(R (R (R Z410 u10 10) u25 25) u41 41)⟩,(R (R Z1473 u25 25) u61 61),Z2437,Z3436⟩,⟨⟨Z768,Z4165,Z768,Z768⟩,Z1627,Z2676,Z3707⟩,⟨Z995,(R u101 (R (R Z1904 u69 69) u97 97) 101),Z2815,Z3907⟩⟩,⟨⟨⟨Z158,Z4036,Z158,Z158⟩,(R u90 (R u74 Z1326 74) 90),Z2273,(R u128 Z3296 128)⟩,⟨⟨Z525,Z4117,Z525,Z525⟩,(R u90 Z1533 90),Z2560,Z3514⟩,⟨(R u81 (R u65 Z843 65) 81),Z1729,Z2692,Z3761⟩,⟨(R u81 Z1054 81),(R u37 (R u7 Z1974 7) 37),Z2869,Z3948⟩⟩,⟨⟨⟨Z293,Z4054,Z293,Z293⟩,Z1399,Z2340,(R u128 Z3316 128)⟩,⟨⟨(R (R Z621 u5 5) u14 14),Z4133,(R (R Z621 u5 5) u14 14),(R (R Z621 u5 5) u14 14)⟩,Z1557,(R Z2619 u59 59),Z3598⟩,⟨(R u90 (R u81 Z899 81) 90),(R (R Z1813 u67 67) u97 97),Z2757,Z3825⟩,⟨Z1121,Z2056,(R u58 (R u57 Z2947 57) 58),(R Z3965 u14 14)⟩⟩,⟨⟨⟨(R u7 Z339 7),Z4071,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1429,Z2373,Z3353⟩,⟨⟨(R u7 Z720 7),Z4149,(R u7 Z720 7),(R u7 Z720 7)⟩,Z1584,Z2653,Z3652⟩,⟨(R u81 Z958 81),Z1865,Z2794,Z3868⟩,⟨(R u71 Z1172 71),(R Z2164 u122 122),(R u121 Z3142 121),Z3983⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4007,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1206,Z2257,(R (R Z3236 u59 59) u64 64)⟩,⟨⟨(R u90 (R u74 Z485 74) 90),Z4105,(R u90 (R u74 Z485 74) 90),(R u90 (R u74 Z485 74) 90)⟩,(R Z1496 u89 89),(R (R Z2458 u44 44) u64 64),Z3445⟩,⟨Z778,(R Z1631 u64 64),Z2680,Z3719⟩,⟨Z1018,(R u37 Z1908 37),Z2829,Z3925⟩⟩,⟨⟨⟨Z164,Z4041,Z164,Z164⟩,Z1341,(R u37 Z2285 37),(R u128 Z3301 128)⟩,⟨⟨(R (R Z541 u67 67) u73 73),Z4121,(R (R Z541 u67 67) u73 73),(R (R Z541 u67 67) u73 73)⟩,(R u90 Z1538 90),Z2579,Z3534⟩,⟨(R u81 (R u65 Z856 65) 81),Z1750,(R u37 Z2703 37),Z3776⟩,⟨(R u81 Z1067 81),(R u101 (R u71 Z2000 71) 101),(R Z2884 u64 64),Z3952⟩⟩,⟨⟨⟨(R u7 Z315 7),Z4058,(R u7 Z315 7),(R u7 Z315 7)⟩,Z1403,Z2356,Z3322⟩,⟨⟨(R (R Z647 u69 69) u73 73),Z4137,(R (R Z647 u69 69) u73 73),(R (R Z647 u69 69) u73 73)⟩,Z1562,Z2636,Z3613⟩,⟨(R u90 Z908 90),Z1831,Z2768,Z3829⟩,⟨Z1127,(R u121 Z2093 121),(R u58 (R u57 Z2952 57) 58),(R Z3970 u14 14)⟩⟩,⟨⟨⟨Z360,Z4075,Z360,Z360⟩,(R u90 Z1433 90),Z2383,Z3385⟩,⟨⟨(R u71 Z736 71),Z4153,(R u71 Z736 71),(R u71 Z736 71)⟩,Z1594,Z2657,Z3658⟩,⟨Z971,Z1870,Z2798,Z3880⟩,⟨Z1183,(R (R (R Z2194 u41 41) u44 44) u59 59),(R u121 Z3150 121),Z3988⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4011,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1220,Z2263,(R u128 Z3246 128)⟩,⟨⟨Z496,Z4109,Z496,Z496⟩,Z1504,Z2483,Z3469⟩,⟨Z788,(R u128 Z1651 128),Z2684,Z3743⟩,⟨Z1022,(R u101 Z1934 101),Z2837,Z3935⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z4045,(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,(R (R Z1365 u25 25) u59 59),(R u101 Z2316 101),(R u128 Z3305 128)⟩,⟨⟨(R (R Z570 u10 10) u44 44),Z4125,(R (R Z570 u10 10) u44 44),(R (R Z570 u10 10) u44 44)⟩,(R u90 Z1544 90),(R Z2592 u122 122),Z3574⟩,⟨Z877,(R (R Z1761 u66 66) u97 97),(R u101 Z2729 101),Z3791⟩,⟨Z1090,Z2025,(R u128 Z2900 128),Z3956⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4062,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1413,Z2362,Z3328⟩,⟨⟨(R u74 Z689 74),Z4141,(R u74 Z689 74),(R u74 Z689 74)⟩,Z1566,(R Z2644 u123 123),Z3617⟩,⟨Z926,(R Z1844 u44 44),Z2783,Z3854⟩,⟨(R u7 Z1145 7),Z2117,(R u128 Z3095 128),(R Z3974 u14 14)⟩⟩,⟨⟨⟨(R u71 Z364 71),Z4079,(R u71 Z364 71),(R u71 Z364 71)⟩,Z1438,Z2392,Z3395⟩,⟨⟨(R u71 Z745 71),Z4157,(R u71 Z745 71),(R u71 Z745 71)⟩,Z1600,Z2662,Z3665⟩,⟨Z977,(R u37 Z1883 37),Z2803,Z3884⟩,⟨Z1189,Z2207,(R u128 Z3187 128),Z3992⟩⟩⟩,⟨⟨⟨⟨Z141,Z4015,Z141,Z141⟩,Z1229,Z2268,(R u128 Z3292 128)⟩,⟨⟨Z503,Z4113,Z503,Z503⟩,(R u90 Z1527 90),(R u121 Z2525 121),Z3503⟩,⟨Z808,Z1723,Z2688,Z3757⟩,⟨Z1038,(R u101 Z1941 101),Z2855,Z3943⟩⟩,⟨⟨⟨Z263,Z4049,Z263,Z263⟩,(R (R Z1391 u89 89) u123 123),Z2325,(R u128 Z3309 128)⟩,⟨⟨(R u74 Z576 74),Z4129,(R u74 Z576 74),(R u74 Z576 74)⟩,Z1553,Z2604,Z3579⟩,⟨(R u90 (R u81 Z892 81) 90),Z1787,(R u101 Z2742 101),Z3820⟩,⟨Z1098,Z2030,(R u121 Z2939 121),(R Z3960 u14 14)⟩⟩,⟨⟨⟨(R u71 Z332 71),Z4067,(R u71 Z332 71),(R u71 Z332 71)⟩,(R u90 Z1423 90),Z2369,Z3335⟩,⟨⟨Z705,Z4145,Z705,Z705⟩,Z1572,Z2648,Z3632⟩,⟨(R u81 Z945 81),Z1852,Z2790,Z3862⟩,⟨(R u71 Z1163 71),Z2148,(R u121 Z3132 121),(R Z3978 u14 14)⟩⟩,⟨⟨⟨(R u71 Z368 71),Z4091,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1447,Z2420,Z3427⟩,⟨⟨(R u71 Z751 71),Z4161,(R u71 Z751 71),(R u71 Z751 71)⟩,Z1604,Z2666,Z3674⟩,⟨Z986,(R u101 Z1892 101),Z2808,(R Z3897 u14 14)⟩,⟨Z1196,(R Z2221 u123 123),(R u128 Z3200 128),Z3996⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z4002,(R u1 Z16 1),(R u1 Z16 1)⟩,Z1201,Z2253,(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨⟨(R u90 (R u74 Z478 74) 90),Z4101,(R u90 (R u74 Z478 74) 90),(R u90 (R u74 Z478 74) 90)⟩,Z1475,Z2439,Z3437⟩,⟨⟨Z775,Z4166,Z775,Z775⟩,(R Z1628 u64 64),Z2677,Z3708⟩,⟨Z996,Z1905,Z2817,Z3909⟩⟩,⟨⟨⟨Z159,Z4038,Z159,Z159⟩,(R u90 (R u74 Z1328 74) 90),Z2275,(R u128 Z3297 128)⟩,⟨⟨Z529,Z4118,Z529,Z529⟩,Z1534,(R Z2564 u49 49),Z3515⟩,⟨(R u81 (R u65 Z847 65) 81),Z1730,Z2693,Z3762⟩,⟨(R u81 Z1056 81),(R u101 (R u71 Z1988 71) 101),(R Z2880 u64 64),Z3949⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z4055,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,Z1400,Z2341,Z3318⟩,⟨⟨Z628,Z4134,Z628,Z628⟩,Z1558,Z2623,Z3599⟩,⟨(R u90 Z901 90),(R (R Z1814 u67 67) u97 97),Z2764,Z3826⟩,⟨Z1123,Z2058,(R u58 (R u57 Z2948 57) 58),(R Z3966 u14 14)⟩⟩,⟨⟨⟨(R u7 Z340 7),Z4072,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1430,Z2374,Z3372⟩,⟨⟨(R u7 Z722 7),Z4150,(R u7 Z722 7),(R u7 Z722 7)⟩,Z1590,Z2654,Z3653⟩,⟨Z961,Z1866,Z2795,Z3874⟩,⟨(R u71 Z1174 71),Z2170,(R u121 Z3143 121),Z3984⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4008,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1209,Z2259,(R u128 Z3239 128)⟩,⟨⟨(R u74 (R (R Z488 u66 66) u73 73) 74),Z4106,(R u74 (R (R Z488 u66 66) u73 73) 74),(R u74 (R (R Z488 u66 66) u73 73) 74)⟩,(R Z1498 u89 89),(R Z2459 u64 64),Z3446⟩,⟨(R Z779 u14 14),(R Z1632 u64 64),Z2681,Z3722⟩,⟨Z1019,(R u37 Z1911 37),Z2830,Z3927⟩⟩,⟨⟨⟨Z184,Z4042,Z184,Z184⟩,Z1358,(R u37 Z2291 37),(R u128 Z3302 128)⟩,⟨⟨Z546,Z4122,Z546,Z546⟩,(R u90 Z1539 90),(R Z2588 u122 122),Z3545⟩,⟨(R (R u81 Z859 81) u89 89),Z1752,(R u37 Z2710 37),Z3784⟩,⟨(R Z1073 u69 69),Z2011,(R Z2885 u64 64),Z3953⟩⟩,⟨⟨⟨(R u7 Z316 7),Z4059,(R u7 Z316 7),(R u7 Z316 7)⟩,Z1404,Z2358,Z3324⟩,⟨⟨(R (R Z651 u69 69) u73 73),Z4138,(R (R Z651 u69 69) u73 73),(R (R Z651 u69 69) u73 73)⟩,Z1563,Z2639,Z3614⟩,⟨Z917,(R Z1839 u44 44),Z2769,Z3830⟩,⟨Z1128,(R u121 Z2096 121),(R u58 (R u57 Z2954 57) 58),(R Z3971 u14 14)⟩⟩,⟨⟨⟨(R u71 Z361 71),Z4076,(R u71 Z361 71),(R u71 Z361 71)⟩,(R u90 Z1434 90),Z2385,Z3386⟩,⟨⟨(R u71 Z739 71),Z4154,(R u71 Z739 71),(R u71 Z739 71)⟩,Z1595,Z2658,Z3660⟩,⟨Z973,(R u37 Z1873 37),Z2799,Z3881⟩,⟨Z1184,(R (R Z2195 u44 44) u59 59),Z3158,Z3989⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4012,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1221,Z2264,(R u128 Z3247 128)⟩,⟨⟨Z497,Z4110,Z497,Z497⟩,Z1515,(R u121 Z2516 121),Z3495⟩,⟨Z795,(R u37 (R u1 Z1666 1) 37),Z2685,Z3752⟩,⟨Z1023,(R u101 Z1936 101),Z2839,(R Z3939 u14 14)⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z4046,(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,(R Z1366 u59 59),(R u101 Z2317 101),(R u128 Z3306 128)⟩,⟨⟨(R Z571 u44 44),Z4126,(R Z571 u44 44),(R Z571 u44 44)⟩,(R u90 Z1545 90),(R Z2593 u122 122),Z3575⟩,⟨Z880,(R (R Z1762 u66 66) u97 97),(R u101 Z2732 101),Z3792⟩,⟨Z1091,Z2026,(R u128 Z2902 128),Z3957⟩⟩,⟨⟨⟨(R u71 Z322 71),Z4063,(R u71 Z322 71),(R u71 Z322 71)⟩,Z1414,Z2365,Z3331⟩,⟨⟨(R u74 Z690 74),Z4142,(R u74 Z690 74),(R u74 Z690 74)⟩,Z1568,(R Z2645 u123 123),Z3618⟩,⟨Z935,Z1846,Z2784,Z3858⟩,⟨(R u7 Z1148 7),(R (R (R Z2139 u10 10) u41 41) u44 44),(R u128 Z3096 128),(R Z3975 u14 14)⟩⟩,⟨⟨⟨(R u71 Z365 71),Z4085,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1439,Z2404,Z3397⟩,⟨⟨(R u71 Z746 71),Z4158,(R u71 Z746 71),(R u71 Z746 71)⟩,Z1601,Z2663,Z3666⟩,⟨Z979,(R u37 (R Z1888 u5 5) 37),Z2804,Z3885⟩,⟨Z1191,(R Z2217 u123 123),(R u128 Z3188 128),Z3993⟩⟩⟩,⟨⟨⟨⟨Z155,Z4016,Z155,Z155⟩,Z1230,Z2269,(R u128 Z3293 128)⟩,⟨⟨Z509,Z4114,Z509,Z509⟩,Z1530,(R u121 (R u81 Z2529 81) 121),Z3508⟩,⟨Z809,Z1724,Z2689,Z3758⟩,⟨(R (R Z1046 u5 5) u17 17),(R u37 (R u7 Z1962 7) 37),Z2856,Z3944⟩⟩,⟨⟨⟨Z266,Z4050,Z266,Z266⟩,(R Z1392 u123 123),Z2329,(R u128 Z3310 128)⟩,⟨⟨Z581,Z4130,Z581,Z581⟩,Z1554,(R (R Z2615 u49 49) u59 59),Z3589⟩,⟨(R u81 Z894 81),Z1788,(R u101 Z2745 101),Z3822⟩,⟨Z1099,Z2031,(R u121 Z2940 121),(R Z3961 u14 14)⟩⟩,⟨⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),Z4068,(R u71 (R (R Z333 u67 67) u69 69) 71),(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,(R u90 Z1424 90),Z2370,Z3339⟩,⟨⟨(R u7 Z713 7),Z4146,(R u7 Z713 7),(R u7 Z713 7)⟩,Z1580,Z2649,Z3644⟩,⟨(R u81 Z947 81),Z1853,Z2791,Z3863⟩,⟨(R u71 Z1165 71),(R u74 Z2152 74),(R u121 Z3136 121),(R Z3979 u14 14)⟩⟩,⟨⟨⟨(R u71 Z369 71),Z4093,(R u71 Z369 71),(R u71 Z369 71)⟩,(R (R Z1469 u25 25) u61 61),Z2430,Z3432⟩,⟨⟨Z758,Z4162,Z758,Z758⟩,Z1606,Z2667,Z3675⟩,⟨Z991,(R u101 Z1895 101),Z2810,Z3899⟩,⟨Z1197,(R Z2222 u123 123),Z3204,Z3997⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u17 17),Z4005,(R (R (R u1 Z18 1) u5 5) u17 17),(R (R (R u1 Z18 1) u5 5) u17 17)⟩,Z1202,Z2254,(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨⟨(R u74 Z479 74),Z4103,(R u74 Z479 74),(R u74 Z479 74)⟩,(R Z1494 u89 89),Z2444,Z3439⟩,⟨⟨Z776,Z4167,Z776,Z776⟩,(R Z1629 u64 64),Z2678,Z3716⟩,⟨Z1014,(R u37 Z1906 37),Z2821,Z3921⟩⟩,⟨⟨⟨Z160,Z4039,Z160,Z160⟩,(R u90 (R u74 Z1331 74) 90),Z2276,(R u128 Z3299 128)⟩,⟨⟨Z538,Z4119,Z538,Z538⟩,Z1536,Z2568,Z3524⟩,⟨(R u81 (R u65 Z849 65) 81),Z1737,Z2696,Z3763⟩,⟨(R u81 Z1060 81),(R u101 (R u71 Z1997 71) 101),(R Z2881 u64 64),Z3950⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z4056,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,Z1401,Z2343,Z3319⟩,⟨⟨Z635,Z4135,Z635,Z635⟩,Z1559,Z2624,Z3601⟩,⟨Z903,(R (R Z1817 u67 67) u97 97),Z2766,Z3827⟩,⟨Z1124,Z2059,(R u58 (R u57 Z2949 57) 58),(R Z3968 u14 14)⟩⟩,⟨⟨⟨(R u7 Z341 7),Z4073,(R u7 Z341 7),(R u7 Z341 7)⟩,(R u90 Z1431 90),Z2375,Z3382⟩,⟨⟨(R u7 Z723 7),Z4151,(R u7 Z723 7),(R u7 Z723 7)⟩,Z1591,Z2655,Z3654⟩,⟨(R Z968 u67 67),Z1868,Z2796,Z3875⟩,⟨(R u71 Z1175 71),(R (R (R Z2191 u41 41) u44 44) u59 59),(R u121 Z3144 121),Z3985⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4009,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1212,Z2260,(R u128 Z3241 128)⟩,⟨⟨Z493,Z4107,Z493,Z493⟩,Z1500,(R (R Z2460 u44 44) u64 64),Z3449⟩,⟨(R Z782 u14 14),(R u128 Z1639 128),Z2682,Z3724⟩,⟨Z1020,Z1931,Z2832,Z3931⟩⟩,⟨⟨⟨Z187,Z4043,Z187,Z187⟩,(R (R Z1363 u25 25) u59 59),(R u101 Z2311 101),(R u128 Z3303 128)⟩,⟨⟨Z551,Z4123,Z551,Z551⟩,Z1541,(R Z2589 u122 122),Z3550⟩,⟨Z864,Z1755,(R u37 Z2716 37),Z3787⟩,⟨Z1076,Z2022,(R u128 Z2887 128),Z3954⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z4060,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1411,Z2359,Z3325⟩,⟨⟨(R u74 Z679 74),Z4139,(R u74 Z679 74),(R u74 Z679 74)⟩,Z1564,(R Z2641 u123 123),Z3615⟩,⟨Z922,(R Z1842 u44 44),Z2780,Z3831⟩,⟨(R u7 Z1135 7),(R u121 Z2102 121),Z3052,(R Z3972 u14 14)⟩⟩,⟨⟨⟨(R u71 Z362 71),Z4077,(R u71 Z362 71),(R u71 Z362 71)⟩,(R u90 Z1435 90),Z2388,Z3388⟩,⟨⟨(R u71 Z740 71),Z4155,(R u71 Z740 71),(R u71 Z740 71)⟩,Z1597,Z2659,Z3661⟩,⟨Z974,(R u37 Z1879 37),Z2800,Z3882⟩,⟨Z1186,Z2198,(R (R Z3182 u61 61) u64 64),Z3990⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4013,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1224,Z2265,(R Z3263 u123 123)⟩,⟨⟨Z499,Z4111,Z499,Z499⟩,(R (R Z1525 u14 14) u26 26),(R u121 Z2519 121),Z3500⟩,⟨Z799,(R u37 (R u1 Z1672 1) 37),Z2686,Z3754⟩,⟨Z1025,(R u101 Z1937 101),Z2843,Z3940⟩⟩,⟨⟨⟨Z247,Z4047,Z247,Z247⟩,(R (R Z1389 u89 89) u123 123),(R u101 Z2320 101),(R u128 Z3307 128)⟩,⟨⟨(R (R Z572 u10 10) u44 44),Z4127,(R (R Z572 u10 10) u44 44),(R (R Z572 u10 10) u44 44)⟩,Z1546,Z2594,Z3577⟩,⟨(R (R Z889 u17 17) u26 26),Z1765,(R u101 Z2736 101),Z3805⟩,⟨Z1094,Z2028,(R u128 Z2903 128),Z3958⟩⟩,⟨⟨⟨(R u71 Z330 71),Z4064,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u90 Z1421 90),Z2366,Z3332⟩,⟨⟨(R u74 Z696 74),Z4143,(R u74 Z696 74),(R u74 Z696 74)⟩,Z1569,(R Z2646 u123 123),Z3619⟩,⟨(R Z940 u17 17),Z1847,Z2786,Z3860⟩,⟨(R u71 Z1158 71),Z2145,(R u128 Z3097 128),(R Z3976 u14 14)⟩⟩,⟨⟨⟨(R u71 Z366 71),Z4087,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1440,Z2408,Z3401⟩,⟨⟨(R u71 Z748 71),Z4159,(R u71 Z748 71),(R u71 Z748 71)⟩,Z1602,Z2664,Z3670⟩,⟨Z980,(R u101 Z1889 101),Z2806,Z3886⟩,⟨Z1193,(R Z2219 u123 123),(R u128 Z3198 128),Z3994⟩⟩⟩,⟨⟨⟨⟨Z156,Z4034,Z156,Z156⟩,Z1232,Z2271,(R u128 Z3294 128)⟩,⟨⟨Z515,Z4115,Z515,Z515⟩,(R u90 Z1531 90),(R u121 (R u81 Z2532 81) 121),Z3510⟩,⟨Z810,Z1726,Z2690,Z3759⟩,⟨(R u81 Z1050 81),(R u37 (R u7 Z1971 7) 37),Z2857,Z3945⟩⟩,⟨⟨⟨(R (R Z269 u5 5) u14 14),Z4051,(R (R Z269 u5 5) u14 14),(R (R Z269 u5 5) u14 14)⟩,(R (R Z1393 u89 89) u123 123),Z2330,(R u128 Z3314 128)⟩,⟨⟨Z597,Z4131,Z597,Z597⟩,Z1555,(R (R Z2616 u49 49) u59 59),Z3591⟩,⟨(R u90 (R u81 Z895 81) 90),Z1791,Z2748,Z3823⟩,⟨Z1100,Z2034,(R u121 Z2942 121),(R Z3963 u14 14)⟩⟩,⟨⟨⟨Z334,Z4069,Z334,Z334⟩,Z1425,Z2371,Z3341⟩,⟨⟨(R u7 Z714 7),Z4147,(R u7 Z714 7),(R u7 Z714 7)⟩,Z1581,Z2651,Z3645⟩,⟨Z948,Z1854,Z2792,Z3864⟩,⟨(R u71 Z1169 71),(R u74 Z2158 74),(R u121 Z3137 121),Z3980⟩⟩,⟨⟨⟨Z386,Z4095,Z386,Z386⟩,(R (R Z1470 u25 25) u61 61),Z2432,Z3433⟩,⟨⟨Z764,Z4163,Z764,Z764⟩,Z1609,Z2674,Z3689⟩,⟨Z992,(R u101 Z1896 101),Z2811,Z3901⟩,⟨Z1198,Z2250,(R Z3209 u122 122),Z3998⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z36 1),Z4006,(R u1 Z36 1),(R u1 Z36 1)⟩,Z1205,Z2255,(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨⟨(R u90 (R u74 Z482 74) 90),Z4104,(R u90 (R u74 Z482 74) 90),(R u90 (R u74 Z482 74) 90)⟩,(R Z1495 u89 89),(R (R Z2456 u44 44) u64 64),Z3443⟩,⟨Z777,(R Z1630 u64 64),Z2679,Z3718⟩,⟨Z1017,(R u37 Z1907 37),Z2824,Z3923⟩⟩,⟨⟨⟨Z161,Z4040,Z161,Z161⟩,(R (R u90 (R Z1336 u89 89) 90) u122 122),(R u37 Z2278 37),(R u128 Z3300 128)⟩,⟨⟨(R (R Z540 u67 67) u73 73),Z4120,(R (R Z540 u67 67) u73 73),(R (R Z540 u67 67) u73 73)⟩,(R u90 Z1537 90),Z2573,Z3528⟩,⟨(R u81 (R u65 Z853 65) 81),Z1749,Z2700,Z3764⟩,⟨Z1064,(R u101 (R u71 Z1999 71) 101),(R Z2883 u64 64),Z3951⟩⟩,⟨⟨⟨(R u7 Z306 7),Z4057,(R u7 Z306 7),(R u7 Z306 7)⟩,Z1402,(R Z2354 u14 14),Z3321⟩,⟨⟨Z641,Z4136,Z641,Z641⟩,Z1560,Z2630,Z3602⟩,⟨(R u90 Z905 90),Z1818,Z2767,Z3828⟩,⟨Z1126,Z2061,(R u58 (R u57 Z2951 57) 58),(R Z3969 u14 14)⟩⟩,⟨⟨⟨(R u7 Z344 7),Z4074,(R u7 Z344 7),(R u7 Z344 7)⟩,(R u90 Z1432 90),Z2382,Z3384⟩,⟨⟨Z728,Z4152,Z728,Z728⟩,Z1592,Z2656,Z3656⟩,⟨Z970,Z1869,Z2797,Z3877⟩,⟨Z1182,(R (R (R Z2193 u41 41) u44 44) u59 59),(R u121 Z3149 121),Z3987⟩⟩⟩,⟨⟨⟨⟨(R Z61 u10 10),Z4010,(R Z61 u10 10),(R Z61 u10 10)⟩,Z1215,Z2261,(R u128 Z3245 128)⟩,⟨⟨Z494,Z4108,Z494,Z494⟩,Z1502,(R (R Z2461 u44 44) u64 64),Z3467⟩,⟨Z785,(R u128 Z1650 128),Z2683,Z3742⟩,⟨Z1021,(R u101 Z1932 101),Z2833,Z3933⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z4044,(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,(R (R Z1364 u25 25) u59 59),(R u101 Z2313 101),(R u128 Z3304 128)⟩,⟨⟨(R (R Z569 u10 10) u44 44),Z4124,(R (R Z569 u10 10) u44 44),(R (R Z569 u10 10) u44 44)⟩,(R u90 Z1543 90),(R Z2591 u122 122),Z3572⟩,⟨Z876,(R (R Z1760 u66 66) u97 97),(R (R Z2722 u49 49) u61 61),Z3789⟩,⟨Z1087,Z2023,(R u128 Z2899 128),Z3955⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4061,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1412,Z2361,Z3327⟩,⟨⟨(R u74 Z685 74),Z4140,(R u74 Z685 74),(R u74 Z685 74)⟩,Z1565,(R Z2642 u123 123),Z3616⟩,⟨Z924,(R Z1843 u44 44),Z2781,Z3832⟩,⟨(R u7 Z1139 7),(R (R Z2112 u73 73) u97 97),(R (R (R Z3077 u44 44) u59 59) u64 64),(R Z3973 u14 14)⟩⟩,⟨⟨⟨(R u71 Z363 71),Z4078,(R u71 Z363 71),(R u71 Z363 71)⟩,(R u90 Z1436 90),Z2389,Z3390⟩,⟨⟨(R u71 Z742 71),Z4156,(R u71 Z742 71),(R u71 Z742 71)⟩,Z1598,Z2660,Z3663⟩,⟨Z976,(R u37 Z1880 37),Z2802,Z3883⟩,⟨Z1187,Z2205,(R u128 Z3186 128),Z3991⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4014,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1227,Z2266,(R u128 Z3291 128)⟩,⟨⟨Z500,Z4112,Z500,Z500⟩,(R (R Z1526 u14 14) u26 26),(R u121 (R u81 Z2523 81) 121),Z3501⟩,⟨Z807,Z1712,Z2687,Z3756⟩,⟨Z1032,(R u101 Z1938 101),Z2850,Z3941⟩⟩,⟨⟨⟨Z259,Z4048,Z259,Z259⟩,(R (R Z1390 u89 89) u123 123),(R u101 Z2322 101),(R u128 Z3308 128)⟩,⟨⟨(R u74 Z575 74),Z4128,(R u74 Z575 74),(R u74 Z575 74)⟩,Z1550,Z2601,Z3578⟩,⟨(R u81 Z891 81),Z1773,(R u101 Z2738 101),Z3818⟩,⟨Z1095,Z2029,Z2908,Z3959⟩⟩,⟨⟨⟨(R u71 Z331 71),Z4065,(R u71 Z331 71),(R u71 Z331 71)⟩,(R u90 Z1422 90),Z2367,Z3333⟩,⟨⟨Z702,Z4144,Z702,Z702⟩,Z1571,Z2647,Z3620⟩,⟨(R Z943 u17 17),Z1849,Z2788,Z3861⟩,⟨(R u71 Z1161 71),(R u74 Z2147 74),(R (R Z3102 u122 122) u123 123),(R Z3977 u14 14)⟩⟩,⟨⟨⟨(R u71 Z367 71),Z4089,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1445,Z2409,Z3424⟩,⟨⟨(R u71 Z749 71),Z4160,(R u71 Z749 71),(R u71 Z749 71)⟩,Z1603,Z2665,Z3672⟩,⟨Z982,(R u101 Z1891 101),Z2807,Z3895⟩,⟨Z1195,(R Z2220 u123 123),(R u128 Z3199 128),Z3995⟩⟩⟩,⟨⟨⟨⟨Z157,Z4035,Z157,Z157⟩,Z1233,Z2272,(R u128 Z3295 128)⟩,⟨⟨Z519,Z4116,Z519,Z519⟩,(R u90 Z1532 90),Z2541,Z3512⟩,⟨(R u81 (R u65 Z840 65) 81),Z1727,Z2691,Z3760⟩,⟨Z1051,(R u37 (R u7 Z1973 7) 37),Z2859,Z3946⟩⟩,⟨⟨⟨Z287,Z4053,Z287,Z287⟩,Z1394,Z2332,(R u128 Z3315 128)⟩,⟨⟨Z599,Z4132,Z599,Z599⟩,Z1556,(R (R Z2618 u49 49) u59 59),Z3596⟩,⟨(R u81 Z897 81),Z1799,Z2753,Z3824⟩,⟨Z1102,Z2049,(R (R (R u121 (R Z2945 u89 89) 121) u122 122) u123 123),(R Z3964 u14 14)⟩⟩,⟨⟨⟨(R u7 Z335 7),Z4070,(R u7 Z335 7),(R u7 Z335 7)⟩,Z1428,Z2372,Z3351⟩,⟨⟨(R u7 Z716 7),Z4148,(R u7 Z716 7),(R u7 Z716 7)⟩,Z1582,Z2652,Z3651⟩,⟨Z952,Z1859,Z2793,Z3866⟩,⟨(R u71 Z1171 71),(R u74 Z2161 74),(R u121 Z3138 121),Z3982⟩⟩,⟨⟨⟨(R u1 Z398 1),Z4097,(R u1 Z398 1),(R u1 Z398 1)⟩,(R Z1471 u61 61),Z2435,Z3434⟩,⟨⟨Z765,Z4164,Z765,Z765⟩,Z1611,Z2675,Z3690⟩,⟨Z994,(R u101 Z1901 101),Z2813,Z3905⟩,⟨Z1199,Z2251,Z3211,Z4000⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2478461 ok2478461)
