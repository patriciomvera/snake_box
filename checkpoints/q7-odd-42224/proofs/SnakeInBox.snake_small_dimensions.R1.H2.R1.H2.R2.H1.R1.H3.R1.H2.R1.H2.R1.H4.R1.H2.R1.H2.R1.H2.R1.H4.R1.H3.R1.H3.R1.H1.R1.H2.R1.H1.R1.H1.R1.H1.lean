import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s2478341 : Store4 := (node (node (node (node (node (node (lf 1161964990027055108) (lf 3178833) (lf 1161964990027055108) (lf 1161964990027055108)) (lf 90671650296583557193433100) (lf 62128917192777) (lf 15906726115)) (node (node (lf 46731190542357) (lf 3391869) (lf 46731190542357) (lf 46731190542357)) (lf 93694038668630720082395158) (lf 48934106603545) (lf 7583965233)) (node (node (lf 18143888236557) (lf 123156845821996) (lf 18143888236557) (lf 18143888236557)) (lf 106115691405495) (lf 105180088500219139439820828) (lf 114852565098911132447113276)) (node (node (lf 8265006124671624773784) (lf 16644636744) (lf 8265006124671624773784) (lf 8265006124671624773784)) (lf 1646665) (lf 15772475619) (lf 3408153))) (node (node (node (lf 40133852209157) (lf 3359067) (lf 40133852209157) (lf 40133852209157)) (lf 16040468655) (lf 8855446076609906966672) (lf 68727060930605)) (node (node (lf 47832447000599) (lf 12885426183) (lf 47832447000599) (lf 47832447000599)) (lf 94905178124558541550665770) (lf 119311441666201) (lf 958547)) (node (node (lf 8117414157133615939724) (lf 126456051843126) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 9371810785588751548590) (lf 8265136760400524181660) (lf 140204511576254)) (node (node (lf 1876133) (lf 16912449615) (lf 1876133) (lf 1876133)) (lf 128107668906181) (lf 1062977070778040484) (lf 3391779))) (node (node (node (lf 647199) (lf 3457381) (lf 647199) (lf 647199)) (lf 11879702701) (lf 102762974708232082422267924) (lf 139104127590605)) (node (node (lf 13745439023113) (lf 13892780056) (lf 13745439023113) (lf 13745439023113)) (lf 35738221912093) (lf 9150593986187843141784) (lf 8389566565)) (node (node (lf 14966841503) (lf 16644522042) (lf 14966841503) (lf 14966841503)) (lf 106115624304800) (lf 140202699612375) (lf 3195139)) (node (node (lf 11879637129) (lf 16644751446) (lf 11879637129) (lf 11879637129)) (lf 1794255) (lf 1071983720075411622) (lf 3506487))) (node (node (node (lf 11879456909) (lf 3375473) (lf 11879456909) (lf 11879456909)) (lf 8855301943827497320592) (lf 103366625961301253300994070) (lf 140203907735787)) (node (node (lf 972865490711134356) (lf 116558702215196) (lf 972865490711134356) (lf 972865490711134356)) (lf 12684992669) (lf 16846151899) (lf 8389615723)) (node (node (lf 123705863954589) (lf 13422362691) (lf 123705863954589) (lf 123705863954589)) (lf 97926090784102505085681668) (lf 123709890961569) (lf 3211529)) (node (node (lf 32438747488291) (lf 138553901154406) (lf 32438747488291) (lf 32438747488291)) (lf 13758931085) (lf 132506789388489) (lf 3211591)))) (node (node (node (node (lf 4630585349) (lf 3375445) (lf 4630585349) (lf 4630585349)) (lf 6936768500368374268044) (lf 101553901350691461298487312) (lf 16846282987)) (node (node (lf 10537345173) (lf 3506557) (lf 10537345173) (lf 10537345173)) (lf 93696104730989123407757334) (lf 53332287332425) (lf 132507192107185)) (node (node (lf 85835946946058649289785356) (lf 16644407340) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (lf 106115691372719) (lf 139103053766869) (lf 139105000063196)) (node (node (lf 2617548835) (lf 14228774996) (lf 2617548835) (lf 2617548835)) (lf 99135754527527676485877828) (lf 107598678076773038304280612) (lf 3522841))) (node (node (node (lf 13490069641) (lf 3244383) (lf 13490069641) (lf 13490069641)) (lf 12819226791) (lf 6107619411) (lf 68726792233005)) (node (node (lf 10671562903) (lf 15033171975) (lf 10671562903) (lf 10671562903)) (lf 855787295844155546) (lf 123709622493337) (lf 974899)) (node (node (lf 4228128799) (lf 139650191573046) (lf 4228128799) (lf 4228128799)) (lf 1581121) (lf 53332690034775) (lf 8523849825)) (node (node (lf 56628003266595) (lf 117661971955796) (lf 56628003266595) (lf 56628003266595)) (lf 7969930299079227113608) (lf 1892455) (lf 3309863))) (node (node (node (lf 1433745) (lf 3408231) (lf 1433745) (lf 1433745)) (lf 16174686383) (lf 117112149942421) (lf 8855504637150434525356)) (node (node (lf 31338296188937) (lf 125354526933016) (lf 31338296188937) (lf 31338296188937)) (lf 12953559227) (lf 6241869907) (lf 8523800663)) (node (node (lf 53328528793629) (lf 109964048269376) (lf 53328528793629) (lf 53328528793629)) (lf 565315) (lf 9371950412022486253726) (lf 3285391)) (node (node (lf 15637815461) (lf 126458870415456) (lf 15637815461) (lf 15637815461)) (lf 1679437) (lf 62129454243913) (lf 3391803))) (node (node (node (lf 11879587985) (lf 3539313) (lf 11879587985) (lf 11879587985)) (lf 12684927125) (lf 122610110882003) (lf 140203773485287)) (node (node (lf 1269787) (lf 126454307012636) (lf 1269787) (lf 1269787)) (lf 1564735) (lf 53332555816989) (lf 8255266875)) (node (node (lf 88521223381137) (lf 15301640259) (lf 88521223381137) (lf 88521223381137)) (lf 125908377247941) (lf 1013431976714764448) (lf 3162383)) (node (node (lf 128654538801323) (lf 139654083887216) (lf 128654538801323) (lf 128654538801323)) (lf 8707854109071898083468) (lf 15638241481) (lf 3408201)))) (node (node (node (node (lf 78582687194285503361908741) (lf 3490133) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 8707709976289488437388) (lf 123709085556881) (lf 1941613)) (node (node (lf 1745045) (lf 3408255) (lf 1745045) (lf 1745045)) (lf 12752183462) (lf 123709622509781) (lf 1085498367919587536)) (node (node (lf 103914386186381) (lf 12214362166) (lf 103914386186381) (lf 103914386186381)) (lf 140200686117023) (lf 139103322218709) (lf 139104060407996)) (node (node (lf 6644129827) (lf 15034081376) (lf 6644129827) (lf 6644129827)) (lf 114912455614661) (lf 107598678076773038304034852) (lf 3440925))) (node (node (node (lf 24740957921293) (lf 3375457) (lf 24740957921293) (lf 24740957921293)) (lf 1450033) (lf 1745107) (lf 139104127639781)) (node (node (lf 118208171548823) (lf 16912449543) (lf 118208171548823) (lf 118208171548823)) (lf 1126004372998013082) (lf 136904298930377) (lf 811091)) (node (node (lf 86441664369572614550798358) (lf 12482895930) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 4362575929) (lf 69825364418591) (lf 8523620417)) (node (node (lf 10847144907794593103878) (lf 131955623329876) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 8560262142083443753096) (lf 108203214782563297027211302) (lf 3522861))) (node (node (node (lf 1187857) (lf 3539303) (lf 1187857) (lf 1187857)) (lf 16174686381) (lf 121510330671253) (lf 1957999)) (node (node (lf 84628054252200188107210772) (lf 138548666662936) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 16980091067) (lf 6376087579) (lf 7986667575)) (node (node (lf 53328528777241) (lf 117660629778496) (lf 53328528777241) (lf 53328528777241)) (lf 1613893) (lf 106389051217826615441096736) (lf 3424517)) (node (node (lf 1044931881714614408) (lf 139653010145376) (lf 1044931881714614408) (lf 1044931881714614408)) (lf 5167947789) (lf 128108608659657) (lf 3522875))) (node (node (node (lf 1237141) (lf 3473779) (lf 1237141) (lf 1237141)) (lf 1343636) (lf 999917878962176198) (lf 9372026984762365821102)) (node (node (lf 10671595675) (lf 139648446742556) (lf 10671595675) (lf 10671595675)) (lf 69823350956091) (lf 53332555767885) (lf 16980599003)) (node (node (lf 123705863938193) (lf 13422420040) (lf 123705863938193) (lf 123705863938193)) (lf 1630279) (lf 1859683) (lf 3293455)) (node (lf 26941055131685) (lf 909391) (lf 16712016073) (lf 3539273)))) (node (node (node (node (lf 581639) (lf 3424599) (lf 581639) (lf 581639)) (lf 91277957943850287122169894) (lf 132505178546321) (lf 68726792478765)) (node (node (lf 14295474325) (lf 3539327) (lf 14295474325) (lf 14295474325)) (lf 35737953558553) (lf 123709622509769) (lf 1085497268139327664)) (node (node (lf 121508719730837) (lf 116560447045686) (lf 121508719730837) (lf 121508719730837)) (lf 140200551866527) (lf 139103322218653) (lf 140204578824383)) (node (node (lf 55528357404677) (lf 16107044943) (lf 55528357404677) (lf 55528357404677)) (lf 114912455614601) (lf 125909316706469) (lf 3440927))) (node (node (node (lf 112710479126669) (lf 3514795) (lf 112710479126669) (lf 112710479126669)) (lf 62126769446957) (lf 1744981) (lf 132507057823917)) (node (node (lf 14429905047) (lf 102264782405656) (lf 14429905047) (lf 14429905047)) (lf 68723839311931) (lf 9150593986187843240136) (lf 2056419)) (node (node (lf 14966595743) (lf 123157785346106) (lf 14966595743) (lf 14966595743)) (lf 106115691421873) (lf 140202833862875) (lf 7584096321)) (node (node (lf 126456052433063) (lf 123159664394326) (lf 126456052433063) (lf 126456052433063)) (lf 12175328519692063703106) (lf 1071984270166999238) (lf 3359031))) (node (node (node (lf 3288473609) (lf 3539307) (lf 3288473609) (lf 3288473609)) (lf 12953460881) (lf 990909030104334484) (lf 69826438324327)) (node (node (lf 119307280507017) (lf 102265050841116) (lf 119307280507017) (lf 119307280507017)) (lf 12953559197) (lf 14832853203) (lf 16712007896)) (node (node (lf 53328528744465) (lf 131954281152576) (lf 53328528744465) (lf 53328528744465)) (lf 55530236715013) (lf 123710025179345) (lf 3514795)) (node (node (lf 1400875) (lf 138553766936676) (lf 1400875) (lf 1400875)) (lf 14832771277) (lf 16175145191) (lf 3473729))) (node (node (node (lf 1728663) (lf 3449251) (lf 1728663) (lf 1728663)) (lf 34638441930791) (lf 999917328870719638) (lf 62129856946257)) (node (node (lf 120409073901723) (lf 109962706092076) (lf 120409073901723) (lf 120409073901723)) (lf 34638576148527) (lf 68725987057693) (lf 17114816699)) (node (node (lf 123708011454617) (lf 123158724870216) (lf 123708011454617) (lf 123708011454617)) (lf 127008023060679) (lf 7181492323) (lf 3211543)) (node (lf 26941055082509) (lf 1958095) (lf 7315742763) (lf 3260747))))) (node (node (node (node (node (lf 872488965) (lf 3211601) (lf 872488965) (lf 872488965)) (lf 90673421238059478307651620) (lf 53331750363153) (lf 16846266603)) (node (node (lf 46730922074117) (lf 3416479) (lf 46730922074117) (lf 46730922074117)) (lf 93696104730989123407855654) (lf 53332287348809) (lf 111225344864161882050265136)) (node (node (lf 51129237069845) (lf 125355869110316) (lf 51129237069845) (lf 51129237069845)) (lf 106115691405487) (lf 123709890978005) (lf 139105067180221)) (node (node (lf 8265006124671624773776) (lf 138551887888456) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 44535120453701) (lf 128658297356515) (lf 3424537))) (node (node (node (lf 40133852274697) (lf 3391835) (lf 40133852274697) (lf 40133852274697)) (lf 11745452199) (lf 1728595) (lf 68726792429645)) (node (node (lf 47832447049751) (lf 13422362631) (lf 47832447049751) (lf 47832447049751)) (lf 94905178124558541550665754) (lf 136903762043033) (lf 958515)) (node (node (lf 8117414155484147122316) (lf 131953610063926) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 9371810785588751548574) (lf 9298167940976811278492) (lf 140203706269886)) (node (node (lf 15369347237) (lf 16913129596) (lf 15369347237) (lf 15369347237)) (lf 119310502109321) (lf 1044961022799544484) (lf 3178789))) (node (node (node (lf 647215) (lf 3506533) (lf 647215) (lf 647215)) (lf 106114751783085) (lf 102762974726246480931749908) (lf 139104127590573)) (node (node (lf 31337759301653) (lf 116558433779736) (lf 31337759301653) (lf 31337759301653)) (lf 68723839311917) (lf 9150593986187708924056) (lf 8389566549)) (node (node (lf 1318945) (lf 138550948364346) (lf 1318945) (lf 1318945)) (lf 869299194305052832) (lf 140202699579551) (lf 3227907)) (node (node (lf 15637815463) (lf 138552827412566) (lf 15637815463) (lf 15637815463)) (lf 1925327) (lf 1908841) (lf 3522871))) (node (node (node (lf 10805715081) (lf 3408241) (lf 10805715081) (lf 10805715081)) (lf 3959873587) (lf 103367511432038939215151126) (lf 140203907735783)) (node (node (lf 972861642219094152) (lf 117658213859356) (lf 972861642219094152) (lf 972861642219094152)) (lf 16980091053) (lf 14967070875) (lf 8389615707)) (node (node (lf 106113677910169) (lf 14227767363) (lf 106113677910169) (lf 106113677910169)) (lf 117111747322053) (lf 123709890896033) (lf 3178765)) (node (node (lf 58827831894059) (lf 139653412798566) (lf 58827831894059) (lf 58827831894059)) (lf 15906611405) (lf 16175145189) (lf 3260743)))) (node (node (node (node (lf 2483134469) (lf 3391829) (lf 2483134469) (lf 2483134469)) (lf 8707709976289488486564) (lf 123709085556937) (lf 16040943787)) (node (node (lf 1253525) (lf 3539325) (lf 1253525) (lf 1253525)) (lf 93696104730988573316399126) (lf 53332287332377) (lf 132507057856721)) (node (node (lf 85837127663781805736280084) (lf 138550008840236) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 106115691372703) (lf 121510733455517) (lf 139105000063164)) (node (node (lf 2885984291) (lf 14362001487) (lf 2885984291) (lf 2885984291)) (lf 99135754527523827993837576) (lf 107598382910851810972958756) (lf 3195163))) (node (node (node (lf 13490135177) (lf 3277151) (lf 13490135177) (lf 13490135177)) (lf 16040452263) (lf 12470404365078758056002) (lf 132507057873125)) (node (node (lf 12282175639) (lf 15301640199) (lf 12282175639) (lf 12282175639)) (lf 1126004373065261226) (lf 136903762026697) (lf 1007715)) (node (node (lf 2080595991) (lf 105565599039546) (lf 2080595991) (lf 2080595991)) (lf 4362592317) (lf 69825498701911) (lf 8523849793)) (node (node (lf 56628540137507) (lf 123159530176596) (lf 56628540137507) (lf 56628540137507)) (lf 8560226109437932765320) (lf 108203214782563847118798918) (lf 3375405))) (node (node (node (lf 1433759) (lf 3424615) (lf 1433759) (lf 1433759)) (lf 132504104607919) (lf 121510599237829) (lf 9298240007368015970476)) (node (node (lf 48930482233353) (lf 126454038577176) (lf 48930482233353) (lf 48930482233353)) (lf 139101174472891) (lf 6241869851) (lf 8523800631)) (node (node (lf 35736342749209) (lf 12885549120) (lf 35736342749209) (lf 35736342749209)) (lf 581699) (lf 1843297) (lf 3293443)) (node (node (lf 15637717129) (lf 131956428636256) (lf 15637717129) (lf 15637717129)) (lf 6241787981) (lf 62129454227529) (lf 3440955))) (node (node (node (lf 14027071633) (lf 3359091) (lf 14027071633) (lf 14027071633)) (lf 12617810068) (lf 122610110881991) (lf 140203773485231)) (node (node (lf 32437673631771) (lf 131951865233436) (lf 32437673631771) (lf 32437673631771)) (lf 35738356244535) (lf 68725718605909) (lf 8255135803)) (node (node (lf 106113677893785) (lf 16107044931) (lf 106113677893785) (lf 106113677893785)) (lf 116561924391109) (lf 1013431976714698912) (lf 3211535)) (node (node (lf 128655344107691) (lf 16913465468) (lf 128655344107691) (lf 128655344107691)) (lf 663631) (lf 136905372803273) (lf 3424585)))) (node (node (node (node (lf 73735) (lf 3539285) (lf 73735) (lf 73735)) (lf 1433647) (lf 132505178579089) (lf 62129722712109)) (node (node (lf 10537345173) (lf 3441023) (lf 10537345173) (lf 10537345173)) (lf 12752183446) (lf 119311441764553) (lf 1085498367919587504)) (node (node (lf 121508719730843) (lf 109963377180726) (lf 121508719730843) (lf 121508719730843)) (lf 105015911309487) (lf 123709890928797) (lf 2089087)) (node (node (lf 87650737709102135901454371) (lf 15301640271) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 119310502125765) (lf 130307766132963) (lf 3473693))) (node (node (node (lf 24740957888517) (lf 3408225) (lf 24740957888517) (lf 24740957888517)) (lf 35737416622125) (lf 14698602707) (lf 139104127639725)) (node (node (lf 118209782161559) (lf 85772107743256) (lf 118209782161559) (lf 118209782161559)) (lf 1548349) (lf 123709622395033) (lf 811059)) (node (node (lf 10805829787) (lf 13893058618) (lf 10805829787) (lf 10805829787)) (lf 4362543153) (lf 105784551419033653416149022) (lf 8389533793)) (node (node (lf 12282355879) (lf 16644735060) (lf 12282355879) (lf 12282355879)) (lf 647245) (lf 131407277777063) (lf 3457327))) (node (node (node (lf 1140957193) (lf 3359083) (lf 1140957193) (lf 1140957193)) (lf 106114751766673) (lf 990910679573217476) (lf 62129856929895)) (node (node (lf 84628054252196339615170568) (lf 139648178307096) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 139100906021037) (lf 6107586587) (lf 16712007896)) (node (node (lf 35736342732817) (lf 123158187999296) (lf 35736342732817) (lf 35736342732817)) (lf 55530505183301) (lf 123710025212121) (lf 3449251)) (node (node (lf 127554490237064) (lf 126459138850916) (lf 127554490237064) (lf 127554490237064)) (lf 7315496973) (lf 15638257893) (lf 3375425))) (node (node (node (lf 1269909) (lf 3506547) (lf 1269909) (lf 1269909)) (lf 12617810068) (lf 999917878962176150) (lf 9372022478413690945710)) (node (node (lf 12550643867) (lf 100067101294636) (lf 12550643867) (lf 12550643867)) (lf 35738356211759) (lf 68725987057749) (lf 16980598971)) (node (node (lf 123708011454621) (lf 13893173320) (lf 123708011454621) (lf 123708011454621)) (lf 56630687899719) (lf 6913040483) (lf 3326223)) (node (lf 26941055131661) (lf 1712335) (lf 9150666052579048063176) (lf 3162443)))) (node (node (node (node (lf 1122313) (lf 3473751) (lf 1122313) (lf 1122313)) (lf 11879702699) (lf 132506252353681) (lf 68727060930661)) (node (node (lf 1237015) (lf 3244417) (lf 1237015) (lf 1237015)) (lf 171527639580696) (lf 136904298930391) (lf 974965)) (node (node (lf 121508719730829) (lf 117659958689846) (lf 121508719730829) (lf 121508719730829)) (lf 140200551833775) (lf 139103053717709) (lf 140203773386943)) (node (node (lf 10773348923200854310916) (lf 16107823216) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 128107668906183) (lf 130307766132901) (lf 3490079))) (node (node (node (lf 112160656195725) (lf 3375461) (lf 112160656195725) (lf 112160656195725)) (lf 62125695672337) (lf 102762974726248130400632900) (lf 139104396091597)) (node (node (lf 118209782210711) (lf 105563317338136) (lf 118209782210711) (lf 118209782210711)) (lf 33539064438813) (lf 8265118743802991411352) (lf 2056403)) (node (node (lf 12819095707) (lf 125356808634426) (lf 12819095707) (lf 12819095707)) (lf 106115691421857) (lf 140202833862871) (lf 1729451534465237088)) (node (node (lf 11879637157) (lf 125358687682646) (lf 11879637157) (lf 11879637157)) (lf 1695949) (lf 1071984270166999206) (lf 3408183))) (node (node (node (lf 5435957257) (lf 3211631) (lf 5435957257) (lf 5435957257)) (lf 16174817457) (lf 990910679573102740) (lf 69826438291503)) (node (node (lf 88520954912905) (lf 105563585773596) (lf 88520954912905) (lf 88520954912905)) (lf 16980123837) (lf 16846135515) (lf 16712007896)) (node (node (lf 53330676293657) (lf 16644571200) (lf 53330676293657) (lf 53330676293657)) (lf 55531042086981) (lf 123710025179297) (lf 3522821)) (node (node (lf 32438747504683) (lf 139653278580836) (lf 32438747504683) (lf 32438747504683)) (lf 15906513101) (lf 16712016103) (lf 3522881))) (node (node (node (lf 115459056910484) (lf 3187075) (lf 115459056910484) (lf 115459056910484)) (lf 31339772698647) (lf 1777753) (lf 7584211025)) (node (node (lf 14698373275) (lf 13892943916) (lf 14698373275) (lf 14698373275)) (lf 34638576148511) (lf 51132995575837) (lf 16846250171)) (node (node (lf 123708011454609) (lf 125357748158536) (lf 123708011454609) (lf 123708011454609)) (lf 117661570236615) (lf 6913024035) (lf 3227927)) (node (lf 59926672416781) (lf 1712209) (lf 7181459499) (lf 3342667))))) (node (node (node (node (node (lf 1409359877) (lf 3227987) (lf 1409359877) (lf 1409359877)) (lf 90673421238059478307602444) (lf 62127843385361) (lf 15906726059)) (node (node (lf 46731190509573) (lf 3441021) (lf 46731190509573) (lf 46731190509573)) (lf 93696104730989123407855638) (lf 53332287348761) (lf 132507192107241)) (node (node (lf 51129237069837) (lf 126455380754476) (lf 51129237069837) (lf 51129237069837)) (lf 106115691405471) (lf 139103322218715) (lf 139105067049149)) (node (node (lf 8265006124671624741008) (lf 139651399532616) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 40136939708425) (lf 1876069) (lf 3473689))) (node (node (node (lf 9740205138888510980100) (lf 3277149) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 12819226795) (lf 5839167571) (lf 68726792429613)) (node (node (lf 10256777031044749778950) (lf 14227767303) (lf 10256777031044749778950) (lf 10256777031044749778950)) (lf 105016045559979) (lf 123709622493385) (lf 974947)) (node (node (lf 8117414157133615890572) (lf 16644489270) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 9371810785588751483038) (lf 9298154428528259072156) (lf 1148555359906676926)) (node (node (lf 1368103) (lf 17046683727) (lf 1368103) (lf 1368103)) (lf 119311039013001) (lf 1062975421309026468) (lf 3211559))) (node (node (node (lf 9961593105864873607174) (lf 3539301) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 132503030849709) (lf 102762974726248130400518164) (lf 139104127393965)) (node (node (lf 31338296188949) (lf 117657945423896) (lf 31338296188949) (lf 31338296188949)) (lf 68723839311901) (lf 1794139) (lf 7852564565)) (node (node (lf 18144022470681) (lf 139650460008506) (lf 18144022470681) (lf 18144022470681)) (lf 106115624206496) (lf 8265145767599913156766) (lf 3252619)) (node (node (lf 15637733513) (lf 139652339056726) (lf 15637733513) (lf 15637733513)) (lf 1925339) (lf 62129454243941) (lf 3178809))) (node (node (node (lf 11879456905) (lf 3457393) (lf 11879456905) (lf 11879456905)) (lf 3691405347) (lf 103367511405016791359471638) (lf 132507192058031)) (node (node (lf 972865490711134344) (lf 123155772080156) (lf 972865490711134344) (lf 972865490711134344)) (lf 16980091037) (lf 9224371956933029675162) (lf 8389615675)) (node (node (lf 123705863954585) (lf 14362001475) (lf 123705863954585) (lf 123705863954585)) (lf 125907840344261) (lf 123709622460577) (lf 3195149)) (node (node (lf 58827831861283) (lf 16644964464) (lf 58827831861283) (lf 58827831861283)) (lf 14832738445) (lf 136904835899593) (lf 3293511)))) (node (node (node (node (lf 4630618117) (lf 3424597) (lf 4630618117) (lf 4630618117)) (lf 8707655931444491223180) (lf 132505178579145) (lf 15772442795)) (node (node (lf 14295441557) (lf 3359103) (lf 14295441557) (lf 14295441557)) (lf 105015642742935) (lf 48933972287513) (lf 132507057856689)) (node (node (lf 85837127663781805736230924) (lf 139649520484396) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 140200686117047) (lf 139103053766813) (lf 139104999932092)) (node (node (lf 2886000675) (lf 14362992726) (lf 2886000675) (lf 2886000675)) (lf 99135754527527676485877768) (lf 107598678058756990325784612) (lf 3375389))) (node (node (node (lf 109961364504713) (lf 3318163) (lf 109961364504713) (lf 109961364504713)) (lf 16040583343) (lf 14430150867) (lf 139104396091627)) (node (node (lf 14429659287) (lf 16107044871) (lf 14429659287) (lf 14429659287)) (lf 1126004373065261210) (lf 119311307448473) (lf 1007699)) (node (node (lf 6375596059) (lf 12482797626) (lf 6375596059) (lf 6375596059)) (lf 4362592313) (lf 53332690001951) (lf 8523751521)) (node (node (lf 56628540203047) (lf 125358553464916) (lf 56628540203047) (lf 56628540203047)) (lf 8560262138234951729288) (lf 108203214782563847118798886) (lf 3440941))) (node (node (node (lf 1695903) (lf 3457383) (lf 1695903) (lf 1695903)) (lf 12953460909) (lf 121510599237781) (lf 9298226494919463764140)) (node (node (lf 84626873552489231146975240) (lf 131951596797976) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 12685107373) (lf 6376087635) (lf 7986798679)) (node (node (lf 18143888220177) (lf 13893107776) (lf 18143888220177) (lf 18143888220177)) (lf 680003) (lf 6510338141) (lf 3326211)) (node (node (lf 96768164659336) (lf 16644833376) (lf 96768164659336) (lf 96768164659336)) (lf 5436448781) (lf 132506789404901) (lf 3473723))) (node (node (node (lf 14027202705) (lf 3391859) (lf 14027202705) (lf 14027202705)) (lf 1540260) (lf 122610110881943) (lf 140203773452463)) (node (node (lf 50031738724379) (lf 16644276252) (lf 50031738724379) (lf 50031738724379)) (lf 35738356244527) (lf 51133398294557) (lf 17114833147)) (node (node (lf 123705863938201) (lf 2031683) (lf 123705863938201) (lf 123705863938201)) (lf 125358017413317) (lf 1013431976446263456) (lf 3244303)) (node (node (lf 128655344124075) (lf 17047683198) (lf 128655344124075) (lf 128655344124075)) (lf 647239) (lf 16712081641) (lf 3457353)))) (node (node (node (node (lf 188423) (lf 3359063) (lf 188423) (lf 188423)) (lf 3288719403) (lf 132506252353737) (lf 68726792478821)) (node (node (lf 117108525703317) (lf 3473791) (lf 117108525703317) (lf 117108525703317)) (lf 12282282134) (lf 136903762043093) (lf 1085498367919390896)) (node (node (lf 121508719763613) (lf 12214460470) (lf 121508719763613) (lf 121508719763613)) (lf 140200551866551) (lf 139103322218701) (lf 8523735135)) (node (node (lf 1351717) (lf 15302516836) (lf 1351717) (lf 1351717)) (lf 119311039013063) (lf 128108474425509) (lf 3490077))) (node (node (node (lf 42334217805837) (lf 3440993) (lf 42334217805837) (lf 42334217805837)) (lf 62126769446959) (lf 1761491) (lf 139104396091621)) (node (node (lf 12282224791) (lf 94568200896536) (lf 12282224791) (lf 12282224791)) (lf 35738222026797) (lf 136904298930329) (lf 679987)) (node (node (lf 10805829783) (lf 116560715481146) (lf 10805829783) (lf 10805829783)) (lf 4362477601) (lf 105785658228184424664121374) (lf 8389533761)) (node (node (lf 15503581351) (lf 138552693194836) (lf 15503581351) (lf 15503581351)) (lf 745551) (lf 131407143526567) (lf 3506479))) (node (node (node (lf 5435957261) (lf 3441003) (lf 5435957261) (lf 5435957261)) (lf 132504104607917) (lf 990910679573217428) (lf 69826572574823)) (node (node (lf 84628054252200188107210760) (lf 94568469331996) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 139100906021021) (lf 104576584825608357357961242) (lf 2040040)) (node (node (lf 53330676293661) (lf 125357211287616) (lf 53330676293661) (lf 53330676293661)) (lf 55531042054213) (lf 123710025212113) (lf 3482023)) (node (node (lf 127555161342088) (lf 131956697071716) (lf 127555161342088) (lf 127555161342088)) (lf 100344827939109294114897932) (lf 136905372803303) (lf 3408193))) (node (node (node (lf 1728661) (lf 3539315) (lf 1728661) (lf 1728661)) (lf 12617810068) (lf 972895731106496662) (lf 1974385)) (node (node (lf 120409073885339) (lf 102266124582956) (lf 120409073885339) (lf 120409073885339)) (lf 35738356211743) (lf 53332555767837) (lf 17114816747)) (node (node (lf 106113677861009) (lf 116561655005256) (lf 106113677861009) (lf 106113677861009)) (lf 98530627489893313900199942) (lf 7181475939) (lf 3440913)) (node (lf 59926672416811) (lf 1695943) (lf 1925227) (lf 3195211)))) (node (node (node (node (lf 13745036271621) (lf 3490135) (lf 13745036271621) (lf 13745036271621)) (lf 11879702695) (lf 8265082710607389065360) (lf 62129722662989)) (node (node (lf 30238650343447) (lf 12214255623) (lf 30238650343447) (lf 30238650343447)) (lf 1531963) (lf 123709622509721) (lf 1007733)) (node (node (lf 8117288054694580748428) (lf 123157516910646) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 140200551833759) (lf 121510330736797) (lf 140204511707358)) (node (node (lf 1417381) (lf 2031695) (lf 1417381) (lf 1417381)) (lf 119311039013061) (lf 128108474179749) (lf 3522847))) (node (node (node (lf 112161730035853) (lf 3391845) (lf 112161730035853) (lf 112161730035853)) (lf 62126769446929) (lf 102762089264516544363790356) (lf 139104396091565)) (node (node (lf 963870386419859607) (lf 109961363914776) (lf 963870386419859607) (lf 963870386419859607)) (lf 68723570860077) (lf 9150593986187843240088) (lf 1859795)) (node (node (lf 12819095703) (lf 126456320278586) (lf 12819095703) (lf 12819095703)) (lf 869299194305052832) (lf 123710025162911) (lf 3162371)) (node (node (lf 11208532105) (lf 126458199326806) (lf 11208532105) (lf 11208532105)) (lf 1794253) (lf 1044962122311188646) (lf 3424567))) (node (node (node (lf 82209907429036952849055752) (lf 3285391) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 16174686353) (lf 1761367) (lf 110621361578709332567638062)) (node (node (lf 119307280490633) (lf 109961632350236) (lf 119307280490633) (lf 119307280490633)) (lf 139101174472877) (lf 14832853147) (lf 2056315)) (node (node (lf 88521357631641) (lf 138551351017536) (lf 88521357631641) (lf 88521357631641)) (lf 46734412128261) (lf 123710025113761) (lf 3547567)) (node (node (lf 32438613270563) (lf 131956831289446) (lf 32438613270563) (lf 32438613270563)) (lf 14832738501) (lf 15638257865) (lf 3547567))) (node (node (node (lf 1220629) (lf 3219847) (lf 1220629) (lf 1220629)) (lf 30239992635415) (lf 53332287348821) (lf 7584210993)) (node (node (lf 981886983952629915) (lf 116559775957036) (lf 981886983952629915) (lf 981886983952629915)) (lf 69823216705591) (lf 68725718556701) (lf 16846119099)) (node (node (lf 7084274890716363292816) (lf 126457259802696) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 126457663258823) (lf 15504023779) (lf 3277079)) (node (lf 59927477723173) (lf 53331750395977) (lf 109412288176133265261609002) (lf 3440973))))) (node (node (node (node (node (lf 2483101701) (lf 3277139) (lf 2483101701) (lf 2483101701)) (lf 97318390292645) (lf 101553310987325458780586000) (lf 16040943843)) (node (node (lf 1243039678521843716) (lf 3473789) (lf 1243039678521843716) (lf 1243039678521843716)) (lf 93696104703966975552176150) (lf 48934106505241) (lf 132507192107217)) (node (node (lf 51129505521685) (lf 131952938975276) (lf 51129505521685) (lf 51129505521685)) (lf 140200686117051) (lf 123709890977949) (lf 139104127525053)) (node (node (lf 8265006124671490523280) (lf 14227767375) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 57729259986953) (lf 107598678076773038304280644) (lf 3490073))) (node (node (node (lf 10268844169) (lf 3211615) (lf 10268844169) (lf 10268844169)) (lf 16040452267) (lf 6107603027) (lf 59930162339885)) (node (node (lf 10256777044239291965446) (lf 14362001415) (lf 10256777044239291965446) (lf 10256777044239291965446)) (lf 105016045559963) (lf 136904298930389) (lf 974931)) (node (node (lf 1302559) (lf 138550679928886) (lf 1302559) (lf 1302559)) (lf 9371806279240076607646) (lf 1826911) (lf 8523849841)) (node (node (lf 30239724199971) (lf 17047347326) (lf 30239724199971) (lf 30239724199971)) (lf 8560262142083443769540) (lf 1062977070777794724) (lf 3227943))) (node (node (node (lf 1302673) (lf 3359079) (lf 1302673) (lf 1302673)) (lf 12953460911) (lf 121510599237843) (lf 9298240007368016167084)) (node (node (lf 31337759285257) (lf 123155503644696) (lf 31337759285257) (lf 31337759285257)) (lf 68723570745373) (lf 6376104027) (lf 8523800679)) (node (node (lf 35736342749213) (lf 12885450816) (lf 35736342749213) (lf 35736342749213)) (lf 106115489988768) (lf 9371954918371161129118) (lf 3260675)) (node (node (lf 11879620745) (lf 125359358771296) (lf 11879620745) (lf 11879620745)) (lf 128657491869900) (lf 57731273498697) (lf 3359035))) (node (node (node (lf 14026940553) (lf 3482023) (lf 14026940553) (lf 14026940553)) (lf 3959840803) (lf 103367511432038939215052822) (lf 140203907735727)) (node (node (lf 972865490711117960) (lf 125354795368476) (lf 972865490711117960) (lf 972865490711117960)) (lf 9298023808194401632412) (lf 1810525) (lf 8523833403)) (node (node (lf 123708011454623) (lf 15033172035) (lf 123708011454623) (lf 123708011454623)) (lf 125908377215173) (lf 1013431976714764496) (lf 3244301)) (node (node (lf 102266259734699) (lf 138554572243056) (lf 102266259734699) (lf 102266259734699)) (lf 15906480269) (lf 16712016101) (lf 3375433)))) (node (node (node (node (lf 2483200005) (lf 3473749) (lf 2483200005) (lf 2483200005)) (lf 8707709976289488486540) (lf 132506252353741) (lf 9224444023324234498218)) (node (node (lf 1286293) (lf 3383707) (lf 1286293) (lf 1286293)) (lf 104465886920854) (lf 53332287234073) (lf 132507057660081)) (node (node (lf 103914654638235) (lf 105565330604086) (lf 103914654638235) (lf 103914654638235)) (lf 140200686117039) (lf 123709890928845) (lf 1139548160517701820)) (node (node (lf 6644097059) (lf 15033172047) (lf 6644097059) (lf 6644097059)) (lf 99135754527527676485861384) (lf 107598678076771388835266596) (lf 3391773))) (node (node (node (lf 1155085) (lf 3342687) (lf 1155085) (lf 1155085)) (lf 8781505959783715651750) (lf 14698586323) (lf 132507057873069)) (node (node (lf 100615985504407) (lf 2031623) (lf 100615985504407) (lf 100615985504407)) (lf 1126003273486385306) (lf 136903762026649) (lf 1007667)) (node (node (lf 6375596055) (lf 109963645616186) (lf 6375596055) (lf 6375596055)) (lf 4362592289) (lf 69825364451415) (lf 8523751489)) (node (node (lf 10846928735012479320070) (lf 126458065109076) (lf 10846928735012479320070) (lf 10846928735012479320070)) (lf 8560262142083443769480) (lf 108203214755541699262988326) (lf 3457325))) (node (node (node (lf 113261375897744) (lf 3506535) (lf 113261375897744) (lf 113261375897744)) (lf 11879686289) (lf 119311307415701) (lf 9298240007367613317292)) (node (node (lf 84628054144109948558278664) (lf 16644243480) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 12685107357) (lf 8255168603) (lf 7986798647)) (node (node (lf 35736342732825) (lf 116561118134336) (lf 35736342732825) (lf 35736342732825)) (lf 811075) (lf 6510338129) (lf 3350935)) (node (node (lf 127555161342116) (lf 138553498501216) (lf 127555161342116) (lf 127555161342116)) (lf 6241755205) (lf 136904835916005) (lf 3506491))) (node (node (node (lf 7674638256168252833928) (lf 3424627) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1540244) (lf 122609976631495) (lf 8855513644349823500462)) (node (node (lf 1270064574955225115) (lf 138548935098396) (lf 1270064574955225115) (lf 1270064574955225115)) (lf 35738356244511) (lf 68725718605853) (lf 16980599019)) (node (node (lf 106113677893777) (lf 16912449603) (lf 106113677893777) (lf 106113677893777)) (lf 125358554316997) (lf 1013430876934635680) (lf 3260687)) (node (node (lf 1417261) (lf 139654889193596) (lf 1417261) (lf 1417261)) (lf 778319) (lf 16175145161) (lf 3490121)))) (node (node (node (node (lf 319495) (lf 3408215) (lf 319495) (lf 319495)) (lf 7449468967) (lf 123709085524113) (lf 59930565189677)) (node (node (lf 14295441557) (lf 3506559) (lf 14295441557) (lf 14295441557)) (lf 104465886920854) (lf 119311441764505) (lf 1085498367650955440)) (node (node (lf 121506572181645) (lf 13893025846) (lf 121506572181645) (lf 121506572181645)) (lf 140200551866543) (lf 123709890863261) (lf 115457101795695841518534718)) (node (node (lf 55528357404707) (lf 15436734566) (lf 55528357404707) (lf 55528357404707)) (lf 128107132035271) (lf 130307497681093) (lf 3522845))) (node (node (node (lf 9887797121270329483268) (lf 3490145) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 35737416605713) (lf 1794259) (lf 132507057823949)) (node (node (lf 14429708439) (lf 100065759117336) (lf 14429708439) (lf 14429708439)) (lf 35738222026781) (lf 136903761928345) (lf 111830139851395718072385586)) (node (node (lf 12819112095) (lf 117660227125306) (lf 12819112095) (lf 12819112095)) (lf 96716463925156082222497824) (lf 123710025195735) (lf 8389402689)) (node (node (lf 15503646887) (lf 139652204838996) (lf 15503646887) (lf 15503646887)) (lf 876623) (lf 131407143297191) (lf 3178801))) (node (node (node (lf 2214731785) (lf 3506539) (lf 2214731785) (lf 2214731785)) (lf 132503030833297) (lf 972894631594852500) (lf 62129856897071)) (node (node (lf 84628054252200188107194376) (lf 100066027552796) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 12953559213) (lf 14967087323) (lf 2040024)) (node (node (lf 35736342700049) (lf 126456722931776) (lf 35736342700049) (lf 35736342700049)) (lf 46734143692805) (lf 123710025212065) (lf 3490053)) (node (node (lf 127555161325704) (lf 16644866148) (lf 127555161325704) (lf 127555161325704)) (lf 14027432133) (lf 132506789404873) (lf 3440961))) (node (node (node (lf 1269911) (lf 3252619) (lf 1269911) (lf 1269911)) (lf 1499191) (lf 999917878962077846) (lf 7584211053)) (node (node (lf 14698143899) (lf 105564659515436) (lf 14698143899) (lf 14698143899)) (lf 69823350956087) (lf 53332555702301) (lf 17114816731)) (node (node (lf 123705863905425) (lf 117661166649416) (lf 123705863905425) (lf 123705863905425)) (lf 98531217785703672605851654) (lf 6778806307) (lf 3277077)) (node (lf 59926403964965) (lf 1827023) (lf 7449976939) (lf 3244363)))) (node (node (node (node (lf 40133315338245) (lf 3539287) (lf 40133315338245) (lf 40133315338245)) (lf 12819243183) (lf 8855378520966094717072) (lf 62129722662957)) (node (node (lf 47830836387863) (lf 12482723847) (lf 47830836387863) (lf 47830836387863)) (lf 94902964506261946789871642) (lf 136903762043081) (lf 958563)) (node (node (lf 8117414157133615939732) (lf 125356540198966) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 7084410014100092207262) (lf 139103053652125) (lf 140204511707326)) (node (node (lf 15369347237) (lf 2031823) (lf 15369347237) (lf 15369347237)) (lf 114912455598217) (lf 1062977070778040516) (lf 3359011))) (node (node (node (lf 647185) (lf 3424613) (lf 647185) (lf 647185)) (lf 11216124826914795126800) (lf 102762974726248130400632852) (lf 132507057627309)) (node (node (lf 1253401) (lf 10201194520) (lf 1253401) (lf 1253401)) (lf 68723570860061) (lf 9150562459341049888920) (lf 16779067602)) (node (node (lf 14966579351) (lf 131953878499386) (lf 14966579351) (lf 14966579351)) (lf 106115624304816) (lf 140202833862815) (lf 3187075)) (node (node (lf 15637733541) (lf 131955757547606) (lf 15637733541) (lf 15637733541)) (lf 1925325) (lf 1071984270166769830) (lf 3473719))) (node (node (node (lf 10805715085) (lf 3309935) (lf 10805715085) (lf 10805715085)) (lf 132504104607889) (lf 103367511432038939215151174) (lf 132507192090855)) (node (node (lf 720660063086346376) (lf 13892812828) (lf 720660063086346376) (lf 720660063086346376)) (lf 139101174472861) (lf 14967070931) (lf 8523849851)) (node (node (lf 106113677910173) (lf 139650862661696) (lf 106113677910173) (lf 106113677910173)) (lf 55531042021381) (lf 123709890961617) (lf 3178761)) (node (node (lf 58827831877675) (lf 16644882534) (lf 58827831877675) (lf 58827831877675)) (lf 15906480325) (lf 136905372803301) (lf 3178821))) (node (node (node (lf 15944596496389) (lf 3375485) (lf 15944596496389) (lf 15944596496389)) (lf 34638307581975) (lf 48934106603593) (lf 7584194641)) (node (node (lf 1286173) (lf 117659287601196) (lf 1286173) (lf 1286173)) (lf 69823216705583) (lf 68725718491165) (lf 2072701)) (node (node (lf 8264866511433774596240) (lf 131954818023496) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 126458200178887) (lf 15772459235) (lf 3375385)) (node (lf 59926403915789) (lf 62127843418185) (lf 16040960235) (lf 3457357))))))
set_option maxRecDepth 524288 in
private def p2478341 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x8143d6880c962b237455e88ec96271bbc588c6f1078d2c3e1878311009d2c362ed897b12fa15cc2c64b0b86020a4a584c1b3009d2c1e12481d4958f089402746438afa167a0d1c1a30c8616823c7c8830f1d1e4e00f801d0f2622f4563801d0f261b544674b058c6a1682581c5670ade04e40be4b01863a0a4a57fc3df07ba1c2257ec6ed0e112bee331871e8fc721743f14af785c627c257ac6f905612b461b78acb87be1a6255dc4ad06ce023421884569543022c06f4a59946616ba3c9c79300b2007c00380050012000c00d8a59157626042f689f112fe0acc55088f905c61cd44c14abb8b86026c2ee85e90be2277c4eb8a930ae61b142c688410eaa203c54a847b15ae2a3a52cc7930136007c00d8a591576067413681d705c609444c1873512fd2aee565819d03ae09444f28a9509662ad639c89cc951b28cc2c64a59803e296436a898094b3006c0018009000a007c02b809b01d21e4c52c8a5315a20b0455a8acb15261b1404580e300f611ec5464ab583762b2c55d4a59956a23e44c08a910582165404580e300f611ec25a842314b225e255acad105822ad457b8af50d8a2a5423d84b709662a3c4e6842514b313d452c844095f3203443c879095ef06840eb4af59596275a3c9c01f003a1e4c578caf1119d2bce1a38137067d2bc645e8ac98be21b523c9c01f0f26252455e895a8f271e4c0ce82d715912bbe186871e860b0c140274aed9082219c4074aeb940a2b9e39989ea952f06cc54b4aa18bce17b42ed897b12fe2a844be4ae59066154210fc21f158304dc0274a9786120a3a52cc813021a1e5e3ae87968f5f219c3d747938136016402b801f000e0014001801b0f26252447c8a9113e20b6c4c18ac114b11e4e3c98a9695ab091c0274a97957a24223c9c09b00b2015c0288007000a0024001801b0f2520f6441883c8f2703a43c98a9715c92b26045826a95830b1c31284fd15aa081254bcab50d8a27c404582b301c601ec23d84b7151b12cc2118441139a203427a8ac08f2706842f48adb0b42184454682c7040a1ebc3aa8793021a13f427c8a96951b2a342f481a103ae08745738ac904c12ba616d826c95cf096c31a895c95cb2af44eb4ae3856627c2570c63d0e152b7e217845495bb0ebc1d683d706dd2b6e35e808b00f52b6638587110dde286256bc42508812b5608687af10ce1e4a569c53b08e52b4656589088f1721f43c54acf81222a9255ec5f115792b3650289e6959712dc54a4ac9848e2af44cf8ac88f5b21e43d648339066202a564c08b009e058c06f4ac78be2233a520ca4110792b16562824d04a22562562c8f704b6241a561c24d033a0732560c7530f22043255fc2e304d92a4e54989b2957b12dc36d4abb951a275a55cc4ab156f17c436d4ab595562a52559c4250d8a1ada558c415075d2a465488974955f12c436d4aad896e12cc4e64aab896e12b44d94aa9882a15ba553c097154b10c403d4aa18ae6187c2e282051542162a551c2050b1e2a863d68a9f90f220fa54ec2db153706841364275834209d254cc2db14cd2a5e54989ab129e12cc0bc80e4952b022c0714a93812e12b40714a91952212bc4c04a91812e038a547c4b709422702546c5e90342074a545c25b0d2d29863188a609513179c36d45958b2a25d4362897b150f179c36a45938b261afa542c4950dad1ee63dc888f0efd2a0e02283b90ed62a0643e87f494f7129c53f4a798dda1c2a2cac09114ce09c42ca894905b629e44c1459594f6260c2ca851112f2289439c897e8b2b02442188a7b1306299c138845908aa129c4bc859506da0f7c38486ed0e62261253fc51108a9165636a859d0b2a116438286be94fb173c36a4a7b812209c453cc6c114ef06844bd4837907220da53ac4af0db120ce441883294e710b423a4a71834229be0488270909721e44254a6d81560a4a535c2db04dd1f0e3ae87c294d303a4151488d911e2232533c09104dd2996306858294c71bcc35f47bd90f21ef2449c893103321e440c4a618c820f1a52fc42f0d7d2976216847094b7220c3c04a5994aa25ea52bc08d0862115252ac1a114a7022c1384a5182ee013a527c3e50079293643586b68ebf0114012876910f61d7a3b9c43508f11d3e022874f0ee5292e0b3817b009d29261188698942b285421f4a4784ba009c0ea48118eb22042522c42512ed290e0f6820e9483220c3ea48819106220251fc4af0dad28f60d082709477106c2b54a39886e1afa51bc4e500ee11e251ac5830d7d28ce41d8847911e211a518c7d3145f223c3dc4a2d834228a2515c071052928a62f1825d03ae019c34c4a2781560a52512c5ed0da9288e43c87d694430434085803301d61d9e00080450e8221f43b54745821a00dc3b3874380021d143a14a1f90ce210250ec81314370cdc3edc75d0fb52866284851b078d285e04d8284942b1f54509c883101528462828515078d283e0238049063d28361b68452854b089415281e6941714443844a0985b61c2a503c2db068d281616d89f0940706842d04a018836097434b47b787721fec3a6c0010e9e1d3211fc045047e1da443d87b693ff0b5c0b8c19d04d905860b88161009d27f62ec81b703a927ee497893b126a27e61aa843a888b1b44050848508c910f621e86a1088927de0d686570b5927d61b3845293e7233c4f8c08b04dd) (q (ReplayFast.packedGroup 6 0x105424c85668647223c526424584ae091402743218646012c1904a4f949e2f6a603c0bb0525301626d84d70e41083e1f183e5041d300e01580e698031af435d860e97ff198438f4bfd87b20f8c34a4bfb8df6181415545318a6214bc5414bf98092011c1934bf7816214f423b4bf587ee0fcc2b6452587760f04292476f90ba1dba599c66316662efa5f9c19503a1137626d84dd05592fc649c89450a5624da5f7c63f0d292fb62eb86630d2d2fae07f85248ea714ec24c87530e412fa61a8807d08852f9e212843e96130a4c14880af16112f960d9829097c71a5c34c83e30bfe0f1a5f0c3dd07b20e9a184c30b0612013a56ac25915a92f7e391872107f2182414881b70cdd2f7618d831d009d2f6e013806e97b30fe41f9869697af09640274bd5884a11925e9c6250c4227525e8c1b50cda16ea5e7c6630e392f362be8bbe9797182c0f44bc981e6047a5e3c25d178b00a40ea4529885214a422f473d90f61cf40004bc3805607525e0c09b08c92efe33185b8977b17241b98bbb8712117c5dcc8150fcd2ede4f186cf12512ed64e286d11251036e03180db00592ece2f686da8ff71fec1dc4bb1859e2c7a5d7c5ff0d2d2eb616682729757100c1c64ac1852a0a4c1148ac097530a3c0de8270974f109423f835508822bb42c34ba5896e17c41d6c02b07592e8e2bc857b0f6d28c614c82eb04c60cdc5188b96955f17ac5574ba18d5a10fa5cfc09d0ecd2e760d2829496df0d545b74b9b8d6a10fa563c6c30e022b1c21f4b9989361b5a5cac5ed0bce2e544f44b9781421b441424b958c36276a5c9c3730b5d090e1298243009d1e0e43c87828f13024422a475d8eba1e2256cc6ed15b227443aa89b713da2e4625386d695b31bb43aa89b713da2b642f689e914ce0b6c5c7c73912bd1dae3b5804495b31bb436a89ec8b4b1bb44d386ef0eaa26dc50c8b130d761ae4320836915b2116413485a4971b0dcc5c5c5730b552e261728b87813209ba3aac6ed0eaa2e164c28ac913d92e0e14a8b8180e209c25bfc40d0d312df60db829096f707743db4b7987b60f643884b7780e209ba3aac6ed0eaa27b25bac1a10b491d56376875516e72a1c4ed4b7185d20a4a5b6c9ed16c728944f447558dda27b43aa86d4956702e414a47558dda1d544f64a5b832a09c23fbc7f70771210630b87b69017296c40547558b861bb436b87550e0609bc136807d032a2aca3aac6d708f60d5436286ed16da21043aa880f16c601f413782e511e2020446984b5094627444e284f5084a10ea5b1c47b0d8a10f45b184e713a21c4427a82e511e12db62e183550d8a1bb45b68195157e243451285db13d2278c30f8b6f8ae6161a5b6c6ed16da257c2e183550d8a269c2c685910ae6278c2ea89e90c3e24341718b4f0e7227425b6c5c306aa1b1437689a705b61b5c137826d00fa06545598b4f0e2227442738b5f101e1d54420858d0ae6176c4f14ab388f60d5436286110b2221043aa880f087a2d8c4e884f5163e23c2435c573084a1b342208ab31012223c4354b6b86aa172c2c84b698916056c0684b6789ea2d7a5b1c47b16c52d7e2448b5e96cb149c2a84b638962126c4c289c516c30d5456b4b5f86aa10f25aec0b305252d6e25186d696b312d436b4b5785ba1c425aac5d30b41209612d86988ff319042d04749904a0ee43a487f896a706942d74b51844607b23c3c8390f0d284635c857f14221c22511c2950522026c17480d1066e288c3c14a5182ca29425a7c7110e161bbc5084b4d830e1c2c1ee8b128bbf177c36a4b438a122d0a40ac88f10292d2e0ba825906892d26164826c968f04e4034804e968b024422c4b43885e11622e8c2db14f10d9e2be83670ba2168a5a0c53b0e392cfe29b8566967b198431686909677197c2c085b8967314dc2198470966f10d42384b358492013a599c6b90e3d2bee3768afa966317bc34c4b2f86c6114a596c2db0e19092e12f824b009d2c9e3168b26965710640274b29815a11ca593c63b078d1fce0348221009d1cfe39f87f307712c9614181ad03561d9a591c87d0e812c461bf85dd06f5061e388870d0c5a18ec58841818302011c0c34b15884a118a02dc38b00b60e22586c1a5036e277c2b986c70b592bc637382a095c7199c1248696958f2214406c87910192a5636582fd05092a4e2738458952308a40ea4a8986ce167a00fc37908f1007632283c6800f0074003801f15e11fd63fa83b8948b098c17582a28f2b0b9458f47598eb21e5241fc2b512851eb618b8319009d1e4e29d87208ea71aec23943058de61be44f7405786060c12004c133055a0abc09b8ac6800f1e4c04d805900ae007c00380050012000c00d87ad01362c545498981152216544f882b302121e443a9880d107e2a2423d84a3148a1102544c5950db62a242e18b0c9527026c58a8abd15262b8c08487910ea6203454a847b096610f427a89cc85ab0b543864b21862a0a4a58bc6ed0e191e4e00e8b17003e22f43c988b3119e2c744638b1f05ca0b64468873711752c7e047826e963b17c45574b178f26026c02c801f000e0014004800300362c5a58dc2e513e12c6657f836e962f2c543d6c09301be038c0b5816d0f5a12dc4ad89cd13e20b9453bc73713d51eb604980e308f626045488595094627c4138897705660b941708a77084a260c47c86250882) (ReplayFast.packedGroup 6 0x24ec360894314f629ac4954a7b928228f449d86c1128629ec49c8a250e7224fa642c45507ba0db257fcaff06d93196632871c990724cc5304c818afa16f263fcad9186931f62f18b0498f71ff44424c678572319a63cc49514b931de114822b0e3d088e11181e898eb03cc1564c59972e31643fa4b3584ba2cd20c4c5c3010206242f689e70be2176c2f3898313c2276433c8b9913852cde010876690e3126c419c53b166d19e61aa86c50ae612343668373009a2b5c404880f108e1fb42d58679071118260ce82cd04d9101e203868283131b5c4e784f5091602042e18a2513ce182449385f10bb6179c4c189e113b210042b986cf0d8a21c41aa81891012203c14c88470fda287c4ae838f0b0e006c30f8677121616b40d28ac2831313d4040818910e118264e78a2509ea054404089e7091617c42f3898313b21004438883313ce154429387390e5a25744f7830d0e421c8c30482910b6608ac33741898916204c3ae815101ae03444078a1f1012211c36285c3134225bc05089c3093e260c1aa8023004217b42ed89e713c215cc367858713ee163433b8b9f031216b2438c6c517ce2d7c4384c73882a0ec2638c8070f7d31be287840f0add31b621487b698d702cc5394bef84ca1d0212bc25708262fba634c53b14b92ffe37d831517fd319e15982c5163e2362632c6510b55318e1708b1e98c3095416b834698bf0b641374c5d89361b4a62dc5870d6210ea129c2d704a5316640e87c098af27245cc89bc98ab2c7c46a4ad789022b5a629c7ed101d2f9e2408be6828b03ac0a2810a98a3203454f85910b0e0654358826b00fa110217dc2fb05f21d5a627c885101a10f2626c885101a10ea129c341068e094c5874c3f84c6027461f4c498cc21bd438e45778fee15dc3a1478b8a763122077c78b01dd1d26456896b150514063a48500984b0b6416b88d48027004c6128a829897264c4b488ab1505312624c8568988f10cc35f4c458ca616aa60fc347183e0d02621c1570ead31061338322987f0bec1424c3d861a0a4261dc30d052530e64d183c6986f26241e34c358c6a1c22619c40f0ad530c604d8b9c985f10542b5487d90fa23da616c09b05252c4e4608b1298570b6c17288da98530b8c17288d4984f1f74611c43f079e110226ac42701da13b461184d4984b0d341a484409847109c263843e9503109454080a69843225440385aa983f0c2c1254c1d84de023c4774187933e061a60dc6c913813066328871e982f0b9438640d392a6126c4a84013802a004c0694c15907a1fa2609c80f143e1632608c8450b192f8e2ff866e97b3056c0a788e4922f245c1e34b69884a122c5b48463178f20543bf4b238916020427a843e962301e435f48939126117a57ac2210cdd223e2b985ae910718f4388401d933e00720c9c1dd0af6064a43ec70d0de21c4443dc6450c6621e64a683c690ef077415048758c3e2daa3c2c7ed0f0921ce0ca826c90e3270c24f8982803b1c3438886ef0de20072437c1db0ecd0d5e1ab843c90cf219c46a82b511b121b62d185a107be0daa433c2b7058223d2432c5d50da52176365828290b31aec22a4857883615ba42ac41b0d31214e2178539109b1bf427248398afe1afa416c31515e9208e1f183df08b11e8e37e80fb0559066e39e87430f461fdc311819a8feb1b44591437f87ea2c421bec3f506fd0dee1fa837a86ef0fd41be434b87da0d2a1bac3ed06e90d2e1a5837686eb0d2c1ba4045905a0112000c82d00011f9641687e48e8f21743a3442b90ee10aa3d3c8770f4d1dee43b877a8fbb21f43fa474190fa1d023b2c87d0ec91d6e43d875a82631f7409840118fba00423d8c7dd0f611ff643c87fc8ea321e43a847eb90f21faa3dac8830f691e76441879c8ee3220c3b847c991061f223b4c8390ed11d2e41c874a903b20e440e47ef90721fba3ccc8670f311dd643387749043219c432480790ce21323f6c8670fd91e8644787a089ab223c26a4193911e064a35bc8710d6d201643986b68fff21d435b47fd90de1ada3dac86d0d6d17f642a85fc8f67215c2fe47a190a617f23cfc8590bf9135641084d48f3b208c26a442b900a10aa3cdc80708550f563fe83d48f331ffc1ea42198f6a08623bac7b30431064e3cf81928ee31e840c941318f3a04c23b6c79902611da63cd813080bb1dd402e40458ee201123adc76900891d5e3b6804480231d6c00847518ea200423a5c757002100063a580008e8f1d1c0004b258d9a2c92510c2bb14412ef65ec8be2974f1b345de4b9f802a2e7a435c6c510d52e8e1a78ba2809b1b145d34009809a00223afc0130ebd2c8e2408b2296d71b145b549f78d9e27da54ac5ef178d06be1318a94802f005c0d741b1802e06c2215c34d085519761f8865c8a670fbc299453587de14d21b0c34906c10096009802486ef00641bb437580320dd2203c3eb080d10261f58408814f005405340a5802a02923f9c3f90fe52d1e1fb8b46883f0fcc20f441d87e61072210c3f3084119be1fc866e8a8f0fdc2a3467187f219c22a4c3f70a9115161fb85448ce70fe43394bcb844e2f2a607c30d068930361bc85b89647109405084628edf1dbc0224a8180022c8c3bc43b98a660ee454088268e831d0400047d18fba1f423e3c88f0f8d087e034821e98171ae42dd4c0981720a4a5edc53b149b))) (q (q (ReplayFast.packedGroup 6 0x163403e8a5a990f1b3435586ad0b5e321c2324d498c0e1afa6a3c43100e211626a2c6e5158d350e05a8b009a83139c27a8c2b0e1931563048c549a7f1bcc16882ac9a7b1e5446b4d3b963e235a582c1a1160934e627384f5182e235a69bc4e70e1934d6615826e9a672f2c4164d3187be0dba697c951047223fa696c94f047223f2695c95704722412694c9550472240a693c95f053224a2692c22503d1348e418881516293486333871e9a3f1b0430d8d1d8ae617142c44d1b8e5a234a688c3091a22013a68cc3f907ee1c7268bc17f0689345613182fd0515344e2b985c50b59344605a82929a1f00ac0eb4d0d8052075a4a0c2d105b62504178895a83c71fdc0f1875694ff124453f4d0b8a721bdc3904d0989fa2f9a683c9d1139e1c9c4e54d058e6e1ce44f34d03839e01940e94d0191be0f1a506c42d092214445064a61933e2982593c99f164d33fe4a282bf11e1311e37b8c4699fb0aec1514437886e01cc2724aa9894a2aa23efc4410e7b1ac42c34577834a07322bac5750aed0d8639e87df06c133ee073813501c533e629d84708c8717343214cf78a3e18ec3874ced82de33b267ac65f0b023032679c25b039d33c632f85810b7533be05480de99db057c0274bed85662a6a595cbed19d22caa675c30d06820cfc66087f297e3135c6028bf10e392f362e68bcc99d3198c38e81410e3d339e2fb894099cb1a54391841b0a7e013a671c3fb0d2d33862f7869699bf17bc5de4cdd80520eaa66dc1b903991b6624a86d899b306940e94cd7893621c466ac6d31937176c64d4cd384b2091c12d8b0f06822d1c39087230dea3346647866e999f05cc1a34ccd809200b2665c30f149504a6050875d0f8603540948b96998f0b6458f42878d9e02842438373198e119435a86b1050e332663885ae998f1b3c40f881b0f86201c14386b30b5d331635a8464997f1b3c050837317a9319641e8586982b020c3a04bbb902a2f5253dc587182a0e224fdca13087524be1aa8bba91b3201c40745f7944a17da45cc52718c917de49f86d50b861b5c2fb894314f617c46478a87125e24f449d861b198a24d45b788431022236445c84a3096a24dc49c84f313f5236653d8c8f127a1b542f8892f150e24ec2fb89430c36170c662893516de210c40883550dae32fc46c87351255331636b85f71286129c399893899871bd437b82910a8a1c8c2d985ed0cdd330609a8292997f11ec2fb894314f62b5c21e893709e6126c49c4cbd88da0a4a5a9c84716a60a5246cc07d0102317c46c4cbb97720e2a3b9c0b90ee5314e629838e893f127c55b4cb98b920dcc1c64b8b8b8a1b1c32a8b8a971b1b2432a8b8c996f025c1384cb5990e119a659c07d08ad11d6038847499630f741b74abf833a2afa657c1b7052932b6072807101cd32ae212845e99530e242d58ca7908e1f9a652c42d08a5328e1a9858699431ac42d54c9f8b021afa64ec50908a9326e2f883768bef17dc512893e99331ac42c74c97907615cc50cc8470b55088634c8691044219ca2fbc5f71272286439c892a991f176c36a4bc78a4e1c725d3c6f10a121c3250ccc8f05b62e9c5e38a25127e17dc49c872d128a2b643868509143217fc38e871f062215125d3cc8f0bee2e9c64ac6d5192717c425d86d697e30c3c3374ba7991e24dc36b84af126a109425b892f0daa11ec2e185f71272179c2f685db127624fc49e857306aa1004366837307122e9c3f3852717e2211c3768c64991f323c5ad88b8991f1b546478a87127617b449f861f13fe23d2647cc930daa17dc49c85ed127e0b6c3968c8e99271b5c24f892f150a24d436a85c314f6179c49d85ed0bb624fc49e8c93153e2dba649c835125e17dc49c84010cea1b5c23d85a90e5a25143aa8c9311b2054427a85510a4e1c8438e830f17c5324e49982df0e1a143428f8c83078e2c3c2ff871e991f29e44a24c8382de2d3e12c8346925b1bbc385489f9426205a2fbc6d50bee18442e18b99126e2e4449a892d190624ec2ed893d191e15cc2128a7b08fe227c1aa84e71407161c498caed087524b664a85f70e0e2e4449a8b99126e170c30885f1125e227c2f3893a913f11fc1b986cd084a29ec2b98355009a161c41d8843102a1fbc232845f07120e2c29383fb0182159c25a88b88bef17dc5c889348bef280c5a786d5127629ec4998b99126e109436b847b096a12c445c892f06aa324c38486f10eaa1bbc1e383c90bee110403e82708bef0d545cc8937084a170c53d889f125a24c42fb8c958bb624f22fbc80f143e1fb44048847102a1b242b983730b0e117c2d5805b0bee196c2984c93925e2e6449b85c31276146446c80810bb624f433c85ed127d32460a7843f1017202c0684b4f969e280c36a819512761b5c23d84b5096222e4497835519220b9446c4c91973224dc2128a7b1922020422049fb884a10e453d892f08fe27ea648c5db127a203c50f85c314f615cc2c68355191f17c44974b4f92662d3a501c9331422179c5014bc78e161c443778a1888c7118c5e380d094f729ec4a04c89885a1afa53dca7b0daa179c49d86c5191128664998a18991b1bb435f4c8b82a20342644c091126929ee53d89350d8a28f449d4b4d8c6a1c2c5a686b90b3d321e40e884e990724cc64386f10dde320c1e385150e21321e386870b0a0a320a53dc431147a) (ReplayFast.packedGroup 6 0x23840508373084a1b34131857318a51a06372861b0d821f7c38084fd123226a447e89af12c622944c386808fbf186c36088850fbe24644d488fd135e258c452898718311f7e54f880d06aa02043ef4b5f92ea25dc3f588dc95cb1b5c0678ae50e6625e252fcc8f19a6297c1a3804900c6336a572c6d50b86323c36b8733132224744e489ff12020e3c2fb8b5f11ca0b64572438f85920c1c1c74b5f858e22a44c789670c361b0423d86e50d0226e424a89ab06aa13f462d468184c61b9416385730d9e186c36080a106e6306438084ff18a61dc43408b5f188a31b2340c359033200cc53d868115451dc613185730d9e06ac0ee81970b5e1dc44244c5388ca201640e8804988b194c0ef85fc96bf212c5af87fc98330dcc13186e50ae61b3c30d86c110fe22144238323153e16bc2d58d1f0b0e06ac329819906a631b25afcc4518d92b966418a5f961e0e3a525c6f90fe30c1c68c838f99a60cfa067ca87132a27fc4818621071e334c1a3833f061e292c067438f88f60acc16c82c911ce17dc372838f13761ccc4e384a7135a1fae21284fd01022b1a1c7c49b019f1ccc4e340c5950e03144ca89d90cfe2a1c06289d9191e1b5c33a86771592255414c891f018f297c24d84951992345a062c6d708f61b542e18c8f0cee2a1c56480cf0fe2353c6a680c501922b944ab890f0d9a0dcc050838f12a6129c6ac83550cf22f540638cba871f255c1b986cd0ae61bb423d86750a96100425d838f0fd62d7c390871d0ca208b42d5866f1092213c2ff883d0e16255c4a588a1128e1bb41718c2b11ee05446604b5f8a4e151465e814118312b9664780c501921b542e186d70532248469e8c391232129c39c8d5a8fd70ef41e285091aae1c321c7c3730d9a030c0638cc28193254414c891a818b1bb436b847b0daa170c33a849b092a345c2938d591ab6031469c82991a81031620080c5018e03245728b5e818b10041aa8c53071e03143f588350aa1356e48e829912a5314e1aa840118a62d7a6acc9190532253a68bc6ed0e421c741168d169a9f1bb464786d70cea2b2452f8d4b09361254664871d1a2f19bc1df83c50bfe1c2438582e50a41332636b849509361bb464786d5150e11b42a08469052a1afc0df858304da0efc30082e50a421c2252fc6ed1a32323c36b86d5150e2afc52f826f04e20b940df81c903960a4414a831d17ba01e435f8583077e0f14303803d0e3a2f5c2a24a5f991e1b5c5438a5e97af156c2ac806e94bf1bb4048807509761afc2c186070c021c742a987088fe3033c36a8c8f0dae19dc564898313c225746a787f11386126c39c89ce8fe3170c52f8271037e067414a890b01361fc252fc07d0cf202444da47f186e61b3423d861f0e72273c25389b516de2f54182c81d1085033e36b847b0daa170c64786750cee2a1c56481c3060a0ba418883070bee2f5c45889a112de268c4c189e1124e2c3c2b9826300a2096468b88ef031226d454284a71386273c1b980a114ce033c00d87f1017a069452f81cc8fe31b3c664828a819f054420080a106e61b3c65c87e70fe228bc40a88470eba0a2c23389f7019e06ac296807f0ecd297e1348aa501fa0f1437b858314bd345e16c8c8297af1bb45eb4cc399721f9c40a8847178d330605083730c3e1b3c20086750f0e1fbc40e80cf07121114233802106a61a842938d1d0e3a065c33785f518d92f1e2d584670ca22f1a61cc0810cf10c1633a81c30dae19dc5648305048e0cfc1a28c390dda0b7c390855b198130e6123833f0dae1b5433b82d9198223bc253818913690c1633a8c8f0dae11ec36a85c30e26345c36e8ad9060a1bd437b88b1134225bc4c189e1124e17dc3378c390ae61b3c13187230792149c4ff890b0c3e330c4e18373014232f423386530cae207c40b881b102a1f4441e87ed100e20c45b785af136a09e45c889cf0a8a10040938139071a0d0401180c905662a0c2a884cb0545330e4d186d719861b5268bcc8f0dae11ec36a85c31a321c8438f85270ca22f5c4c189e1124e15cc65e89c3198712542a189b5009e062412c88ef19da0d1265ec6cf06e6028465a85aa97af346433f41c3861a352c5ef83f70daa2f5c65e8ced03860d125ebc6d71a960c345ef83f70ab614fc5eb8c0e997b0c346608bdf07ee32f2660c0490096091c68b4cbd861a1b545ef8cbd038709640e1804f027e0a3a65ec30d17be1b5c36a83451982356465e8cc29ab30c341a28cc117be323c36b8aef0cde0f1465e854498b71c04442880d153e316a235cbbf0cc60dec235871c9aab141c2724ccb99a60cfc66583468cef2b2445e8d550cee23426abc70905c619225b7c6c516dd19fe16d86ed0dae28945438cd314f21c341a3833f07c6158433f46778dda323c46586d7144a233436a85c3150e23244608677118e1ce445d82db19a629e43868347067e0f8c33fc137161e320c33f89ff0c9119fe1f183c50bfe148438e8a850a8919de2b9847b094e2e6446188c506aa1b341b98d530cee19fc6544d5386aa1b142b98d5316dd355654388c9191e232c2b986d708f6289446686d50b862b2445e86c10c361ccc46384a71732230c462835516de1b341b98d53907629ec423867b0b55321664284569aa323bc04782709a9f249c14c895c9a9b252414c89129a07073c68182609a9706cc18d829094b7)) (q (ReplayFast.packedGroup 6 0x266c0b88bf50e4905c60b889a3191e265c292899b07e60fdc46083f9132a1b542f889730e5a26446c288df18722e444c44777933614945cc87258e5a2642340c72f129914960b889a3134e1bb46c143f982e22a744d143f58592299a1ddc09701ce00ac19cc431190905c64cf899b0e4e0ce41598725129a0eec15e817111f50ce61fc8339191e265a19cc19d150e2654392894d13360fd42d485c50e4e269c1dd86d70daa362c23d85f1039225cc39983391322333c4f88a6710e2237c34088c087f3266c136877706731c944a6899b07f21b5c19d83390e66264425385248eef1c9c4d343f987ee0fe439143bb8776269a392c7351335193e0d08b82878706dc51543c186e6117a1ddc3c307820eec49983f707f2193c1838724810f1d1c3bb80868a4b0fcc1fb856b068e0b6c16c852497eb12d45fa4d978156038a6cac6f31b270b443854bad833a2eb26c8c2d104dd167622c84550b3a0e841b64d8f833a09aa42ec26310b9363604c8c5e9b170fdc1fc8d8a97eb05e45fa4a598ae60dcc52c8b6e9b170c343914d898b5206e2679c5e3034233ca4cdc99b144a267a6c3c14f146136160b985190ad5360e1fc83f70e3a269a6c0c6c30d8226b2354cd7f13d21cac4ac42898aa61c72140c2890d520a026bfc7350e4e257a6bec6b30d4a0a0a6bdc9d713ca186c4f54d7992a62564396895e9aef1bb46bac70b07c61c3242ec2fd10b935ce28c87550e1935c634b83db0d2535be1bb84789adb198434a4d6b89e610f26b4c22d0d29359e33087229acb18946b1c35518b5358612d8346860718ac2d042ad86060ab26afc62d0e152ca621a8b289abb1dbc3be80a68f731ee41424d5b85d20bac3908d598df2339a6a9c6bd0b3d32fe56c85090e11324601380de97e302046484159804605622a6c6cd0a992a0637b8bf0869b0d345404a7f885a29fa327c6f90dea1bdc49946478c8e0efc3274c918d86324262dc6c318b531462e48d5295cb1b1462849fb8d9a27ea0acc48f02b11536243854c86930d245724cbd890e32f25f8c3c517e114c61f7853089ab1bac26a4ca18d9a328252fc48714bd30e62e28c3886c30d241b04c6d869a31b233cc5c90cf12a0600a8a808e9326643a44b8d8b8a2e3237ec47f197d064e133819281f71bf407d4b6f8b8e2dba68ac6cb1a29030e05f80c290a7140c4294009808e002267ac5d719e9190e31a86429aaf23ec1e3493392660f1a6a7c99f078d31ce2598c728fff2e5c3e187fe992313f46484d4d89ce10ea6a0c07101c934e62b986c5084a0dcc23f83550b5e236646c844093f711fc1b984250d8a15cc2e383550b1a20ec42188150fde2044232838b0882026c00d807d01c5100e41d858c871b27ec3f44159880605641c687858f0a0352693c6330e15322e0508485191534964d383c69a3f0f5c20f4d19936610b44e04c6b8ae6171c2c447a388f6123c2418489119e270463589b281f703ec1e287a31a4a0aba181c2af060607a2664c5c906e6328640a884719421192640c1b71901320e12c8d0c873711e41cd84728193032464183089903174c64047df8c621c2a189c309180e013a0e1c1b306260a42064c33f0682091c67640c3944a03145648d4d1a4e332464787df150e070c061872d1ab5030e2e486c7173203245c6837301862e446ac40c3890e1b141aa80c299b702045b34ccb95da2daa664c92305322562447c5c7111d330e0ef87a0998310c422c4cbb886a02e414a829300f606cc09d832498cb181c60cc4350d7d2e4e2e3857317252eee13d85ae95cb0d4c1ac87b694bf15cc2e383550d8a32fc33fc3050b1919de1aa86c50b1915361b983550d8a171c2b980c30b5d0e3e14a813d0521030e424884f1426207456b80c317a9070e4aa8299123d031e2e3857314f5031651281c3018a266c4f3867f018a070c4f38c8f0dae19dc56489590532031c49141c3818a2b940e18a2512b21cdc4e541c395ca031433b8a871592289436a86d70386272c4cd897f13aa170c23d838f13fe1b042fb89070dca189415e854d137e12544d884f306aa316a2a6ca2513360e3c2fb89ff120e0af454389d50c4a248c13186e5191e277436785730d821b5c23d86d50b862664456896b06e6028462987710a9a161c2c4835306b206546368a5f03be0b6447584f90e0221fc3e38847054209e42d7454d90762a7c40a888508ce15343804ae5818a19dc5438ac915ca289436a86d7191e2e640e1897f13aa170c23d84a713ba26fc49189ff0d8226c42b98cbf120e0d5440b862518c92b960628a87019e1b045438677018a033c5648a250daa1b5c6478b9912b225fc2e1847b094e27744df8299136215cc366837312460d54572827100fa2b5c404807116a52b962e18195037e163414a883b01362eea067ca2513a9031654380c5019e2b9439a895495cb033c06286d715ca126c5af4ae5818a033c36b8ae5094e2d7e399873512a52b9606280cf15922b9439a894895cb19dc06780c515ca1cd44a74ae595ca1cd44a84ae58c361b5c23d86d50b86323c5af873512ad1f7e4ab82991241033e06286d708f61b542e18c8f0cea19dc56481c3019e186c57284a717321f7c60c8ccb132e26245af898c983325cc6654b5f96de1b3433c83731076030c5dd47df8566186c36082d705b20b242fb86e516be1a0447188d711d2) (ReplayFast.packedGroup 6 0x290e5128b24841f083c1f28bfd044e290a710c731139938261c7899b0399380e1bb87729bfb18240f44ba1957e242234ec69d174135e603b82ae8a3f0b9449c8b130a3e335631d87108c870a4c0388d9085ab1bcc16a43dd986a0f743214c9d8e1a35d426e852093f30d6c21e493999ee1c34701870a8ec318b41e340258e821d84012482f8e9a20ba1f9c3f312be27445b189ed07e727e41f989cf0e56254a1f9c9f9038a24e44e684af07e524e64fc8953127232745d98b258e5e272a49cc9f91356254c0e2891d05ee22a44b3898f08f6327425184b7137225e42128e2112721b9c13189f105ca239452a89c70d8a0d5464789c906e6171c2b9886b164a2eee1b985c70ae61ed4629884917752c963da8c53010a1eec3f480a300b62c9264ec9cd13f327e43988c9d1c122ecc6bc4c9d895e3822210c42f19390fce1f98bb319aa108470c4ba58272151a582c5d916091086257802b0be22e941d78363084127e64fc87311c45326654f880d193210ea4fcc9f90e62253a4fcce090e6227e45d9872d12b127e64f887311c1211ec25184b712a230ac27a8c8f084a25244ab83731bfa2a1c40b895514261b144fc4421884201240dc8776960b15f45824bf383aa074c4cd826919f511de1bb84768b2308c45f940dd81ba09c22c5c58b0d3e1642716c3df0c91378e6f186929c57242c15c88f49c530b446734e27832a34721c6c5cb06aa0e341c44e25884a0292711c72912b938860458d909c3f06542c64e1d92060d5447c4e059c0a26ca70dcd970056386604b8e1784e2068419c41c59c2e009c0e2808b015626240704e17838a365a70ac5c713012d863628b609b2f022c6cb4235846a2a0a707cb151c1d384e0db8ab29c23266c0ea4e0f88ce0dcc4ba4e0d8bde383265ac57f0c1d120e5c9848306e632d2706c419075d382e39689069bef022c0714ca785a209b2071c0b301c603840318988951b1ff43e541c59bf22a344e889e31c162714706808b095e26dc21284b7130a11ec13881950342276c36285c71c0e071427a88f096c71ce45b141c5815612dc4c28373095e26dc23d81691bee006c14a81a5036606f40e2804f01e201ec35e886d13b6171c1aa8b93194e0e2a706ca8d13d9382e25189ec951b37e470584a3096e12bc70689c9137225e44d580ab052a069452981950342271c36285730b8e0d545468b9291b310941aa88d917191ade5c688070d6d38367058731144a35e26fbcdf701bd382e4e68e098e62256a6edc94113d505a6013816901bd05760ae8dda9c0f15cc1aa89310b19381636289d69c0718b428683c690bf1bcc42f4e0191d20dcc46e4dff828e054c3ab47e58fca1ea26fec52b1955006600a801917aa229a1eec3dd06d6190a6fdc6f30e1537e60db8a269bef05a44c44df58dde327a60dcc1b13d902be0578b009be735c46a74df18df231d26f7c17502c6013a5bdc1df16f50186030811c9bdb19145894deb93d21b244df4de9921218fc3178d4e9bcf18dc3158d4e9bcb1bdc2a0871c9bc701b420e4de19b5e23b26efc3650b45377607080e70162009c0274ddb82d2013a42fc2d30e150006000885e9bb3240431983c69baf1bb438f41e587a200340f1874303c207945414dd5933627f26e9c50f1a9d368637b8da09ba3013c4ca8c06931b26544c64dcf85d2373632885270e45372e6e5847d091225da6e5c9a9090625d2353c6a70d360d54244843a976f2edc36386cb124137264af86cb121d2ed65da86cb0d92246a6e3c8d30d9622da6e2ca95009d370e4af86c912a124ce3868d750e1623c4499890c99db33b436386c91379370646986c7119536fe2fa8a829b7b342c6a74dbb94022652605c6ed0e3916ee33185d918150dfe2e0837f0b7536e62ec86630b7d36de39a89e49817302c5a04db58cd2353a6d9c6690b0217026d8c50d0a3e245a6d7c50d0a3e353a6d6c6371a9d36ae4e086cd13bd20e637a8838872711541c984589b5315f435f4da7862a0a5a6d2c6f71b42168a6d1c4990ad9367e28a8d9e9b430da41e34d9f8c822bf26cec70d1aea14246a74d9b8cc62d026ccc5150a0a353a6c5c6f90d7d36164ca87210e3e150c675c667009d2bbe6758aee9b0717c44c24d11938e2dbc4e44cd389ce334a676c9e30d9a2712672c7351395334e3088afc999f26bc60fc6cd13512c3e367892295ab2b545874bf591c61b344744bdd92fa1b344bb4b8393ba2d3636689be966b1b344dc4b2b93761b344e94ad58d9e2b52587c9210da226f2584c9230da226fa57fc9230d9e2772560cac113852b56366891a95831b344f0417182e22b5253ac1711a210c4e0b88312819305c40644a5182e2334a508c1711655269e0b88ce4934705c4676425382e2094a4cfc1711699266e0b88b34932f05c460f43c782e20f1a121c17104850c260b88308843f05c410f499582e22f723d6c1710f5926460b88b0e931b05c4584424582e209124c4c1711581092e0b8824a92e705c4508494d82e2294202bc17100ad013e0b8804e82c305c40b049338a1a18cc69248fb82e213741e346818d02242246fc5090a36353a460caff08a51dde033806d03a91c9637786f11a9d1a0600e85150a0a353c3778d268a4b12344c043f98ef6029a1fbc9df0bda27720b8c171133d0fce2ed8a7482e3266c292868102e21ddc4c641718a4a)))) (q (q (q (ReplayFast.packedGroup 6 0x7d43b78b6f0efa20ec712832294b716a4067872b13d61cbc4f28a430e2610e47218e4115ee27047248e0513ae11fc1b9857306aa1c54509883d14b62c6a38ac849102e16ac38a8caa86bb15cc57882a303b607740ef80ed02021dac3a08a8306ba189c5514b618c46161a5aecb5d019e233c5b0867e96bb0bdc397871310ca0ba4397871316b921966e38925176e2ed449184a310c92d7669e8d8716ba306c71d8dea9b0f233471d88ce9a7b37045ae8cec9a7304ac00a47b985321ee452f4d0d8e722472680c49906ed33be60d8e1313bd1cf62518df6831b098c373818d10b918761ad861d0e79068e2e981a283ef1b140fb4989837e2622008c07f002131162e38cee96c71cc45b14a598d9a2962309c613188907de2e381f68fff1b443ff4989836e2622008c35900210e36362838c99df1b147034c998d8a3262664c6cd1c1d15d61a7857489071b342414a598b8e2962653c6cd199131163748c4499230adc6c34c7d8d9a34e263ac6cd1c7d310e0148e0c97271b345c94c1182ea32425fbc2d71b1d2fce1f0836c834715f40d14b61928227c252fc14f010203423e1c1a11aa10906120804e819f2a1c3e1872f019d217e31e885e8f871f0c5128a5e901712340a7808110162d8252fcc8f0e5e27723e1cbf31a8228945218b9914861f0c3978b1d12fd236630085828f87304406c8bf711b2028437e8a5f103e06543e18ca7035e17da46cc48d0d8a248c69e808111b130465218b1d18221cbc4bf4c118dae11ec36a85c317ee2f0621283550ae61b145e08b9d00fa20ec70f827097ef1cbc4df4bf3944a07aa5e0c42516c220245cec373102a2f045ce4bbb829638e258dc47f16c1005e3d3801694d30acc4338a69161a100e38684030e152c3637786f11a0129a628a86450e211f1628283c6880718cc16ac5051a0108be28c82d48327052c62140a58a5e02920c6c2a1031a06c206cca4301b20a6411789250f8a064c4c084030bde1054382c705036e29a2382c4150bde1c4c3828271131229a654a8e3c931306cc0dd894c8e0b24b42f782690e0a12ca4a6c6970d3218b43394705808e10540388075052626240a08c2f0a2a14143828707078e1afc3038690880708bc1e1c72f13c9064e06c822f053224943e28abf12121bfc05f8a430e2610e419483810e5e27947228af7125a275c70282b31bb60b9416888ed19ce053c1e18271032a064c0db8291071e37546668324832702041aa848d0e2610e44ef8e490ae600442c6819310862acc4088b6113810f0e1e1808106aa123455f89090e2610e44ef8e490ae600440c98a2a802300cc0cc8021002230420c9c355034a064c2b9899d115e25b420188091026203c4238797143e2c345b7858d0cb2189c0ff810d09da1eda201c355034a064c4ce88af12da10f422084fb09da1ad40fb874d10921fec32c8b0c832715cc0cb819308051f16117867f8e5627aa259c5ef13360cc40d981ce81e302d4078807a866317bc4cd8d0d009d0c861678c748537270451581a50a9908be19480d90186290c36b86d5173211ec25885c3144a323c543872f13ba25fc4df89d506e61b141aa85730a9a069414a8a2b013609c45ea81950cfd07ae395872f13cd0366521872f1a82233c4f289f10f8a176406c8981096600ac1178bf281b3350414d872f13ca1f142ec8a430e5627ac46789f105a21c4c194832105c6391419683310702022c0f585d90872249457b8e0513e20b446738263093a27041bd842504e233bc4a680d90b7a15c435e87fd00f61f2c53440d981b202a4708494d8cca25342ec81bb037a16d406f807901521afc027870310a91f16521872b1a8227ac39789e515ee233c38984390f8a08844c04af7834231f23e2c7c51a82277c14d89250e5627ac46789f105a2339c131879514861cbc4f28e4508720e041bb8a5513ae38145dd8e4d13822fdc21a8b29015a14dc07e807a83ef0d542b987c9107a07dc15047c59a82022c467473f964e353c2fec5150e110a6e3978d410e5627ac521827713ca233c49682d119ce0a6c3e28df91c8627042128af712122c6c47689e51c8a26744b687130872277c7208e4908fe29544eb8e050ae60d540458271032a381c2c684fb09da2a7c39f81df0c2e19642fe492d830e14542828d4f164e24b26a0c72f18e62d645214c73944a2332117c02b096631ca0f5cd41036a1994124822f0d2618b40f54d41929a039c07080270152013a677c5d9140216fc0da81bd129a33bc0274c73836a25346a080e68e7b1cf42214221805617bc20a8c731a620dbc1df822091330d542b9889911221f4441e8af103ef2dbc0fb858c9777109423f8bba9c9b11ec24e89c1084a2eea725c4d50f6d39264ef83810b86171c2e489d713ca18d4724836b077e103c1104e498bc618d44b9859e973b211c5ce888e9c8f13ec1ad843a9c8b1b743738ce705a2061c3858505164d390e24e8df6956317bc5584e41930212cc0158d969c7f109423f83c098fb18d44b98c7c9c7b0a441c7899b009e08b434b4a6394c601d46c84e3b8baa1b5269cc5c71a7135060da894d1a8138e60ab876a96ef2ddc1494d5d84c6339a633c08f11d9005600a8d5c98ab0acc16182c518aa319a71bc435017211ca71ac5ef0d2138ce2f189d69c631e3c3c04e2f8bb219ca521c73114863882711ca251395) (ReplayFast.packedGroup 6 0x290c0678325008a001c28884a505e21cbc4f28a0b164e10bc3c4804485ef08e45d042f1894a144435d8b2f0e4901160678e21064a0bc406789b30e5e27941928e050882290c02288ed05ca24b2022c0cf124a01140a780cf0e5e279400386cb1486105419282f70532391449682b305a20b8c673890904c619fc1dc8c5913821c0c31483370fa6223438b86511c691c0e5938707167d19fe23d84990f7202844e043b9856610540a785270772159c3ea8707066e18a61188b308773284c3c7854b010226744b685270ace139c28a850517ce0514085810d1a9e03b401a85f5077111060678731139a033c39789e5000e105419285ef0e09102622084a50bc22a24204862b0319110625286bd0afe06344fa4409886227d21e1c4310f110d3639b89cc864b033c33f41f986c60f1a0d7c6bd0f11036620a8c431605001e06780071c41005600a80a703b61de415082670e81001e0d780cf0f4a06bc067872f13ca2bdc067872f13ca01140d782e501b202fc3898329000e1444216849114fe28342298c6f04d20efc20783df01b62c0c024825d03ae38bc34a4007819e01144c081af12820b4467382e312120b94476814f13ae0c9439789e50dce0acc06c899d115e25b405f83291366381424683550102001c1198237069a07e4273843d1012204c3e387971442099c43b434d8e261b1c36589df124a06dc5158cba800f02041aa848d029e1b9c19b87d30faa1f5c3e38a130f06110452f80d70d6a008415181f7054203ac00381dd069907e64eb89b306aa38141688ce70dce0b9447682e312122504159871304620f0c3848611164e18b4219853709ca03a4204892504c60a8c3e587cf101a2a7c3ac844102121ac40fc858e881332ec35f8a2b036e160a1e1c2d119ce1b9c171890905ca250415987130dde1bc43818d4f081e1a6434a85c30bb219444ef86730092012c116817d160615ac293846d0e2e0a4c44c826312490c960d780d908ba033c0228299124a10244d98d190a2218a206cc0cf1c4206bc06c82f1819e1cbc57b89e481b3033c71081af019e260402289c1090e2674457896d0e260ca43d38ce705e21b9c06c8511078624b43a882b305ca2424476814f064a249414c8263014228c45cb8233046e1ef43e087cb0f0e2bc415180d503ba03ac59b43258a220244218827108b20db431d840f13120a441c7899b1ad20c921e1c0cf078503660d780cf13ae260402289c1090e1c4c60d89b30e5e03644f2892d05ca23b4040880b1636026c0508a13124a32bc4ef8e490ae60dcc38a47a7835e033c16887a5925a0f0a3bec0991791033e51280ce8ef70b446c8873d889a1c32067c0cf17221cf2067c0cf144a1cf2067c7131732323c67680cf0e5e1caa3b7c6f305a236443868d750e16141403983c7055f1814157475185c6220a39ec73116491cae51289b08b4f18dc2d3462989221e2230cc6290c321fea24bc19d14dd102638980d90d8e33ba0d7c1af0cfd0f2e3ad880108110d762bc85aa866b28040274221814228bc40a822083d70ca406141af8e5606bc19a84a7176607aa19ac731139d0c0e40a83c0844333145cb41f58122385a0e9c6c106a6188c1e58a7a838b131c214845e835f071402280bf035e1b5c25d86cb0d8e1cac4f08e13124d06be06781ae838b1c4c0f581af034e033a0d7c72b1369069e71d8b9919d9063e2bf8302831b140c6e94153885e2c9a0a3c6550b9216aa052c4210a222c9c42c8a0a814718ec5894045808a1c4c19480a5014635044d989250d960fcc254872b13d6144452b40dd80563212052c0450e260ca405180a51366386c24b84a918360712052c0a3008a0ca451f87131bf22d644d786c70389028e02288c3119e28945c888cd0e5a231a022c713008a1b1c36580a31836277c70989248147011436586c90e5e1c4c43280a31c7637045ad8cec8147233439e89be808b2d7406781f513be1cac4f58a430e5e279449682e312120b4467382e511da0acc722899d12da22bc46780d9087217645828e051bf2249413180a5046208dc19a823301ba1f2c3de81af10ba026c0d281cf03aa09a40138045024e028c02789c10cca127434b8b290aba0382022c76f008a1df43d4815281bb098c57882a303ba077c0f980eb01da01143ab8a830f521d0c27d818d010a1eec3c7810c814b033c521872f13ca24b41688ce7119e277c6fc892504c62c144eb84391c0a1764171890905ca23b41598e45133a25b445780d9000e1f2c3e687c70f921ef43d787d3112206bc42e8337034a050c0a3818f03b6069c10b871701360acc4ce896d115e233c052819503a60374100c08b01c102961008203006a00cc30b87430e821fdc3bc80a4831f051c6ff877b0f4e054e71281b1031e1ff2003c26315e20a8c0ed81dd03be03ac0768007066e054c6ff810115061e9c3a18627031a066410287af0f7d001e1318af103ba076c3e987d7145e06bc0c687a50f521d040228085006606641af80070ea107d62d480cf0e5627ac521872f13ca24b4171890905a2339c17288ed056639144ce896d115e233c06c87130872296c492826315ee088470289d7130215cc2e3835503ee1eec0d7885d035a06ac0fa87cb153e1ff42c68b6f084e0664313884083eb07dc3ea80d915e20a8c07581f5066e054c6ff835d03321d0a0fac573046e)) (q (ReplayFast.packedGroup 6 0xa4c04d8a5f0f02284c5f386c516e524ce067800711e2001c06781a70f2a27ba496c0cf000e27b248bc09b14bd244639c89e891f70b04304890c913b108c50a460b829e020408542b585660ad415b893285db02043ae82ed01ad03d6067800705d203d460489c485db02040a7875d0f2e297c085810d00a634e207ac007019e24a41758945034e27bc3aa82e90872227469f82d105da03d46ba860b0e15227600380cf12520bac4a281a713de1d54174889185a21c346ba870b0a0a182e5fd8d2485a7375c590860b00ee0b4c699484180b21d7a3e2c5150c8a2bf2196c48b13821e4c4e640cf865a033a392c71f00e201e413886bf03421c92397c0c513d51a0615988ed139a0b04340446d939a24b44f242b191de0b0415840cf8656033a158c6091215033e23680cf05611a6e2f884ba89bf137c35f460b8e3e1c346028d750e1617fc1e342ed85a23272067c0cf05d2117400387550e2a120421287210e3e149c17688ed029e0204149809b1082118a2d9cd750e1617fc6a742ed85ca305c38585ff1b5d0aae0ad808114be38c449b40cf8e5e033c00387550902109417483290e421c7c29387c50556339c17682ef05d6244444e85b311ae053c0408a5f08c61e0434d8a1316462474685860a8f8b0ba449282eb19ce0aae69f84e305551cbe06780a11a1a02840038755124a0ba46eb8721019e342c3e2460b8c160b8c47985b311ae020448a878f0e5e139c28a810d0216245c018803501da36fa397c5b30e1217fc48b8d9f0e5d1f163e285ff15fa154c36b47c5800e1d542d98329122e14546cf87090e5f247c1ed8c8f11ae020433a80bf124219bc33c8049122612c4581460b9aea27d2155c2d1055635d430583c68b670b9460b870b0bfe36c2067c2e9019e0a4c04d85b30e2a27922d9c0070eaa1204212845d087202fc57d85b30f8a1c846d588ed0a4e250a067c89105d2117447d80070eaa033c5068bd90e5e272c47587210102149c5b4472f800e1d54240842505d21c84293846301021cba506c75505d20b943e2892305d637c467340cf85d2117447d80070eaa120421287211132149c0678943829e020423148fb95aa2bec58440cf91ae23ac1758ce705a2033a44cc2e51ae5224605088fa8feb053c04087210a4e30b423142b188da0ac40d389eb05d21c52158c1a7124e069c17589431122028424082e90e42149c3fa881f0eba297c15844dd938627ac5cc89ce88db137417582e908da246c38a89c08f8b0b9444c45b38e3e1c842d986d70daa154c342870888db1f1423684dc9313109c21f446d85d20bac236489999ee2c5c38f8c05113111b600387550f262624506846d1569283600387550f2634324fac70b0bfe245a4c4cc0911f71f3449247c589ba0bac17481a71386302449344dd99ce13743e282e9034e224447d47c58f8a19d40d389419a0a273a3e2c1a711220ba43c989c305a235d4385870d055618143e2493789ea042a26ec2e9034e224426e89e7127e23ee16882ab1bae35dc386860b11f5137651282e9034e250426e42b1856223ba26ec891138624dc1688b171aea1c2c26e87609283069c4488ce7034e0ba444fc71f0cc21c842a089eb1a9e0b446ba48998cc20f1a448c6ed0df2250a441c0030ebd1f3e37a86f713ca270447687cf1a9d200658d889f18e91ebe2ea8bbe870f16c42d6838706e91d664c587ae844725b4457899d1a9e0f2454141a7800e088c3ac894505d624a44f68007034e1cdc4e841a7800e0ca43548aaf034e38ec2ef898513c61b545cc89db091a170c4004865848a1a523e7c53b10c91d6611182e919ce0bac39a87cf0eb12196207851710c91d6619687370446339c175875905d224944e688778dea1bdc6048d4b05262704240803890cb1c8c2b5866702c121760b0851714751d4e29d86bb0ea635ba01ccd4f1382109405a803890832df46d5483f8e421c7c29f8cea8eb3088c003832919ce0bac3ac89ed12521cdc35486d50dae177c4e88aaf034e38ec2e1847b0936276c4c289e310032f044e247598446339c17582e90e6e1cd419687590f9f1c543e6ca2512451d6649289cd13ca342c3d387210e3e1094240853f0cce19846a782930073013c04d807700e22fc447681610a2e00e408e47258c0e160a2d9c29105261c8438f86d50dae31dc09f85b3097615142f583c50cdd11b6149872108da1b5a38ac2930daa01c414881bf04e10d964cd8364864308c41b242b1859e37c2111c0070e6a1c54003832904461aa4113ca2513d9088e197832b065a1cd439b86c305d20c8411382cd04461c7c5e582b101d21d6404084fd02161e444068be71c461e4c392422391da27344f287cd0f4e03a4212848105622fc404d80a1124a369c5ff8222844f0aac38f82270c1637f23e6c6c311da273404084fd0f4e042c57c8be686430ba419047a581fe1e923d7c965114e2a0a0f5c29903d624923d4c7210a4e2c523d3c79313811e963ac871505562f2c38f4759859e1cc6475872f944a23b2392c705137d1c5637c8b6c8e0b28944e047038a7638da2d3c90d018a2422117c26703ba2bc2067c6f30e161c346ba822f019d110631a870a87731bc41e34365805201ba157c6fb055d0c9671582c3107d0bc6378850518690b561b285a68147028c38840cf8c5a0b52022c283050a06b40d58b9e800f) (ReplayFast.packedGroup 6 0x33c49289c10902028436887b914be1a8c131878119ce284c1688d3717cd04b60038039013a1cc43aa87930a76302c1168329124a17f4673840310ba0c7c27385150a0a049c09e8d4f0b6617d42ff866913be1b3c4ef892504c625b44ce88af0a761cc460586510102053c0678439025a11ec24688330ada11cc4c08371072e0e442118d531c0a275c2e285730b56214442487db142620f43da83370c3a1bac11e8234825b277c131896d133a02040a780cf05c6242411c83370fa61f543eb8a2f0f1e284c3c18283021a10f406b81ad00a60034096875e8bfb001c3aa85fd05a216ca398c73513d5100e2018afc8cff1e4c29d8c0b045a31246cd83870cfe217418f87ff027a0ddc23c8433078d19fe1c3853b18921e4c1e385fd8a0a10cc27282a70e190e1e31d85fc834f28bc3ae838682373404239409d8a9600e40678007124a279404e875508da046c4e082d1090202843688ce704c61ee208dc53b1b36312439f850517b60ddc398409d93d62794492854b0072033c0038329013a339c00c89c10a76046c23d848d106626041bc84150ffe2f6c2f78ae310ba069c68587530e462ef409a87f2823727044f2853b189224946738263019e1f8435d86f71a9e215c4ef811b0d9e2fc404d847908e619fc1bb4857881e198c2ec8d710e461a4410f88908fc327044928ce704c613f436189e512da2674040814f019e0ca43d38b411b36199c4ef811b063e1b3c21f81371012204c3ff8a2f0eba26041c3c12d01ad02764f28925007210e437c809d08f61234240898113821e9c20a87ff17b617bc3d6821f00c62ef434c83b1188e165c698409d813a270421280a117e1027637c84fd0d8627944b6899d115e02040a780cf08ba1e4c5a08d9b06321eb432889df13360144367811b17e210fc04e8809102628bc42387db0eba1e5c19b80d7021a215c11f8003035a01146be838717de1f8242bc4fd01021b0c21f8809145e1b3c028896d133a145c56386af0066011208dc9df0d9e14ec06784230d6a046c3dc8377013619fc23945178c22189471988548237033c21186b508f2026c3dc4039807202fc08d872f018a0cae3ca88ec823700e405f80c5069a00e405f80c5007207ac21c80bf11da2c7c6db88ed1a9605844fc885718ce145c283811b04e2353c3e18661083609741958a0093f314ec2a68dd090af290c29c853f009e266c20d8857097e296c2f783650cc221541f38d4e8f170c742a242d3862a0b4a278c4f113f1100e3c9853b080604dc605822d063d100e3c9853b0f16283c605856b0d0e100a506c41d0d291cc62198541146d100e1ed841e8073100c01c88e50e721cc24fac4d7191e345a49cc631078d21de368822090bb04dc18f40398f2a00e23e7c7cf139a209e39c89e48f9f0b9449c4403800e00e43aa889911da2894475840317321b5c25888dd08f6238c5438c8f11ce23a45fa8e010f9d100e61488d51aee100a3ffc4150a76368a3e1cd4f132a1bd441f44dd99d20c7a096c0230042011201cc12d007228944a0812d11de00e4631890b144a279c2a58b99191e2c7426e87c3158227844c1848113b20dcc3e7c61f18a11e165128d0480331b4436180188e0b1cdc672460f8f0a0e2a096c039025a289439a88ea83230c5414840198dca0062096c039025a1cdc5128ce50322120451286d709621b542e18c8f0bf72a1c39a845d13aa25fc4ee8b831781064639b8191069f2894672419197321c142fd412d807204b458f82cf19ce033c372873708ba1b0c0038c8f15aa006439a87cc80331204212845d0142098c1428c590ffe1eec3e083ef069e1f24509881d05420a8c00c8190825b00e439b8a2519ca04b42fdc735137d04b666b8039942a04b401c89ea8657072c03741e78c5615fc0f3860e83ef18dc2f0869080731cdc4e685fb08ba12046db80bf18ce09c44768d4b02c210e401c831d132a266c2a6841b0e361a5c52d81cb097e01bc08d856e8073352c43b8d0b0e3e0a4c3308038825b27ac36180cf000e26744b688af11da249416782e119ce242437282630e6e07dc212848118b22e5c3dd87c914260a8415181df03ba1344096882683ef033c67386e50e6e2734492873513ca098c4768329138214ec3e7892d0d761bdc37a87191a9e145c1958a0d149a058431b89810452275c2dd89df06ee1b3c0fb84790f76285a3e7c737139a1f3c0d345fb8e6a279439b89cd11da270429d85fb063615344ca45fb93ea1e4a2a6c161147621742838d4f0dea15320c8c4d1025a17ec0c888278a6a209c60a8c2694b717bc5004a43985e12fc2b44a15963e23b2506c32b081e087c34a49f58e6a1f3a4a1c1a712670ca439a88ed13822794496c53b16821984116831f02c204ec1958d4f08663552448c3e30ad5190e24589cc8a9b1c7433083c70657145c61941a793821e4c07ac34d13d5033e19580f5000e033c174892d034e07ac6478ac90522278c4c281a50a9a2dca0d3c933000e24b407a81a7019e27bc174864312860b4427a894513a20bac49482930dae026c258898510162dca321c007034e033c4f7875505d2190c4e8889113e9190e06782e9000e190c4fac94505d62ddc4944643926603d42408007034e033c4f782e91a7e190c074892901420aaa4a1c9330102001c49680f50902033c0d389ef05d20b444a282eb1252))) (q (q (ReplayFast.packedGroup 6 0x27601c802501ea08d44ef80f7189202746a78433000e1d5438e86670ca21c8449286cf139a13d44b6899d115e190c040814f019e0ca411880fb19ce0c7c09e8479073611cc1b88377072a1a64308863d0c6a24244eb8233046e15cc11e87bb0f7e1e3c4038a21035616c211ec2630d9e02041418045035606641af8a2119321e4207dc039004a03d411a89df01ee312404e8d4f000e1d541948059047a18f438380fa847b009407a80070eaa364a04ec9df01ee249436783290072009407a80070eaa08d402c89cd09ea25b44ce86430102053c0678d750c760f6411e83370fa61f543eb8a2f0f1e1e0c08680d70006014c168809c847b001c07a87550e3a199c3908329017e10e4168831f027a18a4261847681ef0ca401c80ff004a03d40038755046a016421c85410a862c9c29083d907ca03dc38d81e393361a5207bc9250d9e001c07a87550dfe273427a896d133a190c040814f019e1c7c333804f00a203dc3e987d50fae28bc3c78783021a035c001889f013903de02886cf000e03d43aa86ff139a13d44b6899d065203fc05f81810c8602040a780cf066e08c4037801b01ae1dfc3c08a2f0f1e284c086843d113e003404ecce704c6011202cc70d15fa2c9c6f284330a82199c2728721054e03dc18f4025800e027402c87310eaa00940f1847b091a12041968981138226541bc84170a762ce42b3871d0a2a36d20f1c0cf0072053c04e80590e62009417b83370fae1e0c0f14025813a009423d848103cf1c0c4e041e183b606a43ba402592da26744578039013a01643988081029e033c11e89c1048a0c544ca8ce700a2009427385150a0a353c2fa82f7066e1f4c3ea87c70f1e284c0a2860b021a2f9c34e843d01da003435183d10f6e0a840f08a82804b0274122831b047a36ac4e089df000e016439887550cea2bf4308802503ce2f8c38e41e78c222654028842512da267445780070eaa152c01c8081029e033c21c85270a72118c5308d4f013e38144eb85f50c6618042e286791212079c11c84ed09f60cdc54187dd0fb2195c4018821080d009604e8245132a014411e89c113be25b4457803900b21cc4040814f019e10e46cf87c51c0a275c484867904720cdc3ea87d7142620f43c18ad71a3a035c1af81970049091611e89c1084a36ac0038039013a016439887550fe908f6003809d00b21cc43aa86750a761e4c38e831b18ca19ba0f3c90904720cdc44e86be83c7245c657412d843e018c0ea40bb932a20fa02cc09d000e279402c8755017614e45e7811a817700e404e80070eaa02ec4e08387025a02040a780cf08722c9c39f87c30e12198402480470836139c34a8231048a0cdc3ea8a1303ce38145f3411b81760df421c80bf0a0a0bc429c8d0b15fa290c38e89950d0a1a1c0318567097e2c641d540bb8a76312439f8505047901664f2896d133a22bc01c8081029e033c4f586c309fa02ec4e0842509022f9c5f888091026027c3e387db0eba1e5c19b80d7021a0164001811b0dba1be45638ce703f60f4c3a2803704ce1d8c15082150eb5046e0678039029e27ac27e80810d86279405d89c117ce204c3ed833704621204212809d0236198c38f8315132a339c20d86e50d2a1844563411b8072053c4f584fd01021b0c4f280bb13822f9c4098797021a12043ae80d70006033c3ed833700b2182c212880912da2674457809d1b56277c08d812d19ce1b940768ac703f60f4c3a28ba3188104b65ff83151b79046e4ef89e5017636ac01c814f13d613f404086c313822f9c4098797021a12043ae80d70006033c3ed833700b2182c212880912da267445783c90236339c37280ed158e2e8c0fd832304ce1d1208dc9e5017600e44f589c1084a12045f8809b1642027205dc09d0a76312401c80ff065202fc08d86bb0dee353c207812d08f612342b6856708e6260405d817d00d20fe2096c53b18921bdc6a78857013a1be4673845d007227ac27e86c312da267445782770102053c06785b3132a014409683370faa078c5098b9a825b00e404e85b30e32277c29d8c490dee353c20786dd09fa08c41c88bfd025a2f6c4c045b38df2339c37b86dd0a76312422e84fd0d8625b44ce88af04ee02040a780cf0ea61c8c04d80bb0cce2fc452f804f0d6a109c3bf878100a2078c3e3878f11020cdc15081450e0208542fc82228237027429d8c490f26361420d811b08f612342b685671302087c1fc8d4f086611cc1468a9487f30ef466f411b813a361420d8793062a366c29d8c4913d600e41fc8d4f086616cc35a8bf10136046c23c45b393d6339c372805108ba13f4361896d133a22bc13b814f019e078c19b83910c221c0443f888b0f8e0bb410a82a083c71b9427e86c30102053c3ea81e30f1e220408683d30e010fe604e8793062a339c6c2805108ba00e44f584fd0d8625b44ce88af04ee02040a780cf07920fe435a8267087e204c3ed875d0f2e0bb419b80d7021a08cc001874487f30f244f5809d0f260c546738d85083601446cd853b08ba00e44b6899d115e09dc0a780cf047a0f8c0f18391066d0e6e23c839b06ed078e37284fd0d86020406787d30faa1f5c3e3878f0f060a840a28a5f142610fc21383f903c50e463148e02847b366c29d8bdb1c0504b6308863713ae0d542e38c5a813b00e404e8731025a08d600387550102) (ReplayFast.packedGroup 6 0xcdc5208b6e8017000c6478003163a0ca4001800700161d5400a805315aa00e40408a8701ea003449087cd122619e448f400d800e1d5400680a70bed03d600380030daa170c56a8755007202040a780cf1236262c4b289bf12ee26f44dd86c50ae60d540538ce704c603d4273843d1012069c40940f586522bf4386861105c6161c6978a1b1089029e1688a6311b21c2a029c53b093621c462e879318160ddc1168be3072e1c2c2b682d110b900565128002801b033c13180a10f71002e0018039144a1b540c485e70be22e6439a892313aa25fc4df80a11015000e00181eb001611ec24081e70c85002e00181eb0016273400681b716fa0e3c4ca88270cc617644cd87770d2d003601c8003001627340f58007002a1d5441389df010210e405f800d0c2218d43168b2713ae15cc053899500a612f44e0837d188626042e3804c814f1c8446c84de801b277c4e680ff087202fc3848037063a26544cd800d0e3a194451689d70ae602ec4c080a70b8e336c4e08dab10120dcc50c40bb88322cc2053c4c31c6d00de60282930e4204fc6048544802b000c00589cd017e1cdc397400b800607ac01c8081029e033c0038439017e002c4f28015036e2df46578315132a026c67380511b6e1cbc3aa8abf05ee169c01b8d9915fa184470989c1145609c403c819503421afc4eb86490ae20ef420880bb025a38142b5871b084a020438e85bf0a4e0dc4230881714262f9c27680a68177170c2ee804d1301029e40f88190f620814101810503be076c3b68222806f19a42c08df51b661c74237837e804b2acc4e040158006002c4f281eb1a9600e40408007087202fc4ef8db70e5e1d5400a8995004a2f8c38e853b0a7227041be8a6113ae236433c86bf1302105c014807500f22c641388295037e0eaa012c00303d602fc01c800b1b6e1cbc0038755002a2654028831519ce2afc2d389e505ee277c4b6899d115e020421c870909ce14542828d4f0bea00dc21e802506a238144b98b74806f02040a780cf1026203c3cb860b021a05140768033006a2a0c3db865703c1009628285151a9e139c5f3843f1382108c29d86bf0c0e302a00ac7250525002e00181eb0016198c5be85d91b75002e00181eb000e277c00587550176046c20d825d164e35b439f400b800625b44ce88af03d600e4040814f019e02fc39786c309fa002c3088015062a265467380510dca1c04563887f1116221435a84270f8e1e5c40682a1021a05140f2843c802b1b0c149809b002a10943668be7158e202436e88150f51005660489c0801700e405f80030e5e13f4361896d133a22bc0f58081029e03fc06783290666005418e8315132a266c67380510836215437286950b8617bc2f186511302275c2b98355087a316c409880f1022145c31186150f2e287c305810d028a16340768a830016066c0c581a904310056148801504ba06ec12880bb04da1be417340159a96342c14889a70cc2353c20786990bde178c0df898113ae09c4604829a801b1c6c26b8bfd0a41000e01289cd0e72000c0038039004a03d43aa89cd0c86053c4f2800d15f6198c674831b0e3a149c4cd866309ea10e4508898107ba275c66d880d106a17646718550801b279400180070072009407a8755139a13d44b6899d115e190c040814f019e10e400a89c1006e0cdc3e987d50fae1f1c3c78a130f0624dc0868be70d3a10f452f83d1001a1a8c702809b0c6a0a4c385831505c6339c48480ed16f60a8201bc01506fa27040128439017e12f44ef89e5000600e407a89cd09ea020401b80a70c2218d45938e0513ae30145f38995101e310c50f8b6f1301029e4f289df002a270401b8003000e00e401280f50eaa273419480ff017e0604321870b014e3124390871d062a26543288ce703f6353c26c86bf145a160a053c4d70a8a0c7409f8292806f00e401280f5139a13d44ce86430102053c003843915fa31fc308863d1c0a275c4848be7046608dc409880f0eba1e5c50f8a5f01ae04345b7809f110500564f2800304ee001c01c802501ea1d544e684f512da267445786430102053c067845d1b0a014407b83370fa61f543eb87c70f1e284c3c18937021a1a7421e8a5f01d204ac1e8800d014e1de43b28037002a339c18a8d3e81ef001c01c80ff004a03d43aa800313ca02746c2845d04ee273427a899d065202fc0c08643029e03dc38e80fb0c7a18ec31a86871212275c11982ed1026336c4c0803d064103ee00180070072009407a87550e420c54673871d0ca2312411880ff013a361402889df139a13d44b6899d115e0ca405f81810c8602040a784390e1607ec6a784c5086608d404d8a5f0556311c3c0878701d615c43c78a13021a1a7421e83d105c603ea11ac47308f20e6c26183950d3107ee118805109ea25b44ce88af0102053c1e483d907ca01bc00d80d70f021e1c3c78a13126e04340a2869d087a03b400682e3174603ee484823303f607cc3d98a8281ef08c401c802513ca000c07f84390a8214845fe871b1811027657e8c7f0c5a2c9c029c583188d000e01289cd104e00e401280f5046a001c3aa80ff08720ca402c80030cc633a46f2852113362ff2001c925007200944e684f512da26743218081029e033c4ef86cf013a0cdc3e987d50fae28bc3c78a130f06043406b800300a6011435186b51645)) (q (ReplayFast.packedGroup 6 0x379462488571a9d03664768013139a279400189b3065202fc2d4812d13021054252813106fa036455883a70a0611445de8181838e09c2098c53b17b631240c6412d8ae616a400189cd00a61b0431282c1029e0e042e383770022062c09882eb1ab204b2098c5c7050e06941b984870d9e08843bf87d31076035419b8c6b00361642009c003139a014c4f2814f030217642f78ce713be26041bb818b090e170c14381ab035a0dcc36086f90ae6004409686cf00062734029871313ca26cc31282c1029e25b44ce88af04421dfc41d887f01a20354635858700fa008c0ca835104e61d0442d876b024e04c429386f90b86004c20d81a9054e214c624871d031a353c3428a3b00be0fa2098c3730d9e119c65e881f0cba04c437081030e0106a638f80f50e41062e4d989c11a32124467c412d8d9e000c4e68053029e25b44ce88af05d20bcc17a87a7090e0dcc14381ab0ece008c06a877f102a32846e684668257005447689eb0e6a2424160814f0e6e000c4d981a113ca178c0c7812d02562732096c6b91b4904ae00189b30812062c4ef81a10bc604b4174812a83172f346cd837a82572604001892500a626cc2d4837703522704243837310ee1dfc3e980d5066e006c0c540158f2a00545128d05002a07845128b91000604ac4e741e1802a000c4da81d1944a000c0cdc735136100560cd801483731304460419b80062e244d94015802a27ac00189b30132352c1388431034203c400189b30336144c1a6419b809e115422c87371b6e27344cd854d094a0db45f9882317ae072c42a40158f2a00520abc6ed186900560ab87850029055e53b8015802a066c0018157172226d20abc003144a04ae39a811a802b005448489cd13d60cbc6db812b19ce1b944928263000626cc28981431552260402982c3133a22bc07f809902ae275c0dc81a713be07443dd87c9054603a408e8bf308b2116c35e86bb08d507465cb8281138206942dd41a78d82189437282630d9e171c0d341b98d8218943728263133a22bc2e185d913be1b3c0d3c573050a1eec3e4883d11021ed415085870e0213240ef81dd0691055e00189b313d6339c372892504c6050c6db8aa913020cbc02982c302ae052c2f181a1031e069c4a1845d0da22e5c243837b0f761f045e687c9103a277c15082a306e6077c0ed80e908ce13440dc412b800626cc289812a837306842f1818f034e088c217853909c904ae0a1812a83531244634412b859e1df200ac0151762339c192812b03370d3c4e7412b8006289408d8b91025500564848015124a27ac6db8003139a014c67381811366144c16180ff0132066c4eb81a90d76216437b86f508b212446a789c1081e0f7c5248a30835327ac3608625124a36dc00189cd00a6339c0c086e504c60bac161896d133a250c5188b970f761f2441e888105420a8c38081df03e2132c28083cf0b1e15c42b989df0cc633a45e883348337000c4d980991b6e0684204818f0336069e35c86bb0dee16844118d4e833724946738db701fe0ca405f812d141e24b4499802d06f628c45e6818b8462074463b81b883031b9413182eb0586170c2ec85e313be275c36785730c4a1b0414287bb145e1f2441e87d3054216240f88336802b000c4f58735002904b638f8d0b107e198412e8dad10a904ae0018329123226ac6968b99146226a208dc9b11722272a082c2e91ab61c7c07ac5270ca232f2029c9b3013602844e08d1909222b4a00ac9b30e26273428982cf01321e943d680f301e9000e00380150006014c4a282b913de1d5415a4053802a001c02988f111f6000a07dc1b306360a5a07bc233108103d6091805f023d033e41785348073135c68b4015802a00e40018439017e014c06780f519ce0adc36a8a69192503d656480070eaa000c21c80bf0c120acc385870d1aee289454386d70c9212ec2ff8288819f001c3aa800305661c2c3868d770872323c5438b9911b2311c290405380060acc58f4039802a001c3aa8003056600e4476868105822424570882680730054003875500060acc6b987ce802b00540018039064a339c15b819d1aa100e60018bb10561005662a8003800e000c01c89d1002a244201cc003000e00e44e2801513d227b402989ef11322a1c58e8c8f11e2276c4c28c3913c5014e001801506521aa201cc003000e2e644f64015800e000c1134013809e1eb4690400b862a3022001c0bf00060314001800b002610e405f8c948027000c6478039001600543828003000e03fc21c86d70daa2a1c0c487551a2e15042348c8d11b2160c38483bf0a41002e001800b08f61b4c240848d0be2326c4388976801b02043618d088017000c647800b000e000c36a85c30dae12c45cc8039002a003402981890eaa1c54169899519ce01442128081029e033c5438abf01ea03dc2ca897d12e223e45ee897b04720cdc51187d30faa1f5c0d2884714261e0c6898c2309aa297c3298657013e004a07bc081029e033c19480f70cf22c6c6958a1c81ef1094040814f019e0ca445589691a522cac4e98993066e288c1b987d30faa1f5c0d2884714261e0c2d780d70d3e15ec2bc80211846392a07ac08112fe27744ea880b186231f2029c0030daa170c2fd400d802a000c36b84b117321b5401c814f019e26fc4bb89bd0e6a06241948a87157e26ec47f8d2f0c3e) (ReplayFast.packedGroup 6 0x7860ba834683a312bc55b41c7885231b41a48b6083872e4c5198c6a8373308438b41a98dea352438f418d8c4e08141e8858a830b000c00a89b7138a2a144f641618dca0c8a0adc52d01d6119c40c876c82a717844cf408381060d5a098cc13163504ae5438954823b028440a88771942373c233411b944a256208acc7b0e0102e608d8a55157a25540458b591292254c05c895d023a255c08a861b1c76256208ec11d16b6254208ec5c709e612241aa86c5084a0dcc21d8809101e20543f68c750a9e0e2205cc11d1292254c24483550d8a1bb436b84a312a21094095843b191e02e4404412b89ce13d460b88da817310e405c411d87e6370c6e484a301c5045608e8b5902290476361811b947e253a08ac95316be1b5436b8a3f12b217ac23d84a3129e177c2ea894912a213cc4aa895716de0d5421289308227106434b41118a56119a087c2cb1bf50416329835c81d30a4454a8994817320544a7895718ea149c5128d16814f001c4db800311a502961de83c50c910276379870c80ff0ef41e2864c80c302a4550405995da2c6a01cc4af15723212005c099013a330404c8271013a002c2cc84310149002e04c827104de027401c83631a96002c21880f108aa16740278493074612941ce8061036e06ec02c806f02222a9403f828d078e359c5ef4061852a075403b806080730264138809d17e60db41eb800b0071029622c88391b421afa04ec4310a3a142c05383c7013a0292053c51d0a1620e41e340a581322e1c089851d0a16144c07883c7154a1bd405c86bf00b2181c38e409d8dea327a005c0991b1a09bc6a582e505c2043c08a815d02c210c422a8459154a03c400580b9030a1304034806307420d8c0ea828d036e01645ef807f1ace0f1a03fc6f709c901662a284e1078a28d2005ca25018a0164005870511a101664ae89530e66256201cc11d00ee0a4c14a8995037606f403740378342178c0eb4015802a00dc00580390dda067417186d70e7a09aa01cc00300b219d437682e3191e35dc385870d0c6630dc282803880b3000c3954037802a00dc02c8a251722250202cc015006e2e445128704806f000c4da81d1002b002c00184971365004e1ac80210c1d002e01b800b002a004c02c8c8f0dda1b545c88a870e2602441388431037e1afc1c788d90b0632fc30385450e3901660058015144a01645128d0517221cd44e740598016000c4f38737023500de0058a85002b000c00a800b0026323c01b8ccf135226bc470814f11fa0b0405f8a87135a15cc02c8c950dae1b543958b1d08f6170c11c897506e61c5417483370fa620544238b930b56069432882951816026c293846680b3000c00589b50e6a1caa01bc00b00060414395400b8026002c02c800313661bb405f8091086209c40d0803713ca2ad42888a0b0f121164411807e806f1bb40488271034210c435f809d014a13040538509006d029e57e839300a62362052c6ed012210c413881a1013a1154210803791be00dc3c58c48813b14441c380a508b201fe252836c80b3005400189b300260ca453382e703862c8403b882d086207a43068d8a80a706dc6dc400b802a004c00189b30016014c4f28ab51a961bb429d8a0b1c262f8c60540538dda361412e818b0e26384c04e88df0e0e1984349809104e206fc559400b800626cc1948a6700160b9a009c0150026014c02c80e9029e04ac5c880a70dae343403f8739120101fe001823900fe1ce406c412b8256053c0018329017e246469689a900fe1b5436b876f0d3504ae542810580062e6439c89aa81d301640098053002a000c47088d511ae04c411c815b150a238c03f80a78dda1dec36b407f99ce219c51840598026014c37680030f9a289464786d50dae2a1c4d88aff07ee170c2f8847b092a2754053857312fe26fc673810501420dcc1318b970f7e1f04403881d178d014e0098015121223b40298ab50472000c4d986ed0a221c3416880031366144449286ed0652339c2018c911381014e3768003136627940c588ed00a6152c492899d065202fc07482d100b204ac67389c102a60e0403f418b9abe367203fc48501421b440a78c9105d6098c11982850f821e1c64580d500fe21040abc52d01d61da20a9c6ed02a6146c28488df164e2cf43308de282a71c240a981b8825706840ab818f11bd016637680590a12237c593866118921a4c2a1899a81d3152c47680031366249419480bf0b86178c2ec85ef13ae277c4c0857301d213044e080a106e6056414381ab035a123c2a58003136625b44ce88af0dda041443b877f191601f403f84210e862c9c3ab8afd024e237c2a28c4881d31bb402c851b0a12237c593866118921c2c38f854305a2283c4cd8a0c80a7279400189b3124a25b445786ed0dfe1c4c19489cd08da014c50585110cfe2c9c4e0842f0a7213940748e290da2053c1608c9105d6098c14287bb0f1e1f2414f81dd03e61cec084889b00fe1d0a009c01302561ce40018735136a2e444e7413191c22e44472412b802604ac096ca2513cd04ae009873700061b542f6811a81b326ac24a89b8802727ac39a89eb0256275c48480150e6e27944768925000626cc19480bf139a004c06c89df0cc62804096813106f610542528ae31606013c0c686f519d104c63318b33177e16fc3d686b918ee1372096c6630a76))))) (q (q (q (ReplayFast.packedGroup 6 0x362272c55301b112a625480d889c3144406c44b5896a036224dc49b01b1129e25380d882e705cc06c44a5894a036226fc62d09bb18ec1e3432d86f20cb2258c4b101b1130e212892e896f1ccc4cc44af87e20fb41f585730b8e0d5465444ab84b62f0a24ac3ed07e216aa221c487197109061278240802f15cc2e48105111e16ac3fb8217002d07ee1aa84430d6207ea06cc0d9139911d612682d7067d113e1bc8474889b17bc68743d381b60d1a1d1c26302c105d612d8174860702ac0458a97182237bc1848ba901bd0bfe2e48373190d08860db8a9506120f720f3cd71078d0746190871e81b3036446389f101b2231c529839303420bfc711872713a2074448e826901b2231c17f86ff033a02ac0f3822116420b9a0e8c2ff138e186c06c88c70d9e2d6c4dc81d113562af44bc8373038711fc62841a78dba1b9467382c90fe103661c980d9150e271a06cc58501b226ac001895305fe1b5c36a8a2508f6170c2f889cb12f2186c1aa83d3108620444ff8901034e2c7c47284fd010210f20d3c0d91356000c4a982ff05660b2416c85f711ca1b9408ec4fd1ac9036605f82ff0dfe10e453889c70d820e4c36b847b092a12ac06c8b3512f20c0c533895305660b2416c82d70bee2394480862501220e8c08e891d04e228940ca81c31a0e069461e411d85fe1b042b985c700220dcc4548967131e02843b88743034e0bf417d89d10046053408e877f01a90e8e51280c51396274439382fe8737113c1384303817e001c00a89d085ff0bfc54389cc85ff273451289cd05fe254c00389d1060628fc00a88c68607271c4e5839b1202187c4e682ff12a6001c4e889cf1356000c4638b5b0dae26e423d84b7084a25e41c98b3507460f4c293830310750e6e4e682ff12a6001c4e78ad913a207bc1718b171aee1c2c6ec850913e90bfe4e782db13e2273436b89cd1592137447288c7073626ac040847b05fe139c4e689cf05b625e436a85c30bce0d3c4e385730d8a0d5421e880f143e21cc2c6439b85fe273c2268a6a85ff27344e782db162e1c3435d86f10daa29ac13682ff14ce1b5c038834f0be2072425d8a07174a0e6a17fc9cf05b62734388870d04da1b542cd89c70de21bbc1e384c305fe24040ca8a6b00fa1b5c2578b5b096e26ac4dc805912f113764e784d585b62c7a268c1630495130e66a89ca89470c8438e447786ba0cba1d5c431075511be1ae825b0c5a0dc4349446d845e0792234c30906890ee63188afc85ff0b745ab870d0c8a0ee20dcc3730d9a2f541828b6e813f026c36b846908f612bc25584a7137e23344bf837b1396027c05086d51246170c2f3834f13aa2d346c688eb037230ec4f441b98ae62c2c49f8373043a2d4c1b982ff0dce05443f3883108d611b432c8b7103710bfe37382ff0cb606e2236c46d0aa20ff43a484290a5203b43ce881688db13a427b874888d7008c5d54469892a1b6464d8a72843b149c2958c79137d01a61a0821d026a01a402744638122208a0f2c2bb03c911862498470813b0b4404e444b8bde106466e42278b52089a21fc5a915e9081e2d48a6483e707cc10344338b522f8a1cdc5a90735014e029820688131ebc10344079676081a201c5a912990fe62d488d887ef32bc10343f39902081a0d1c1a3040d0f962d48daa87bb2df410343d38b5234421e8cdd5040d0f3e2d48bf4875736a4103437f86fe081a00fc01f040d0e8e2d48d16874316a4540439d981a081a1cbccf5040d0e5667882068727323c103436786ce081a0dac1b5040d0e462db820686f30de410343878cca081a1bec66d040d0dde334820686e3197c10341b7836e081a1b1c5cf040d0d762ec820686af174c103434f8bb6081a1a6c5dd040d0d2e2eb8206866b16a433743338b82081a197c5bf040d0cb62de8206864b16e410343218cc6081a18ec5b5040d0c6e2d4858285ef160410342f18afa081a176c5a906f90b4e2d48672857316a42f942b58b520dda158c9fd040d0abe2e68206855b175410342ab94fa081a153c62b0d210a7e12d85e30d310a6e275898883630d2c3f281b084bf0b2c0ba834104b2015a113c22d0ce5088e225845101cd086e16e8d2684330d041a3825f00ad081e4ef821b147e081a0e8c4af012e074419c4207840e255c00389e30432277a10dc9af13be081c4ab800311962d6411189c8840f089c1038b5913bd081e14d89dd04360b6c10389e0844f232c10d82b305b62784164893d0dca0a6c4ee82d7120a188414f89df05b223a411389c90dae2e4423d87eb135d089e10d82db044e278214fc29b13ba086c16d89e113be1ccc62b426788f61b5a10dc267053627744ef821b18ae27244ff890504da09bc0ca807d14ce26bc58e897d00b3016443a421b8436277414dca2513bd086e4ff89050c3e277c10d8a67135e2c7c474826d032a0a6c564897c8537332c66d4227844e277a14bcd9100e60abc1564289829a0432139c0eb0545099e54d89d2848b172c6b2421b93e2232a103c733139107a6103821b03d108f61a38341061605c211ac0ab1641089e3998a2513b9088e36a873907ed08860558169131908664658015818a00520fdc6c10c36172c2c341f38afa2d520f8c11b12b5079e1868a6c8317061c0c586ef11bd05d61a3833f02ea015a0dcc1b90e2e1ac444941e58dce0a8c57880eb10dd) (q (ReplayFast.packedGroup 6 0x15442288510b162e2c1c1872d12ea069e2f884b10db5015637383930caa066c47e8b1f11c20aec30f88a512c61f443d88203040a077c0ed83cd00aa00cc0d3888d038b1cb41c986c7114a258c24a85bf13520ba42988716834f187c41d8d1d0d461cb4236812985d216fa093c2a9129e005c4da82db10e5005e4d885af0552253c4d98017126a0b24525401793661b542f889b10e6625d40cd88fd13660aa44a786d50b8636044d689b10c3e12544d48017072615cc60f8373024e31ac41d867d1431049e24a8393183e1b5c25a80c51352230c36a85c308f6069c38989b10336049c47e40178552253c4d9849513521b5c25a88c312ea1b542e1847b034e1c4c6c089b1135a066c47e88a512c60e4c0628c1f002e049e0ca8199032e049c48c8b811875049e4ba83730ae622944b18263050e02840d681a518a610a43a18829024e04a42578535080a33245dc84428253098c2b98c3f02521ef44228613038d049e00d8023039a12bc0938170802f0dcc2b982bd0c3e31ac41d884510862a7c5178815108e1ec43f788850c2616ac10187010cf6195c0ee81d3038a110c00b856f004630fc25b42a99366001c4db85b1136626c436b8739096907a60cd89b50de60a5c0874009867e0d040b8800902661bec15481e91691173e0b883448b9b0c240bd823c8b8303b42c045bf867e0d040b381708b7b26dc0cd89b515b216542e88d750b7719242dcc3c50a4116de0ce81b706ba09440e745b582ce05ec1218991067d16ce1088346844b0b8c53c42118422082c02f81370449066e0cd8abf1369066e0cd89ff129d16be39389b6833716bc0cd45b1802a230a2d7ca25136516a60b3817b009d169e20a83ae8a3b106c06c444185b60edc2204469883614742344225844a013a2b1c5ef0ac516960eb80271319166e4cd86968b3312c424d837a8ab3025c642454789c6151a133c415069612641bc846104ce150c5f0836e88c305ec0b38558872f10b41bc846106960e5a1b8c7e310550a9e1b882a68b2b1bb459641af835e3222296c37308021fbc40e8cb908ce008429685918e8612ba2c6c501162600fe25a86d6802f00fc00b446d807e11b20e3c03f038d079601f81e481ef00fc07b4583807e18622c0c03f0f6d0f2e01f83ca808b00fc022457d807e2eea0c9c03f032508fe01f823e8aeb00fc2ba4349807e0d2217dc03f05f515ee01f8a828adf00fc3ee4567807e1fea261c03f0e9d12de01f876a895f00fc3ab4433807e2e7a1f9c03f0ebd0fbe01f8a2087db0fcc0db8ab306f50ede0d083b687d705ec18443b78b4a001c37886ef0d722a744ad88790bce1fe21dac6b304fa16ba1d9c25b067d0ab616d85d1067e0d0412d8247168e10cc391403f807e2672058c499005605e40728345016205c2155c41702f60362133c37909320e9a021c415074d010624e8b28807f15bc4c383ef13420edc1da83b30086010401f83ed07d61b5c36a847b0b86099c4c984b712e20d5415583890eb21fa424d8a1309e61ccc3538999095e0ab225bc6d50dae0fbc4d084b10bd612da155c3ef134215bc4c386c307da0fac26183550d4a29ec512861b1331099e36a85e506c60aac4b8898b0d9a099a155c3ef13421b5c2ef84b70935099e2b7898704ce0edc1da83b30086010401f85670ade261c13386d50556170c26189928adf0fbc4d0857b133a1ccc2b7457b933a14de25386d6872f1054252853706f20e5c0fc83a68adb06840c7456b8a060f1a2b4c40f0a1215322b0c55300d615321f8c5010ab90fbe1f883ef133a125624d86d688fb140438843f1933a15841f883ef144a127c54386d7150a26644b8899308f6261c39684af134a2b64367858087e30fbc4ce8007134a00545ad88be87df262c2b086cd0ad215b42be89930ae61254427881d08fa261c2b5857b133226741f783f10be225c439689a50dda28fc45f8739197a16064a5891505b62bba2bec56b0bce26722bdc99d0bda15aa23ec3ef07da11f4655456f944a26622b6c5c30ad71b544ce4569933a262c2b086cd076e0ed41d98043008200fc36b847b0962129c4b889870acf12bc5438c4a8acb1a1c38e4563882a1a62261c3ef07da0fac2614561872626722afc4e114ad157628283c68ab713843864559809e092c1c386968aaf2ab40bc8542838f1b040e3446d857611b20adc6cd173901163678044829305240ad446b891e11aa1e0c6cd07810446364811086cb011c1b241478d8e051a255c5ef0955005605f801483ef10340fb454b8d8e27b225cc54b097112f62a584bc82ff152c0bf41838a96060a291c54b0a4514862a585208983152c26044bb8a9612ea20ec54b0839151e2a585468a8b152c2a240d98ada03622aac56b01b1154e2b480d88a9b159c06c45438ade03620bbc17701b105ee0bd80d882cb059406c416782ce036229bc53701b1141e28380d88a0b141406c45038a06036229fc56101b105e60bc80d88a7b156c06c44918922036224ec49d01b1126624c80d88a77156406c45398ac60362295c55f01b114762b280d88823104406c441b8836036228cc55d01b1105e20b80d8882b105406c45178aae036228ac55501b1144e29e80d88a2314fc06c450f8a720362285c53b01b1103e20780d88a13143c06c45018a2a0362205c40b01b113ae28980d882db05b406c44e98a32) (ReplayFast.packedGroup 6 0x9433a8d4b07020ae4681873904d2138403c82a910460322012c00f00a60094467895b000626cc533800713da06dc0c8800b00de125c173406f919e256c00189b3000e27b433a8abf0dda0eac39c84e10552022424881ae804b01bc0128980811306dc04485ff0c020dfa044c64711be19241ef8d47052901be0db834d05220c2c1848171178900960db829107020fb44eb802500a60c3453382db0b79009600788cf1366014c0378909036e0f7418689ed004a020419585bc804b0224421881116360092044c875032a2ba42dc406f836e28ac5fb405393ca16dc4f281b707ee01c4559806f12b6001c4f6805301d20dea037c1b706ba0e3c4cd81cf03420f7410b816906120c340318777007209bc16d89eb0d321ca432683e30add003e10689e5001e06dc1ae824e801f08344f2800f130217bc12781b301f607b4044845d05da08d4181895b000e27b4057806f1336013c20c8ad10895003e07d820d001e27940f6808908ba0bb411a89d707ca2424181895b000e27b4457896d07021e8c1b98a27034a06cc5c98849109e20f440e8529015e266c027806f004e26cc25c811714b204bc2eb406f8606256c00389ed015e02340058a6708620b9c0558aa50dda03f435f83c50635003e4f2808908ba0bb411a89d707ca0c0c4ad800713da038c4c0800f131a0a54013825d0836026c704806f032a11ec25483051365093e181895b000e27b4523898c81c717bc071400f834a275c04489090606256c00389ed115e25b45c98849109e284c41e881d131a097420d806f08f612a44d98e05084a29641aa8b1b0bae31d431386170876003c0cb84c70b0108d6181895b000e0a3c4f6420d8606256c00389ed131a009c055808b01be1ce40bb41ed8606256c003823513d905764c0867513ae0ae430f8cd914b103ee271830312b6001c4f680ab046a03ec4c68b0102ba009c127817700be0cc42a1808d08622a9407e83bd078a1bdc0f6820d06da2d0c53b420d833e075c2c9820c8a87022422e830312b6001c4f684e3131a05dc01384b91b2d0cc60ce830312b6001c4f6898d09c602ac07d817716020cc441344e38606256c00389ed01562634250c027154110d63208938822f27ec63e81950aed01be0bb802700de039c2ef81170a85038e0158aad0b4d02ce07680eb0af502262f280b307ee0a54149808b0366038c25082b501c612740598435011201ec3b9813b09c6151c59080fc8bcb179451381bf14a5179636a89c08bbf293c2a145dd86a6189c53d45db8dd610a462945d986120c341468a950b610c161b98bd5060a175e2b985c70ced079611781e48bab25fc4d88c7d13a903960158aad01c9174e26b85448b9b02344d945bd93da16e639389ea8b63279439689ec8b5f05dc0b2804e8b4b1c7439089950f5a08b442e441782ee105c06c459f882e150a2cac237046612ba2c5c4a5082a150a2b7c3bd081e15540a085488abf12a42af4535955a300a298c2c91535144e17885a0895b0b4416d892a825f003c09743eb805612b407343b1998e235a1cac42506e60e3203ac06f0d320f9c01e40398072234c03a8003136e27b45b18536819302443c48459094a0db203ac95f072a01d416c80c880eb257c1ca807513de0ec4164826f00e22c2a03ac95f072a2a6454e82db136e09bc3aa807500e20fdc1eb86bf07f20c6c38783bf0b710f5e16d83cb8b9a16fa1d8c94511e2257c01c88d319fe1b941e589ed0dae125436a83b1002e11ec4e28b950fd50c4e1848be506250f4634c869506ba19441b98c9718d50e564f68395136e1b5c51284a713d22e3c1d8c3b1153227ba1d8ca2513d21b5c39984a6872b0e5423d86d713d90e561ca89db150e27b21cac39506aa2e121cac03911a6000c4af83b113de0b6c3aa8395101e287c385861113da1b541c98b6f1b050f365fc817e87630ec41e5c9ed144a1ccc4f443b18762205c01c88d3125227b40d384950726261437e89c48763284c1cac03911a60ec41ca88f08763000c4af8081087a139c27e89ef0eaa2cb21cac03911a6000c663895e807300e44f643838bde10541d84245836a2c1a10bc1b7071e0f42097c6270c2e04ba0b4c35d036e0e52097c1970b0103c60978217079502162c380850ae900e652989f1056600e452a8abd130a26dc4ed819d121a2d6c4e2847f01e2257c16d82c905b228944f7894511e227a437284fd048903c636b8a25122212d201cca55012e10c401c89ec811302ac044816901e2013a154c4e10e11005e4d98a87002d0a3e0d085e3131a09742d242038b3e0f5c34840b5861602d414741e98a1e128a0e9c2db08f907160b3851301b1066e556841502f2150c06c84d70bde096c5de4017802e26ca022c051008906362a983d901b1049e280870880ab265c1f585be802f2894154894f002e26d416d805503d224d202ac18d0552253c00b89b505b626cc4d889ad024e01520c6c2a9129e005c4da82db13662c7c4db85bd0dae1654528853f068d0156396805504620cfc174819b11fa08ec58f88e10726171430f88a512c612542e689a91232098c0c6883b0b16069c4ba8359171a11b43e88850831b211c5c68ac912e9015637383930caa066c47e8b1f11c20aec2e2861f00aa1a0c430886910c622343d8883d040608140c681df03b600c40e24055872617140cd88fd0c3e))) (q (q (ReplayFast.packedGroup 6 0x23c2106c3291856299c1f1852113fe0292103c6110c3e1c2c16e806680db0dcc2e2857306aa01b41ca41ed902a10a419184cf0781079637982d10ab5074e2488a5c83a30aec3738cfd045e17020e3c42709da10ea0e0c6ef0fbd06ee37983b7127506ce0058924835f1ae417b870b1aea19220d4c08b0a690026164800883231ac40e34043894a010a0b4c42d092211520aec09707d5051e05680e0825f156c38886bb0dde38b42294117876e1c3207dc34101f60cfa034c069067d03ee0b3824a81d3124465240758df20742035c6bf09c20aa404883f90b2e1162033c067120e2894484406780d6019c399890a80cf01d4033890900d601d454e890305b6135446a839314ce23f40378ac911f101be16d8cdb101e287c43985d680d701ac037890b01d203ec504806f121603a407d86ef0de2074c6ab40fb8c22242407d849b11fe129c47e84b111f203a403a86d50b86045c4818573009a01f40408c5f11a9045e5438908822b141459640fb8dae2422037c9090dae2424543806f1206242424d88ff094e23f425888f901d201d41c9867900fa0204612826e80df2424483806f11fe126c5d9406f920e2424074825b0bda069c47c80fb0726242407486db094e23f423d80750d9a0dcc5ea86fd013623cc1498469061a01ba07dc9090bda03a436d84a711fa01d440b8a13001a23540b98c251ac103a603a806780ce23da05acb171aee16ec53c4089861a1c8439186f5066a08ac1484075916a242403a806b121202242f389030be223e42f68907000e23dc7058179016a23f40748727121503a6362830311e61b1c2b9825f16b623d447f82630dce109435b40b5896a3862044c6d5121101d64868393150e240c55e88f90b8e15cc51f88fd0d8a38745128b5b0dae241c47f847b096a1ccc1b984250802242c1c6806d99a629ea033c067121101ae1c9890880cf001c00a890c80a702842154033806600c413181e4804b009415184cb09a60452012c7cb0f8e1ff443f84c90e01003e32c81df0f3e1f44578400b80a6002c03381b3016a27b403585a9001e06740de81bf00da1c9c1a2823d13ca0c2416c841b00e9003e0058067036601ac2d480b513da014c012800f119e2ba44f58117138203ec673808900aa01e2044cae913d603a42d4811713820c4c53789b305b223b416b8909008e27b457489eb0dbe1c9c1a289e5011212cc4eb8981091a171c08e411793da2ba44f586df14de26cc240811705660b5c16c890911da01dc3f589d70e4e18441a289e514520c2208bcae900aa16f44f2406b816a27b4033800b004a003c03581170e5227aa08bc2ed1382069454e8ae905b6275c0de81bf14ce09bc4d984bd00fa2b7463e898080d702d403381b30016014c0128313022e27ac57481bf0b6201ac5034117816a1ca44f640fb80160c0460440b580160c3460480b481d30acc15f8c6704d502d607d80e90a4e011c0058c3b0136014c03381b3061a02bc01282ad034a2704038854517ee02d44f28c0f00c600dc4eb807f090602ec4c040fb8016019c0d98a7481d3002c012830d055a27ac0298067036602bc61d81a5001e233c0748c0f0766359c39089a300c611d415986bb0dba1bdc47680371212353c27c89d70c4a1b04380887f108e03ec4e08071090a1fac5c989b31302208c05d40fb80160c3460440e993ca02d60058025061a0ab44f5805300ce06cc39980ae80d701ac20140af8b520d12055c41906c902361b986550e2e225c44a881d100e117c35881468113178c20d806f8d2e1a642ff822680cf002c0298025187a27b42a58067032a06740d0890913ae2acc2b989c100de26cc533809108620acc16482db19ce27ac37386c10c4a1c9c4f280890e02221454f858f18d60d444c084570e521292044c9d714ce0b6c4f586c11b1a23b421884e709f2115422c80c9094a11a41ef89810b8e0f4203bc4810c4a1faa037c00f119e002c0338ab3138212040d089d7032a009461e854b13da0a4414a830901360c144c08a950bb22794393806d87ae27aa033c00b00a6009400781cd04e229bc4d98ae913d630f44f688cf18ce2acc05a807113822a5c2408425001a013c404802900c6019c40a8981097e0f04394852701b10196246811c8017003c467895b000626cc537806d00ca256c00389ed001e233c0c880031366299c0058025033a068413482e7156610c464286ed09821afc1fc82a880db003c467895b000626cc00389ed012209c46a1819d001e233c4ad80031366299c00389ed001600940d08269086201b41738b211b1601dc103882c80db10c400586ed1b221afc18d83c501fa2b3c14681a880cb003c467895b000e27b46a580031366299c0058053004a06441c7804f005207340ea819d034209a41738ab308621bb435f831b077e0f14303859d09c2151438e4053804a003c4678053130202244ad8007000627b44d9806f01d2352c1c789e5009e0194036809104e2072455982ed075e1ce4252408984b2091c53a40798e4e2792029c02500a6096c4f28171061609344848381001e233c60389c1090e02d40e081bb00de2ba44d989eb02ba188454d8b4904e20acc6738c670dca1faa029c00f119e256c00189b300de0e3c029899b13c901be0dd8a6e80a70e3c120864f12b6001c4f6800f119e064400189b30016299c17386ed052a) (ReplayFast.packedGroup 6 0x1b5c36a801708f6126c2588599096a170c1368195033e0a3402c806711a22c7c137807d0261019e001811b12a225244ae861b16d62c7c42188db1022003202cc0a70dae12d429b8017039a1c4c3aa80590006019a098c8bb118a22f445982c5084a04c427e85710d5615cc56384090c36004a146c28d12a90f5e00189510fd6236a053c3b5014e046c1eb8d7f12b90736078826f034e03c40ac85bf049a0d1c2d480db0452073210dc6ef043504c636283550261029e29b86d7096a029a1ebc32b10fa0fc437782e10e1508960ac827083df0f7c1f1845280cf0894033412f83de04ba052c1ef014906be0f781ae841f083c03343d18b6a019a1e7cbad00cd0f364328066876b27fc03343a190be019a108c21100cd0e2623a8066852f07bc14b421b8436019a152c1ef054901fe0f7807e86c7363c03341a38346019a180cbf700cd0bee55f806684a7094c03342438486019a00ec01d00cd0b9e5618066807b07bc01e42e383de192a170c63300cd0b5e0f7864c859b07bc324424d849a019a130c1ef04c1082e105806684a307bc17342358c5e019a10ec63f00cd070631e8066833b0b34033416184a2019a0acc19d00cd0446170806681e30b5c03340c5883e036204fc2e9008a015a044c4310ab101be627870080b708b419a401393ca016c00989590602005446686d70e6e12d202dc01312b20c0400a88cd13ce1b5436b86ed147e0e4c55e8b5b150e170c23d89b112fe26fc4ea842503821b141aa85730c2208d457e88091a99004e02d88cd159a016c466803f00261b0c02d8cc711d613f44668303124610e41c98abd16b62c3c4bf8a87137e372c4ea842506e615cc1aa85c7188a10ec0ca8809169220544238ce708ca0ed40b0405b80b62a1c4ea405b8026331c4758393010210e445685850d8a15cc03789e709fa022424a81a7137e2d344bf8481084a2f9c2ea880106e60d542e38809101e013440a88470fda188c23285ab00b603c41c4408980de279c2c28013198e23ac1c98329159225fc66d880f143e175c5b781950c222f4c0338ac508ea0b5c2d9406f8026331c47583930112202440a809f00de2b244bf409f85b6004c1c98495034e0f2c4df897f0dfa248a044c013198e23ac1c98081011212540d389bf163625fa044c6c5010213d40378be712fe127c4df40138e56004c1fa8ce680271cac0098a8512460c0c04480c513d226fc55c897f06f6027c1c98a870a6e275410e8483034a2a6408889e68113022466388ea81132a144df8ab912fe0e4c1b98b4d06062334243809f0daa14dc0a88089103e1d74068807d153209c44f381bf022330f439489e88113119c08885270111004e3958a85137e027c4b588ad04ee331c58488eb05c627a4543853715721b5436b8a3f072603144ea897f0b8611ec4668373050e05440ac81ad0356004c3a1814985f6052425742e38e560b8c394853685c72a644f342dd8aa60f6420f4089811227a2156c1cd039e00ac15c42098412019a112c2e3044a1c34282887a848305e411ecc6100cd02d64678a99055a090416d8d75165a081c36b86d5079a0b7405a8363047a0e841e340b58dae0ab436a83cd016a233216ec2ad0dae1b541e682dd11a50f3612082db0e16081c570851f0d1a17ac34283cf067e0d1c25d8137052e37941e640b585b6081c33a8795016a346a1e7cb2d1aea148205ac9ff016909061e7824111990f3e51288ce84831bb412088d28783001c45d43b987fa17721c6c80508bd0ab610388cf144a23341c688d307260ab439c88ba855b0c34156438d919e289416ec8cd04831cb4103c059119d028e131832280b3028c03380591176001c469822505c62c5c31983f08147028c29b88c28147090454380a3119a016445d800715b2234c46485cb0c3e12544628393038315cc1dc405980b2232416d81c080b3081c02c806705ba2d5c6f6870c80b31b5c25388c30936231425888bd0146233416d8a6b04da01f40ca8058840f1b5c25388c3096222f41aa86c509362314212847b01462334273858d0876081c4078a1f16de0e4a120c1a71179070608b81c107e1028e12088d3000e22ec1c680a2875710541a5846081472cb416d80a2871b09044698007117614041f88b130c5a2822120c38d04820fc459e852b0da6233a120c6ed186a232457e863b0c5a0f1c28784a30ae618441c683ab0a9a233c2588241094e22f446288c30b8e0ee65b7823510750eae31d862d078e143c3768564871b17b446743658342377a101c6370405095e12b806686631d44033432b85c6019a189c63900cd093e20a824e8613146c57e430585fa1c5a180c9e9000e046a154c4150aad0a5636086df0c4a1c02147c5050a02353a146c0031191067e0cf806684bf1a5c6b8841d0eee01246c440b9817222ea12ac5790c25093e2d780d8848f098c17e8af08483126c369423d877e0f140e083b905be148211ac6cd06e6205442388b918e9089e1fd8554842f0dcc3f7846b0d9a0a1c05081ab035a14b2106c25500cd070e47388ed041a23bc30d8217034e12541c988dd11c60f3c1b985370386238210bc20d0e6623ba106c8ed065230ac5338017041a1744388870b11e22c343968500841b28144598393065230ac4738611041a069c24a83cb11ba238c46b848d014206e2106c329185619d41068b170e5a)) (q (ReplayFast.packedGroup 6 0x2d9c39984e712ba30ac56c870c825702e4040807d023612543998d3512b9030630f8b6f10861fbc1aa85c9091a0dcc33c852901820e2a069c94900b21b5c095811b0c3e2dbc41d8847171a1cb4069452d89ba013a294c61f0371148e4cd8ce0879b08d41e64521899e13aa28fc4c90d29094620a858b0bde153409c849b13362ebc0fc40ff81fe09420bfc0ff02fd060e07f81828a2303fc290417d81fe148a090c0ff02f900f607f803c807703fc01d40fd81fe03f200ac1210029048e0918014823f047c00a411182220052274c4e90029141e283801482bf057c00a4119823200520b7c16f002905ae0b5801485cb0b9400a42df85be005216cc2d90029023e04780148127024c00a40f381e60052193c713064d0b4e38982d28a1f1c4c338450d8e26152201cc71d0071142e390803889d71c7c01c44e38e4600e226ec51100710dde1bb803889ab19ac01c4317862e00e218cc31900710c461888038861f0c3c01c44d38a8200e21bec37d00710c1e1838038861b0c3401c44cf8cce00e2264c66100710c861908038898f1c6c01c4315862a00e224bc6f700710f5e37a803885971be401c40a78d9a029a059c2bb0165097615e83d682931b440a441cd84ba0732012c6e3004900ce15d8032801f1ba4007429785960a5a097c6c51405045e08b812e83db1b340f6408d8d8e023208ec2c7023907ee36181fa872b11fc1ca42b789021faa139c2b704e50e5e27a84968507098c1414267872e099a230c6e908c1130e3628e46849f2ab412740c9886203220dcc47f037106160038184830f28940c3420982b20822089c25d0225105e12d8562855f2ab420b42a7855e0a9a25fc5e30ad909161ae82448423087c108429b8d860a6a041c48d0105062e512818a8177097405d44b38dde12ca25dca251bd10b562f082d483d728946f340c383d6030a1b2c5e906c9030e061895a818f28944eb8981119e0dcc23f80c7033912ce3188cb4895f0d345e144a380ce004a177c981144a25fa139c2ef04e5127e4578a251159126e287803887d731cc467420592da28944b541098212081407583ea80d30a440348292852b103c56540438ae631ac2c4858f1302170c1a8804280d7098c17e88850f960acc07882d9052a091c00a84ff00d5125e040815102190a0e1758282859f0b3c00a448380b226ca23ec50b007111b612d827c8867063c4eb428984c600cc144846c841303c4126820887a31ab435a82bb021a0a8401881dd03b610ca129c9e51b6e256c07886ff0e6616f41e88252824b049400a44758da2098c3fe446989ce0a52230c6171985117e1648bfa88970af4673443b8a1a005207dc2c901f510be173824d16a20822215c503085314241e3440b8a9a102c1e3440985920d0203aca2507da00e44ad82e905d601d467343f193ae27044c0837307e1019e2048067022b1bc408a41e383ba077c2c04169826a01c40b480bc80cf28940f1806707da00e2204c0670072100e51283ec87ef16bc24e8ddc83c7078c31686ef141109f60bc834681670a8467e81db0165078e26e82db08fa0f1a035c1df03a1019e3768067165a01ac31d81e30ab901ae2e8806780d6019c13e81e3078d09f6035850515f901ae03586ed144a2c9c28785050aa615842d2406b83c601ac28784dd00d6139457e406b8dda01ac295827d0e390fc62b985c70d8a0d5453d427d8d0e2bf2035c3f70806078c0358003040e05dc1f8855480d7078c035827d002d01ae37684a303c618ec1e386ed002e10bc035440383c60fc437685a50aa90fde512895a83c71bb40f186610e390fd6001895a83c718b43308afd0c5a144428a81e287db001c4ad4099813200521edc55507b60b321f5c23b0af50f6658c83a687af1b943e5888505420a8c38081db01da03ac1eb41e983d200e21e7c44b009d05b60b68014804f009c65643a1944a004a0c7ca25031d025604a8014843313ac00a417382e600520e0c3a10381044e2f7811281f7086407d43618b12161c0cc819706c10cc604883ce802b0054476420f82c2158a0e1c2291b1101b611685ae802b0e4c0e188db000e23c400a88b3147e2a1c47381c311b6083c00388f1002a22cc470806d157a2372036c6c5144a23ac2008733091223bc5ad806d11c5083e0e188db000e23c400a803f1165070e5438a25038623aa0e0c1c106561c2c37786f106620f1c0b0820e847f008c11f43d78986160a063c6c306aa1894063439b8736168a184c02d03a9086602b817b04310196163806480ef0b1c03b42e191a2270c49380811636202440a86fd07250a3615e805882eb0b240ba427d8e2632fc18483c6844b36240ea41cd817634c4225418f8e66004a0adc5e3031d04c62288cb080cf140457e4059876a01640e6811b026201640e6811b00ce1cb456c4067839a016408d872d039a016408d806702b621f4112808f1aea148426b870b05c219d413e895e839b019c00b8003039a0674639427d980a1c741168cd0839b1ce402c419f851a26b20cec15914a5056e19581318e662572033c15914dd016629b86d7039a019c05c801700b204440ce8ce706562574372811b056611ec24d83d70c3604aa033c03f00b20cac03340a786e610941aa85730876202440a884702b60c8c5ea8b9304fa22da033c017000623445128735002501660e680a70a6e) (ReplayFast.packedGroup 6 0x1374291402599ce031c20a861109ce019c51289eb013e07ac4eb86c1097601144ad82c30dca1c0444587db10fe28bc09d83e31a9e17fc30188af011219d400585ef03ae148c49286970ae6012c26e86cf04c60bac14182310746093c0128285035a0cdc1f5813100a6064a063c61109ce019c51289eb013e07ac4eb86c1097601144ad82c30dca1c044428a9f02760f8c6a785ff0c0617d4457896d1302002c0eb89250b8e15cc63586cf04c60bac2c38197033200941a98580808b04ec512809f07c6353c25d8067018e02dc02240c7860e117a022c1610276289404f81eb13ae12ec1f1806704b603ec08c8ce717d60114533833b018d04ee512813a813f289404f813b87da058402a409f89b6135c06d8038808b019c51289eb0dca04fc4c0896d0112184427386750d8215cc2e38701001621fc12d809f124a28bc1a283eb04c60ba41d980110089031e28b83910b51015602a809f87c6019c12d8119013e2fac1de862b0ad5027e03383c50275015609f86c707c618442738a2500aa005c2818219013e1b7c45781eb13ae26046a7800b0976299c36085730b8e17d449282c705921c04673887f110a0bf413187c7153e08bc01283490b0d027e0338a2513d5015606d805504b6031a02ac13f144a015470a89d680ab070c09f80890c22139c0338a250cea27ac4b683eb13ae260436f857316de0d54097883b1086316c35a8a2f10220acc041843d00aa020469d8507097602dc04f8008827f0d7409f41c3944a19d429283ea82c3036c1c1413f82c2036c1f1806704b60e0c08c8beb078a04fc529802c82c3036c048835d04b60e0c70b852b0d2d04ee09f8a528263289433a83f507d5022604480db8d0a1a2403383e30bfe04fc0e7822b069628946a784db01b6362419040db944a17fc6a786850d12019c09f81cf04560b4c18e8a388113019c1f1808901b604c409d824082630f8c0448a2502620fb427184d71a9d04c603383e30112036c09881610277295416b4131826204ec03383e3011204fc1a581c3039d04fe0d082d702b104c606d808907c6019c2f182d70339036e044834b07c6019c51280c304b604c42d485390d2e178c06d82d704520e22098c38304b6019c11e82d7018f178c0d0802c81130d2c1f18067144a0f1430186010112030c12d811917d6031c22386be823305cc16c8346818f0d2c315813103e9022631583e3069604c41e28067011205b429f813e81130f8c1e2862b069604c40638067023202242548beb012609ba044c08917d6024c07381cb04d504661f183c50c560d2c098813b018e1a2c1de8067144a046406c83e30c220fb44c089d708fa080470c89c101c2005c04d81b882330f8c30884a9093a005c5f5811904e2072c06f809b1302275c0dc89c0877b019c23682d9065e12a45f543b386220c3c02740c7869618ac09883c507c6019c063825b08da1a5c295832f85b204fe0448bea818f0d2c31580bf026204ec0338a25027e0fec28a852b03ea2ca400b89eb018e2702100ce1917d6024a09fc32f0c06289434b899b027e13941f68038827f036409f8200826328942f7838301860cbc09843838bde10545454131955a00ac29a81310705030e06188ce865f059429c859a827704ec30183c506ba0d2c1f1806703ae0ecc3478539083614ac20a832f068e0b640fa8bea865f030c1e0808b01c202a4056804f06f606d419743b386ba289434b825b07d9075e1ae803909d614540a0859a82770f8c1cc813b00ce0f8c16b816106ba28940ac81cf036a0fb42d4823c827706841f1862b03ae0d740e781b505e20e6434b84030a72106c20a8345009e04f409d802d154e21b21ccc1cd03d20f1a0ebc3e304b6266c20184dd06dd00b634b81d7083600b21c8c4cf09c50dbe0e680388697289400542e786361afa158c30d0a15036e2f78cf305ae0c0406d82e6848b27ac4e083eb0dbe0ada0e6c49707ae0f1a05bc44b13d5007e00f8ad9064213ac01c8311061e092c02780b7165a282426b8760816f18ec2098694803f0b6c23786f11412007c158825b068e0cfc09b834b02a61a5c1cc8245016d054e1c383911b8902de20c868f15e6013a00fc01f03160ac40a981b5016e073402740b784b60ecc09b8a06803f11bc378870d09ae136438583bd03160ac40a9834b00ce289419783870d0e0f6425584bd003e02dc1b783ce88df0ac423783c7081a18ec1a7446f8dde357a01ac62709ee00d41a98798885b0b6c0c5438b85b627ca158c38b0de2096c16d81c11412281c535833f01b604dc14b82b1048a0c9a1c7c16b068d0e2e23783c705b618ec5bc834f86ba2092199c2df0e2102e605c895a862b0c8423b4217885a124423e8472812b12a404a821908a9046e2818ade81eb0c5427540b98dae02e400b84a701ea063c4ae40f581ea02e400b811b0e5a14da095c527007103d636a80b9002e1b5c2538a8515b20d3c2f380f50862024435f827107f20c6c0df8cbf0c0e0e3c2a2803881eb0d3c2f389550ae61b5c2e180b9002e129c51f88bb150a254455c8949090e2b6408d89471142243c06180f5042e0ba43e08b9704c612b453340f58a1603d427540d385ee0ddc01c833308fa0dea05cc393159202e202dc03900b6142a05cca8701a602e44a4848d00b2046c4aa861f06aa2dbc060884312a220440958495087a)))) (q (q (q (ReplayFast.packedGroup 6 0x1cd400980851302048411a820e810b053c16280a100b222bc243833119ce324413186e505d62e5c3dd87c10f921e1c13982a101aa085411f406d822202641b1404d808212a40ce809713e210c422a8457012a0374215822301fe08a42d74041808202e400b8003040e00fc56c800b009a27cc16883bd00d9013602080b9002e000c103803f0016249456c89c10da227cc1688ce704c60bac0268b19018a021407080b9002e000c0208207055e093c01f80670026020c2d7804f04c214d40728269013604f415684e3034a19441458c711a25038656c8039045a142a062c02b155a06a428c83490b5e00ac01f834d012606d410f81d4810b00fc56c809300720d2c0b283a8809b010405c80170006081c01f800b124a019c009824f138227cc1688ce705d61bfc19482c1115e08e4041861f15b226040d6847f009a03841e08085102e218c06280390ca20df41bb86830b5e0a3c11340c5801624944e086d1002e149c26e849b162a03f404d8adb09ba002c07182890189021623f8355084a1b1404240e181c20cda026c04100ce02e400b8003040e00fc0d689810026093c4e089f305a21bfc19480830c3e2b640a1804d0ae215cc071803906ee0a3c10e40e380161374062837d1622054a026c47f06aa109409781070099038623f8355084a1b143ea8085942620f458d81c709860212049cad90a1613ac26e834a808302e40208317002d010612780170082024c01f800a8127024c01f89ea812702e404182c3063e004c1d08925012613f407080e305dd03864e0838104ae07d41bd85c30b8e137424d8321080e266c6f940939382109404186250d8a05b4049853513020dec23f80e101ea07d4273855507f6103c1f8832106dd07d623f8355084a189436282570372171c36e81f481eb1b4429384dd0a7613944cd80f519ce098c372837f0ae60dcc1c6437f86420d7434b41b9989a1c02070c0e701c2026c0dc832108ee06f4529431f8e6a02e207ac2cf01e9093e12780b8808311f4020417782ee147214bc415052e158a127c19d049d0c5e00183330e6a0faa127c0170006016446742298a2e0c5c26a84e2843b0f6c38441538942013a062c4eb06fe08a418f406d80ce2b6423e849d00da01142858501045a217450780c481c7105407182ed049e054c291411d89fa0b1c08e86ad04390f060dc827b14b10ef623e80450a1608b442e831f075304f4072439180b227ac195cad90656156a090c4a5082a04842b4856b0a99048624d842902410dae252811b078e07e4284845a86972ab41be83770b5e013c147859e84af109423f821d8c4a0d546b286ab025d04862c584150272048424d805f04ae13241e381f9043a0fa21a4c2ed0751095e1e68257078d093e025824e80db2b6423e80450aa601b42854333840e2342194c03f13d60c9656c84e9063b0b9438640d387ae034a18cc2cb062e1482185c30d17ca16a214bc0010a990a261be85ae849f1374127428582e60c341a2825b02e2137428584e307ae10fc1ee4243868e0d04188824284df18042ff839c84db0ecc285421389d20cca087c6f3052e043a0f0c24b03c1020e04189d68393096c08c41bb85b205ac1a083470622092a0cfc4c70aa904a61868068822f05ec5a7410984b20eca041c08313b2042408b818f0a6d045e04189d9033e2554164893b0dca0b641598a2500b22f4c4d68d8109fa1c04442880d0866020c4ec8495007e26ec00688c8821328940cf895513e2232402c808313b22f4c533826f135a023c163818f092a26ec15b86df0b7e1b941838ce6814b0294288408d85b616fa041c19f12aa0b6c1428a6b011e04a4142819f12aa0b6c041870d0dae12c44bd81150dde0f1c1e4826d032a29ac03e87110c221b540dd8ad90dba12544dd8117002e00fc4648481144a275402c896911560aec1c983cb03921954046891f068e14bc05086fd028616a4653881f1032084c3c687ab0fa20954019810881071b5c0cf8955050a045428083c70dde0b6c38585ff063200fc4648117002e13a404084e7092a26ec02c8969115612c429f897b06820d1c174829712760aec0b8830b0726247c37e881f102e1f443cb8a1301060a2218cc03909ca1b5a142c19f12aa0b6c51289d500b21cb456c8b2d0e1635d405283c70c0217fc141c03909d60c4460c85d2822f067c4aa82db144a275402c8ba7150a045c3968ad9165a1c2c6ba83c70bfe00e427583110ba5045e51284e1094e045a0cfc32913ae28944ea8739007e14dc0cf41238d7e13ac264831a81e7116406480f307c2048a120c17901b108f61d981cd0275080624983c283eb0c8401c403587fa00d20f5c5810b821bac67e41d388fa142a0e7c013030a08e464841c3944a27ac2608066835b004c4eb85cb1301064e178851305c60ddc1eb813f864a01141bd413b864213aa08fc30d068903d6079811e818f11441b5409f8ca22ff2044c2fd0165014e0018016808b11f401c402588fa074a000c08907c6019c512867513d625b4457809f0976353c0f585f50c0617fc30289d70d8204ec022802501ea249402989810072149c28b84e508fa2704063821903ae38642e3857307d600441438cbd035606b4000865c818f28944d98beb02620b3c0498d7901c1014e51283e3013e353c2ff813b004a1054063805309c5031e18c852280a7) (ReplayFast.packedGroup 6 0x6400586c10a161aec36e82cb092e0f5c6738d4f057e0e243128087136613f403787011302221424c8a9f08e611c4022807106f2004c7138270810f1244284808680df1b0404084fd091a0d5403740b186820cfc0b387f280db0094020805182e60b641a0404584b60a5a013c0250106010402180190366233c0bc8341068a173c159824d0c4a009c4e082d9010a339c02289b30952025c0ae818d0aa6046c19740458dca1b44360842509fa1c0443f83a30ae6030c28584971a9e063423d8aad00da06e2013c179068a096c5a5849d038a02c416e4025810601040218019036622bc4b686c105d20c1c18883b319ce05c4028817b0dca098c013802513820284368811705660464078862500ee26cc022828b034a02f4273850904ba1c042b58a9f10fe17d43e380b3018a129415540c59302034c2b985c7194502f62aa84110191011637287bb0f7a1f2412e82a109fe0312012c0bf00a2339c00c800b036622bc4b681170566046407880a71366124401282ab056a0112053c62504c61b94360808109fa0974380880d10fe222c44487c70f2e0a84151814503ba077c0ed83ef016612dc080835b0e8210f40cc80cb0e95009e020830719ce1b941d9817b062205c4041804300321b04467827d055e0acc4c080a71382037401384a9136610941aa80bd09fa06e431280f0817b038c02040a781060104021801907660abc4c0831102e209f4159830719ce1b9418786c1093a0fdc0bb856100fa004c6bd84e70e0222144068a9f03f6173200cca2500320c3418582b10726138c1a283d7087d006624a83a10c36069c29b8a250032138c28586dd05960f5c1c9803f0dae339c21f85c5066a11ec1468345009605cc05380bd056e005a05ec9a912ee13f46b140a78d82033c46188bd09fa029a00cc495060e0c441d98ce702e2045c3728019017a016407780e4817b125403281a70742186c29b88c5118622f445b83c1072501960bd84b5004d00661838ce70dca12540d38537017a038c02c8019135225dc1c985c700c9038e1888171023102f61838ce7051a1b941d9831102e212540d385370742037408c801700b200fc1c984fd117a17146b24043808213740b880430616047a021c0830082010c07180f308fa137407c80ff0dca270408180771366126c14e80fd017e02f45674103808213740b8817305b20d0a07fc00919cd03e602080e3071103d6267838281e713742e7853d0dad038e02180bf09ba11f405e804102e2126c04183070766339c37280e3022e0394077811901fa01dc56789b281df14dc00b807705b103964e083a10a6e069c1c98119002e25dc2e2806480330c1c67382e90a6e005c15e86e500ee00641d840e380820ecc078811681c303c4533404389ba010402185cf02f214f436b88ce8087010423e84dd076603741838ce70dca010c15e81710106038446783eb0a6e069c46188bd0b96047408c40e182f6020c31281710d8209f40d48027095212d44d989c1130210941aa81b909fa0b6206ec17b08f6009c462817b08f6009c4678537034e230c23f88bc819f23140bc85ce819b142420540c583be02ca061c3d706ee13aa04cc0f102f2090a04ac2e9060e35745cb40458922021c28485031a9e0f5c1bb8044810f11f410b81690aa50216183840880eb0f5c6a7406d86aa2602026c481090e25d2021c059033a233a020c041009a02e402080430656019c0368207064a0a640e781e519cd01b6020855f00870104021804d8a6e06ca021c04d008202e413b8537119e030c021845d0309010e05c804100da020c0268537119e27ac13b80c313821cd4009808500ea12942f78415010e0bb402183a705d6339c04a86910ac613244cd836b03f21374224845101f2213204ac4a50189021e20a837f010e08c46488ce6808710542f784a5119e053c4e080a10586189436088af12da0bb41d383af00360254422888b0086065c0cc8099066e08c42b180c58002094204cc14f01421f4c3eb8a2f0f062e5c06686af00fa1c043a6836b09fe13bc2fa8566812b10542f787db0eba0cdc066823100fa158c34b85ff06d5021e165841506420dfc18c81d700722d1c2c540758a6e27043608277018622bc4b688cf13020dec03a80870dba0b2c0e68ce7081e32441318231046608dc5cb837f0f7615cc1b985c70f921dc400882730b2101d6243814f01421b4403a82f305ea15cc1b985c7050e00440d58095103e1d7406a8741004612da04ac46508ce13340674087890e053c05086d1058618943608087172e0a0435786b30d6a09940d2831506e6171c43b846500221dfc3e9887f103620643a180d1066e1c044038595020616ac3b686510255021e24386c10f761f04517883d11021e1c40e87d301a20cdc03e8231010e15cc1b985c708ca161c21186ad06a22a4c380408783d20c841ae840703cd021605c804100da020c0268537119e27ac13b80c30e6a004c16186250d8222bc4b68439043202640428ce704c61b941758b970f761f043e488810f0e0a84522870103b2076c0ee84cb010e2604252836b08b6115426482511801021e0508487010e052c077857c810f034406a8021010d02161678219013210c4079406d80da01640d9406d809a010405c827700da117454288cf01860612036c277009a010405c80590722233c4e080c300da)) (q (ReplayFast.packedGroup 6 0x2ff401383c502f9009e0418675040a127c51289eb058e13e431286c10dca1c0443f85c70ae600444428a9f18d6065c3a386cf0746353c26280270f35011642387c704c61b3c2b984610b5a09e40f540298032001412d804302a2289400585ef00ee133c11280290766013c1a2813502662b3a018c2c709f2054431286c10dca1c044458797111220dc442880d10fe19d424f820509160204037829b1ad60e5c278814505de0d7c018807703c6029c32887a105f215ea00dc041144a27ac002825b00860b1c00c84f9005619d41f580830c4a1b0437287010ae606cc367887f0746108c4428a9f145e127c1028c3f00ca26cc022849707ae353c00d83c908f6123c1b081ef05de170c5bf4045944a020c00c8675040a00ac1f5804113d606cc002825b008615cc36786c1058e13e431286e50e0221fc1d18a2f187e01944d981510846222441b8885153e1f1c4438263093e01b400d85f5099201dc4c085c7002231ac01a8197008901de12d85ef02261a5c1d983fb16ca138a00dca250106006433a820500560fac02089eb0366001412d80430ae61b3c36082c709f21894372870110fe0e8c5178c3f00ca26cc0a8888b0f2e108c4428a9f0eba221c005849f003626042e3801118d600d42c3819706a21d1c03980770ca22ff46a784c509ae1e6c04a84e280ef171c42387c704c61b3c2b984610b5a16ac0f5838504fe0352039c42308a61164260807d08ba042c076879a80370064002825b00860544020801b08c60b5a00dc5ef0d261a64267822500360e941cf8cb301ad01b6002825b0086289433a8019091e121417789c10d7e0c6c1df83c502fa0802032c2c709f2189436086e50e022214406888b0f2e1d7443f87c702a2122c040806f1ad60e5c06b80d106be00c41e882f907e5010e16c833f068e05bc1d9404195b2001416d801900c201040028061005602d416d81290032020c512842d04b6381400b8a07067e0ecc18780631b1201dc54a85c300862602030c08f14d5014638581870876137a015c08300320014015805100c2004c032806d0e6610044f58a3f16b6005c4e184f5072901b60b582d9068204241a340658e66260a030c675144a06ec0ba82ef13d60b1c27c8ce70d8218943728701110a2a7c6358b6f032a32dc00b4051800a0b6c032805100c10196032833f09a20d02032c31103c20eca028c00500322b6416d804194ce0102015c02b002600640028abd15d500ae002802b0606096c2f7805100ee08940b184cf0d260fe400284cf09c6096c2f78d710d260cfc00c82db00fe0b5c2a283d7183101860b582df068204241c7405184b617bc03b8344800b001405c404b8bb61602022c4eb05d207aa021c57319b60d54409880f0f2e287c2eb858703fe07f41cb4027908e2e4c40a87c70ae60dcc1dc826303da09ec13c846508ce1ab42a782a114f60d640f1400580ca00640288027008a006402187390dfe0b040aa801307420fac09881b30016005c14c818b030a0b4422e84850142339c518826305d608c45cb87c10f0e0354645800500fa055c07b83810386021c21084de8087006439c80130096010c00b8097086202944cd818100c202a4099807a8087012c177801915b2004c1d0800b13e20b44039802709ea022c0368a530032020c0ca804308462b64091406d85de0e8400980ad1336060403640ad804e006427a843915b2002c4f882d100e6020c0568271032a072c021825f0846132417340ad8016283c036818301be039c05684b880db04f409b80de8097004c01380190056012c00b8aab012e05742108cfb09be02ec0c1404b8026006456c83a1001627c41688073004e0554058806d09ea17bc01581b30d9e002c226822504d2012402584cf0306148c2718cad01be0fec293847b151e026c6918550816317bc015800b00ee01b61248d8900d9029604b801900260e8400589f105a2021c31d84df06da2d0a043cad90e12021c46f8a0f099213aa043cad90e12146c46f841d0a3d01de548822480e70d74190813b0072283c0a0899b009e0dfc6b881b5095e1072036c02b0bde07544cd8061027204dc285402780da006405c8739004d01b600c80b900da01461d08a76808b0114028806d8172019639c801880a307040094045808a01644f5404581721cdc00c404389123112020cd750e160294386402785ca2b6418e870b0876137c00940198082006416d811707662b641a080b109c6145c386401589d204940398014804b1c2c6ba85ff059900660418041003227ac1d08537034e26d424a8983138600941428303072630e44684025804a27ac24a81a7130614dc4da8051007e0b82012c9eb092a069c4c18537136a0c3418883b300ca05c4170811880330104041804300320094271802700da02c404389c107120b243128ce70dca01dc4d980b3094a011400980bd0b52135406280cd1a9d031624b8503086e046a05ec4e301620acc32886c1068a06342a980d90462139c28183fb0e02353c44380c31042171434140b3810601041c486250366270405080bf09c61b044c084870166059c2d4817b0fe60df411584cf05720c22059c4e301620b2467386e505660d1412d8259002602cc28485551a3e142c35d8b44816726042718651083e155427385030e02353c43f8ca70185021e0368027017e009404180410086) (ReplayFast.packedGroup 6 0x12023ca610009010e543800480832fb4002403f84ea001201dca9d000900d654d80048067168c002402f8bc20012015c637000900a63208004804f168400240258afe0012011c313000900862f18004803b068400240158bd20012008cabb0009003e52a80048017001417883570342168c1b3836904e20e6c22480c70f11001e53880058022003c00a8483001e016400280070172003c00e80830d8a001400380b9001e1b7c0d9800b049a03c4010830102b201f4012802309fa339c15f870110fe222c3e38797048e0764104820b005e0f9c086803b028601240238327067900960078005000e02e463383008047001400380b9001e03ec129401d80b203c44f5821b051e0072010c005000e02e4007861102b20934078838904220d1a00ac005000e003c07080b880230014394800f00b227ac17d800f800a00843938023009e14dc04180210046001400380b9009e0e4c2e28573007e0ccc24a861f004e005c007835516de1234060883b1086270c45389650f8e204400a82db038e020400883cb021e10f448d8ce709f60092007c023002e009c0418005000e02e402783930ae600fc1998495001e00844c188a312c225dc00a82db009a1094046808107960ba4087891319ce1b9c131847510d61f2c12a8050802b001400380b9004219d40b984e905be084c38686ef002a0b32011c021000a1c9c01189eb000a001c54c80b88047010c4f58083001e26044d98355004219d40d688af12da001400380b90c3e06cc027802b05b600a408b85bf091a015c1748ae519ce1f2c3738263057600cc15081df006a02240a6823b0046101402e403589f60ffc1ea402781061b1400b400f801e013c0d3400f808627ac002800701722a6400281b30d9627ac457896d006a0e0400380b9004219d404189b31c0a0b6c0148081009e16fc174810f19ce1b9c13182bb001e06bc01389c1084a1204050804110122f9c56b8c2309da0d7c2ba8a8d004901063658a2f0f8e205468a8247045e11940ed81b0804f0d3416d80050082012c35d8a08801f00d415d81b304c600143738081115e25b404180210c3e15cc007802713821094240847510d61f2c028c35f06b60742013c0830576008430f838108ba009c41d88731a39009e0418573000a195413186e70d961f1c423888d004e0a8c5c58717084e03ac1ba83710a65013e002872d0041012e1a6849906f2113c196826b037a2b72022c2d91429010e0028727004100d600280210e4e00d200ac3e7002901061ce826f065a08ac2874035800a001c05c82d9183a00140038061017100ae4f58c6714d500a61c589ea8043004c01a80210082289402289b30052001412d835d01220ce401580550a560d3a015c0910862116414a80c88053010c04180290d8200d417785730056171c00880050d8e0b1c51280451366127c10280410dbe189401081b314ce03ec673826305fa01ac0078a9f0ffa31ac2c3819706a20d4c0c881d113821f1c074887f08d1011601a82ef0056001401486df0106189402182c700dd00d60208a25008a00d44d9404580421054020802b017e289400280290dbe020c31286c10dfe010c16384fd048a1c041338499038a21fc363824b111a06cc14b83830a4e03ec328830519cd010e01081c9008100ae0208a25119e00840bc8a25008600ac4d940438042066c177846d05b2289401486ff02ea02dc0bc80050dbe020c31286c106aa13f402289c108fe010a022c08b093a051a021c4250371010651283ed000900d60108067000a10541c1841702c2129403f85ff0b1615340fc816701d21432018c0fb04b610541d58383082e08841a280db070e15540a08326805712a41dd40298042128c00c40278dce028a012c2bb03c6091a010c013000a1ca401080050032001c0f882db004a2894005825b140e0cfc0878137064e01240bf4025830e289402886ef1bc10086009802500420062012ca25017e0014003838b03e100863948004803f125c03a4009892e134c28540058012001400dc159049a03c41c48347060e0ecc108805f00c60824302842e803304b44f540098036002400c801f00261ccc1c989ea803f001400d800900320c841ae825b0d2635c403f81cd05ae08f401c82f7008e30642a2401b8012001400c8ad9165a0b6c00f81af004a0a0a004c0410056001400c80830036004c004802700522b9c36a86d708f600c4010818f124e06244da830d052206fc53740318e6625ba010cac90062005c542818f04c61b3c2e285731162260c4e1840101420dcc3b8803500861a84222881b0fda201c221846b13ee00843a18148808700441dc804a806b095442581048063063c0c44029919e063c468402785b2010c12c81710766057c1a0401b800a006c004cce7060e002200dc041144a27ac00c800504b6010c27c802b0cea0fac0a882c703661b3c04186250d82127c10285730dca1c0443f888b110a0e8c3cb8a9f0846006c01889b3004e125c1eb8d4f079200a44c085c7002231ac2c3819706a21d1c022809f00e500a62f7840d08c61a62013ca25010600640028573005619d41f5804113d606cc12d8043006226cc00d82c709f2054431286c10dca1c0444587970d9e21fc1d18423111220dc4428a9f110e127c102806d005226042e3801118d600d42c3819706a21d1c03980450ca2))) (q (q (ReplayFast.packedGroup 5 0xad435d827100e211e2008c0130042012412d825f099e3622000c0050042096c01b8001199a02ba000c25b006e004419d8000802300141e9803e801b0024005804300a227aa005c72d0012006402f80128013003c3938729000a004c00e802100de012412d802d001a000a000c25b0766106c03986970002067a002c03b0012069c4f58003001200d400281790022002c04c808500460b1c00b82ed0d8613f400f80130c42339c4e086e5084a1c04442880d155a14d45f480148017001439380030022004c00582ed003d008e0048179155a00d423e8553031a015c5f54015802a0eb200fc009155a00d41548415005e2f8412084d717d5002e0048aad00260aa420a800a800b00d40038023002e233c0408005003e2704240842509fa01b400d8ce7058e18846a2401f8046002424c847d05560ecc0e986b900ce007a002c0230026002420b80010009008e39380090046004a005c1c50002002a011c00300b201241c1800d84560b4a002c009082a001401a80f5082e16a4015803d0aaa02ac296400b8496158a004cac9001e27ac001800907ca00d400a801d00da001c46789b3138206cc67386c3001a109413182bf0dca202419182b70ae21844013400993d6005400e8c830e661ca400983b30012016403b8d4e800b00bc01140038726000c0db8a2b009d000e0058045136600c400280510066256c00188cf009600a40238054805300a4031804d0a0a126c2858039141e0df420f85af0aa9012e0228005006200a40318aad0126012c0238d4f0e160ddc03a82a500d50016002895b001601ec4d94005808a00c40024057892e126c157826c806301141f6803100a3018c08a8047141100c61f689eb008a00c403c404b80c6141424d8553051200e2019cd95013a1414032402980c600a4093400580aa015c028801d00660f7c026801b000a320c03e82e2806300740288057001600c4025404d86420d740308415009a01741cc407d8766030a011c415041a008c34c406180fa01441908061039901f60288321027d0116022806300a2015451c8046808b002c4d9804512b601ee001800f119d011600589b313d61b0c279805100ae01b400e8055008a00cc673800f0c220d4437282bf119e1c042458081110a20346b54055803a015201ac2d9006900860108012800b064c002407785aa001203ac4b3000901ce14f800480df056c002406d8a620012035c1a30009019e1b2800480cb10d40024063876e0012030c2030009017e220800480bb0a9c0024059897e001202bc357000901560f9800480a30bc4002404f947a001201bc037000901360fb8004809721b4002404999e6) (ReplayFast.packedGroup 2 0x138c1eb822b06690006000800b80160034186829300e2013a006c00f0032010c00f89e5119e00d4006801100da006c67380410c421b9400a89c1056e001c4d9401580060074006847d002a016c0128c18803f003400880018cea0002008c0110033010c01d89ea8023000c00680050e66004200ac003000a)) (q (ReplayFast.packedGroup 1 0xc0c021800300160024006830d0522000400881a50526026c03482d905660ed400280070026005c31088cf1302270424682ff056d0046001847d03a6) (ReplayFast.packedGroup 0 0xf0002001c0298043119d000605c8019001a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2478341 : (runProg 6 (evenMask 217) (s2478341,get4 s2478341 0) p2478341).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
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
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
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
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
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
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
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
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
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
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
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
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1613 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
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
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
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
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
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
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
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
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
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
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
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
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3332 := (m.bitC 1 2 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3336 := (m.bitC 1 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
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
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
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
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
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
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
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
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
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
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h60 h64 h73 h84 h90 h92 h122 h123
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u73 := posOk (f:=f) (i:=73) ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mpr h73)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u73 (R u65 Z21 65) 73)
  have u67 := (R u73 (R u65 Z25 65) 73)
  have u81 := (R u73 (R u65 Z31 65) 73)
  have u97 := (R u73 (R u65 Z32 65) 73)
  have u7 := Z300
  have u71 := Z301
  have u9 := (R u73 Z387 73)
  have u20 := (R u84 Z970 84)
  have u26 := (R u90 Z1288 90)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have u89 := (R u121 (R u90 (R u73 Z1271 73) 90) 121)
  have good : Claims4 f s2478341 := ⟨⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u9 9),Z3689,(R (R (R u1 Z18 1) u5 5) u9 9),(R (R (R u1 Z18 1) u5 5) u9 9)⟩,Z1097,Z2028,(R u101 Z2732 101)⟩,⟨⟨Z453,Z3874,Z453,Z453⟩,Z1362,Z2227,(R u64 Z2879 64)⟩,⟨⟨Z654,Z4010,Z654,Z654⟩,Z1580,Z2351,Z3183⟩,⟨⟨Z807,(R Z4111 u60 60),Z807,Z807⟩,Z1818,(R u121 Z2525 121),Z3433⟩⟩,⟨⟨⟨Z156,Z3733,Z156,Z156⟩,(R u71 Z1165 71),Z2061,Z2768⟩,⟨⟨Z503,Z3909,Z503,Z503⟩,Z1469,Z2258,(R u57 Z2917 57)⟩,⟨⟨Z702,Z4045,Z702,Z702⟩,Z1601,Z2377,(R (R Z3260 u123 123) u128 128)⟩,⟨⟨(R u90 (R u84 Z905 84) 90),Z4128,(R u90 (R u84 Z905 84) 90),(R u90 (R u84 Z905 84) 90)⟩,Z1858,(R Z2589 u122 122),Z3479⟩⟩,⟨⟨⟨(R u7 Z315 7),Z3780,(R u7 Z315 7),(R u7 Z315 7)⟩,(R u84 Z1209 84),Z2141,Z2796⟩,⟨⟨Z548,Z3950,Z548,Z548⟩,Z1514,Z2274,(R u57 Z2951 57)⟩,⟨⟨(R u71 Z751 71),(R Z4062 u60 60),(R u71 Z751 71),(R u71 Z751 71)⟩,(R (R Z1655 u92 92) u128 128),Z2420,Z3319⟩,⟨⟨(R u84 Z1002 84),(R Z4144 u60 60),(R u84 Z1002 84),(R u84 Z1002 84)⟩,(R u101 Z1895 101),(R Z2646 u123 123),Z3578⟩⟩,⟨⟨⟨(R u71 Z363 71),Z3826,(R u71 Z363 71),(R u71 Z363 71)⟩,Z1232,Z2192,Z2834⟩,⟨⟨(R Z595 u92 92),Z3971,(R Z595 u92 92),(R Z595 u92 92)⟩,(R u90 Z1543 90),(R u101 Z2316 101),(R u57 Z3110 57)⟩,⟨⟨Z788,Z4079,Z788,Z788⟩,Z1734,Z2474,Z3352⟩,⟨⟨Z1034,Z4160,Z1034,Z1034⟩,(R u101 Z1938 101),Z2685,Z3644⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3707,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1123,Z2035,(R u101 Z2740 101)⟩,⟨⟨(R u73 Z467 73),Z3878,(R u73 Z467 73),(R u73 Z467 73)⟩,Z1366,Z2234,Z2889⟩,⟨⟨Z673,(R Z4014 u60 60),Z673,Z673⟩,Z1584,Z2361,(R (R Z3205 u122 122) u128 128)⟩,⟨⟨(R u1 Z814 1),Z4115,(R u1 Z814 1),(R u1 Z814 1)⟩,Z1839,Z2563,Z3439⟩⟩,⟨⟨⟨(R u84 Z186 84),Z3753,(R u84 Z186 84),(R u84 Z186 84)⟩,(R u71 Z1172 71),(R u57 Z2076 57),Z2773⟩,⟨⟨(R u73 Z520 73),Z3925,(R u73 Z520 73),(R u73 Z520 73)⟩,(R Z1494 u89 89),Z2262,(R u57 Z2922 57)⟩,⟨⟨(R u7 Z713 7),Z4049,(R u7 Z713 7),(R u7 Z713 7)⟩,Z1606,Z2383,(R u64 Z3267 64)⟩,⟨⟨Z930,Z4132,Z930,Z930⟩,Z1866,Z2594,Z3505⟩⟩,⟨⟨⟨(R u71 Z321 71),Z3786,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u84 Z1215 84),Z2152,Z2802⟩,⟨⟨Z563,Z3954,Z563,Z563⟩,(R u90 Z1527 90),(R u37 Z2281 37),(R u57 Z3011 57)⟩,⟨⟨Z762,Z4067,Z762,Z762⟩,(R u37 (R u1 Z1666 1) 37),Z2434,Z3324⟩,⟨⟨(R u84 Z1009 84),Z4148,(R u84 Z1009 84),(R u84 Z1009 84)⟩,Z1905,Z2653,Z3591⟩⟩,⟨⟨⟨(R u71 Z368 71),Z3832,(R u71 Z368 71),(R u71 Z368 71)⟩,(R u90 Z1331 90),Z2197,Z2843⟩,⟨⟨Z599,Z3975,Z599,Z599⟩,Z1553,Z2333,(R u57 Z3123 57)⟩,⟨⟨Z795,Z4091,Z795,Z795⟩,Z1755,(R Z2484 u128 128),Z3382⟩,⟨⟨(R (R Z1072 u69 69) u81 81),Z4164,(R (R Z1072 u69 69) u81 81),(R (R Z1072 u69 69) u81 81)⟩,Z1957,(R u84 Z2689 84),Z3653⟩⟩⟩,⟨⟨⟨⟨Z61,Z3713,Z61,Z61⟩,Z1128,Z2052,Z2753⟩,⟨⟨(R u90 (R u73 Z476 73) 90),Z3882,(R u90 (R u73 Z476 73) 90),(R u90 (R u73 Z476 73) 90)⟩,(R (R (R Z1389 u89 89) u92 92) u123 123),Z2250,(R Z2906 u128 128)⟩,⟨⟨Z686,Z4036,Z686,Z686⟩,Z1589,Z2367,(R (R Z3210 u122 122) u128 128)⟩,⟨⟨(R u1 Z830 1),Z4119,(R u1 Z830 1),(R u1 Z830 1)⟩,Z1845,Z2567,Z3454⟩⟩,⟨⟨⟨Z261,Z3758,Z261,Z261⟩,Z1182,(R u121 (R u73 Z2100 73) 121),Z2784⟩,⟨⟨Z526,Z3935,Z526,Z526⟩,(R Z1499 u89 89),Z2266,(R u57 Z2926 57)⟩,⟨⟨Z728,Z4054,Z728,Z728⟩,(R u64 Z1619 64),Z2401,(R u64 Z3274 64)⟩,⟨⟨(R Z940 u20 20),Z4136,(R Z940 u20 20),(R Z940 u20 20)⟩,Z1870,Z2620,Z3534⟩⟩,⟨⟨⟨Z334,Z3792,Z334,Z334⟩,(R u84 Z1221 84),Z2161,Z2806⟩,⟨⟨Z569,Z3958,Z569,Z569⟩,(R u90 Z1533 90),(R u37 Z2291 37),(R u57 Z3015 57)⟩,⟨⟨Z771,Z4071,Z771,Z771⟩,Z1712,Z2457,Z3332⟩,⟨⟨(R u84 Z1019 84),Z4152,(R u84 Z1019 84),(R u84 Z1019 84)⟩,(R u37 Z1912 37),Z2676,Z3596⟩⟩,⟨⟨⟨(R u73 (R u65 Z415 65) 73),Z3839,(R u73 (R u65 Z415 65) 73),(R u73 (R u65 Z415 65) 73)⟩,(R (R (R u90 (R Z1338 u89 89) 90) u92 92) u122 122),(R Z2217 u123 123),Z2856⟩,⟨⟨(R u73 Z626 73),Z3979,(R u73 Z626 73),(R u73 Z626 73)⟩,Z1557,Z2340,(R u121 Z3137 121)⟩,⟨⟨Z799,Z4103,Z799,Z799⟩,Z1765,Z2488,Z3388⟩,⟨Z1077,(R u37 (R u7 Z1974 7) 37),(R u84 Z2693 84),Z3660⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3719,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1151,Z2056,Z2762⟩,⟨⟨(R u90 Z485 90),Z3886,(R u90 Z485 90),(R u90 Z485 90)⟩,Z1400,Z2254,(R Z2911 u128 128)⟩,⟨⟨Z697,Z4041,Z697,Z697⟩,Z1595,Z2371,Z3252⟩,⟨⟨Z883,Z4124,Z883,Z883⟩,Z1851,Z2577,Z3463⟩⟩,⟨⟨⟨Z288,Z3763,Z288,Z288⟩,Z1197,Z2117,Z2792⟩,⟨⟨(R u73 Z535 73),Z3944,(R u73 Z535 73),(R u73 Z535 73)⟩,Z1504,Z2270,(R u121 Z2939 121)⟩,⟨⟨(R u71 Z740 71),Z4058,(R u71 Z740 71),(R u71 Z740 71)⟩,Z1634,Z2411,(R u64 Z3284 64)⟩,⟨⟨(R (R Z969 u67 67) u81 81),Z4140,(R (R Z969 u67 67) u81 81),(R (R Z969 u67 67) u81 81)⟩,(R u37 (R Z1888 u5 5) 37),(R Z2641 u123 123),Z3572⟩⟩,⟨⟨⟨(R u7 Z340 7),Z3809,(R u7 Z340 7),(R u7 Z340 7)⟩,(R u84 Z1225 84),(R Z2168 u122 122),Z2817⟩,⟨⟨Z581,Z3964,Z581,Z581⟩,(R u90 Z1538 90),(R u101 Z2307 101),(R (R (R Z3102 u92 92) u122 122) u123 123)⟩,⟨⟨Z776,Z4075,Z776,Z776⟩,Z1728,Z2466,Z3337⟩,⟨⟨Z1023,Z4156,Z1023,Z1023⟩,(R u101 Z1933 101),(R u84 Z2680 84),Z3617⟩⟩,⟨⟨⟨(R u73 (R u65 Z428 65) 73),Z3861,(R u73 (R u65 Z428 65) 73),(R u73 (R u65 Z428 65) 73)⟩,Z1346,(R Z2222 u123 123),Z2862⟩,⟨⟨Z641,Z4005,Z641,Z641⟩,Z1564,Z2345,(R u121 Z3144 121)⟩,⟨⟨Z803,Z4107,Z803,Z803⟩,Z1799,(R u57 Z2499 57),Z3424⟩,⟨Z1088,(R u101 (R u71 Z2000 71) 101),(R u37 Z2710 37),Z3666⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z36 1),Z3690,(R u1 Z36 1),(R u1 Z36 1)⟩,Z1098,Z2029,(R u101 Z2734 101)⟩,⟨⟨Z455,Z3875,Z455,Z455⟩,Z1363,Z2228,Z2882⟩,⟨⟨Z659,Z4011,Z659,Z659⟩,Z1581,Z2356,Z3193⟩,⟨⟨Z808,Z4112,Z808,Z808⟩,Z1819,(R (R Z2537 u81 81) u97 97),Z3434⟩⟩,⟨⟨⟨Z159,Z3735,Z159,Z159⟩,(R u71 Z1167 71),Z2064,Z2770⟩,⟨⟨Z512,Z3915,Z512,Z512⟩,Z1470,Z2259,(R u57 Z2918 57)⟩,⟨⟨Z703,Z4046,Z703,Z703⟩,Z1602,Z2379,(R (R Z3262 u123 123) u128 128)⟩,⟨⟨(R u90 Z908 90),Z4129,(R u90 Z908 90),(R u90 Z908 90)⟩,Z1859,(R Z2591 u122 122),Z3488⟩⟩,⟨⟨⟨(R u7 Z316 7),Z3782,(R u7 Z316 7),(R u7 Z316 7)⟩,Z1210,Z2142,Z2797⟩,⟨⟨Z549,Z3951,Z549,Z549⟩,Z1515,Z2275,(R u57 Z2952 57)⟩,⟨⟨Z758,Z4063,Z758,Z758⟩,(R Z1656 u128 128),Z2427,Z3321⟩,⟨⟨(R u84 Z1003 84),Z4145,(R u84 Z1003 84),(R u84 Z1003 84)⟩,(R u101 Z1896 101),Z2647,Z3579⟩⟩,⟨⟨⟨(R u71 Z365 71),Z3827,(R u71 Z365 71),(R u71 Z365 71)⟩,(R u57 Z1248 57),Z2193,Z2837⟩,⟨⟨(R Z596 u92 92),Z3972,(R Z596 u92 92),(R Z596 u92 92)⟩,(R u90 Z1544 90),(R u101 Z2317 101),(R u57 Z3111 57)⟩,⟨⟨Z790,Z4085,Z790,Z790⟩,Z1749,Z2476,Z3372⟩,⟨⟨Z1038,Z4161,Z1038,Z1038⟩,(R u101 Z1939 101),(R u84 Z2686 84),Z3647⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3708,(R u1 Z41 1),(R u1 Z41 1)⟩,Z1124,Z2048,(R u101 Z2742 101)⟩,⟨⟨(R u90 (R u73 Z469 73) 90),Z3879,(R u90 (R u73 Z469 73) 90),(R u90 (R u73 Z469 73) 90)⟩,Z1367,Z2236,Z2897⟩,⟨⟨Z675,Z4015,Z675,Z675⟩,Z1585,Z2362,(R (R Z3206 u122 122) u128 128)⟩,⟨⟨(R u1 Z817 1),Z4116,(R u1 Z817 1),(R u1 Z817 1)⟩,Z1842,Z2564,Z3443⟩⟩,⟨⟨⟨(R u84 Z187 84),Z3754,(R u84 Z187 84),(R u84 Z187 84)⟩,(R u71 Z1174 71),(R Z2086 u9 9),Z2780⟩,⟨⟨(R u73 Z522 73),Z3927,(R u73 Z522 73),(R u73 Z522 73)⟩,(R Z1495 u89 89),Z2263,(R u57 Z2923 57)⟩,⟨⟨(R u7 Z716 7),Z4050,(R u7 Z716 7),(R u7 Z716 7)⟩,(R u64 Z1610 64),Z2388,(R u64 Z3268 64)⟩,⟨⟨Z932,Z4133,Z932,Z932⟩,Z1867,Z2615,Z3527⟩⟩,⟨⟨⟨(R u71 Z330 71),Z3787,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1217,Z2154,Z2803⟩,⟨⟨Z564,Z3955,Z564,Z564⟩,Z1530,(R u37 Z2285 37),(R u57 Z3012 57)⟩,⟨⟨Z764,Z4068,Z764,Z764⟩,(R u37 (R u1 Z1672 1) 37),Z2435,Z3325⟩,⟨⟨(R u84 Z1012 84),Z4149,(R u84 Z1012 84),(R u84 Z1012 84)⟩,(R u37 Z1907 37),Z2659,Z3593⟩⟩,⟨⟨⟨(R u71 Z369 71),Z3833,(R u71 Z369 71),(R u71 Z369 71)⟩,(R (R u90 (R Z1335 u89 89) 90) u92 92),Z2201,Z2847⟩,⟨⟨Z602,Z3976,Z602,Z602⟩,Z1554,Z2335,(R u57 Z3124 57)⟩,⟨⟨Z796,Z4095,Z796,Z796⟩,(R (R Z1760 u66 66) u97 97),(R Z2485 u128 128),Z3384⟩,⟨⟨(R (R Z1074 u69 69) u81 81),(R Z4165 u60 60),(R (R Z1074 u69 69) u81 81),(R (R Z1074 u69 69) u81 81)⟩,(R u37 (R u7 Z1962 7) 37),Z2690,Z3654⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3715,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1129,Z2053,Z2757⟩,⟨⟨(R u90 Z478 90),Z3883,(R u90 Z478 90),(R u90 Z478 90)⟩,(R (R (R Z1390 u89 89) u92 92) u123 123),Z2251,(R Z2907 u128 128)⟩,⟨⟨Z688,Z4038,Z688,Z688⟩,Z1590,Z2368,Z3211⟩,⟨⟨Z833,Z4120,Z833,Z833⟩,Z1846,Z2568,Z3455⟩⟩,⟨⟨⟨Z264,Z3759,Z264,Z264⟩,Z1184,(R u121 Z2102 121),Z2788⟩,⟨⟨Z529,Z3939,Z529,Z529⟩,Z1500,Z2267,(R u57 Z2927 57)⟩,⟨⟨(R u71 Z733 71),Z4055,(R u71 Z733 71),(R u71 Z733 71)⟩,(R u64 Z1624 64),Z2404,(R u64 Z3278 64)⟩,⟨⟨(R u84 Z948 84),(R Z4137 u60 60),(R u84 Z948 84),(R u84 Z948 84)⟩,(R u37 Z1873 37),Z2627,Z3540⟩⟩,⟨⟨⟨(R u7 Z335 7),Z3801,(R u7 Z335 7),(R u7 Z335 7)⟩,Z1222,(R Z2164 u122 122),Z2807⟩,⟨⟨Z570,Z3959,Z570,Z570⟩,Z1535,(R u37 Z2294 37),(R (R (R Z3099 u122 122) u123 123) u128 128)⟩,⟨⟨Z772,Z4072,Z772,Z772⟩,Z1724,Z2462,Z3333⟩,⟨⟨(R (R u84 Z1020 84) u92 92),Z4153,(R (R u84 Z1020 84) u92 92),(R (R u84 Z1020 84) u92 92)⟩,(R u37 Z1915 37),(R u84 Z2677 84),Z3614⟩⟩,⟨⟨⟨(R u73 (R u65 Z418 65) 73),Z3840,(R u73 (R u65 Z418 65) 73),(R u73 (R u65 Z418 65) 73)⟩,(R (R u90 (R Z1339 u89 89) 90) u122 122),(R Z2219 u123 123),Z2858⟩,⟨⟨(R u73 Z631 73),Z4000,(R u73 Z631 73),(R u73 Z631 73)⟩,Z1558,Z2341,(R u121 Z3138 121)⟩,⟨⟨Z800,Z4104,Z800,Z800⟩,Z1773,(R u57 Z2490 57),Z3390⟩,⟨Z1079,(R u101 (R u71 Z1988 71) 101),Z2694,Z3661⟩⟩⟩,⟨⟨⟨⟨Z141,Z3721,Z141,Z141⟩,(R u71 Z1158 71),Z2057,Z2764⟩,⟨⟨Z493,Z3889,Z493,Z493⟩,(R (R (R Z1418 u20 20) u26 26) u60 60),Z2255,(R u57 Z2914 57)⟩,⟨⟨Z698,Z4042,Z698,Z698⟩,Z1597,Z2372,Z3257⟩,⟨⟨(R Z887 u20 20),Z4125,(R Z887 u20 20),(R Z887 u20 20)⟩,Z1852,Z2580,Z3465⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z3775,(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,Z1198,Z2138,Z2793⟩,⟨⟨Z538,Z3945,Z538,Z538⟩,Z1508,Z2271,(R u121 Z2940 121)⟩,⟨⟨(R u71 Z745 71),Z4059,(R u71 Z745 71),(R u71 Z745 71)⟩,Z1635,Z2414,(R u64 (R Z3285 u60 60) 64)⟩,⟨⟨(R u84 Z997 84),Z4141,(R u84 Z997 84),(R u84 Z997 84)⟩,(R u101 Z1889 101),(R Z2642 u123 123),Z3574⟩⟩,⟨⟨⟨(R u7 Z341 7),Z3820,(R u7 Z341 7),(R u7 Z341 7)⟩,(R u84 Z1226 84),(R Z2169 u122 122),Z2824⟩,⟨⟨Z583,Z3965,Z583,Z583⟩,(R u90 Z1539 90),(R u101 Z2310 101),(R (R (R Z3104 u92 92) u122 122) u128 128)⟩,⟨⟨Z777,(R Z4076 u60 60),Z777,Z777⟩,Z1729,Z2468,Z3338⟩,⟨⟨Z1025,Z4157,Z1025,Z1025⟩,(R u101 Z1934 101),(R u84 Z2682 84),Z3619⟩⟩,⟨⟨⟨(R (R u73 Z436 73) u89 89),Z3866,(R (R u73 Z436 73) u89 89),(R (R u73 Z436 73) u89 89)⟩,Z1349,Z2223,(R u64 Z2867 64)⟩,⟨⟨(R u73 Z644 73),Z4007,(R u73 Z644 73),(R u73 Z644 73)⟩,Z1565,Z2347,(R u121 Z3149 121)⟩,⟨⟨Z804,Z4108,Z804,Z804⟩,(R (R Z1813 u67 67) u97 97),(R u57 Z2503 57),Z3425⟩,⟨Z1092,Z2011,(R u37 Z2719 37),Z3670⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z37 1),Z3701,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1102,Z2030,(R u101 Z2736 101)⟩,⟨⟨Z458,Z3876,Z458,Z458⟩,Z1364,Z2230,Z2886⟩,⟨⟨Z661,Z4012,Z661,Z661⟩,Z1582,Z2358,Z3194⟩,⟨⟨Z809,Z4113,Z809,Z809⟩,Z1822,Z2541,Z3436⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3746,(R Z164 u20 20),(R Z164 u20 20)⟩,(R u71 Z1169 71),(R u57 Z2067 57),Z2771⟩,⟨⟨(R Z515 u9 9),Z3921,(R Z515 u9 9),(R Z515 u9 9)⟩,Z1475,Z2260,(R u57 Z2920 57)⟩,⟨⟨Z704,(R Z4047 u60 60),Z704,Z704⟩,Z1603,Z2380,(R Z3263 u123 123)⟩,⟨⟨Z917,Z4130,Z917,Z917⟩,Z1862,(R Z2592 u122 122),Z3500⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z3783,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1212,Z2143,Z2799⟩,⟨⟨Z558,Z3952,Z558,Z558⟩,Z1516,Z2276,(R u57 Z2954 57)⟩,⟨⟨Z759,Z4064,Z759,Z759⟩,(R (R Z1657 u92 92) u128 128),Z2430,Z3322⟩,⟨⟨(R u84 Z1006 84),Z4146,(R u84 Z1006 84),(R u84 Z1006 84)⟩,(R u101 Z1901 101),Z2648,Z3581⟩⟩,⟨⟨⟨(R u71 Z366 71),Z3829,(R u71 Z366 71),(R u71 Z366 71)⟩,(R u57 Z1250 57),Z2194,Z2839⟩,⟨⟨(R Z597 u92 92),Z3973,(R Z597 u92 92),(R Z597 u92 92)⟩,(R u90 Z1545 90),Z2325,(R u57 Z3112 57)⟩,⟨⟨Z791,Z4087,Z791,Z791⟩,Z1750,Z2479,Z3373⟩,⟨⟨Z1041,(R Z4162 u60 60),Z1041,Z1041⟩,(R u101 Z1940 101),Z2687,Z3649⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3710,(R u1 Z42 1),(R u1 Z42 1)⟩,Z1125,Z2049,(R u101 Z2745 101)⟩,⟨⟨(R u73 Z470 73),Z3880,(R u73 Z470 73),(R u73 Z470 73)⟩,Z1384,Z2238,Z2898⟩,⟨⟨Z678,Z4016,Z678,Z678⟩,Z1586,Z2365,(R (R Z3207 u122 122) u128 128)⟩,⟨⟨(R u1 Z823 1),Z4117,(R u1 Z823 1),(R u1 Z823 1)⟩,Z1843,Z2565,Z3451⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z3756,(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,(R u71 Z1175 71),(R u121 Z2093 121),Z2781⟩,⟨⟨(R u73 Z523 73),Z3931,(R u73 Z523 73),(R u73 Z523 73)⟩,(R Z1496 u89 89),Z2264,(R u57 Z2924 57)⟩,⟨⟨(R u7 Z720 7),Z4051,(R u7 Z720 7),(R u7 Z720 7)⟩,(R u64 Z1613 64),Z2389,(R u64 Z3272 64)⟩,⟨⟨Z935,Z4134,Z935,Z935⟩,Z1868,Z2616,Z3530⟩⟩,⟨⟨⟨(R u71 Z331 71),Z3789,(R u71 Z331 71),(R u71 Z331 71)⟩,(R u84 Z1219 84),Z2156,Z2804⟩,⟨⟨Z567,Z3956,Z567,Z567⟩,(R u90 Z1531 90),(R u37 Z2287 37),(R u57 Z3013 57)⟩,⟨⟨Z769,Z4069,Z769,Z769⟩,(R u37 (R u1 Z1677 1) 37),(R u64 Z2438 64),Z3327⟩,⟨⟨(R (R u84 Z1017 84) u92 92),(R Z4150 u60 60),(R (R u84 Z1017 84) u92 92),(R (R u84 Z1017 84) u92 92)⟩,(R u37 Z1909 37),Z2674,Z3594⟩⟩,⟨⟨⟨(R u71 Z370 71),Z3835,(R u71 Z370 71),(R u71 Z370 71)⟩,(R (R (R u90 (R Z1336 u89 89) 90) u92 92) u122 122),Z2203,Z2850⟩,⟨⟨Z609,(R Z3977 u60 60),Z609,Z609⟩,Z1555,Z2336,(R u121 Z3132 121)⟩,⟨⟨Z797,(R Z4097 u60 60),Z797,Z797⟩,(R (R Z1761 u66 66) u97 97),(R Z2486 u128 128),Z3385⟩,⟨⟨(R (R Z1075 u69 69) u81 81),(R Z4166 u60 60),(R (R Z1075 u69 69) u81 81),(R (R Z1075 u69 69) u81 81)⟩,(R u37 (R u7 Z1971 7) 37),(R u84 Z2691 84),Z3656⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3716,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u7 Z1132 7),Z2054,Z2758⟩,⟨⟨Z479,Z3884,Z479,Z479⟩,(R (R (R Z1391 u89 89) u92 92) u123 123),Z2252,(R Z2909 u128 128)⟩,⟨⟨Z694,Z4039,Z694,Z694⟩,Z1592,Z2369,(R u64 Z3219 64)⟩,⟨⟨Z864,Z4121,Z864,Z864⟩,Z1849,Z2571,Z3456⟩⟩,⟨⟨⟨Z267,Z3760,Z267,Z267⟩,Z1191,(R u121 (R u73 Z2106 73) 121),Z2790⟩,⟨⟨(R u73 Z531 73),Z3941,(R u73 Z531 73),(R u73 Z531 73)⟩,Z1502,Z2268,(R u57 Z2928 57)⟩,⟨⟨(R u71 Z736 71),Z4056,(R u71 Z736 71),(R u71 Z736 71)⟩,(R u64 Z1626 64),Z2406,(R u64 Z3279 64)⟩,⟨⟨(R u84 Z950 84),Z4138,(R u84 Z950 84),(R u84 Z950 84)⟩,(R u37 Z1879 37),Z2633,Z3542⟩⟩,⟨⟨⟨(R u7 Z338 7),Z3805,(R u7 Z338 7),(R u7 Z338 7)⟩,Z1223,(R Z2166 u122 122),Z2811⟩,⟨⟨Z571,Z3961,Z571,Z571⟩,Z1536,Z2299,(R (R (R (R Z3100 u92 92) u122 122) u123 123) u128 128)⟩,⟨⟨Z774,Z4073,Z774,Z774⟩,Z1726,Z2463,Z3335⟩,⟨⟨(R (R u84 Z1021 84) u92 92),Z4154,(R (R u84 Z1021 84) u92 92),(R (R u84 Z1021 84) u92 92)⟩,Z1931,Z2678,Z3615⟩⟩,⟨⟨⟨(R u73 (R u65 Z422 65) 73),Z3841,(R u73 (R u65 Z422 65) 73),(R u73 (R u65 Z422 65) 73)⟩,(R (R (R u90 Z1340 90) u92 92) u122 122),(R Z2220 u123 123),Z2859⟩,⟨⟨Z635,Z4001,Z635,Z635⟩,Z1559,Z2342,(R u121 Z3142 121)⟩,⟨⟨Z801,Z4105,Z801,Z801⟩,Z1787,(R u57 Z2493 57),Z3394⟩,⟨Z1080,(R u101 (R u71 Z1997 71) 101),Z2700,Z3663⟩⟩⟩,⟨⟨⟨⟨Z152,Z3722,Z152,Z152⟩,(R u71 Z1161 71),Z2059,Z2765⟩,⟨⟨Z499,Z3905,Z499,Z499⟩,Z1447,Z2256,(R u57 Z2915 57)⟩,⟨⟨Z700,Z4043,Z700,Z700⟩,Z1598,Z2373,(R (R Z3258 u123 123) u128 128)⟩,⟨⟨(R u90 (R u84 Z901 84) 90),(R Z4126 u60 60),(R u90 (R u84 Z901 84) 90),(R u90 (R u84 Z901 84) 90)⟩,Z1855,Z2583,Z3467⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z3776,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,Z1202,Z2139,Z2794⟩,⟨⟨(R Z544 u67 67),Z3948,(R Z544 u67 67),(R Z544 u67 67)⟩,Z1509,Z2272,(R u121 Z2942 121)⟩,⟨⟨(R u71 Z748 71),Z4060,(R u71 Z748 71),(R u71 Z748 71)⟩,(R Z1653 u92 92),Z2415,Z3317⟩,⟨⟨(R u84 Z999 84),Z4142,(R u84 Z999 84),(R u84 Z999 84)⟩,(R u101 Z1891 101),(R Z2644 u123 123),Z3575⟩⟩,⟨⟨⟨Z360,Z3823,Z360,Z360⟩,(R u84 Z1227 84),Z2170,Z2830⟩,⟨⟨Z587,Z3968,Z587,Z587⟩,Z1541,(R u101 Z2311 101),Z3105⟩,⟨⟨Z785,Z4077,Z785,Z785⟩,Z1730,Z2470,Z3339⟩,⟨⟨Z1028,Z4158,Z1028,Z1028⟩,(R u101 Z1936 101),(R u84 Z2683 84),Z3620⟩⟩,⟨⟨⟨Z440,Z3868,Z440,Z440⟩,Z1355,Z2224,(R u64 Z2868 64)⟩,⟨⟨(R Z649 u69 69),Z4008,(R Z649 u69 69),(R Z649 u69 69)⟩,Z1566,Z2348,(R u121 Z3150 121)⟩,⟨⟨Z805,Z4109,Z805,Z805⟩,(R (R Z1814 u67 67) u97 97),(R u121 Z2516 121),Z3427⟩,⟨Z1094,Z2022,Z2722,Z3674⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z38 1),Z3703,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1103,Z2033,(R u101 Z2738 101)⟩,⟨⟨(R (R Z465 u9 9) u26 26),Z3877,(R (R Z465 u9 9) u26 26),(R (R Z465 u9 9) u26 26)⟩,Z1365,Z2232,Z2888⟩,⟨⟨Z665,Z4013,Z665,Z665⟩,Z1583,Z2359,Z3204⟩,⟨⟨Z810,Z4114,Z810,Z810⟩,Z1828,Z2562,Z3437⟩⟩,⟨⟨⟨(R u84 Z184 84),Z3752,(R u84 Z184 84),(R u84 Z184 84)⟩,(R u71 Z1171 71),(R u57 Z2070 57),Z2772⟩,⟨⟨(R Z519 u9 9),Z3923,(R Z519 u9 9),(R Z519 u9 9)⟩,Z1476,Z2261,(R u57 Z2921 57)⟩,⟨⟨Z705,Z4048,Z705,Z705⟩,Z1605,Z2382,(R u64 Z3266 64)⟩,⟨⟨Z928,Z4131,Z928,Z928⟩,Z1865,(R Z2593 u122 122),Z3501⟩⟩,⟨⟨⟨(R u71 Z320 71),Z3784,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u84 Z1213 84),Z2144,Z2801⟩,⟨⟨Z560,Z3953,Z560,Z560⟩,Z1520,(R u37 Z2278 37),(R u57 Z3010 57)⟩,⟨⟨Z761,Z4065,Z761,Z761⟩,(R (R Z1658 u92 92) u128 128),Z2432,Z3323⟩,⟨⟨(R u84 Z1008 84),Z4147,(R u84 Z1008 84),(R u84 Z1008 84)⟩,(R u101 (R (R Z1904 u69 69) u97 97) 101),Z2650,Z3589⟩⟩,⟨⟨⟨(R u71 Z367 71),Z3830,(R u71 Z367 71),(R u71 Z367 71)⟩,(R u57 Z1253 57),Z2195,Z2841⟩,⟨⟨(R Z598 u92 92),Z3974,(R Z598 u92 92),(R Z598 u92 92)⟩,Z1550,Z2329,(R u57 Z3118 57)⟩,⟨⟨Z794,Z4089,Z794,Z794⟩,Z1752,(R Z2482 u128 128),Z3375⟩,⟨⟨(R (R Z1070 u69 69) u81 81),Z4163,(R (R Z1070 u69 69) u81 81),(R (R Z1070 u69 69) u81 81)⟩,(R u101 Z1941 101),(R u84 Z2688 84),Z3652⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3712,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1126,Z2051,Z2748⟩,⟨⟨(R u90 (R u73 Z472 73) 90),Z3881,(R u90 (R u73 Z472 73) 90),(R u90 (R u73 Z472 73) 90)⟩,(R (R Z1388 u89 89) u92 92),Z2241,Z2901⟩,⟨⟨Z681,Z4035,Z681,Z681⟩,Z1588,Z2366,(R Z3209 u122 122)⟩,⟨⟨(R u1 Z827 1),Z4118,(R u1 Z827 1),(R u1 Z827 1)⟩,Z1844,Z2566,Z3452⟩⟩,⟨⟨⟨Z247,Z3757,Z247,Z247⟩,Z1177,(R u121 Z2096 121),Z2783⟩,⟨⟨Z525,(R Z3933 u60 60),Z525,Z525⟩,(R Z1498 u89 89),Z2265,(R u57 Z2925 57)⟩,⟨⟨(R u7 Z723 7),Z4053,(R u7 Z723 7),(R u7 Z723 7)⟩,(R u64 Z1616 64),Z2394,(R u64 Z3273 64)⟩,⟨⟨(R Z938 u20 20),Z4135,(R Z938 u20 20),(R Z938 u20 20)⟩,Z1869,Z2618,Z3531⟩⟩,⟨⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),Z3791,(R u71 (R (R Z333 u67 67) u69 69) 71),(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,(R u84 Z1220 84),Z2158,Z2805⟩,⟨⟨Z568,(R Z3957 u60 60),Z568,Z568⟩,(R u90 Z1532 90),(R u37 Z2290 37),(R u57 Z3014 57)⟩,⟨⟨Z770,Z4070,Z770,Z770⟩,(R u37 (R u1 Z1678 1) 37),(R u64 Z2443 64),Z3328⟩,⟨⟨(R (R u84 Z1018 84) u92 92),Z4151,(R (R u84 Z1018 84) u92 92),(R (R u84 Z1018 84) u92 92)⟩,(R u37 Z1910 37),Z2675,Z3595⟩⟩,⟨⟨⟨Z386,Z3837,Z386,Z386⟩,(R (R (R u90 (R Z1337 u89 89) 90) u92 92) u122 122),Z2207,Z2855⟩,⟨⟨(R (R Z621 u5 5) u9 9),Z3978,(R (R Z621 u5 5) u9 9),(R (R Z621 u5 5) u9 9)⟩,Z1556,Z2339,(R u121 Z3136 121)⟩,⟨⟨Z798,Z4099,Z798,Z798⟩,(R (R Z1763 u66 66) u97 97),(R Z2487 u128 128),Z3386⟩,⟨⟨Z1076,Z4167,Z1076,Z1076⟩,(R u37 (R u7 Z1973 7) 37),(R u84 Z2692 84),Z3658⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3718,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u7 Z1148 7),Z2055,Z2760⟩,⟨⟨(R u90 Z482 90),Z3885,(R u90 Z482 90),(R u90 Z482 90)⟩,(R (R Z1393 u89 89) u123 123),Z2253,(R Z2910 u128 128)⟩,⟨⟨Z696,Z4040,Z696,Z696⟩,Z1594,Z2370,Z3237⟩,⟨⟨Z871,Z4123,Z871,Z871⟩,Z1850,Z2573,Z3458⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3762,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1196,(R u121 (R u73 Z2109 73) 121),Z2791⟩,⟨⟨(R u73 Z532 73),Z3943,(R u73 Z532 73),(R u73 Z532 73)⟩,Z1503,Z2269,(R u57 Z2929 57)⟩,⟨⟨(R u71 Z739 71),Z4057,(R u71 Z739 71),(R u71 Z739 71)⟩,Z1627,Z2409,(R u64 Z3280 64)⟩,⟨⟨(R u84 Z952 84),Z4139,(R u84 Z952 84),(R u84 Z952 84)⟩,(R u37 Z1880 37),Z2639,Z3545⟩⟩,⟨⟨⟨(R u7 Z339 7),Z3808,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1224,(R Z2167 u122 122),Z2813⟩,⟨⟨Z572,Z3963,Z572,Z572⟩,(R u90 Z1537 90),(R u101 Z2304 101),(R (R (R (R Z3101 u92 92) u122 122) u123 123) u128 128)⟩,⟨⟨Z775,Z4074,Z775,Z775⟩,Z1727,Z2465,Z3336⟩,⟨⟨(R (R u84 Z1022 84) u92 92),(R Z4155 u60 60),(R (R u84 Z1022 84) u92 92),(R (R u84 Z1022 84) u92 92)⟩,(R u101 Z1932 101),Z2679,Z3616⟩⟩,⟨⟨⟨(R u73 (R u65 Z424 65) 73),Z3854,(R u73 (R u65 Z424 65) 73),(R u73 (R u65 Z424 65) 73)⟩,Z1341,(R Z2221 u123 123),(R u64 Z2861 64)⟩,⟨⟨(R u73 Z638 73),Z4002,(R u73 Z638 73),(R u73 Z638 73)⟩,Z1560,Z2344,(R u121 Z3143 121)⟩,⟨⟨Z802,Z4106,Z802,Z802⟩,Z1788,(R u57 Z2497 57),Z3417⟩,⟨Z1083,(R u101 (R u71 Z1999 71) 101),(R u37 Z2703 37),Z3665⟩⟩⟩,⟨⟨⟨⟨Z154,Z3724,Z154,Z154⟩,(R u71 Z1163 71),Z2060,Z2766⟩,⟨⟨Z500,Z3907,Z500,Z500⟩,Z1468,Z2257,(R u57 Z2916 57)⟩,⟨⟨Z701,Z4044,Z701,Z701⟩,Z1600,Z2375,(R (R Z3259 u123 123) u128 128)⟩,⟨⟨(R u84 Z903 84),(R Z4127 u60 60),(R u84 Z903 84),(R u84 Z903 84)⟩,Z1857,(R Z2588 u122 122),Z3477⟩⟩,⟨⟨⟨(R u7 Z306 7),Z3778,(R u7 Z306 7),(R u7 Z306 7)⟩,(R Z1205 u20 20),Z2140,Z2795⟩,⟨⟨Z546,Z3949,Z546,Z546⟩,Z1510,Z2273,(R (R (R u121 (R Z2945 u89 89) 121) u122 122) u123 123)⟩,⟨⟨(R u71 Z749 71),Z4061,(R u71 Z749 71),(R u71 Z749 71)⟩,(R (R Z1654 u92 92) u128 128),Z2418,Z3318⟩,⟨⟨(R u84 Z1000 84),Z4143,(R u84 Z1000 84),(R u84 Z1000 84)⟩,(R u101 Z1892 101),(R Z2645 u123 123),Z3577⟩⟩,⟨⟨⟨(R u71 Z362 71),Z3824,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1228,Z2191,Z2833⟩,⟨⟨(R Z593 u92 92),Z3970,(R Z593 u92 92),(R Z593 u92 92)⟩,Z1542,(R u101 Z2313 101),(R u57 Z3106 57)⟩,⟨⟨Z787,Z4078,Z787,Z787⟩,Z1732,Z2472,Z3351⟩,⟨⟨Z1032,(R Z4159 u60 60),Z1032,Z1032⟩,(R u101 Z1937 101),Z2684,Z3632⟩⟩,⟨⟨⟨Z451,Z3873,Z451,Z451⟩,Z1358,Z2225,(R u64 Z2873 64)⟩,⟨⟨Z652,Z4009,Z652,Z652⟩,Z1568,Z2349,Z3158⟩,⟨⟨Z806,Z4110,Z806,Z806⟩,(R (R Z1817 u67 67) u97 97),(R u121 Z2519 121),Z3432⟩,⟨Z1095,Z2023,(R u101 Z2729 101),Z3675⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2478341 ok2478341)
