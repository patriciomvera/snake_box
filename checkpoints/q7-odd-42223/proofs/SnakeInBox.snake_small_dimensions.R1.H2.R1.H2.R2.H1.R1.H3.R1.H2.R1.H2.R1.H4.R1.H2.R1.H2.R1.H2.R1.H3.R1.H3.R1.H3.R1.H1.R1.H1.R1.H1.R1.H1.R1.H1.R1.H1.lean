import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s1453876 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3473761) (lf 286739) (lf 286739)) (lf 59926672416805) (lf 1531274456747122756) (lf 16108085482)) (node (node (lf 82209907429036952849055752) (lf 117661166649416) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 134152566636692) (lf 9224371956933029675162) (lf 16980599019)) (node (lf 120407194837147) (lf 1613893) (lf 1843297) (lf 3285391)) (node (lf 106113677893785) (lf 15705260236) (lf 131957033566408) (lf 3473717))) (node (node (node (lf 11074183301) (lf 3359083) (lf 11074183301) (lf 11074183301)) (lf 8707709976289488486540) (lf 12618104422856315822150) (lf 141303419363561)) (node (lf 99516071190675) (lf 106115557187757) (lf 68725718556701) (lf 141304224768189)) (node (lf 103914386186381) (lf 125907571875973) (lf 9445746397716005126304) (lf 3244301)) (node (lf 10699552943005631807523) (lf 15906480325) (lf 62129722712165) (lf 3473729))) (node (node (node (lf 110511187435657) (lf 3506547) (lf 110511187435657) (lf 110511187435657)) (lf 62125695672337) (lf 12691792317210438565960) (lf 1007667)) (node (lf 7822230220957885309074) (lf 139100905971885) (lf 139103322218653) (lf 14093884496544902529086)) (node (lf 6375596059) (lf 44535120453701) (lf 59930162274341) (lf 3522841)) (node (lf 15369412773) (lf 123709085556937) (lf 110016382146554406048989228) (lf 3293515))) (node (node (node (lf 95118293049477) (lf 3473791) (lf 95118293049477) (lf 95118293049477)) (lf 3557187603) (lf 1794139) (lf 16443547829)) (node (lf 1261056277933662216) (lf 11732696719070832476190) (lf 69825364418591) (lf 141304358904001)) (node (lf 53328528777241) (lf 119311039013061) (lf 7986864199) (lf 3309861)) (node (lf 1400875) (lf 6107603027) (lf 139104127393965) (lf 3490135)))) (node (node (node (node (lf 1089541) (lf 3375461) (lf 1089541) (lf 1089541)) (lf 11068532859376786243596) (lf 9003002018649834406084) (lf 62129856946225)) (node (node (lf 14026940553) (lf 117661971955796) (lf 14026940553) (lf 14026940553)) (lf 1531963) (lf 53332555816989) (lf 17114816731)) (node (lf 120409073901723) (lf 46734143692805) (lf 12986944728738600517664) (lf 3416479)) (node (lf 106113677861009) (lf 7315529805) (lf 7449960491) (lf 3277113))) (node (node (node (lf 1122313) (lf 3309933) (lf 1122313) (lf 1122313)) (lf 4228259887) (lf 999917878962176198) (lf 9445818464107210014928)) (node (lf 117110136283283) (lf 103916399665309) (lf 105181121531399715726917660) (lf 139104127525053)) (node (lf 121508719730837) (lf 125908377182341) (lf 827491) (lf 3244303)) (node (lf 55528894275619) (lf 8707854109071898083468) (lf 59930565189677) (lf 3227973))) (node (node (node (lf 24740957921293) (lf 3219847) (lf 24740957921293) (lf 24740957921293)) (lf 12953460909) (lf 123709622509769) (lf 13651140118577370775602)) (node (lf 1302681) (lf 9298023808194401697964) (lf 139103053652125) (lf 115457101795695841518534718)) (node (lf 1319071) (lf 57729259986953) (lf 13134568224772871192612) (lf 3326235)) (node (lf 125905692565637) (lf 123709085556881) (lf 139104127639781) (lf 3211601))) (node (node (node (lf 148437157003280) (lf 125354795368476) (lf 148437157003280) (lf 148437157003280)) (lf 31339638579237) (lf 6241869851) (lf 974935)) (node (lf 14563942553) (lf 35738356162593) (lf 12913288357382577635358) (lf 141304224555201)) (node (lf 35736342700049) (lf 128107668971721) (lf 1612353544764801094) (lf 3391789)) (node (lf 58827831861283) (lf 14430150867) (lf 9298226494919463764140) (lf 3195229)))) (node (node (node (node (lf 2483134469) (lf 3506533) (lf 2483134469) (lf 2483134469)) (lf 130303739125925) (lf 9003002017000365523092) (lf 62129454063665)) (node (node (lf 7674638256168252833928) (lf 139652339056726) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 11585104749883086422042) (lf 53332555767885) (lf 2072701)) (node (lf 1286173) (lf 11953868503918762827780) (lf 141302345490649) (lf 3522821)) (node (lf 7084274890716363292816) (lf 5167947789) (lf 16846266603) (lf 3522875))) (node (node (node (lf 1188989885118226436) (lf 3441009) (lf 1188989885118226436) (lf 1188989885118226436)) (lf 7449600047) (lf 48934106603545) (lf 9445818464106941382832)) (node (lf 99516071190661) (lf 139100906021021) (lf 139103053766869) (lf 9445872513899808129212)) (node (lf 8117414157133615939724) (lf 1026937276696404100) (lf 7181459491) (lf 3457297)) (node (lf 55528894275589) (lf 62127843418129) (lf 62129722662957) (lf 3408201))) (node (node (node (lf 9887797112474236461060) (lf 3441021) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 132503030833297) (lf 123709622493337) (lf 2056419)) (node (lf 1761439) (lf 9298023808193998979228) (lf 9298167940976408625308) (lf 140754603163886)) (node (lf 1826975) (lf 48933703852041) (lf 125909316706469) (lf 3522845)) (node (lf 1351817) (lf 132505178546321) (lf 132507057823949) (lf 3424597))) (node (node (node (lf 3288473613) (lf 125355869110316) (lf 3288473613) (lf 3288473613)) (lf 1387139475112869924) (lf 14967087323) (lf 8389615707)) (node (lf 17044376608787) (lf 1441187619047604256) (lf 140202833862871) (lf 1157564759124213952)) (node (lf 87046200935750735069642768) (lf 8560262138234951729288) (lf 7584161893) (lf 3457327)) (node (lf 12483657899) (lf 14430134419) (lf 69826572574827) (lf 3244383)))) (node (node (node (node (lf 11074084997) (lf 3424615) (lf 11074084997) (lf 11074084997)) (lf 130304812884133) (lf 52232641470535) (lf 13577312605488242360368)) (node (node (lf 10403094675) (lf 1867876) (lf 10403094675) (lf 10403094675)) (lf 137451571470490) (lf 53332555702301) (lf 1711436586065690716)) (node (lf 1279072873654468620) (lf 125907840344261) (lf 141302345441489) (lf 3211529)) (node (lf 8265006124671490523280) (lf 14027432133) (lf 16040943787) (lf 3350935))) (node (node (node (lf 10268778629) (lf 3539313) (lf 10268778629) (lf 10268778629)) (lf 62125695688749) (lf 53332287332425) (lf 974931)) (node (lf 117110136348821) (lf 106115557073053) (lf 139103322218709) (lf 69827243663455)) (node (lf 2214846491) (lf 179226167279687) (lf 59930162520133) (lf 3375385)) (node (lf 12148121765) (lf 62128917192721) (lf 68726792429645) (lf 3162443))) (node (node (node (lf 112709673787525) (lf 3359103) (lf 112709673787525) (lf 112709673787525)) (lf 132504104607889) (lf 1008925627905638552) (lf 16980549861)) (node (lf 48932092911641) (lf 69823350956079) (lf 69825498701911) (lf 141304359002353)) (node (lf 35736342749209) (lf 99135754527523827993837576) (lf 9003056068993060733092) (lf 3359011)) (node (lf 1908873) (lf 1080978823225868432) (lf 132507057627309) (lf 3359063))) (node (node (node (lf 5435957257) (lf 1523770) (lf 5435957257) (lf 5435957257)) (lf 134702859460757) (lf 16846151899) (lf 8523833403)) (node (lf 50031738707987) (lf 106115489988768) (lf 140202699579551) (lf 3187075)) (node (lf 106113677910169) (lf 181426532859980) (lf 132506789388489) (lf 3326257)) (node (lf 26941055131661) (lf 12544200349672429731908) (lf 8523735147) (lf 3342687))))) (node (node (node (node (node (lf 141839281831940) (lf 3490145) (lf 141839281831940) (lf 141839281831940)) (lf 59926403915789) (lf 121510599237829) (lf 17047617775)) (node (node (lf 10805715085) (lf 125357748158536) (lf 10805715085) (lf 10805715085)) (lf 1098981675319459988) (lf 1810525) (lf 16980599003)) (node (lf 102814874558611) (lf 46734412161093) (lf 53332690051153) (lf 3293443)) (node (lf 123705863938201) (lf 1679437) (lf 1925227) (lf 3506485))) (node (node (node (lf 13221666949) (lf 3391851) (lf 13221666949) (lf 13221666949)) (lf 8707709974640019669132) (lf 122610110881991) (lf 132507192074449)) (node (lf 117108257235091) (lf 106115557187741) (lf 68725718491165) (lf 141304224719085)) (node (lf 121508719730843) (lf 125908377247941) (lf 9445746397715736690848) (lf 3326221)) (node (lf 1351717) (lf 13758931085) (lf 68727060930667) (lf 3506497))) (node (node (node (lf 13490069641) (lf 3252619) (lf 13490069641) (lf 13490069641)) (lf 62126769446929) (lf 123709622509781) (lf 811091)) (node (lf 7822230220957683957892) (lf 139100905971869) (lf 139103053717709) (lf 14093884496544902398014)) (node (lf 6375858207) (lf 40136939708425) (lf 13134568226422340206660) (lf 3195163)) (node (lf 15369281669) (lf 132505178579145) (lf 132507057873125) (lf 3342667))) (node (node (node (lf 112711552966797) (lf 3506559) (lf 112711552966797) (lf 112711552966797)) (lf 3959840803) (lf 6376104027) (lf 16443416757)) (node (lf 10330573028833030774792) (lf 1581121) (lf 12913153249393756520478) (lf 141304358772929)) (node (lf 35736342732817) (lf 128107132035269) (lf 13208400242012188328006) (lf 3195179)) (node (lf 32438747504683) (lf 5704933395) (lf 9298240007368016167116) (lf 3539287)))) (node (node (node (node (lf 872488965) (lf 3391845) (lf 872488965) (lf 872488965)) (lf 97318390292645) (lf 8117540287063797563540) (lf 62129856913457)) (node (node (lf 11879587985) (lf 1736788) (lf 11879587985) (lf 11879587985)) (lf 11585104751532957909034) (lf 68725718605909) (lf 17114816699)) (node (lf 120409073868947) (lf 55530236715013) (lf 12986944728738600452128) (lf 3449251)) (node (lf 123705863905425) (lf 5436448781) (lf 109412288176133265261609002) (lf 3309881))) (node (node (node (lf 40133852209157) (lf 3285391) (lf 40133852209157) (lf 40133852209157)) (lf 7449485359) (lf 1777753) (lf 9445818464107210014896)) (node (lf 86321931657349) (lf 139100906021045) (lf 123709890978005) (lf 9445872513900345131228)) (node (lf 121508719730829) (lf 1026937276964864197) (lf 7181475939) (lf 3260687)) (node (lf 29140078338053) (lf 1712209) (lf 68726792478765) (lf 3211591))) (node (node (node (lf 24740957888517) (lf 3375485) (lf 24740957888517) (lf 24740957888517)) (lf 11879686289) (lf 123709622509721) (lf 2056437)) (node (lf 1761433) (lf 9298023808194401697948) (lf 8265136760400524181660) (lf 141304358887647)) (node (lf 14966595743) (lf 57729796874309) (lf 13134568226422339960868) (lf 3391773)) (node (lf 125906229436549) (lf 132505178579089) (lf 130307900350637) (lf 3342673))) (node (node (node (lf 1302673) (lf 1277980) (lf 1302673) (lf 1302673)) (lf 1387139475112869924) (lf 6376087579) (lf 2056315)) (node (lf 14563877001) (lf 11806208975238511067168) (lf 123710025195735) (lf 141303419248833)) (node (lf 53328528744465) (lf 8560262142083443769540) (lf 1612353545167503430) (lf 3440941)) (node (lf 10994520702001000833058) (lf 14698586323) (lf 9298240007367613317292) (lf 3277149)))) (node (node (node (node (lf 4630814725) (lf 3539301) (lf 4630814725) (lf 4630814725)) (lf 130304812884139) (lf 9003002018649834291348) (lf 13577312605488510992464)) (node (node (lf 1204243) (lf 125359358771296) (lf 1204243) (lf 1204243)) (lf 138001260044443) (lf 68725987057749) (lf 1711436586065690716)) (node (lf 51129505521677) (lf 11953940561512800755716) (lf 141302345490641) (lf 3547567)) (node (lf 8264866511433774596240) (lf 7315628109) (lf 15906726059) (lf 3244351))) (node (node (node (lf 84122371432581) (lf 3457393) (lf 84122371432581) (lf 84122371432581)) (lf 11142328850567662002218) (lf 53332287348809) (lf 9445818463007429755056)) (node (lf 117108257235077) (lf 106115557138605) (lf 121510733455517) (lf 9335178535360133824700)) (node (lf 8117414155484147122316) (lf 1026937276964839556) (lf 15772459235) (lf 3490065)) (node (lf 10773132750418740527108) (lf 62128917192777) (lf 68727060930637) (lf 3424585))) (node (node (node (lf 9887797121270329483268) (lf 3473789) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 12953460881) (lf 119311307448473) (lf 2056403)) (node (lf 117658348617874) (lf 35738356244527) (lf 1826911) (lf 140754603163870)) (node (lf 1318945) (lf 57729796874249) (lf 9003074085041039229124) (lf 3522847)) (node (lf 1908901) (lf 132506252353681) (lf 132507057823917) (lf 3473749))) (node (node (node (lf 5435957261) (lf 131952938975276) (lf 5435957261) (lf 5435957261)) (lf 169328347856932) (lf 16846135515) (lf 8389615675)) (node (lf 32437673631771) (lf 11806208975238511067168) (lf 140202833862815) (lf 1157564758318907584)) (node (lf 88521357631641) (lf 8560262142083443769480) (lf 7047258185) (lf 3178801)) (node (lf 15704883371) (lf 14698569875) (lf 8523751535) (lf 3277151)))) (node (node (node (node (lf 10000375941) (lf 3457383) (lf 10000375941) (lf 10000375941)) (lf 6936768500368374268044) (lf 103367511432038939215151174) (lf 13577312604388730732592)) (node (node (lf 1269907) (lf 1966192) (lf 1269907) (lf 1269907)) (lf 1126003273486385306) (lf 68725987057693) (lf 1711436586065690716)) (node (lf 1279072873855819788) (lf 112713432342661) (lf 9445746397716005191888) (lf 3326217)) (node (lf 3422855203) (lf 14832771277) (lf 15772442795) (lf 3375425))) (node (node (node (lf 110511187370117) (lf 3359091) (lf 110511187370117) (lf 110511187370117)) (lf 62126769446959) (lf 53332287332377) (lf 974899)) (node (lf 117110136283269) (lf 139101174472877) (lf 123709890928797) (lf 69826975096895)) (node (lf 4228128799) (lf 1638599) (lf 59930162520101) (lf 3408153)) (node (lf 11611185285) (lf 12396644407632368042000) (lf 68726792429613) (lf 3195211))) (node (node (node (lf 95118293082253) (lf 3383707) (lf 95118293082253) (lf 95118293082253)) (lf 1080969475564863632) (lf 977398781112287384) (lf 16980549845)) (node (lf 1261038684137005064) (lf 69823350956063) (lf 53332690001951) (lf 141304359002337)) (node (lf 53328528793625) (lf 99135754527527676485877768) (lf 9003074083391570215076) (lf 3522851)) (node (lf 11879620745) (lf 1080987069898653840) (lf 139104127590605) (lf 3408215))) (node (node (node (lf 3288604689) (lf 131954281152576) (lf 3288604689) (lf 3288604689)) (lf 103366241058964) (lf 14967070875) (lf 8255266875)) (node (lf 10404368998033204142098) (lf 140750441906352) (lf 1008928926708973726) (lf 3195139)) (node (lf 123705863954585) (lf 1794253) (lf 16175145189) (lf 3375413)) (node (lf 59926672416811) (lf 1531274456747122770) (lf 69826438324271) (lf 3375457))))) (node (node (node (node (node (lf 1204357) (lf 3514795) (lf 1204357) (lf 1204357)) (lf 11068532859376786292772) (lf 121510330671253) (lf 17047609578)) (node (node (lf 14026940557) (lf 131954818023496) (lf 14026940557) (lf 14026940557)) (lf 35737953542169) (lf 53332555817045) (lf 16980598971)) (node (lf 120407060603027) (lf 55530505183301) (lf 12986944728738600517712) (lf 3326211)) (node (lf 106113677893777) (lf 5436448837) (lf 7449976939) (lf 3522869))) (node (node (node (lf 13221798021) (lf 3457387) (lf 13221798021) (lf 13221798021)) (lf 8707709976289488437388) (lf 14967054551) (lf 141303419363537)) (node (lf 99516339626131) (lf 139101174472891) (lf 105180088500219139439820828) (lf 141304224653501)) (node (lf 103914654638229) (lf 117111747289221) (lf 9445746396616225063072) (lf 3162383)) (node (lf 29140078338083) (lf 15906611405) (lf 62129722712109) (lf 3522881))) (node (node (node (lf 13490135177) (lf 3449251) (lf 13490135177) (lf 13490135177)) (lf 11215908654132681342992) (lf 119311441764553) (lf 811059)) (node (lf 7822230220957885309060) (lf 139100905906333) (lf 121510330736797) (lf 14093884496544365527102)) (node (lf 10551960982613844549658) (lf 57729796874311) (lf 13134568226422340206628) (lf 3244315)) (node (lf 99517413499013) (lf 114912724066449) (lf 139104396091627) (lf 3440973))) (node (node (node (lf 253969) (lf 3539327) (lf 253969) (lf 253969)) (lf 3959840787) (lf 6241869907) (lf 1040503)) (node (lf 10330573028833030774792) (lf 35738356228145) (lf 12913288357932669026334) (lf 141304224686305)) (node (lf 53328528777233) (lf 128107668906181) (lf 1612353545167503458) (lf 3309867)) (node (lf 32438613270563) (lf 6107619411) (lf 9298240007368016167084) (lf 3227993)))) (node (node (node (node (lf 2483101701) (lf 3424613) (lf 2483101701) (lf 2483101701)) (lf 130304007577771) (lf 9003002018649834406036) (lf 62129856716849)) (node (node (lf 14027071633) (lf 125358687682646) (lf 14027071633) (lf 14027071633)) (lf 11585104751532957909018) (lf 51133398294557) (lf 16846250171)) (node (lf 981871590655615122) (lf 55531042086981) (lf 12986944728738332016672) (lf 3482023)) (node (lf 123708011454617) (lf 6241755205) (lf 16040960235) (lf 3359035))) (node (node (node (lf 40133852274697) (lf 3375473) (lf 40133852274697) (lf 40133852274697)) (lf 4228243499) (lf 53332287348821) (lf 8892402629997261095088)) (node (lf 99516339658901) (lf 103916399599773) (lf 139103322218715) (lf 9445872513900345131196)) (node (lf 8117288054694580748428) (lf 954875284611965060) (lf 876643) (lf 3293455)) (node (lf 55528894341157) (lf 62127843418185) (lf 68727060930661) (lf 3227975))) (node (node (node (lf 42334217805837) (lf 3391869) (lf 42334217805837) (lf 42334217805837)) (lf 16174686381) (lf 119311441666201) (lf 2007267)) (node (lf 1302675) (lf 9298023808194401632412) (lf 9298167940976811344028) (lf 140204578824415)) (node (lf 1302683) (lf 44535120437257) (lf 130307766132963) (lf 3440925)) (node (lf 1026919682631049348) (lf 132506252353737) (lf 139104127639725) (lf 3375445))) (node (node (node (lf 1294480) (lf 139648446742556) (lf 1294480) (lf 1294480)) (lf 1387139475112869924) (lf 6107586587) (lf 8523849851)) (node (lf 972865490711117960) (lf 1441187619047669808) (lf 140202833862875) (lf 1157564759124345056)) (node (lf 53330676293657) (lf 7969930299079227113608) (lf 1612353545167454278) (lf 3457325)) (node (lf 10994736874783114616866) (lf 14295916691) (lf 1957999) (lf 3162463)))) (node (node (node (node (lf 9592613182895642705925) (lf 3359079) (lf 9592613182895642705925) (lf 9592613182895642705925)) (lf 130303739125901) (lf 1761367) (lf 13577312605488510992432)) (node (node (lf 1234031381231910931) (lf 1835104) (lf 1234031381231910931) (lf 1234031381231910931)) (lf 103366643761306) (lf 53332555767837) (lf 208915598884972)) (node (lf 1279039888305635340) (lf 11953940565911115702276) (lf 141302345490593) (lf 3383707)) (node (lf 8265006124671624773784) (lf 6241755149) (lf 16040943843) (lf 3277119))) (node (node (node (lf 9731907717) (lf 3482023) (lf 9731907717) (lf 9731907717)) (lf 1450033) (lf 53332287348761) (lf 1007735)) (node (lf 99516339626117) (lf 106115557138589) (lf 139103053766813) (lf 9445872510601273245884)) (node (lf 8117414157133615890572) (lf 1630279) (lf 15705342179) (lf 3358995)) (node (lf 10773348923200854310916) (lf 53331750363153) (lf 68727060930605) (lf 3457353))) (node (node (node (lf 86321394720901) (lf 3506557) (lf 86321394720901) (lf 86321394720901)) (lf 16174817457) (lf 123709622395033) (lf 1859795)) (node (lf 1253401) (lf 35738356244511) (lf 53332690034775) (lf 140754603065566)) (node (lf 18144022470681) (lf 99135754527527676485877828) (lf 9003074085041039229092) (lf 3178785)) (node (lf 1450121) (lf 1080987069898653896) (lf 139104396091597) (lf 3490133))) (node (node (node (lf 2214731785) (lf 1409068) (lf 2214731785) (lf 2214731785)) (lf 169328549208100) (lf 14832853147) (lf 8523833451)) (node (lf 32437539397651) (lf 1441187618644951072) (lf 140202699612375) (lf 1157563658807279808)) (node (lf 106113677910173) (lf 8560262142083443753096) (lf 7584161865) (lf 3244337)) (node (lf 15704998059) (lf 1744981) (lf 7584210991) (lf 3293535)))) (node (node (node (node (lf 11074117765) (lf 3506535) (lf 11074117765) (lf 11074117765)) (lf 8707709976289488486564) (lf 12618104422856315822162) (lf 132507192107241)) (node (node (lf 1728659) (lf 2064508) (lf 1728659) (lf 1728659)) (lf 137451504222362) (lf 68725718556749) (lf 208915598770268)) (node (lf 103914654638235) (lf 125908377215173) (lf 8302034753247350751392) (lf 3178765)) (node (lf 6644080675) (lf 15906513101) (lf 9224444023324234498218) (lf 3408193))) (node (node (node (lf 13490004101) (lf 3391859) (lf 13490004101) (lf 13490004101)) (lf 35737416605713) (lf 48933972287513) (lf 1007715)) (node (lf 6641530511650192507012) (lf 139101174472861) (lf 139103322218701) (lf 69826438225983)) (node (lf 6375612447) (lf 1753287) (lf 55531981545509) (lf 3424537)) (node (lf 15369347237) (lf 12396716465226405969936) (lf 59930162339885) (lf 3244363))) (node (node (node (lf 112710479126669) (lf 3408255) (lf 112710479126669) (lf 112710479126669)) (lf 3959857203) (lf 1008925627905540248) (lf 16980549813)) (node (lf 1261056276323049480) (lf 69823216705583) (lf 69825498701855) (lf 141304359002305)) (node (lf 53330676293663) (lf 99135754527527676485861384) (lf 9003074085041038983332) (lf 3178789)) (node (lf 15637717129) (lf 1728595) (lf 139104127590573) (lf 3424599))) (node (node (node (lf 5436088337) (lf 1572928) (lf 5436088337) (lf 5436088337)) (lf 134153036538020) (lf 14698569883) (lf 8255135803)) (node (lf 10404369013426501148690) (lf 140750441906336) (lf 1144037465621479582) (lf 3227907)) (node (lf 123708011454623) (lf 1925325) (lf 15638241481) (lf 3391797)) (node (lf 59926403964965) (lf 1531272257522516036) (lf 8523735087) (lf 3408225))))) (node (node (node (node (node (lf 1196164) (lf 3539297) (lf 1196164) (lf 1196164)) (lf 11068532859376786292748) (lf 134705007206549) (lf 1974385)) (node (node (lf 10805715081) (lf 1638472) (lf 10805715081) (lf 10805715081)) (lf 171527639564312) (lf 68725987057755) (lf 17114816747)) (node (lf 120409073885339) (lf 55531042054213) (lf 106389051217826615441096736) (lf 3350935)) (node (lf 123705863938193) (lf 6241787981) (lf 7315742819) (lf 3211577))) (node (node (node (lf 7231862348606289805445) (lf 3539307) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 3288719403) (lf 14967038151) (lf 141303419363505)) (node (lf 117108525670547) (lf 103916399665325) (lf 105181121531399715726983196) (lf 141304224522429)) (node (lf 121508719763613) (lf 125907840311429) (lf 1859683) (lf 3211535)) (node (lf 55528357404707) (lf 15906480269) (lf 68726792478821) (lf 3547567))) (node (node (node (lf 1155085) (lf 3187075) (lf 1155085) (lf 1155085)) (lf 11216124826914795126800) (lf 119311441764505) (lf 679987)) (node (lf 1253523) (lf 7084401006900703232156) (lf 139103053717661) (lf 14093884494345342271550)) (node (lf 10805829787) (lf 44535120453641) (lf 13134550210374361710628) (lf 3277083)) (node (lf 125906229502117) (lf 132506252353741) (lf 132507057873069) (lf 3178833))) (node (node (node (lf 385041) (lf 1245208) (lf 385041) (lf 385041)) (lf 1482805) (lf 8255152219) (lf 8523800663)) (node (lf 14563877013) (lf 35738356228129) (lf 12913288357932668993566) (lf 141304224686273)) (node (lf 53330676293661) (lf 119310502109321) (lf 1612349146718289990) (lf 3375405)) (node (lf 58827831877675) (lf 5839151123) (lf 9298240007368015970476) (lf 3490139)))) (node (node (node (node (lf 4630585349) (lf 3457381) (lf 4630585349) (lf 4630585349)) (lf 103915460059301) (lf 9002984002601856041108) (lf 62129722499121)) (node (node (lf 14027202705) (lf 1753174) (lf 14027202705) (lf 14027202705)) (lf 11585104751532957843482) (lf 68725718605853) (lf 16846119099)) (node (lf 981886983952621714) (lf 55531042021381) (lf 12986944727638820388896) (lf 3514795)) (node (lf 123708011454609) (lf 7315497029) (lf 15906726115) (lf 3391803))) (node (node (node (lf 1188963496839159812) (lf 3408241) (lf 1188963496839159812) (lf 1188963496839159812)) (lf 7449468971) (lf 48934106603593) (lf 9445818464107209818288)) (node (lf 117108525703317) (lf 139100906021037) (lf 123709890977949) (lf 9445872513900345000124)) (node (lf 8117414157133615939732) (lf 1026932878649892996) (lf 811043) (lf 3326223)) (node (lf 55528357404677) (lf 62128917192781) (lf 62129722662989) (lf 3375433))) (node (node (node (lf 9887652997286160605188) (lf 3416479) (lf 9887652997286160605188) (lf 9887652997286160605188)) (lf 106114751766673) (lf 123709622493385) (lf 2007251)) (node (lf 1761427) (lf 9298010295745849426076) (lf 9298167940976811278492) (lf 1153061709118554334)) (node (lf 14966579355) (lf 57729259970569) (lf 130307497681061) (lf 3490077)) (node (lf 1450149) (lf 123709085524113) (lf 139104396091621) (lf 3391829))) (node (node (node (lf 1187857) (lf 105564659515436) (lf 1187857) (lf 1187857)) (lf 169328549208114) (lf 104576584825608357357961242) (lf 8389615723)) (node (lf 1269787) (lf 1441187619047669792) (lf 123710025195679) (lf 1157564759124345024)) (node (lf 53330676293649) (lf 8560226109437932765320) (lf 1908841) (lf 3522861)) (node (lf 129205167038635) (lf 14698602707) (lf 7584211051) (lf 3211615)))) (node (node (node (node (lf 10000343173) (lf 3408231) (lf 10000343173) (lf 10000343173)) (lf 103915728511141) (lf 48934106587207) (lf 13577312605488510795824)) (node (node (lf 1220755) (lf 131956697071716) (lf 1220755) (lf 1220755)) (lf 137451571470506) (lf 68725987057741) (lf 208915598884956)) (node (lf 1279072873855819802) (lf 117111747322053) (lf 141302345474257) (lf 3178761)) (node (lf 8265006124671624741008) (lf 100344827939109294114897932) (lf 16846282987) (lf 3309887))) (node (node (node (lf 110510650499205) (lf 3506545) (lf 110510650499205) (lf 110510650499205)) (lf 35737416622125) (lf 48934106505241) (lf 974947)) (node (lf 117108525670533) (lf 139101174472885) (lf 123709890928845) (lf 2089087)) (node (lf 1302559) (lf 5839069255) (lf 1876069) (lf 3424531)) (node (lf 10773348927598900822020) (lf 62127843385361) (lf 62129722466349) (lf 3490121))) (node (node (node (lf 95117487743109) (lf 3539325) (lf 95117487743109) (lf 95117487743109)) (lf 16174686353) (lf 1008925627905638600) (lf 137455329886418)) (node (lf 31338296188937) (lf 69823350956091) (lf 69825498701915) (lf 140204511707358)) (node (lf 35736342749213) (lf 99135164195684672269221896) (lf 8707908163813707907236) (lf 3211553)) (node (lf 1908913) (lf 1008921229187940496) (lf 139104396091565) (lf 3539285))) (node (node (node (lf 3288473609) (lf 1474612) (lf 3288473609) (lf 3288473609)) (lf 103915996881045) (lf 14967070931) (lf 8523833435)) (node (lf 50031738724379) (lf 141300197728417) (lf 140202699612319) (lf 3162371)) (node (lf 123705863954589) (lf 745549) (lf 62129454227529) (lf 3309873)) (node (lf 1417261) (lf 51133264076869) (lf 69826572574767) (lf 3318163)))) (node (node (node (node (lf 13221601413) (lf 3539303) (lf 13221601413) (lf 13221601413)) (lf 8707655931444491223180) (lf 12618104419557713788998) (lf 132507192107217)) (node (node (lf 86321931657363) (lf 2080894) (lf 86321931657363) (lf 86321931657363)) (lf 106115557187765) (lf 51132995575837) (lf 141304224768237)) (node (lf 121506840682651) (lf 117111478853765) (lf 9445746397716005191840) (lf 3195149)) (node (lf 6644129827) (lf 14832738501) (lf 1941613) (lf 3440961))) (node (node (node (lf 10268844169) (lf 3424627) (lf 10268844169) (lf 10268844169)) (lf 62126769446957) (lf 53332287234073) (lf 1007699)) (node (lf 7822122132367603810436) (lf 103915996946589) (lf 123709890863261) (lf 14093884496544902529118)) (node (lf 4228112411) (lf 1646665) (lf 57731139018789) (lf 3490073)) (node (lf 12148056197) (lf 12396716473473078755344) (lf 68726792233005) (lf 3260747))) (node (node (node (lf 112711552868493) (lf 3441023) (lf 112711552868493) (lf 112711552868493)) (lf 3557187619) (lf 1008925627771322520) (lf 16443547861)) (node (lf 1261056277933719577) (lf 69823216705567) (lf 69825364451415) (lf 141304358904033)) (node (lf 35736342732825) (lf 128107132035271) (lf 7449944135) (lf 3227941)) (node (lf 127555161325704) (lf 5839167571) (lf 130307497500845) (lf 3473751))) (node (node (node (lf 5436219409) (lf 116561655005256) (lf 5436219409) (lf 5436219409)) (lf 134153036538004) (lf 16846119067) (lf 17114833147)) (node (lf 102815008792731) (lf 140750441808032) (lf 1144037465621446814) (lf 3252619)) (node (lf 88521223381137) (lf 1925339) (lf 16175145161) (lf 3424565)) (node (lf 59926403964941) (lf 1531274456545771588) (lf 140203907735787) (lf 3440993))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1022450c23f05d9 0x135428448a3863a 0x126428748a58912 0x13241c048a7875e) (w 0x28400348a9896a 0x22ae13e827f037e 0x1b2456c1bf000d 0x1dca0bbc18702ee)) (q (w 0x1df2457c725108e 0x95c31848b1909e 0x19cc34a48b387a6 0x22de385877e916b) (w 0x1ef245cc4b90d55 0xc1bc86fd1086 0x12b425e83809177 0x22fe42787ce917b))) (q (q (w 0x12c4460c4c30701 0x1e9638987a49187 0x1e04462c835101d 0xc37f86fc918f) (w 0x14c07a87210dfb 0x1c9a37fc11b022e 0xc03486fb1092 0x12c07a80f31193)) (q (w 0x1e7a465c11b022e 0x22431948cd908a 0x2262bd825703be 0x2024467c85b1029) (w 0x234e1e9852091a3 0x1e7446ac84f1099 0x2366177869711af 0xbba46dc84f0f39)))) (q (q (q (w 0x5b446c48dd91ae 0x237e12e826e91b3 0x2142470c70f0fa9 0xc041fe48e3916e) (w 0x5f40c7806c91cb 0x23a60d6826c91cf 0x1cba475c49b0a11 0x892383c0690e0e)) (q (w 0x2e4141472f80b6 0x1c94423871691db 0x1922477c0690062 0x62c03648f19076) (w 0x23d6250869691e7 0x1a5247bc8e10f05 0x213c39d48f98b3e 0x10a23bec77d11f7))) (q (q (w 0x1c4c3c248fd87d2 0x23fe42d879a8f0b 0x217c3eec8450fb9 0x72e0e580069203) (w 0x195a481c4d90a11 0x211442f490587da 0x216c42c49079032 0x242e194855a9213)) (q (w 0x243624a81670a11 0x216240cc8451031 0x2a413f48ff91fe 0x2446484882c921f) (w 0xbd2489c8d5105d 0x213c3fe49158f3a 0x1424426c84d122f 0x200e40288029233))))) (q (q (q (q (w 0x235c17a491b8f46 0x247e25c840c923b 0x1aba490c67f0d59 0x12ec2064923898e) (w 0x249e42487ba924b 0x24a603483790e4e 0x20b2495c5f50bde 0x53c086492d90b6)) (q (w 0x15362a68656829f 0x1afc497c9090ff5 0x24ce47f82f09263 0x2032226c44d111d) (w 0xf34292480d908a 0x24de229888a926b 0xdca49cc4551129 0xf7c324493b879a))) (q (q (w 0x24fe46d874a927b 0x1d8a4a0c4ef0901 0x22c43ce49439092 0x1ab2135c26b128b) (w 0x21ca4a3c6590bba 0x21ea437c86f04aa 0x21be4378249049a 0x1f3a439c8db1015)) (q (w 0x1daa43dc50f122e 0x1da246dc77f108a 0x245e3ce8769909e 0xff24a4c8490e85) (w 0x126c08d494b87be 0x253e34088c2929b 0xdcc1b883990665 0x254e1f5840c92a3)))) (q (q (q (w 0x202a4aac1cd03bd 0x255e417880b909e 0x20ba3b6c8350ed9 0x1d424acc7cf109e) (w 0x201442a47518e26 0x203c41a87d292b7 0x257e463854692bb 0x258632f831d0ab1)) (q (w 0x1a5a4b1c83510a5 0x19cc34b49658c7e 0x25a6468856892cf 0x19b44b5c5bb0d29) (w 0x25be47083fc92db 0x1aaa4b8c68b0539 0xb0413e49738cfe 0xe7c35549758cba))) (q (q (w 0x9340ef49778742 0x52c0c849798372 0x18ca4bdc51b0a4a 0x15524bec24d0bae) (w 0x251413a497f8b9e 0x1d2a4c1c2f51303 0x251417a474b909e 0x261e47b8272930b)) (q (w 0x262612681bd03bd 0x143a40ac92d1029 0x2424425492d8926 0x14924c6c6c31317) (w 0xe024c7c3cd08aa 0x264e34089918d06 0x1aba1e0c3c10a49 0x197444e49958562)))))) (q (q (q (q (q (w 0x26660a38298932f 0x10324cdc4d90d85 0x2676263865b07d2 0x1c5638a878d0519) (w 0x1b6c4cfc4f10da5 0x1c243e783fc9343 0x268e0e082808e13 0xa62387c70f0e9d)) (q (w 0x1eec1bc474f854e 0x248636e89208f77 0x184a4d2c6510d65 0x122c1ff49a78be6) (w 0xc742a949a987c2 0x26b607f82989357 0x190434b49af80da 0x26ce2fc86be9363))) (q (q (w 0x1ac6358864b0d69 0x214435ac8450fa1 0x18ec32086c28fa3 0x26de33c828a936b) (w 0x1b1636386350d89 0x1b1e29486650ac9 0x10f4137864707f9 0xd6403c83549373)) (q (w 0x26f61ef841c9377 0x6560ca806b0331 0x1abc2e285d51321 0x211442841998d62) (w 0x26fe47186949323 0x1a524e0c25d04e6 0x11ec36b49c38cda 0xee430d49c58532)))) (q (q (q (w 0x97413649c78486 0x17cc26c86c49393 0x1be43dc83789397 0x1ee6045806c8df3) (w 0x154a4e6c3170811 0x216c3bd49cf8a66 0xfac204485990b2 0x274e064806c93a3)) (q (w 0x275627583ef0851 0x197c0e183290ab1 0x2766191838093af 0x10244edc6810d06) (w 0x248615b892093bb 0x1ee24eec65313b9 0x20ac3ca49df8296 0x1e5603482e10e56))) (q (q (w 0xbfa4f0c29f04f9 0x27960c489e384a6 0x1f624f3c4750219 0x247434a47d990b6) (w 0x534086491d82da 0x27a614b82950d1e 0x27ae2a2863d0d29 0x1a544f6c8d705d9)) (q (w 0x26364c6869493df 0x1512479c17b11e5 0x2144407869b0c7a 0x1dfc3c0870b0e1a) (w 0x1c36466873c8e17 0x1562466c0df05d6 0x22f435549f18642 0x22f632c86510a66))))) (q (q (q (q (w 0x43a4f9c8050e7d 0x111420449f5829a 0x27de329864b062e 0x1efa4fcc0630449) (w 0x1fac380c3790e02 0x27ee2bf86328f7f 0x1944325857d0aa9 0x27fe183840093fb)) (q (w 0x27fa500c3071295 0x190c1fe49ff8872 0x12544ff4a038a8e 0x27d604d89f493ff) (w 0x281621d816d01bd 0x281e18385770a95 0x24f43e6885b1075 0x14a41ef866907fa))) (q (q (w 0x24f633f889e9077 0x1f3a504c5290a85 0x57c17747cf91f6 0x1ef63de837891f7) (w 0x156a505c3b30a1d 0x70413e4a0d8746 0x1f1c4238724941f 0x88a508c3bd00d2)) (q (w 0xe64204422380c6 0x284e329864b0a4a 0x9fa087c099021d 0x231c1394a158172) (w 0x28662948562942f 0xe643194a1b866e 0x287e3be80e4943b 0x1d02393c72700d1)))) (q (q (q (w 0x211439e47138e26 0x1d062d686948e7b 0x282a39fc95b0e7d 0x258c4074a21887e) (w 0x258e0b0850e901f 0x914457c8af00d1 0x289619b85689447 0x289e34a89130c35)) (q (w 0x1a6c514c7d107f5 0x28b632383fa9457 0xc1c5044a2f84e2 0x28c614282749413) (w 0xfea507c661141d 0x124c1fd4a338c7e 0x14b429788ba946b 0x28e6154827c946f))) (q (q (w 0x104a51dc80f0a89 0x9ea205c40b0c9e 0x1a3414c4413856a 0x28d43e88696947b) (w 0x12ec227840a947f 0x290e25884809483 0x394522c77d04dd 0xa0e1538282948f)) (q (w 0x9bc3bec77d01b5 0x1f0e3e183789493 0x19cc525c49b0d2d 0x102c1f4845c949b) (w 0x23dc1fd4a4f8822 0xbea529c26f14a3 0x210c3d44a558492 0x211c37b80028f53))))))) (q (q (q (q (q (q (w 0x16c0bf81348def 0x296633686c294af 0x9ca52dc8510d25 0x70c2aa4a5d84ba) (w 0x16640f94a5f8cb2 0x298e180837494c3 0x1dfe3bf89910d2d 0x18e4529499184de)) (q (w 0xdec2664a658c76 0x15e42a944cd89a2 0x299e1d9861a89a3 0x155a534c3df083d) (w 0xfe22abc55d0c9a 0x1a722aec6970c7e 0x15223eac7d512b6 0xfc048495b94c6))) (q (q (w 0x1b4c2cb860094c7 0x94c03645978daa 0x29b62c6838094d7 0x29be3188633074a) (w 0xfea3bfc66d0efd 0x171c3174a7187be 0x17643174a738bfe 0x11cc23a829894eb)) (q (w 0x1cae415872a88eb 0x1862415c66d0d2d 0x211c3aa4a778bda 0xd0420d47558e4a) (w 0x1d5403443418a0a 0x138426f89288eab 0x29ee086829894f3 0x1b4253ec5d30aad)))) (q (q (q (w 0x7bc14b4a7f8bfe 0x2a0e1568a818d1a 0x1a5a542c04501d9 0x13c436b4a879452) (w 0x2a2e47182749513 0x28b41374a8d8d2e 0x11cc23886d2945b 0x3ec00081ec88e7)) (q (w 0x642487430ec6 0x14723a1c4d30851 0x1a3414b4763879e 0x2a46128806c951f) (w 0x146a478c85b11e1 0x2a4e27883cd0892 0x2a5609880990269 0x1e423c6c85b0f19))) (q (q (w 0x134c36b47918f4e 0x1e3c427885c952f 0x1bee37d80029533 0x249e1bc89270fdd) (w 0x264254dc68b0dad 0x1cac0344a9d8942 0x2a7e278851e8e57 0x1592550ca330d2d)) (q (w 0xbfa551c5f30a52 0xf3c0364aa58dc2 0x243e331890e954f 0x290a4c4c57b1311) (w 0x12dc5094a4387d6 0x271634789c49427 0xa1a0c4330681 0x1c0c00147058e0a))))) (q (q (q (q (w 0x5638880148007 0x1a2381c72900d1 0x1cb403447118e4a 0x1c96399808080d3) (w 0x252040c7310101 0x1cd404a47298e6e 0x5163a98144812b 0x682396c7590341)) (q (w 0x1dc411941a18eb6 0xde63e083788467 0x11ba1cbc7c5072d 0x208c2c5446f8fce) (w 0x1cce412858a8e63 0x162a39ac8270b15 0x20f4324458b9042 0x1d4e41f86488e6f))) (q (q (w 0x252324c8410c91 0x216c396409590b6 0x162e42d858a8e5b 0x206a3acc8350f69) (w 0x20d4419475b906a 0x20641a80808ee3 0x1cca119c8350465 0x20143db4733906a)) (q (w 0x1ede40287e08f6b 0x11ba392c8050e49 0x213c3c7446f900a 0x1cc642787308f1f) (w 0x1eca39bc84f0e6d 0x211439447b3908a 0x1d4e42287528e53 0x523b7c7a70edd)))) (q (q (q (w 0x1e9c0a240158f4e 0x6863d381a0828b 0x1c423d3c8470fd9 0x212438f4711908e) (w 0x1f0642487e88e3f 0x1eea37dc8490df5 0x210c3d647bb9092 0x1d7e421875e8f5b)) (q (w 0x1fd23e2c8430fc9 0x1fdc00147e18fee 0x1a63fb80688007 0x1c6a1bcc7f706f1) (w 0x1e64391471b8f32 0x1d263cc87488e47 0x1c123bcc7990ef1 0x1a0c52147058f32))) (q (q (w 0x1f9633989c08f33 0xe023f3c2ad135d 0x16e40da47e983de 0x1bdc37e875d0f7a) (w 0x1d760858006836b 0x1fb63258653081d 0x123c251866f0f79 0xa523fac69d0d2a)) (q (w 0x156a14ac06d01fe 0x12ac4a047f78cbe 0x4261f5868f0212 0x242402c68b0531) (w 0x1a2c14b481b806a 0x1a3c3ae82989043 0xe941d084108ebb 0x97c13086fc9047)))))) (q (q (q (q (q (w 0x209e32f88a2904b 0x20ce02083d10121 0x20d632f85330cad 0x42c41ec4eb0901) (w 0x1a3c240410b8d1e 0x40c51e8380907f 0x1fe2420c475098a 0xab439748438e0e)) (q (w 0xf4c36f8632908b 0x8ec2d18928908f 0xf4c36f85249093 0x192c329840c909f) (w 0x126c0b3811690b7 0x1c3638680e49147 0xe024a0c23f0c35 0x1a0434189af8bc2))) (q (q (w 0x1b024e0c6af0d62 0xebc4944a439212 0x2aae052827e9553 0x1a503c5b1140d) (w 0x1a052c0b5014a 0xf8c1fd4aad803a 0x794297872c955f 0x135c26e89288e5b)) (q (w 0x2ace32c88989563 0x15a22dbc5b71561 0x17cc3604ab58a52 0x199c4cd4ab78cca) (w 0xbb447f8ab69337 0x1f0a55cc67905ae 0x106a55dc4850922 0x2ada55ec6bf1202)))) (q (q (q (w 0x12541fd4abf8cf2 0x200c41b4ac18876 0x2b164ab86149587 0x1074563c7d90e71) (w 0x2b261ef843b140a 0x1802565c09701a5 0xb5c4cd4acd8b1a 0x17241c04acf8cf2)) (q (w 0x204c2a34ad18bb6 0xb6416d870295a7 0x16de2d285b695ab 0x5b456bc94505dd) (w 0x261446f4ad991be 0x237c16b8ad6930b 0x2b6e3d4872095af 0x43e09a810f0261))) (q (q (w 0x1aba56ec6f90e39 0x1b6c44a4adf8586 0x1a042e486b295c3 0x2b96488861495c7) (w 0x1342573c5f3157e 0x12141fd44d18632 0x14ac2a24ae987c2 0x199435f4aeb8b42)) (q (w 0xb5c55f4aed8be6 0x2bc60e2827a95df 0x9a579c75310bd 0x46c20080470602) (w 0x26964d2855a95eb 0x2bde1fe830f0df5 0x19e416e85f70d81 0xf8423183fa95f3))))) (q (q (q (q (w 0x2bf60ac80de95f7 0x2bfe2ee86590d65 0x2c060ac82d505dd 0x12a2581cafb09c5) (w 0xff2254c7010fd6 0x14121c6c3fb071a 0x10023f5c3af0922 0x1422582c387070a)) (q (w 0xe342544485890a 0x2c260b382ee960f 0x1ef2585c16901c9 0xf342904b0d904a) (w 0x2c462ed8380961f 0x1aaa589c3c70a41 0xbba58ac6590b9e 0xf8c1fe4b1782da))) (q (q (w 0x2c6e03183a89633 0x1f0a2c4c58903d9 0x5a43814b1d871a 0x2c863ec841e963f) (w 0x1a4a591c02d01c9 0x1292592c49d0b66 0x5a417a47bf8f7e 0x17ee2fd86c0964f)) (q (w 0x17062e083791051 0x20a62ff86870d9d 0x158a594c6430ad1 0x4e41464b2b8bf2) (w 0x2cb633988f48273 0x4e616a813905dd 0x1cba597c021000d 0x1ad41fc472f849e)))) (q (q (q (w 0x1ad42004b3190a2 0x193c2a94b3390a2 0x2cde46a8696966b 0x28d246cc49311b1) (w 0xebc4954b398876 0x2cee30d86150772 0x10f41d981611259 0x3cc0aa8116967b)) (q (w 0xee40b5892c82ab 0x10c4538416b8876 0x252e218894a925b 0x1a5a498c9310a09) (w 0x2cfe1f0848b1662 0x2d062a1864307f1 0x2cb25a1c1c714f9 0x24a2599c4a11666))) (q (q (w 0x10e42008ae90606 0x1a544898612968b 0x199c26c86be968f 0x231442986949693) (w 0x2d3648986149697 0x24443094b4f9386 0x195420749118d7e 0x1b7c53f4b518c9a)) (q (w 0x2d442ac4a7f8d1a 0x29d25a8c65f063a 0x22ea53ac2510796 0x216a5a9c3e507ce) (w 0x2a9a5aac7ed073e 0x2a9e28f852509e6 0x2d5e25b83c70a49 0x10345acc023065d)))))))) (q (q (q (q (q (q (q (w 0xf341ba4b5b8812 0x2d7e4f980de96bb 0x4fc029871f0e4d 0x26e25b0c1170236) (w 0x18624dcc8b1117e 0x1dc42b180e5068e 0x1e7c3d088cf0e7a 0xa9c13e4b638f36)) (q (w 0x95c0364b658372 0x2da6081829896cf 0x260c17a800d0e19 0x2dae1e183a88e1b) (w 0x15a437d87ab0671 0x1eae31c83df07c6 0xbbc5b6c94511bd 0xbc446b869496df))) (q (q (w 0x2cb25b8c23f0b6a 0x9ba5b9c4a11452 0xa8c0864b7591ee 0x185a5bbc29d052e) (w 0x25fa34cc6991226 0x24f458a49138af6 0x143c561861a92ff 0x2de63db881c9587)) (q (w 0x283a5bdc16101bd 0x2b1c06f4b7d856e 0x59c5614ac7883a 0x2b0e24a83b30872) (w 0x2dfe05480bb000d 0x37a5c0c8f10ef5 0x1f3e0af83fb0f9e 0x1f6a5c1c95d07f1)))) (q (q (q (w 0x1a043564b85917e 0x30400280c4970f 0x31631f8b488183 0x20643db885f0836) (w 0xfea5c4c563103a 0x25141374b8b917e 0x25dc012832c971b 0x2e463028628971f)) (q (w 0x15225c9c22d0f29 0xee45544b958c86 0x2e5e258840c9553 0xd6a5ccc6430ac5) (w 0x19dc4944b9b8052 0x2e7e1f48408973b 0x2e8616c823b05e5 0x2e725d1c3df0835))) (q (q (w 0x6e44ba4b9d8cea 0x2e9619b856a92eb 0x183455486750d81 0x2adc31e8562974f) (w 0x2e365c68b169753 0x10825d5c3b30a19 0x136c3ca4bad96f2 0x22c45184baf89b2)) (q (w 0x199c2f98a1a9763 0x2a8e2b88aa29767 0x15c433285f31431 0x1a4c42685049433) (w 0x200c1a083f8976b 0x15d419b835a8683 0x2ee6483856a976f 0x2eee2d68577144d))))) (q (q (q (q (w 0x2d125c5cb8b0ff9 0x143c2fb85f102b6 0x1dc4401861302d6 0x214442988550d6a) (w 0xecc249866d0d26 0xd361a6840082d7 0x23aa439c87305e1 0x213434b4b4582c2)) (q (w 0x2efe3c2826c977b 0x1a5a5e0c90914b1 0x124c51f49199232 0x24a25e1c3df147f) (w 0x155a5e2c5f70be2 0x19bc34a4bc7863a 0x8ec42489291793 0x2f262d18bc89797))) (q (q (w 0x2f3616c82db1251 0x199c2f983371579 0xdb25e7c3e509be 0x10943694bd1811a) (w 0x9bc31f8a5097a7 0x28b2528c9b10d2e 0x215c42887850d6a 0x20941374a5194a2)) (q (w 0x28c25ebc70317ab 0x2f66142815f143e 0x1f4a3bec77d1461 0x13544944bdb8eb6) (w 0x121c3de4bdd89b6 0x2f7e34b86950726 0x102a5f0c6710d2d 0x17cc5724be3815e)))) (q (q (q (w 0x122c4944ae5956e 0x1b0c497850897cb 0x10ec2498508925f 0x21225f4c16d17cf) (w 0x2c5a424c2430b66 0x259459c4beb91fe 0x259646a88bf0926 0xbfa5f6c80f1385)) (q (w 0x1fcc2744bef82a6 0x5b417a4bf18e02 0x19bc2d5869497e7 0x2fde3c28bd697eb) (w 0xf4c5fcc4f300d9 0x12025fdc62f0daa 0x1d428641018202 0x197c4d5407580f2))) (q (q (w 0xbec0a487b89357 0x5d40364bfd85fa 0x2ffe12689f882eb 0x7d20bac18502e9) (w 0x171e112821b0b8e 0x300626485d50d65 0x91a601c6590aa5 0x6c45ea4c05835a)) (q (w 0x30261158564980f 0x1c0a45cc65b1171 0x143c284807f0286 0x257c13a4c0b8452) (w 0x3b24afc4090602 0x190434a4c0d8292 0x2f862478be0981f 0x142251dca3b12d9)))))) (q (q (q (q (q (w 0x150a608c48909ae 0x30561fe8c138c86 0x305e33785a70d29 0x24d260cc6e105f5) (w 0x2642404935889e 0xe9c50643f387e6 0x17542e28380941b 0x1ee60a387b89837)) (q (w 0x2d6a56fc65d15bd 0xfa4221865b0972 0x18f43218abc96b7 0x199c21984d91712) (w 0x18fc35f4b89866e 0x307e0e18006983b 0x292a610c28505dd 0x126c48c4a4b8cda))) (q (q (w 0x3096250892c9847 0x22dc47088511541 0x28a44d84c278f06 0x290a514c2730c8e) (w 0x270c5a7884b05ca 0x290e33686650be6 0x30a627686890da5 0x39248fc443123d)) (q (w 0x5340694c2b8056 0x21e416b887c985b 0xa32617c2ab056e 0x1d1c49480fb0cf6) (w 0x18342c547478e56 0x30c602181de8c1b 0x1592619c04503bd 0x107261ac5290ae2)))) (q (q (q (w 0x20643db885f018a 0x13642f98c35103a 0x30de4678c34818b 0x246261cc5f31096) (w 0x181261dc49b02c2 0x52c3694c3d8b1a 0x1b261fc06d05fe 0xafc13d4c41819a)) (q (w 0x1a4c3328c389887 0x2a8e3328aa2988b 0x31162d6866d1889 0x1422623c59f0c65) (w 0x15c42a24b8b9716 0x312e2d68c498a52 0x2b02626c17505fd 0x1f644de4987930e))) (q (q (w 0x103405480069583 0x313e5c289bc8153 0x312628cc2704e5 0x191c62840c58cce) (w 0x314e0ba82f898a3 0x2fb46254c558546 0xad413f4bed8b5a 0xdbc1d0833298af)) (q (w 0x1ff445f892c8667 0x5b421a84930a12 0x316e173891898b3 0x28d262eca6112e1) (w 0x152262fc3df189e 0xa62630c851101a 0x2a1a631c6850556 0x1f541fd4c658942))))) (q (q (q (q (w 0xaa413f47d58942 0x2d863a88b6098cf 0x317a634c5ad169d 0x2e2a62fc66709b2) (w 0x28d25c5c167092a 0x31ae249869d0fa2 0x77a636c39d07b5 0x31c601e8c6f8386)) (q (w 0x199416c85fd0d81 0x24a42fc856c98e7 0x31d62948665119e 0xa540a68a3d03e5) (w 0x3154124825300da 0x26c61642958546 0xeac014836e947b 0x31de2da89c2985b))) (q (q (w 0xdba628cc51150d 0x317a63cc03d0642 0x166414e4c5f886a 0x31f6125884498f7) (w 0x1042594cb29083d 0x104263fc3ed012e 0x275c05b8c818caa 0x32160dd81de9907)) (q (w 0x195a643c24b006a 0x2d2c6254c898b2a 0x18fc20f4b4b8b5a 0x207446a87b70d2a) (w 0x16b42948569102e 0x2de420f4c4b8cd2 0x19a431e863f0ad2 0x2136426869c9917)))) (q (q (q (w 0x32360b0849b0a1e 0x103c206839f065d 0x3246407869c991f 0xe02649c325004d) (w 0x325e2628c958966 0x275c1948c830a66 0x22fc46a855c9907 0x326645682808abb)) (q (w 0x32445044c9b87da 0x6b41394c918926 0x1ad44068b40993b 0x32325a0c69b10a2) (w 0xb3a646c43f0766 0x285c6244c9f843e 0x2042650c5b1035a 0x19fc3694ca38f6e))) (q (q (w 0xf7c2508a2a994b 0x107c3db8648994f 0x32ae33686be9953 0x205c656c8bf1295) (w 0xc1c2b985290ad2 0x18fc20d4caf866e 0x151a658c4d91336 0x305c5ef4cb3860e)) (q (w 0x15cc2948a24996b 0xab40818132944b 0x32e61da850c996f 0x104265dc3030801) (w 0x15cc55a4cbd87da 0x262e4c58abe956b 0x2e262ba85f31711 0x7d265fc17505f9))))))) (q (q (q (q (q (q (w 0x3306112821f0542 0x94c661c03503bd 0x295615d8a54998b 0x331e0d685b11891) (w 0x332615e84c90d61 0x8c665c097000d 0x1b2666c409081a 0x2ef42874ccf81a2)) (q (w 0xca42ab4bbd8936 0x1e144034cd18386 0x3356053800699a7 0x15f44e74cd7816e) (w 0x15f42a949cf863a 0x89402b8cce99b3 0x1a66dc2490376 0xaec66d8cdd819e))) (q (q (w 0x16b42d8889d10ea 0x337e26c888f0b3e 0xfbc32b86a305f5 0x17841c085350d06) (w 0x33c0038cdb0b9a 0x8d434e889d0576 0x184c30a88750a06 0x202c46a882d198e)) (q (w 0x15c461a8817119e 0x223c29b86650be6 0x1b1a309ccdf09b2 0x1a8c32b4cdf919e) (w 0x43400383ef19b6 0xa54068809b0a6a 0xaec52a82991502 0x19ac33c889d10f2)))) (q (q (q (w 0x206442f86bf1956 0x336e33285370d8e 0x336c44784350189 0x337c4048cc710ea) (w 0x21f430985f30ae2 0xc1c1fe4613850a 0x337e5a3889c99b7 0x26da670c5dd0449)) (q (w 0x3372671c8650f22 0x5ac44e4ce5806a 0x5ae21f859f15a2 0x143c43584991561) (w 0x1ffc0a9817515f2 0x1ad404885831212 0xff41ea83810f9a 0x156c180801f064e))) (q (q (w 0x193c1ee83ef02d6 0x1994445845f0852 0xecc21f856f00de 0xcec0678007110e) (w 0x94c67281df0afa 0x223c06a860709a6 0x21f4309889909b2 0x5ae2808877050a)) (q (w 0xe0c1c0868319bd 0x159457c852d1562 0x269c41688cf1212 0x195c2ad859f0b22) (w 0x5ac32f83e90652 0x1bc2f986650cf2 0x1c44383b30ade 0x33940ef857d019e))))) (q (q (q (q (w 0x2264142887d04a6 0x21dc26c888f0c26 0x1dcc2db824482d7 0x269c30c8af90e22) (w 0x233c40c882d10be 0xecc0b585270aca 0x77c2b7857d110e 0x1374037825319ca)) (q (w 0x136444785f30cca 0xa1443e86131132 0x13644478ccf10ee 0x9160e18cdc82d7) (w 0x226426c888f02d6 0x9ca0b5c8770c26 0x30c21eac25d0346 0x15f4667859184a6))) (q (q (w 0x222c59c889c8b6f 0xc042ad87f70cb2 0x167c293864306ba 0x2eac4d3856501ae) (w 0x221c21f83b30aea 0x1d6c3b883d50b6e 0x1e1445f87b51006 0x219442e886310c2)) (q (w 0x21f433285f315da 0x21dc3098899050a 0x221a06bc16b0cf2 0xf56447835d9712) (w 0xc8463c8c6d0aad 0x310400347738afa 0x15f42c887730f6b 0xc744a5888a98db)))) (q (q (q (w 0x70c3da4cdf8602 0x1044053886a99cf 0x24c4286848302c2 0x11641d5865f07da) (w 0x339c021837106de 0x31b40e1800719be 0x217443188bf1006 0x15f419e85f315da)) (q (w 0x223c333843507aa 0x35433c816b01ae 0xa1443e85010c0e 0x35e43b86131132) (w 0xbe417f82a50dd9 0x94c021836f011a 0x337c0e180071882 0x15f444788bf18da))) (q (q (w 0x31b631f841c82d7 0x1f6c42e8cdf95da 0x10d426c833d02d6 0x1adc44783d50cce) (w 0x184c44c85010c0e 0x35c43c828510fa 0x1e64568416b90ee 0x1ca444e888b01de)) (q (w 0x134c51b849b092a 0x229c28786450c86 0x200c2b28bab1822 0x20b44188837119e) (w 0x17cc332859f134e 0x279c35943d58766 0x196415286850532 0x22743368bbc8e53)))))) (q (q (q (q (q (w 0x10fc1d983d50e52 0x33142db856f110e 0x1c0b080090386 0xa5403680cf10d6) (w 0x35c43c816b01a2 0xa1443e86131132 0x2e6420f40d790ee 0xbe20b5c7d9119e)) (q (w 0xcdc0b542958572 0x143ae43d58aea 0x1ca6065888e8c27 0x1d7621f843310ce) (w 0x20de14e814d16ed 0x2441d4811f0219 0x83c10582110532 0x15c00280250032))) (q (q (w 0x14a42b98544823f 0x222c1f4888e8417 0x146c0458a6e841f 0xf62045c3d30a46) (w 0x124c52842118732 0x2e2444649a78876 0x291406f48839106 0x151a522c437111b)) (q (w 0xe025ccc30b0362 0x1a72673c4ab096e 0x17343564ce991c6 0x33b60f7829a99d7) (w 0xa02677c8090a8d 0x33ce0588cf1837e 0xc1c2a3896f1021 0x10bc1ef85290ae6)))) (q (q (q (w 0x15a45ed83fc92df 0xf7c19b842f060e 0x20542b54bdb8a52 0x1f3e25087ce902b) (w 0x1a67ac45516b9 0x17344d74cf78206 0x2b8e32c8ae299f3 0x1cba085c3f10215)) (q (w 0x174426843f18572 0x1cbe32c891289a3 0x31c2489c65b123d 0x15f463c491f8afa) (w 0x28262b98a0898e3 0x1cb24e7c65f139d 0x19644d2472d84c6 0x2cfe3388b3e934b))) (q (q (w 0x2eca5ffc5d917fd 0x197c6414bb38ae2 0x320e1428ad698f3 0xd325e7c677179d) (w 0x10b45e1434d86a2 0x2a633180a89787 0x1dca666c6551999 0x19a40b547738386)) (q (w 0x2af63338abc82d7 0x3242386c2850e19 0x199c6584c918ae6 0x2fee36f8bfa9963) (w 0x1eaa5c6c2851719 0x15d45b147ab8c86 0x2f2e1218bca96c7 0x17962f2837d0bd5))))) (q (q (q (q (w 0x1f6433384d91379 0x19b434b884b085a 0xfa448945eb8926 0x33ee14288de9227) (w 0x32ba326c64d1999 0x1b7c0454caf8cd2 0x333621680c48117 0x1aaa625c5711895)) (q (w 0x33f649e865b0962 0x20fa59ac6551669 0x164c14e483f820e 0x1d540b84cff8d1a) (w 0xf7c2178a868eab 0x121c4944d018942 0x305c4e186970b72 0xf2c08f4d038cda))) (q (q (w 0x2f043cd411f93f2 0x17143564bc1962e 0x2a3e2c98a8e9a0b 0x341e34781070531) (w 0x19cc52e88e30d35 0x342e2e185549a13 0x34262dd81ad1a11 0x2d02517c8bf145d)) (q (w 0x1c52686c5bb060e 0xd7c47e471581de 0x344603082249a1f 0x3272689c6e11051) (w 0x124c6844c9d84ba 0x345e2ff862e9a2b 0x6ac4124d198b86 0x2cd62bc8b349a37)))) (q (q (q (w 0x347632f8411149e 0x347e318839d0c55 0x3486260893d0d5d 0x1aca691c5f31589) (w 0x349616285dd0d06 0x2354693c9b104dd 0x1b7c44d4d299162 0x1a52695c89f112a)) (q (w 0xe943574d2d8c6a 0x57c4c14d2f8d5a 0x303e607826e9a63 0x34ce18f80b7081d) (w 0x34d618b84c50811 0x266a69bc4c50701 0x196c491499b8cda 0x16b444e4d398d0a))) (q (q (w 0x151269dc8991136 0x88410d859f0346 0x34f637b87168443 0x2144322880d0a89) (w 0x350642e86c09a7f 0x22dc462885113d5 0x2b413d49eb8f02 0x348e6918c489a87)) (q (w 0x351617688d712d9 0x16c466385711589 0x220e4418892958b 0x812449c23f1589) (w 0x8f449448db91b6 0xcdc4b48a089a8f 0x1e144e449698a52 0x2e43318c569a93))))))))) (q (q (q (q (q (q (q (q (w 0x352e0dc827a98af 0x35360dd801b0449 0x1afa688c1bb1a21 0xaac13f4d4f89c6) (w 0x130415886b09aa3 0x28563318a149aa7 0x1a4a6aac5f90b81 0x13645c547d18fa2)) (q (w 0xfb40034d5787be 0x24ce4998abe9ab3 0x9fa6adc4831055 0x357e32e8d5d815a) (w 0x23b26b0c18105f1 0x16d434a48ed8cc6 0x16cc251869c9ac7 0x357615f8d5c9acb))) (q (q (w 0x21726b3c5b30d39 0x11a44244d699372 0x35b619b841a9ad7 0x35be11f85b5169d) (w 0xe00187610365 0x6ce0b7824305e9 0x357a3b0c5f10e65 0xabc3594d5f8586)) (q (w 0x35ce16b82ee9ae3 0x196c34285d70d65 0x222c44e88751136 0x14241c3850c9aeb) (w 0x21ac263889c870f 0x9ac17a4d779116 0x1bcc358426b8c76 0x35ee19080069af3)))) (q (q (q (w 0x33aa6bec02306d9 0x12b41c08d7f8d02 0x20fa6c0c9c1097a 0x11144134d8387de) (w 0x1dfe3bf826c9b0b 0x361e31c843d07f5 0x1024206897716b1 0x1024011840c96b3)) (q (w 0x362e1588d389b13 0xe026c6c2851409 0xc9c2ab447588ea 0xc942054d8f8392) (w 0xf141ba4d91816e 0x363a18dc0370636 0xfa46c243c58bbe 0x24a26c9c4bb1b1f))) (q (q (w 0x6ac5eb4d959792 0x366626989189b2f 0x336a6cdc34f0a89 0x8fc5f94d9d887a) (w 0x41608284809b3f 0x22426d0ca3d0531 0x23dc6ce48918cd2 0x248e49e89229b47)) (q (w 0x1d02553c177154d 0xcec2144da58c6a 0x1b4c27c806c9b4f 0x2f4e3258bd29b53) (w 0x12c46d5c8350701 0x36b61f48d850986 0x26426d7c6d91629 0x223c1078d850906))))) (q (q (q (q (w 0xfd431a863b0cd2 0x131419184109323 0x4126d8c3811b0b 0x20d41c0800709ea) (w 0x197c20883290646 0x36ce3458656820b 0x10a26dac4ad0701 0x223c10784f10886)) (q (w 0x222c19d86691b6f 0x36ee04b80bc9b73 0x147c04b81250179 0x12e44898d890d5e) (w 0x19fc27883e90886 0x27ac1364dbd8cb6 0x36f636d8dbc9b7f 0x1abc69784b10701))) (q (q (w 0x13146c84dc18cb6 0xe026e1c0071b23 0x130c2588dc58bfe 0x9641e88a6e9b8f) (w 0xc8c2ef855684b3 0x130c2ed89728647 0x12845294dc98cbe 0x373622485229b97)) (q (w 0x372e31c863b1b95 0xf0625b844f0781 0x12de22189d9173d 0x2e7e1f484451a69) (w 0xa6269ac665113d 0x20c0cb4dcf8562 0x374609781330292 0x9ae0d6823f04d5)))) (q (q (q (w 0x374e2748aa90a15 0x1e5438380f70ff2 0x45c1c0813f0b06 0x120c6bb84c30962) (w 0x23226eac89d07ea 0x2f443c80930272 0x167c35982c5055e 0xc040d481b10a86)) (q (w 0x10242068d8912be 0x6cc177823b1baa 0x200c462879f05ea 0x1e0445b878d0e1e) (w 0x9bc43a877b0f06 0x111444c857104d6 0x18dc31a863b1b5a 0x5b433280d504ce))) (q (q (w 0x83c447889d0cb6 0x1e0a135c3f50cd2 0x18ec44648c996be 0x33726eac43f111b) (w 0x37544434dd78652 0x22540b6826b1bb3 0x9ae69a889d0cfe 0x1e040d688c50a91)) (q (w 0x9bc2cf830110ea 0x2264319837512fa 0x11142bf804307a2 0x95c31b863b1b5a) (w 0x10fc0b6888c9b5b 0x36a46d6888d910e 0x21f4135889b0db2 0x34d433f8669111e)))))) (q (q (q (q (q (w 0x9ba135c895113a 0x376e42b8dad8f0a 0x37626eec669111d 0x214434a8d3b1322) (w 0x18d431d826f116e 0x325c5274dd98d22 0x325e1f48dd7106a 0x2254135816d1bb1)) (q (w 0x1dc06d4ddf90fa 0x1f0c3bc82471bc3 0x8a41c985bb090e 0xbbc34a8697182e) (w 0x27cc3cf885117e6 0x18ec1378783116e 0x1b5a3bcc16d0c6a 0x22626f1c6870bfe))) (q (q (w 0x223430389910ef2 0x21f444a826b1bbe 0x1de636c86ae84d7 0x20d2446c3930b81) (w 0x37246d54ddf8d0e 0x36ae33f8ddd07d2 0x306c2ff88c112e5 0x2264460ccc71136)) (q (w 0x9bc3c088c51b56 0x1b44369887509ea 0x1b7433f865b14aa 0x325a6e4cddd0c76) (w 0x325e32f8007014e 0x156c282858d152d 0xe0442a85331006 0x120c25984c50d2e)))) (q (q (q (w 0x325c0e180b7020a 0x197c1f48dd70c6a 0x41644388950766 0x41443581611bb1) (w 0x221c21f80d51136 0x37746e4889d1322 0x141644a8d3504d6 0x13d454bc5d10701)) (q (w 0x1b4c04686330bfe 0x36a4552857b0da2 0x377428286e104aa 0x21aa282c26b1a6a) (w 0x167c44d80b7191a 0x1642ad857b004e 0x1c0e189d7006a 0x333c1c089d9019e))) (q (q (w 0x141432886870d12 0x377432f8991110e 0x34d46e4889d112a 0x376c696450584d6) (w 0x325e44e863b1a76 0xdd410c83170bd1 0xf4431985910bfe 0x30642bf86d10086)) (q (w 0x325c37082551b52 0x9644fb4c19888a 0x1a1c3448ccf0702 0x325c60c86e10afe) (w 0x77c3d98b9a84b3 0x68c42882350ac2 0x2d2c6968bbb168e 0x226c69d85810766))))) (q (q (q (q (w 0x221c2b9889d0c6a 0x54c6ea45619132 0x10fc2b08255154a 0x37242828259110e) (w 0x37741358d35112a 0x9ae2e4855a84b3 0x1b74282c2bd197d 0x124c24a889d10d6)) (q (w 0x27cc6c645c994ca 0x225431d826f0f06 0x21f24fbc2591116 0x222c21d89f70b92) (w 0x96612c8d35112a 0x1b3a2e4c6dd17f9 0x26824fbc67f0db6 0x199444f8ddd0cfe))) (q (q (w 0x27f436b4a6584b2 0x167c2da8875037a 0x34ac36a4b9b9a5a 0x2e6e2808b9b17fb) (w 0x26461fa89911b71 0xbb40b482d31251 0x34b45e48849130a 0x306631a863b0272)) (q (w 0x361c1c6848b17fa 0x21445cd8887087a 0x22dc3c688e10f3e 0x222c137877b0f06) (w 0x18ec54d88791322 0x377427885010c72 0x21f412c8665113e 0x1f9a5cdca65113a)))) (q (q (q (w 0x6f443c868b18fa 0x16d424588751832 0x34b434b886b0b3e 0x1e3431a8b25153a) (w 0x22dc428879f0ef6 0x22744c8888b04de 0x199444f887d14ca 0x18ca5fec63b04b2)) (q (w 0x167c2ab8b5d03b6 0x120c1ff869b0602 0x18d422483cd0a36 0xe020edc57b0c72) (w 0x14841e38c199852 0x372c241886b02ee 0x76c443843d1b0e 0x2ff444d8d2b0bfe))) (q (q (w 0x1e0c45b88e110a2 0x2e6c4c8888b04de 0x140431d8a65113a 0x199444f8ddd09e2) (w 0x12ac28d41db84b2 0x15fc1e6806d0116 0x36e464b80d10dbe 0x377427883f50886)) (q (w 0x76c12c8665113e 0x93443a408b94ca 0x1a6c2cf85bb0c66 0x15fc1e6851b0906) (w 0x221c44d8d2b0892 0x23844288d9d1b4a 0x222c1378783116e 0x2264532889d0116))))))) (q (q (q (q (q (q (w 0x18e431a863b03b6 0x227c6ee84f10a02 0x2a92045c2590cca 0x333c30088e704a6) (w 0x13c436986d50d0e 0x199444f86e31bba 0x16da045c08b04b2 0x2ef20edc0cf183e)) (q (w 0x104212cc63502c2 0x2dc34386891a6e 0xca412c886b020a 0x10fc1d980cf000e) (w 0x225406a81db110e 0x226c32f8ddd07d2 0x264636e889d0dc2 0x10fc4c88a3f1115))) (q (q (w 0x18e431a81db110e 0x1b7444e88951bba 0xa1443e8665113e 0x7d411049918116) (w 0x1b5c40d868705ee 0x1b42f680571536 0xcd41af80d10ace 0x1114124863711fa)) (q (w 0x14c56d83108443 0x21ac0b0894d0722 0x1bc02b8027016e 0x77c11084f900da) (w 0x3374004833f007a 0x21d412481a30ae2 0x1b8444d8b4b035a 0x227c36e889d0c6a)))) (q (q (q (w 0x222c142887d0cca 0x2de1808ddd0116 0x2dc443843f0ac1 0x1ad44068b390a86) (w 0x215c42888cf0ea2 0x34ec2b886951096 0x226c44e89911132 0x18dc31a86e10dba)) (q (w 0x21f4332889f0c72 0x2de0458895050a 0x36ac110c4f50da5 0x165a1afcddd0cfe) (w 0x1b4c32889d70af6 0x41412c886a9323 0x221c21f80d50766 0x33146d44105912a))) (q (q (w 0x70c082889b0af6 0xb3a082c1db19ba 0x1fdc62683810bbe 0x414328868b0d0e) (w 0x13d427c8a6b05f6 0xca41af889d1322 0x377466e81c3016e 0xa1443e8665113e)) (q (w 0x9a082c08b04ce 0xe7c0c98059006a 0x29ac4b982ff0996 0x30427a84f915a2) (w 0x172415e86590da6 0x96666e81c30cfe 0x222c12c8a3f1139 0x76c443843f020a))))) (q (q (q (q (w 0x377406a86390c6a 0x199444f828510fa 0x2dc045889504ce 0x1e0446288c0820b) (w 0x21d427a81ad04e6 0x196c52a86d30da2 0x2dc6ee863b0cfe 0xa1443e81051132)) (q (w 0x76e0458665113e 0xdb446783350acd 0x2d1c69683ab1096 0x18d444d8d3b0ae2) (w 0x96644e88990c6e 0x17fc2bf831b0701 0x13d42f682591b52 0x337401e86d30da2))) (q (q (w 0xe9464f82fa84b3 0xe0400d802104a6 0x333c6998d8903ea 0x1a2c34386890fda) (w 0x111418f82590c96 0x195a12cc3e919ba 0x9c30e83a9080e 0xc9401a83e9198a)) (q (w 0x21d42dd870a8637 0xc6c0d181bb04e6 0xe0429a886b0936 0x17fc0ba8083011a) (w 0x1b4c3688da909ea 0x15cc44e8cdd0c76 0x158412a8aa51132 0x76c12c8887087e)))) (q (q (q (w 0x377444a80b7020a 0x21f41338665113e 0x87a18dc08b050a 0xe0404181bb0bb2) (w 0x333c62681f5059e 0xc6c34586870d12 0x158412a8aa505f6 0x76c12c8887087e)) (q (w 0xa1443e8ddd19ba 0x22541338665113e 0x76e08280b70116 0x21d443581ad130d) (w 0x18ec2e48a55057a 0x227c142887d0c72 0x226405b88950cca 0x22c0ed888b020a))) (q (q (w 0x14c07b8adc84b3 0x21e44a6811700de 0xae4150886b0326 0x21d417d81530292) (w 0x16ec3a88255154a 0x1f5c69d85b90b4e 0x22742498b391456 0x76c445843b04b2)) (q (w 0x225405b81051132 0x2406a86390c6a 0xa1443e8ddd19ba 0x2de0458665113e) (w 0x1b8c66788e713c5 0x227c43e8ddd016e 0x22e332808b050a 0x11d205bc6651121)))))) (q (q (q (q (q (w 0x112c44a4105897a 0x76e5a686948327 0x106020817f01d9 0x21fa019c03301d9) (w 0x220212cc8890866 0x96612c842d0872 0x9a18dc83513b1 0x27421afc1c300aa)) (q (w 0x177c2e583810956 0x2762203c65f0ab6 0x131c5f144f98d12 0x159e50b85468ac3) (w 0x18de1808c610d29 0x1a0c5c18b1129 0x377204fc0ab013e 0x22e04588670196))) (q (q (w 0x1b231dc2af0d59 0x13d4367470b82fe 0x5e403648818d12 0x7243fb41798312) (w 0x1a2c5b448898652 0x2cc01c80ec9123 0x239e15188789183 0xba4c3c3ab06a9)) (q (w 0x26721acc3591376 0x941b749918172 0x2cbc13e499d8032 0x1aec48c49d184fe) (w 0x10ec24988d90d77 0x323a4ebc16d0c6a 0x278e3318281037e 0x19b454e8647150d)))) (q (q (q (w 0x306c1f5883e942f 0x1bcc4d686b309fe 0x131c32d8d390d0a 0x222c1ef8b8a947f) (w 0x2b6e3368c2294cb 0x2c2456ec8ff159d 0x22fc3db8340965f 0xd061ef885d10c6)) (q (w 0x2b6a4a2c9451391 0x19b46804b3982ce 0x1ad43ff8a0a969b 0x2ef605880069737) (w 0x19746a840a18142 0x5760ae850897c7 0x1acc5fec5d70de5 0x31f6030800698c3))) (q (q (w 0x2e8a630cc610d5d 0xabc57f4ba389b2 0x5960b28cb8991f 0x248e32d82c51245) (w 0x308a538c49514e1 0x15e42aa4c2382ce 0x8f417a4c978b9e 0x2ff65fe86ae993f)) (q (w 0x1acc35785cf0de5 0x28fc22b4cbf8cb2 0x22fc5164a3f8562 0x23fc6b94a2d9162) (w 0x18ea47fc879159e 0x2e044e4463b8d0a 0x285e2508a169a67 0x14b42fc87371a81))))) (q (q (q (q (w 0xc1c5c185469a6f 0xe40034b838a52 0xfd406584569a73 0x2ac62fc8ab09a83) (w 0x28da6a8c6c118e6 0x19dc5e64a378026 0x2ab40ef4d878cea 0x1142bf8b671066)) (q (w 0x2bb43f58d869067 0x1bc419889b1396 0x1fec42f806d09b2 0x13644de87d90fba) (w 0x31c06480e9089a 0x1c2a074c42b1a82 0x5bc65c417382e6 0x2d220b7c5f91252))) (q (q (w 0xb644948b9d0bf2 0x1fae3a888068e17 0x9cc0d281ab0df9 0x1ddc0a280f1048e) (w 0x17f41bc89290f7a 0x26d436282f10cea 0x3c63c287a50d86 0xe1c07882db0e15)) (q (w 0x1f643fd8c1102ca 0x2e2419b84210fc6 0x1f7442f816709b2 0x3c619b84d90842) (w 0xe4c24382db02dd 0x20ac52c8cab18e6 0x28fc44e866d1386 0x2b3c43c80f110d6)))) (q (q (q (w 0x1f7446a87fb10be 0x136421087db0fb2 0x111c443888f066e 0x3a443b888b126e) (w 0x2272074c87d0856 0x17ac4454145985e 0x1974331889d02df 0x39c44788ad0502)) (q (w 0x3a607480cb018e 0xd7c3b98b67123d 0x3a444a44478642 0x1b16441889681d3) (w 0xcdc43187b71745 0xf444e9470b959e 0x1145b381df133a 0x3a444f47738192))) (q (q (w 0x1f764a28d7281d3 0x21aa242c4d70909 0x1fc286488394ca 0x1a1432d8656912f) (w 0xb1442d86b29397 0x9f251fc65b098e 0x24a2532c65d0556 0x2ff2556c387114a)) (q (w 0xb142638a3f10b6 0xdca51fc65b015e 0x34a442e4ba387a2 0x30de2f98c3697fb) (w 0x289421983371759 0x32ae3ec8420975b 0x7bc2cec5330b39 0x34ce12e8d329973)))))))) (q (q (q (q (q (q (q (w 0x70c6a0c0c7000d 0x2d9c01f8d8783be 0x15ec34289ad00da 0x223c1ae889a9b57) (w 0x36e6065857b06bb 0x21e26d5c2b11b55 0x1c2e443888b0e16 0x10326e4c88f04b2)) (q (w 0x2bc2638c791ab2 0xd740658dab1b92 0x226407480cb1b72 0xcf4606844686bb) (w 0x31c00380cb0156 0x3a41ae8899008a 0x21ac3ae80f086bb 0x223c43b80f1910e))) (q (q (w 0xc846a044478196 0x3566022857d06e2 0x36e619e8dab9132 0x3a41ae84470196) (w 0x1b42eb884486bb 0x6b44d68b6710ea 0xac444d84478346 0x1c2c5c4896f0d0a)) (q (w 0x964443888f1116 0x32ac677425990ee 0x15cc19b84d9035a 0x223c43a85290eba) (w 0x15841808a3f110e 0x32c43b825901d2 0x3c4447425986ba 0x3c6065887704b2)))) (q (q (q (w 0x226c036817f1065 0x1a141588ccd135a 0x9745798ace84b3 0xf7c12c88790cf2) (w 0x31c447888b0a52 0x3034036425990ee 0x32c12c80af0082 0x3c4022835d01d2)) (q (w 0x222c21688828083 0x1a12cc88f09b2 0x2cc00345618ee6 0x220e2bf8ba29067) (w 0x1b444180c51135 0x18ec2e68dc0947f 0x331c31dc875055e 0x1bcc44d8c371012))) (q (q (w 0x2bce342806d1106 0x286444d857f0ac1 0x218439b875b082e 0x19e412e8acf10ba) (w 0x32451f8af310f2 0xcf44478529018e 0x11402080cb04b2 0x21dc074835d01e2)) (q (w 0x15f46bd83708083 0x17cc44940f19132 0x25bc158844686bb 0x226c21688870e16) (w 0x254220bc88b199a 0x105c022857f0ee6 0xcf44478ccd1136 0x196444c864b0196))))) (q (q (q (q (w 0x96220bc65b1116 0x196c43b84170196 0x221a020c0e90082 0x10443e42599756) (w 0x105e01f89d28083 0x2bc0b9844781da 0x2be44e85eb1116 0x226c1d5857f06e5)) (q (w 0x221c576850b008a 0x215421989091006 0x292c24d8b391096 0x1364057886b02ce) (w 0x19b4065833d111e 0x21f402080e9113a 0x2eb44434041912a 0x15ec44c888f09b2))) (q (q (w 0x10ce0648b66815f 0x158621988ad03bd 0xa02057c0c7015e 0x1c2e0e08661177a) (w 0x22123b9cb891135 0x223c3b9887f199a 0x31c057870b0d8a 0x2be44a80cb0082)) (q (w 0x10cc4a881bf03bd 0x2bb2219cd590afe 0x233c48485650c7a 0x222c666889a8d8b) (w 0x10b4445470b9132 0x2254385888e8ee7 0x32c19e8d590866 0x2be05780e90082)))) (q (q (q (w 0x31c1b88d7b12a1 0x198c679800681d3 0x10406380af0867 0x10ca020c0c71a72) (w 0x10444f40af818e 0x10ce03d88968083 0x136424983411335 0x7e00f832e8683)) (q (w 0x194c34189d90821 0x1c2e32d8cbf15c6 0xdc243fc8dd1055 0x15a21b8c951004a) (w 0x1ddc1234885866a 0x1dde03f8069174e 0x19b452c8b3710b9 0xe02449c66d18b6))) (q (q (w 0x2bc244bc10319da 0x10e450548dd8162 0x1b162f986c48873 0x21fa51fc3210aad) (w 0x1fa2578c1670936 0xfb400382971b22 0x1fa6156865307d6 0x1dda48dc91b05e1)) (q (w 0x5723bbc50f0456 0x15fc44d415d89ba 0x2bce11a823f03be 0x2cde3e1800d0e09) (w 0x15dc2d883b31281 0x2ce60dc8d429283 0x2e8e44e85eb111d 0x2ce64358b3910ed)))))) (q (q (q (q (q (w 0x203435a8b9507f1 0x9d25d3c851172b 0x278a603c703180e 0x326a4f1c2810382) (w 0xfac5cb4c378cc6 0x14cc1354b978cb6 0x316e29488f084d7 0x326e5778dad10c9)) (q (w 0x17cc46789091751 0x33360ab8c069753 0x310a5bacb751631 0x1d1407e40ad815a) (w 0x33b638287f89887 0x28b469cc73b1409 0x2254445843b050a 0xff26a1c04110ce))) (q (q (w 0x2a4408f4d7b861e 0x41c1c085e11af2 0x2a0c6e78297000e 0x1f9c15889ad16d2) (w 0x27cc502411f8d0a 0xa146bcca310f06 0x47c43a4dad912a 0x32fc44c8dad035a)) (q (w 0x120c24a886b0562 0x320c43c86851a86 0x219c44a888b02da 0x269c44e411f8082) (w 0x10444a8867050a 0x28ba08fc88b023e 0x17843594a2f9162 0x14cc2aa4d438992)))) (q (q (q (w 0x36b651687fc8aab 0x143a6e4c4dd1789 0x91a6e5c491075e 0x17c43984247915e) (w 0x7bc10e48af8f7a 0x346c13a421d8b9a 0x167c4574d1b84de 0x97c13086b30dfa)) (q (w 0x127c00886410c8a 0x9bc13a8483091a 0x1d2c4588a2d022a 0x22dc3cf88a0915f) (w 0x37561428cfb05ae 0x20ac5928bc917c9 0x260c45b816910a2 0x375e336828504ea))) (q (q (w 0x34a4137848b1619 0x9444224b0d9162 0x128443f48458fce 0x17040d88b0c90ff) (w 0x270c245849d0bf2 0x242446a8d290d82 0x3766336879b0f3a 0x376e46a8bf51619)) (q (w 0x6c45c6c8251719 0x351e5fa8d469bcb 0x37263608dc90d85 0x21f24cac6851329) (w 0x176c3594de7823e 0x37ae02088669bd3 0x8c6f6c097017d 0x37be2e7857b0aae))))) (q (q (q (q (w 0x21da6c1c4b51b05 0x19d42fd4df19bce 0x1f243e387bb0e22 0xe245ca45fb877a) (w 0x2aac4e84385870a 0x2aae6f8865d0713 0x27064e08d7f1151 0x223a5cac22b048d)) (q (w 0x21ac4e88d57019e 0x10ec6f8865d1556 0x25d443a4aab9bd6 0xbd449f81169aaf) (w 0x2f8c04c89d0927f 0x22fc5194be38cba 0x13740ae892f0ffa 0x372c0248dc882bb))) (q (q (w 0x24243a588030236 0xbc43cd879d0f46 0x10ec0b68495047e 0x6fc66e4d7f8cf2) (w 0x46a6f9c2811b93 0x31cc4658df58092 0x1e74484872d0e96 0x2e0a6fbc6790f36)) (q (w 0xcec2b7842907ba 0x2bcc0ef845f110e 0x37de6fb82f1046a 0x22646fb80171bd9) (w 0x226c6f982771bde 0x135c26c8d7f111e 0x21d433c892f09a6 0x21ac24a8c2f10f2)))) (q (q (q (w 0x5b421d865d0082 0xaac16082c31bd6 0x28ca555cdf11556 0x210c2714b07960e) (w 0x2aae55588949be3 0x2362264c4c91bd1 0xe1452d4de98cda 0x2e9c34943858b72)) (q (w 0x24a41de85a7060e 0x19b4242850f070a 0xe1638387cb0926 0x12164338de91139) (w 0x228c52dc74b0e75 0x2940778a0510d6 0x2d9413d864b0e9e 0x21d443c81b9054e))) (q (q (w 0x281616b8867113a 0x77c5d3c57b1131 0x8d444d88ad070a 0x367c067806f19ca) (w 0x1e94401806d05ea 0x2e8c42b885501a2 0x5b444e84931056 0xb6450288670876)) (q (w 0x2aac43b848505b6 0xbc2242c0411bce 0x1e9440186c10eee 0x212c42b88551212) (w 0x24bc26b84dd1056 0x5b444e866d0926 0x18c23bbcdeb0876 0x8f41d58385174e))))))) (q (q (q (q (q (q (w 0x143c2f68235046e 0x1e9440186c105e2 0x212c42b88551212 0x2dc441584dd1136) (w 0x22743368493125e 0x1ddc6f5843b02da 0xd1419c43858de2 0x1eb4297856d0aca)) (q (w 0x1bc0048ad50dfa 0x1b466e8aaf0a1e 0x34446786b51006 0x1af4425885110aa) (w 0x317c48c882b111e 0x10ec44e866d0926 0x12141c282e710ce 0x18ca1c2caab0082))) (q (q (w 0x71c13e44858ba6 0xfd41c246f1854e 0x34e21c2c6b705c6 0x1adc6f5477792ca) (w 0xd344774a0585c6 0x34403680dd00de 0x1fc6a8434d85b2 0x2c14009834d05e2)) (q (w 0x217435a850f0802 0x21443ce873b0ffa 0x5b4336882b12ca 0x224c26e8c5f111e) (w 0xe1450284930876 0x137616b8878869b 0x2812449c0a510d5 0x21e21a6c34d0eee)))) (q (q (q (w 0x68c3bbc89d14ca 0xd345d1c2d71557 0x1ad45574c5f870a 0x1c9c46586fb0e9a) (w 0x17ea6a8c237047a 0x27fc287804d00e6 0x1d2c45f88030236 0x1e6c3ce87a31212)) (q (w 0x6bc0d38d5105e2 0x35fc44d8def1132 0x12540ae892f09ae 0x9f443a82c310d6) (w 0x197433c89750502 0x68c1fa889d0eee 0xe141a6843b02da 0x317c17186b70082))) (q (q (w 0xfd46f38877140a 0x37420aec6b705c6 0x5a4393434d8206 0x17ee0ae8894870b) (w 0x27fe0638bbd04f5 0x11b623683e301f9 0x5e00b802316b9 0x274c3c4806f0e55)) (q (w 0xb6c16c8789850e 0x348a502c86704ce 0x2de42b54b5d8b62 0x2de6217833714d2) (w 0x29ea5dec5f3169d 0x221a53dc37f0d1a 0x298c1e7886b169a 0xb44061824b00ae))))) (q (q (q (q (w 0x30e34883f505c6 0xb4654384a110d5 0x1c05580c313a5 0x32c44780c711e6) (w 0x92c1e78a628157 0x1b453d804703e6 0x32408d80c713d2 0x1a5c44388570ea2)) (q (w 0x19b443584a1169a 0x27c47980cb111e 0x2f92055c8790156 0x23544e186970726) (w 0x29a465487db0a5a 0x221c56a8337104a 0x11544e9878900de 0x2401c80ed0856))) (q (q (w 0x2ac47980c7000e 0xb9c16d82d90bf6 0x32c44783df0cda 0x2ae502886705ae) (w 0x25b42dd880f0415 0x30e44388751132 0x15fc44c8b4b1135 0x70c061845506e2)) (q (w 0x68c33680190376 0x17cc2b88c688033 0xf3c6be80068187 0x324076806d012e) (w 0x1e264798455008a 0x2de2502c57317b5 0x2225a6c5f30aea 0x2d3444d86e50b9e)))) (q (q (q (w 0x1d6c55a88990386 0x1c53489d30fbe 0x22619b842f018e 0x221a5a6c0211a81) (w 0xcf43c4889d0112 0x219c065888f0bf6 0x122c34b40898156 0x168c46a87bb0157)) (q (w 0x2adc521885d0b66 0x2aaa5edc66d0aea 0x16c45728d230cf2 0x22f43974aab847e) (w 0x10bc6b64ae58b9e 0x35744354be587be 0x6e40564c5f90ea 0x290a056c86910e2))) (q (q (w 0x317a434c5710b5a 0x31dc43480ad0cc2 0x2adc42e88d511ea 0x282444c40ad8cda) (w 0x21c634a8851101a 0x32c1bc84df111d 0x1b0450485f90b72 0x2144484880d14b2)) (q (w 0x2ce21bcc66d1096 0x21ac43a8b39857e 0x1e2c1bc88f512da 0x219c0448899050e) (w 0xa021bcc66d04ce 0x1e2e0e086610142 0x15821bcc86706f2 0x1586022857f018e)))))) (q (q (q (q (q (w 0x24ea62fc8871136 0xde462f493b8afe 0x2b64338089015a 0xde632e82c11155) (w 0x12344678b2b0f75 0x151c5c18809093e 0xcdc05082810346 0x15cc29483df085e)) (q (w 0x1e2c595c899060e 0x1e1c43580cb111e 0x2274143865d1abe 0xa1e056826710ce) (w 0x158a3c3c23d05e1 0x12b460d46b98d72 0x21e415581990d5a 0x1b9432e866b0cf2))) (q (q (w 0x21e42d88ae69707 0x3a415580f10ade 0x22ac11f833d018e 0x317c065804519e6) (w 0x19741bc845510ea 0x1e1a074c89d110e 0xa1c074478782c6 0x2242fd83f5015a)) (q (w 0x2cc447a40ad90ce 0x23cc54240e98942 0x714003428788aa 0x25bc134883a838b) (w 0x186403e817084d3 0x138447a8bcb05e2 0x1d5c3cd882d1096 0x2f6c5d48abd0b66)))) (q (q (q (w 0x17cc2ba8a43179e 0x5c63ec8a6880fb 0x2242fd850100f9 0x1f619b83df0cda) (w 0x155a00cc0191a81 0x270c2cf801911ca 0x1ec200cc7cd1096 0xf7c53c89bb0e12)) (q (w 0x10bc18382688e13 0xcdc217817084d3 0x22642bd83df0032 0x1f444d866d04d2) (w 0xcec065888f085e 0x21dc2fd8867067e 0x5c200cc3f5015a 0x1edc534407d866e))) (q (q (w 0x9a655b8863015b 0x15ec2e788bd0aa5 0x226a3abc6590dca 0xcdc180875704d2) (w 0xf1c5c8426987fa 0x1ec652f832d06fa 0x1b942e78757117a 0x15cc2ba88991136)) (q (w 0x32aa41dc33f0ade 0x1ae631e88cf0d72 0x17cc2b180ad1039 0x17ec18087571136) (w 0xff444c8337113a 0x1f43e68a00815b 0x1f43e682689487 0x226421783df0bf6))))) (q (q (q (q (w 0x22621780891486 0x280421783df0159 0x22431e86b90f9a 0x32c447842f066e) (w 0xfd400c889d1076 0x6643385fb0d6e 0x17ec065833d0f11 0x664338019110e)) (q (w 0x16ec428880d1411 0xf3c12d408992da 0xf7c21780e8815b 0x28240fe854681d3) (w 0x96e3728ae483fb 0x2e1a134cc1307fd 0x12f425683811836 0x32c19e46b98332))) (q (q (w 0x11543c4c0451276 0x297e25e86aa9277 0xa2a55ecc1b0702 0x14a43c7880b03fa) (w 0x70412d41fd860e 0x23d416b898a8f1f 0x2274434889895cb 0x21e4572886a90d3)) (q (w 0x16d443a80a50de2 0x37c2572c6610cda 0x46c496846b0092 0x21d443584a1022e) (w 0xb6c1738b650552 0x2adc5768c7310f2 0x24243a886b515de 0x1a54425885710a2)))) (q (q (q (w 0xa0413e866d15ca 0xa1443b86610382 0x22742fd850110d2 0x2ccc43548698032) (w 0x2d94572c2bf10f2 0x1a573c1b904fa 0x21c404b859f1a9a 0x2e1e657888e9663)) (q (w 0x2b9c33682791661 0x10f4183808910ea 0x6414288771132 0x9ec1538ae484f3) (w 0x21d40dc824d04f2 0x21dc21e83070112 0x21a444d889d050a 0x23ba13cc0191132))) (q (q (w 0x21ac00484a11bea 0x25c05280dd000e 0xa1443b82db05ce 0xf8c632889295cb) (w 0x6bc18687c30e0a 0x19b42a28543034e 0x31d22a2c5bb0a52 0x46c08b804d0282)) (q (w 0x1e940af84a10f0e 0x242463988570ea2 0x224c336896d1096 0x17e457d85450abe) (w 0x21dc57286c10d86 0x215c3a88713050a 0x31cc428880d0d6a 0x19b44b6884b1212)))))))))) (q (q (q (w 0x151643a8019113a 0x5c2afccdd111d 0x17ec2a2842b0862 0x21a444d88870afe) (w 0x1c412345458032 0x25e401e8cca95cb 0x15fc14288770a8a 0x64434889b110e)) (q (w 0x74419e836e8a8b 0x1524180888719ba 0xa04598c1a3037e 0x16ec294828510ee) (w 0x644b68851101a 0x2d9c2c9862c9723 0xa7406881f314c2 0x45c49680ef111e))) (q (q (w 0x2da445645938942 0x2f3e154827b1753 0xb9c43c859310d6 0x164e142887705ae) (w 0x2bcc381816905e1 0x2bce004803d0dfa 0x15fc5b38c3100d9 0x98c1328af297b7)) (w 0xaa40668879000e 0x10c43a98c6510d6 0x1d4e09b827b07be 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,7971249444725963217195511197171739),(1,1918659562392644632580),(10,15975186632399147565061),(11,72846340934460285912260741),(12,4686004466211862552600),(15,1026932878649893005),(25,7969714099905478402181),(32,1144037463540572278),(52,222654191878160),(58,12986944728738331500553),(62,15237542078024470143049),(64,128451320029296518781566984),(68,4686036000206689476653),(69,974901),(74,1860031729436409875),(79,10537345173),(80,12147957909),(82,12147990677),(84,8117540287063797440644),(85,1711436586065551445),(86,72543851153073755705974956),(87,14295670937),(91,17047404663),(96,954862087519273109),(97,572025879736918064),(98,4685981957011966459991),(107,6641399885817031630873),(116,37783433260371048565080093),(120,7969898772229077925988),(128,75566055071195379098968221),(130,9335106467319728537787),(132,1013430326977323167),(133,8302025745498272915603),(135,544759510679549847462653173900),(143,628941247625155847090751414325),(156,792376530320781444725915140127),(162,851279843899179071),(167,1004422574141300882),(170,10478164997470417035289),(174,8264713367052251471937),(178,106389051217824415410790417),(181,15237506058023611326534),(183,954832948380311639),(184,15237542078024470143046),(185,10805813401),(186,12953329821),(187,15100813469),(188,12953329817),(197,88520954880096),(201,119311441272928),(202,1008911880453062808),(204,9445872510601608790204),(208,15975321748086563569699),(217,11806425167262682382353),(218,2535571103424877847793002120101892),(226,99517413499026),(229,125906229436562),(237,37783433377478385121165360),(254,69288483991782442063482320539691139117),(261,1603340847750389796),(263,14160674900),(264,1080978822957408400),(270,76473228907119484884852900),(272,1153061709118398679),(273,71334187369105191335133341),(281,15680227892700211699754),(290,15369691301),(291,4132291374184401190928),(300,106392851332676941710557216),(301,1139543212245655716),(308,881516070650823149022048067652),(309,9335151508814097318052),(316,623990693257554158624516350009),(321,9002853380617992962196),(323,123708548259988),(330,869291496716894365),(360,5755947168026916986962),(397,9224403481030506987717),(401,8560320691627646886052),(409,4807505549160268381303404256886916),(416,2576175540340474232256487670489150),(422,4543804502870635901818507262853267),(428,6653284013773808845578436851466244),(430,4685981957009818689581),(431,69218235003760929485684869),(440,574473094970082794893888233608),(444,139100369035417),(450,14462540113055049826329),(451,12986944728738331992096),(452,134153036538013),(454,1531272257522516045),(459,126941195970631135958433804),(480,9445746392767196111008),(482,1044961021390069893),(490,124825944815779094681280585),(504,8707732492637753811089),(505,9224371956933029175443),(515,567044850603520120252123160740),(517,990910679573102740),(521,869294244891959444),(523,1253513),(537,12986944728738331762705),(540,106389641527147772827476000),(547,118757994471572),(550,119310501748822),(566,10404346509174138716187),(567,129661795582611912733114394),(569,140754602926299),(570,1053963822531313851),(578,77380144830940816776495277),(596,37480611550193828399513628),(603,604185469781335246593536483541),(612,76473782561666366994612381),(614,1135030266232471708),(616,9003096601389707141321),(622,102263104741439),(636,9408970009756571443397),(642,140754468479133),(674,5111536164639676649432795455168569),(678,9224471045471620341970),(682,9003074086690508021924),(683,1062977070777794724),(686,15385147558010628513860),(687,1081430),(688,132504641511577),(691,31435797993673398306619428),(708,10994759392781251469346),(709,124826092376219787239112746),(712,1044945627421900945),(713,2084406472446340498207263074811929038676345430850243338265),(715,140754603081950),(718,9224444023324234522794),(731,1031442525658292388),(736,33853944816854227697106988),(739,72844717445319421892788364),(740,140204712665276),(754,1135039063399366828),(757,572025878663061589),(765,1008876143438897217),(774,8376937257833864900649527250657322),(777,120409141239955),(795,59544208851537449188081700),(797,77380587633871625771245612),(804,15790962431127678763058),(806,124809335472341),(844,309521886228302930911781584944),(856,1153060608667254972),(858,3449173),(860,9445872510601608831164),(861,2576175541550211749145505692114976),(866,15237582626915535880286),(867,1612358492969828453),(888,1099004215710621869),(891,213857293451268),(892,213862125879372),(893,216056316706820),(894,218255339962372),(895,47189460020232768692447889819967815684),(896,220459195646028),(897,217706389553168),(898,224852409729028),(899,224853215133712),(900,1416241617112160039416024024678841603840311342),(901,5152358506206670995293271810867348),(902,26598766346968594762637317),(903,3514653),(904,213858098855952),(905,3547417),(906,15237708729900702588978),(909,3350793),(911,3219725),(913,3350797),(914,129660245848911147956273160),(915,215507366297616),(916,1253462),(917,220455168622608),(918,1860019084717228067),(919,1139543212245663908),(920,126035018195834416413818922),(921,128452869835063674763231274),(922,130568490019389275818967082),(923,15385134061506068627506),(926,3449113),(927,3121433),(928,1711436586065731685),(929,972895731106496607),(931,427409608209267942689467735043036311339024),(932,3350811),(933,3416349),(935,1126002723327942810),(936,3547421),(937,1418898843818077355684988444617951719329879337710717615197688005238809),(938,29015916919841163728584720),(939,1139543212245655748),(940,3481929),(941,3481959),(942,6510288969),(943,3252517),(944,1052287421288860518264385323050),(945,68010268698602296885641361),(948,3416365),(950,3481901),(951,3547437),(952,3481969),(953,116554742833239),(955,99516809183290),(956,77078356178967970356887740),(958,19647110842784553166381064),(959,38388006873144859285667876),(962,3547445),(963,11806208975237772714001),(964,1085491219751575705),(965,15369412761),(966,3383611),(967,1139543212245655733),(968,3547451),(970,4648863265240255807504),(972,1139532766214004890),(978,3547457),(979,3187039),(980,3252549),(981,108202698161128245614100484),(982,3252551),(984,2854841154338435447385719950519071746760966341),(985,3449161),(986,1179780),(987,3514711),(988,11879587995),(989,216061149134924),(990,217710416576588),(991,32040076413534074370097180),(992,3219805),(993,224307486343244),(994,3252569),(999,309511609325692414004578983961),(1000,1535796200598241372),(1002,4612172455571360464925),(1004,3383639),(1006,38385793115237226436132896),(1008,3318111),(1010,563009331009069092),(1011,1126002722790940816),(1012,7969952822574183719069),(1013,2892061),(1014,1130522268021588116),(1018,1783634368037486621),(1019,8707894651364685938852),(1025,3514721),(1026,140200350539930),(1029,3416421),(1030,3449189),(1031,3121509),(1034,1661893141068578886),(1036,3449191),(1037,7674638256168252833925),(1040,140200350539946),(1041,9003078578194030895252),(1042,218256615301124),(1043,8449599696438547857609),(1044,1153061708514549982),(1045,208915733127260),(1049,117108257235090),(1050,1126029114828562642),(1051,9224353927688965406866),(1053,9372085523859463020617),(1054,75566165751659821692240026),(1055,8191345281055680061597),(1056,8154420250666895384723),(1057,192967377928208),(1058,75566756119510179430826141),(1059,77077913394053208400593041),(1060,37783101318059661837344798),(1062,194072191795292),(1063,77077913344507014825640081),(1068,3137845),(1069,1130524467246309524),(1076,76167012640203244374073401),(1079,97314295775276),(1080,8412278314642434596937),(1081,1607820805260312608),(1085,12581116358017210253344),(1087,314474552046588807581108797469),(1088,1153061708313092311),(1089,8892303531561723240584),(1090,1612398075925299298),(1092,8707894651364685750405),(1094,33853944816854227898548268),(1096,1148521271623131283),(1097,12147925020),(1099,619035913626977496358974627987),(1104,11806425149670295011373),(1105,10478313637151122890778),(1106,106389051204313617468227613),(1107,106389641527145573267013661),(1108,139103926198429),(1109,134153036538009),(1110,12148056210),(1111,2556391902079079941705157817870047738767454710098672459802),(1112,3416373),(1113,9445818464106941522065),(1114,208915598770235),(1115,3449141),(1116,9445872513899808170197),(1117,3911115109376611991556),(1118,9445872506202757030113),(1119,3416405),(1120,972894628239057029),(1121,139103926198485),(1122,3481957),(1123,2924853),(1124,1391660667127463961),(1125,5760432126237656052822839486816272),(1126,26598766387505390529282073),(1127,3383655),(1128,2941285),(1129,77380144799411771899379857),(1130,3416445),(1131,3121473),(1132,309521885637894506920878211097),(1133,11400574252703558221860),(1134,846776247359053957),(1135,169328750559285),(1136,3514709),(1137,3121461),(1138,1531332181107581010),(1139,106115556941882),(1140,11363649243757330972717),(1141,106390084249006641569333277),(1142,959370086870974621),(1143,2656538328690782707716),(1144,15237560108916392214578),(1145,15100813465),(1146,1711436586065502237),(1147,2793781),(1148,208923115102330),(1149,11806208975238510911513),(1150,999917878962200774),(1151,56219736521971975823228960),(1152,3137879),(1153,106390158035981836896362528),(1154,1126034062429560979),(1155,3137895),(1156,3383679),(1157,73753182891143744342753413),(1158,106389051217824416216391709),(1159,117110606307475),(1160,2576168112700828914875934930878544),(1161,1139534415213011092),(1162,1873533182872518688),(1163,2629933),(1164,37783433305411993916342304),(1165,1589806406750830624),(1166,309521886043776919737614073881),(1167,125907571703941),(1168,9408979022453853921461),(1169,9445872493554614640766),(1170,73752777004220180549836948),(1171,192971404951628),(1172,3911115109377417396240),(1173,4169464109700120559632),(1174,1531274456680013849),(1175,2576168112700238546999185020272672),(1176,2576168112700718175857000131002448),(1177,38387564029693199254945824),(1178,77380144799410671918325920),(1179,119310501748820),(1180,119310501748832),(1181,132506252288153),(1182,16980598910),(1183,27807692180094022819487770),(1184,111225344823623436009480237),(1185,3219755),(1186,1445687919737479204),(1187,9445872513899338105005),(1188,3219739),(1189,1531271707766587417),(1190,10478313637148908298252),(1191,139105067049173),(1192,574473094970082794893887996036),(1193,9003002020299303198868),(1194,70126110063690805182267524),(1195,3023205),(1196,3023189),(1197,59155351866309772061865675979248910372),(1198,2924885),(1199,332152148266247925844697762570082240077860),(1200,8560320698775009566884),(1201,106389051208817216625811481),(1202,1878069770600488985),(1203,208915598639163),(1204,35667296643781374339883081),(1205,1711436586065633325),(1206,1711437685778587693),(1207,454911396825079844),(1208,140200283291802),(1209,9445881522748867313884),(1210,16980025517),(1211,9445872513900344877253),(1212,1085495065693233288),(1213,5192853998051396058752934149816464),(1214,9445872508951737270445),(1215,9445872508951536042110),(1216,176475374788644),(1217,2398328960301654114336),(1218,2398342472750139310112),(1219,99139628415845147576156228),(1220,132506520494216),(1221,1715941284600332347),(1222,38388007008286936658591806),(1223,77380144799410671112683673),(1224,9335025397028340801693),(1225,16980598988),(1226,9445872510600199233693),(1227,16443154556),(1228,1126003273486311583),(1229,14093884498192760496190),(1230,8560226109437932511365),(1231,1153061709118447831),(1232,1148557009979449559),(1233,134155788001428),(1234,76473265985273360310304932),(1235,4612122914324245553177),(1236,1531292598890307652),(1237,8707908163813708046537),(1238,1126003273486295197),(1239,1139541013557887149),(1240,208915598639155),(1241,14093884496544902504542),(1242,1720444882952634419),(1243,11585127269531094761514),(1244,126033652970117782038814745),(1245,99135754527523827993837585),(1246,12618104422856315822165),(1247,169882936098924),(1248,9445872510598051635357),(1249,208915733127276),(1250,1148548761561563323),(1251,111225344855152483302383633),(1252,1387141124581662756),(1253,1139534964834582715),(1254,73752592536779443454714057),(1255,1062978720045375689),(1256,134153036538002),(1257,1253520),(1258,1013430327178879174),(1259,314474553301111532426422059033),(1260,1053968221517553861),(1261,1139548709803696325),(1262,76473819455154515420578005),(1263,14966726817),(1264,1098984424501321892),(1265,73752444949314404957462676),(1266,140750441619601),(1267,995382389537726610),(1268,846779545692635282),(1269,11400650846886532259876),(1270,1715907196317270064),(1271,37783433354935644885286960),(1272,73753035317191153861034117),(1273,3514649),(1274,14631256219),(1275,1148557009174143198),(1276,71334187369106840803901597),(1277,9445818463005819084976),(1278,1130533264211648676),(1279,103366241058969),(1280,12544240882069210308681),(1281,881516070503235678486194061348),(1282,531480287206088777),(1283,107598567364772951415431204),(1284,1603340847750488137),(1285,106389641527147773028802592),(1286,9003042556543501631629),(1287,15369470133),(1288,33852911664062715025145872),(1289,77380513734289947086135456),(1290,117110606307485),(1291,38388006855146403896139805),(1292,1612358493171130438),(1293,108203214782563846984491081),(1294,77380144848956864352264368),(1295,11400484185108184768520),(1296,106389641527147772021833753),(1297,2361403943108284235792),(1298,1612353544563384393),(1299,37783433377477285340905520),(1300,93091900210724423774674980),(1301,37783433354950490037330002),(1302,15384998937023700467765),(1303,126033911292098154231930916),(1304,1387144422915080217),(1305,1531291499445813333),(1306,12544348973408136634450),(1307,3652860692347027234834),(1308,1098981125563646109),(1309,314474552895314696800511041572),(1310,14362566808),(1311,8707908163812029923461),(1312,8301994210404001357972),(1313,4353886513342169391177),(1314,26296830053483665690984473),(1315,26598434305576367502336008),(1316,2066274054525658800136),(1317,1711437685778554909),(1318,1711436584387567645),(1319,604182447134690762501706154132),(1320,4612100397977322324021),(1321,27808540860944495961088050),(1322,140754468479149),(1323,66497856833785376866992273),(1324,14093884498194169839678),(1325,2335001),(1326,169328750534692),(1327,77380587633871627315060941),(1328,16040427691),(1329,7674638256168789745804),(1330,139100771754148),(1331,111225344855152483302449200),(1332,12618104419557713813574),(1333,12953460894),(1334,131407546106060),(1335,77380144830936419401334960),(1336,12544222867670700826653),(1337,77380661380310575825158317),(1338,9445818464105129156753),(1339,13577880060690558484528),(1340,38387305910397901178519568),(1341,8670816494188376588434),(1342,8892375604548789969060),(1343,1148550411903049915),(1344,129205234262189),(1345,129205167038621),(1346,972888031169290388),(1347,4612235508165368258642),(1348,1148555359906701527),(1349,209460723621924),(1350,4612235508163220512804),(1351,130307900014779),(1352,132503030833310),(1353,77380661380305079072645321),(1354,8117414157133615882380),(1355,1085497818029531354),(1356,3137851),(1357,140203706269883),(1358,37783433251347905049411613),(1359,77380661308244735987212448),(1360,14021056788618216669269),(1361,196821105123429),(1362,1148550409084076192),(1363,77380661308244735987097757),(1364,34156065550755547924774942),(1365,3671430612511800673968330581196845),(1366,479135186863251997572923077495887130501136),(1367,1531274456747122707),(1368,38387490386850235575287824),(1369,16980549732),(1370,1612353544563269702),(1371,1720444884832100414),(1372,4685981937218206761008),(1373,1837526928593756245),(1374,633901773896676373714362441946),(1375,1720444884227702843),(1376,15237542081323072151637),(1377,2292179711696774761222180664901661),(1378,4169459612146263785517),(1379,292182262275129503885996326937),(1380,292183169190855145392263594009),(1381,117658348617877),(1382,16108085485),(1383,14093884482798926438459),(1384,139104127590618),(1385,15938455309578213556260),(1386,1783495275789672464),(1387,4685765761137356742688),(1388,29318849481639955976855577),(1389,38388006895683750492110877),(1390,11843381705806361141307),(1391,9445872513898734067869),(1392,141304359002208),(1393,1139539913710731452),(1394,4132291374184401190925),(1395,73751153497038523432869956),(1396,1531277205727543381),(1397,13134590746069945851940),(1398,1720444884832100446),(1399,1720444884227727419),(1400,38388006895667805828874269),(1402,462831209933008321182565088547112686452765),(1403,973123633299614805941847080978),(1404,14093884494345543311407),(1405,1531276106215915605),(1406,10330573033782443761689),(1407,9335178527112722612397),(1408,11806208973589243486233),(1409,866660789736636188410354769950),(1410,1531272257522507853),(1411,56494705144215067146147939322302185500),(1412,11806353092076257083421),(1413,84628054292745778893037576),(1414,1032479775606962697807530991620),(1415,77380144799411771899715744),(1416,1139541013557977306),(1417,77380144799411771899748512),(1418,9445872513900143747292),(1419,11806353092076257083417),(1420,1531272257522401299),(1421,71334740861516989100040349),(1422,123322977864093342745927762),(1423,14610114065644726239257),(1424,15237542078024470118470),(1425,84628054328774576381829137),(1426,14020088513050473832525),(1427,11806208971939439124497),(1428,108211478959937665010163782),(1429,534964426878424274671449218044443604099101),(1430,1711436583582261277),(1431,314466089639638481471925583901),(1432,7221112285949044171841493516697672),(1433,4612082381928404574237),(1434,8892393618948306313412),(1435,32039854976014855776124937),(1436,6678500563740323643420),(1437,911158025053409143214804697118),(1438,871547570758171727247049990169),(1439,562999987106652228),(1440,2535603290470878943056946906439748),(1441,8892375604548790034605),(1442,106390084249006641569308697),(1443,37783433377478385121165392),(1444,14093884496544365551703),(1445,563017031214735396),(1446,11074216085),(1447,38388006967750141965828144),(1448,70126147119328882098208916),(1449,3911101602428839280644),(1450,1130522268021661844),(1451,77380144799408472895103136),(1452,42540427933790804335931922703894331592),(1453,76472970819351034809909448),(1454,38387564205355024460914724),(1455,1932092622411923481),(1456,71946331441728035824932923237975851012),(1457,436942167531607476239309404971996727738393),(1458,134152969429165),(1459,16174686366),(1460,1126003273486278803),(1461,72846488485888830138253452),(1462,176475576139829),(1463,2398355985198490230816),(1464,37783433377453643022049312),(1465,4612082381929344098333),(1466,26599504284289937011261459),(1467,75565907375628004613144722),(1468,4353927054534908747849),(1469,10330613578823473799193),(1470,139103590424757),(1471,14295670933),(1472,11400637341584805478450),(1473,9335137992514435276923),(1474,2810197),(1475,963825851299340313),(1476,572019281593294921),(1477,29319919509904116838572061),(1478,119989466557870309439119364),(1479,633901773896676357769161908389),(1480,22290487138878821627208974728041129763564788588589),(1481,4648863265240054480912),(1482,4132570599010565603344),(1483,1139531116745236628),(1484,107598235323386771469148165),(1485,103065095523207542798360608),(1486,4686026979260921790480),(1487,9002979499001893167261),(1488,96718751551107551981854752),(1489,6678293380009617252389),(1490,13208400242012188237897),(1491,16175145060),(1492,9224218816401206714525),(1493,106389641527148872540430368),(1494,4353886518290441494601),(1495,29319956398876568391630864),(1496,1878036782298464281),(1497,13208440776057900687433),(1498,309521886043776935682948923472),(1499,99136086568924852018290696),(1500,1724943535851765830),(1501,37783433377473435439538224),(1502,4686036006805303001136),(1503,1950089428534181924),(1504,2576175540340474259265989263163417),(1505,563017030140878933),(1506,38387564236874176417480720),(1507,8707908163812835532964),(1508,208915598811243),(1509,940872212958121492495670321182),(1510,38387305887873854989656080),(1511,1126002723327811732),(1512,65289410742128095838478472),(1513,1153061708782837975),(1514,1788098380615294980),(1515,93089354384378772953628676),(1516,26598766346961997491544072),(1517,132504641372318),(1518,32040113316027771239383056),(1519,14611532742964030554209),(1520,208915598630941),(1521,1139514072368586907),(1522,12618104422856248696905),(1523,106390084249006641368006681),(1524,106390084249006641368277017),(1525,14130642845363660587033),(1526,572025879736918052),(1527,140750441807905),(1528,38085074455495893823619102),(1529,11806353092075854364697),(1530,208915598762029),(1531,130868286247335934663196676),(1532,140202833862800),(1533,9408924975959790854320),(1534,1724947382934110261),(1535,8892253984817319018653),(1536,76473782561672964064379037),(1537,9335115478367811158212),(1538,752701397534941437366261555216),(1539,93091014604860055059939344),(1540,13208400238713250390063),(1541,980554900165229994935591510048),(1542,972864940955304072),(1543,14020912673431214293045),(1544,106390158035981287140098077),(1546,881516070650823149021779632196),(1547,208915598762085),(1548,1153061708044705996),(1549,139104396091610),(1550,14093884494345342271571),(1551,15369281682),(1552,11806208975238309609497),(1553,37783433305411993647718429),(1554,12544348967910376710169),(1555,1391681010508955733),(1556,140754602959067),(1557,84628054328774576381829125),(1558,8560194582591138570249),(1559,1139514621721305151),(1561,1044945626281050265),(1562,1612353545368879205),(1563,117112149811348),(1564,1715941284936294501),(1565,37783433305411993647423513),(1566,17047609581),(1567,9445881521096176828560),(1568,1204368),(1569,14610226662232278917138),(1570,572025879736918108),(1571,9445818460806795624557),(1572,1603343596999450660),(1573,4612194980716524265542),(1574,140750441808029),(1575,12581210934708896718933),(1576,37783433282890696774557732),(1577,106115489988765),(1578,106115422879901),(1579,117110941851805),(1580,37782510954693660796002329),(1581,15237560108916593541170),(1582,1148549309169762458),(1583,99516070887496),(1584,5152358512554269436051270160318637),(1585,139100771754138),(1586,4612235505966143651869),(1587,1098981125563588756),(1589,4612172460519364141138),(1590,12618126954048994869335),(1591,1044961019443609733),(1592,1031438677367636101),(1593,1720444884831707183),(1595,1711437685778685997),(1596,1044961021926809733),(1597,1126031314254258330),(1598,95118293090445),(1599,1098999269653250195),(1600,9003033546046249140372),(1601,4685765761137155244057),(1602,1044931882184147077),(1603,127554959843461),(1604,1126034063302156498),(1605,553999934677508166),(1606,37783101313559911037378585),(1607,9335178527112722604205),(1608,4612172462718991376457),(1609,64382863798220936614838405),(1610,1053963823135424669),(1611,76473561187226685007274148),(1612,134152566505618),(1613,38387564029691549786218546),(1614,1387164214527172653),(1615,11806208971939237855249),(1616,508962286787248173),(1617,2924887),(1618,140754603188446),(1619,37783433354948290946965533),(1621,15237542081323072151622),(1622,1878048879074115609),(1624,945889557857517473087800000574),(1625,107598235323386772274618404),(1626,14611532742964030513249),(1627,66497819940297229112336524),(1628,75566645439072129210867885),(1629,12544200349672429690953),(1630,9003002016999425605779),(1631,628950013739467289273566757052),(1632,71335257302781114094747788),(1633,1044931881580241029),(1634,1044941227429077125),(1635,1603343596529295405),(1636,9445872506201146138781),(1638,6247232241459760980181333810847760),(1639,1761424),(1640,1062977070777933957),(1641,2892085),(1642,117108525670532),(1643,14295474325),(1644,9003074083391570256068),(1645,12544240882069076066377),(1646,1761412),(1647,945889557857612062424340037719),(1648,76473007546184552854880396),(1649,14130777951703012884522),(1650,14429593737),(1651,128657961754837),(1652,169882935984220),(1653,77380587633871627247648941),(1654,192966572523524),(1655,15200585546629831491620),(1656,134152566505605),(1657,134152566546565),(1658,72846340934452039239540872),(1659,102814874558596),(1660,139104127500461),(1661,1387144423317872665),(1662,9445872506202085826686),(1663,130307900006554),(1664,4612235505416387764253),(1665,940872817863802708718784856080),(1666,77380587633871627650687164),(1667,120409141239965),(1668,4612140932571247058989),(1669,73753367385609378811625636),(1670,2535603289261842402443279603408941),(1671,70428120319816607775465673),(1672,8707709976289488380037),(1673,1148550411903025345),(1674,37782658542155948097970221),(1675,77380661380311127393173680),(1676,77380661380310577234706608),(1677,1788098380615295021),(1678,4888645091397863576852611242066068),(1679,9445818464106941358256),(1680,77380587606839580968591486),(1681,38387564223371075794632740),(1682,76473561133178541206511773),(1683,14020912673430140551221),(1684,1878069770264707125),(1685,141295700803680),(1686,208915598860396),(1687,9445872513900344877244),(1688,19647110842791150504615961),(1689,302093036513242584691908190244),(1690,2080887),(1691,38387896309802046832754738),(1692,15348127965223808598041),(1693,138554573095021),(1694,145687572529156),(1695,14056905430107817402404),(1696,1253508),(1697,76473782561653171714105501),(1698,314474552636884617939814580269),(1699,7707625161601091245357957453815838),(1700,1950091078002974756),(1701,103366241132692),(1702,8707709976289488314501),(1703,63477735956564657585717054817606221854),(1705,9445872506202488266909),(1706,314470623997103931145794977836),(1707,16980025388),(1708,1031443075414147225),(1709,208922041376893),(1711,139100368904345),(1712,869298093987963033),(1713,1711436586065731629),(1714,1711436585461456925),(1715,1711436585461579853),(1716,115757783503393434053812249),(1717,309519165997558260570410696731),(1718,103367511432038939215151177),(1719,38388006967750141697073197),(1720,76473782561670216291934381),(1721,11806488200064876871712),(1722,66497856896817626956333100),(1723,121504357056540),(1724,29319587364912053772124185),(1725,12544240882069076066309),(1728,9445872510600534786221),(1729,9335052420825262547101),(1730,73752924564660321741152404),(1731,1044961019443749000),(1732,9003002018649834406021),(1733,1153060607123480733),(1734,10330613577174810533913),(1735,1031445275377049801),(1736,972894631258988677),(1737,8449622213886928822429),(1738,940872212958121492494395097104),(1739,762587991116830916283872821264),(1740,67402226679026490905657376),(1741,881445952695004046505510469641),(1742,12544240880419607224345),(1743,96718234970215894076465177),(1744,1126017567204794520),(1745,11400542747849615024153),(1746,1711436585864405093),(1747,999917878962176200),(1748,1153061709118365840),(1749,972888033719427172),(1750,13023815695588877860917),(1751,9408979025752724644060),(1752,604185469781303717547316846740),(1753,1148552060566388923),(1754,1139539363686490316),(1755,9408852904619306303572),(1756,972895180746334308),(1757,810733705035423876),(1758,77078356066362034874646680),(1759,309517654655852325396332036132),(1760,9445872513899673854140),(1761,972894631258988690),(1762,1148550412171428044),(1763,9408979020804788035797),(1764,14429888677),(1765,106389641527145573804253216),(1766,77379554490086765215948960),(1767,1139548157228851354),(1769,3925407571192712095129380951661937186568405022),(1770,38387564029691549584826393),(1771,172884213875393633416225834921037977075737),(1772,436943663156511460785244671573869233274917),(1773,1032479774832158903319765819396),(1774,1753207),(1775,1148547112965415122),(1776,10330428909796664221713),(1777,140203907703006),(1778,982954920148498326020415594521),(1779,76775054641742657115570229),(1782,954848893111279748),(1784,29017724957496353558347792),(1785,134154848477332)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1453876,get4 s1453876 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1453876 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2f6c3a980d1111d 0x2e4432585931662 0x1d4435a880d18e6 0x215c42889090f4a) (w 0x21d42dd896d1096 0x2274336828510ee 0x221c1e6857f0a52 0x15142fd88691136)) (q (w 0x33400345458032 0x6e44bc8bdb007a 0x9e4443857f0a8a 0x21a444d828510ee) (w 0xb3213cc0191132 0x170c32881f3053a 0xc042ab85591686 0x1ad408b840101de))) (q (q (w 0x128442b88510ea2 0x294435815f11ea 0x9f42bd82e3087a 0x151633081c10502) (w 0x223c224801719b9 0x128442886b5125a 0x15ec052886b11ea 0x164e0e086610502)) (q (w 0x226c13c8545110e 0x17ec44e866d10d2 0x9e600c828510ee 0x22622e1c2d71265) (w 0x1ddc0d181c116ba 0x21ac0af85c31076 0x8fc34886b7014a 0xa1443b897510ea)))) (q (q (q (w 0x21ac0af85c28ea7 0x7043bb827d0586 0x1d4e1fa87528eef 0x22640af8873140d) (w 0xb0c0d181c110d6 0x1d4c13f8281028a 0x21d432e8691047e 0x1d4e142887712ea)) (q (w 0x14a40d3872d19dd 0x1f0c2fc86c690d3 0xf8c0fe8705102e 0xff424f848d0c8e) (w 0x7f618388690802 0x45424680f51175 0x17e42de82030236 0x23143638a090a8e))) (q (q (w 0x1f5c3e988cf0ea2 0x21a429481fd0f9a 0x5456941fd860e 0x5602581af0056) (w 0xfd441d852903fa 0x57c183843d0d6e 0xb0c155886b10f2 0x1e3c35c8899028a)) (q (w 0x1d4c44d86e51706 0x21d432e86910bf6 0xa1443b827912ea 0x2e8c55541458032) (w 0x22642d885711a46 0x19743488777047e 0x21dc4ba8875047e 0x6413c889b050a))))) (q (q (q (q (w 0xdbc224833c835f 0xf342bf803d002e 0x171430240178046 0x37b20fec6310c66) (w 0xb0c1fa80d5002e 0x5e32e86e50d72 0xa041f1c1cf03f9 0xf342bf86b7002e)) (q (w 0x6bc00bc65d0dca 0x21dc13c8145110e 0x5162fd8019050a 0x326a0d7c4bf0269) (w 0x235c47a427984ba 0x1b1e0af887e8a8f 0x1d4e46a8bc91619 0x1d4a39fc73f01bd))) (q (q (w 0x294424e89b90612 0x1a341c04777887a 0x21a625784bf112e 0x26a4439c0131049) (w 0x21443c286b504de 0x21fe245869710ae 0x1dc444bc3bb0c2d 0x2f245a788530aea)) (q (w 0x1f2c43f8bcd0b46 0x17cc3368ad50e0e 0x168e16d82d91bae 0x1d4c39e800d01b5) (w 0x5a417a879d0f3e 0xb6c16c8dd70b46 0xec46f88aec8b47 0x34a434c843110ba)))) (q (q (q (w 0xddc24e85b314a2 0xb642f9866d0b46 0x21fc546437785b6 0x97c13743b18916) (w 0x14b42c5878503d6 0x2f2c3dd884b10ae 0x90c3938943047e 0x138c57641eb9092)) (q (w 0x212c52889090862 0x21240f589c3093a 0x2b5438387f90762 0xb6416d83770486) (w 0xdde2f9866d05ae 0x122c11d815903d5 0x21a409741eb964a 0x90c3aa41038206))) (q (q (w 0xbb417785f7027a 0x24243d286c114b2 0x4be336884b10ae 0x1d522d1c159163d) (w 0x1cfc47a413d827a 0x6c40da469982be 0x25b460b825f04c2 0x214413782751386)) (q (w 0x1f2e3eb86b50f0a 0x30842fc816914f1 0x1e945f28c730d82 0x212c42b87d91212) (w 0x21fe260899490d3 0x24ce25e85e10d61 0x2eca1dfc7c9077d 0x2d8a4cacab7120e)))))) (q (q (q (q (q (w 0x30e44e149a98be6 0x10bc5004a078b5a 0x90c11d8ccc9403 0x1e943c282ed05de) (w 0xc3424f83fe951b 0x90c11d81571252 0x22dc3cf82ed05de 0x18fc33a867704de)) (q (w 0x1f5c4328ab70c82 0x5641c24157951a 0xbb40f582ee870b 0x21743d288d51a52) (w 0x19b42f98ab710ca 0xc1c2bb8c1483d7 0x216446f4a8d887a 0x19b40f58ab710b3))) (q (q (w 0x215c3c28a3083d7 0xbba555c96d035a 0x24243cf8c73070a 0x1ef468d877b116e) (w 0x2b4e3368bf50f76 0x23322c7c58f0a69 0xc046b448cd82be 0x5a45e24af38d82)) (q (w 0x2c3617786c102b2 0x1a4e24e85b90d25 0x2c7e031809f0269 0x19dc583c63f160d) (w 0x31c45646778cea 0x19b454349ff93fe 0x31c0784b258942 0x221c5038db89663)))) (q (q (q (w 0x21ac592842b085e 0x223c1ef89ff0552 0x21dc43388790196 0x242455b4b2585ae) (w 0x19b447a8b439096 0x21ac59c8876969f 0x2ce463b88749673 0x31da097c867025e)) (q (w 0xbb24f6c23f13da 0x24243d286c10c16 0x4ba305c84b10ae 0x17ec2808b25169e) (w 0x192c5b2412f828a 0x8fc07788750e9e 0x1e943a882f5022e 0x57c25088f510ae))) (q (q (w 0x21d44498d4a964b 0x22625a7c86b0552 0x21ac1548a07141e 0x51443b8879164a) (w 0x6ba592c2d70cda 0x2c9409741af80c2 0x5dc0d78380964b 0xa5c5b481ef000e)) (q (w 0x1b1c5a741af9a0e 0xafc052827a83df 0x21ac5b1c1b916bb 0x1b1c4f6887710ea) (w 0x4be0a2812f164a 0x2c960b4824305e5 0x2bee57e8afb1251 0x134c0a983ab0a45))))) (q (q (q (q (w 0x2bb417a861708aa 0x24243d28771110e 0x212c42b88530aea 0x8fc63b85b51ade) (w 0x15925c1c5f30cda 0x1e145c8c26f0c8a 0x17cc4258857119e 0x341c58f83809747)) (q (w 0x120c0c182ad1506 0x19b447a882b10d6 0x221c22a8d588307 0x21d40c18ba30aea) (w 0xcf450388991706 0x21e40a285fb0196 0xddc4334b1f85ae 0x5142fd8501163e))) (q (q (w 0x4bc35b82e30dde 0x1bbe3368b4286ef 0x1bbc0c1827910f1 0x27b443a812f0bf6) (w 0x7ac433814506ee 0x226c0a28377025e 0x7ae0af80de825f 0x22721bbc38d1739)) (q (w 0x30bc45546ef825e 0x18fc1bb4b1f8cba 0x120c647887486ef 0x16842c5877a9687) (w 0x24a444c852d180e 0xfec241848d15fe 0x444124b83871a 0x1d4413a826f022a)))) (q (q (q (w 0xddc5c14ba38f0a 0x3bc0f08ba30fae 0x21d41578299052e 0xb6c16c82f5047e) (w 0x17cc16b88790d0a 0x21cc137437795aa 0x6ac1044b8384ea 0x323c44c4bb38b4a)) (q (w 0x20945d9830f10ea 0x1dec3c088f10eda 0x44c494852d1706 0xfec1fe8483091a) (w 0x462089c685071a 0x3f400881ab1686 0x137c44c8261104a 0x2bb413a8c0704de))) (q (q (w 0x1f5c48487850ea2 0x21e434281130f9a 0x44e393894907be 0x19045ce849f14a5) (w 0x5141bb82e90226 0xf7c16d82d905ae 0x11ec3b1411395aa 0x264086806d13ce)) (q (w 0xa6447982870192 0x2cc208cc685055e 0x11408c887506ba 0x223c215842f110e) (w 0xa1e08880cb067a 0x44c121816305e9 0x223c0a285fb050e 0x21e458f88770196))))))) (q (q (q (q (q (q (w 0x2b40ef411385ae 0x1154022811906e6 0x2e442b7883b110e 0x233c45882750346) (w 0x444089879b0f3a 0x5142fd86b705c6 0x1bbc58f887707ea 0x21e42f980cb067a)) (q (w 0x27c0d740ad85ae 0x196456886b28227 0x44c43a835d1132 0x13046e782b1020e) (w 0x2c7c43b80ad10d6 0x17ec43388790d0a 0x9ba056c2d70dde 0x1964264410784c2))) (q (q (w 0x21d41bc88768227 0x9bc3208ab68233 0x1e6c3ce89091162 0xa1e43a81639142) (w 0xdde15582af10ee 0xe021bcc65d1155 0x177425e84ad1972 0x180c0ab889915fe)) (q (w 0xde443b816310ea 0x17ec34286b706ee 0x1bbc0568867028a 0x1f9c04f8a5682af) (w 0x7e1d1801e86ef 0x9aa1bcc2b31a95 0xa144d3426b8cb2 0x12d625a8d248993)))) (q (q (q (w 0x28923bcc67f0ef1 0x196464b48ab8cd2 0x220e021888293cf 0x872512c66917c9) (w 0xb146a1421d855e 0x1bc633086f094af 0xd7a502c6691409 0x197c25b435f806a)) (q (w 0x2cbe16b8b2e896f 0x2702598c26116e9 0x1b9435c49c1858a 0x40e15681028d73) (w 0x25a21eac66907a9 0x19a45d649698ae6 0x1b1633286c49687 0x2de25bac2ab17c5))) (q (q (w 0x196c5ac4b798cd2 0x2e460458d3296b3 0x278a5d6c6651a6d 0xc2c00a49e38cc6) (w 0x6be15681ae802b 0x12d2185c66d0ced 0x10b453844b58cb2 0x19de1428d30885b)) (q (w 0x2eb24b4c66912d1 0x74c1f14a718cea 0x2eb611b8d4687c7 0xbbc176807b0279) (w 0x25d413c887680f7 0xbb411f887910ea 0x1bbc0ab8145015a 0x2bbc43c413d8c0e))))) (q (q (q (q (w 0x55c09e879b1212 0x2a6409c413d8c0e 0x1ec33c825d0d86 0xddc14341578eaa) (w 0x357c26082b110ee 0x17ec0a2868510d6 0x4f430380ad0dde 0x2ce443a427990ce)) (q (w 0x514176823f050f 0x4f44338607015a 0xbbc0ab887886ef 0x140417682430476) (w 0xddc13c813d0bf6 0x2b60a28607015a 0x55e4358d5f10ed 0x21e21bbc6070dde))) (q (q (w 0x22c41bb814511be 0x4f413c80ad0f3a 0x16bc13440ad90ce 0xf84237413d861a) (w 0x2b633280ac84d3 0x9e630386650ddd 0x341c0898ae30701 0x11be34284c106ef)) (q (w 0x21ea2d7c4eb1b05 0x2dd463146ef892a 0x21ee16b88790eab 0x25d443a823f1199) (w 0x2b4218827910f6 0x2a661618388919b 0x33c4e84aef8cba 0x197455f88790556)))) (q (q (q (w 0xbcc447879b1212 0x21d411f8145119a 0x21ac0af887b12ea 0x1994056827915de) (w 0x233624a8b9a85e7 0x21da59cc59b0a69 0xbcc0568b75850a 0x2ece0f580ac9737)) (q (w 0x286444c810515fd 0x2a0421e84310672 0x2eca082c2af0d0a 0x17ec08288af0e76) (w 0x207c14b81e10f5a 0xabc14c80ef1746 0x9e4342823f10ea 0x2b4179887702be))) (q (q (w 0x4165cd824315aa 0x12345ce8bc51a9d 0x2ecc08b8431093e 0x301c3c189f30e1e) (w 0x219408286591132 0xabc14c80ef1746 0x2b5438388750ff2 0x21dc17a8243047e)) (q (w 0x1a1417985fb0a02 0x57c5cd8ba104f2 0x21da082c2db015a 0xbcc08288af8116) (w 0x2e6c056815f05de 0x46c24680fc820b 0x1d1456a8049022a 0xb6c083815f1a36)))))) (q (q (q (q (q (w 0x17c42d0873481fb 0x1c1457f87c31132 0x44241849f091a 0x7840778115022e) (w 0x21d415782970532 0x9e4342828901fa 0x9d43a587a502be 0x97c3228641020e)) (q (w 0x4143ce88b104de 0xbcc43b80ad1736 0x22c41378641156e 0x4143cd879d1212) (w 0x4161798b9b10ee 0x127e00389af1a99 0x8fc43a81af1502 0x341c3428b69046a))) (q (q (w 0x92c24f47058562 0x2da43f381af1502 0x127e1588d070d0a 0x6b42d888db1461) (w 0x2264382849f10ea 0xac414b846f03c2 0x2b42fd887710d6 0x41413c868505e6)) (q (w 0x1374082c2f3115e 0x127e179887684f3 0x11ac1c285f10001 0xa3457c86c10d86) (w 0x5643c68909136e 0x375412e877b02be 0x21e467d8c830cf2 0x22c13c8105015a)))) (q (q (q (w 0x1e2c44c4001893e 0x317c2178c64815b 0x9e6000810587be 0x227433680cb111e) (w 0x27fa24fc867163e 0x127c26ec86b0552 0xb5c43c887710ce 0x223c08284dc893f)) (q (w 0x21dc33680010196 0xaac35c410590ce 0x17ec082889d0cba 0x41643b80011136) (w 0x2b213cc27910cd 0x9e462f82870112 0x19e443388770002 0x1ca444e810510f2))) (q (q (w 0x2cac39340ad90ce 0x5141768787046e 0xe4c2d4870884f3 0x202c60a8c7307f2) (w 0x1e6c3ce8909117e 0x19e443384e104f2 0xc1c19b842f07be 0x240451242799132)) (q (w 0x1e3c41d82790d86 0x1adc1fa888f18be 0x219c000889b0bf6 0x464065865d0cf2) (w 0x41443c80ad02ae 0x2b64338877093e 0x2b2082c4af0701 0x199450340ad8cca))))) (q (q (q (q (w 0x219c057888a8233 0x22e2056c267015a 0x12e43728c1b10b6 0x21444e14157972e) (w 0x2cc0194279916e 0x212c46788aa8067 0xa1e5dc86c08167 0x1a3434789d90811)) (q (w 0x1eec1df449f8ca6 0x169c3d783551376 0x1f419b8b3f0b72 0x223c2b9830710e2) (w 0x10ac22a844b110e 0x1adc17180410a02 0x21dc44580010116 0x219c44c866d015a))) (q (q (w 0x2cc459f81b4877f 0x25bc21781b10352 0x22406585a7111e 0x64443830710e2) (w 0x2b443b88990116 0xefc3c488670cda 0x1adc17188670082 0x226c05688770116)) (q (w 0x1f21dfc88b0002 0x2c6469e444b8116 0x6a43d787cd06b2 0x10bc19b844b0362) (w 0xc1c065888f12de 0xb8c02088871076 0x222c43b808b0d6e 0x226449d8867015a)))) (q (q (q (w 0x219c02083bf113a 0x21dc04586b705c6 0x222c000889b015a 0x112e6da86b0877f) (w 0x9d226ec6bd0ac5 0x21dc04580190ef6 0xcdc0b8888b015a 0x219c065888f085e)) (q (w 0x2b443b888b0116 0x69445d4171910e 0x122c43a8bf50356 0x270c34b81830726) (w 0x1f43bd884b020e 0x21e4065888f085e 0x221c336801905ae 0xb8c020888b02e2))) (q (q (w 0x2b443b808b0d6e 0x31cc03d407d90ce 0x1f6448487a5144a 0x1e7203dc84b10ae) (w 0x1ef417688250e6e 0x22c0d58bf50402 0x29c412e88788be3 0x17c443a85c10306)) (q (w 0x122c24e807b1386 0xf7c2178a17150e 0xefc29b80190a02 0x40b888870cda) (w 0x1adc17180411116 0x219c05688770116 0x60e433872900fa 0xc040d58b310df9)))))))) (q (q (q (q (q (q (q (w 0x122c2ab85c10f7a 0x270c34b859f0726 0x64000842f00f6 0x68c33685370116) (w 0x15ec296807d0e52 0xb8c43380410a02 0xefc000889b0d6e 0x2a740b8819d110e)) (q (w 0x6433681830c8a 0x2b443b888b0116 0xec1908cf480f7 0xefc03d8d410af2) (w 0x10444580011136 0x21dc04586b705c6 0x1d5a01dc867015a 0x173c45e857b0f62))) (q (q (w 0xb8c43380410dca 0x2b443b808b0d6e 0xefc44580011136 0xffa03dc03b113a) (w 0x148c24184d3183a 0xc042f688f3131e 0x15e41e685530c52 0x2424470807b08aa)) (q (w 0x6413a877b0f06 0x1b942e788bd0cb2 0x1adc17188670082 0x226c05688770116) (w 0x22741df888b0002 0x68c12d40198076 0xefc01d889d0032 0x10444580011136)))) (q (q (q (w 0x22c35b82e310ce 0x1a00cc0ad10ee 0x2304003403b804a 0x6422888f3018e) (w 0x22c35b82e30082 0x6643380ad10ee 0x226a020ca5d10f1 0xfac60d407b8232)) (q (w 0x12e43728b591172 0x2b63728b1480fb 0x35c20b8c685191d 0x265444741838d0a) (w 0x28e0518832833b 0x28ea1dfc5331a15 0x11943df43ff8b76 0x191c6df877f0b4e))) (q (q (w 0x28c44128b8088ab 0x176458d44658116 0x16e422a45f1878e 0x118c1f2841a88ab) (w 0x1a3e26c8bc08b73 0x1af633684d91845 0x2852382cc3713c5 0x362466a47098552)) (q (w 0x1d1625d89250e6b 0xbba054cd890151 0x1e1e142815f1302 0x1a3a3c4c7e90e89) (w 0x27aa347c2850116 0x19dc518846508aa 0xac016824715aa 0xb6416d866d050a))))) (q (q (q (q (w 0x15cc29483ff0232 0x270c69f8dbe88ab 0x2eea3c5c5ad0aee 0x29123d8c243076e) (w 0x1fa61428ad5104a 0x1f6446784dd0835 0x39452387390c8e 0x13845eb48338116)) (q (w 0x1e1436086c30bee 0x270c42588571212 0xa1404585ad0f62 0x9840da44e18cda) (w 0x9bc4e18c1717c2 0x1e742fbc8b111aa 0x6b4142815f05de 0x291a3d8c1a90362))) (q (q (w 0xa145e68825005a 0xb4419483b8f7a 0x14a419b85730fd2 0x18ca42dc437050a) (w 0x10cc12348af8bb2 0x6c40d685f69183 0xb412345f78352 0x1cec17a80db11b7)) (q (w 0x2f5a479c5f70f3a 0x240614282db05b2 0x1e2616b878910f1 0xf5239ac7350819) (w 0x20d425b43d5886e 0x2db2492c3e913aa 0x57c56b493b850a 0x14b42b1496f850a)))) (q (q (q (w 0x30ac18a83569303 0x201c3ff87130f66 0x1ea401683b50a1a 0x230218ac7bd1252) (w 0x23544018bf317ea 0x219442e88630f4a 0x154e2e8855286af 0x2d222e8c73f1495)) (q (w 0x2e2418a85f906ae 0x24642438497066e 0xc56336816d09b2 0x7121abc49f1249) (w 0xa0c25f8063196e 0x6bc683864b0702 0xaa447641c5855a 0x21ac44981c48507))) (q (q (w 0x2a0c43a41c590ea 0x3a45a741c5838a 0x3a633683070112 0x212c46784dd1955) (w 0x198c5b2887512da 0x10dc19b80e91116 0x15cc29486650032 0x22434c8b4e893f)) (q (w 0x19b400c8145087a 0x2ec4f144dd8cca 0x1374445820f0886 0x221c24f888f19ba) (w 0x3a444e473f913a 0x21d4059896c81d3 0x3a4445866316ca 0x2ce44e8887111e)))))) (q (q (q (q (q (w 0x1994044814503dd 0x2dfc4f140e98032 0x3a4445820f0886 0x221c39f80b3082a) (w 0x2cfc3e541ef913a 0xa1418383df07fa 0xac42d473f886e 0x10dc142815f1066)) (q (w 0x1ece19b85730a52 0x29e00380a7196d 0xe045ff80630376 0xab425d8a831a0e) (w 0x226c3d9886b0f97 0x1cfc445808b140e 0x223c00c8aab10ea 0xffe0d683fe8f67))) (q (q (w 0x33da3d8c7b10f0d 0x18c5ff81310376 0x341c1c04833855a 0x20cc42dc2ad1506) (w 0x23065ff885a9067 0xffc43a81771065 0x14a42b98a071136 0x1ec443584bb0116)) (q (w 0x223c39f888b0f66 0x6c4270473f8032 0x1cfc44344e18f16 0x1cfe0f78877113a) (w 0x20cc5e681531645 0x127443585a70e76 0x21c44dc8b3f0906 0x10f41838a51142e)))) (q (q (q (w 0x2aac43a82850cda 0x2264503889b0032 0x11543be45a78116 0x57c479815f050a) (w 0x2aac16c82db050a 0x216a22ac08b140e 0x33c22a886b1b86 0x221c2d3888b0886)) (q (w 0x2aac43a873f0a02 0x227444c81ef10ee 0x54c61044558032 0x26e4241879d1066) (w 0xa1421e830714a2 0x169c3e5888a8b4f 0x281c1ff889b10ea 0x21ac04585290ae6))) (q (q (w 0x21dc22a80190f62 0x226444e888703de 0x1156332814483df 0xa1a2d3ccad0f39) (w 0x22419b82470bfa 0x5a4000866d0ae6 0x169c58082ef05da 0xb5c35b888f016e)) (q (w 0x22744438019060e 0x2bf4271428788aa 0x1a4c60b87010fe6 0x242446a873d14b2) (w 0x643cd879d0f3e 0x241c60445a78cda 0x15cc044824718e6 0x5a4000866d0a52))))) (q (q (q (q (w 0x169c58082ef05da 0x10f41838b3f05ae 0x115444e88870032 0x2263328287082a) (w 0x6e4143cb7f0501 0x27422fec6630b4f 0x82a349c663121e 0x2144140880d0346)) (q (w 0xb342dd896d0172 0x221c17185fd10ea 0x1cfe3498663113a 0x222c00c828510ee) (w 0x14040f788790112 0x2ec66e477d9132 0x1f2e33187b39be6 0x21e4044873f1115))) (q (q (w 0x1cfe44c850103de 0x8ac1138ce30d81 0x5a4270822b848e 0x2aac6b98b0105da) (w 0x1cfc43b893b04ba 0x6435b888f016e 0xb5c44c866d110e 0x1df444e81ef10f2)) (q (w 0x1cfe5fb885689c3 0x1e2c11d89c30362 0xbb40b4822b0b5a 0x9745558d731602) (w 0xb5c336808b1276 0x222c3e584e08f17 0x1e2c43b85010112 0x22640f788790efa)))) (q (q (q (w 0x22600c8887113a 0x13140318d91014d 0x2aac43a80a790b6 0x17ec43588771116) (w 0x2dc22e86bd093e 0x226406a86b7111e 0x22444a843f113a 0xa020f7c019110e)) (q (w 0x138605d849f8cc6 0x337443b888b037e 0x1df600c828508aa 0x222a05dc0bb0501) (w 0x33740df84dd09c2 0x21c0dd8c9289bb 0x4d400380ff032e 0x131466b80cf0266))) (q (q (w 0x21ac156885b00c6 0x379c55588750ba2 0x1df426e88770116 0x35435b82e303de) (w 0x10fc0b68899113a 0x644438089112a 0x2cc347887683df 0x226444e8019111e)) (q (w 0x2ce0f78089112a 0x6426480e910ed 0x2ec46f28cb481d3 0x21dc610879d11aa) (w 0x21ac074888b0e12 0x7bc059877d15e2 0x227444c866d110e 0x64044889502da))))))) (q (q (q (q (q (q (w 0x222c05c87048167 0x1a3c1a0886b10ee 0x223c05b845d0d7a 0x225421f80d50d6e) (w 0xb5c00c88870112 0x3a644e80b310f2 0x19b400c845511b1 0x198c05c8df283df)) (q (w 0x1e2c578887710d6 0x3a40f7888b0efa 0x64059887905ae 0x225444e8899110e) (w 0xf8454340898112 0xcec1ab40b38916 0x20d2074c4430cbe 0x3a467383418d1a))) (q (q (w 0x16ac3e140e987d2 0x40c63e43578b7e 0x1efa081c2ad026a 0x270c4158bf50726) (w 0x13860e0828689bb 0x1c16445868d8cc2 0x64142845510ee 0x151444e478b8112)) (q (w 0x20942968b808a8b 0xb456a89291a36 0x20d616c82db0056 0xc264dc83091bb5) (w 0x24a468d88e317e9 0x3940b485a310e3 0x19b441a83090e76 0x127424582d905b6)))) (q (q (q (w 0xab4460483594a2 0x20d4460c875037a 0x3194435854510ee 0x227433683df025e) (w 0x6421b82d710f2 0x1a363468088906b 0x57c015802d0fd1 0x1e7c64f87e891db)) (q (w 0x3945ec873d0356 0x23ce21b815f11da 0x22dc1f2885109b9 0x694297826d08ca) (w 0x2c82136c8250cda 0x240437e877b07ce 0xac0168ad504da 0x9b64798337086e))) (q (q (w 0x1372232c71301c5 0x1f8c42b882b0b72 0x1f8e21b846489bb 0x28c4480c1ab1201) (w 0x13743c287e302d2 0xcdc21b88f304da 0x1ce43238b2084db 0x57c47680e5148e)) (q (w 0x4ca3f1c337086e 0x18c11181af0526 0xab442d8cd70bbe 0x6f43f1886b0976) (w 0xc5444a826d10ea 0x20d4445868d10ee 0xb6416d8537113a 0x1adc05b82d710f2))))) (q (q (q (q (w 0x221c00c888f086e 0x620d7c78b0112 0x28e2111c66d0d32 0x2b52136c6610382) (w 0xa4e16c82db10e2 0x1cec149802d1615 0x294424e848b0612 0x9b443b88c1087a)) (q (w 0x10f444d822310d6 0x21e43be80190002 0x2ec66e422385ae 0xd5a05dc65f0382) (w 0x1cfc4e1882b090e 0xb6c015802d0e0e 0x5b4232402b85b2 0x2eb4386883a8527))) (q (q (w 0x20ac5fa8393090e 0xac14988571386 0xae21f816d05b6 0x21d442d8cd71b09) (w 0x21dc2e8886b0056 0x22540b6843f0176 0x222c107865f01d2 0x6bc20a877d0446)) (q (w 0x221c00c82d710f2 0x29f2015c089113a 0x17040de858515e6 0x21a44e18ad310ea) (w 0x21dc528848b093a 0x115409785450af6 0x14dc44e866d0002 0x1c140d7c019086e)))) (q (q (q (w 0xac44786b7016e 0x37a111c089110e 0xc563cf82938e7a 0x1196142815f1842) (w 0x5a411b8d971461 0x1e1461082ed02b2 0xa1423284dd0f4a 0x128c6aa44658d1e)) (q (w 0x1b0455b89c317c2 0x1e7448488d51a52 0x19b40af8c210f36 0x17e444644dd850a) (w 0x2adc4e1882b09be 0x242446a8a590d82 0x1516336879b0f3a 0x174655b8c73048d))) (q (q (w 0x1efc2c385850ad9 0x270c41583930b72 0x218446a87b70eb6 0x5a42e8885d10c6) (w 0x151461082ed02b2 0xa14347846509ba 0x19b40d7822310ee 0x2dc0158537113a)) (q (w 0xcdc00c84370d6e 0x6be44788870112 0x1154111cb7f1115 0x1194363822288cb) (w 0xa04052886b0032 0x22401586610382 0x8dc6f84223913a 0xbb452c815902d2)))))) (q (q (q (q (q (w 0xc243ce885d1842 0x7bc528848b093a 0x64142808b087a 0x21e407488948613) (w 0x6bc015896f15e2 0x21dc00c82850112 0x1ef2232c89d0446 0x2fd46158393171a)) (q (w 0x235439e89c31056 0x2f043ce879f09ae 0x3a444a816d162e 0x222c00c82850116) (w 0x105411188770612 0x221c44e802b035e 0x110c3a243938112 0x135e49d8b17112a))) (q (q (w 0x137632f8019050a 0x3a41c9843f1129 0x119443584dd10f2 0x221c184888b041e) (w 0x2240d784150056 0x227411188770032 0x5640b48b948613 0x217461082ed0d82)) (q (w 0x29f418089b90f3a 0x19b4000812f0af6 0x4be0de82850116 0xca446a8d5b149d) (w 0x33c58b80070f3a 0x3540748cd7112a 0x21ac32f8285035e 0x21d4097888b08ca)))) (q (q (q (w 0xac11188770612 0x64443889d0112 0xe4c26b88788727 0x83c32f846510d6) (w 0xc2443a812f1116 0x10541118877050a 0x221c00c802b035e 0x2632015c89d0112)) (q (w 0x1c1c3f9835709c6 0x5640b482370e56 0x19b446c82ef05da 0x4be50f82748113) (w 0x19da0d7c8c904e9 0x2b3a111c23f035a 0x2424658430997d6 0x222a1c9c79b0fb2))) (q (q (w 0x1ae444d82f30d26 0xac32e82ab08cb 0x1f5c3d288fa89af 0x1ae4161886b1402) (w 0x222c00081451136 0x6444786b7016e 0xac32e8899110e 0x137626b887905ae)) (q (w 0x221c33c819d1131 0x135c43c889b05ae 0xcbc1e383e2833b 0x30dc1408411037e) (w 0x1b9425c865d16fe 0xac35b84dd033a 0x10dc19b8420833b 0x2b3c43187b709b2))))) (q (q (q (q (w 0x222c34982ab10f2 0xac0ce889502ba 0x6444786b7016e 0x874225419d910e) (w 0x9342eb82af1266 0x9d40d181ad10ea 0x367437287d70f0a 0xac00083df1136)) (q (w 0x87600c8285110e 0x272c2938d9b0a91 0x22e42cf8c1b07d6 0x2314111889b0dca) (w 0x6b45ec82750f02 0xabc158887510d6 0x641428887086e 0x36821f1c02b0d0a))) (q (q (w 0x1a1400c844b81aa 0x21dc10e888b07c6 0x2264015888f033a 0x40e66b8102843b) (w 0xf8e0d689451141 0x25bc43582c510ea 0xb5c00c82850056 0xf7c6d18cfa89af)) (q (w 0xbb40fd820a89bb 0x1e34462879f0516 0x27243bd8781116e 0x21ac1628875035a) (w 0xa14443802b12de 0x97433c82d70032 0x2e642de8b5283f7 0x14a42b9820b1722)))) (q (q (q (w 0x6b44e48781118a 0x1e3414581e703ca 0x21d40d689c90ef6 0x21dc43c825d050a) (w 0x1516443888f1132 0x233c2b785ed1435 0xf1c3bd897d0c5e 0x1a04341838111be)) (q (w 0x151412685d71172 0x2dc26b889b0dca 0x19e416b82850d6e 0x87443c84dd1116) (w 0x223c44c819d10ee 0x135e0158019110e 0x152a1f1c2d707c5 0x182426f87c3060a))) (q (q (w 0x231436086c315d6 0x27243bd87811212 0xc162bb867905ae 0x14ec29e8347072d) (w 0x23c420f8b0d094e 0x1f6448489f301c2 0x22dc1f3809501f2 0x1bec027877b0f06)) (q (w 0xc140d881a917ae 0x1c9c383871f0f82 0x2c9458082ed0476 0x97433c82d7086e) (w 0xa141f1896f09ba 0x135c35c889b16da 0x21e426e888b0cb6 0xac3488501043a))))))))) (q (q (q (q (q (q (q (q (w 0x1adc05b888f110e 0x67443b8019050a 0x6b40d7404f9132 0x25621b82af10ea) (w 0x5b404a86850895 0x21dc142804f112a 0x221c4478899033a 0x5b447f80190056)) (q (w 0x21dc142804f112a 0x13e4478019033a 0x21dc44582ab0d25 0xac00c8285028a) (w 0x184c0e58a64812b 0x222c25c86b315a2 0xaac35c889b05e6 0xac342804f0cb2))) (q (q (w 0xedc024872481f3 0x1c343d187e9005a 0x57c21b823f05ea 0x70c45c832c833b) (w 0x173c12d86e512ee 0x221c0ce889b0eae 0x1a140278659111e 0x21d435b80b7012a)) (q (w 0xac158886b055e 0x6be07c88770032 0x68c12d81631135 0x21d4027802b0f0e) (w 0x6bc0b1c8770032 0xac15782b110d6 0x3e435b80b7012a 0x11bc0ce886a835f)))) (q (q (q (w 0x25444788870032 0x3e443b86b7016e 0x222c25c817110ea 0x6bc35c889b0002) (w 0x676015804f0cb2 0x22c426989b504dd 0x1e6c3ce883f1212 0x6740b188a110d6)) (q (w 0x1acc43a8ad107d6 0x444584b902e2 0x21dc0d786b91136 0x1a14027865901f2) (w 0x1adc05b80950056 0x2ab431f89b281f3 0x1f6448488030836 0x58e26c877b0f06))) (q (q (w 0x1240b280811001 0x5b4016823d076a 0x9d40d587e88103 0x5b416d82d902c6) (w 0x10dc26c8081066e 0x2041c98b088103 0x21dc43a886b066e 0xac15582af0562)) (q (w 0x254443888f086e 0x225400c86b7016e 0x3bc08b408181f2 0x142440387510532) (w 0x35dc00c816d09b2 0x5740408cbf0906 0xb8c34280f9112a 0x1adc05b802b0d22))))) (q (q (q (q (w 0x221c00c888f086e 0x13844454081809e 0x64142814510ee 0x13c32c86b7016e) (w 0x2adc44d40958056 0xbbc3cd89090f1e 0x21e433c82d7009e 0x21ac0af80950102)) (q (w 0x119400c802b0586 0x3e6015804f0cb2 0x35dc16180b90e15 0x574597888b10d6) (w 0x1a4417180f9112a 0x1adc05b888f0056 0x2540408879009e 0x1d5c47088e481f3))) (q (q (w 0xf7c67d889b0f06 0x10dc015888b0002 0x13c4438019111e 0x3e443b808110f2) (w 0x25411f8ab882bb 0x1d5a0b1c08110f2 0x58c44d80ad13b6 0x1304027802b02ba)) (q (w 0xac17181f7058e 0x23ea07cc0f90102 0xb5c21b815d862a 0xb14435816582be) (w 0x221c00c80f910ea 0x20443c802b111e 0xb5c18440f9812a 0x18c28c83a8833b)))) (q (q (q (w 0x2bfc1c089d913ba 0x17746c084b515c6 0x59443a84b910d6 0x226c00081631116) (w 0x67444a80f90d72 0x19640408879012a 0xac00c888f009e 0x110c054404f910e)) (q (w 0x222c10784b90103 0x1974027841508aa 0x10f40f540958056 0x1e7c39e88871116) (w 0x20207cc01911f6 0x25407c84b907d2 0x21ac617865d009e 0x1974232802b0586))) (q (q (w 0x1df402740818056 0x25418a8b08812b 0x20444a843f02da 0x21ac6178019110e) (w 0x17ea04ac02b0586 0x20444580f98cca 0x1a4c22a888a8103 0x254349808082c7)) (q (w 0x23142b98a028103 0x9d43c1878111c2 0x10f414281ad060e 0x1d5c5c7825a812b) (w 0x21d404a88990cb2 0x221c00c8685055e 0x222c000889b0dca 0x22c35b82e31bce)))))) (q (q (q (q (q (w 0x256015808110ee 0xf842a485bd0951 0xc1c6ce84010c86 0x12a20b2c43d035a) (w 0x100419683e10706 0x96c180802507fa 0x4440b288990eae 0x1a440fb81e7058e)) (q (w 0x21dc4458887087a 0x91a0b2c8790a02 0x291c175802d044e 0xb14435815f01e6) (w 0xa34145816510ea 0x1e3447088c50f3e 0x1dec3c18781116e 0xb5c33c825d19f6))) (q (q (w 0x10f444d809510f2 0xb8c4458de70002 0x22c443802b0d6e 0x640408877050a) (w 0x1f6221807c812b 0x22540b2c43f01bd 0x226c3c189f300fa 0x22640d6822304ea)) (q (w 0x254142804f110e 0x57c15788750d0a 0x6401582b110d6 0x25203ec08110ee) (w 0x6be03e804f01d2 0x10fc6cf823f1351 0x33c6688006843b 0x87444d857b0b9e)))) (q (q (q (w 0x22c44389cb0a4e 0x13c04a83e9050a 0x21ac0af82af10ea 0x21dc00c802b0562) (w 0x6bc44a807d0102 0x6be18a8b1680fb 0x1f443c81fb1131 0x21da0fdc08110ee)) (q (w 0x21e400c80811baa 0x2774056889b00fa 0x12e432d804f0886 0x7ee01581fb012a) (w 0x7ec43a82c51b75 0x12e422189131b12 0x196c00c808101aa 0x13c04a83e90056))) (q (q (w 0x5b421f81ae812b 0xb5c04a81af912a 0xa14443807d10f2 0x1f600c808110ee) (w 0x1b946a985af1835 0x7ee0f5886a812b 0x1cec21e804f012a 0x196444c83071372)) (q (w 0xa14443807d0d72 0x222c000889b0032 0x1adc1718de70056 0x25604088770116) (w 0x120c358883d1835 0x2384146840101de 0x33ec3bd87830f1a 0x21e416b867904ba))))) (q (q (q (q (w 0x196444c8307012a 0x1ae4372864b0c9e 0x379c000843d1136 0x6435b82e31116) (w 0x22c02788870056 0x25603e808110ee 0x13ac0858d830179 0x36241d08b5b15a2)) (q (w 0x110c48986b30812 0x1a141f4865b0972 0x1a1459c82968217 0x25410ec3e91396) (w 0x96e015804f00fa 0x1ab437982450e5d 0x12c44618ad10a66 0x1adc171825b197e))) (q (q (w 0x25408586850cb6 0xac027808100fa 0x62085c01901aa 0x21dc08588791baa) (w 0x1f435c889b0102 0x91601580950cb6 0x1dec0a987150261 0x25bc1378ad710d6)) (q (w 0xb5c00c8285003e 0x42c43c825d0cf2 0x110c204808110ee 0x1f402783e90972) (w 0x4c601580950cb6 0x21d409889dd15fd 0x13c25c8443048a 0xac04a865b00fa)))) (q (q (q (w 0x42c43c82d7035e 0x221c0408877050a 0x90c603402b8032 0x1ec417a8ba105b6) (w 0x1e143d2828502be 0x13e336874110ae 0x26dc36081a90b11 0x182c3c689091b7e)) (q (w 0x22c2d687411096 0x25ea03ec25d0cda 0x292a040c3cd1106 0x1c44a640959516) (w 0x1e143a882f5180e 0x292c69488570f3a 0x67443c410b8936 0x6be1588dba8263))) (q (q (w 0x812122c0710235 0x42a12dcbf3122e 0x42e16c82db02da 0x2c720e2c1c510d5) (w 0xf7c218828f03ce 0x29c424e8afa85e7 0xbcc07d8265155e 0x137c1c287071292)) (q (w 0x1ad452c82ef1602 0x1e3448487a50e26 0x212c42b8851047a 0xb5c4b68d45046e) (w 0xaa415f887910ea 0x19b4632886b0712 0x223c1ef80190862 0xc1635b80b7028a))))))) (q (q (q (q (q (q (w 0xa64184c2a910d5 0xb5c43c8a3d0d32 0x223c218866d01aa 0x1adc05b81450032) (w 0x3ec1328c5a865b 0xe1438382f31292 0x29641778b0109be 0x1e3448487a50d6a)) (q (w 0x212c42b8851047a 0x19b44b68d45046e 0x64363888f07be 0x21e435b80b7028a) (w 0x21d415f8d4a85e7 0x21ac0528bcf05e6 0xc14325832d0d8e 0x1adc05b81450032))) (q (q (w 0x6fc5ed4145913a 0x226c179ccdd01a2 0x514015888b0002 0x21e20a2c88b1132) (w 0x26da182c2d710b6 0x1dec123878d044e 0x9740ac816905da 0xcb6641893b11be)) (q (w 0x1d4417a8245180d 0x128442b87a50f0a 0x916142815f11ea 0x2a0c2ec86050c59) (w 0x21e4122886b060a 0x1adc16b82db05b2 0x934015857f0cda 0x444d8aab10ea)))) (q (q (q (w 0x120c5fe42458032 0x5640b488330ba2 0x19b461082ed02a6 0xe4e43a8019050a) (w 0x43ce8dd91761 0xe5e00c82850116 0x5a443c88590ba1 0x3084176839302b2)) (q (w 0x914363886b072e 0x226c01583cd0cda 0x6455582850002 0x222c44e814510ee) (w 0x19b435d41459132 0x2254249843b02da 0x22540f785fb0032 0x516445889d028a))) (q (q (w 0xbd408d80fd15c9 0x215c3d287850ea2 0x19b40af88f50942 0xb6416d82d70002) (w 0x9e207ec019050a 0x1c1c1d88d1b06ae 0xb6416d866d15aa 0x376a0f7c019050a)) (q (w 0x1e740d58d29093a 0x5a411e82f51306 0x7be00c828503de 0x174c18282ad13f1) (w 0x7bc43a81bd049a 0x164c43b80fd10d6 0xac00c82d710f2 0x3f6000889b0cda))))) (q (q (q (q (w 0x444d866d0b25 0x346a0f7c0190056 0x2eb438188570f0a 0xbb40ac8169046e) (w 0x4c4a542459842 0x22fc6ed827984ea 0x1274122879d1162 0xe4e21880b314a2)) (q (w 0x5a411b83b10e05 0x3084176808902b2 0x6433683930116 0x122c24e87bc8113) (w 0x23546948d1b17ea 0x226044879d1162 0x6f42e989fd1089 0x7bc43b808910ea))) (q (q (w 0x21ac000889b0056 0x3f400c84550d8e 0x72c51f80068727 0x21dc044832c872f) (w 0x11541c9887903de 0x222c07e80010032 0x275a044c89d028a 0x22444a85fb08aa)) (q (w 0x22644e80191116 0x152207ec663050d 0xfb420783010a52 0x3f40d188ad04ee) (w 0x16ec331802b089e 0x1a4c4b68851101a 0x21d20a2c89d0112 0x22433181450b4e)))) (q (q (q (w 0x21d42fe8088828b 0x5160a2889883df 0x98424788251885 0x9bc08d81150362) (w 0xcb63c2875104ea 0x134c28e81490321 0x167c31685ed0d7e 0x219441589c30906)) (q (w 0x1bc038832d10ae 0x19b406a82e3048e 0xf340af82850116 0x226c126802b0afe) (w 0x2aac43a886b009e 0x17dc3ce404f8032 0x57c02782f50cee 0xb6443c80a710d6))) (q (q (w 0x22422782d705b6 0x2aac43a82850056 0x226444e814510ee 0x250c03e404f8032) (w 0x3084555823b070a 0x64142893b05da 0xbb458081690456 0x21e449d825d1842)) (q (w 0x13c3d8886b014e 0xac044844f0cda 0x2aac43a82850116 0x226444e814510ee) (w 0x2dfc5a8404f8032 0x209a03ec57d0382 0x120c44d859f166a 0x113c4158c771386)))))) (q (q (q (q (q (w 0xac027831d113a 0x8f448041458112 0xa140af82f51462 0x335c520422b8032) (w 0x1e943c2822b10d6 0x13c18e814510ae 0x209a196c0890056 0x113c32a853319ce)) (q (w 0x224227807c8727 0x101a1d8c04f0056 0x113c1968875037a 0x2240278393063a) (w 0x68c518432d8056 0x215c2bc87850ab2 0x22744f681451136 0x13c1c9831d0cbe))) (q (q (w 0x64142802b0112 0x1d144354145865a 0x68c003878707da 0x51443a84070392) (w 0x197c2278019065a 0x2240278393063a 0xec443b404f8056 0xd3443c404f809e)) (q (w 0xb8c48c819d0906 0x640b6866d01aa 0x227435e886b09b2 0x1af20a2c04f112a) (w 0xbcc44741c9886a 0x464435889b0392 0xac16b88790e12 0x227402788950112)))) (q (q (q (w 0x1f2c447432d8032 0x212c484832d1336 0x13c44a808912da 0x2efa0f7c1ef113a) (w 0x9c42b88250346 0x1bc01b8d0315aa 0x4d400480ff032e 0xc5c03180070266)) (q (w 0xab41828cd7028a 0xb6443588790906 0x1af40ce891905b6 0x111444784d90d1e) (w 0xac06a82e30856 0x22545ba816d0cda 0x2aac43a8089009e 0x6444e81ef10ee))) (q (q (w 0x21e4053886a806f 0x2dd416b810b0267 0x21d4044804f112a 0x22740f788771556) (w 0x4ca085c0370032 0x42c6108af11276 0x2dd45558875006e 0x227444c81ef10ee)) (q (w 0x13c44a816d0112 0x72400c40378032 0xac222888f113a 0x42e02788950112) (w 0x72c1f688410821 0x21ac05c82830552 0x197c16b88790216 0x2240158037063a))))) (q (q (q (q (w 0x70405c82808217 0x42c497849b10d6 0x111444780b709b2 0x19b401586b70856) (w 0x64027889502da 0x22401b865f113a 0x224015803700fa 0x4ce66b84108217)) (q (w 0x31e466b8cbd000d 0x4d618e865f0afa 0x72448c886b0906 0x10ac222888f09b2) (w 0x5b4044866d0056 0xdc00c804f112a 0x84c14e4145913a 0x194443a80ef08ea))) (q (q (w 0x8ac08b8341074a 0x1d446c7855712c2 0x83c2be879d0f0a 0x68c6948857111e) (w 0x126c04a8a4b0392 0x227444a816d07ea 0x2240158037063a 0x21dc00c804f16ea)) (q (w 0x25616b88790216 0x363c5cf83411929 0x197c1fa888f041e 0x120c66b840a832f) (w 0x65c21a84d91232 0xb5c43c809510d6 0x13c44a816d0cda 0xdc18e889d0032)))) (q (q (q (w 0x2560a280890056 0x24ec435819710f1 0x2543478c2115e2 0xac085887716ea) (w 0x13c44a816d0112 0xde44e80370032 0x30bc027c6b901f1 0x197444580011136)) (q (w 0xc541774089806e 0x115400c815f012b 0xb0c027410b8856 0x1974044810b10d6) (w 0x222c000889b006e 0x23846bd88ee809f 0x19dc5ec8783047a 0x1ac2044c1ad04ea))) (q (q (w 0xabc540893308ea 0x306a085c6e50bae 0xac46a981459a0e 0x21d4044886b032f) (w 0xb6c16c88790216 0xac19f801905ae 0x444d86e508aa 0x15fc4be4089806e)) (q (w 0x21dc44c81ad10ea 0x54c2698b0e8217 0x1e7c1858c210d86 0x22dc260890911c2) (w 0x9d4435877b0f06 0xf7c044810b0f0e 0x1b941e68449111e 0x21dc045811f0a02)))))))) (q (q (q (q (w 0x6435b82e3009e 0x444d80370056 0x10ac44584551132 0x22643d8036809f) (w 0xac01b80170031 0x7aa00bc0011136 0x65a0e4c78313e6 0x167c2a441978dca)) (q (w 0x2d9c1ba86330602 0x14a406d80290afe 0x724218888f01a2 0x1e0c3c089f3118a) (w 0x21ac0af84551132 0x1b941e6810b032e 0x22c17186b7023e 0xb5c43c808910ee))) (q (q (w 0x222c000889b009e 0x9d400c802b006e 0x47c37283cd0216 0xb8c04488770116) (w 0x226c01b802b0d6e 0x22644584550002 0x222a0cbc23513f5 0x222c07c8017802e)) (q (w 0x167c2bf895a8393 0x36c2948029032e 0x13c44c815f05d6 0x23143c189f30112) (w 0x9d445b879f0f02 0xac37283cd0216 0xdc08f80011136 0x115404582e30d6e)))) (w 0x6444581c910ee 0x397 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,69826572361793),(1,1918659562392644632580),(10,257522057164194992526507319301),(11,1013426476538650689),(12,8523358232),(15,125357748953229),(21,13422813249),(25,7969952794534355280005),(27,16912474177),(29,13221798034),(32,169337273360420),(39,1026940026280206401),(52,222654191878160),(58,12986944728738331500553),(61,131949919182949),(62,1031443076219478197),(64,42540184482971304553892697757910794392),(68,1026937271796375615),(69,974901),(74,3246919725037278986265),(79,10537345173),(80,12147957909),(81,14295441557),(82,12147990677),(83,972894630051160221),(84,9003002018649834406069),(85,1711436586065551445),(86,9335178533710396661980),(87,14295670937),(89,563017029738233941),(91,17047404663),(93,125908511531189),(96,954862087519273109),(97,572025879736918064),(98,4685981957011966459991),(107,6641399885817031630873),(116,8449622213886928814267),(120,7969898772229077925988),(124,123153825833025),(126,14295670948),(128,75566055071195379098968221),(129,68010194880084859858190493),(130,1053966022695551133),(131,169328549208083),(132,1013430326977323167),(133,633901773564562904649395765285),(135,544759510679549847462653173900),(137,9335178527111715979421),(140,69827377897573),(143,628941247625155847090751414325),(151,26598434305568670920941576),(152,56219736521971975823228953),(153,9003002017000365523101),(154,1031445275242733725),(156,792376530320781444725915140127),(158,881516070835290589759143583821),(162,9335137999111975297181),(167,1004422574141300882),(170,10478164997470417035289),(171,9335137992516784791700),(174,26598766387505389455515673),(177,846776244271325241),(178,10330613570577136615449),(181,15237506058023611326534),(183,954832948380311639),(184,1139536614571597997),(185,10805813401),(186,12953329821),(187,15100813469),(188,12953329817),(193,9335151509363249078445),(197,88520954880096),(201,119311441272928),(202,1008911880453062808),(203,9445818463005819084849),(204,9445872510601608790204),(206,38386973832963681618952217),(208,15975321748086563569699),(215,76471531802157254077227140),(217,11806425167262682382353),(218,2535571103424877847793002120101892),(226,1013412732642623516),(228,116560380289089),(229,1026937271796375581),(237,37783433377478385121165360),(245,10330573033782443745305),(253,10330879291202092859417),(254,77380624540868924080259248),(261,1603340847750389796),(263,14160674900),(264,1080978822957408400),(270,9335079440223869305019),(272,1153061709118398679),(273,34155880939179279372230681),(281,15680227892700211699754),(290,53171655355449270435252386802807709721),(291,4132291374184401190928),(300,106392851332676941710557216),(301,2190740417209112589831137072021529),(308,129661795582611912733138970),(309,1139539913710534820),(310,125906632220829),(316,841892317212285218961527873541),(323,134154714259620),(329,1896063825392959513),(330,869291496716894365),(360,5755947168026916986962),(377,132505581199541),(388,103916399665180),(389,102763380694233738707116060),(394,1445703862655909913),(397,9224403481030506987717),(401,8560320691627646886052),(409,4807505549160268381303404256886916),(427,1837537374759501869),(428,6653284013773808845578436851466244),(430,4685981957009818689581),(431,8449491577607535337605),(440,574473094970082794893888233608),(443,76473782494107423640871069),(444,106115020202132),(450,1765446791144415257),(451,12986944728738331992096),(452,134153036538013),(454,1531272257522516045),(457,1031449124338835657),(459,8707908163812030062738),(479,9003096604688644874404),(480,9445746392767196111008),(482,1044961021390069893),(490,15237519572120961097753),(497,314470925859425772403023061037),(504,8707732492637753811089),(505,9224371956933029175443),(511,38388006927212796845662253),(521,869294244891959444),(523,1253513),(534,1531277205459083293),(537,12986944728738331762705),(540,106389641527147772827476000),(547,118757994471572),(550,119310501748822),(554,69824693149753),(566,10404346509174138716187),(569,140754602926299),(578,77380144830940816776495277),(591,117110136406164),(603,70730610069672442763862229),(612,4612122914324849532953),(614,1135030266232471708),(616,9003096601389707141321),(624,134155788263605),(636,9408970009756571443397),(642,140754468479133),(675,1445724208050642973),(678,9224471045471620341970),(681,73753367372096930460573892),(682,9003074086690508021924),(683,1062977070777794724),(686,15385147558010628513860),(687,1081430),(688,132504641511577),(691,31435797993673398306619428),(709,124826092376219787239112746),(711,15906668771),(712,1044945627421900945),(715,140754603081950),(718,9224444023324234522794),(721,1783461189653897241),(731,1031442525658292388),(736,33853944816854227697106988),(737,4685981937218206695456),(739,72844717445319421892788364),(740,140204712665276),(754,1135039063399366828),(757,572025878663061589),(760,72846082657519208192385181),(766,14295670957),(774,8376937257833864900649527250657322),(795,59544208851537449188081700),(797,77380587633871625771245612),(804,15790962431127678763058),(806,124809335472341),(827,2398315446753187569689),(841,14295728309),(856,1153060608667254972),(858,3449173),(860,1139544862318403772),(866,1860056472676532318),(887,103064505186860938618470429),(888,125906632220845),(891,213857293451268),(892,213862125879372),(893,216056316706820),(894,218255339962372),(895,47189460020232768692447889819967815684),(896,220459195646028),(899,224853215133712),(900,117110539198621),(902,26598766346968594762637317),(903,3514653),(904,213858098855952),(905,3547417),(909,3350793),(911,3219725),(913,3350797),(916,1253462),(918,1860019084717228067),(919,1139543212245663908),(920,126035018195834416413818922),(921,128452869835063674763231274),(922,9003002018649834406045),(923,15385134061506068627506),(926,3449113),(928,1711436586065731685),(929,972895731106496607),(931,427409608209267942689467735043036311339024),(932,3350811),(933,3416349),(935,1126002723327942810),(936,3547421),(937,1032479775865217114839464714244),(938,16980074677),(940,3481929),(941,3481959),(942,6510288969),(943,3252517),(944,1052287421288860518264385323050),(945,68010268698602296885641361),(948,3416365),(950,3481901),(951,3547437),(952,3481969),(953,116554742833239),(955,1032479775865217113190197272601),(956,9408979022454189686972),(959,38388006873144859285667876),(962,3547445),(963,2398355981898612973593),(964,4949465081598539355941265344045119),(966,3383611),(968,3547451),(970,4648863265240255807504),(972,1139532766214004890),(978,3547457),(979,3187039),(980,3252549),(981,108202698161128245614100484),(982,3252551),(985,134154848739509),(986,1179780),(987,3514711),(988,11879587995),(989,216061149134924),(990,217710416576588),(992,3219805),(993,224307486343244),(994,3252569),(999,309511609325692414004578983961),(1000,1535796200598241372),(1002,4612172455571360464925),(1004,3383639),(1006,38385793115237226436132896),(1008,3318111),(1010,563009331009069092),(1011,1126002722790940816),(1013,2892061),(1014,1130522268021588116),(1018,1783634368037486621),(1019,8707894651364685938852),(1025,3514721),(1026,140200350539930),(1029,3416421),(1030,3449189),(1031,3121509),(1034,1661893141068578886),(1036,3449191),(1037,7674638256168252833925),(1040,140200350539946),(1041,9003078578194030895252),(1043,8449599696438547857609),(1044,1153061708514549982),(1045,208915733127260),(1051,9224353927688965406866),(1055,8191345281055680061597),(1057,192967377928208),(1059,77077913394053208400593041),(1060,37783101318059661837344798),(1062,194072191795292),(1063,77077913344507014825640081),(1068,210560436600885),(1069,112162736808093),(1079,97314295775276),(1081,1787966988774432805),(1087,9445872510600534778013),(1088,1153061708313092311),(1089,1085486270942593169),(1090,1612398075925299298),(1092,8707894651364685750405),(1096,1148521271623131283),(1097,12147925020),(1099,61151302975540655438302022750599249936),(1105,10478313637151122890778),(1106,106389051204313617468227613),(1107,106389641527145573267013661),(1108,139103926198429),(1109,196819360079945),(1110,12148056210),(1111,77380144830929271703077037),(1112,3416373),(1113,9445818464106941522065),(1114,208915598770235),(1115,3449141),(1116,9445872513899808170197),(1117,3911115109376611991556),(1118,9445872506202757030113),(1119,3416405),(1121,139103926198485),(1122,3481957),(1123,2924853),(1124,1391660667127463961),(1125,5760432126237656052822839486816272),(1126,844309262526098174556393177117),(1127,3383655),(1128,2941285),(1129,77380144799411771899379857),(1130,3416445),(1131,3121473),(1132,309521885637894506920878211097),(1133,277320633504121257557506596873),(1134,846776247359053957),(1135,169328750559285),(1136,3514709),(1137,3121461),(1139,106115556941882),(1140,11363649243757330972717),(1141,106390084249006641569333277),(1143,2656538328690782707716),(1144,15237560108916392214578),(1146,1711436586065502237),(1147,2793781),(1148,208923115102330),(1150,999917878962200774),(1153,106390158035981836896362528),(1154,1126034062429560979),(1156,3383679),(1157,73753182891143744342753413),(1158,106389051217824416216391709),(1160,2576168112700828914875934930878544),(1162,1873533182872518688),(1164,37783433305411993916342304),(1165,1589806406750830624),(1166,309521886043776919737614073881),(1167,125907571703941),(1168,9408979022453853921461),(1169,9445872493554614640766),(1171,192971404951628),(1172,3911115109377417396240),(1173,4169464109700120559632),(1174,1531274456680013849),(1175,2576168112700238546999185020272672),(1176,2576168112700718175857000131002448),(1178,77380144799410671918325920),(1179,119310501748820),(1180,119310501748832),(1182,16980598910),(1183,27807692180094022819487770),(1184,111225344823623436009480237),(1187,9445872513899338105005),(1188,3219739),(1189,1531271707766587417),(1190,10478313637148908298252),(1191,139105067049173),(1192,574473094970082794893887996036),(1193,9003002020299303198868),(1194,70126110063690805182267524),(1195,3023205),(1196,3023189),(1198,2924885),(1199,332152148266247925844697762570082240077860),(1200,8560320698775009566884),(1201,106389051208817216625811481),(1202,1878069770600488985),(1203,208915598639163),(1204,486444290932383817),(1205,1711436586065633325),(1208,140200283291802),(1209,9445881522748867313884),(1210,16980025517),(1212,1085495065693233288),(1213,5192853998051396058752934149816464),(1215,9445872508951536042110),(1216,13208400242012389703750),(1217,2398328960301654114336),(1218,2398342472750139310112),(1219,99139628415845147576156228),(1220,132506520494216),(1221,1715941284600332347),(1224,9335025397028340801693),(1225,16980598988),(1227,16443154556),(1228,1126003273486311583),(1230,8560226109437932511365),(1231,1153061709118447831),(1232,1148557009979449559),(1233,134155788001428),(1234,76473265985273360310304932),(1235,4612122914324245553177),(1237,8707908163813708046537),(1238,1126003273486295197),(1240,208915598639155),(1244,126033652970117782038814745),(1246,12618104422856315822165),(1247,169882936098924),(1248,1153060609203740829),(1249,208915733127276),(1250,1148548761561563323),(1251,111225344855152483302383633),(1252,1387141124581662756),(1253,1139534964834582715),(1254,73752592536779443454714057),(1255,1062978720045375689),(1256,134153036538002),(1257,1253520),(1260,1053968221517553861),(1263,14966726817),(1264,1098984424501321892),(1266,140750441619601),(1267,9335137994716479037604),(1268,846779545692635282),(1269,11400650846886532259876),(1271,37783433354935644885286960),(1272,73753035317191153861034117),(1273,3514649),(1274,14631256219),(1275,1148557009174143198),(1277,9445818463005819084976),(1278,1130533264211648676),(1280,1531279404482338889),(1282,55531176370249),(1284,1603340847750488137),(1285,106389641527147773028802592),(1286,9003042556543501631629),(1287,15369470133),(1288,33852911664062715025145872),(1289,77380513734289947086135456),(1294,77380144848956864352264368),(1296,106389641527147772021833753),(1297,2361403943108284235792),(1298,1540282755446382665),(1299,37783433377477285340905520),(1300,93091900210724423774674980),(1301,37783433354950490037330002),(1302,15384998937023700467765),(1303,126033911292098154231930916),(1304,1387144422915080217),(1305,1531291499445813333),(1306,12544348973408136634450),(1307,3652860692347027234834),(1310,14362566808),(1311,8707908163812029923461),(1313,4353886513342169391177),(1314,26296830053483665690984473),(1315,26598434305576367502336008),(1316,2066274054525658800136),(1317,1711437685778554909),(1318,1711436584387567645),(1320,4612100397977322324021),(1321,27808540860944495961088050),(1322,140754468479149),(1323,9335178535358053064861),(1325,2335001),(1326,169328750534692),(1327,77380587633871627315060941),(1328,16040427691),(1329,7674638256168789745804),(1331,111225344855152483302449200),(1332,12618104419557713813574),(1333,12953460894),(1334,131407546106060),(1335,77380144830936419401334960),(1337,77380661380310575825158317),(1338,9445818464105129156753),(1339,13577880060690558484528),(1340,38387305910397901178519568),(1341,8670816494188376588434),(1343,1148550411903049915),(1344,129205234262189),(1345,129205167038621),(1346,972888031169290388),(1347,4612235508165368258642),(1348,1148555359906701527),(1350,881516070835308604157183205401),(1351,130307900014779),(1352,132503030833310),(1353,77380661380305079072645321),(1354,8117414157133615882380),(1355,1085497818029531354),(1356,139104596959389),(1357,140203706269883),(1358,37783433251347905049411613),(1359,77380661308244735987212448),(1360,14021056788618216669269),(1361,196821105123429),(1362,1148550409084076192),(1363,77380661308244735987097757),(1364,34156065550755547924774942),(1367,1531274456747122707),(1368,38387490386850235575287824),(1369,16980549732),(1370,1612353544563269702),(1373,1837526928593756245),(1374,633901773896676373714362441946),(1375,1720444884227702843),(1376,15237542081323072151637),(1377,2292179711696774761222180664901661),(1378,4169459612146263785517),(1379,292182262275129503885996326937),(1380,292183169190855145392263594009),(1381,117658348617877),(1382,16108085485),(1383,14093884482798926438459),(1384,139104127590618),(1387,4685765761137356742688),(1388,29318849481639955976855577),(1389,38388006895683750492110877),(1390,11843381705806361141307),(1391,9445872513898734067869),(1392,141304359002208),(1395,73751153497038523432869956),(1396,1531277205727543381),(1398,1720444884832100446),(1399,16980025501),(1402,462831209933008321182565088547112686452765),(1403,973123633299614805941847080978),(1407,9335178527112722612397),(1408,11806208973589243486233),(1409,866660789736636188410354769950),(1410,1531272257522507853),(1411,6896326311549690813738762124304412),(1412,11806353092076257083421),(1415,77380144799411771899715744),(1416,1139541013557977306),(1417,77380144799411771899748512),(1418,9445872513900143747292),(1420,1531272257522401299),(1427,11806208971939439124497),(1428,108211478959937665010163782),(1430,1711436583582261277),(1433,4612082381928404574237),(1435,32039854976014855776124937),(1436,15302680747),(1437,911158025053409143214804697118),(1438,871547570758171727247049990169),(1440,2535603290470878943056946906439748),(1441,454916894987313225),(1442,106390084249006641569308697),(1443,37783433377478385121165392),(1444,14093884496544365551703),(1445,563017031214735396),(1446,11074216085),(1447,102816484261916),(1449,3911101602428839280644),(1450,1130522268021661844),(1451,77380144799408472895103136),(1452,5192923331760982463072209833967816),(1454,99517413490845),(1455,1932092622411923481),(1456,71946331441728035824932923237975851012),(1457,12148121757),(1458,134152969429165),(1459,16174686366),(1460,1126003273486278803),(1461,72846488485888830138253452),(1463,2398355985198490230816),(1464,37783433377453643022049312),(1465,4612082381929344098333),(1466,98960409042969),(1467,75565907375628004613144722),(1468,495453139454566473),(1469,10330613578823473799193),(1470,139103590424757),(1471,14295670933),(1472,11400637341584805478450),(1473,1788098381487734837),(1474,2810197),(1475,963825851299340313),(1476,572019281593294921),(1477,29319919509904116838572061),(1481,4648863265240054480912),(1483,1139531116745236628),(1487,9002979499001893167261),(1490,13208400242012188237897),(1491,16175145060),(1492,9224218816401206714525),(1493,106389641527148872540430368),(1494,940872212109508208661860032542),(1495,29319956398876568391630864),(1498,309521886043776935682948923472),(1499,99136086568924852018290696),(1502,4686036006805303001136),(1505,563017030140878933),(1507,8707908163812835532964),(1508,208915598811243),(1509,940872212958121492495670321182),(1512,65289410742128095838478472),(1513,1153061708782837975),(1514,1788098380615294980),(1515,93089354384378772953628676),(1517,132504641372318),(1518,32040113316027771239383056),(1519,14611532742964030554209),(1520,208915598630941),(1523,106390084249006641368006681),(1524,106390084249006641368277017),(1526,572025879736918052),(1527,140750441807905),(1528,38085074455495893823619102),(1529,11806353092075854364697),(1530,208915598762029),(1532,140202833862800),(1533,9408924975959790854320),(1536,76473782561672964064379037),(1537,9335115478367811158212),(1538,752701397534941437366261555216),(1540,13208400238713250390063),(1541,980554900165229994935591510048),(1542,972864940955304072),(1543,14020912673431214293045),(1544,106390158035981287140098077),(1548,1153061708044705996),(1549,139104396091610),(1551,15369281682),(1552,11806208975238309609497),(1554,12544348967910376710169),(1555,1391681010508955733),(1556,140754602959067),(1557,84628054328774576381829125),(1558,8560194582591138570249),(1559,1139514621721305151),(1561,1044945626281050265),(1562,1612353545368879205),(1563,117112149811348),(1565,37783433305411993647423513),(1566,17047609581),(1567,9445881521096176828560),(1568,1204368),(1570,572025879736918108),(1571,9445818460806795624557),(1572,1603343596999450660),(1573,4612194980716524265542),(1574,140750441808029),(1575,12581210934708896718933),(1576,37783433282890696774557732),(1577,106115489988765),(1578,106115422879901),(1579,117110941851805),(1580,37782510954693660796002329),(1582,1148549309169762458),(1584,5152358512554269436051270160318637),(1585,139100771754138),(1586,4612235505966143651869),(1587,1098981125563588756),(1589,4612172460519364141138),(1590,12618126954048994869335),(1591,1044961019443609733),(1592,1031438677367636101),(1596,1044961021926809733),(1597,1126031314254258330),(1599,1098999269653250195),(1600,9003033546046249140372),(1602,1044931882184147077),(1603,127554959843461),(1604,1126034063302156498),(1605,553999934677508166),(1606,37783101313559911037378585),(1608,4612172462718991376457),(1612,134152566505618),(1614,1387164214527172653),(1616,508962286787248173),(1617,2924887),(1618,140754603188446),(1619,37783433354948290946965533),(1621,15237542081323072151622),(1625,107598235323386772274618404),(1629,12544200349672429690953),(1631,628950013739467289273566757052),(1632,71335257302781114094747788),(1633,1044931881580241029),(1634,1044941227429077125),(1635,1603343596529295405),(1636,9445872506201146138781),(1639,1761424),(1641,2892085),(1643,14295474325),(1644,9003074083391570256068),(1645,12544240882069076066377),(1646,1761412),(1647,945889557857612062424340037719),(1648,76473007546184552854880396),(1650,14429593737),(1651,128657961754837),(1652,169882935984220),(1653,77380587633871627247648941),(1654,192966572523524),(1656,134152566505605),(1657,134152566546565),(1660,139104127500461),(1661,1387144423317872665),(1662,9445872506202085826686),(1663,130307900006554),(1664,4612235505416387764253),(1666,77380587633871627650687164),(1667,120409141239965),(1668,4612140932571247058989),(1670,2535603289261842402443279603408941),(1671,70428120319816607775465673),(1672,8707709976289488380037),(1673,1148550411903025345),(1674,37782658542155948097970221),(1675,77380661380311127393173680),(1676,77380661380310577234706608),(1678,4888645091397863576852611242066068),(1679,9445818464106941358256),(1680,77380587606839580968591486),(1683,14020912673430140551221),(1684,1878069770264707125),(1685,141295700803680),(1686,208915598860396),(1687,9445872513900344877244),(1690,2080887),(1692,15348127965223808598041),(1693,138554573095021),(1696,1253508),(1700,1950091078002974756),(1707,16980025388),(1708,1031443075414147225),(1712,869298093987963033),(1713,1711436586065731629),(1714,1711436585461456925),(1715,1711436585461579853),(1717,309519165997558260570410696731),(1718,103367511432038939215151177),(1722,66497856896817626956333100),(1723,121504357056540),(1724,29319587364912053772124185),(1728,9445872510600534786221),(1731,1044961019443749000),(1732,9003002018649834406021),(1733,1153060607123480733),(1734,10330613577174810533913),(1735,1031445275377049801),(1737,8449622213886928822429),(1738,940872212958121492494395097104),(1740,67402226679026490905657376),(1742,12544240880419607224345),(1743,96718234970215894076465177),(1744,1126017567204794520),(1746,1711436585864405093),(1747,999917878962176200),(1748,1153061709118365840),(1749,972888033719427172),(1750,13023815695588877860917),(1751,9408979025752724644060),(1752,604185469781303717547316846740),(1753,1148552060566388923),(1755,9408852904619306303572),(1757,810733705035423876),(1758,77078356066362034874646680),(1760,9445872513899673854140),(1762,1148550412171428044),(1763,9408979020804788035797),(1764,14429888677),(1765,106389641527145573804253216),(1766,77379554490086765215948960),(1769,3925407571192712095129380951661937186568405022),(1774,1753207),(1775,1148547112965415122),(1776,10330428909796664221713),(1777,140203907703006)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s1453876 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x223c36484310615 0x306c31884eb0bda 0xbac11a81970afe 0x149428d815309a6) (w 0x1e7c0e5886b0982 0x1e0c45b890911c2 0xf3408582750ef6 0x22c08f85010dca)) (q (w 0x13c04481c910ee 0x6435b82e308aa 0x444d80370056 0x3bc63d404f9116) (w 0x120c25681170702 0x1a143c180ad0e1e 0x5c43b82c704ea 0x279c26881a3042e))) (q (q (w 0x1ae445e86330c52 0x196417186e5079a 0x13c2bc80370b9e 0x115401580011136) (w 0x222c00c815f0222 0x2b200bc88b01f2 0x22f426084d11326 0x3e42e786590dca)) (q (w 0x13c01b801710d6 0xac44580011136 0x1a1415586b28003 0x194c4e68992802f) (w 0x13e22784b90cb6 0x21e2044c23f1aad 0x1a4c056c2ab0b86 0xdc00c815f0112)))) (q (q (q (w 0x10c04840f98002 0xa6c10a820d023f 0xfcc04c83cf0a2a 0x4246c480bd00da) (w 0x17841c083eb172e 0xabc0c18d810b9a 0x88c56b887510f2 0x35407c8877050a)) (q (w 0x57c08888990cb6 0x13c22784b90032 0x26601580370002 0x3e6015827717b5) (w 0x23142a485271395 0x42c1638a310f02 0x102418080f910ee 0x306c2eb814b07d6))) (q (q (w 0x22e449a851b0b3e 0x55c37283cd0d72 0x113c02780991136 0x196c01582e30972) (w 0x44444c80370002 0x2b7443c40998032 0xdc61782ab05e2 0x640af80ac81f3)) (q (w 0x2b644d80370112 0x1cca084c0010d26 0x16a40c1c1e70bf2 0xef43e487bb0a56) (w 0x126424488030a1a 0x2b3c497886310c2 0x3e443c823d0cf2 0xcfc3498c2f0556))))) (q (q (q (q (w 0x181c00c815f006e 0x136435b80b70856 0x40158445111e 0x22b41f680a881f3) (w 0x1364497848301fa 0x1ecc44780b7086a 0x30bc15588790cf2 0x196c00c86b70d26)) (q (w 0x2a205bc0370002 0x83c4e541978cb6 0x10d448141c987ea 0x57c07c80b68397) (w 0x355c08488950032 0x88c31d40b7806e 0x1adc171889b0de6 0x1a14000865b0032))) (q (q (w 0x10ac06f40f9806e 0x28c43c189f30213 0x6ba0f7c01902be 0xfd4107840d1b12) (w 0xe1c1de41af8cb6 0x83621a84d90a1a 0x1a9c35485950c55 0x8340e481af1186)) (q (w 0x200c38887c703de 0x8d411e823705b6 0x28c44c187870f06 0xabc43a81ad0afe) (w 0xdc015833f01aa 0x21e407c86070002 0x640af8b7515ae 0x26405b8877112a)))) (q (q (q (w 0x1f1c10641af9132 0x874388888f0393 0x8f411b82db1006 0x28c44c187870f06) (w 0xdc015833f035a 0x21e407c86070002 0x640af8b7515ae 0x26405b8877112a)) (q (w 0x230a0f7c1af1132 0x7bc43a8d751502 0x21e407c8607035e 0x2dc43b8b7515ae) (w 0x1a4400c815f0132 0x226400083f5006e 0x2de16186928133 0xdc000809910d6))) (q (q (w 0x1b94092893481f3 0x21d41f1889b02ae 0xdc15882c510f2 0xa140158001089e) (w 0xd7444d41258032 0x3e443b81250d72 0x2646bb889910d6 0x432d869107ea)) (q (w 0x134c3cc41af806e 0x242414686c301de 0x97446f877b0f1a 0x173443c83810cf2) (w 0x21d43c480a714ae 0xa1409286b3035e 0x13c07c88770116 0x196c0158019089e)))))) (q (q (q (q (q (w 0x2646bb886b1132 0xdc348800107ea 0x21e40d687dc809f 0xb0c158887716ea) (w 0x225400c816d006e 0x20fc22284fe81f3 0x1bcc60d83eb172e 0x1a146c589ad002e)) (q (w 0x264200bc0b90cb6 0x21e40ce888f088a 0x1adc1718163002e 0xfd46bb802b0032) (w 0x225401b86910002 0x264435804f01f2 0x51437940179132 0x21e43428d8b0d66))) (q (q (w 0x21dc5ba81ad0fba 0x1adc17180f9002e 0x35dc43588990cb6 0x1a4400083f50132) (w 0x225400c816d006e 0x18c5b54017809e 0x1bcc34f8993062e 0x21d416289c118c2)) (q (w 0x21ac6bb804f002e 0xac35b82e30132 0x432d83f50d22 0x2b4466c4017806e) (w 0x113c1c9882707d6 0x13e18e865b0972 0x9dc29988c31a39 0x173c2bc85571356)))) (q (q (q (w 0xc74161886b015a 0xdc0008017009e 0x18e00c80d50056 0x32fc44786850261) (w 0x13c44a86b71b1e 0xac01b8001002e 0x1a4a04cc2e30032 0x30b2031c00100c6)) (q (w 0x200c072850d067a 0x367c3cf87a30e7a 0x722056c16d063a 0x1e0c16d87111006) (w 0x9d43c3823d046e 0x173c2ab81a30cee 0x21ac2be80ad1136 0x13640ce88790562))) (q (q (w 0xc7419f888f086a 0x13c5ba889502da 0xac01b8001002e 0x2b603188770032) (w 0x363c46186a9139d 0xdc0008017015a 0x2b444e740ad8056 0x2b404c84b11186)) (q (w 0x400b806316ea 0x18e00c802b006e 0x71c13588c31349 0x230a056c5dd0582) (w 0x68c6c780f984d6 0xb5c0ce8787111e 0xb14157886b10f2 0x640278b75112a))))) (q (q (q (q (w 0x18c43a80ad10ee 0x401b802b063a 0x15e43794125802e 0x264c29989471356) (w 0x49404c84c31186 0x21d42ee80ad16ea 0x5c18e804f00c6 0xac00c86b705c6)) (q (w 0x237a000c001006e 0x91a00bc25d1702 0x21cc13a401980ee 0xde33880aa8057) (w 0x2252027c49d1acd 0xe344944063838a 0x122c13440998166 0x1ff45f340ab8ce2))) (q (q (w 0x1d3c43a40ad92ca 0x45c47a80ef0cd6 0x496250874b11aa 0x4c609f80710f29) (w 0x223c44382f31a75 0x1ad44968a33087a 0x1d3c07781170e9a 0x1a4447a869d0cd6)) (q (w 0x227a0a2c6f10942 0x3bc3a781638d16 0x51442b8751022e 0x45a784a110ea) (w 0x1a2c633886c833b 0x16fc34e41af8c96 0x71e5d4886a838b 0x72618481631b41)))) (q (q (q (w 0x22540e48d2b133d 0x267c44741c9913e 0x223a106cd2b03df 0x227c109c8951512) (w 0x1b4c26989bc842b 0x6bc052886c842f 0x71c13d40a58d16 0x18541a583ba835f)) (q (w 0x71e03382310c2e 0x19e0338231112d 0x2941848893035d 0x11ec69586d2814b) (w 0xa740a6809b021a 0x6be44f821314c2 0x3bc14e8a610429 0x1a7442b8751022e))) (q (q (w 0x4440fb81af0b6a 0x298436841af8942 0xa7444f8d2b042b 0x16d43a8811701de) (w 0x10c449687d50fae 0x12840fb81af07be 0x40ce80a502c6 0x13a45828926835f)) (q (w 0x190c1f086b50e66 0x1f5442888530c7e 0xd5a10ec4a10d3a 0x28d4574846d0e92) (w 0x21443a886b51146 0xdc5f8422b90ae 0x8742df85ab0456 0xc210ec43b0002))))))) (q (q (q (q (q (q (w 0x1c6c08d83470096 0x18d41ab875114d2 0x2f0c26a87d50fae 0x2b410e83df125a) (w 0x1cec06e80790fb6 0x10ec4b287fd0a1e 0x1e54118822d0942 0x50c28780dd00f2)) (q (w 0x2594056873b0ffa 0x29425081af0876 0x1e61448001033a 0x6dc33785310b15) (w 0x19c0558a8d0df2 0x1d7c3d387c909ce 0x144390871d0e3e 0x81430b80110716))) (q (q (w 0x1ad44068771040e 0x214442988550ede 0x8c42da884b10ae 0x44028419d845a) (w 0xff20d7c207040a 0x20bc0e38067087a 0x6bc3b587690d6a 0x1be431f87c90e3a)) (q (w 0x2fd402786950f76 0x8b4077819d006e 0x99c18487950532 0x58c0e485b50512) (w 0x71c4a5419d81aa 0xe2c028871f0f92 0x81c10286170022 0x214c3b786b50ee2)))) (q (q (q (w 0x8c42da885710a2 0xd140334051845a 0x20bc20d86170c2a 0x13943b387690fb2) (w 0x1c8c3e387f3035e 0x8c43e186f90e02 0x13c6968067845a 0x1e54028803717ea)) (q (w 0x16d40ce83df0862 0x406a81630392 0x5a40ac815f0512 0x14603c82e902da) (w 0x58e24e839107f1 0x5b40af805100c5 0x12740e2405180f2 0x2a6c4e2814e80c7))) (q (q (w 0x6762f68a9a80f3 0x43a0a7c47b029d 0x1b41c084bf00ba 0x3372087c5ff02ee) (w 0x33c456827b016a 0x22b4449827a836f 0x19cc0f38098838b 0x81c0b181ae8133)) (q (w 0x5a41c2871f0132 0x214435a88570ede 0x221a0b1c6730d2a 0x15d42c68899072e) (w 0x6be2b786010ae2 0x1dc430a81c7819e 0x16d411f869510a6 0x84c10686df0bda))))) (q (q (q (q (w 0x21d42808415133e 0x47e5b3811e8393 0x174292820788b6 0xe0403683c7097e) (w 0x30a42ff84f302ee 0x34ac44d86d30da2 0x198432b421d8a02 0x16540d78899013a)) (q (w 0x17b43008615186a 0x37744de84d30dae 0x214c3ec88cf0ee2 0x16d411f86951096) (w 0x223c218821d0c0e 0xfd406a88750392 0x43a0d7c6730002 0x1b4c3688c2909e6))) (q (q (w 0x43e2808d2b1136 0x87643c8b63035d 0x337466781bf1985 0xc041b588868457) (w 0xf7c20f83f9066e 0x223c22c833d1bba 0x189c116c3f50456 0x1ad437a86250c42)) (q (w 0x214436986d70fb2 0x246434b84d31096 0x22540b6843b0926 0x1a4417180d5043a) (w 0x87a10ec8790ce6 0x1804125858d0b32 0x84c30381b9199e 0x223c280820d0392)))) (q (q (q (w 0x13a403988428393 0x225421d80ad0a1e 0x24b402380f70392 0x1ad4401811b022e) (w 0x215c42888550ea2 0x21ac0af8b2d0942 0x21e43398001043a 0x7262ca853480e7)) (q (w 0x21e416a82d300e5 0x174096407380a2 0x21ac0bb84bf043b 0x35451e8acb0f9e) (w 0x9a62ff838100da 0x1ce0008073113d 0x13c4948bcb164d 0x2fe436942779792))) (q (q (w 0x17404842838dbe 0x21ac5b383d3030e 0x333c1c08ce51136 0x61e343868901a2) (w 0x8ac166861d043d 0x22b44e8811100b2 0x61c66e86d516ce 0x13c40688ccf019e)) (q (w 0x1a1c1c081f50c96 0x347a0c3c89b0d12 0x74c0e785210d9a 0x21ac14084bf02ee) (w 0x223c1ef8b731126 0x226c69583c7030e 0x1a2432586910702 0xa6e28088790d0e)))))) (q (q (q (q (q (w 0x61e2808d2b030d 0x1a4414d8431111e 0x7dc5b088568537 0xb340af8b2d0942) (w 0xe0c14080b51126 0x1bc45689d10012 0x333c0678cdd0702 0x1a24325869105c6)) (q (w 0x14443c82d30d0e 0x2d2c44c42d780e6 0xa0216cc1a30382 0xb642188b731126) (w 0xa6c16b888f07be 0x21e4335864b05c6 0x146039800100a2 0xa0404880b50329))) (q (q (w 0x2d9c1e58059006a 0xe0444d8cdd115a 0xb8c06a80b581a2 0x10ec2498d988537) (w 0x1bd444a859702da 0xa6c303869105c6 0x19ac3258ccf019e 0x225214dc6870d12)) (q (w 0x14414d888f1786 0x234a028c0730cd6 0x1482039c177097e 0xa6e1e384bf02ee) (w 0x18ba16bc6df09e2 0x1b7c27986cd1522 0x4028889e85b3 0xbd43a9879c80a3)))) (q (q (q (w 0x12740b482430e1a 0x4ec56342db94a2 0x9bc015894a85d3 0x215c42887850d6a) (w 0x21dc264889485e7 0xc260288876860b 0x213a185c5010419 0x5dc1e3805d040e)) (q (w 0x3541c0886b0506 0x13cc4cf8c2907ea 0x1b7c36885ff0da6 0x294424184a100bb) (w 0xa14000830b0862 0x2e1451242078612 0x81c44d430b9402 0x21440ac8d94840f))) (q (q (w 0x191c13788b701be 0xa14528849d0916 0x19bc2968016865b 0x4ee09d80de8683) (w 0x24a21a2c6070c01 0x419687950682 0x127424582db0116 0x1ddc39d813b14a2)) (q (w 0x21d209dc285087a 0x185443c8a830b6a 0x4ec11482d30c02 0x20bc2f686070aea) (w 0x2944250886b0eee 0x4ee1848285087a 0x9da1a0c8511795 0x9de142879f10a2))))) (q (q (q (q (w 0x206413786450ad9 0xa140458277116e 0xd161a28206869b 0xce427380ab0699) (w 0xbd43d687e10f46 0x90c3c9879701de 0x1e54170897102d2 0xa14280800110f2)) (q (w 0xdc13b40ab8612 0x33ec45b834d90a2 0x1b2055c3090156 0x47407f81230ec6) (w 0x48e694879c81ff 0x21ac0af84a105ea 0x21e414b897101fe 0xc24142822905a6))) (q (q (w 0x25c407f810c86bb 0x4dc16a8879052e 0xdfc2cc835d0156 0x221c22480cf068a) (w 0x223c27882070276 0x2ae28082130bda 0x1e5413b88b719f5 0x1f6c51240ff8002)) (q (w 0x256430a413b8eee 0x15f41808d3b1296 0x10c1b9836d0ade 0x8a4036813b110e) (w 0x144417480ff0462 0x1b4426984f30a26 0x181c04586910dae 0xb6c528848b07be)))) (q (q (q (w 0xc241428431040e 0x4ee0558415067a 0x19a13bc14305d1 0x160c54188750b6a) (w 0x4ea033c22910d6 0x21e403386070c02 0x9dc16d80ff05a6 0x2944245849d0942)) (q (w 0x2ac1ef8431050a 0x1404184808b040e 0xb5c1c040678002 0x1a2444d888f10d6) (w 0x2eb44c240ab8d0e 0xa1449485c102d2 0x33ec45b8851006e 0x252c00b85870a72))) (q (q (w 0xa1454e80ab07be 0x1e0c470825d0116 0x214434a8697093a 0x1a2c43c8cfb116e) (w 0x33ec45b834d0cd6 0x1a2c43c82d305aa 0x22ba033c30900ce 0x2e4a055c3cb04a2)) (q (w 0xc1207fc15902d2 0x444f805100ce 0x45a033c89d00a3 0x268444a413b892a) (w 0x94602b821e840f 0xb5e36c86230da1 0x17fc05ac0cf0169 0x36a436986d109ea)))))))) (q (q (q (q (q (q (q (w 0xb8c06a889b0db2 0x1974000893d1342 0x7ee57781fa85b7 0x24342418adf10d5) (w 0xba636984d30a12 0x2fcc3cf873d03f5 0x268416d8089112a 0x37120fdc001127a)) (q (w 0x30043bc86d108e6 0xf841fd42db8db2 0x19c0fd88768613 0x197416182da83f7) (w 0x175425e897285b7 0xd1636c8c290702 0x223a1aec6db1a41 0x81c44741fb83f6))) (q (q (w 0x10ec44e893d06e7 0x7ee028800103f6 0x21ac269815f158d 0x1b6416d86d31bba) (w 0x24f421883df082a 0x4ea16dc89b0002 0x1634454438b94b6 0x19741618adf0d5a)) (q (w 0x34bc53686ac872f 0x57c6ee8ac6874b 0x1b44269839710d6 0x24f421883df0da6) (w 0x2fca1cbc4150002 0x1b6c44a816d062a 0x10c416d8089072e 0xe5e2cc860085b7)))) (q (q (q (w 0x1b4435784730749 0xec623b8656874b 0x7ec03382db10ed 0xb6e29a865683f7) (w 0x2cea1dac84309d1 0x25c45643bb8ae2 0x25e32e827f04fa 0xa0432b81c10391)) (q (w 0x13cc0698acb013a 0x225436d86d30da2 0x206a04ec65d040e 0xb5e5b3822b05ae) (w 0x23bc235838b01b9 0x4486843909d2 0x2b0a1c5c4950876 0x23bc1a7872d0406))) (q (q (w 0x37408d88cb0802 0x1ff43898751117e 0x226c1c587fb100e 0x1c1c00d87f905ae) (w 0x240df806f0502 0x223c66e80d1199e 0x10ec32e8001127a 0x134c560401b892a)) (q (w 0x80e17486d30ff6 0x2aa436b85830c01 0x2434452850f09a6 0x12447742d7892a) (w 0x46c2008337001e 0x1d4445f8a6901ba 0x201c3fe87d90e26 0x1b6444d82d70ff6))))) (q (q (q (q (w 0x65400d86690406 0x274280843b092a 0x24f417180d510d6 0xb4c16a801b8002) (w 0xaac160887910ea 0xb941738aef012e 0x21dc02881fb113a 0x2eac01683b48093)) (q (w 0x19c49e820680a3 0xa1406f40978002 0x168430641fb8092 0x44c2868899180a) (w 0xb841c080650286 0x1dd43c981e10b06 0x4c01588211176 0x8a41fe82b11a0e))) (q (q (w 0x191c12f887910d6 0x125417a86410c8a 0x9bc67d8ae90922 0x1e7c3ff810704ea) (w 0x1cf445888bf145a 0x24f40fd87390e76 0x124142800100ce 0xdca032c88f012e)) (q (w 0x5b444a40978876 0x449e809700ca 0x2684447406580ce 0x4033893d00ca) (w 0x44e36d84fa80cb 0xa14032843101bd 0x1e4c17041fb8092 0x252c17a802b0452)))) (q (q (q (w 0x22fc3cf826f19f6 0x7ec39d873d1162 0x22c1ef82770002 0x12414280650862) (w 0x1b4c2698ac68057 0xac45b480d283f7 0x1dea101c41501aa 0x80c43c8cfb1582)) (q (w 0x1b6c36984d309e6 0x19c49e886b112a 0x194218808b0002 0xac0b6815f0092) (w 0x1262f089728057 0x444f4065897a 0x45a015c02b00cf 0x259444a420382be))) (q (q (w 0xdc5d64207913a 0x8fc695406380c6 0xdc5e5427790ea 0x12fc5894037809e) (w 0xb0636785ff0702 0xda16bc43b1129 0x1e6c42582ed1602 0x56401b42e18056)) (q (w 0x147a172c2ef05da 0x22ca173cb0f08b6 0x1a1c16042e98afe 0x234c03984af0702) (w 0x176416c42c182ee 0xe2443542d9878e 0xb0636f82c0869f 0x226c11f85b513dd)))))) (q (q (q (q (q (w 0x223c2788ccf0582 0x122c543437390d6 0x252404c828f01f6 0x2c040b48237070a) (w 0x1e9435a82ef05da 0x212c42b88510f1a 0x266339802b0d2a 0x70404988990b76)) (q (w 0x10c44498281115a 0xafc43a837307be 0x21e433988d9112a 0x3ee015886b0552) (w 0x22720eec1dd0121 0x1b4a07dc34f01f6 0x234c667428f8d16 0x1b7c21e8a510906))) (q (q (w 0xac177815309e2 0x33ec1478878869f 0xa3e36f879d1162 0x223c2788887069e) (w 0xe043438282869f 0x213c27683c706e7 0x120c0a9851f0a4a 0x1b7c0158a5105de)) (q (w 0xd3c20a845b0862 0xe2e43b83f501aa 0xa3c44384d31449 0x21dc1a7879b0fb2) (w 0x2e0c1fe428f8716 0xcb42d187850d6a 0x8ec42b88510e76 0xbb444d80370eee)))) (q (q (q (w 0xac177816902b2 0xbcc2d1432d887a 0x56444d823b006e 0xcb6196888685e7) (w 0x26e400987531135 0x34a424e88b104ea 0x21dc19688870f3a 0x13c46e64013851e)) (q (w 0x18ca147c6df079a 0xe042f885d906ca 0x21ac122887514e6 0xf3429282ed046a) (w 0x54c36f8b0f09da 0x122c24e802b05de 0x223c2188a510906 0xac1778153051e))) (q (q (w 0xa3e36f8a92848b 0x120c43c868b00b9 0x1e744588d2919f6 0x4e0098877048a) (w 0x1bf402ec009000d 0x28c4083826f0336 0x8ec1a685a3116e 0xac17782ed02b2)) (q (w 0x13c02e87528337 0x33c0cd879d11aa 0xbcc176404f911e 0x1d4a02ec02b05de) (w 0x1e7445888bf04f2 0x10c4528849d00ba 0x21dc027c89b009e 0x4e07d801300bb))))) (q (q (q (q (w 0xc1200bc673002d 0xdba009c0fb0026 0x4c44e40fb8086 0x21dc4358a990027) (w 0x9160b68c208337 0x13044b985c50689 0x19ec33e8b0684f3 0x4c13c889a85e7)) (q (w 0x78c234892884f3 0xbcc145828d03ce 0xf7c218892d071a 0x5640b489a1111e) (w 0xac43a823f05d6 0x1404000893d0d22 0x22dc3c688e10f3e 0x33ec12e877b0f06))) (q (q (w 0x21fc162827910f2 0x66c000801306ba 0xac41d2427990d6 0xbce122889485d7) (w 0x21e467d88b70f3e 0x4c49e82eb0056 0x21ac13c819b0002 0xcb636c889a84f3)) (q (w 0x9143cf873d1b19 0x66c13c86db112a 0xe02009c02b0026 0x47c2ff8847074e) (w 0x213c22d82e90afe 0x13cc0368b6707a6 0x333a08fc2e709da 0x22ca0cdc4f10582)))) (q (q (q (w 0x17fc1e9825703ba 0x4ac140838106e6 0x47c44984bf095e 0x47e43581770336) (w 0x1124200834b110d 0xeac29085230906 0x214435a81db0c2e 0x4ae34a88530ee2)) (q (w 0xe0425f83c90a41 0x17b444086cf0d0e 0x5dc2788ccf0256 0x68c0f182048257) (w 0x224c1ef828102c6 0x1dbc0958163911e 0x56406c869510ae 0x226c5b885b5047e))) (q (q (w 0x21e443a8673023e 0x21ac1c482a9057e 0xac1fa80d510ee 0x1d1a08fc013050a) (w 0x2c14323828d0282 0x212c3c680b3150e 0x19cc34b88510d6a 0x2abc287823d046e)) (q (w 0x1e9435a880305e2 0x1a5c42b885110aa 0x21d4339812b9232 0x124c15482bf10f2) (w 0x21ac44a838902da 0x47c015830505ae 0x21dc577886a823f 0xa1408f889d0337))))))) (q (q (q (q (q (q (w 0x24ac0ed411f8026 0x77643c86730aea 0x32ea122c4490ec5 0x1ad405981dd093a) (w 0x21e4339869510a2 0x33c0948c9883bb 0xe242788ccf048a 0x774443816302ee)) (q (w 0x36434a88570ede 0x2dc42da815902d2 0xac2808d2b04ee 0x415f8875023e) (w 0xe2415488790ce6 0x66c44e887710d6 0x4aa06cc013050a 0xb5c44a816d0926))) (q (q (w 0x21e443a867301b2 0xe2444e82a9057e 0xac43b886b0336 0xbba009c013050a) (w 0x2e9c42340d98a8e 0x297a08fc59f0b76 0x29fc60c41298baa 0x58e2b788468257)) (q (w 0x19ac45f892d03dd 0x128417780d90f3a 0x3660af802b113a 0x4c06c893d1341) (w 0x57c0fd419b8002 0x400980d9127a 0x66c44783df1bba 0x66c21880968337)))) (q (q (q (w 0x400980d9127a 0x81c3ce8b0881b3 0x306a0cdc8950056 0x5720eec9730442) (w 0x36416b815f0056 0x1a2c0c340d98026 0x2de45c3815d841a 0x15fc2bd88871132)) (q (w 0xe041e386330ade 0x30a45fd85ed0bfe 0xb320c3c6070a02 0x934141827d0d16) (w 0xb8c0c38257039e 0xa1443b81110002 0x223a0c3c01301b2 0x85a0aec50102ba))) (q (q (w 0x28ac3e6866b0fb2 0x5741ef8669125a 0x227425081870b3e 0x21dc009800105c6) (w 0x61e30380d9050a 0x95c60d8d171579 0x24f41418c2907a6 0x24b20c3c001030e)) (q (w 0x13c44478ddd189e 0x7ee250859709a6 0x227449e809d10ed 0x4c00080d503f6) (w 0x3640c38501050a 0x2b9c2dd8874813b 0x221c44c83071922 0x223a0c3c57f0af6))))) (q (q (q (q (w 0x167c3ea83df0456 0xa1443b81870c66 0xac3ce82f1046a 0x81c3fe850f0756) (w 0x225424a889d02be 0x165c00980d9013a 0x57c44e80ad09a6 0x61e009809d112a)) (q (w 0x17fc03680b509f5 0x11cc36986d102a2 0xf444fd40b58c0e 0x35405a86aa83f7) (w 0x1b4c2c783b0842f 0x85e10b85cf1836 0x8fc269891b0a11 0x21d410b889b194a))) (q (q (w 0xb8c0c3893d12ea 0x21dc0af802b0002 0x27444a8495050a 0x165a04ec01301b2) (w 0x33c03588ad17b6 0x221c44784f1199e 0x27421e843105ae 0x27606c828510ee)) (q (w 0x36636c86df040d 0x21e42da812510ed 0x1284596869d1a52 0x226c46a86db113a) (w 0x57c177879d01b2 0xb5c0f540d98056 0xbbc3cf873d01b2 0x21d206cc15f0056)))) (q (q (q (w 0x21e42da8851028a 0xfec5b987d50d6a 0x1bfa092c4a102be 0xe44145892903d2) (w 0x21e42b78c0901e6 0x2417882030236 0x2d945738c8700de 0x1e3446787a50ea2)) (q (w 0x215c43a8ccf19ba 0x23d45b8888f1096 0x18fc32183e107be 0xac09286470c72) (w 0x1284142887702be 0x227400085011a56 0x4c04e80d90db6 0x21e40aa871081e7))) (q (q (w 0x8ec0298b650e3a 0x46c09e8277047e 0x1d4435a880d05e2 0x1a7442b88510f4a) (w 0x15bc2be88991a76 0x2fc004802306ea 0x10c1e788ad0502 0x223c66780cf00de)) (q (w 0x10ac21e8431110e 0x34ac44e84a101e6 0x35428086db0dbe 0x444015800107ea) (w 0x364142887702be 0x21d205fc013013a 0x136c014806312f2 0x1ad444780dd10a2)))))) (q (q (q (q (q (w 0x21dc06a822d0456 0x2b424a82d7050a 0xa611a889502be 0x55411381f9048d) (w 0x1e343a8828b0236 0x2dcc42588570c8e 0xa2031cb2d0ce6 0x18c43c8a9b0c42)) (q (w 0xbc428783ab00fe 0x1f6c39d87fd09a6 0x81c05686070f3a 0xac171889d0dea) (w 0x125416b80d902be 0x78c1194029912a 0x1b5c43c85ed0036 0x24f443b811118c6))) (q (q (w 0xac17887a10002 0x3bc0a084d302be 0x1d2c4018203121a 0x224178879d0f46) (w 0x1b644ba889b10ea 0xb5c44a84950052 0x3641428877017e 0x274009815f0056)) (q (w 0x6e09182ee8027 0x5dc039810511a5 0x192c36f899e80c7 0x6da03fc01300e7) (w 0x21ac33988790552 0xac44a819b11b2 0x226009807f0cba 0x20343d2885105c9)))) (q (q (q (w 0x25204ec02b1026 0x1c4c07040958056 0x8ec01b88ef10ae 0x15a201bc02b05da) (w 0x1e7446788d51b4a 0x5640b480370f36 0x150c1878a09012a 0xde2b88529013a)) (q (w 0x8fc4358b5d10e9 0x1e9417782ed02be 0xdc1fb869d10ae 0x68c2248429066a) (w 0x28246248543110e 0x193c01585290ae2 0x197469d889909e2 0x22444d809d0cc2))) (q (q (w 0x235c34e40378026 0x22540b6849305de 0x22401b802b1a76 0x227400986610cba) (w 0xc1201bc0130cba 0x17203fc03700fe 0x34e202ec07f006e 0x225444383071372)) (q (w 0xf440858d7880ff 0x36a432c889900fe 0x1cc303832d112a 0x17444e803710ee) (w 0x2272039c0130c96 0x268444e407f9566 0x22602e80130c96 0x1c6407289c70061))))) (q (q (q (q (w 0x2bdc0b685410a7e 0x25c44d889507fa 0x97c0d88d9d113a 0x9bc13a81070c8e) (w 0x22c445f873d0ee2 0xbcc3ce879f0f42 0xac43b807f0112 0xdc20a80130c96)) (q (w 0xba201bc07300ba 0x221c32582830dbe 0x198444c84d30616 0x9a40098037111e) (w 0x223c21883df09da 0xdc325828300d6 0x192c36f86d30026 0x71202ec8770026))) (q (q (w 0x1ce43c82a91122 0x66c46c886b0ce6 0xc14348802b112a 0x264001405d80ba) (w 0xb84478826504c6 0xc3c03987d50ce6 0x14a42b88c490a86 0x226c04e88991bba)) (q (w 0xf7c21887d510d6 0x198469d8037111e 0x21dc009805d0d22 0x1764cb88768007) (w 0x1b42001c0130006 0xf7c36f8c2904d2 0xa0c035888f0862 0x1ce01b80130c96)))) (q (q (q (w 0xc12044c7d90839 0x1ce001826700e6 0x13e039804f0005 0x134c0fd830b110d) (w 0x1b6461486d31836 0x222039c28304ae 0x22632586d309a6 0x4c03f864b00e5)) (q (w 0xdc447804f113a 0x1b4c2698ac880e7 0x223c36c8073112a 0x13c045864b113a) (w 0x1ce00980370006 0x21d404ac2af1b41 0x202467d8cc710f2 0x22c06a80890ef6))) (q (q (w 0x192c447843107be 0x57c10e886a8113 0x28f45658ac702a6 0x22204bc88f01aa) (w 0x4c001807f0db6 0x1cc44d804f113a 0x5b4149404f806e 0x13c17988950f3e)) (q (w 0xdc001888f0862 0x1b7c0f740038056 0x13e3308898806f 0xcca01bc64b006d) (w 0x10c0fd857f037e 0x10e12b806b17b6 0xcf40218a43110d 0x10c420a83f50cd2))))))))) (q (q (q (q (q (q (q (q (w 0x1b7c14183d3006e 0x2dd402786610c96 0x1ff4183855c806f 0x134c4418be9110e) (w 0x192c3698bd3084e 0x225424982d7009e 0x333c142805d006e 0x10e009800316ea)) (q (w 0x3242039c45f1b4d 0xafc44388750b76 0x21ac11581b70afe 0x333c12b80430052) (w 0xdc44a804f0d22 0xc142805d16ea 0x134c62c40438026 0xdc44a864b0da6))) (q (q (w 0x223c009828500ba 0x2842044c0030086 0x8f4186830709b6 0xfe45f4850f046e) (w 0x1e9435a880305e2 0x1a7442b885110aa 0x21ac5b188750b76 0x223c1ef80890052)) (q (w 0x22540b684930086 0xac303803705ae 0x13c142805d0d22 0xa6001801316ea) (w 0xae009864b133d 0x25c414b82a90219 0x8d41288276806f 0xdc43c867303b6)))) (q (q (q (w 0x2b340df837f0b32 0x33c2f681c70c02 0x223c44d821319ba 0x223c667802b00d6) (w 0x1a4469d864b0002 0xa4330828500ba 0x1404001801316ea 0x2940d788788057)) (q (w 0x1f544358b630c96 0x1743488d3b07be 0xac2188661050a 0x4c5ba80290002) (w 0x134c369402b8006 0x1a7442a880317d2 0xac44a86f50926 0x2dd433080291a76))) (q (q (w 0xc142805d0d22 0x227c17180130c96 0x6ec01340038002 0x34440034013806a) (w 0xa63f38b690496 0x402015cbdb0bc5 0xc345ee403789ee 0x1760d68b4a8087)) (q (w 0x23a4044c8c70415 0x221c44c85bb035a 0x211a04cc57f0af6 0x17fc12b809d952e) (w 0x2963688c290506 0x12ec09a40ad8d16 0x3664828006817f 0x16ec070c1ad0415))))) (q (q (q (q (w 0x22c4320826e81e7 0x23a2080c79d123a 0x1e7448e88b10c82 0x4162dd8d9f047e) (w 0x1042083c67f1b5d 0x42e44c81a30c6e 0x165406784fb0dad 0x12ec26284b30702)) (q (w 0x222c32b85270216 0x42a091c0cd0006 0x1a1c1c084c50a52 0x22642dd81230d12) (w 0x30dc33988ad0382 0x198c05c88790502 0x42e001888b0e12 0x20b2056c57b0159))) (q (q (w 0x15f430a888707aa 0x20642b141238ade 0x18540ed88310c7a 0x2fc4438575066e) (w 0x2b444d85b5047e 0x267c368888f0bda 0x21dc04580031116 0x225443a889d0216)) (q (w 0x364c19d88fc815b 0x43a05fc44309e2 0x237a087c6b70c0e 0x4d642b81258f0a) (w 0x226c2da813d8d2a 0x21e41648673021e 0x42c43b82e3015a 0x2b644a8875113a)))) (q (q (q (w 0x1e7445888d5181d 0x5162da82f5021f 0x15d419b88150c29 0x3620c3c88f110e) (w 0x48c63c81870726 0x5640b487950462 0x197c43b808b028a 0x223c44a80031116)) (q (w 0xbb206cc2890b6a 0x21dc35b80d9021e 0x222c44a80bf0216 0x36644e85b50006) (w 0x21e4087c6730279 0x34ac13b85b501b2 0x42c43b86b7015a 0x367a056c875113a))) (q (q (w 0x3662da823f0202 0x1e946108baf0839 0x1a5442588570fb2 0x5b404586410c8e) (w 0x2ebc6364123886a 0x1e7c4288c210d2a 0x9bc3bd88b70fb2 0x22c11e82370246)) (q (w 0x2fca091c43502da 0xef2080c1230202 0x1f2421080e3068e 0x143428484870f76) (w 0x1e0c3ec89f31006 0x8045ee8a310ef6 0x5b4045823d046e 0x16fc2d5843501b2)))))) (q (q (q (q (q (w 0x1ef43388bde8247 0x1e7445888d517aa 0x16fc0918bf30e1a 0x223c21a81010b56) (w 0x31e40b6828919ba 0x21dc06c889b0af6 0xc445889d0216 0x15ec63c8cdc827b)) (q (w 0x1e7c09c8928828b 0x1dec45b84870f1a 0x8045ee89c91232 0x974339823d046e) (w 0x2f7a09cc5bf0b56 0x1e7445888d517aa 0x10d409c8bf30e1a 0x43c2d58145111e))) (q (q (w 0x226c09e88790ce6 0x222c056816d01b2 0x227408588770006 0x352442b40ad90ea) (w 0x15ec1df89670346 0x36409e889b10f2 0x131425988950702 0x42c43b84830976)) (q (w 0xc445865f113a 0x1a1c4ec813281b3 0x36405686530d12 0x21d4001888b0cbe) (w 0x9dc2f68ac4815b 0x10544cf820d0426 0x36644a88750d6e 0x82c19b816b1011)))) (q (q (q (w 0xf0421588870ae6 0x17b4095817716ae 0x9dc11f86d11136 0x4ce44a88750d6e) (w 0xbb209cc1ad1461 0x1e7c10282f501fe 0x4e43c088b70eda 0x1adc06c888f0266)) (q (w 0x6b42dd80031116 0xa2443a810b10ee 0x26fc4e440d9913a 0x36443c867301ff) (w 0x42c43b81ad0b76 0x9d206cc875113a 0xd4c1de4133835a 0x2922071c0e30a1a))) (q (q (w 0x38c21f8311001e 0x1eec3de87c90f52 0x18f433884970a92 0x8dc3ca81430c82) (w 0x1a545fa869d047a 0x1e7c4288bf31842 0x27ac4f98803118a 0x4cc3c18781116e)) (q (w 0x3640b68105021e 0x6b42dd80030d6e 0x42c43b80ad1132 0x21e206cc875113a) (w 0x364335868b01fe 0x2b444c85bb035a 0x21d444e810b10ee 0x22e46148ad0815b))))) (q (q (q (q (w 0xdda06cc67f0db6 0x2612071c67f0562 0x2dc43b816d047e 0x21e444a80031116) (w 0x41c44d80d901c6 0x366001888b098e 0x306c2e284ed00c5 0x18e36d867f0506)) (q (w 0x23140318c491135 0x167c43c89c90f02 0x19fc36d88b905d6 0x6b4001888b0cb6) (w 0x78411f825a80c7 0xac43bc88211136 0xc44584c70cb6 0x221c18080fa81c7))) (q (q (w 0x1b4294820b0a92 0x187c30e84f5067a 0x1b6433f86d10da6 0x11745ac40ff9836) (w 0xfac01b80fe820b 0x226c36c86ab1836 0x22dc462879f1b3e 0x38c43c89c90f02)) (q (w 0x6b4263865b0cfe 0x36444c8063112a 0xc44580b710ee 0x16c41968972806f) (w 0x36444c80370b3e 0x21d4056865b098e 0x40201bc0031116 0x36dc4454063821e)))) (q (q (q (w 0xa3c4148ce6815b 0x34146e040b789e2 0xc7407c40d98cb6 0xecc53b86d081c7) (w 0x57405a864c81f3 0x198c166868b1b66 0xfa420a86b70d26 0x2dc19d40ff9136)) (q (w 0x2b620a888b015a 0x30ac605878317a9 0x1ff439d843f16be 0xe6c53740b79a52) (w 0x4ca080c473099e 0x363c44c85bb19d2 0x2dc443857f0202 0x6c3ce82f5046a))) (q (q (w 0x35407f88771a52 0x222c0af887505c6 0x226c05688950936 0x2de435889d0006) (w 0x36cc36880bb0391 0x1a4c33182cd0d16 0x1cec06f40bb87d2 0x10ac05d88771a52)) (q (w 0x2b444a849b016e 0xc44582e31136 0x2de44e886b02be 0x147c068808d0321) (w 0x225422184f10a36 0x235434e84830936 0x8fc2da82f50f3a 0x21d417180d5016e))))))) (q (q (q (q (q (q (w 0xc445886b02be 0x74c14340b7913a 0x198c66782570456 0x3fe09a89668177) (w 0x1c3c45b88551a4d 0x1e5409f88a30e9a 0xbd411e823701fe 0x21dc694801b0f3a)) (q (w 0x226c695849b0176 0x21d4001888b0d6e 0x2dc44e886b02be 0x40633180a88177) (w 0x120c0808c0f10ed 0x1e7445888d50d3a 0x16d437a82f50886 0x2dc05d8607047e))) (q (q (w 0x57c43a82e3113a 0xc44583e910d6 0x1b446e381dc816f 0x27da05dc65b0cfe) (w 0x19fc27888b9159a 0x41e1f481968203 0x24fc0aa80f70775 0x22642d881070906)) (q (w 0x57c0b2888700fa 0x1d2c11f80031116 0x1dc43cf873d0f3a 0x21ac44d8d9f0f42) (w 0x222c34982ab10f2 0x15d407c407d8006 0x1f407cc445110e 0x22546cf87a10ee2)))) (q (q (q (w 0x226c11f867f0202 0xc44580b70176 0x209a03ec875006e 0xfa40b2888701c6) (w 0x1cf43b880f901c7 0x1e7c3d088990346 0x22546cf82230cee 0x8fc03e88771b7a)) (q (w 0x21d406a80bb1136 0xc445886b02be 0x1f601b80b70cfe 0x226205dc3e90151) (w 0x1114443894109c2 0x21d434986a70176 0x2254001888b0cb6 0x2ee36c889b0db6))) (q (q (w 0x22640d1810901c5 0x2ec43b82230cee 0x1e7c3d0873d0ee2 0x225444d8d9f047e) (w 0x2dc03e86db0db2 0x57c43a80031116 0x317203ec03710d6 0xb3434586d1147a)) (q (w 0x58c4af40b78d26 0x226419781ad0742 0x13b432b85270636 0xf4c28d84091b12) (w 0x342444c40bb8506 0x339c53f8d1910f2 0x371417440e38906 0x102405d84ed062e))))) (q (q (q (q (w 0x95c1e980e30a36 0x277c42340bb8506 0xe8404c897b0a36 0x97420483c71426) (w 0x1a1c43c8ce70702 0x2ee05d868b0d12 0x220a07cc20b110d 0x231407c8101867a)) (q (w 0x16ec0d682750f02 0x192c32f82831132 0x15ec68c809c81f3 0x152a04ec3d304ae) (w 0x4bc20d83430692 0x1dec3ec808b086e 0x41e13a8781118a 0x6b40838101110d))) (q (q (w 0x146c269809d1132 0x95c1e9811f01c6 0xf7432983eb0506 0x223c06a80f90176) (w 0x34a40918914813b 0x18e0af849b00c6 0x9d2052c57b0149 0x29444c81ad0112)) (q (w 0x2261418257023e 0x2262052c9d90aa5 0x1e0446280a501e6 0xe0412e88df0132) (w 0x1a2c344868710f2 0x221c04486510c96 0x222c171809d089e 0x226435815f0006)))) (q (q (q (w 0x22c446a8bd50fe9 0xbd433b879d0356 0x226c11f80998b6a 0x21dc03188950112) (w 0x222c17180d5016e 0x21ac0af88750006 0x227403e888f006e 0x7cc2cd8db28113)) (q (w 0x28f45bf8971186e 0x2763498663059a 0x18c69582770131 0x2274044809d10ee) (w 0x222c35b82e301aa 0x21ac0af88750006 0x18e03e888f006e 0x1044044c44f065d))) (q (q (w 0x196c25c812902ae 0x196c2c789728133 0x30dc32b8099016a 0x2dfc14081bf0382) (w 0x22204cc65b0cfe 0x22e405484111046 0x22ea044c65b0972 0x82445288a70096)) (q (w 0x7940f387691006 0x10d412d879d0f46 0x16c404488951b3e 0x226404c889b047e) (w 0x22b40e081bf0126 0x2dfc61b82810346 0x35434982ab10f2 0x19fc447815f05c6)))))) (q (q (q (q (q (w 0x226001888b0cb6 0x9d43c088c5198d 0x2b4444d8899035a 0x21d445c8c291836) (w 0x36ca04cc8770cfe 0x25fc60d83eb0a6a 0x1b442ff88c312e6 0x19fc35b80d9058e)) (q (w 0xc546cf409d8cb6 0x10d404e889b014b 0xb8c0448099112a 0x57c43a80031116) (w 0x292044c88f10d6 0x1b6444a889b086a 0x223c03180890db6 0x21d4435815f00fa))) (q (q (w 0xe4c4b04037806e 0x29cc67340638afa 0x9341e6844f0102 0x113c25d8aa680fb) (w 0x22625d81028103 0x22203ec08100f9 0x33ac6e0408182ee 0x17f444540998cb6)) (q (w 0x1764014409d8006 0xa634582ad10b6 0x36a403782471309 0x22540b6860703ee) (w 0x27443b8003015a 0xa443c82d505a6 0x236c52440a5806e 0x2e7c443825d130a)))) (q (q (q (w 0x192c34486870702 0x21e416982d5014a 0x27443b81f70052 0x5b444580370c0e) (w 0x2dbc00180ad112a 0xc056889502da 0x27443b802910f2 0x10d444a40a5806e)) (q (w 0x1bc03b8283148e 0xdc0fb8985048e 0xb54169825d0c0e 0x2a64fa812c80ef) (w 0x12ec0bb8c2900b6 0x1dc43b405b8506 0x21e4052888f013a 0x2d601b886b0052))) (q (q (w 0x10dc2048317110d 0x6452340b78856 0xb54169825d130a 0xe0426280b70033) (w 0x192c32986890d0e 0xc44581f7016a 0x21e4303809d10ee 0x29444780370052)) (q (w 0x335c02d40a590d6 0xb6414d405b8052 0x16c34486870702 0x5b40528b6e80b7) (w 0xa443c805b112a 0x21dc001888b10d6 0x24202dc037013a 0x17c1e580ab03b2))))) (q (q (q (q (w 0x36a42ff84f50702 0x21e434586d10da6 0x22540ca849b01fe 0x44412682e3015a) (w 0x25c3238a44814b 0x13cc0958887086e 0x35403e8ce70506 0x22c001888b05c6)) (q (w 0x17fc447809d10ee 0x1b4419e86d309a6 0x34a43fe8b4480fb 0x1f444a849b086a) (w 0x1b4c03b84d310f2 0x16c0af80a5111e 0xc01b809d10ee 0x120c05b407781aa))) (q (q (w 0x21e41c080ff0032 0x194c34586890d0e 0x222c0fb80770c96 0x57c052888f0c0e) (w 0xdc04e887700b6 0x6644e80d50006 0x126c345807d1129 0x2945b7801b10f2)) (q (w 0x27443b805b02be 0x6406a8003006e 0x10940534019913a 0x125c243834080b7) (w 0x237c07f8985116e 0x16c43c82d500ef 0x21dc369899f112a 0xc445889b013a)))) (q (q (q (w 0x12dc3a0889880fb 0x1dc45b889510a2 0xb54262807791be 0x1a2434388790702) (w 0x21dc03e866b0d16 0x222c44e889b013a 0x1d44451407d8006 0x1e5434e813f10ae)) (q (w 0xbd4285823b0c1e 0x3fc3ce87fd0366 0x134c44a849b1a52 0x25e35b86d3133e) (w 0xb5407f848300ed 0x1a2c344868710f2 0x1f443580970cd6 0x27443b80031116))) (q (q (w 0x13ea03ec89d1136 0xab40358d070102 0x67c0f640978fce 0xf9423480170522) (w 0x2f2434a87651092 0x90c3c6885100d2 0x3fc4c2877b116e 0x974339808b11be)) (q (w 0x1a616982d5002f 0x180436840a590f2 0x2b651e89708157 0x21e436880ab0b32) (w 0x21dc0fb806901aa 0x223c44e889b013a 0x1a2c052406980fa 0x7dc03e888f00d2)))))))) (q (q (w 0x227444d809d10ee 0x1f62218a9e80d3 0x221c1f284371ad9 0x16cc0de8063094a) (w 0x21443a086951132 0x3fc3bd88b70fb2 0x2254045888b11be 0x134c05ac88f0ce6)) (q (w 0x226c04e88770da6 0xb4c1c287c1113a 0x12ec03e808910f2 0x5b444a815f10d6) (w 0xc445806902a6 0x16f 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1040449),(1,5704785945),(9,7231902881003271716997),(10,257522057164194992526507319301),(11,170159960570640279224916609677866081452062),(12,77380661429853460663566361),(13,37782326356634788665139232),(15,125357748953229),(20,1148550408681398429),(21,623993417288746984702546837662),(25,7969952794534355280005),(27,1148512467342000153),(29,13221798034),(32,169337273360420),(33,2150185511194969110642602017144848),(36,77380661434358719961473197),(39,16443154532),(40,32154441122051120193086828430576803115071294349321),(45,8228216247904883810461),(46,4612235519711112503341),(49,1031448024021803172),(50,77380661434358720297017517),(51,2080833),(52,42540468503560560840754686895348514841),(57,67708037221178443036164248),(58,12986944728738331500553),(59,175119686243928021607893293675859792037750446080917534),(60,77077802497391240387190930),(61,131949919182949),(62,77380661308244735920087200),(63,16442687588),(64,1013427026697494685),(68,8301994202705876484253),(69,974901),(74,9335178518864170688664),(75,75566091937658628675575965),(76,9445872513898264363181),(78,99517412679705),(79,10537345173),(80,12147957909),(81,14295441557),(82,30907086483000495917249555018329456672),(83,972894630051160221),(84,66498963696978244131782796),(85,1153061709118570730),(86,1148535565274398872),(87,14295670937),(89,563017029738233941),(90,31790047027179550636479843573641309990454890299417),(91,42540468503563585627653819205102796825),(95,9408870925616027443357),(96,954862087519273109),(97,572025879736918064),(98,4685981957011966459991),(107,6641399885817031630873),(108,9445872513900143616188),(112,13134568224771193348141),(116,8449622213886928814267),(120,7969898772229077925988),(121,13134644785964858646573),(125,8560226109437932765329),(126,14295670948),(127,563000534916071477),(130,348491185633574653829771349999677162979480),(137,77682892889250832248914078),(140,69827377897573),(146,238048227295285),(152,38083487868849825916346381),(157,10478187529762272157722),(167,122606016749714),(170,10478164997470417035289),(183,954832948380311639),(184,1139536614571597997),(185,10805813401),(186,12953329821),(187,15100813469),(188,12953329817),(193,1052287421288837999715888357421),(197,88520954880096),(201,119311441272928),(204,9445872510601608790204),(206,140202632241263),(208,15975321748086563569699),(218,2535571103424877847793002120101892),(229,106390158035981836828803097),(237,37783433377478385121165360),(253,9445818463005349118097),(254,77380624540868924080259248),(261,1603340847750389796),(263,14160674900),(264,1080978822957408400),(265,1148555359905644630),(266,1153061709118013611),(291,4132291374184401190928),(296,71333117390393272100331653),(300,106392851332676941710557216),(309,1139539913710534820),(310,125906632220829),(330,869291496716894365),(360,5755947168026916986962),(365,1126034062966554834),(388,1531274456948473941),(401,8560320691627646886052),(416,1039907416100951914487600259102),(427,1837537374759501869),(428,6653284013773808845578436851466244),(431,8449491577607535337605),(440,574473094970082794893888233608),(444,106115020202132),(450,1765446791144415257),(451,12986944728738331992096),(454,1531272257522516045),(459,16108085419),(482,1044961021390069893),(504,8707732492637753811089),(511,38388006927212796845662253),(521,869294244891959444),(523,1253513),(534,1531277205459083293),(537,12986944728738331762705),(547,118757994471572),(550,119310501748822),(578,77380144830940816776495277),(591,117110136406164),(614,1135030266232471708),(636,9408970009756571443397),(642,140754468479133),(678,9224471045471620341970),(682,9003074086690508021924),(683,1062977070777794724),(687,1081430),(688,132504641511577),(691,31435797993673398306619428),(711,15906668771),(712,1044945627421900945),(715,140754603081950),(718,9224444023324234522794),(731,1031442525658292388),(739,72844717445319421892788364),(740,140204712665276),(754,1135039063399366828),(757,572025878663061589),(804,15790962431127678763058),(827,2398315446753187569689),(841,14295728309),(856,1153060608667254972),(858,3449173),(866,1860056472676532318),(887,103064505186860938618470429),(891,213857293451268),(892,213862125879372),(893,216056316706820),(895,47189460020232768692447889819967815684),(899,224853215133712),(903,3514653),(905,3547417),(909,3350793),(913,3350797),(916,1253462),(918,1860019084717228067),(919,1139543212245663908),(920,126035018195834416413818922),(922,9003002018649834406045),(923,15385134061506068627506),(926,3449113),(928,1711436586065731685),(929,972895731106496607),(933,3416349),(936,3547421),(938,16980074677),(940,3481929),(941,3481959),(942,6510288969),(944,1052287421288860518264385323050),(952,3481969),(953,116554742833239),(959,38388006873144859285667876),(962,3547445),(963,2398355981898612973593),(966,3383611),(968,3547451),(970,4648863265240255807504),(972,1139532766214004890),(978,3547457),(980,3252549),(981,108202698161128245614100484),(982,3252551),(986,1179780),(987,3514711),(988,11879587995),(989,216061149134924),(990,217710416576588),(992,3219805),(993,224307486343244),(994,3252569),(1000,1535796200598241372),(1004,3383639),(1010,563009331009069092),(1013,2892061),(1014,1130522268021588116),(1018,1783634368037486621),(1019,8707894651364685938852),(1025,3514721),(1026,140200350539930),(1029,3416421),(1030,3449189),(1031,3121509),(1036,3449191),(1037,7674638256168252833925),(1041,9003078578194030895252),(1043,8449599696438547857609),(1044,1153061708514549982),(1045,208915733127260),(1051,9224353927688965406866),(1062,194072191795292),(1068,210560436600885),(1079,97314295775276),(1090,1612398075925299298),(1092,8707894651364685750405),(1097,12147925020),(1105,10478313637151122890778),(1106,106389051204313617468227613),(1107,106389641527145573267013661),(1109,196819360079945),(1110,12148056210),(1112,3416373),(1114,208915598770235),(1115,3449141),(1116,9445872513899808170197),(1117,3911115109376611991556),(1119,3416405),(1121,139103926198485),(1122,3481957),(1124,1391660667127463961),(1126,844309262526098174556393177117),(1127,3383655),(1128,2941285),(1130,3416445),(1134,846776247359053957),(1135,169328750559285),(1136,3514709),(1137,3121461),(1139,106115556941882),(1141,106390084249006641569333277),(1143,2656538328690782707716),(1144,15237560108916392214578),(1147,2793781),(1148,208923115102330),(1156,3383679),(1157,73753182891143744342753413),(1160,2576168112700828914875934930878544),(1164,37783433305411993916342304),(1167,125907571703941),(1168,9408979022453853921461),(1169,9445872493554614640766),(1172,3911115109377417396240),(1174,1531274456680013849),(1176,2576168112700718175857000131002448),(1179,119310501748820),(1180,119310501748832),(1182,16980598910),(1184,111225344823623436009480237),(1189,1531271707766587417),(1190,10478313637148908298252),(1191,139105067049173),(1192,574473094970082794893887996036),(1193,9003002020299303198868),(1194,70126110063690805182267524),(1195,3023205),(1198,2924885),(1201,106389051208817216625811481),(1203,208915598639163),(1204,486444290932383817),(1205,1711436586065633325),(1208,140200283291802),(1209,9445881522748867313884),(1210,16980025517),(1216,13208400242012389703750),(1218,2398342472750139310112),(1219,99139628415845147576156228),(1220,132506520494216),(1221,1715941284600332347),(1225,16980598988),(1228,1126003273486311583),(1230,8560226109437932511365),(1233,134155788001428),(1235,4612122914324245553177),(1240,208915598639155),(1249,208915733127276),(1255,1062978720045375689),(1256,134153036538002),(1257,1253520),(1260,1053968221517553861),(1263,14966726817),(1264,1098984424501321892),(1266,140750441619601),(1268,846779545692635282),(1272,73753035317191153861034117),(1273,3514649),(1278,1130533264211648676),(1282,55531176370249),(1284,1603340847750488137),(1285,106389641527147773028802592),(1286,9003042556543501631629),(1287,15369470133),(1294,77380144848956864352264368),(1296,106389641527147772021833753),(1297,2361403943108284235792),(1299,37783433377477285340905520),(1300,93091900210724423774674980),(1301,37783433354950490037330002),(1303,126033911292098154231930916),(1305,1531291499445813333),(1306,12544348973408136634450),(1307,3652860692347027234834),(1310,14362566808),(1311,8707908163812029923461),(1315,26598434305576367502336008),(1316,2066274054525658800136),(1317,1711437685778554909),(1318,1711436584387567645),(1321,27808540860944495961088050),(1322,140754468479149),(1326,169328750534692),(1329,7674638256168789745804),(1331,111225344855152483302449200),(1332,12618104419557713813574),(1333,12953460894),(1337,77380661380310575825158317),(1338,9445818464105129156753),(1340,38387305910397901178519568),(1341,8670816494188376588434),(1344,129205234262189),(1346,972888031169290388),(1347,4612235508165368258642),(1351,130307900014779),(1354,8117414157133615882380),(1357,140203706269883),(1360,14021056788618216669269),(1361,196821105123429),(1362,1148550409084076192),(1367,1531274456747122707),(1368,38387490386850235575287824),(1370,1612353544563269702),(1373,1837526928593756245),(1375,1720444884227702843),(1378,4169459612146263785517),(1379,292182262275129503885996326937),(1381,117658348617877),(1382,16108085485),(1384,139104127590618),(1388,29318849481639955976855577),(1389,38388006895683750492110877),(1392,141304359002208),(1396,1531277205727543381),(1398,1720444884832100446),(1402,462831209933008321182565088547112686452765),(1407,9335178527112722612397),(1409,866660789736636188410354769950),(1410,1531272257522507853),(1416,1139541013557977306),(1418,9445872513900143747292),(1420,1531272257522401299),(1428,108211478959937665010163782),(1430,1711436583582261277),(1433,4612082381928404574237),(1435,32039854976014855776124937),(1436,15302680747),(1437,911158025053409143214804697118),(1438,871547570758171727247049990169),(1440,2535603290470878943056946906439748),(1441,454916894987313225),(1442,106390084249006641569308697),(1443,37783433377478385121165392),(1444,14093884496544365551703),(1445,563017031214735396),(1446,11074216085),(1449,3911101602428839280644),(1450,1130522268021661844),(1459,16174686366),(1463,2398355985198490230816),(1467,75565907375628004613144722),(1468,495453139454566473),(1469,10330613578823473799193),(1470,139103590424757),(1471,14295670933),(1474,2810197),(1476,572019281593294921),(1477,29319919509904116838572061),(1490,13208400242012188237897),(1498,309521886043776935682948923472),(1499,99136086568924852018290696),(1502,4686036006805303001136),(1505,563017030140878933),(1507,8707908163812835532964),(1508,208915598811243),(1512,65289410742128095838478472),(1515,93089354384378772953628676),(1517,132504641372318),(1518,32040113316027771239383056),(1520,208915598630941),(1526,572025879736918052),(1527,140750441807905),(1537,9335115478367811158212),(1542,972864940955304072),(1544,106390158035981287140098077),(1548,1153061708044705996),(1549,139104396091610),(1551,15369281682),(1552,11806208975238309609497),(1554,12544348967910376710169),(1555,1391681010508955733),(1556,140754602959067),(1557,84628054328774576381829125),(1561,1044945626281050265),(1562,1612353545368879205),(1563,117112149811348),(1565,37783433305411993647423513),(1566,17047609581),(1567,9445881521096176828560),(1568,1204368),(1570,572025879736918108),(1571,9445818460806795624557),(1573,4612194980716524265542),(1574,140750441808029),(1576,37783433282890696774557732),(1577,106115489988765),(1578,106115422879901),(1579,117110941851805),(1586,4612235505966143651869),(1589,4612172460519364141138),(1591,1044961019443609733),(1592,1031438677367636101),(1596,1044961021926809733),(1599,1098999269653250195),(1600,9003033546046249140372),(1602,1044931882184147077),(1603,127554959843461),(1604,1126034063302156498),(1605,553999934677508166),(1606,37783101313559911037378585),(1612,134152566505618),(1614,1387164214527172653),(1616,508962286787248173),(1617,2924887),(1619,37783433354948290946965533),(1621,15237542081323072151622),(1625,107598235323386772274618404),(1632,71335257302781114094747788),(1634,1044941227429077125),(1635,1603343596529295405),(1636,9445872506201146138781),(1639,1761424),(1641,2892085),(1643,14295474325),(1644,9003074083391570256068),(1645,12544240882069076066377),(1646,1761412),(1647,945889557857612062424340037719),(1648,76473007546184552854880396),(1650,14429593737),(1651,128657961754837),(1654,192966572523524),(1656,134152566505605),(1657,134152566546565),(1660,139104127500461),(1662,9445872506202085826686),(1663,130307900006554),(1664,4612235505416387764253),(1670,2535603289261842402443279603408941),(1671,70428120319816607775465673),(1673,1148550411903025345),(1674,37782658542155948097970221),(1684,1878069770264707125),(1685,141295700803680),(1690,2080887),(1693,138554573095021),(1696,1253508),(1708,1031443075414147225),(1712,869298093987963033),(1713,1711436586065731629),(1714,1711436585461456925),(1717,309519165997558260570410696731),(1723,121504357056540),(1731,1044961019443749000),(1732,9003002018649834406021),(1747,999917878962176200),(1749,972888033719427172),(1750,13023815695588877860917),(1752,604185469781303717547316846740),(1753,1148552060566388923),(1757,810733705035423876),(1764,14429888677),(1765,106389641527145573804253216),(1769,3925407571192712095129380951661937186568405022),(1774,1753207),(1775,1148547112965415122),(1776,10330428909796664221713),(1777,140203907703006)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s1453876 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3fc05a84630949 0x1a1c1c08383016b 0xe143e0807d016e 0x224614887905a6) (w 0x5b443588950976 0x222c034815302be 0x226c04e88770006 0x126c00d4069913a)) (q (w 0x13c4435889500fb 0x16e001888b00b6 0x444b880ef0229 0x128c05588bb0b32) (w 0x9bc00d825f04c2 0x25c435878717c2 0x1b443698bc900b6 0x1a2c3a588b111aa))) (q (q (w 0x2dbc17788790f3a 0x27443b80031116 0x64034889d1136 0x35ac34a401b806e) (w 0x1e7c428828d05da 0x3fc3bd88b70f1a 0x21e412e867311be 0x21ac44a805b8112)) (q (w 0x54c0af815902da 0x6444d80690036 0xdc44e809d10ee 0x237a00cc0031116) (w 0x221c21f850719a6 0xeac31584d30afe 0x225453985ff1052 0x25cc45c84831186)))) (q (q (q (w 0x57c32d85d7049a 0x21e435b892310d6 0x222c33f8099055e 0x173460c401b8006) (w 0x19fc32d80651172 0x230c024838080cb 0x6ec12840498cb6 0x13d4644804880d3)) (q (w 0x1b4c368865b07d2 0x18442a540978cfe 0x23140d8800f0a1a 0x1e0412188ef1006) (w 0x237c4c28a470f06 0x177444c8105067e 0x1244b983eb0b3e 0x57c32d80d51186))) (q (q (w 0x97435b892310d6 0x25d443b801b1136 0xabc43c82d505a6 0x19fc36984d30132) (w 0x225404b888f086a 0xc445801900ca 0x11c10f400f806e 0x9d408d82350346)) (q (w 0x1e943c2875105ea 0x25cc2418509100e 0x10d400785cd0b32 0x1b4c2698097111e) (w 0x57c33f865b0da2 0x225435b892310d6 0x21dc001888b00ca 0x2b6401b801912ea))))) (q (q (q (q (w 0xabc43c8065112a 0x19fc4ba809910ee 0xc44580370032 0x237c4718740801f) (w 0x29c44c88790ce6 0x29200cc443017e 0x7dc00c888f0102 0x21dc001888b10d6)) (q (w 0x14a00cc89d013a 0x1c7408b81150946 0x343ca86f7027e 0x8ec121825f04c2) (w 0xbd413a826f01b6 0x1e943c287130ea2 0x6e03180e8801b 0x4fc08a800b00a5))) (q (q (w 0x11e11d82430f2a 0x110402383510c2d 0x1c8c4f9870f01be 0x292413787c30f06) (w 0x1fd432084a30f8a 0x226469d87410d3a 0x2f845e488390006 0x11e44e800d10ae)) (q (w 0xa2402381bd0035 0x21dc001888b03ee 0x11e20a8501013a 0x22dc251848f0681) (w 0x237c16a80ff130a 0x84c2f680468093 0x21e428086b7082a 0x27443b80190092)))) (q (q (q (w 0x90c3ca4047913a 0x12400640538476 0x10dc0318886801b 0x191c34a8ac71a76) (w 0xc2032c89d0c82 0xe5400587c30e36 0x37c08a8117086e 0x9bc3c189f30e1e)) (q (w 0x6f469d400b9492 0x2c32080650d2a 0x90c029813f0286 0x12404580031116) (w 0x3442b8bc917c2 0x2cda005c89d03ee 0x128c06d825f04c2 0x22c4694873d04de))) (q (q (w 0xbd433b879d0f3e 0x215c5e48be10016 0x64023888f001a 0x1adc28086df1a56) (w 0x3c04e887703ee 0x3782005c89d006e 0x26143c1824713e6 0x27443b81f711be)) (q (w 0xb8c37a8607006e 0x3616a82d3001e 0x1bd4435802910f2 0xdc00782e30016) (w 0x1c409f8bd68033 0x9d44a688a30022 0x4611487850ea2 0x1c3c4a681311145)))))) (q (q (q (q (q (w 0x215c4d8826f0f06 0x1e7417a82290022 0x6424d8d2901fe 0x21dc35b800b112a) (w 0x2e44e8037013a 0x34ac03b8017111d 0xc445850119ce 0xb4c16a800d0cd6)) (q (w 0x1a24343868b10f2 0x227404e88770016 0x3c35b803703ee 0x16cc05f80b48017) (w 0x22dc42886951a76 0x2254435888b11be 0xe143e0889d0ce6 0x22436f887905a6))) (q (q (w 0x5b443588951a56 0x1adc005815302be 0x27443b80031116 0x6d2005c037001e) (w 0x10dc615886b17c2 0x6c443888f0102 0x68c34a8d3b00c6 0x9d4320825f04c2)) (q (w 0x2f2444e81f704de 0x1e7c45888d50e7a 0x2dbc61088790f3a 0x27443b80031116) (w 0x1b7c005889d006e 0x1adc00785011a56 0x56402d886a801b 0x34ac006815302be)))) (q (q (q (w 0xc44586b70a02 0xdc007809d10ee 0x21aa006c00b113a 0x2dbc43c802900fa) (w 0x3444a86f502da 0x227404e88770016 0x2e007803705c6 0x360058975006d)) (q (w 0x2a0446181710a69 0xfa432d82af1b66 0x10ac22282588023 0x1fe42748cd7081a) (w 0x90c3c187071006 0x33e4230898511be 0x21ac6bb82c50d66 0x196c33f86910d6e))) (q (q (w 0x222c1f484151136 0x14200bc2d505a6 0x1e0c4018a0b0912 0x9740b688df148e) (w 0x180436b4019887e 0x362406780bc8037 0x35400c8887088a 0x222c1f4841510ee)) (q (w 0x196c35b81110006 0x5c16a82d31136 0x21dc445801110f2 0xa6001889502da) (w 0x10342228019110d 0x226c32d86b70052 0xb5416983e9082a 0x222c0088879002e))))) (q (q (q (q (w 0xc44a816d10ee 0xa61bf86008033 0x6636c86db0031 0x1fe408b80f71ba5) (w 0x1e0c383870f1006 0x160c4c288df0486 0x5c00c84831186 0x226c35b82d305aa)) (q (w 0x1b6c44a816d0db2 0x222c0088879082a 0x225456c88770006 0x222c00888790db6) (w 0x252008c8770006 0x232446f40178cfe 0x2254447843502da 0x35400b887910ee))) (q (q (w 0x2c36d800d0022 0x1552005c037001e 0x8544b8400d8b96 0x15ec0ef400f8d16) (w 0xdfc16d40118382 0x165a00bc4fb08f2 0x1a2424040198dea 0xdc6f18380806f)) (q (w 0xc5c00b80198032 0x1c06680cf08ba 0x30dc0df840d0822 0x474093817302ee) (w 0x198c13f82810586 0x34a023c0b918ae 0x12cc01b40498292 0x377c1c0403787d6)))) (q (q (q (w 0x3262028c4c50966 0x165436b40538cc6 0x1a1c0678657002e 0x14402980cd0702) (w 0x12cc25d80b90cc6 0x14605c8c37098a 0x10446ef84f90cad 0xdec02380a880a7)) (q (w 0xaa4028801f065e 0x198c140802504fe 0x48400c401f8172 0xd840e780170122) (w 0x1b42228367089e 0x11c61b80cd081a 0x315c00f83170076 0xa0413f82c300a2))) (q (q (w 0x14a00bc0b90cc6 0x5c2a8803b07da 0x2e4331828100a2 0x5c61b8410802f) (w 0x5e05c866300a2 0x17a200cc57b0909 0x1b0200fc37b06fe 0xee16e828b045e)) (q (w 0x2602023cc810fed 0x50436140518bde 0x1082029c2df051a 0x2354550405b89b2) (w 0x16d434e4063917e 0x1c60b08ada80cb 0x68c0d6886f03bd 0x1f644848cde80ef))))))) (q (q (q (q (q (q (w 0x3224368407d8cce 0x234410540818d0e 0x253c06c40899156 0x19204ac65b0332) (w 0x70c66240658936 0x19e40f38760812f 0x2762be8a3e8133 0xdec039802b0449)) (q (w 0x29ec086814f03e6 0x63c067829913d2 0x333c0688a6b05f2 0x1ce24a89628057) (w 0x31ba052c1a30efd 0xa8c6b040a78072 0x2ae15282fa8153 0x1b8405ac9e513a5))) (q (q (w 0x18c461e81fa816f 0x2ca05cc3d10afe 0x124c4b340b38ce2 0x100c20280ec8177) (w 0x19fc36e86d2817b 0x3663398d62817f 0x29e206dc80f0e81 0x1b8436940df80a2)) (q (w 0x3a632e892081c7 0x28aa07cc29f1009 0x1a6a07fc6410c8e 0x238442881019466) (w 0x3fc1398783116e 0xf4407d41038942 0x266417c40fb8afe 0x1364038410580da)))) (q (q (q (w 0x41e1298a6280e3 0x4263ec88cf1651 0x19a45348ca31411 0x5e4223410b866e) (w 0xbe435382fe821f 0xa643dc82fc823b 0x2ae34282a50156 0x47e25087d11849)) (q (w 0x233c65583ad01bd 0x212c5a382390482 0x19b44e185f3177a 0x37e19b85750b6a) (w 0x4862ba83371915 0x402091c57d13e1 0x40646a88bf0942 0x1eac0f281a70341))) (q (q (w 0x3fc40b830f10ae 0x2d046868a2b0d36 0x16ec33984a10202 0x7d410f40ff8a52) (w 0x49e2bf8c328203 0x4a612482b305f5 0x21f2095c437176d 0x95417d406780ce)) (q (w 0x19e36c8066825b 0x2252097c44f1129 0x1b8c44a41318dd2 0x4d625c88948267) (w 0x225209cc4511129 0x12ec44a413d8dd6 0x51625e8894827f 0x22520abc4f11129))))) (q (q (q (q (w 0x13bc44a415989da 0x57e1e7889482bb 0x22520b1c3d31129 0x110c44a41658a2e) (w 0x5ae0c6889482d3 0x22520b6c4ab1129 0x5f444a4171895a 0x5ee0bd889482ef)) (q (w 0x22520bec18f1129 0x147c44a41878a36 0x63e2908894831b 0x13ea0c8c5010999) (w 0x140427e41958a02 0x66628083da832f 0x1bd20cdc50107ad 0x140422e419f8a02))) (q (q (w 0x6be28084ca8343 0x117a0d8c50108b1 0x140422b41b38a02 0x6de28086ec836b) (w 0x41a033c6e700cd 0x199c02d41078312 0x14e33c805280b7 0x1ac201dc6790075)) (q (w 0x5dc0364145828a 0x277c56686d48313 0x3a417d82fd04aa 0x142074c2b70dba) (w 0x1fbc3d687bb0672 0x18620e2c4e90fe2 0x4b20e3c5f50472 0x11fc32b412d8dc2)))) (q (q (q (w 0x57c1b641c988fa 0x7863418ad083bb 0x156a0f1cad11805 0x194432c81d31622) (w 0x78c340868313b2 0x1a0434189d90ca2 0x41e08389d283c7 0x21f20f2c2b704f9)) (q (w 0x24f4000887716fa 0x24f4000887c83d3 0x4c45c4855e83d7 0x36b403941ed910e) (w 0x99c1d9849501ae 0x169439841ef887a 0x190c1f088bb03ce 0x2c641fe81ab034a))) (q (q (w 0x97445888bf04e6 0x337422d818683cf 0x79c42e86bf09a6 0x41c433843d03de) (w 0x17cc443808b0cd6 0x21ac15d88751116 0xc9c0f68cc90d62 0x28341808399073e)) (q (w 0x226c2ad89fd0706 0x1cbc0f58ad11326 0x24f434186510cb2 0x7a4342887903c6) (w 0x5160988144830f 0x2a520f3c1c1030d 0x7bc620886b030a 0x226c443810710ce)))))) (q (q (q (q (q (w 0xc641cc86b100ce 0x194460183a3073e 0x1c0f08145127a 0x61c0f1888b0386) (w 0x61c0e981e710ee 0x95450e8c02820f 0x5160f086510af6 0x2e920c2c31919b1)) (q (w 0x337444785750be6 0x22c139877b119e 0x21dc44d888704ba 0x70c0a2818510f2) (w 0x24f434286510cb2 0x1a840f081870346 0x7ac0f38993020e 0xf7c21783fa820f))) (q (q (w 0xfac0b68826828b 0x616043806c82db 0xea419880251981 0x30f4319418780be) (w 0x41c58a41e18c62 0x5dc0be806c83c7 0xdec1bf85e283cf 0x3d407b88ba83d3)) (q (w 0x3de5a9841c81eb 0x7920f5c2570171 0x213447541e58cba 0x15c11241ed8936) (w 0x1be438b41f9849e 0x95409e82fa8403 0x5dc53582fa8407 0x48a102c13105fa)))) (q (q (q (w 0x1f6402d41238386 0x82649c8a84840f 0x5ee0c5817b00d9 0x197c0e18329008d) (w 0x82e3398bc2808f 0x24dc43c888f113a 0x84e2508062841b 0x65210ac0a31115)) (q (w 0x85e32b86d707d6 0x652023c047000d 0x6c0db421d88e2 0x87408e86510a66) (w 0x197c02380bd0ab6 0x17cc5bc401b8272 0x227c44d888b0aea 0x4f409c8887111e))) (q (q (w 0x6a023c1930266 0x22ac44c857b11f2 0x2f653581df111e 0x1b842cf801b1a75) (w 0x1edc02d889f0d2a 0x322c34880bd103a 0x223c19b81091096 0x29ac0ef856f1bba)) (q (w 0x6c2c040bd8856 0x2f444e86e70d4a 0x77c17c8887036a 0x32407580e714d6) (w 0x11c0bc80cb018e 0x17bc2fa80428037 0x1ad420e8c3507f2 0x212c42887d9119e))))) (q (q (q (q (w 0x21d444e849500ca 0x15402b86dd10d6 0xd940628027113e 0x331444d806f1132) (w 0x2f6c535806d123e 0x31c06480e7000e 0x377449c80450856 0x24dc22683df0196)) (q (w 0x17ac10a401b8036 0x6c08780cb111e 0x1f43e64043913a 0x226c3b9886b085a) (w 0x1b9c0518215013e 0x32c44784d90086 0x221a021c01b021e 0x12846808c451b56))) (q (q (w 0x227444d886b0cda 0x4f40988215013e 0x32c447833d0086 0x10e44f801b021e) (w 0x221c6358d591a75 0x1dcc1ef8bc30242 0x28c10a889d1136 0x10c37081330dba)) (q (w 0x43c065833d111e 0x221a00dc0b50036 0x2d340764043940a 0x105c0bc80478036) (w 0x14a42b98cb280fb 0x2d619b8a691946 0x3cc44e86e705fd 0x16c44d87db1016)))) (q (q (q (w 0x5e40648a6b1712 0x4e44568877066e 0x307c44c80b51116 0x10ac6ee888f018e) (w 0x6ec43a807d0346 0x16c4044405b8036 0x16c44f80b71136 0x223c0d181bb10ea)) (q (w 0x31c00d8c1f1132 0x16e06580c7000e 0x1140b58939008d 0x10b45c2841c808f) (w 0x3774023877309b2 0x32c447888b07be 0x226a03ec05b110e 0x1f4c05b88c5198e))) (q (q (w 0x11c03e842d113e 0x221c065888f1116 0x2264456887700b6 0x6ec43a886b183e) (w 0x11e00d80c7000e 0x11c0108453021d 0x16c443801b000e 0xaf4106401b818e)) (q (w 0x3b410480cb1ac2 0x32453580a90302 0x6c02d8887008a 0x10b200dc01b013e) (w 0x97465040478f9a 0x1f63368c5080b7 0x160200ec01d1035 0x2e1421640a982c6)))))))) (q (q (q (q (q (q (q (w 0x2de01c8c84816b 0x1b5c54d868703e9 0x32e3318cf0817b 0x33c205ec3970179) (w 0x29a075c0b10cc2 0x23c63840a78af6 0x255c663408f923e 0x15c00940f39282)) (q (w 0x36c2a1410f8162 0x15c429485ad0ce6 0xa640a780bc81b7 0x402090c68b052e) (w 0x17e1be83a100be 0xcaa080c65d19e5 0x6a437f405f80be 0xca40e1802682d7))) (q (q (w 0x3ec0128bda82f3 0x2440af80a88303 0x2a61258c8700ae 0x8020afc0c7000e) (w 0x5141c6802f091a 0xeac3d787cd06b6 0x10bc2f780910212 0x2402b886b066e)) (q (w 0x221c44d83df16f2 0x28c4458007013e 0x6f40ef856f0afa 0x3b4063815f1312) (w 0x21dc045872901aa 0x261a017c24b00de 0x15c00980910602 0x92c06380e7000e)))) (q (q (q (w 0x57e08487af0856 0x15d439483370856 0x221c04589891136 0x281444c41939272) (w 0x4e444587290326 0x21dc0178939110e 0x63a017c17b13a6 0x10b20c9c15902e2)) (q (w 0xcc10a87730dde 0xd8c1b481670026 0x23c53180a90756 0x21f41258057190e) (w 0x105419e80390036 0xca054c9d30e52 0x321c2b7803902be 0x1ca419b84151bba))) (q (q (w 0x424023886a82bf 0x222c0da80ed013e 0xe4017875d02be 0x37744e98c870ade) (w 0x221c3948337082a 0xa9c065805e808f 0x237405080eb021e 0x6ec4e9824b008e)) (q (w 0xd946434047800e 0x1844e980ed0026 0x11c054886b013e 0x4e06380070072) (w 0x19ec6e585f51251 0x1ffc26d84d50aca 0x1ad45c588cf11e2 0xf7c12e842d0f9a))))) (q (q (q (q (w 0x29cc67e8380808f 0xc9416586d90bae 0x23402b80270b8e 0x5cc05b858113a6) (w 0x17e06580390376 0x28c02f824b13a5 0x6c43e8001113e 0x222a02fc5370026)) (q (w 0x2863948061940a 0x134c36986211535 0x274c6438b430b02 0x17c065868b005e) (w 0x1ca429b80a10146 0x6c43e8001113e 0x274a02fc8870072 0xe4051817900ae))) (q (q (w 0x2a6466842c8143 0x226c3ae80a11116 0x22640758989005e 0x54c394888700be) (w 0x4c01c817310d6 0x24e41e28198805f 0x15f40478c711312 0xcf401c889901e2)) (q (w 0x1ca420a8007005e 0x134c0ce8c3480bf 0x1f345c58879119e 0x444f842d008e) (w 0xf7c29484151bba 0x36c43c40478ae2 0x43c44e82a70602 0x11c43b897511ba)))) (q (q (q (w 0x21f43b989d300de 0x5cc43581530036 0x17c39480070026 0x934093405f9116) (w 0x9c02b806c8143 0x114c051831f181a 0x5ec050889b00be 0x1c01c81bb005e)) (q (w 0xca009c013018e 0xbe229831f17a2 0x10741fc85030c35 0x20343ec88e11062) (w 0xc042a188091022 0x53c2cb403387be 0x9ec166819f001e 0x59c02388770202))) (q (q (w 0x1ca4013805510d6 0x6c43e8001113e 0x1bc01c80050c0e 0x331c4ae842c808f) (w 0x2c404f887710d6 0x222c3b98033008e 0x16c42948571005e 0x21d411f808f1132)) (q (w 0x105419e8ddd0072 0x274c00d887d0e52 0x77401180ec805f 0xbc49c89d30316) (w 0xe43948415067a 0x25cc0ac8ad08047 0x227403f8ae1031a 0x51444c84830942)))))) (q (q (q (q (q (w 0x29a43ed88bf19b6 0x62c19b84151bba 0x21ac073842f07be 0x444f809f042a) (w 0xbe394801b10fa 0x21402c81930701 0x22740138ae104d6 0x5141fe84a10602)) (q (w 0x14bc324403387be 0x1eec37d846704be 0xd541ac83ad0e32 0xd7c18083f91632) (w 0x331c44c803310d6 0xcdc20a8ddd0012 0x42a019c3df0aea 0x3ac08088991a76))) (q (q (w 0xcc43b40478e52 0x1d643ad8051008e 0x1f7c3db88bf1016 0x4e44458a690fb6) (w 0x35401780ed0856 0x6c43e8001113e 0x377401c860710ea 0x15d43948337082a)) (q (w 0x62c0098023110e 0x50c2d28928805f 0x229c4528a67038e 0x1fec41682f10a1a) (w 0x21ac0b381090f36 0x3cc44c817900aa 0x222c10a80cb10ee 0x37740378039047e)))) (q (q (q (w 0x15d43948337082a 0xce1d9801b10fa 0x27c43580b514d1 0x11e01c872901da) (w 0x54c0bf80a910d5 0xcc1fa81b5008e 0x377419b802f0eba 0x4c011888710ea)) (q (w 0x25a2011c729082a 0xbe44388990b62 0x8e6a0802313a5 0xce13988f70859) (w 0x221c4ce83ab0c35 0x16c440680891062 0x226419e8571198e 0x22b460f81d310ee))) (q (q (w 0x8c0d180c71a82 0x21f43948415047e 0x8e00988750036 0x2272023c3d11339) (w 0x212c36986d912d6 0x2d0c645810909a6 0x3774000889f0eba 0x1462b98337082a)) (q (w 0x3c0488055029d 0x34ac0b1818b0da6 0x16644f868b1136 0x16402880a71131) (w 0x95c19e8181110e 0x35044e980c90072 0x1ca420a868b018e 0x6c43e8001113e))))) (q (q (q (q (w 0x361a00dc89b10ea 0x15ec4e9803f04ae 0x207c3c28c9c8073 0x2bc030403f9156) (w 0x21d443c803f10ee 0x6c39480391132 0x6e00980231136 0x226c00d8561110d)) (q (w 0x11c4aa403f8046 0x15fc5b38bdb00da 0x11401f80c9008f 0xcf401c801b110e) (w 0x8c44d8729082a 0x2c44f40138026 0x3f2005c001050a 0x222c43b801b839e))) (q (q (w 0x8e43e80030016 0x329a01cc01310ce 0xa0443c88930ce6 0xbc2da866113c2) (w 0x6c0f2888b113a 0x3444478437039e 0x21d419f801310ce 0x95444d8a6b0492)) (q (w 0x299c099401b8072 0x5440848597105a 0x22742da8bbd113e 0xcdc045889b0aea) (w 0x2fa017c0d1111e 0x4d4445403f82a2 0x223c0a88b79031e 0x176c2ab404581a2)))) (q (q (q (w 0x2264022821107b2 0x15ac40b880b198e 0x2e242f9813102ee 0xcdc017803f113e) (w 0xcfc068888f086e 0x75c045889b0aea 0x29ac11a8867039e 0x954124887504a6)) (q (w 0x4c01c801b10ee 0x33fc06c88788037 0x20bc46a839d0bce 0x31c404e83ab0c2e) (w 0x73c00380c31132 0x334068814d067a 0x21d42da8a6b046a 0x95444d85f30492))) (q (q (w 0x664099402f913a 0xdbc0a8839d0b2e 0x16dc190809d067a 0xe66208007007a) (w 0x69c3ec8bdd01ed 0x17d42f783b9075e 0x76c5138b4b1096 0x21e421a867301b2)) (q (w 0x2f42cb89710266 0x5440a6888f1bba 0x226c2b885b501a2 0x73c0eb80391132) (w 0x92443a8255046a 0x31040038009113a 0xbc44f8a6b04a6 0x17cc562402f90ce))))))) (q (q (q (q (q (q (w 0xfe45681e48073 0x5740b8814d0901 0x176c56886550332 0x274091833d06de) (w 0x16dc08386590642 0x1b442f68c34808b 0x202436e867f119e 0x22c01c8cc7113e)) (q (w 0x226402287b48073 0x75c0f288770072 0x21d401781d5039e 0x92453582531136) (w 0x221c11a801304aa 0x4c43380230036 0x20408986d68037 0x14d41bf8595019e))) (q (q (w 0xfb4331867f0cae 0x26c59c89708047 0xfb401182cd1b66 0x5c33181c1115a) (w 0x21dc3498001113e 0x21f4001888b0016 0x3340dc801310ce 0x2dfc0658281000e)) (q (w 0x21dc001888b0cc6 0x4c433887d0016 0x227415b82048003 0x227c5f6889a8007) (w 0x37a005c133027a 0x262c06c4017886e 0xbe21a80708047 0xe66c48dbb0819)))) (q (q (q (w 0x1160be813105fd 0x21aa028c1ad0acd 0x13407a40598572 0x17e2b983fe809b) (w 0x2afa030c2bb19c1 0xbfa038c0d710b2 0x11609880450312 0x226c44f887700e2)) (q (w 0xaf4359407190ce 0x2264435848315a2 0x97402d81ef14a6 0x33e411240818876) (w 0x21d402b82bb0376 0x193c1ee86530102 0xcfc19d81970852 0x20644f8b89111e))) (q (q (w 0x2aec3ad85870ac9 0x2bb4498891110c2 0x2041f7842909a6 0x22c036806f0e0e) (w 0x15d421d86790be6 0x223c19f833b0766 0x3374068889f1712 0xcfc5c481b3111e)) (q (w 0x11444f83f510ce 0x2a8c092881e8103 0x252a042c91f1132 0x9c4574838d146e) (w 0x21743c288bf0e6e 0x223c1ef8b4910ca 0x2140038cdd0126 0x10ec06b8081110e))))) (q (q (q (q (w 0x1c416e82df008a 0x22c44f85f30cf2 0x21dc12e889b10ce 0x6bc03f897280e3) (w 0x21d41be837f00b6 0x29542828acd0c02 0x1b7433f86d1008a 0x1a4443b83f500e2)) (q (w 0x26c53d40719136 0x1fe34282a50532 0x28bc44c88171545 0x722040c1a3037a) (w 0x89459c8cf90d46 0x1fc0f9808100c2 0x524041849501ae 0xa64435843b113e))) (q (q (w 0x1b7417c8105052e 0x1a141528c55008a 0x226c03888790156 0x142038c86710ee) (w 0x221c44c8529060e 0x9742b7857f0af6 0x2340a4806c80ff 0x21d403f81fd05fe)) (q (w 0x19c055887914aa 0x13d4019888e8103 0x18cc0ef8c1b0346 0x19fc61f808d010e) (w 0x9740408aa5017e 0x21d403f850510d6 0x19c055887914aa 0xce43b8071008a)))) (q (q (q (w 0xbfa02cc05910e9 0x7640f0407183ce 0x1ad40398af50756 0x1ff40d18cdd0ea2) (w 0x304447885710a2 0x20ac031807d10d6 0xbfc0a981750bd6 0xfd4038843b0926)) (q (w 0xcc44e886710ee 0xd46674081913e 0x4440b080c115ea 0x216249843b07ea) (w 0x21d403f8cc5199d 0x315417c88790572 0x1ad4042886b02ea 0x21440d18cdd0ea2))) (q (q (w 0x20ac03e888f10ae 0x10ec44f88770bd6 0x20409e849310ce 0xb3a03fc033113a) (w 0xe840868187001e 0x15ec195837b06fa 0x4b45ed81df004e 0x2340f381750322)) (q (w 0x52403680870106 0x40a013caa50dc2 0x2060d181d3188e 0x223c067802719b9) (w 0x221c2bd8899140a 0x21c0408bdb03be 0x21ac060843b011a 0x5240ba81e700da)))))) (q (q (q (q (q (w 0xfd403f8aa50dc2 0xcc44e886710ee 0x18c3fe88ea804f 0x79c435843b0926) (w 0xbfc269815302ea 0xf457a407f8b2e 0x223c3a886b519ba 0x259c5e1885710a2)) (q (w 0x20da040c4930ce6 0x25c454d809b0052 0x2f404088790d16 0x2cf45a2888709a6) (w 0xfd443580c102c2 0x124c03187fd1136 0x2ed2014c8670876 0x6cc1d9842909a6))) (q (q (w 0x22642db88870676 0x34542da888f07ba 0x19cc43a8bc3150e 0x315417c88790572) (w 0x226c1fa802902ea 0x1fc09984930876 0x22744338877004e 0x68c51440298066)) (q (w 0x10ec2498c270052 0x219c43b807f0266 0xa60138033113a 0x227443b80d7134d) (w 0x221a031c89b113e 0x159444785750b6e 0x190c1ef88990346 0x3194622807d102e)))) (q (q (q (w 0x17cc04584a10426 0x33b4581407d8cda 0x26203fc92d155e 0x15d430a40818a5a) (w 0x1ea41208b190626 0x2043de89291176 0x1dc4576807f093a 0x6ac0d289090d6a)) (q (w 0x1f94425885110a6 0x16c06c82dd05be 0x16d433685f30046 0x21ac15c887511ce) (w 0x2262011c0b300fa 0x21ac48f84a1188a 0x16da03ecc5519ba 0x12846228899037a))) (q (q (w 0x1fe44e886b059e 0x1f9444c81a30b6d 0xae443a85b500b6 0x223c03e887900fe) (w 0x8c21e8431110e 0x227c03181e705f2 0x2274013889b0052 0x8e43b88670066)) (q (w 0x4fc2c880d70149 0x334208806d0906 0x247c18e800707da 0x21dc12e865f0afa) (w 0x5a4214402799ae 0xbfc447820f036e 0x1b142b584d3066e 0x1a442f9888b119e))))) (q (q (q (q (w 0xa644d8575113e 0x212c06c829510e9 0x9c443833b0052 0x2264445808b02ea) (w 0x227c44d88770232 0xcdc444855e804f 0xce2b2856b0a4e 0x138c1db802d0255)) (q (w 0xec0298aed1252 0x207c40c879110be 0xcec01487af0066 0x17cc445833f0aea) (w 0x226c08c88990cda 0xb63dd87ef113e 0xb4443857d178d 0x167c43a81e7037a))) (q (q (w 0x292c5e48d6517c2 0x19b4445869501b2 0x227c44d81191132 0x340b68380805b) (w 0x197c2be812f0646 0x221c19d8028801b 0x79c17c82cf001a 0x297446f81a301ae)) (q (w 0xb442588570f0a 0x46444c802710d6 0x22c433887904ba 0x227c348888b10ee) (w 0x6dc0f3400d9136 0x1b12013c2f905f6 0x223c10781690e86 0x15d419d8017191a)))) (q (q (q (w 0x1a54425888b067e 0xdaa00bc66d0b6a 0x4bc17f882702ca 0x223c19e84d903ce) (w 0xc740038cdd07da 0x2bb4443857d123e 0x1a544258909002e 0x9c15088750b6a)) (q (w 0x315443581191132 0x219c348866d001a 0x227c44588770116 0x68401c400d9136) (w 0x155c194831d19ba 0x195c2a88c7e802f 0x2dea00bc017183e 0x149c2b2881f0e26))) (q (q (w 0x223c66e83290ab6 0x15f4443843f1712 0x1a9400b856f03a6 0x21dc045811d05fe) (w 0x8c445865b0be6 0x41c435886701ae 0x230c2a686aa802f 0x223c66e832904d6)) (q (w 0x74c2be88871712 0x77a013c1070cb6 0x195c2a78149030a 0x230a014c1070cb6) (w 0xa4355802d8b3a 0x196c00b82f7004e 0x5e08380231116 0x41c32d802d0d65))))))))) (q (q (q (q (q (q (q (w 0x9c2a68028804f 0x2264083801705f2 0x196c43c81f100b6 0x21d443b80231116) (w 0x45c3f581ca802f 0x1acc66e8483111e 0x7cc53d8a8f000a 0xbe414b80ef028e)) (q (w 0x58434282a50532 0x2b44485400590d6 0xfac44c8007183e 0x5c02d865507da) (w 0x21dc433800510f2 0x21d4011888b0cb6 0x1415e8c52800b 0x180c44d889f008a))) (q (q (w 0x16011800d113a 0x5e1f683e90091 0x1d401886750401 0x394608838715da) (w 0x206439c87fb10be 0x22642b88aa30d8a 0x136421a8887123e 0x6c00988671712)) (q (w 0x163c32b40278012 0x20c0fc80610d3e 0x223c0dd82bb199e 0x8c445865b004e) (w 0xaec10280d70036 0x40ba886b02a6 0x230a013c01310ce 0x41c2ee8aff139e)))) (q (q (q (w 0xa406288988053 0x223c5c48435110e 0xbe400b802719ba 0x1415d820514aa) (w 0x219c44d800d113a 0x6c00080231116 0x252002c89f0026 0xd1c287400d80ce)) (q (w 0x1c4c4018ab501ba 0x212c42b8855119e 0x22c24d81611496 0x21aa013c887087e) (w 0x412014c02718a6 0x8404688790fda 0x1dc0ef837514ba 0xbe466e803d063e))) (q (q (w 0x223c42b84450f0a 0x314c435802f1496 0x3444e80290afe 0x227c44582e30406) (w 0x3643b88990c0e 0x860178ccf111d 0x21d42dd81ad0fc9 0xa615182b910f2)) (q (w 0xf4466e82f70039 0x15fc01081eb0b22 0x21ac44f802f111e 0x4f4038401d8052) (w 0x16200ec01d0043 0x221c010802700be 0x76294889f003a 0xa440ff8bef0229))))) (q (q (q (q (w 0x1442d4838f01ea 0x14a42b980e1002a 0x1c3c3bd878d04ba 0x29743c088c50f06) (w 0x12c0264015835a 0x160c241811b022e 0x1e6460d83810d56 0x5840a581471326)) (q (w 0x11417f806d0786 0x221c2bf80b903fa 0x1e0c396870f002a 0x6b433c8a5d0ef6) (w 0xa94435887510f2 0x196c03382bd0576 0x2264006801d113a 0x3644f888b10ee))) (q (q (w 0x337419e80fb1881 0x1c011888b063a 0x81c4254015923e 0x21ac39a84831056) (w 0x10dc32f81a1005e 0x22744438867111e 0xbfc04681fc803b 0x223c19b801d00ce)) (q (w 0x25c0038cdd07da 0x84443857b113e 0x7f4261819a804f 0x1a014c06703c6) (w 0x7443583ed18f2 0x333c4478337005e 0x840138029113a 0x342bd8015110e)))) (q (q (q (w 0x222c433889f000a 0x4c00d80010046 0x153c6d982ce800b 0x6431981df0b9e) (w 0x652006c65f0af6 0x5636886d50d12 0x6644784d31685 0x1a241c08acb16a9)) (q (w 0x542ff80190da6 0x5644386e10342 0x660fa85d900d1 0x1a243458381059e) (w 0x4b405f86d31052 0x1b840a4806d02ea 0x29d4167401d954a 0x1a1c34586cd0702))) (q (q (w 0xa8400c40278cfe 0x3c0d680408033 0x207c3c2801910ea 0x17b42ff85650702) (w 0x13d40a780270da2 0x5466e80cf003a 0x8404588870ae6 0x21c00688990a52)) (q (w 0x5c0a4806d011a 0x1b840968aa502ea 0x5643b80231116 0x741ba84230679) (w 0x8640e68025008e 0x542bf81fb17b6 0x1b40468087001a 0x4b40ba80170292)))))) (q (q (q (q (q (w 0x8c4458aa50dc2 0x18042ca855a801b 0x1b440e1832915a2 0x16c32d867f1132) (w 0x4340078879059e 0x165c17f84f502ea 0x33c66e889b10ee 0x331c078400f90ea)) (q (w 0x221c2138425101a 0x21ac0328c8d10a2 0x21d444e85b510ee 0x2264339805c802b) (w 0x315402a817910f2 0x2dda00bc03519ae 0x2a6c05e860106fe 0x5c16780150d16))) (q (q (w 0x3c36e8133113a 0x33c44d887710ea 0x3e66e803500d6 0x10ac44384d31a1d) (w 0x200c2878a210a16 0x126c40d88550756 0x4cc17b8a4d02c2 0xebc0b58898802b)) (q (w 0x221c52e850b123e 0x10fc3c287511006 0x293448c885710aa 0x134c0ab81530936) (w 0x19cc00a859705fe 0x15c44e886b10f2 0xaec15c82a1190e 0x226c43b800f03ee)))) (q (q (q (w 0x260378cdd0012 0x22641b685291109 0x247c222831f0ade 0x28840d188870b22) (w 0x233c3c2880314ba 0x259c425885710aa 0x21ac090849b10f2 0x54c0ba81e7011a)) (q (w 0x242e482f9113a 0x226c43b808b006a 0x2666780cf19ba 0x2cec2fa84331445) (w 0x200c61a83e50832 0x6b446788f10ee2 0x2d2c425885310aa 0x21e412e8673116a))) (q (q (w 0x34ec51e8c4b12e2 0xb8c05f80bd113a 0x222c004888f0116 0x21dc29488670046) (w 0x3444d88990ae2 0x4c00d8001000a 0x165c0998435001f 0x24447891f02a2)) (q (w 0x6c011888b001a 0x1b409b801310ce 0x40028c41000e 0x3645268058802b) (w 0x25c417c884b10f2 0x223c51e80490212 0x165c05e889d0266 0x310443b808b017e))))) (q (q (q (q (w 0xcdc21b889b0aea 0x244478015110e 0x8c4458005001a 0x4c433801b0002) (w 0x68200ac06d02a2 0x254c63f8535063a 0x2b2c344837f042e 0xfc4435401981a6)) (q (w 0x6b44018875168a 0x22d45a588550346 0xa840f9401d8ce6 0x7443c8299053a) (w 0x197c44c8d3b03d2 0x1b4436e889d0032 0xdfc344847b0c02 0x219c21a821d032a))) (q (q (w 0x134c035888f1136 0x8609980708033 0xae443c85e50039 0x7b451e886b12e2) (w 0x3c69d815b09b6 0x223c21a889b1132 0x6405f889d017a 0x219c00480150042)) (q (w 0x3443b80231116 0x4c00d8001000a 0x377c01b8db0804b 0x5c00383ed0136) (w 0x21dc43a82cf19ae 0x1e32f80bf113a 0x2884443857d0b21 0x126c52688551006)))) (q (q (q (w 0xae40de886b02c2 0x22740108879000e 0x15f40ef4007817e 0x297451081a3110e) (w 0x215c42a87851006 0x21c435849b149a 0x1c17c815302ea 0x21dc05f889d0042)) (q (w 0x20c10d400790f2 0x7417c81a30bca 0x34ec0128b4b09b6 0x19cc0038899001e) (w 0x2f444e80ad10f2 0x8421a8019017e 0x226c004888f002a 0x8c4458005001a))) (q (q (w 0x6c009886710ee 0x309443540058002 0x1ad424f84131116 0x1d045a588510346) (w 0x226402789a2800f 0x2b443c8673000e 0x4c433888f1596 0x400280e9113a)) (q (w 0x21ac0b08af4800f 0x215c3a8843b0826 0x712004c8510d6a 0x18e409d88a70282) (w 0xc240b08b45167a 0x200c0048893146a 0x215446787510d6a 0x10ec425885710a2))))))) (q (q (q (q (q (w 0x9b44f4400d8926 0x1a7443c8d3b053e 0x124c44d800d0176 0x3e44e80fd1116) (w 0x33944568cc50ade 0x1c20a80cf19ba 0x4c433889b017a 0x3a400d80210d6e)) (q (w 0x560358001000a 0x3f45ed81b31b4d 0x1400980cf115a 0x194c035801b0042) (w 0x5e000801501c6 0x222c443882303f5 0x2b2c21a8ca71156 0x212c4678017111e))) (q (q (w 0x126c44c85bb0d36 0x21ac00888750702 0x192c329866b0d12 0x38c0ba80870252) (w 0x5455286e11a26 0x84009886700d6 0x14074889d0036 0x82c44540158002)) (q (w 0x22b407c80fd10f2 0x333c620814d111e 0x227400d802100da 0x5e000800501d2) (w 0x7c5a181fb110d 0x1b8404380111132 0x7d4003889b154a 0x65407c837906fe)))) (q (q (q (w 0x4c4478a3d1596 0x1400d802101d2 0x54269806b0002 0x4444c4007802e) (w 0x21e40f8800f01fe 0x313443a829f10d6 0x10ec35b812905f6 0x227407e888b0042)) (q (w 0x3405d400f81d2 0x315403c80f8801b 0x226c0068879053e 0x222c00786e10d96) (w 0xd466280fd0ade 0x10540678cdd115a 0x227400b8015000e 0x219c35b80e90042))) (q (q (w 0x14000801b0026 0x193c041802a800f 0x1d5417c88ad0c96 0x33c50789d10d26) (w 0x6c009829f18aa 0x360028001199e 0x2c1401d8ab10ac9 0x2d1403986470c86)) (q (w 0x242b78893150e 0x19e40378035198a 0x2424467878d0876 0x200c42886b51096) (w 0x3374249882b10aa 0x372466780fd1116 0x469a801310ce 0x227c0068879000a))))) (q (q (q (q (w 0x33c01f4009800e 0x140008009113a 0x6c44a880428013 0x74c0df86931116) (w 0x79415b889903a2 0x3e19e888f16fa 0x21aa008c1b106e1 0x221c0088c571876)) (q (w 0x21d444c85bb0112 0x6e40e881d30382 0x223c21a833d0346 0x46007889d10ce) (w 0x19b400880fd02dd 0x223c26c800f113a 0x1400080130012 0x224a004c007113e))) (q (q (w 0x80c13d8d3b023e 0x19b407e888b141e 0x3e44f81e5113a 0xf7c00782b505a1) (w 0x19b407e888b0862 0x3e44f81e5113a 0x226c5048bdb110d 0x60a008c1190b76)) (q (w 0xec383892906ae 0x2cc32386430606 0x221c21e8c651666 0x55400888990b6e) (w 0x1e344848751101a 0x212c42b885110a6 0x21d443584a1165a 0x222c69a82b3056a)))) (q (q (w 0x1bc44f866d01fa 0x3c4478ccf00d6 0x2262008c1e5113a 0x44507820300f6) (w 0x3c447800d10f2 0x4c43381e5113a 0x24003889f000a 0x2c17f40078002)) (w 0x68c0e088990006 0x1400481e7000e 0x1b0002 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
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
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z600 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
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
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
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
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2611 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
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
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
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
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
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
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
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
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h10 h20 h30 h58 h60 h64 h89 h91 h92 h95 h123 h124
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u27 := (R u91 Z1341 91)
  have u83 := (R (R (R (R u91 (R Z1389 u89 89) 91) u92 92) u95 95) u123 123)
  have u75 := (R (R (R (R u91 (R Z1390 u89 89) 91) u92 92) u95 95) u123 123)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3933 u60 60) u124 124)
  have u67 := (R (R Z3934 u60 60) u124 124)
  have u84 := (R (R (R Z3996 u20 20) u60 60) u124 124)
  have u33 := (R (R Z4097 u60 60) u124 124)
  have u97 := (R (R Z4098 u60 60) u124 124)
  have u39 := (R (R Z4126 u60 60) u124 124)
  have u103 := (R (R Z4127 u60 60) u124 124)
  have u11 := (R u75 Z493 75)
  have u19 := (R u83 Z917 83)
  have u81 := (R u91 (R u84 (R u83 Z945 83) 84) 91)
  have u87 := (R u91 (R u84 (R u83 Z948 83) 84) 91)
  have u115 := (R u91 (R u84 (R u83 Z952 83) 84) 91)
  have u51 := (R (R (R Z4159 u60 60) u115 115) u124 124)
  have good : Claims4 f s1453876 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3761,(R u1 Z15 1),(R u1 Z15 1)⟩,Z1089,(R (R Z2143 u10 10) u58 58),(R (R (R Z2855 u87 87) u103 103) u115 115)⟩,⟨⟨Z360,Z4106,Z360,Z360⟩,(R (R Z1338 u89 89) u92 92),Z2325,(R u121 Z3136 121)⟩,⟨Z629,Z1712,Z2435,Z3324⟩,⟨Z796,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),(R (R Z2694 u115 115) u124 124),Z3568⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3801,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1126,(R Z2195 u11 11),Z2890⟩,⟨Z469,Z1528,Z2348,Z3188⟩,⟨Z686,Z1754,Z2485,Z3375⟩,⟨(R Z833 u19 19),(R u101 Z1937 101),Z2754,Z3617⟩⟩,⟨⟨⟨Z185,Z3840,Z185,Z185⟩,Z1198,(R Z2244 u60 60),(R u57 Z2925 57)⟩,⟨Z489,Z1544,Z2371,(R Z3233 u64 64)⟩,⟨(R u7 Z720 7),Z1819,Z2560,Z3439⟩,⟨(R u84 Z905 84),Z2048,Z2776,Z3668⟩⟩,⟨⟨⟨Z290,Z3884,Z290,Z290⟩,(R u57 Z1245 57),Z2276,(R u121 Z2981 121)⟩,⟨(R (R Z570 u10 10) u11 11),(R Z1579 u27 27),Z2401,Z3299⟩,⟨Z771,Z1855,(R u51 Z2611 51),Z3495⟩,⟨Z1023,(R u57 Z2070 57),Z2799,Z3722⟩⟩⟩,⟨⟨⟨⟨Z35,Z3775,Z35,Z35⟩,(R Z1102 u30 30),Z2164,Z2863⟩,⟨⟨(R u71 Z367 71),Z4132,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1447,Z2333,(R u121 Z3143 121)⟩,⟨Z641,Z1727,(R Z2458 u64 64),Z3331⟩,⟨Z801,(R u37 Z1908 37),(R u37 Z2716 37),Z3585⟩⟩,⟨⟨⟨Z141,Z3816,Z141,Z141⟩,(R u7 Z1137 7),(R Z2217 u123 123),Z2906⟩,⟨Z476,Z1532,Z2353,Z3204⟩,⟨Z697,Z1758,(R u57 (R u51 Z2490 51) 57),Z3385⟩,⟨Z873,Z1957,Z2760,Z3635⟩⟩,⟨⟨⟨Z261,Z3868,Z261,Z261⟩,(R u84 Z1219 84),Z2254,(R (R u57 Z2929 57) u58 58)⟩,⟨(R u91 (R u75 Z525 75) 91),Z1548,Z2375,Z3237⟩,⟨(R u75 (R u71 Z736 71) 75),Z1828,(R Z2566 u58 58),Z3449⟩,⟨Z909,Z2052,Z2784,Z3690⟩⟩,⟨⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z3974,(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,Z1290,(R u37 Z2285 37),(R u57 (R u51 Z3013 51) 57)⟩,⟨(R u75 Z579 75),Z1614,(R Z2408 u39 39),Z3306⟩,⟨Z775,Z1861,(R u51 (R Z2618 u19 19) 51),Z3528⟩,⟨Z1041,(R u121 Z2093 121),Z2804,Z3743⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3782,(R u1 Z41 1),(R u1 Z41 1)⟩,Z1109,Z2168,Z2878⟩,⟨⟨Z386,Z4146,Z386,Z386⟩,(R Z1472 u30 30),Z2340,Z3158⟩,⟨Z652,(R Z1734 u33 33),Z2467,Z3338⟩,⟨Z805,(R u37 Z1912 37),(R u101 Z2734 101),Z3596⟩⟩,⟨⟨⟨(R (R Z164 u3 3) u20 20),Z3828,(R (R Z164 u3 3) u20 20),(R (R Z164 u3 3) u20 20)⟩,(R u7 Z1149 7),Z2227,Z2910⟩,⟨Z480,Z1536,Z2361,Z3208⟩,⟨Z702,(R Z1762 u97 97),(R u57 Z2506 57),Z3395⟩,⟨Z884,Z2027,Z2766,Z3653⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3876,(R Z269 u5 5),(R Z269 u5 5)⟩,Z1224,Z2262,(R u121 Z2939 121)⟩,⟨(R u91 (R u75 Z538 75) 91),Z1552,Z2381,(R (R Z3259 u95 95) u123 123)⟩,⟨(R u75 (R u71 Z749 71) 75),Z1836,Z2577,Z3458⟩,⟨(R u84 (R u83 Z999 83) 84),Z2056,Z2791,Z3710⟩⟩,⟨⟨⟨(R u7 Z337 7),Z4011,(R u7 Z337 7),(R u7 Z337 7)⟩,(R (R Z1312 u10 10) u58 58),(R u101 Z2304 101),(R u57 Z3111 57)⟩,⟨Z600,(R (R Z1630 u30 30) u64 64),Z2414,(R Z3313 u124 124)⟩,⟨Z780,Z1868,(R u51 Z2648 51),Z3540⟩,⟨(R (R (R Z1070 u69 69) u81 81) u87 87),(R u121 Z2106 121),Z2808,Z3753⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3787,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1120,Z2181,(R Z2884 u64 64)⟩,⟨⟨(R u65 Z418 65),(R (R Z4155 u60 60) u124 124),(R u65 Z418 65),(R u65 Z418 65)⟩,(R (R Z1496 u89 89) u95 95),Z2344,(R (R Z3182 u30 30) u64 64)⟩,⟨(R (R Z677 u10 10) u30 30),Z1750,Z2478,Z3352⟩,⟨Z810,(R u101 Z1932 101),(R u101 Z2742 101),Z3613⟩⟩,⟨⟨⟨(R u84 Z181 84),Z3832,(R u84 Z181 84),(R u84 Z181 84)⟩,Z1186,Z2234,(R u57 Z2921 57)⟩,⟨Z485,Z1540,Z2367,Z3225⟩,⟨(R u7 Z707 7),(R (R (R Z1787 u3 3) u33 33) u39 39),Z2547,Z3432⟩,⟨(R u84 Z901 84),Z2031,Z2770,Z3661⟩⟩,⟨⟨⟨Z286,Z3880,Z286,Z286⟩,Z1228,(R Z2272 u124 124),(R u121 Z2977 121)⟩,⟨Z565,Z1562,Z2388,Z3292⟩,⟨Z764,Z1842,Z2591,Z3477⟩,⟨(R u84 (R u83 Z1006 83) 84),(R Z2060 u103 103),Z2795,Z3716⟩⟩,⟨⟨⟨(R u7 Z341 7),(R (R Z4062 u60 60) u124 124),(R u7 Z341 7),(R u7 Z341 7)⟩,Z1333,(R u101 Z2316 101),(R u57 Z3118 57)⟩,⟨Z618,(R (R Z1653 u92 92) u95 95),Z2427,Z3318⟩,⟨Z790,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),Z2685,Z3551⟩,⟨Z1079,(R Z2138 u58 58),(R u51 Z2817 51),Z3757⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z3762,(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,Z1095,Z2154,(R (R (R Z2857 u87 87) u103 103) u115 115)⟩,⟨⟨(R u71 Z362 71),Z4108,(R u71 Z362 71),(R u71 Z362 71)⟩,(R Z1339 u89 89),Z2329,(R u121 Z3137 121)⟩,⟨Z631,Z1723,Z2437,Z3325⟩,⟨Z797,Z1905,Z2700,Z3569⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3803,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1127,Z2201,Z2891⟩,⟨Z470,Z1529,Z2349,Z3195⟩,⟨Z688,Z1755,Z2486,Z3380⟩,⟨Z864,(R u101 Z1938 101),Z2755,Z3618⟩⟩,⟨⟨⟨(R u84 Z186 84),Z3854,(R u84 Z186 84),(R u84 Z186 84)⟩,Z1202,Z2250,(R u57 Z2926 57)⟩,⟨Z491,Z1545,Z2372,(R Z3234 u64 64)⟩,⟨(R u7 Z725 7),Z1822,(R Z2562 u58 58),Z3443⟩,⟨(R u84 Z906 84),Z2049,Z2780,Z3670⟩⟩,⟨⟨⟨Z293,Z3885,Z293,Z293⟩,(R u57 Z1253 57),(R u37 Z2278 37),(R u121 Z2982 121)⟩,⟨(R Z571 u11 11),Z1606,(R Z2404 u39 39),Z3300⟩,⟨Z772,Z1856,(R u51 Z2615 51),Z3519⟩,⟨Z1025,(R u57 Z2074 57),Z2800,Z3724⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3776,(R u1 Z36 1),(R u1 Z36 1)⟩,Z1103,Z2165,Z2866⟩,⟨⟨(R u71 Z368 71),(R (R Z4137 u60 60) u124 124),(R u71 Z368 71),(R u71 Z368 71)⟩,(R Z1469 u30 30),Z2335,(R u121 Z3144 121)⟩,⟨Z644,Z1728,(R Z2459 u64 64),Z3333⟩,⟨Z802,(R u37 Z1909 37),Z2722,Z3586⟩⟩,⟨⟨⟨Z156,Z3823,Z156,Z156⟩,(R u7 Z1139 7),Z2223,Z2907⟩,⟨Z477,Z1533,Z2356,Z3205⟩,⟨Z698,(R Z1759 u97 97),(R u57 Z2493 57),Z3386⟩,⟨Z881,Z2011,Z2762,Z3644⟩⟩,⟨⟨⟨Z264,Z3873,Z264,Z264⟩,(R u84 Z1220 84),Z2256,(R u121 Z2931 121)⟩,⟨(R u91 (R u75 Z529 75) 91),Z1549,Z2377,Z3245⟩,⟨(R u71 Z740 71),Z1830,(R Z2567 u58 58),Z3452⟩,⟨Z910,Z2053,Z2786,Z3696⟩⟩,⟨⟨⟨(R u71 Z320 71),(R (R Z3977 u60 60) u124 124),(R u71 Z320 71),(R u71 Z320 71)⟩,(R (R Z1309 u10 10) u30 30),(R u37 Z2291 37),Z3105⟩,⟨(R u75 Z581 75),(R Z1627 u30 30),Z2409,Z3310⟩,⟨Z776,Z1865,(R u51 (R Z2619 u19 19) 51),Z3530⟩,⟨(R Z1044 u5 5),(R u121 Z2096 121),Z2805,Z3746⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3783,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1111,Z2169,(R Z2880 u64 64)⟩,⟨⟨Z387,Z4147,Z387,Z387⟩,Z1493,Z2341,(R (R Z3179 u58 58) u64 64)⟩,⟨Z667,(R Z1735 u33 33),Z2469,Z3339⟩,⟨Z806,(R u37 Z1913 37),(R u101 Z2736 101),Z3609⟩⟩,⟨⟨⟨Z178,Z3829,Z178,Z178⟩,(R Z1151 u19 19),Z2228,Z2911⟩,⟨Z481,Z1537,Z2362,Z3209⟩,⟨Z703,(R Z1763 u97 97),(R u121 Z2519 121),Z3397⟩,⟨(R Z885 u20 20),Z2028,Z2767,Z3654⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3877,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u84 Z1225 84),Z2264,(R u121 Z2940 121)⟩,⟨(R u75 (R Z541 u67 67) 75),Z1555,Z2382,(R (R Z3260 u95 95) u123 123)⟩,⟨Z758,Z1837,Z2588,Z3467⟩,⟨(R u84 (R u83 Z1000 83) 84),Z2057,Z2792,Z3712⟩⟩,⟨⟨⟨(R u7 Z338 7),Z4013,(R u7 Z338 7),(R u7 Z338 7)⟩,(R (R (R Z1313 u10 10) u30 30) u58 58),(R u101 Z2310 101),(R u57 Z3112 57)⟩,⟨Z602,(R Z1631 u64 64),Z2418,(R Z3315 u124 124)⟩,⟨Z785,Z1869,(R u51 Z2650 51),Z3545⟩,⟨(R (R (R Z1072 u69 69) u81 81) u87 87),(R u121 Z2109 121),(R u51 Z2811 51),Z3754⟩⟩⟩,⟨⟨⟨⟨(R u65 Z66 65),Z3789,(R u65 Z66 65),(R u65 Z66 65)⟩,Z1123,Z2191,(R Z2885 u64 64)⟩,⟨⟨(R u75 (R u65 Z424 65) 75),(R (R Z4162 u60 60) u124 124),(R u75 (R u65 Z424 65) 75),(R u75 (R u65 Z424 65) 75)⟩,(R Z1498 u89 89),Z2345,(R (R Z3183 u30 30) u58 58)⟩,⟨(R (R Z678 u10 10) u30 30),Z1751,Z2482,Z3359⟩,⟨(R u1 Z819 1),(R u101 Z1933 101),(R u101 Z2745 101),Z3614⟩⟩,⟨⟨⟨Z182,Z3833,Z182,Z182⟩,Z1191,Z2236,(R u57 Z2922 57)⟩,⟨Z486,Z1541,Z2368,Z3230⟩,⟨(R u7 Z713 7),(R (R (R (R Z1814 u67 67) u97 97) u103 103) u115 115),Z2548,Z3433⟩,⟨(R u84 Z902 84),(R Z2033 u39 39),Z2771,Z3663⟩⟩,⟨⟨⟨Z287,Z3881,Z287,Z287⟩,(R Z1232 u87 87),(R Z2273 u124 124),(R u121 Z2978 121)⟩,⟨(R (R Z567 u10 10) u11 11),Z1563,Z2389,Z3293⟩,⟨Z765,Z1843,Z2592,Z3486⟩,⟨(R u84 Z1008 84),(R Z2061 u103 103),Z2796,Z3718⟩⟩,⟨⟨⟨(R u7 Z342 7),Z4075,(R u7 Z342 7),(R u7 Z342 7)⟩,(R (R Z1335 u89 89) u92 92),(R u101 Z2317 101),(R u57 Z3123 57)⟩,⟨(R Z621 u5 5),(R (R Z1654 u92 92) u95 95),(R Z2430 u103 103),Z3319⟩,⟨Z791,(R u101 Z1891 101),(R u84 Z2686 84),Z3563⟩,⟨Z1080,(R (R Z2140 u10 10) u58 58),Z2821,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3763,(R u65 Z21 65),(R u65 Z21 65)⟩,(R Z1098 u30 30),Z2161,(R (R (R Z2858 u87 87) u103 103) u115 115)⟩,⟨⟨(R u71 Z364 71),Z4110,(R u71 Z364 71),(R u71 Z364 71)⟩,Z1406,Z2330,(R u121 Z3138 121)⟩,⟨Z632,Z1724,(R Z2456 u64 64),Z3327⟩,⟨Z798,(R u37 Z1906 37),(R u37 Z2703 37),Z3570⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3806,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1128,(R u75 Z2203 75),Z2893⟩,⟨Z472,Z1530,Z2351,Z3199⟩,⟨Z690,Z1756,Z2487,Z3382⟩,⟨Z869,(R u101 Z1939 101),Z2757,Z3619⟩⟩,⟨⟨⟨(R u84 Z187 84),Z3861,(R u84 Z187 84),(R u84 Z187 84)⟩,(R Z1203 u20 20),Z2251,(R u57 Z2927 57)⟩,⟨Z492,Z1546,Z2373,(R Z3235 u64 64)⟩,⟨(R Z728 u11 11),Z1824,(R Z2563 u58 58),Z3445⟩,⟨Z907,Z2050,Z2781,Z3674⟩⟩,⟨⟨⟨(R u7 Z304 7),Z3886,(R u7 Z304 7),(R u7 Z304 7)⟩,(R u57 Z1254 57),(R u37 Z2281 37),(R u57 (R u51 Z3010 51) 57)⟩,⟨(R Z572 u10 10),Z1611,(R Z2406 u39 39),Z3304⟩,⟨Z773,Z1858,(R u51 (R Z2616 u19 19) 51),Z3524⟩,⟨Z1028,(R u57 Z2076 57),Z2801,Z3727⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3778,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1106,Z2166,Z2869⟩,⟨⟨(R u71 Z369 71),Z4141,(R u71 Z369 71),(R u71 Z369 71)⟩,(R Z1470 u30 30),Z2336,(R u121 Z3149 121)⟩,⟨(R Z647 u69 69),Z1729,(R Z2460 u64 64),Z3335⟩,⟨Z803,(R u37 Z1910 37),(R u101 Z2729 101),Z3589⟩⟩,⟨⟨⟨Z159,Z3826,Z159,Z159⟩,(R u7 Z1143 7),Z2224,Z2908⟩,⟨Z478,Z1534,Z2358,Z3206⟩,⟨Z700,(R Z1760 u97 97),(R u57 (R u51 Z2499 51) 57),Z3388⟩,⟨Z882,Z2023,Z2764,Z3645⟩⟩,⟨⟨⟨Z267,Z3874,Z267,Z267⟩,(R u84 Z1221 84),Z2258,(R u121 Z2932 121)⟩,⟨(R u91 (R u75 Z531 75) 91),Z1550,Z2378,Z3251⟩,⟨(R u75 (R u71 Z742 71) 75),Z1831,Z2568,Z3454⟩,⟨(R Z915 u81 81),Z2054,Z2788,Z3707⟩⟩,⟨⟨⟨(R (R (R u71 (R (R Z333 u67 67) u69 69) 71) u87 87) u103 103),Z3979,(R (R (R u71 (R (R Z333 u67 67) u69 69) 71) u87 87) u103 103),(R (R (R u71 (R (R Z333 u67 67) u69 69) 71) u87 87) u103 103)⟩,(R (R Z1310 u30 30) u58 58),(R u37 Z2294 37),(R u57 Z3106 57)⟩,⟨(R Z598 u92 92),(R (R Z1628 u30 30) u64 64),Z2411,(R Z3311 u124 124)⟩,⟨Z777,Z1866,(R u51 (R Z2620 u19 19) 51),Z3531⟩,⟨(R Z1046 u5 5),(R u121 Z2100 121),Z2806,Z3750⟩⟩⟩,⟨⟨⟨⟨(R Z61 u10 10),Z3784,(R Z61 u10 10),(R Z61 u10 10)⟩,Z1112,Z2170,(R Z2881 u64 64)⟩,⟨⟨(R (R Z410 u10 10) u11 11),(R (R Z4150 u60 60) u124 124),(R (R Z410 u10 10) u11 11),(R (R Z410 u10 10) u11 11)⟩,(R (R Z1494 u89 89) u95 95),Z2342,(R (R (R Z3180 u30 30) u58 58) u64 64)⟩,⟨(R (R Z673 u10 10) u30 30),(R Z1737 u33 33),Z2471,Z3341⟩,⟨Z807,(R u37 Z1914 37),(R u101 Z2738 101),Z3610⟩⟩,⟨⟨⟨(R u84 Z179 84),Z3830,(R u84 Z179 84),(R u84 Z179 84)⟩,Z1182,Z2230,(R u57 Z2919 57)⟩,⟨Z483,Z1538,Z2365,Z3210⟩,⟨Z704,Z1765,(R (R (R Z2537 u81 81) u97 97) u115 115),Z3401⟩,⟨(R Z887 u20 20),Z2029,Z2768,Z3656⟩⟩,⟨⟨⟨Z284,Z3878,Z284,Z284⟩,(R u84 Z1226 84),Z2267,(R u121 Z2942 121)⟩,⟨Z546,Z1556,Z2383,(R (R Z3262 u95 95) u123 123)⟩,⟨Z759,Z1839,Z2589,Z3469⟩,⟨(R u84 (R u83 Z1002 83) 84),(R Z2058 u103 103),Z2793,Z3713⟩⟩,⟨⟨⟨(R u7 Z339 7),(R (R Z4014 u60 60) u124 124),(R u7 Z339 7),(R u7 Z339 7)⟩,(R (R (R Z1314 u10 10) u30 30) u58 58),(R u101 Z2311 101),(R u57 Z3116 57)⟩,⟨Z605,(R (R Z1632 u30 30) u64 64),Z2420,(R Z3316 u124 124)⟩,⟨Z787,Z1870,(R u51 Z2653 51),Z3547⟩,⟨(R (R (R Z1075 u69 69) u81 81) u87 87),Z2117,(R u51 Z2813 51),Z3755⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z3791,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1124,(R Z2193 u11 11),Z2886⟩,⟨⟨(R u75 (R u65 Z428 65) 75),(R (R Z4165 u60 60) u124 124),(R u75 (R u65 Z428 65) 75),(R u75 (R u65 Z428 65) 75)⟩,(R (R Z1499 u89 89) u95 95),Z2346,(R (R (R Z3184 u30 30) u58 58) u64 64)⟩,⟨Z681,Z1752,Z2483,Z3372⟩,⟨(R u1 Z821 1),(R u101 Z1934 101),Z2748,Z3615⟩⟩,⟨⟨⟨(R u84 Z183 84),Z3835,(R u84 Z183 84),(R u84 Z183 84)⟩,Z1196,Z2238,(R u57 Z2923 57)⟩,⟨Z487,Z1542,Z2369,Z3231⟩,⟨(R u7 Z714 7),(R (R (R (R Z1817 u67 67) u97 97) u103 103) u115 115),Z2551,Z3434⟩,⟨(R u84 Z903 84),(R Z2034 u39 39),Z2772,Z3665⟩⟩,⟨⟨⟨Z288,Z3882,Z288,Z288⟩,(R u57 Z1242 57),(R Z2274 u124 124),(R u121 Z2979 121)⟩,⟨(R (R Z568 u10 10) u11 11),Z1568,Z2392,Z3294⟩,⟨Z768,Z1844,Z2593,Z3488⟩,⟨(R u84 Z1012 84),Z2064,Z2797,Z3719⟩⟩,⟨⟨⟨(R u7 Z343 7),(R (R Z4076 u60 60) u124 124),(R u7 Z343 7),(R u7 Z343 7)⟩,(R (R Z1336 u89 89) u92 92),(R u101 Z2320 101),(R u57 Z3124 57)⟩,⟨(R Z625 u5 5),(R (R Z1655 u92 92) u95 95),(R Z2432 u103 103),Z3321⟩,⟨Z794,(R u101 Z1892 101),(R u84 Z2689 84),Z3564⟩,⟨Z1083,(R (R Z2141 u10 10) u58 58),(R u51 Z2824 51),Z3759⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u67 67) u69 69) u81 81) u97 97),Z3764,(R (R (R (R (R u65 Z34 65) u67 67) u69 69) u81 81) u97 97),(R (R (R (R (R u65 Z34 65) u67 67) u69 69) u81 81) u97 97)⟩,(R Z1100 u30 30),Z2162,Z2859⟩,⟨⟨(R u71 Z365 71),(R (R Z4111 u60 60) u124 124),(R u71 Z365 71),(R u71 Z365 71)⟩,(R (R (R Z1418 u20 20) u27 27) u60 60),Z2332,(R u121 Z3142 121)⟩,⟨Z635,Z1726,Z2457,Z3328⟩,⟨Z799,(R u37 Z1907 37),(R u37 Z2706 37),Z3582⟩⟩,⟨⟨⟨Z87,Z3809,Z87,Z87⟩,(R u7 Z1132 7),(R u75 Z2214 75),Z2894⟩,⟨Z473,Z1531,Z2352,Z3200⟩,⟨Z694,Z1757,Z2488,Z3384⟩,⟨Z871,(R u101 Z1941 101),Z2758,Z3620⟩⟩,⟨⟨⟨Z247,Z3866,Z247,Z247⟩,(R Z1205 u20 20),Z2253,(R u57 Z2928 57)⟩,⟨(R u91 (R u75 Z522 75) 91),Z1547,Z2374,(R Z3236 u64 64)⟩,⟨(R u71 Z733 71),Z1825,(R Z2565 u58 58),Z3446⟩,⟨Z908,Z2051,Z2783,Z3689⟩⟩,⟨⟨⟨(R u7 Z305 7),(R (R Z3957 u60 60) u124 124),(R u7 Z305 7),(R u7 Z305 7)⟩,Z1288,(R u37 Z2284 37),(R u57 Z3011 57)⟩,⟨(R u75 Z576 75),Z1612,(R Z2407 u39 39),Z3305⟩,⟨Z774,Z1859,(R u51 (R Z2617 u19 19) 51),Z3527⟩,⟨Z1032,(R u57 Z2080 57),Z2803,Z3739⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3780,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1107,Z2167,Z2875⟩,⟨⟨(R u71 Z370 71),(R (R Z4144 u60 60) u124 124),(R u71 Z370 71),(R u71 Z370 71)⟩,(R Z1471 u30 30),Z2339,(R u121 Z3150 121)⟩,⟨(R Z651 u69 69),Z1732,(R Z2461 u64 64),Z3337⟩,⟨Z804,(R u37 Z1911 37),(R u101 Z2732 101),Z3591⟩⟩,⟨⟨⟨(R (R Z162 u3 3) u20 20),Z3827,(R (R Z162 u3 3) u20 20),(R (R Z162 u3 3) u20 20)⟩,(R u7 Z1145 7),Z2225,Z2909⟩,⟨Z479,Z1535,Z2359,Z3207⟩,⟨Z701,(R Z1761 u97 97),(R u57 (R u51 Z2503 51) 57),Z3390⟩,⟨Z883,Z2025,Z2765,Z3652⟩⟩,⟨⟨⟨(R Z268 u5 5),Z3875,(R Z268 u5 5),(R Z268 u5 5)⟩,Z1222,Z2260,(R u121 Z2933 121)⟩,⟨(R u91 (R u75 Z535 75) 91),Z1551,Z2379,(R Z3258 u123 123)⟩,⟨(R u71 Z746 71),Z1834,Z2574,Z3456⟩,⟨(R u84 (R u83 Z997 83) 84),Z2055,Z2790,Z3708⟩⟩,⟨⟨⟨Z334,Z4002,Z334,Z334⟩,(R (R (R Z1311 u10 10) u30 30) u58 58),Z2299,(R u57 Z3110 57)⟩,⟨Z599,(R (R Z1629 u30 30) u64 64),Z2412,(R Z3312 u124 124)⟩,⟨Z778,Z1867,Z2647,Z3534⟩,⟨Z1058,(R u121 Z2102 121),(R u51 Z2807 51),Z3752⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z3786,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1113,Z2172,(R Z2883 u64 64)⟩,⟨⟨(R u75 (R u65 Z415 65) 75),Z4154,(R u75 (R u65 Z415 65) 75),(R u75 (R u65 Z415 65) 75)⟩,(R (R Z1495 u89 89) u95 95),Z2343,(R (R (R Z3181 u30 30) u58 58) u64 64)⟩,⟨(R (R Z675 u10 10) u30 30),Z1749,Z2475,Z3351⟩,⟨Z809,Z1931,(R u101 Z2740 101),Z3611⟩⟩,⟨⟨⟨Z180,Z3831,Z180,Z180⟩,Z1184,Z2232,(R u57 Z2920 57)⟩,⟨Z484,Z1539,Z2366,Z3211⟩,⟨Z705,(R u51 Z1773 51),Z2541,Z3405⟩,⟨(R Z888 u20 20),Z2030,Z2769,Z3658⟩⟩,⟨⟨⟨Z285,Z3879,Z285,Z285⟩,(R u84 Z1227 84),(R Z2270 u124 124),(R (R u121 (R Z2945 u89 89) 121) u123 123)⟩,⟨Z563,Z1557,Z2385,(R (R Z3263 u95 95) u123 123)⟩,⟨Z761,Z1840,Z2590,Z3470⟩,⟨(R u84 (R u83 Z1003 83) 84),(R Z2059 u103 103),Z2794,Z3715⟩⟩,⟨⟨⟨(R u7 Z340 7),(R (R Z4031 u60 60) u124 124),(R u7 Z340 7),(R u7 Z340 7)⟩,Z1331,(R u101 Z2313 101),(R u57 Z3117 57)⟩,⟨Z609,Z1648,Z2424,Z3317⟩,⟨Z788,(R u37 Z1875 37),Z2659,Z3550⟩,⟨Z1076,Z2128,Z2815,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z3792,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1125,(R Z2194 u11 11),Z2888⟩,⟨⟨Z467,(R (R Z4166 u60 60) u124 124),Z467,Z467⟩,Z1527,Z2347,Z3186⟩,⟨Z682,Z1753,Z2484,Z3373⟩,⟨(R u1 Z830 1),(R u101 Z1936 101),Z2753,Z3616⟩⟩,⟨⟨⟨(R u84 Z184 84),Z3837,(R u84 Z184 84),(R u84 Z184 84)⟩,Z1197,Z2241,(R u57 Z2924 57)⟩,⟨Z488,Z1543,Z2370,(R Z3232 u64 64)⟩,⟨(R u7 Z719 7),Z1818,Z2557,Z3437⟩,⟨(R u84 Z904 84),(R Z2035 u39 39),Z2773,Z3666⟩⟩,⟨⟨⟨Z289,Z3883,Z289,Z289⟩,(R u57 Z1244 57),(R Z2275 u124 124),(R u121 Z2980 121)⟩,⟨(R (R Z569 u10 10) u11 11),Z1569,Z2394,Z3298⟩,⟨Z770,Z1850,(R u51 Z2600 51),Z3491⟩,⟨(R (R u84 Z1022 84) u92 92),(R u57 Z2067 57),Z2798,Z3721⟩⟩,⟨⟨⟨(R u7 Z344 7),Z4105,(R u7 Z344 7),(R u7 Z344 7)⟩,(R (R Z1337 u89 89) u92 92),(R u101 Z2322 101),(R u121 Z3132 121)⟩,⟨Z628,(R (R Z1657 u92 92) u95 95),(R Z2433 u103 103),Z3322⟩,⟨Z795,(R u101 Z1901 101),(R u84 Z2692 84),Z3566⟩,⟨Z1086,(R (R Z2142 u10 10) u58 58),Z2834,Z3760⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
