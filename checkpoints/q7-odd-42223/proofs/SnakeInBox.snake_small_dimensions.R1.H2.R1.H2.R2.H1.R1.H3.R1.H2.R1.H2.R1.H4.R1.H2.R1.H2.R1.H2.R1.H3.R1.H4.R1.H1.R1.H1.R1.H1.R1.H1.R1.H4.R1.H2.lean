import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s2460953 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 13087506460) (lf 57349) (lf 57349)) (lf 8412526040113757855906) (lf 663631) (lf 811091)) (node (node (lf 9961593105864873607174) (lf 12885450816) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 12819243183) (lf 15101272277) (lf 3285391)) (node (lf 1252017190627065862) (lf 12752044182) (lf 15504007331) (lf 3227975)) (node (lf 53330676293663) (lf 1597507) (lf 16040943843) (lf 3539325))) (node (node (node (lf 4630814725) (lf 11274879016) (lf 4630814725) (lf 4630814725)) (lf 1384489) (lf 101553901283135817486237712) (lf 7852433461)) (node (node (lf 10805715085) (lf 14227767363) (lf 10805715085) (lf 10805715085)) (lf 62125695639569) (lf 6241869909) (lf 3293455)) (node (lf 84628054144109948558278664) (lf 1126002723126591642) (lf 128108474179749) (lf 3342673)) (node (lf 106113677893785) (lf 97926090784102505085681668) (lf 110016382146554406048989228) (lf 12080021511))) (node (node (node (lf 581639) (lf 13892943916) (lf 581639) (lf 581639)) (lf 1044931881915957384) (lf 102762974726248130400632900) (lf 16846119099)) (node (node (lf 46730922074131) (lf 15301640264) (lf 46730922074131) (lf 46730922074131)) (lf 132503030800529) (lf 1008927827197264028) (lf 3178789)) (node (lf 981871590655615122) (lf 532509) (lf 1071984270166999238) (lf 3375461)) (node (lf 12013854883) (lf 99135754527523827993837576) (lf 69826438324271) (lf 15033491552))) (node (node (node (lf 92918464454789) (lf 125356405981236) (lf 92918464454789) (lf 92918464454789)) (lf 130304007577765) (lf 14564253847) (lf 17114718399)) (node (node (lf 117108525703317) (lf 123159530176596) (lf 117108525703317) (lf 117108525703317)) (lf 3825639461) (lf 12986944728738600517712) (lf 3506485)) (node (lf 6375612447) (lf 12953575583) (lf 13282160193960349040712) (lf 3441009)) (node (lf 95119098552483) (lf 1053962173398220994) (lf 13577312605488242360368) (lf 13087473688)))) (node (node (node (node (lf 1106053) (lf 116558702215196) (lf 1106053) (lf 1106053)) (lf 1368103) (lf 1695943) (lf 2056419)) (node (node (lf 1695889) (lf 13893107776) (lf 1695889) (lf 1695889)) (lf 12819226791) (lf 104576584825608357357961242) (lf 3482023)) (node (lf 10671562903) (lf 31339638497305) (lf 55531981545509) (lf 3424585)) (node (lf 53328528744465) (lf 811075) (lf 1941613) (lf 3441023))) (node (node (node (lf 11074084997) (lf 123156577386536) (lf 11074084997) (lf 11074084997)) (lf 89464347826477860678582308) (lf 5704933395) (lf 2056315)) (node (node (lf 14027202705) (lf 15301640259) (lf 14027202705) (lf 14027202705)) (lf 106114751783085) (lf 6510321741) (lf 3227927)) (node (lf 84628054252200188107194376) (lf 4362559517) (lf 1062975421309026468) (lf 3473749)) (node (lf 123708011454621) (lf 125908377182341) (lf 132507057627309) (lf 12885426183))) (node (node (node (lf 1630343) (lf 126455380754476) (lf 1630343) (lf 1630343)) (lf 102815948431523) (lf 102762974726246480931749908) (lf 1711434936395595868)) (node (node (lf 46730922074117) (lf 14227767375) (lf 46730922074117) (lf 46730922074117)) (lf 3557187603) (lf 69825498701855) (lf 3408169)) (node (lf 88521223397525) (lf 1564735) (lf 1071983720075411622) (lf 3506533)) (node (lf 1351717) (lf 745551) (lf 9372026984762366017742) (lf 15436144742))) (node (node (node (lf 756683911430455428) (lf 105565599039546) (lf 756683911430455428) (lf 756683911430455428)) (lf 1062946280693907596) (lf 122060287819926) (lf 2089201)) (node (node (lf 99516339626117) (lf 139652204838996) (lf 99516339626117) (lf 99516339626117)) (lf 93091568007182266614972436) (lf 12986944727638820388896) (lf 3277119)) (node (lf 10805829787) (lf 9371810785588751483038) (lf 132506789404841) (lf 3539313)) (node (lf 125905692565667) (lf 7315529805) (lf 8892402629997261095088) (lf 116558433779736)))) (node (node (node (node (lf 1204359) (lf 131951865233436) (lf 1204359) (lf 1204359)) (lf 11342766243) (lf 53331750395977) (lf 1859763)) (node (node (lf 927837191354318982) (lf 126456722931776) (lf 927837191354318982) (lf 927837191354318982)) (lf 1450033) (lf 14832853147) (lf 3547567)) (node (lf 1237139) (lf 105015911211163) (lf 59930162274341) (lf 3162443)) (node (lf 87046200935750735069642768) (lf 1859779) (lf 7584194661) (lf 10200743943))) (node (node (node (lf 11074183301) (lf 139649252048936) (lf 11074183301) (lf 11074183301)) (lf 89464347826477860678565896) (lf 1794259) (lf 1007675)) (node (node (lf 10134659219) (lf 16107044931) (lf 10134659219) (lf 10134659219)) (lf 106114751766697) (lf 123709890977949) (lf 3408153)) (node (lf 972865490711134344) (lf 3959791645) (lf 108203214782563847118798918) (lf 3318163)) (node (lf 8265006124671624741008) (lf 1630279) (lf 1080994218401956012) (lf 1597575))) (node (node (node (lf 40134925950981) (lf 105565196386356) (lf 40134925950981) (lf 40134925950981)) (lf 1417261) (lf 119311307415701) (lf 69826438225983)) (node (node (lf 86321931657363) (lf 15301640271) (lf 86321931657363) (lf 86321931657363)) (lf 12148170899) (lf 9371954918371161129118) (lf 3522857)) (node (lf 121506572181645) (lf 69823216705583) (lf 57731273498665) (lf 3424615)) (node (lf 29140078370853) (lf 1679555) (lf 9372022478413690945710) (lf 17046757502))) (node (node (node (lf 112711552868493) (lf 12482895930) (lf 112711552868493) (lf 112711552868493)) (lf 3288719399) (lf 53332287332377) (lf 1974465)) (node (node (lf 6641530511650192507012) (lf 139653010145376) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 99517749035156) (lf 6913040483) (lf 3440961)) (node (lf 12819095707) (lf 4362592289) (lf 15638241449) (lf 3187075)) (node (lf 125905692598437) (lf 15906513101) (lf 958547) (lf 131951596797976)))) (node (node (node (node (lf 1597603) (lf 102265856147496) (lf 1597603) (lf 1597603)) (lf 127005338427555) (lf 53331750363153) (lf 958549)) (node (node (lf 5435957257) (lf 1597512) (lf 5435957257) (lf 5435957257)) (lf 62125695672361) (lf 9224371956933029675162) (lf 3162383)) (node (lf 31337759285257) (lf 855786745484361882) (lf 107598678058756990325784612) (lf 3293515)) (node (lf 123705863954589) (lf 55531042054213) (lf 7584194605) (lf 11274616839))) (node (node (node (lf 1105927) (lf 11543273516) (lf 1105927) (lf 1105927)) (lf 128104447402121) (lf 46734814781461) (lf 17114816747)) (node (node (lf 14161207443) (lf 647240) (lf 14161207443) (lf 14161207443)) (lf 132504104607917) (lf 123709890863261) (lf 3522841)) (node (lf 102814874558611) (lf 4362510365) (lf 128108608643239) (lf 3473761)) (node (lf 11476967587) (lf 40136939708425) (lf 69826572574823) (lf 1695879))) (node (node (node (lf 40134926082057) (lf 12080242740) (lf 40134926082057) (lf 40134926082057)) (lf 97318390292621) (lf 990909030104334484) (lf 14093884496544365527102)) (node (node (lf 117108525670547) (lf 16107044943) (lf 117108525670547) (lf 117108525670547)) (lf 12550824099) (lf 53332690051105) (lf 3309873)) (node (lf 990878240020267148) (lf 106115691405487) (lf 62129454227529) (lf 3309933)) (node (lf 55528088969221) (lf 1925327) (lf 62129856716849) (lf 98966247473176))) (node (node (node (lf 385041) (lf 125356808634426) (lf 385041) (lf 385041)) (lf 4228243495) (lf 14564368537) (lf 3187075)) (node (node (lf 7822230220957683957892) (lf 131956831289446) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 104465551376534) (lf 15504023779) (lf 3547567)) (node (lf 14966841503) (lf 12953575601) (lf 109412288176133265261609002) (lf 3416479)) (node (lf 99517413499013) (lf 15906611405) (lf 974899) (lf 98966515908636))))) (node (node (node (node (node (lf 155655) (lf 10469572636) (lf 155655) (lf 155655)) (lf 8412490009117514285188) (lf 647239) (lf 811059)) (node (node (lf 1187975) (lf 13087801408) (lf 1187975) (lf 1187975)) (lf 16040468655) (lf 14564368537) (lf 3326211)) (node (lf 87421443301523) (lf 104465551376534) (lf 15772442787) (lf 3342663)) (node (lf 53328528777241) (lf 565315) (lf 16846282987) (lf 3359103))) (node (node (node (lf 78582687194285503361908741) (lf 11274936360) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 26940786663461) (lf 123709085556881) (lf 8523800679)) (node (node (lf 10805715081) (lf 14228676692) (lf 10805715081) (lf 10805715081)) (lf 91880723694654925561987088) (lf 53332555767885) (lf 3326223)) (node (lf 84628054252200188107210772) (lf 9224227823600260169882) (lf 1062977070778040516) (lf 3375445)) (node (lf 123705863938201) (lf 125908377247941) (lf 132507057873069) (lf 12080701492))) (node (node (node (lf 1122439) (lf 116559775957036) (lf 1122439) (lf 1122439)) (lf 1044931881915941000) (lf 102762089264516544363790356) (lf 1144052309766652090)) (node (node (lf 46732801122323) (lf 15435874376) (lf 46732801122323) (lf 46732801122323)) (lf 8855301943827497320592) (lf 1008927826794610844) (lf 3211559)) (node (lf 1286173) (lf 434221) (lf 1071984270166999206) (lf 3391845)) (node (lf 15235080355) (lf 99135754527527676485877768) (lf 69826438291503) (lf 15301640199))) (node (node (node (lf 92919001325701) (lf 126455917625396) (lf 92919001325701) (lf 92919001325701)) (lf 792728653582860428) (lf 122060287918278) (lf 17114587327)) (node (node (lf 99516071190661) (lf 125358553464916) (lf 99516071190661) (lf 99516071190661)) (lf 3825639445) (lf 12986944728738600517664) (lf 3522869)) (node (lf 4228112407) (lf 12819325103) (lf 15638257893) (lf 3457393)) (node (lf 99517145063587) (lf 1679437) (lf 13577312604388730732592) (lf 10201137176)))) (node (node (node (node (lf 1204357) (lf 123155772080156) (lf 1204357) (lf 1204357)) (lf 56627600613411) (lf 1827023) (lf 2056403)) (node (node (lf 1302663) (lf 116561118134336) (lf 1302663) (lf 1302663)) (lf 16040452263) (lf 14967087323) (lf 3490053)) (node (lf 1253527) (lf 35737953443865) (lf 59930430971973) (lf 3457353)) (node (lf 53330676293657) (lf 1614019) (lf 62129722712165) (lf 3473791))) (node (node (node (lf 13221568645) (lf 125355600674856) (lf 13221568645) (lf 13221568645)) (lf 89464347790445215167578120) (lf 1745107) (lf 1040507)) (node (node (lf 7674638256168252833928) (lf 15302418532) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 132503030849709) (lf 6510321693) (lf 3277079)) (node (lf 88520954929289) (lf 532539) (lf 1062977070777794724) (lf 3490133)) (node (lf 106113677861009) (lf 954875284410613892) (lf 130307497500845) (lf 12886007872))) (node (node (node (lf 1122313) (lf 131952938975276) (lf 1122313) (lf 1122313)) (lf 129205167038635) (lf 102762974726248130400518164) (lf 2089087)) (node (node (lf 46732801155093) (lf 14228774996) (lf 46732801155093) (lf 46732801155093)) (lf 1482931) (lf 15101321435) (lf 3424553)) (node (lf 88521223397517) (lf 69823350956091) (lf 1908841) (lf 3539301)) (node (lf 29139809902627) (lf 876623) (lf 8855513644349823500462) (lf 16107044871))) (node (node (node (lf 756688309476966532) (lf 12482797626) (lf 756688309476966532) (lf 756688309476966532)) (lf 1062944631225090188) (lf 122059885166742) (lf 2089185)) (node (node (lf 117108525670533) (lf 125359358771296) (lf 117108525670533) (lf 117108525670533)) (lf 12148162724) (lf 15101321437) (lf 3350935)) (node (lf 10805829783) (lf 1581121) (lf 15638257833) (lf 3359091)) (node (lf 125906229436579) (lf 7315497029) (lf 974965) (lf 123155503644696)))) (node (node (node (node (lf 1335431) (lf 139648446742556) (lf 1335431) (lf 1335431)) (lf 127004935774371) (lf 62127843418185) (lf 1728691)) (node (node (lf 1187857) (lf 131954281152576) (lf 1187857) (lf 1187857)) (lf 62125695688749) (lf 14967070931) (lf 3211529)) (node (lf 1302679) (lf 138001528610971) (lf 107598678076773038304280644) (lf 3195211)) (node (lf 87046201075363972919820304) (lf 1613893) (lf 62129722662989) (lf 10201653272))) (node (node (node (lf 13221666949) (lf 98967589650476) (lf 13221666949) (lf 13221666949)) (lf 92919941079177) (lf 1728659) (lf 8523833451)) (node (node (lf 10403094675) (lf 16107724912) (lf 10403094675) (lf 10403094675)) (lf 97318390276241) (lf 121510733455517) (lf 3424537)) (node (lf 972865490711117960) (lf 483373) (lf 108203214782563847118798886) (lf 3375457)) (node (lf 1335331) (lf 12027628456416746422278) (lf 1080994217999302828) (lf 1105992))) (node (node (node (lf 22541666230281) (lf 12080144436) (lf 22541666230281) (lf 22541666230281)) (lf 3288703013) (lf 990910679573217476) (lf 14093884496544902529118)) (node (node (lf 99516071190675) (lf 15302516836) (lf 99516071190675) (lf 99516071190675)) (lf 1532083) (lf 1843297) (lf 3195179)) (node (lf 720662262378037388) (lf 11732417495893935505438) (lf 62129454243913) (lf 3457383)) (node (lf 55528357437477) (lf 1794253) (lf 1974385) (lf 85772107743256))) (node (node (node (lf 95118293049477) (lf 13893058618) (lf 95118293049477) (lf 95118293049477)) (lf 4228259887) (lf 48933972287513) (lf 1843393)) (node (node (lf 7822122132367603810436) (lf 126459138850916) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 12148048020) (lf 7181475939) (lf 3473729)) (node (lf 14966579355) (lf 4362543153) (lf 16175145129) (lf 3219847)) (node (lf 99517145063557) (lf 14832738501) (lf 1007735) (lf 139648178307096)))) (node (node (node (node (lf 873787397950718084) (lf 105564391079976) (lf 873787397950718084) (lf 873787397950718084)) (lf 15503515811) (lf 62127843385361) (lf 958517)) (node (node (lf 5436088337) (lf 1695811) (lf 5436088337) (lf 5436088337)) (lf 62125695672337) (lf 1810525) (lf 3211535)) (node (lf 48929945329673) (lf 1126004372998078634) (lf 107598678076771388835266596) (lf 3342667)) (node (lf 106113677910169) (lf 46734143692805) (lf 7315693645) (lf 11275395112))) (node (node (node (lf 73735) (lf 13087637548) (lf 73735) (lf 73735)) (lf 792726454291169416) (lf 51133264076869) (lf 17114816731)) (node (node (lf 7748434236364146507923) (lf 1695816) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 132503030833297) (lf 121510330736797) (lf 3195163)) (node (lf 120409073885339) (lf 532533) (lf 128108608413863) (lf 3490145)) (node (lf 12013838499) (lf 44535120437257) (lf 62129856897071) (lf 14227767303))) (node (node (node (lf 79791760533807327459983364) (lf 13893009460) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 130304007577771) (lf 990910679573102740) (lf 14093884494345342271550)) (node (node (lf 117110136283283) (lf 16107823216) (lf 117110136283283) (lf 117110136283283)) (lf 12550824083) (lf 53332690018385) (lf 3391797)) (node (lf 990879889489035404) (lf 106115691405471) (lf 62129454227497) (lf 3285391)) (node (lf 55528894341157) (lf 1794243) (lf 13577312605488510992464) (lf 102264782405656))) (node (node (node (lf 647185) (lf 126456320278586) (lf 647185) (lf 647185)) (lf 7449468967) (lf 1843417) (lf 3195139)) (node (node (lf 7822230220957885309060) (lf 139653412798566) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 12752142502) (lf 15772459235) (lf 3178821)) (node (lf 1318945) (lf 12953575585) (lf 16040960235) (lf 3441021)) (node (lf 125906229502117) (lf 14832738445) (lf 1007715) (lf 102265050841116))))) (node (node (node (node (node (lf 286727) (lf 10469629980) (lf 286727) (lf 286727)) (lf 8412526037914533249156) (lf 778319) (lf 679987)) (node (node (lf 1302673) (lf 12885491776) (lf 1302673) (lf 1302673)) (lf 11745452199) (lf 15101272217) (lf 3350935)) (node (lf 10268893331) (lf 35737953542185) (lf 8634112179769926238370) (lf 3375433)) (node (lf 53330676293661) (lf 581699) (lf 16040943787) (lf 3383707))) (node (node (node (lf 9463472261) (lf 13892911144) (lf 9463472261) (lf 9463472261)) (lf 31339370061861) (lf 1728595) (lf 1908953)) (node (node (lf 11879456905) (lf 15033172035) (lf 11879456905) (lf 11879456905)) (lf 91882494582086001678942224) (lf 6510321749) (lf 3195157)) (node (lf 84628054252196339615170568) (lf 4362559541) (lf 1062977070778040484) (lf 3391829)) (node (lf 106113677893777) (lf 117111747289221) (lf 130307900350637) (lf 12482723847))) (node (node (node (lf 1237127) (lf 123156845821996) (lf 1237127) (lf 1237127)) (lf 10994520702001000833058) (lf 102762974726248130400632852) (lf 1007725)) (node (node (lf 46731190542357) (lf 16107044936) (lf 46731190542357) (lf 46731190542357)) (lf 8855301943827497287824) (lf 1826911) (lf 3309863)) (node (lf 2214830101) (lf 434205) (lf 1044962122311188646) (lf 3424613)) (node (lf 15235113123) (lf 99135754527527676485861384) (lf 132507192090855) (lf 15301927012))) (node (node (node (lf 92919001391241) (lf 131953475846196) (lf 92919001391241) (lf 92919001391241)) (lf 1062946280693907620) (lf 122060287918230) (lf 140204578824383)) (node (node (lf 117108257235077) (lf 126458065109076) (lf 117108257235077) (lf 117108257235077)) (lf 31339638464533) (lf 12986944728738600452128) (lf 3211577)) (node (lf 6375596055) (lf 12819325087) (lf 128108608659625) (lf 3482023)) (node (lf 125905424130211) (lf 5436448837) (lf 16175194349) (lf 10201194520)))) (node (node (node (node (lf 1335429) (lf 125354795368476) (lf 1335429) (lf 1335429)) (lf 56628003282983) (lf 1958095) (lf 2056371)) (node (node (lf 1433735) (lf 123158187999296) (lf 1433735) (lf 1433735)) (lf 16040583343) (lf 14832853203) (lf 3514795)) (node (lf 10671546515) (lf 1405158271937314856) (lf 59930430971941) (lf 3490121)) (node (lf 53330676293649) (lf 1630403) (lf 7584194667) (lf 3506559))) (node (node (node (lf 10000375941) (lf 126455112319016) (lf 10000375941) (lf 10000375941)) (lf 89464347826474012186542088) (lf 14698586323) (lf 1007723)) (node (node (lf 1204243) (lf 15435874371) (lf 1204243) (lf 1204243)) (lf 106114751783081) (lf 6241820749) (lf 3326231)) (node (lf 972865490711134356) (lf 3959857181) (lf 1892455) (lf 3539285)) (node (lf 123705863905425) (lf 1026932878448541828) (lf 1080994218402152652) (lf 1597447))) (node (node (node (lf 22541666164741) (lf 139649520484396) (lf 22541666164741) (lf 22541666164741)) (lf 129205167022243) (lf 121510330785989) (lf 69827243663455)) (node (node (lf 46732801122309) (lf 15033172047) (lf 46732801122309) (lf 46732801122309)) (lf 12550840499) (lf 15101321375) (lf 3457321)) (node (lf 121506840682651) (lf 69823350956079) (lf 62129454243941) (lf 3359079)) (node (lf 55528088969251) (lf 12175328519692063703106) (lf 9372026984762365821102) (lf 16107233392))) (node (node (node (lf 95117487743109) (lf 13087752250) (lf 95117487743109) (lf 95117487743109)) (lf 1062946280693858444) (lf 1777753) (lf 2089153)) (node (node (lf 117110136348821) (lf 126458870415456) (lf 117110136348821) (lf 117110136348821)) (lf 12148162708) (lf 15101321377) (lf 3375425)) (node (lf 12819112095) (lf 4362592313) (lf 16175145189) (lf 3252619)) (node (lf 99517413531813) (lf 7315496973) (lf 1007733) (lf 125354526933016)))) (node (node (node (node (lf 1335443) (lf 94569274638376) (lf 1335443) (lf 1335443)) (lf 11745435815) (lf 62128917192781) (lf 137454121795762)) (node (node (lf 2214731789) (lf 139650862661696) (lf 2214731789) (lf 2214731789)) (lf 35737416622121) (lf 16846151899) (lf 3227913)) (node (lf 1253401) (lf 102816351084699) (lf 107598678076773038304280612) (lf 3244363)) (node (lf 88521357631641) (lf 46734412161093) (lf 62129722662957) (lf 10469212167))) (node (node (node (lf 13221798021) (lf 102266124582956) (lf 13221798021) (lf 13221798021)) (lf 128104447402149) (lf 14698569875) (lf 8523833435)) (node (node (lf 12013707411) (lf 17046683715) (lf 12013707411) (lf 12013707411)) (lf 132503030833321) (lf 123709890928845) (lf 3473689)) (node (lf 10404224882845128286226) (lf 483357) (lf 108203214755541699262988326) (lf 3408225)) (node (lf 2617548835) (lf 12027736546106338197510) (lf 1957999) (lf 1695751))) (node (node (node (lf 40133852274697) (lf 13087703092) (lf 40133852274697) (lf 40133852274697)) (lf 7315234853) (lf 990910679573217428) (lf 14093884496544902529086)) (node (node (lf 117108257235091) (lf 15435874383) (lf 117108257235091) (lf 117108257235091)) (lf 1466531) (lf 53332690051161) (lf 3244331)) (node (lf 990879889489084564) (lf 11732696719070832476190) (lf 62129454243881) (lf 3211625)) (node (lf 29139809902597) (lf 1925325) (lf 62129856946257) (lf 92369177608216))) (node (node (node (lf 112711552966797) (lf 116560715481146) (lf 112711552966797) (lf 112711552966797)) (lf 7449485359) (lf 53332287234073) (lf 139654084690112)) (node (node (lf 7822230220957885309074) (lf 131956697071716) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 12819259559) (lf 6778806307) (lf 3506497)) (node (lf 12819095703) (lf 4362477601) (lf 1080992019110461608) (lf 3375485)) (node (lf 125906229469349) (lf 15906480325) (lf 974947) (lf 92369446043676)))) (node (node (node (node (lf 2483101701) (lf 11274838056) (lf 2483101701) (lf 2483101701)) (lf 15503581351) (lf 62128917192721) (lf 7852564565)) (node (node (lf 5436219409) (lf 1597519) (lf 5436219409) (lf 5436219409)) (lf 35737416572945) (lf 53332555817045) (lf 3244303)) (node (lf 31338296188937) (lf 1126004372998078618) (lf 107598678076773038304034852) (lf 3178833)) (node (lf 123705863954585) (lf 55530236715013) (lf 7315693613) (lf 11543085063))) (node (node (node (lf 188423) (lf 11543314476) (lf 188423) (lf 188423)) (lf 1044931881915957412) (lf 51133264076821) (lf 17114816699)) (node (node (lf 1220629) (lf 14227767368) (lf 1220629) (lf 1220629)) (lf 106114751733905) (lf 1008927827197329612) (lf 3178785)) (node (lf 120409073901723) (lf 4362444829) (lf 131407143526599) (lf 3514795)) (node (lf 15235063971) (lf 48933703852041) (lf 69826572574767) (lf 14228185172))) (node (node (node (lf 79791760605864921497911300) (lf 116560312827956) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 130303739125925) (lf 14564352151) (lf 17114816735)) (node (node (lf 86321931657349) (lf 17046683727) (lf 86321931657349) (lf 86321931657349)) (lf 1482805) (lf 53332555800657) (lf 3424565)) (node (lf 2214846487) (lf 140200686117051) (lf 57731139051561) (lf 3375473)) (node (lf 55528894275589) (lf 1925315) (lf 13577312605488510992432) (lf 105563317338136))) (node (node (node (lf 647199) (lf 131953878499386) (lf 647199) (lf 647199)) (lf 7449600047) (lf 15101272217) (lf 3227907)) (node (node (lf 1237015) (lf 139654083887216) (lf 1237015) (lf 1237015)) (lf 12752142486) (lf 15369789603) (lf 3195205)) (node (lf 35736342749209) (lf 12953460897) (lf 16846266603) (lf 3473789)) (node (lf 125905692565637) (lf 8707854109071898083468) (lf 1007699) (lf 105563585773596))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 13892812828) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 8412526040113757855876) (lf 909391) (lf 111830139851395718072385586)) (node (node (lf 1433745) (lf 12885549120) (lf 1433745) (lf 1433745)) (lf 12819226795) (lf 1794139) (lf 3449251)) (node (lf 10671562903) (lf 35737953542169) (lf 1876069) (lf 3408201)) (node (lf 35736342700049) (lf 680003) (lf 9224444023324234498218) (lf 3408255))) (node (node (node (lf 10000343173) (lf 116559507521576) (lf 10000343173) (lf 10000343173)) (lf 89462576903014139050622984) (lf 6107603027) (lf 1900760)) (node (node (lf 11879587985) (lf 15033983072) (lf 11879587985) (lf 11879587985)) (lf 97318524526761) (lf 53332555767837) (lf 3211543)) (node (lf 84628054252200188107210760) (lf 4362559533) (lf 1044961022799544484) (lf 3424597)) (node (lf 123705863938193) (lf 125907840311429) (lf 132507057823917) (lf 12483354682))) (node (node (node (lf 1368199) (lf 125355869110316) (lf 1368199) (lf 1368199)) (lf 102816082665643) (lf 102762974708232082422267924) (lf 893021)) (node (node (lf 29138736029701) (lf 17046683720) (lf 29138736029701) (lf 29138736029701)) (lf 3557187619) (lf 69825498701915) (lf 3326247)) (node (lf 6241361941) (lf 368669) (lf 1071984270166769830) (lf 3457381)) (node (lf 8338730055520019054755) (lf 647245) (lf 140203773452463) (lf 15435874311))) (node (node (node (lf 684626317392527492) (lf 139650057355316) (lf 684626317392527492) (lf 684626317392527492)) (lf 8707655931444491223180) (lf 118761350283414) (lf 1148555359906676926)) (node (node (lf 117110136316053) (lf 131955623329876) (lf 117110136316053) (lf 117110136316053)) (lf 3557072917) (lf 12986944728738332016672) (lf 3211583)) (node (lf 6375858207) (lf 17114325179) (lf 16175145191) (lf 3506545)) (node (lf 99517413499043) (lf 6241787981) (lf 16175194289) (lf 13892780056)))) (node (node (node (node (lf 1597573) (lf 126454307012636) (lf 1597573) (lf 1597573)) (lf 10847144907794593103878) (lf 1712209) (lf 1859795)) (node (node (lf 1695919) (lf 125357211287616) (lf 1695919) (lf 1695919)) (lf 8781505959783715651750) (lf 16846135515) (lf 3522821)) (node (lf 10671546515) (lf 1531963) (lf 57731139018789) (lf 3539273)) (node (lf 87045020344130017658339344) (lf 1728707) (lf 7315742821) (lf 3539327))) (node (node (node (lf 13221601413) (lf 131952670539816) (lf 13221601413) (lf 13221601413)) (lf 89464347826477860678582280) (lf 14295916691) (lf 1007707)) (node (node (lf 1543675923) (lf 15436636262) (lf 1543675923) (lf 1543675923)) (lf 132503030849705) (lf 6241820701) (lf 3375385)) (node (lf 972861642219094152) (lf 483381) (lf 61029808136231) (lf 3359067)) (node (lf 8265006124671624773776) (lf 1026937276495052932) (lf 1080994218402152620) (lf 1105987))) (node (node (node (lf 40133852209157) (lf 102266661453876) (lf 40133852209157) (lf 40133852209157)) (lf 1053937981860438178) (lf 121510599237781) (lf 69826975227967)) (node (node (lf 83418980840616371454885892) (lf 15034081376) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 12148170915) (lf 17114587355) (lf 3506473)) (node (lf 121506572230805) (lf 69823350956063) (lf 57731273498697) (lf 3408231)) (node (lf 55528894275619) (lf 1695949) (lf 9372026984762097385646) (lf 17046683655))) (node (node (node (lf 95118293082253) (lf 12482838586) (lf 95118293082253) (lf 95118293082253)) (lf 1433647) (lf 53332287332425) (lf 1974497)) (node (node (lf 117110136283269) (lf 131956428636256) (lf 117110136283269) (lf 117110136283269)) (lf 99517749035156) (lf 1859683) (lf 3408193)) (node (lf 10671579287) (lf 4362592305) (lf 132506789388457) (lf 3449251)) (node (lf 95119098552453) (lf 14832771277) (lf 958563) (lf 126454038577176)))) (node (node (node (node (lf 1597587) (lf 98967321215016) (lf 1597587) (lf 1597587)) (lf 15503532199) (lf 62128917192777) (lf 958565)) (node (node (lf 3288473609) (lf 589891) (lf 3288473609) (lf 3288473609)) (lf 62125695688745) (lf 14967070875) (lf 3326217)) (node (lf 31338296188949) (lf 138001260044443) (lf 107598382910851810972958756) (lf 3260747)) (node (lf 106113677910173) (lf 55530505183301) (lf 7584194637) (lf 10470088732))) (node (node (node (lf 7231862348606289805445) (lf 105564659515436) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 97318121824393) (lf 1744981) (lf 8523833403)) (node (node (lf 14161191059) (lf 17047249022) (lf 14161191059) (lf 14161191059)) (lf 106114751766673) (lf 123709890928797) (lf 3490073)) (node (lf 102815008792731) (lf 4362510381) (lf 108203214782563847118569510) (lf 3440993)) (node (lf 11208532131) (lf 1035941177349128326) (lf 69826572574827) (lf 1105999))) (node (node (node (lf 40134926016521) (lf 12080185396) (lf 40134926016521) (lf 40134926016521)) (lf 97318390292645) (lf 972894631594852500) (lf 14093884496544902398014)) (node (node (lf 99516339626131) (lf 15436734566) (lf 99516339626131) (lf 99516339626131)) (lf 1466515) (lf 53332690051153) (lf 3178801)) (node (lf 990879889489084556) (lf 12953575611) (lf 57731273269289) (lf 3359083)) (node (lf 55528894308389) (lf 1794255) (lf 62129856946225) (lf 94568200896536))) (node (node (node (lf 918820095555379332) (lf 123157785346106) (lf 918820095555379332) (lf 918820095555379332)) (lf 4228243499) (lf 1777877) (lf 3162371)) (node (node (lf 7822230218758660702340) (lf 139653278580836) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 12013854871) (lf 6913024035) (lf 3522881)) (node (lf 14966579351) (lf 11806208975238511067168) (lf 7449976939) (lf 3391869)) (node (lf 125905424130181) (lf 13758931085) (lf 974931) (lf 94568469331996)))) (node (node (node (node (lf 4630585349) (lf 13087604776) (lf 4630585349) (lf 4630585349)) (lf 8486285992611741450374) (lf 101553310987325458780586000) (lf 7852564533)) (node (node (lf 9731940489) (lf 1695939) (lf 9731940489) (lf 9731940489)) (lf 62126769446953) (lf 6510321755) (lf 3260687)) (node (lf 84626873552489231146975240) (lf 1126004372998013082) (lf 128108474425541) (lf 3211601)) (node (lf 88521223381137) (lf 55531042086981) (lf 7315497005) (lf 11543830572))) (node (node (node (lf 319495) (lf 11543371820) (lf 319495) (lf 319495)) (lf 1044928033423917192) (lf 51132995510293) (lf 16846250171)) (node (node (lf 29138736029715) (lf 15033172040) (lf 29138736029715) (lf 29138736029715)) (lf 132504104607913) (lf 1008927827197329564) (lf 3211553)) (node (lf 120409073868947) (lf 532525) (lf 131407143297191) (lf 3539297)) (node (lf 11476983971) (lf 99135754527527676485877828) (lf 69826438324327) (lf 15033171975))) (node (node (node (lf 84122371432581) (lf 123157382692916) (lf 84122371432581) (lf 84122371432581)) (lf 130303739125901) (lf 14967054487) (lf 17114816703)) (node (node (lf 99516339658901) (lf 17047347326) (lf 99516339658901) (lf 99516339658901)) (lf 3557187621) (lf 53332555735073) (lf 3473717)) (node (lf 4228128799) (lf 12953575599) (lf 62129453998121) (lf 3408241)) (node (lf 88255274378863047984037892) (lf 1925339) (lf 13577312605488510795824) (lf 10201096216))) (node (node (node (lf 647215) (lf 139650460008506) (lf 647215) (lf 647215)) (lf 11879702695) (lf 1777817) (lf 3252619)) (node (lf 17044108140563) (lf 11946737814) (lf 15772475619) (lf 3211591)) (node (lf 53328528793625) (lf 106115624206496) (lf 15906726059) (lf 3506557)) (node (lf 125906229436549) (lf 1695823) (lf 1007667) (lf 10469531676))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x110e22185f10895 0x9021eec3dd0035 0x242225c569042e 0x9a22b4c1a70332) (w 0x1dc436b45f18622 0x1de436d48ff8d32 0x1a1e34386dc9203 0xf3433e876d0e29)) (q (w 0x1de439246dd800e 0x1bde34886f69207 0x1b7c482c7650e8d 0x19f2484c515120f) (w 0x1a6a33ec0070cfe 0x1c040867b0ee6 0x242e3b786f08cff 0xbfa486c1bd0a09))) (q (q (w 0x1e143a6490f8222 0x1dda489c7411223 0x1a3439549158ef2 0x15b42d385248e57) (w 0x24660378090922f 0x1a8e04086850d45 0x1bc136491b8e06 0x247e24d8648923b)) (q (w 0x181a490c0ed05e1 0x6b404846078ed6 0x35421784548ed7 0x248e39586e081ab) (w 0x118a492c7790d61 0x1a4437149278856 0x24a621686148dc7 0x1852495c4770c4d)))) (q (q (q (w 0xb3c00d492d8856 0x15942a1492f85a2 0xb2c17e493189f2 0x24d601a82f29267) (w 0x1e0a49bc30b06ed 0x15c429247838f0a 0x24ee08584669273 0x1d4249ec3a908b1)) (q (w 0x42c17e47518ede 0xbb24a0c2d3127f 0x1d724a1c2d101b6 0x251e32989458f06) (w 0x24543af49498bba 0x253621584669297 0x1ddc4a7c7790e69 0x254624186268eef))) (q (q (w 0x1486312852108ad 0x115a39dc73d0e75 0x11dc22a495388ee 0x255e25b845492ab) (w 0xf3434d87730e25 0x1e143ae49598102 0x257616582ea92b7 0x194c4afc7830e65)) (q (w 0x21b43d3801a92c3 0x1d163b7874490db 0x20ca451c8a30035 0x1dcc369496383e2) (w 0x20dc15f884a8da7 0xac415a8892857f 0x253c39242bf857e 0xbb24b2c4e9129f))))) (q (q (q (q (w 0x1aea4b3c2d101a6 0x10b422a46bb8ee6 0x25ae16782ea92d3 0x1d0a4b6c1e305d5) (w 0x1de63af87438ef2 0x2424b7c5e30a3a 0x5b40484971855a 0xc024bac28112e7)) (q (w 0x2424bbc21506be 0x241c28c435b86b6 0xb5417f490785d2 0x1d943be49798422) (w 0x25f6320832292f7 0x25fe30f862111c5 0x7b44c0c2b50485 0x26162c485e89307))) (q (q (w 0x148a4c3c1e705d5 0xa1c048498989f2 0x217430e88609317 0x7c4121498d92fe) (w 0x248c223498f856a 0x264e1ab82fc9323 0x13a23a6c95b0e99 0xc9441a495b894a)) (q (w 0xd9c17e4325866e 0x265e1538090932b 0xc74190816d1315 0xd6e1ac835a9317) (w 0xf34342c6850e35 0xd9417e49998d5a 0x924190499b85a6 0x267e19f8844933b)))) (q (q (q (w 0xf324d0c3630635 0x24bc17547138e26 0x16e42ed492f83da 0x268612389a09347) (w 0x269609b83650639 0x1c9a4d3c9a10122 0x26a63bd87278ede 0xa0e14582830481)) (q (w 0x26ae0d081a31119 0x196632d85f30cb1 0x196e0b9849709a1 0x14524d6c7730cf5) (w 0x1c441e649af89e2 0x85c2a146798cf2 0xabe15780908e23 0x2424d8c5830c29))) (q (q (w 0x10c423149b3820e 0xea429349b58996 0x1d6c37449b783ee 0x2041aa89b98d3e) (w 0x26ee16682ea86ab 0x806100800d040d 0x81e16983570639 0xc64320816f0281)) (q (w 0x15ac40a49bd8636 0x13c40ed81d71092 0x26fe2a585130a3a 0xf0a4e0c10b05fd) (w 0x1daa4e1c55f082e 0xac1d5419d833a 0x8fc292852707ea 0x1aca3b5c9b703ee)))))) (q (q (q (q (q (w 0x1cf435b490b9216 0x271603a826c936f 0x1a061e686810e2d 0xbea38bc3a30a51) (w 0x4ac11d49c78422 0x272606584468257 0x272e23980590251 0xbea4e6c3930885)) (q (w 0xe6422149cf8412 0x180422349d188de 0x129c4e849d38a32 0x275e23f862693ab) (w 0x2766238818b0245 0x276e1cc85590a39 0x144a4eec60b1275 0x1d0c36449df89e2))) (q (q (w 0x1c924f1c51d13c3 0x1d9435a49e5924a 0x1c541e649e78d9a 0x27a620b84e88e2b) (w 0x1adc117868d0d9d 0x7d4175468d8412 0x1b2e3b786ca8d6f 0x1a624f5c21705f5)) (q (w 0x27b6040871d0ee2 0x9aa344c6890d99 0x3b417646cd80ea 0x27c6241845493df) (w 0x2024f9c4f10a61 0xc1c44a469b8d36 0x1a4634886b893eb 0x27a235cc76f0d65)))) (q (q (q (w 0x1dbc39b89f788ea 0x25ec3a346b38d66 0x13a24bdc6490e8f 0x1d1c28949f98306) (w 0x23fe47f808093f7 0xaa404849fd8546 0x252c2f149ff856e 0xba430284449403)) (q (w 0x1b6e36d87251407 0x1112392c39913bd 0x129422249df8bfa 0x72411d4a058c32) (w 0xac0334a078096 0xbbc30984569413 0x283631f82069417 0xbfc17e828912e5))) (q (q (w 0x283e20c83c292e7 0x1b6a4e4c6211391 0x32c2528129124a 0xbc236dc61b08e2) (w 0x24bc4264925859a 0x22dc19d833f10ce 0x10ac22b492f8fa2 0x1c6e38d83cc9423)) (q (w 0x1192509c33b1129 0x10c42684a1588f6 0x1a5250bc46708d2 0x19dc00346958eda) (w 0x67c0ad46778ee2 0x18ac32b419f80de 0x286e3bd86489433 0x98a50ec249038d))))) (q (q (q (q (w 0x24250fc1e10492 0xf4c25f4a218f4e 0x13e42a044bf8986 0x288e20b85e28987) (w 0x28962ce859911e9 0x20aa4b8c2bd12e1 0x242513c1db03a2 0x118a514c36106be)) (q (w 0x1952515c48d0916 0xbea516c3490b6a 0x10242a34a2f842a 0x10e428c4a31881a) (w 0x40c09644398c02 0x1bc0a9410381a2 0x123c248831c9467 0x28d61fc84bc891f))) (q (q (w 0x192251bc1d7108d 0x183418c4a398b12 0x1d6c34f4319863e 0x18364dc8080863f) (w 0x1af234fc1f10a55 0x63c35ec6990ee2 0x1af4040475b8102 0x10e621c84408d7b)) (q (w 0x26e61a2832f0ff5 0x23d251dc5a70a55 0x92c18d4a3d83ae 0x29061698a3f8c7e) (w 0xbe2510c8731441 0xb4c17cc045008e 0x11a2521ca210122 0xfec1344a458216)))) (q (q (q (w 0x44c17e43fb87f2 0x29262628462948f 0xc6a525c63f0635 0xaac0484a4d8492) (w 0x1e1430342ab8576 0x25d605389748c0f 0x1a161e686850d8d 0x2562363c5b50a65)) (q (w 0x176c2f185b70542 0x29461cc83c0949f 0x1a529c0610475 0x18341a9467b8cf6) (w 0x17740b382a10c1b 0x19542ee82970ca6 0x199e31e866694ab 0x26b600389ad0d4d))) (q (q (w 0x14ca18fc31f0101 0x29662dc8a5789e2 0x1aa32dc40b0cb5 0xe341db406b8086) (w 0x174620685d0876f 0x2432282c3910a09 0x10342e7490d8722 0x173620685cc8b9f)) (q (w 0xeba2e4c40d0b91 0xe2c1d643af8716 0x134620584d0875b 0x87a2e5c40d0b95) (w 0x10c033421f808e 0x1a6021806880cf 0x261a1d5c38b0755 0x10c5044a5b859e))))))) (q (q (q (q (q (q (w 0x199e1b386669413 0x107a080c03d0201 0x1041d9441f8802 0xed602083b48767) (w 0x17202dc03b00b5 0xe0c1d0405d8076 0x108620084208743 0x263a107c03f041d)) (q (w 0xb4c4d0456f8ade 0x40e0ca8102931f 0x276a4d0c2d305f9 0x187c4df49db8c3a) (w 0x269e16989a6937f 0x1daa4e9c61d13a5 0x17942e6476b801e 0x1a2f2c6610af6))) (q (q (w 0x1a2c01140078d06 0x8e34780228d07 0x202345c69d0101 0x1a84040468f8d32) (w 0xf3638c83cc8103 0x15e2244c72f0911 0x1e1424445798eae 0x15e63c285788913)) (q (w 0x1d4a34cc7650e15 0x1d943b1469d8eca 0x1c2e39e870c8d43 0x1c22341c73d0d05) (w 0x1be436847098ede 0x8e37c80228da3 0x1a92347c7710d1d 0x1dcc37e46a58ee6)))) (q (q (q (w 0x19ee3b9867a8df3 0x1c0237ec7730e25 0x1db435447018eda 0x20639880808d53) (w 0x1a5a1e6c7310799 0x1bac35646978dd6 0x1e37580068d5b 0x6a1c8c3910035)) (q (w 0xf4400d438b8716 0xe3e1c7801a87a3 0x6a1c0c3810035 0xf6c00d438d871a) (w 0x1bae3d6801a87b7 0x6a386c89d0035 0x226400d4713913e 0x1cbe41d801a8e33))) (q (q (w 0x6a398c81f0035 0x22ac00d473d916e 0x1d5e400801a8ea7 0x6a3b1c8af0035) (w 0x220c00d476590aa 0x1dbe3f0801a8edb 0x6a3b8c8a70035 0x5c1f0401b9166)) (q (w 0x3e00783e0802f 0xf8200cc01907c1 0xe141d943e18f62 0xed61c283b48767) (w 0xed21d9c4030765 0x1ee438943b58806 0xede20483b68e27 0xe022f2c28d0bc9))))) (q (q (q (q (w 0x1241c643818f5e 0x1bae01c86ea871b 0xf82386c7b70e19 0x1ecc38c43e18f72) (w 0x1cbe3cf872e8e33 0x1cf2398c79b0e61 0x1f143a9473d8fa2 0x1d5e3cb87568ea7)) (q (w 0x228a3b1c7c90ec5 0x1e8c3b247738f7a 0x1db63d5876c8ecb 0x1dc23b7c7930edd) (w 0x1f3400d47718f82 0x92c00b876c8037 0x92c00788890492 0x3c10247859112))) (q (q (w 0x98c2d185a70032 0x166c0ef479784d2 0x19dc33e86c10e2a 0x1de017807683bf) (w 0xb64360c38b08b1 0x5c3b9479f8c26 0x4fe09f83da8f5b 0xf6c09f82db0641)) (q (w 0x75c40647af8c82 0x184c22c47b18fea 0x1f0630584568f6f 0x1ebc3e6c2d90641) (w 0xc623d7c4910c82 0x1f861ad8091026e 0x20064158591105d 0xaa615482b70fc1)))) (q (q (q (w 0xc6a40fc0610155 0xb4c1b3883b8c7a 0x4dc1b2831890ab 0xfe41fa84589107) (w 0x227611c82fa9133 0x227e16382c90cf9 0x81e09d8641040d 0x228e16d82d907b5)) (q (w 0x9a2453c4fb0c29 0x1262455c31106f2 0x10bc22944998c82 0xb6c51f8016915f) (w 0x92452580189167 0xd42d6826c916f 0x41c4d04a4b8752 0x29761ab837f13fe))) (q (q (w 0x297e15982a71485 0x29861c0870d0cfd 0x98a531c60b08a9 0x207433f4a6580de) (w 0xfd41d5467f9046 0x13e4533c5270a4a 0xed2535c56314d3 0x110a536c4031236)) (q (w 0x643d64a6f8736 0x16423a89c28f5b 0x6400b875694e3 0x6400b886c94e7) (w 0xf1421f84e894eb 0x1642af84171396 0x29e60c58a7788e2 0x29de384873b14ed)))))) (q (q (q (q (q (w 0x2562528c55d14a1 0x35c1764415882a 0x29f63b88a7b85a2 0x276a53fc6990d69) (w 0x29fc0944a818b2a 0x5c007876c9507 0x3c3b24a858032 0x1112543c019002e)) (q (w 0x157c1184a898852 0x6240944a8b80b2 0x13244ac4a8d80a6 0x3c53a4a8f898e) (w 0x15741cc89d294eb 0x2a4e104822c9523 0x195254ac7090ec1 0xefa54bc6230b72))) (q (q (w 0x150454cc3930762 0x17842c485b50a46 0x13e434c86a10bc6 0x10642088a8e9537) (w 0x1274251871a953b 0x2a861cc8518953f 0xa642ca841712dd 0x30c06686dc92df)) (q (w 0x151414585cc9547 0x7ec175428b8a82 0x1ae41858a78954b 0x1bd439d86f10e12) (w 0x2a9e31b8a9694f3 0x1492554c1c912b9 0x87a555c4f90ac6 0xbf417f8aad8512)))) (q (q (q (w 0x2ac602c8884955f 0x2aba559c0d70ed9 0x7ac0ff876d0222 0x13442314aaf8596) (w 0xe644424ab58226 0x2ae63bc85dc956f 0x1d843b3869114ed 0x29de20b85e10ed2)) (q (w 0xbfc14481b7043d 0x2af63a185149577 0xa7c0c58a7906ed 0xc9c4194a798616) (w 0x2b0606b8718957f 0x1462543c85b150d 0x27441cc8729120a 0x11ec4468885094e))) (q (q (w 0x1d0c3834ac38c3a 0x108433c871c958b 0x13c42a88514958f 0xd341a7868a9593) (w 0x2ad655a84669597 0x2b3601e803b0249 0x29ca0e8c1d1146d 0x11cc5484a37801e)) (q (w 0x2b3e23d888c94e7 0x2a12539ca731109 0x18144e44a859112 0x1d24371872b05d2) (w 0x1eb2302c5190e96 0x25142ee47ad801e 0x15542dc894895a3 0x16dc2c585dc9293))))) (q (q (q (q (w 0x109c24e844495a7 0x2b5e07e812295ab 0x2b662c584f30a29 0x2b6e2dc86230ca5) (w 0x1c5256ec55f1445 0x13245364adf8b26 0x2b8e0fc82f295c3 0x16f432a4ae581d2)) (q (w 0x194a573c63706a2 0x64a574c407080a 0x58432b41938d7a 0x26b4080416182be) (w 0x1222575c429135b 0x1226213849d098e 0x2bb61c38383088d 0x139a577c0d70035))) (q (q (w 0x1852578c401080a 0x110a579c38f0722 0x17821f3c3e707ca 0xbb257ac401080e) (w 0xec0934af78596 0x12742714af9807a 0x2bf613a865495f7 0x2bfe42281fb11d5)) (q (w 0x2c0606b80e90edd 0x76114801d045d 0x21b2581c1c91515 0x1452582c0d701d2) (w 0x5c00d4b07839a 0x2c2646d8019001e 0x161a3d6c8cb0f59 0x107a585c5dd0b6a)))) (q (q (q (w 0x304223441f93da 0x144438d80070852 0x8ba4f6c5930b16 0x6d41174b0d841e) (w 0x76411841b58462 0x6dc17d4b0f809a 0x22a43e189589623 0x27342944b1391a2)) (q (w 0x2c1a4e6c5890c8e 0x101c2ed4b0789ea 0xe0c2204b158802 0x10142704b17870e) (w 0x35c3fb4b198802 0x7fc0fd81eb0e5e 0x2c6e1658af705d6 0x12b458ec5970c91))) (q (q (w 0x35c0748770963f 0x291c4ff4b219016 0x16dc32a4b2386fe 0x17062e08654964b) (w 0xf362d083cd0eb1 0x1686195832f10a1 0x1d663ca87ff12b1 0x2c9e38a84f50cf9)) (q (w 0x492594c4f30a25 0x9d41144b2b82ba 0x35c3b94b2d84f6 0x12ac4044b2f81d2) (w 0x5740b284e29663 0x2cce15b891c82cb 0x2cd640780d70ec5 0x2cde3bd87270885)))))))) (q (q (q (q (q (q (q (w 0x281259cc3431069 0x79c5774b3b88e2 0xb2c4ae82ed03f2 0x14543008a0495df) (w 0x257417681c9017a 0x2aca59ec6190596 0x2574176803103ce 0x1c243bd4ab38596)) (q (w 0x129420b8649078a 0x1d1459e4b3f8c32 0x1294324877b0e4e 0x16e45704b3d8c32) (w 0x176c27082970542 0x1a8439d89c30bc6 0x1dec3be877f0e12 0x2b8620b855f0c92))) (q (q (w 0x156c02c8399167d 0x256a5a0c4710b22 0x2d0e238841d0312 0xbba5a2c6990e51) (w 0x2cdc3244b478596 0x2cde30c8471094a 0x2d2640780e91669 0x2d2e3fb8a7b0e5d)) (q (w 0x23b25a6c6731089 0x7ac5a54b4f8ce6 0x13825a8c1fb03fe 0x79c590496192c2) (w 0xb2c422895d05da 0x144c300844096a7 0x4925aac3990aba 0xe544ac49e593ca)))) (q (q (q (w 0x2d5e237844315aa 0x2cba5acc94b0bb5 0xb2c176895d03ce 0xbb40f38b0496b7) (w 0x20d43fd82cb12ba 0xcec19f8341109e 0x2d7635c8736960b 0xc2406589e51409)) (q (w 0x166441a8aa5109e 0x2b8407e8613084a 0x2584262846908c6 0x21ec1db85b90c46) (w 0x2d0420b88790ac6 0x11c4252886f00b2 0x19cc43f88770c56 0x1e943d386250cda))) (q (q (w 0x25142ed4b5f8c32 0xf125b1c65316c3 0xe642fd8513158a 0x16430c85911682) (w 0x2b825b2c41708e6 0x2d9e3158619094a 0x14a45b4c03310d9 0xbcc30882d1059e)) (q (w 0x1a4a5b5caa503f6 0xe2a349c3a10df2 0x253237cc2d505ae 0x8744d94b6d8216) (w 0x26ce51482fb05fa 0x1f063e083f314c5 0x114c22a80330759 0x2aee55d893294c7))))) (q (q (q (q (w 0x14c4106891b0765 0x75c30243b38a66 0x14b42ba46058c3a 0x18044c882e89237) (w 0xc240eb86050c06 0xb4c4c946058c3a 0x2dbe0f6895c9323 0xaba5b8c1ed1375)) (q (w 0x4e418e42af8582 0xb6452642c185b6 0x187c0ee82e8949b 0x2dd623b892696e7) (w 0x1ff45bbcab3106d 0x21a419a85a10666 0xcec175885c96f3 0x2c161958b0496f7))) (q (q (w 0x2df619d832b109d 0x21b25bfc3a90715 0x184c22a4b8183fe 0x10bc290892a9707) (w 0x2e160ff81eb10da 0x2dfa5c3c4f90a89 0xbbc50582d1059e 0x2dfe5c28b469417)) (q (w 0x2e160f481fd07b9 0x2dfc5c4c61b109d 0xfcc49a83ac96ff 0x187c427847708aa) (w 0x2a2a49acb7f10f2 0x1ce25bfc30b053e 0x24d44a94b8b8d32 0x2e0417949358856)))) (q (q (q (w 0x21e417682d1059e 0x21d4310884f0c3a 0x2da42934935926a 0x24d430880b5059e) (w 0x254e5c481f505d6 0x8f411f80a500cd 0x187423b887496d3 0x254e313895310f2)) (q (w 0x254c2b8861710f1 0x13f40f5852692a7 0x21d4427887908a2 0x24d430c861b0c2e) (w 0xddc32884e688a3 0x1a8437887370bc2 0x157c09486b50d72 0x62c14f8059082e))) (q (q (w 0x114622886269703 0x2e3616781eb05d5 0x2e0623a830b1701 0xa644a484c516e9) (w 0x17ac55288350b32 0x213c30b88790bda 0x206430c88750c36 0xd04434495392a6)) (q (w 0x213c07687fb0cda 0x186443a89350c36 0xedc43e895310fe 0xb3c2b1856d10f6) (w 0x186c30b884f10f2 0x21b2228c4510f4e 0x114449a80db01de 0x114430c887488a3)))))) (q (q (q (q (q (w 0x32c30244519712 0x3d400580fa8c0b 0x3ee3a6853081eb 0x21ea49ac18b126d) (w 0x2a6c11789c30a5e 0x14be20b80590bc2 0x178249bc9030889 0xeaa4a9c4170abe)) (q (w 0x128c5514b89806a 0x75c564449d893a 0x146e300851a8947 0x1052551c2910bc1) (w 0x11d44374415883a 0x2db429d83009593 0x11bc3ed88750216 0x2db6236886f08ea))) (q (q (w 0x4ba5c7c6350ca5 0x39607284570056 0x2e4602582910475 0x14641e285e10392) (w 0x1e2c3a1870b0d42 0xefa5c9c7870f1a 0x2e565478a6d072e 0xe5c4d187790a25)) (q (w 0x164e20b84f10b26 0x9123bcc42b08a5 0x12c0984b97960e 0x1c042c58ade9733) (w 0x2e6e5c583be95bf 0x1c125cec1f11555 0x2e7e1df85311222 0x15125d0c94f0881)))) (q (q (q (w 0xf4c1d64ba388c2 0xda417e4ba58066 0x2ea60738af6974f 0x2aac5c4cb890a45) (w 0x184c0bc8a469757 0x2eb62348467142e 0x176420a86330ca9 0x2ebe06e81528bb3)) (q (w 0x8f25d8c41709cd 0x16142e84bb3856a 0x17a41328215042e 0x2eb25d9c2b51766) (w 0x1e9c339866d076e 0xeda5dac47f10e6 0x42c5d6862716da 0x11b443b88730f4e))) (q (q (w 0x2b26564887696db 0x273e1a489cf045d 0x2c1443486731591 0x122c1d684529593) (w 0xd84268856307a6 0x189c2328bb501ca 0x21d4215810b16da 0x1f6c236886f08de)) (q (w 0x19cc43b866d1592 0xb54436436190d2 0x2c141b04ac985ae 0x29662a68a5886c3) (w 0x153431185b913e5 0xac04f806893e7 0x68422d813302b6 0x1fec43a8b6d81c2))))) (q (q (q (q (w 0x2ede24d84ab094a 0x1dde324877709c1 0x1644570837b1731 0x21e440c8bb70602) (w 0x158c2b5853b10de 0x2eb443e862b176a 0x21a4336867110fe 0x114443987a5160a)) (q (w 0x2e66085887706c2 0x11a4309866305f9 0x189a5dac10b1276 0x21a25ccc47f1732) (w 0x2e643398bb7960a 0x256c39d87489733 0x2ee62c884170e4a 0x14ba5ddc47b0c4d))) (q (q (w 0x2a3a297c6a10abe 0xe542c6852f052e 0x13841e28ae110f2 0x105c2af80591682) (w 0x21ac4388b5f10de 0x21fc31584510f4a 0x1b443be84a50cda 0x2d0c3bd87090f02)) (q (w 0x19cc43b877f0e76 0x2d061ca83be8a5f 0x16d443d84f90e21 0x2e7443d47118aa6) (w 0x16242af85531032 0x14aa5cec599106a 0x7c41218b331412 0x29da504c5710562)))) (q (q (q (w 0x28a42dc8b2302f6 0x1494599887b0c22 0x2ef643987a71556 0x1d845ab85bd0bc1) (w 0x1b2c0c4817f1206 0x72454586db0d92 0x20645af8059177a 0x26e40658b9d1412)) (q (w 0x166441a8b6b109e 0x21ac43885890b1a 0x2e643ed84510f4a 0x105c252866d10fe) (w 0x2c14434867310ee 0x177c2b8871096bf 0x14bc35088190bc6 0x11445af86490efa))) (q (q (w 0x18ac5cc87db06c2 0x105c252866d10fe 0x2c14434867310ee 0x156450086488e23) (w 0x114438888790b22 0x1294336887f0c56 0x21a43398877082e 0x32c4274711960a)) (q (w 0xe642ac8b37167a 0x213a500c3610b22 0x8f40fa81f11672 0xd2454b887b042e) (w 0x13a42b8817b06fe 0x14bc3c1873b1032 0x12941b087750efe 0x21e43888291082e))))))) (q (q (q (q (q (q (w 0x19b443f862b1402 0x2c14434867310ee 0x1cd2297cb990fb6 0x13842fb8937926e) (w 0xa8414b8a8f12c2 0x26e40658a091032 0x175c41a8b6b109e 0x19242c4858d0b32)) (q (w 0x280443c852f163e 0x21ac43884170e22 0x1f6c1b084510f4a 0x19b443f862b1732) (w 0x21a43398877094a 0x1852297c86f160a 0xf4c1ea85010c86 0x3641d686f910da))) (q (q (w 0x114c22a87fb01d6 0x1644570849b0956 0x1e9c3d288790aea 0x21fc31585d308a2) (w 0x175e40c886f0856 0x1e341c9870b0789 0x1314245865308a6 0x16e43118927156a)) (q (w 0x175c2b1887b076e 0xd843d3881900b2 0x10ac3158b990fb6 0x189c43784170a96) (w 0x21dc336887f08ee 0x175e58288690ce6 0x249c4d184c5128d 0xedc2c885b90c46)))) (q (q (q (w 0x15c42b5887910f6 0x152c43784170bae 0x21dc3d384770c4e 0x19b443f862b0ce6) (w 0x21e22ebcb0510d2 0x1c4631585711402 0x156459b8119167d 0x2d5a3d3c5910732)) (q (w 0x16f42db811702fe 0x1cec2ed8b4309d2 0x1df43bf87270d42 0x129431586490ef6) (w 0x2d141e2486d882e 0xe4c0258443128f 0x213c29582430196 0x20d45b582b103e2))) (q (q (w 0x21c443685890b32 0x129422887a510d6 0x18ac3d38879082e 0x118456482fe9403) (w 0x13e410b876b0a8a 0x189c500855310f6 0x18ac3d388790e22 0x19cc43b866d10fe)) (q (w 0x2e643ed8b0510d2 0x2dac41a471186c2 0x21b442785890b32 0x1c4440c855f0612) (w 0x21ac43887a710f2 0x1f6c1b084510f4a 0x18ac33988771732 0x2c14434866d10fe))))) (q (q (q (q (w 0x175c43a852f10de 0x21f43388bb686c3 0xa341b4436186c2 0x15ac2a344518cc2) (w 0x105c2a989a28a5f 0x16f42db89588a8f 0x15542dd85e08baf 0xd341a789588b77)) (q (w 0x156c0eb82288e23 0x18161cc86048453 0x26ba3d2c5fb0c91 0xbfa435c59103ae) (w 0x158c31349af81fa 0x19244a589a29403 0x15c43134ac98c56 0x144c56283be9673))) (q (q (w 0x2d163c18a96967f 0x2d7e54b85b915a1 0x2dae2f18a950789 0x2e6606080c90cf5) (w 0x2e763c387430a25 0x255a568cad10ca9 0x73436e4bb781da 0x257c2714bbd8b1e)) (q (w 0x1a443c7495f8cae 0x11c425284e2977f 0x149a5e1c18b1783 0x2b1428e4bc58392) (w 0x49a562c393078a 0x1a8435a4bc796ba 0x2f2e01480669793 0x8f25e6c54d16bd)))) (q (q (q (w 0x25525e5c2411796 0xa4412049558856 0xbbc0138066979f 0x25c04c85e297a3) (w 0x2f4e0cb8090812f 0x2f4a5eac2b51389 0x75c28e4bd3834a 0x2f660e7867c97af)) (q (w 0x2f6e13a82710a65 0xe825eec1070261 0x13a21d0c6770df6 0x25320a2c145028e) (w 0xc020a3c10b08f2 0xab45148091020e 0x16e429942ad857a 0x19de2798b2688f3))) (q (q (w 0x111a37dc41709c1 0x27b628889ed084e 0x2c9e22386010a25 0x75c16480bf05d1) (w 0x2f864ef864897bf 0x2f8e1438289038d 0x2f9602c84750251 0x13825f3c56b0c4d)) (q (w 0x201c51b4ba19742 0xa340308090900f 0xbfc17d8af302ea 0x151430486110a02) (w 0x85c2b58a310a5e 0x16141354a378086 0x28a42f385cd0586 0xa40308025047a)))))) (q (q (q (q (q (w 0xe342f28661051a 0xc0430882d50a86 0x10c51b846105fe 0x15ac31382171462) (w 0x240c3a189d2804b 0x7941c685448b0b 0xbfa2f2c4f903ee 0x14bc2a184610c22)) (q (w 0x1732297c2170ad6 0x184427f82fb0cc2 0x7bc04282c297d3 0xb4c1bc838d08a2) (w 0x118417f830105aa 0x179c10b8be90a8a 0x9411f82410506 0x15ac313852f042e))) (q (q (w 0xb0e16b890e804b 0x1732012c217004a 0xbfc05c8be91362 0xb5c17d828d0cc2) (w 0x28dc2f382408173 0x85c2b5853d17d2 0x8f4052823e88a3 0x11cc2ae86048a7b)) (q (w 0x243e16a838c8c0b 0x26c618283090fb9 0x26c440d83070fa9 0x2fae29d83b69363) (w 0x2fb609680270261 0xfdc1fa81c904d9 0xe4c1d689bf0a3a 0x1a409849bf8a96)))) (q (q (q (w 0xb5410d82fe97df 0x268c26d865297e3 0x1dd43c1854d0b72 0x2d8a26dc77d0d42) (w 0x2f9226ac4d509ba 0x112226ec18b0616 0x14ca5f9c3870706 0x24445fac4f10a9a)) (q (w 0x2cda5fbc5b90eea 0xc1c3b64bf9817a 0xc1c4444bfb8eca 0x188c5fb4bfd90b6) (w 0x35c5984bf78c92 0x2ffe33888e69663 0x19c44774c019116 0x19c447e4c03911a))) (q (q (w 0x27d44334c058cda 0x301e183886493eb 0x188c52c4c099126 0x16443158bf69817) (w 0xb8e1718a0497ef 0x145249bc93709c5 0x195a606c4f10a9a 0x16446064c0f8992)) (q (w 0x1cac1714c118c2e 0xc1c4454c138e92 0x10c0238240982b 0x114c06d838a8087) (w 0x19c400d4c1788aa 0xa3c5e94c198eda 0x185c4304c1b86fe 0x26bc0904c1d8c36))))) (q (q (q (q (w 0x307e3388890935f 0x19cc4494c2191f2 0x19a44494c238cde 0x1db2602cc05112a) (w 0xdfa612c2d505ae 0x1dec5f04c2797a6 0x30443a487450e56 0x7cc1794c298b22)) (q (w 0x1d4c06b880c9857 0x30be5ad8842985b 0x25b2615c0e91855 0x26ec582496d859e) (w 0x18ac2c88bcc9863 0x6142538936979b 0x17744a58648830b 0x223a49bc591094a))) (q (q (w 0x2fd24a5c861060e 0xbec4888c338412 0x2f342ee83490eba 0x188c2dc85910a9a) (w 0x5bc506824e986b 0xac415e80910fc2 0xbec10a8211184e 0x93e169835705fa)) (q (w 0x283643183071121 0x90260acc1510b9 0x20ca61bc2f506f2 0x20da61cc32f0666) (w 0x30f61838c3b8686 0x247261fc21705fd 0x1fe44d381f10566 0xd0441988610c7a)))) (q (q (q (w 0x16242cc8591160a 0x310642d87a30c92 0x310e42f83071119 0x271a622c0b105f9) (w 0x7bc12149c785aa 0x1b1a623c2b300c2 0x117c43186670aa6 0xbec17e8209042e)) (q (w 0x18c41b0836705a6 0x245462085f30bf6 0x256c39987351222 0x11dc60a8619094a) (w 0x62c42b8865082e 0x19ac6218669060e 0x117e313846d0cda 0x14ac363c1f1106d))) (q (q (w 0x223c1c985890b32 0x24544e8844317c2 0x1852620c4a51206 0x85422e85cb0b02) (w 0xb4c33382fb05fa 0x14b45bc863d06ce 0x1cd427084c50cd2 0x105c30d80cb1882)) (q (w 0x19b432584a5180a 0x2e8a22ec62708da 0x19842e3830117d2 0x117444882170a5e) (w 0x310c3348477182a 0x19b442886270cd6 0x8f4014824088bb 0x117c22e88848b8f))))))))) (q (q (q (q (q (q (q (q (w 0xc1c42b445d8cda 0x304c428445f910a 0x2ee439285fd0316 0x11c42c8854d0f4e) (w 0x19866038c048b97 0x1db4333c33f0e5d 0x24cc331846a9773 0xedc5dc81110866)) (q (w 0x78c3368047042e 0x2ee2603c1ed03e6 0x7b460382ff0222 0xb2c4ae81e303e6) (w 0x45c2214c078cda 0xcd43fe4c1392b6 0x1176603845c9883 0xbfc5dc80b105d9))) (q (q (w 0x8d40f181f303da 0x8d64ae82cb0cda 0x2ee6022804705fd 0x2fea11ac23508b9) (w 0x301e00880090026 0xd9c624c5a106c1 0x8d45fd89c71897 0xfcc1d64c4d8cda)) (q (w 0x1ff2627c45708aa 0xbf2628c307068a 0x10bc62780b11896 0x30543128c4d05ae) (w 0x192c33486610b96 0x30744a5856b141a 0x310c22f845d0ae2 0x312e11a866d0cd6)))) (q (q (q (w 0x2144626c3410ff1 0xe9401b4c5198a2 0x7bc0378a8718a7 0x290444e813b134e) (w 0xd9c169831d1066 0x2144582833f0c7a 0x31440758c0717fa 0x19842e58c151896)) (q (w 0x15ac506864b0cd2 0x11742b88c1d1296 0x19b43358c4308be 0x314c3c24c55846a) (w 0x4ec4d381ef00de 0x215418e8837113a 0xd0c31e836705a6 0x315418380eb16f2))) (q (q (w 0x172c60a8c4b18a2 0x28346038c1d0cc2 0x2ff4621845f1296 0x11742b8856b046a) (w 0x19ac334866d0c96 0x117623b8b38846b 0x1f742e5c33b0fb1 0xe3a330c2350cda)) (q (w 0x1f5a44ec1e303e6 0x312e582833f16e2 0x19b411a87dd0cc2 0x198630e8724846b) (w 0x276a07dc0fb0bb5 0x1c9c3a28b2705ca 0xc02172c5590732 0x2742392c045008e))))) (q (q (q (q (w 0x3a46164c51928e 0x244c2984c53901a 0x315e315865298ab 0xe6408e811718a1) (w 0x274408c83c4822f 0x1cd439b89030e12 0x12942a7811709d2 0x310c5068c150732)) (q (w 0x1f7208bc45f1296 0x2ff43f3411d8676 0x1e4e603879297fb 0x301e17f817505f5) (w 0x1b7211fcbd1047d 0x1f721cec397073a 0x5625e8c6711896 0x19c408e4c4b8272))) (q (q (w 0x13a25e8cbd10fb2 0x189a20cc419031a 0x44460c452f8a5e 0x7bc0f08c5185fe) (w 0x179c61e82d3047a 0x283410b852f16f2 0x15cc2e982dd060e 0xb2c0f18c5098b3)) (q (w 0x118451b4c5190a2 0xb2c31382ff0222 0xcfc4194c5b842e 0xb0c3b281e118bb) (w 0x8f40148c5118b6 0x15cc2e982170896 0x1d8a225c62318b2 0xbfc01481e30222)))) (q (q (q (w 0x906165823d0482 0x31465a380270485 0x18542198763113a 0x8442e885830b02) (w 0x28341658241042a 0x15cc2f380430896 0x7cc62842418c46 0x10cc088846a8897)) (q (w 0x160e0f98c308b03 0x14f411f45e78ec6 0x179c11fc1e30422 0x1f2416583b70b02) (w 0x9042978c21141a 0x196432a84c50c46 0x19c42b985d3046a 0x8fa120cbd10c56))) (q (q (w 0x28342f3823f8596 0x19c42b985d31842 0x2dc4333453d97a2 0xf7457983db0c86) (w 0xb2c5dc85830bcf 0xe542cf8bf88ccf 0x112c37e8b47057e 0xc3460c86e503e6)) (q (w 0x88416e86671102 0x90c0158a3a8b3f 0x20dc54e81ef022e 0x1ea44288343057e) (w 0x199e23985d31102 0x20cc295802b0add 0x2454324833f0b12 0x45c27481f70e6a)))))) (q (q (q (q (q (w 0x62c42987a1153a 0x167c5fd8667060e 0x186433785730ba6 0x131c25284730c56) (w 0x20cc19f8850822f 0xabc11e81e1187a 0x301c11f801317fa 0x195c08b82d50422)) (q (w 0x14f431185c30b7e 0x18ac4958671046a 0x16d4297840717a2 0x2cd208bc5730482) (w 0x2f46108a0d030a 0x195c05d85f70c46 0xedc23584c50cb6 0x5416b84330222))) (q (q (w 0x14bc08b800b0022 0x174c11a82410b6a 0x186433786710ae6 0x45e5e884730c56) (w 0x2744447833f108d 0xbb40fa81ed017a 0x61625282cb05d6 0x160417f853f076d)) (q (w 0x7bc0f08bfb0222 0x103c15a8bb30bd2 0xcfc27484c51066 0x15cc183818b1786) (w 0x16841b082d3094a 0xe4c34f888e8483 0x32c22189d1187a 0x6143c9824110a2)))) (q (q (q (w 0x245439d86490b12 0x45c3c3878d1206 0x19c42b98235094a 0x2f44239862b0c32) (w 0x4440428ba6822f 0x8f43b88067042a 0xad40f68b710896 0x15cc11f82cb1306)) (q (w 0x19c45e88c43133e 0x45c2e98c03046a 0x13144af41178cde 0xedc46185810c46) (w 0x1c6408882ff042e 0x12940c5823f0b06 0x22fc44282cb08e2 0x15cc08b87b308be))) (q (q (w 0x18ac5e8866f0ce2 0x6160f9895c822f 0x174c0c285e71831 0x24cc08882cb1772) (w 0x45c1a489c7046a 0x30f41b688508483 0x291c10a8091188e 0x3122225c34905f6)) (q (w 0x4445fd453d85a6 0x1e4c29e82fd0896 0xd244e3824117fa 0x15cc5e88671022e) (w 0x22540c2892e822f 0x19c411a811713ea 0x2cc405d411797a2 0x188c262865b12be))))) (q (q (q (q (w 0xd241db88e50b02 0x44417f82fd042e 0x8fc0c287730866 0x18ac0c584750596) (w 0x300447087bd182a 0x24ac08b88bd11d2 0x19c42b985d3046a 0xeb208bcbd10cde)) (q (w 0x13144b0418587aa 0x2b5456f423f8b72 0xe1420183b5164e 0x1d141e283bf0232) (w 0x105c2ac87090e4e 0x275208cc3990c3a 0x129c4b28241818a 0x18ac3d3444b8306))) (q (q (w 0x1a74619453d88ea 0x160e278878b1726 0x17843008bdb151d 0x1a7435082e31686) (w 0x16342cb89030e76 0x25843c3878d0f16 0x16e42a98a971592 0x18ac20b84750c46)) (q (w 0x2aaa171c4a50c36 0x167e2c4859912c6 0xac033809f04d9 0xac40f882430a56) (w 0x1664460883d0ae2 0x298a033c5890b22 0x2dd455a83d30916 0x15c42b583b70b7f)))) (q (q (q (w 0x179e495842b08ee 0x129430d82e11851 0xaf403082428ccf 0xbec10a80910f27) (w 0x1c640fb85270c22 0x160423589c70226 0x11142628349084a 0x1e0c3938c57152e)) (q (w 0x19241c987750ef6 0x18ac3d988bb166e 0x16e431184a508e2 0x199c460857100ce) (w 0x11c430d83b71186 0x1ecc2f388bd0196 0x19e08a864b09a6 0xd82333c3790601))) (q (q (w 0x9403347a7865e 0x215a033c45f10ae 0x118a22fc8210612 0x117a3d9c2fb0c26) (w 0x2b14229406780ce 0x105c1128ae10936 0x164431587a10abe 0x114c48a891e844b)) (q (w 0x2dac2f183930ebe 0x14f42c8885d044a 0x11d45008861183a 0x157c1848059082e) (w 0x2ad2112c62b00ce 0x8941db8463092a 0x134c325860b0c4a 0x114a22fc3090f46))))))) (q (q (q (q (q (q (w 0x2584252885d0752 0xb54262848b07b6 0x192c30a8463156a 0x1ef631587a309a6) (w 0x1d9244ec9470881 0xe4c29481e903fa 0x16242cc8833113a 0x217430c84a516ce)) (q (w 0x105c3de84250856 0x21723dec7a10abe 0x122c4b08453094a 0x147c2318ab5098a) (w 0x2eb408887bd0c1e 0x218c1db86230b72 0x134c2e9864b0aea 0x216c3d18221082e))) (q (q (w 0x2c41c847bd8c56 0x247e22984550066 0x14f442e842b0449 0x18943de8a0110c2) (w 0xc24033805908ea 0x24ac42e422588be 0xc2403388610a7a 0x1864436445f844a)) (q (w 0x157c23a892b10ba 0x1e84429885900ce 0x8fa3dec309044a 0xe4443185810c46) (w 0x148c0de81fd09f2 0x304a11fc7a30a56 0x1c1c38489030e6e 0x129420b8475078a)))) (q (q (q (w 0x8fc27c83b6925f 0x129449783930a46 0x105c23a892b10ba 0x1e8c033855f00b2) (w 0x20cc2c4845f0c56 0x1ef418482250b32 0x1bf42638960844b 0x218c37286230b72)) (q (w 0x16342cb859f061a 0x129433a886d06d6 0x134c2e9864b0c32 0x2164033841708ea) (w 0x89440b87a110a6 0x205c2b8892b10ba 0xac121423f844a 0x8fe315823e861b))) (q (q (w 0xbea22fc53d10b9 0x167e169821506c6 0x134c32585e708bd 0x19c11288170f46) (w 0x29a211fc23f10c2 0x14bc3b580b90bca 0x218410b845f89f2 0x154c2ac892b10c6)) (q (w 0x174c40b823f0a96 0x117a11fc22500ce 0xd5c17d445f9256 0xcbc3b1836105ae) (w 0xbea372cb6903ca 0x1dac11e861106f2 0x117c50686e503ee 0x291c048445f822a))))) (q (q (q (q (w 0x55c07a46e59452 0x196c26880bb0916 0x28c04f81110b02 0x183c3c982430722) (w 0xaf615e80850c22 0xd843dec1111325 0xaf40fb832f0722 0xaf649586110dca)) (q (w 0xd843dec2d70f79 0x24be0fb832f0ec6 0x14941c98589166d 0x18ac15e892f0a4e) (w 0xedc46b88e50196 0x85c10a8211141a 0x454495845f008e 0x174c15ec4d30c96))) (q (q (w 0x19c2a9854b047e 0xf542bd8baa88bf 0x24be27c85410516 0x251e23089910f4d) (w 0x20b44b1c92b125e 0x192c08a845f1362 0x154c11f82250ba6 0x117e2a5862700ce)) (q (w 0x117c415802511e5 0x89403385530ab2 0xb843a18c1088bf 0xb862c889a30ebe) (w 0x2143b08aa31795 0x252c44583690232 0x24ac20b8475022a 0x30dc0308a288233)))) (q (q (q (w 0xb4c146838d0232 0x118417f830105aa 0x2fa208cc5b50092 0x4642a28a370506) (w 0x14bc15e86270172 0x14b42b582171462 0xc1c03385d30c96 0xaf205cc45f047e)) (q (w 0x239429e88f30ae2 0x174c32587c90bce 0x2e411f806709a6 0x7941bc823c8173) (w 0x13145b14119938e 0xbdc292846b0b12 0x1e4c37286110c26 0xd143ab428383ee))) (q (q (w 0xd8412789910222 0x85431582830422 0x192c26985d30cea 0x85c02383b70ae2) (w 0xcbc20b86230b72 0x14ac158830c8507 0x16242cc81f71082 0x232c2c0886d0e26)) (q (w 0x102c1ff87b51136 0x2e449586750506 0x174c325857108be 0xedc108847509a6) (w 0x186c10b8067008e 0xbdc2354283847e 0x1b413642bd8c26 0x1d4c0f782bd0dca)))))) (q (q (q (q (q (w 0x131442385810562 0x21b44b085890b32 0x22a43e188d1094a 0x16e417088e311a6) (w 0x117c05c85e70c46 0x105c23a84d30c96 0x11c1db8211042a 0x186c315821700ce)) (q (w 0xb82108c283047e 0x239447182bd8aa6 0xaf44a5430d882e 0x105c1418211141a) (w 0x84610b823f00ce 0x100c02781cf13d9 0x2e7c1e289d30082 0x1564065839915da))) (q (q (w 0x148a027c4f10c3e 0xa0e2b8876b0716 0xa0c3a986250b8d 0x184c16b804508c6) (w 0xd244e382fb0602 0xa443298655098a 0xec427785fb0b12 0x14dc29989a30bc2)) (q (w 0x24443c186a117ea 0x84420b87230e52 0x19c2a985b90c46 0x13143128462857b) (w 0x14cc3a887890ca6 0x2cec21285fd0c02 0x16e431188e30196 0xedc269864b0bce)))) (q (q (q (w 0x105c17044ef8a5a 0x154c27787938aa6 0x1d443c48aa689df 0x26445fa834906c2) (w 0x1143d587c50602 0x171a3a8c5b90c46 0x271c42387530562 0xb8c43683490b32)) (q (w 0x24ac161897f11c6 0x22a43e188d1111e 0x11d43a8879309de 0x21b2277c553060e) (w 0x1c3437587730b12 0x11d43b582830702 0xde42e342838ae2 0xa0c308839105f6))) (q (q (w 0x4662b881190c36 0x174c141c64b0ce9 0x199c021470d89a6 0x1c3408c80450087) (w 0x13bc2b8892b0586 0x154c108823f057a 0x10c3d542bd80ce 0x13644d74043808a)) (q (w 0x111422382d30772 0x17ec2fe83610a62 0x240c32a8659154e 0x1d7c48887830d22) (w 0x188c23a875d0ed2 0x2fea1dcc5530b72 0x13be11e85c703ca 0xbec5fd86110ed5))))) (q (q (q (q (w 0x17841dc8349138e 0x32c31084ef0522 0xb0c02181191116 0xc1c20b85711256) (w 0x154c2dc8211047e 0x13c172404380ce 0x1d8448187430e12 0x1462027c61f0ebe)) (q (w 0x13c41cc83c5140e 0x1b5c2cc82a28233 0x256c0bf81890d1e 0xa44138811911a2) (w 0x1a8439b89a30bc2 0x1ca43938699120a 0x154c2dc841708ea 0xcbc1a94119807e))) (q (q (w 0x9e437e84c90dce 0x21b42c6859712c2 0xc1c20b84a505c6 0xfc2a985b90c46) (w 0x11d40658aed15aa 0x32c4688b3b0bfa 0xf1453f812085cb 0x136435680550202)) (q (w 0x194c54f8a8f0992 0x10a4201858b04e2 0x2e7c4d185e10bfa 0x13c4e88583088e) (w 0xb9427885930732 0x11d4065811915da 0x16e43118307082e 0x25fc186803f0aa6)))) (q (q (q (w 0x22c50b404f8a5a 0x179c02287b90092 0xaf4021804f08ee 0x89403384d30c96) (w 0x10e05c8211047e 0x114a027c53d104d 0x10ac4aa8ab5174a 0xa444df40b988ee)) (q (w 0x164438385e30e86 0xec41c98033077e 0x10ac4aa80b908a6 0x192c3b0892b08ee) (w 0x156420b847509a6 0x114a08cc82b0c3e 0x11dc21580b91532 0x134c32581190e12))) (q (q (w 0x13c2ac841708ea 0x1644324404f9056 0x16f40c48b948173 0x1cec2ed84e90b6e) (w 0x1dfc26487090d42 0x19243bb877b0efa 0x105c23a862b0b22 0x13c24d81198ab2)) (q (w 0x187c40e87991046 0x20ac2ac82e11056 0xd441b0404f882e 0x6245918a8f05a6) (w 0xd4a108c34902f6 0xcbc2f0860117b6 0x244448186a1088a 0x186c39987350e72)))))))) (q (q (q (q (q (q (q (w 0x9c410884e884e3 0x132440a86fd0dce 0x16342cc8597098e 0x1294171886d12c2) (w 0x208c183841708ea 0x209440e87990f36 0x4544d8861b0c56 0x24a2108c5b90c46)) (q (w 0x147c1d482718df2 0x2dd455a8453092a 0xaf649584770856 0x2ad2108c0cb0421) (w 0xaf65ba82bd0916 0x84441384770856 0x134c325852d076e 0x2802108c04f0f36))) (q (q (w 0x20b4170c56312c6 0x26c4027845f0422 0x19c112823f0086 0x10e2e9864b022a) (w 0x1d92027c565170d 0x1922033c0eb01b2 0x7bc5294211922a 0x8fe5b08658844b)) (q (w 0xb8e1ab82d305f5 0x1d02172c399088d 0x5340a0430d8af2 0x97418e80ab07fa) (w 0x2c01a802904ae 0x1bc41bb406d80da 0x6400b873c86a3 0x242c09143b991be)))) (q (q (q (w 0x117e1258320877f 0xbba277ca7f024d 0x89a298c0e303e6 0x87a29ec12713ce) (w 0x3c1dc4583837e 0x4e439e43b991be 0x162e0ad815500e6 0x1da1dbc049076d)) (q (w 0x11c5f5407787ee 0x171e4398a748b27 0x2cba333c0df1601 0x308c60146ad81da) (w 0x1c360208a6c8dcf 0x2de2244c6350911 0x153c3304635960a 0x89615982248a9f))) (q (q (w 0x2c7a330c2db0f3d 0x16a45ea47518c32 0x16ee14b85ba8f13 0x2f7a2f2c5650bc9) (w 0x2ee44b947938612 0x1e7e16c88b68f37 0x1d6233fc7990cfd 0xf45754759900a)) (q (w 0xe861c183a08f73 0x112a3e2c55510d5 0x185c5fb444b88e6 0x21ae307891e900b) (w 0x2982436c405151d 0x18745aa48738dd6 0x242e3118948916f 0x175a20ac4010829))))) (q (q (q (q (w 0x18645f045d7880e 0x252630e8b26923f 0xe724a5c6211405 0xbc525439d8706) (w 0x25962af896e92c7 0x2d5a4b7c55f14ed 0x2c54527497397e6 0x260e5748a5492ff)) (q (w 0x16be2d783d50b65 0x1e4a297c56b0a5d 0x187c25145b38c3e 0xe1e1c387b88947) (w 0x2d923c9c61b0f89 0xe944b147b98ab2 0x258e0e989648f8b 0x136a4b2c1f5155d))) (q (q (w 0x187449b44db8c46 0x176620085d8926f 0x161a24cc13b0931 0x171612585a30b8a) (w 0x28724c9c13b02b1 0x267e16c850103c2 0x2bda4d7c9e113b5 0x1af40c849bf81d2)) (q (w 0x7540e5867c8323 0x1af606f82ec83ab 0x21aa4e9c06f04d1 0x24a42458323038a) (w 0x2ad4022865b0c82 0xb4c215894d16ea 0xc7c3558100838b 0x8c62858230863f)))) (q (q (q (w 0x1904191c13b0639 0x196e12382628a17 0x252a355c63f0f99 0x245448f47cd9206) (w 0x14c093486b9206 0x9f4329491f8312 0x1cc13649d58cae 0x27d6252844293db)) (q (w 0x258a126c24d0d55 0x2ae2501c61d0732 0xd6418c4a078b72 0xd761ae883a942f) (w 0x20ee33d86c3041d 0x13a4270818910d9 0x21b22eac5d50b7a 0x2a2250ec2a1052e))) (q (q (w 0x32c2224a318182 0x1904451899c946f 0xb34176499d8276 0x293e02b8a0e9497) (w 0x294e44a866b1119 0x6fc10c8a650fc1 0x278c54541bf836e 0x26c430d855d0b22)) (q (w 0x2214428888f1036 0x147210cc8930fba 0xcec43047e18b22 0x30743a187e113c7) (w 0x2dfc19d885694ab 0x219252aca550d92 0x172c52a8a618676 0x23d42ae88c494ab)))))) (q (q (q (q (q (w 0x156c2af88c094d3 0x295652a8a6994d2 0x2954536c33b102d 0xa4415589ff0432) (w 0x1b3413481c903c2 0x114c1c983f50746 0x1d409b80e101da 0x1e7c18c87c10976)) (q (w 0x4c006899d149a 0xc4c30a4a558492 0x9a40de897502ae 0xfd41f983f70d9a) (w 0xb64009800d075a 0x1aac00c46cd8492 0x1b3422984bb029e 0x4c006899d189e))) (q (q (w 0x62366ca550492 0x114c29484bb0b4a 0x246253ac4fd03d2 0x1694355826b02e2) (w 0x2f8c53a83a30032 0x295436681e909fa 0x4c006899d05b2 0x153441646cd8492)) (q (w 0x23e248cc82b105e 0x23d252ac5510ab6 0x246452a88f30aaa 0x219454b88629233) (w 0x29d62d5801894ab 0x1e5a490c1e71241 0x269a3cbc2690b52 0x1d403780190c7e)))) (q (q (q (w 0x29de009800d133a 0x29d253fc18b0b95 0x15644154a758b4a 0xdda534c5d314d2) (w 0x11dc3664a7f94fe 0x16ac38b46cd8856 0xa7c40b471783d2 0x29d41354a8f90ca)) (q (w 0x2f344164a9983d2 0x2a76415882f1062 0x205c54fc33b1035 0x1d0c608888e9547) (w 0x2a5c5af8787053e 0xcec4334aa78c56 0x2a9c55cc895155f 0x20bc51e8864954f))) (q (q (w 0x16240e48514947b 0x265a562c26904c6 0x265e0098a1f0566 0x22fa109c213133d) (w 0x23843f5899f8c0a 0x2b7e30288c4943f 0x2bae4e08ae18fe2 0x1f74576c6051109)) (q (w 0x18fc31e85cc9603 0x173e42a85ce8b9b 0x27cc56d83b11491 0x128a524c9110f06) (w 0xaaa58fc55b140e 0x2c9e12480131106 0x276c597c49b12f5 0x26341d7885707fa))))) (q (q (q (q (w 0x21921d7c85d0b22 0x2cc616c88e715d6 0x222c44283990431 0x78416c89c10676) (w 0x79c54c82690522 0xbea10cc2490392 0x1d845854b3585b2 0x276c00c87450c7e)) (q (w 0x16440068857075e 0xa0416280a910ba 0x864433862b166a 0x2c9c42a8b310ab6) (w 0x72413482910552 0x2a640f381e1037a 0x344ce824914ee 0x1f62054c6cd0026))) (q (q (w 0x1d2c3688b7f1382 0x214442e885713b6 0xcec580888a8433 0xb6417182191382) (w 0x79c05482198b12 0x20ba1d7c6cd0392 0x23d4473886515c2 0x1b8c393894a95c3)) (q (w 0x11c432487810ef6 0x22f2580c0cb094a 0x1eec450852d0232 0x2f242ed4b0b9192) (w 0x2c9e45e841717ca 0x2b6427982450619 0x1c33e871b0daa 0x127c59380c7017e)))) (q (q (q (w 0x1eec450855b1616 0x238c1848b011192 0x9161848b0111d2 0x218442e87b910ad) (w 0x194a122c98d048a 0x2b645628a1d0bea 0x1dd43bd87830e8a 0x156c25289370c92)) (q (w 0x1fb43f987e90fbe 0x162412882450f22 0x263413181c904d2 0x1f540218b00848b) (w 0x91441388171062 0x98c0e482690b12 0x287c4144245931a 0x2b8412288eb10be))) (q (q (w 0x1e7c2da862907c6 0x9bc1ac828f149a 0x5ec0d481a117a6 0xb641ae830f0366) (w 0x1e5c54c86cd037e 0x84c53b826303ce 0x344ce82490552 0xfec0ad41b38026)) (q (w 0xd5c52e879f01ee 0xaa413181e70366 0x4c006899d002a 0x6ce3668a770492) (w 0xebc0dfc33b111d 0x344ce8a771532 0x86c0e381b30026 0x91616c82490a02))))))) (q (q (q (q (q (q (w 0x91447a8aeb11cd 0x1e5c36681b3153e 0x140410d81c703ce 0x92453b8a9905b2) (w 0x84c009800d133a 0x219410c8816848b 0x79c0e4821310c2 0xb64280821b038e)) (q (w 0x1b34122824904d2 0x14040e381e70f2e 0x29dc54c82130436 0x4c006899d0492) (w 0x2a40df421985b2 0x2a640d98213153e 0x984006899d14ee 0xb64280821b038e))) (q (q (w 0x2a612480130432 0x218443283af102d 0x267453b8a990152 0x71c0f38213001a) (w 0xaac16c85010436 0x92444180130432 0x8bc4f381248153 0x25220dfc05908e6)) (q (w 0x8bc36489030e86 0x86602c84730732 0x98c0e3827f0589 0x98619d8862848b) (w 0x98413fc855154d 0x1e7c1a481c903ce 0x2a448c836b0b12 0x4dc4cb8a990b46)))) (q (q (q (w 0x344ce80190d56 0xa3e53b82490026 0x9861b58aa704c1 0xb1647981d710c5) (w 0xcec4308bcd10cd 0x2574130830d858a 0x2a448c828f10aa 0x1e7c1a48a99053e)) (q (w 0x9243558137132e 0x642d1858914ee 0xa3e009800d133a 0x98c14888551539) (w 0x2a8a1d7c3490492 0x2a41b583af03ce 0x265c3cf8a99051e 0x29dc12486ab026e))) (q (q (w 0x344ce80190b46 0x2bbc530428f8026 0x267400c85a3051e 0x224a147c013001a) (w 0x642d1879f06ae 0xa3c009800d133a 0x1b565a28740875f 0x344ce83570f3d)) (q (w 0x9fc44847978026 0x29dc54c87970152 0x26743cf83490492 0xa3c2c48013001a) (w 0x75c428427f875e 0x72413182a9111e 0x156c0d9888e8f2f 0x92453b8a991232))))) (q (q (q (q (w 0x1ee6009800d133a 0x1ee454c879704fd 0x265c2d1828f075e 0x267400c86ab026e) (w 0x29dc1248013001a 0x225461a889084ff 0x223c16c88550436 0xa4414783af1532)) (q (w 0x79c0e38a7704c6 0x267400c850304fe 0xb641248013001a 0x9fc0f382630552) (w 0x71e53b82490026 0x72431586d51821 0x6cc1318831105a 0x20ac40d82a906ba))) (q (q (w 0xb6414783af038e 0x265c3cf83491532 0x267400c86ab026e 0x29dc1248013001a) (w 0xa0405485ce8367 0x6cc13485870556 0x140c355863f026e 0x92453b80190f3e)) (q (w 0x6ce009800d133a 0x2a720e3c591163d 0x306a13fc2910556 0x4c1548263036e) (w 0x224a147c24914ee 0xa3a1aec891154e 0x984530428f86ae 0x98648c8aa306ba)))) (q (q (q (w 0xa4413f830d0f2d 0x9fe0e48a3d04c6 0xc36530859113c5 0x224444a8bcd1125) (w 0x9a4148830d111e 0x296c13f82610b12 0x267454c85c9051e 0x6cc1ea8013001a)) (q (w 0x924441899710aa 0x16a4134426194ee 0x2c44131427f8556 0x9fc130834905b2) (w 0x92453b81b31106 0x71c428430d8026 0x223c44888951126 0xd765038c0c838f))) (q (q (w 0xebe43188670b22 0x2182281ca61038d 0x71c4c6833b075e 0x246455185030522) (w 0x250407b41c78522 0x9141fc80a702b6 0xb6400a81c904d6 0x9841a48a4d0c12)) (q (w 0x1b341ea85c9051e 0x265c0d9827f061a 0x3453b88551106 0x1b340e380130492) (w 0x344ce8a99132e 0xf542e4828f061a 0x29dc0d9888304fe 0x3612488550026)))))) (q (q (w 0x29e30c861711c5 0x320d9c1630245 0x71e054800d94b6 0x916603859f0121) (w 0xbea0f2c1e51271 0x13f40f241c38386 0x98619d885a83cb 0xa3e204840d0985)) (w 0x186c33b1111 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,15089733908562725355524),(6,8486430118245580431517),(7,1053962173398220933),(11,1053962173398220947),(12,1053962173398220963),(13,1080952980809744496),(14,89464347826477860678582277),(17,130868728892618215167950853),(18,1892521),(33,6641399885817031630873),(39,1040457421292904614),(45,9740205143287027277828),(46,9740205152083120300036),(51,7859123712404174839860),(52,92368641532036),(53,92369178402948),(54,22838394147670992534588661047346903572227323732101),(59,108312365498509),(64,14942214005766452543494),(75,13577312604388730216457),(83,15302557813),(84,8523323606392999534749),(92,14020074998953056968796),(106,990910679572750483),(114,7969952822022146015365),(122,954862087519273109),(125,2393604140929220610521119094079558),(128,152834129715218),(129,972864941223780499),(139,132502493790265),(140,1416255229902360381269282072605237399376830470),(142,105563317248024),(149,53198971810228306418278551),(159,8080516166485946712196),(162,12986944725439259844629),(163,14295810201),(176,14093884496544901898271),(178,12986944727638819987479),(194,129207918698628),(200,1947304454500553425822304321011718),(201,1947304459941199242945950717706246),(206,8301962670360853946502),(207,8117346601489669456017),(217,693273020692386448246155976724),(218,89464347826477860678557704),(223,17281688130776389207947751796959789076),(225,124807321895075),(226,76775054659768605262463163),(227,927844339186688157),(232,1026915276597567525),(234,119988322805682997972582406),(239,1215534907998890583072978362745919069040459780),(242,129757741392035),(256,1026919682631073957),(259,120409476784285),(263,1324114368627269666),(264,1878068122608304220),(265,1040434329870999715),(268,147019264522524461962985266866275303497748),(271,1035923583082487970),(274,779215655408902277),(276,732894659137843769623208861734),(280,6003863144137381506567843132768264),(282,140199075184697),(287,314470926191660845255333904446),(288,102762421346442267177754649),(290,62266579594170623415419014),(294,129205166956698),(295,7600927855912097652870),(304,13893009473),(312,75566202640641069740507268),(319,596749366179207732329419210886),(321,131956429291647),(325,76775645036654204836135110),(327,127558852845775),(340,510089633756252594936701231238),(341,8892258482369632387206),(342,62266800950595908302741638),(343,8892258482369363951750),(350,628942759225260356822481027206),(351,797230050293841964),(352,1126004372997906579),(353,1360019),(354,8486529193584326156325),(368,9372026980363983659061),(369,12953542822),(370,841834289289466077568756686868),(380,12752142471),(390,13893107765),(396,104466155389082),(399,23575750718060684598444038),(401,9224358429639325401245),(402,102266124640309),(424,15495557789980421390368),(426,311984466277949301900057903110),(429,7600927858112328761478),(430,2576153255909015721329265832493092),(432,1523770),(448,89070240825411),(451,3136320309993406652420),(453,887298196832829572),(454,109412279795844),(455,950348591616016516),(456,1022406185653944452),(462,2150185509078721673959301611405318),(464,207996898847158477818741964804),(469,116561924366468),(470,125358017388676),(473,3991994022093162792976290963155454355017170950),(474,21878325319),(475,1884359),(476,1144042962843959422),(479,97019543903250137147949076),(486,2271899778577775274351287710793772),(488,923326993851793540),(493,986377388634980484),(494,1058434982672908420),(496,128657491853447),(499,12544182333624384331796),(509,995408229403304106),(522,2292174757820739162940200003551238),(524,106389051208817216156344337),(527,1947311891813782304172406491709446),(528,12396716465226405969936),(540,484618585038254266976980523600410250084373),(545,12544200349672429617172),(549,30528955996469640005132313),(552,8818584123553336336530),(558,15369674921),(559,9224430485583491866778),(572,886403455877045606638934573094),(580,15237582615369187237914),(583,995415926924337330),(588,8191345281055680061597),(590,17614238568164229386743450646725435398),(593,13134568225872584024105),(607,123160135106716),(616,1144037465621479582),(618,21103969179245190470663658953958465625),(621,7727912532637671866965966688362585),(622,84628386370172851560062996),(631,99437395542479395497361416),(642,1053968771944571042),(645,986392784549593245),(653,107598678076771387828633636),(656,8597214179775401468052),(663,15973802153),(664,815249400431583365),(670,14622643887426515758647871830887677960),(675,111225861386506744732852297),(679,13134568225872584286281),(692,8301962670360853979270),(695,1085493415888887944),(700,124826092376219787239112746),(704,14899789971),(705,1035923583283822759),(706,1032473428561955796014757871636),(709,5152276789468475225108085965226110),(713,15637995687),(719,12550791337),(720,12886376507),(727,131957302001836),(729,11363649242107258019859),(733,13577312601638340780073),(735,76775202269751642232078534),(736,115457101795695841316945967),(738,75566756115030772616224941),(739,1053962173263855674),(741,98966247579672),(742,1130535463905878190),(744,1144045712696983726),(746,32154452272426045992801374437256702236908895543302),(747,2576145827663652890332513010057222),(748,34894767849227468366422464835095647484215759716358),(754,8523427179288354660498),(755,1144037464949989510),(760,71333670855769177309012108),(770,3726625148993387438105),(771,124826092412252981700476978),(774,193137991266184144307630505990),(794,1573050),(812,1720444884026638398),(813,6899875013320668119180),(816,66498779234051551420006532),(819,815240603533221912),(827,2048768509300306193827614299308036),(828,14352044320389790793794),(829,14499438098204019703812),(830,14647012050793696116740),(831,415961757322706005379592093700),(832,14794766178158820032578),(833,129659803073003585993244677),(834,10884056434532395089986),(835,3449141),(836,3481897),(837,14610172612439680614406),(838,84933200508853469307019272),(839,14351918195407746891782),(840,3547417),(841,9777152703221035737092),(842,3252489),(843,3350793),(844,3481929),(845,14462598659850004201478),(846,3481959),(847,8707908163811694452905),(848,3481969),(849,15089787958356128956422),(850,3219733),(852,3252503),(854,815240603533221972),(857,84931208228988104170799129),(859,125906229543081),(860,3449113),(861,3219739),(862,99517748977817),(864,544758000333823975430472908932),(867,8449473569807235809324),(869,3449129),(870,7859240819739455676573),(872,3547433),(873,3219755),(877,240186059361304631029470011400),(878,2150158270771006118228631549427716),(881,3547445),(882,7600927850964630765702),(883,7516979264),(885,89070240825351),(891,3547457),(892,108313908920452),(893,106389641527148872808988745),(894,14499618272979467206722),(896,3252551),(900,3449161),(901,3514697),(902,459406197741830160),(904,21103644591356310488466182758950109190),(905,113810326306948),(906,14610298737421724516418),(907,8449626716386507464867),(908,89070240825416),(909,15053020595190753755202),(914,1556615),(915,3449173),(917,3514709),(919,774708206148550700),(920,756693807639068712),(925,3514721),(926,1144003375592931454),(929,3416421),(930,3449189),(931,3121509),(934,3023207),(936,1711434936194080845),(937,1026909785281298532),(939,729668911339962396),(940,386269332112014665571836854288),(941,1582186419313723367543556622385158),(945,1035916984536039526),(946,810737003167514676),(949,8560320698772056490117),(950,864780198695960640),(951,729666712316706840),(952,1008895386771816544),(953,954852191243370580),(955,302092432419335232089792118864),(956,120960776315076),(961,3383679),(962,65893984305373307922112576),(964,8892253976570713374877),(969,13134590743870720876585),(973,927839390578950288),(978,1711431637323767900),(979,1523765),(982,1053962173800874068),(983,8154447271713762754692),(984,8412471988114417819676),(985,999917877821161638),(987,990909029164671124),(990,12953542803),(992,1130522268021661844),(994,72544183212479280890355845),(998,8458527403595487221965543755251732),(1008,107598678099291036440887332),(1024,1080989266169667624),(1026,4685981958111746555942),(1027,1053962173263609884),(1039,62870636635070970534658181),(1053,252559716987517331320455872516),(1066,17114292394),(1077,15385070996816963215380),(1078,2576128492272046993798200480104454),(1081,3286111874179291240596150509764612),(1100,1067470223769706644),(1102,19275915537287626663686616996913905672),(1103,14647012061241271173124),(1105,986391134744920196),(1107,1126029114828538034),(1109,71333744660765917970653324),(1111,990910679573102739),(1113,65894058146394448495747219),(1115,7221379650771432515789579843346473),(1151,11252865191024542220294),(1152,3416373),(1153,3416405),(1154,3481957),(1155,19275915559573569058066091576647778324),(1156,93393799696301145501483044),(1157,314473646385435442063478226985),(1158,1053968771944571045),(1159,109413420646532),(1160,3383655),(1161,2941285),(1162,3416445),(1163,1085493419445690532),(1164,1080990369708310633),(1165,1080992018975752295),(1166,8707655931444088512657),(1167,693275741697817789794676293649),(1168,7859128224800969089181),(1169,2793781),(1170,102816485245076),(1171,122060287942854),(1172,1126024166355148978),(1173,1900757),(1174,137454121820338),(1175,76775645027646455691247814),(1176,1071983720276500646),(1177,12752167062),(1178,96717644530288697490612249),(1179,302091525798789026458767106096),(1181,118761350283417),(1182,8449599694789078581381),(1183,12752142489),(1185,14295670931),(1186,3137905),(1187,119310367858741),(1188,7221379650771543236786418746949652),(1189,6896781864114308599321605406228500),(1190,118761551610006),(1191,2892117),(1192,15571001497),(1193,111225344864155832655675433),(1194,14765695124),(1195,8302007727800892760212),(1196,2150158270771006118235229424582662),(1197,12986944725439595806752),(1198,1482916),(1199,2576168112700238546999185020272672),(1200,2576168112700718175857000131002448),(1201,287236244995291529240704819241),(1202,8486533703786325909568),(1203,12147957907),(1204,990912329042010260),(1205,12148048035),(1206,12148088995),(1207,18777576745704398377020355856252010521),(1208,7600927850414539522182),(1209,31058203380799044118089469299689727936318880743430),(1210,927846538478362758),(1211,106114617516182),(1212,11342733462),(1213,1607852144966074460),(1214,8080529691030267969690),(1215,33615953909756450349054972688480033772165342150662),(1216,8892375573760652378248),(1217,34897455101275552323147618288940118525485949198342),(1218,8892402627796626964589),(1219,99517749108899),(1220,1062977070912282820),(1221,619032286222284303674125713542),(1222,125358554120309),(1223,137451504263341),(1224,12953542806),(1225,8117553783565471350924),(1226,140200283357334),(1228,10293760624173689438274),(1229,12550660246),(1231,67703572573114420141826073),(1232,12752216214),(1233,111225861386506744800010320),(1234,1126002723126501533),(1235,75565464626740940365758598),(1236,3121493),(1237,725165861937872960),(1238,19948530537359028045004804),(1239,89766911556991165378666532),(1240,864783497632882741),(1241,69823067010595798060761222),(1242,123709756735686),(1243,3514649),(1244,12483526709),(1245,12550840484),(1246,57430876315712655801376914),(1247,12147990661),(1248,11946737817),(1249,812122821504678280811744927752),(1250,8707786537483153735837),(1251,12752068771),(1252,102761941677051505598177305),(1253,693272114366956623696335413268),(1254,841868446055898496036552482836),(1255,732914304293124498636214181896),(1256,102762421346446116274118676),(1257,8707655931444491165841),(1258,14093884496544902397999),(1259,1900697),(1260,693275741587177865995402526740),(1261,107598567396306945705582628),(1262,138003206422681),(1263,102763233088753752615854100),(1264,2924841),(1265,125356405981249),(1266,103064173001319434529439752),(1268,106389641527147773028802592),(1269,127006345150633),(1270,8707655931444088512645),(1271,117110136520861),(1272,990909030103982228),(1273,13208440776058035019846),(1274,12544222867670566469652),(1275,106389641527147772021833753),(1276,106389051208817216625811481),(1277,115154464449364470646194244),(1278,1582186420220897410657437207363590),(1279,7600927850414807957638),(1280,15504023768),(1281,34155881083312061513310249),(1282,12544222867670566584340),(1284,71335072835338727463297176),(1285,69218973125743600217522310),(1286,8486367063997740949529),(1287,812120101421584147896101642248),(1288,118761551593620),(1289,139650862661685),(1290,123709958013078),(1291,869297544165146778),(1292,1720444884563509310),(1293,1891578921490415708),(1294,21103786607843360405955800021114101766),(1296,837765198806908986),(1297,111225344855152483302449200),(1298,131956697047085),(1299,1026913077574344741),(1300,927847638929375366),(1301,121510733480134),(1302,14094388937636923261046),(1303,104465551450281),(1304,102762974726248130400165907),(1305,6383294111765882896529),(1306,1067476271821963476),(1307,841834288957424684241984593945),(1308,1711498158716911708),(1309,8892375604548789969060),(1311,1058450378587521197),(1312,129205368479917),(1313,7600914337965651656762),(1314,122060287819929),(1315,12752142495),(1316,1022603762192187832230591914085),(1317,12550840468),(1318,1126004372998037667),(1319,812120101421584147896101838865),(1320,812119194395164532798566768648),(1321,105561572769856),(1322,945858734049520399439909863476),(1323,108203214782563847118823462),(1324,108203546859990918712041510),(1325,12148121763),(1326,62266800995634103197048966),(1327,62266690270133665270054970),(1328,131953475846209),(1329,8412706208291128754380),(1330,6494033130150792765585),(1331,8560320698774942154884),(1332,1026913081601368137),(1333,1040457422232387716),(1334,98967321321512),(1335,102762089264516543759417349),(1336,99136086609449551411879961),(1337,59157542307093501510929596645017591828),(1338,8744788135113588580515),(1340,279803768465896887926399508505),(1341,12147990675),(1342,8264956585625412206688),(1343,792336032412773117558149021744),(1344,107598567364772951415431204),(1345,99437395542479395497345032),(1346,1053962173263904832),(1347,1053962173263806516),(1348,102762974726248130400124947),(1349,732894658104826098746225098777),(1350,693275741697817789794676277265),(1351,8855247895676850700337),(1352,7221379648655332684584615657373716),(1353,89466672332408328242364424),(1354,3023177),(1355,14093884496544566927422),(1357,70619943367099216258004313766825107504),(1359,105564390989864),(1360,881448370657337264749968695332),(1362,125906229543085),(1364,1482789),(1365,129757876101284),(1366,1035932928931324066),(1367,139650057355329),(1368,864726315578892297),(1369,864790645868568640),(1370,9371954915622247874758),(1371,864746659497156672),(1372,139650863104126),(1373,8486317523306758316182),(1374,126034796825896133218549796),(1375,810742495289237556),(1376,6678451024144154787912),(1377,36059203865831801337486210550217285652),(1379,2271892346101135253292025345753104),(1380,314471832996706020670076321872),(1381,119688341966159519812812806),(1382,10330573028832560971783),(1383,119309897302080),(1384,2576168112700828914875934930616368),(1385,111225861386506195044180016),(1386,102762974748767778006278164),(1387,84630378686081858195890196),(1388,107598678099292685909925924),(1389,14093884496544566927454),(1390,111225344855148633400934441),(1391,72539681702460556587638809),(1393,99517413359749),(1394,99517413433477),(1395,14093884494345543311407),(1396,1720444884832141391),(1398,58032165966646245971009561),(1399,1080963427982352496),(1400,1585320401054588960),(1401,9224173766658688598148),(1402,1657386792259280944),(1403,1482900),(1404,10330573028833030774791),(1405,106389051217826065685323808),(1406,115457101795695838296940591),(1407,8264956587270854148140),(1408,2474741206379194180727386832928793),(1409,732910375616297180414442020889),(1410,1523777),(1411,107598678076773038303813667),(1412,1080992568060772464),(1414,49187399129987718734556306274326429704),(1415,732891939054749633958316810245),(1417,564532698138107373520033136656),(1418,1657386792527921231),(1419,12544308438262711230531),(1420,1585320401323098191),(1421,125906228445212),(1422,14020074998953056895053),(1424,8264956585624875040796),(1425,62266801009147651730702470),(1426,115457101795695841719967806),(1428,107598678076774687773073476),(1429,693273020434028447872634224648),(1430,89464606297072073175277604),(1431,1607906571194368108),(1433,8707732492637753811089),(1435,36876222431862008754413588),(1436,15369699497),(1437,12544222866021097349140),(1438,448171170443771055517668671573),(1439,19275996696640531701773554442528407620),(1440,812120101089529247619208519750),(1441,12987016787981435609105),(1443,12148048020),(1444,8486317514509389709340),(1445,6678496062888065990684),(1446,106114415591468),(1447,126456790040672),(1448,1031423831543480348),(1449,1008905828776116252),(1452,14056927951404959334480),(1453,954862638415978580),(1454,2892057),(1455,314473646385435442613838135344),(1457,2576168112700828914875934930878544),(1460,8560050449808729768068),(1461,2292179711696442697310855957446664),(1462,66498890031617281912709273),(1463,12148121769),(1464,102816485318825),(1465,93091014604860055328292869),(1466,14899912902),(1467,864790644794064940),(1469,954860988543959105),(1470,12483723329),(1471,89464679944441726964629529),(1472,314470925711887851907893633044),(1473,990910679572963476),(1474,8671001134076987064454),(1476,71335183677961896250146981),(1477,2892105),(1478,15369412771),(1479,14093884494345342271579),(1480,761199607496974345),(1483,484611606591286300595988332630410715815977),(1484,118780098020886115820675078),(1485,106691540900119108827791428),(1486,115758927359171785233547332),(1488,2352999702804366491168061698736196),(1489,8560329705974532456599),(1492,14295670937),(1494,9371954914522065059990),(1495,5903665253401217826949),(1496,106389641527148872540430368),(1498,140202229678233),(1499,8302007727800892956829),(1500,1458311),(1501,1900769),(1502,148379895306585960579731324446134734209028),(1503,3137817),(1504,12986944728738130296857),(1505,12986944728738130567193),(1506,1044961022799544357),(1507,106690950460167170545598472),(1510,4685981958111746310192),(1511,1044928033423687729),(1513,7600927848764735201414),(1515,881448370804924729786653646889),(1516,982954919004746136508650536964),(1518,972865491113812104),(1522,693275741144415467583859531796),(1523,15503917225),(1526,972865490711134341),(1527,65288193085858804929790084),(1528,15503483030),(1535,116561185472596),(1536,116555749425216),(1538,8456634432),(1539,11946737823),(1540,8855301945472603070489),(1541,13208440776058035019814),(1543,115457101795695840645857311),(1544,1603343596663906340),(1547,544758907139085341769740632196),(1551,132506587021376),(1552,126451354222656),(1553,15100411968),(1554,105565129834560),(1555,62266801009146552286158982),(1557,99517144998021),(1558,68915450169053607925415964),(1559,954862637341638700),(1560,12148047937),(1562,6567612909522596438064),(1564,12081004603),(1565,105564659515445),(1567,127005539770518),(1568,105563585773627),(1570,104465551237267),(1571,1044930232648343685),(1572,12886425780),(1573,8117409651884117090444),(1574,98966516015156),(1575,8412688192243149996164),(1577,8412530538214551486492),(1578,107900983327660189825122374),(1579,1720444884563640414),(1582,98967589756980)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2460953,get4 s2460953 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2460953 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x185c252897b0a9d 0xc453d8712875f 0x201c57b895d171a 0xf3c1a1834710b6) (w 0x11aa206c3d707b2 0x7e4389446b81fa 0x3b457b44c383ce 0x161e02c88ba8a07)) (q (w 0x1c4a2d4c1ef13d9 0x172606b80e9130e 0x173e0fe81e90e25 0x201a355cb990d35) (w 0xf3c1a082ed0b92 0x210416583d707b2 0x98613083cf867e 0x236c13086711111))) (q (q (w 0xf6633988ce87af 0xbca147c563051d 0x26a432445c981be 0xe642c884410dab) (w 0x160426147138c32 0x130e4ae84090816 0xd843cbc1b705c5 0x210420683330406)) (q (w 0x257457b80310986 0xf3c444440d8442 0x10bc1c743cf881a 0x282c29081eb03fe) (w 0x1036073848312a2 0x2912261c1d50e29 0x1486204840b08fe 0x22ea3cfc66d0619)))) (q (q (q (w 0x237c06583d71702 0x232c1e7885b0f3e 0x1f9c204840b16ea 0xa440df479f8a42) (w 0x160c45d855504ca 0x234c14785cf11ae 0xf5c04785890b22 0x3f406585810442)) (q (w 0xd8417182091322 0xc241a18841065e 0x10242058b751196 0x1e7c44485210fce) (w 0x492047c3cf10b6 0x23c43586b10b0e 0x12941b0899101fa 0x11c43cf8889065e))) (q (q (w 0x102c5ba88cb0196 0x14843f383090812 0xc32047c3cf10b6 0x216c04788cf0ce6) (w 0x37c57b408f879e 0xf3e23d8b38861b 0x2ce2047c08f1049 0x129408c452188fe)) (q (w 0x11fc46587e71176 0x237c33988cf16ea 0x234c30b866d0c4e 0x102c46b828f0ad6) (w 0x226c3da840907fe 0x23c130888907ae 0xebe2c883ae851f 0x154c25286191591))))) (q (q (q (q (w 0x1dc13643ff882e 0x7c41588a090a56 0xffc2c485991082 0x22ec1d788d30ae2) (w 0x23c1eb808908fe 0x18ac14782611112 0x10242058b751196 0x234c1d788ba80ef)) (q (w 0x2dd446580771672 0x23c1eb84090816 0x237a03bc62b051e 0x22613088890cda) (w 0xf62047c9130a9d 0x984444808900ee 0x226003870280ef 0x2542130c2d30635))) (q (q (w 0xb2c35b428f8ad6 0xf5e2b988f8875f 0x2f121ecc3991391 0x10264e482e90726) (w 0x2f3a205c2d305fd 0xd2409383770096 0x1bdc17f82fb01fa 0x1aa408045878d22)) (q (w 0x1ade4aa88e48b9f 0x32c23989e5146d 0x2dfa381c5f70bd6 0x32c35b479f93c2) (w 0x156c28a47b5817a 0x1f9e33888f88f73 0xbfa403c92305d1 0x3f44c842ff9746)))) (q (q (q (w 0x164412c70306c2 0x23bc46284a5065e 0x23d2420c30908f6 0x239c4208a0115be) (w 0x1f9e31187e70ce2 0xba42d381c91555 0x1cb41a186e3106e 0x2bb444786e71676)) (q (w 0xc242fb85f90bd6 0x224444580cb1126 0x1f9e19d86230fce 0x1c1c37189030811) (w 0x1641d889c30e1e 0x17ac2388885125e 0x174c18485f70bf2 0x158c27c888b0196))) (q (q (w 0x12c421884988813 0x16942d5800f0996 0x72441b8aab14d6 0x17ac17486350686) (w 0x1dc2fc83450ffa 0x149c14b8b028997 0x5741c9841b0326 0x272c09283c10786)) (q (w 0x1b7c4db870b0d12 0xec41a284cb0dc2 0x24bc02c84730abe 0x158c204888d110a) (w 0x221c2e9830909f2 0x57644580cb0f52 0x222c0ae8aed111d 0xcec311864b1122)))))) (q (q (q (q (q (w 0x1cac59d415d8fce 0x102606585f70dc2 0xc24252832f1049 0x75c46084cb80b2) (w 0x17e42f5840905d2 0x1026065815d0612 0x1b7e0ae867311d5 0x1b7c3028673117d)) (q (w 0x242417446df82ba 0x17ac0eb855b0b22 0x1b7a370c5f50bf2 0x251c50044098812) (w 0x1f9c2e986df925e 0x574204864b0ac6 0x5742b186de8813 0x1b7e32587e70ba6))) (q (q (w 0xd843688a9305c5 0x164428a832f0e96 0x1c3e0eb85f50bd6 0x1642af86df11c6) (w 0x10243f38309117a 0x132c461440982ba 0x57420488e5169e 0x158c495415d8c46)) (q (w 0x3ac28f82708813 0xd1435b8453101e 0x2ad402284950916 0x24ac1db894d16ea) (w 0x19cc204842b08ee 0x57421b86230c96 0x2244204815c84e3 0x9c619d862304e2)))) (q (q (q (w 0xb8c1ab853b0389 0x2cbc4aa41c588ee 0x1b842c880bd0a2a 0x17ac44781d70ab6) (w 0x1e9a204c5f50be6 0x19cc325892b038a 0x9c419d84090dbf 0x1452204c30902ba)) (q (w 0x1b842c887b5165e 0x102416288f31232 0x17d42f985eb0ba6 0xc24110862305ba) (w 0xe4c48342c584e2 0x17ac4aa8453017a 0x11dc21585f50bf2 0x13fc31f85c48813))) (q (q (w 0x20dc25984bb150a 0x18d41a283430ffa 0x75c442855d0812 0x188c448888f1126) (w 0x102436f8c208813 0xcec1848623058a 0x20820aec27102ba 0x2ce447942718ad6)) (q (w 0x9c431342c5905a 0x158c41544099186 0x17e649585c58ad6 0x200459f46df82ba) (w 0x15ac4148475082e 0xe4c2fa85eb1256 0xf4c55a83b10ab2 0x174c36f8507075a))))) (q (q (q (q (w 0x114c019864b0812 0x188c0ae89550856 0x253402285e68dbf 0x57436f882d076e) (w 0x2a7a2f3c64b0c46 0x24aa36fc6270ad6 0x57436f46e18ad6 0x224236fc5e70ce6)) (q (w 0x19cc36f87b58676 0x20a22f3c6230bce 0x208c40e87990232 0x126c0ae86230bd6) (w 0x57420485e70bf2 0x1fd22fccbe70c46 0x19cc25b881b0672 0x179c0ae8be70bf2))) (q (q (w 0x122c2758ab48bf3 0x192c2fc83b716ea 0x2a7a275c5e70856 0x179e5f3882f0ce2) (w 0x189a2fcc15d09d6 0x188c2fc882d07ae 0x144a275c4eb02ba 0xe6439489051002)) (q (w 0x9c42b185c507b2 0x17d42f586270a96 0x209c23885d30bee 0x5745f3882909d6) (w 0x17143398a9e8b8b 0x22fa2e2c15d17ce 0x179a2fcc47108e6 0x144a2e2c5c502ba)))) (q (q (q (w 0xf6439489050b22 0x189c2a588c30732 0xb142fb85f50bd6 0x13ac472847102ba) (w 0xb1631185c511da 0x30821ecc6d51675 0x188c2e282c50676 0x19cc31187b4858b)) (q (w 0x2da2162c5c5058a 0x13ae27c85e50ed6 0xb4c2cf845105fd 0x85c161852f0ad6) (w 0x8745e98b2285ff 0xb4c17183571772 0x206c3fa8819102a 0xcec1a2832f0686))) (q (q (w 0xd822e2c07702ba 0xbfc3d345e585c6 0x93a162c5c5058a 0x203c1b082d31772) (w 0xcec1a2832f1122 0xb1441680770c46 0x144a0aec15d0c46 0xcc22a42c5920a)) (q (w 0x159427545c588a6 0x179e1c9845a89d7 0x5c00783e115e5 0x1ff236ac077091e) (w 0x14aa36fc3450676 0x116a1d3c1fd074e 0x30ea3f3c0eb074a 0xc40ad48018676))))))) (q (q (q (q (q (q (w 0xfee03a826307f6 0x1c4a40cc3431099 0x20962fb85f3094a 0x3122044c0890769) (w 0x15a2420c2dd0c7a 0x1dc048456980ee 0xd6e03b835a8123 0x262a42dc077134d)) (q (w 0x1dc0ce488380ee 0x1e6e03b879a833b 0x290a155c0770555 0x1dc4ba488980ee) (w 0x22ee03b8a289137 0x62465c07714b9 0x1dc154401980ee 0x233e03b8a5e8553))) (q (q (w 0x22ca469c07713fd 0x1dc00b48b380ee 0x3e03b800e802f 0xaba46bc0771645) (w 0x1dc4d942af80ee 0x237e03b8bd291b7 0x1b92483c0771759 0x1dc12746e580ee)) (q (w 0xab603b82ac849f 0x1b32484c077184d 0x1dc53a46cd80ee 0x248e03b89709227) (w 0x9fa054c0770151 0x1dc006427f80ee 0x71e03b81c6801b 0x1dc203bc0770489)))) (q (q (q (w 0x1b1c555424585b6 0x2052363c5890b32 0x1cf20e8ca2703a2 0x12ec1d187e7115e) (w 0x81c47b8a410772 0x204c38781c706ae 0x284c40c8c0506c2 0x189419d832f068a)) (q (w 0x164184892b0a96 0x2252387c15d118e 0x1c3c474833b0996 0x132e0ae8831118e) (w 0x19b419d892b1115 0x14e4496470f8996 0x21544c782fb0b06 0x222c41b82d306ce))) (q (q (w 0xcec1a186351082 0x14e6265866d0e1e 0xd9c4d080fd0e05 0x221440d863500b2) (w 0x26c429c833b094a 0x132e08a84cb0cda 0x57447886731425 0xcec52945398996)) (q (w 0x57426585390cda 0x14e633688f08997 0x7c429347038ce6 0x93c409470f89f2) (w 0x22541978361068a 0x132c0ae87d10676 0x1ddc24d85c4915f 0x4444e385910eda))))) (q (q (q (q (w 0x25342628663111e 0x11dc2158b751672 0xedc4428475082e 0x19b42f985eb0dc2) (w 0x233c2c4891c8dc3 0x4dc324885b03de 0xc743bd8bb90eda 0xb4c1b381c70582)) (q (w 0x18d44208727106e 0x281419783430dbe 0x222c0658471094a 0xcec6028a530dc2) (w 0x17cc2f588af0cda 0x576265815d0bee 0x294a265c163024d 0x12423346e18e06))) (q (q (w 0x12941ec4703808a 0x2106169861487b3 0x1c62457c0eb08b1 0x18f442049398032) (w 0x1a4407e81269083 0x3c605880f09283 0x1f9a4a3c2d31329 0x3c3b147e78976)) (q (w 0xe2a4b8c0170032 0xe8c1f080170032 0x108427043a38752 0x3c00c877092eb) (w 0xb5c4874987802e 0x5ac05081b085af 0x13a0d8c15502b2 0xc0a027c21705ae)))) (q (q (q (w 0xb8a487c36705a6 0x222a127c24f008e 0xcbc43a498b8676 0x1fcc31187ee90eb) (w 0x42c1db8906932b 0x26544cec47f132f 0x14ec16b89c0932b 0x396215814701ca)) (q (w 0x159c0ae89d70239 0x269e0ae89950cea 0x241a08ec15d0239 0x39449549a98a76) (w 0x3443b640e58216 0x68c0968bed1367 0x18d436f88010152 0x225431188910216))) (q (q (w 0x269c08e84850676 0x270429d893a8153 0x17ac2ae8aa08a77 0x15ac1db49a78bea) (w 0x4c24e4c6271387 0x184c27689c10472 0x189c1db893b08d2 0x8e62428be70216)) (q (w 0x4bc44d80310475 0x1daa4f0c06317da 0x11bc220476b8aca 0x27962fb85eb0732) (w 0x4ca4f3c29f12a5 0x20924f6c0dd00be 0x3014442882588de 0x222c500888f0c96)))))) (q (q (q (q (q (w 0x1f74446847f01ca 0x27fe054815d0676 0x2ed2503c8a70745 0x47608e847f076e) (w 0x2ed20d7c087035d 0x27fc08e4a0b88fe 0x2a6054866b0152 0x83a08ec8250fc5)) (q (w 0x105c59f46858d0a 0x287e25983a293ff 0x3c00b80190ea5 0x19a433588ee944f) (w 0x19b433882e09453 0x71441287e885c3 0x19b433987ed0fc6 0x20960858990838b))) (q (q (w 0xcbc1b08627038a 0x1faa0e2c15d05c2 0xcbc1b081c5104a 0x1fa20e2c67302ba) (w 0x4763f687eb023a 0x7143f888250f4d 0x716054815d0ce2 0x11fc23b811d0fe1)) (q (w 0x19c433982e1038a 0x19b44ca815d0152 0x2a6054815d0ce6 0x4760d5819b0121) (w 0xea40aec1fd0a51 0xb8610b8300838b 0x13a293c0330a4d 0x13e30882170ed6)))) (q (q (q (w 0x51a294c1390175 0x3bc579476b876e 0x193c4b7499581b6 0xc2c4328a8f14f2) (w 0x193e0c580a9102e 0x25be08889a90585 0x26a631385670ce9 0x28de17781f3189d)) (q (w 0x28f610e83630605 0x290e06880dd0ee5 0x242497c563125d 0x6042714a538126) (w 0x240c21c89d08303 0x127221cc3990e86 0x10e454884f309ea 0x2afc427449d8a32))) (q (q (w 0xcec62e4325864a 0x240c0eb849c89eb 0x290a24ec3990e86 0x1cc3b9451981c2) (w 0x2b2c14a837693a3 0x3743b24a438d16 0xcdc19c87f694bb 0x20cc19e87f8866f)) (q (w 0x28cc0484337866e 0x54a519c0110272 0x26c3ad4195832a 0x275427184e102c2) (w 0xa1614285828eb7 0x160e169831b05f6 0xb4c2058aad05f9 0x17ec326853294bf))))) (q (q (q (q (w 0x1b061c786c08c9b 0x29d60f181f30ee5 0x29de06e80d10ee1 0xda2548c2af0485) (w 0x98a0d7c16d035e 0xa1c1b1832500e6 0xb5c49d43259136 0x131c57d42d78c26)) (q (w 0x4b4051879a9527 0x652051c10b025e 0x2fc41c64195826e 0xe3254cc10b120e) (w 0x2fc454ec0d301c6 0xb2c08580a3120e 0x241e0858906953f 0x2a86431862111c9))) (q (q (w 0xda409780290649 0x102c0d7816d01ba 0x1242c98bed0602 0x42c4b789071532) (w 0x11fc4cb862708fe 0x12614f8c348053 0x1daa0d7c72b0f19 0xe3a192c6750ace)) (q (w 0x28c23280dd01a2 0x71c3ad84c50216 0xd1439a878705a6 0x10e431a86df1002) (w 0x221c08a855d08de 0x186c31587ab0f52 0x223c44281d7094a 0x11fc445899d1402)))) (q (q (q (w 0x1d6e01488511036 0xc963ad832512a1 0xc943adca9f132d 0xa4446432588fe) (w 0xa623f875b064a 0xc9608280d1025d 0x234392840b06d1 0x1d6e02280470116)) (q (w 0xb844bc89e10719 0x85c08589070586 0x15cc4c0478d8eb6 0x1e363c6899692df) (w 0x231a014c47f0052 0x374097498188de 0x11fc192810b1532 0x2604478412f933a))) (q (q (w 0x4bc19c8812864b 0x2a7c014889510ce 0xf02097c47f133a 0x157424e83990e0e) (w 0x1f3c48383b1118e 0xc9447888dd116a 0x219c50088f70c3a 0x2674097804b1062)) (q (w 0x2a7c23f802911d2 0x11fc3c6847f133a 0x11fc072899c8053 0xd422b40298052) (w 0x10cc294412f989e 0xce60e38718864b 0xb1639485fb0589 0xc9224ec1ff0ee1)))))))) (q (q (q (q (q (q (q (w 0x3744d9452985b6 0x1f3e01783ac8f1b 0x1db245ac3a308b1 0x264274490783ce) (w 0x265e0fc82f09303 0x2042ec86d90549 0x37c52545d9813a 0x4e422f80168db3)) (q (w 0x37c096445f85b6 0x26ce0f38756933b 0xbb417580d301c6 0x38c5714a99859a) (w 0x5c60b88140953f 0x2a22551c46f13d1 0x2d02061c6210186 0x38c4834a898e1a))) (q (q (w 0x20d61958834954f 0x5c618d81710641 0x3a556c61f17ad 0xe3c18d87e70496) (w 0x184c305842d085e 0xb6c3b646cd8d9a 0x17bc28e47e7914e 0x1d1c5eb45178a2e)) (q (w 0x186c2c8855b0c92 0x17be153865a8a3b 0x1d1e20384050cb1 0x6341bb809d09d1) (w 0x13a413a85d8831b 0x13240c045d986ee 0x1c9c28d84408303 0x229e3bd851b8e8a)))) (q (q (q (w 0x28de17781f5146d 0xbca55fca4b1609 0x18fc45a4ac583fe 0xdda45ac60b0c82) (w 0x1952564c1291722 0x24043e645d98bb2 0x2b7e27d85248f9b 0xa92570c4c90bad)) (q (w 0x267c41442a591fe 0x267e2e9867491ff 0x2472571c04d0251 0x202a575c85b0576) (w 0x18245754afb8682 0x15b42d3852515d7 0x195457086569607 0x2c2e297889095c3))) (q (q (w 0x2214274818912e5 0x13242de85b7082a 0x11142fe86570caa 0x2b543d48881110e) (w 0x45c604441588e2 0x1f7416e80431362 0xecc1118952888b 0x2a342fd864d0992)) (q (w 0x1a443508a970cb2 0x1cb439489110f06 0x88e2dc85550e46 0x108402e86970e41) (w 0x4a404c83e70776 0xece238844309d2 0x175a299c2790a65 0x134011464d8b2e))))) (q (q (q (q (w 0x158402c82268047 0x9d459685c304f6 0x227c33d868b0eaa 0xba416382c90046) (w 0xfb4221872d0dc6 0x1b2431083cd07d6 0x2bb42bb80cb0f9a 0x195c26384c90c9a)) (q (w 0x1ea444088870caa 0x18843158b010686 0x1f343588a8d0f0e 0x8e0658471094a) (w 0x2a343d488870c19 0x32c23887cd0d62 0x2ac4113404d8fba 0x2f02113c27304f2))) (q (q (w 0x13213cc4c902be 0x11143e686c9044e 0x1363ee80cb08e2 0x1a8c436872112e9) (w 0x8c13c804c844f 0x12943e68735065e 0x32c4468471088a 0xc92011c0290fba)) (q (w 0x12641ed810f02a2 0x2a1412380730122 0x2474307861109f6 0x14943c4826504da) (w 0x15cc0e387ab03e2 0x21b42e18b0a809b 0x624026888f0b36 0x13142f4840f09d2)))) (q (q (q (w 0x195432b85b50aee 0x162431587a91102 0xc8c542404d8ae6 0x1e24304861109f6) (w 0x43e2b981f10a4a 0x1cd40c489810db5 0x32c23884a50f9a 0x244623876c84f7)) (q (w 0xb4c17e8a470222 0x9e413d860d04de 0xafc2b9804d0692 0x8c40d899f1126) (w 0x2c043e687350f0e 0x32c3d587a9110e 0xd0c197862b0c42 0x1b7c31a8801038e))) (q (q (w 0x11143ee8471094a 0x1052011c029111a 0x1dec39a87870e4e 0x18ac238864910d6) (w 0x28c4261404d894a 0x2244111826f95aa 0x221c0eb888f1556 0x11c406587a91102)) (q (w 0x110a111c1c90c42 0x22441c98a97035e 0x223c2b886c70a56 0x165c11185911036) (w 0x32c02685890b1a 0x1294315862108e2 0x2c0c447404d8392 0x200436f87ab03ae)))))) (q (q (q (q (q (w 0x2ea0d7c1c90c6a 0xc4424c838b02a2 0x1cc048817502f2 0x183c30882470f0a) (w 0x994136891d021e 0x1eac2d38a3b0a4a 0x43e3c48573038e 0x5463158ab7166d)) (q (w 0x121c3b680ad03bd 0x994136878500e6 0x7740a885890b1e 0x1e24087888f039e) (w 0x224c0d7881b057e 0x1ea44408887009a 0x20040e383430196 0x1360e486df0c6a))) (q (q (w 0x188423880cb04dd 0x1db41d38a84821f 0x13ec18e82c10276 0x169c29286090c22) (w 0x15e20a8c1c70ada 0x1a6c38d827d04ee 0x10a40c4867b000e 0x1c9c1d98279084e)) (q (w 0x1dec35887350c0e 0x21ac284839f0eea 0x18ac2388b370c92 0x228c18e4007894a) (w 0x1e1403986410276 0x1c2c4826504da 0x77440d82bf0f12 0x54444781d7039e)))) (q (q (q (w 0x1341a4899f1126 0xd0c01181c905be 0x111436f88010c6a 0x1eac44580cb0c42) (w 0x221c44087a9111a 0x1e014833b0fba 0x215a011c61105d9 0x29e442b404d80b2)) (q (w 0x17020bac86502a3 0x1c7437e868f0c66 0x146a0d7c4210e3e 0x10e20efc3e507d2) (w 0x17b44ef42238aba 0xeec57081ae84df 0x9e605e8af684ef 0x9bc1f3838304ed))) (q (q (w 0x2be43a381290886 0x240c35c827788e2 0x1bb437786f10f06 0xafe23884e91526) (w 0x257c39a890304dd 0x1cc2163c4c90302 0x20540e380d701d2 0x3a400d42c98fea)) (q (w 0x35c074838085bf 0x1ae41a843258ffe 0xd460c58a8d053a 0xafa16fc0d705bd) (w 0x1cec0c58471058e 0x105c22542bf8dea 0xe061df8376858f 0xe9e4b68c2b14f9))))) (q (q (q (q (w 0x2f0a0c0c1810bb1 0x24dc3bf86510e76 0x18ac2c8855b0c92 0x286a1d9c619094a) (w 0x77e30c859b03be 0xeee1cc88a70c91 0x77c4ac84210b1e 0x12943158a9309d2)) (q (w 0x77e35187210c32 0x166c2c7848912b1 0x24545188649026a 0x77c39987351206) (w 0x18ac238869b0d76 0x49a09ac619094a 0x163c04c87150b9e 0x2a4c27481df0b36))) (q (q (w 0x9b21dfc471094a 0x77c43085a703fa 0x29fc0c68291052a 0x11c442c88530f42) (w 0xd043fc80730ba6 0xcfc419818b094a 0x16d44c243e58fb2 0x1e0c48a86550c92)) (q (w 0xf9e31586ed0dde 0xfb6219811108c9 0x18942d3853f0bd1 0x16041f6886114be) (w 0x1d940ef82c30222 0x6341f28291052a 0x216442987a114fe 0x20cc1a087f9038e)))) (q (q (q (w 0x103c40b85d3067e 0x11c40c584a509d2 0x15740d743e58fb2 0xf341df8079165a) (w 0x28c4324857707d2 0x245435c86cb0caa 0x1bbc37887831206 0x1e8427483e50dda)) (q (w 0xcfc30c885910a6 0x257c26484c7098a 0x1f6423884a50316 0x1e640b85d30c56) (w 0x1aa4080804d024d 0x29fc518829d1486 0x1cd437b86911206 0x21643d080790e7e))) (q (q (w 0x62c4af84c90c32 0x18ac3ec8471094a 0x216a03ccb7d102e 0x174431f824b13a6) (w 0x85c32485890bd2 0x1e3c3c38587122a 0x13a420783e70302 0x18ac0c5895f098e)) (q (w 0x167c16982b50442 0x244089899a8303 0x29fc13a82a50126 0x1cfc3c186f70caa) (w 0x13242cf81810e66 0x174c315818b12be 0x1e40c0c5730442 0x214c3d087a30cea))))))) (q (q (q (q (q (q (w 0xcfc419861910b2 0x12941a087f916fa 0x1e601487d908e2 0x14f20d7caa310ad) (w 0x11c41b7885700b2 0xbf407e88170316 0xb4c1a482fb0412 0x218214ec34b06c2)) (q (w 0x1840ef824303ee 0xabc04887650126 0x1e843d18a470222 0x62c238885910a6) (w 0x43452941f78ba6 0x7bc4308765026a 0x12c27a896f0ade 0x1a444ec8127018a))) (q (q (w 0x271c07e81f70e7e 0xa742b982fd0b3e 0x1e843d186750ba6 0x62c238885910a6) (w 0xd3c1a480290fb2 0xd2c1b082d3069a 0x45c40b407980f2 0x436021830b10ca)) (q (w 0x1e601487d900f2 0x199c0f3833f0fad 0x1f4c16582eb15ee 0x1c03c81f78682) (w 0x6dc333429d8052 0x9da152caf712ba 0x1e0c0c5847106a2 0x1ae437789030dda)))) (q (q (q (w 0x32457142778de2 0x88e30e8222855f 0x203442381c71859 0x20e40f38324856b) (w 0x79c53d8872877f 0xc002879d0f2a 0xa5414f81df0002 0x10141a88277126a)) (q (w 0x2f44af84c70992 0x18ac55f83bf0062 0x62c2748341067e 0x2d2a000c471094a) (w 0x4d2001cb7112da 0x1a4414a829f159a 0x415f873f126a 0xefc00182c906a2))) (q (q (w 0x2f40188b51056a 0xd841668abf05d6 0x257c19584050992 0x1e40c58471067e) (w 0x192c1b58437000e 0xa741a084a50c56 0x6325836b086e 0x4041f5858f1331)) (q (w 0x2b544ec8443056a 0xbac05e803116a2 0x192419f8341157e 0x24545748b171462) (w 0x1cd43c186911206 0x18ac30c87330e7e 0x1623882cd094a 0x2c437581df0ea5))))) (q (q (q (q (w 0xd3c1a6834905fa 0xc40c5847115e2 0xbac0f381fb05da 0x4d61a58361059a) (w 0x77e1a48c450ea5 0x79c0ef83b30269 0xbb4175803103f6 0xdbc1a58361059a)) (q (w 0x4d41a08324826b 0xb3417582ed03ce 0x14f209ac34b06c2 0x82441e805906de) (w 0x4d417e82fb01fa 0xd2c1b082cd0692 0x1cc209ac4710316 0xc40f382fd0222))) (q (q (w 0xb345b882eb05da 0x1842b98a9084ef 0x27a4397884b03e6 0x271c41e81111112) (w 0x291c5dc82fd0b3e 0x129409a8277102a 0xd2c1b082cd0692 0x4d619f84710316)) (q (w 0x21ac34482310885 0x4a435886b51206 0x7ec0f380bd03be 0xb3417582ed0062) (w 0xa5619f883c8463 0x9dc14a42318462 0x27404c84190462 0x11c400284e9026a)))) (q (q (q (w 0x129400380790316 0xd2c1b0834f0692 0x192c1b584370002 0x192c1b58437053a) (w 0xb2401880028003 0xd0455f8b0505d6 0xf418f4003867e 0x2661658002800b)) (q (w 0x1c03c809d8616 0x4325836b086e 0x1c03c802903ee 0x6325836b086e) (w 0x1e600081c91861 0x240c43585110885 0x1f6209ac9d90d62 0x13e42c1410d821a))) (q (q (w 0x245c33a42318c12 0xd24325836b0462 0x8c6110834b109e 0x4d623884a50269) (w 0x1a24324850d045d 0x14c35886b5122a 0x4d45cc869b123e 0x11c42528619039a)) (q (w 0xa741188860853b 0x18ac0e484f506de 0xd3442c88530f42 0x3f417d8209069e) (w 0x213c169834905fa 0x2bac3fc42318696 0x13d41a085a7122e 0x1e8c325836b0cea)))))) (q (q (q (q (q (w 0x1e242858a86853b 0x1fe427a82d31482 0x4d440280c514c2 0x12940e4829d10c2) (w 0x218c17e80fd0412 0x4341188817042e 0xbec00080290fb2 0xd2c42782d30692)) (q (w 0xdac21b800700f2 0x63452142318c96 0x30437887370cfa 0x129409381350d72) (w 0x7340ec84710316 0x1dec51c891c826b 0x28f415587270122 0xe1c52f899b0882))) (q (q (w 0x7341cc813501fa 0x164581886103b2 0x1e8425281c910ae 0x11c442c88530f46) (w 0x18641a087f9038e 0x2df4169822109ea 0xbc1d541358c56 0x409a8174805f)) (q (w 0x8c44af84c9021a 0xa43ec818b08e2 0x10dc00384a50c56 0x603c864b06d6) (w 0x1e840c0836b0505 0xcfc42c88530f46 0x2df430c83410ff2 0x11c4118810d09ea)))) (q (q (q (w 0x205c25280290fb2 0xdac21b80070002 0xe02000c0790c96 0x117a03cc0c101fe) (w 0x2ec03a860b086a 0x2ee09c81b11896 0x21140e38b2115ed 0x442f8afb0286)) (q (w 0x192c1b58437000e 0xda000cb05067e 0x79c39840ff87ea 0x1cba09ac81503f2) (w 0x4d40f681e303e6 0xc415280f2826b 0x24cc57b82fb0162 0x7cc3ab4175859a))) (q (q (w 0x16541ae41818fea 0x11ec5f3418d83a6 0x8c60fb85ca8363 0x15d2141c3731869) (w 0x189c337852d0a0e 0x30c214ec001090a 0x2d7c2cc834116a2 0x424286270a96)) (q (w 0x189c29685750c56 0xdcc000866f090a 0x2912152c36d0462 0x7fc00d42ab898a) (w 0x26745a3810503d6 0x19bc24281a301be 0xc7e1a08810857f 0x19bc15288f5057e))))) (q (q (q (q (w 0x8e4118829d0002 0xe3a14ec2310002 0x25e4152c0e301a6 0x42c051893b0eb6) (w 0x2a7215fc2cb08fa 0x42c05182bf12f2 0xa9215fc2cb08fa 0x2704051853b0436)) (q (w 0x1d6c313866f0aea 0x4325836b090a 0xd0440743258596 0x121450080a301be) (w 0xafc19282cb0002 0xa74000864b06d6 0x1214500429d8462 0x189c3378574857f))) (q (q (w 0xda40e384f486a3 0xbf457980f90512 0x10cc0968bed1382 0x24ec27684cd0c26) (w 0x10dc0858a4513ba 0xedc325836b0eb6 0xa740008231090a 0xa260688a5c81f3)) (q (w 0x13b450a435d989a 0xd74051812d0c26 0x1214182810b17e2 0x8c407c8a6d0002) (w 0x8e400040f9853a 0x2f9a07cc0f90462 0x11ec500412d890a 0x27604e80f8853b)))) (q (q (q (w 0x414183cf10c1 0xc2c40b81171812 0x2745068307022a 0x2df208bc36b01f2) (w 0x6c404e811705a6 0xc2c18388170002 0x1fb204ec09d01f2 0x1f543f887ef0092)) (q (w 0x1261658351090a 0x34c5c683410ead 0x1240fb80df01c6 0x218a024caf70002) (w 0x71c14440f98f6a 0xcec1a087d90ff2 0xcac1b0804909ea 0x172c24280a2822f))) (q (q (w 0xcac1b082d3022e 0x2bda024c0490002 0x2034423800d18a6 0xcec3fc41179636) (w 0x273c52a42838682 0x1abc35a87830d12 0xc162398059024a 0xdc417d868d024d)) (q (w 0x83435543518692 0x8bc0da817d030e 0x1e3c37b86d106ee 0x164182835114aa) (w 0x297c07e885708e6 0x214c42c8833001a 0x18ac169829f0f42 0xa0c19d8555067e))))))))) (q (q (q (q (q (q (q (q (w 0x30d41a0833f022e 0x61e169829f013a 0x79c07980b114bd 0x8364ae8af70062) (w 0x124195818706c1 0x836577820c830f 0x29ec141c0310035 0x20444ae8b8d15ee)) (q (w 0x83419f884a860b 0x212a106c115086e 0xd044088aef064e 0x61c530820d06c2) (w 0xcfc42440498092 0x257457b8b4903ce 0x1241a080f9030f 0x264536404986d6))) (q (q (w 0x18fc00b40498092 0x12c425c820d88be 0x220c320820c864f 0x312c0aa807500de) (w 0x2bd21b6c139064e 0x107a1b9cae9128a 0xdb21c0c05300b2 0x7e400d836d8022)) (q (w 0xb021c3c2df124a 0x5d417543ab8c82 0x20320bac2d30fb2 0x22da1d9c8610db2) (w 0x8bc2f1805b077a 0x1c9c3a286a1003a 0x1e043bd877d0da2 0x762c886190c92)))) (q (q (q (w 0x1d7c2bc8743172d 0x175c56984f30eba 0x1b4c1a5829f0e22 0x16e1a6834f0d36) (w 0xef642986d90ffd 0x7425684a100b5 0xecc2c883bd0ab6 0x2440498acb0d2a)) (q (w 0xafc0838209043a 0x5d43ad82fd05f6 0x192c21b836b05a6 0xd2414f862b0c32) (w 0xcfc1a0834b06c2 0x12404e80010676 0x3741a08794803b 0x2440ce805f0266))) (q (q (w 0x41410e821b0dd6 0xb4c17e82fb020e 0x7401c8791090a 0x41a4834b06c2) (w 0xdb43b7401d8092 0x71c333892503f2 0x1f5c3e98361059a 0xcfc19583410fb2)) (q (w 0xfc11740398676 0x58404d81910076 0x1b4435083770bc6 0x1e043be87830dee) (w 0xa7c56885bd0eea 0xeca02fc62b0c92 0x1fda04dc591057e 0x1d92083c7f91532))))) (q (q (q (q (w 0x56c0aa80730272 0x157c42b4175838e 0xa240ba849b00be 0x68c36c8833038e) (w 0xd041b0809b020e 0xe419d833f0656 0x27400084d3003a 0xc9200ec6190092)) (q (w 0xcec0008817057e 0x76024801d0faa 0xa7c1b9855f1171 0x76315801d1046) (w 0xbb410d80e903bd 0xd24430880d05f6 0x1c6201cc29d05a6 0xc4104821b037e))) (q (q (w 0xbec07e80bd0162 0x17e4998abf12ba 0x2e6433d84290891 0xe0434d84ad073e) (w 0x8bc58385e300a6 0x1c9c3a286a1161e 0x1e043bd877d0da2 0x47a04dc55b0c32)) (q (w 0x1b145cc808100a6 0xc0c10780fd0d86 0x1a443a28209160e 0x18643c0877b0136) (w 0x86442b40818ab6 0x2b4c342409b813a 0x1ad43a186a1160e 0xc0c07e811f0d62)))) (q (q (q (w 0x14b404e809b0412 0x214c2ad829f0c32 0x25043a5409b80a6 0x19dc2b48513147a) (w 0x32421f843d02ea 0x14c04d80bd0182 0x192424d84a100b6 0x13d43fc80810ea2)) (q (w 0x17c42987a30f42 0x27400084d30ab6 0xd0414f86190a5a 0xd3c1a683490c56) (w 0xd841698371067e 0xd0400080390696 0xe202dc34b06c2 0xd04000805b0b22))) (q (q (w 0x74024834b06c2 0x7e40f38c2c8073 0x211c02dc95d15ee 0x2dfa040c86100bf) (w 0x29ec19c409b935e 0xad404d8803107a 0x257457b81c90062 0xf040be870c820f)) (q (w 0x1dec37b870906ee 0x5f403c411f8f02 0x128438a89590cfa 0x104c20d811f0c92) (w 0xe6404d8b6b039a 0x186404e847300b2 0x156c56885bd0b6e 0x26c0ec862b053e)))))) (q (q (q (q (q (w 0x214c3d0886110ae 0xcfc1a0852d020e 0x20203cc32b06c2 0xcfc1a080790b22) (w 0x7401c8001053a 0x216200ec33b0092 0x162429281fb0676 0xcfc2ef84f9107e)) (q (w 0x152c2ad86a111a2 0x101c57483730f16 0x12414f801d0802 0xb24492401d8c56) (w 0xe41b681348073 0x20541b082cd0592 0xd043fa833f0656 0x7600e8a6d0002))) (q (q (w 0x204416681c7070d 0xcac1a0884b06c2 0x29840008039867e 0x1614364401d803a) (w 0x156c239839916fe 0x1e60da8b0c8093 0x74040c66f0001 0x26e0fc8924803b)) (q (w 0x24e208fc6c90459 0xa0c8c017001e 0x67658282cd0442 0xc9c3b241bf803a) (w 0xa24099817500c6 0x1fe4242800d0346 0xcec1a084f50fb2 0x8e43f7400d8a5a)))) (q (q (q (w 0x40d8801d0002 0x74000800d003a 0xdbc1698c34839b 0x10ec1048ac883b3) (w 0x192452c81c9087e 0x245434e8c110a26 0x1e2c37b86910e86 0x29541ba878f0f0e)) (q (w 0x13c419d81d9179a 0x7404e852d0a9a 0x218a04ec5910c56 0x404e833b0362) (w 0x26344f181cd003a 0x218a04ec437037e 0x2df2096c7d9025a 0x6fc53081bf013a))) (q (q (w 0x3040648676813b 0xe642ac89490a26 0x20404e41bf88e6 0x16ac2d2800e8103) (w 0x204ec52514ce 0x7404085711776 0x16ac2d28a868003 0x2064d987f6803b)) (q (w 0xc344b382eb01c6 0xd0419f81f715ee 0x166c32441cd8596 0x2e720ecc619095a) (w 0x1f3a0efca9709e2 0xb3c490420f87ee 0x8e627e87168433 0x2692144c5650e1d))))) (q (q (q (q (w 0x185c3f042b585a6 0x39623f80e48593 0x1da192c1c70b15 0x11fc29d40779772) (w 0xce600489e0864f 0x6321a5c72511ad 0x1884580418d8aa2 0x46630b8118869b)) (q (w 0x1752036c08500d9 0x18740df434f8b6e 0x89e58c8226837f 0x1da1b6c2cd1549) (w 0xa640c6407785a6 0x1b61e9806c831b 0x1f620d8c1b10ce9 0xdbe00080a903ee))) (q (q (w 0x189c05182a5064d 0x203c085847f17e2 0xb3436c8341054b 0x28a193c36b0eb6) (w 0x42c23f8bf106ba 0x2a4193886305a6 0xd0435e82a48147 0x2df41b582cb0eb6)) (q (w 0x4311864b0146 0xd040c340a386de 0xd420c3c0010c46 0xa96239855f00b2) (w 0xdb402d8591020d 0x28c1a0833f0fee 0xe344978c5280b7 0x26dc09280fd17e2)))) (q (q (q (w 0x1640248b7f0d9e 0xc2c2e9843708e6 0x71c41e4049817a 0x3a40248719067e) (w 0x29ec4ae8af70392 0x28c325834100b6 0x12604c8b05030e 0xa9202dc1110a51)) (q (w 0x3f4051830b053e 0x2a442b834905fa 0x1c3204cc0010092 0xf042ee817d0b7a) (w 0x1bdc385876106ee 0x1d2c3a487450836 0x16441cc851316d6 0x16442f829d10c2))) (q (q (w 0x17ac239864f0abe 0x2a402488630bea 0x8842e980010c46 0x215c051830b053e) (w 0x2a402482d30132 0x2660248b7d0002 0x11cc38984ad037d 0x6c440b41078b22)) (q (w 0x188c02488630132 0x192c1b580010152 0x149c53340498ba6 0x20b44b68b488133) (w 0x61e09c876282fb 0x6c61858307102d 0xc4407b803114c9 0xfc29a40f78272))))))) (q (q (q (q (q (q (w 0x10ac09741bf8082 0x12cc10642a585de 0x2ee05d82fd8976 0xc1e06c80eb0edd) (w 0x28e0e680a310b9 0x2a4000836b1315 0xb4c31a40a38146 0x218a193cc350623)) (q (w 0x2194193835181ca 0xc9e1b5866f151e 0xc9c096800d16f9 0x4b63118350801b) (w 0xdac096800d0051 0x28c19d88610c96 0x179a006c1cd0462 0x14b43b54327817a))) (q (q (w 0xd7415f886286bb 0xdac325812d0052 0x19041d18452825b 0x18521b7c60b0c7e) (w 0x1daa1b8c4530a3e 0x192c1b58029057e 0x734118812d0152 0xe2a006c00d0146)) (q (w 0x2d6c40440a3806a 0xcfc096c3411086 0xdce000885d057f 0x209c2c8879f0f71) (w 0xdd602488bd11c6 0x17d41ba803910c9 0x2dea01cc3730bd6 0xdd60e4885d0596)))) (q (q (q (w 0x74c4258aef063d 0x12447a8865105e 0x34337803906ea 0x40ce885c8073) (w 0x239402483d6863f 0x188c23d862717ce 0x1ab201cc039063e 0xc7e17982eb059e)) (q (w 0x1ca40e48905134d 0x211425289e51862 0x111a14ac295067e 0xdd62fb85eb04f2) (w 0x1ca44828aa9134d 0xdd6239839906ea 0x200c0e381f91581 0xd045828c31157e))) (q (q (w 0x17a14ac29506ea 0xa5402fc33f0682 0xafc00682cb0006 0x2a4c0608bbc852b) (w 0x137415789a70a26 0x104434889050e6e 0x227439687290e4e 0x1574252818b13ca)) (q (w 0x217c02c84730732 0x21644308857102e 0x6c442e87a110a6 0x17ac2fa85f7052a) (w 0x30601c800d06e6 0xb4c2c3419d833a 0x218c5be872d042e 0x17dc31184410ae6))))) (q (q (q (q (w 0x12940c5810d10ca 0x12400084730732 0x2174430885710be 0xe4060819d131a) (w 0x262a01cc00d022a 0xdac01c80a90002 0x11dc21585be8073 0x4364d483b68183)) (q (w 0x67623b80c18182 0x114c2e280d90715 0xabe25b8957052b 0xafe2738b8b0785) (w 0x2edc4a180ef0101 0xdac0ce8abf12ba 0x10ac23b8341067e 0x71c15780c08103))) (q (q (w 0x1c0c04084f50ff2 0x192c1b584770856 0xcac1b083410072 0x2062e28c168073) (w 0x3061028035115d 0x6762008403057d 0xabe06c80eb0ee1 0x56a01cc33b0071)) (q (w 0xa5422a437381d6 0xdd61048c0a852b 0x45a182c30510c9 0x12442e829d067e) (w 0xd04283866f060a 0x1241a08304853b 0xcfc1b68842860b 0xcec14e437790ba)))) (q (q (q (w 0x218a14ec039160a 0xc0d84117822e 0x2e3424e43818616 0xe1e4058a7b12ba) (w 0x1a444e543b390be 0x110402d872d017a 0x26240fe83930eca 0x13e42d381c7122e)) (q (w 0x215c53684f50ff2 0x62c19f8b1b022e 0x15b41d984a508e2 0xb4c1c083050682) (w 0x188c2fb86190a0e 0x3458283770002 0x218a02dc29d0072 0xb4c31382ff0006))) (q (q (w 0x431185710442 0x7d46184001960a 0xe402d800110ba 0xe05480068003) (w 0x192c1b5829d0002 0xdbc25a8a868003 0x5d2003c63f0c82 0x12dc2b481c700ce)) (q (w 0x13d400387f9131e 0xcfc1a08b1b0f46 0x2c1400084810072 0x190430a40078676) (w 0x19e23b800080b7 0x45e21587030579 0x19c325836b021a 0x600380010072)))))) (q (q (q (q (q (w 0x1e07780db0ee1 0x45c01cca01076d 0x4362a681de80cf 0x45e00d81e71095) (w 0x14920efc1c70ec5 0xfdc017429d9712 0xaf619f8834805f 0x20a217fc62b15d1)) (q (w 0x6dc39e4305874e 0x29ec4ae82ed0062 0xb3431e881305f6 0xb044df872e86ef) (w 0xe040dc895c8703 0xb341a4831b067e 0x3a417c8af28703 0xb3452682c115ee))) (q (q (w 0x3ca17cc3490702 0x257457b81f90166 0x10dc08a82f90fee 0xd2418e833f0682) (w 0x3a44cb42f9859a 0xd041bb82f88703 0xbe658283490002 0x9c1fe825b0155)) (q (w 0x12e421181750066 0x142c2b48a870eca 0x29040e3806f0582 0x18f4169898f10b6) (w 0x2df427a88550ff2 0x6c20bac7a30682 0x57c0d941b1846a 0x7bc07f89c48367)))) (q (q (q (w 0x13453640ff919e 0x49c05e804b01fe 0x290454381630366 0x4e452687650276) (w 0x1e8c4c7809100de 0xd24169831d026e 0x2662026c4f506c2 0x2b5443581010b1a)) (q (w 0x12944818a3113b2 0x3fa0b1c4710c32 0x215a030c06f00c2 0x2f40308a6d13ce) (w 0x1341aa827d02c6 0x1cd439c86910d42 0x1e8442c80010e7e 0x1d94238818b10a6))) (q (q (w 0x2a1c1f18139149a 0x244049813b1482 0x4dc3d184f5131e 0xd841a482d3063a) (w 0x6bc17c83410ff2 0x298442f84a50316 0xcac17c866b0cd2 0x13617c81150362)) (q (w 0x233c2d483f1103d 0xcec026407180e2 0x3fe08a81b0809b 0x1340b1c63d16f9) (w 0xdac17c8ab905f2 0x524030404d8002 0xb2c5dc406180e2 0x6be27783c080e3))))) (q (q (q (q (w 0x2bdc0dc80e915e5 0xd9c18d82c112ba 0x6c61658bb90c7a 0x22fc47581db13b5) (w 0x23fc47541b9908a 0x19242fd87b883b7 0x2c40d880f284b7 0x2bdc1b089470062)) (q (w 0x10dc08a832b12ba 0x1840a88a6c8363 0xc7442f8a870eca 0x5d452082c10a16) (w 0xb4c1b3885b056a 0x1e8c43287f9038e 0x13d4334804d0676 0x2df431e830f0682))) (q (q (w 0x1e9428a404d8362 0x564050815480c3 0x160b280048143 0x71c1c08a7b0e79) (w 0x4166833f109a 0x35c39e4151809a 0xd04409416581d2 0x4026815102eb)) (q (w 0x544195887e82a3 0x1345578001009a 0x7745ec404d8002 0x12ec259898682a3) (w 0x210c28184f48363 0x24aa15ac33f009a 0xcf442142f98a96 0xcae15a804d1012)))) (q (q (q (w 0xcdc1658995146d 0x1c0c32e8663138e 0xedc23b842b16ea 0xcae15a832b004a) (w 0xcac3fa833d1029 0x164447142b5856a 0x21740f68c308657 0xad41b5898b009a)) (q (w 0x2b7a19bc04d104e 0x287c22a43558b4a 0x92c131437788ae 0xde03980370f8a) (w 0x2ea1c0c4b31325 0x290428240bb85b6 0x11dc2158b391082 0xd9c4e382d313d6))) (q (q (w 0xcde5828337056a 0x290414a84bb0da9 0x29b21d3c2d3038e 0xd9c19b82b504ee) (w 0x57c2654277960a 0x6dc0dd82fa82bf 0x20dc19988688377 0x36405d42b5857a)) (q (w 0xa405488508177 0xd2426287b2857b 0x2a5c56d82090762 0x24443c18c0b13e6) (w 0x3b41a387fc866f 0xef623b87788767 0xecc41b43bf8726 0xc406d876d03ce)))))))) (q (q (q (q (q (q (w 0xf3630187b88767 0x18d21e7c6df10a1 0x80410283cf038e 0x1db2100c3b30062) (w 0x1b7c40080d903d2 0x8041d988510062 0x1db406c86de8403 0xecc428803103c2)) (q (w 0x8041d988511876 0x80624d83be83c3 0x59e32a81670ca5 0x4474804d0fe5) (w 0xf962b8869e87af 0x71c05d80eb0ed9 0x237c1238a1687cf 0x92c154826887ef))) (q (q (w 0x18642ce83ba87fb 0x103e28588b28777 0x1cc1ad86c10cc2 0x10460e3807500de) (w 0x1852209c1c70fad 0x1ab440444158c7e 0x106e23f81308833 0x8ac00285f515f9)) (q (w 0x1cd43c38ac30242 0x157402c86b10d92 0x22340c188850446 0x224c2b3866f0c4e) (w 0x24432480930b22 0xd8c52f82090c56 0x102c44a834906ca 0x2b405889471342)))) (q (q (q (w 0x7b4079888f1036 0xc40e481fb03ce 0xd1c17682eb106e 0x1eac4438115018a) (w 0x12bc30c84370286 0x1619a8869059a 0xbb41758967154d 0x1b643fe4093859a)) (q (w 0x2b641b8347056a 0x1ff42e481f9120d 0x259c0498869066a 0xa5c4ac4093815a) (w 0x27ec32440ad8542 0x25741d98af68243 0x88e04982bc83db 0x1db215acc3b10a1))) (q (q (w 0x221215eca7b171a 0x1294238888f0776 0x724074888b057a 0x1ff44ae8af703da) (w 0x1b9c41b82b5068e 0x88c3ee8c050c56 0xad661188930cd2 0x904393877b0009)) (q (w 0x222c447888508e2 0x2acc0f6836d0ffa 0x1631a82230fba 0x168c13482bb10b5) (w 0x1eac54287850c7e 0x90425d89548483 0x2ec3b680730702 0xc36f83e7038e))))) (q (q (q (q (w 0x88c31a800510a2 0x1b9c60282b50cd2 0xc72001cc231126 0x315425140058166) (w 0x2ee05484f10aa2 0x2aea064c0c914dd 0x62409342238596 0x1cac221424180aa)) (q (w 0x12bc324877f018a 0x16ac2d28a84856b 0xaf608589468577 0x11fc4e086131275) (w 0xe2c1c7845286c7 0xf8400c800f002e 0x5e5f68bee801f 0x118c4da84cf0051))) (q (q (w 0x1db200cc0a90862 0x56c0aa80730272 0x19045424365838e 0x71c3c683648703) (w 0x25c21b2c6351002 0x55a1f0c6410c7e 0x1cc1b943e787ee 0x7e40f3876286e7)) (q (w 0x239402687ee8817 0x212220fc0ed01be 0xcf417589670816 0x14c40f18762867b) (w 0x23ec00088908843 0x224402488f88847 0x19ac339866f11f6 0xb8c198887a8867)))) (q (q (q (w 0x197c47d80011122 0x6dc0de842b0c2a 0x102c3b188490376 0xc44f78943101e) (w 0x6f616582eb05da 0x2c44c8833510f5 0xbac176803101e6 0xcc60a181bd0596)) (q (w 0x259c210810b0445 0xcc616582eb0662 0x246423885911679 0x8845c687ef11e6) (w 0x203c0be8b49061a 0x19c4610862b0662 0x6f447282cb05da 0x23ec21988ed06d6))) (q (q (w 0x5f60de88e50cda 0x134407833d0fdd 0x23940be8891083e 0x5f616582ed037a) (w 0xbca0dec4a713f1 0x464461430d81de 0x120c47d87ef0663 0x22b43e38c210cda)) (q (w 0x26219ec36b11aa 0x26617982eb0c22 0x102e317849f0c91 0x3e220fc60b0635) (w 0x10861b580f982fa 0x9a2219c42b13e1 0x237c1fb82470296 0x1d8c1f082c0886b)))))) (q (q (q (q (w 0x1bc039807506b6 0xf8617e81548583 0x71c0aa8373030d 0x25c403983fc830f) (w 0xbf425d84b30ec6 0x307a1fec1c70f92 0x3640ef44218842 0xcc1de443981d6)) (q (w 0x5f41a288628877 0x15d221ec439101e 0x160c23b892b06de 0x1d8a1b7c357138e) (w 0x2644058836f0876 0x2124210833f1122 0x8d4416436f887a 0x218c021830911f6))) (q (q (w 0x1fbc21088f902fa 0x13f416a8614846b 0x5f4197886285ab 0x29c21b7c36f10f6) (w 0x20b2044c1cb0112 0x30c0108089049e 0x1c2439384431296 0x218c45687c70d0e)) (q (w 0x2f421088f902fa 0x1344488471046a 0x254a010c8c30fde 0x2824436882d052e) (w 0x1bec2c4858d069e 0x23cc3a886491686 0x4643bd87370ec2 0x21ec42488c30042)))) (q (q (q (w 0x18ac252832f0686 0x11c4448866d11f6 0x1f1c3f780f5009a 0x23e443188d5115a) (w 0xdbc55088e50842 0x3740ef408982fa 0x21ec424880f01a2 0x218c1978343068a)) (q (w 0xfda044c08902fa 0x54456c40f58292 0x17ba0e5c68b12b2 0x234c1bf41df83de) (w 0x67c0aa835b026e 0x203c43d88490342 0x1f241a2832f0686 0x26f20cfc17d10c6))) (q (q (w 0x232c14281050342 0xb8c4c8835705a6 0x2240cf80f8820b 0x224402686b6833f) (w 0x8d60cf87ef0112 0x28c06087b7083d 0x1d8c13181fd03de 0xdf446f8c4b048e)) (w 0x1f240c3841106f6 0x60c1c702fa 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1040449),(1,12885819456),(2,9224227823600259997843),(3,8265100711259184210016),(6,8523358232),(7,8634067138275356352716),(11,7969750132551123648656),(12,8080646790668832940085),(13,1080952980809744496),(14,8744788135111843749940),(16,69955288695427068335393742256213819477),(17,15235195028),(18,1892521),(20,1144037463540572278),(23,14228693133),(27,39881160489835827805021905232883417221),(28,15369699527),(33,6641399885817031630873),(36,69826572361793),(38,5704785945),(39,127008962404521),(45,1017933926403367090),(46,9740205152083120300036),(47,125356473090113),(48,940942028534965781961638641700),(51,1144040214467641557),(52,92368641532036),(53,92369178402948),(54,340316931007193313763440874919893052563589),(56,1482887),(59,102815679955088),(60,6004321182859828947089392855752712),(64,66498890031626628634001542),(68,1035948870574325857),(71,13245248690314841595977),(72,95668115996806),(73,105565264224320),(75,13577312604388730216457),(76,1044961021859897508),(77,842272647731642501),(78,70126147164367627889254564),(80,990878240020267153),(81,887299847174111366),(83,15302557813),(84,974901),(86,18777495598732707710884511605890203654),(92,14020074998953056968796),(93,33249445000048515221987369),(96,4665498966839590944788527461859430),(97,12544200349672429494291),(100,102762089264516543759458309),(106,990910679572750483),(114,15503892633),(120,6641530511650326749316),(122,58337570657900681810321542),(123,288591186260611489379531695316354353766545),(124,15436611686),(125,2393604140929220610521119094079558),(127,1148516865388519449),(128,152834129715218),(129,972864941223780499),(130,69520355913321878782156934),(131,32522202723372912587570705575464587538249952731142),(134,2576168112096365996058672108175422),(135,31058091864822055346328412373163492962974998667270),(139,72542227641406645064302636),(140,172882219810333074156350774793441548378118),(142,869290396399902854),(143,125732122414912887427727368),(144,302092432419366761135877095492),(149,53198971810228306418278551),(150,954862632442535980),(151,8412688192243150135444),(154,815242252061605928),(159,8080516166485946712196),(162,12986944725439259844629),(163,14295810201),(168,119989614136321549866778630),(174,8707894651363544899717),(175,84628054283738580041015304),(176,14093884496544901898271),(177,140204578340929),(178,9371761230047985442942),(179,14093884496544902529055),(184,75565907348601459046580370),(186,139648446742593),(190,15436521574),(192,54709981492775205646696476),(194,129207918698628),(198,38387674926352966432956457),(200,128657491853384),(201,1947304459941199242945950717706246),(202,6899798442230055862412),(206,257520848090868997996717277192),(207,1035948870842761313),(215,17281748978009432141264988485082857480),(216,8634085154322931490912),(217,84628054283738580041015316),(218,89464347826477860678557704),(220,7221102387264100891677303291682869),(221,12752036003),(222,106389051190801168848887833),(223,13208400238713586335751),(225,124807321895075),(226,8707894651364685750405),(227,102815948365981),(229,2182360462021285181177261205356364414169880253057491664902),(230,12147236888),(232,1026915284315185189),(234,119988322805682997972582406),(236,1711434935388774477),(237,68917036616036404498440217),(239,6899870508621260488837),(240,959372284820365376),(242,129757741392035),(246,117110874742848),(251,99516003393560),(256,14294949957),(259,120409476784285),(262,8043699253277296402579),(263,15302434957),(264,1878068122608304220),(265,1040434329870999715),(268,959366238043398301),(271,1035923583082487970),(273,1035927431373168790),(274,779215655408902277),(275,263409273004556988532299159350387844598478189591920646),(276,732894659137843769623208861734),(280,10201079832),(282,1035948873460007009),(284,1031441426414936227),(287,314470926191660845255333904446),(288,693275741697894359234678800401),(290,8264983616569360810080),(294,129205166956698),(295,106115422822557),(301,7708197097758624171284879357845540),(304,137451705688234),(311,12544339963460102823956),(312,128108607373352),(315,140192094945305),(316,1482773),(317,29319587324378006717407249),(319,72845344576067833320013958),(321,8855180338389543174256),(322,126455314186407),(324,1040457421158719657),(325,76775645036654204836135110),(327,127007888580761),(330,66498890031626627358892166),(334,8707908163813708038348),(338,8412688192241204084884),(340,58337570675921678262050950),(341,118760544608351),(342,7121240442505805373574),(343,8265100700813488201824),(346,302092432419294694743732363289),(349,8744788135112649056320),(350,17114292377),(351,2109610787560398836092710112460808),(352,4665432110218713724396857040355430),(353,1360019),(354,103065464543666207076425796),(355,34155881083312061513179161),(356,13134590744420476813348),(362,137454323122339),(363,118759269539972),(367,8855252395984117997680),(368,127006345076886),(369,12953542822),(370,841834289289466077568756686868),(380,1745001),(382,8154420250116200046739),(383,210015244697679),(386,1008905832870182952),(387,7859042644861767557144),(390,117110136406149),(392,1573043),(396,104466155389082),(399,99516809453652),(401,9224358429639325401245),(402,628940037776913478527738871934),(403,990910679572062229),(405,1026937270857211988),(408,313080881353861327435395990250164936974342),(411,124829560440674535284203621),(412,65289041676625739242455173),(414,569518010156171246296548253788),(421,869299193633939616),(422,302090014161813569120965525529),(423,3925104037161382567477916260405842635789639686),(424,959365686944907316),(426,1058473471150235812),(429,869299743993495686),(430,14295441511),(432,1523770),(433,13288915097),(434,66498004349191171386900533),(438,125906632220845),(440,619040448021282386037536604338),(441,8117526754271327133829),(442,13208620927740382339173),(443,70730610029136197289484436),(448,9261319479478072074304),(451,1031447472117645340),(453,887298196832829572),(454,109412279795844),(455,950348591616016516),(456,1022406185653944452),(462,2150185509078721673959301611405318),(464,207996898847158477818741964804),(465,1053968221517553861),(467,5071137255392937273042275956662406),(469,986392784549421203),(470,125358017388676),(471,15369412777),(473,7859177766045600620608),(474,21878325319),(475,1884359),(476,1144042962843959422),(477,302087898357175329525957238820),(478,14765695172),(479,14765695045),(486,881448370989410184921117696036),(487,105565197140032),(488,923326993851793540),(491,139652205051969),(492,302092432419335227141318189076),(493,986377388634980484),(494,1058434982672908420),(496,527418980400933092786827329683),(498,1062975419295572137),(499,544751954856225219438200324230),(502,14899937427),(507,58337570657900681810362502),(509,61963942288379895728021637),(510,4787218185680876210959211102969958),(511,38387564223370525770686537),(516,118754101493800),(517,1711431637323751515),(518,1031441424804159622),(519,61662227405365096003903635),(520,4462657533597673723163984492863622),(521,6899816456628497383448),(522,1058470171340398770),(524,7822234727855845703708),(525,87971199107208),(527,950363987530629290),(528,16175120486),(529,139653413339238),(537,120960574496916),(538,584366036113370907830417334406),(540,69521093783084826425991270),(552,8818584123553336336530),(558,15369674921),(565,122059885166615),(572,886403455877045606638934573094),(583,995415926924337330),(607,123160135106716),(616,1144037465621479582),(618,21103969179245190470663658953958465625),(621,7727912532637671866965966688362585),(622,84628386370172851560062996),(629,8523427179288354554002),(634,12081004609),(641,14295670941),(642,1053968771944571042),(645,986392784549593245),(651,13134568226422339960868),(652,729669461565677652),(654,36876406917320992650338345),(656,15369314457),(659,8560320698771720806533),(663,15973802153),(665,886400735498763035597200678959),(668,123158255353952),(675,111225861386506744732852297),(679,13134568225872584286281),(704,14899789971),(705,1126026363432034472),(713,15637995687),(719,12550791337),(720,12886376507),(727,131957302001836),(729,11363649242107258019859),(733,13577312601638340780073),(738,990910679573217413),(739,1053962173263855674),(742,1130535463905878190),(747,2576145827663652890332513010057222),(754,12953370682),(760,71333670855769177309012108),(764,123151275696153),(770,3726625148993387438105),(774,193137991266184144307630505990),(794,1573050),(813,6899875013320668119180),(828,14352044320389790793794),(829,14499438098204019703812),(831,415961757322706005379592093700),(832,14794766178158820032578),(833,129659803073003585993244677),(836,3481897),(840,3547417),(841,9777152703221035737092),(844,3481929),(845,14462598659850004201478),(846,3481959),(848,3481969),(850,3219733),(857,84931208228988104170799129),(860,3449113),(862,99517748977817),(864,66498779121444518171295876),(869,3449129),(870,534854480056560543610554261638),(872,3547433),(876,102816485187737),(878,2150158270771006118228631549427716),(879,12886179893),(880,8456503360),(881,3547445),(882,869292596295499910),(883,7516979264),(891,3547457),(892,108313908920452),(893,106389641527148872808988745),(894,14499618272979467206722),(896,3252551),(900,3449161),(901,3514697),(902,459406197741830160),(905,302091525466693582788835819593),(906,14610298737421724516418),(908,89070240825416),(915,3449173),(917,3514709),(919,774708206148550700),(920,756693807639068712),(925,3514721),(926,1144003375592931454),(929,3416421),(930,3449189),(934,3023207),(936,1711434936194080845),(937,1026909785281298532),(939,729668911339962396),(940,386269332112014665571836854288),(945,1035916984536039526),(946,810737003167514676),(950,864780198695960640),(951,729666712316706840),(952,1008895386771816544),(953,954852191243370580),(955,302092432419335232089792118864),(956,120960776315076),(961,3383679),(969,13134590743870720876585),(971,106115422789795),(973,97867340628112),(979,1523765),(982,1053962173800874068),(983,8154447271713762754692),(984,8412471988114417819676),(986,126456722931765),(987,990909029164671124),(988,881448370989410184924271812644),(990,12953542803),(992,1130522268021661844),(998,1032469801304868079467978063892),(1011,5071184301950133404958437338546240),(1024,12886310965),(1027,103065206019002957306298388),(1036,139649520484405),(1042,12953542809),(1053,252559716987517331320455872516),(1056,140202900865211),(1077,15385070996816963215380),(1078,2576128492272046993798200480104454),(1082,116560715481141),(1089,75564763609927145485369478),(1100,1067470223769706644),(1101,105015240040582),(1102,19275915537287626663686616996913905672),(1105,986391134744920196),(1109,71333744660765917970653324),(1114,9261296970277437530260),(1117,106115691053190),(1125,7121285480700699680902),(1129,869292046472691846),(1133,8523265054648699060358),(1135,869290396399935622),(1152,3416373),(1153,3416405),(1156,7121298993149788790918),(1157,314473646385435442063478226985),(1158,1053968771944571045),(1159,140200283259030),(1160,3383655),(1161,1067479020399337635),(1162,3416445),(1165,1080992018975752295),(1169,869292046204256390),(1170,102816485245076),(1171,122060287942854),(1172,1126024166355148978),(1173,1900757),(1174,137454121820338),(1175,9372026980363983814854),(1176,1071983720276500646),(1178,96717644530288697490612249),(1181,118761350283417),(1182,8449599694789078581381),(1183,12752142489),(1185,14295670931),(1190,118761551610006),(1191,2892117),(1192,15571001497),(1193,111225344864155832655675433),(1194,14765695124),(1196,2150158270771006118235229424582662),(1197,12986944725439595806752),(1198,1482916),(1200,2576168112700718175857000131002448),(1201,287236244995291529240704819241),(1202,8486533703786325909568),(1203,12147957907),(1204,990912329042010260),(1205,12148048035),(1206,12148088995),(1208,1053968771273293926),(1211,106114617516182),(1213,1607852144966074460),(1214,8080529691030267969690),(1215,33615953909756450349054972688480033772165342150662),(1217,34897455101275552323147618288940118525485949198342),(1219,1053965472738410592),(1220,1062977070912282820),(1221,116561118134325),(1224,12953542806),(1226,75565722854139123649912966),(1231,139653010686065),(1232,12752216214),(1233,111225861386506744800010320),(1237,725165861937872960),(1238,19948530537359028045004804),(1240,864783497632882741),(1244,12483526709),(1245,12550840484),(1246,57430876315712655801376914),(1248,11946737817),(1249,15637995689),(1250,8707786537483153735837),(1251,12752068771),(1252,14497145001),(1253,693272114366956623696335413268),(1254,841868446055898496036552482836),(1256,64079451742694310860136532),(1258,14093884496544902397999),(1259,1900697),(1261,107598567396306945705582628),(1265,125356405981249),(1266,102763085447249917576388681),(1267,111225344864155832655814697),(1269,127006345150633),(1270,7969714102104837202053),(1271,117110136520861),(1274,12544222867670566469652),(1275,106389641527147772021833753),(1278,1582186420220897410657437207363590),(1279,157909795787513668235255293011930066239556),(1280,15504023768),(1281,34155881083312061513310249),(1282,12544222867670566584340),(1283,75566313316601913243377842),(1284,71335072835338727463297176),(1285,17114382489),(1287,812120101421584147896101642248),(1288,118761551593620),(1289,139650862661685),(1292,1720444884563509310),(1294,21103786607843360405955800021114101766),(1296,837765198806908986),(1297,111225344855152483302449200),(1298,131956697047085),(1299,1053967671761666148),(1300,17113677920),(1301,121510733480134),(1302,14094388937636923261046),(1303,104465551450281),(1304,102762974726248130400165907),(1305,463042169349179571497212215443),(1306,1067476271821963476),(1311,1058450378587521197),(1312,129205368479917),(1314,122060287819929),(1315,12752142495),(1316,1022603762192187832230591914085),(1317,12550840468),(1319,812120101421584147896101838865),(1320,812119194395164532798566768648),(1323,108203214782563847118823462),(1325,12148121763),(1329,8412706208291128754380),(1332,1026913081601368137),(1333,1040457422232387716),(1336,99136086609449551411879961),(1337,59157542307093501510929596645017591828),(1338,7822234731705210650708),(1339,8264871014483444801632),(1341,12147990675),(1344,107598567364772951415431204),(1345,99437395542479395497345032),(1346,1053962173263904832),(1348,446467747433240150682305337293235474907152),(1349,732894658104826098746225098777),(1351,8855247895676850700337),(1354,3023177),(1355,14093884496544566927422),(1357,70619943367099216258004313766825107504),(1359,99517413400709),(1362,125906229543085),(1365,129757876101284),(1366,107598382910851808959569961),(1370,9371954915622247874758),(1371,864746659497156672),(1374,126034796825896133218549796),(1378,125906229297285),(1379,2271892346101135253292025345753104),(1382,10330573028832560971783),(1383,119309897302080),(1385,111225861386506195044180016),(1386,102762974748767778006278164),(1387,84630378686081858195890196),(1388,107598678099292685909925924),(1389,14093884496544566927454),(1390,111225344855148633400934441),(1394,99517413433477),(1395,14093884494345543311407),(1398,58032165966646245971009561),(1399,1080963427982352496),(1400,1585320401054588960),(1403,1482900),(1407,8264956587270854148140),(1410,1523777),(1411,107598678076773038303813667),(1412,1080992568060772464),(1415,732891939054749633958316810245),(1417,564532698138107373520033136656),(1418,1657386792527921231),(1420,1585320401323098191),(1421,125906228445212),(1422,14020074998953056895053),(1424,8264956585624875040796),(1426,115457101795695841719967806),(1428,107598678076774687773073476),(1429,693273020434028447872634224648),(1433,8707732492637753811089),(1435,36876222431862008754413588),(1436,15369699497),(1438,448171170443771055517668671573),(1441,12987016787981435609105),(1443,12148048020),(1446,106114415591468),(1449,1008905828776116252),(1452,14056927951404959334480),(1454,2892057),(1455,314473646385435442613838135344),(1457,2576168112700828914875934930878544),(1462,66498890031617281912709273),(1463,12148121769),(1464,102816485318825),(1465,93091014604860055328292869),(1466,14899912902),(1467,864790644794064940),(1470,12483723329),(1473,990910679572963476),(1474,8671001134076987064454),(1477,2892105),(1478,15369412771),(1479,14093884494345342271579),(1485,106691540900119108827791428),(1488,2352999702804366491168061698736196),(1492,14295670937),(1495,5903665253401217826949),(1496,106389641527148872540430368),(1503,3137817),(1507,106690950460167170545598472),(1518,972865491113812104),(1522,693275741144415467583859531796),(1523,15503917225),(1526,972865490711134341),(1535,116561185472596),(1536,116555749425216),(1539,11946737823),(1541,13208440776058035019814),(1543,115457101795695840645857311),(1544,1603343596663906340),(1554,105565129834560),(1557,99517144998021),(1559,954862637341638700),(1562,6567612909522596438064),(1564,12081004603),(1567,127005539770518),(1568,105563585773627),(1573,8117409651884117090444),(1575,8412688192243149996164),(1577,8412530538214551486492),(1579,1720444884563640414)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2460953 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xdf446f81fd0cb5 0x1f24625815b0ec6 0x1f241604187838e 0xcc447942c1838e) (w 0x129416081870663 0x21ec42480c111ca 0xd141978343101e 0x1f1c11a866d11f6)) (q (w 0x5f443188d5115a 0x23e40cf87ef0112 0x1cac13740898842 0x1dfc3a4825a8183) (w 0x67e1ab8260830f 0x235445687c70661 0x22424d842111f2 0xf942c1423591f6))) (q (q (w 0x2ac0fe806a84b7 0xdec1bc835b04da 0x148c3128ab480d7 0x1ac12d86090c16) (w 0xfcc1f783e5076e 0x45426987c907a6 0xcbc43d866d0582 0xd0c4248345101e)) (q (w 0x22407c817d10c6 0x228c019815c80d7 0x81c25e415d8c22 0xff4336823500d6) (w 0x21241a2880f09a6 0x218c197887b0686 0x1ae04480f902fa 0x18ac32480210ef5)))) (q (q (q (w 0x19b41fb88fb02a6 0x1f2421b8a350922 0x186c08a849b09a6 0x21241a2880f0582) (w 0x218c197887b0686 0x1ac2c480f902fa 0xcf450840218112 0x28c21c80890936)) (q (w 0x169415488f304c6 0x12cc17e89710afe 0x1ac1fc802111ca 0x21ec42481c70582) (w 0xd141978343101e 0x3e40be88630f92 0x1f2446540218112 0xcbc43d83431092))) (q (q (w 0x1ed41a2880f0342 0x843f7817d10c6 0x1ae2a586268043 0x23b4339866b0845) (w 0xc9c1e240218042 0x3e60bb80168113 0xc0c1ab80010ed9 0x2884169890f0fa2)) (q (w 0x4c00480450022 0x2340458083008e 0x1c419787a28013 0x31c5b940098012) (w 0x1c4c16284408023 0xe6430e846f094a 0x1162b380208027 0x82023c52d076d))))) (q (q (q (q (w 0x13fc010407189f2 0x22e29685048107 0x82046c52d1219 0x1514010417d8a82) (w 0x96e2a18020846b 0x87a130c5490041 0x15ac010421f8a5a 0xb162b180208583)) (q (w 0x8210bc2170041 0x86c01043038a02 0x87610e80208437 0x82193ca9b0041) (w 0x14b44b243319556 0xdbe46d8020867b 0x821dbca010041 0x94010428b8516))) (q (q (w 0xff65358020804b 0x82210c52f0041 0x84c010442388a2 0x10e627580208427) (w 0xa1221dcbe70041 0xa3c01042858a5a 0x9c61388020851f 0x82072c0e50041)) (q (w 0x262401042898512 0xb861708020887b 0x82027c04f0041 0x24bc010443f9262) (w 0x110e29685828883 0x82222c9eb0041 0x14b41114021987e 0x41629681048447)))) (q (q (q (w 0x4c2fe86010241 0x18642ac83990b22 0xa642ee4013894a 0xcbc42085c68243) (w 0xe441e883db07ba 0x24000873d071e 0x19ac26083bc888f 0xf441c583db0a06)) (q (w 0x1343b984470eca 0xe2e00480010e7a 0xa2e33886250515 0x586264816109c5) (w 0x24201ec03d1359 0x91c18b831500da 0x234c1fd826d0be2 0xfe40398137029a))) (q (q (w 0x239a036c00907de 0x45c4b543158656 0x45e07480d705be 0xb7e16b810b17d9) (w 0xc5e1fc848f1611 0xda195c8991611 0xd401585af11a6 0xde00480eb0752)) (q (w 0x2c242d6848f1279 0x2404843ef9132 0xd6e004835a8123 0x226a223c0091105) (w 0x2445d44498012 0x114600488ca8897 0xaa21e8c00907a1 0x243d742a98012)))))) (q (q (q (q (q (w 0xe3e004838e88bf 0xf6a1eec00907b9 0x241c843db8012 0x11f600488d28723) (w 0x4fa243c0091145 0x241b7413f8012 0x12260048b8486df 0x237a24cc0090df1)) (q (w 0x24372449d8012 0xab600482ac8947 0x248a253c0091211 0x2413f44ad8012) (w 0x12d6004899484ff 0x1b0208ec0090239 0x2436644c38012 0x20600480808997))) (q (q (w 0xe9a14ac0090529 0x2405143a78012 0x104600484108147 0xf9a1fbc00907ed) (w 0x2420643e78012 0x10d60048434881b 0x41207ac00901e9 0x240ae41058012)) (q (w 0xea41fa85ac8013 0xd5c18b83bc82bb 0x224c2bf815d05a6 0x138e23e8262899b) (w 0xfbe18d860b07dd 0x1edc44c84911611 0xc640ae83ef0c26 0x5040b7899082bb)))) (q (q (q (w 0xc640ae80eb0016 0x506266889306ae 0xf4c09e84e30b61 0x57401680310282) (w 0x133444983570632 0xb42be819e805b 0x6a016c893099a 0x67a09ec2d905b6)) (q (w 0xcaa0a0c57d0afe 0x2ce00d813f0166 0x190458483f50779 0x2cc1ab8317063a) (w 0x4f40a08015085e 0x20440e3884a8167 0xef209ec3450686 0x67a09fc3f507f2))) (q (q (w 0x2c242d886410492 0x504059801b027e 0x5c2016c893005a 0x5600a8249038e) (w 0x21f2016c02d10f9 0x283a059c32f027a 0x2e2c538413d80aa 0xac40dc413f93ee)) (q (w 0xc14160885f0486 0x12e02580591052 0xbcc17582cf1641 0x12c1da83c08283) (w 0x41c37f87290d32 0x2ca40e486010dfa 0x15642a789db0a26 0xe643df88a5119a))))) (q (q (q (q (w 0x12bc40584a103b2 0x17e430b85910c92 0x2d342da81208097 0xc0c0db81e704c2) (w 0x2bdc3a287611642 0x4860a0880b060a 0xec4090818d16a5 0x1564182805914a2)) (q (w 0x1d24385880b0bf2 0xcbc12783608243 0x48442f81db0283 0x16441cc82b51016) (w 0x41a090c5f90c56 0x1dec38987270942 0x484289804b0c02 0x2294466862b0bf2))) (q (q (w 0xe642ac85910f7e 0x41e51682fa8097 0x2dd2090c4cb074d 0xb64122415d808e) (w 0x95412985dc82df 0x6e61ad831c82e3 0x2a020ecc0650261 0x88413b424583a6)) (q (w 0x13f4003845684a7 0xb2c32e8615140e 0x10ac0238b75099e 0xb3c168877084ab) (w 0x19c12a83b6859f 0x412988f080cf 0x19e23b806684ab 0x5216dc00111e1)))) (q (q (q (w 0xa92182c3031252 0x1e23b8067000e 0xb2c1a389ef1015 0xb2c52d800680cf) (w 0x189a003c067108a 0x19b444640679236 0xa9600388e1009a 0x22fc338804b11dd)) (q (w 0x2384026888d0c32 0xa9400388f10a0e 0x12c1d788ea8097 0x2c43b842a59052) (w 0x2bdc4ae82230062 0x23ac5c682a50442 0xe1c47542238096 0xb8c32143178096))) (q (q (w 0x16c411583d30412 0x22fc2be80590abe 0x18541c986c9087a 0xbb405b82b510d6) (w 0xb3c3b885990532 0x7240ff81fb15fe 0xb1437382a50c32 0xedc236867100e2)) (q (w 0x88c370862b0cda 0x23ac026888d171a 0xc5c06284af0096 0x1e4ae800711c2) (w 0xb6a025c47f076d 0x2bda111c6e71452 0x8ae00387eb01c6 0x296c40583471089))))))) (q (q (q (q (q (q (w 0x8ac16787710d7a 0x1e00387eb12ce 0xf9a115c0471275 0xaa423e8259026e) (w 0x29dc15780f6854b 0x6940ad83e71642 0x202c1ad806f038e 0xad61a1884481ef)) (q (w 0x282a15ec2bd10ed 0xdba01cc47f0072 0x1c42f41ab8356 0x1faa15ac2b5059f) (w 0x270c50542db93ae 0x1fac00688f105b6 0x111c0aa400d84aa 0x1dc409c82fd0142))) (q (q (w 0x28615a81c702de 0xf8212ac32f059d 0x77c3b842db8272 0x12741fb81390296) (w 0xdfa0efc2b5038e 0x95443b81df06ae 0xad4006888d0562 0x77e1a2880a801b)) (q (w 0x217a006c2cf001a 0x25da18bc007068a 0x4ae08e82150256 0xa9e15982a70121) (w 0x88a159c2c11255 0xd6c207432b8ba6 0x71c039806f0ee2 0x1cc0b7836f856a)))) (q (q (q (w 0xe1e15a826d138a 0xdbe15a807506dd 0xdfc4d581db0fd5 0x28d44c382a50b56) (w 0x217c0068a3f0a16 0x223415a8357000e 0x238419588ef0092 0x21dc169825510ee)) (q (w 0x1c42f81df04aa 0xe9e14282e283bf 0x12444682a9001a 0x21dc470832b11de) (w 0xc5c40582b504aa 0xef419881da877b 0x9640a98a770fd6 0x11f4154837d026e))) (q (q (w 0x1c42f800d070e 0xad440581c703be 0x23bc024888d062e 0x95443b88e10656) (w 0x95e12b82a883b7 0xe1e12b843506fd 0xc5c405835703b6 0xad4024888d03be)) (q (w 0x21dc19588ef11c2 0x11f432d404984aa 0x14e20edc197093a 0x95415e41df8092) (w 0x1343f5804911e2 0x1260ef888d11c2 0x1e003833b10bd 0x56c05081fd03b5))))) (q (q (q (q (w 0x71c1578411116a 0x24aa050c049056a 0xaa413241df858a 0xbf412585a50912) (w 0x12415a80a10362 0x92c31f819e8143 0x223402481b104ab 0x21dc1a2880b000e)) (q (w 0x11620d8c2b5065e 0xdc12387b7083e 0xdcc0cb849d086a 0x76c16d4037854a) (w 0x5bc102877106de 0x6c415280f7006e 0x21dc0e382af0142 0xb741a2832f1016))) (q (q (w 0x174c024800d056a 0x26a003c007111a 0x1c167400d81de 0x6cc60740078446) (w 0x26e4cf80028093 0x1d143c187611305 0xa52050c5b90e82 0x26a07bc1c70996)) (q (w 0x4443409b8676 0x19ac339816f91ba 0x237431589608363 0x100405484a50cda) (w 0x1c23a8405080e 0x164427880fa8447 0x15cc2b888d911a2 0x101c20184010a96)))) (q (q (q (w 0xad649588c8855f 0x22e405482af0446 0xaf633688dc8447 0xf0c382878318ae) (w 0x22e423a855700b2 0x100405482231046 0x1f9420284070806 0xafa111c1b1000e)) (q (w 0x100423a855700b2 0x9dc45c84050806 0x88c443809b0316 0x88e3f281b1000e) (w 0x9de336833b110d 0x824171832f10e1 0xbfc3c5869d0a6e 0x155c20384030152))) (q (q (w 0x237400088871172 0x19a404d427784ee 0x3ea04dc66f0ce2 0x26c46c85910a9a) (w 0x100c20080a909e2 0x1484468409b880e 0x9dc411809b01f7 0x19cc003409b8446)) (q (w 0x236400988b88447 0x23240d880070cd2 0x2e213bc09b051e 0x19c43c388d9122a) (w 0x2374014862b05fe 0x6c400384a504ee 0xa3c464861b0152 0xbfa014c0fb0136)))))) (q (q (q (q (q (w 0x19b439988dd0f06 0x13425288871632 0x221a05cc1b1000e 0x3ee0c588dd0cda) (w 0x232405cc4710171 0x9de0d880070566 0x1f92147c47b000d 0x26c054802904ee)) (q (w 0x10043158b628053 0x156c15e8405080e 0x221c02588d10b22 0x208c04d80a90676) (w 0x19c444342778052 0x236433488dd0002 0x2e4003427784ee 0x1f9415a80b98362))) (q (q (w 0x2c5215ac0a904ee 0x23442c88a71152a 0x11416288d91172 0x6c400382b50a96) (w 0xa4411809b0806 0x2bc2014c2770fca 0x1e0c39b8c5701f6 0x101420387050e12)) (q (w 0x1a022c1b1000e 0x6a4003409b8cd6 0x6a6240800681f7 0x1a0d8c485000d) (w 0x69c00342778cde 0x68e0d18006834f 0x1a15ac4b7000d 0x13b400342bd8972)))) (q (q (q (w 0xb3e2588006857f 0x1a0ccc199000d 0x134c25f4007835a 0xb6e26984d0835b) (w 0x130217ec4d30979 0x134c33a431789a6 0x90623a82408657 0xb0209ec4750279)) (q (w 0x19b414542af855e 0x61e2c881868517 0x114a1b7c42b14c5 0x5ba1dec48b0926) (w 0x221a0b7c2230136 0x140c33687590682 0x1f403d862311ba 0xf2c1e483c700fe))) (q (q (w 0x6721f0c02910b2 0x27bc2a587590306 0x1ec20282cb0c4e 0xf241e3807f00fa) (w 0x2ea43f284750796 0x22e40b7802910b2 0x11dc21d882300b2 0x21645d487e507c2)) (q (w 0xf0a0cec8b90052 0x22e42018401008a 0x67445c805900d6 0xabc313404588ee) (w 0x6743f280451046 0x2e6c58c404588ee 0x115c2a5849b0726 0x11407389510866))))) (q (q (q (q (w 0x21640b784030802 0x11dc21588b90052 0x10340978b46808b 0x11423a87e501ce) (w 0x21640b7842b08ee 0x1f92022c8b90052 0x11446480b913ae 0x2f4011852280d7)) (q (w 0x281458985890726 0x17dc4f287771742 0x1cd4481806b0be6 0x5bc252846f1632) (w 0x1f403d84050802 0xf2c1e483c700fe 0x216402288c90c32 0x2812011c8b90052))) (q (q (w 0x2c6439a890304f2 0x11446484a508de 0x17dc45c802910b2 0x279c46c402982de) (w 0x23743368669110e 0x1ce43c186a105fe 0xabc58c88230e66 0xa40b784a508de)) (q (w 0x232420388b90046 0x13441b4023808a 0x296c3b740298fae 0x3a406b80df009a) (w 0xf62022c0df0052 0x296c3b6406b8c32 0x221203dc0d701d2 0x11403d407d8026)))) (q (q (q (w 0x2cf2022c0df0052 0x45c2c8807b8ab6 0x11458d88470ce2 0x37c3eb84710286) (w 0x2e610b843e80ff 0x87a06fc2170585 0x8c38a4117836e 0x50e011869a825f)) (q (w 0x1a020b7c0230df9 0x8c33c419d8046 0x9e60118958843f 0x4620c9c0230325) (w 0x8c1ce41198046 0xbfe01189fc855f 0x43a1cec0230c19 0x8c36e410f8046))) (q (q (w 0xf1e0118ac68787 0x72a056c0230159 0x1a4c02e40238046 0x72e165861480bb) (w 0x27421e4c49705b5 0x71c0aa815b0272 0x259c3b943cb8a32 0x69c04843d9953e)) (q (w 0x374068873c834f 0x112c51784a287c3 0x2a7c52d873c87df 0x3041a6440192ce) (w 0x186c0eb8591030e 0xc2423884a50196 0x17fc403826e8183 0x1294065861b069a)))))))) (q (q (q (q (q (q (q (w 0xeac1dc426f88e2 0x994039824b0e7a 0x9960e389c504da 0xd3625d84b30771) (w 0x164447b83a70661 0xac415482b911fa 0x1cf212bc58904ae 0xee40e3813900da)) (q (w 0xd5c1c3406d8276 0x231c3af8a228553 0x95c198886b0aaa 0xaf423880c111ee) (w 0xae447e82910936 0xd6c13282b11062 0x30447b42579666 0x190419182cf0012))) (q (q (w 0xf843f982570772 0x54c05e816510ce 0xae412c883111fa 0xd6c13283190562) (w 0x23a40e382a91666 0x2603683f7069a 0x241fc82070771 0xdc06088e88013)) (q (w 0x23f443388f71062 0x9fc0fc81fd03de 0xd640ed873d0772 0x1fcc09c813b048e) (w 0x3ec0b4849d0296 0x71c19281a107ee 0x2ac04840378012 0x9c136824707e2)))) (q (q (q (w 0x4dc39e803107f6 0x71c03a81570272 0x1cc24381b8804f 0x190409d83e700de) (w 0xdc07a80270772 0x2612a8009054a 0x40435386a5019d 0x2b1439e4027815e)) (q (w 0xde5c68a7b02ca 0x206443f80091025 0xb8a004c32f068a 0x514013406d842e) (w 0x13740938b0f02be 0x1a44368873b126a 0x15643b487670dee 0x11d402c829f082e))) (q (q (w 0x2d745d840278616 0x1605a80048157 0x1f6c3e98413060d 0x33e0e383ca815f) (w 0x204442582a510f9 0x3ee217838e81eb 0xb7a080c3e30741 0xab2093c12b08fe)) (q (w 0x2f72093c127046e 0x12b40cd812708fe 0x54e0198498828b 0x4ac17b86250261) (w 0x49c0a2823b0486 0x90a095c93f024f 0x112c1bc80650c4a 0x49c4e0412b8256))))) (q (q (q (q (w 0x42c0ec83ee828b 0x4ac0a28215023a 0x112c1804127824e 0x49e093823300ca) (w 0xf6c1e88317001d 0x47420d400f87ba 0x49e0858977024e 0x8aa095c00110cd)) (q (w 0x42c49f82e10c26 0xbd43cd414588fe 0x42c5f68339000e 0x4c20afc1b1028a) (w 0x2912003c065000e 0x2440bc8165808e 0x85410b800702d3 0x6c40af82d71382))) (q (q (w 0x85a003c1450216 0xb5c4e0821502d2 0x42c0988bed00ca 0xce416b4065828a) (w 0x57e0a2810b05ea 0x24ec2188a0b05b5 0x1940b680071392 0x270410b8165028a)) (q (w 0xb2c010400782be 0x1e23f80068043 0x1962e280f108a9 0xcbc1bf835706c1) (w 0x2134000883681e3 0x57e3348671028b 0x51604d82230289 0x13d20b2c0131079)))) (q (q (q (w 0xd1441941699752 0x38607087f701ce 0x10cc0bb8a2b05b5 0x120c0238927129a) (w 0x20dc32580e50446 0x20da070c0e10002 0x384426866d02d2 0xe442340e18fae)) (q (w 0x384421883d0026 0x57c1b5832b1096 0x59442541698fae 0x596070884302be) (w 0x11fc0b6c2ab12c1 0x20f4023846f082e 0x18ac25286230b72 0x12c41b866d109a))) (q (q (w 0x1f5c0b48165108e 0x57c42580e11086 0x3bc39740e1828a 0x9c51141659286) (w 0x5a6162843c804f 0x2ab456c840b055d 0x1d0c48a85b3160e 0x164430d855f1202)) (q (w 0xddc0a9837082f3 0xf7c24a83bd1456 0x25345ba811305b6 0x11c23b842b1256) (w 0x6e6336814503be 0x20cc40083450fee 0xe84301801083b3 0x5e43dc8517160e)))))) (q (q (q (q (q (w 0x16cc2ad861b0e86 0x87414884a68023 0x1d3c3648c0b0452 0x420edc20906ae) (w 0x211c0e881db1202 0x1e74254864703b2 0x93c40a82e3086e 0xd143fb8c3906c2)) (q (w 0x2004336884d0086 0x3840af884b1066 0x8440ed4011828a 0x746315861b0b22) (w 0x440e881b9108d 0xb8c42688150086 0xd8433687f7049e 0x20cc61c8801068a))) (q (q (w 0x57c425814501c2 0xcd42f288368023 0x5943fb81b70682 0xb2c1758af713de) (w 0x26441b040118022 0x6e619a80b102cb 0x2bdc01887f701e6 0x44421802905d6)) (q (w 0x74616580e1022a 0x74403f8a7b0269 0x51416582eb15ee 0xa4336884d0c56) (w 0x38408a80111086 0x1634056822e80ff 0x1cdc0b08ad50ea2 0x240c48a886b0d12)))) (q (q (q (w 0x1ac435a86b90f06 0x157c02c81250d5e 0x205410480fd107a 0x1fdc12782e31322) (w 0x2a4065834506c2 0x1fc4198c390086 0x1294336884d0c56 0x210c014861908e2)) (q (w 0x45441c879d0022 0x57c425814501c2 0xa604184148023 0x1fe1048a57042d) (w 0x386222837505f5 0x4d61f583e90789 0xbfa0a2c1c91399 0xf220afc5db04ea))) (q (q (w 0x6a422a417382e6 0x6660cc81a683a3 0x2e3a0d3c27d0a65 0xc343ab41d9898e) (w 0x1fe20c0c9430302 0x4c40141db865e 0x6020f7c80d1012 0x7bc0c0c22112da)) (q (w 0x420edc22303b6 0x74c1dd41ef96de 0x846315846f094a 0xd043fc812109e9) (w 0x2922090c04d10ba 0x215c2a3875d0856 0x4ac428421590ca 0x8a633886690257))))) (q (q (q (q (w 0x3e6042819b01f1 0x4ae111809b0255 0x1c072c91b01c9 0x2194095801310ba) (w 0x218442b86270452 0x205c54780268337 0xdac0c5832b04a6 0x219400985910ab2)) (q (w 0xe4c0d740278452 0x11943bc83b101fa 0x131426c842b16ea 0x6be24d885708ea) (w 0x1a44384808917c9 0x105c5d8873f0e6e 0xbea044c05908ea 0xd2414a81530436))) (q (q (w 0x8fc21589550ef2 0x2240bf81890bae 0x10ec40b8059035e 0x126c02184170ab2) (w 0x127c25587f90952 0x4c42e82150232 0x8a443285910c56 0x19b443388530f42)) (q (w 0x66c3ec802710a2 0x9e095885710c2 0x1f62044c2b90021 0x11dc23f885d009a) (w 0x3f45e38bb08257 0x11c5ba894d098a 0x13442e80ff10ca 0x94c40b80590cd2)))) (q (q (q (w 0x3fe0c5885708ea 0x24d45be83490241 0x3fc16283270de6 0x26c23a841702c6) (w 0x219442b855f004e 0x21441298a8f102e 0x3fe428812b0cd2 0x3fa090c5911445)) (q (w 0xe443040ff8cda 0x3fc3ec88570026 0x4ae33488650136 0x1f64095835110b9) (w 0x4ac42e835d01fe 0x192207fc0ff0fb2 0x48a095c4a50c32 0x60c06281bd16ba))) (q (q (w 0x90c01583fc818b 0x15c4158828903e2 0x58e2bd817c8247 0x2dd40b9897d05b5) (w 0x2ce40898593050a 0xb8c169892b076e 0x214401383571322 0x11dc07f88670002)) (q (w 0x19416a82948227 0x258416d849b092a 0x2dd44a684c502ee 0xedc02386230b72) (w 0x44c4278637004e 0x219c20b84770856 0x215c23a811501fe 0x9e1db802680cb))))))) (q (q (q (q (q (q (w 0x31407e833502c9 0x11d420b800110a2 0x3fc433804310ae 0x1fe2062c06510ba) (w 0x442880c5049e 0x254a089c0ff10ce 0x1d843a88649069e 0x1b3c36589150e76)) (q (w 0x16423a822f0d92 0x1864252862b0abe 0x4400e843482cb 0x594148829906fe) (w 0x81c104801310c2 0x214c3d0835705c6 0x19442e804310ae 0x442880c50ff2))) (q (q (w 0x44c40b80ff10ce 0x44e2c6886c803b 0x254a00ec01d06c1 0x16341a784c7015a) (w 0x1d843a886490df6 0x1c240bf89150e6e 0x11d4538813f0e0e 0x44a09fc619094a)) (q (w 0x2b9c3a886491686 0x1c243c189150e6e 0x129431b87050e0e 0x82c0b241738c32) (w 0x19242c680ad0786 0x186448189151462 0x16e44b084c70992 0x129420b84750c46)))) (q (q (q (w 0x151c2dd811282cb 0x59439a875f1686 0x5cc1e283950736 0x110431185b912c2) (w 0x4c430813f0762 0x1e8402c855f094a 0x11d420b85d310a6 0x19442e804310ae)) (q (w 0x3fc433801d0c6e 0x166450480108227 0x85c21c41658b12 0x5943af854701be) (w 0x44c40b801310c2 0x215c08a80c50ff2 0x3fc433800110a2 0x192448a806510ba))) (q (q (w 0x1864009886102ca 0x215c0008851094a 0x1fe4032885d022a 0x219c00e8637018a) (w 0x76089881701fe 0x2174025801310c1 0x1f6442b80270906 0x12940b64027803a)) (q (w 0x196315841708de 0x11fc2dc8623008e 0x3fc4338857004e 0x2172062c01d0fb2) (w 0x9c02380c5028e 0x2144111801d0fb2 0x7607f88670002 0x7600e822910c9))))) (q (q (q (q (w 0x9e27b820b08f1 0x41a062c4a91639 0x13e05c8217009e 0x2e61e883db05f9) (w 0x3e077844f001d 0x6b453d8ae50171 0xc7c00740b994b6 0x3e4a1843705e6)) (q (w 0xf441ed8503062d 0x2e44a1800f03f2 0x1db2007ca5b0446 0x2ea44a1876f0716) (w 0x37e04987dc8173 0x79c0fc800f0171 0x310421b831e820f 0x52089c00f020e))) (q (q (w 0x18f425a824908be 0x51e1668925001a 0xcac0a3811306c1 0x41c00780030ba6) (w 0x5b619487d28227 0x44c08381471609 0x44e00987e2820f 0x51e3f686710fe2)) (q (w 0x19243ba8783009d 0x1f8c3f8816507fe 0x12943ee81470ce2 0x2a431587e90c32) (w 0x13e21b83450fa6 0x10dc0fa85710131 0x1f643f180130fda 0x1fb2027c36b009e)))) (q (q (q (w 0x19c43f840998226 0x7c4008404f809e 0x5961818390828f 0x2042083c1070021) (w 0x420b9c8030abe 0x8343b6417d83d2 0xd940e382cf057a 0x223a0c5c1a30c6a)) (q (w 0x6b647b819b8002 0x6be47e80010005 0x5ba0deca4b06c1 0x1c3437f8057026a) (w 0x9d42ed4057876a 0x78417641358bc6 0x169c00841e985d6 0x81e52d801083e3))) (q (q (w 0x178a0fdc1fb0021 0x105c52782a100ae 0x16942d58b0880af 0x3de15a80f68417) (w 0x83609880b10265 0x42059c0b30035 0x2450940f781ee 0x8563198b248013)) (q (w 0x42114c2630021 0x1c3f8422b848e 0x8ce4128360845f 0x4211bc893065a) (w 0xd841a3823b96e2 0x8fe1a28865066a 0x29ec4b68c2b0035 0xd140a08810848f)))))) (q (q (q (q (q (w 0x91c11f88108283 0x8ba0a0c14110ca 0x5040d7889304a6 0x26c11181ae8283) (w 0x224c02681cc845f 0x231211fc66d11ce 0x50441782478422 0x445778810849f)) (q (w 0x5044178211066a 0x2c41414211918a 0x26444dd8a4b0376 0x8441b0425586ae) (w 0x42108c8f504aa 0xd841658aa50666 0x23f40d7821104aa 0x846473822f047e))) (q (q (w 0x42117c2b70021 0x7e400841fd83fa 0x79e0f3801083f3 0x4211fc26d0021) (w 0x1d400842558b56 0x95e134801080eb 0x42131c2670021 0x944101426584d6)) (q (w 0x99e15880108407 0x42124c2490021 0x974008407380e6 0x9a62d2801084bb) (w 0x42125c24b0021 0x97c008425984b2 0x1be037801084bf 0x42135ca410021)))) (q (q (q (w 0x22ac008426d88a2 0x9f623e801084eb 0x4213fcb330021 0x2a9400842838696) (w 0x8e611c80108513 0x42112c2250021 0x244c00842198432 0x71e0e38010853f)) (q (w 0x42128c2511001 0xdb400842a59466 0x27604e80108553 0x42155c3550021) (w 0xf9400842ad8576 0xac61b98010855f 0x42082c1050021 0xa9c00842138426))) (q (q (w 0x5600a8010854f 0x4215bc3050021 0xf64008400d801a 0x7160e280108573) (w 0x4215dc4010021 0x48c00840cf819e 0x3e00780108247 0x420c5c18b0021)) (q (w 0x3b40e840118416 0xf5c44541d1856a 0x116c05182f08417 0x3b410c8613085e) (w 0x6a60d481d1056a 0x14920e8c1e70145 0x88c31a4219853e 0x6a40ba429f861e))))) (q (q (q (q (w 0xf5a0bac00111d2 0x40ba84370576 0x1dec3a28a7282eb 0x12bc0c386490e56) (w 0x1140e485910ffa 0x292c17581ad017a 0xb3413b81af0552 0xd8411d881b01be)) (q (w 0x186444a862b053e 0xe3a022c22302ea 0x2de30780b70a4e 0x11444582cd03d1) (w 0x88c14f836102ea 0xa1c1408228808b 0x11604d804482eb 0x1dba0d4c0e705dd))) (q (q (w 0x197c49641af8716 0x5940d7821b05f6 0x6a45a380ef01b6 0x79c05c40db8596) (w 0x2e61b580db03f2 0x7ec0fc81850119 0x236307845905de 0x12d40e1866302b9)) (q (w 0x2e40228107011a 0x18ec494408d8c12 0x3400a80fa81b7 0x3631e86150c16) (w 0x189c22983a31235 0x7e40f380fa81df 0x185431c80ee82bb 0x36c05c842b08ee)))) (q (q (q (w 0x1140838669011a 0x2e4129816c8173 0x23406d800d06c2 0x74422d400d93de) (w 0x39c24181a901aa 0xb2c0228107001a 0x250c0fc838a801b 0x2ea43f9895d040e)) (q (w 0x202006c001001a 0x174c195408188ee 0x23600680450006 0x574046800f0101) (w 0x2f92007c95d03ce 0x2572040c9f716ba 0x3457b866d0766 0x4c38c400d801e))) (q (q (w 0xc3388210801f 0x2e60268c40811b 0x1fc4046866907ad 0xae4007875281ab) (w 0xdac144808d040e 0xb2c069800d008a 0x732007caf701c6 0x45400780df022a)) (q (w 0xd9c00280f2801f 0x25741b081f90c7a 0x37c4458b770172 0x4b2002caf7001a) (w 0x140fb800d009a 0x262002c00f0cda 0x1fa406a82cb0512 0x266007800d008a))))))))) (q (q (q (q (q (q (q (q (w 0x2e63a981b918a5 0x231c410862b00f5 0x11c405c85910026 0x25740f7828903f2) (w 0x1457b80450596 0x19c410882070132 0x27dc45e407b801a 0x238c05381870e76)) (q (w 0x72441381830956 0x25740f788090512 0x84403d8c2f0596 0x26400680450ce2) (w 0x6b4163888480f7 0x2ddc17587fd03f6 0x1ec10580030596 0x3c00283d70132))) (q (q (w 0x20ba002c00d008a 0x45c131400d8282 0x1163388002801f 0x2e00580690419) (w 0xcbc19980050039 0x1ee19d801c80d3 0x11404cc33f000a 0x1a41b040458ba6)) (q (w 0x2e61108104814f 0x9b405c821d0239 0x2e61a189b905c6 0x34e13682d30355) (w 0x35623a86b30251 0x7d400e8343028d 0x94c29087d281b7 0x38e3fe80011026)))) (q (q (q (w 0xedc14581630661 0x11c2c040e780e2 0xabc0f2802b0eae 0xffc4b08589098a) (w 0x2ce42368803082e 0x114408862b0b72 0x2a4252866d1026 0x741a182670486)) (q (w 0x202403487fb1376 0x15c407180db08ba 0x26ec00e83430246 0x36c22e80690ff6) (w 0xae071822301c6 0x204c070874d0a8d 0x941ab82d30cda 0x76c3fd880d0b22))) (q (q (w 0x200c01580451022 0x26c40940258446 0x36e01287fd0002 0x200c02280131021) (w 0xac40680db1012 0x36e01286de8057 0xac06d818101fd 0x943fe80011026)) (q (w 0xae36f801c804b 0x5f43fd87bd0ead 0xac1a1832f03fa 0x4fc40140db85ba) (w 0xec4495862b1012 0x19b407382231026 0x36c02587d30056 0x20443ff8795058a))))) (q (q (q (q (w 0xb7401287f5008a 0xa1408889bc8057 0xb8c1ab82d31322 0xac012832f0ff6) (w 0x3e416d402b8dbe 0x42c23384690862 0x1640bc811e81b7 0xb8c10482231006)) (q (w 0x1b7c2ad87b10f2a 0xac40683091372 0x11440880250fea 0x943fa80b90fa6) (w 0x804404402b8dbe 0x204c009811912c6 0xc2c3fe866d0446 0x7400287ff0f2a))) (q (q (w 0x1fd402288110056 0x1ff205cc617004a 0x1d8419f81210446 0xa6405c8a8b0d96) (w 0x74c02288110ab6 0x1fd4015801d000a 0x202205cc803004a 0x204411180131752)) (q (w 0x2e43e98803008a 0x1ff205cc02b003a 0x1405c80e3867e 0x204a05cc02b003a) (w 0x114408809b031a 0xa6409080250fea 0x1d143b086170ab6 0x140e980b91822)))) (q (q (q (w 0x943fa802b003a 0x63205cc0451022 0x2e440140e78c2e 0x38e33680e28173) (w 0x11c1ff8b751011 0x18ac48584c51006 0x166401287f50532 0x2044015801d000a)) (q (w 0x38c40940ef808a 0xac00e800501de 0x204c00087fc81df 0x3be077809b0446) (w 0x1a8440181731445 0x77c404812b0efa 0x1fd414c88130c56 0x740028599004a))) (q (q (w 0xa3c02288110056 0x2e440680ef076e 0xac00e800501c6 0xae1a38004804b) (w 0x11447e8013118d 0x23dc57b80ed11d2 0xde0158025006e 0x1205cc5030049)) (q (w 0x88c44a40e3867e 0x2b7201bc03701c6 0x219a077c2990b32 0x4a2004c0370012) (w 0x5d201bc189012e 0xac422d8199006a 0xa5407d80eb00e6 0x25e15a81c701ee)))))) (q (q (q (q (q (w 0x92079c0730329 0xd1401240f78956 0xb6c5158b6d01ff 0x11c00e8b7501f2) (w 0x39409383b7081a 0x114195892b024e 0x3c41a1827c81cb 0xcac02380da81f3)) (q (w 0xd1c0124105808a 0x7400286d9020f 0x68407b84e4822f 0x28641a4837f02f6) (w 0x4841cb8291143a 0x1a8439d8ad9155a 0x1df43bf87830e8a 0x186c05487750ef6))) (q (q (w 0x3de20b855b03ae 0x9424d81a1019d 0x18ac1a286490686 0x3dc45e40cf8c36) (w 0xedc4718315019e 0x45c45087bb008a 0x1a41b08105104e 0xcac07280011802)) (q (w 0xcac0938009008a 0x39611180cf808a 0x25e31a80970dbd 0x240008093079d) (w 0xad40d1836481ef 0x24c445885101ee 0x2400080cf01ca 0x68407f40cf88fe)))) (q (q (q (w 0x1140a080da81cb 0x188c03240f7808e 0x148406d40658b72 0x11c07b80651182) (w 0x256a032c0cf0012 0x1cec5278345031e 0x1d843b383b50e12 0x5bc2f086ff0d7e)) (q (w 0x258426484c7143a 0x1634002801d0152 0x18ac00085990b2e 0x36e2378417094a) (w 0x18ac06d8b590c91 0x36e20b84a50c32 0x1a844bf80571511 0x1df426484c70e12))) (q (q (w 0x18ac32487770ef6 0x11bc20b84a50c32 0x9f406e80f280af 0xd6c005837f0ea6) (w 0x9d45d7400b838e 0x1bc11784a7040a 0x71c005808704fe 0xcbc1a28361004a)) (q (w 0x1664002801d01ca 0x16f42db80570b12 0x22a4534882b01b6 0x10ec47a88c10f86) (w 0x45400480650096 0x11419580cf008a 0x27c052800e8017 0x4c400b8285010e))))) (q (q (q (q (w 0x640858363055a 0x2ce40498851008e 0x3c15f8a44801f 0x88c04988510686) (w 0x3e02380090002 0x40078223111d 0x88a007c0090016 0x12c0d6400b8016)) (q (w 0x2e23f800f0016 0x406f83330465 0x92007c005022a 0xd0c00e40178346) (w 0x12e004800f0033 0x18c1cc851d1035 0x37424d8133110a 0x1b7c0d1818b06ca))) (q (q (w 0x6c4007801d0002 0x33c005804b0c56 0x8ca007c2230012 0x4442804b80d2) (w 0x3c00580cf0026 0x107417f400f8012 0x9cc2ee4057834e 0x33c21b821080c7)) (q (w 0x1b9a032c045001e 0x24e0228001049e 0x1a406882a506c1 0x940d089ed0166) (w 0x1140008893046e 0x740498085010e 0x33c005800f00ca 0x2ca042c47f0012)))) (q (q (q (w 0x11444981a117da 0x9408181090002 0x11fc0228001046e 0x9f4225837e810f) (w 0x8dc01281a1010e 0x91c00080451126 0x19400e86e7010a 0x33c005800f001a)) (q (w 0x2e00480450002 0x26ea007c09b0011 0x29ec08340658f2e 0xc40328731010b) (w 0x1960028a4b1376 0x14032833306c1 0x19419f881a80cb 0x3b40124065800a))) (q (q (w 0x24e022800c810f 0x20ac41380131041 0x1f4001400d801a 0x27e02287f080fb) (w 0x16a052c4b30049 0x9a40e2405b85a6 0x33e0ad80248167 0x8b2068c50b0049)) (q (w 0x16a01dc03b007e 0x262c00e403f8862 0x36e19f836b000a 0x1f2a06ec0451161) (w 0x36c44540e5808a 0x1112076cbff01b7 0x26c00540f38596 0x460f880108137))))))) (q (q (q (q (q (q (w 0x322059c4fb0165 0xe400540c988e6 0xa616980288017 0xb9200ac2d90029) (w 0x22407a40398c3a 0x7e00f805c8113 0x9a02ec17d0431 0x156409040278c46)) (q (w 0x3de1b286de81eb 0xada07fc617030d 0x94404b410385b2 0x8e30f8022812f) (w 0x22082c63d0011 0xd9c00441078cda 0x2633280088213 0xda2085c64b05b5))) (q (q (w 0x192c19541158c96 0x47609c8024822f 0x9208fc14b0049 0x5340124121826e) (w 0x49e09d80248247 0x92096c4bb0049 0x35c012407580ea 0x36606c802481af)) (q (w 0x92098c1a10049 0x5240124133834a 0x3a60748024826f 0x92075c0eb0049) (w 0x1cc0124139829e 0x1be037802480e7 0x9209dc1970049 0x564012413f82aa)))) (q (q (q (w 0x960ab80248283 0x25720a4c28f0c4d 0x280c447814b867a 0xa3c0028003110a) (w 0x52c48d414d9036 0x536022814d0c4e 0x153c3a0862b066d 0x1459c888f0b2a)) (q (w 0x151c567414f8006 0x16542a787450ec2 0xebc44741558006 0x2214002814f02aa) (w 0x4c370414d829a 0x22140a7c003111e 0x1db20a5c14b029a 0x7ac1a380e901ae))) (q (q (w 0x53657b895d000a 0x80c3b680b10041 0x173408a40b18062 0x9840e5828d0012) (w 0xf0401c83b1084a 0xe643a4870b0e56 0x22142398059048a 0x6dc40d8c070ab6)) (q (w 0x2c44b683030376 0xb2c4ae814d111e 0xc0228af7017a 0x260a580df000a) (w 0x51c004825110a1 0xb4c084831c8073 0x11408b8635020a 0x2a1403a823e8163))))) (q (q (q (q (w 0x48409382a7055a 0xd1431a82ab0162 0x15c400488510686 0x15c40a440398072) (w 0x8943b640398072 0x221401c814e8163 0x111404780e081bf 0xc2c8863505a6)) (q (w 0x37c4428039111e 0xb0c10980b0811f 0x43410b863500ee 0x18841a185910c56) (w 0x37c04783490732 0x221401c888f0006 0x214201cc00910a2 0xe440d800915da))) (q (q (w 0x126c55b851c80ef 0x18ac1a2801701ee 0x2442880030dc2 0x1dc3ee80391036) (w 0xafc012401780fa 0xbc1f9811d07da 0x17404e829d0146 0xa3c01f82ad02d2)) (q (w 0x18d41288071086e 0xb140048851068a 0x50201fc017111e 0x97412f8249016e) (w 0x16c14e8321091a 0xb4c1e98641024e 0x256c4a789f480b7 0x940a0817b017a)))) (q (q (q (w 0xbc05183f3023a 0x2740b4829d0726 0x105c02d82ad00ba 0x10dc001888508de) (w 0xd1431a825100e2 0x223c162800910a2 0x272a017c03f002e 0xe740c98a97177e)) (q (w 0x272a01fc2970542 0x16e23980591656 0x16c357878302cd 0x2a2c0a2898280b7) (w 0x1e0c48186890d42 0x18ac35786b10d6a 0x6d401e405d88e6 0x1b4448180c91462))) (q (q (w 0x2d7c3c787870c8e 0x3f44d08349152e 0x16c01f805d024a 0x11cc1a286350b42) (w 0x16e431580cb00b2 0x26c37087dd1362 0x188405488810f52 0x5c447800910a2)) (q (w 0xe440d802f0aaa 0x110a01ec8850006 0xcbc43481050212 0xe40048851005e) (w 0xf6022803d022e 0x194a01fc00b1361 0x3f42628125177e 0x18ac147846708c6)))))) (q (q (q (q (q (w 0x43c3e6405b8b72 0x1cd42cb858d1206 0x32c31084e10eee 0x11ac092405d894a) (w 0x11cc02c80470d62 0x1634062810e80ef 0x240c48a87cd10d6 0x1ea402e84c500ee)) (q (w 0x11cc06586211102 0x288a02ec417094a 0x21ac1ca875f015a 0x18b43178645113a) (w 0x3540bf805d0bfa 0x22043d484a5082e 0x16406585550c42 0x16c370405d88e6))) (q (q (w 0x32c02c847300ba 0x2442880a90006 0xf430780391036 0x223a017c02f008e) (w 0xbc3ee80170016 0x223c0048851007e 0x264428039002e 0x5e23381770215)) (q (w 0xccc1a380870379 0x2423b80da805f 0x240f680da8073 0x271c045892c807b) (w 0x45c084810504d6 0x11404b863504a2 0x36c283803d10a2 0xfe18880390012)))) (q (q (q (w 0x1db407d80d9189d 0x16601c800901b6 0x92400a81270641 0x11401f806680b7) (w 0x4a201fc5070072 0xe0200fc2e7003e 0x17616c805b0c7e 0x1f9a033c0a512d1)) (q (w 0x2cc31f801501f6 0xe8c096845a80ef 0x36c0338077150a 0xfc44780390012) (w 0x21441288635068a 0x8e402e4067807a 0x19c06c80eb0eda 0x36c1a2863504a2))) (q (q (w 0x223c01e88510012 0xe41db403f807e 0x10ec40d405d807e 0x298c24d80678a3a) (w 0x182c314805d111e 0xe400480db0006 0xfc1ea803d10a2 0x21a4318806680ef)) (q (w 0xfc01e88510072 0x11340148003111e 0x2406d803f0726 0x8a4224831a8007) (w 0x3ac01a8613019e 0x92c1d68a63041e 0x36c1a2863504a2 0xf442880390012))))) (q (q (q (q (w 0xc1c9807707aa 0xc24d836e8007 0xf5401c800901b6 0xcc40f089548007) (w 0xa601f800901b6 0x255405a81c10ed9 0xa42bd825b125a 0xb14041800901b6)) (q (w 0x309430a4029807e 0xc1d48029089a 0x2406d808300ee 0x2e0a001c393007e) (w 0xe400480db02a6 0x9940f087c08053 0x94402c824900b6 0x2406d83450c6a))) (q (q (w 0xa401e88510072 0x17410783ad07ea 0xe944b48a848053 0x2406d80290066) (w 0x292014c0030072 0xa41f98a85068a 0xf4428800901b6 0x3ac07d40038006)) (q (w 0xd1431a82510206 0x93454240298c16 0x1db409680a50272 0xa407580d908a6) (w 0xfc01c800901b6 0x214431a83450006 0x2406d8a11007a 0xc62001c0030072)))) (q (q (q (w 0x92004c02504b2 0x78c3a9402980de 0x214002403383e6 0xd4019895c806b) (w 0x1a8407788c08067 0x23d4315812b0efa 0x20ac0228005144a 0x223c47181070066)) (q (w 0x88c01580b900be 0x242019c05f111e 0x1cc3a940358266 0x4b403a80ce8073) (w 0xfe01989e2807b 0x3e00782230335 0x47407580150ea5 0x1bc01480cf024e))) (q (q (w 0x33c08e803880b3 0x4840044039827e 0x16418980288013 0x3ac3a9402986b6) (w 0xdfa01cc03901b2 0x41c447405984ce 0x16240e4826e80bb 0x19e197887880bf)) (q (w 0x2184033813104d9 0xb4c141406f8066 0x17c12b407786ae 0x8ac18c811f0452) (w 0xdf4099813b0122 0xcbc1b0807706f6 0x23d403787ed0086 0x223c0198861008a)))))))) (q (q (q (q (q (q (w 0x3e007805d11c6 0xa4090827d06fd 0x289c03a812d004a 0xb6402d86410c7e) (w 0x67a012c00f111e 0x289c014c63f0496 0x9401c80a5025a 0x2552012c00f111e)) (q (w 0x8ac18c8123026e 0xdec099813b0122 0x19c007888f004a 0x3e01f803310c2) (w 0x3c019834310c1 0xcc1a28860801f 0x114006400f801e 0x9603d8002801b))) (q (q (w 0x178a019c00301c6 0x41c019403982be 0x35c07483dc8067 0x16e089809e807f) (w 0x24543a1861700c1 0x17e0528b0880bb 0xe2030c11f0631 0xe60bf818909be)) (q (w 0x6e07580d90035 0x6402280b90421 0x5c46084067868e 0xcc2dc87410eba) (w 0x1be00780670a9a 0xcc00082230005 0x444211823480eb 0x8410b842108c2)))) (q (q (q (w 0xd7c54b843b0582 0x1e0c16580e10692 0x22f409587751222 0x4001800f0b2a) (w 0xcc315801900ca 0xe7454b407b80ce 0xa4c14d83330992 0x1bc61a8b630f06)) (q (w 0x3c2ca85b90c46 0x1be03380330c56 0xde40888a750479 0xb040798021042e) (w 0x4c3dd82cb00de 0x3c03d8559082e 0xcc000800300ce 0x64017801900ca))) (q (q (w 0xcc00080030446 0xc410d82028027 0xd844dd82e31496 0x3c07382210666) (w 0x4001801300ce 0x32009c0190066 0x5ac01a4007800e 0x362cf899100b2)) (q (w 0x1cd43c38049044d 0x18ac13d87cd0d62 0x195200cc471094a 0xdc2eb802300c6) (w 0x109c2148acd0092 0x1a842878383073e 0x1ac3c186910e8a 0x1dec3be826f166e))))) (q (q (q (q (w 0x10c06587750f02 0x18ac027812b08e2 0x164400980050066 0x4f2010c0a9001e) (w 0x11d402a81891506 0x1d7c1738abc8047 0xbe2c886170bb6 0xb8a018c0211179)) (q (w 0x1d7443a891100fe 0x164401985b90a8e 0x15600785590152 0xc402a806d10e9) (w 0x14049801d0042 0xcc00080030026 0x9cc5694021800e 0xdc1e1867f042a))) (q (q (w 0xe7c21384290092 0x1a840ee81cf0a1e 0x2cdc03587830d22 0x1dd43c0877d04de) (w 0x11c402180cb0152 0x1f542c8801d0256 0x19440e8799104e 0x1c31580210126)) (q (w 0x118a003c033001e 0x865158017802e 0xc65c181530ef1 0x260a01bc0010005) (w 0x2ec3c187610082 0x1062dc87410e8a 0x56305842d0029 0xba2004c00904f9)))) (q (q (q (w 0x1dec3718745079a 0x3c2c886490f02 0x1d2024c0330c56 0x2cda02ac437000e) (w 0x18ac007859b073e 0x1e9a02cc0750066 0xcc000800304da 0x4c40098005003a)) (q (w 0x16c01980010006 0x1400e8075068a 0x1da02dc00f0026 0xf1c274806382f6) (w 0x1e1c00c89d5098e 0x39402c858f0e6a 0x9bc1b087cd01ba 0x32c184860504f6))) (q (q (w 0x16c19784710182 0x1400e80a903ae 0x18ac25280550006 0x403a8013001e) (w 0xa8403c40018066 0x66361814300a6 0x115c24d83930a39 0x14e23b842b12aa)) (q (w 0x4c00288750039 0x43f480d30002 0x14c00740558026 0x1400e80330c56) (w 0x2ba029c013013e 0x1400e8053065e 0xacc3ea40538026 0x14e02a804b00a6)))))) (q (q (q (q (q (w 0x151c3ae8477066d 0x3c04f85910fc6 0xcc31580010fd2 0x14e029804b00ea) (w 0x83c261801508b1 0x4fc067811d00e6 0xf402f40158026 0x560228013002a)) (q (w 0x244115806104ad 0x4ec099827d06b6 0x361ab800c807b 0x3c04983bf0591) (w 0x3d409a82a280ab 0x1d1434887610482 0x3f420b80550e96 0xd8403689911042))) (q (q (w 0x3c2c8836b00d2 0x4c00280930086 0x1d400382f90066 0x16656b899080ab) (w 0x1da402dc3610d22 0x24aa02fc13515ce 0x9e4011806184e2 0x135c26c83b500be)) (q (w 0x10c00e80a90992 0xcc00980050126 0x1c0403a800705f2 0x2ac4104023825e) (w 0xd4c036817f0366 0xcbc049836b06c2 0x18ac0118a1913aa 0x3c2c8801d0152)))) (q (q (q (w 0x4c00280930086 0x127c0ce86e90066 0x152011c0750952 0x7401180bf02a2) (w 0x126c0078013000a 0x12a410f86d7025e 0x29a011c075093e 0x4c3cc805f801a)) (q (w 0xd84173805880cb 0x1a8419780550072 0x8c3c7878b0d22 0x3c2c8801d06d6) (w 0x4c00280930086 0x1c17c849b0066 0x127c254821f0dae 0x11d4204402380ea))) (q (q (w 0x194011403988da 0x8e03a80530072 0xbc3b4806900b5 0x7426b84d90bb6) (w 0x24c021800f0b22 0xcc0098075000a 0xcbc0068360805f 0xbc5b184171042)) (q (w 0xe401184f30b6e 0xcc315805305f2 0x1c002801d0152 0x24c2c8801300ea) (w 0x7c289400d801e 0x105c34887430a2a 0x1e3c3c3841d09be 0x40178adb16c6))))) (q (q (q (w 0x74054862b0c2e 0x4c00280430b22 0x153427880750952 0xcc04985b9001e) (w 0x342a685b909aa 0x2a4019862b00a6 0x4c03a8005003a 0x3600780930b22)) (q (w 0xcc032811900c1 0x1d4029800f0126 0x17740b08056803f 0x136c54b89a3037e) (w 0x7c278854d0b72 0x24443c186a10e76 0x19243ba877d0efe 0x24c0548591001a))) (q (w 0x4c0038005003a 0x18ac007861706d6 0x3e2003c0750066 0x24078400d806a) (w 0xb8c10e800d0276 0x74197836106ae 0x126c004c013000a 0x1b)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1867861),(1,1572928),(2,1482796),(3,1026926822342066204),(4,1026941674272374812),(5,1876121),(6,1026926824758419484),(7,1867876),(8,1067479020398837804),(9,1867821),(10,579424855016431239017198911516),(11,8043753309118886043745),(12,533611935060045360168353585014885627142150),(13,8855396511171656679452),(14,1474612),(16,8154433773561143353441),(18,1573044),(19,108203546837467972772372515),(20,129205569806380),(21,1482781),(22,8855504625597776658490),(24,120960776315059),(25,126),(27,1572991),(29,10920940896786378424327),(30,8707732500334132953116),(31,1058445429107236892),(32,32611171546343281519524714724340711831581592297513),(33,6641399885817031630873),(34,241),(35,1630311),(36,4624676625877243922137305575620628),(37,1581209),(38,5704785945),(39,58336906480519740366954520),(41,125357277806616),(46,15385071003414905454628),(47,106114213838876),(49,106115421798433),(56,15369789542),(58,96),(64,2292152473388247449674723707002900),(68,66498041319215767084171292),(70,116560380166208),(76,65),(80,3980855901653232607363856777873601708385705990),(84,974901),(92,14295670812),(97,12544200349672429494291),(98,14020074998953056936013),(104,986392784549593116),(107,99515802738716),(109,14228652116),(110,917571),(118,14227996756),(124,106113610793013),(127,15790921889384780603428),(128,507580806205859733602679439364),(131,1581182),(140,21103786597941049091351410189403365382),(151,1783483732595408962),(176,7748752016770491319457928920629279),(183,1769972933713297474),(200,128657491853384),(234,119988322805682997972582406),(236,14093884494345342296155),(269,11208515686),(273,1581152),(280,10201079832),(298,130307497500716),(309,129205368479788),(321,869299193633833004),(324,125906229542956),(325,8634094159322156638310),(354,15638241382),(369,12953542822),(380,1745001),(432,1523770),(440,619040448021282386037536604338),(454,109412279795844),(481,262470491963644302907209203716),(511,38387564223370525770686537),(524,7822234727855845703708),(583,995415926924337330),(654,36876406917320992650338345),(675,111225861386506744732852297),(829,14499438098204019703812),(833,129659803073003585993244677),(848,3481969),(908,89070240825416),(925,3514721),(930,3449189),(961,3383679),(969,13134590743870720876585),(979,1523765),(982,1053962173800874068),(1053,252559716987517331320455872516),(1082,116560715481141),(1153,3416405),(1160,3383655),(1173,1900757),(1193,111225344864155832655675433),(1197,12986944725439595806752),(1198,1482916),(1200,2576168112700718175857000131002448),(1213,1607852144966074460),(1217,34897455101275552323147618288940118525485949198342),(1224,12953542806),(1279,157909795787513668235255293011930066239556),(1294,21103786607843360405955800021114101766),(1315,12752142495),(1403,1482900),(1411,107598678076773038303813667),(1466,14899912902),(1478,15369412771)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2460953 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (w 0xb8c00a821b0035 0xd5c135803d008a 0x11401640158026 0xd841b580150037) (w 0x8b408d8160802b 0x16f433d883b0032 0x1d1401d8983160e 0x1dec364875f0f0e)) (q (w 0x17439d80bf018e 0x156c07f80490c92 0x75c19780150b22 0x1400e80a90612) (w 0x185c029836b0026 0x1d4019862b001e 0x1eb200ac00d000e 0x123c1358b070202))) (q (q (w 0xd5c05f80c70e8a 0xd84024877b05a6 0x14740eb86490012 0x16442ad8043065e) (w 0x3b408c8005003a 0x400680150f76 0x3c30b80530026 0x1c03a80330c56)) (q (w 0xb401e837e8013 0xd840448357008a 0x7424d836b065e 0x102006c013000a) (w 0x342c88793065e 0xdac0098005003a 0x154401986230c56 0x3600780070012)))) (q (q (q (w 0x16443c9832f0141 0x1eec0768005003a 0x188c31580010026 0x5600785510066) (w 0xb4c00cc03d0505 0x54009801b06ae 0x1e4a00dc36106d6 0xcbc00d859112f6)) (q (w 0x54002800d003a 0x185c31580070012 0xdac0098033001e 0x225c23a89fe800f) (w 0xe0c1c2807505f2 0x228402587df0712 0x1400e861f0002 0x3742c8800f0026))) (q (q (w 0xcc01b800f000e 0x4c002801d068a 0x2003c2550003 0x2e34000400983fe) (w 0x3e1b88000801b 0x2009c2c50001 0x2c000401580e2 0x6e14480008017)) (q (w 0x24aa000c0110001 0xd5c06840118026 0x35c176401f85a6 0xe34145402385a2) (w 0x2644230828a805b 0x189c00a835704d6 0x9400e87a70026 0xb2012c01d0686))))) (q (q (q (q (w 0x340118009007e 0x189c00a895d15ee 0x13411840158026 0x9400a80db0006) (w 0x4c313847f0022 0x160128005068e 0x4643780290321 0x1e0c01381d90785)) (q (w 0x4e00285b91222 0x165c3be86a10a8d 0x56002862b018a 0x8424a8031001d) (w 0x10ac23b892b002e 0x3e002804716ea 0xd5c00f80010031 0xcbc1a1836105a6))) (q (q (w 0xf2000c01d068a 0xa0c0088007800e 0xd841698357003e 0xd0c00e8345065e) (w 0x291c07c4011803a 0xd8401e82d306ae 0x209c1ff832f0b12 0x5e002801d068a)) (q (w 0x9ac14180070f59 0x21d41698357003e 0xd82003c01d068a 0x1294197808100c6) (w 0x17c00b80070196 0x44021801d068a 0x1a0a003c00f0002 0x1441cd80cd012a)))) (q (q (q (w 0x256c00981d5031e 0x240c39d80c3068a 0x1afc3ae875f0ece 0x28740b7812f12a6) (w 0x16343ea84c9098e 0x12941ff804f12c2 0x1fa4315801508de 0x186c00387df0f22)) (q (w 0x3c00e80a906d6 0x442a984170b72 0x741a180050002 0x6083800b0446) (w 0x2420c83ff0e31 0x257457b800d0b32 0xdac05c8023011a 0x1400082cb0036))) (w 0x140158000800b 0x2640018223020e 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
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
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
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
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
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
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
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
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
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
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3336 := (m.bitC 1 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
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
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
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
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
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
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  intro h30 h62 h64 h91 h92 h100 h107 h122 h124 h128
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u27 := (R u91 Z1341 91)
  have u94 := (R u30 Z1500 30)
  have u37 := Z1871
  have u101 := Z1872
  have u43 := (R u107 Z2170 107)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u124 (R u121 (R u107 Z3028 107) 121) 124)
  have u60 := (R u124 Z3052 124)
  have u126 := (R u62 Z3158 62)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2460953 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3967,(R u1 Z3 1),(R u1 Z3 1)⟩,Z912,(R u37 (R u7 Z1962 7) 37),(R u57 Z2926 57)⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z4065,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R u71 Z1163 71),(R u124 Z2261 124),Z3324⟩,⟨(R (R Z519 u27 27) u43 43),(R (R (R u91 Z1392 91) u92 92) u123 123),(R u121 Z2529 121),Z3645⟩,⟨Z768,Z1659,(R u101 Z2738 101),Z3879⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z3987 u100 100),(R u1 Z45 1),(R u1 Z45 1)⟩,Z970,Z2034,(R u57 Z2956 57)⟩,⟨⟨(R u71 Z362 71),Z4085,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1201,(R u62 Z2335 62),Z3388⟩,⟨Z568,(R Z1498 u94 94),Z2583,Z3696⟩,⟨Z796,Z1734,Z2776,Z3903⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4007,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R Z1021 u92 92),Z2138,(R u121 Z3150 121)⟩,⟨⟨Z444,(R Z4108 u100 100),Z444,Z444⟩,Z1227,(R Z2379 u126 126),Z3488⟩,⟨(R Z647 u69 69),(R u62 (R u30 Z1516 30) 62),(R Z2641 u123 123),Z3775⟩,⟨(R u65 Z851 65),Z1842,Z2821,Z3926⟩⟩,⟨⟨⟨Z179,Z4028,Z179,Z179⟩,Z1115,(R u107 Z2205 107),(R u128 Z3246 128)⟩,⟨⟨Z479,Z4133,Z479,Z479⟩,(R u30 Z1299 30),(R Z2456 u64 64),Z3569⟩,⟨(R u7 Z714 7),(R u91 Z1585 91),(R Z2668 u60 60),Z3828⟩,⟨Z891,(R u101 (R Z1904 u69 69) 101),(R Z2884 u64 64),Z3947⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3971,(R u65 Z19 65),(R u65 Z19 65)⟩,Z917,(R u101 (R u71 Z1997 71) 101),(R u121 Z2939 121)⟩,⟨⟨(R u71 Z322 71),Z4069,(R u71 Z322 71),(R u71 Z322 71)⟩,(R u71 Z1172 71),Z2299,Z3335⟩,⟨(R u107 Z526 107),Z1408,Z2551,Z3654⟩,⟨Z776,(R u37 (R u1 Z1678 1) 37),Z2753,Z3883⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3992,(R u65 Z64 65),(R u65 Z64 65)⟩,Z992,(R u57 Z2074 57),Z3105⟩,⟨⟨(R u71 Z370 71),Z4091,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1210,(R u62 Z2343 62),Z3425⟩,⟨Z572,(R u30 Z1503 30),(R Z2592 u122 122),Z3712⟩,⟨Z800,Z1758,Z2795,Z3909⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4012,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1054,Z2142,(R (R u62 Z3179 62) u64 64)⟩,⟨⟨Z455,Z4114,Z455,Z455⟩,(R u57 Z1245 57),Z2392,Z3509⟩,⟨Z679,Z1553,(R Z2646 u123 123),Z3782⟩,⟨Z864,(R u37 Z1879 37),Z2853,Z3930⟩⟩,⟨⟨⟨(R Z190 u100 100),Z4050,(R Z190 u100 100),(R Z190 u100 100)⟩,(R Z1126 u94 94),(R (R u107 Z2221 107) u123 123),(R u128 (R u124 Z3295 124) 128)⟩,⟨⟨Z483,Z4139,Z483,Z483⟩,Z1312,(R Z2461 u64 64),Z3610⟩,⟨(R u71 Z733 71),Z1603,Z2680,Z3832⟩,⟨Z897,(R u37 Z1908 37),Z2908,Z3951⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3976,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u91 Z945 91),Z2022,(R u121 Z2943 121)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4074,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1182,(R u101 Z2311 101),Z3339⟩,⟨(R u107 (R u91 Z535 91) 107),Z1487,Z2560,Z3661⟩,⟨Z780,(R u101 (R u65 Z1704 65) 101),(R u62 Z2764 62),Z3895⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3998,(R u65 Z69 65),(R u65 Z69 65)⟩,Z996,(R u121 (R u107 Z2102 107) 121),(R u62 (R u57 Z3112 57) 62)⟩,⟨⟨(R u65 Z415 65),Z4095,(R u65 Z415 65),(R u65 Z415 65)⟩,Z1219,Z2359,Z3433⟩,⟨(R Z597 u92 92),(R u30 Z1508 30),Z2615,Z3756⟩,⟨Z809,Z1765,(R Z2803 u126 126),Z3914⟩⟩,⟨⟨⟨Z157,Z4019,Z157,Z157⟩,Z1076,Z2158,Z3231⟩,⟨⟨Z467,Z4120,Z467,Z467⟩,(R u121 Z1271 121),Z2432,Z3515⟩,⟨Z696,Z1568,Z2651,Z3787⟩,⟨Z875,(R u101 Z1890 101),Z2858,Z3938⟩⟩,⟨⟨⟨Z289,Z4054,Z289,Z289⟩,(R u7 Z1135 7),Z2236,(R u128 (R u124 Z3308 124) 128)⟩,⟨⟨Z487,Z4152,Z487,Z487⟩,(R (R Z1339 u94 94) u122 122),(R u57 Z2490 57),Z3616⟩,⟨(R u71 Z745 71),(R u30 Z1609 30),(R u124 Z2688 124),Z3866⟩,⟨Z903,(R u101 Z1934 101),(R u57 Z2917 57),Z3956⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3983,(R u65 Z33 65),(R u65 Z33 65)⟩,Z956,Z2029,(R u62 (R u57 Z2952 57) 62)⟩,⟨⟨(R u7 Z341 7),(R Z4080 u100 100),(R u7 Z341 7),(R u7 Z341 7)⟩,Z1195,Z2325,Z3382⟩,⟨Z560,(R Z1494 u94 94),Z2565,Z3668⟩,⟨Z788,Z1726,(R u62 Z2768 62),Z3899⟩⟩,⟨⟨⟨Z88,Z4003,Z88,Z88⟩,Z1006,Z2126,(R u121 Z3142 121)⟩,⟨⟨(R u65 Z428 65),(R Z4103 u100 100),(R u65 Z428 65),(R u65 Z428 65)⟩,Z1223,Z2370,Z3439⟩,⟨Z631,(R u30 Z1512 30),Z2624,Z3761⟩,⟨(R u65 Z843 65),Z1822,Z2811,Z3920⟩⟩,⟨⟨⟨Z161,Z4023,Z161,Z161⟩,Z1105,(R Z2168 u122 122),(R Z3235 u64 64)⟩,⟨⟨Z473,Z4124,Z473,Z473⟩,(R u121 Z1279 121),Z2439,Z3550⟩,⟨(R Z703 u94 94),Z1581,Z2659,Z3816⟩,⟨Z880,(R u101 Z1896 101),Z2869,Z3942⟩⟩,⟨⟨⟨(R u7 Z305 7),Z4059,(R u7 Z305 7),(R u7 Z305 7)⟩,(R u7 Z1146 7),(R u107 Z2253 107),Z3318⟩,⟨⟨Z491,Z4158,Z491,Z491⟩,(R (R u91 Z1388 91) u92 92),(R u121 Z2516 121),Z3620⟩,⟨(R u71 Z751 71),(R u128 Z1641 128),Z2722,Z3875⟩,⟨Z907,(R u101 Z1939 101),(R u57 Z2922 57),Z3962⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z3968 u100 100),(R u1 Z9 1),(R u1 Z9 1)⟩,Z913,(R u37 (R u7 Z1971 7) 37),(R u57 Z2927 57)⟩,⟨⟨(R u71 Z319 71),Z4066,(R u71 Z319 71),(R u71 Z319 71)⟩,(R u71 Z1165 71),(R u124 Z2265 124),Z3327⟩,⟨Z520,(R (R u91 Z1393 91) u123 123),(R u121 Z2532 121),Z3651⟩,⟨Z771,(R u37 (R u1 Z1666 1) 37),(R u101 Z2740 101),Z3880⟩⟩,⟨⟨⟨Z61,Z3988,Z61,Z61⟩,Z971,Z2052,(R u57 Z3010 57)⟩,⟨⟨(R u71 Z365 71),Z4086,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1203,Z2340,Z3390⟩,⟨Z569,Z1499,(R Z2588 u122 122),Z3707⟩,⟨Z797,Z1755,Z2783,Z3904⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4008,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R Z1022 u92 92),Z2139,(R Z3155 u126 126)⟩,⟨⟨Z450,(R Z4109 u100 100),Z450,Z450⟩,Z1232,(R Z2381 u126 126),Z3500⟩,⟨Z652,(R u62 (R u30 Z1518 30) 62),(R Z2642 u123 123),Z3776⟩,⟨(R u65 Z853 65),Z1843,Z2824,Z3927⟩⟩,⟨⟨⟨Z181,Z4029,Z181,Z181⟩,(R Z1123 u94 94),(R (R u107 Z2217 107) u123 123),(R u128 Z3247 128)⟩,⟨⟨Z480,Z4134,Z480,Z480⟩,(R u30 Z1300 30),(R Z2458 u64 64),Z3570⟩,⟨(R u7 Z722 7),(R u91 Z1590 91),(R u124 Z2675 124),Z3829⟩,⟨Z892,Z1905,(R Z2885 u64 64),(R Z3948 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3973,(R u65 Z21 65),(R u65 Z21 65)⟩,Z921,(R u101 (R u71 Z1999 71) 101),(R u121 Z2940 121)⟩,⟨⟨(R u71 Z327 71),Z4070,(R u71 Z327 71),(R u71 Z327 71)⟩,(R u71 Z1174 71),(R u101 Z2304 101),Z3336⟩,⟨(R u107 (R u91 Z529 91) 107),Z1411,Z2553,Z3656⟩,⟨Z777,(R u101 (R u65 Z1692 65) 101),Z2754,Z3884⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3993,(R u65 Z65 65),(R u65 Z65 65)⟩,Z993,(R u121 (R u107 Z2093 107) 121),(R u62 (R u57 Z3106 57) 62)⟩,⟨⟨Z386,Z4092,Z386,Z386⟩,Z1212,(R u62 Z2345 62),Z3427⟩,⟨Z577,(R u62 (R u30 Z1504 30) 62),(R Z2593 u122 122),Z3713⟩,⟨Z801,(R Z1760 u100 100),Z2798,Z3910⟩⟩,⟨⟨⟨Z141,Z4013,Z141,Z141⟩,Z1058,Z2143,Z3211⟩,⟨⟨Z456,Z4115,Z456,Z456⟩,(R u121 (R u91 Z1265 91) 121),(R u107 Z2409 107),Z3510⟩,⟨Z680,Z1557,Z2647,Z3783⟩,⟨Z866,(R u37 Z1880 37),Z2855,Z3931⟩⟩,⟨⟨⟨(R Z191 u100 100),Z4051,(R Z191 u100 100),(R Z191 u100 100)⟩,(R Z1127 u94 94),(R (R u107 Z2222 107) u123 123),(R u128 (R u124 Z3296 124) 128)⟩,⟨⟨Z484,Z4147,Z484,Z484⟩,(R (R (R Z1336 u92 92) u94 94) u122 122),(R u128 Z2464 128),Z3613⟩,⟨(R u71 Z736 71),Z1606,(R u124 Z2682 124),Z3833⟩,⟨Z899,(R u37 Z1911 37),(R u57 Z2914 57),Z3953⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3979,(R u65 Z26 65),(R u65 Z26 65)⟩,Z947,Z2023,(R u121 Z2944 121)⟩,⟨⟨Z334,Z4075,Z334,Z334⟩,Z1186,(R u101 Z2313 101),Z3352⟩,⟨(R u107 (R u91 Z538 91) 107),Z1489,Z2562,Z3663⟩,⟨Z782,Z1712,Z2765,Z3896⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3999,(R u65 Z70 65),(R u65 Z70 65)⟩,Z999,(R u121 (R u107 Z2106 107) 121),(R u57 Z3116 57)⟩,⟨⟨(R u65 Z418 65),Z4096,(R u65 Z418 65),(R u65 Z418 65)⟩,Z1220,Z2362,Z3434⟩,⟨(R Z598 u92 92),(R u62 (R u30 Z1509 30) 62),Z2616,Z3758⟩,⟨Z811,(R Z1787 u43 43),(R Z2805 u126 126),(R Z3916 u100 100)⟩⟩,⟨⟨⟨Z158,Z4020,Z158,Z158⟩,(R u30 Z1087 30),(R Z2164 u122 122),(R Z3232 u64 64)⟩,⟨⟨Z469,Z4121,Z469,Z469⟩,(R u121 (R u91 Z1274 91) 121),Z2435,Z3519⟩,⟨(R Z699 u94 94),(R Z1574 u27 27),Z2653,Z3789⟩,⟨Z877,(R u101 Z1891 101),Z2859,Z3939⟩⟩,⟨⟨⟨Z290,Z4055,Z290,Z290⟩,(R u7 Z1137 7),Z2238,(R u128 (R u124 Z3309 124) 128)⟩,⟨⟨Z488,Z4153,Z488,Z488⟩,(R (R (R Z1340 u92 92) u94 94) u122 122),(R u57 Z2493 57),Z3617⟩,⟨(R u71 Z746 71),(R u30 Z1617 30),(R u124 Z2691 124),Z3868⟩,⟨Z904,(R u101 Z1936 101),(R u57 Z2919 57),Z3959⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3984,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u91 Z958 91),Z2030,(R u62 (R u57 Z2953 57) 62)⟩,⟨⟨(R u7 Z343 7),Z4082,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1198,Z2329,Z3384⟩,⟨Z561,(R Z1495 u94 94),Z2566,Z3670⟩,⟨Z790,Z1727,(R u62 Z2770 62),Z3900⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4004,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R Z1017 u92 92),Z2128,(R u121 Z3143 121)⟩,⟨⟨Z436,(R Z4104 u100 100),Z436,Z436⟩,Z1224,Z2373,Z3443⟩,⟨Z635,(R u62 (R u30 Z1513 30) 62),Z2630,Z3762⟩,⟨(R u65 Z845 65),Z1831,Z2813,Z3921⟩⟩,⟨⟨⟨Z163,Z4024,Z163,Z163⟩,Z1106,(R Z2169 u122 122),(R Z3236 u64 64)⟩,⟨⟨Z476,Z4125,Z476,Z476⟩,(R u121 Z1280 121),Z2440,Z3564⟩,⟨(R Z704 u94 94),Z1582,Z2660,Z3823⟩,⟨Z882,(R u101 Z1898 101),(R Z2880 u64 64),Z3944⟩⟩,⟨⟨⟨(R u7 Z306 7),Z4060,(R u7 Z306 7),(R u7 Z306 7)⟩,(R u7 Z1148 7),(R u124 (R u107 Z2255 107) 124),Z3319⟩,⟨⟨Z492,Z4161,Z492,Z492⟩,(R (R (R u91 Z1389 91) u92 92) u123 123),(R u121 Z2519 121),Z3632⟩,⟨Z758,(R u128 Z1642 128),(R u101 Z2729 101),Z3876⟩,⟨Z908,(R u101 Z1940 101),(R u57 Z2923 57),Z3964⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3969,(R u1 Z10 1),(R u1 Z10 1)⟩,Z914,(R u37 (R u7 Z1973 7) 37),(R u57 Z2928 57)⟩,⟨⟨(R u71 Z320 71),(R Z4067 u100 100),(R u71 Z320 71),(R u71 Z320 71)⟩,(R u71 Z1167 71),(R u124 Z2268 124),Z3328⟩,⟨(R u91 Z522 91),Z1405,Z2537,Z3652⟩,⟨Z774,(R u37 (R u1 Z1672 1) 37),(R u101 Z2742 101),Z3881⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3989,(R u65 Z62 65),(R u65 Z62 65)⟩,Z981,Z2064,(R u128 (R u124 Z3095 124) 128)⟩,⟨⟨(R u71 Z366 71),Z4089,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1205,(R u62 Z2341 62),Z3413⟩,⟨Z570,(R u30 Z1501 30),(R Z2589 u122 122),Z3708⟩,⟨Z798,Z1756,Z2786,Z3907⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4010,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R Z1044 u5 5),Z2140,(R u62 (R u30 Z3167 30) 62)⟩,⟨⟨Z453,(R Z4110 u100 100),Z453,Z453⟩,Z1233,Z2382,Z3505⟩,⟨(R u30 Z664 30),(R u62 (R u30 Z1519 30) 62),(R Z2644 u123 123),Z3778⟩,⟨(R u65 Z856 65),Z1844,Z2833,Z3928⟩⟩,⟨⟨⟨Z184,Z4030,Z184,Z184⟩,(R Z1124 u94 94),(R (R u107 Z2219 107) u123 123),Z3252⟩,⟨⟨Z481,Z4135,Z481,Z481⟩,Z1302,(R Z2459 u64 64),Z3582⟩,⟨(R u7 Z723 7),(R u91 Z1591 91),Z2677,Z3830⟩,⟨Z894,(R u37 Z1906 37),(R u128 Z2887 128),Z3949⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3974,(R u65 Z22 65),(R u65 Z22 65)⟩,Z924,(R u101 (R u71 Z2000 71) 101),(R u121 Z2941 121)⟩,⟨⟨(R u71 Z328 71),Z4072,(R u71 Z328 71),(R u71 Z328 71)⟩,(R u71 Z1175 71),(R u101 Z2307 101),Z3337⟩,⟨(R u91 Z531 91),(R (R Z1416 u27 27) u60 60),Z2554,Z3658⟩,⟨Z778,(R u101 (R u65 Z1698 65) 101),(R u62 Z2755 62),Z3885⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3994,(R u65 Z66 65),(R u65 Z66 65)⟩,Z994,(R u121 Z2096 121),(R u62 (R u57 Z3110 57) 62)⟩,⟨⟨Z387,Z4093,Z387,Z387⟩,Z1213,(R u62 Z2346 62),Z3430⟩,⟨(R Z595 u92 92),(R u30 Z1506 30),Z2594,Z3715⟩,⟨Z802,(R Z1761 u100 100),(R Z2800 u126 126),Z3912⟩⟩,⟨⟨⟨Z155,Z4016,Z155,Z155⟩,Z1067,Z2148,Z3225⟩,⟨⟨Z460,Z4118,Z460,Z460⟩,(R u121 Z1268 121),(R u107 Z2415 107),Z3512⟩,⟨Z682,Z1562,Z2648,Z3784⟩,⟨Z868,(R u37 (R Z1888 u5 5) 37),Z2856,Z3932⟩⟩,⟨⟨⟨Z285,Z4052,Z285,Z285⟩,(R Z1128 u94 94),Z2223,(R u128 (R u124 Z3297 124) 128)⟩,⟨⟨Z485,Z4148,Z485,Z485⟩,(R (R (R Z1337 u92 92) u94 94) u122 122),(R u128 Z2471 128),Z3614⟩,⟨(R u71 Z739 71),(R u30 Z1607 30),(R u124 Z2684 124),Z3854⟩,⟨Z901,(R u37 Z1915 37),(R u57 Z2915 57),Z3954⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3980,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u91 Z948 91),Z2025,(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨(R u7 Z336 7),Z4078,(R u7 Z336 7),(R u7 Z336 7)⟩,Z1187,(R u101 Z2316 101),Z3353⟩,⟨Z546,Z1490,Z2563,Z3665⟩,⟨Z785,Z1723,Z2766,Z3897⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4001,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1000,(R u121 Z2109 121),(R u57 Z3117 57)⟩,⟨⟨(R u65 Z421 65),Z4101,(R u65 Z421 65),(R u65 Z421 65)⟩,Z1221,Z2366,Z3436⟩,⟨(R Z620 u5 5),(R u62 (R u30 Z1510 30) 62),Z2618,Z3759⟩,⟨(R u1 Z814 1),(R Z1791 u43 43),Z2806,Z3918⟩⟩,⟨⟨⟨Z159,Z4021,Z159,Z159⟩,(R u30 Z1094 30),(R Z2166 u122 122),(R Z3233 u64 64)⟩,⟨⟨Z470,Z4122,Z470,Z470⟩,(R u121 (R u91 Z1276 91) 121),Z2436,Z3521⟩,⟨(R Z701 u94 94),(R Z1579 u27 27),Z2654,Z3794⟩,⟨Z878,(R u101 Z1892 101),Z2862,Z3940⟩⟩,⟨⟨⟨Z293,Z4056,Z293,Z293⟩,(R u7 Z1139 7),Z2241,(R u128 (R Z3314 u126 126) 128)⟩,⟨⟨Z489,Z4154,Z489,Z489⟩,(R u91 Z1378 91),(R u57 Z2497 57),Z3618⟩,⟨(R u71 Z748 71),(R u30 Z1620 30),(R Z2696 u100 100),Z3873⟩,⟨Z905,(R u101 Z1937 101),(R u57 Z2920 57),Z3960⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3985,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u91 Z961 91),Z2031,(R u57 Z2954 57)⟩,⟨⟨(R u7 Z344 7),Z4083,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1199,Z2330,Z3385⟩,⟨Z563,(R Z1496 u94 94),Z2567,Z3689⟩,⟨Z791,Z1728,(R u62 Z2771 62),Z3901⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4005 u100 100),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R Z1018 u92 92),Z2130,(R u121 Z3144 121)⟩,⟨⟨Z440,(R Z4105 u100 100),Z440,Z440⟩,Z1225,(R Z2376 u126 126),Z3469⟩,⟨Z641,(R u30 Z1514 30),Z2632,Z3763⟩,⟨(R u65 Z847 65),Z1836,Z2815,Z3922⟩⟩,⟨⟨⟨Z164,Z4025,Z164,Z164⟩,Z1109,(R u107 Z2200 107),(R u128 Z3240 128)⟩,⟨⟨Z477,Z4130,Z477,Z477⟩,Z1288,Z2446,Z3566⟩,⟨(R u7 Z710 7),Z1583,Z2663,Z3826⟩,⟨Z884,(R u101 Z1899 101),(R Z2881 u64 64),Z3945⟩⟩,⟨⟨⟨(R u7 Z315 7),Z4061,(R u7 Z315 7),(R u7 Z315 7)⟩,(R u7 Z1149 7),(R u107 Z2256 107),Z3321⟩,⟨⟨Z493,Z4164,Z493,Z493⟩,(R (R (R u91 Z1390 91) u92 92) u123 123),(R u121 Z2523 121),Z3633⟩,⟨Z764,(R u128 Z1652 128),(R u101 Z2734 101),Z3877⟩,⟨Z909,Z1957,(R u57 Z2924 57),Z3965⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3970,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z916,(R u37 (R u7 Z1974 7) 37),(R u57 Z2929 57)⟩,⟨⟨(R u71 Z321 71),Z4068,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u71 Z1169 71),Z2276,Z3333⟩,⟨(R u91 Z525 91),Z1406,Z2541,Z3653⟩,⟨Z775,(R u37 (R u1 Z1677 1) 37),Z2748,Z3882⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3990,(R u65 Z63 65),(R u65 Z63 65)⟩,Z991,(R u57 Z2070 57),(R u124 (R (R (R Z3102 u92 92) u122 122) u123 123) 124)⟩,⟨⟨(R u71 Z368 71),Z4090,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1209,Z2342,Z3424⟩,⟨Z571,(R u30 Z1502 30),(R Z2591 u122 122),Z3710⟩,⟨Z799,Z1757,Z2792,Z3908⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4011,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1051,Z2141,(R u62 (R u30 Z3178 30) 62)⟩,⟨⟨Z454,(R Z4113 u100 100),Z454,Z454⟩,(R u57 Z1244 57),Z2385,Z3506⟩,⟨(R u30 Z671 30),(R u62 (R u30 Z1520 30) 62),(R Z2645 u123 123),Z3780⟩,⟨Z859,(R u37 Z1873 37),Z2850,Z3929⟩⟩,⟨⟨⟨(R Z189 u100 100),Z4033,(R Z189 u100 100),(R Z189 u100 100)⟩,Z1125,(R (R u107 Z2220 107) u123 123),(R Z3263 u123 123)⟩,⟨⟨Z482,Z4136,Z482,Z482⟩,(R u30 Z1305 30),(R Z2460 u64 64),Z3608⟩,⟨(R u7 Z725 7),(R u91 Z1592 91),(R u124 Z2678 124),Z3831⟩,⟨Z895,(R u37 Z1907 37),(R u128 Z2894 128),Z3950⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3975,(R u65 Z23 65),(R u65 Z23 65)⟩,(R Z943 u27 27),Z2011,(R u121 Z2942 121)⟩,⟨⟨(R u71 Z332 71),Z4073,(R u71 Z332 71),(R u71 Z332 71)⟩,Z1177,(R u101 Z2310 101),Z3338⟩,⟨(R u107 Z532 107),Z1447,Z2557,Z3660⟩,⟨Z779,(R u101 (R u65 Z1703 65) 101),(R u62 Z2758 62),Z3886⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3995,(R u65 Z68 65),(R u65 Z68 65)⟩,Z995,(R u121 Z2100 121),(R u62 (R u57 Z3111 57) 62)⟩,⟨⟨(R u1 Z389 1),Z4094,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1215,(R u62 Z2348 62),Z3432⟩,⟨(R Z596 u92 92),(R u62 (R u30 Z1507 30) 62),Z2613,Z3733⟩,⟨Z808,(R Z1762 u100 100),(R Z2801 u126 126),Z3913⟩⟩,⟨⟨⟨Z156,Z4018,Z156,Z156⟩,(R Z1072 u69 69),Z2156,Z3229⟩,⟨⟨Z465,Z4119,Z465,Z465⟩,(R u121 Z1270 121),(R u107 Z2420 107),Z3514⟩,⟨Z685,Z1563,Z2650,Z3786⟩,⟨Z873,(R u101 Z1889 101),Z2857,Z3937⟩⟩,⟨⟨⟨Z287,(R Z4053 u100 100),Z287,Z287⟩,Z1129,Z2234,(R u128 (R u124 Z3307 124) 128)⟩,⟨⟨Z486,Z4149,Z486,Z486⟩,(R (R Z1338 u92 92) u122 122),Z2488,Z3615⟩,⟨(R u71 Z742 71),(R u30 Z1608 30),Z2686,Z3861⟩,⟨Z902,(R u101 Z1933 101),(R u57 Z2916 57),Z3955⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3981,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u91 Z952 91),Z2028,(R u62 (R u57 Z2951 57) 62)⟩,⟨⟨(R u7 Z340 7),(R Z4079 u100 100),(R u7 Z340 7),(R u7 Z340 7)⟩,Z1189,(R u101 Z2317 101),Z3359⟩,⟨Z558,Z1493,Z2564,Z3666⟩,⟨Z787,Z1724,(R u62 Z2767 62),Z3898⟩⟩,⟨⟨⟨Z87,Z4002,Z87,Z87⟩,Z1002,Z2117,(R u57 Z3118 57)⟩,⟨⟨(R u65 Z422 65),Z4102,(R u65 Z422 65),(R u65 Z422 65)⟩,Z1222,Z2368,Z3437⟩,⟨Z628,(R u30 Z1511 30),Z2619,Z3760⟩,⟨(R u65 Z840 65),(R Z1814 u100 100),Z2808,Z3919⟩⟩,⟨⟨⟨Z160,(R Z4022 u100 100),Z160,Z160⟩,Z1103,(R Z2167 u122 122),(R Z3234 u64 64)⟩,⟨⟨Z472,Z4123,Z472,Z472⟩,(R u121 (R u91 Z1277 91) 121),Z2437,Z3545⟩,⟨(R Z702 u94 94),(R u91 Z1580 91),Z2657,Z3801⟩,⟨Z879,(R u101 Z1895 101),Z2863,Z3941⟩⟩,⟨⟨⟨(R Z295 u69 69),Z4058,(R Z295 u69 69),(R Z295 u69 69)⟩,(R u7 Z1143 7),(R u124 (R u107 Z2252 107) 124),Z3317⟩,⟨⟨Z490,Z4157,Z490,Z490⟩,(R u91 Z1381 91),(R u57 Z2503 57),Z3619⟩,⟨(R u71 Z749 71),(R Z1631 u64 64),(R u37 Z2703 37),Z3874⟩,⟨Z906,(R u101 Z1938 101),(R u57 Z2921 57),Z3961⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3986,(R u1 Z39 1),(R u1 Z39 1)⟩,Z966,Z2033,(R u57 Z2955 57)⟩,⟨⟨(R u71 Z361 71),Z4084,(R u71 Z361 71),(R u71 Z361 71)⟩,Z1200,(R u62 Z2332 62),Z3386⟩,⟨Z567,(R Z1497 u94 94),Z2570,Z3690⟩,⟨Z795,Z1729,(R u62 Z2773 62),Z3902⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4006,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R Z1020 u92 92),Z2135,(R u121 Z3149 121)⟩,⟨⟨Z443,(R Z4107 u100 100),Z443,Z443⟩,Z1226,(R Z2378 u126 126),Z3470⟩,⟨Z644,(R u62 (R u30 Z1515 30) 62),Z2639,Z3764⟩,⟨(R u65 Z849 65),Z1839,Z2817,Z3925⟩⟩,⟨⟨⟨Z178,Z4027,Z178,Z178⟩,Z1112,(R u107 Z2203 107),(R u128 Z3241 128)⟩,⟨⟨Z478,Z4131,Z478,Z478⟩,(R u30 Z1293 30),Z2450,Z3568⟩,⟨(R u7 Z713 7),(R u91 Z1584 91),Z2666,Z3827⟩,⟨Z887,(R u101 Z1901 101),(R Z2883 u64 64),Z3946⟩⟩,⟨⟨⟨(R u7 Z316 7),Z4064,(R u7 Z316 7),(R u7 Z316 7)⟩,(R u71 Z1161 71),(R u124 (R u107 Z2259 107) 124),Z3322⟩,⟨Z494,(R (R (R u91 Z1391 91) u92 92) u123 123),(R u121 Z2525 121),Z3644⟩,⟨Z765,(R (R Z1653 u92 92) u94 94),(R u101 Z2736 101),Z3878⟩,⟨Z910,Z1958,(R u57 Z2925 57),Z3966⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
