import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s2305139 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3490133) (lf 57349) (lf 57349)) (node (lf 123708011454617) (lf 14362001487) (lf 123708011454617) (lf 123708011454617)) (lf 1613893) (lf 61029808365607)) (node (node (lf 24740957921293) (lf 3473791) (lf 24740957921293) (lf 24740957921293)) (lf 96218610196643) (lf 5436448781) (lf 130307497500845)) (node (node (lf 117108257235091) (lf 105563585773596) (lf 117108257235091) (lf 117108257235091)) (lf 4228243495) (lf 120960776315028) (lf 1729451533659799616)) (node (node (lf 32437673631771) (lf 13893025846) (lf 32437673631771) (lf 32437673631771)) (lf 12752183446) (lf 6107586587) (lf 3309863))) (node (node (node (lf 872488965) (lf 3375457) (lf 872488965) (lf 872488965)) (node (lf 55528088969251) (lf 125358553464916) (lf 55528088969251) (lf 55528088969251)) (lf 117111747289221) (lf 66528037642343)) (node (node (lf 1433745) (lf 1105987) (lf 1433745) (lf 1433745)) (lf 10920940888539839889416) (lf 1695823) (lf 7583965233)) (node (node (lf 7822230220957885309074) (lf 105564391079976) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 62125695672337) (lf 122060220711062) (lf 3457285)) (node (node (lf 85837127663781805736230924) (lf 15301640250) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 33539064438813) (lf 14832804045) (lf 3522861))) (node (node (node (lf 188423) (lf 3359083) (lf 188423) (lf 188423)) (node (lf 125905424130211) (lf 126459138850916) (lf 125905424130211) (lf 125905424130211)) (lf 8486466157489704943750) (lf 136904835916005)) (node (node (lf 10805715085) (lf 15436144742) (lf 10805715085) (lf 10805715085)) (lf 32438747504683) (lf 101553901350691461298487312) (lf 7986798679)) (node (node (lf 100615582834835) (lf 105564659515436) (lf 100615582834835) (lf 100615582834835)) (lf 3557187619) (lf 66526963769417) (lf 3522833)) (node (node (lf 10805829783) (lf 12885934144) (lf 10805829783) (lf 10805829783)) (lf 1564735) (lf 6510338141) (lf 3440955))) (node (node (node (lf 40134926016521) (lf 3506547) (lf 40134926016521) (lf 40134926016521)) (lf 8412490009117514285188) (lf 8560262138234951729288) (lf 7315742763)) (node (node (lf 46730922074131) (lf 109961363914776) (lf 46730922074131) (lf 46730922074131)) (lf 90673421184014633310388236) (lf 48933972369429) (lf 8523735135)) (node (node (lf 10330573015638421454856) (lf 12080144436) (lf 10330573015638421454856) (lf 10330573015638421454856)) (lf 12617949348) (lf 123709622493385) (lf 3522841)) (node (node (lf 35736342700049) (lf 16643981379) (lf 35736342700049) (lf 35736342700049)) (lf 4362477601) (lf 59930162520133) (lf 3490121)))) (node (node (node (node (lf 9518817198302440767492) (lf 3424599) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 8265006124671624773776) (lf 15301640271) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 46734143692805) (lf 108203214782563847118569510)) (node (node (lf 112711552966797) (lf 3211649) (lf 112711552966797) (lf 112711552966797)) (lf 127005338443943) (lf 7315628109) (lf 62129856929895)) (node (node (lf 86321931657349) (lf 116558702215196) (lf 86321931657349) (lf 86321931657349)) (lf 12819243183) (lf 1761367) (lf 3195139)) (node (node (lf 50031738707987) (lf 125356540198966) (lf 50031738707987) (lf 50031738707987)) (lf 34638710399003) (lf 53332555816989) (lf 3424553))) (node (node (node (lf 4630814725) (lf 3375461) (lf 4630814725) (lf 4630814725)) (node (lf 29140078370853) (lf 14228111444) (lf 29140078370853) (lf 29140078370853)) (lf 7822338331541218279556) (lf 66527500754985)) (node (node (lf 1433759) (lf 1695751) (lf 1433759) (lf 1433759)) (lf 92919941079177) (lf 909391) (lf 974899)) (node (node (lf 17044108140563) (lf 13892911144) (lf 17044108140563) (lf 17044108140563)) (lf 97318524526761) (lf 66526426882133) (lf 3522821)) (node (node (lf 8117414157133615939732) (lf 1032250) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 33538661785629) (lf 1826911) (lf 3391797))) (node (node (node (lf 1237127) (lf 3178861) (lf 1237127) (lf 1237127)) (node (lf 99517413531813) (lf 15435956326) (lf 99517413531813) (lf 99517413531813)) (lf 44535120453641) (lf 136904835915945)) (node (node (lf 14026940553) (lf 16644104312) (lf 14026940553) (lf 14026940553)) (lf 10994520702001000833058) (lf 123709085524113) (lf 1693419988264484952)) (node (node (lf 118209782161559) (lf 13892943916) (lf 118209782161559) (lf 118209782161559)) (lf 3691405331) (lf 103971162662587912732344344) (lf 3522835)) (node (node (lf 14966579355) (lf 14227767363) (lf 14966579355) (lf 14966579355)) (lf 34638576148527) (lf 1013431976714764448) (lf 3408193))) (node (node (node (lf 84122371432581) (lf 3408249) (lf 84122371432581) (lf 84122371432581)) (lf 1368103) (lf 745549) (lf 13355938164705535475754)) (node (node (lf 15944596496389) (lf 117657945423896) (lf 15944596496389) (lf 15944596496389)) (lf 103915460010125) (lf 51132995510293) (lf 8523817073)) (node (node (lf 88520954929289) (lf 116560312827956) (lf 88520954929289) (lf 88520954929289)) (lf 103366241058964) (lf 119311307448473) (lf 3375389)) (node (node (lf 88521357631641) (lf 13422420040) (lf 88521357631641) (lf 88521357631641)) (lf 106115557105825) (lf 13134550210374361710628) (lf 3244363)))) (node (node (node (node (lf 1597573) (lf 3178841) (lf 1597573) (lf 1597573)) (node (lf 87650737709102135901454371) (lf 917583) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 55531042021381) (lf 130857454854310)) (node (node (lf 253969) (lf 11275395112) (lf 253969) (lf 253969)) (lf 6715398561535624495238) (lf 15906513101) (lf 69826438324327)) (node (node (lf 117108257235077) (lf 126454307012636) (lf 117108257235077) (lf 117108257235077)) (lf 12819226791) (lf 103367511432038939215151174) (lf 3285391)) (node (node (lf 10604470418) (lf 12214845494) (lf 10604470418) (lf 10604470418)) (lf 11584834534455804051482) (lf 53332555702301) (lf 3195179))) (node (node (node (lf 10000375941) (lf 3506533) (lf 10000375941) (lf 10000375941)) (node (lf 55528894308389) (lf 14362214486) (lf 55528894308389) (lf 55528894308389)) (lf 1630279) (lf 62129454227497)) (node (node (lf 1140957193) (lf 14228185172) (lf 1140957193) (lf 1140957193)) (lf 128104447385737) (lf 1958095) (lf 1666396739890462770)) (node (node (lf 47830836387863) (lf 125355600674856) (lf 47830836387863) (lf 47830836387863)) (lf 97318390276241) (lf 53332287348761) (lf 3227913)) (node (node (lf 2214846487) (lf 13893107776) (lf 2214846487) (lf 2214846487)) (lf 106115557073053) (lf 53332690001951) (lf 3522869))) (node (node (node (lf 13745036271621) (lf 3408241) (lf 13745036271621) (lf 13745036271621)) (node (lf 125906229469349) (lf 1032304) (lf 125906229469349) (lf 125906229469349)) (lf 99135754527523827993837576) (lf 128108474212521)) (node (node (lf 1543675923) (lf 92369177608216) (lf 1543675923) (lf 1543675923)) (lf 11678351531) (lf 6107603027) (lf 16712007896)) (node (node (lf 7895918115861830975622) (lf 125355869110316) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 11363464594523139899412) (lf 136903762043093) (lf 3227927)) (node (node (lf 1318945) (lf 15033172035) (lf 1318945) (lf 1318945)) (lf 69823216705567) (lf 6913040483) (lf 3211591))) (node (node (node (lf 110512261111941) (lf 3539321) (lf 110512261111941) (lf 110512261111941)) (lf 56628003282983) (lf 876635) (lf 59930565189677)) (node (node (lf 46732801155093) (lf 10201464856) (lf 46732801155093) (lf 46732801155093)) (lf 8707709974640019669132) (lf 12544200348022960848916) (lf 8523751489)) (node (node (lf 119307817394325) (lf 126455917625396) (lf 119307817394325) (lf 119307817394325)) (lf 65424633159703) (lf 136904298930329) (lf 3490077)) (node (node (lf 123708011454623) (lf 123158724870216) (lf 123708011454623) (lf 123708011454623)) (lf 106115624206496) (lf 128108474179749) (lf 3440973)))) (node (node (node (node (lf 1597587) (lf 3244383) (lf 1597587) (lf 1597587)) (node (lf 93469629776035) (lf 1032271) (lf 93469629776035) (lf 93469629776035)) (lf 125908377215173) (lf 62129454243941)) (node (node (lf 647215) (lf 12214919222) (lf 647215) (lf 647215)) (lf 26940786663461) (lf 15906611405) (lf 7584211053)) (node (node (lf 117110136348821) (lf 94569274638376) (lf 117110136348821) (lf 117110136348821)) (lf 26941189365801) (lf 119311441649815) (lf 3350935)) (node (node (lf 51131384569883) (lf 1695802) (lf 51131384569883) (lf 51131384569883)) (lf 35738222026797) (lf 15101305045) (lf 3375405))) (node (node (node (lf 13221666949) (lf 3424615) (lf 13221666949) (lf 13221666949)) (node (lf 55528357404677) (lf 126458870415456) (lf 55528357404677) (lf 55528357404677)) (lf 98531217821735768159698950) (lf 66528037642313)) (node (node (lf 5435957257) (lf 15033491552) (lf 5435957257) (lf 5435957257)) (lf 1044928033423917192) (lf 62128917192777) (lf 8121147447)) (node (node (lf 47832447049751) (lf 11275321384) (lf 47832447049751) (lf 47832447049751)) (lf 864788446912544912) (lf 53332287332377) (lf 3260687)) (node (node (lf 6375596055) (lf 125357211287616) (lf 6375596055) (lf 6375596055)) (lf 12685058221) (lf 123710025162911) (lf 3506487))) (node (node (node (lf 40133852209157) (lf 3359091) (lf 40133852209157) (lf 40133852209157)) (lf 125905692565637) (lf 128107132035269) (lf 1049465172316979368)) (node (node (lf 10403094675) (lf 10201022488) (lf 10403094675) (lf 10403094675)) (lf 24741897609229) (lf 6107586579) (lf 1941693)) (node (node (lf 10330320810210796666888) (lf 11543756844) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 11363464594523139899412) (lf 123709622509721) (lf 3408153)) (node (node (lf 18143888220177) (lf 15435874371) (lf 18143888220177) (lf 18143888220177)) (lf 106115691372703) (lf 6913024035) (lf 3342663))) (node (node (node (lf 110512261243017) (lf 3359103) (lf 110512261243017) (lf 110512261243017)) (lf 56628540203047) (lf 13826097346) (lf 59930162339885)) (node (node (lf 46732801122309) (lf 94568469331996) (lf 46732801122309) (lf 46732801122309)) (lf 4228259887) (lf 119311307415701) (lf 8120967233)) (node (node (lf 972861642219094152) (lf 12214288438) (lf 972861642219094152) (lf 972861642219094152)) (lf 93696104730988573316399126) (lf 9150562459341049888920) (lf 3359011)) (node (node (lf 106113677893777) (lf 136352864600136) (lf 106113677893777) (lf 106113677893777)) (lf 680003) (lf 129757741613220) (lf 3375445))))) (node (node (node (node (node (lf 155653) (lf 3539285) (lf 155653) (lf 155653)) (node (lf 123708011454609) (lf 14362992726) (lf 123708011454609) (lf 123708011454609)) (lf 46734412161093) (lf 108203214782563847118798918)) (node (node (lf 24740957888517) (lf 3506559) (lf 24740957888517) (lf 24740957888517)) (lf 100616656707747) (lf 6241755205) (lf 15906480301)) (node (node (lf 99516339626131) (lf 13087506460) (lf 99516339626131) (lf 99516339626131)) (lf 91277957943850287122169894) (lf 118761551593620) (lf 1729448235124916288)) (node (node (lf 32437539397651) (lf 116560447045686) (lf 32437539397651) (lf 32437539397651)) (lf 12282282134) (lf 12765570287955625000986) (lf 3326247))) (node (node (node (lf 1409359877) (lf 3408225) (lf 1409359877) (lf 1409359877)) (node (lf 29140078338083) (lf 126458065109076) (lf 29140078338083) (lf 29140078338083)) (lf 125907840311429) (lf 62129454243913)) (node (node (lf 1695889) (lf 1597575) (lf 1695889) (lf 1695889)) (lf 10920940892388331929608) (lf 663631) (lf 111225344864161882050265136)) (node (node (lf 7822230220957683957892) (lf 13087604776) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 62126769446953) (lf 1777753) (lf 3482023)) (node (node (lf 103914654638229) (lf 15435874362) (lf 103914654638229) (lf 103914654638229)) (lf 35738221977645) (lf 14832803997) (lf 3522863))) (node (node (node (lf 319495) (lf 3391851) (lf 319495) (lf 319495)) (node (lf 99517413499043) (lf 15301738596) (lf 99517413499043) (lf 99517413499043)) (lf 1646665) (lf 128108608659657)) (node (node (lf 11879456909) (lf 917511) (lf 11879456909) (lf 11879456909)) (lf 32438613270563) (lf 123709085556937) (lf 7986798647)) (node (node (lf 118207768879251) (lf 11543273516) (lf 118207768879251) (lf 118207768879251)) (lf 3557187603) (lf 53332287234073) (lf 3358995)) (node (node (lf 12819112095) (lf 13422362691) (lf 12819112095) (lf 12819112095)) (lf 35738356244535) (lf 106389051217826615441096736) (lf 3522875))) (node (node (node (lf 40134926082057) (lf 3539315) (lf 40134926082057) (lf 40134926082057)) (lf 8412526037914533249156) (lf 8560262142083443769480) (lf 7449960547)) (node (node (lf 29139004465171) (lf 10201194520) (lf 29139004465171) (lf 29139004465171)) (lf 90673421238057828838834188) (lf 51132995625029) (lf 8523735103)) (node (node (lf 10330573015638421438472) (lf 13087703092) (lf 10330573015638421438472) (lf 10330573015638421438472)) (lf 12617949332) (lf 136904298930389) (lf 3195163)) (node (node (lf 53328528744465) (lf 16644595832) (lf 53328528744465) (lf 53328528744465)) (lf 11806208975238779502624) (lf 13134568226422340206660) (lf 3539273)))) (node (node (node (node (lf 1106053) (lf 3473751) (lf 1106053) (lf 1106053)) (node (lf 1335331) (lf 15302516836) (lf 1335331) (lf 1335331)) (lf 55530236715013) (lf 108203214782563297027211302)) (node (node (lf 774704907479523460) (lf 10200743943) (lf 774704907479523460) (lf 774704907479523460)) (lf 127005875314855) (lf 100344827939109294114897932) (lf 69826572574827)) (node (node (lf 99516339658901) (lf 117658213859356) (lf 99516339658901) (lf 99516339658901)) (lf 16040468655) (lf 48934106587159) (lf 3219847)) (node (node (lf 10404224882845128286226) (lf 126456051843126) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 33539064422427) (lf 51133398294557) (lf 3457321))) (node (node (node (lf 78582687194285503361908741) (lf 3391845) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (node (lf 24741763391493) (lf 123159664394326) (lf 24741763391493) (lf 24741763391493)) (lf 8412634141899923931268) (lf 57731273269289)) (node (node (lf 1695919) (lf 1105999) (lf 1695919) (lf 1695919)) (lf 128104447402149) (lf 1712335) (lf 811091)) (node (node (lf 30238247673875) (lf 116559507521576) (lf 30238247673875) (lf 30238247673875)) (lf 106114751783085) (lf 48934106603545) (lf 3547567)) (node (node (lf 8117414157133615939724) (lf 12885450816) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 106115557138605) (lf 53332690034775) (lf 3424565))) (node (node (node (lf 1368199) (lf 3211631) (lf 1368199) (lf 1368199)) (node (lf 95119098552453) (lf 136354877866086) (lf 95119098552453) (lf 95119098552453)) (lf 44535120437257) (lf 128108608430249)) (node (node (lf 11879587985) (lf 1032199) (lf 11879587985) (lf 11879587985)) (lf 10994736874783114616866) (lf 941365585509941392) (lf 16712007896)) (node (node (lf 118209782145171) (lf 116559775957036) (lf 118209782145171) (lf 118209782145171)) (lf 3959840803) (lf 103972048137830297584074776) (lf 3178773)) (node (node (lf 12819095703) (lf 14228676692) (lf 12819095703) (lf 12819095703)) (lf 34638576148511) (lf 1013431976714698912) (lf 3440961))) (node (node (node (lf 92918464454789) (lf 3449251) (lf 92918464454789) (lf 92918464454789)) (lf 30239321546787) (lf 876621) (lf 1941613)) (node (node (lf 29139004497941) (lf 123155503644696) (lf 29139004497941) (lf 29139004497941)) (lf 6936768500368374268044) (lf 12544200349672429731908) (lf 8523817057)) (node (node (lf 119307817394327) (lf 117659824472116) (lf 119307817394327) (lf 119307817394327)) (lf 1499191) (lf 136903762026649) (lf 3391773)) (node (node (lf 106113677910173) (lf 13893173320) (lf 106113677910173) (lf 106113677910173)) (lf 869299194305052832) (lf 13134568224772871192612) (lf 3260747)))) (node (node (node (node (lf 1204359) (lf 3359067) (lf 1204359) (lf 1204359)) (node (lf 11208532131) (lf 1695856) (lf 11208532131) (lf 11208532131)) (lf 97926090784102505085681668) (lf 127558852591782)) (node (node (lf 385041) (lf 11543830572) (lf 385041) (lf 385041)) (lf 8486285992611741450374) (lf 14832738501) (lf 69826438291503)) (node (node (lf 117110136316053) (lf 10469900316) (lf 117110136316053) (lf 117110136316053)) (lf 16040452263) (lf 103367511432038939215151126) (lf 3293443)) (node (node (lf 1286173) (lf 12885426234) (lf 1286173) (lf 1286173)) (lf 11584825526706189451290) (lf 51132995575837) (lf 3244331))) (node (node (node (lf 11074117765) (lf 3539301) (lf 11074117765) (lf 11074117765)) (node (lf 55528088969221) (lf 136353804124246) (lf 55528088969221) (lf 55528088969221)) (lf 56630687899719) (lf 66527500738633)) (node (node (lf 5435957261) (lf 14362001415) (lf 5435957261) (lf 5435957261)) (lf 792726454291169416) (lf 1712209) (lf 8523817079)) (node (node (lf 47832447000599) (lf 126455112319016) (lf 47832447000599) (lf 47832447000599)) (lf 106114751766673) (lf 48934106505241) (lf 3162383)) (node (node (lf 4228128799) (lf 116561118134336) (lf 4228128799) (lf 4228128799)) (lf 12953559213) (lf 69825364451415) (lf 3359031))) (node (node (node (lf 22541129293829) (lf 3441009) (lf 22541129293829) (lf 22541129293829)) (node (lf 125905424130181) (lf 16644030584) (lf 125905424130181) (lf 125905424130181)) (lf 99135754527527676485877768) (lf 136904835670185)) (node (node (lf 1812127763) (lf 94568200896536) (lf 1812127763) (lf 1812127763)) (lf 11678343330) (lf 5704933395) (lf 16712007896)) (node (node (lf 7896026205551422750854) (lf 126455380754476) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 1387141674136125476) (lf 119311441764505) (lf 3277079)) (node (node (lf 18144022470681) (lf 15033983072) (lf 18144022470681) (lf 18144022470681)) (lf 69823216672815) (lf 7181475939) (lf 3227975))) (node (node (node (lf 92919001391241) (lf 3187075) (lf 92919001391241) (lf 92919001391241)) (lf 56628540153895) (lf 12175328519692063703106) (lf 62129722662989)) (node (node (lf 29139004465157) (lf 136349643374616) (lf 29139004465157) (lf 29139004465157)) (lf 8707709976289488437388) (lf 12544200349672429617172) (lf 8523620417)) (node (node (lf 720660063086346376) (lf 12080513076) (lf 720660063086346376) (lf 720660063086346376)) (lf 11437512784544503578662) (lf 136903761928345) (lf 3522845)) (node (node (lf 88521223381137) (lf 125357748158536) (lf 88521223381137) (lf 88521223381137)) (lf 106115489988768) (lf 129757943210180) (lf 3244369)))) (node (node (node (node (lf 1597603) (lf 3277151) (lf 1597603) (lf 1597603)) (node (lf 1351717) (lf 1695870) (lf 1351717) (lf 1351717)) (lf 117111478853765) (lf 66527500755045)) (node (node (lf 9961593105864873607174) (lf 1105978) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 22542605918217) (lf 14832738445) (lf 62129856946257)) (node (node (lf 117110136283269) (lf 98967321215016) (lf 117110136283269) (lf 117110136283269)) (lf 35737416605737) (lf 122060287959238) (lf 3391749)) (node (node (lf 85835946946058649289785356) (lf 14227767354) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (lf 35738222026781) (lf 123709890928797) (lf 3391789))) (node (node (node (lf 13221798021) (lf 3457383) (lf 13221798021) (lf 13221798021)) (node (lf 55528894275589) (lf 15033303136) (lf 55528894275589) (lf 55528894275589)) (lf 127008023060679) (lf 66528037642281)) (node (node (lf 3288604689) (lf 15301640199) (lf 3288604689) (lf 3288604689)) (lf 1044931881915957384) (lf 53331750363153) (lf 8523800679)) (node (node (lf 84022336846697872777953286) (lf 98967589650476) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 864788446912512144) (lf 66526426865737) (lf 3293455)) (node (node (lf 6375858207) (lf 126456722931776) (lf 6375858207) (lf 6375858207)) (lf 12685058205) (lf 123160269275294) (lf 3522871))) (node (node (node (lf 40134925950981) (lf 3391859) (lf 40134925950981) (lf 40134925950981)) (lf 125906229436549) (lf 128107668971721) (lf 1117020816129196200)) (node (node (lf 84672462880915) (lf 105563317338136) (lf 84672462880915) (lf 84672462880915)) (lf 59927477723179) (lf 102157552558725185994768402) (lf 1810621)) (node (node (lf 84628054144109948558278664) (lf 100067638165556) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 1387141674136010772) (lf 136903762043081) (lf 3424537)) (node (node (lf 35736342732825) (lf 15436636262) (lf 35736342732825) (lf 35736342732825)) (lf 105565935485086) (lf 106993846205060452603936802) (lf 3375433))) (node (node (node (lf 7379382255801213173892) (lf 3383707) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 88858040197222780681601030) (lf 1679437) (lf 13429734148749317144652)) (node (node (lf 83418980732527781374738436) (lf 98966515908636) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 7449485359) (lf 121510330671253) (lf 7584096321)) (node (node (lf 972865490711134344) (lf 105565330604086) (lf 972865490711134344) (lf 972865490711134344)) (lf 105015642742935) (lf 6376104027) (lf 3211559)) (node (node (lf 123708011454621) (lf 13422805064) (lf 123708011454621) (lf 123708011454621)) (lf 811075) (lf 1892455) (lf 3391829))))) (node (node (node (node (node (lf 286725) (lf 3359063) (lf 286725) (lf 286725)) (node (lf 7084274890716363292816) (lf 15033172047) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 55530505183301) (lf 108203214782563847118798886)) (node (node (lf 42334217805837) (lf 3539327) (lf 42334217805837) (lf 42334217805837)) (lf 127004935774371) (lf 7315497029) (lf 130307430383788)) (node (node (lf 117108525670547) (lf 109961632350236) (lf 117108525670547) (lf 117108525670547)) (lf 11879702699) (lf 120960574849172) (lf 3162371)) (node (node (lf 50031738724379) (lf 117659958689846) (lf 50031738724379) (lf 50031738724379)) (lf 104465886920854) (lf 1810525) (lf 3375401))) (node (node (node (lf 2483101701) (lf 3514795) (lf 2483101701) (lf 2483101701)) (node (lf 55528357404707) (lf 14227996756) (lf 55528357404707) (lf 55528357404707)) (lf 125908377182341) (lf 62129454243881)) (node (node (lf 1302663) (lf 13422362631) (lf 1302663) (lf 1302663)) (lf 10920940892388331913224) (lf 647239) (lf 974947)) (node (node (lf 7822230220957885309060) (lf 109962437656616) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 62125695639569) (lf 53332287348821) (lf 3490053)) (node (node (lf 121508719730837) (lf 917562) (lf 121508719730837) (lf 121508719730837)) (lf 35738221977629) (lf 14832738461) (lf 3244337))) (node (node (node (lf 581639) (lf 3441003) (lf 581639) (lf 581639)) (node (lf 125905692565667) (lf 136354743648356) (lf 125905692565667) (lf 125905692565667)) (lf 44535120453701) (lf 128108608659625)) (node (node (lf 10805715081) (lf 1106032) (lf 10805715081) (lf 10805715081)) (lf 58827831877675) (lf 114912724066449) (lf 7986667575)) (node (node (lf 100615985504407) (lf 13087637548) (lf 100615985504407) (lf 100615985504407)) (lf 3959873587) (lf 66526963769369) (lf 3391763)) (node (node (lf 14966595743) (lf 13423370312) (lf 14966595743) (lf 14966595743)) (lf 69823350956091) (lf 1013431976714764496) (lf 3350935))) (node (node (node (lf 79791760533807327459983364) (lf 3252619) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 8412526040113556504708) (lf 8560262142083443753096) (lf 7449960491)) (node (node (lf 46731190509587) (lf 13892780056) (lf 46731190509587) (lf 46731190509587)) (lf 90673421238059478307602444) (lf 46734814781461) (lf 8523604031)) (node (node (lf 88520954929301) (lf 109963242962996) (lf 88520954929301) (lf 88520954929301)) (lf 12148048020) (lf 123709622493337) (lf 3244315)) (node (node (lf 53330676293657) (lf 1032259) (lf 53330676293657) (lf 53330676293657)) (lf 106115691421873) (lf 13134568226422340206628) (lf 3162443)))) (node (node (node (node (lf 1204357) (lf 3490135) (lf 1204357) (lf 1204357)) (node (lf 2617548835) (lf 15435874383) (lf 2617548835) (lf 2617548835)) (lf 55531042086981) (lf 128108608413863)) (node (node (lf 918820095555379332) (lf 10201653272) (lf 918820095555379332) (lf 918820095555379332)) (lf 127005875298467) (lf 14027432133) (lf 69826572574823)) (node (node (lf 117108525703317) (lf 123155772080156) (lf 117108525703317) (lf 117108525703317)) (lf 11745452199) (lf 52232775720983) (lf 3227907)) (node (node (lf 10404368998033204142098) (lf 12214730806) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 34638576050203) (lf 53332555767885) (lf 3506473))) (node (node (node (lf 10000343173) (lf 3424613) (lf 10000343173) (lf 10000343173)) (node (lf 55528357437477) (lf 125358687682646) (lf 55528357437477) (lf 55528357437477)) (lf 8412670170696942895236) (lf 66528037642341)) (node (node (lf 927837191354318982) (lf 1695879) (lf 927837191354318982) (lf 927837191354318982)) (lf 97318121824393) (lf 1695943) (lf 811059)) (node (node (lf 47830433718291) (lf 117659019165736) (lf 47830433718291) (lf 47830433718291)) (lf 106114751783081) (lf 53332287348809) (lf 3383707)) (node (node (lf 8117414155484147122316) (lf 13087801408) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 106115557138589) (lf 69825498701915) (lf 3473717))) (node (node (node (lf 1630343) (lf 3285391) (lf 1630343) (lf 1630343)) (node (lf 125905692598437) (lf 15436071014) (lf 125905692598437) (lf 125905692598437)) (lf 57729259970569) (lf 136904835899593)) (node (node (lf 7674638256168252833928) (lf 1106046) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 10994736881380318601250) (lf 1008921229322190992) (lf 2040040)) (node (node (lf 118209782210711) (lf 117659287601196) (lf 118209782210711) (lf 118209782210711)) (lf 3959840787) (lf 123709622509781) (lf 3162391)) (node (node (lf 14966579351) (lf 14362001475) (lf 14966579351) (lf 14966579351)) (lf 69823216705591) (lf 1013431976446263456) (lf 3547567))) (node (node (node (lf 92919001325701) (lf 3473785) (lf 92919001325701) (lf 92919001325701)) (lf 56627600613411) (lf 745551) (lf 62129722712165)) (node (node (lf 46731190542357) (lf 125354526933016) (lf 46731190542357) (lf 46731190542357)) (lf 8707709976289488486564) (lf 12544200349672429731860) (lf 8523817025)) (node (node (lf 119307280507017) (lf 123157382692916) (lf 119307280507017) (lf 119307280507017)) (lf 30239992635415) (lf 136904298930377) (lf 3440925)) (node (node (lf 106113677910169) (lf 116561655005256) (lf 106113677910169) (lf 106113677910169)) (lf 106115624304816) (lf 13134568226422339960868) (lf 3293515)))) (node (node (node (node (lf 1335431) (lf 3391835) (lf 1335431) (lf 1335431)) (node (lf 11476967587) (lf 16643981391) (lf 11476967587) (lf 11476967587)) (lf 117111747322053) (lf 130857387475110)) (node (node (lf 647185) (lf 12080021511) (lf 647185) (lf 647185)) (lf 8486322024707295297670) (lf 15906480325) (lf 110620845065368920025317422)) (node (node (lf 99516339626117) (lf 136349911810076) (lf 99516339626117) (lf 99516339626117)) (lf 16040583343) (lf 103367511405016791359471638) (lf 3318163)) (node (node (lf 51129505521691) (lf 1597498) (lf 51129505521691) (lf 51129505521691)) (lf 1548349) (lf 12839366271999406669900) (lf 3260715))) (node (node (node (lf 13221601413) (lf 3359079) (lf 13221601413) (lf 13221601413)) (node (lf 29140078338053) (lf 14362329174) (lf 29140078338053) (lf 29140078338053)) (lf 98530627489893313900199942) (lf 66527500738601)) (node (node (lf 2214731785) (lf 14362402902) (lf 2214731785) (lf 2214731785)) (lf 1044931881915957412) (lf 53331750395977) (lf 8121147495)) (node (node (lf 30238650327059) (lf 11275206696) (lf 30238650327059) (lf 30238650327059)) (lf 106114751733905) (lf 53332287332425) (lf 3211535)) (node (node (lf 6375596059) (lf 117660629778496) (lf 6375596059) (lf 6375596059)) (lf 12953559197) (lf 69825364418591) (lf 3408183))) (node (node (node (lf 40133315338245) (lf 3482023) (lf 40133315338245) (lf 40133315338245)) (lf 99517413499013) (lf 99135754527527676485861384) (lf 1117020816129425608)) (node (node (lf 82814444134824463330082835) (lf 98966247473176) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 1417261) (lf 6107619411) (lf 16712007896)) (node (node (lf 1253401) (lf 11543642156) (lf 1253401) (lf 1253401)) (lf 1387141674136125460) (lf 123709622509769) (lf 3293463)) (node (node (lf 53328528793629) (lf 15301640259) (lf 53328528793629) (lf 53328528793629)) (lf 69823216672799) (lf 6778806307) (lf 3260743))) (node (node (node (lf 110511187435657) (lf 3219847) (lf 110511187435657) (lf 110511187435657)) (lf 30239724199971) (lf 1695949) (lf 62129722662957)) (node (node (lf 46731190509573) (lf 10201579544) (lf 46731190509573) (lf 46731190509573)) (lf 1433647) (lf 121510599237829) (lf 8121098337)) (node (node (lf 7969714099905612644488) (lf 136351522422836) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 11437512784544503578646) (lf 9150593986187843240136) (lf 3440927)) (node (node (lf 106113677893785) (lf 126457259802696) (lf 106113677893785) (lf 106113677893785)) (lf 565315) (lf 129757943210148) (lf 3342673)))) (node (node (node (node (lf 873787397950718084) (lf 3293535) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 24741763391523) (lf 117661971955796) (lf 24741763391523) (lf 24741763391523)) (lf 125907571875973) (lf 57731273498697)) (node (node (lf 1187975) (lf 12885426183) (lf 1187975) (lf 1187975)) (lf 10920940892388331929636) (lf 15906480269) (lf 7584210993)) (node (node (lf 6641530511650192507012) (lf 100066832859176) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 26941055115281) (lf 122060287959190) (lf 3416479)) (node (node (lf 85837127537679366701088780) (lf 14362001466) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (lf 33539064504365) (lf 15101305037) (lf 3440941))) (node (node (node (lf 1105927) (lf 3506535) (lf 1105927) (lf 1105927)) (node (lf 95119098552483) (lf 136354475212896) (lf 95119098552483) (lf 95119098552483)) (lf 7896134315035445444742) (lf 62129453998121)) (node (node (lf 82209907429036952849055752) (lf 15301927012) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 1044931881915941000) (lf 62127843385361) (lf 8523800663)) (node (node (lf 84023517438318590189256710) (lf 100067101294636) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 3691421747) (lf 48933972287513) (lf 3326223)) (node (node (lf 86441664369572614550798358) (lf 12885819456) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 12684992669) (lf 122609909481630) (lf 3359035))) (node (node (node (lf 22541666230281) (lf 3424627) (lf 22541666230281) (lf 22541666230281)) (lf 6641602578041397330052) (lf 7969930299079227113608) (lf 1117020815994978472)) (node (node (lf 1220629) (lf 10201096216) (lf 1220629) (lf 1220629)) (lf 90671650296583557193433100) (lf 1744981) (lf 15906611389)) (node (node (lf 10330573015638421454868) (lf 12080070708) (lf 10330573015638421454868) (lf 10330573015638421454868)) (lf 103915996881045) (lf 119311441666201) (lf 3473689)) (node (node (lf 53328528777241) (lf 917571) (lf 53328528777241) (lf 53328528777241)) (lf 105015575691422) (lf 1876069) (lf 3408201))) (node (node (node (lf 7379454313395251101828) (lf 3408255) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 88859811084653856798556166) (lf 5436448837) (lf 15906676941)) (node (node (lf 86321931657363) (lf 100066027552796) (lf 86321931657363) (lf 86321931657363)) (lf 3154468903) (lf 120960776315076) (lf 1729451534196801600)) (node (node (lf 972865490711117960) (lf 13087719478) (lf 972865490711117960) (lf 972865490711117960)) (lf 104465886920854) (lf 6241869851) (lf 3227943)) (node (node (lf 106113677861009) (lf 14227767375) (lf 106113677861009) (lf 106113677861009)) (lf 1614019) (lf 57731273482279) (lf 3424597))))) (node (node (node (node (node (lf 548869) (lf 3408215) (lf 548869) (lf 548869)) (node (lf 8264866511433774596240) (lf 15034081376) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 55531042054213) (lf 108203214755541699262988326)) (node (node (lf 112711552868493) (lf 3178881) (lf 112711552868493) (lf 112711552868493)) (lf 100617059377319) (lf 5167947789) (lf 1957999)) (node (node (lf 117110136283283) (lf 13892812828) (lf 117110136283283) (lf 117110136283283)) (lf 11879702695) (lf 990910679573102740) (lf 3187075)) (node (node (lf 50029859659795) (lf 123157516910646) (lf 50029859659795) (lf 50029859659795)) (lf 104465886920854) (lf 53332555817045) (lf 3408169))) (node (node (node (lf 4630585349) (lf 3228003) (lf 4630585349) (lf 4630585349)) (node (lf 55528894275619) (lf 136353669906516) (lf 55528894275619) (lf 55528894275619)) (lf 8412670172896167502018) (lf 66527500755017)) (node (node (lf 1433735) (lf 13422878792) (lf 1433735) (lf 1433735)) (lf 97318121824421) (lf 778319) (lf 974931)) (node (node (lf 1237015) (lf 11274936360) (lf 1237015) (lf 1237015)) (lf 91882494649641645491191824) (lf 48934106603593) (lf 3514795)) (node (node (lf 6936696433977169445004) (lf 16643981370) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 35738221912093) (lf 1008927826794610844) (lf 3375413))) (node (node (node (lf 1122439) (lf 3539307) (lf 1122439) (lf 1122439)) (node (lf 125906229436579) (lf 15301853284) (lf 125906229436579) (lf 125906229436579)) (lf 40136939708425) (lf 136904835915977)) (node (node (lf 11879456905) (lf 16643981319) (lf 11879456905) (lf 11879456905)) (lf 58827831861283) (lf 123709085556881) (lf 2039929)) (node (node (lf 118208171548823) (lf 109962706092076) (lf 118208171548823) (lf 118208171548823)) (lf 3691405347) (lf 66526426767385) (lf 3490067)) (node (node (lf 12819095707) (lf 1695939) (lf 12819095707) (lf 12819095707)) (lf 69823350956087) (lf 8302034753247350751392) (lf 3375425))) (node (node (node (lf 79791760605864921497911300) (lf 3375481) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 8412526040113757855876) (lf 647245) (lf 7181459499)) (node (node (lf 46732801122323) (lf 116558433779736) (lf 46732801122323) (lf 46732801122323)) (lf 130304812916909) (lf 51133264076869) (lf 14093884494345342271550)) (node (node (lf 119307280507029) (lf 13893009460) (lf 119307280507029) (lf 119307280507029)) (lf 103366241058964) (lf 136903762026697) (lf 3277083)) (node (node (lf 87046201075363972919787536) (lf 1597566) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (lf 106115691421857) (lf 107598382910851810972958756) (lf 3195211)))) (node (node (node (node (lf 1335429) (lf 3539287) (lf 1335429) (lf 1335429)) (node (lf 2886000675) (lf 15436734566) (lf 2886000675) (lf 2886000675)) (lf 55530505150469) (lf 130857454854342)) (node (node (lf 918828891648401540) (lf 10470088732) (lf 918828891648401540) (lf 918828891648401540)) (lf 127005875364007) (lf 14832771277) (lf 62129856897071)) (node (node (lf 99516071190661) (lf 125354795368476) (lf 99516071190661) (lf 99516071190661)) (lf 12819226795) (lf 52232641470487) (lf 3252619)) (node (node (lf 10404369013426501148690) (lf 136351656640566) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 11584834534455804051498) (lf 53332555767837) (lf 3522857))) (node (node (node (lf 13221568645) (lf 3457381) (lf 13221568645) (lf 13221568645)) (node (lf 29139809902597) (lf 126458199326806) (lf 29139809902597) (lf 29139809902597)) (lf 8412670172895966150788) (lf 62129454227529)) (node (node (lf 1187857) (lf 14227767303) (lf 1187857) (lf 1187857)) (lf 128104984289445) (lf 1827023) (lf 679987)) (node (node (lf 30238650343447) (lf 123156577386536) (lf 30238650343447) (lf 30238650343447)) (lf 106114751766697) (lf 66526963769431) (lf 3178761)) (node (node (lf 8117414157133615890572) (lf 109964048269376) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 12953559221) (lf 69825498701911) (lf 3506485))) (node (node (node (lf 1122313) (lf 3375473) (lf 1122313) (lf 1122313)) (node (lf 99517145063557) (lf 16643981424) (lf 99517145063557) (lf 99517145063557)) (lf 99135754527527676485877828) (lf 136904835899561)) (node (node (lf 1204243) (lf 85772107743256) (lf 1204243) (lf 1204243)) (lf 96218878664867) (lf 5839167571) (lf 2040024)) (node (node (lf 6715326495144419672198) (lf 123156845821996) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 1482805) (lf 119311441764553) (lf 3211543)) (node (node (lf 14966841503) (lf 14362894422) (lf 14966841503) (lf 14966841503)) (lf 69823216705583) (lf 1013430876934635680) (lf 3227973))) (node (node (node (lf 110511187370117) (lf 3506553) (lf 110511187370117) (lf 110511187370117)) (lf 30239724216359) (lf 876623) (lf 62129722712109)) (node (node (lf 46730922074117) (lf 126454038577176) (lf 46730922074117) (lf 46730922074117)) (lf 8707709976289488486540) (lf 12544182333624451366932) (lf 8523751521)) (node (node (lf 88520954912905) (lf 125356405981236) (lf 88520954912905) (lf 88520954912905)) (lf 34638307581975) (lf 123709622395033) (lf 3473693)) (node (node (lf 123705863954585) (lf 117661166649416) (lf 123705863954585) (lf 123705863954585)) (lf 106115624304800) (lf 130307766132901) (lf 3342667)))) (node (node (node (node (lf 1335443) (lf 3178845) (lf 1335443) (lf 1335443)) (node (lf 11476983971) (lf 16644694136) (lf 11476983971) (lf 11476983971)) (lf 125907840344261) (lf 1908841)) (node (node (lf 647199) (lf 12080701492) (lf 647199) (lf 647199)) (lf 1384489) (lf 13758931085) (lf 16040706222)) (node (node (lf 117108525670533) (lf 10470015004) (lf 117108525670533) (lf 117108525670533)) (lf 1450033) (lf 103367511432038939215052822) (lf 3326211)) (node (node (lf 15944730714125) (lf 13422362682) (lf 15944730714125) (lf 15944730714125)) (lf 35738222026805) (lf 123709890928845) (lf 3309867))) (node (node (node (lf 11074183301) (lf 3408231) (lf 11074183301) (lf 11074183301)) (node (lf 55528894341157) (lf 125359358771296) (lf 55528894341157) (lf 55528894341157)) (lf 98531217785703672605851654) (lf 57731139051561)) (node (node (lf 3288473609) (lf 15033171975) (lf 3288473609) (lf 3288473609)) (lf 8560081976655523119240) (lf 62127843418185) (lf 8121147479)) (node (node (lf 47832446984211) (lf 136350717116456) (lf 47832446984211) (lf 47832446984211)) (lf 797232803100295312) (lf 66526963769429) (lf 3244303)) (node (node (lf 4228112407) (lf 123158187999296) (lf 4228112407) (lf 4228112407)) (lf 103915996946589) (lf 105784551419033653416149022) (lf 3473719))) (node (node (node (lf 22541666164741) (lf 3539313) (lf 22541666164741) (lf 22541666164741)) (lf 125906229502117) (lf 128107668906183) (lf 1117020816129425576)) (node (node (lf 10134659219) (lf 100065759117336) (lf 10134659219) (lf 10134659219)) (lf 26941055131685) (lf 5839151123) (lf 1941725)) (node (node (lf 13745439023113) (lf 136350985551916) (lf 13745439023113) (lf 13745439023113)) (lf 1387137825643986964) (lf 136904298930391) (lf 3375385)) (node (node (lf 35736342749209) (lf 15302418532) (lf 35736342749209) (lf 35736342749209)) (lf 106115691372719) (lf 7181492323) (lf 3293511))) (node (node (node (lf 110512261177481) (lf 3416479) (lf 110512261177481) (lf 110512261177481)) (lf 56628540137507) (lf 1679555) (lf 62129722466349)) (node (node (lf 46732801187861) (lf 92369446043676) (lf 46732801187861) (lf 46732801187861)) (lf 3288719399) (lf 121510599237781) (lf 8121098305)) (node (node (lf 972865490711134356) (lf 12080627764) (lf 972865490711134356) (lf 972865490711134356)) (lf 11437512780695877238806) (lf 8265118743802991411352) (lf 3178785)) (node (node (lf 123705863938201) (lf 13422690376) (lf 123705863938201) (lf 123705863938201)) (lf 581699) (lf 127558718357668) (lf 3195219)))) (node (node (node (node (lf 1089541) (lf 3318163) (lf 1089541) (lf 1089541)) (node (lf 29139809902627) (lf 123159530176596) (lf 29139809902627) (lf 29139809902627)) (lf 125908377247941) (lf 57731273498665)) (node (node (lf 1302673) (lf 12886007872) (lf 1302673) (lf 1302673)) (lf 89464347790445215167578120) (lf 8707854109071898083468) (lf 7584194641)) (node (node (lf 7822122132367603810436) (lf 11274764328) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 62125695672361) (lf 118761685827734) (lf 3449251)) (node (node (lf 85837127663781805736280084) (lf 15033172026) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 33539064504349) (lf 15101304989) (lf 3457325))) (node (node (node (lf 73735) (lf 3539303) (lf 73735) (lf 73735)) (node (lf 99517145063587) (lf 15033417824) (lf 99517145063587) (lf 99517145063587)) (lf 8486430125394151096454) (lf 66527500509225)) (node (node (lf 9731940489) (lf 15435874311) (lf 9731940489) (lf 9731940489)) (lf 1400875) (lf 101553310987325458780586000) (lf 8523800631)) (node (node (lf 84023517546408279781031942) (lf 11543199788) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 3959857203) (lf 66526426865689) (lf 3440913)) (node (node (lf 10805829787) (lf 136352327729216) (lf 10805829787) (lf 10805829787)) (lf 864795044384964764) (lf 1843297) (lf 3391803))) (node (node (node (lf 40133852274697) (lf 3473779) (lf 40133852274697) (lf 40133852274697)) (lf 8412526040113757855906) (lf 8560226109437932765320) (lf 7449976939)) (node (node (lf 15944596496403) (lf 13087473688) (lf 15944596496403) (lf 15944596496403)) (lf 90673421238059478307651620) (lf 48933972369477) (lf 15839494332)) (node (node (lf 10330573011789929414664) (lf 105565196386356) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 103366241058964) (lf 136903762043033) (lf 3490073)) (node (node (lf 53330676293661) (lf 1597552) (lf 53330676293661) (lf 53330676293661)) (lf 1581121) (lf 57731139264581) (lf 3457353))) (node (node (node (lf 1155085) (lf 3441023) (lf 1155085) (lf 1155085)) (lf 88859811120685952352403462) (lf 7315529805) (lf 15906676909)) (node (node (lf 99516071190675) (lf 10469457948) (lf 99516071190675) (lf 99516071190675)) (lf 4228243499) (lf 990910679573102740) (lf 1729451534196670528)) (node (node (lf 1269787) (lf 109963377180726) (lf 1269787) (lf 1269787)) (lf 12752183462) (lf 6376087579) (lf 3260711)) (node (node (lf 123705863905425) (lf 14228774996) (lf 123705863905425) (lf 123705863905425)) (lf 1630403) (lf 61029942616103) (lf 3473749))))))
set_option maxRecDepth 524288 in
private def p2305139 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x23ac47986f50cf51bfe335858505aa064c33d85950b7e1bd437f8937124a24ac498856b1627193436a46ff8dfe27b44f989f90ad62bb237fc7f70dfe194458947f78ae615a451346ff857605ec37f83390152082237fc3e90dbd180645889ff015914362c784cf09de1ac4294850d0c021b9c37f4703824e09a4048809300a2014c578836f06da000400184db027a11a428480b7016a01540128023004e008402780050fee15f457a870b0ef609f42fd870316322c9c4788b2b92e62c444fb4b278ba219d430c82e5164a179a58ccb1906d2258c4b3889712ca246c444c96f12d2110420c86510ad21182381c0530002024c002812704d202440288af106de0db400184db027a11a40278021004e008c0128055016a02dc3fb857d15ea1c2c3bd827d11120dc42c784cf163a174459386750d62216439687f909de14a43814b29938a229c5314b2785ca17ac592c79d164721ac4164b21932a226c00e4b1d96322c744b28b1f92be2c0c4b64b1d95ee24944d789f316370ebc58bc25106c12bde2358b010bfb24bc2fe8af688d728dc2358af78ade05ea3fbc1a10eda1dbc38f87230ffa1e7c1728af90fee19d44788973162227144538925135e2bdc4f64b118a1628923fbc66b16320da44b2891b12de25a420c85078ca217ca1b4c549124a26bc4f689f3075e044c128836888d726e41008a3688d302dc05a805300aa014405780930122009401180270042013c00f8005000611a423585070742063c1668767109a1e52283cb110e3a1f241f1850706a21eac38f876d0f3a1fda588c76b0f361fde0d0848905c9141e23d87f705ca1e7c391876f034216142c88593162e177428388e711b6237c44688d111aa2bde1d78ac68a0f141c5888af68a0f2c6c4e289f113da10ac2b281130a0d2c6e2858a1f13662c0e2b78b02962f2c5c58cc8e111da234457fc65115fd2c5e57b8549162325a44af896d0ad22c0e100817a95ef27ac4d789f113da132c2b282010b9d1fde33c867709122c0c0d0876d0e3e1ff427985230a522c4226dc091012601440298af106da02dc05a8095004a008c0108007000a000c000874d0e9e1d443a987070e161c3c38887630f221f9c3fb88190efe09f45798471031e2bd41d08091012601440298af106de09a409380b7016a01540128023004e008402784db03421dac3b6876f0e3a1c7c39187c90ffa1e7c1f182e50cd619e433b8af7160613cc2918537162325cc4fb8b11162a24c43268936962b2c04589c65314892c4657d8b0f8daa24da586c6d114892c0e4fb89730a9223c257bc269024e2bdc279852313ee23c44b9817b0bfa2bee5808a4295ef27dc4b9854911ce236c57b88ea95f3133c2784af78b321c061d786de8bfb2484100892e8a93142c5108b011255142e089856902f1136e44388110122024c028805315e20db41b8836f017202dc05a8055012a0094010804f000e000c2c284890b22164c17287990f361cb438e885910f21f24428886907c6152426d850f0a1617f4373868d0bfe2bda2fec8870bfa1b2437f45fd910e17f431087008bfb221c37f454984d2049c57c85b70a921ac42e886010bfa1b9c3648afb16052c16584856b13f12c0e47088ed11e6193457f4afb960a2c0c57d8925161727cc32789f895f72bec5108b071613044c0bc4b078ae615745194b0592d225ac572897496072c0c57fc8ed11a22bfc46a4b03948e2bec4928aff12c92bee57e8b0115f624aa580c65115ff094415c4afd92d22bee2b4850109fa044c20c896e95f32be428686b10c0217f435186e70e012be635886010bfa1a8c57bc6c90e0511c6238818505992bd63f38763012a02440038003031e0b142394af387520d443d5871f0eda1e740d082e5091215f4330847295e300140018001027609ec3a9884d0efd2bbe32086ca95db193c36a4aeb8cfa17e4574c4930dbd2b9e545878495cb15443674ae38f6621ec3ab4ae1813611cc39a88750fcd2b7e1bf83830396054256ec56315b12b6e37989fa95b316642804ad78c821b3256ac56b0da12b4e083836295a3095c1b04acf872a0d8241cc86b10712b360898acb875e0d8a3ddc72b0f752b2643d8878958f0d841b1810714c52b16123825b00392b0e20f847890ff21fc404c86b10112b0633e84788f631cac3d84abf82be2af63d48abb90ee1d6255cca9f0f5d2ade0808500956b21643584ab383da02b2558c21b0be92abe04d80670e6621cc3974aad8fb21cf604d87190e792aae1148352955308dc1a94aa7842e0a52552c7b10d921cac4384aa384620d4a550c55f13dd2a7e3938800953b0cfc1aa4a9b899e27ba10ac2f305de08541694a9990ee1f2254bc56b0d9d2a56545886695270ebc1f64a918d86174411682730bca1814547c829151b21ec41a4a8b90f61eca544c01d0526035c1c14a87801a005c1304a8590d61f2a541c1a1033e020c0c181811503002404d870910ea1cd253fc00914fb1c3c3864a7b8f5a29e642a882e94ef0cf41aa4a758b4211e2539c8770ff529c62ce847894df0024239870d10ca1fa2536c71f0f5529ae43b886894d31ecc1ba4a6790d2299643b87a894c708fc127801c94c30d841b18a5f849e297607f801c94b7169423c4a5984f21a3c302452f8a4614bc2a089ef143a295e20c84fc94ab2954520862114852956316861b1491) (ReplayFast.packedGroup 6 0x185c325865312e225d42e885e910561c7443486c90a4614dc0bd820112d92d0e15c82b30c2e192c329832f065226ec4df89b1113e02b42e885e910561c7443486c90a4614dc0bd81ef136d2d064a0893b128a224c59c8b3f94c62cf607f80da96771c7c3b681a09673252444982b90566185c3258653065a254c4ab8795815a17440f685e902f620ac291838b8e3a21a436440b985b60244049805100a62bc41b6836f016e02d40128023004202e4586879512320e2c4984b378ad222444918179020200741228218871724841ab87ab0e3e1db41c585850cfe2cd61d986de871706841c5891e8f2b008c01280b5016e0244049805100a62bc41b7836d01722c3416d826900aa013c3ca88e111a623b446d832f1667093432882b68f2b008c01280b5016e0244049805100a62bc41b7836d01722c3416d8269024e0154027801f0f2a1432586c3a5161a0d4453287c88a1b2c642868b2f965e0934120894b128a224c5964b318ad22c7a597c951117a275c510823d165b15a400e8b1f820205e258ec4190bed1e5605c82db0122024c028805315e20db41b78269016e02d402a80250046013c1ab87a90f5e1c7439387c910022c343ca8b19935e27cc4a3832f049a0aca586c3a507c51e5609380af0046009c027879515ea194457fc24d1282224c4a482bb065a02b40f6817b0a4615bc57ec4f30b1e253a57ac9b912a20cbc23582bb0b1e194c279853714891e56027850d8f2a143254cc8750f21152633f85f48a1b26e454c895081730b6c048809300a2014c578836f04d2049c05b80b500aa008c010804f01721434492892b1262234448d85690832044c281450d8a1a238446988e711da1064328824d0bed143657a850d08e216142a48af315f31bdc4fb45498a922bf257acaf5135e1c0c54c894695eb152426d895f12762a6619782b281730b6c15f805300aa02bc00f80b9124a24644988a9912352b461cd891e9533095c0c983b90cfe0bc40468879882e17e2411c9210ed70eac1b040b985b609a402a804f0ed602e240cc8f10dee23ca3f2c4ef06d329cc43440b986d20b6c1348127016a014c02a80510126008c0138021009e001400083bf01722be413e87fd0ef61c7c385876d0f2206841c582c88ed71dac4b28703128e1f1e1dc83608ed7136c3b5896f0f2b194415c477f8dee25ca3b5cb010572221c332c6f7148514361cd850d132d11c60d083e315321daa05cc36904d2049c05c80b500a6015402880930122008c0138021009e0efc57c87f90ff61ff4396871d0e3e2164411876d03420e2c3f2436985b60244049805100a62bc41b8836f04d2049c05b80b500aa025401180270042013c00380050006000409e874f0ea21d4c385870f0e221e4440c877f0faa0b24165847104fa10d41c585d70cca0da41f187c70f921cb438e883510f21dac30181a10b1e16dc37389390bce136c38145e78c2e0ae226dc4db12de093449d44db960209244a8436986d2248448c8931123611a61d58ad086d30efc1b48af4877f163c58e436983421da43b6872d0e3e20d43fe860309e6185c15c870305760da44af832f12750da62918af7160214dc58642db8122024c028805315e20db41b8836f04d2049c02a804f000a000c00084db027a142423483bf07520e9c1d0819905b6247c40b870b0ef609f42fd8aff06d223642e880b9016e01540498091004a009c027800500062cac30c85e7105220ac396871d10b221443518689059a1e543888767031e1604358488992ea142c513436995ea0da44b18967112e22244b24aff817202d4029805500a2024c04880250046009c0278af90ff21fec3ff872d0e3a1c8c42c8823105e1f942e885ea8fcb2bc41b6837104d21f9457ac8e110932bfc4764817812600143c8847115e91f964cb81270fca2bdc58f47e5899e001400185250b8616ac0c787670e221e5416685d70d6119ee2b986d48b2b25d45808a448a1b2684580895c877f049c1348091012601440298af106de0db4000800309b604f423482d506e2064c05b80b500aa02bc04a80250046009c010804f003e001c002850d07be0f8c3e387c90e5a1c7442c876b0f361ea40d082e506a216142be866b0cc22bd4239870b0fca1dec383827d102e212433d85d1164e1bfc2ca85bf0df20efc47988e111ce234458ac567160b194c36a43bf95e61fdc58287f7077e194c52743bf857205ec0bc8209014a0efc585c50b047e03fc584c9cb00391bfe26786b08cf70b5437f867b0df61652582c92b1612246a579c965160a27b237fc66b0b0a0f7c0c9858f0cf61bdc37f88e111da234447988eb0ca2297e2b686d48dff1bfc492892f126224dc2b78b128dff1bfc5858887962a19444b746ff85721c0c37f85730ade28f2381c96504a227ca37fc2bb057205e419c80a70dfa2c041dfc3bf0dbd1bf64b789d7047e297a286c12704d20244049805100a62bc41b7836d0002000c26d813d08d20dc405b80b500aa02bc04a80250046009c010804f000e0014381835115e61e9c3d587ad0f5e1f943f387ed0e5a1c7c39187270e0e1c2c38a885910f21db43ce882f1002205c42488870ef61e5c0d082e504fa11c4330850d0ba22c9c2f486b10bfe186c28786e70df914362fd850904d2049c28686ff11c2239c47688df111a239446884190ca2110423085610ace)) (q (ReplayFast.packedGroup 6 0x27d42e885e908e320ac38e87c9159e0f8a164c2c90c2e192c32984710dee25544b988c51426292412485d1056617a4194882b015a1c7443486c90df2148c51d884983de05ea238ca4b0ba217a4415871d0f920f8c1cd89a685930aec15c84710dee0b244a28893167e24ea238c6650652092411e896312ce225c4ba801d015a15cc0bd817903de25b44ae839b020211c42c789688ccb2514449893b15f6255a26dc023004a02d405b8091012601440298af106de0db4586826900aa013c26d89f30e060ae44fb864f0dee27e226dc023004a02d405b8091012601440298af106de0db45868269009e136c44386510cc9136e02782690046009405a80b70122024c028805315e20dbc1b68b0d09b60ae205cc01f009e00840138023004a02bc028805500a602d405b812702fe09a4048809315e20dbc1b8836d000a0b8405c884911c2234c46d832f166623b41ab87ad0e4620bc57a82ba96731bac47a4b2591e21ba447a4af58c2e192c2f485d111dd21260278021004e008c01280af00a2015402980b5024e05fc134809101262bc41b8801f016e0dbc1b6800505c202e442483570f521eac3d687af0e3a1c7c391872710d21db4417880115ea26bc4a3832f0576185c2f485d113ea19244fb89f90d92148c37a817b040227c258cc43b0c252bf62c7853709e52bd657a86170c96194c2f485d11492292c4dd86c90a461bd40bd820114712bd61a782b905762bd44d689b1113e250411e8329003a02b457e8b3113652bf657e85230ade13cc2c789b695fb05ec0f789b70b1e264c1cf81a095eb0cbc196889312922bf4056894b03da15a40bd4849809e00840138023004a02bc028805500a602d4093817f04d202440498af106e2007c05b836f06da001417080b906ae1ebc39388011632007c02780af00aa049c2868023004e212457a4b0f827a063c57fc74f10ea1d8a424c65115fe0ae205cc0b911a6236c5a288d4817302e45a08b4685c31e44170879b874e0f8c16e87c90f2b21dc3cd479187520d4416e83bf877e1eaa170c79111c2235442482e10ca623c458788f285c3223446f82b914c623c417088e7020e036a170c67505c21e7438f882d0ffa2c3c47985eb0d5613bc29186d08f2302e43c889650f2a194c4b98b0f12e91e564af889712ce25cc15d8b0f065a25d4056857303da05ea3c8c795138a27ac45389af05b6185c3c889f695a32c9453147918cea1e423cac795047e2b4430b87910cea26f446289df003a2c961d78b1095a308fc15d8ad1161e06644d6889f167d06661968198961f19d43168790833323144ef8a1303312b4611f8ad1135a227c4df8afb94c615cc07f817895a30cb433d88c913c6285c0ccc19900391e5615982b90c2e192c3298ad10f2219d44de832d0f291e463c885ec8f2b2314509879514912b465258a4f0ba219d42f48791964a0b821dfc86b0f3902e605c8967112e25944b7895f0ca225cc15d832d015a07b40bd85730ade165437a896c817302e44f588a7135e27cc38182b305720cb430b864f015a27e40f6817b02e6148c08989ed077e13cc2f3c3690d9102e65808afb15ee22f44eb8a0b137202e416dc2b90576298c196819981fe02b40f6817281731bd444340058122024c028805315e20db41b780b7016a0154012802300420b6c05c85e7124a23445878b0d123600142b4811315a211c42c28500800b0b6c05c85e7161e014c0498b39004a009c0028001125606642f485eb0cc20b2c3c8870b0ef609f430c8934961f014c02888d112320154492809316720244578836d004a008c013801f000a00045a9891b06ae1eb45a18723125620bc2b485e90bd6185c33082cb0f221c2c3bd827d0c362c3a5a9c9211122248c1d5882304860074588c0ff06c5179e049805305b602e4048805115e20db41b78269016e02d402a80250046013c2f388e111a62c4446d8b0d16a3235412482b9169b194c40c4b1180a2234c0498053167209a40128023004e013c1978b4511aa0d5c3d68723105e17a430b82ba8bcf024c02982db017202440288af106da0dbc1348127016e02d402a80250046013c00f85e716a22c345a48b1112ca27b4089824906c92c465888b4d05712c4632988890dee2c444b94b499692251a5a8c09300a62ce41348055004a008c013804f003e00140008b4706ae1eb4391882f0bd217ac30b866105961e44385877b04fa186415d8b4f92aa0cbc4de4b47968e2d245a5832f05662d36124823d12c6225c59689689697257c28589b2969324ec285894a8bcf024c02982db01722ce4048805115e20db41b8826902fe049c02a80af004a008c013804f000a00045a18357168206642f485eb0cc20b2c3c8870b0ef609f42f3861905922d244a342c9849225ca0ccc2db0122024c028805315e20dbc05b80b50046009c0028003000220ac417871d0e461f243ff83e30736066416484f10f22133c385874f02792d2649d894511262d2459f82b89693194c4aa86f712ad2d065a08b47935e25944a38b45865e09241594b438126014c59c809100a22bc41b68371004a009c002800300021e9c3d6872d0e46216441785eb0cc20b2c3c8870b0e9e1bfc09e4b39800a00042e885d304fa0b2c54c877a95fb13742ee819312822ce41328017024605cc0bc82010a462bf25a0cb41168609244af832f0576) (ReplayFast.packedGroup 6 0x1cb450789810f661ad45bb4b7396062d5c2358b731713261c51c833d0ba22df25b9c79b073e2d5637a89a488d711ac52086b509112cbe19782d5057a0aec11e804b16e62cbc5c38b8916aa18042ae81ed143a1adc5c68983171f0f641f84b8d867a0d5c3d3872d0f660dcc1e08b8b87660faa5c4cb5105122e025c3c56916622e1600e8b8387fa0ffc2304b819306288c5bfc33d0ba2186c5bec35716f729ec2f44b73865e0aec02582bd049a2c0c26e8b7316aa148c2ae8b75015a2de451584cf09de200439387af16f60e7c4cf4b7b86b20cfc4cf4b798f362bf45b8839f0ff20f041ec872d12f21ecc35c8b77867a0dca5bac475138e12ac256842f08bd2dce15d8b0316a20a241888b711472261c19e83570f5a215423585d10c3620bc2f44b718f360e541f64b6d9606179c124876a96d70bac176849d01190e260278127160602e419780b5015e009401180270042007c1c48b6b0c2e192c3288653148a285c4648a3d149617442f4882f0e461ffc58787f716da05ec11e81ed05660a040564b0f816a014404880250046009c010800300022cec2c784f1073e16042678b0e96d7049c19782bd057608f40258b6b0fee2dbe36a8b6d93c62cb45134b6b960619ec51e8b3b16cf0e7c4d34389809e049c05c8005016a02bc0128023004e008400f8b6707112da641788550ffd2d9e32989751192278c1b6438996060cbc15e82bb049a08f4124804b12de258c4b68975003a15cc5988b5512d22d44144858f12b625c43618b67105220b4417872d0e3e1c8c3d9876d0ffe068427886af06e60e244ae4b678ba217a430c897296cb05ec0f680ad16af0a1c5ab4b638c9e19244f989f7164e27d25b0c28306f92c161a78b0496bf0c245aec1c301592d6e1fe83ff08ee271c266845c96b30a0c1c14b5787ae0df25aac17b03da2d040564b5387b20e025a8c32d16930a1c15d4b478e461eb25a0c4ab095a118a59dc58f161b06843b6871f0f561ff41ac86af09e11e6e3cd8afc8ee7200c0d0872b0ee52b3e42a879e8173015405c89c5114e26bc4a383e9159d2c164e288a7159f25941b6c3af104502e609380b500aa02bc01180270042013c00f80b912822c0c4a78acf06da194c5824a6b94d620aa1b6c9411606253c4a4889306da2c164ab86f512a90db62b9879106d92bc619680ac959f2c0c4a78893128a0d3c0498b4912ae2bf42c787fd0e3e1db40d08a61872a208a05cc005024e02dc05a80af004a008c0138021009e007c05c83e912be2c0c4b68a6112de2b3c0cc865312e61bd44ba4ad190ee20aa567cb0312da225c4b3832d015a25cc0f6817b0ae615a42ae897512d225ac31686b70911298653087679606179e4b686f512e5122629b85e715f90fa600280b7016a014404a8091004a008c0108007000600041d4835b0f4e1eac396871f0f661db43ce81a105ca0b742be84890cc211cc40b87eb0e161c443a78767027604f40c786c507d129863c8897486db05ec0f680ad065a066615e82bb0426099205cc36d017206643258a6113be276c59383a1132929865308823118a230459383a1113529861ca83af137a2c9c4dd482394c211c611f836085b7293c5258b270742269a0ccc19907fa0ffc23b89c708c2117c2b784cc833305fc1b680b908e20b6c00a804b113e0aec0cc836f8dd2233216dc50b069e0dbc5a589ff05b62b441b2836101fe0e54512801d164e0a14511436f82fe2cfc15c82bd06ca0d8407f8395003a0a0c142836f12f626ec35c85d10c3617a4414882d0e5a1c7c3d9879d13260b741f4c345071a0dca1b7c39506de0fa40bd856f14722c9c51d447188e219ec4644471967e11c23cdc7fd0b1e2cea238c2b906ca0d8407f8395003a0a140498a4f164e292a1b7cafd0b1e1ff438f876d159e06821b6cb010ca2094415e830706720b861d78360817311ac0498a450dd6291a049c5731609001609380b7016a014c02a8051012602440128023004e0084027801f15e20dbc1b680050172249446882e1161a246c3cd8919104624c45a087550c2e224449189370ae6191c0bc893301fe174400e85e9048611c25a0c05300a2234402a892516821d5637b89348e2b1c543aa4b3788c61184246842e9047095c2a4864d06e324d437b893685c3014c02888d100aa2494048809315e20db409380b7016a009401180270042013c00f82e112320dc448d882312620d5c3d68723105e2cdc30b85e90ba224cc3238887926a221c49b4b37966e2d025a1ca750dbd2d0633d89369047014c00f804f004e008c0938091012601445788055124a23441b8891b06da09a4057802510452cde443893495f714a457ac4cf09dd221e3748938904724844488929124617f43c8893706ae1ebc393880115fa24ac2b48b3702f605e40f68101015a0b3c00e47918ae62c4a1b8c5fd06e224dc26dc6eb12710dc644889230ae6208c0bc824314b90b863c8891b0a1617f4495858f05c20b740d0879f10aa1dba170c3a1123d0b261b0836301fe2b1205cc0050122024c028805315e20db41b8836f04d205fc09380b7016a015405780250046009c010804f003e0b8405c8b0d059223845a888d28593008c01280b5016e0244049805100a62bc41b7836d161a0dc4134812700aa02bc0138021009e007c26d82c912ca251c12482b90c2e27dc37b89f90c92))) (q (q (ReplayFast.packedGroup 6 0x2c2a20cc56908322c74120801d0202140a424c56f167d0ce605c801f009e009c0118025015e02d405b812702fe001414a833910921dfa5bfc967060e2de605681ef167f1be44b648498a162dac2b7855d16c62cfc15c852310921be450f48498df228ac267882306ca212407f828300392dae2ee850b16ea05ec0bc80ff1706298c00e82b905022dac0f780ac96d7177400e8b3705060a1421886f9130e28e430dc6b90c3617445b88a8f0c0d2d8e37c89d290930e5437c84ef130e1fec38e87c907c60f0c4cf4339852a02e409380af009e1dfc1ef884916160ce45804b0b94161be451b856f02f605e40f786fd015a0c1c15c4849857a2c2c128856f0ccb1be451b4295817202dc05a8055015e009401180270042013c00f82950cca229c32988c88ccb19944e2896513f2208c1ca8b630772251a332c617024e192c3288653149e292c5228a1712ea22242e882db0bd2255c416882f0e3e1c8c3b687ff0ee605ec3328329015a07bc42447738a462bd4583466584920acc4f18a17032605ec0bc80ff003a0a0410b80ad16d607bc1ca8a3d0b1e068214ac0b9000a049c02a8025004e013c00f8665052a1dcc4b28b3d84921f1a3b9c67b12ea092415c82bd149e0b9c3b9856f10931bec51e4773948a142c4f18179166e03fc218801d05060a144c78a4b0d86174430c8607151e17a2173c36105ce17d2231c463166d1996451804b009a225c45388c91602142c2b98b36852b015414a86cd13f10a56093817f052a19ec4f18b3f12e90a5600f804f0042009c01180af00aa02d4093817f01720a541ef82b906730c1c19c429585760af40258213052a27144b28b3d00390a5615e82bb0426012c3328b87074e0a5442481991616148c2b9856f160e28f4267858f0ee613ba58fc7fd10d61db2585c2bb00960af40bc80ff1706298a424c2bd04a219ec4ba42958fee25a458581788173001402a8051004a009c05c88e1052a185c32586510ca623c447788ed16f223ca14ac0510172236c5c6832f009e00840138023004a015405a80b7000a212447082bb057a084c12688ed171223cc5bf8b1f11ae0a2c5c78051111a02d404880250046009c0108003000223bc14a8b7106d620b4417813b0e3e1c8c3a7876d0f5a1c2c0d083590ec615f419f818e96ff2d4414488d716fe23ba5c4cb89171f0e7c46c4b8d809e0084013802500a2015405b8005017221241f488d297132e245c5c4cd11cd2e2659d8a5f11d5212646d88e111aa11ac47988490c2e192c32888f111de23b45bcc6b50ba22dc4414872d106a181434688f490932de44244b8194c60d7406d4b7985c2094447688f10c5a19d42f6882d0e3e1e7446c83a105c92126469832f04920af2266c5670da111ae47083898ca61b3205cc005024e02d402a80af004a008c0138021009e007c05c838908d626ba244c9bb16e226e215bc23d06520a0415b446b891211ac30b864b0ca226f44dd89b90ba21ad45b888290e5a20d4302868d138111ae244889f13620b5423589b30ad22e1c0bd823d05720af41838b4f015a07bc37a89b688d712245bc889f13620b54424824d137211ac056832917020aea235c4cd08d61e6a5c0c289050e26ec5bf897a96f3227c4d889ad12be09244de86f5136e15bc0bd817903de03fc056801d161f0ca414082b29093227c4d882b9057a0c1c5a780ad0dea13364db856f1091122604989be88c7118c2308415099911ae1cf8992871302e40028193024e02d402a80af004a008c0138021009e007c1978389138a27ac453846b12ca2c3c4fc848913da2c7c4bf8b57015a07b40b98101003a08f414182b2963f1ae419e83570f4e1cb43d9837307820ecc1f64489914e27ac1978b1f0c2e12244bf8b57015a07b45c744898d720cf41ab84890f5227c438e820110d205ec29186c8963f229c4f5832f057a0aec12689f3163e02b40f68b7902f627c4291855913de133c27787ff10021c8c393882f0f5e2dc44fa828b12fe2dce19e835696e3174430d85e8963f2d44144897f16fe27d2587c055003e013c0578193138a229c2358965024e00940138b1f0c2e193c32489f313ea17442f4882f0e461ffc59689f1161e2d4e54b89ec965b08042b8817a963f015445389c5065e049c027801f057a08f400e8b2d13da15ac58f4b2d80aa007c02780af03262714453846b12ca27ac09380b5004a008c0138021165a02b40f6817b0ae227c459d8b2f873e265a596c055003e013c0578193138a229c2358965065e0af412689f305760094011802716a20a24188897f13ea0cf42e889f70c3217a441787230f5a1ffc1ac8b0f072a27c410083ea88d70cbc5a2824907562dac1af821714b90e2605c80050326049c05a8055015e009401180270042013c00f838916da2cbc30b864b0ca211ac2868aa7917a231446085d10d6a17a4414872d106a181434688cc8a1b192c3288b2d16060cbc28682ab154e0a0c5b88b530c012a9e55383b316d51436581832f05aa1434159823d16e22e0430083d906f92cb658180a716ae2dcc1408b2d16e22e02596c9d7165a28825b9cb57014e2c0c19782d50a1a0acc5c0823d16e315a45988b5b003911ae581832f16e62e242358b71140e02b40f683d917152e2645c86f511892dc63cd8b79073e2664056446b960611ac5c48afd16e22de43fc83c1015a) (ReplayFast.packedGroup 6 0x233c0bf80010f5e1c9c400857d11ce063c47288df0ec51d9e26185ce8ec7166c0fd83b50dbe06ac24e8478831f2ce4475413b80a2063a003c4cd024e015402780070276257c3b389648ea32404581890c827700140938055009e00043d78727100215f4048813a8e1726dc2c0c6eb138102460c5865f012215a450f86eb1451062e4808b03121a1bd4489413b935e24144f681f5021a05ca048c17902f604343ea4001800a014404880250046000c0008b7306ae04ec19f875103161c3c3b2457d800a01440488023004e000c0008afb027a1d3c3858763031a16042be84f0800f133402a8aa712ca2c3c0038aff93da159457f40078a46001c3d7872710020154011802709de1be426789f10ab227ba587c00500aa2414093804f161b05ec0fb8aff8df227c2553c4cd154e15bc59f85690046009c00387af0e4e200457cc6f905b92b5637c890c954f1334027812702f6001442481f71615212637b89128dab0e5c47f44cd800a049c02a8051004a008c013804f003e1b5426648118c9227cc4fa85d10bd11fde15d8213057913363b988e111aa23cc32984cd11ce1fdc40883568fef0cfc46c4773909227e448a89bf12ea07d40bd87f70ee6200439387af06ae0cfc4d348498126271445389af12ca24140fa817b02e6148c2b5855f01fa27b44f7801d099e13bc40087270f5e0d5c19e8b5912fd1f560fa89b28e9b0a1c05646d580aa1d344b289f900aa009401388490daa185c327864913e61f544fa484980a201544708023004e148c2b5855f13da27bc267800710332ae4277474d80a21d3446a88f30ca601445c580510046009c00388118f5e1c9c40086d10a46156c27784cf11d11d3601280270e9a185c32586510ca6292c52289750fab17442f4882f0e461eb4003c00500a202440128023000600041ad8357072e0cf4003818a8f9328f43798a528e9b0014093804f0cf62454383ca4f0df628f432fc56f03ee05ea30dcab906b1182e2a58936800b00140298055124a014446888870a9715cc367429587662d0a05cc2430f8d001602a8051017200144708b4d052908162e285cf038a081214ac00500a202e43668818831f1bb447a400581720154002854b0c16185c00280b9052a0e9405a805500a202440128023004e008400180010c9e19244f9818f13e9182e02a800501720a5405a80250046009c01084630a972be44fc4463874a118c56a89ec88c72cec4f885710da9001605c800508331bb41f4c6f714a10b76291856f0aba287c57a8a2a8513290c5b88a48800b02e414a83a5016a014404880250046009c01080030002001430b864b0ca2194c5258a45031f17442f4882d105e1c7c391876d0f5a06841ac857d067a0cfc0c7800795fe04ea002c021004e008c01280b5052a02e41d287d5000a1b544644005809e00840138023004a02d414a80b9074a1f545c1801f000a10641ef8193024e02bc0bd8b87000e08240e283e916822e0c11e82b9050a0b742314007803e013c0938005170e00840138023004a02d414a80b9074a1f540bd8b41015e07bc05682b707d100160278021004e008c01280b5052a02e41d287d51682049c057817b1092001412682b9057a0c1c05681ef0da21f2451340059092049c0278021004e008c01280b5052a02e41d287d502f20d3c00f81930246005c0bd8b83000a015402880af0122000c0008b75166e10c430d85bf03de02b419482bb05121104284813d0e9a1d3c383870b10221d8c3f3854b16de02d404a8091004a008c0138021000e000c586857d0b26063c239833f06b21e9c3d687af0e5a1c8c3938835105e200427786a70d562a9c2f5866d0cbe182c5244aa794862904344860a8c370e943ea8179069e064c09180170c362dba424c021004e008c01280b5052a02e41d283e90fab15cc2b787f70f932cec51e43e987d21b544ab461b96761b4451e42dd8a3a110214ac0b9052a0b743bf42e7909a1f5216ec2e70c2e0a540028055004a009c02782dd0096229c580864b154d0b7614a80b902fe049c02a80af009e007c30d89c513d60ce44f686f913e2199416e89470772208a332c17b02f207bc07f80ad003a298c3e4461b852a02e458e804f024e0a541738651017202bc00f861b0cca1bdc4ef46658a1605ec0bc80ff0492007421786651615205e391886c8ccb07bc58780ac8c370b9c328864b017202dc0128027004219944eb894513be186c4ed4665824e013c0bd8021004e009405b80b9052a0b9c32586510a1619940f7817901fe02bc00f801d14c610bc05687c985020acc1828218885f11d425584ad085e1172332c6650df2253c51d8a390c370e9c59342e7852a02e40938055009e007c17388a30096013444b88a71602142c59b86f90ade22e2173c295017201541738af88673044c5638b8106c90b7605c83a70a46015405b80b500a202440128023004e008400180010df227c42ac89ef099e13bc3fd87fd0e3a1c7c3e4876d0f3a068416e8593102e1c2c3a7813b132e0f0c1f142e7852a02e40028127015e0094013804f003e0ce417388490c352dae21d851e8c3705ec5b5861b170e08f415c8b7f0579186e4b7896712c62cdc37c843112da07bc056832905760a1c144895b0c3625c25b5c967049a0af41948b7885cf0b9c58ec56f16171be437b8a3a85cf092415e8b6b05ce)) (q (ReplayFast.packedGroup 6 0x5d628586fd02f605e40c580ff14c600740f7879b120205d455941ef8dfa0db44db41bf8a1616fc2b78b030ea21bf40bd81790316066c0f780ff0eda02b4531801d0e3e0a044168af705722dc432589ba827702440038001024e02d402a80af0046009c010804f003e04ec4e288a714c20adc45389c507be24140cd876d0e3e1ff419489ed02260ce40b98179037e15941044329914e27ac4e286f915f627c44f785590cc904ee04882b702750b6e4e58822856f042c1dd836285131c743fd84ee82770244003813b0ade0adc144839516c6208a15bc6f911710a2609d856f009e049c048850b000e000405a8023004e008456a819b0eda1c7c3fe8af88277024409d8289111e0e6c44d4289872a0a24481882285130e541cd8995104504ee02781270122142c0038001016a009401180270042007c09d88a3009601344478b01033622f459b876d0c961c7c460882d16e104ee00f804f024e0244285818b000e000405a80af004a008c01380210275062e4e382da827704ec3ea417585022c0415982b9121e0ca432588f912262c9c488413b82f203fc0bd819b0df21db438f882d0dee1bb44ef8a63003a04ec05681ef147d04ee1408b010572192c1444091800e000409380b500aa009401180270042013c00f8091138a229c4b2813b135e05d448281f502e603f400e899703160e541ce8489128d062e19f83590f4e1cb43de839107822d844bf83cd13f505d60028996827704ec4828b0d15fe2c344cb833f072e0d643d786f90e4e27c4400855915f627ba048c007024e013c0c582b70122197c2f34091800e049c0128023004e013c048889f03ea05d40bd88b10aba22d457d88010e4e1ebc44d833f06b20e541ce889309130cbc1f94091809e049c00381930122049c02780270046009405780070a1a15a42ae801f0e3212240b980fd072a15bc26683ef07e60cbc196870710021c9c3d78b730ede0f640568999073a25223b7c979073a24f2266c9ad136e26d44c9801d15f60e7440089410e4e08f43d78b7312f60a0c15986f5169d12260fa81e9136226cc4da8993015a2bec1ce87ff100225043918727065220bc3d78b7312f60a1c2668b330c96122238cc56f0326024438388010e4e1ebc1ac833f16aa267a383c55d0ad20b7457d86eb14691bf64d68b0316b514360038127009e14322cac6e91379143632f817b03ea1c2a15bc18b000e049c02782b6899b0ca45a4442f847a0aca16dcb410ca210ba15bc65f1615062e0038001016a0094011802105b60adc02781270316001a1b8c7190fdd0ade00f804f0042009c0118025015e015405a80b7024e000400382db056e257c5b683711275067658f819c86e3257c581896d112e259c4ae83a103361dbc391879f05ca1e6c4b4856902f205ec0f680ad12be0cb444b896312d22cc400e82810fee2cac15986510cea1bf215bc0210046009405a8001056e226c002c33f073e001215bc01f009e00840138023004a02bc02a80b5024e000400382db06e20e541cf83a91332264c49f832f056e02b40f683f2856f264c581899f16ae25e45b987af0e4e200457e899b0a1a0adc5c34371800e013c01080270046009405780b5024e000416d819b0eda1c7c3d587fd16e60d6419f899912f2264c5ab8b03015a267c0f68afd02f615a44cd42db90921dfc09dc3a506e1001e0008127016e02d402a80af004a008c0138021009e007c00384cd02760b6c231cb05135d0b6e04988c913c60db44df413b824e04ec1a782db138a229c4fc8af310460e540cd876d0e3e1ff441684630a46157c54d84ee88c71b4c576861710210b6e093813b069e024c444846303361db438f87fd0e0e05ec0bc80ff05b607bc3e442db9192278c531801d069e285c05682810b2a0ae4159864b06520b6c4ab47078a4615bc279858f1479118e4f188c914c1001e0938055004a008c013804f003e001c0c984630e0e27e456d85710ee52b6e0bd81f70ee72b6c4f8476387820e02383c01f009e009c011802500aa001c0c98463024e024c3834463824e1dca003c001024e02d402a80af004a008c0138021009e001c049891512ea2d9c4ba891506e3066c3b6871f0f560d6a003c9eb114e259448289f9000e26bc59689f1165e066c3b6871f0f562cec4f6856b16ca25fc19e8358800f0e94231819b0c2e193c324876d13e627d438f85d1105a17a2002c19b06a229b43b64001824e014c02a8051009e001400389231252249447b88d10002246c08583710afa1be4497856f03ee2c722bec10b124207d40b94371926e15cc0bc400180a6014400388d1000a23dc02a8925024e013c3b1893706e224840fa8175125615f440087270f5e00020bac56902e90dc600380530ec60dc20bac10d02e92c762cf85cf098611e23b1c05300a2001c4688055124a15cc00288f7024e013c32f817b125e07d449086fb1269001e0288763000e001458e88ce9673040c1b14b1d911a237c587c3bb154f0d8c1b0810314c5297e3298a5e8ec7049c003804f00aa00143b18aa7021605cc0fa81f7161e1be40c7c9ad113e063a587c8b913a6063a553c04f00aa049c00280070ec61f56447890310920db448047638276133608581790ec615cc2664763938a229c0c744cd93c623240c7c3bb104504ee48280931229001e0038051099a235409d88db000a) (ReplayFast.packedGroup 6 0x27045808a3f14e20bc459a89fb12b2204430b864f14a224e418f8af696031ebc39388010f521c743ac858f1602193432789fb127214d427684cf146a2c3447a8b1d8abe1b3a586c1dd0c412c164bb89a9067e051c1a9808914a603dc57c8b0395fe28fa580c6cb0be6148c20084f295ff1bec5284af98f5e1c9c40087a90e3a1e1c17889fb1022185c3278a5112720c8c57bc2a500c60cec47a48118d962044291855709de1c662678a3485e315b458941478112294c4bb89a9067e279c50d8479043617d42fc864d0c9e125c246849314a227ec49c822912b22cd44e08397028e0d543d4871d0eb21c6448b82f10df628fc19d88f510f314f4310c06302c50cee2b886ce85e307440ed81df11ea28fc2b885ce828f037407b80f1122e23d41de82f105e606bc18281f3067502264bb89e7143611e44d4814714b618841f489c1076a2bdc434871d0f522b54044821b15f221e45234089867e0d4c1ab839d01ba03c44ac88f5011207d40d74af9843608dc11889591272022419782f295ab26a419f89e714362b5423c4af793ce286c52889a9067e11e440286df0cd619f43418a4712b218b411b83530f5a1c8c41785e50d4a1b2437a8af38a7e28fc42488f495db1ad45264adb8ca217d2560c149070118864fd853b13ce286c0a3897713520cfc23c862114a218e436488690e3a1ea45608ad58cfa1a0c4028a4715522562560c14713ce286c52d83e915822702561ca5b15830ed436f48118802101c4084ab38c8a17d20d6c3bd0359188631089ca94c3052c1c1482d81e213ba38cc3bd0dbd188635289fb13ce286c52d83b514a218e436f89a9067e279c50d84790cd619f43418805148e256420382370046178a0a3c977105a28d44d4833f13ce286c23c8917073e03dc1aa87a90f5e1c74393878710d220043108a4d028e27ec29d81ef0d921a9c35c84ef132210042038a470cfa1c642fc85f30436191452889390dee27041d98959063e0a74152826900c61d420f7c63914a1051e4d4839f01ee0cfc4168a3506aa1e9c39687b313ce286c23c843b14c223d42ae8b6b0a3607bc0938149028e26442dd837510920f0c4e04a6193520e7c07b833f105a28d41aa87af0e4e20043d68723105e1ea438e88690a7e298430b86430c961b245238a5112721a9435386f7046213b44e085e50b0a19ac33a86df07662562530c43b1436184c30783130d2d18864bb89a9122e0e7c07b833f06aa1ea438e88690d6a298447a853f0d9218845284a6192ee26a448b839f01ee0cfc1aa87a90e3a21a454d89fb13ce286c23c8a610e0d2a6e35a853b150b189c3644a6193ce286c42489ca857f0a2c3a541ad811206b4178817f057e0e4a416c9e7143611e441680dd01ee03c448b88f514b6226c4e5c3e91381265637c8a3e91370ed40fa86df111312740d7482d9352279c50d8479100a14a435b833f105a19f43418a51148e25643168237154a0d62416c9a913ce286c23c8805067e20b20b4c1690565212653882010ade1d9a416c4cf0a521adc1aa87a70f521ebc396871d0e4e216443488010d621b2457d85df0c2e1004408c5f3148d201650d89e7072a0e7c1ce891712b2296c3fec6830dbd0ade4f38a1b056e11e23f5c67d0be907be35a86b9149a07bc4c847d585060dfa3e4c41f0bf11e7e11582a48e2311cc38887ea8f3709bc1e48372861b10542a784fc842f0c3410b82d28eff20943af477387060dfc09383c102ba0f8c542875a8ee3298c15c82b50612031c056476f873a0cfc555402f8836094c15c85f50bee125401784288eab18f425c84528ea323d43a5c14907051c6633e8a1b13ce197c383ca3f0dfb1bd45284665875e2b0432fca710dbd182e21d86430c2517f6361827306e5179e30b85e30bda174411b823112a6192448c457d94ce0d52286c04100860dda285c61f04e60a72271c2730c560a8226dca6706a51336078835a84cf21ec402425f84be003c133448983fa0cd41f8446b84a60ae207dc00901f61c14439874a88c72b0c27e441b84a610942fb436d8dd2245a19cc14501590ca6483890308f101be037841b08c10ade53a82b685bb245c16dc6e912250ade20a84fc8503032c18580ac84131ac427185e283df05245b541bf8ba217920cec8750e11063e220864b0879014e078853d06aa1abc27740518bd2008e53d8352804325d41188a44800f21ac3fe40058d7e0f341ba400180a6001c002818f00a22344093804f00021d542be4001800a063c0298051000e234402a89250002049c05a8023004e008402788f7037e0f7c2fe850b033906fe0298007037e063a0cec19d125506fe3aa8920800b063c0038053123601444688055124a000409380b5004a008c010804f000a23dc32f84db125d0016002891e831f014c028800711a201543058924800f0144003805508d6062e59288f282eb10ec290413b8fce11ca048c7270ee1001e0008127016e02d40298055015e009401180270042013c00f8007012204ec0ba810b02e607d40c7417588c6142c0ba818b111e227c4588b03033a22e20c5c3950a16062c16d81ef033b2bf42c7819c8317062c4db89d306d9062e1ca856f0dfa208a0bac50b02ea223c44f88b10f362c0c45c41758a160d3c0ba8b4b13960db20bac50b037e05d40c5879b03df2404481836c83171d4416e8b1f0335)))) (q (q (q (ReplayFast.packedGroup 6 0x26422f3c0e513f61e1c38e882b0e32256442c8a530d9a20042f348598f161c8c43687870e3a20ac04483af01ca27ec4f38a1b08f2216433585e50d4a1b2429b8af28e331e1c38e87fb01120ebc4f38a1b08f21a0c38c8a5310b31e2c391886d0f0e1c743fd80891436279c36f865f0b0a28fc29b86c90d4e0d8c06e84ec8e33279c50d84790d0602241d780e513f62cd436783630b0a148c2ad80dd0e31199604483af01ca27ec4f38a1b08f2233433e84170be617e430b864d0c86086c562825714a6293452889590d6a0c7c3b9829d0f161c8c43686c90a6e199451f477384d209cc4c887518706035c1b1470f90d61e221f4c4970bf1082618d82a481cb022407283af13820824164c3e914a503961048a5313ce286c23c80e5148e19f404486df0cbe161452d8493147e245c2f985f90c2e094416489388e1b03b458642c98a7623344f383630592037447a8b0d0eb21d7c38e87270ff621bc27686a70d9108260728a470886022426e89e714362334366864f0c8210fc367820913820ebc332836106c60b242bb8ac504ae035c29085bb013e02a40e7833707d9082652886cf041223d42b88ad48413039452389e7143611e404486cd14a2193c49c832313521b3c2918641149a185c33e80630412264438683950776245c0ed80ed0ee6058c134875f05461c9c3c6470d9436279c1b083630cbe086c06e8b49147d08261a283c304e617f457382a281cb03943178a5081cb0394529870f0d9903963a889390a76101c04489e7143611e423d89e511962864104821b0ee221641d783bb0772270448b895901ca1c743c388690e19216606e8b648ee32d2c38e88690d921a9435385e916d213ba104c751127214ec20380890ee20d8404489e7143611e423d89e5119628641dd83b9122e2d5410489588ee3022406e83648ea314ec203808913ce286c23c847b119a27944658a190ea2086c531877110d21c7441580e50bda245c3358b3a8ee314ec3648a9b0d721adc5268991146a0a2c53047518a761c3c203808913ce286c23c847b119a27944658a19161e0d943e3891701ba256410486c915361ae435b8a4d132228d4145838306fe052c0a687708413219c434872d0e3a21643fd882b01ca13bc2798239044a1a9c35586af09a2134c5b082088e1f101c221808914ba294c29d8b6316b51c3618d86c9054a0a7435c86b700c609a44c887511469039641587fb169617a407a80e50d56174c2ea800909d61c342c5870f0fd31fa42394b5b96b62d961b180888df31be44e04b5b94a6185c04488cd13ce03745ad8b650436298c1558b4b01ae1c741c1886913221ae43644b6594a602241b0808916c70ebc4e543db81420f6a5b0c67114dd2d6e2ee865c96ab02241b08b55105e1c8c36487ff0d4e13ba5aac3b912b208b45a6c5e90d4a1b225a5c7fb10562c7a5a4c1e516830c8c03182a502c62cfe3c588550eb92cee52d83bb0dbd2aee55d87fa95ff17b4553cad10f0d297630b80890d9e297436c836306c2037410d8aa694bb1b3c29184070112297441787230ffe2bfc06e83630776245c07688f50ae2157c51f8a350b1e133c2754aff8a4613cc57f8585147e1b7c2c783bb122d297630b84070112297410d87c712b208b449c864914a2293433a8b338ba2178a52eca5d1382185c20380891436279c2f68a510cea25641dc865f15ab1bec51f4a5d8c2e101c04489e7143623341d786cf06c60d8429180dd043600dc553865f0dbe28fc2c288110ff61ffc38e87230fba20bc2f485ed0ba22934324893914a212e433a845512b2018c05c8a5d11e92a9e2918407119a279c33585ed14a220ac417871d0e461f743ff84ef09e62bfc2678a3f146a12e42c7855f08aa245c47a8aa700c624e237fc5d1099e1b0427786ff0ff221ec42c41478292147a044c08914a625dc4f38a1b08f2051c335867d0d062b545288a4712b21eb411b8723105e2cbc4fd86cd0bcf185c32385e70bc92cbe203862f0bd92cb61c089909657013c15241ad92b206b448b4b2781ee1eae2c788108bcf174452641479352279c50d847912ee02245298805028e291c19f87ab01ee03c448b88f514b61b7c1de8959046e0d4c3d68723105e152c4fd84070d9a25642f388018cea29423d5c7ab138226a44f38a1b08f225dc0448a53100a051c4008a46964b174433a85e490031b3c19f83550f5e1c9c4008aff16052c7e2f486ab09dd2bfe2918b1e8e331c6427648118a6a20423d5c9a913ce286c23c89770112294c4028147148e0cfc561891701ee0d543d7882510022bfc47a87ab0b0a167451f853909e613b420384cf13f628d4580c55b0d9d1eae0448a531352279c50d847912ee20140a38a471586245c07b833f06aa1ebc412880115fe23d43d5871f0eda1b3c3668523160228fc58fc56d0aae27ec51a8b05880e2bd2580c5230b1e077427981a10802101c03f849f08b627ea57fc6cf0a4615c42b98a3f13f6163c408c40709e5051e0448a5312ee279c50d84791022245c52d814701ba03c447a889b13822bfc19d8a3e828f051c51f89e71436204448b8a5b0dbe0ed457ccaff13812bde32786cc94e30f041bf41479022245c4bb89a9067e051c1a9808914a6286c4f3865f15f20ed44e0481192ee26a419f814706a61ebc39388010f521c743c3808914a6286c4f380f7160a) (ReplayFast.packedGroup 6 0x13f4282822d0a46159c2a880dd13f610f45a0806313820d444bb88050af90d460448a29143623344f38107023600741b086cd04261d7c32c42098592079447a81df011228a44f38a1b08f226a45a1839506a2105420f89fb148e150c03185e7041225dc1d783b91382256418d822d054a1e243c5871f0e461f2c3ae83e302c20f041e181271659082606e89e7143602245148b43072a079447a8a7508f226a411880eb035a245c38e8ac3077a1e1c4e0820912b10d464f38a1b011228a45a1839505921bf452981e511ea077c53a89a909fa141429185670aa203744fd8a3500c6179c5238ad70bf2293410d835d14a210cc4bb8755067e0d4453287dc8bcf018c1ca857d12ee0ebc1dd83b91382245c4ac831b161a08b459f82a48afb0cfc11883510a832af40b142c98c2e0a5637e85e683cb286c4f38089145229d423c89a914b627ec0f28977100a0b244e08a9714a607bc37c8a3f0a820a54523841f0af90a564f38a1b08f2022451482c913820a544ac8a5b13f62a5c5298a750df228fc2a081ef135207944bb8805067e08dc3b948cb8866208e2e886028afb13f428280dd0afa208a14ac68305291dce1a987ad0e4620bc26d86a50d6e17a451a84010aa613f237cc2010ee50b260448a29152e0b220f2ca1b13ce02245148a7508f2044c28085050ad6159424a8a53147e2d0c1d786f883bf286c4f38089145229d423c81d103ca23d43b98a3f1196245c0ef89c1132a2b344bb4995811228a40f288f5152e294c52d89fb03de279c50d8479135220144ca80dd0afa272a52dc089145215a415b457d867e15f24e5c9e7143611e40448a2914ea07440f288f50ee628fc54b8a530a82265406e89a9100a0cfc465891703be270441184fd092a2d0c1d989591396118c52349cb846e272c4f2ca7b06b1208e2a98822939710045a64995811228a40f288f5152e294c4d489e7143611e4402833f14ea07443b98a3f1196245c0ef89c10a02141429185690aa6125420f89fb146a2d0c52381ef0d6e0ecc4ac823709b7136c36448cb93ce286c23c8089145229d40e881e511ea1dcc51f8a9714a6043444d86f890b30eec424c11906c507960448a2913ce286c23c8a7503a2079451f87270ac6294c4e589e7143611e40448a2914ea079451f81d10e4e158c529854d146a1adc2b089fb0a4626a44248b4315860e541d7891712ee03ac19f83550f521c7443481ef0d9121264f38a1b08f202245148a7503a21c9c2a686d909220fbc2e581cf0b7907960e88a1b13ce07740f2891713822b0c1da83ef093a06ac0e381af01b206420d6c33f0f521efc1aa835301d6086c11b81ac90572a941aa48178a4615842a689fb146a18fc40b4823946a205e35b86c8900327044ca8a528ee71594393c5cf091a13f238cc1c903211c1e39686c5026629a2332c6470d95197e40b878a81cb15b43674089811227045818089138203944fd865f0ada0b2232fc08913821b3c164445f8e461e2a182ca950d910b4618282d0837f0a2c1bf408981ca27ec04488cd13ce0ebc22f893910462c5c47a8361148e086c12489590e0e26441c48a530a7e1ae40df86170c961b245288719149906fe044845f12720ebc1b08707162e291c4f388cd043609244ac80e513f60e24529882311ea14fc4c886b90e4e286c0df832d14a21a5c31686750c221b243328a4c837f022422f8939075e0d843838b17148e279c4668b0f04360d8c06e80e513f60e24529882311ea14fc3938a1b05760fcc549804f00ee07440e183dd02c6081c18a87590cbe184438e866b149a29540df4727854e0ebc1f98a9303860c441ee470781120ebc22f893906c6279c466836114c6035c50d8b5707060e0415582a707b202b4366870714a51c6643486750e3a06fe41581be8e0f0fcc10187068ccb29ac0df4657802e035c544838306220e0222fc089075e0d8407289fb01120ebc3328a470cae117c3938a5306c6037418b829709ba279c50d847907da0fcc0e18773122e1c64424816502e228fc2dd851d0a6e163c40047739436279c561868314a20c7c4ac4719806e047c00b82610d061b7c32f87188e4f0c5c4f38a1b08f21b3c1f683f30ada15cc0e18a51063e25643418b3515861c6624d82070142085232bc6170c6a179e3668a5288bf279c50d847901120ebc3d9821b0e32294c3328a470bce0a7413482a5009e03944fd88cd06c600dc32b8773092a117c23288590e4e11040b8861107e60c2c34b48598876146452683830a1626423b9c0dd13ce286c23c8089075e1ecc07289fb09ba2b0c36f865f0b0a124c51f845f08ca14dc1b48a350aba10ec3b947b38922123c36f465781120ebc1b180dd04361c645298665148e179c14e826901ca27ec4f38a1b08f21ecc424810b147e245c29b858f0cae200651a83698d6e133c364836909d9195e14b8a1b0cad1ece04483af14a609a4332829701ca27ec50d86570e4d1dce5268773023d195e32b843b0ebf185434b830b062a0fb2393c8f50a7e02241d78363006e037410d8665148e0a5c4f38a1b08f2233451a86b7099e1b24433886910de1cb438e87270f661fec415875f09da161436f866b0d06179413086ad002e2b7c4c8813302ba0dd40e883c107dd1c663328a470bce0a741348089075e03944fd88cd0d9a1b3c323855b0ae629343b9850b15be)) (q (ReplayFast.packedGroup 6 0x1d223a1c8770e851d0643b87408e6f21dc39b471390ee1c4a3dfc8770f7d1cee412873a8e37209438d47f1904a20323f0c8250fc11c8642a87208fdb215441d47df90aa1f7a3a3c87b0e8d160e43d8582842321ec108473f90f61cfa358c85f0d611e8e43086b08ef3218c358477590ba1ac23a4c85b0d6119a642286688e8f21043344745908e19a23a1c8430cd1176e41385da8b07204c2c14741902a160a245c7f1091511ce3f6847286071e8c18142118ef208420dec775037903563a480d48e7f1d0c06a473b8e8e035239bc74501a902f63a080bc8e671cfc05e409b8e76026a394c73301351c9639b809a80571ca401547218e4200aa38dc72500551c4e38d802a80131c4c00447178e2e0022541c3a1150529a60248a688caf006432b46f780821bda017c011005d1f9e25487e68df30fec37c470d8a6a1c321b4c52906d12abe5c18b369523187c5484537807e2aba297c5370a5d2d062958b408e4f165c393489b8b4a226a52cc6c314b101be2b4806e831f0ffc0c74005868a001213fc04304fd09ee021827a84fb010c13e45db87f6176a34ac4a90d2916de25385b688270fd42094067807e019a032c03f00c910e60228438886f011421b4435808a10d225fc4a3097d130625184c0827f010409f413d808204f2140c4b1050110a61fe842880fb011c03e407b808e01ea265c4ab09950546024815082a701240a9414f8092053a149c04b05250a4602582908b7712bc2dd442787fa109a215c3fd085510b61fe842c8d2f12c434b45bd895e16f2220c3ff088110f61ff843c887f0ffc21f40c5808e03125a1c68d0ba218125a0c4cf0266144a59dc7530e731ce404d474f827a0676004819d0e9d1c263848008966701ac1594b2d880e1142587c6350c76290a436c1270a3d1f0e4368a790bd91e0e3e687c286e311cc1b887828f7b21ec3de4b0d81962d7a581c6ad0bc92bce0a58380956b18fc3644a7d90f62ad23b2c5cf0b9615642de418d831a002453e87648fcf11cc34a87e710ea212a576c07902f92b761188a4295ab18cc3644ac78b6a16cc5704ac589ca13aa1eec0a1013e0f72561c4af09561732426c26904e6182c4a94739909a1ce2555c23112a12a9619e85fc952b0cf435c86350462136a549c35707160a72272c6ab09ca17a2544c4cf09d91d361c0837f028a1d32091c037024529d63598aec94d30fbc1f981cb15e1298e1ec83d70159297611b82291261296e19e8aaa9397272c31f86271265272e492862913e9265619a8af0932305240bd483580e60332235c4cf0a2901c6038846a905f1aa4353878a905716a428e407780ee0aea2d5c4d50b561442382c8730e0a00223e7c8650f9d205e099815e900b049c28a473190ca1cc23fdc44f0a22099c3ed47ef946a1b144c8416f865e0fb2062c0c5005a05bc03d47a9951a1e123c5c355157213b23c4c3af06bd1dce3f784728ec314e407887348ebf08c431882a48eb7174430f850b154e179239ac163157a0d52396c33f072e0d52395c08914511c8e1cf83548e3f12ec229471d87060e041888b5c8dfb0eb41af46fb899e149c20384ef16d2178a37cc5d70bb229ba37bc12f02562a0234cc23116e5179e3fd845110ee1f722bec269070513e62038b3288c70d5c35784ec884313341c5cb470f150b262ab86ce856f04cc3628374841310cc30341ef86660cac05641e58a862c320efc86b0eb506b650d89e7011228a453a84791352082451f81ad148e19f420f84630be617e45a185050a46158c2a6861704360e541ae8a53146a25dc35b833f09b506b61048a3f03ca23d450d89e7011228a453a84791352077c4bb880505920adc2808add0a4615842a68a5313f628d40f786b7071606b215bc0dd09f20adc3678a52856f022451480dd09f20adc50d89e703ca0b245a1847914ea082451f87270346077c27e8421023a035c24685c5038a16f428f8431080227ec4bb89a9100a0cfc47a854703de0d543d487ad0e3a1c8c3ee8869105e113c36486a50bc61a7c52844f983be25dc4d489e7143611e4402833f041228fc0448a290a46158c2b0854d14a627ec51a81ef0d6e20aa164c9a913ce286c23c81df12ee201419f8209147e02245148a750d061254528895909fa08dc29185630a9a294c51a862d0d6e136a0efca51041228fc0f288f503be286c4f38089145229d423c88cd05922d0c24a84fd0a0a148c2b1856101ba294c4fd8ac71272205c031887102c60d4639587608593082451f808914520ebc4e082950dee294a14ac5630d9d08260448a29119a279c104893914a20a544bb8ac7075e179a14ac6fd14a6082449c82950c9e291c3248a4d0ba2294432989fb0972079447a85430592286c4f38089145229d423c89a9100a0d442be840109f214042a88a350866113c3ee871d035913e627c86ce8afb279c50d808914520b2437e8a53041224e414a864f148e192452685d1135211e4402835116860cfc528865313f629d427e85050aa2037451a857d046e25641d985e78df627022bec4330d8217441ac87a70f5a1cb43918835105e180c34c85e487871cd404d435193520cfc50d89e7011228a453a84790cd61a0c24a89590a0a08dc06e89e50bc9082616486fd14a6079447a81df1436279c0448a2914ea11e44d488cd052e082436c867d0d0612545288a4712b2) (ReplayFast.packedGroup 6 0x444e34c078dbe30165ff8a42980701740ec816298031a0c5f44bff8cfa2fa6509801b00222fa25fec6df035e12745a64bfb971e1a0c49e486190c225025fcc33f16812fde49d868316992fd618f832312812fce1ea83d307852fc61ca83b3099a08a449f4bef844217924e3c8e5138d2fb633f85f897d7084c1bf4be9803200725f3c06305412f961d783bb12012f8e33f8a42890713b424184ee97c31c243bd4583820600722bdc4d1030a162c2bd858297bf0fe41fa84ee8af713442bd84ec97bb13442c385ad0b052f6e26784d3033b067409f4bd987f20fec53e4bd789ca29f25eacbc50bda103409d4bcb92522f2a5e9c8810fda180a5e8c25506bd2f3e29184ef09e6133c49685570b1e24ba5e6c6730fd12f2e008801b003220525e4c3b317152f1e2b68664978b19b42e985e4978713442c384ec9783285c33e8962977f105c32185f2977b0c5434b471380221c4a5adcb5b045225525adcb5b13492ed62f4883310621ec454f83570d5e20b25adc617067e2d6c3d787ad0f621dfc22f8a79177a2efc3238a431492174436785e90bca156c51884cf17692efe19f8b5b0f5e1dfc3d6845f177a29e454f861701e227dc031853d17620a840af8bb913112ef630b80f10c9a26344fb8bbb80c614f4150815f177309a40938382976f08a426687ad159e1ebc5ae82e505be02140418128976b17840d686bd0ef12e2e1f983ef07b207ba39dca39171628ba094c0f1067e0b0c16082c50fd21dcc53f873d09a6060c094873a969726c45a54bb3936e155c4da4bb18a7a2db25d7c4cd157a21e25c5c4cf17152eb650989e70032006c00e4bab88be0a92555c22915552ea6020803f02bd2e9e114873e829b053428f4ba58f9a0d0421a83570c062e8e3f687ac973b174430f85e48feb1c5c3fa470d81da163c5ce870c97431ffc53c85e8973f20cc2f44b9d8eb229cc4084b9b8d1a10cc36084cf0fc6203c41f845308a2144428a8603096e10242d9812d0df12e663c7835117252e5e33e8b4d92ce2d325cac22d0bc92e4e15282a3043609a41b2838301ba049c0af4b9186fe0e0c0e5815181ae05425c7c9810036004400c8844971b0e0c1888213052505360a685bb0a352e26123825b1086052c5c44b8b8a7203b42c784ec97130e041c1831105252e1e32085f49707005c007811e9703163c2794b7f84ae1f1a5bcc60f0c260c4c34b487f90fe14425bac4070bd12dc609986c5068a1e9c3d78a8b04ce1dfc15b83770a2a057c1e583c904e6018c02e87250f9a10da5b7c5d10c0d2db631b8407163d26b600889ac96cf148c29e86cb0c8e265a5b2c6470c212d8e1d989c492c700444b14b6190ea0d5a4ebca1713ce275a0f1c05d03c6058a39fc0630c7a0a9226cc16302ba017437b438d87960f2439e8725068a0b9416f808501060e3416182c50ee629fc37b84d90e7d084616185d904212d7e269812b0e7d2d7618e808105c921964ff83b313ce21925adc0f116821dbc1ab8395129208c436f89510cfa277e00889de96ab134c2764b4d8036006400888409697006c00c801110852d264b383b3166a279c341801b00322102430c6df0d0626c44f3801b10c12d1e08a8103108d27164cc89c4968303c41aa4b378cea2cba596c6470ab61b2a592c24306c127164f389c496132ce442d4ae7824e0012548c6371659002600487970595279e36f86830021278e1628a6e93bf006400d881293b7086c1b049d78dbe1a0c4b149d38bfa2b9c14e49cf879a1afc1a2800512460dca4e3c01b003221524e2c6df0d0626b600d801916411d56031875492fb018c2a1875490cb1b7c341871380362192115c0f50106102402d822b0e25248e137892292c7006c00c8846928b0b04540492384d61bda481c68d0cea2a4246fc22d0eb522e60af8ae3000922d620484f291631ee43f88514915b12945568438914708b459243a7874e23e41cc88fe912f19042fb85f5092a10a21d3c39b074e24fa448c2c3071d223e04f8336911b08b4152487b8d7e0dca43bc33d10d60d5443aca650f690d061a0834314fd21ce24c84950a0901ae03580cc90d70cf41ba486580322172431c3fd0a09218600c88428caf004c32b485f8d8a2d0200ec8c50039216e45c885a90ab223442a48479192211a422c8991089210e44f88429083225c420485d91622c2241dc8b51075209e4608826904b223c412481f917a207a40ec8cd1039205644888149027224c409480d914e20320c7c4ad031d11e6456847887ff01341ff4441895a110221ec4ad087910fe256843e8f8b22b43e24439894a10e221bc4a5086d10d6252843488730fdc21c443787ee10da21ac3f7086911e645184788037006c23c4011802211e200cc01908f100764ef801c90b7274c00e485591be0072423c9e3003921164be801c908726b400e484192c6007241dc9cf0039209e4ed801c904b240c00e481f93ae007240ec9e700392056491801c9027251400e480d938a00723e2c9c700390ffe1ff801c88ef11dc00e43fd87fa007238bc7c50e2d11ce40f84728137207c04d4009903e00223ebc81f10391f4e40f87d68bb721942ed477d90ca1df23e6c8650fa504ee43a813a8e1321d4384472990e61ca2181c7cd060503563e680d4817b1f3405e402b8f9a00aa3c7c7cd0f1d1e863e687a08eeb21ac3ba474990ee))) (q (q (ReplayFast.packedGroup 6 0x33be0a58520841318742e88208897712ec22a4ced8ba218742038c9519ce17a2675c38303960dfa674ca730f551e8e28a87f10f4519a634482c50cd1339e3f8883099cb19d411b89e519b5338e076869a80930124025838299c3316428a4cdd822a337266fc3c50249211647e83bb10893376127835e908b23f459c836106c608fc4224cdb8ba218642f24b438d762d0a1bcc345079a0de266cccd919b6287c2988a1c99b714e42958a2a99b3239c475852511d12b662a68ad899af0a341c1407d80fa05ea016c177005a05ea581cb0306b1309661288eb143e24bc51b8c898a7a18dc64442b5856a031c15c4cd581ee03ac47343ff84a609041ff861299a729cc5688b1e99a30a2c3248612999f19243684ccd8dea1ba451f4ccb8a9a166461e4cc9861e0c4410c43e9893a0fa2663c3a1072133162fe82b711dd330e00c80110239330619e86b909b5326e64d83768bc713bc35585e299671aa43568cb30d9132fe0a08382983f174c60f4c8581ba3212302c68d0c090e160a28384966305045984cbd8292154c28f4b198c962c6265dc6e9134932e637581ac996f19ac6594cb58cbe1b22659ca6b0bc932ae65589a4996305140bd477d8efa1c9217dc2fb05ee1812113c22714fd32be11885ec995b07e40f580ac834f06a40d3849b011d32ae09289a719531ba40d64ca783ea0fca652ca6b0d91328e2a88500994307ec1f94abf8a5604cc19e80f1157e2d0264fc4330a2d3276137826b1501326e14d815e829f07340a74c99880213f264bc40909dd30fe36181330a6610cc64b85150d5e1aac1bb8c3f0c0d325e361880f10161eec3f683770d5a181a64ac6c3026610cc2354c9381c203bc3844c9194e613aa647c6c304e6138c2238606991b102420186f899171fb43ff45418a820d6a63dc1f903d6298c63d4c89880e2ab2643c63104620a72642c4010a09320e13486088843108462a4c818c4610cc22948238c321aec3468822968718645a148cb8d7a1a344654c7f81ba140263ecc590a2d31ee0f783ec98f3147c28d81cd01ae053a63bc4330c1131d6220855b087d2d9e5b385f282a705f406b815298e7133c2884c71889e180c635ca8d0fb52f363368bcc98cb1444630c6ab0c05247e075891e98af1aac2f54c2786360f8a5d7c0f1175d2fc607581e4973b08c45ce4b67807610a259fc6490d992a8e19e8aa2938b159c33249a9938a24fa4cfc133167e0a940e887850f0e0fbc5458ad10782179435682b6824b04944d2491f86b62af40f24125923e26a44cf4121824200340924af196c6309c53181eb15e20fb25b1c1f9066a0fca4d4c6ef13512d6e2a886ca935b29cc403499d8fe21eba48fc999135a16745ad86df134a315c4d0866b18c22d8c49f829513361b3416486cf0c2e26742b8856d11b2265c2038c6b1346192448f822d16ce2cbc4ae883106c62a7c06e85e696b726644d6859d052a266c63083af076a257447f80f70d9a0b24367899d0a4615c42b688d9132e2fc45ad891e97e3185c327864918ca26825adc617052a266c63083af12ba0ed447f80f716c624fc114806317e21ebc3d6877f08be057c1528133063e2d6a635c61d18d531be078887698d71744267852718d6101c2c285e316d213aa636c38b0e7d31ae29384330d82133c2e884070df6178c414883104ce1f8428a8511089e11442d484b302ae17142b888d898d320cc633c78f0e7d2d9e5b38aad81e22ab2632c9a30d362692631ca7d0f4d31864d289930de226a262fc64d0be53176123836098a326646284c5b83ba057262cc7f11079315e4cc8c4f135a167436f4b3f854a2cfc0b04c5586461cfa629c9991359313e4cc8c4e98a316844d64c4f8cfa26b2626cab906a9312e2a8851a9893101c31b881116d217b2623c23b06ad2ed60128027176930be15b8c2f10bd311619e83c706e91a6e20385d10a7a1b0421986fb0bce1fe43ff8a8d0fbe180c34d844e80a729945398052988700dc08f4aad84622ab435686ab176b20641ab4aad84622ed252cc2730d861fe44018a8d06a22964303815d180604cc0978aad08692e365c68380988307040a74c3f8fda1eda61ec4fd0a0200e4215405780ae03a40b1472381d61c8a19cca6306fe0e041478338909719c44254c3b89aa135c5374c39826204b4540475b845a0c7c33a875a868f0d1c1a48708986f0eb41b143138c26183c1898290986b155c3654c3389de2aec0af4c3181da076c43c4c2f8fe21ee2616ca39059228ba615c94d0592253a611c911022a308a422c8fd022a211257ac14b16d5179e2958af487ef14f41fb83f907ea25842f3882c985314ac54446638cc629f20a6c43b0299309e53183ee800f001c59185ed0bc6086c355835f01ba13ba2c1c36106c60954121858297bb06145ee4c2593e210ec5154c239222040c4134c13948627dc52482571825308626984ee9097174c5ca469590961a523cdc3450f350f2e1a2812f0795307e3f485d514fd3076146861098372b44539841104662c7a17fc39105fe0b2a60cc8c313ba2b8260bc54713d930564868103022a216a5f7c5d517dd304e32185f497bf2ea45ef8ae0941328244ea88bb15c1304634486028f3f015c3cf4c0f843a09ac14e4c0d86e6248c1ba4c0b83c21c921e5c3cb06e92f565e28bd50ce604ea604c6830e2727fc38949c791ca) (ReplayFast.packedGroup 6 0x156c50f89f101e21ce43c58c8910060e8c51b87b1120e253a4ffc5230b0a1a9c35485630aae167c50e890b136303c41d2878a905f259c2c286bb0b3a16642cf86f113fe27ac365882f0c8226c24ffc6b312c527ae3658a490c8e27da4d8ca4313333224512482f94462444078853d074a20ba4c0c6a91a260a924b3c6f312531bc451d49078c820d5c33f8ab0829b292c519898f029a27e2454c6a906a60d5411888a891cb19fc4a448a981ba34c46518a2c8c17292c51989f90c1629123e2ca4b1466263c51389f90a9e05323becabd06ad1cb651385a3122912be2d185a1065112ae39689a688eb101c41640a388ea284c50d80a30de226c2051c0a30efa280a051ca1b1426353c0518b3f141e286c50984ab095e23943e28a0b0d9a194c4f586ef140e34f44838c3b052a27fa3e2caf701451df65098d4914351dae01d842a8e2f1c5c3ec4753849e02aa307c13318dd028e0518928895b10cc28844a1993a0dda23aca171952284a051ca130146285c3748a1a84ff08c43a9415b8efa09fa055c10f06bd028e0518a1b1a9626c2051c99912ce0a5c05580a308ea1dac0ad8329075a328459c83370f8a0d820adc60f11ca1dac1648a03173627fc295815b130204cc07684a100c630fc0af8a0f0eb212b45398a0b080e179a250c60f11ca2e6c4ff80ed0ed60b24501852b02b6260450988a9094212ac25789eb0ada2f1c17885cd0b8a283c50581d10b0a174452c8c2897370a543b5415b82b62394307c60f0ed73534503415b9436284c6a18a1b1332259c36785230d9a185c14b82c9052a15b450189ff13d6133c0318b9b095a282c203876b03a2056a3b5c9ff052e02ac05184ab095e172c6a98585062e0cdc27583ab0ed61f1440183630436035c3c7857d053d056e14a89ff080e14cc509847503f60ca407685e710061ffc1a887df14f2056c22a812707020f9c1b0821b1aa31a7c5974b9b852a27fc36689eb0592280c2998a131152128405580a3141e19645cd846906a20cdc6a981d11aa1354e1d783f29aa30a544ff80ab08ea07ec19480ed02b6049c1c0838307ce31741494d4d9a9a286a6a7c60f1a8535363778a129a930b246a1c6ef140d26663638999067e269a4ccc4751a9226c450d8a13095e12ac3778a071a7a0ca430788e501d60b2436782951406148c2b689ff1332133c4f5839f00c61e2c39a85851a85352e3788a12895b19042564d4994261bc450d4397872e269a307c5710c1d351e114835a9a8b019439887249a8707442e5487b868a21ea3e2c24304aa1f126a0c35b0b0a310e1ca86de95870ebc1b08c4306c51f0e29d84070f861b22307c201158512c611882a0895b12b4258860e9a7f08c40118b9c9a7b07ec2cf85ca9a77090411e86849a7315b42ab82b89a6f24d45878a4e9a6b06dc0ae4d33949a1ba45254d31944203c44764d2f851a0dfa696cc8912fd34ae55e815c8e5f14ac26781330a290c2e18586968e0b1c143974d2981e223ca56ec2ef05d619ac10d85e48f9324d456e89728d03091434087c89a4f24bc1918a3a9a4b0cf415b4d23936e34864de86ef1381347e341801a9a37346c68e8a410c4a290a68ec61f0c62292268dc931126a18644994d199a3218c431e89f29a33290c31b89f69a1b157c2b982b890f70f3443d475399660d5a39cc0f109d9178e0778c1a88c7101c29d85e282c301740b0422f94e6118a09fc7390ea604fa10fc22f043e29fa652c5d1194a2e52446c6371119323e11885d1067a1b0c13983770f6a1edc568845f0fda323c2f44ba38c3e2e8a622c6bf18892e8e2e886c304e61a645d1860699db163c07b84cf0a4a1e2a671c07302e529663128a5897b71b046714b9b8c462e6a5c4c25117110fe61fc8bda96bf03845af438d87420e32671c6231a192ede1d48bb69737149c5cd4c8f8c56323a0bcc6c102f131ee1d88c7a993b010c64e4c39808230e25dac0f917692b1e2538ac698c31b046304c958a6633b261dc61919c530661fc8c3a8d37188c34d4bdb80822f6a38eca11183101c6024871c805f01c401743ff8c8a0ffa465c619119531d62938c948b070edc2c14723867e1c8a108c34b04212d7e1a48b5e8caf003432b4b3386622cca27cc61d09f10de635f8378915b011445649df980225524a4c94913bd258e50b89629823013463a418f809a063a220c04d088110fe026843e934f04944d3477389a2134c38b87d90ee610d46084b61867a03c45b083769a2f0adc68ac7bb0ef1344e1c583529a23174426784330a4e101c3038c8b991613ba0bcc5270866133c2e8861d080e17a4414883104ce1f8454f851508a213bc093804f01ba05e2687c10f049e0d92648cc910fb9343621988291062099c68087e10a2a1a2422784b71875316e099853118b530fe1398c3e9503018402d8a809a17102c11d85e8987f18ac61f4d09872e0492683c48d099534162e8861d0bc9340e2d78c2e9a03188c2198c6184ce2a34630851495bf0a2c56f4cff822e211a67ec40709dd2cce1258b3288af148422b851c96330a2c58c40718ca201c267dc117020a210256fc6450c252196432894a887b012456f42b9809a10f203dc2b500f60ae267cc3b50b4a1b7a67bc64d0d9933d611b867519b533ce1da8af082df0ecc0b74cf187da0fbc1968cac8f5703b43d54b6f8c3a2dba3a3c2c50e8d)) (q (ReplayFast.packedGroup 6 0x281c35d86bd145d2b6647a86bb11dd2af65798846957314fc60b418f8c2a063c3084a75820a33fa36aca7514a50e9655c83a50da92ae64c9839f12012ac655886b50d6e28ba558ca330d82292a555c5a114d11d9e3b38a430c6627da3b3c6390c5a27ca2cbc5970ac21d9a553c0110032006c41d4a698032004400d885a884b004412e441f884a107c531c4790032006c1fe4a598032006c0088826943729ac2f44a17851a10f2509c01b1019283e31f863b13ed1f163e28764941728dc27c8a38940f29343608a348523084c14849958ab615b44ca44758a7a11d2501c6c11461265651c86c11455146e52e8aab1231053e0a7851a804300840d640a3814626524f5c0a31a3d279e0518cf09363028c67949998146330a4c0c0a315e11f160518c7a8efb028c656476581462e2a19cc0a306711d560518bc88023028c0084019814600623a6c0a313cd07be05181ee8037028c00d472d8146298a393c0a3161912ae0518764884f028c534442181461d32038c0a300e102b605180ac83471c5c21c414d873e269a03dc39d06b1008635f86b300f6263c35d8a4b004224dc14586bd1466055435386a9029a03c43938b1913f214f4530802f148a11d440187b1034626fc4d3842106b208dc2134421872a0e74210895683471a9c0a6807b0d66008449b86bb14961af451986bf131e2c644fc853d02aa0a2c530802f148a11d440187b101e212aa017c645005d053635f86b300f6263c35d8a4b004224dc14586bd146605541a78a27029a110c393854d0b3213f45308963083e068a393c07b0d6616e201cc4fd007214021ffc5a112c501ee03d86bf0d76262c0108b3f123901ee35d807b0d9e1af4517855714721bbc524407b8d9e008435e807b0aae34e4668892c80f72cfc393402f87fe00bc03d4727804224bc340c6ef1269182e29c853d13e1081632486411261008634086b3149e0d3c30586b30d02008435e8a33040a137435f86bb0d520534393854d147a1d5439680eb0efa07923aac6b30d761afc35e82050d02053451987270a9a28f425c8523052e182c221865d00c62914318834f0042292c35286a90f8a17a4200850501ba0d5c5bc87af08621f843aa47c58d5220cc41887b10fc20d5c64284548e4f1acc10286810c162914318834f00421c9c2cc86ef14791c9e35286a909fa1c9c280414d946627e42a7814d0b3227fc27e472781ba10045be4681840a1af43408ae514611a0635e82050dde2b9414a8a2a8c171acc4d386bd0c1628cc10284dd0d7e1aec35486810b321cb451e80eb073e0d543d7877f03ca27e42a7814c8d031acc30586bd146608145278681147a153439384fc8d0316fc35989a70d76182c52582050f8a185c32189f900c61a044ab8229073a2602340c6a90cfe258c20f86810a0a17e406e80370436211c1ab81050f5e24543bf81e48f8b1acc4d386bb0c16081426e86bd0d7e1f14031863d136226644ab822913030c7c4c049b1873a255c4ccc67f0be61c9e20f89628c17081435e86bb15ae2b9451742058d7a1aec10287270c161bbc616460b840a1af43058a1d13320b2450f460b840a2b5c10289990c16081435e882f1362322416489f093631af44178205059228da4ccc6ef0e4d22a655c8b408e4f1aec3938204905f27bc50e8c8914591c9e524860b15ae1b2e521899913ed182e32386cc885b1a9421642058d66289c10285b9871628f220ec6310bc908163598205137e1074213c42712ad107635980f10d5208a41ab841d0a930c7c527441d84521acc35f898f0d7a1aec3d6845f14f2152420e873f149d10765228a33149627e430585550c860a3457a8847178210742f945498d4a293c216c6750c622e52213c3b30843275c2ce896287171bbc5274205905e1aec4d8820506471bc452442058de60a5c35e81550d520814210842709fa0c8c50f8a3b1a4e03c41c58a37184a08c43188c8906ae27c43d6864708c2117c595438b965a19042fb89f104360e2a191c2050d7a1bcc210842709fa30d4577861706460e5e3788a4287171aa41ab838b18a90c8e35d83230de227aa191c2310d66018c6448a2506460e5a213c6bd0d6628c41918aef0d9628b430b8647046227bc0318397872e2602210c4270aae15442ad8a1f13e2322451b86410bee17cc51d821b0cfe10841d1894e840b1bcc35386a908020814291842d0aae15442ad8a1f13e203c44168c89100628dc3d8864116820d5c1d1821b0a92253a216c6bd084f28ac69c85630ada28744f78c89145a0f6e3208b78840b100435e86a5040a28c457786cb145a185c32382310bd227bc5538c54840b1bcc35f82050592261a102c4010de608141ed8a3b165a1a9c4f88063191214f431e8a37105a19043ff8b790fbe10c422843db81e2137435e86bb02aa2cb45778427091a12542e786df03a20e5445487af0de21dfc43c89ea840b10043798155069e1a941028929186a2cb45778617034628944f68a210646018c118875f070f2a9c2f441a395b2332c01c84950e4e04740d186de840b1bcc1ef81551252052c28f8af50a3a00342dc8c3515de1834216842b070e2b64246810507b608124ffc41512c526c635989078de2293a417c6f30d661a9c3548585105e148c4838a3d0b32167c51389b11229241e29185850de61af435d86a70d5227fc51c8a2b0aa2) (ReplayFast.packedGroup 6 0x137437886ca83b7302c4b381e118aa13740ef81db1985077e1ca84c1024a0e9c1cc859f0dbe19f44a441db89ba0f8c09284c103b6077c2cf86df0de22ffa260c67f04ae0f1c65143e387760ee409281db03bf1bc448941db878a076c61881df0de21f2c61389548737277c36f41e183c2330a14cc94713d6225a0f0cd191816259c0f08c55072e259c14c83950de204941cd8399122625542cf8bad078f16743fe4299880e018c4b386f1024a0a64489859f07761b7c33589df063608b457f888c85330f1c0ed80ed18621d5c3ac81df151629cc56887cb10f62ec414c83e283c30e5c62a8b0d00c614f468c81550b7e0b2466f81e1072a0d8c1b080dd1722086c1348b93054228c43c38a731609078629e86f11186277451881e112aa160c48980ed18622aec58241e1880e018c29e831b045a22343878b990f0e1f2c3f188031066178c1f184550bce17a42f681e108fe130407085d50fe931ae4b9896b119610cc6354c7d98fa2bba605cc0b12cd3156378897298170cec37888f09757018c2668baf0f5a0f845d543f780c6276431583f683af075c6054b938c6214f42038c5519a61e1a387c1df0e1e2e4a6b4c38f1a73083c13e4c7d9a720f6a5cfc045007e010c63e82a2876f24641db8b391ad20d82015c083047201640158b9e8fab1f5455e4d6f80e605f25b7ca8d0afa2dba144c2890fb935261dc80b91a9135b6123825b003935ae26785270959344630e8d1098b3149c219846b18b21822352c6a5126d093e47b824f10492e562e8861f172935a66b48249047e093c4094d699232095412188149acf0d841c0836306fe00dc06b821310b52d1e5a38914827f010409f4d6580c618fc1524b0988e233745844d3d817234f26b1c24f047e007208ac103022a0072163c2c70e8530361a38c0c9ac32ce40424d5f8c6e20426adc7b11ab5357637789b69ab70d5c19f89929ab3134c53e4d578b4a271a117ca65045d311e1a18c469aab096c1af4d4f88e21d4c6a6cb1110b51ac62e886b099a307142dd485d841a09f240cc0f90822206442e4c4781ce334242ec0f9188d02ae2388b1110ba07cc0554d4b88e2352660b83629843039c6104d439632147a69ec90d182a2ce4612cc2506bd344e24a8684992318bc2038c91089d2d560738b548f8f02e468987c69a63043c00e4d2f821e2f4233dc6470cf5349e15c831299a3134c3c54aaf84e621ea230caaf00761182119c23319a1347e123825b108d344e12a88269a1b091c12d8826841309cc1044cff81ee29da01ac03508550c4e32083128e2f1c5c21b49cb9396292c31589f899e7086c2f448978032004440643138626184c0078213112d334620885e89003254420389468213334454b8109100133460848cd1145133c611b835a99a304240444ccb848a2fb2661c6f113ed32b60888846994717e4214c011085131f63d486088a5b0824296843318f91c2e37789128213042438586ce953b1bbc4aa43a593260e9454e4ca18eea1f02635cc6b08a1034626b80d10a29322e26784071916232a358c7ed0d6132163778a2498f71bbc4b94c738dde0072494c6f114611bce11f824f10b504260848929136d09ee384877b04f507ce11f824f10b907a611f824f1075042637986eb137d01b6036810903e605cc0f480ac83e701cc0f9817292531bb451e470b9a461c2c4948a3e8e571694534470b8e161bcc529856b0e5530ee48a856b12112c2e519856b14391c2e585870a986b01040228516984b095442d4a898b1e03dc54447d38fa61e02562c5af18e520462038ad114e62b144084c1781fe043c4234af9982e2be451f4c17982e24a44db4c178de62f2637789bc942f03f4084883a8d4b08fc1278846810b11c41b1808506c119de00b8a168b7308dc4a744ab8b42271a0adc67d0035031e021815a8043008435981ac810b00dc42340518cee0214172402180421a94479805114a61afc35e898f1466052406388c903fa1cb41c040c780a21a9401088f314a61af435f898f1466031c2ac85b8818f0524464838102f60f6439680c701920fcc28e86db095616ea5e3cd2f108d2b662dd852083db07f40f680ac8d4b014401086a515b22c7450346a580421a94367855f11ea155c47586ef11e12a9e34189c68d53294435e8a308d4b00843548a9715ae1b343678b3f0c2e191c2918571178e06b435e86a70d4a287451689ef125a101c11885e910622a7c59384ef1216037444d8aa6978f28fc35e8a2a9737094c12088469717004400c801b103d2df60f98173085f042407e884686632ccc198842f108d2cae14686128fdf1fbc292853513dd1fbe50e852d13d901a6034817c80a301440d687ef0d7e2c36378898c95eb1aec35f898a8fdf270435f897a857f1fbc35f86bd13090146010805115ea294c47986bb0d7a292c15f8a3295eb008457a8b0d0abe052428f86d116331924329843e961b008459f8ad895eb281c324828b0d52333c686861280a30144579c9bf120e294a578c5991273107c27e405180a2008416486cf0ae21aa647a86bd11d101463678af30abe01444e086bd1369014657886cd0d9e2bcc2af8a0715ae15cc54b86170d4a1aa457a8939148e28a44fd823100a12bd635e86f314552bc63678af30abe2bc435e81ac80a3101c0284af3804223d446d86f311d52bc668489b4940f))))) (q (q (q (q (ReplayFast.packedGroup 6 0x81e477811313160f340658165068a28e41038cd101522b345698a230a3b340c51785210a3a30443758a4a959b090c19b436982260d841b1816501ba2b34588810b040205c45118d0d18b6244451c8cd10d9e163c68d851d14960da451741138226308e5e98a4a971b0fcc1f783d9014526ee08d88269303286c4dd41138d8e1c5c0898c8f06c20d8c01b86cd0d9e31044c08193023e035c1c182ab1719260664786cf18821b341b1836111822444611898116723174109843d0ab61962089cc8f06c20d8c01b8ad30226209c64dc21315ca10f2647c6c7075e1c5e38b89ba98b7343c11f882698830d841b18b11006e059c4138471171909561af810f104d090e12a8243104d2f4659c8b2518462f444134bd399522922578c10b186d1c5e4838a4c8a27286c0d643018a2614440968716853707742a0413f915a09cc09f41b38c5e26f2012c13301e20cf401087f910062a2c13387b106a234941bb846b06ae057c0ae81b30602326c01280b50a6e026c219878105352516010833f14f90efe114831f06b20efc17241438286147a43fcaf10dce1aac43f407d87220e3c0c08183128900b6016807c96c32a5c5124af197a61b9a09ec37706e606dc09e416582ca035c6204a8191460d4a42ec13316c111e623c801b002200641fe84fc890f19e417284870bd910ae36f850510e60044215429b85362172347c68f04e2182245acaf11a451eee114829c87ab174413983d4870f17442038637070e138a2d8c0eb18b5145e2d881810a2e20240de47798c6a1b22250c34507961282274c6370bc62b445398d5f16da038427445fd81de22d21eac7790f760dda09bc4330c5609cc19e802106a61e9c3d68a8b151a117c2fe83770c0e138c1ea83d3026e17645404ba19742077a5bdc6990f5a29e422f8637046217445d184e3088e17a24cec99d18e91fce5bd83588f9f1f3c3f94c8b8b5e145a63ec8d1072a0ecc1d788d311aa0cfc11484da96df148c29d893911cd1a263448b6e98df0cfc11b839d06a52e9e4a08bf5174d05460a88b9098d703b462d4c65920e29ac5144c63937e16544e04b138ace2c4a56ac54715a9316662c89bc93d727ac36f4c59995226fc36781ad0ac63572606c35916461ab420e438d87421e143c38a8b0f2a1e6c1e58b5d05ca0f0c1c6808318192da65b481de8c6718cc62bc54709b50f864dc8941045a24820dcc1b907c11ade35b84330c4e181a60fc80f107e31922c6c2371a09161e60f8a76844f08ec11344e98b1a161c2748bac84f309e45174299928e1a0c14c44578a42115c21f4a5f92ea24dc52f891498ab28dc4f88c89125d25e611b8b2e91470cf419f897884f325c4307898a80b3017c02c82788c4b1894451415182a20a4a622c24906c129ae50d80888f170cfc3c544638c661b245358462982716644fb4be39966136a10ec63f0c5218d45f18c12842308741368210836706cc69a49ad83be26b41fb4c3193c2231c50a896308f62b82613c0f103c214ac60fc1331a5520be417892c90bf1e9c133885e9817359c4c34b09961224ba278cc5709e12eb640285e8975710242284b6796ce17d250dc6ed120d1bde3568a1a84f30dcc1ba827904ee1bda586c2131721298e59c843c882b00e427e841514c5224600e824312a905465c880a9062205441c0434b86962242483c1db120d259e62e811483b7259c1648967052a1bc458681db144915060758540974b046c08388469733046c1b24b9395a602125bbc0350a092dbe2eb860296c303ac3fa4b418236041c00e4b0d8de21aa2582c10119592bfe34686230c052b1601d83fc822319fc20f85f880d3044403441098ae20422555c33b02112a26341896294bf0eec6b047158f021c5409e49cb868a35a443d46a7926e23cc6a5897481d3133c353402b81d200aa408c53510211f0e31987c290d71ad443546698cde19a23b9c52515111d6629287588d4f1a9c3b9492980422e9244bc6c51a2d00ae205802a90ef149c645486b8c3e3292422c6c118b120161fd8c1e8a5b1b0429647fd8d8234023fac02110ed136e01084da8f970ee469e406d801601b23acc6bd1589082636282088c1f1b14307470f8c56323a2ccc6c11a21160e0108b608983008463743f78d8235aa1f1c1fd19c50f86010886a878b00845bb43a7852e272a1ccc59915550e5e1d78470806b125c01a43238d5613c210fc34706e9076e0ed8af7072e0c8c10f83990ba2259c68481db14be0cec16489ef11c2133c1d38124873317ec4b3821f1a12110c203843f1816014c4038399161a31d44948557080e014c3da886d18890e6610f8967181603c429e82c9073224a210fc21f0647076c59f8322843f302c4b382c903b6259c10f86f114be27da10fc21f03b624a430e853d078a0f840998c75101e1eec002812487c314f44c6884501da322a10fc96703b6297c66186cf0a461b3430b8929043e0f1621984cf080e25cc63588cb1916055c670421f899e101c2e88399043e03744148cf306c90e9e19f8c6317f10e662678b050ff2087e2198267100a2dba0f0c33d1681077e2938b0483b7076c378893483b7259c0728cc312ce076c60580630a7a3424078834f03be31f41fb8125067e2fe41e287350f4e1ebc3d687bd0efe117c1c88ba902be1bc40698a11149218ac5d583e10546087c13881d683bf) (ReplayFast.packedGroup 6 0x2c5c6436980160da20b5c00b02d51c9e00587c48cf7002c56246018016218a0f6c00b03d9028e00580a28b2f002c4f3451f801626c2271c00b0ef911de00587648673002c19c442180161d520f7c00b03dd0ff600583fc86df002c5c24281801611da12ac00b0e5908960058726833b002c210414f80160a02056c00b015901f61d0807c828f14fc36440a78752351a04ec39d013902961da85a3180d02761da81ad0b461bac36f8a3b0cd607ec5ff8c0517d208dc5f185970ecd01361ce825480970e7419f82290c7e315a020c041033901260a381490ab22b62023c14f0a3d00f634385a90dcd0056112801c8027138c11787868017004c005801500960dbc02480a7014a027400a800b002619ec29185570ac615b42b8883b0c02203442a813314d6133c421803d102a0134031881f080e3224619884101ba03b461b8824807b0dbc00a8013001619ec2b88855013a029c05285630c0215b440685571076133c2918049115600f446280471082009423a8af7103d19ee367836f86de23222fdc5fb15e902f633d80bc919b2acc05e41518bf6054222bc5fb08ad230666780bc8ccb199405e48bf95be02f21d3c5fb074d22f669380bc87b70f6c05e48ad99ae02f233bc677017922a62fd8994914f17ec55841bf837e02f2450c5fb14151b562fd86d4913f17ec5034899978e02f2449cb2b0179063e0c780bc840b081405e482796ca02f2017c02f01791f4e2fd8d1c8f8f17ec68d417582ea02f23c5cb7901791d5e4e280bc8e772cfc05e4339867202f238bc5fb17111bee5df80bc8cb72e1c05e4659983a02f232bcb2d017919562fd86568c972dac05e464995de02f2147c28f0179183630680bc850b0a1405e428d851a02f221dc43b01790a2e14580bc8c8f17ec32c46418c8202f2322c6450179190e32480bc8c77192c05e46338c8e02f230ac64301790a4e2fd82928c27185405e46118c2202f22eac613017915062fd8a54888317ec22045078bf6195221fc5fb087d0c4e2fd865a84732b5c05e42258dde2072026c44306de2324024836b009a0a5c61f83131181012e42d88c50dde2332023ca6b113e012409988a706de23240258047114222ac01e8b3f15ee2d1405e88bd112632542038675047208945ed84f889f72aa453d8cf486df0dbc46244f5873e33fa19dc4370fa609f2024c04911310b66375881c85a71a24563427980360b4a0cac0d90e31059629d8cc0825314ec55a40bd949234cc39d8a390676292405e8d3281cb1ba404440bd8d8e1c5c39d8a390f8e1cec51c80e5149a23bc4fa853d017a25c4078873b147228344ec88c1117e09e44998c8900c6290416c84f513160b2451789a3099e0cfc3c58bf90e6a16143d387af03a205943de8a9f0eaa24442f3848312a6162c0ec8195081204a412144f58e7628e44fa80bd12e223bc13c893305b2018c29e843f01e213d4517855714ee1ebc3bf886d02bd0b6639d8a3913760b6227ac8ef017a25c40788a0d117e009455f8c290b0a0b6213cc8ef0a7a02f44b880f10e7628e450688bf059230b427a898b004a30a42c282d913460f3413c44f58e7630b447780bd12e203c446089b115ee244452089a303be0cfc1cf88a886d301e40a4836916ae07b226cc4f509f605f20f1c3cb03c61e6c456897c878f09345f6416b83da05ac5ab43698aba2642178c4170a0d0b6605e8971072a1b7c52c89a30d060e744a942d78452186a14ec6ef035905961da8164852b0ed46534255867e08dc3194243867e0e4a103c54300c6150205eca4d017a26020b2c6df0cfa29620b0c18316bd044e0ec8160817b0ebc05e405580aa1c8205eca49017a29040b28113078e28e20b2cc5d15a6343441341138b7e02f41b48a41040e05540b283c10226262c51180ed048624cc12a8a4b05e230b455d89f50266018c0af8757151633141a289a284ab044c4c580ed0d7214fc31d86c910e20d443c783610226262c6018a0d13b2086c6868257019e254c18f8c0f0f3e0a741378c9d03a61362121c0bd162e290205ec20702ca0f0450689d9117e17745e98a4b0486254c39d8a39185a292433a86cd052a1b3c30b8a230a4615b44fa8659080e095400389110f8203b40ef86fb10061ffc35685d514f22cdc11c89a307420e3c03e82d705b2076402f84bd017921665b48b368f8f0a54511473b94920f1e3778a4c84ab2ce412a424397a6292c103824314462aec42c8a0d117e0f1c51c81dd0e761b3436786170ab627d420387ab0ff2200c3ff835114f206b452c8361167a1f1c4d1847b043624cc0678bdd00ae2eb239dca3902261cec4c543c7878e29624ddc59d14b1090e5698243164a209e4dd835e840f23bc58888271846081c2ee8af58d9e1b342b98658959b19ac624482788e21d4c413420794822c441034abb8a5614e4616485997a2244239dca2f0e762aec635438d8f0e0e34568842c8a3b046c1af4369948224441b08b391a19095666e8471104d081e6868c5d04a905961f781131316268c1a2836302ca06b41e6836911de081c488885903d607ec51185bb0a3a28e2103c3ed035a230410380a3149207c43778a38840f064c1f689a306d223bc52c8113035a2bd44c5836106c60c5c01b80dd043628344ec88bf1266081c2ce83c714921b7c4a9866b0cfa12541c68a870e7e047c4fa856109f9)) (q (ReplayFast.packedGroup 6 0x27c42588a3d002625b42bb86cd125e181c03186170e3e243450f80ed0a460e342c2821b006e047c06b860b146e101c2798a3b0ffe1f7c53c8d5108a9182e36683af0472115c66885bb0b87073c1f744e587320e3638f890d002625b42588a3d075e22dc4e88a050dbe0494366866b15960d8436784e50bde037410d894f147628dc2e189870c1623ac39a8ad30ace1bcc4f8892f00c60c7c1c6888c8e6b00dc367811f150e035c3218653055e15dc6a98cd108ad182e009896d075e12c451e86df06c21b342f78a37147613944a7821b15960374367856b163a15cc50f8a2b10b227c22e1c01312da0ebc2588a3d0dbe0d8436685ef0d9e2b2c2e18d4f02ce17ec456860a8b87004c4b683af096228f436f83610d9a17bc27286cf0e3e1cac1cb865305561bcc2e18a610aed1cae1d78361159600dc543826119362b0a38fc01312da12c451e83af03262c2459c83610f96086c4a7872b0dbe1b34578866b1596212453485ef11d6305450f8a3b093a28dc109871f130e302c67583d703221f1238fc31f0eb618cc4f8870f98d22cba347c94f01721a3a36ec01312da0ebc5888c5d10b6182c6aa468f8c1630920a1c43b0285192e3f286c88a9f153c325460b802625b40878d4c8c0f004c565896c8b872b4c42d86f3173116e65f185ed0a46326220ac399082916ae1a5807c8b2309540ce45898d2e184a2c1c1ed02f515f633e82410bf109f643d800504fa04ac5f0450b867e0e7c1a9422f90e21ec44348d41045d12c66668a3a893709541f84403875233c2009c01314750e1e093864a802728fc00986e9147909e618f87ba80f70514056401380260f7c57c4013870e28fc4db8a1f002628dc20188eb00f627c413c83b30936253a13cca1f002626dc20188eb00f627c451b827909372c0451584cf0d9a18cc0928a3b0ba20be64a2882919e909e650f8013136e100c475807b13e228dc475894f071224bc1188a1f01e222dc5028b01145633642678279130e1a640128b71185216144d44279960228ac26786cd0e4e18cc48681250ba20e7c4a287a705f101ee0788a37136e110c203853d18aa1cec2e8861d00f6161427987ff14f222842f4866b043608dc4a783b3065e05bc17982ed09360c3c13c407b8c3a17442038125067e12c436f866b09f21394419894f0f6208dc03d44b1872a0ecc2dc87f2880728dc201854b13e22c745158a6909ca253c51d823710b2037407b889b1219100e201854b13e1100e51b8585024a0cfc58e8a2b099e101c29384eb0ff2200c4a287b10ba21cec497823114d2169448680f7079f0e7c1ac40138d8e269c50f850b0b0a26dc19f858319ee15f44f888eb01e2182c00983b3076a1b744a7890d079e0d643d78a9f09e6100c25843cf84360f3c32d4013936e160c67b860b01e227c419f850b0b0a1b5c57b8a69125e11ec2d2849300c624342f985f90e6a12c4320821b03a2253c0098477130d160e1ce839f129e243433f8cf914d115f650f8589163a28ac11c833f0b0a22dc5028cf713e2160c1ac821b0afa253c33f85f9092629a22c4c0dd01ee243444d8a688b07149c267833f00421e9c3d7826714fa2a7c1fb84eb16aa16cc646457d84522bdc497450b936e049453484e508f619f467c894f121a12c425ac41718bd12c619f839d15ee24bc11480f706b21ebc3f087a7151a099c01088b713a227c425888eb163a08e43678a2b0c5610cc2918a3b07ee1a243478ac700c212f464044b193e20f3c11c43878d8e28fc48389b7073213944a78387152e23ac58989f114d2107c33e8cf90be6243425a8640870f28dc3638907136e0e1c497873b073213944a78125096231ba1c3c6c7120e26dc1cc812509ca253c1ce833f070e34fc33a8a3a870f1b1c48389b7073213944a781250eae2a5c4f8838711d513961d989eb0e9a2cd442d868300310e1e0318c6f0f5a117c1c3888c896b03ac1d483cf146e08dc1ad84b18f5a29e467a8a3a879f03ac57b892f0452029c031862b0f5a117c1528387863e28ea17cc4cd11d50b26164896c836f10cc360846b19ce13e2098c1270d9e06dc291856b0ace158c51888f113ee0ae451d813102661b344c686170c9e190c5218a030a3e244c52885d1134a10cc09e82f9151a15f430342f988660ddc0ee87db1042070417c86910ec621fa1bbc3cf0d2621fa17cc2f90b8612d438e84d50b5606143a0880685f316242c8871c8383017c38f41b78aa2350c5ad413d8b5216bc6258a3081cf0fbc18381c1019602b205bc34f0bba1f2449a8a1111861f4c05b8c8905f502de49a87d30ba20d3c2ee87c91422230c0738b7316f61e9c3d68a8b08be29e411980b681cf24d43e9834f0bba1f2450888c301ce0ddc13985d1067a00843878407070e17a4030882910662a2c546878f154a082428581b705f22cec09e437781f224d43e985d1067a0d3c2ee87c900422844461837708be29e405b84e51a290dde07c89350fa6174419e834f0bba1f240108a1111861edc05b87850f0e2b445eb40b784e60cf40108377154a06dc28584b105f202dc6a242fb84e6174419e802101e2160c5b98ba3152604cc09787a70f5a10d4546845f0fb20bec258805d0e791cbe218843b0e5e28c2431c10f106b2c4400e4815866a20d23e2c4e303551df62b483128ecb293c3aacb6111e11cb62d08be88017) (ReplayFast.packedGroup 6 0x14142918059053615f637489728537086c0d6829b0a871bb462c429b81ba185c04e8193023a1b2406b887107061ec4451835680b3025420f850501ba24e429181ad13c225d448389a7137e23cc4238957067e027406b83a10706263c1ad83cd0f4e2a2c692805914660a6c2a6446f835a11bc18684a98dd223c2186c41f035a24e42828565020231ca088c09d083e0d3c254830d0a85027620f834f095e14142be84a902b60c3404e810d0eb617e4088867d189e2f045e589490096271a3adc09d076a107c257834f0afa1d6c254409d869e15f404e81ad0dde003a2bec41f095e14141e387a5065223e447f867d0afa0e7419f85f90be6086c01b861702b60c3441289150202315c46747a5883e02742578505035a1e942f985f70cfa34ec57b86e914e91e961da841f095e02740d6830d0eb61df42fc475b8bde1b7a340c91317d20414140409d8bba301420f85f3061a12bc28285f9006e24e42918913134a293c082809d003a332c4aa4543869e06b40c98503001f0e6400785651271140e14e8502801f107c1cc85051332003c33e85f90dbe00dc1d9825c8a071bac527430d82b613740d6834f0c9e190438f830d0a861a020adc1ad02b6193438f86ef13ed056e20f834f02b6064c3d285f90436185c3ad85030a0a148c62887c507fd1d6e20f834f02b6064c3d285f909ba06b401b87cb023a1eec0aa8241061a18543ad47cb883e0d3c0ad81930f4a17e410d86170032168449c85230e7a265c4fc87c5867e0e7c26d47bb883e0d3c0ad81930f4a17e401b84dd023a20340aa86150ca20c323d2c41f0cfa1b5c00c801b002224e4282880d0ad204723bec6e91781056e0ad81ad0e7a1d6e4fc87418dd227da39ec1ad082a0e2c39accb908291af62ee8c050dea2f020adc41f095e14143268905022e04141da880d02b61b7a2a1c71f024a06b42ee80630d7a150c38580a58dde02922a1c54300c60e7c14d822915391c7e1cc856312711af6092841f0cfe2cd42fc84af0732086c1cf85430535181e30381550e26266c495867d0c1619345128cf913da24240318cd5073e18944a58b35092616742fc854304360a6a312c31f045231b4053460b944e170e2e181ac8c0f06b41a7830d11ce14bc51385c38dd22892297c1ad144a12ae36784a78dde15c2186c1ad061a2a5c47884ab12721bbc2b1446f8dd60e62186c41f0952185c1898415094e271c46c88f309560c34237852f18f9129e20f84a90626129c2b486db14ad12a62f985f70cfa19fc212c01b0849129e0d6846f09471cb437483fe88df1b7c33e8713138e24e454b877c80072534001826f027e21345d589468133286c47a40958132025450c8a110e6a11b62ab86ce88cf167436f40998132284204ac09514210c9e30b86cc812b025404cc6ef143102563128a01012a238c04bc5710d9d025625186c108de11b42338099012e025436785230ada158c4f489fd064e12a44938af7141112962de81c50b85128e50c871f0c0e27a43058a150d9e1b3430b8a110dde148c25384a50946158c2ab89fd1402133c20386bd0ff51c7e23780950132119c23680970e3e282239ac6e914291c7e50886e904722852303c607142a1bce31986cc8dbb15bc30fc2010b9d16ae1d085aa85f7187c17d40598d86016228bc3cd13950f5636183d483ab075428b43778d820dda09fc4a5027d09ee021827a8dab1b0460f41c18a860702256c6c109591ac635e8c8a8d1f19d44bc455d8d762bfa0a1c55d028517360fe88148b7f1aec36a45758b7e15d22d3c5bf0b4d15de2df85768b7716fc2dd40138b9a004a2e3c5c70025172e2e580128b93172400945c58b8a004a2e7c5cf002507fe0ff80128407080c00941f183e2004a100c201002515362a680128ab3156400945558aaa004a2b7c56f0025131e263801289931324009459d8b3a004a261c4c30025166e2cd801283ef07dc009459f8b3e004a2b2c565002515c62b880128aaf155c00945638ac6004a0fdc1fb002515862b08012882b004c2b084148c8719f437d45d588761752312c607142915b62b68012895312a425284a30ba218742038c70864f129c25284a300c618ac22987db04ce2a3428886ab064d182e3748a108c0f28443748a1889cb151c5424327894a12a430141d7920e06b20c8c191015a032c0d540bb81761e940eb8326801f005c007811c897f14cc640416983da0a1c0b48b56896310ec63c441388fa104c3e784be88ab1a1c309438d83fa35ba148c307052108261f182550701044e12a81be805b051401640bd899e1ac410440138962004c4db8907147d004e2588a3d002625b41d7838d0b0a044c6a78b110dba2c744978a371456115405e86cf152e28ec4f88523143e101c26784eb0ffe29e434784a1845a2cda22ac4b1147a004c4b681130dba0ebc6a785fa822712c451e86cf096228f422a8cf7002625b42588a3d071a1c7c47584e508aa0e244978b011456243450f80ed0a4616141d789d1140a28dc61487f910061ffc1a88a790c0e185c31988a90ba228ec1198625129e02e40928113130e05441b14113951604cc0b081130941181e25886cd1479115638f890d11d6139450f80ed0a460e342c2801312da12c451e83af13e21b3430b84550c9e190c51b85d1080e13cc3ff8a7913b617a222ac01312da0ebc1b088eb09ca))) (q (q (ReplayFast.packedGroup 6 0x4bc491813f175508ae14482a30222185c1d7805304ae091c1288109043606b44d38d1f12c624dc4ab8b1108f623cc03182dd131e08ac2a482a484570ebc58888f3134e0f341a286bf12c61e1454587bd06ea049c11580db02fe331c67c8914845702543c6877f0f0a1ef43c3853d118e278406e8b47180608ac2d542dd812a24dc58888f300c614f406788c713c2185c1b180dd01ae2d1c1c0838307420f0412a8269149e02bc18f829f0f0a1e1c3c787bd14e608ac1a585ab0d5a15ec53782c50d1619bc3a242898546044430b83af00a6095c128821b035a0b744d38d1f126e255c4fc8615149e0c7c1398289131d09ce1a283cd04e6274a16ec05304a206b416e83e98dd224d216ec3af00a606b416e8b11060b1ba46b642dd8c2e09443748d6d13ee23c44d286150a7e0c14144898c8547003c30542898caa0d8a088c3af00a6091c08485f30cf62ba400c41098bba30140d680530bde19f400c8109172e1ba43668d1e8213014c33e8011003606b42ee8c050cfe0d3c12e8af70ef9014e0d685dd0222269c144833f05460b7408480530cfa301433f80190036004420d8bcb12920ff4114831f0bee193440682d70956271a16bc0f118da0d62029c00f05ba014c2fc85f50dbe193424984288213014c0078aeb0e25014e16e82a3051206b40888907001e1b642fa865b00a6181c4d94053812a0b7436c85f50c9a185c2fc84010cb60e541518111134e0a2419f81ad120e014c45289c3135e24944fb83b5076624144a380f7021208a418f88e106b21e9c3d68a930f7a117c1348273054a1e7c4bf805d14e216aa029c28905ba1b642fc8401072a0a8c08889a7067e06b4483805312420ed447b86cf01ee31345e7405385120b7436c85f9080204444d381ad120e0b5c0298aab076a1b3c1b2c70b0ae1014e1ca8365137a236c4808053077a1e1c5d34365872a0ed41d988cf11f2244c0298229063e1e1c39f42d788020e5419f80f702121b3c626852301ee13cc277858f099e155c51889b511d20ecc3128c2a82130cfc36780f7072a04242b8836507660b5c54e43658a462e042b842dd854604445e089630bf217d420b8313022206b44d382dd079a263c1e08963178217e420b89f90846124c1518937120e26fc0078a270512293c67c86df122a0ecc07b89570c4a23cc1c0814111310b760888963178217e42498c430222258c5e085f9082e27e4249840108f60a2400782a3126e06b451389a70dbe025448389bf118e278419f83b5076624544ab80f704520d643d387ad0f7a331c1c7834b030a060c1628a6f0106016c39042a38512008408889a7001e06b41518af7144e2f044b189e1118e293c2fc85f515b6233423d83e90802123424984230d1a33e436f8915072a0ecc07b895705ba263c1e683ff110a1b9c37785a906c90ffe04a833f0f621e0c1ac8cc7071e0d2c11a81850306278a1b2ca270b961714100857911e6115c09384c085bb289c07b83950d1a27e446389e100420ffc479853d0dde0b74403887d06ca1b9c2d485cb0b8a0f9c3ea857886cb0f0437287d507ee28ca16ec095067e29945398359184220b411a82230d56134453782c50cde1d0a151c1ad0222241c16e4289835a0444483828905462c6c16ec9bf1696193c3f542a395ee25d2144c111035a241c00782dd05120b8408889a7035a241c4df8b4b124225ec4de8aab0cfa236c2fc85f50cb6105c249861704e62abc4d787b700c6117c36f82a307722fd216ec1ad0222241c16e82e1137e08e40d68111120e003c1b083650db20ebc1dd86550bf22aac5a58423023d0b760d68111120e003c144c969172e2d344af8975123633e42fc85f50c9a190436788fb0802185c4b989650dde148c2b882c911aa25ac03180ed099e10cc1448450822306b408882dd0af90c163598305155d0b7616e839515d6106e00c801b0022314c1fe839d11ca17e216ec1ad0bba0b7400c801b00220ff42fc86e918090ffe2e6859085bb19f42fa86170bf2124c24684170802016400781ad0d660b741ff835514ca1bac43486c90a462ae42e7820116de23821ffc6af067e266c4cb853b0c950b7633e8059001e06b467c86e905ba03dc51243c7933603dc47f429b8e96183402441db8152223a088c361075e01660d68a1b0b29003e0d6841f00b2003c2fc867d0db2286c5a5811106c22e5a007c29b0bde0f1c2d086df03b6107c1e385a10a0a06b41ae83ff0a86076c20f83c70b4214141ae83ff00b206b41da86eb001d0ffe02c81ad12ea241c08889be83b70f1c2d0829b0bde01640d681db0e3e316436f8111075e31ea1e3c41f023a0a6c2f78059035a006400d8a1b108604445a683af0dbe0e6437583ff15960c3627b86ce8537107c0d685dd0be63014366877c823b00dc00885a10a0902763778be880b3107c0d685dd00b20274328811d0e0625942fc8b1b0cfa056e50d8b4a823b016404e865113ee06b40ad86f1135d027602c841f0be617dc20d867d0dae34ec00c8939101a159c35e841480b3107c0d680590be617dc20d867d0dae34ec12880190a0a2e5c50d8c59061a027202cc41f035a01642fc867d0db21b5c00c801b002214141868a1b10862c5c5cb809d823a064c04e40598c8a193c20f83c704a60904155825100b20554186846f07fd01660d684a3043616fc20f81ad1272) (ReplayFast.packedGroup 6 0x1e9c09b849682cb0d9446741378d9e099c09b88f1163a15c40b28a30826f0cfc0108bd9151a0e7434686ef004215c42ab888b11d204dc2198c83098107964fb84a711c1018619f80f106ae1e9c3d787ad15161ef43bf845f00c2251c48289f704f209a413684a280c303c419f83570f5a117c3d7877f0f4e2a2c03182a104d209b403081e48957190430b833f00422464492893511ee0e7434680f706b21bbc3d38267151a1b3c255855704d231dc49644a980061b1c0d68907024a0cfc029842501760034084821b042612a44908919124a33e41ce88f701ee0d643d38267095708e43678935095623443778557125a10f463a891c8953014c109800f00061b1c0d68907024a0cfc21280bb0212086c254894119f223e41cf80f706b21e9c3d78a8b0efe079224bc8d3153a15c20f2c8f901ee0e7c4a3849711a6018c29e81e502be049c1c1893d155e19242ab88bc8953014c109820b000606b4092833f084a02ec006810904360e742378cf90952241407b83590f4e1ebc3d68a8b0f7a1dfc22f849711c2128e4e188a504721b3c3668aaf13ee148c30b897f063e300c1bf879f0945125e19f8496898323c446b843d096b1bbc2ab44a98212000c0d68cf900a6084c1058125043608e4030c76f0f5a117c3d7877f067e00843d38bd90f7a2a2c1ce8aaf092e0184489898d11e22fc4236843c80c318ac19f8021063e1cfc3468b9f054a233c46b806100b60dfc251c3c100f9125e58e86cf0ae21c2c67684738dde28c2237c0030d8e06b44838125067e014c10d89bd17ea26bc16b84579556236a05dc003021212d2001c0030a26318a04ac095017510a604a85aa85f7025417d4137812a04da063c095018d009604a8024884702545e6407d812a01f220fc09509d1105e04a8a6e87ff025440240e9812a03a21f4c09518310f9e04a8c38878f02545f943c3812a2eda1d3c09515c10dd604a8bd486e302545ef4335812a11ca18cc0950e2104ee04a813a862702541e1409b812a026a182c0950e510bc604a87e885470254392429b812a273a144c0950df108ae04a8536819b025454140038546000c1444055835a140c23340499a52289a00bc3cd0a6a0e7c28580f70b1e33b43d387af0fea311c54587bd0efe2a7c43d839117e213cc135818108121d3a001c017052e003c001810900a6086c0d68395076a0ecc212847b019a269c513895712ea245419f80f706b21e9c3d68a8b0f7a01244c78aaf079a1bec1c889f903060152024c00f000603344ba89a7067e014c10d8395076a245451380f706b21ebc54f83b312ae005c14b84250db6042402486fb13f208ac4798625149d08ae37d89f901ee0ce404f81fd015214d42c7877309e628cc200829b0be502a604f84c70b96173c2ac85bc8093003c00180cd12ea269c19f805304360e541da8915144e03dc1ac87af153e1e9c5468017052e0ecc21286db021206b4182804913f210fc1788a33099e149c2778401062617ca024c021082e17cc52786170d1a0c64134822b0c1202a41eb8307086201241f88a330ee6080218ccceb0e960dfc51985bd04aa0f9c3b984c50b950c160078003019a25d44d3833f00a6086c1ca83b5122a289c07b83590f5a117c3d7877f0f4e1ef41d98957002e0a5c212810911e603dc18289f9074e2eea182c095067e231c4f084170be6293c30b831f04f21e7c152826904da01741bf83c100f9033600180cd002d0bc6560825d87b20122115c21305250336029829707661094066857d035905962198758819b06b435983b50db60e54029821b001e059453288690dd203345128a0f13ee14ec36440cd835a1ba400786430c520334512416586a60d6c19f83c6819b1acc37486c9028e1bac29188f10986187a00bc0cd110d0036006801704b9033600182a305120ecc1da839508f6003c0848053043606b412982410502033c17880cd134e289c4ab8975122a293c4fc833f004203dc1ac87a70f5a1ef4546805507820f344c7837f157a0b741348a330c461a3463b4055812a231c4f08391071e0d2c0c0818505820b146188a6f0102102402a40cd835a15f41d983b5072a11ec029821b001e06b40668741012a228c0b286390c4e28944d28955131a230c4ee89130a760f3407b835707fe1e9c4018a8b0f7a15ec43d838f05fa0b141b8851682cb1ba45128165131903360d6805304a6090414083950212086c65489f7134a0cfc16e862718ae1bac11588f1040217cc2c88073092e123419a80cc85bb22fc1458a6105710a8e0d6831912c50a2608481ad08ce0e2c0848cb908cd08ae1558383028212a2001c053035a0944115800307d10446375859c800706b41158cbb012a0a8c144822b0a7606b435981110c2e0ebc0298257048e096c10d82dd1286204c0678b1111a6018c0a3886710e221bc545878f0fc2359415082690ea224f41a283cd06ea0f2c15b8955064a000c64e42dd85460a2411581ad0d66044430b83af00a6086c16e830516221ba44788d650cbe051a20dc28106331ba45f442dd8a7606b43598617063e0c6465a82dc863b080c12a4319875e014c123806306c6218c47842dd863a0c6418f83af00a606b416e861700a6086c15082691ada0ebc3a8898c85bb025429d86b30c2e086c1a283cd0d920a84433886f1ada277454587e1019e2c441ba88f10266)) (q (ReplayFast.packedGroup 6 0xa2c3a58339014302840c743f981ee21620c7c697031d09961d9826487b7086c06e803706b221021b2c365074b1bd43778a5286cb293c1a3c6eb14a10c96159816900e6126a064c4ff1a0e03240be43238a8e0ba620a89f685cf327c51842c9890a11fc227429f8b3a2fa2142c1ff0992004a139c4c90b9d096e2948259882a289210fc2850ba9082613486170d0e17fc30841f38b3615940868ab70b921c640d440b5816a08aa0f2c56507322ada087c3af162223dc1cb8825049e043c3c441cd8ade2bb20b8c32d03d900c60d480310355058e00689a082bb01e42b4817c8237000c4b74107820e046c140414f8aca1402088c6eb01ff002c0f281f101460fb207dc4cf0866324207ac347043e0dcc095826b0e11034607a8411064608ca065c0d101f502ce07f8141041102ae0068a21022228942e18a2702c626cc1d780ab1256266c05983c106c22b2c54380dd006e098410986cf0d9a148c06588e7023e053c31989ed02ba260c33b88ad04aa14640fc861306160fca0aec11112960c7c11683450e7e1e143c3878d15162b443bf87e1056e10b450e81e308d9053e055811102c626cc1d785c3144e0d845438acb006e032c08f86cd04c2084c4a58a2512560c7c51086750c8e2c0453188df1305032e2e1852f144d02ce2e18a2702c626cc1d783ed022202ac0ed83ef029e28a40658337060e07444cd8a21144a24ac318894b063e08b41b08acb150e037401b86cf06fe148c0b8898311ce047c139815d03f6184c413875d086227b43ef897c8157266c5148163136602ac1d785c3144e289451081f30dde02cc18b83ed078204444a58321039a242439d86190cea22bc4e4846d03ca28744c1834504b220a42f6825713da102c46584290f0620fa12cc70711cd02ce39d868d0222252c0e689090742186433a80b30d46213c42b885115921e8456882df05ca121c16282c101020962059c73b0c3204444a58675016620cc41f85ed1046111437789ed04af194c2b686d281671cec34681111296073448483a10cea1e8416f82e5058a0b0424080b304ae2b2412cc6ef0e761aec45789c908da06c450e83c1158e1b9a12bc6751052336a122c3c1036107ce0b189b303cf0ebc4ed40cd83ce03320f2c2550406002a0e6c361167207ca0e4c3450a2e0e443c0857f0fae16da0e2c183030a105a0e1c6e9145106c61f683ef03e2028a0b2c9b302c7286c514415b839a1722088cc09022226cc1d58a2514521bbc0ad41118222241c51440db85e60bb406081c301b504461dc8c09035a1b7c088871282bb05740b1813300c6287458089ec82bf07c410180ac81570ebc055415b88ce1c4a0a5c59d0e2504de0068a2082130ec439340db861e02b2027c4010966013c22589ed0ae618cc23240bb8ada155c15c409f8b3a056a016c09f005901d60a4820102f601d412a8ac0813b060c06f819e80a703ac3124017875a2ce2007c2e7103500360018af700061b1c0d689070212014c007800d04b6091c12b809d002e24845e58acb0d9e08e421f80ba802f014c0068247013a095c00186c7035a241c084821b002e036c4de8aab135e2fd431e88db00c614f409b864107b617cc218840108a2319c3f14137802e000c36381ad120e014c0068247013a036c4d78aab11b614f403189bd0c7a095c5fa825b1086056c092810904361aec346827312f6195438b8363136a1b6c1dd86ef0d9a17c409087850fb60a7c25f8269096633ac24f85bd011603042e5412188662a343fe8bb90c11036e029800d048e027412b825b0006042400781ad15960ebc11c86cf0dbe10fc05d801917d2036c2d38571023d036e377859e81770ebc14084671622035c2bb85210b76073c0ed81c507e1005e00680030d8e06b44838109001e1c4c4d983af190a119a006c0030d8e06b4483800f001a25a44d980170c0e190200bc6cd0005003600186c7035a241c00680171242257c366805304b2000c36381ad120e091442180cf137a02744d7863d024a0cfc0ad8109043619042f880bb0dbe0e5417483bd093e240425980f715560e9446d87af0f5a018c29e82d7175e1dfc3f0845f02be0a8417b8325036212fc09f84528177056c363890700c226f200bc053001a091404e8109035a2cd400b8bcb00c224d204ec0030212014c32680bb0be6006433d4017801a042459a800f002e17cc2498b66802f04dc0018125067e00340848b3500a60964122821b001e06b430b8641087e052c0b281c9013a2c7442a8d571116237409088cf01b6005c46b41c98b3a025c4e3409d83921c2c2d2809c83930cfc1cf80f706b21ebc54f877308e5059640689f700c200620a5c43f024a0cfc2c280f106ae1e9c3d787ad15161dfc54f845f155e30a40b2880d12fe00642ce865513de036e0a58cef01b607242dd416580c614f443c815f054213b42fe81b104da0fe209bc00d02122cd40d68b4d12e60186377859c801b000c09281ad00a6086c00684250176018449d891b0d9a259430b864112e60c7c09b88d50d9e31ec2b841378d1a1aec0aa806304e6256c09b86ef059104de4b5843d086609a430487a9053d018602984250176003400181250d8e06b44838109095219ec2f98061124225041ce846e80c302ec00186410c2e003c0d681250212014c10d8cf909560cfc367806103ca05941cf80f706b2) (ReplayFast.packedGroup 6 0x28c15d8015031e1b1c014811b0936094c035845b0a0d046e00a841b103901ee1d2807a80d700cc035407b850e07b403d800a8203167400c407b850e07b4210817300520d7401b82a7055600340cc403b807604040e68b51005201ec01b8173028a046a0e6c02904261fdc051816987b20e1203dc1690aca01ec16c801482d32d440f680fd1962046e05180ad05760dec244403b802a1b1c01482ab0076040408d836502d105de523816d8dd2290a0b4c18f06d211042b4845d099209541bf411b8ad20da422c811b1972005208ec33f0849046e1008cb109b216f42e3403b807604062e18014807701ec01d811b0202207208dc03b00f6005420d8101805200543638169031d02ce26a87a280f705040808172807700a401d811c802b005403d8177023602cc5a9411b80520ac408d816d0da102ce03d80b30292157c07ecb570b0502ce03d8177002a02cc57b89f2816701ec0bb801513de133c05989650052063c2e881cd01fa203411e8947132e0be44fb40fd831e1744267807b02ee0054059896502822d5c0b981ed132e03f40bd8945120a15c43fc8772839b063c03d8177002a27bc05989650052092c4a389f719ea20c428f86cf153e24143b98570816701ec0bb8015005202cc59441778052063c03c83690ca62c543c885730882118203dc01513f201ec0fa8177021a05720bbc07b052e00a40bb86a512ea2e6c522818f0ba200544fc83691466289c26781cd085e08f44ab8a4f19ea111441441cd80f607d400a89f9039a06761c58a5280f70a5c01481770d4a25d45cd8a45031e174400a89f906d228cc10d8915134e01ec51384cf01ee03944a287a680f70a5c01481770d4a25d419f8b9b148a063c26e807b01ba10b411e8957084a293a03dc01513f215a403d838d07ae06720b9cb5703da05ca0bbc01513f20da451980790052086c0598b31028225d45138b5703da05c40b980dd01fa24543b980fb90061ec44d380e5867e0f3a00ac029031e110c21f801502922d5c08d81ed02f605cc2af803704ba1f5200ac0290436063c1b5829701ca049c0a081770a4600544f088c71466229c352843312ea2e6c52285d10c3a0af4513856501f6211c105823d12ae294c2d786b10a5a201c4058ad10fbe1fb42f28d0b0592180c338869307d2147c13d8c3b134e0d0c07181830e6d03ee00a8a53002a00a41258957003e05dc0c7821b01ca049c29188a7146605045cd8a45057a289c2b282970d4a25d421988c713c205ac0a280a30d62203c3c1851f07e230ec4d383c104aa0cfc0578428802b03940bb8141005215c407d82530482005207dc0e502ee063c44f85710ad6148c0938029043607a40fe80fb057b10cc2358ce70507174430e8b7483d305dc0728571028200a410d818f161628b40f484070ba218744b585e910622a7c593851f121507f652381c38dde290a0bbc44b02ee07f42c8417782fa03940a280a3089e0dec15d8029006e03940a08443031e1b3c42381698482141a072cb5703da046c0bd802916ae07b4072837d054e0fc2072c0e5146605a42b28a27099e00a45ab81ed023605cc52988c713c2148c06e821b031e0f0412a80af134e293c43b8a4504a20934120897512ae2df419f839d122a0d643d387af0f7a2a7c64b842882d303945ab81ed023605cc221857516b22c1208dc029055201cc12a837c81f7321451440e580520e0c15586cc819b1c2c48b4029831e05a419282690506114c0bb817b02e6037401480cd01ca03ec50b8a331616242c2b88af7087a28b4674883681f7114c0b4817702f6157c1b2855881cb2c1c55089f8819b033401480e50dd228c2072c0cd02d2114c0bb817b0dd61562066c02902d2114c0bb817b146a294437a8558805305a4229817702f603ec2b8802914a2293c072802902d20c94229817702e603ec0b88283134a27dc06680b31a6103960148169064a114c0bb817305060a1c03680fd003903360148913031e0c94134845302d205dc0bd8523001605cc07d857107020f9415e861701ca133c0e1876d0f8203740148255015e0f041ca83df02aa046c35683fb0bb2175c1c78391030a060406682c107662552066c8c306260c1438e8a990eee164c06682ca838710cc3608809107212b437086088237166426786c10d6e20dc3a4833f02350396014817702d2114c0bd80fb0aca289203ec34b00f900a60bb816908a605ec07d85710aca00a40e18a26805305dc0b4800b031e0c94229817302f6148c07d81710ae20e041f282bd0c2e09541e086c101ba0a0c1348395099e03944f088c714a627e460b8b7d134e1a342198975122a182419f883f106e1ec43c18a730e920d641c884ef090617642eb802903890ab63ba866882ef0c940b48073055a126a0b8c0790ade05ea07dc0fb01260d9207dc0fb0a12114c192826902d2063c0b8817708ca095403983e302f603742ba8b611826290a232c453070105de229816915ee15d40bb4453864a0e9614383a4864b05a4005832501460f941c24171952e05c21d2c14506f61224056417181f6293c1a380fb8a12063c1d28a9715ee024c3f786ef145227ec52384b901f6163c28f891682d305c40b4444f87e232c40514177889605ea03dc1ed071a01ec0bb444b80e61642222c945134d10f65188a35168628b2216cb05144d10961ce8ce4831f)))) (q (q (q (ReplayFast.packedGroup 6 0x16745a640bd8d8602f2039c07312bd02b61f783f307ba072c18480ac821f0ebc10083ee80c30db40a7891507be0a5c1cb8be5026e02ac08786df122e0184194410f852e043c467873b07be2f94487866b019a095c23680ff120a242c47e853d026606da0a7c36d122a243c0a7891683670ecc091414f91f6053c39d833f019a06cc236890a8367174401088cb106e1d2426781791211053e1c48904826f2b4c127851d104904a60758402820b134c268841681970e84663834b03890296268858b09d5016e0108128809f1ec45688b028007000c027801b00b60ed44d78415076a160202dc01b009e000c02d89af014a07ec0ff8117020a07b450940a58dd627ea02dc01b0e6a013a00dc04f0006006c39e89f88037016c02780030246006c4d789bd0eae159c45a89b919ea20cc3d88c6f1325006e1a7812300360034092839d067e1b3c2b389f309f627da00dc3b50eae07fc08b81050036203202dc04f0006016c02785a3000625d44fc811913fe141202dc6cf0ace158c4d783b50431013e51280030246013c51489ed0dd2289c3778140809f003451080ab12d233d441987b118de266a001c00302460294495860b001a013c29186ce809f048c512831f0c7a02ac4b48229004222bc4e48193144219d4027884f10ae214413387b10f1e2b4439f875f083a07cc5f788e700b61ab42238b1d06ae032c50e404f8246289451080ab12d2013c3d6876f0249013e33a831f0c7a08a4221845f14f209e439f875f19ea07cc13488e7009e2c7435182b908a9029630589b30a3e02ac39d8a25130625a44cd833d073a13ec09b40038b4602941da81b30006236c086814e8007048c05281b3076a0eec4af8993067e0e5400189bd0ac622d44dc84fb18de23043d6892108be2e9a001c3b50776257c001899283670ed46904003937e013400189b8814b110c0d980a5043306b40ff811918f5029622180a503ff168c006842a814b0d3c0ff81b30b46048c082821f035a049400686df0cd6089c00d80a50f5a31bc0fe40a594f21634052401b8b461b7c00d849d001a1cec12f823d05a2076c10c8307032108f61f983ed1992138a113c105022e0a04342421f86ca06ca105c015131d07fe69081b283e708dc2f641b3824607cc2d18443001a264c4dc81b303fe257c08c81e70dbd07fe4dc8123073a31bc3d68a791372048c11b86df0cd616e40df8563137d07ce2d181fb001a07cc0f68c530036006423c80110ac6211c30081191716271c0268cfa83db168c36f87b310e612742e581050e3206aa0f4c415001a2dda0f3c50510e61dac1b341cd8192173a0dfc6df1a2613f20d2c3491ab1066631f8be6831f08042b7807507de0f6412a85bd0509039e1bf838101ce0fb20bec6c70005048e4aa89590dd2048a0b9c54d09f905ae31d821e82d3089c1784145875e1eac3ff8a7913b60a0a091c17312ae05f42b1894b0aae063c09181690282251c0a2891902d6055400686d90dae25444a48c89092224ec1b18361094a00dc54385cb03f6047a0c7c957024605a40a08947028a24640b5800d12a2252423383af127632240bc894a82d3255c091818f127e05f42b1894b0ada251c0b58089001a254440089490ba218742338cf9072a0ebc47c893b01d605a428d833f0fe5063e4ab817d0aae25342b689470866158c4a5866b011200344a889df09f22a3c411417d8d9e255a012c02508e905ee27e8c3d091a173a0bcc5630d9d05ae0b58173953a25620b5c8d3012e255a0b4c0eb0d9a1b3c4aa8653096a251c4aa894d153a21dc2b1894a828b1cec4ab41418ada1992091c959120e250208dc083010201f61a2807c81fb24dc56984710d4a2e941af40bf8d220b143a28783071d02861ce82370fe5005607e893715e6028400a88f312ea0d944d380ff076a0ecc48a895701d6293c08e80be822710cc34686e7110622043f887ed0a221aac2ae40fd926e2bcc0ce83af01fd02fe0068a4481432bcc49b8077014227e203bc28b0c7606fc1ec8255014601da050c937149e02fc17080a112ae110c07e8a4512ea08dc08981be817f24dc0df821b126e110c07e8a45017e293c050895702260ebc5c94113934e0f04522862f0cea231c4f08975067e0e7408987a70f5a1ef453c834b07222f142f6851f080a102c0e28914822731bc4ba40fd851606fc32282dd04aa2e6c15a40bf802a23cc5138937149e02844ab89a7051602fc07e80ed14bd03f64ba80fd10622a7c0ef8a3314c20ebc04240fd83ce2cda05fca27067e08dc1ce804913ca1a3a050c113065e0a2c59980a114c2211c198823d017e2a241d982f281430a2c050407b8ee603dc30d4015926e00545794073920e25da035c18503020e9a01dc07303fe05ea014c00d1371002e225807b0e96005465c807b02d2028c15d80150d8e00a40c7811b0482141c014806b040205f407e81410076137408d823f024608040be844f001609540d28272823700a4035820102fa00dc07e8141031e110403d8169014600ec10d867b1076046c40f8179101a1174264825507d60d74132411b802a00ec2948029006e0504093807b02d2028c15d818f0d6a094412686511082204c4068433164211ac19f839d101e1ec41ed406b80f6046c65f806a823700a4120807b02d2028c15d8015031e1b1c28383650add01ae0b5807b02d2) (ReplayFast.packedGroup 6 0x2ed4115404d8026293c0188913134a2894050898d001623c4006804d011e25cc0508a510026293c1d78110811f0084391807794ce051a026c7670a8201da00dc753003500c60098a4f012600c4136897280630f7c05688f10026293c1da80b303f6167c2cb8b63001a0fcc4d28a43065e028c5a7804d038e073c4fb81ab0062172c261808e81ab277c0dd40a1814226f2056c01306ca004c5278419137a0ed40098a4f01aa042c4b98419137a002c0fa8021021a28942cf8295001a1b7c0568b4f148619ac0b882370f8627da06ac0a1137a07d41da80b30b3e0a541f781a9038e028a059c01306c902860098419149d024e20c89bc803711c441a40138d8e088436383df003602844788013122603ec4b983af072e2c4443180928143028457b8a42814302844b9801b04da244c39d80b30ff2099c06a8145071227da06ac0a112e60ebc00d873b08da095c07f8a3113ee31d44c640b3814225cc00d826d12261cec07680b308da095c51881df13ed02ce076858f028a30a412f40a180361b1c059800d1486028406d826481431b1c4d3801b0d8e02cc12b89f701e20e7c050812315ee290c06d83b302de1cec0ef80ff078210fc518898d0fea155c43640a184ae27dc00d80f1001a1cec0508a42816702cc48940a18ba2101c30e80a081671b1c4d380210376294460289df18de08dc3d881b880371b1c4d38a2500362b944c6800b0d5229444788a31162a27dc29982b902620a5c39d8af70d9a05e42198a430c2e035409e85d10a5a0ddc403880b15a21f7c3f681c10c061a4406f85d10866263436389dd11860cfc68587a30166135c13d820d1a0a17a403d848502460e9c08483d103aa244a06fc1a712e503563588a5080db0d340c180df09ae035440785148037294400d8913144a1b1c1e6876515ca28c40d389731a4a2b8c03641a7872e0ebc5698b410127358c3c4406d8b6205e200dc3df0d8e006c60081ba80270ed447881f50eaa2d8c2cb8ca7084e004c196806c802729440fa8b63194e024c19780a313ee071c0e781a701ba004c39d8b1d146216bc4d68252802715c400985c9091e132a136c3ad167211c466e801c81f703ec4c68271149e2944136800d0ee6290c5188b270abe27dc3698653016e18ca136c0f70ff2200c13387b1163a28c42d7826d126a1a64129426d963a28c4049873b07ee27da07dc253137a002c49a823104e2293c07b80fb04d909c604b8a4e84db2c9c0a6c54b13ed036e0a68a6b137a00345218a4f0ffe29e440187b101d607844c686cd04da1cec32989a713ee039427c821b046e19ac0918b4f076605bc06d847684db0d3c3e4835a84cb1eac3b9825f93ee09765808a3080f7293c11082370cd6269c0dd891300f61ec407280f701d61d520ddccf917d101ee5278221134e0cfc1ce8237004206e449a86cf0a4601ec4fb81bb144a15ac2b1891f11e106ee419880301ee2db203dc56d1602159c518807b144906e6419880f0e761b3436786531632148c4fb8283144a158c2a8813d02620b9a01cc55309fa2adc01c83fc82d706ec0dc414385d6048a037c143087601e431d816b00de0dba129c00d148509460558968849f03b460184ed0906162c1b8424d961a0542125c3b90245090647a88f10dde026211ec25507d9062e1a28a7c8133062c11e809911b505a635584df09a613440b487f2847f1a3c53d8c6e847b08f411f824102462a9c59a4241847e1b3c2b188e70aae23a42b688e111e2271c12088d5075e2b2c1b080dd04362162120c8f1046e216406e80f7119e33e40fd83b51111028619f80a0847f16744e340b98172048a11ec00d11d9087e1e48275078905f610f817d161d089e2ce8b8a82fb05f410f422194a2241c4de421f864e00345228631149d08662678133056e14ac45841f38cf21f9a0f6c59d12c5078e56482f10fce0c642ed86e71036251428785b6824b0dac1d78acb0d9a1b3c06e86170c6628c44f782b900c60d84092821b03da0afc29187850f0e1e345458a7315a21dfc3f081e31762158c50e41ed85420a9413483170c262ef41f641cb867e0e7c67641a38b3a167c19441898bae19a20a7c345079a0e3a09fc5d904da1812039c07312e504de20386bf0c6e1ed43ee887b0f362a4425d813e81c3018c00288b90f6a1edc07780e1083e1f7c11081a3152101ce0c48239026e053c0394189829e04dc0c4807380e625ba0c4c14f031205e44b441898396235409b853d0c4625dc34686bb029e258444a86cf0aae25ac21984cf15ee246c0318c3f12b625740f684ad0daa044c1bb880b07a21f7c3f684bf08a218242ae868908fa12f4204826d17721ab41d383130e12324c0c480d483db04dc0e588d5029e1b3c2ab896b15ee246c61f895b0d8e25dc483895f12ba018c219853d0c461a3435d8961112a16cc2da81ed1772182441f8837107a1f8425f845108fa12f420481f3024e1d8a0f9c12d05121a3434f86a103e60bd4181815f058207fe210812283e70e9c16383e683db018c219853d0c461a3435d8c6108d621143ed880b04e212fc22887ed08fa12f416941cb812e053e3778976805f0b74145802e826f25dc367896518f615b2039c6c700e604dc367856312d2155c4b584cf0ae22354291814f19fa1a6c3ff873b14f2246c2508b490245053e06e80ed11f60ed40fd8bfc826f)) (q (ReplayFast.packedGroup 6 0x158c2b8856d0036023c23680bb0bba1b3404f8055002e01c4474892d0c8e049200bc08f0ada027c01e8183002e2034088859d0021005e04785710ac6005c0808018813f00f41b1401b8d9e023c23685630ada15c400d898512fe01c4565401b811e00f4236836302aa006a047c09f011d02ee04f808f007a0d8c05d80bd8ada1b3a05dc46d00aa0034516893113e6025c0bc80bb0d9d01c60d6809f00e202ec05e8055807a01540d880a907e6057c0628311056502f61db80190b3a2f2a00cc03d022203d408f8087003102ee04c8557052e006c01e8361043604e405580dd0d9a185c05d8c3f1312174405e40bb807a0d8414b80bb01820fcc148830b0c25035e09988b8818300f405d815f01660fb418883150c2502f62038ba0803700f40c1813d02a2006c5c8409f8d8e05e4632408f938201c6125809f10c100c624a849909f900be52884dd004e002c11083af005e244c06a8071006223c40fa83ef00770fcc1ee8309014100c626e8027149e1b34110802f122601c44c6800b126a035401d8a43045a13740138a4f0d9e002c49a85391486230c4ee89a5068a0f340188d030c6627dc031841f01c204ac097813680e30ebc59c81bb186e0d8408a8beb04aa0f5c1ec81f907e6030c36b8190805f13740138a4f04420ebc00589350326163c0068a43005e2634366836106c6086c06e80bd15862e0c0d380d7027a0e0c1c0822500e20c4406082930c6627dc566808e817b0d8c367800b02ce218c2fd88ac805f13740138a4f04420ebc00689a51486002c49a89dd068a0f3409188f1163a00bc518814d0b5e149426783a1045a0f341a286bf0b1e02f431b8407102213ac43e87f90ffe1b9c3de8bdd14f2198c1c785ed058207ca091c00b126a1c34681825e805f00bc09141bf85aa06fa001c2d5000506e616a81da834f0b543954183964a048a0bac2d5150d05be16a83e082bb2a240914155988a048a0a3cd490245051659e8122827b11dc091413988d2048a098c2d517e904463a68122821707bc091410993ae048a07acb350245037e167812281670cac09140b185aa1a12056c3bd024502a6197812281470b54130408b85aa022a050c2d5066d023e10a812281130bbc09140878d06048a033c2ed02450176179812280ab0924091404d8762048a01ec3ab024500ee1d68967002e35b437e4031801624d452186470ab628c4267813307a9009e65c8026805f2c445928d2f0039009e01388f1006200bc4de4031821e0ebc10083f3061202cc00586d717d230040548336805f29ac5124027801624d451280270d6a18a40a3886915a229ac4de83af0d8e00345218be90ba20b8410d85e50cd60152013c00b126a289429f89dd1186009c4c686b9001a290c587814710ce21a44378a8b04ce2b242f187e1011226941a2829b10f60f34002805d04d203d415b81270fa228c421c8a9113ee1cbc0ba803d0c25009e53589bd001624d429f815505c22b2c10d80dd14a21acc013802f048e084c33b8beb14860f5c0188b0f028d00c6005893510d229cc5688b6d13ee10ec2c4402f806e002c0068260804f29ac4de83af14a21acc56580dd05c200dc10d800b126a14fc46182d5043a2dfc5928891028e290c4d28115019e035c433886918361dc44898383070229cc568840d0af6095410b83ff06662b740438be880370a3c0af400b80260d940508027131a006c01d80df0026293c52886b3134a02844fb800b11e200c4489872314ca21a456a84e5005e290a01dc44305d2006a013c01b0142037c00d80a10062244c01380dd01d623c4100815d040215941cc81cc804f26940188913073e0d1400d80a106aa1e9c545802711e215941008a51000a049c01d81710732173c68384fc804f29440098a4f134a0d140188913073e0d543d38a8b0d72006c1e6887b000a21740938a31064615341aa8a6510d21e9c56486c9041220ac373401b934a00c44898013149e0a5c4ee88c3144a013435c83450146006c4b9839f01ee0d543d38a8b0f7a2b24056808f0796009c0338a51079a21ec42e81c904121b9a033c34507920dcc17e838e804f0d1407b839f06aa1e9c54586b90796058404787af153e02442c78afd03ba1d840d0844d004e02c41158067043e1c12056c013149e0d1c00d89730026293c51289a5009a0d14018891301ee0e7c1aa8a6510d21ebc54f87a701461ae44ee80ad146214a42678afb0af61b242418a510f7a2a2c1e6887b000a053c4a282fd041e04e42ef866703c502b600d8973144a269402683450062244c07b839f06aa1e9c3de8a8b01460a5c2848a51079a21ec002814f07220bf469c818103061c5200dc0a11636004c527804d003623c451280a10d72290c05689f7014618ec0098a4f009a006c4788a25134a0d1435c8a51079a1e2c218843b043228c2059c29f0dbd02b6018891301da004c527853f15aa101c4348a7308c613cc33585850e01028e0098a4f14a21bac0098a4f009a1ae451280a1014602b44788973001a0ebc5218541053e0d842e881470dbe086c65b40ad8026293c51289a50062244c05188f1011e00342a040a3934a013452883cd068a004c5278a25014200c44898201003625cc1cf80f70fea0d540938a6502e221a4051401b80360ebc05040a3953627da049c4cf01da0d141cf858710ba2afc0ec81d30792) (ReplayFast.packedGroup 6 0x1ae4d08989011225bc09f839f067e03dc23d802113aa22ec36786cd1486148c30b81c308ce025c236856d036623b451689f3099e014c102868d0866048403687a70ff20d646148223046a162c20b82890559007e5c581ad003e070c233401f836626841e6808912de04fc1cf833f01ee11ec4ea88bb021e167467f87f50f4e1ebc3de838f198e046c1a582c5038a01ac00f8235015e0004045871b0802102424f84c313e5043e044896f073e02244b786eb148a0f3419e89d5117633b467f8a2d0f4e1ebc58e87bd012223b408d81a6807700ec0874089811205dc5224139827a0c740594113827a075c0ea810b047902ce1f683ef0166057a081c3af002e1b7c565830d023d023600b83af0052025c0d8811e8113144c4dc83af002e02240fe8097011a1b7c5658b8b09221274081811f048a044a081c0c10206172c38c8060822707f428989b9075e0234367856d13e62e2c23d836104362b2c06e86df0cd61b340b181ad08da28b404480ab012e23b42958a43002e275445d811f07421cec07f82af0d1a044c4c483f30b6604cc63a81d102be1ff4407880905ea1da43cc87830312046c09c408d83fa089a044c51313720ebc5218017053a00a61cc802880cf025c52240338112019c019808c83b71d9c0cd8a450c5e27e2074c0210d9100d601a80e8839715340184127824e153a01ac035032107261e6807d081e01aa0dfc3cd00d506de06081cd07e506ae4d3839d0231047e1b08acb02ea00dc08f416f879a1ef4564814f06961b9c16282c10e121a520b2c119075e1a9a09fc1cf03921b7a080c1cf0dbd008e1188023195d03a607080cd09fd02ee2998816806300c461e40298ac604b200dc1ad0036059408889bc803700a422b816f124202ec4af8231137a18c44d5889d01e232244d781b70ce606ac4c9833f06ae1e9c00d81410ba208cc0d68a8d128a04fc074401b82de248405d895f046203c40db89bd13260cfc1ab87af153e1e9c13381ab0cea322431889ab113a14e45e18aad0036108c2f087cd037e0404494868d0359040607881cb185202b408041bf935e195c21b89b50eb206b20dbc0bb12be05bc4908c89135e03c411889bd0c6200844d581ab173a10742f68bef0282195c35686ab082214e44da83570f4e1ebc1338a9f037e170461441ab81e2356c419416f88ae00344dc8389135e02ec4af89bd01e205bc4da869b0e7505be4de81ad096a1b3a080c58510c102ee00680bb08ae005c4de89b90cea1cec490816f020206ac05d86f283270d8c1268360817706b45e480bd017606b20abc67509f220c43f084070c4614f4219869b0326055c22840bb935e005c05d89b9036e1b3a05dcaf7017506de4de867509f220a454688cb0dde2eca05dc0bb0d9906ae38789ae832719d40db411f8326047a046c1930119022e0c9808a80c306ac03041a983520182056c0ad00c1075e0f58060822f045c03041d583f201820e7c3b500c107361d680608207040c03041c98b4a0182035c3a100d505a62708168812714ac04941bf986a0c02074c6ab01d101f61d0807c82431b04090411b8742046a096c00d037d044e35d811280db04b403641c78d8a08620d3c58f034d01461d48050803b322400e407b8cea01ea09fc6bb027d07062a38620816f002c05b41b78a4e06da0ddc6cb003106be432816480eb15bc03a419b801634da0a3c017028d05362a3814c820f041c439413983360b940c08138834f03b40ee81a080df15a40374195873a2682053c0eb014d06460d7806083071b141a2877482a30e740a841678ce21d1a0aac87b10ea13d20a8caa310ea21ea034c069067105363a081ac824b0e3c1c882cb030a049203bc0770999052e16182c5082d04de076857a82630e640a5406b871e331c160806a823301cc4ba4101863604c44de40d582320182051c6c7020206b404b80a3026e03541b18b8318ba006400b86ef08da12942cf81fb0dbe172c24880b082730c841d340a38272003400b80d5014600dc1b1413981aa0d8209bc1ad00320446377817881ab03541d7810183ae248206ac41901a9036621f88ac81ab0ebc49040a180421de204bc1ad0d8e241c0808111137a025c050807281871b1c48389bd014303ec03081f500160ed40dd80d507de0fcc18481b90142030c36b81ab035e03640c84097822204040178096825f1ec4072412b810e2f2a092c3350f2d048e11f89a680131984004411583ee0182088c6cf053a15c2086c0871715040654b852e81df02a40d983f281c30434030404d809a0182001c3a30752000c03040cd8b360182062c1950b95014618f822900a103060fd8060813f32ac118850a80c3245c03082db12290186066809f00c21b34367856d0177003432340b9867e0b5a04fc9170472243c3668633120a185c367852300c223dc48986c7120e240404f8073002e2f9418f822d0cea1bbc23680971216233c0d38063133e23f204fc6cd0c66241411c890f013e2424367806111ee244c64484a7119d027e066817880c31b1c04f8af71226018447f409f9202241c48b408f8c5e2492038c85f03c101564ce81e0808b08a40ee83a9040d009629984cf004900760788ba3008a08c417d4019801624d200bc1ad002e006405586ef005d006e20880ef163d006612581ad002e02e456986ef003a1cb408840178d9e))) (q (q (ReplayFast.packedGroup 6 0x6b4483801b0002004c08c83a9067a002c1cc89a7079a13ec02280eb10ba1fd40938a32808b158404c820100de05c40ad8078807306b410586bf002a24dc46389e1005e110c483801b0026289c022834f075e352c0b280ed001606c41e089a7068a0e8402580391466133c295813300c21fe461485e70906162c2088085019e0ffc650803080c31afc54587bd04ce0de40a7834b0a2a0b0419d405b8a56133c0d68013056e30bc0e388970f6a16cc21b85d314e61f44241813a80730ebc01c404b805e0e841058345035a03b446389e10026000433a85d1017e012c51984cf0a56060c37f87c100af104420680ca8097004c1d080010cea110c284800f1052276c66d400f802617440d6868d068a1afc3de8a8d1592062c1c888230dce13440c08435001e16da022ca27041600bc0008013023208dc1d4833d01ee0d643d387ad151629e467a800b035a24dc01783a90416110c025804511e5012e483801b040205c457389a6808b01145198555134e00161c38004808b0cf40d68013099e01c43078abf184e14ac40c85b507a602d201cc63b0aaa10ec25885d506be0aa4230402f835a241c00d800b005e15b406081a300d601ec2e7402f835a241c00d800b0182073c0358963098600a624e8060804f07340518471168e2b2a005c1ad0dde00060178001035a004c28989bd00521b1c00c800b004e0e641d7812d17d21b7c20a85230a9a159412089a50cd621cc08389f70cba28c415c886b01ba018c44980d7131900a60178513137a00041d78a4f0016025c2368029023e00bc0058001075e03040db81b90b7a02e2018c3a10296053a017c1ad0dd60314478803103ba004c00c822d035a241c4de8001149e002c46189dd069e00bc1d7810304a22b9433589a5146214c401c898d1596064c33b8b4080730e8400c836b068a0f3405087b50f721e543df877f16ba015c03e4031800206b448389bd069e00bc12880d51595007e0d681c9002500064b98001003e004c02281ad00621acc04c812914ca21a456a801913ee10540364001808a144c4de8201003e0ea400982370062002c05780190002012c4fb805b144a15941cc802d0b9216f465e814901b200e2025c075146232ac19f825b09b5000602280190402007c1d480310026263454a8523000227dc02d8a25073205ea000c98d008a096401880af0032004c00f83a914b61eb453c884b0f5e1e9c54a833d13ba230c07b804b0cf205a465580130cf21ef4545833d046e06b400283cd128a06fc08d80cb0bc2000438d404b8062004c00c801f075202bc52d87ad14f2212c56787a70f7a0cf44ee88c3046e06b40118b5d081a06fc655401f92e600c400980191972007c04c806d134a105402589f6803f144c0188cb9137a04540e781a300d6023c5128415003d023e3358031002608dc0d686b30f8627dc36e807b898602c2022ccb9006300c40098119035a023c5278019144a01ec04b88f1014e1eb453c8b95008a05e2049c013046e2e74049812f1065024e07180f3067e06b41d48013046e2e7441488330f7a08443d080b714fe2d74160842907a20a8a018c019052e06b448389bd039e00c44c6808f149e289454b86cf0d9a2b9425785670dbe02c432388730cee045c340408f949e137400c80130232230c4ee86cf0d9a148c30b809311e206ec556808f0c65024e06181ac811f103420880130ba204644d381ab0ede0cfc69f87a70ce2084408289448063006414b8013023206b41b5833d0062034c0338a4f012601ec51281410356023c4fb4031867a0dac0d68907137a073c00984dd095e000c527807b14b6025c69f89a70f4e1b7c4788757079a2a2c01885510141034e512836b035a006408c8013012601ec08c833d06d6004c11b8021118627740d689a703562a041e681510f4e1eb40be826b15161ef453c8023000a0e44425840d0822034c20b85ad02dd04060a280a281e30e7c1188021078a1e6c0be826b0046179420685d30249024e512809312e501b6478806d144901164788045025227dc3d787570cae2a7c51287731461012608c820b00922dca051c0a3126d031604b8a4e816f0b8c0cb839280db03c40364093816e2632030c1a3032203140304025918e28cc08c898f144e009404940e1926e293c08c805313f102e60d1806b0b961ecc05840af8d8e004c316819a8143263415b8a30811f101c011408b9a5a2472044c52b0a6627b203cc0790ade054c0b8404f901e013c4034077846e0fe2036c53f046218d40508871045e1ec4335827e80b708c431a84070a76016c37b84da80cf004c3e38d190c620504527401b803626fa02ac0131a32023c00c4035809a044a00fc0cd0aca038401a40138026144c4dc4013948632a400f8a4500da0a74009401f8116019c476806d148a1cec00f808912de095c23689f3145a05e4510805513121b6407f406d811225bc49880af00da297408688ed01722c3c03b85450202136a03bc08912de02bc0368a5d021a23b449880b9161e01dc510841513e6012c0b14077804201da05cc1fd126201b45228a43063e0434476808912de297405786cf0ac615b451089f301722682086c17700cd040619f89a0815f02244b7819500d9022e04481ab00db043400f406b8346040200fc01f144206b40bb8a450222290a00fcb8b003e06b4035816d1489) (ReplayFast.packedGroup 6 0xbf4107851704fa1dec11d8411153217ac2e982ca8007000400f85130036001c1cf8bf90f5a29e43d7809101da004c0e881f102be080c08581b30032000c2c2859d034201fc0028033028619ac095815d0436336c39d40058a26007c00d800103660c3c05940038026007c0d680150a26006c0008007003206cc17a839f17f21eb453c87a715160d3c36f866b00560dac1e6860f004e003c3178003028200942aa8004805706cc36f808702722e3a013c39f17f21eb453c8021067e06b400987a717b21ef454583cd02aa053c307850d0722083c0c2800f0a2e09f43bd823b06e9003e0d683cd002613e4007401f835a1ba414f8059000206cc1cd4015835a00540168059002b005404b8001004e007a014c20f0249009e6548001004d005600080150055009e0d98026803f06cc0144015803e000400a803d1952009e1cc839a803f105465480990026009c31a814d01d227dc01780dd01d6030400f402f802608c4438878f0332010c3d88357002618d44348ad104621ab42f483f510e21e3c1a880011aca06640e08d0b05ee0d0404a402d920e006a013c5130002009c00d802b836605e4014c3990211009e6548018803f000405680cd03d2064200ac1b307322fdc36f400b825604fc5e5400782020462001c00713f1000600081ad0dd2000c00581ad120e006c0148297002a00ac08c40158006002c0bc80270026000c005800100520c7c00a8675114a270c4f6801f012e090436780a70a461e9c3d78a9f134e04dc1e1402b812e1b3c2b1801f075e047a013c00b0052000c000801f00a6009a014c003001605e40098001000600a405181ad120e006c005873b0c32174404b809908da19d4055802d080e13e429e8157105220c445989cd0f7a2a7c00f83af014a03b401580ff19fa13cc4c289a709a6164c018402d800600a40558013014606b4483801b00161cec2e88097013211b400a8001114a270c4f7801f075e0224267808d01da03fc1e0897f134e0d140c186ff0f82062402b40298052002c0bc8002805304640058003002a0004009801f08da025c016809919aa00a439d892b00ee20ba014c01300520002016c92513da1cec07b8029823a269a013c0970131007e0d68907003603040e7806b003e02c2003c0130c321cec02a4003800e00544fc81ad120e006c017800b0732000c1d786df025a02c44d381cb03ce148c2b2810714660374479806301ae263c58682e0800706b4483801b000e002c0138399005e0a5c26e88c713c2005400980010cea04640708003013208042b281e50b9216a44d380930052263c01680690b7a211c146874a8053004c11680010cea06b40148aa2805f001c26e801513f200040ed88c713c206b4483801b002619d410586bf008a0464005823700060cf41cc8027005e23cc0758353009e1ebc3d6877f14f217b42f284010d5605cc5198533026602ec2238514805f0e64483801b067a137400182010aca173c2e489a70b5200a41ac80dd019100a61e686bf0f4e1eb43de8ac9159e046c373869d05c9009e0e780c100d6258c00fc7b30051001e5138015035a241c00d801f000e0a5c32e802702320ebc017898f06c20d8c0738175006e2ef432c8846805f000418f8013002a27e40d686ef045a0a5c483801b0cea0dac01d870f11e5009e5138013002a27e40918000800f004c00a89f9144e101c00081db118e27840d68907003619d449b820b001600bc1a78027075e05940d8853d0782001c4d387c1068a0e8408d838f058a00e40df81d90642017c25e87328073164c25b848a805f06b4483801b0416289c00a89f90002004c08c82370d1e0cf441488330f7a1ec40248201134e06ac1e683590722037407b817f039e068c0d4401f802600544fc8a270002076c0d686750d1a174427c882910662c8c546878f10a6157400f831f0d461124446401f835a241c00d8013000219d400a89f9144e13e43778829151a2d0c4188a9f0f7a1744346840703b6231c4f08937041609dc00f834f004e0ebc0b2802b036203b429e83c119fa13cc4d386af0b260e840b381c50721007e0008013035a289c33a801513f213e44148a8d1686082c13b8ac90f7a1aec2e8868d118e278408c833d134e06ac08e83cd128a0e440d280f701f21b9c26881b50319005600a800b017900560d68001002a1bbc20a4015934e06b4483801b0016007c1d78015144e00bc14b8039131e012c4f08443079a0d1401d88f301da016c5198555087631e4023817506cd00ee1d782010075012e00081ad1206004a01cc3af031e047a00fc015118e278401784430232007c26e800b0ac20e644d38c7f067e0ea400980010c620c7c1168675035a00e407283bf0f82214c3d68083010210a453c8caf0dc6104c351401f805e046400a8a270096269c221802f13c2231c07b801f0026000433a822d07520c7c01c879d05ca020c16f8b5d0f8206b419f80e505820b0c21487ad07a2117c0638c86803f004c0008675045a0ea418f80390f3a0b9404182df16ba01443e08631035a296c19e8a9300461e9c3d6826f04d62a2c22f8a790ebe212c00f82cd0f261e5c54c873114fe026c19a83c700ca04d40c381d302d606f2025c001002619d408c88c713c2024c4d3403994da303200ac1ad120e006c01c8015008b0ebc07e4015807200541058937005e)) (q (ReplayFast.packedGroup 4 0x3e05483f28013000400f85130036000c003c04d03460422001c01f134e000c14b80130a26006c0008099000a0084118809f073e0cfc3d387af0f5a1ef45ec877f01222a7c53c8007173a06cc03380230bca2fbc20684110d56174c012800900221ce4291800f0a26007c00d80010366004c332813d0115004619f839f01da162c273833517521e5c0e282ff048500260098411081a03b40d68513003e006c00081d102be0bd409283d1049e14ac273809d033e01040e2803f02b1001e000801f0a26006c0028013073e0d3c07682970cd606cc36f846700ce16140688007001206cc09e8b8e801f144c00f801b000204e44c740098a26007c00d800103a207c40af82030342042c019807f01be01740088262800f008419f81ad17b21ef4545839f0002055428681610f36053c1358008800b046400b803d03da0422001c1ad0026144c00f801b00020264076800700420e7c19f8bf90f4e1ebc3d68a8b0f7a2f6454f8a790006006400285851852009c0aa814f0a1a0bf41078029001e09f411d841109e100a600986730cda0092013c1b3027a03bc48e4025867e0e7c0d68001079a05540a782fd0051001600c8001035a144c00f801b03660e7c5fc87ad14f2008419f80130f4e2f643de8a8b0dbe00ac33583cd02aa053c307850d001e) (q (ReplayFast.packedGroup 3 0x60d68009005a000404385a101e9002665c8002800b000c0d686eb09ba144c00180010036001400b8073000e002404b88f10376036c3b9825c8013277c09f8be8800f0a740014005833a000e0008015000604c40d740038006025c0008513003e006c003801f0002000c0a389a7000a0464289801b0402004c04f87a70f5a2a2c3de8a79001207fc4c74009800a007c0008003028e046419f89e1002606b428983cd01e200a407d4005803e0004001851300360804077893680070004289801f0036000c002803517f601aa002c0990002007c289801b000a000c060804d00260024007800b1912007403581410531) (ReplayFast.packedGroup 0 0xd000a00040d68c8500050006000800717d1)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2305139 : (runProg 6 (evenMask 217) (s2305139,get4 s2305139 0) p2305139).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1.H1 := by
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
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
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
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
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
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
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
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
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
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z662 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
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
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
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
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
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
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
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
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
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
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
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
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3287 := (m.lowC 63 0 [62, 61, 59, 47, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3336 := (m.bitC 1 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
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
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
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
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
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
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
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
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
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
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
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
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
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
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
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
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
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
  intro h28 h58 h64 h92 h120 h125 h126
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u125 (R u121 Z2931 121) 125)
  have u123 := (R u125 (R u121 Z2935 121) 125)
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u61 := (R u125 Z3105 125)
  have u127 := (R u126 (R u125 (R u121 Z3132 121) 125) 126)
  have u117 := (R u126 (R u125 (R u121 Z3136 121) 125) 126)
  have u109 := (R u126 (R u125 (R u121 Z3137 121) 125) 126)
  have u93 := (R u126 (R u125 (R u121 Z3138 121) 125) 126)
  have u62 := (R u126 Z3158 126)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2305139 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3713,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z803,Z4116,Z803,Z803⟩,Z1712,Z2607⟩,⟨⟨Z261,Z3884,Z261,Z261⟩,Z944,(R u37 Z1909 37),Z2798⟩,⟨⟨Z470,Z3965,Z470,Z470⟩,(R u7 Z1146 7),(R (R Z2166 u105 105) u122 122),(R u64 (R Z3288 u62 62) 64)⟩,⟨⟨Z602,Z4040,Z602,Z602⟩,(R (R (R Z1390 u89 89) u92 92) u123 123),(R u37 Z2294 37),Z3505⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3758,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z868,Z4134,Z868,Z868⟩,Z1756,Z2652⟩,⟨⟨(R u71 Z321 71),Z3913,(R u71 Z321 71),(R u71 Z321 71)⟩,(R Z994 u28 28),Z1958,(R u64 Z2879 64)⟩,⟨⟨Z489,Z3984,Z489,Z489⟩,Z1198,(R (R Z2222 u105 105) u123 123),Z3334⟩,⟨⟨Z678,(R Z4059 u93 93),Z678,Z678⟩,Z1508,(R u126 Z2372 126),Z3534⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3801,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z894,Z4153,Z894,Z894⟩,Z1817,Z2675⟩,⟨⟨(R u71 Z362 71),Z3930,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1025,Z2035,(R u57 Z3013 57)⟩,⟨⟨Z522,Z4002,Z522,Z522⟩,(R u57 Z1244 57),Z2240,Z3399⟩,⟨⟨(R u71 Z736 71),(R Z4078 u127 127),(R u71 Z736 71),(R u71 Z736 71)⟩,Z1553,(R u64 Z2438 64),Z3593⟩⟩,⟨⟨⟨Z160,Z3840,Z160,Z160⟩,Z913,Z1868,(R u37 Z2710 37)⟩,⟨⟨Z444,Z3948,Z444,Z444⟩,Z1099,Z2121,(R u64 Z3219 64)⟩,⟨⟨(R Z571 u28 28),Z4020,(R Z571 u28 28),(R Z571 u28 28)⟩,(R (R (R Z1336 u89 89) u92 92) u122 122),Z2260,Z3439⟩,⟨⟨Z775,Z4097,Z775,Z775⟩,(R u64 Z1626 64),Z2547,Z3658⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3719,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z808,Z4120,Z808,Z808⟩,Z1727,Z2619⟩,⟨⟨Z293,Z3888,Z293,Z293⟩,Z950,(R u37 Z1913 37),Z2807⟩,⟨⟨Z477,Z3971,Z477,Z477⟩,(R u71 Z1163 71),Z2170,Z3319⟩,⟨⟨Z618,Z4044,Z618,Z618⟩,Z1450,Z2333,Z3510⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3775,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z875,(R Z4139 u127 127),Z875,Z875⟩,Z1760,Z2656⟩,⟨⟨(R u71 Z330 71),Z3918,(R u71 Z330 71),(R u71 Z330 71)⟩,Z999,(R u37 (R u7 Z1974 7) 37),(R u57 Z2922 57)⟩,⟨⟨Z494,Z3989,Z494,Z494⟩,Z1209,Z2226,Z3338⟩,⟨⟨Z701,(R (R Z4064 u93 93) u127 127),Z701,Z701⟩,Z1517,Z2382,Z3564⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3810,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z901,(R Z4158 u120 120),Z901,Z901⟩,Z1825,Z2682⟩,⟨⟨(R u71 Z367 71),Z3934,(R u71 Z367 71),(R u71 Z367 71)⟩,(R Z1044 u5 5),Z2055,(R (R Z3076 u28 28) u58 58)⟩,⟨⟨Z529,Z4007,Z529,Z529⟩,(R u57 Z1251 57),Z2245,Z3410⟩,⟨⟨(R u71 Z746 71),Z4085,(R u71 Z746 71),(R u71 Z746 71)⟩,Z1564,(R Z2484 u128 128),Z3615⟩⟩,⟨⟨⟨Z178,Z3859,Z178,Z178⟩,Z917,(R u37 Z1875 37),(R Z2722 u61 61)⟩,⟨⟨Z451,Z3952,Z451,Z451⟩,Z1119,Z2135,(R u64 Z3269 64)⟩,⟨⟨Z577,Z4025,Z577,Z577⟩,(R (R Z1340 u92 92) u122 122),Z2264,Z3451⟩,⟨⟨Z785,Z4103,Z785,Z785⟩,Z1646,(R Z2565 u58 58),Z3665⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3725,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z833,(R Z4124 u120 120),Z833,Z833⟩,Z1732,(R (R Z2642 u113 113) u123 123)⟩,⟨⟨(R u7 Z304 7),Z3900,(R u7 Z304 7),(R u7 Z304 7)⟩,Z964,(R u101 Z1934 101),Z2817⟩,⟨⟨Z481,Z3975,Z481,Z481⟩,(R u71 Z1172 71),Z2191,Z3324⟩,⟨⟨(R (R (R Z651 u69 69) u93 93) u109 109),(R Z4049 u127 127),(R (R (R Z651 u69 69) u93 93) u109 109),(R (R (R Z651 u69 69) u93 93) u109 109)⟩,(R Z1470 u61 61),Z2344,Z3519⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3782,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z879,(R Z4143 u120 120),Z879,Z879⟩,Z1765,Z2660⟩,⟨⟨(R u7 Z335 7),Z3922,(R u7 Z335 7),(R u7 Z335 7)⟩,Z1012,(R u101 (R u71 Z2000 71) 101),(R (R (R u57 Z2929 57) u58 58) u61 61)⟩,⟨⟨Z500,Z3993,Z500,Z500⟩,Z1220,Z2230,Z3353⟩,⟨⟨(R u7 Z710 7),Z4069,(R u7 Z710 7),(R u7 Z710 7)⟩,Z1540,Z2389,Z3570⟩⟩,⟨⟨⟨Z152,Z3827,Z152,Z152⟩,⟨Z905,(R (R Z4164 u120 120) u127 127),Z905,Z905⟩,Z1842,Z2689⟩,⟨⟨(R u1 Z389 1),Z3940,(R u1 Z389 1),(R u1 Z389 1)⟩,(R (R (R Z1073 u69 69) u93 93) u117 117),(R u57 Z2070 57),(R (R (R Z3102 u92 92) u122 122) u123 123)⟩,⟨⟨Z541,Z4011,Z541,Z541⟩,(R Z1309 u28 28),Z2252,Z3425⟩,⟨⟨Z758,Z4089,Z758,Z758⟩,Z1569,(R u57 Z2490 57),Z3644⟩⟩,⟨⟨⟨Z183,Z3864,Z183,Z183⟩,Z924,(R u37 Z1885 37),Z2760⟩,⟨⟨Z456,(R Z3956 u120 120),Z456,Z456⟩,Z1127,(R Z2142 u58 58),(R u64 Z3273 64)⟩,⟨⟨Z585,Z4029,Z585,Z585⟩,Z1361,Z2268,Z3456⟩,⟨⟨Z794,Z4107,Z794,Z794⟩,(R (R Z1657 u92 92) u128 128),Z2583,Z3674⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3753,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z859 u89 89) u113 113),(R Z4130 u127 127),(R (R Z859 u89 89) u113 113),(R (R Z859 u89 89) u113 113)⟩,Z1752,Z2648⟩,⟨⟨(R u7 Z316 7),Z3906,(R u7 Z316 7),(R u7 Z316 7)⟩,Z971,(R u101 Z1939 101),(R u64 Z2861 64)⟩,⟨⟨Z485,Z3980,Z485,Z485⟩,Z1183,Z2205,Z3328⟩,⟨⟨Z662,(R Z4055 u93 93),Z662,Z662⟩,Z1502,(R u126 Z2367 126),Z3527⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3787,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z883,Z4148,Z883,Z883⟩,Z1791,Z2664⟩,⟨⟨(R u7 Z341 7),Z3926,(R u7 Z341 7),(R u7 Z341 7)⟩,(R Z1020 u92 92),Z2028,(R u57 Z3003 57)⟩,⟨⟨Z512,(R Z3998 u127 127),Z512,Z512⟩,(R Z1232 u120 120),Z2236,Z3386⟩,⟨⟨(R u7 Z723 7),Z4073,(R u7 Z723 7),(R u7 Z723 7)⟩,(R u126 Z1544 126),Z2415,Z3578⟩⟩,⟨⟨⟨Z156,Z3833,Z156,Z156⟩,Z909,Z1856,(R Z2696 u120 120)⟩,⟨⟨(R u65 Z418 65),(R Z3944 u93 93),(R u65 Z418 65),(R u65 Z418 65)⟩,Z1082,(R u57 Z2083 57),(R u126 (R u125 Z3193 125) 126)⟩,⟨⟨(R Z567 u28 28),(R Z4016 u127 127),(R Z567 u28 28),(R Z567 u28 28)⟩,(R Z1313 u58 58),Z2256,Z3433⟩,⟨⟨Z769,Z4093,Z769,Z769⟩,Z1585,(R u57 Z2503 57),Z3651⟩⟩,⟨⟨⟨Z187,Z3880,Z187,Z187⟩,Z935,(R (R (R u101 (R Z1904 u69 69) 101) u109 109) u117 117),Z2772⟩,⟨⟨Z460,Z3961,Z460,Z460⟩,(R u7 Z1137 7),Z2158,(R u64 Z3283 64)⟩,⟨⟨(R Z596 u92 92),(R Z4034 u93 93),(R Z596 u92 92),(R Z596 u92 92)⟩,Z1367,Z2273,Z3477⟩,⟨⟨Z798,Z4111,Z798,Z798⟩,(R u37 (R u1 Z1677 1) 37),(R (R Z2592 u113 113) u122 122),Z3707⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3715,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z804,Z4117,Z804,Z804⟩,Z1723,Z2615⟩,⟨⟨Z264,Z3885,Z264,Z264⟩,Z945,(R u37 Z1910 37),(R u126 Z2799 126)⟩,⟨⟨Z472,Z3967,Z472,Z472⟩,Z1151,(R (R Z2167 u105 105) u122 122),(R u64 (R Z3290 u62 62) 64)⟩,⟨⟨Z605,Z4041,Z605,Z605⟩,(R (R (R Z1391 u89 89) u92 92) u123 123),(R Z2299 u61 61),Z3506⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3759,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z869,Z4135,Z869,Z869⟩,Z1757,Z2653⟩,⟨⟨(R u71 Z322 71),Z3914,(R u71 Z322 71),(R u71 Z322 71)⟩,(R Z995 u28 28),(R u37 (R u7 Z1962 7) 37),Z2882⟩,⟨⟨Z491,Z3986,Z491,Z491⟩,Z1200,Z2223,Z3335⟩,⟨⟨Z690,(R Z4060 u93 93),Z690,Z690⟩,Z1511,(R u126 Z2374 126),Z3543⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3803,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z895,(R Z4154 u120 120),Z895,Z895⟩,Z1818,Z2676⟩,⟨⟨(R u71 Z363 71),(R Z3931 u120 120),(R u71 Z363 71),(R u71 Z363 71)⟩,Z1028,Z2048,(R u57 Z3014 57)⟩,⟨⟨Z523,Z4003,Z523,Z523⟩,(R u57 Z1245 57),Z2241,Z3401⟩,⟨⟨(R u71 Z739 71),Z4079,(R u71 Z739 71),(R u71 Z739 71)⟩,Z1554,Z2457,Z3596⟩⟩,⟨⟨⟨Z161,Z3841,Z161,Z161⟩,Z914,Z1869,(R u37 Z2712 37)⟩,⟨⟨Z446,Z3949,Z446,Z446⟩,Z1101,Z2122,(R u64 Z3220 64)⟩,⟨⟨(R Z572 u28 28),Z4021,(R Z572 u28 28),(R Z572 u28 28)⟩,(R (R (R Z1337 u89 89) u92 92) u122 122),Z2261,Z3443⟩,⟨⟨Z776,Z4098,Z776,Z776⟩,(R Z1627 u28 28),(R Z2562 u58 58),Z3660⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3721,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z811,Z4121,Z811,Z811⟩,Z1728,Z2620⟩,⟨⟨(R Z294 u69 69),Z3895,(R Z294 u69 69),(R Z294 u69 69)⟩,Z952,Z1931,Z2808⟩,⟨⟨Z478,Z3972,Z478,Z478⟩,(R u71 Z1165 71),Z2174,Z3320⟩,⟨⟨(R Z620 u5 5),Z4045,(R Z620 u5 5),(R Z620 u5 5)⟩,Z1455,Z2336,Z3512⟩⟩,⟨⟨⟨Z61,Z3776,Z61,Z61⟩,⟨Z876,Z4140,Z876,Z876⟩,Z1761,Z2657⟩,⟨⟨(R u71 Z332 71),Z3919,(R u71 Z332 71),(R u71 Z332 71)⟩,Z1000,(R u101 (R u71 Z1988 71) 101),(R u57 Z2926 57)⟩,⟨⟨Z496,Z3990,Z496,Z496⟩,Z1210,Z2227,Z3339⟩,⟨⟨Z702,Z4065,Z702,Z702⟩,Z1537,Z2383,Z3566⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3820,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z902,Z4159,Z902,Z902⟩,Z1831,Z2683⟩,⟨⟨(R u71 Z368 71),(R Z3937 u127 127),(R u71 Z368 71),(R u71 Z368 71)⟩,(R Z1046 u5 5),(R Z2060 u120 120),(R (R (R Z3099 u122 122) u123 123) u128 128)⟩,⟨⟨Z535,Z4008,Z535,Z535⟩,(R u57 Z1253 57),Z2248,Z3412⟩,⟨⟨(R u71 Z748 71),Z4086,(R u71 Z748 71),(R u71 Z748 71)⟩,Z1565,(R Z2485 u128 128),Z3616⟩⟩,⟨⟨⟨Z179,Z3861,Z179,Z179⟩,Z919,(R u37 Z1876 37),Z2753⟩,⟨⟨Z452,Z3953,Z452,Z452⟩,Z1123,(R Z2138 u58 58),(R u64 Z3270 64)⟩,⟨⟨Z579,Z4026,Z579,Z579⟩,Z1341,Z2265,Z3452⟩,⟨⟨Z787,Z4104,Z787,Z787⟩,(R Z1653 u92 92),(R Z2566 u58 58),Z3666⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3733,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u65 Z840 65),(R Z4125 u120 120),(R u65 Z840 65),(R u65 Z840 65)⟩,Z1734,(R (R Z2644 u113 113) u123 123)⟩,⟨⟨(R u7 Z305 7),Z3902,(R u7 Z305 7),(R u7 Z305 7)⟩,Z966,(R u101 Z1936 101),Z2824⟩,⟨⟨Z482,(R Z3976 u120 120),Z482,Z482⟩,(R u71 Z1174 71),Z2193,Z3325⟩,⟨⟨Z652,(R Z4050 u93 93),Z652,Z652⟩,(R Z1472 u61 61),Z2347,Z3521⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3783,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z880,Z4144,Z880,Z880⟩,Z1773,Z2661⟩,⟨⟨(R u7 Z338 7),Z3923,(R u7 Z338 7),(R u7 Z338 7)⟩,(R Z1017 u92 92),Z2011,(R u57 Z3000 57)⟩,⟨⟨Z503,Z3994,Z503,Z503⟩,Z1222,Z2232,Z3382⟩,⟨⟨(R u7 Z713 7),Z4070,(R u7 Z713 7),(R u7 Z713 7)⟩,(R u126 Z1541 126),Z2394,Z3572⟩⟩,⟨⟨⟨Z153,Z3828,Z153,Z153⟩,⟨Z906,(R Z4166 u127 127),Z906,Z906⟩,Z1843,Z2693⟩,⟨⟨(R u1 Z398 1),Z3941,(R u1 Z398 1),(R u1 Z398 1)⟩,(R (R (R Z1075 u69 69) u93 93) u117 117),(R u57 Z2074 57),(R (R (R Z3103 u92 92) u123 123) u128 128)⟩,⟨⟨Z545,Z4012,Z545,Z545⟩,(R (R Z1310 u28 28) u58 58),Z2253,Z3427⟩,⟨⟨Z759,Z4090,Z759,Z759⟩,Z1571,(R u57 Z2493 57),Z3645⟩⟩,⟨⟨⟨Z184,Z3866,Z184,Z184⟩,Z926,(R u37 (R Z1888 u5 5) 37),Z2765⟩,⟨⟨Z457,Z3957,Z457,Z457⟩,Z1128,(R Z2143 u58 58),(R u64 Z3274 64)⟩,⟨⟨(R Z593 u92 92),(R Z4030 u120 120),(R Z593 u92 92),(R Z593 u92 92)⟩,(R Z1363 u28 28),Z2269,Z3458⟩,⟨⟨Z795,Z4108,Z795,Z795⟩,(R (R Z1658 u92 92) u128 128),(R (R Z2588 u113 113) u122 122),Z3691⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3754,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z864,(R Z4131 u127 127),Z864,Z864⟩,Z1753,Z2649⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R Z3908 u93 93),(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z973,(R u101 Z1940 101),Z2862⟩,⟨⟨Z486,Z3981,Z486,Z486⟩,Z1193,(R (R Z2217 u105 105) u123 123),Z3330⟩,⟨⟨Z673,(R Z4056 u93 93),Z673,Z673⟩,Z1503,Z2368,Z3528⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3789,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z884,(R Z4149 u120 120),Z884,Z884⟩,Z1799,Z2665⟩,⟨⟨(R u7 Z342 7),Z3927,(R u7 Z342 7),(R u7 Z342 7)⟩,(R Z1021 u92 92),Z2029,(R u57 Z3010 57)⟩,⟨⟨Z514,Z3999,Z514,Z514⟩,(R Z1233 u120 120),Z2237,Z3388⟩,⟨⟨(R u7 Z725 7),Z4074,(R u7 Z725 7),(R u7 Z725 7)⟩,(R u126 Z1545 126),(R (R Z2432 u109 109) u127 127),Z3579⟩⟩,⟨⟨⟨Z157,Z3835,Z157,Z157⟩,Z910,Z1861,(R Z2698 u120 120)⟩,⟨⟨(R (R Z436 u89 89) u105 105),Z3945,(R (R Z436 u89 89) u105 105),(R (R Z436 u89 89) u105 105)⟩,Z1085,Z2086,(R u126 (R u125 Z3194 125) 126)⟩,⟨⟨Z568,Z4017,Z568,Z568⟩,(R (R Z1314 u28 28) u58 58),Z2257,Z3434⟩,⟨⟨Z770,Z4094,Z770,Z770⟩,(R (R Z1603 u93 93) u127 127),Z2511,Z3652⟩⟩,⟨⟨⟨Z189,Z3881,Z189,Z189⟩,Z938,Z1905,(R Z2774 u62 62)⟩,⟨⟨Z462,Z3962,Z462,Z462⟩,(R u7 Z1139 7),Z2161,(R u64 Z3284 64)⟩,⟨⟨(R Z597 u92 92),Z4035,(R Z597 u92 92),(R Z597 u92 92)⟩,Z1384,(R u37 Z2278 37),Z3500⟩,⟨⟨Z800,(R Z4113 u127 127),Z800,Z800⟩,(R u37 (R u1 Z1678 1) 37),Z2594,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3716,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z805,Z4118,Z805,Z805⟩,Z1724,Z2616⟩,⟨⟨Z267,Z3886,Z267,Z267⟩,Z947,(R u37 Z1911 37),(R (R Z2802 u117 117) u120 120)⟩,⟨⟨Z473,Z3968,Z473,Z473⟩,(R u71 Z1158 71),(R (R Z2168 u105 105) u122 122),Z3317⟩,⟨⟨Z609,Z4042,Z609,Z609⟩,(R (R Z1392 u92 92) u123 123),Z2329,Z3508⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3763,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z871,(R Z4136 u120 120),Z871,Z871⟩,Z1758,Z2654⟩,⟨⟨(R u71 Z327 71),Z3915,(R u71 Z327 71),(R u71 Z327 71)⟩,(R Z996 u28 28),(R u37 (R u7 Z1971 7) 37),(R u57 Z2920 57)⟩,⟨⟨Z492,Z3987,Z492,Z492⟩,Z1201,Z2224,Z3336⟩,⟨⟨Z697,(R (R Z4061 u93 93) u120 120),Z697,Z697⟩,Z1512,(R u126 Z2375 126),Z3547⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3805,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z897,Z4155,Z897,Z897⟩,Z1819,Z2677⟩,⟨⟨(R u71 Z365 71),(R Z3932 u120 120),(R u71 Z365 71),(R u71 Z365 71)⟩,Z1032,Z2050,(R u57 Z3015 57)⟩,⟨⟨Z525,Z4004,Z525,Z525⟩,(R u57 Z1248 57),Z2242,Z3403⟩,⟨⟨(R u71 Z740 71),Z4080,(R u71 Z740 71),(R u71 Z740 71)⟩,Z1557,(R Z2482 u128 128),Z3613⟩⟩,⟨⟨⟨Z163,Z3854,Z163,Z163⟩,Z915,Z1870,(R u37 Z2716 37)⟩,⟨⟨Z447,Z3950,Z447,Z447⟩,Z1102,Z2126,(R u64 Z3221 64)⟩,⟨⟨Z573,Z4022,Z573,Z573⟩,(R (R (R Z1338 u89 89) u92 92) u122 122),Z2262,Z3445⟩,⟨⟨Z777,(R Z4101 u127 127),Z777,Z777⟩,Z1634,(R Z2563 u58 58),Z3661⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3722,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u1 Z814 1),Z4122,(R u1 Z814 1),(R u1 Z814 1)⟩,Z1729,Z2630⟩,⟨⟨(R Z295 u69 69),Z3896,(R Z295 u69 69),(R Z295 u69 69)⟩,Z958,(R u101 Z1932 101),Z2811⟩,⟨⟨Z479,Z3973,Z479,Z479⟩,(R u71 Z1167 71),Z2177,Z3321⟩,⟨⟨(R Z621 u5 5),(R Z4046 u120 120),(R Z621 u5 5),(R Z621 u5 5)⟩,Z1461,Z2340,Z3514⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3778,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z877,Z4141,Z877,Z877⟩,Z1762,Z2658⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3920,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1002,(R u101 (R u71 Z1997 71) 101),(R u57 Z2927 57)⟩,⟨⟨Z497,Z3991,Z497,Z497⟩,Z1213,Z2228,Z3341⟩,⟨⟨Z703,Z4066,Z703,Z703⟩,Z1538,Z2385,Z3568⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3823,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z903,(R Z4161 u127 127),Z903,Z903⟩,Z1834,Z2687⟩,⟨⟨Z386,(R Z3938 u127 127),Z386,Z386⟩,(R Z1049 u5 5),(R Z2061 u120 120),(R (R (R (R Z3100 u92 92) u122 122) u123 123) u128 128)⟩,⟨⟨Z538,Z4009,Z538,Z538⟩,(R u57 Z1254 57),Z2250,Z3422⟩,⟨⟨(R u71 Z749 71),Z4087,(R u71 Z749 71),(R u71 Z749 71)⟩,Z1566,(R Z2486 u128 128),Z3620⟩⟩,⟨⟨⟨Z181,Z3862,Z181,Z181⟩,Z921,(R u37 Z1879 37),Z2754⟩,⟨⟨Z453,Z3954,Z453,Z453⟩,Z1124,(R Z2140 u58 58),(R u64 Z3271 64)⟩,⟨⟨Z581,Z4027,Z581,Z581⟩,Z1355,Z2266,Z3454⟩,⟨⟨Z790,Z4105,Z790,Z790⟩,(R (R Z1654 u92 92) u128 128),(R Z2567 u58 58),Z3668⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3735,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u65 Z843 65),Z4126,(R u65 Z843 65),(R u65 Z843 65)⟩,Z1749,(R (R Z2646 u113 113) u123 123)⟩,⟨⟨(R u7 Z306 7),Z3903,(R u7 Z306 7),(R u7 Z306 7)⟩,Z969,(R u101 Z1937 101),Z2829⟩,⟨⟨Z483,Z3977,Z483,Z483⟩,(R u71 Z1175 71),Z2194,Z3326⟩,⟨⟨Z656,(R Z4052 u93 93),Z656,Z656⟩,Z1500,(R Z2350 u62 62),Z3522⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3784,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z881,(R Z4146 u127 127),Z881,Z881⟩,Z1787,Z2662⟩,⟨⟨(R u7 Z339 7),Z3924,(R u7 Z339 7),(R u7 Z339 7)⟩,(R Z1018 u92 92),Z2022,(R u57 Z3001 57)⟩,⟨⟨Z505,(R Z3995 u120 120),Z505,Z505⟩,Z1225,Z2234,Z3384⟩,⟨⟨(R u7 Z720 7),Z4071,(R u7 Z720 7),(R u7 Z720 7)⟩,(R u126 Z1542 126),Z2401,Z3574⟩⟩,⟨⟨⟨Z154,Z3830,Z154,Z154⟩,Z907,Z1844,(R Z2694 u120 120)⟩,⟨⟨Z410,Z3942,Z410,Z410⟩,Z1076,(R u57 Z2076 57),(R (R (R Z3104 u92 92) u122 122) u128 128)⟩,⟨⟨Z546,(R Z4013 u120 120),Z546,Z546⟩,(R (R Z1311 u28 28) u58 58),Z2254,Z3428⟩,⟨⟨Z762,Z4091,Z762,Z762⟩,Z1572,(R u57 Z2497 57),Z3647⟩⟩,⟨⟨⟨Z185,Z3868,Z185,Z185⟩,Z928,(R u101 Z1889 101),Z2766⟩,⟨⟨Z458,(R Z3959 u127 127),Z458,Z458⟩,Z1129,Z2154,(R u64 Z3281 64)⟩,⟨⟨Z594,Z4031,Z594,Z594⟩,(R Z1364 u28 28),Z2270,Z3463⟩,⟨⟨Z796,Z4109,Z796,Z796⟩,(R u37 (R u1 Z1666 1) 37),(R (R Z2589 u113 113) u122 122),Z3696⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3755,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z865,Z4132,Z865,Z865⟩,Z1754,Z2650⟩,⟨⟨(R u71 Z319 71),Z3909,(R u71 Z319 71),(R u71 Z319 71)⟩,(R Z992 u28 28),(R u101 Z1941 101),(R u64 Z2868 64)⟩,⟨⟨Z487,Z3982,Z487,Z487⟩,Z1194,(R (R Z2219 u105 105) u123 123),Z3331⟩,⟨⟨Z674,(R Z4057 u93 93),Z674,Z674⟩,Z1505,(R u126 Z2369 126),Z3530⟩⟩,⟨⟨⟨Z88,Z3791,Z88,Z88⟩,⟨Z891,Z4150,Z891,Z891⟩,Z1813,Z2666⟩,⟨⟨Z360,Z3928,Z360,Z360⟩,(R Z1022 u92 92),Z2030,(R u57 Z3011 57)⟩,⟨⟨Z515,Z4000,Z515,Z515⟩,(R u57 Z1239 57),Z2238,Z3390⟩,⟨⟨Z728,(R Z4075 u120 120),Z728,Z728⟩,(R u126 Z1546 126),(R (R Z2434 u109 109) u127 127),Z3589⟩⟩,⟨⟨⟨Z158,Z3837,Z158,Z158⟩,Z911,Z1866,(R Z2699 u120 120)⟩,⟨⟨Z440,Z3946,Z440,Z440⟩,Z1097,Z2117,(R u126 Z3204 126)⟩,⟨⟨(R Z569 u28 28),(R Z4018 u93 93),(R Z569 u28 28),(R Z569 u28 28)⟩,Z1331,Z2258,Z3436⟩,⟨⟨Z771,(R Z4095 u120 120),Z771,Z771⟩,(R (R Z1605 u93 93) u127 127),Z2541,Z3653⟩⟩,⟨⟨⟨Z190,Z3882,Z190,Z190⟩,Z940,(R u37 Z1906 37),(R u126 Z2796 126)⟩,⟨⟨Z467,Z3963,Z467,Z467⟩,(R u7 Z1141 7),(R (R Z2164 u105 105) u122 122),(R u64 (R Z3286 u62 62) 64)⟩,⟨⟨(R Z598 u92 92),Z4037,(R Z598 u92 92),(R Z598 u92 92)⟩,(R (R Z1388 u89 89) u92 92),(R u37 Z2285 37),Z3501⟩,⟨⟨Z801,Z4114,Z801,Z801⟩,(R u101 (R u65 Z1692 65) 101),Z2598,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3718,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z806,Z4119,Z806,Z806⟩,Z1726,Z2618⟩,⟨⟨Z289,Z3887,Z289,Z289⟩,Z948,(R u37 Z1912 37),Z2806⟩,⟨⟨Z476,Z3970,Z476,Z476⟩,(R u71 Z1161 71),(R Z2169 u122 122),Z3318⟩,⟨⟨Z612,Z4043,Z612,Z612⟩,(R (R Z1393 u89 89) u123 123),Z2330,Z3509⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3769,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z873,Z4137,Z873,Z873⟩,Z1759,Z2655⟩,⟨⟨(R u71 Z328 71),Z3916,(R u71 Z328 71),(R u71 Z328 71)⟩,Z997,(R u37 (R u7 Z1973 7) 37),(R u57 Z2921 57)⟩,⟨⟨Z493,Z3988,Z493,Z493⟩,Z1206,Z2225,Z3337⟩,⟨⟨Z699,(R Z4062 u93 93),Z699,Z699⟩,Z1514,(R Z2377 u109 109),Z3563⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3809,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z899,(R Z4157 u127 127),Z899,Z899⟩,Z1822,Z2681⟩,⟨⟨(R u71 Z366 71),Z3933,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1041,Z2052,Z3052⟩,⟨⟨Z526,Z4005,Z526,Z526⟩,(R u57 Z1250 57),Z2243,Z3408⟩,⟨⟨(R u71 Z745 71),Z4084,(R u71 Z745 71),(R u71 Z745 71)⟩,Z1560,Z2483,Z3614⟩⟩,⟨⟨⟨Z164,Z3858,Z164,Z164⟩,Z916,(R u37 Z1873 37),(R u37 Z2719 37)⟩,⟨⟨Z450,Z3951,Z450,Z450⟩,Z1117,Z2128,(R Z3237 u61 61)⟩,⟨⟨Z576,Z4024,Z576,Z576⟩,(R (R Z1339 u89 89) u122 122),Z2263,Z3446⟩,⟨⟨Z783,(R Z4102 u127 127),Z783,Z783⟩,Z1635,Z2564,Z3663⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3724,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u1 Z823 1),Z4123,(R u1 Z823 1),(R u1 Z823 1)⟩,Z1731,(R (R Z2641 u113 113) u123 123)⟩,⟨⟨(R Z296 u69 69),Z3898,(R Z296 u69 69),(R Z296 u69 69)⟩,Z961,(R u101 Z1933 101),Z2813⟩,⟨⟨Z480,Z3974,Z480,Z480⟩,(R u71 Z1169 71),Z2183,Z3322⟩,⟨⟨(R Z625 u5 5),Z4047,(R Z625 u5 5),(R Z625 u5 5)⟩,(R Z1469 u61 61),Z2342,Z3515⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3780,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z878,Z4142,Z878,Z878⟩,Z1763,Z2659⟩,⟨⟨Z334,Z3921,Z334,Z334⟩,Z1009,(R u101 (R u71 Z1999 71) 101),(R u57 Z2928 57)⟩,⟨⟨Z499,Z3992,Z499,Z499⟩,Z1219,Z2229,Z3351⟩,⟨⟨Z704,Z4067,Z704,Z704⟩,(R u126 Z1539 126),Z2388,Z3569⟩⟩,⟨⟨⟨Z141,Z3826,Z141,Z141⟩,⟨Z904,(R Z4162 u120 120),Z904,Z904⟩,Z1839,Z2688⟩,⟨⟨Z387,Z3939,Z387,Z387⟩,Z1050,(R u57 Z2067 57),(R (R (R (R Z3101 u92 92) u122 122) u123 123) u128 128)⟩,⟨⟨Z540,Z4010,Z540,Z540⟩,Z1288,Z2251,Z3424⟩,⟨⟨(R u71 Z751 71),Z4088,(R u71 Z751 71),(R u71 Z751 71)⟩,Z1568,(R Z2487 u128 128),Z3635⟩⟩,⟨⟨⟨Z182,Z3863,Z182,Z182⟩,Z922,(R u37 Z1880 37),Z2757⟩,⟨⟨Z455,Z3955,Z455,Z455⟩,Z1126,(R Z2141 u58 58),(R u64 Z3272 64)⟩,⟨⟨Z583,Z4028,Z583,Z583⟩,Z1358,Z2267,Z3455⟩,⟨⟨Z791,Z4106,Z791,Z791⟩,(R (R Z1655 u92 92) u128 128),Z2580,Z3670⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3742,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u65 Z849 65),Z4127,(R u65 Z849 65),(R u65 Z849 65)⟩,Z1750,Z2647⟩,⟨⟨(R u7 Z315 7),Z3904,(R u7 Z315 7),(R u7 Z315 7)⟩,Z970,(R u101 Z1938 101),(R (R (R Z2856 u117 117) u120 120) u127 127)⟩,⟨⟨Z484,(R Z3979 u127 127),Z484,Z484⟩,Z1182,Z2195,Z3327⟩,⟨⟨Z657,(R Z4053 u93 93),Z657,Z657⟩,Z1501,Z2366,Z3524⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3786,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z882,Z4147,Z882,Z882⟩,Z1788,Z2663⟩,⟨⟨(R u7 Z340 7),Z3925,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1019,Z2023,(R u57 Z3002 57)⟩,⟨⟨Z509,Z3996,Z509,Z509⟩,(R Z1231 u120 120),Z2235,Z3385⟩,⟨⟨(R u7 Z722 7),Z4072,(R u7 Z722 7),(R u7 Z722 7)⟩,Z1543,Z2404,Z3577⟩⟩,⟨⟨⟨Z155,Z3832,Z155,Z155⟩,Z908,Z1852,(R Z2695 u120 120)⟩,⟨⟨(R u65 Z415 65),Z3943,(R u65 Z415 65),(R u65 Z415 65)⟩,Z1077,(R u57 Z2080 57),(R u126 (R u125 Z3192 125) 126)⟩,⟨⟨Z548,Z4014,Z548,Z548⟩,(R (R Z1312 u28 28) u58 58),Z2255,Z3432⟩,⟨⟨Z764,Z4092,Z764,Z764⟩,Z1584,(R u57 Z2499 57),Z3649⟩⟩,⟨⟨⟨Z186,Z3875,Z186,Z186⟩,Z932,(R u101 Z1890 101),Z2769⟩,⟨⟨Z459,Z3960,Z459,Z459⟩,(R u7 Z1135 7),Z2156,(R u64 Z3282 64)⟩,⟨⟨(R Z595 u92 92),(R Z4033 u127 127),(R Z595 u92 92),(R Z595 u92 92)⟩,(R Z1365 u28 28),Z2271,Z3469⟩,⟨⟨Z797,(R Z4110 u120 120),Z797,Z797⟩,(R u37 (R u1 Z1672 1) 37),(R (R Z2591 u113 113) u122 122),Z3699⟩⟩⟩,⟨⟨⟨⟨Z35,Z3756,Z35,Z35⟩,⟨Z866,Z4133,Z866,Z866⟩,Z1755,Z2651⟩,⟨⟨(R u71 Z320 71),Z3910,(R u71 Z320 71),(R u71 Z320 71)⟩,Z993,Z1957,(R u64 Z2873 64)⟩,⟨⟨Z488,(R Z3983 u93 93),Z488,Z488⟩,Z1195,(R (R Z2220 u105 105) u123 123),Z3333⟩,⟨⟨Z675,(R Z4058 u93 93),Z675,Z675⟩,Z1506,(R u126 Z2371 126),Z3531⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3792,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z892,(R Z4152 u127 127),Z892,Z892⟩,Z1814,Z2667⟩,⟨⟨(R u71 Z361 71),Z3929,(R u71 Z361 71),(R u71 Z361 71)⟩,Z1023,Z2033,(R u57 Z3012 57)⟩,⟨⟨Z519,(R Z4001 u93 93),Z519,Z519⟩,(R u57 Z1242 57),Z2239,Z3394⟩,⟨⟨(R u71 Z733 71),Z4076,(R u71 Z733 71),(R u71 Z733 71)⟩,(R Z1547 u93 93),Z2435,Z3591⟩⟩,⟨⟨⟨Z159,Z3839,Z159,Z159⟩,Z912,Z1867,(R u37 Z2703 37)⟩,⟨⟨Z441,Z3947,Z441,Z441⟩,Z1098,Z2119,(R (R u126 (R Z3210 u122 122) 126) u128 128)⟩,⟨⟨(R Z570 u28 28),Z4019,(R Z570 u28 28),(R Z570 u28 28)⟩,(R (R Z1335 u89 89) u92 92),Z2259,Z3437⟩,⟨⟨Z774,(R Z4096 u120 120),Z774,Z774⟩,Z1606,Z2544,Z3656⟩⟩,⟨⟨⟨Z247,Z3883,Z247,Z247⟩,Z943,(R u37 Z1908 37),(R u126 Z2797 126)⟩,⟨⟨Z469,(R Z3964 u93 93),Z469,Z469⟩,(R u7 Z1143 7),(R Z2165 u105 105),(R u64 (R Z3287 u62 62) 64)⟩,⟨⟨Z599,Z4038,Z599,Z599⟩,(R (R (R Z1389 u89 89) u92 92) u123 123),(R u37 Z2291 37),Z3503⟩,⟨⟨Z802,Z4115,Z802,Z802⟩,(R u101 (R u65 Z1698 65) 101),Z2601,Z3712⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2305139 ok2305139)
