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
private def s2305139 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 123156845821996) (lf 57349) (lf 57349)) (lf 125906229469349) (lf 15906513101) (lf 8523620417)) (node (node (lf 253969) (lf 16643981379) (lf 253969) (lf 253969)) (lf 90673421238059478307651620) (lf 66526426882133) (lf 3457325)) (node (lf 47830433718291) (lf 103915996881045) (lf 1843297) (lf 3424613)) (node (lf 6375858207) (lf 105565935485086) (lf 1908905) (lf 15436144742))) (node (node (node (lf 1089541) (lf 126455917625396) (lf 1089541) (lf 1089541)) (lf 30239724199971) (lf 15101206733) (lf 3449251)) (node (node (lf 1187857) (lf 1695870) (lf 1187857) (lf 1187857)) (lf 91277957943850287122169894) (lf 136904298930391) (lf 3391803)) (node (lf 118209782210711) (lf 12752183462) (lf 57731139264581) (lf 3342703)) (node (lf 88521357631641) (lf 565315) (lf 15906676909) (lf 117657945423896))) (node (node (node (lf 7231862348606289805445) (lf 1597498) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 8486322024707295297670) (lf 48933972369477) (lf 3277079)) (node (node (lf 1220629) (lf 126459138850916) (lf 1220629) (lf 1220629)) (lf 35737416572945) (lf 6376104027) (lf 3195211)) (node (lf 720660063086346376) (lf 33539064504349) (lf 61029808365607) (lf 3416479)) (node (lf 8265006124671624773776) (lf 125908377247941) (lf 974947) (lf 116558702215196))) (node (node (node (lf 9740061023700435124228) (lf 123158187999296) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 1044931881915957384) (lf 1761367) (lf 3359011)) (node (lf 99516071190675) (lf 7084346957107568115856) (lf 15101305037) (lf 3490135)) (node (lf 18143888236557) (lf 864795044384964764) (lf 66527500738601) (lf 12214919222)) (node (lf 55528894308389) (lf 647245) (lf 7986667575) (lf 117659019165736)))) (node (node (node (node (lf 286739) (lf 11543756844) (lf 286739) (lf 286739)) (lf 125906229436549) (lf 15906611405) (lf 211114286383168)) (node (node (lf 647215) (lf 14227767375) (lf 647215) (lf 647215)) (lf 8707709976289488486564) (lf 66526426882073) (lf 3391797)) (node (lf 47832446984211) (lf 12148048020) (lf 123710025212065) (lf 3359079)) (node (lf 12819095703) (lf 4362477601) (lf 7449960491) (lf 1106046))) (node (node (node (lf 4630585349) (lf 105565330604086) (lf 4630585349) (lf 4630585349)) (lf 88859811084653856798556166) (lf 123709085556881) (lf 3383707)) (node (node (lf 10805715085) (lf 126458065109076) (lf 10805715085) (lf 10805715085)) (lf 16040468655) (lf 136903762043033) (lf 3350935)) (node (lf 1253401) (lf 34638710399003) (lf 13134568226422340206628) (lf 3424627)) (node (lf 123705863954585) (lf 1614019) (lf 69826438324271) (lf 136349643374616))) (node (node (node (lf 319495) (lf 14362001466) (lf 319495) (lf 319495)) (lf 57727649128487) (lf 48933972254741) (lf 3424537)) (node (node (lf 46732801122323) (lf 15436071014) (lf 46732801122323) (lf 46732801122323)) (lf 106114751783081) (lf 1810525) (lf 3342667)) (node (lf 972865490711134344) (lf 35738221912093) (lf 108203214782563847118569510) (lf 3441023)) (node (lf 87650737709102135901454371) (lf 12027664488512300269574) (lf 811059) (lf 126454307012636))) (node (node (node (lf 10268844169) (lf 12885934144) (lf 10268844169) (lf 10268844169)) (lf 32438613270563) (lf 52232641470487) (lf 3260711)) (node (lf 99516339658901) (lf 3959873587) (lf 14832803997) (lf 3342681)) (node (lf 85835946946058649289785356) (lf 69823350956087) (lf 16712016103) (lf 1597447)) (node (lf 55528357404677) (lf 876623) (lf 2040040) (lf 136350717116456)))) (node (node (node (node (lf 1335429) (lf 12080144436) (lf 1335429) (lf 1335429)) (lf 8412526040113556504708) (lf 1695823) (lf 3227907)) (node (node (lf 1433745) (lf 15033172047) (lf 1433745) (lf 1433745)) (lf 8707709976289488437388) (lf 66526963769369) (lf 3522869)) (node (lf 84023517546408279781031942) (lf 34638307581975) (lf 1013431976446263456) (lf 3539303)) (node (lf 18144022470681) (lf 106115557105825) (lf 59930162339885) (lf 98966247473176))) (node (node (node (lf 10000343173) (lf 116560447045686) (lf 10000343173) (lf 10000343173)) (lf 100617059377319) (lf 15101206673) (lf 3211535)) (node (node (lf 14027071633) (lf 125358687682646) (lf 14027071633) (lf 14027071633)) (lf 16040452263) (lf 16711885013) (lf 3547567)) (node (lf 10330573015638421454868) (lf 11584834534455804051482) (lf 130307497435301) (lf 3375481)) (node (lf 106113677893777) (lf 46734412128261) (lf 16040960177) (lf 98966515908636))) (node (node (node (lf 1368199) (lf 16643981370) (lf 1368199) (lf 1368199)) (lf 10920940892388331929608) (lf 12544200348022960848916) (lf 3244315)) (node (lf 29138736029701) (lf 11879686313) (lf 53332555767885) (lf 3391829)) (node (lf 32437539397651) (lf 12953559221) (lf 1071984270166769830) (lf 10469212167)) (node (lf 1351717) (lf 15637995717) (lf 8121147495) (lf 98967321215016))) (node (node (node (lf 1155085) (lf 14227767363) (lf 1155085) (lf 1155085)) (lf 10994736881380318601250) (lf 103367511405016791359471638) (lf 3424553)) (node (lf 117110136316053) (lf 3959840787) (lf 53332690034775) (lf 3244383)) (node (lf 85837127663781805736230924) (lf 34638576148511) (lf 15638257833) (lf 1105999)) (node (lf 125905424130211) (lf 1679555) (lf 1941725) (lf 11543199788)))) (node (node (node (node (lf 1335443) (lf 116560312827956) (lf 1335443) (lf 1335443)) (lf 56627600613411) (lf 1712335) (lf 3350935)) (node (node (lf 1433759) (lf 15436734566) (lf 1433759) (lf 1433759)) (lf 7449485359) (lf 14564384981) (lf 3473719)) (node (lf 118208171548823) (lf 11437512780695877238806) (lf 6778806307) (lf 3309933)) (node (lf 53328528777241) (lf 869299194305052832) (lf 1941709) (lf 13087473688))) (node (node (node (lf 13221601413) (lf 126456051843126) (lf 13221601413) (lf 13221601413)) (lf 127005875298467) (lf 6107619411) (lf 3326223)) (node (node (lf 1812127763) (lf 125359358771296) (lf 1812127763) (lf 1812127763)) (lf 35737416622125) (lf 15101272217) (lf 3227975)) (node (lf 119307280507029) (lf 35738222026805) (lf 129757741613220) (lf 3473785)) (node (lf 123708011454617) (lf 15369609413) (lf 1071986469257216176) (lf 10469531676))) (node (node (node (lf 22541129293829) (lf 12885549120) (lf 22541129293829) (lf 22541129293829)) (lf 792726454291169416) (lf 990910679573102740) (lf 3391773)) (node (lf 46731190509573) (lf 106114751733905) (lf 12839366271999406669900) (lf 3539285)) (node (lf 10404369013426501148690) (lf 103915996946589) (lf 1908841) (lf 11543830572)) (node (lf 55528894275619) (lf 1044949476048404616) (lf 8523800663) (lf 13087604776))) (node (node (node (lf 774704907479523460) (lf 15033983072) (lf 774704907479523460) (lf 774704907479523460)) (lf 1417261) (lf 118761685827734) (lf 3260715)) (node (lf 7822122132367603810436) (lf 1387141674136125460) (lf 105784551419033653416149022) (lf 3408225)) (node (lf 8117414157133615890572) (lf 69823216672815) (lf 16712016101) (lf 15033171975)) (node (lf 99517413531813) (lf 7315497029) (lf 15839494332) (lf 11543371820))))) (node (node (node (node (node (lf 155653) (lf 125355869110316) (lf 155653) (lf 155653)) (lf 125905424130181) (lf 14832738501) (lf 8120967233)) (node (node (lf 385041) (lf 16644595832) (lf 385041) (lf 385041)) (lf 90673421238057828838834188) (lf 48934106603545) (lf 3522861)) (node (lf 30238650343447) (lf 103366241058964) (lf 6510338141) (lf 3457381)) (node (lf 10805829783) (lf 105015575691422) (lf 16712016041) (lf 16643981319))) (node (node (node (lf 872488965) (lf 136351522422836) (lf 872488965) (lf 872488965)) (lf 56628540137507) (lf 1712333) (lf 3482023)) (node (node (lf 2214731785) (lf 117661971955796) (lf 2214731785) (lf 2214731785)) (lf 11879702699) (lf 123709622509721) (lf 3440955)) (node (lf 6715326495144419672198) (lf 12752183446) (lf 59930430971973) (lf 3482023)) (node (lf 106113677910173) (lf 581699) (lf 130307497500845) (lf 123155503644696))) (node (node (node (lf 1105927) (lf 647226) (lf 1105927) (lf 1105927)) (lf 1384489) (lf 51132995625029) (lf 3326231)) (node (node (lf 46730922074131) (lf 136354743648356) (lf 46730922074131) (lf 46730922074131)) (lf 97318524526761) (lf 6241869851) (lf 3244363)) (node (lf 7969714099905612644488) (lf 33539064438813) (lf 108203214782563847118798918) (lf 3359103)) (node (lf 1335331) (lf 125908377182341) (lf 974931) (lf 117658213859356))) (node (node (node (lf 10268778629) (lf 125357211287616) (lf 10268778629) (lf 10268778629)) (lf 1044931881915941000) (lf 48934106587159) (lf 3457315)) (node (lf 117108257235091) (lf 3691421747) (lf 123709890863261) (lf 3539287)) (node (lf 51129505521691) (lf 1564735) (lf 15638257893) (lf 1105978)) (node (lf 55528088969221) (lf 745549) (lf 2039929) (lf 123156577386536)))) (node (node (node (node (lf 9518817198302440767492) (lf 100067638165556) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 6641602578041397330052) (lf 14832738445) (lf 3187075)) (node (node (lf 9961593105864873607174) (lf 14228774996) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 8707655931444491223180) (lf 66526963769429) (lf 3424565)) (node (lf 47832447049751) (lf 103366241058964) (lf 123710025113761) (lf 3408231)) (node (lf 14966579351) (lf 11806208975238779502624) (lf 13355938164705535475754) (lf 85772107743256))) (node (node (node (lf 2483200005) (lf 13087719478) (lf 2483200005) (lf 2483200005)) (lf 96218610196643) (lf 1843409) (lf 3178761)) (node (node (lf 10805715081) (lf 136353669906516) (lf 10805715081) (lf 10805715081)) (lf 12819226795) (lf 15101272277) (lf 3375425)) (node (lf 48929945346069) (lf 33539064422427) (lf 13134550210374361710628) (lf 3473779)) (node (lf 123708011454623) (lf 1630403) (lf 13503516619794991923246) (lf 10201579544))) (node (node (node (lf 581639) (lf 15033172026) (lf 581639) (lf 581639)) (lf 57727112241161) (lf 12544200349672429731908) (lf 3490073)) (node (node (lf 15944596496389) (lf 16644030584) (lf 15944596496389) (lf 15944596496389)) (lf 11879702697) (lf 53332555817045) (lf 3195219)) (node (lf 972865490711117960) (lf 33538661785629) (lf 131407143297191) (lf 3178881)) (node (lf 11208532131) (lf 12027736546106338197510) (lf 679987) (lf 136349911810076))) (node (node (node (lf 11342585993) (lf 1695811) (lf 11342585993) (lf 11342585993)) (lf 58827831877675) (lf 52232641372183) (lf 3309863)) (node (lf 117108525703317) (lf 3691405347) (lf 14832738461) (lf 3359067)) (node (lf 85837127537679366701088780) (lf 69823350956079) (lf 1908967) (lf 1105987)) (node (lf 55528894275589) (lf 876635) (lf 2040024) (lf 11275321384)))) (node (node (node (node (lf 1597573) (lf 13087703092) (lf 1597573) (lf 1597573)) (lf 8412526040113757855876) (lf 647239) (lf 3252619)) (node (node (lf 1695889) (lf 15034081376) (lf 1695889) (lf 1695889)) (lf 1433647) (lf 12691792317210438565912) (lf 3359031)) (node (lf 100615582834835) (lf 65424633159703) (lf 1013430876934635680) (lf 3359083)) (node (lf 35736342749213) (lf 869299194305052832) (lf 1639370194860933196) (lf 100065759117336))) (node (node (node (lf 11074084997) (lf 117659958689846) (lf 11074084997) (lf 11074084997)) (lf 127005338443943) (lf 5839167571) (lf 3244303)) (node (node (lf 14027202705) (lf 126458199326806) (lf 14027202705) (lf 14027202705)) (lf 16040583343) (lf 14564368537) (lf 3178821)) (node (lf 10330573011789929414664) (lf 11584825526706189451290) (lf 129757943210180) (lf 3408249)) (node (lf 123708011454621) (lf 55531042021381) (lf 15906709681) (lf 100066027552796))) (node (node (node (lf 1630343) (lf 1032250) (lf 1630343) (lf 1630343)) (lf 10920940892388331913224) (lf 12544200349672429617172) (lf 3277083)) (node (lf 46730922074117) (lf 106114751766673) (lf 53332555767837) (lf 3424597)) (node (lf 50031738724379) (lf 106115557073053) (lf 127558852591782) (lf 10470088732)) (node (lf 24741763391523) (lf 14564237449) (lf 8121147479) (lf 100066832859176))) (node (node (node (lf 24740957921293) (lf 14228676692) (lf 24740957921293) (lf 24740957921293)) (lf 96218878664867) (lf 122609976533143) (lf 3457321)) (node (lf 99516339626117) (lf 1482805) (lf 69825498701915) (lf 3277151)) (node (lf 103914386137229) (lf 69823216705591) (lf 16712016101) (lf 1695879)) (node (lf 99517413499043) (lf 13826097346) (lf 1941693) (lf 105564659515436)))) (node (node (node (node (lf 1597587) (lf 117659824472116) (lf 1597587) (lf 1597587)) (lf 30239724216359) (lf 1695943) (lf 3391749)) (node (node (lf 1695903) (lf 16643981391) (lf 1695903) (lf 1695903)) (lf 4228243495) (lf 136903762043093) (lf 3506487)) (node (lf 118209782161559) (lf 93696104730988573316399126) (lf 7181492323) (lf 3211631)) (node (lf 35736342732817) (lf 106115624206496) (lf 1941677) (lf 10201194520))) (node (node (node (lf 11074183301) (lf 136351656640566) (lf 11074183301) (lf 11074183301)) (lf 127005875364007) (lf 5839151123) (lf 3162391)) (node (node (lf 5570224147) (lf 126458870415456) (lf 5570224147) (lf 5570224147)) (lf 35737416605737) (lf 136904298930329) (lf 3260743)) (node (lf 88520954929289) (lf 35738222026797) (lf 1892455) (lf 3539321)) (node (lf 123708011454609) (lf 13758931077) (lf 130857723101360) (lf 13087506460))) (node (node (node (lf 22541666164741) (lf 13893107776) (lf 22541666164741) (lf 22541666164741)) (lf 1044931881915957412) (lf 120960776315028) (lf 3440925)) (node (lf 46732801187861) (lf 12953460905) (lf 123709890928845) (lf 3359063)) (node (lf 10604478619) (lf 12685058221) (lf 66527500755045) (lf 12080021511)) (node (lf 29140078370853) (lf 1044953874094915720) (lf 8523800631) (lf 11274936360))) (node (node (node (lf 918820095555379332) (lf 15301640259) (lf 918820095555379332) (lf 918820095555379332)) (lf 26941055131661) (lf 122060220711062) (lf 3375405)) (node (lf 7822230220957683957892) (lf 1387137825643986964) (lf 123710025162911) (lf 3514795)) (node (lf 1302559) (lf 69823216672799) (lf 15638241449) (lf 15033491552)) (node (lf 95119098552453) (lf 7315628109) (lf 14093884494345342271550) (lf 13892943916))))) (node (node (node (node (node (lf 286725) (lf 126455380754476) (lf 286725) (lf 286725)) (lf 99517413499013) (lf 15906480325) (lf 211114689232960)) (node (node (lf 647185) (lf 1032259) (lf 647185) (lf 647185)) (lf 90673421238059478307602444) (lf 66526963769431) (lf 3359023)) (node (lf 47830836387863) (lf 12617949348) (lf 6510321697) (lf 3506533)) (node (lf 12819112095) (lf 1581121) (lf 7449976939) (lf 16644104312))) (node (node (node (lf 1409359877) (lf 12080627764) (lf 1409359877) (lf 1409359877)) (lf 56628540203047) (lf 14027432081) (lf 3514795)) (node (node (lf 3288473609) (lf 123159530176596) (lf 3288473609) (lf 3288473609)) (lf 11879702695) (lf 16711885015) (lf 3473723)) (node (lf 7895918115861830975622) (lf 12282282134) (lf 59930162274341) (lf 3359091)) (node (lf 123705863954589) (lf 680003) (lf 15906480301) (lf 125354526933016))) (node (node (node (lf 73735) (lf 1695802) (lf 73735) (lf 73735)) (lf 57727112241189) (lf 46734814781461) (lf 3375385)) (node (node (lf 29139004465171) (lf 15301853284) (lf 29139004465171) (lf 29139004465171)) (lf 106114751783085) (lf 6107586587) (lf 3260747)) (node (lf 972865490711134356) (lf 35738221977645) (lf 108203214782563847118798886) (lf 3383707)) (node (lf 2886000675) (lf 8412670172895966150788) (lf 974899) (lf 123155772080156))) (node (node (node (lf 11342520453) (lf 126456722931776) (lf 11342520453) (lf 11342520453)) (lf 1400875) (lf 52232775720983) (lf 3211559)) (node (lf 99516339626131) (lf 3959857203) (lf 15101304989) (lf 3178841)) (node (lf 15944730714125) (lf 35738356244535) (lf 136904835916005) (lf 12885426183)) (node (lf 29140078338053) (lf 876621) (lf 1693419988264484952) (lf 125355600674856)))) (node (node (node (node (lf 1106053) (lf 12080070708) (lf 1106053) (lf 1106053)) (lf 8412526040113757855906) (lf 15906480269) (lf 3195139)) (node (node (lf 1187975) (lf 14362001487) (lf 1187975) (lf 1187975)) (lf 8707709976289488486540) (lf 53332287332377) (lf 3473717)) (node (lf 84022336846697872777953286) (lf 1499191) (lf 1013431976714764496) (lf 3424615)) (node (lf 14966841503) (lf 106115691421873) (lf 1941613) (lf 92369177608216))) (node (node (node (lf 78582687194285503361908741) (lf 12214460470) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 100616656707747) (lf 15101206673) (lf 3227913)) (node (node (lf 11879456905) (lf 14228111444) (lf 11879456905) (lf 11879456905)) (lf 16040452267) (lf 136904298930389) (lf 3408193)) (node (lf 48929945346057) (lf 34638576050203) (lf 13134568224772871192612) (lf 3539315)) (node (lf 106113677893785) (lf 1613893) (lf 16040911023) (lf 92369446043676))) (node (node (node (lf 1122439) (lf 15301640250) (lf 1122439) (lf 1122439)) (lf 10920940892388331929636) (lf 12544200349672429731860) (lf 3522841)) (node (lf 29139004497941) (lf 12953460911) (lf 53332555816989) (lf 3227987)) (node (lf 1269787) (lf 106115557138605) (lf 130857454854342) (lf 3211649)) (node (lf 11476967587) (lf 15503909063) (lf 1666396739890462770) (lf 10470015004))) (node (node (node (lf 11342651529) (lf 1597519) (lf 11342651529) (lf 11342651529)) (lf 10994520702001000833058) (lf 103367511432038939215151174) (lf 3375401)) (node (lf 99516071190661) (lf 3691405331) (lf 1008927826794610844) (lf 3490139)) (node (lf 85837127663781805736280084) (lf 69823350956063) (lf 15638257833) (lf 1597575)) (node (lf 95119098552483) (lf 12175328519692063703106) (lf 16712007896) (lf 98967589650476)))) (node (node (node (node (lf 1204359) (lf 12080242740) (lf 1204359) (lf 1204359)) (lf 1368103) (lf 778319) (lf 3285391)) (node (node (lf 1302663) (lf 15301640271) (lf 1302663) (lf 1302663)) (lf 3288719399) (lf 12691900407449987498008) (lf 3408183)) (node (lf 118207768879251) (lf 11437512784544503578662) (lf 6913040483) (lf 3391851)) (node (lf 18143888220177) (lf 106115624304816) (lf 1639370194860736556) (lf 10201022488))) (node (node (node (lf 13221568645) (lf 123157516910646) (lf 13221568645) (lf 13221568645)) (lf 127005875314855) (lf 6107603027) (lf 3260687)) (node (node (lf 7674638256168252833928) (lf 136353804124246) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1450033) (lf 136903762026649) (lf 3342661)) (node (lf 10330573015638421438472) (lf 11584834533905444192282) (lf 129757943210148) (lf 3424633)) (node (lf 106113677861009) (lf 11953940561512599404548) (lf 130857723298000) (lf 10469457948))) (node (node (node (lf 1122313) (lf 12885450816) (lf 1122313) (lf 1122313)) (lf 97318121824421) (lf 121510330671253) (lf 3326235)) (node (lf 46732801155093) (lf 12953460909) (lf 53332555702301) (lf 3473749)) (node (lf 10404224882845128286226) (lf 12953559213) (lf 1071984270166769830) (lf 11275395112)) (node (lf 55528088969251) (lf 1044953874766020804) (lf 8121147447) (lf 11274764328))) (node (node (node (lf 24740957888517) (lf 14362894422) (lf 24740957888517) (lf 24740957888517)) (lf 11678351531) (lf 122060287959238) (lf 3522857)) (node (lf 117110136283269) (lf 11363464594523139899412) (lf 69825498701911) (lf 3318163)) (node (lf 121508719730837) (lf 69823216705583) (lf 1908965) (lf 14228185172)) (node (lf 125905692565667) (lf 1679437) (lf 1810621) (lf 11543273516)))) (node (node (node (node (lf 1597603) (lf 123157382692916) (lf 1597603) (lf 1597603)) (lf 56628003282983) (lf 1827023) (lf 3416479)) (node (node (lf 1695919) (lf 16644694136) (lf 1695919) (lf 1695919)) (lf 7449468967) (lf 119311441764505) (lf 3522871)) (node (lf 100615985488019) (lf 105015642742935) (lf 6913024035) (lf 3285391)) (node (lf 35736342700049) (lf 106115489988768) (lf 15906480301) (lf 13892780056))) (node (node (node (lf 13221666949) (lf 12214845494) (lf 13221666949) (lf 13221666949)) (lf 6715398561535624495238) (lf 102157552558725185994768402) (lf 3211543)) (node (node (lf 10134659219) (lf 136354475212896) (lf 10134659219) (lf 10134659219)) (lf 26941055115281) (lf 16711884953) (lf 3342663)) (node (lf 119307817394325) (lf 35738222026781) (lf 57731273482279) (lf 3187075)) (node (lf 7084274890716363292816) (lf 15369674949) (lf 130857454665904) (lf 10469629980))) (node (node (node (lf 22541666230281) (lf 116561118134336) (lf 22541666230281) (lf 22541666230281)) (lf 8560081976655523119240) (lf 118761551593620) (lf 3473693)) (node (lf 46732801122309) (lf 11879653521) (lf 15101305045) (lf 3408215)) (node (lf 1286173) (lf 12685058205) (lf 57731273498665) (lf 12080701492)) (node (lf 24741763391493) (lf 1044953874766020744) (lf 7986798679) (lf 13892911144))) (node (node (node (lf 918828892453732493) (lf 15302418532) (lf 918828892453732493) (lf 918828892453732493)) (lf 59927477723179) (lf 1777753) (lf 3391789)) (node (lf 1237015) (lf 11363464594523139899412) (lf 123160269275294) (lf 3375461)) (node (lf 2080595991) (lf 106115691372719) (lf 2040041) (lf 15301640199)) (node (lf 125905692598437) (lf 14027432133) (lf 8523817057) (lf 116559775957036))))) (node (node (node (node (node (lf 548869) (lf 136350985551916) (lf 548869) (lf 548869)) (lf 125906229502117) (lf 13758931085) (lf 211114689036352)) (node (node (lf 647199) (lf 1597566) (lf 647199) (lf 647199)) (lf 103915728511141) (lf 53332287348761) (lf 3375413)) (node (lf 47832447000599) (lf 12617949332) (lf 106389051217826615441096736) (lf 3539301)) (node (lf 14966595743) (lf 4362592289) (lf 7315742763) (lf 1032199))) (node (node (node (lf 2483101701) (lf 12214288438) (lf 2483101701) (lf 2483101701)) (lf 88858040197222780681601030) (lf 15101206733) (lf 3547567)) (node (node (lf 5435957257) (lf 125358553464916) (lf 5435957257) (lf 5435957257)) (lf 12819243183) (lf 14564384921) (lf 3506491)) (node (lf 7896026205551422750854) (lf 104465886920854) (lf 13134568226422340206660) (lf 3391859)) (node (lf 106113677910169) (lf 811075) (lf 1957999) (lf 126454038577176))) (node (node (node (lf 188423) (lf 14227767354) (lf 188423) (lf 188423)) (lf 26940786663433) (lf 51133264076869) (lf 3408153)) (node (node (lf 46731190509587) (lf 136354877866086) (lf 46731190509587) (lf 46731190509587)) (lf 11879702701) (lf 12765570287955625000986) (lf 3293515)) (node (lf 972861642219094152) (lf 35738221977629) (lf 108203214755541699262988326) (lf 3408255)) (node (lf 6644097059) (lf 1630279) (lf 811091) (lf 125354795368476))) (node (node (node (lf 92919001391241) (lf 136352327729216) (lf 92919001391241) (lf 92919001391241)) (lf 32438747504683) (lf 48934106488855) (lf 3227943)) (node (lf 117110136283283) (lf 3557187603) (lf 14832804045) (lf 3227993)) (node (lf 51131384569883) (lf 69823350956091) (lf 15638257893) (lf 12886007872)) (node (lf 55528894341157) (lf 745551) (lf 16712007896) (lf 126455112319016)))) (node (node (node (node (lf 1204357) (lf 105565196386356) (lf 1204357) (lf 1204357)) (lf 8412490009117514285188) (lf 8707854109071898083468) (lf 3219847)) (node (node (lf 1302673) (lf 14362992726) (lf 1302673) (lf 1302673)) (lf 8707709974640019669132) (lf 66526426865689) (lf 3506485)) (node (lf 84023517438318590189256710) (lf 30239992635415) (lf 1013431976714698912) (lf 3457383)) (node (lf 1318945) (lf 106115691421857) (lf 59930565189677) (lf 94568200896536))) (node (node (node (lf 9463472261) (lf 13893025846) (lf 9463472261) (lf 9463472261)) (lf 127004935774371) (lf 1712273) (lf 3162383)) (node (node (lf 11879587985) (lf 123159664394326) (lf 11879587985) (lf 11879587985)) (lf 12819226791) (lf 123709622493337) (lf 3440961)) (node (lf 10330320810210796666888) (lf 11584834534455804051498) (lf 13134568226422339960868) (lf 3252619)) (node (lf 123705863938201) (lf 55531042086981) (lf 131407076245678) (lf 94568469331996))) (node (node (node (lf 1237127) (lf 15435874362) (lf 1237127) (lf 1237127)) (lf 10920940888539839889416) (lf 12544182333624451366932) (lf 3195163)) (node (lf 46731190542357) (lf 106114751766697) (lf 51133398294557) (lf 3375445)) (node (lf 32437673631771) (lf 106115557138589) (lf 130857454854310) (lf 10201653272)) (node (lf 93469629776035) (lf 8486466157489704943750) (lf 8523817079) (lf 94569274638376))) (node (node (node (lf 6198790635083801870468) (lf 1695939) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 10994736874783114616866) (lf 103367511432038939215151126) (lf 3408169)) (node (lf 117108257235077) (lf 3959840803) (lf 1826911) (lf 3178845)) (node (lf 85837127663780156267462668) (lf 34638576148527) (lf 16712016103) (lf 1695751)) (node (lf 99517145063587) (lf 1695949) (lf 16712007896) (lf 100067101294636)))) (node (node (node (node (lf 1335431) (lf 13893009460) (lf 1335431) (lf 1335431)) (lf 30239321546787) (lf 909391) (lf 3326211)) (node (node (lf 1433735) (lf 15302516836) (lf 1433735) (lf 1433735)) (lf 4228259887) (lf 123709622509781) (lf 3424567)) (node (lf 100615985504407) (lf 11437512784544503578646) (lf 7181475939) (lf 3178861)) (node (lf 35736342732825) (lf 106115624304800) (lf 1941733) (lf 105563317338136))) (node (node (node (lf 10000375941) (lf 125356540198966) (lf 10000375941) (lf 10000375941)) (lf 100617059360931) (lf 5704933395) (lf 3293455)) (node (node (lf 1204243) (lf 14362329174) (lf 1204243) (lf 1204243)) (lf 26941189365801) (lf 16711950553) (lf 3211591)) (node (lf 88520954929301) (lf 1548349) (lf 127558718357668) (lf 3449251)) (node (lf 123705863905425) (lf 14295867589) (lf 130857723297968) (lf 105563585773596))) (node (node (node (lf 13745036271621) (lf 13087801408) (lf 13745036271621) (lf 13745036271621)) (lf 128104447402149) (lf 120960776315076) (lf 3375389)) (node (lf 29139004465157) (lf 11879686289) (lf 51132995575837) (lf 3490133)) (node (lf 10404368998033204142098) (lf 12953559197) (lf 130857387475110) (lf 11543085063)) (node (lf 55528357404707) (lf 972891882010476680) (lf 8523800679) (lf 105564391079976))) (node (node (node (lf 42334217805837) (lf 15033172035) (lf 42334217805837) (lf 42334217805837)) (lf 11678343330) (lf 122060287959190) (lf 3195179)) (node (lf 6641530511650192507012) (lf 1387141674136125476) (lf 69825364451415) (lf 3342687)) (node (lf 8117414157133615939724) (lf 69823216705567) (lf 15638241449) (lf 14362402902)) (node (lf 125906229436579) (lf 6241755205) (lf 15906611389) (lf 13087637548)))) (node (node (node (node (lf 873787397950718084) (lf 125356405981236) (lf 873787397950718084) (lf 873787397950718084)) (lf 56628540153895) (lf 1958095) (lf 3424517)) (node (node (lf 927837191354318982) (lf 1032271) (lf 927837191354318982) (lf 927837191354318982)) (lf 7449600047) (lf 15101272279) (lf 3359035)) (node (lf 118209782145171) (lf 104465886920854) (lf 1876069) (lf 3309935)) (node (lf 53328528744465) (lf 1597507) (lf 15906676941) (lf 116558433779736))) (node (node (node (lf 13221798021) (lf 12885426234) (lf 13221798021) (lf 13221798021)) (lf 8486285992611741450374) (lf 1744981) (lf 3227927)) (node (node (lf 84672462880915) (lf 15033417824) (lf 84672462880915) (lf 84672462880915)) (lf 35737416605713) (lf 9150593986187843240088) (lf 3162443)) (node (lf 119307280490633) (lf 33539064504365) (lf 61029942616103) (lf 3219847)) (node (lf 8264866511433774596240) (lf 14295801989) (lf 129757943038128) (lf 13892812828))) (node (node (node (lf 9739988966106397196292) (lf 117660629778496) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 1044928033423917192) (lf 120960574849172) (lf 3490077)) (node (lf 86321931657363) (lf 12953460881) (lf 123709890928797) (lf 3424599)) (node (lf 18143888236565) (lf 12684992669) (lf 66527500754985) (lf 12214255623)) (node (lf 55528357437477) (lf 1044953874766004360) (lf 7986798647) (lf 116559507521576))) (node (node (node (lf 918828892453707908) (lf 15436636262) (lf 918828892453707908) (lf 918828892453707908)) (lf 90671650296583557193433100) (lf 53332287348821) (lf 3440941)) (node (lf 30238247673875) (lf 1387141674136010772) (lf 122609909481630) (lf 3391845)) (node (lf 4228112407) (lf 106115691372703) (lf 16712016041) (lf 15301927012)) (node (lf 99517145063557) (lf 14832771277) (lf 8523817025) (lf 117659287601196))))))
set_option maxRecDepth 524288 in
private def p2305139 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1be438182710a2a14b2138c227061e0c4c10a82710c761e921f5c083000a19dc1f5895084e303f44b48433000a000c23f850709e2056432986150cf209c428d85cc88d312f42f741c181fa0854040808300ae01641138311061e00040018493021e0f8c13c831302ba029405180a1010a009c012802300aa0084003800508d20e141c586ab0d5a18a430e87250cb219f43448171050a0bd426484c30b1a161c4a883ed0c1e1afc332860b04521bbc38b85930a2a253c26c85010c0607043d4879f0f1a12c4302c5830bdd07064b5874b12d6160412f8149028e070404a86050a7a07bc070895f90e6007a4a7c4330b99235e21583dc8e971f7c4af87d08e8712dc2f746098972251a302c3610bf114fe40f887d03de235a234c0fd042a0204041805700b2089c188830f0002000c249810f07c60c4c05280a3010a009c01280290046001c002860905ea253c343868b0d1a1afc36086290c42188c305860f0e4a1d0c33f87030e2e1d2c33282850452161c2c985150a56173429f855b08d217ec302496b897a12cc455474d877a14ca365c7751116027a32bc42b0a25182607e821500ae016402a865700b20004041800501fa08540408057044e0c4418780030926043c1f18055004600a401280a30d96130c4a8860f0cca08a43a6831309a610cc4b585150b9a1c9431486cf089e1204304496f850a14b433f87370e0125b64208763003d25ae4b5896992ce203c303881c92cf258c4ae89598fc6206c4ac496391720f944acc4b90291254e2c089528d9705c432d86210da6255432bc9590a831b2c29e87df0de221721f2c863037222e21f1c0a50146016402b80830102009c012802900460154002800307c60f942a0834302b209c4329871d0cf115064b1861d0d5a0e2c2a082f50d16188432d867f0cad258e32c867d0caf05c41fd82848a83150414286810c4619740b884d509ae195a49ac3511269195e32b89598f2e1e34378c5810cf5195e32b86cb8fa219a62c086e48caf14f4452885d0c0f12e4303463b8af62562303c1b9029115062c883fb0a8205c432d86210da6114c23e848112c5124e040808300ae0164113830f014a028c0428027004a008c00380050006000431d863d0c7e1904305860f0c26185432786770d821b2c37886690452253c1f5815912a20d0c3a580810106015c02c822706260c4410a80fd014a028c0428027004a00a40118055092605c432b86590cb61974314861d0c42188c3a186ad0da61a041c582850b1a1644303854108a611f4245896392d2258c4b387e50af21fa24b3c95d0b06230a4b1c95312c317bc3f4495392ba098416d88628a8325844b185410aea1e92303c21501fa181c4a9845308fa182424084f90bf6169c4b3896b8f4a15d44ac496792ce25a64b186e492cf052440d895d10c616044b2c2db0b6d254e4b089630a821e7c3cb89530f45258e2ba881e92c325642a086e492ab10cc228495389ba0d442fc481b8fae06e43f146e5901e1f4433dc2db04c1150629e88a712ba1f7a29ec0f10966051a249c74b0dca0204041805700b2089c187831306220294051802700460154003800309920fec26a84d7050a19ec33e86290c3a1c943a186ad0e660e2c249843d08d2118c29e85fb0a7e254a29ec74b0c0d124e10a80fd0a82124c2e685150a7a179440d87a50f5215e44ac481b90362554453895b12bf03c40a3495b897a129c45a481b9032206c24d882292b31e943c6895b0f2125564ac895d12aa1f7a4aec57b12b7080412f495992aa20624abc2db0b792556259845b08ae03c41de881e8a83255423285cd0a8217ec30349558b9a14f44a9c5e50c110fae1f5815304e12546360864f010a0204003800302b209ac1f6494f86960bd434586210cb619fc0b8828507f6130c2c383ec844f00140018001021a089c320871d0cd115962b285e692130d94484494d920e19b224dc49b0bd5252e18b81310c8b1a4c3a286449293022c1f686310e7e1b02092c321064a062409249478ae6179a4a2c0fd017d250e26e845a928310241f9493f81ce0c1a386c7370e1924f6078893b86a20c1a49cc4dd095e116a34ec6270d3924de3a28742926b0c1418380e711bd24ce4858730926307dc104801e8d2f1cdc34b492f846a154a36fc7490e6e1b7a496c21f0a891a46313869092571a243a08646925309dc347492781c6116a492c1b7013d1cf639285cc8c5f069c04f462b85b6069c1cd406181160184317873d0c55248e2ef85450b920c62490c6bd0c73022c30c8638923f076c17b491d83ce0bda48dc0c1060d24660f082f684ef189436b41cd85220a340e68276922f1d043564915896a17aa489c4310a1d24464838730921f0d441ca490d8dfa242e3a287089213177c15d821f07160c5435589078e8a1a4a11fc01f047e02f41924905801e006410749038afe17a2480c7370d5d23fe0b8816d00ea05440a788fd8016022c306873f0c6123ee00588f98c26184247bc68d11eb1c8c38148f385c60be2478c4e707e523be3a086d091db13841f948eb875e23a600583ed0c221cbc36148e78c421a2a472c7410e65238e39988e18e821a2246fc1ef03fe007a46ec56d046a098246dc21f0a8a172418a48d9860a0c1c46bc1ff11ab038400f48d389d60fca468c48509221e82467c8a3090a2292466c3bd08ad) (ReplayFast.packedGroup 6 0x9401380a3014a0204041805700b2089c188830f12e6085407e80550b022612195c1a902910c4e21585be851f17fc412426d804201540118029004a009c050805700b2028c05280fd029a08540408083044e0c44189830f000a09c4136828f0f1e1e5c167897d0f4a0bec34686230e060cac130496988560f7c4a9c3b707e525462fe87aa929f10ac48bc59b0b7d0cae2ac85710a5614543d3428f80aa008c0148025004e028402b8059014603f40a682150102020c113831300420294188830f000a09c4136828f05f61a2c34786210c4a196c36b832a8de30f342a9467789a6122c229432b8b020bcc12f82610656215c42d87670fe607b4161801f013e19dc4ba885c8cef19dc23e84b908a6134c4304677829206a443084d3107e0d040b8432b859e0b243ac87fb0656027c3fe81a709660522147c055004600a401280270142015c02c80a301fa053410a80810106089c1898021014a0c44187800504e209b417d868f0c4a1b5c0108055014203f41478025005219dc4a846e5821e056433ec63d0e7e193a33bc57b12e2097a136c26d0f1e1e5c4b4879084db09b44c1898e84e309f4138866986920e2c13f86ad07c71d0433e427d86960bd413f826f0d1509c613886f10f2d09c633483e30b02098416d88570ece2602137c7370cfd09b64a9881f0af61b920e0c63b0bc90016040808300ae0164113830f062202940518027004a008c0e08271130e1e344a789730fa2001425980f10dde09f4264845a800b07041388987129e016402b878d0eaa1f743ec8083122e147c0408027005201540108005000600043ef826d0a5614b42ac858704de19dc307863d0cca043c11484610a76156c1e787e9132b12f44b0c3dd07b6108c1e2494f80b2015c3c687cf0106245c0408227061e009c01280290042001400089950fa20bec346894f0c461f7c38184b30a5614b42ac858704de19dc30786650452156c4b049958fae1d543ec834d0cf207cc00f898d81c20c1a4c3c08300b20704138808100ae089c1878311042a02940518027004a01544c3878f131a1e5c4b989938f2207e41688258931b015c3c7808300b2245c10a8027004a00a402a82cf12d21e4417d868d0c461c0c295855904c1261e0418059038209c40408057044e0c3c188821501fa02940518027004a01540108987132625cc4c48581131a097a4c9c08300b2245c10a8027004a00a402a8021131e0bec34686230e0614ac2ac826113230b4416d87f2931f26244c582cf04b226360fc81ed10261d744bb88189317203c29e885c93131fb429e87fc930f020c02c81c104e2245c0408057044e0c3c1898215029a03f40508027004a00a402a894f05f6260c136852b0ab2261613082d1130909b60e080810106015c02c82270622029405180250052001400180010dfe1c0c30e86230d5a1b541c5833d02ce09b422886770866183c31e810e930b1fb43fb87590b02260412f4969859e07e412c494f8106016448b808100ae089c1878313004e00a4002800300021a1c34686290c461c94381852d0b0e09bc33b860f0c7a253c0874917800a000428a8517045209bc48b8664865710fc28f815d0fe60cac108801901f605040a381b908fa25a24c1c983130a07e440782cf04c215642b885831042208c28a852b0dfe187439985e508fa122c0a481b91039261612f82590ab215c42c182cf05862194433885b0ece027c28a852b0dfe187439985e508fa122c0a481a910c1260e3f987ed0fee1d64195898191be038405f44938c42196c0b8432b8ff61d6412f82590ab215c42c182c9100a201c04f8515034e14ac0a486ff08fa187439985e484e30704040808300ae0164113830f062202940518027004a008c138897309261f3c19587e492ff12cc3aa87d9028e038c00f81f5039d0cae3eb82fb0d16188432d832b099216841aa85f8865705c419587d48927009401380a3014a0204041805700b2089c188830f04e225cc0e0821500aa124c3c787a50f2e0b3c4bec1fd0af60972249c025004e028c05280810106015c02c822706220c3c13889730382085407e80550042124c1474973868e25cc17a897b91c21ab2147c28f12f325e40fe81f10ffa1fdc3ac897692eb12cc4ba497990061dfc43e88a703da25de259801f12eb038c0a34537877a14da249c27103820204041805700b2089c1878311042a02940518027004a0bec344868f0c3a189435686d7092625ce1a3838a892703f405080250052015424989510af625c60fe87f30eb21fec13082c9013e069c0a4847d097225a622984d3100125464318803059e258c13084d30b06114c24588c289270154147c493051d245e39f86768e97168429a428f90c6200c167825884e3070413280590142008413887cf0fca0a3c3e846ef867a1f52147c20702ba0d6c2d0828f00f60ee429c46798fae0d3418242718382085402a82708c7723bc39944f186b60c12138c27107c5124e2bd825e87c7160412f427d82e20e2c48b865884e309c440f81fd0fd909c64ae81f910050706040808300ae0164113830f0622085407e800500060004249810f07c607041a583490686059c13e87d507d6183c332822904e21e5410a805900aa150226cc8230a7a22aa138c0a70146016402b80830102009c012802900aa255436786d10daa18a430e86230e4a)) (q (ReplayFast.packedGroup 6 0x1ea4195c58106561d3c3cc8997126a1e7a4cbc79d0e9e265c04f835105b6267c3d181ab0739267e14583430f29265e1648261055e243a195c78f059e07e41314329896217b2113c0fd0146028401380250052008c02a8021044e0ca4195497990ca1b3c43148a383da0b0c115825c865716043b38279065621744ce81ed132d0cae4bc899f0ece216c13c899703fa218c195809f0586268c130432b8656228c14549a3846608c443289891051268634882fa933f09e440781f90b02265e4c882628657218425c832a92f3020c43348a3868220fa418c5d505c60bec34386290d260c541b1835507291bbe17182fa8d9f14542ad852a8653089c00280fd0146028401380250052008c02a8021065218142c082cf04f2098c13081ed00a21b3c4bc899d132e1bbc36584a7034e228c2e9899f10620dfc1cd499f85c60bec34386290d260c541b183550725265e3628233132d267625989751337007c4ccc3a907560f6a4cbc8311152262617185150ab60bec4b1c8f70a551b3e167826100a2098c0fe8607087e258c377847d094e25dc04f86cf115e10cc22786d70c4a1a3c4c489938682212a4c4c2fd0dcb0b9442546cf851619dc37283410d9e0d8c1bf8629104e1a4c2ea82e3062925de1f7886f0832106c1e283d892c7098430386c504660abc37288bb106a0b8c17d868d0e46258c28a855b0e0614aa372c28b066e0e52302c5810c0e0b3c131826103da07e40288813102e207400f897510320a2c19b839d0c0a0e52194c05501fa181c11382cf0146028401380250052008c0108329131215642b8857b0b06230c44e8785117a231c28a852b0e06188c36a86e512d625dc0a481ed034e0964115809e8dcb028c02b8081004e009401480230006000433484d308a20d0426284330dc9262607e82cf04c609840f68051131225ac4c7c5ef12ef220c4bb88aa9313181c23488bd0cd223961a088508653015407e8227000a028c0508027004a00a4011802111ca0ca24b4c7030e461b52472c58310461e1444183fa8653181c167826304c207f40f681f900a2207c409881d1046007c25e89750dde206436282b10466134c40588210bbe239437e87010e0618a431086230d26196c36a817108a2172c18a83291019239628a852d0b1a16da3a5c2310e95236615388d5830a027a40dc22d06491d2e1be831e8ddf05240d38679013d1b1616486818462098233dc6230d1919e620c841b07b919a626981710cb6188434586d305fa172c228428b851619da302c2af0c5d14de391868087f70d44196422781fa028c05080250052008c02a8021044e1fcc302858107f5124e47286fe87f71fcc30388010ff61d6424988070cd2147c1fd89790a6e1ff2334c99108a9124e25e86790925194e164809e8c0b181c40087590fee0bcc0418989100e19dc26986d30c42196c0b88407866e0cb2113c00501fa02940518027004a00a401180550042089c188880f080e0b6c2c084548b3b1d0437f4407902615ec3ae859d0c0e207420381f1003e25d440c83fb82ba10fc33b84d30da6188432d8171066e0fea0e0c48b038219da1fdc2db0b2e0e742df85f90372108c2764311800a02940518057010a020401380250046001c001800106960bfc343868b0c521884349865b0cfe05c4142827f09860fec2c383ed07d61b1430786150c7a194c086810f02b21784188459d8cf2208a249c149034e027c164845584c609840e58210844f1604113432d91b209f60f78304844f089c1d483ab10ae0f6c1a882db073a04f41834227829a09cc113827d065a014433d8766880f0b6c131432d829a260412f826306120c140708337003e08b411782db105221942ea85150ab614ac37e87010c521884349867f107e09fc188c2e9065a0c5213ec27d08d21e1213ec98104f90c3e22788bd05171b4c269849284fb098c16d846910cd09ce100857b04e3165c29a426d86a20c12113c9630106230c103c5fd1189020e25e8604800b0294051805900ae020c0408027004a00a4011822706220c3c002826d04e225cc3e886690f9e081c3f282730ab215ac3f385150a561bfc30e86ad0dde0e2a139c059004a009c05180a50102020c02b822706220c3c4b987d10f1a1f743ec80fd01420154010898304e612cc30189690fc509ce4c187550fba1f6430187e3097210ac1ef83c5080a101c0a481470352038404f801f058e07cc139828a840f081c2ba874a84e3016402b878d0102020c113830f01fa02940518027004a00a40118055004209c43e7827d0fa223543f282fb0d1a188c38184550ab214ac28a856b0fcd11563eb89830cba1f8c40d84b9028616743ef842b07be1154289459d8fb210fc16a842b07be16fc2ce83c4930f166c4c2c8f10bf1260e23487e891ab016401080550052009407e80810106015c113878d04fa1f4418782150142009c46a497f8372050a4b8c481128f10cc22748d58fae1d543ee87d912b219e43f482fb0d1e189436b86770fbe12cc4bf8149028e069c071809f04e6007a33cc4bd128d09f64ac827d0fd219762fe87ea84fb1d543ec84bd0cf2051c0f988d484e309f43e8853d12b21f7c269827104fe05c434087230cb909c61a187d484db0014040808300ae0164113830f062208540a680fd014a028c013802500460154138826d12e625c44c9878e92e3) (q (ReplayFast.packedGroup 6 0x1407e8057004e0094014805508d20ca2384c2db0b0217b613081cb04c50ca61a487910f52160c194879f0e1217b417d470985ca1e521a4c0830f96219c41181ad029225ac1a486d70c4a1a3c17d82e510a11be60d6885c8d7708c404f46159252113a234c05708d21e443d4858300ae265c02b8025005217bc2f6c68f0c4a1b5c2f6847d094a113c21987a088d3009c01484690ab215c42bd8583118e230c41185150a561c0c311868d0bdf001402b8081004e0094001800105fe0bec19c82e30bde0552234c00501fa028402a802108d21f2c44e8785110611ac25c8507917a1804465446b828e052406f81a1003e027c11582cb04c1119e16881fd04c50fae165845482cf12e40d7814882b324a417e400581fa016402b8027004a00a402a81590f1a25dc002816712b214f43ef857d0fd219dc2ba856b0daa1f944c087e682cf016402b81590f1a029c02c894e814f263c3f4400592ee156402c805702b21e343ee87d9000a03f405380a5014602140408027004a00a40118055000e000c00087d1130e1f5c4c787e90aea15ac3f287e70ba2145436786fd0dfe1c0438186290c3a188431187090df219fc34686d50a8e1bbc086863d0c82183c30a89590d7619dc1e487df08ce11ac4bd85070f9e059c26a83eb04fd263e25e85ea930f25dc02c8159004e00940148347130e1fa417f868d0c4615d42b587030fca1b3c3f34987868e25dc2ac805902b2009c01280290ade15e43f387e50a2a260e29587030c461a3417f497780b2015c0ac878d01fa01544bb89830cba25624bdc59b06aa26124bbc05900ae05643c68983129f17fc3f544f183e613c232cc7410cb1245e4bd82fe82b316040ac467d86b619a62cd85f8844f0b4448b41bd8a1a144c0c381bc82b3056402b82270bd20c463d482338bfe1eaa0acc581044e08cc0ac85ff0c060c4440488bf05a2253a2dcc47d0972129c4528947115d05661138233068e028c02b8081004e00940148023000600042dc85590ae215ec2c188c71186145429587010e061884311865b0d1a05c417e84c305c60b940ac85ef8cfa04322dcc0230052009401380a30466089c1a389b50b7217bc3c245b980aa008c0148025004e028c1198227068e26d401085b901fa26744d981ed130d16e602a80230052009401380a30466089c1a389b50cf203f40508149136e16e40fe825f04c60a9404f81a90bda19a445545b9936e03f402a80230052009401380a30466089c1a389b5004205244cc80a112ee263c0d4809f058616e4130498f868e26d40a382f302ba03ec00c89b1131d26de0118029004a009c0518233044e0d1c4d989b5897a12e44b586698cd222f24d9c3110bde201a418c42b07ba106c41849b18cd217b445e49ad8c8226ae38e86ba8467160411949958456096415181ce861f0fbc20c841b078a0f5a119c30f044e03f402a802104661db402880530eba257429e89610c0612e43bd453f86ca0e2a119c30f044e001407e80a1004e00a402a80210a7e26544d982328b73258421583df078a10142dc82b10a9616ba486c3cd08f108ce0a489ab046626740f6825f135a098a119c81f102e204c4b08603078e20740d4809f0586098411882331016243441049ab902e07f413182c31355260647a86ce8a7f0c3c1138005029a03f405280a30142009c012802900aa008429f8981136205244d9c4b9133d26c6113802100aa00a401280270142028c05280fd029a0014187853f1302147c22a8817133e06a44d7c2cb013d26b640b82a51357027c0d4899f8c0620724c0c53d135612e425389a91302097c23e899f0c0622924cfc603115e10cc1968309133e0384116801e9357147c29e89770292051c070899911be007c12f822b135606a404f49ab8a3e007c4b0822d045e0f1c3018835117624362ea855b0a2a1b3c48685469353180c43c499f866e180c22788350da21874356838b06ca212a29fc30f044e03f405080550a7e205c40f8603103a12e40a481a91063027c165826104c60ac421585b90a620f7a29fc8310a7e09c610082708a7f225c30188b9097205240a381a90a7e027c152825e9063098c41882010972180c45c430f8b020c3a1a4c47d128e256a187c0fd00aa00841a4899f061d269e0fc84f0933f11a4411899583f2261e168826286931db402880530eba1e144ae853d13290c3e07e814d061e11a4441898110450c3e0108055004600a401280a301fa089c0528057010a020401380070006000412f89870a3e11a4403889d1106208c26c83490a7a0c24070801f10a208bc0a988c70a2a25bc2c8858f07da1b04307863d021e118421983cf12c211f425c830e930f11a413888c2926b1b4c39b865a906309840288263028e03844cc88de844f160411347438f3e0d543ce8799130d089e02b82270f2e267c1678055004600a401280270142028c002893504c2098c0e581fd0f4a1d0c3d4898910621e4c11a89a300ae1d3c0518081004e00940148023000600043d382410d9e0c343808703021a1884311863d0cb61a34307817105fa193c26182e502b1262636282330f2626243d349a58daa1b5c31186250e061a3c36786ef0f4e08d43c947438e86268e1a08794933f01540118029004a028402b80a3044e24d4188878e8e871d0c4cbc3290f3d1d0e33487430f4524d63cb87911206) (ReplayFast.packedGroup 6 0x5a40d480e10cb6027c46f801f0c4208ac380896704be1b3c2b888648007000406f800282ab21cc19640df81d20d7418340038002020c00184b902aa037c19b89a906590556301877a81bf000c25c805501fa000429e8083000a028c0128029004620c40b4865b0c421b4c4bd40038002000c06f8753067a1d8a06fc33701be1eec19640df866e0cf4420832c8007015407e80010a7a020c00280a3004e009401480230042000c3b6805100a61d4c4ae81690efe258432d85710c421e0438086ce8007008402a80fd000214f404080830142000a040c86f0101000e0a380e10292180c2ff800711be007c4ca809f035222fa000c08301fa0154000800301be059c4d940df810603f401380250052015406f8767035a193c0a48775094e1ddc4b886d70c4a1a3c3b182e505fa0cdc19f8759059e0e7206fc02100aa03f4041815d02aa03f402a8029004a009c0508083051e12cc253802107d605dc0a080df066e06841cb839d059e0b2418786d70c4a1a3c37781ed06fe027c422833f0ff507b6413833f0fdd068642b885f107e007c4b8833f0dae1fcc31281ed0d1e1bbc414822d132209620bbc1ad0342216c42e885f107e027c4b8833f0daa1b5c3f986230c4a0b0c381868f0dde20a4118817712fa15c44bc43eb897205740aa830f0dae189434782fd05ca0d2642585fd10a50c3e25384b30b7225c42fe88b685eb165c431428f80aa03f40038149035a216c07e80a100aa00842c0846a84670dcc43440038002020c07e80a1004e009401480550042000c4cb417785861a02001c0030672059c301884a810319e42bd830e800f16044cc400382ce0bfc301868f10f21dec44985810c4a11ac36b84b30b71000604180050146009c012802302ee08cc3d887b50f6e020c3df875301fa02840138025005201540108001066e0cfc3d782cf00060bd436b86250d1e1bbc3d9874b013e069c4d840038f6e1efc3a98149051e069c377809f0e961eca000c2e500aa03f44cf8083014a015c05080850102009c012802900460084003800300020bf4345868f0c42189433f86d705ea0a3c3d7827f04d605542458971089e114c087843509a2190c1f686190d910bd625984a70f8225c43e1428f8d1e189436b868d0c461c0c344861d0e661edc4cf87bf0ea605240d3809f0e961ecc2ea8155091625c42f287c30ab2243423389768467008402a80230052009401380a1014603f4002808302ee0164119880f0c0a0a3c3f6416b926a05aa147c80f0c0e20743ae8817101a0d0c1458819096605240d3809f0eba204c40c8975003e08ac2a042338046009401380a3000a08cc3b1810d85ca0d040864233804201540118029004a009c05080a301fa0014041817704660cdc1a0834b108a20fc3f882cf051e027c0d3839c851f20fc303884b0e96209c377868f0c4a1b5c33b88470b02228c4ce4233810601540118029004a009c05080a301fa00140bb81690cb6188434586d30dde0bf41728845104e20fc3a58607013e212c0d38677029212cc4234177936e0a3c1a381768107001407e80a301420094014802300aa008417a83eb0466020c3c2888307f6219a119c0fd04660bcc04184d9069205a432d86210da6101c0a4814701c213140d48506898b1e1444188df003e22744ca809e880f11f425c845309a622f21a4c8830f0a101a17ac0550052009401382f502ba0d2407e808302ce141a1a4c0fd06910bd600280a3004e009401180830f96208c47288230f9605de0b4865b0c421a2c17f410d82d20bd4473865a800b03f402c805700aa00140bb87d90fba1eb43c6810d0fa203a426285ef0c061f8c25c81af137517be07487d7035a0502262c7e9097a051a086c05900ae05dc3c680050f5a03f402a86f90fd217bc3eb81ad0c9e1f7c26286d70c4a1a3c086464f896626f22f7c17700b21be43f480570f1a00143d686030bde193c3f149bd81d6050a4ddc4e50a2610841f946f980b2015c0bb898f0f1905de02b86f902ee00143c5874f0f3226e61ae8307060a039446f46f981fa05dc02a80050df226e40748141035a06bc4dd86030653215c3b3832893771dec43c83289373015407e800502ee1be43a987bb136e0fec3db49b78bfe1f3237cc23307d703a40a384bd07d509be142826f0da50fae441878506530d74196423381061f2a0bbc3eb00ae0ca43c882330f2e00143c5814d021a1a3c31286d7098a1e7c37c879d0f3205da4dac4210a2505de26f81b306ae17e40bb840d07e51be64a887a28467015c11943eb865203f402a83eb0df2203c30389b3903a17f441249b186fe0e4a4cfc7b70c0e1f1237cc00501fa0154010810d0d1e189436b84c502ab1be40b3815509662294384c5fd11591be63dd87530f6e1f044ba8709003d05560a3814901d61be2086c00500ae020401380250006000437782fb021a0b9431f81550c2619424cbc603103a261e27281af130310ac25c85128c9f10ac0d784e50a2513160028057010200940148003000225c4087863d0c1e193c0ab84c5098611421f5c32907d612e44cf85ef8966009401485ef0d1e189436b897b8c0616e21f5c58107d525de3e486cf0f8d20c630187c487d70ca402a8679133203f40a480050142008430183eb035e1dec23543eb8cf21d4c3e2842b0352089c41883eb013d11a619c87b48653)))) (q (q (ReplayFast.packedGroup 6 0x1a0646586778afa17a232fc52b0b8e113a317c4a50bd515ce25485ea8a8315cc29a41a1897617aa0b4c887114205a446981a110d20d5c44388a1014d069624788bf0c9e1eaa0d0c887114205a446983f3034211f4245848f117e1eac21081af0a25068644388a107e6166444388a102d2234c412862f116e0fcc33b86890c3a19bc399865f034218943f58809057606942ac85410d0200420d2c5e5049a174410a88c9079a15ac2a941a1834215642b885e50ba223220d0c8a10f12180c45f8423093e26d42da85bf034a0682147c5d10baa2324147883c8cbf221c45088d303a2189440481db0cbd19de4298339110e228446982e502ce19dc0e8891f0cbf079c32f87ea8daf046c19146d38a2a2312349c8d306ae17e2345c0d5089d19de404862586be17e20b4c8250f9a1a2c46488530682036c172862f116e0be434386290d26221c45083f3079a18943d584a7121a11d40b480fd0236046441e84fd062e193c1b288688c4b214c1a080db05ca18bc45b82f90d1e189436b86890c3a191c2b5848f079a221c45083f30aa615341588599084616fc33b83d507b2127c02a88bf033204d233bc8a10f120eb42018677117e127c4da81430a191a2e41288530f9a0d0406d82e505f21a2430e8733110e22841f985d10d161eac24785e50ab2156c35fc8c50b321a02345c8250c5e22dc42987cd0682036c17282f90d1e189436b888711420fcc34587eb094e01b416188bf0cee0eb4211858107bd0b0e44388a111da1e24210864b035216642c082c28d17174441287cd10a60d0406d82e505f21a3431187030d12187439986870c521c9444388a107e61e242af85e5091622fc47684210c9e192c2358599014e0d8416385bf0aea23140f085150d9e11042e64681877214ca317c88711420fcc31780c101b603543e687ab11a605e443486810c06192c45f4681835e19fe30188be8cbf2314206c5770a6905e61ab81ad0bf210340bc462f910e22841f9859910a6221c45083f30c320b94317465d85b616fa32dc5810b7d193e47681b90c9712e44da462f886612042e982f90d0e1a2434786290c3a189439287330dae17342f289710a4215641d68533118918664508887066e0d0419f87cd1012234c307c5a50bf107f644388a103fa0fca01bc3bb006e103a0b4c5d10baa23240b4883c8c170f0429c460583ba094a2f7c2e901fe040c2ea800b0c1a183c318808b06df086c1b783148b730edc24c84568a8315642b08535118914f637d864a8a4f15842f287390c4619cc39a86210d5e065c19b8527071609341b1821510a614fc190883c8a4f0aec1ad880889b30c9419080fd06c604c41c589010c91131619f847385ca247a235c1a91249119e08d83248887158c299440791da17e21fdc5df043e0c521f5c04700920c621c9c55d043e0932195c0a708060fca194c8e305ed084e06a82fe841b1d1436d4011841a00441094259836a0b641cd4143830e02bc04f40a3828609643e285590f7e1eec3e685ff0f6e028c3e38597065214ca051c42b0f761efc2ac85610f5a0b6c05185be86530ee41f94311822e027a187c7bf0f760fca161c1b7135e16fa147c3cd125d0a2e077845c84b317f43e641fd91e207f20a1c1430b9e1f320a1c7bf0f76179423e87cd0bfe17f43db87c502861e2c24787c109ba254c22b4143885611f43df87bb037223b42894039806e00e40a1847307ad07f61db845683db0b7c166809e834302bc154809e82ef182c35f83ec82d71734221852682d3046c486416785ca0ce417b41558a2a14a2086c73f0c19037e2b883ce814f17e4051c59907e5020e219846e810323dc17b4059904607844614057835a06bc43040238e6e1b4a003c5db06e60c5a002c1b90739000602c80010102001c02b878d01fa015400280830bdd0016040800700b2015c000878d000a03f405180250052008c02a87ad014e0e144ac853d01bd029e02c8001014e001a06fc0df0fbd029e4a787d68103001c00080590fa2015c3c6800501fa028c01380250046015404040838c06261c3f1408181021eb40b3865d0fc5020608687d4800f016402b8001014e1e32000c057000201540118029004a0284051808112061ea43cb874f0f32001c4dc832b0f15001e02b80010046009401380a301021e5c0028791000e0d5c3ca810d0f15001e02b800100aa00a40128027014203f404089030f521e443cb80070b021e5419f878f0e86268c3c5833f01061e3a003c05700021e4402b80010f2a015c0008025004e03f400282e505fa1a1c314869f06620d8c3d58373000d020e167826303fa1e943ce874f0bda09844c489a5013e25c40d187a107260dfc0c68241079a11ea040c0570002240c18840218d820fb2003c3230f25000e312865e8003001407e80a300b2028401380250052008c02a802101060004001800701d205040d68328800f14f404080070ea61d9c3ba860701be1dea003c3370a7a001c0aa817701bf19dc269816a800f001c430887907f5001e19b84b9000e0cb2040c53d01021d4c3b387750516181c3bd40818a7a0bcc040898b10e60fea040c53d01be02040b4828b02ef1edc3dd83fa82d3267c2dc893502d1020629e80070292051c04080e111be007c0bb828b0f6e26543174177800e0fec43040df8a7a140425c8607133e001c0a481470102) (q (ReplayFast.packedGroup 6 0x7f400c88ad014e12ac45f42a38c4e1932115c4ad0bd505ce318808a814f0064456888711420fcc1db88871142006445680a7119623c4258845682d324ac09a40a79142221c00c88ad11e2029c0b4822b104905a64508887003222b41f983b705e60a8c46288a1110e006445688f107e6117c06081690ab215843f58599014e108c20782270b7e05cc16d836082d305a43d5849110a60b9444388a107e6186417c86890c3a1ccc00c88ad11e217942e985b9116d0a8e0b487ab092222844438019115a23c41f988530b3e0f04299898508be14e42ac833703a20c0441282e5024a17442b188c884570d44418416b927a20920b4c019115a12cc0fe41258652179205fc8690cfe232a00cc16900320c1405f88cb024a21a40b485f30bea0d6c161822a82b715bc2f340bf803202fc3f5812510d205a444388a107e6056c2f7835d0be617d41ad87cd1012180c45f8421061208ac0608037054615d42b588c51192077c0b585d1075a149c20787ab00f206dc32542a3884200dc23e848f090226d43d588b7026e06dc23c807907a2103a00cc01902d20d742e0423f896e17aa00cc1d1024a21a40b487cd003217cc2fa835b060208fc45f82a3045508fe2fa812510d2221c45083f30c2208fa161c5eb096e22fc151c6030afa232a11fc5f30bea05a41ad822b017e1fac0928869047e11f425b849f0972232c45b87ab0ba6149c2ba88c4847f221c45083f3084217cc2fa816906b608ac2ac80bf0fd6049443488090576214c19e85eb0a1a26d4465818709fe15d42b588c51192174411f87ab091e149a11fc23f0ce21884357838b0a7e0d8c36b883c847f094c1c98055107a046c0a3422b817e0494434888711420fcc2f488cb0c0622fc21085b50b7e0aa4170808f015e244c289849f09fd006600c85ef0c5e232a100c6230ce5056e05f87eb110e22841f985590ac21afa00cc169060e22dc0e880bf0fd604944348169087e221c45083f30f12030401d8019126203e400f88c503e620240ad898f1195056e15d88b711421e2444385610ba612040eb86030bca0eb445f8739084212e4311867304a601541ef83d70ad60f3a00cc88711420fcc00c8613118900660b480e10f56120c05f87eb003200ec060888711420fcc28f820f0b4a19dc46585610e8618ea05fc0bf1206232a05fc88711420fcc0b48201118a1e2411f847d0916123c24088bf0f5622dc476842100da0cb41ae85f306b6192c0d4846b036e056c05f830901c203b409b801f00f211e4115840f07a2097a05fc32d11be0c0408a80be8403167c100840c851f24442f24275854609d211fc12510d205a444388a107e6214c14785590ab623242cc8423047e202419d864f08ce22fc47684070b7e0d7415a82dd0f9a18441c586af0c42192416187ab037a033c24f8131116e041c41e823509b1119e0928830851f0494434888711420fcc2cc828f08cd193e1b183650c9d0a3e2c0828f0bca1cd431086af024a21a4429823f10120cec44388a107e6108c2cc816906ba17d43e685b50b7e0aa415a85af0c0622fc308838b0a7e0d8c327c83d0c5308d4190428f8ba60a3c45b4611831e065c32587aa8bdf0494434888711420fcc2cc8467880e19fa11fc581110e22841f98423044d049609287eb0b0204943f582db02d20d4411f888711420fcc200839d121e06141c18425856616f211fc16906a204943f58307110e1e2418288df017a22841f9874b064a0c8c11a825704aa0dfc2d7809f084a16f20d2c019017a08fc19282af064504960b48351024a0c1209ec135026201742f7412582d20d4431488c5034a049433b88cb060e030415a8243087e221c45083f3072a0e740c285c10f9a119c3278137027a22fc27e84770916134c33745c19142221c46980a688cf00ec07c8019041e16942fc8407081606fc04881cc834b15642b085e91195049644388a107e605a41a881d1024a232c31488c5034a09341298055060e00ec23385990182221c45083f302d20d44200843f0d2617e420384c9080622fc1ec83df091618ec45b84a7079a1702200c40107fe17e2233c16906a20c1c06081d1024a232c31488c5034a093410a888711420fcc308864f01d222fc3e6848b09a6119c337c8b70c77174c21985e50c761132233c8c50ad623241c98467107918460b48351060e00ec21f888711420fcc2cc856b0d261706464861101f1049631488c5034a093410a816906a21e242f485eb0ade129425e88c90c220e4c092883c834b1a0433986230e7219bc30e86ff02d20d4444388a107e61b442c685290b82179424581a48da319cc31187390cde187436881691142221c2fc8407099222fc24585e50b860c1c060844c8c53221c45083f30c27167c1dc85750a65184610a821f107a0c9405e83068897158c29a41d78e02187439985e50b82170c2958969089d05ae0b4888711420fcc1fa88850f0e227c1ae835b0f9a1b5440487310e6618a430e87250da21bfc225844f08a607a40eb85c30b8e172c21a84370e0605aa225c6ff0da21c0429580d9018e171c28b85190016112c30884cf0c261b0e36183ec9063180c43447bf8baa1792381c58f11d11b560b483050f7e1c0c31185e50daa170c22747bf86b620240ef852b0b8217923a1c4c90bf11c0636886ff0cbd1be62ce866e8db7046c23c416982d2) (ReplayFast.packedGroup 6 0x65602e8195026921be44b8599003a004c43740838ba6020a49ec42b0a1d24d6172883c92630dec1bc81728e3716342d0884d03c21c6a497c1d50a51067602e819d02691fde3ce87f6924b072c1904027849a009c128473f86a20d743db46b38a4e05dc00586b305de1cfc1da43f7889a0fdc22744f38c1a1992263c43502a6133c26384c1886a130422644cb886a132c27984c6821b0434088491385de075428c844505ad24463ee8013003a006c375490986aa23c2480c37f03d923fe21a84cb08990ee61dc844291f3176445a472f80261cba382c52b0e0e1c14348827705f6172c34548f1873a0e5c1bf82c29083216c42046d183b61b42090c12108f123b6363868c91cb14542ae852891bf16643dd48d98b3213f242bc81710ad23560ef85288e5303f409944fd905e0074009801b0e51048609084fd08e9234e24680cf09a61132468c4cb09a2149a467c61b0d620f2a451c5df043e157428a85468f77004c3dd488786aa1f62442c89d0bf2220e2cc879890ff0d54334479980261e6243ec74105f5067e02e819f02690726134851d039121e602d824e90eb0af4039828490e71fec2cc882b802620aa437c01b0de921b621b844c90af007400d80130e45210600e801b00261c9a3ecc8450fb120f606a82f88fb31f642fc85a5002520c62b485e89057006c00e86e090270744182407180e20a123fbc01d00361cb23ecc5f90b4a1eee00e801b12d91cbe00e872e8ee7086c3b94799803a006c395477584ce23f23b9c217080d1dc6134832e8edb176c18a476b917215843f147698e5a12243894753803e1244396474591a222bc24487a28e6f0b8c39b82f90e83238434a40b580d210bc05a473f8a320b5a39bc2e3062d1cbe00d8714834b00540d24039894e00e2030c2e900c11c862f08720803f1dec00f472d8e9e1cb2395c7850e551ca63b087288e4f1d9c39347238eba1c8a38ac77512bd1c4e3bb87148e1f1e0438946fb8ea61c3a37ac77f0df51bb63c486f48dd71d5437646e18eb21baa06fc41b01bd0fce3b983f28d531dc4370404380861aa21d5c05307550e7e3b5839e879f106c1e746e78ee61b9a1e5c41307950f2620983c887970e8c1e543c987460f221f9c76d07e5007600e83f28027004c1f9401b80360fca00fc879003d1cb63cc801e8e57220c00f47299056007a393c857003d1c8e409801e8e2b21d400f471390fe007a387c7bb003d1bee43e801e8deb221c00f46ed8fb2007a375c7f7003d1b9e437801e8dc321b400f46a98ed2007a1d5c3ab003d0e7e1cf801e87e30fc400f43a98752007a005c6a900151956354865487db1bd41f6408b8dea022a21ec72f08791ae639786e68ccf1cbc333463f8e5e18fa358c72f0d71008639f80208c1b1cfc30646758d6219d2341c6b10d05198e39b8662805b1cdc01646618e82198231bc7410c6d185e3a086168d431d0435046338df618ca366c6fb0dc1187e391861e8d8f1c8c387458b8e8a162a263c745098d0a863a282a083931d140e445cd8e561732342c72d0b99198e39485cc8cc31c9c2e6458b8e26162a31bc7150b15131e37584c68c671bb4263443d8d9a10f21f6c6c707d90a8634282a0839319840e4461f8cc60722045c6370115186e319808a805b187c01646178c3600b2005c61700151b061a188fe8cdf013c33746498c4e19220d2c01b0349101e0238406807300bc01c463b882e1b02206c3a708190cee240863a86570ea4195406186762422022c04500c11c86241872082f313ac0bc46218b0218823f5c1b9130105562ad815481bf0eac06f400785d2001a114c049045110f61d2843c876b0e841da45ab882e16aa27cc41509f1017e022805e8797012c1e543c980960f22088c0470221043e023810e828710740a1406f809a01ba093c04f024d048e0278122847b014411e424180a2090233fc67f119d13f620e84fc89ff107427f43cf87560f3a2d7c41f0b5d1cf628a85448e4310cc083846e8c6b18d4045410d8016043431e46438c861aa4390460d8c1a002a34fc7450d3d1cd605788d88e4b047c191471b8a52172417d42d78e8a1cf2163c2d7058e027a328c157001623e432846c187da16ac360873f0e351c7609083228e071024205828c87ff0ffc20485ba8b6f169c2db47018122023c1c146ff883a106428846358e3a18d236ac48b091e1e8a368c1e110051b2617183fa8cff122c24088ae8c93192433f43c587520f1235fc2e30baa15840f08124865b0bec196824c8d770ad42dd44458b8e11142954477822a11da349c43308991a2606081448aab107c20d85548d030c8c19081170d7519fe4a085be8cf702f401d80fa8ce7062404f467188060ffc1ea466f872e0e740c486528c9f0dfc1be809e8c9b079c0ed87e48c970b8c48f464987520eac1ea463185b2194a316c11b0291188e311852c8c4f107c20c85bc8c470eb41ef462185ba01ac130461d80da098230cc72f0c59184646485df107917be45b85e11079170616783948adf0be4494844c80f7102c03d453f86a20c0a293c6c907d9146e00c88ac89b30b8c18c44a186820be2157c32506460abc46a446784620c82206c51b0a3a23a2203c10301fe23f21e8c1e10ddd0cf617d85cb08990cb633d8672865312842f542d3820e178418b42c385a60b1404f41fd8e6e1922053c019115a))) (q (ReplayFast.packedGroup 6 0x145404d881705ca079c19f80810a51026e13e890f060a0c1c04d81ff064a02f437345558ada1552505c88b091e1e72313c57705b6189a504c13f006201ba503c2ed01fe0c62502c1e101022392501c1b309ca143a500c81f0fa21584411494d929a0e4a4ffc7df114e158445549fd925604c2056c0ad00dd182e06a87a88b4711f40a541f583ea168c305476d86e61db24fdc0d5089925b6069896c8187030c43649a193421cea4fbc8ef067919ce026839d072e0a9c056867293e718d4320811093db266419081cf05560e024dbc51513da2352322c645062d151e2ae85150bbe087c1e888ed0a8d1ace26980db086611fc2b743a5874a26da1d0c3a10d6526de2e389b693bb0d4c4ee48fd809223f23b9c3a50ee5236e2ef88da933b011c4ce411d802a04724efc34713bd10e61d28438855f221c15744a185ca12820e4c2ef0391069600781a4840715ec10148838bb6220a041c481010521ce2cd88728887165c221482b8ff620aa3ccc89d0f31037e02980de879f014c1e748518cee21424f0c4b9133d27361a889c090fb0b8c06a887d06311a1634e86848de308d437849cb809e014c23c471d8c9e1c7404f49c786ae26ee27585f88ca70d5c32945c186aa170208fc11f08f526661928189064125d62d785bc91bf0b6416b4887809e0144192420380ca080c13143c5880a0f12073c45b08ae039c1d4411d8c9e047404f488385d20dcc18d411d823a0c8a29cc06d04c501ae03582628657165c19585388f77125c4a1476384720c9201ac03507891d0e44e88828137026c04e83828e370d0c19846578036004c07b45cb85c61754092449381b60cea213c4ab0cad0d262e285c909261792002c67710a200141a4432782260c9216cc51712e90b2616c82c90c9e027c08b8326800b1c6c4fb883f05b627dc41f89f30b9619dc42887430bca11f438d88450ec6109c42785150f761e540dc82cf000a0e6c3f8833706c6079c443884701b61204424806d1332052441380fd0e6d221e23e82988f7727dc41f89f30b9619dc42887430bca11f4247884709ba26ec44389e10531109e4e684268de315c43784427908a15b42df84270f751d0e4fb883f0e3621143a145cb8e3627dc41f88450b961d0e2ac82db11be0c4a2e5c9f7107e1cec348867710a21d0c3ca80cd0b96123c42384dd1376221c4f082fe8e8727dc41f873b0d221c6c16787f10696079c17f80c101b624e442342cf86aa0b3c00245cb93ee20fc06685cb03ce1fc44e588868b971ccc2ce88ef0e761a4417f82fb066e26ec2e485cb108e14a4226858d0e851c6e33b88510faa15840f089c70f2a03344f989fb0bca1cec399869111de167417f82fb066e0d2c4dd85cb0fe2211c38d8743089927ee33b88510faa15840f089c70f2a27ec425815d05e611f42478489108e212426e89bb0532116c22b8515077e213c07b80bd121927ee33b885113f317f405349c78cee21444e3834893770cdc1a589bb0fe1124e2498528938f27dc41f8845138e1faa4fbc67713ee21424c1c11702910a6626e845b08ae03041d68982852b0a6414a854493e719dc4f9885093ef17fc42949f583b223ea4f9c5cf10a516de2c085b693e306b41ce49ef82aa27b624985e493d70b8c17b49e9831e0e6a47ec21b042e23f24f3c3c708f1279609980c301a618324f1c0eb08b127860f387f093bf03340cb816982d20bfa4eec1b10346193c1618394824711e423a818b017a048a4edc2350649276640681e11099275e219846c934714ac02a89a285170efc14549d58b7e16d415485ae91cb078447247738b96170c3b946cd8aa6072c366491985c624623ecc7d90fe125f606682fe8ca727544be864f0346194c1ca49d583620b641ce49d38866113423688ef0db927462cc85f8939f035439b49cd908a237a4e5c845138d1c1606a870493930b5c34349c789c21eea4ddc9bb0fb127160fb8304937721144dd49c3833204c24e0c597065614ca4dfc8450f7526f62ff80a69377139c3dd49b9896611724dbc5c3086610dc2a389b38c1a1adc1e449b18846103a4d7c1eb05f51a6e169869b0e4126a616e89ae934b00ec07c49a3875a0f5a382c1e10e0a17242e3861505f51c160f08704924315142a1821d12420f224cfc42b07bd266608d89990c0d032e02d80cb0269128606684a08623193c190832304760c424bcc58f12f110e621c843b11d12676082810111f926660dc80690c9e0e6a175c2eb05da18321a6c2d5069a0e724cbc34f060d1b362a9854d056208f2293c33101720cbc198858702ae1954293469b8d9a1a6a4cac2090dc1262e08f890c928f120c4a3498989061a4a4c2c14f032205b2090c3cd024125f632783968997054c2654969912225a24bdc3cd115d25e628b88d48a330bbc28c866085e30bc421b866092ef0a7414c824c86df0ba41b7437185d2040c1b849758d86146447d496d8b3a23bc1d981e30cbd0cd61b9833492d31de443b894881e705f419840e58f8a0394079801e925f001c40443eb87d61d7a43dc519125d1df644a887b0efa25224b3c3510bf216644884901873a24041cb460580b618124b0c1d3042e09323b9c3150ee60c5a4afc3c90a8d257602d81e304a50dc61b8831692b31664397c88b0e5d1fde3ce80130fed21be2cb886e92a7166442b494f857a094a4a0c5991081) (q (ReplayFast.packedGroup 6 0x146e27587dc896b12d428d44a9809a12a2467c5970aea14d206fc235064a046c4cc832107020acc06f469389a6036c34948a1800a213244ec5fd10c122662ff88be912f064c0cd861a912713d44eb488f8826233a445c0e101da1caa435c2350ada154a42dc16710a1149e0f781ff0e5503ce0798526906700cc01f83d88ae7108c3cc432991f2232a056c0ad0b9e029a056c0ad0ae61ea446585d9116a129c19480ad0ae61ea42ed883b0bb222d408d88330f0a0c8c0a480690afd20ce3c281b50afe0c8a16fc2df0b7d0b2611a82c904c11b9e0da81a7013d15ce0568469906211a42b986e6905f20bc3e546118026006c00e86f48bdf13a44f145078472154a254c069013d0ca619484a91196176c41d44a9895218442eb85db107112a62b480ad0a0e17bc25485e68bdf17bc2ed85d91065141e3d585db0f250ca61948507015a1ea446585d9116a128c08d85d7121a231a283c3290a0e219a3d0c60111790ca642d80ad065217ac25d87ab0bb21e8242dc5eb097a02b43d58797108b18043d146e78dce175c2ec88b288d31eac2eb87a681bf155c06f854e868f21141a38468908b20fc1a087b6905f13ac3cc481789ce1f7232bc231013d117632b845c8ff7004c00d801d0e251f7600d8013003a007a3cec01304150f061e183c10ee70fcc3b7c01b003a0ea23b6c01b003a004c38747358c261e6238ec49f09ba233237fc3bf08b11be62cc84230b691bc60278051063d193e32786188dcf23242ee88b68ce7193436887ce815b02b405344df89be112a040c0810ce518c604086308d0302044e642c981020b22195c0810655194e04086528caf020432b411d81020472337c0810e39193e04089dc8c330204478460581022702188c081062117c604089a88b8b020448045c381022422009c0810025006e040801a85870204161401d810200722bfc0810c9d126e040873488d70204337445b81021a02163c081058d0abe04082ae83db02040f64121810211aa04fc081013d02b62ed85cf024220ec2eb88c7015a1fa42ec86f11169106e22b803d08b5056e27387988243175c41880ad0fce173c20d85e8815b056c2e785d9015a176c2eb88b50932048420fc4dd083e115a0adc0ad0bb2175c418815a88971264466415b893622ca056c5d70bb202b4418862f116502b605685cf0b86171443388ab01aa056c45e848d0896201c0ed82fb0d1e09dc46989fb0f9613241ab88848897173c2eb88c705e615fc0e880590b42112a2bfc5cf015a219c455815b117a123406a85c30b8a0bec347827713f6132443f415b8b9e176445a85d7118e090c094815a8aab13843cc415b879a127c2b5842b0aaa1e641ee83bb080626d4055806e815b02b42eb815b0c02129611f88ba82b718040ad84a50bb212dc457441f876e1e62056c41f0b9e176445a85d7118e180445e8243025215fc1e687430ad610ac3cc83dd0b7e0eec056457f8b9e176445a85d7118e180445e83cd0aab15ac21583d4883f173c2ec88b50c02127c45e4121918e22d4090883a883b13a4273830e883715fc46344198d620f22005c00b0d79104608389ce87df1be4127433986a20e7209ec13312560f4208fc36710a1024e19c88508103024c20f8419010215f42da409d83b60bfa049c0930102106420f85b4812722742aa809280bf017c30c861a8127020420c841f10b6024c3ee82db0b75024e42d8559113a020420c841d07de107c049882f013a224c2dd82b505aa1fec50185f1061e228426484dd1116047c20d87310e761ccc48382a30cea23bc4b0813d08221e74251888f0676030406d893b102d10464b0886b0ede104430280cf01860654226854d8c1a24c43b9413d8be21374445811f07de107420c8a03061e21ac3b784110a221bfc0c7879d0196033c09e8844823f11f4247890e813b027444e409b85d21db2049c85b01261e7404d811f0a99106e44c85e4867b0bfc26483370bf1026e20d841d08fa122404d411f8832020420f85bb05aa1fec44c80930f3a156420d841d07de179439d87330d2223bc501830f0be2132426e888b019e0cec447811f0cf2205c0ed833c8cf30d4418289a5060d17c620c841d0bf20e4428740938ab2153437f889908fa179439d869101251536449809d8bfa2282049c4190102107c2dd82d50ff60fbc0498817098a26fa049c08107de0d442fc8305131a0c1c01d86e701d203c40e584ed064a04e437f40818b2e024c33b8081013a216c2cd87fb113a225c2a68603112515362c6854d0f3a106420e84b90be214322a6c8990ab219e4445848f136e153244cc5cf114119e620c841d09ba12ac286409d912e024c2ac8677113a02042c68873013a15362b58898813b22842e78419083a26dc2fe847d1126143437f84dd1415024e33b889d0102165c04988970ac2163420c841f0b7a0ad416a87fb03be153444c85d102aa1c1c2ce86750e661794129847d00aa19e2049c081048602740498419083e16f42cd82e0921f1e7437fc1b90dfd189e0f0824e8103166c040409b88ea223a040c7dd1206227404d87fb0b1a106420f890f10b60b6c31385bd112e15b412b8899108a09b440b81e705ca0cfc0408154921f240c2aa889c8a9b106c20f854c81371fec437809b1206227442d85558bfe228204dc5551132163420c841f12ae0b6c2ac85f3108a) (ReplayFast.packedGroup 6 0x5bc34a890711de1aac1c5818f112e057c0b1816111f6185c22980550b4505be4a28006818f0aec351869f0d2e1aac003809b071603f40c781930336050447e805501b201d4016402385d208fc40382bb118e226c440878311f2140446182390d461a9c34f86a10d2e008c00186ab0e8e001c04d836f0716064c0cd88970c6a022c31f86f30e3e19a433185170b5617ec1318151018e04240b784c1099e13e2131c66911fa043c06c83b308ca113a11cc23f100e230c0ef82e90576226c440878311f20cbc198826704d209ac0a8814f02a608e42e382630336225c0af816302c2252447d83b10b2209bc2284263900e077c15d8243113622043c1838507161aac35689070cb20f8c04d856b0856098c05088750b1a16fc2a085b484c723f4319894884730ba4198814f047e230c0ef82bb113622043c188f904720e2c0cd86b884730ba43d486ab120e0b5c003843301fa22d4251890c83ff09d43c2823883bb14ec11f88f90f0a1ea421f8263107607743f4827303fd077613a885105d214ec1ad880706ba1f2c19b889b11021e0c15d83fb00c21a5434c86a104020cbc198826704d2054444b88fb03ba0e4c29388c284c708fc47c83850f0a098a35cc32f0662099c134826b02a2054c0b081730c1a25241d8859112dd0ab60be80b905591916322860e85bb0ba416e809a8c6701d426b80d902e113060c988970d7213044a484350c65130626086390dee1cdc4a444c189ee1254260473789f20ebc4aa46eb8fd21ea44e7882280d7095c03543a78ba20e9a349c5df0dd511fe23f86928bc311fc2f041cf9206073a035c23500d51c0e1a2891682cf02b40b343a78aba26da16cc3a705b11bc60568736824b02b409246eb8aba1cf22f0c5d9112510462f084108d6b02b443e46578096223a312c4dd102d09f61a8827c85cf171c22840c981920b9c17c416f89ae01dc0b7460f832e033c098456585c620f22a0c2a905c108fe11f88f889530c3c212c4e10c1d0f16364874112310ed60d088f887031394312432789ee043a16ec32f038b0714114406580ca08d41da406588561fa42c0806506120ed4035c23104aa25d2032c27506ba10fc3c28129060201ac03282dd01f1019601e806485bb023c05e8323055e06342fa893c80cb10ac2c0806500620f6424f83ce80d716042f8806b0462096a035c5810be201ac04f4147897201b4212814702360f3a11dc2dd08a908e61c0832704ea0e0418485030f0a12e42b5842b095208e42d68321054e16f211cc23b04720484107803302950e0644583010a81098e25c842b0a0a098c49884a9013213fa131c2750602098a13ac5551109098e44584b908561414131811b09f60c941c0832284c70c1444584b908561414131899909fd098e3c28237024217d44c041cf8ada273c1ad888b045e073c13a825a83ff01b425c8581085610944f083cf04c607fc1e289d484c7160403684b904be098c15285f1024212ee08c8148864f12ec254830904760c9c4da44bb89761592254c4b9024205140a581170951150611c89ec8a4f165c215857513a914162aa850c870308dc1c0450386b613c44e644258b02235a205c3a3074e150a1dac6210de20c844cc85f1084a027a1a3c5270fd108163d681ff0df507e628a855d11a907ce2198481089900c6018803d133d07be0f981f903de07fc37041f38f9e08140f986ea85eb07dc29a42ad808e27ca14dc0d313c5073627681578e06102c1ff82ad0399016e47c82f500b504d614d854480b723e402d87d71206195a02dc8f902ae02fc430885d0f2e123406a876510aa216441f82e506ea0ddc17d86870d1e14f413b819f11fe227431c86b5131213442828131026a016c317885f0866251c08083b482af23e40ab82f591a60bd448187d685eb07440f0886305ea15020ecc1d911d5055e47c885d017e1e5c430848d01aa215442c889d068e084c343868f0d3e24dc29e827711fe26ec28284d30a0604c441f82e5065e0cc42fd858902fa02e40ab49bb817e1e5c1a382130d1e09dc4c4c0d5131218bc42f4347866e0d1c4a089bb108127de172883e93c7016c09a48df886e0b5a1dac8df0769245e15d81db122e0e2a47cc67711f127761d784528adf23844fb430385ce15ba104c209060525364a683fa91a315642f6428b89660a2a32ac98d003d09c62b6827082af055c32a88d09107051c07e88828c2b03741d9861513b924a606e83b313ba24a4229456f819215ba4eec0dd135d273e13e89cd91160c1a436c59d0a5519a62198437021d1986064886c86bf0d7c3344445888a19822b7c4370add1cf610f873c9393087c04d44b583c612d24dac1f704121caa224c55d0d92145434a88e10b3a0f44224852a8acf0f342b386cd119d245606d88f28017002c1e544b5876614aa05fc9b5122a12d405f49b5896a26d445649c183ce0bfa4dac4b50031195e32b88609307121423f88aa85bb17c416e8117055e260a4d4c95710c51bc604a809707021bc20b3c2e502cd12d646984b50bd5258608d89310ec6222a4abc3bd0aea0f52498c11b028e051405582ae921f15d43a6490982ee1c5c2ca490183de07fc00f48d3913a23c4430489d8c02195e2fe8866897b1bc432b831e896b12f425a80bf097b12f4469889d097b12f447cc60111e317fc45e48d3897a219a0b3c9c902cd))))) (q (q (q (ReplayFast.packedGroup 6 0x27ac45a88e7093e1abc0978512818f0d7413a4061847e20ec47c842b06d2008c4618197019e018441180df05c6024c4f589730d0e0ad4485816f100e166c2df85bb0b0215ac2d387e90d26231a030c023032e08fc2ed88f908560da413a833706b6214440382e9018e04143a1816307161aac49b85fb0b4e16d42c0856b0fd2018446340c788fa127c32281071169019611f88ab0046040408f8065104623e4049842b01be084c47386af018e1f2c272835f0a26201c097c18f02ce0e2a063c023047e22ac0328823015a23e4049842b01be084c47386af0d1a23d434780030a7a1a1c48580d5023e040418688c31136065c1c582b5018e22d40af88c70a2a05844ef812f02de201c2cd85bf0ab2160414a852b0fd2111c16082ad02d905be21581678e86058a0b0c515056a02b402a8161100e166c2df85bb0ab216042d38545048e1fa20b0c70302c61fa42c685810c45031e0118483018d019611f80650f960d7413a88f880cb08fc3d0823f1156008c0ae810102520e1421580650906059a032c023047e22ac080811f085605840ae88c302520e140328167916a057c2aa8513037a024405787430b5e16ea082c42b0209058e15a82bb0b7e16043f441618bae0ca40af88c6820b13bc2824101847e22ac461889b0f06008c23e8601117a10ac24f88b5065210cc08f80651046037c06a809304261a1c34788e70d3e083429e82770d5e27ec34583f709920ecc06387cb06be201c082818f127a13bc237810110a20b940b3833109860b62082c16902620e2c0828160818f10cc01182130d1e09dc34583b313f603541fb853d047e226c3c1860f099e040416c80c682c3029438182b90089019611f842b00460e1413a833706b60d7442888070f9605843f4858100c9058601180cf032e10cc11f889b0f06220415d838b0d561ab435788ef0a3207f422783f7098e183c0ce829b020226741d082d904ce163c2d4863681bf208c461805903ce037c3f4415f879a262c2b5850707aa0f7439583bb0069048626e810b8836115c1db877281eb0bbc3b840eb819a05a205bc0f5061100c606686f080470e14011867710461ea405f8031016e042c461805903ce1fa421580df900e160411340b78cee1ea41c280bf006212bc3c284dd124e02dc0a6806d0e56109c0d4815e816f19dc01883850f5202fc26e84af016e233446140b78cee1ea4018802310460e1405f84dd095e1fa4090883b05c60da421589430126109c05b80c101d6063c46387cb0ad6037c4b9415f8b0217c42f641218cee1ea40188023070a02fc26e84af124e053439587850856250c13a842701d6048409b8237063e126c15983610b3616ea0a6c0ef0dfd042e26e84af124e042c395894304ea03ac1b081f50f31042e1e180ef08b100fe01f83a8806300c408581d1119d042e33b80311156008c41180ad070a1ea405f859704ea024c280878511361e0c42d86870d1e24dc0018277097215d421588cf0a6616fc2da83ad05520a1c2d38121100e260428884c909ca13bc3e580db08a2114c21985fb092a0e1c1b6836b0dd205c40398638806319dc01888c7070a1ea405f84b9085615ac08587430b69042e3c285ad0242155428940df856a0aec2df859b100d00c633b88c30046208c1c287a9017e14ec28a80df006220ec049810b00da1604215899f044e0eb440381e713d61a3447a852d0b1a27520a3c59b070100c633b8023070a1ea405f88c301be14ec3c2814d00da16042158147044e00c411d414d8cee1ea4085c385097202fa06fc6770f52008c4118385017e22ac3f481e10aba1454049885b0d0e1a3434f88f511ca14ac1d789870cee1f2c0118823070a1ea405f889b110209d406f827910a20d9c1728331065e054c2c3890881bf0e141b040c782ce214205bc55d03c2145414c408b8a2a1a141fd40778b321fda011c2f3004601dc04588ab01e20e1449c80be81170ed403bc2f300461e7c3d4822b108900b61d689708047008c2eb85db005a208c3d48329118e20ec2538960805b11a4011c11f047e208c11f81dd118e23e413a835b100e21441ae87cb066e226c44087850f061ea41c280230fd215b406f883b05d200b415a82bf07120ae403b86a30d2e001c04d80fd042a096c1308301068e019c045817b0216027c45a85ad094616f423b850b0289022e31a808b0c8219ac063407785d20cbc198826904d609ec0a8814f02a6022c30d89490cd623ec26b82dd01b21a5432c8170805b08fc47c827510a20e143d488c70fd2037c41d82e904e2230c2b6835b100e0d743e58337113622043c1802d0d461a9434f86a10d2e14dc3558747000e026c1c580fd042a063c0c9814d04ce088414e85fb00ee02dc0848347116a128c0e7814480ef0cdc44d88810f061ea403b81d100da097a03bc27f050201dc03a858f11f61834361863d064d05360c988970c7e199c063c6690452071c331402d85d20cbc198826704d209ac0a8814f02a600b41c5819b112e05844a4866711f6164416e81e9050a14dc34c402d85d20cbc13482670d561abc483800705ba1994335860d0116036403a81e9076600040164023847e231c47c827506b6201c428835d0f960cdc44d88810f061ea41c28243057607fc41d82e90046158c2cb844305ea14d41d6888b03a226d405b80c7065e0cc41338269029a) (ReplayFast.packedGroup 6 0x1c1fd82d3042a03f4046871308f6169c159c4ef0bf50796006872d075211f4247875303ca1c52006c00d0bd215f4006c00d0f090a6629d8298845b14ec11642ad8a7625d201cc9db00710aa6435803885431b3401c429d8ace00e2149c831007109fe3b1803884f718a401c42758a0e00e212ec2c90071090629d89d4846b110c01c422f862200e2108c97b0071082e1dc8038834b14ec0d241f3921a00e20f8c54b007107ae117803883a70f3401c41a18b5a00e20cbc235007102d62b88038812f15ac01c40958a760902046c557007101fe2a8803880a7153c01c40518aa600e2027c53b079d013646e8038802f158c01c40158ad200e2006c3f3002e0054006804d09c202d2026c00d002a005c03f86fb034217543c485ff0bfa1d9c3bd887f0eb2014c3ae804f0696014447988e10e6602342f28559009a1dfc2cb874c811b1e242ff87670bfa1dec00b800d002a11f44e587eb0ed101460068015002e01fc37d887f0eb21d741a5804f0342175438a805101f623cc348873b0bca1204247877703e61d3a029c3510119014643f805300a2005c00680150ab2025c3408094812f156400b800d009a1dfc2cb82dd0a6a0b6c105404d8ab201440268017001a147c2b0821103d61d5204ac55303a501fe00b800d002a02d40cb807f011b07c42fc407f802e003400a835700fd013e0608097012a0234026804f01b60334365874f095e25fa0f9c04d009e128c4bf41f18b320fca0f5c2db04b9034606889ae8343221c3b040b5803e17f4376407f8e4e17fc376403984f621940f5827f104200e413a88a901b61f2406081f104f60bd4432403983e20aa445d80390342231a01ec3630de100e613d886503e20aa445d87eb055222ec01e88c1007222cc13a88a904fe20840f384c909ca07cc3e486d906961a4415082fc807307c415488bb094609ec43281b900720a7415488bb03e209ec43281b90f0213ec0f6839a807323240f882a91176128c230827904f621940dc8781055a13bc27d81ed052610c428984e109ca02d401c807e85270d8c13f8821007a23040f3827b10ca07c409480ad0f0215fc04f883902da213c14986ef067e1a1c378869f126e0cc419785fb017205f413585ab0c86043a01ec03d11660aa445d81f104f621942518781055a13ec0f6857505b90ab613d8865055222ec0f881b9053b10ac288403d807a0ae4454403d83e20aa445d803d0c12231a01ec27f104211841e7843f007a1f9c184827b10ca07c415488bb0d1e09dc0f984c90fd500f615488bb03e212e413d8865037209fc036857b0c0e0f6c1ee814b017a00f421680fb06ae11aa14dc18d09fd0a6615985ae83d70ab440241d991de15bc229815f0cc207ac0ec41f184fe208418a88c70f4e02b414d87e703e222a424782990bca158446086130ed90a660f88299115107c614d87e704fe208418a88c70f4e0aa445d80ad0f02137414e88e10e660ae446085610bca12240f888b285730aa445d84dd0956233214ec2a91176137415c87a704fe208413d8865055a0a7440287c903b625f2156c2a911760d54156429b853609d618a88c7055222ec05384ab04ea1db214dc29b11510b762cb831285330a6416e429b8032219415488bb05b610ac2c0829b0b7d0b7639d86910f4e09fc16e8820862b0aa42524299855222ec14c82b88613131442742f582f21db216ec935109d0b66253862c857309fc41083370bf21db442785a5067e2012154c2a905710a761ab84e905390b061ab89f0845b10bc048858112e90676116819c857f0d5419542a184fe2084172884e84ff2324150827e8133024404c81be857715840fa4191885612ac4ab41318206064409842a186a20a8415cc677118d0ab6212876c855317f446442a193f222ec14c829d8bf20a6e2cc876c853313843b6428792da094c126805d042e1532140c39d072e0dfc318427f80ca219213dc065119107c611f81f084eb0edc22b84db0bfa22ea139c0e9132d09c603280a684df136c22e40eb833203aa134c67710cd098e05682e505ad045608a847884bf056c442424786620cbc0a781510ee908fe1df83b70edd00c6083803084770fcc00e801300360ea422b4229866e08a20c0c10708661cc410684710e421cec151890706320b4c10b821f0436060432b83cb00ba279435b42398aea1812115c5610bc908a64fb82f6844b0dcc378422192c60bf20ffc2e5024907f617281e7067e0bda02dc0ad00b6029a0fac4910bc907c624b845681071204219808309ee1b0c47486b102120f2c2384083890210cc041846d0212002a0f4c4ad03cb137422b41dd90c61fcc0ef87d683a71c3c2ad86f4837b1d1445a81bd0f5102fe0db86e7017d073e0f08252838f27f447941bd890e22f20cec1f104b5066e0f589f4832f138c1f94193926617920bdc42f0cb505be26889dc82db0b8c172882682cf099c1504163881a15142c4861e82c314b41d986508033019400c415f886a1132097c1d3023f08640e4410581aa1594241810713f90406343820d0e41037e20989d7111903760a384a8818f03740f282fe81271204424407780ee17e2032c5ff0045018618a8317044a088c2034023804608fc3d04023847e008c255841e804708fc39a823f1156008c032883b06d223e421580610f9613941af8807018e208c06f80930822)) (q (ReplayFast.packedGroup 6 0x2c62af80ad0bca028442c80b1121e222205bc373108502c623e848b0902000444681b9085615d4189851109f607b2050c5ff113d026620984170a85022e01180a680fb0cfc428406b83a6048a026c5810a7100c60cb8621062209ea000c001117a15f400085e91179007e0c683968003022c28d808b113221840358001103a0d44018804d1002007c41a8307068e01f404a81a50cf1025616081a703d901f61a88305060e00ec00b8905041e19e409b827e809b0d442cd82d50399007e01887e30baa22fc03e855f043e007c2f2804d0e6101f645f80310116132403588a50002207444c886106a2005c3b5807d115e246c19d4017802e1a0203ec4610fc6175418687c5099222943bc887711220a7403e88b90ed611f425381df0bca1e8c398873b0e66033c48382a30cea23bc2ce844d03ae065409880c302be25e414383af056e25a2045c89910c2000440e83510715007e01887e31132218403588a50daa007c45c81df0ed6175428a821f10960ba404d837301161a54220886c80fb084404b83b8809b241c1d0401f800220741a8898d138a007c026820880d7000440e889910c20d443ee862513a1016e11f845e80af074c08a4041893a24c2018c03111322182018c001103a0d4413e804101ca057402682db06720e5404c8185013e02c401880bd060a015c035832480af027c16d8057016a0e242df4057812a1882018c001103a0d4413e8041009a03940ae80310cf10136000881d01da1952020c00112762072018c93f003e240405b40018406200408e80570cee00040208861106a1e8c05386250fba212c2cc89c7067e0dcc3e280310b7222ba020c8bd0f46200443080ad00821f8c02d81bd06d61f14066807d0d1e238429e87330bca0b6c026855b076222e203ec1d90f45016e24c8010808322f412180ad045a2384399805b02ed0046312810a8003080c400811d10c2015c33b88bd015a0bcc3bc88771122038c3f181db000208b4343868d11c21a7c100873302ee00441b1837d0622212c1c080a105ca0cfc1a38331065e0d5c133826b0f8a053c0a9894907ea1f72008c47d0fc602e40be80110082044c1914041847e17bc1908215046a0934127801f056a0154077814d0736010427381b500f908d610a8237049a0e0415a839a82fb165c48740b981721f8a0bbc7e30bca02e62af876b077a08d2000c203100219dc02b811d01c61f8c41a822d0cee015c08e820301c61f8c1c48677117a02b43438907023a2184425836f0406200419f868d0a6e080434f82e303b61de443b8891117e026c0038373042e0cbc198826b017205f43ee83f5138e1f140a988e902ee252438b887500020af42c9856104a508b6262884a81c7200443088bd01c60eb43ee83c1080a0ff445c81e705b616fc4e380b50f8a212c36788f70275038e400886101c622f209fc0f5048d04e618882f481c702b431287dd1096115c22f833f08fa04e406080e3027e03bc18a881b106a23cc470873305b623442f2420380ae04740ce886083b31284425419d8c4a21fa09dc2e506820bda08ec67711e222fa02dc62508fa042a02bc05b023a19dc45e813b00ad05ee39d86910e660cf42b7413b8fc6229406a80ad075204ec39d8691076904ee45282c907621daa08ec677117a015c452848f01aa02b416d813b106a0dac3e2884b09421a3c470853d0e660b242ac804d0ab622e42cb819d040605ec00f831108ce0472026c197009a0c9402a872882770e2416d80ad01aa123c09d82c90ab216fc21187dc82770b6c3bc887711221cc439d87330d2223bc37788f303a20cdc19588b903ce200443f859b09920a240ec845304ca145c29285b70b15015e3d180570fc60b6c1528835045a0964315839b097a027c09d85810d8908b616d831100ce08b402642c1868e0e541be8380854b0b6c16087c5132622fc45289150d0e241c425809b042a01b42c0826082f30d2c4e040578cee22f41d482430f460e1445280ad0ef2224445f83b111721dac15285e508fa19fc1df835700ae0d1c41a884b076e05e41da43bf815a090c3d183b10ed60a942f2867f114a120423e83a9117222fc3bc88910f8a036c1da86870d1a23d442583b7106a046c23c82110d9e14542208262876f1a1c4838007076e03f40f943b98ce213b21dbc68d11ea080434389070d9e0ecc02f42a58f460ea4452873b0d220a941dac6e505f505e606081788763184c3ee43a983a207840ed88b9057e20021d0c09b10950e2e2fc83898b321f72196c34105f90a9606080db0f8a05e60bc87dc852b1a440fe4183872e0a940c180af013d017e10f82e3015a0c64364817f0726189c14b80a500bd0a0610f851505c602b406a86b50dde151c196810702061a1c34683c91216080435e82950c4e017431c400d801a0a021c3c00d0c9d02fe00680be847f003411f403f801a00fa1c0c00d0dcd0976006825c86db0034318436b801a194a073c00d01cd0da6006866e86cf003430c422f801a08ba1b0c00d0be10d1e00685c4865300342e142c3801a0b0a193c00d07510c7e006899a862b00341f84311801a15fa184c00d09350bd6006845a858f003416341ed801a07b20a1c00d0285027e006809e85a70a9411e42478686091a164c48f0bc902761a5809c821b011c08642b9819a270a046c37305d20eac48389370136) (q (ReplayFast.packedGroup 6 0x21fc3e387af03fa1ed21c4c5fd028e0c3a084c43b021211ba1c3c351107d0dbe0d2839a85cf02cc3e340d981b20ecc17384b486d7078c43c42d9815a1362090c177024206440da413f891604fa157c581023705dc1ef40bf85b2046c05f82ae852b0a5439d435983ce172a18ac67711560c5442e83510e120bda19ec73b0e6619d42ce89a304a50bde4ac82f6837706ec0d2415182a2054c14e432b90ba0c5603288ac85230b4432d40a985220a2405482ab830a0aaa189c359070d0bfe0d581af013d0bde043872e85eb05dc1ee42dd828e1cba167c17d00010aae155809e8247160409142c1828e03ba15fc11b055d0af608d81a5029201a418886d6854b05dc0eb403582ee025c0cb81d303ae007c0da83dd0ce200d20ebc1af0356075a09fc561024902ce05980a70c2603ba00ac015027d017e00a805e839b00540e64083802a020a123c015048d002600a8008853b00544744061802a0182149c01511f903ce00a80f2851f005421c4287802a2482140c015129109fe00a83ec80430054010426f802a18e20b9c01502e5097600a86c2846f005430d4045802a011211ac0150d8102ce0598238842303544d082c88417182c455418d811e06340dc81b5033a13fa059c8cf0422082c12183550c2602ca116c1370369089617b82ff02870b940a1420b8c26082c467801b003a244401f85770a6508462ba86808417147c4374209804609a20fac5cf051e27220ecc5fd0349050e42380db0f6904763e0883d0f1503de0d484ff036d03be032884081cb057407b40e393f2004206ec25f0bfa1892059c01d0f3902862fe8010812b02541a340998356027a044c143036d007e0e9819707a9005608e801f002a026440a835101dd021e0a385f8803f039444d862f003e226c2be801f0bd2226a042c5590bd1007e0728015111a177404c881507d20f9c1f08089010e021420a8413003e038c42c80b9113602cc3cd8489014222244eb820d0e620b242ac855b0d021df2050c015013220541a880a08167064400a8099102a038c42c8351034a0e5c1ce82a70bba105420981d90002132431280b31112027c24081890d12274a05cc0b90bd5007e0fa889f01ba005404c801f102907d644f8015013220540118859003f0d4427f8187003d057e0af801f09fd048e0bb85be8143189409185f8802b005442c80a103e9080e1ee83db07fa004a00ac01503eb0a4c44d4015802a20541a880e501df03bc0f4c14713a107661a881b5080203ba0ebc09f03da06842de4163832206940da40098012058a09fc343027d07362ae8280811b176c04640618bbe01820e3c1e10891042e2c0810a80af129c02b40bf812202fa0dfc501097d06f628081be8377140427640018a2200020dcc50f000106de2868000836b144c00041b3836e00020d7c1bb000106a60d48000835706ac00041a5837200020cec4a30001065e24f8000832312e4000418d885200020bec42d000105de215800082bf1424000414d89f600020a3c4e1000104de2108000824306bc000410589ca000205bc4af000101ae2558000802b005444d80990142216404b8099002a226c0728001024202dc3ed80ad01de13842cc89c7020a21fc3f587bd112a19cc3cd806b01b615840bd82c8824716640774121802a226c44480e5002300042558010820b167c10540ef803a006c00986a8816f005444d80ef002a226c44f80dd113e1054091879b024220b408282e3093e12ac4468889016e1a6a090c0990061041644f81230f3604dc04c80b5105a041421582db0c92144a082c18f03661ef40668121111204141a08842820b02640e3810501fa07cc4464123813202d425c806d024504de44f8099016a005444d847d00d601b408e812384ba06e4167882d0c0e052c3fc80fd0182210c19f822480d711f43cd848f0912222444684dd03a61eec23c841b00d602f413a86a8823b2164071c065113d037e0e9805081bb17fc42c4015802a17a205cc4b70001005604c8014816324644768692813302c444d898f017211f4058889b0f3603742f380b1113602b42ac85830af21f6c44a851503c20264388870b0d2216742958843075a0b940f482fb01aa222206ec0b90162226c00084870c5e223205cc0b1113602e444480dd12061f6a06ec0ad082a037406f86dd11de1b8c348888d086602c444d898f0f3603544fd84c910860b9449a84c505f60cdc3fc81e10bf2168444a40dd816218bc44d40b98162226c25880b10bd6226a058c89f0172145444a80ad0b2e038c3ed855f0142216442180dd0bca17f400080b10f360b2424488890e3a223206ec73b0d2213142fe87f900020d5415f80dd03a204ea071c0b90a2a038c44a40b98172028442c40b9815a02e444a855b0132242c39887110d22179444f85fd000204743fc8355033a051c44487bd091e036c3cd81b9059e0d1c3ed83d11059047605c88950ab602b404c87110d2207f442141138696247205cc0b901c61f6a085c2db0c39038e07780e30f3615dc25c806d133e227c032885905b60c4c298853881c7038c077c00101cb17f444f40e382520bcc07280e3077a12ac26d845681cb15dc444801910b20b6c16e40e3877a0644255804f09be117205cc0ad05e6157c04c890b0e62179423e80b90f3607d416484890002222444683bd0896137c13740b98b2e) (ReplayFast.packedGroup 6 0x21c45a83c70b4e13d42f080498dbe17ea005c559043e085400580df1169002e10f88cb0166230c17180230bb6220412482450436012400588ab00c2097c1c587cb066e044c42886870d1a0dcc34f89370a6e0cbc2fd871b00ea09ac0a982850b2218ea005c8cb0046219c05988c3043e0b8c440824b042e012421f8433027a08bc30a821309ea002c371869103fa2142005c5db0bc20424005421382ee06940c88212845f11f44c18177034a084e0da81470f3104f621f87a90416041c241813c83ff0074009801b075507de17283410d6507d60a38105061d07ce167800083df0ba41b9832e822319dc4118491091e004440c410d82220434320851d043226ac4af41cb865200ca0e0c2d5006506ae20c82368327157c092401f82ee007a0c4c1770a5e05541d6801f812e007a0bec351034a0e5a0a8c355006504e639f83550f6207f4019413589422282093c437086a0a72076c29f0269038e2af81f481430d0c38d80f502a1018605080e300c10286030867710ce0d5c12f406190ba22b433b88ab0bfa0d5c17b4045817e20ea01fc04506f20182019c87304ae00cc19b80a70bfa049a019c0a10ffa095c019848b065a1fcc247878f034a11f40bb8325036900ce40480330fde095c01f87ed065a04e435f87cf132217f44398122807f0284076803f065a1fcc1a881270b1a02cc40180330fde1ff40be8189065a1fcc1a880b31006095c09381930f9e158401987ef0baa0b2439889070356102441541ab865a1fcc1a880330fde24bc3ec4193865a1fcc1a880b31006049c2c6817d016a26440bb81d70671062607e810703e61ffa0bec0330fde095c2ea855b05921ccc2ce881302a9049e043882a81db0cb43f9835101421ff401987ef0f1e26341d481d103de07dc4018193018203a407687af0dc2070c0e581ab034a0e741cb82b506c6049c156894c824f095c3fe80330fde175419687f306a226341d481ef03ee200c2b081d1034a0e5c1ce82b5054e049c2f28481006a1ffa093c36303221cc439d89070cea094c1c98055029203f40c48317013e049c2e4817d03a60cf20d5c2570ac200cc3f785d50fea1d5c24581c109a617941d783b306761cc439987ff121623bc2ce88ff089a171c21b8529053a1614349839a83270cb449d87f280571894152820c804b0094015824e82eb17542af8193023717542af892c80d30bb446f4033806600fe12b85fd101100ce1d0803306fa0bfc1bf81ed045e0e72019c31d046201a449287250dc200cc01f819703a20e840ba83a1066e0d443f687f103fe156408d406980d21e3c18e823103a2095c12d87ff0ba610cc15e873303560cdc14d82130bca1a1c34787f104ee1a2c131852102710a6e14d81aa857b01a43c7831d046207440d588e104b60cdc109829b876a0e82117c31d07420d8c188838d071e20243f882f9076906ae1d083b1074205d61cb81ab072901a61d08069034a064415e839706fe0c4427f829a80d30e840c881a5063a08c412d843f045e05f403481b5029605240ba83010cf508be19b831d046207441d087f1045e0ed40ffc31d03fe095a117c3a1001a1f3c12b855f045d0ed61a887ec863b096c1d0825708fa123c245831c84630e841188363062220243f883b5071a0e3c17c826d0fd90be619b82570b9e096c1d082e50bfa0d5c3d7817d01b60be434388e1126e1ccc2f285590b7e16f42fb82b38b4e0acc0dc43b5874208c41d8c37d06fe202412b85fd05fe07b41ce423184b60ea43f683b1076a1ebc06d8230876b0d5c1d0423187521fb405683b1066e1fc417282f911c21ccc40482570bca156411887cf0ac2233c40143b18742060e190832303060e520d5c1ab03d90ea613683a084b71ff4050c8090142095a118c3a1070a095c4c8825b0bfa08c404c43a184ae26f43f9439b812e037a1c5c4ef09ea18940358177036d07de0fb899483d702d40f5432d84ae17fc404419b83360972192c14710550c76240878f057a1ffa156c2e90fe1095e33b8806827302cc40140bb8176041c21e407580ea01cc1748138817f1fa405f831d04ae08c42c08573055906be12f88aa813306bc04c839a84b30cfc0f38220835f06bc1cd42578fd2095c190825906490c7612b82db0fd10bd605988c2817f1fa405f803110cd056623f80db02b109562c0825484af02fc433425580da064417a414182a6053c140411780ca1f3205fc02311950136026806d017d019e0598862809b003442f8065116d0036033810b022e08c41c0800d04620e041948141009a0c0401d825504ae02cc22a425986220c7431041418e960e040a0424785ca0cb2026c2db009904e607a8246822f08c408b831d04b2027a033c06702710e2600287b4859f06cc0d4809e853706cc16741eb83d6037a0f9c19703e509f627f81b8841b01ac0bb81b4840b04dc14d81b881e3020c3c5810701461cc448380070f69020e1c583890f6217f41868351034a26341cb839d056a0a9c07080a30e621cec399820d0cea23bc2ce8205018203b407886fb0f8213c44e2848108660c143d787c707ee07442b0839312f2020a102c383031206440a240e186a226343d6827d0df60814076853e81070e243d887510f72175406080ed01c225c437d81c3138a1f1c1d98082871717fc3db438987120e2c03287b68717028c39d86910166)))) (q (q (ReplayFast.packedGroup 6 0x1ec3c5848f0f66028c39988ef0992030c3da85d10e62241c1b8873b0d221a7c17487ad05b614542ad83850f721d443e6809b05ae088c21a80a50f621cfc19c83950e0206140de81f4814b0ba406882110aca07f432881d1066e0cd413280ec80f71eb416d87b50cee1f2c00680e10f62028c39d869103fa21cc0b3815103560e7438082ab015203dc052807a812719dc3e580930916123c3c581f500a5024e3e687b50cee1f2c3e3855b0ba210fc07187b3012604ac027808d0f62066c172821082571f1c04982430cee1f2c06e87b105ca0cfc09240dd870a1cfc136893b012a081a049c1d103c209b43d840098a2a1ccc2ce84b511de1cc448587390a32244c43d82ef0432075421a865f07f20724004859504fe1c62046c15103960e041be812b0729013e33b8163014e037418a8019033e023406e81630066086c13981bb009d023604980b301ba0c5400c80a702c619dc094819f00661e644df8611003a004c00d85cf091e15842f28731011a13f40f48678833f219c2fe82c0812721cc0eb80dd062a00640538163033e1f5c077809302ad067e019819e81bb075c05381630cee03720cfc19f122104060808564841f0dcc1e241cf80aa073a106c29907fd081e0f189a482bf057c43985be839b03542a3804b03c20732069c3b301a6197a019c22f00650426084803282af055c01941fb852200ca0f4c313006502a6054803283c709e448241dd84f207720edc35f006506d6281803283571704019419f934e00ca0bfc367006505d613c86d082d70b0c019416790fe00ca0afc2c7006504ce1138032825b09e422a412b858a00ca088c279041d01e613c8078820709e417040f7851a00ca076c289006502960fd803281270b44019406786a600ca02ec05d129d01364858977056e08740768166808f02b425088e3059100a6414804d0fad009608887908003000401280290bfe20fa014c853004b0004174802707f61a6436386930049009e1b28232804b029c2ff8066800300040138029008e067410f855f034a009434c820106720ad41288055029204640f64025800200a40538351139207a44df40018002024c34987110d3a0092049c0010166207a012c82513922032000c025137a0002012c2e3004e04a42af85d5061a1a4c388869d07d60092000c067014e009c01481a5008e067404981770001024e01485d50abe087c05286990d8e152402586970e92009c0d2804709de05342fd81ed06c60de41bd8093073102960138029034a0b8c023819d043e175418683eb06320fec0bf836306f2024c1cc81ed059a05340994093808e118410f855f0baa0cdc1aa803303b6192c343868d121608042a4824d049e02940d5404f869a00ca012c21f0d26078438886910d3a19d401283d0808f029c02385ff0052009c027885f00a6020e0a387fa809f00a40bb802703220b8c027821f0abe175404180930d321ce416c85e508c612042e6885d0a2a26a2049c6c701661a4c43140838052009c2af805309921894082808309260b72023c0a7043e03dc28a869302ea1c4434e809b0052009c0238093020503de01480270166207c0c8817700ca0f9443181b500020d440af404782ee064431280f7041900a602384850bfa00a445b4103862a2062014c0b30bfa011c24588ad0bfa011c3018485004e157c2ea812b01fa040c02583a307921adc01486990d8e1a4c4624029843e157c2ea831912460ba417587110e16213433a859d03c6093c01486ce8207087c081412b8bfa011c301847d004e087c2af85d513ce040e2a487110d3a19d409488c510d21e1c0b5821f0a8e0784012c02500bd011e05980470e62242c34988c501c62132013c0b30436087c2af85d5004e040c33687310592011c244811b0d261c4434e819f062a21c440c812d05b204ac2a3419f8436009c008411b8022229a081c90b0d26087c483811b0da6026c42640478abe1efa013c5d5004e0aec10340278922087c2af85d50e621cec483890b054619d450388db1246102c08d8549008e041c081851d004e0a5c1e486b70d7a18341378025033d04b61b58a0700960f2435b82eb0c1a0c640ea812d049d009e01389b2845f16941aa82d502ae21fa10dc19b03e719dc3d441d786b600ca0cdc951006102e6188839480ef171c2208437086a066c110403181721eac032879703e6086c3c880770f2a0b9419b887f00661ea405987a503ce00c43c68561098a0494343868d08fa23d40bb81b5010a14543678263088200443cf408582ee025c0eb40318f5601943cb81f304361e4443f803301661e940f387a90f2a02b40fe86870d1a24dc47a80650f2e0b6c0bb8581024616f42c685a702aa075c01881b9010a1e4a03bc1f300ed086e1a88076842f0b9412c41f3828e1fda0b1c67d006504f62cc80ee826705dc0f9400b843e090c2ac800b0ac204cc05988c50bfa05dc09e886303ae058c109c1470c21058e2fe81770bc6014c10681b90f4a27fc27781070e421b8c34e8007109904f600585610166019446241338016087c10a80b30ac2156406f88b08227041c2418132810b13bc1b985fa801702142ac88cb0046219c005803305aa166c2b985be82130b541aa859b01520e52029c17702c5002e465885106e6002c411802310ce176c2ac821f042a0d4412f88ab0e861e6406f805100a6) (q (ReplayFast.packedGroup 6 0x13bc27f818b02020c8c41b4061803219dc002804713fe15844b38a0102ee021401a80530372244410287e1006213bc27f818b0b32021c19b832302021f4a023c559016600ac00fc55b0abe1f9200cc0050032007c00285590055007e0028559008e01fc2cc886f12b20074009801b064e0eac439801f055205dc12a87fb11b20f64018805500c201ac391406183ce0b8c06a82fb1256044a023c0050033156c437807e80130b24399859d11de14541d380d300120bc400c404386ee0202010c263088214aa002c677000a1d0c3cc814700a619dc0a380b31186021c1a880a510a20b940b381e7138e003419b83f50f0622040538031019a0bf4343868f0d1a1a7c29e827711ea00f400888ab0086034c26380a100420dcc1ba8377107605cc0ca80be8087051c0b386770166230c0f382e505fa1a3447a803d0d0e0fd43c1888108fa01dc11682630a2a021201ec5170b1e14a2016c0cf098d009624782c901aa05ea002c0610086029c2e7802d07ea051c09b8087138e02cc0b38337001a00f4018802502ea04d4343868d11c2242c49b82010e6601742f282c908fa122411681b702360bfc1c7839109de00142dd85a703420ac405885fb0a2a0c843af8377050d0096053803101660d4419b81670b9e207c40680250bca1cc449b804706c60e341c782b30b750206197871b04ce0502023c0a70b9e179439d86750546077c02380a90642085412682b50b760ac404c404792ba032c15a89e8807b051c029402d80c2010c00e8013003600b405981670bf2184419b835103be26fc42b82e5024a014c0f2402d802600740308243008e00b41a880b3009e0444182402d834a189416e81f5020a004c00e801b075619dc42b80fb01b6020c0ce86db028a052c27e80fd0232020401683370079011e31282dd03ea0414264801b0026007403080a70b9e00c40f280f9019e1794399893b10ae15bc02380b313b10186021806106a217e404381050c4a004c00d891105b60ce418381a501f10186021806100fe1f42054c75b1022173c40585e506e60ba4398869f03de09ac050406180c2051c0598043138e0034043833702ce01fc3ea864d05ca02a423e81248153051c11681a50062011c00887de80ff0b6c091406192220b6c021812280af0cdc1ab805711e5010e05385cf0b3221cc437801d0026006c03f803103ca02a405b88d900862444035895303ce0b8c030406b85b6021419c4043814e173c03f80310b32004c00e801b03ca02a405b88d910de1794021839f10e6165c2c681df0692018442b806b12b2060401a87fa80d70074009862500d6039a030c06106b102de2cc8013003a006c1d5886f10e6165c2c682a9122204440ef826d0692254c030812481531664009801d003601fc0f2886f10e6163405581d103ce09b442b407f8b320074009801b064e0eac43788730b1a02a44ac807f08fa12043fd86db003e05dc12a83d711b21454488805511aa077c10f83ee80ff06942cc8013003a006c1d580a7016e215c0be8351068e0e7446c85b10b660a9c16d89bf122208f4071807e816f166400e801300360c9c1d5886f10e616340f380ab02ee025c0c883d48153189405b823a80c308440304083899207d416e808301521e62055c5d113dd02a62498856814b19dc41140938046219a045c6770fd100e601c835101161f5a01cc9bd06a21f5a016c1ed06dd00a60f380a700ca19dc04980db069600b423e848b090205dc42f80a50fae00a42c0806d00720b8c1ef855b0a2a0eb411040a580ca00b4240885f01b6122c0bb847d02ba079c2b081790d0e1a3410088f50312163405286cf0a2a11041318388814b025c0e985bf07ba0ad40e7402d81b600b405188e302f100b603280db015a1f5c03681790d1e238413b87330bca156c44e803903220abc016885e814702b41154093814e17f40494039894e01b42c081d3040600e2049c00d020a0482033c067001901861a2806080f701b42c0828b025901861a580610019015e066800c802f00140f0813a801b1ed405987c70cee1f2c051873b0d22005c1c28139001a1f04187841d13a100e605a806d03d6015c18f40198b220a72006c00d00321ec408b873e80330b9c00687b50cee1f2c00b8151052a028a00bc1170f6d003604980190f6e1ed43e680a5001a1ecc01c87b1002e1f1c33b87cb01e21f0c2e787b901461cc439d8733120e19d4003809b01fa085403d856103be02a43c581d9073a0ad41298055094e0522054c1df0ac2123c1b880ff00ba25b4149407b802e1f1c3d6807b016a0b6c1308339072a02ac0c281bd010900e61748373012619dc3e587b90ea20cfc05187310e76241c34f8691013607bc07a891f018e032413384f30389003600c87b7014a1ed401c800d0f6102960b381c110e6055c187403980321edc04a8093087e02cc183804f0cf2037405e80388127024c00c87b6801b0cfc17286770f9610fc051873b0d220474239800d0f59024e05986770f961f1c2ad83850ba21ed404987ad05b601ec3c580a50152030c3d8873f0bf20e54106830e81870b9410881d103ce04240e540a58f6a1f1c1c286770f96028c39d8691014a059c0fe87b10e7e17e4054c599061d029633b87cb01461ccc2ce873b0d221f1c3da80a50b1a21cc2fb815503fa074418287b0814b19dc3e587c70126) (ReplayFast.packedGroup 6 0x1f40ac86870d1e22d4483853d0006002c0f9848d026200a449480eb00e600fa005c58105b6029c4ad806d0216009c428812d042a00ec4414007814e008c1348065000e19dc0d740078002008400d80a7004609a40328007005a00ac0528011000a02542ae81f3091a1c141d783b3002214540528851001613141728a050d0e163c097812704c5008633b8007061a029c01182690486001410f8054800f029433b8045014e008c134808b05b600440f3802d005600040328005010a00d428a81f31156082c010848d0d0e1a3c346827711ea05bc47f869f120e0294171801103ce02b4053885100160dcc003833101e601a407a837102c100c626980db0aba0f442a386870d1e1a34025890704ee080447a80d9009900be030805f060d0086052804504161bba00fc28302ca0cca00dc6771075004e33b80310f510036033800c802319dc461800f8042029a006c17f001a01c40b580b8800b0014053400b90a20cfc0524005812e00140328351006602cc00586f90be6259419b80010cee004c008800e8017000400584230cee0202008c05b003608ec25980e4801700142f98033016600141a8806502a20cdc04b80010cee007c04180370016003e39789bf1222184442b879905ca010a005c097000a05440328033003e020c01b85bf0722068404f80b306a2000433b8049001e0da4017807513620eb402883dd08fa129c2fe88c31156214405287e9107607cc382800b002101461e9806f022a046403b8144805f0eec207802f07b101260e9800e806f016c11f845714120f640ff840f006e01d2019c5f500090076182893b03c600ec03c400f8bfa22ac45a885103ee0292002c097003a001400780330036108c2cc86f9003e17e404181a108060f640378095047a0142019c01d000a025c00d84230b32007c02485b4803b08e433b80970002007421185990066007c02980830b6a012413a83d507b201441508a09042a0c2c2fe805591861fa4428883b00220292024c5a7011e000433b83c703a60122002c08f012e000433b8093000a015400984230b32007c2da85a700a20f1c024c0490622060a024c5fd115622d4428883b0bb213d42f083730091015602a84230025015604b80010cee004c2cc83bb010616fc2da82d303e202540df83d4800b08e433b808f012e00040e980130846166402e83bb0b6a0f641ea8833010616fc0d0805500c611f40e080df047a09b42fe80bf04360014052805903320d2c0b440938cee0084395408f800217f401a4089814a0d4401a407d85c601f417e4087814a0d44375408580d60e72041c0b50cb902062fe879880bb019402e85f880ff05740de407982ba03e203bc15d01f501d60ae8078801b068c006407183620032035c1ad001901961ab800c80c30d3c006405f81d2003202ec4eb0019014e2fc84030036004c00e8326809b078402f4047868601d2021c1e1027d00a62698028807319dc44240358cee097a018c677036900b633b8782805719dc440402585ca02b433b825f066e000444087830f5203340cc80250d0e1a3c346869f023e000c10088f50166230c2ae851512f228142c8805d009a08d426680a700860a02014c0cf033205c2013c46100da256c29c836d034e12ea012c0cd013900862fe800080230cfc008401f885e0b7a00cc7a9091a0ae2008c9190e82026a004c9790539001606780cd103100060538005027a00440538005000203bc09b8009012e16fa004c0a7000a03bc1608009062a019400f8031009e04dc00080190042068404b85b480430b3c0c6810280330b2c0c88018803f17e41ae800d019e001441f804f026e000404b85b50b7e068400c8197003e040c04780af04f9007e002885f014e19dc049848f026e000400f81b9040a13bc13d8829004e0ba434d401f814e173c0c7830904f620a4083802705d2252a00cc137011208b2004c0050656001405380ef026e0b040598019000219dc0498065101e002423e848f045a06dc01881870052025c0af4009800a02cc0538065101e0b042fc833701de04dc33b80930032000400487d7016a04cc2df801f03ce00a415a836100620354114868f0d1a09dc29b8021128e217c0e98197029a11d2010c3ad0a4601c42074009800a02cc0538065101e0b042fc8337003219dc049856101460784015817b024a00940a1400181660044010804f02ee029c33b80050126173c00c831500ca21543b2894101de0b0412085f90b020e1c39f803903ba00240188191045a06dc0d481b309fe0afc4148001004e0ba42d386bb129900262ad848f059202ac39887330b1e23bc0168008804305dc053800501de0b042cc85f904820cdc2ac858100220082015c0a70032019400f880e8043029c00c85150cee024c1958065107e203c3eb82e5003e07840128193044a1a1c34688f50041009608281da803f029c2e7802903ce0094018401980ca218a002c677000a156400c8743003e0b6c2df81370f31007e33b80190e8600142ac87e9003e02cc0bb802b010a00d42df88ab0f3222d40f68147010e014c0dc8205066e0d4401884ef0316280408083231075007e33b855d05e900660028019008e02cc00f4047816600640028047028e084c2b08910808f006433b8005008e27fc030886f0bf20cdc1a88177010a00d4029881f0372184410288b10062))) (q (ReplayFast.packedGroup 4 0xce41ca81850706024403f4009807219dc4174005801219dc016802b014e008c134800706a200140d7809510a2006c09482f3010e087c053837305d20d0c2eb80110a2a002c37e89070d3e242c03482d706360cc44518433029e0f244d6810e8017029c008812905e6021c2ae85d70a2a077c0fc84b5007a164405086a312761c34331888b03860e92004c007014e008c0178268800f00044fc867700120294003834b0022079c016802b014e008c13488ab000a214400580250042006c008855d0a2a22ac0f3896b004e091c06080d7002a16442c7801f0a561bf40978263051e010445a401f875a26e200ac0c501ae0b94053834b0022079c47286fd0e0e1a7c0978683003e23ec43a8267002a0ddc11b40278022157428a81e70d1a23d429583ad02b6115a010c0a7041e0042005c0a5014e008c1348009035e21441728011000a14544558001000e0d2c016802b008a0dcc00581f3019a015c0cc86f10d0e1a3c34f8263000607bc023833104d605c40a984d501760972005c0a7004609a404582db00f5002633b80a5000e00b401580a7004609a4000800500162144008855d0a2a036c0f380a7048e085c343868d075e0ecc0978263099623d421b80088017004400080a5000e029c0118269000a134c06d834b03ce00ac045804505c6) (q (ReplayFast.packedGroup 3 0x600080a70bfa19dc0008007014e09c41348005002222040058129091a002426980cf02ce00cc02785d70aba029402c81cd0e0a15bc1d9870b0c8e00644288017068207dc3478303000626140864009800a09c413481510011002e0008007014e09c4134800500221ea400980a50016023441d8167006200ca005c00500260294056800700b21ea4053827104d20544008806b001a05b441d81c102ce00cc1cc84c90a2a15741b186c9038e1a542b7859d0889001e0458677000a21cc2b981fa800b000405385fd000a029c0118269000e0bcc1a880890012002c121801c8017008c1348351001219dc04580bf05b6) (ReplayFast.packedGroup 0 0x16619dc053800f041200040028151035d))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1.H3 := by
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
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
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
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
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
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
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
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z662 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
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
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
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
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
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
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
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
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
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
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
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
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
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
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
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
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3332 := (m.bitC 1 2 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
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
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h28 h58 h64 h92 h100 h120 h125 h126
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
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
  have good : Claims4 f s2305139 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4010,(R u1 Z3 1),(R u1 Z3 1)⟩,Z905,(R u101 Z1934 101),(R u64 Z3274 64)⟩,⟨⟨(R u7 Z304 7),Z4097,(R u7 Z304 7),(R u7 Z304 7)⟩,Z1098,Z2226,Z3531⟩,⟨Z497,Z1331,Z2435,Z3778⟩,⟨(R u7 Z725 7),(R (R Z1603 u93 93) u127 127),(R u120 (R u100 Z2692 100) 120),Z3930⟩⟩,⟨⟨⟨Z35,Z4029,Z35,Z35⟩,Z928,(R u100 Z2048 100),Z3333⟩,⟨⟨Z334,(R Z4131 u127 127),Z334,Z334⟩,Z1151,Z2255,Z3591⟩,⟨Z538,(R (R (R Z1389 u89 89) u92 92) u123 123),Z2544,Z3825⟩,⟨Z785,(R u37 (R u1 Z1666 1) 37),(R u126 Z2797 126),Z3952⟩⟩,⟨⟨⟨Z87,(R Z4052 u93 93),Z87,Z87⟩,Z969,Z2119,Z3427⟩,⟨⟨Z440,Z4153,Z440,Z440⟩,Z1199,(R u37 Z2278 37),Z3663⟩,⟨(R Z593 u92 92),Z1506,Z2607,Z3875⟩,⟨Z808,Z1755,(R u57 Z2920 57),Z3971⟩⟩,⟨⟨⟨(R Z164 u36 36),Z4072,(R Z164 u36 36),(R Z164 u36 36)⟩,(R Z1021 u92 92),Z2170,Z3477⟩,⟨Z469,Z1229,(R u126 Z2369 126),Z3722⟩,⟨Z654,(R Z1547 u93 93),Z2662,Z3906⟩,⟨Z879,(R u37 Z1873 37),(R u57 Z3015 57),Z3991⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4016 u127 127),(R u1 Z15 1),(R u1 Z15 1)⟩,Z910,(R u101 Z1939 101),(R u64 (R (R Z3290 u56 56) u62 62) 64)⟩,⟨⟨(R u7 Z316 7),Z4114,(R u7 Z316 7),(R u7 Z316 7)⟩,Z1124,Z2233,Z3564⟩,⟨Z509,(R (R (R Z1338 u89 89) u92 92) u122 122),Z2465,Z3784⟩,⟨(R u71 Z748 71),(R u64 Z1626 64),(R u37 Z2716 37),(R Z3938 u127 127)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4035,(R u1 Z39 1),(R u1 Z39 1)⟩,Z940,Z2052,Z3341⟩,⟨⟨(R u71 Z362 71),Z4135,(R u71 Z362 71),(R u71 Z362 71)⟩,(R u71 Z1165 71),Z2259,Z3613⟩,⟨Z546,Z1450,(R Z2563 u58 58),Z3837⟩,⟨Z791,(R u101 (R u65 Z1692 65) 101),Z2821,Z3957⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4057 u93 93),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z977,Z2132,Z3434⟩,⟨⟨Z450,(R Z4161 u127 127),Z450,Z450⟩,Z1213,Z2329,Z3670⟩,⟨(R Z597 u92 92),Z1514,Z2619,Z3883⟩,⟨Z833,(R Z1787 u36 36),(R u57 Z2927 57),Z3975⟩⟩,⟨⟨⟨(R u100 Z185 100),(R Z4078 u127 127),(R u100 Z185 100),(R u100 Z185 100)⟩,Z1028,Z2183,Z3503⟩,⟨Z478,(R u57 Z1248 57),(R u126 Z2374 126),Z3732⟩,⟨Z673,Z1560,(R u120 Z2678 120),Z3912⟩,⟨Z883,(R u37 Z1880 37),(R (R (R (R Z3100 u92 92) u122 122) u123 123) u128 128),Z3996⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4020,(R u65 Z22 65),(R u65 Z22 65)⟩,Z915,Z1958,Z3321⟩,⟨⟨(R u71 Z321 71),Z4118,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1128,Z2242,Z3570⟩,⟨Z519,Z1358,(R Z2486 u128 128),Z3792⟩,⟨Z759,Z1646,Z2772,Z3942⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4041,(R u65 Z63 65),(R u65 Z63 65)⟩,Z948,(R u120 Z2057 120),Z3384⟩,⟨⟨(R u71 Z369 71),Z4141,(R u71 Z369 71),(R u71 Z369 71)⟩,(R u71 Z1174 71),(R u100 Z2263 100),Z3620⟩,⟨(R Z569 u28 28),(R Z1470 u61 61),Z2586,Z3858⟩,⟨Z798,Z1730,(R u120 Z2889 120),Z3962⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4062 u93 93),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R Z995 u28 28),(R Z2142 u58 58),Z3445⟩,⟨Z454,(R u120 Z1221 120),Z2340,Z3708⟩,⟨Z605,(R u126 Z1539 126),(R Z2643 u113 113),Z3897⟩,⟨Z864,(R u100 Z1847 100),(R u57 Z3001 57),Z3981⟩⟩,⟨⟨⟨Z247,Z4085,Z247,Z247⟩,(R Z1049 u5 5),Z2194,Z3510⟩,⟨Z482,(R u57 Z1254 57),Z2383,Z3753⟩,⟨Z678,Z1565,(R u100 Z2683 100),Z3919⟩,⟨Z894,(R u101 Z1890 101),(R u126 (R u125 Z3192 125) 126),(R Z4001 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4025,(R u65 Z31 65),(R u65 Z31 65)⟩,Z921,(R u101 (R u71 Z1988 71) 101),Z3328⟩,⟨⟨(R u71 Z330 71),Z4123,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u7 Z1139 7),(R u100 Z2251 100),Z3577⟩,⟨Z526,(R Z1365 u28 28),(R u57 Z2497 57),Z3816⟩,⟨Z771,(R Z1656 u128 128),(R u126 (R u120 Z2793 120) 126),Z3947⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4045,(R u65 Z68 65),(R u65 Z68 65)⟩,Z958,(R u57 Z2076 57),Z3390⟩,⟨⟨(R u1 Z398 1),Z4147,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1184,(R u100 Z2267 100),Z3645⟩,⟨Z576,Z1501,(R (R Z2592 u113 113) u122 122),Z3862⟩,⟨Z803,(R u100 Z1750 100),(R u120 Z2908 120),Z3966⟩⟩,⟨⟨⟨Z153,Z4068,Z153,Z153⟩,(R Z1017 u92 92),(R Z2165 u105 105),Z3452⟩,⟨Z458,Z1225,(R Z2350 u62 62),Z3715⟩,⟨(R Z625 u5 5),Z1543,Z2647,Z3902⟩,⟨Z873,(R u100 Z1867 100),(R u57 Z3011 57),Z3986⟩⟩,⟨⟨⟨(R Z294 u69 69),Z4090,(R Z294 u69 69),(R Z294 u69 69)⟩,Z1076,(R (R Z2220 u105 105) u123 123),Z3522⟩,⟨Z488,(R (R Z1311 u28 28) u58 58),Z2404,Z3759⟩,⟨Z704,Z1571,(R u100 Z2687 100),Z3925⟩,⟨Z901,(R u37 Z1911 37),(R (R u126 (R Z3210 u122 122) 126) u128 128),Z4006⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4011,(R u1 Z5 1),(R u1 Z5 1)⟩,Z906,(R u101 Z1936 101),(R u64 Z3283 64)⟩,⟨⟨(R u7 Z305 7),Z4098,(R u7 Z305 7),(R u7 Z305 7)⟩,Z1101,Z2227,Z3534⟩,⟨Z499,(R (R Z1335 u89 89) u92 92),(R u64 Z2438 64),Z3780⟩,⟨(R u71 Z736 71),(R (R Z1605 u93 93) u127 127),(R u100 Z2693 100),Z3933⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4031,(R u1 Z36 1),(R u1 Z36 1)⟩,Z932,(R u120 (R u100 Z2049 100) 120),Z3335⟩,⟨⟨(R u7 Z339 7),Z4132,(R u7 Z339 7),(R u7 Z339 7)⟩,(R u71 Z1158 71),Z2256,Z3593⟩,⟨Z540,(R (R (R Z1390 u89 89) u92 92) u123 123),Z2553,Z3830⟩,⟨Z787,(R u37 (R u1 Z1672 1) 37),Z2798,Z3953⟩⟩,⟨⟨⟨Z88,(R Z4054 u93 93),Z88,Z88⟩,Z970,Z2122,Z3430⟩,⟨⟨Z444,Z4155,Z444,Z444⟩,Z1209,(R u37 Z2285 37),Z3665⟩,⟨Z594,Z1508,Z2615,Z3880⟩,⟨Z811,Z1758,(R u57 Z2921 57),Z3972⟩⟩,⟨⟨⟨(R u100 Z182 100),Z4073,(R u100 Z182 100),(R u100 Z182 100)⟩,(R Z1022 u92 92),Z2174,Z3483⟩,⟨Z470,(R u57 Z1239 57),Z2370,Z3724⟩,⟨Z656,Z1553,(R u120 Z2674 120),(R Z3908 u93 93)⟩,⟨Z880,(R u37 Z1875 37),Z3052,Z3992⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4017,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z911,(R u101 Z1940 101),Z3318⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z4115,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1125,Z2235,Z3566⟩,⟨Z512,(R (R Z1339 u89 89) u122 122),Z2470,Z3786⟩,⟨(R u71 Z749 71),(R Z1627 u28 28),(R Z2722 u61 61),Z3939⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4037,(R u1 Z43 1),(R u1 Z43 1)⟩,Z944,(R u120 (R u100 Z2054 100) 120),Z3351⟩,⟨⟨(R u71 Z365 71),Z4137,(R u71 Z365 71),(R u71 Z365 71)⟩,(R u71 Z1169 71),(R u100 Z2260 100),Z3614⟩,⟨Z550,Z1455,(R Z2565 u58 58),Z3839⟩,⟨Z794,(R u101 (R u65 Z1698 65) 101),(R Z2829 u56 56),(R Z3959 u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4058 u93 93),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z980,(R Z2138 u58 58),Z3437⟩,⟨⟨Z451,(R Z4166 u127 127),Z451,Z451⟩,(R u120 Z1215 120),Z2330,Z3699⟩,⟨(R Z598 u92 92),Z1517,Z2639,Z3887⟩,⟨(R u65 Z840 65),(R Z1788 u36 36),(R u57 Z2928 57),Z3977⟩⟩,⟨⟨⟨(R u100 Z186 100),Z4082,(R u100 Z186 100),(R u100 Z186 100)⟩,Z1032,Z2188,Z3505⟩,⟨Z479,(R u57 Z1250 57),(R u126 Z2375 126),Z3733⟩,⟨Z674,Z1562,(R u120 (R u100 Z2679 100) 120),Z3913⟩,⟨Z884,(R u37 Z1885 37),(R (R (R (R Z3101 u92 92) u122 122) u123 123) u128 128),(R Z3998 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4021,(R u65 Z23 65),(R u65 Z23 65)⟩,Z916,(R u37 (R u7 Z1971 7) 37),Z3322⟩,⟨⟨(R u71 Z322 71),Z4119,(R u71 Z322 71),(R u71 Z322 71)⟩,Z1129,(R Z2245 u36 36),Z3572⟩,⟨Z522,Z1361,(R Z2487 u128 128),Z3801⟩,⟨Z761,(R Z1653 u92 92),(R (R Z2774 u56 56) u62 62),Z3943⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4042,(R u65 Z64 65),(R u65 Z64 65)⟩,Z950,(R u57 Z2067 57),Z3385⟩,⟨⟨(R u71 Z370 71),Z4142,(R u71 Z370 71),(R u71 Z370 71)⟩,(R u71 Z1175 71),(R u100 Z2264 100),Z3632⟩,⟨(R Z570 u28 28),(R Z1472 u61 61),(R (R Z2588 u113 113) u122 122),Z3859⟩,⟨Z800,Z1732,(R u120 Z2898 120),Z3963⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4064 u93 93) u127 127),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R Z996 u28 28),(R Z2143 u58 58),Z3446⟩,⟨Z455,Z1222,Z2342,Z3710⟩,⟨Z609,Z1540,(R (R Z2644 u113 113) u123 123),Z3898⟩,⟨Z865,(R u100 Z1859 100),(R u57 Z3002 57),Z3982⟩⟩,⟨⟨⟨Z261,Z4086,Z261,Z261⟩,Z1050,Z2214,Z3512⟩,⟨Z483,Z1288,Z2385,Z3754⟩,⟨Z695,Z1566,(R u120 Z2684 120),Z3920⟩,⟨Z895,(R (R (R u101 (R Z1904 u69 69) 101) u109 109) u117 117),(R u126 (R u125 Z3193 125) 126),Z4002⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4026,(R u65 Z32 65),(R u65 Z32 65)⟩,Z922,(R u101 (R u71 Z1997 71) 101),Z3330⟩,⟨⟨(R u71 Z331 71),Z4126,(R u71 Z331 71),(R u71 Z331 71)⟩,(R u7 Z1146 7),Z2252,Z3578⟩,⟨Z529,Z1367,(R u57 Z2499 57),Z3820⟩,⟨Z772,(R (R Z1657 u92 92) u128 128),(R u126 (R u120 Z2794 120) 126),Z3949⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4047,(R u65 Z69 65),(R u65 Z69 65)⟩,Z961,(R u57 Z2080 57),Z3422⟩,⟨⟨(R u1 Z402 1),Z4148,(R u1 Z402 1),(R u1 Z402 1)⟩,Z1193,Z2268,Z3647⟩,⟨Z577,Z1502,Z2594,Z3864⟩,⟨Z804,(R u100 Z1751 100),(R (R u120 Z2909 120) u128 128),Z3967⟩⟩,⟨⟨⟨Z155,Z4069,Z155,Z155⟩,(R Z1018 u92 92),(R (R Z2166 u105 105) u122 122),Z3454⟩,⟨Z459,(R u120 Z1226 120),Z2366,Z3716⟩,⟨(R (R (R Z649 u69 69) u93 93) u109 109),(R u126 Z1544 126),Z2649,Z3903⟩,⟨Z875,(R u100 Z1868 100),(R u57 Z3012 57),Z3988⟩⟩,⟨⟨⟨(R Z295 u69 69),Z4091,(R Z295 u69 69),(R Z295 u69 69)⟩,Z1079,(R (R Z2222 u105 105) u123 123),Z3527⟩,⟨Z491,(R (R Z1312 u28 28) u58 58),Z2415,Z3763⟩,⟨Z705,Z1572,(R u100 Z2689 100),Z3926⟩,⟨Z902,(R u37 Z1913 37),(R Z3237 u61 61),Z4007⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4012,(R u1 Z6 1),(R u1 Z6 1)⟩,Z907,(R u101 Z1937 101),(R u64 (R (R Z3286 u56 56) u62 62) 64)⟩,⟨⟨(R u7 Z306 7),(R Z4101 u127 127),(R u7 Z306 7),(R u7 Z306 7)⟩,Z1102,Z2229,Z3536⟩,⟨Z500,(R (R (R Z1336 u89 89) u92 92) u122 122),(R u64 Z2451 64),Z3782⟩,⟨(R u71 Z739 71),Z1606,(R u37 Z2703 37),Z3934⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4033 u127 127),(R u1 Z37 1),(R u1 Z37 1)⟩,Z935,(R u100 Z2050 100),Z3337⟩,⟨⟨(R u7 Z340 7),Z4133,(R u7 Z340 7),(R u7 Z340 7)⟩,(R u71 Z1161 71),(R u100 Z2257 100),Z3594⟩,⟨Z541,(R (R (R Z1391 u89 89) u92 92) u123 123),Z2560,Z3833⟩,⟨Z788,(R u37 (R u1 Z1677 1) 37),(R u126 Z2799 126),Z3954⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4055 u93 93),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z974,Z2126,Z3432⟩,⟨⟨Z446,(R Z4157 u127 127),Z446,Z446⟩,Z1210,(R u37 Z2294 37),Z3666⟩,⟨(R Z595 u92 92),Z1511,Z2616,Z3881⟩,⟨(R u1 Z823 1),Z1763,(R u57 Z2922 57),Z3973⟩⟩,⟨⟨⟨(R u100 Z183 100),Z4074,(R u100 Z183 100),(R u100 Z183 100)⟩,Z1023,Z2177,Z3500⟩,⟨Z472,(R u57 Z1242 57),(R u126 Z2371 126),Z3725⟩,⟨Z657,Z1554,Z2675,Z3909⟩,⟨Z881,(R u37 Z1876 37),(R (R Z3076 u28 28) u58 58),Z3993⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4018 u93 93),(R u65 Z19 65),(R u65 Z19 65)⟩,Z912,(R u101 Z1941 101),Z3319⟩,⟨⟨(R u71 Z319 71),Z4116,(R u71 Z319 71),(R u71 Z319 71)⟩,Z1126,Z2236,Z3568⟩,⟨Z514,Z1341,(R Z2482 u128 128),Z3787⟩,⟨(R u71 Z751 71),Z1634,Z2753,Z3940⟩⟩,⟨⟨⟨Z61,Z4039,Z61,Z61⟩,Z945,(R u100 Z2055 100),Z3353⟩,⟨⟨(R u71 Z366 71),(R Z4139 u127 127),(R u71 Z366 71),(R u71 Z366 71)⟩,(R u71 Z1171 71),Z2261,Z3615⟩,⟨Z555,Z1461,(R Z2566 u58 58),Z3841⟩,⟨Z796,Z1712,(R u120 Z2839 120),Z3960⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4059 u93 93),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R Z992 u28 28),(R Z2140 u58 58),Z3439⟩,⟨Z452,(R u120 Z1217 120),Z2333,Z3701⟩,⟨Z599,Z1537,(R (R Z2641 u113 113) u123 123),Z3888⟩,⟨(R u65 Z843 65),(R u100 Z1799 100),(R (R (R u57 Z2929 57) u58 58) u61 61),(R Z3979 u127 127)⟩⟩,⟨⟨⟨(R u100 Z187 100),Z4083,(R u100 Z187 100),(R u100 Z187 100)⟩,(R Z1044 u5 5),Z2191,Z3508⟩,⟨Z480,(R u57 Z1251 57),(R Z2377 u109 109),Z3739⟩,⟨Z675,Z1563,(R u120 Z2680 120),Z3914⟩,⟨Z891,(R u37 (R Z1888 u5 5) 37),(R (R (R Z3102 u92 92) u122 122) u123 123),Z3999⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4023,(R u65 Z25 65),(R u65 Z25 65)⟩,Z917,(R u37 (R u7 Z1973 7) 37),Z3324⟩,⟨⟨(R u71 Z327 71),Z4120,(R u71 Z327 71),(R u71 Z327 71)⟩,(R u7 Z1135 7),(R Z2248 u36 36),Z3574⟩,⟨Z523,(R Z1363 u28 28),(R u57 Z2490 57),Z3803⟩,⟨Z769,(R (R Z1654 u92 92) u128 128),(R (R Z2777 u56 56) u62 62),(R Z3944 u93 93)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4043,(R u65 Z65 65),(R u65 Z65 65)⟩,Z952,(R u57 Z2070 57),Z3386⟩,⟨⟨Z386,Z4144,Z386,Z386⟩,Z1182,Z2265,Z3641⟩,⟨(R Z572 u28 28),(R Z1473 u61 61),(R (R Z2589 u113 113) u122 122),Z3860⟩,⟨Z801,(R Z1735 u36 36),(R (R u120 Z2906 120) u128 128),(R Z3964 u93 93)⟩⟩,⟨⟨⟨Z141,Z4065,Z141,Z141⟩,Z997,Z2161,Z3449⟩,⟨Z456,(R u120 Z1223 120),Z2344,Z3712⟩,⟨(R Z620 u5 5),(R u126 Z1541 126),(R Z2645 u123 123),Z3900⟩,⟨Z868,(R u100 Z1865 100),(R u57 Z3003 57),(R Z3983 u93 93)⟩⟩,⟨⟨⟨Z264,Z4088,Z264,Z264⟩,(R (R (R Z1073 u69 69) u93 93) u117 117),(R (R Z2217 u105 105) u123 123),Z3515⟩,⟨Z486,(R Z1309 u28 28),Z2388,Z3756⟩,⟨Z697,Z1568,(R u120 (R u100 Z2685 100) 120),Z3922⟩,⟨Z897,Z1905,(R u126 (R u125 Z3194 125) 126),Z4003⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4027,(R u65 Z33 65),(R u65 Z33 65)⟩,Z924,(R u101 (R u71 Z1999 71) 101),Z3331⟩,⟨⟨(R u71 Z332 71),Z4127,(R u71 Z332 71),(R u71 Z332 71)⟩,(R u7 Z1148 7),Z2253,Z3579⟩,⟨Z531,Z1384,(R u57 Z2503 57),Z3823⟩,⟨Z775,(R (R Z1658 u92 92) u128 128),(R u120 Z2795 120),Z3950⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4049 u127 127),(R u65 Z70 65),(R u65 Z70 65)⟩,Z964,Z2086,Z3424⟩,⟨⟨(R u65 Z415 65),Z4150,(R u65 Z415 65),(R u65 Z415 65)⟩,Z1194,(R u100 Z2269 100),Z3651⟩,⟨Z585,Z1503,Z2598,Z3866⟩,⟨Z805,(R u100 Z1752 100),(R (R u120 Z2910 120) u128 128),Z3969⟩⟩,⟨⟨⟨Z158,Z4070,Z158,Z158⟩,Z1019,(R (R Z2167 u105 105) u122 122),Z3455⟩,⟨Z460,(R u120 Z1227 120),(R u126 Z2367 126),Z3718⟩,⟨Z652,(R u126 Z1545 126),Z2651,Z3904⟩,⟨Z876,(R u100 Z1869 100),(R u57 Z3013 57),Z3989⟩⟩,⟨⟨⟨(R Z297 u69 69),Z4092,(R Z297 u69 69),(R Z297 u69 69)⟩,Z1085,Z2223,Z3528⟩,⟨Z493,(R Z1313 u58 58),(R (R Z2432 u109 109) u127 127),Z3775⟩,⟨(R u7 Z716 7),Z1584,(R u120 (R u100 Z2690 100) 120),Z3927⟩,⟨Z903,(R u101 Z1932 101),(R u64 Z3270 64),Z4008⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4014,(R u1 Z7 1),(R u1 Z7 1)⟩,Z908,(R u101 Z1938 101),(R u64 (R (R Z3288 u56 56) u62 62) 64)⟩,⟨⟨(R u7 Z315 7),(R Z4102 u127 127),(R u7 Z315 7),(R u7 Z315 7)⟩,Z1113,Z2230,Z3563⟩,⟨Z503,(R (R (R Z1337 u89 89) u92 92) u122 122),Z2457,Z3783⟩,⟨(R u71 Z740 71),(R u64 Z1616 64),(R u37 Z2710 37),(R Z3937 u127 127)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4034 u93 93),(R u1 Z38 1),(R u1 Z38 1)⟩,Z938,(R u120 Z2051 120),Z3339⟩,⟨⟨(R u7 Z341 7),Z4134,(R u7 Z341 7),(R u7 Z341 7)⟩,(R u71 Z1163 71),(R u100 Z2258 100),Z3595⟩,⟨Z545,(R (R Z1392 u92 92) u123 123),(R Z2562 u58 58),Z3835⟩,⟨Z790,(R u37 (R u1 Z1678 1) 37),Z2806,Z3955⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4056 u93 93),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z976,Z2128,Z3433⟩,⟨⟨Z447,Z4159,Z447,Z447⟩,(R u120 Z1212 120),(R Z2299 u61 61),Z3668⟩,⟨(R Z596 u92 92),Z1512,Z2618,Z3882⟩,⟨(R u1 Z827 1),Z1765,(R u57 Z2926 57),Z3974⟩⟩,⟨⟨⟨Z184,Z4076,Z184,Z184⟩,Z1025,Z2179,Z3501⟩,⟨Z476,(R u57 Z1245 57),(R u126 Z2372 126),Z3727⟩,⟨Z662,Z1557,(R u100 Z2676 100),Z3910⟩,⟨Z882,(R u37 Z1879 37),(R (R (R Z3099 u122 122) u123 123) u128 128),Z3994⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4019,(R u65 Z21 65),(R u65 Z21 65)⟩,Z913,Z1957,Z3320⟩,⟨⟨(R u71 Z320 71),Z4117,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1127,Z2239,Z3569⟩,⟨Z515,Z1355,(R Z2485 u128 128),Z3789⟩,⟨Z758,Z1635,Z2760,Z3941⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4040,(R u65 Z62 65),(R u65 Z62 65)⟩,Z947,(R u120 (R u100 Z2056 100) 120),Z3382⟩,⟨⟨(R u71 Z368 71),Z4140,(R u71 Z368 71),(R u71 Z368 71)⟩,(R u71 Z1172 71),Z2262,Z3616⟩,⟨(R Z567 u28 28),(R Z1469 u61 61),(R Z2567 u58 58),Z3854⟩,⟨Z797,Z1729,(R (R Z2858 u117 117) u127 127),Z3961⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4060 u93 93),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R Z994 u28 28),(R Z2141 u58 58),Z3443⟩,⟨Z453,Z1219,Z2336,Z3707⟩,⟨Z602,Z1538,(R (R Z2642 u113 113) u123 123),Z3896⟩,⟨(R (R Z859 u89 89) u113 113),Z1817,(R u57 Z3000 57),Z3980⟩⟩,⟨⟨⟨Z188,Z4084,Z188,Z188⟩,(R Z1046 u5 5),Z2193,Z3509⟩,⟨Z481,(R u57 Z1253 57),Z2382,Z3742⟩,⟨Z677,Z1564,(R u100 Z2681 100),Z3918⟩,⟨Z892,(R u101 Z1889 101),(R (R (R Z3104 u92 92) u122 122) u128 128),Z4000⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4024,(R u65 Z26 65),(R u65 Z26 65)⟩,Z919,(R u37 (R u7 Z1974 7) 37),Z3327⟩,⟨⟨(R u71 Z328 71),Z4121,(R u71 Z328 71),(R u71 Z328 71)⟩,(R u7 Z1137 7),Z2250,Z3575⟩,⟨Z525,(R Z1364 u28 28),(R u57 Z2493 57),Z3810⟩,⟨Z770,(R (R Z1655 u92 92) u128 128),(R u126 (R u120 Z2790 120) 126),Z3945⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4044,(R u65 Z66 65),(R u65 Z66 65)⟩,Z954,(R u57 Z2074 57),Z3388⟩,⟨⟨Z387,(R Z4146 u127 127),Z387,Z387⟩,Z1183,(R u100 Z2266 100),Z3644⟩,⟨Z573,Z1500,(R (R Z2591 u113 113) u122 122),Z3861⟩,⟨Z802,(R u100 Z1749 100),(R (R u120 Z2907 120) u128 128),Z3965⟩⟩,⟨⟨⟨Z152,Z4066,Z152,Z152⟩,Z1000,(R (R Z2164 u105 105) u122 122),Z3451⟩,⟨Z457,(R u120 Z1224 120),Z2347,Z3713⟩,⟨(R Z621 u5 5),(R u126 Z1542 126),(R (R Z2646 u113 113) u123 123),Z3901⟩,⟨Z871,(R u100 Z1866 100),(R u57 Z3010 57),Z3984⟩⟩,⟨⟨⟨Z267,Z4089,Z267,Z267⟩,(R (R (R Z1075 u69 69) u93 93) u117 117),(R (R Z2219 u105 105) u123 123),Z3519⟩,⟨Z487,(R (R Z1310 u28 28) u58 58),Z2394,Z3757⟩,⟨Z702,Z1569,(R u120 Z2686 120),Z3924⟩,⟨Z899,(R u37 Z1910 37),(R u126 Z3204 126),Z4004⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4028,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z926,(R u101 (R u71 Z2000 71) 101),Z3332⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R Z4130 u127 127),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u7 Z1149 7),(R u100 Z2254 100),Z3589⟩,⟨Z535,(R (R Z1388 u89 89) u92 92),Z2541,Z3824⟩,⟨Z776,Z1659,(R u126 Z2796 126),Z3951⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4050 u93 93),(R u65 Z71 65),(R u65 Z71 65)⟩,Z966,Z2117,Z3425⟩,⟨⟨(R (R Z436 u89 89) u105 105),(R Z4152 u127 127),(R (R Z436 u89 89) u105 105),(R (R Z436 u89 89) u105 105)⟩,Z1196,Z2272,Z3661⟩,⟨Z587,Z1505,Z2601,Z3868⟩,⟨Z806,(R u100 Z1753 100),(R (R u120 Z2911 120) u128 128),Z3970⟩⟩,⟨⟨⟨(R Z163 u36 36),Z4071,(R Z163 u36 36),(R Z163 u36 36)⟩,(R Z1020 u92 92),(R (R Z2168 u105 105) u122 122),Z3456⟩,⟨Z467,(R u120 Z1228 120),Z2368,Z3719⟩,⟨Z653,(R u126 Z1546 126),Z2656,Z3905⟩,⟨Z877,(R u100 Z1870 100),(R u57 Z3014 57),Z3990⟩⟩,⟨⟨⟨(R Z298 u69 69),Z4094,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1097,Z2224,Z3530⟩,⟨Z496,(R (R Z1314 u28 28) u58 58),(R (R Z2434 u109 109) u127 127),Z3776⟩,⟨(R u7 Z722 7),Z1585,(R u120 Z2691 120),Z3928⟩,⟨Z904,(R u101 Z1933 101),(R u64 Z3271 64),Z4009⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2305139 ok2305139)
