import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s1723844 : Store4 := (node (node (node (node (node (lf 155653) (lf 26940786663461) (lf 104576584825608357357961242) (lf 3482023)) (node (lf 1187975) (lf 3959840803) (lf 57731273498697) (lf 10201366552)) (node (lf 47830433718291) (lf 35738356244535) (lf 3514795) (lf 12080627764)) (node (lf 18143888220177) (lf 8560226109437932765320) (lf 3522875) (lf 15033172047))) (node (node (lf 2483101701) (lf 1400875) (lf 15101304989) (lf 3506559)) (node (lf 11879456905) (lf 1396149973036711974) (lf 13503584176538449985582) (lf 123155772080156)) (node (lf 101715094446217) (lf 105015844126878) (lf 3227927) (lf 13087752250)) (node (lf 106113677893777) (lf 647239) (lf 3490121) (lf 1032278))) (node (node (lf 319495) (lf 7449468971) (lf 53332689952801) (lf 12885426183)) (node (lf 29139004497941) (lf 1531963) (lf 1777849) (lf 123156577386536)) (node (lf 120409073868947) (lf 869298094524989600) (lf 3359011) (lf 12885606464)) (node (lf 1351717) (lf 6107603027) (lf 3424599) (lf 1351717))) (node (node (lf 92918464454789) (lf 11215841098488869093392) (lf 7181492323) (lf 1106046)) (node (lf 99516339658901) (lf 35738221977629) (lf 69826438225983) (lf 819244)) (node (lf 4228112407) (lf 109964384813188) (lf 3309873) (lf 835651)) (node (lf 92370051022980) (lf 47834326425623) (lf 3391845) (lf 92370051022980)))) (node (node (node (lf 1106053) (lf 26940786647049) (lf 53332555817045) (lf 3506547)) (node (lf 1302663) (lf 1387141674136125460) (lf 1621353597059760200) (lf 10469343260)) (node (lf 47832446984211) (lf 69823350956087) (lf 3178761) (lf 1597494)) (node (lf 53328528777233) (lf 630851) (lf 3408193) (lf 835663))) (node (node (lf 4630814725) (lf 10994736874783114616866) (lf 53332690034775) (lf 10469212167)) (node (lf 14027202705) (lf 11437260579116744491030) (lf 1908913) (lf 11274649640)) (node (lf 7969714099905612644488) (lf 70922862469153) (lf 3424537) (lf 116560715481146)) (node (lf 123708011454609) (lf 1695943) (lf 3342667) (lf 835684))) (node (node (lf 1368199) (lf 16040468655) (lf 106390194929471084095471648) (lf 1695879)) (node (lf 46732801155093) (lf 94905178124557991190806554) (lf 8523833403) (lf 12080021548)) (node (lf 51129505521677) (lf 811075) (lf 3326247) (lf 12885934144)) (node (lf 55528894275619) (lf 1744981) (lf 3359067) (lf 55528894275619))) (node (node (lf 110512261177481) (lf 12953460911) (lf 1603338648727339044) (lf 98966247473176)) (node (lf 117110136316053) (lf 106115557187765) (lf 14093889002892771967038) (lf 102266661453876)) (node (lf 10805829783) (lf 113263053914246) (lf 3473717) (lf 13422420040)) (node (lf 30239321546787) (lf 1540278906820018198) (lf 3539301) (lf 30239321546787)))) (node (node (node (lf 1204359) (lf 10920940892388331929608) (lf 53332555767837) (lf 3187075)) (node (lf 1695919) (lf 103916265447573) (lf 15638012073) (lf 105563585773596)) (node (lf 86871553228934) (lf 34638576148511) (lf 3211535) (lf 14227767350)) (node (lf 53330676293657) (lf 1794243) (lf 3547567) (lf 14227783764))) (node (node (lf 13221568645) (lf 33538393350181) (lf 69825498701855) (lf 360455)) (node (lf 82814444134824463330082835) (lf 101716973658265) (lf 1007699) (lf 105564391079976)) (node (lf 7969822190145161560200) (lf 96718788228421268288176160) (lf 3195163) (lf 12483084346)) (node (lf 8265006124671490523280) (lf 53331750395921) (lf 3375445) (lf 8265006124671490523280))) (node (node (lf 40133852209157) (lf 16040583343) (lf 123709622460577) (lf 1106006)) (node (lf 46732801122309) (lf 1548349) (lf 1802428) (lf 548908)) (node (lf 85837127663781805736230924) (lf 46734412161093) (lf 3457321) (lf 14227767363)) (node (lf 55528894308389) (lf 1531270608053633044) (lf 3375457) (lf 55528894308389))) (node (node (lf 1155085) (lf 864788446912512144) (lf 56631493189671) (lf 10201096216)) (node (lf 117110136283269) (lf 12685107381) (lf 3227907) (lf 109963242962996)) (node (lf 14966579351) (lf 44535120437257) (lf 3408183) (lf 123158724870216)) (node (lf 30239724199971) (lf 14564368537) (lf 3506535) (lf 30239724199971)))) (node (node (node (lf 1597603) (lf 8560118009301034123428) (lf 14832853205) (lf 3383707)) (node (lf 5435957257) (lf 103366241058964) (lf 69826438324327) (lf 10469629980)) (node (lf 1261025489527685140) (lf 69823216672799) (lf 3326223) (lf 835638)) (node (lf 106113677910169) (lf 5436448781) (lf 3375433) (lf 14228111444))) (node (node (lf 13221798021) (lf 3288719403) (lf 105785658228184424664121374) (lf 442375)) (node (lf 29138736029715) (lf 12953526441) (lf 679987) (lf 11274936360)) (node (lf 50031738724379) (lf 869299194305118384) (lf 3391773) (lf 109964048269376)) (node (lf 2886000675) (lf 14027399313) (lf 3490133) (lf 2886000675))) (node (node (lf 40134926016521) (lf 35737416605737) (lf 1013430876934635680) (lf 1106020)) (node (lf 99516339626131) (lf 33539064504365) (lf 70927023726655) (lf 1695788)) (node (lf 8117414157133615890572) (lf 55530236715013) (lf 3391789) (lf 15033172035)) (node (lf 55528894275589) (lf 120960776315076) (lf 3514795) (lf 55528894275589))) (node (node (lf 139271) (lf 3557187603) (lf 13208337187768711561254) (lf 13892780056)) (node (lf 7822230220957885309060) (lf 12953559197) (lf 3326211) (lf 12080300084)) (node (lf 35736342749213) (lf 128107132035269) (lf 3522871) (lf 14227767375)) (node (lf 88859811084653856798556166) (lf 14564270233) (lf 3260783) (lf 88859811084653856798556166))))) (node (node (node (node (lf 286725) (lf 22542605918217) (lf 14967087323) (lf 3359091)) (node (lf 1302673) (lf 1482805) (lf 57731273498665) (lf 10201382936)) (node (lf 30238650343447) (lf 69823350956091) (lf 3522821) (lf 12482723894)) (node (lf 35736342732825) (lf 8560262138234951729288) (lf 3277117) (lf 15034081376))) (node (node (lf 4630585349) (lf 32438747504683) (lf 14832803997) (lf 3539327)) (node (lf 14026940553) (lf 1396149973036711958) (lf 16040706222) (lf 10469802012)) (node (lf 119307280490633) (lf 1581121) (lf 3277079) (lf 109963645616186)) (node (lf 123708011454621) (lf 778319) (lf 3539273) (lf 15033204832))) (node (node (lf 581639) (lf 4228243495) (lf 12987084341976450695248) (lf 12886007872)) (node (lf 46731190542357) (lf 94905178124558541550665770) (lf 15571026104) (lf 11275108392)) (node (lf 981871590655615122) (lf 565315) (lf 3391779) (lf 123158187999296)) (node (lf 29139809902627) (lf 5704933395) (lf 3473751) (lf 29139809902627))) (node (node (lf 92919001325701) (lf 11215908654132681342992) (lf 6913024035) (lf 85772107743256)) (node (lf 117108525703317) (lf 35738221912093) (lf 14093889002893577404510) (lf 835628)) (node (lf 6375596055) (lf 116561454579844) (lf 3375413) (lf 1597542)) (node (lf 98967120789636) (lf 52232641372183) (lf 3424613) (lf 98967120789636)))) (node (node (node (lf 1204357) (lf 10920688686960707141640) (lf 53332555816989) (lf 3539315)) (node (lf 1433735) (lf 1387137825643986964) (lf 1908937) (lf 98966515908636)) (node (lf 47832447049751) (lf 69823350956079) (lf 3293449) (lf 13422362678)) (node (lf 53330676293661) (lf 876611) (lf 3440961) (lf 1695846))) (node (node (lf 78582687194285503361908741) (lf 11678343330) (lf 69825498701915) (lf 10470088732)) (node (lf 1204243) (lf 106115288703145) (lf 15638077617) (lf 98967321215016)) (node (lf 7969822190145161576596) (lf 11806208975238779502624) (lf 3473689) (lf 12482953274)) (node (lf 7084274890716363292816) (lf 1958095) (lf 3178833) (lf 1032292))) (node (node (lf 1630343) (lf 12819226795) (lf 12987084341976450596896) (lf 14227767303)) (node (lf 29139004465157) (lf 104466222637226) (lf 8255266875) (lf 442412)) (node (lf 51131384602653) (lf 1614019) (lf 3375401) (lf 13422362691)) (node (lf 29140078370853) (lf 46734814781461) (lf 3211615) (lf 29140078370853))) (node (node (lf 6198790635083801870468) (lf 12953460905) (lf 13134550210374361710628) (lf 10200989720)) (node (lf 99516339626117) (lf 106115557187741) (lf 14093884496544365527102) (lf 105565196386356)) (node (lf 12819112095) (lf 1646665) (lf 3506485) (lf 13893173320)) (node (lf 56627600613411) (lf 1540282755446259734) (lf 3359079) (lf 56627600613411)))) (node (node (node (lf 1335431) (lf 10920940892388331913224) (lf 53332555702301) (lf 3219847)) (node (lf 927837191354318982) (lf 103366442524836) (lf 8255299691) (lf 10469531676)) (node (lf 1253401) (lf 69823216705591) (lf 3244303) (lf 704566)) (node (lf 53330676293649) (lf 14631420098) (lf 3211591) (lf 123159530176596))) (node (node (lf 11074117765) (lf 11068316686594672508964) (lf 69825364451415) (lf 1105964)) (node (lf 10134659219) (lf 12416622761) (lf 1007667) (lf 11274838056)) (node (lf 1269787) (lf 11806492703664705503264) (lf 3244315) (lf 12483280954)) (node (lf 1335331) (lf 53331750363153) (lf 3391829) (lf 1335331))) (node (node (lf 40134925950981) (lf 1450033) (lf 1013431976714764496) (lf 15033171975)) (node (lf 86321931657363) (lf 35738222026805) (lf 70927023825007) (lf 1597484)) (node (lf 121506572230805) (lf 55530505183301) (lf 3522857) (lf 14228676692)) (node (lf 55528088969221) (lf 1531274456545656852) (lf 3408225) (lf 55528088969221))) (node (node (lf 24740957921293) (lf 3691421747) (lf 61029808136231) (lf 13087473688)) (node (lf 6641530511650192507012) (lf 12685107357) (lf 3252619) (lf 12080242740)) (node (lf 14966841503) (lf 12101532530700077023300) (lf 3424567) (lf 13422592072)) (node (lf 56628540137507) (lf 15101272265) (lf 3539303) (lf 56628540137507)))) (node (node (node (lf 873787397950718084) (lf 8560118005452542083208) (lf 14832853149) (lf 3408255)) (node (lf 5436219409) (lf 846777897163456660) (lf 69826438324271) (lf 13892812828)) (node (lf 1261021641035644936) (lf 106115691405487) (lf 3358995) (lf 1032246)) (node (lf 123708011454623) (lf 6241755205) (lf 3408201) (lf 15033172054))) (node (node (lf 7231862348606289805445) (lf 3288719399) (lf 1843297) (lf 1105974)) (node (lf 46730922074131) (lf 12953526425) (lf 1666398938913718322) (lf 13892911144)) (node (lf 10404368998033204142098) (lf 869299194305118368) (lf 3440925) (lf 12885549120)) (node (lf 87650737709102135901454371) (lf 15101206673) (lf 3539285) (lf 87650737709102135901454371))) (node (node (lf 40134926082057) (lf 26941055115281) (lf 6913040483) (lf 835591)) (node (lf 117108525670547) (lf 33539064504349) (lf 70927023595583) (lf 14227767340)) (node (lf 2214846487) (lf 55531042086981) (lf 3440941) (lf 15033983072)) (node (lf 99517145063587) (lf 120960776315028) (lf 3539297) (lf 99517145063587))) (node (node (lf 253969) (lf 3959873587) (lf 13208364209916567142438) (lf 116558433779736)) (node (lf 1237015) (lf 12685058205) (lf 3350935) (lf 123157382692916)) (node (lf 35736342749209) (lf 114912455598217) (lf 3359035) (lf 14228774996)) (node (lf 88859811120685952352403462) (lf 1008925627771322520) (lf 3285391) (lf 88859811120685952352403462))))) (node (node (node (node (lf 548899) (lf 26940786663433) (lf 14832853147) (lf 3391859)) (node (lf 1433745) (lf 11363464594523139899412) (lf 57731273269289) (lf 10201579544)) (node (lf 47830836387863) (lf 35738356211759) (lf 3547567) (lf 12885426230)) (node (lf 53328528777241) (lf 8560262142083443769480) (lf 3350935) (lf 819279))) (node (node (lf 4630618117) (lf 32438613270563) (lf 1008927827197329564) (lf 10200743943)) (node (lf 11879587985) (lf 1396146124410372118) (lf 1958097) (lf 10469818396)) (node (lf 119307817394313) (lf 35738356162593) (lf 3375385) (lf 12482895930)) (node (lf 106113677861009) (lf 909391) (lf 3195211) (lf 15033221216))) (node (node (lf 1122439) (lf 7449468967) (lf 12986944728738600452128) (lf 13422362631)) (node (lf 29138736029701) (lf 94905178124558541550665754) (lf 8523833451) (lf 11275124776)) (node (lf 1286173) (lf 581699) (lf 3227943) (lf 12885721152)) (node (lf 29140078338083) (lf 6107619411) (lf 3490135) (lf 29140078338083))) (node (node (lf 110512261111941) (lf 106114751783081) (lf 106993846205060452603936802) (lf 92369177608216)) (node (lf 99516071190661) (lf 33538661785629) (lf 14093889002893577404478) (lf 1032236)) (node (lf 6375858207) (lf 56630687899719) (lf 3391797) (lf 1032259)) (node (lf 98967322140804) (lf 1540282755446358086) (lf 3457381) (lf 98967322140804)))) (node (node (node (lf 1335429) (lf 10920940892388331929636) (lf 51133398294557) (lf 3252619)) (node (lf 1433759) (lf 11363464594523139899412) (lf 1908905) (lf 10469425180)) (node (lf 84023517438318590189256710) (lf 69823350956063) (lf 3326217) (lf 647222)) (node (lf 35736342700049) (lf 12175328519692063703106) (lf 3506497) (lf 1032271))) (node (node (lf 10000343173) (lf 12483674283) (lf 69825498701911) (lf 11274616839)) (node (lf 1812111379) (lf 106115288703129) (lf 130857454665904) (lf 11274731560)) (node (lf 7969822186296669536392) (lf 11806492703664705601584) (lf 3490073) (lf 123157785346106)) (node (lf 8264866511433774596240) (lf 1712209) (lf 3211601) (lf 1032294))) (node (node (lf 1122313) (lf 12819226791) (lf 12987084341976316379168) (lf 14228185172)) (node (lf 46731190509573) (lf 104466222637210) (lf 8255135803) (lf 12482723884)) (node (lf 85835946946058649289785356) (lf 1630403) (lf 3408169) (lf 13423370312)) (node (lf 55528357437477) (lf 1531274456545771588) (lf 3277151) (lf 55528357437477))) (node (node (lf 7379382255801213173892) (lf 11879653521) (lf 1603336999258325028) (lf 102264782405656)) (node (lf 117108525670533) (lf 12953559227) (lf 70927023611969) (lf 12080144436)) (node (lf 14966595743) (lf 44535120453701) (lf 3522869) (lf 116561655005256)) (node (lf 30239724216359) (lf 15101272277) (lf 3408231) (lf 30239724216359)))) (node (node (node (lf 1335443) (lf 97318121808009) (lf 123709890978005) (lf 3416479)) (node (lf 2214731785) (lf 103366442524820) (lf 7449960491) (lf 13087506460)) (node (lf 13745439023113) (lf 69823216705567) (lf 3260687) (lf 15033172022)) (node (lf 87045020344130017658339344) (lf 5436448837) (lf 3227975) (lf 14227898452))) (node (node (lf 11074183301) (lf 11068316686594672459788) (lf 69825364418591) (lf 12080021511)) (node (lf 10403094675) (lf 12416622745) (lf 811091) (lf 13087604776)) (node (lf 32437673631771) (lf 11806492703664571285536) (lf 3277083) (lf 12885450816)) (node (lf 2617548835) (lf 12396576851988690042896) (lf 3424597) (lf 2617548835))) (node (node (lf 22541666230281) (lf 35737416622125) (lf 1013431976714764448) (lf 15033491552)) (node (lf 99516071190675) (lf 35738222026797) (lf 70927023824991) (lf 13422362668)) (node (lf 103914654638229) (lf 55531042054213) (lf 3195179) (lf 704579)) (node (lf 55528894341157) (lf 121510599237781) (lf 3440993) (lf 55528894341157))) (node (node (lf 24740957888517) (lf 3959857203) (lf 13208364209916567371846) (lf 109961363914776)) (node (lf 7822122132367603810436) (lf 106115557138589) (lf 3260675) (lf 13893009460)) (node (lf 1318945) (lf 12101532526851584983048) (lf 3473719) (lf 13422608456)) (node (lf 56628540203047) (lf 123709622395033) (lf 3211625) (lf 56628540203047)))) (node (node (node (lf 1089541) (lf 8560118009301034123400) (lf 15101305045) (lf 3441023)) (node (lf 9731940489) (lf 34638307680279) (lf 69826438291503) (lf 116558702215196)) (node (lf 1261025489527685128) (lf 106115691405471) (lf 3490067) (lf 105565599039546)) (node (lf 106113677893785) (lf 5167947789) (lf 3424585) (lf 819286))) (node (node (lf 73735) (lf 4228259887) (lf 53332690051153) (lf 12482723847)) (node (lf 29139004465171) (lf 12416524441) (lf 1908953) (lf 116559507521576)) (node (lf 10404369013426501148690) (lf 869299194305052832) (lf 3490077) (lf 13893107776)) (node (lf 11208532131) (lf 1008921229322158224) (lf 3359063) (lf 11208532131))) (node (node (lf 79790579942186610048679940) (lf 35737416605713) (lf 7181475939) (lf 1106022)) (node (lf 117110136283283) (lf 33539064438813) (lf 69827243663455) (lf 704556)) (node (lf 4228128799) (lf 55531042021381) (lf 3457325) (lf 819267)) (node (lf 99517145063557) (lf 118761551593620) (lf 3228003) (lf 99517145063557))) (node (node (lf 385055) (lf 3691405347) (lf 13208364209366475784230) (lf 10201251864)) (node (lf 17044108140563) (lf 864795044787683484) (lf 3449251) (lf 12080414772)) (node (lf 53328528793625) (lf 119311039013001) (lf 3391803) (lf 704591)) (node (lf 95668720124038) (lf 1794139) (lf 3309935) (lf 95668720124038))))) (node (node (node (node (lf 9518817198302440767492) (lf 57727649128487) (lf 1810525) (lf 3424627)) (node (lf 1695889) (lf 1387141674136125476) (lf 57731139051561) (lf 92369446043676)) (node (lf 47832447000599) (lf 35738356211743) (lf 3383707) (lf 548918)) (node (lf 35736342732817) (lf 8560262142083443753096) (lf 3375425) (lf 1695844))) (node (node (lf 2483200005) (lf 58827831877675) (lf 1826911) (lf 10201653272)) (node (lf 14027071633) (lf 1396149973036613654) (lf 1908945) (lf 10470015004)) (node (lf 6789122479188201341064) (lf 70922862583841) (lf 3408153) (lf 13893058618)) (node (lf 123708011454617) (lf 1712335) (lf 3244363) (lf 15033417824))) (node (node (lf 1237127) (lf 12819243183) (lf 12987084341976450695200) (lf 13422878792)) (node (lf 46730922074117) (lf 94905178115550791936065562) (lf 8523833435) (lf 11275321384)) (node (lf 51129505521685) (lf 680003) (lf 3309863) (lf 12885737536)) (node (lf 55528357404707) (lf 5839151123) (lf 3539287) (lf 55528357404707))) (node (node (lf 92919001391241) (lf 11879702697) (lf 1603338648727339076) (lf 10200907800)) (node (lf 117108257235077) (lf 11658617006051033448476) (lf 14093889002893577273406) (lf 12080037940)) (node (lf 10805829787) (lf 98530627489893313900199942) (lf 3424565) (lf 1597566)) (node (lf 1368103) (lf 1540282755446358038) (lf 3506533) (lf 1368103)))) (node (node (node (lf 1597573) (lf 10920940888539839889416) (lf 53332555767885) (lf 3449251)) (node (lf 1695903) (lf 1387141674136010772) (lf 15638012073) (lf 102265050841116)) (node (lf 84023517546408279781031942) (lf 34638576148527) (lf 3162383) (lf 1695798)) (node (lf 53328528744465) (lf 1794255) (lf 3522881) (lf 1695870))) (node (node (lf 11074084997) (lf 26941055131685) (lf 53332690001951) (lf 11275395112)) (node (lf 1812127763) (lf 12953526453) (lf 1007715) (lf 102265856147496)) (node (lf 7969822190145161576584) (lf 11806492703664705601568) (lf 3522841) (lf 12483067962)) (node (lf 8265006124671624773784) (lf 53331750395977) (lf 3342673) (lf 8265006124671624773784))) (node (node (lf 22541666164741) (lf 16040452263) (lf 123709890961569) (lf 704519)) (node (lf 46732801187861) (lf 103366643761306) (lf 1810621) (lf 12885426220)) (node (lf 85837127663781805736280084) (lf 1613893) (lf 3424553) (lf 1695939)) (node (lf 29139809902597) (lf 1531274456545771540) (lf 3318163) (lf 29139809902597))) (node (node (lf 7379454313395251101828) (lf 12953460881) (lf 1603338648727093284) (lf 105563317338136)) (node (lf 117110136348821) (lf 103916399665309) (lf 3195139) (lf 13087703092)) (node (lf 12819095703) (lf 40136939708425) (lf 3359031) (lf 13422477384)) (node (lf 56628540153895) (lf 14564368585) (lf 3457383) (lf 56628540153895)))) (node (node (node (lf 1597587) (lf 101716705222793) (lf 15101305051) (lf 3359103)) (node (lf 3288473609) (lf 101167217803412) (lf 1957999) (lf 109961632350236)) (node (lf 10330320810210796666888) (lf 69823216672815) (lf 3293455) (lf 819254)) (node (lf 106113677910173) (lf 6241787981) (lf 3342663) (lf 14227914836))) (node (node (lf 13221666949) (lf 1433647) (lf 105784551419033653416149022) (lf 12080701492)) (node (lf 1220629) (lf 106115288604825) (lf 811059) (lf 109962437656616)) (node (lf 32437539397651) (lf 106115557171361) (lf 3326235) (lf 13087801408)) (node (lf 2885984291) (lf 15101206729) (lf 3473749) (lf 2885984291))) (node (node (lf 40133852274697) (lf 35737416622121) (lf 1013431976446263456) (lf 819207)) (node (lf 117108257235091) (lf 35738222026781) (lf 70927023726687) (lf 647212)) (node (lf 8117288054694580748428) (lf 46734143692805) (lf 3309867) (lf 1597526)) (node (lf 55528357404677) (lf 121510330671253) (lf 3490145) (lf 55528357404677))) (node (node (lf 9664831620) (lf 3557187619) (lf 13208364209916567371814) (lf 10201194520)) (node (lf 7822230220957885309074) (lf 12953559221) (lf 3293443) (lf 116560312827956)) (node (lf 18144022470681) (lf 12101532530700077023240) (lf 3506487) (lf 13422805064)) (node (lf 88858040197222780681601030) (lf 15101272217) (lf 3211631) (lf 88858040197222780681601030)))) (node (node (node (lf 1409359877) (lf 8560118009301034107016) (lf 123709890928797) (lf 3473791)) (node (lf 10805715081) (lf 30239992635415) (lf 13503516619794991923246) (lf 10469687324)) (node (lf 1261025489527668744) (lf 105565935485086) (lf 3211543) (lf 12482797626)) (node (lf 123705863938201) (lf 663631) (lf 3457353) (lf 835670))) (node (node (lf 188423) (lf 7449485359) (lf 53332690051105) (lf 12483354682)) (node (lf 46732801122323) (lf 864792845361676440) (lf 1908921) (lf 11274993704)) (node (lf 120409073885339) (lf 869299194036617376) (lf 3178785) (lf 116561118134336)) (node (lf 11476967587) (lf 5839167571) (lf 3408215) (lf 11476967587))) (node (node (lf 79791760605864921497911300) (lf 35737416572945) (lf 6778806307) (lf 1032199)) (node (lf 86321931657349) (lf 35738221977645) (lf 69827243663423) (lf 15033172012)) (node (lf 2080595991) (lf 117111478853765) (lf 3522861) (lf 1597540)) (node (lf 98967322140834) (lf 990910679573102740) (lf 3375461) (lf 98967322140834))) (node (node (lf 9961593105864873607174) (lf 3691405331) (lf 1908841) (lf 123155503644696)) (node (lf 30238247673875) (lf 1564735) (lf 3482023) (lf 12080431156)) (node (lf 53330676293663) (lf 8560262142083443769540) (lf 3440955) (lf 1695830)) (node (lf 1384489) (lf 6376087579) (lf 3342703) (lf 1384489))))))
set_option maxRecDepth 524288 in
private def p1723844 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xd861a5836086d30d341b444a38756128a0a9c153113524e622d8476926f0efc08383e6926b148c28ac51500fd06c600381b10a3d24ce083872a89df13bc003493186aa0dd2497c1ef041d16062c885808af718642bd45198c3214622fbc0bf0f8d169609d84f1800e13c4299438d871a127c2d286130bed20de41b82888a7f110c1b683e4832b01fc0ca850f0c2214fa496c08501060c823dbc6190f6d14562fd851492570744370492984e6229a493c405059924963968733085a1caa48bc91707250d8e1a5836292470a2c2a8820c924312d41e5846a923f0efc1e7491d892e12b248dc2eb0d1924660ea81cb0d85245e1a5834d06fd24561d583a70959244e1df83e8922309b4034821c88530f1421483e48b830dcc1f281e50b3113f6083818507ce111c27e85c0921f0acc14d490d805e0a6a485c2890fc20f3a484c6e503aa1eaa483c2df0dc9241617286e492070b8c37245a98b520e3208bc2890aca045a480c7d3065d23fe06488fa91fb116c24188a1118a11a247dc11f11f3159414448f7855e130a47ac27505a60a22479c2b9098523c613982a491df0ecc1bb48ed8baa1132475c3bf06aa0f4441c846691d30c0413d832b0fa6235a473c48b11cb0fcc26148e389620f3a470c10301fe1f1a46fc1d1108523761aa881c91b70a2c41bc4b9079d154641b855091b307443d548d7820e0a8a297c36508f114a630785288a0b141429745118a2201fa46ac565023d234e17b880291a3162c2b988a6919f233c38d44ff89fe1542467c7ad04f6203a3e5c7cb0425153e307854e919b030c45a48cb84f60c040f788a7100e08423e5c7cb0a9d232616b88c88b4f169c1c648c983060cba3f1c5510c0214aa2d9c7e30b65231e23788c58bc2153240ec45b08cd180e22d83bf07a2207430185b091870dcc1e6843d07c9180e30c8602887f10fc08c48c18322046245fc0cf117b104445b48bb88d612d41e848b986aa20b245bc35507a522d60c288b380b6047a458c0c907a1220e0ea8882915f0b54196452d8bb214b2456c32b11571f2c29448a985b209d40d448a783de0a82452c47f08ce11bc22d81d50dc5228e01f80410549228624181ef0419227e0f78485041d227620e83ed07bd16f6064828e83cb18642de41df83be00340f2489b816a050e202814291330ba414940a5814a024a30bc6170c32158a34dc69b0d2a0e4a44bc26f04d2024a44ac27505a60a1a449c45b08d1224615182a1021207d40f987c68363184c27741af835e020c0d8488f812e0254199488d877e0f9a445c37501320dca444c0c9051212e41e8488789920b0a442c4b309cd220e23588818f8a0a1a124c24f049208722dac60f0b6921fe18982a290fb122c261453d8b4a0e32280c5010a792126169884890f709ac1a048798e060b64365487781c621d621183da90770c6c41d4873885a139a429c167059a0b3c0b5885290e30b8c364486f857a21b624684c290d7108c434c2f309a1219e17286d4903f0af440f4865833a049a431c42109a12186245884490bf108c42ec2f909a10fd61db83f508b1216e16f82d30d9906f610e81bd043d21663f083d090af0bcc16648558fc20a32429c24b0125214602583688bcb11ac2f284ff0ad20a3a427c3f90576130a29cc6150a71213619a81ab90460a3a0b6c45308b205b40d5484b87ee130a424c3010655211e3eb8478908b0fe4261484384e60a2a420c1a707ee04ba41fc34b069a0e0a41ec7c508d520ee18e80929073179430085b684cf099c049483789fe15a22aec6010ab9178630a85e0906b076c149483385ee1342418c2f70525207e1fc881e905f0d8c1c144fd89fa1752416c3bf07a120ae20883d28acf147c298c6130a61156630a85588ab7156c2b3482981aa0a522adc60f0ab51fd63fa85b2904b2094145482784d61b3a412c56909fe179423648238f6a16222aac6130aa91f6e3ed853890430acc1f7881f8922130a3a9c753003520761df84ba90370edc1c248198c9a1dec04948178ab6178e30785e28e431c8431f801a902b09ac10e481384d612b2408c4d10e820bdc37c43318fce0cc2407c3010fa92036271880b8fde1742404c2a5100f1f442a54805883a1342401c0e90529200612c86d48a0f0f9c2de85070a4a04623ffc1190adf15bc30c85248ffb01fc1c685110c2616923fdc34f07b91fde1f687f68ff3108c26847f7883a0f6a2ebc5d90bad1fd630a85d28fe7037414a47e78fce185a2bcc5050af11fc6208818b088d1fbe30c86168fdb18742b9c60f0ae51fae30e87e98c1e17023f3c6190b0d15b6282856c8fcb046c2b2c5650fc7185429347e18b7215aa28cc6030975142603f805f0a1e184428444fb80fe13ec28c41a983960a1a0cdc19b0352024a3efc1d1050d1f760c8832e8b7314042dc47db8c2a16223ecc45b039a07bc23484770faf177c2f5c6190bd51f5612c81ef06560a843e9c5870fa318642b747cf80161f3600a81e08f97183c2c547c982a2053c03a8137026a1f1e003807f09de184c28844f3800e13c627984f08f8b15a43e1c6010bc91f0613982888b1f14142c747bf8c2a16ca3dec007071a13c430685a68f7713f42b347b9877609b425647b78ade0a8a3dac6150ac91ece391872f0e520d541e647b1837e08aa217c10b085e0c1c1f384b905451ebe2058429088d) (ReplayFast.packedGroup 6 0x6a43698562806700cc13987670e5219b442d86cd0eb609643da8589065a0c24399476784e60b4c1808767115e1d6c0d486da915f0c042b187b50fa21624453862b0dc51d9e16986670c561d7e2c487b503511d6e06482888bfb132427282c90482125403f85fd093d1c262a0852a8ce7006c313c0d9052905662438930800f001c2ab82288067189c384815900661ba20acc6730eb61b24019c2fb01d6056401982988e131d5c384868f0d9a1ca43af866c8e131d5c384830104f61d6c344876711911d6e180827b0eb5189e31388af0c661ba2457c673060209ec26882fb0d921d6e3b3862a8ddf005c00c85c48ce719a4319c2fb09a1159e09d8567021918ae12c88ae8c4f19cc37787570c6618fc315875b0c4d1d4e453880704191cde189827b0e6e21fa390c019002e1c823a7c0c3023e046402780550e9e104422683d3073e0d0c39b474f8eb21e0439bc8ed0541184600c86108ddf1bbc35586af0d5a1a1c3a789468ddf1d4c33986ef0d92199c36589450d12030c366875706021cdc46483f30b161b7c36e8529020e2302377c7530ce61bbc373866b0e061a344a5883f85ba030c12c8183066a16242c587bf0a52047c02d870b07e61c543898411123d1bbe3a9883f0cda19a43318941060209ec16e82590ddd20fe339883f09f923b60f6891689fb238447688cf07e620441df894309a20bdc37d8701082210b427e4943877e1d0c20884fd0cb310b43a4430f861e196241fc2590eae20fc1f9875f0d1e1a8434f819111d120fe12c87570e6e1a3c13d8301065a161c3e888d70d3d1d4e33987531286252441f894d8dce252e419870492931aac4a3c8330d61251641986ce928719a44a0c8330cdd24fe16884d0907f20fc48847c984f6149429387d10a720a8432c815103d201cc3e4493d84461f1a41fc83f11c124ee189804d127a1f4449d887e927b16c42e883d3089a0d3c1d6838692770154027827b0fa20a8432c891783d2214241fc8ed01860da44088107107e149408d887d009a12fc417491191c2233c476c68b10661a42470c71d10661ba2467c0c31022041c41f85250236016c39c88330de120fe083827b0fa221fc15281ef0f59203e29488ec8ea719cc3ab87530d961ab433587030d1a09643eac183066a161c3f787130faa0c0c30747d58c1e13242738427085a115438a47538ea61d5e3ab868905aa1a3a3a9c7530d121a3c331868704b209ec180832d0ecf161c3b1c7d111ae229c3cf47538ea61c243af86cd04f60c0446485870fa2229c371475f8186060c12c83350b1614a408c81070e561d6e0c180c304b20cd42c585290232182c083879e8eaf0b5c17186cc8ea71abc3a7c66504f60c043a6c8c90b0e1f4446b86be8e6f030c0c1873706021b34391825900b60cd4455811e8e6f0cbc2c3858b0fa214a408c811f009e016c02a874b0ed21c8c32c827b10a207a415047098cce19b412c827b06021bbe19685870da71f4445386828ce71ca437b86730e211a560e682128ce71b6c34e86bd0cf61a5400a86730e7e1ad617b82af03c20a4a339c2dd04f619ca34ac69d05ba19ec13d80f50caa1cfc339c30103061f543cb465984f607b4150465585ee0abc14a46518d721acc3e3464d8eb21e0432987c68c9309cc30c82890c8f1ed42b8464384ee09e427946138c260b32317c68703a21a8a30cc2730545185613982a08c2705041c84611802e17ea307c2d5119d1836044883e8c1709ec407434d87520d3200dc6550035182631386088c0f18ec30346058c861812300c6370c0117ee32687528bf319442fd45ef8cba17e22eec62b0bdd176632c85dc8b9f19842ec45c98c5e173a2e2c6330b91161632385c486d30ea41b443938c9216121b3c3a1068a0d9a00cc0190725003e0078392802f005c1c9401b8eb6006a304c6730035181e384801a8c0b1cdc00d46018dde006a2fdc757003517e63b1801a8bdf1a5400d45dd8ebe006a2ecc7670035173e35a801a8b931b4c00d45c58e9a006a2c2c74f00350e461c8801a86970d2c00d44f98b0a13e22a4c5850a9114de2c285368a1b1614286407f8b9e01fa003c5cf000d142e2e7850a89eb17ec27a45958bf617e2232c60d08c9151630685448a43183429045918c1a165229ec6130a7913be30984ee8a071844281402b8b2200aa2a9c5910aa5157e2c8855e8a37183c28d459d8c1e167228bc6150a2d144e30a85128afb18542be450f8bb2143a2d0c5d90b89167e2ec85a08a8718042f745418c02167a200c619080106ee30c81ba8163186405844bb8c1212ea28ec60b0975146e30384ba8a2f181425d44658bba1192200c5c9080106ee2a081ba8a27150c0dd40b18a3602c2287c51d016101fe28b807e8a07143c03f44f78a2601fa015c5030055001e27b800689eb13d400344f989f2001a3e4c2dd0f91214e48a891690a300fc470438d874a0e3241fc08f10a5203e16a880e905f20fc41747d989061f62284c03d0a110d361a688509137123c488487f84f621fa420c2bb108107ee02081fa83ef01040fb41f9808207e2232c34908c912861d284a0876b0e7c1da449f874a127a21bc3a3086d10e61d1843880bf00f402f405d807a01721b3c04306cd043e01f810e821b00fc086406f808a01ba035c04500d501b6022806c877b0e9c1de4111808e04420fec04903f9)) (q (ReplayFast.packedGroup 6 0x278e2d085f093c3162c19549df856621b23e5c7cb06692776395892506ca0c244dc49db860e27660bf832e93af1f841444593877e0f0c23c84ef0b260d9a4eac355090e22dc41c846e93a7076414549cb8042008c4e549d191ae09b64d7893684cf09b413347dd89da1f724e7c2e1061219224e6c27306120a8a444c7b50f7e2222163c1d1058e12dc25a89cb90b20a2a4e4c10702310b1e0e882c6870f0edc1c349c783de229c23d89c58a8615d24e1c3d907b6270601b8360937f0f141e387bc820b041408087c6937b09f413f84ee9377073447e49b9890a26e425b84b5114e26bc1f249b983de11e42f985f10af2168445384b907c926de29485d4936b0f442d9811a93670edc1f984589363030c0c188b2935f16842bb480d901a110a4d6c13502ee053a200c31304f625243f688d6827304e420049ab87860f420adc15b02c6111a4d4c23f07190c4613d81030621269e25a8478934b169c22f84f29347095c185832c8aab155428842638bc21efc1ae81d311750846288807f09de158413182108937126c27249a182fa040c08e499f868e0d0c1e6499d914618e243cc58f10f20cba476c2a111da0a8a4cdc2f5067516a60c684f68997013c0e98212873712c426584cd073616a2108c213036a0842188c311054518463bd86109333096c10948118f0e00640078810932f09d43ad499586320c5c288499380aa063408f4991838208324c7c2d7131b062c197498b841a0084108498981b203ac3044987860618aa4c2c409088d260e2318478930300fc01e811c92ff0bdc17d869092fb0e5c1ca83d292f70bec3444979873e0e8c225439b879e0e6c1e84977914e17f242ec17b02c60462200c3c1081210ac200474d877e0f0c0d8c1b1021d138e1d283a309c503f61a383490a3101c6264843101f900ce01986af0d7a1d3442e403b82a20f4c038834f00751d36356830104f619944bb874d0c661a1a3eac6bb0fa925de35683010cca1aac06482d312ed217635786ad0d6220cc36383130d7a199435580c910ba1a1c16d89778c92041c35f497590fe15bc460451b8a3618724a9c107085a254a4b7c0c912cf0b4c4b3496b8f86119a43cc2d50d511f560078019002e172218ac3c108120f3a07ec31509cd00ce01980fd0e2118460078610881b0c0c46440fd806619ac3ea896b01f90b1e23585e90bce15b42dc828b097222c207ec0c90d9621e40e585bd0ac615ac2b4857b0b7215743e187050e0e18e438687030e2e134417c868d081a17344b7846908de12bc22e845f06b6169c1ae827509e603f409b82c692df120c38c440d878210341e7450f8f4a25bc3cf40fd819209d41128223044e169c2d484f309f60f0c09b80fd0a1d1d9e39e876692e7122c39149718b7a1594459496791ea0c0c4b3496b92d60964365496f877e252a4b5c96b0e0525b627f821292d7032447a82d30f6a162419683030e3524ae0e5892a92d300fc01e811a8aa31544109496790460cba4b2c5910c860d9c145847512c7150c2b4494d83962132466c30b061a13da3eac0330faa1b9a41fc0c3082220fc46647d58faa25324b0c5e10b351f563ea866a92bf17a4235483f8a4e1efc45b47d58e06134416882fb0d961a3412c883f0fa92576264830310e522be37a88ae92b7073423449598322060c35049578e1e006400780170c0d25563df894a92a70efc46083e712a30794292494f8f7e0f4a4a5c0c308220f3a4a4c4c910e5251e3ce81cd0db92516439871292870d3c23548938906224a4a0c35508d524ee204840f0b5117de0c981c3039e17da498c3b3075e1b4a48bc1cd0ccd24460f784830e9d10fe08383bf0ac615ac0f2852d0b7210fa467c1ef0e9f116c23c443f926e10fc1e74285890e0d5445d403380660a1438e87290cda238436682730192072c14585630ad615a43e8852d0b72157436684d105a20be4102868e8e43003c3904205840a1caa2abc64705150b2603f85150aae14d4114813b05911b4e21584310ff913f602a818f023d0a1601986d309fa0a14189879906261344168827b01921d6c2b1856b0ad21f4429685b90aba1d2437281cb0e9e1e84102c10702920a9408d820504691f26112846303751d8e027820e8e9f0be43534149877e041c1e78149023102c61e180ff01610a163e482850f321344168827b0eb61d8c2b145cd84b610de0398234850b09ec21b86db03960a142b88595914e1e5a142c6db05b21ed4142885d01821a7221bc4c904f6233c2b1856b0fa215ec3f7852d0b72175c45384e709ca1b8c30a81ed10fe040c07f827b114e235c26482d9110e0b14113849f0b2a0ffc2e68535086e1d3c09d46ef8db21bba3a7c43b030a1d3a467c0c9115224ac14546ef801e1bba408c0170bb11f2639f80c90d9e0b6432481070e8113f627e83130e9220cc38044fd902220cc38088330dee1f2437d84d105f21a2c27e8459076e233a3e4c8330d921bdc37986ed0c6a134416882f90d1613f448880c3030a104424587c91276047a457c019002e003c30048118e9220443a1873f04f6132445788a70e8d22be36785710ae6178430e84e7084e11541f987390e8a07341aa848708dd20463a4827b099222bc46b8810915f15cc30e84e7085a20423b3c019002e003c30245a38aa6168a369c66f10661b4c18986848da719a433382d904f6) (q (ReplayFast.packedGroup 6 0x293610e8a4b837a07f2524c2ed0671291e256824f09452916149829705ea03d400a81fd011a09340d6833e855309ec18982a8948728e41bf4a4185e20a4a192c49100d2087a0dbc193064a0b0c0db82390f8d28fe2768872818b0314028811e947b01bc0974a3b825600b40974a3980620d8a51bc2190142086a3fac0cf018219ea0b3c7f5088502960b380a48643023c0488320946b0ab44144a1b94360a92205c40b0856111a4d2c45d134905a60988169025928ce20e85e587b60f6405b834f0bc928c611e844d088e026c0b284f6945f08fc11d8476817b02f41444a2d83a211ba0cbc1a1032d28ae13582ab0431065e0cb80929453269c1f244b7914e07bc25b8476944f09cc1434a25805e01b23f2c10704e603243f2875a94471f9c3ee4a2186ca0faa50fc56f11ad28760f681e90f8d286e101811a94330d3c1ec49c5820e0d9450b83e9097212d415289c508f1285e2e385c30af2150c15284b708f128564e0891e942726f4288440387e60edc1bf8385006201ac04f80a11366115c201885294230644439811d0a0a188a507c4b907d1202e273880b088d283608383651225282605d80c709dd2586139858f0ada15e4504832c87bf038c1ef446788ce25841b94a0b83820862504c2a104020a1a503c7bf079928160f7889f06de11e2501c5430b6d2806060818311ab2354147480f901e047a4ffc859051d22ae19788ab0239114e22985d28a7f175c29f83cc93c7278c1f549fd883a270a3ffc7ff0c3118fe31f87dc8f6715dc2b985a10c3a1eca4f7c2fb05291fd63fa83cc93d70efc1f249dd86e611d42f5859892e703ec097492581c20a52395c3e5096a11d2391c0e707ba00c4096472188320f6a102c10711ae12e41f340f981f21c7410287230cda1c84395872d0e66249438181070612216a4b8c0c912e123de06088b491c30744449485b89da1f742c381e50fde1ece1f384b110e51c8616880f90e3a1c9c268872108361d5a391c0f90e3a216c391848b108a0ad439886e90e061ccc3d9830913d61cba42dc73101f21c74102885b0e520fc447b886d11c123de07c871d040a0af4470c6af0e062774399485b90b61cba0bec48108b605f242dc481040a24943958365077e0f942df85e111b91f7e13980c9087e1d6a3d9c0f910b61c7238fc18b019e0cd431fc823051118f613987de88a71efc1e7444183220cca0bec5bf0b8617842a0854308d60dd4101847881f305f4381873113de1cbc0f7872b02fa11fc22d848b0e460d9423c85ed0bc2256c36640f781ee002c07c417d8e621c0c47b86e904e608143968441109e19b4395810702fa1abc47982b907de1ca449280c9077e10fc4e885070eb60bfc0ba82d1067505f6220884f0cda23dc374820506461c0c229817d0e520324396843f11c105f60f782730e5a18fc31e871f0e4a0fbc1b48733124a1cac08382a50ae215d42bb85e10a8616841f384b5078e11dc24e817d009a0e0c1a7872f04230744235417d84e60a942bb852d0aea13fc4b9820f023a03140e5817d031e0842220c70311ee1ba41398453040a1cb439187b305760ae433686af03de016c220872a92e70a942b7811a88830d9408382a50aea15dc2a0852d0b420ddc08e844107d51ece391870311ee1ba4102872d09861cac49283650f660b4417c868f12e6033c060872907e219b24b9c9730cda0fc439489f5882227ca4b9c273020e25cc14447b389a2101c4fa89fd0e520efc1f285bf0f7e1eca4fec3f1084619b4060868e93eb101c13989f30e520fc433686cd020e1cbc0ea828b12e725cc1f549f3877e0f3c4e083e491ef1c0c10282f7055e23dc2688407052a1cc43958925016e0f5439483bf079e16c40f2893707ca19b41b283f90e45114e229872e93831efc2df445388a61cc2452c0c9087e237a229c703040a1cb4393848309021abc39188f3103e0fbc33687290e5624941df89370b7e1efc4a5868f05f2134420d8720840b081447387310e5e2294394872b08a61c8a4b9c5a10ad508164b982af0dd20ae435789f50d9a072c17c868f05a2229439482bb0cda1c0c4e085690aba15ac2dc852d0ac61f4413980c90409270606488e191be1cba452c973083a1b3419188e1114a0ae435781cb0e060de433682730fee1344398872b016e0b440f78107051e191c15248a592e60fb43818323083a238413984c309a20f643fb82d1069e02dc144872f0ad21f0c4524379883a0fb40d382bb08b2130c1ec87f706f227024b9c71d12e61cac4f9872907da107426184d10fee1ccc381873105a202dc14883090dd219241398107051219b42b182bd0fa2229c35749f393e61cc2163c48706aa0b1a4f9c72b13e60fcc391872f08a7120422949f392e61ccc38e87030612130c39589f309a21cbc16889eb0cda041c4fd86e905661abc4fb86cc93f7032432449f784b226ea4b9c47f0e5627dc394872f0e6225cc229c45b077e114c1aa840713f3119c41cc8390799114e1b283bf08b60d5447584670bbe179c0f2859f07d20f941b98375084e0eb408a845307ee19b24fbc3ed083a0f643fb803709160d824fac4d113e71c9c20b872093e30a443fb42c781920b1a4f7c48d0d5d27b62d9811893d70af415a86af0dd227a60e881ef04e60a84323828693cf14642b147b3877e0f243d949e5830a04624dcc3651371) (ReplayFast.packedGroup 6 0x1c6c0f7848303a22a0c2e7868501ce0f741a7835f08d61ddc2ef83650ff717ac3a745cf8e361eb43d082ef0e022a0c0f787ab04e602ac0838a85054a1ddc2b8835f0f6a0f7405b88de85df078c05587a10f5a1c6c0788297097e130415a86c707ba1a141af817683c702ac3d087ad0e3600e401a83dd03c6077454186c683c71c6c0558039006a0f741f886850f5a1eac1f7877703821c0413988250b9e030435340ab81561eaa0bbca850eed02ae05581770d0a0fc443b41778f5a05dc363848308b61c6c0f787a1020e2a0c0f1870104e6074415285710f6a178446f846b016e1fea10cc2b513dd078e05580ef02ee1b1c3d087ad0e362a0c43a417781561eac0bb81e30432070441282ef14fd20963d6871b0e0209cc3078a8f050d173e307828a843302ac0bb87ad0f561c6c10c80ef0e0209cc37281d5151e20920f1c71b015605dc3d687ab0e6609ec0f1821901de1c0437281d505b2209210cc0ab02ee0dac4d386850f5a1eac24087a10e36298425e84c1146d078e055817706d6269c342871b038208642e780db14c213041f687a703c6240c53f82d105ea1b943a481911511240e38d827b0f42240c547c2d10ff1078e330878f05fe0c043a4826505ea078a10cc1c10e3609ec055817706d6269c34287a103b61c0437282d90432240a4d3c3f101c62982481c701050e23e632388d684331c0416c87ab0e3609ec3d6817706d60c043a4882514c20fb410c48258e0202dc146860f8ad21f0c3d841778e3602ac30787ab01de1c041398777016e0fbc3d6845b02ee107c1ec834f0dca075441241778e361e84055860f01c61a1408387ab01de1c041398777016e1e9c47c87490322046429387b502ee0a2a47cc49107de23ca307c77707de240a25fc2b3052d086615c821881571a9c05587a7097e183c4d388f9151b0fc443748f98e361c0413987a10d0a030447c8a1695170fc4436421984d6086250bc10713c9086624684c307de0fc410c49a78c1e1c0435384bf0d8e269c2b887b5142e02dc46c828e942f1c6c3d687a10d8e2a0c48149a78e361eb43d0860f0e021b1c54186a7097e269c37281cb04b2285c05b8902942f0a3c2b484ff11421eaa481c90307b5269e13981ef054a041c34287490576130c3d5847f03de116c31e85630bd6122c23c83650eed24161528a170aea0fa42a189a69203240430a460f8d4e02ac3d387ad0e36241430782af05661d24363818b05e21b9430587328c1f241435384bf01561e9c17b82f10dca1d24399818b0c1e1b1c4ef8a898c1e1b1c3d0871b097a0fbc1f8868511d2094c10c4a8387de0fc43bb8a850d092416268890388322a0a25fc2d1120a1c0425f85cf12061fca25fc4bf12070abc4818748897f0b4414a8293037e1b9417182dd0e9203e426882cf05960c740a940ab81561c0425f83ed15121b1c20e84c307b212441b04a8995121a1407487f695131eb425f87a10e362a144738776897f19841b487a10f5a1c6c25f82b3056a1b1c3428a8508061dda543c2f109a12a160f78a8686f307bc363418180b2014c3e340ab850602ac00a86a70f5606041bc80f30fed0de61bc874905c22a3436382bd11cd060614180ab002a0fb43538a6101e6060417083790e910d2e088812e83030fb453080b70f5a1eac3bb848108b61c6c13982890ad21f0c234817783aa1b92055c3ed0d4e1e843d6878d0cbe1d9438d85cf01561eac545834b15121c041398a8f0eee298424080b701ae1a1408389c5150a0a240fa81f3030205dc2b584f70a5a13cc028811a951f1c6c13983ed0cc20da43d0849114aa1d243fb80b701ae1a140838183022e013440d434b95161eac1f686610d8e2a341a58700951b1eb4241845b07da07445194a8b85a22012544c3ed0cc20d2e20e834a950f12144e24a8591f2046251bc9c503ce28da541c78f0032005c2e74a818b160cca53fc2b30c4e20d452b85ce8f63116c240846886370c6c3d882ce8c2710b44e841418282005400586130497092c1674a7d85da0cea53dc56d0bb528de51b806d0435099619c833b04ca065a3a7c4810e9d29e60f283e494ef0ecc0c9844c94eb0ecc225452f8902116c2974a7386a60d643de4a4788b612041aa8a0d14ca11aa512c42d147e12c41f2433189da0cc210cc219095a0ef4252c0850146293210cc4a50946291c0428249144a08623dcc4ad014e0ef21ddc26b0776086410e802f00da021425187b8877709ac523845107760cfc12681fd001a01b40de4a71814629be25184ac8faf1f5c23a4a6d84f6116c0f98225038e11e428985ec94d70fa4534c5a10975299e0ea86ce94cb16842f34a6386ca041c4f1847494c30d841ee45e38902116c1aa85b50bc622dc2358a5f816e070414b4a5d843200bc10e4a5b934e0fa252cc30b093a1392229c18b0822114a52ac49114a9295e075889a94ab0fcc4794a53880e1044522c97f09a128ae177829486630b4417880f912ba0c0c198490f85e20b3244dc1dd121d146e27684c912ba09ec28d4325880e134210fc49109860fcc3a4826b043e076c515821d11360df425684a3011a09441924a2b948e07f41dc808d049a0c9619f833905ea06b210fc26b0922130c1f983ef14560c9410f806514890d2e1ed83d901ba0d2a125c24b0455294602280490439293e4ca85110862139a229c453088d)))) (q (q (ReplayFast.packedGroup 6 0x22524c4c1d1110223824b9c2ab1069259650a893692c70acc41a416182c204624aec8230f81255640388a0928b159408c493188b6084c265805512ca2332484c7e111bd241e13988d69207251438a470984e61c24453484d8182060c42648ef80b223ba46ec3130541236e20c895691b3032c32148c38aca0a3a449c0c9079d098e0638262903b2074268418f831e015408e487b857221ea425c2bb1095220e47382bb060d21763df88da90b709ac35648259066207620d89568f931454291810e8ecb1eac18487168387073c0e184f28e9f153c4f0474d910a229a34ac4870d291cce08e856f054d1c8e0e8845b04e607bc15285710aea178427f85430b9f173c235471f8f862382369c4830da51c262bc85e88da7116c0f788df12c611e232fc411019e0efc485465187ee21ba2c9c3470b2510e61a38438816302ec0584141802205022c9c4b50b2518364bc8a308b9f121450245cb885a216a2d1c2e10e3d05260618148843f207c10f4557868629ca2a6c3a3126114ae0208a1c820b00fc08244cd87461b4a250c2e11401124e1a389be887300fc3a6440383fe00ca1b4c62d0ca10c1e24584028273133409c430585021f22058c27f01610bd624088dc847b13b44ae40ab8106183200fc0e11311007600e8799003e02ac06483070e0102ae11e8749060a1b1c055801d0f321e8400f871b0f5a0da417a870086d309cc1458563087e07943d38a0d14aa1dda17ac3bf05ea1a9c3d58a470eee29543d38a1706bf16cc4a542f585ea29fa182c0ab003a1e643d0801f0e36041c3d681ef078a1c041828307847a1d24157801f003a1e6405b80c3052a0bd43534305803a1e6411e87490e36007c3d0810701561eb40f783c50e022a143bb848b0cc20da40ff811308061e9c157830514a6247a182c1070b6216ec3e88505054e285c08c82ff0d4e05d44cd423d86be007c3d6871b0f42041c00e8799015607bc3b2865f0f1a08f406383050ae2178444987aa860b0a9415389bd060a0c1c288849304be063408e87e3041508f638d801f0f42041c05587ad06be07bc3c6865f0eca10e415282a7060a0c1c250852b09fe124c11e820e8927015424944a18236264c249c04f142510e638d87ad0f42007c1af8a850eee00743cc81070ae215dc3df852d0b42247c08c88c1126e101c0ba87a7084e0fcc22a43c584e603242ab82a486bf1c6c00f80ab003a1e643d08107077e1eb43c686c706be1c0413980c90516158c2b587d103ca14b41528937141a046408d885d03ea02544e5850886bf1c6c00f80ab003a1e643d08107077e1eb415987ab148e1ddc248835f0d4e030c0c1811911ca149c4aa87a686bf0bec53f430191ae0bbe2bc851c81571c6c3d0801f12121c0405586c703820acc14984bf016e041c17d82f705e21a9c3a48733030609ec1808a1f023102ae1af87aa803f02ac38082ef0d8e23643d682ef0d8e007c11ec4830f55007e3d6871b05de1b1c0f7801d0f3202ac38082730f420efc3c6865f0eca0f141298439050e158c2b487d109fe229c152820f047a042c084809709ee13ec2ff849308c613cc00f89ca892717ac28c84770926128221cc0ab0e021a1448382d10cc21e3c3a482bb06720d040ce81a50d4e20ec16d8732878b1eb438d82ef0d8e07bc00e879901561c04139868512460834067854b0a9a1a9c3e887b5114e0a1c17f82d1078a1d2415d819d06750f1638d80ab0e0209cc48382868767168c1bb42ef8d0a0bbc40f877685df1eac00e879906aa1eb4240845b0f4202ac380871b04e60efc10d82d111061b9210dc35509a2101c41c88dc81570bbc1d987ad078a07040558685056a00743cc821b0f410f161e287aa87d301344b943c58f5a1c6c3d0801d0f321a1415a82ef052e02dc24686c703de11fc1bc83b389161dda1bcc45b077e0d941aa847914060f421afc1cd0dc90bbe34282b50156130a10dc7ab03c70d941df845b09020d5423585df0bce07942cf85b907d20dd41e8816581f6013405b812c81571a1415a801d0f321e843d6871b097a0fe41fb87770f4e0d940558297016e038409186a70f5622f42d885eb02ca0de43a741658eee086c3d581e70e9d02ae3d687a10d0a0fe43bb836507ee1e9c00e8799077e07043d5845b09020d5423585df0bce07942cf85b91185018e07281dd052d00762e786c705de1c040f187ab015600743d087ad0f1a197c3b2871b00c612f426083ef07e20fb43bb86850f4e0d9424089c5020e079c0fa81f3043601341af81650a4a046c4d080b90f8d05963e881e50c320fac1f4816510490d7e1d9818f06ee1c2408e40638b9e1b1c3d582ef0e0202ac00e866106d21e843d6871b00c61a14083835f016e03b401b802d0d4e0f6439187d103ca18641e2877709220e0a1e2c1070f1a197c3b28365090227140fa81f307d60fa40b283c5078e13bc2e5851108720ecc02b8a170e120dda391c525142e10743d3435f8e361e8405585cf0d8e018c342810705de1c043d5801d0f5a1e3432f876507ba0d3c1af80310eee0d9424089c503ea07cc39182b90e9220742ef85e70fa207942cf861907d2222c1838825878e1f1a40ec7ad0f56120440e47238f5a1c6c3d087ab090227140f385cf0d8e078c246821a80c7002c0738063057a1c8c0b4c1690221173e3d582ef0e021eb422d80ab0f42) (q (ReplayFast.packedGroup 6 0x2ab618483030e052aae0e686ca9317145412f898a932307bc199858b0a9e264414c403994c200e41ee4aa983aa0a3a553c0b711712a4e44683eb06ca1db221bc48f086d279e13a89e693c707040f149a38bc61752374c69d152629ea04ec52f06ca278a03bc09d00ed156619785870b121fbc3da8885050d10de1dc838483871564170825903962a5421b88cc830f1ba411e86f8817b070c13c80bc82f3268c0bc832f030e0cd23fec3970f5e1ff24ecc9870db9084622d8483042117de27682d3047a188c2c7856d0dea268c4ec85f711292616215898494ff0b7c53f4a07940e1bd2133c48d04ce08724fac0cf13e92a960ed81dd00352a8e0ed81dd0bf513760ed81dd0bf1133627684e514b212642664477895e137423b4aa1885a0efc1b283e502fa1d1254fc45b06aa20e42354a9d84b21b6a54dc69f05c61b724f3c9e711292a6617984d1152f106c440417d86aa05f241bc7b50f7e20da54ac259065a161c2c487ef0f6a22140d44345868a0d1c3aa842d07c92a4e35283650d2d2a4601f804307d529d653a8a910d920b8c3454a9195122a3e170868895130b7c12c832c9507096436f4a7f84b20cd253ac32d065e09640c586888aab1044067891e81bf037c30042298aaa08a20c4c18914e90eae0e88744830f097c466417982f2061c27b41c383860eaa204c447072e102429e49d9861a276253dc42d13d529ce3f781e5068a28943aa4a53807e010c489864e87570eac143468f8d3e08f43474a3789ee233412b833294631b7411e86cc827f04fc37745f78bee23d2510c1b7065905fe0bf8446943f106c3ea46af8d5e1aaa4ffc2e1019e1e8c0e8835513fd287627686bf0d7a1a1c50ac42d1429281e4118894931f0d54503453f877e186c31087bf0b4214fa3f3c98f0fce08f250ac3bf1401253612c894c9427072c44a8823130d21d60778874940b0964371405d86ea222c02e4a0383aa1b7a500c0cf08a526ee0078019137527be0e8879493c306940cc8092939704c41ee803114c126ee00b8608934f0c941e643df88460f7a4d0c1d50ccd06de0bf81b6882b1054429498d8d1a0be440e49738e86245616f86de91f31cfc169872891bb061434848d994160a1a462c41b09a1225e0078017003217e2440c017001e006400d4847802e006400785ee907700642c246af85a61aba40bc7a305ea1e92409c79308421a723e2c1d50db5111653d84448f671ec435b84810d891ec624384830ee91e3e20c89c2814b246449586a8810f021c0524265810e09920cbc087032d099e0438266801f021c0074017810e005a00cc08700311e2e04388968337021c0cd4787810e20ea049c08701251e0e36782e50d221dfe20d87668ef7106c377469b89a2218c20b869a8ed7032446040a987b200dc1ed40a3814602a410e473d8f221dbc163879c8e4f23142354397888e0e5c225470f8846106434d46f586061bd2384c35511611bd6169832e8db310b43d946bb83ba0e9a33cc10713f5156e1b283e486370c6c16643ab91b20a3a1d4c3bf085a114a1d3c0e505350e4e22085870fa20794102438f85f624921b1c03100d50c860e5828e863f0b844c6427185e20a52119c1ef054d05262168a20811f09ec46e40878f0e052404382330952023a048c5e105e9023e3c586d90e1e0244047872704f609c437a82d9131109c636c827104b21cf417b82af0671023e245876b0f1611fc36c808f063e09c41b182590e790c7e37a881711c10246387878b0122023c17f831f06420d8c37a83818e1223821b1c2f709a20b3c0a9865484e31c3c4dd86d884671b640e683a7075612b4129870f11fa1e2a115c1d1041d088622d8365108e0bd20a4c1490d75085613983090541052636c878b010e0e3c40881490e4e088439e82330e1e09ec268878f091a132448a877f042a08ac37a4215891a0ea41d389df05660a4c14a821503ba02dc1ea877b06c6180c1c083550ed508ce39382210e7a0b543c5822b0dea0e3c17d869b003a123448a870f04a61dfc11686790ca21e0c0c58330845b060c474422b88b6075411587c508d10886393878b08b60e9c1d5881308fe123c11082d105ee1bd413a81d5045908863b5872708b61344203823304421bd2119c45b04ea075416c822d910211a2110c97305560a4c14a81c103ba02dc23483930bce1fcc2dc88b70ef505260478149045a1bd4167822110660aac0a9829484430884165422d874e0eac116873d091a204a116c45b03aa08ac23485e90ada0b7c513870e845707541d383ab08fe1204409876b0e7a007440f82df0e1e19e43bf8273144e0c2447c414988b60ea41c783a705a20bc417986f50d3607543878a270ad615a429685b90aba1f0c23684690f620d3c23f876b122a207c1bf83ef04a619e43bf877b029208d2110c091011e0c7a043c38f012208843778811045a08ac0df82330d7607344d0878b0ab6021c2f48553122a094c450870e810f1aec048808711c21bd41498915055e09c24d0c6bb08fe1e2c245876b0ab6134440b82f513421dec39e89f711b5205e22d85df0bd61c3c0f7847906ca1dfa2adc2d105da0bc439e86f511c2205c4d34233891a0e9c1d588130e7a2454129870f137e1bd40ea82df144e156c11949bf85e2258a4d3c259039608ca4d0c8e10dea266e15782929327074447087c58f8a) (ReplayFast.packedGroup 6 0x2f62fb8aad15661a34389842d09da062c170875f0b121ed438687070c7202f40e186ca8ebf29fc36545f78e2610b43af45a389da1f9a2cac49f071a17fc1d884fa8a7f10643ea44d38832204223bc2590c16264417880f8868b0d14382847706261c7417f873f0d6214fc37582730e821d1c26984d10d9e1d143b3898908360b9434844d385a20bcc32f869088ef0d1439f86b1032a11dc3a387410b2a0efc358870504e624a42b885750a861d14241845b1272134c28b4477868a1ac40ca84770b2b1bac15a873f0986122c3f44477868a1cfc358870508ee16541a2873f019e1ac438287470e9a158c2574595868a1a442ca86eb12fe28022cac3450d621c142ca874703de248438e82f30efe13422cac73f0d621c1423bc74708ee1d12238c6d90c310d160ca84ed068a1ab435e830908e2062c44086ab0b2a1af2217c411031613b440584b1085d165615a841109da130c362848b0d7e1b0c4d186b688e30d14238842d0d7d11c61a286870d8a0d1435686bd061213b450f86bf05e60efc07c8921047a146c31084710b420f921a8c0a50ab10d160ca859512d60c241a285a306a21bda2d1c4ed061217dc2c487b505c218f43ca434589da062c1848881068a168c1a8c145056a130c24583508b4710b437c4345861213b41a285f70b0e1d343cb43458b460c240a284ed10721d3437f82b50986122c1a2483989da161c2e888390fe21b722d1c309031613b413982e10b461564100890092d71654388819512d626e43734a2b837e181a4dcc719056a104427684c309161c4c38b870b1347268c3f8496b831613b417080cf129a1b2a2cac59512d610b434f496b8b2a25ac0ca8a2b0d160ad434f86a5061226e443e869694570c242768273096e1a22512c45b05dd2486264808f0fda139a2cac96b1242289407c85950c4608f43c8459584f60c242bc8594944b248450ec2f31353134420d8610924326a4216892104321be2490c9a912d613b41848273096e1b84371847783a209cc0f789290906116c2b885750f6a17842a188df08ee248428b49a992d60c2427689a901f209ec26484e70c46163c2bc8987114e2a244d786ff1403038415a8294935f0bec364412b81c20ad409549a992d60bcc4d789a913ff134420d88ae938f0e841d2877d14f61fac27448a39146193a4d7c4ed06122a54179877b8ef613424b5c68d12d6262e216871292d725ac4c549a981c20ad4515498b8ebe1b9c10cc0e104311d7e276875e92bb0f0c485493983de24e22b0c1ef011d098603f856104c11fc621687f091030b84067881792ba0cba207c40f07191f4e04c844c832b0fc40ca452f883222021b6c1ef0a5d06560ca836d0e2a1b043a187930d420fe43cd87710fa60c243d289b903de0d9424284d708f617b42f088168fa71c541fc87930f360efc4c586fb0d821e9415a83f90ee21e6c0f784850fa61e8c1bc80b705291f4e18482f10e5a1b7c31587d3011d262e3b886c113fe1e4a41cc25905c60cb21b6c36d0d621cfc1fc87e98e821ce455087468a7f0ad4178827105260b2c06a80e5037e1812257c8df0e89114e15a827086db0654276836d0d5a1af434383090822062c50e86bf0d5610b41df82b5101610be264845301f202dc138436d832a0fe4276853f06a20c2455687110e261c2c21683bf0fe228042e986e70f7e0ad41788295154e1c5a1a8c351031613b41a287510ef21e443b6842d0f2a121c2fb85870b1216343e881e50fde17842eb842f147e2894442818908962ac4257836d03a611aa2fbc18b153a0cca1a2c18b09da044c2fb85870b1616343e88a730a9e175c1a287f1085a1dbc27689790f3e12140b145f7831613b419782d114ea0ad414a80b707522a6a1a8c18b09da1c1c38887130e16104421683bf088e202c2e885db0ba6131426381e50fde163c3df8a7b09d20ccc1e6836506a226a229fc3f90d1a1a7c34b8309085a26e43524345807e0104153419587e213040ca874307f21dc43cd87150d820c241a287a513720d9424284d7138e09cc29f4345868a14fe1c786fa868b1c54360830904e612dc36f419587f2065435887e90d7906561fc84c1068a1c140898195071e1baa204c77f0c65065639c87410e7e190439a873b028a1d1c0ca89ae868b10241fc838f06120d143c8876d085a26e43cb4345861213b429f82f301f220e411e86230c42163c2d0862b068a17da41cc6f914261b7229fc309107210b429f898a95130b4c4b0498b8de226e437f453f861213b413984b70daa13b41848273096e14fa451c03f0db2228a29fc6e1090e14fa41cc30909da1be413984b70db910263888713077e0fe43858839155a0bcc3b28409124a1b9a204c355090e102241cc713071e10b427686e70ebf2a54365451f84e21c7225bc2df0ebe2a22204c4d1080e20e451641638bd61f4418481ef114e1d3411984b704fa09fc0b1849d021a147c291898b09dd065618b8319085a07bc1b2848514f6170c0f285410a861744477847b032a265426c8499081126be1b28929135e29ea3f4c6b70d7e1b141b28a7b0fd2187411e80f905e6287e50f84d092d72acc55645f785e603e436486310dae17da29fc355077e10b426884070a7e0f3443985b7095e25aa54ac2df15292ace179881c95630a8415181090a552abe37083550da91d363e887ef0e99))) (q (ReplayFast.packedGroup 6 0x192c3b5862480c7018c00e407d817e275c03e4189907a289a02cc0590a5501de4aa88a680c7062403b886f00c61d0c38a807707f21e6c0c986fb036e1cb407282fb0d4209ec2648793077e1dc418486530eb21e043d183550f4a0d94240845b0387180c28b8a6b019a15c42cd810b11162242072c2bd12c603920dbc2bd137e0bc4072c0e51052006a0c9c0630f261e6c1df87430f4a064c39684c90dbe1e8c22d81d513cd064e38a82730f261e6c1fc877112e62a6435080cf051215ac2dc88b90f45018e0318189951a01da0b3c7210ecd056e276830908e2042c216815a80f702dc14d406380c601ec39f8077057a059c43682d1061213b43bc87510c960fe43c8876d085a062437b82fb05e21a7407c86db0316132413d823d0662188c310825d04aa16042eb8887058a089c09a87fc831310b4168830909da1de43a8864b04e611c408581890d3a056e0c5815a83130b4427682f301f21b6c11e86230b1e16041968887045e08420b3c06300f601dc15e886d0e7e0ac437b830909da1de43a8864b07f21e443b6842d08e2042c4d4869d03160b840adc31f1202161c2c687ef0bae28fc2748189098a09143fe407b80ee0af4436815b00f6018c1fc874102ce1bac4bf8411077e1ce43a3836514f616fc4c7874482cf10b439c81670d2227d41b2874682cf09cc179871d09920efc39c874706ca29ec2df851708b61d120adc15b10de01da0adc07b07f21d0439c83bf0e8e1d14086c481043501ee086806300ee0af403d886d09da0c240c5888108220b4415e83f9032610bc178842d01f21b7432787550ede132413d879f0f3a178c2bf85d50c3a221c2268a59068901ee086806300ee0af4436811307f201ec0ad82fb05e21a7c34786210b421ba20adc68b0df21bc417981870c42168453d83650dfd01ee168830909da09cc451807b01f20bcc34c86930d3e1a240b383de80f713b41848273114601ea086c063061201dc15e810d12c620a4072815b0bba10bc21685f881cb039444d410d80c60c242768077057a04340c5888110da064e20884ed07f21be437883bf0fe2174c4c786fc821b018c03b82bd10da0434068c9ff0d1501ee03d842d077e11c411e89c70a36042431183490b1e15b42c088f501a20e9a03dc2d3099213b4184827311461df43aa84130ac6161c2e888f5112a1bd44ed832d01a202fc0c981b70afe15f42b9861b139a01ec10a410d87f20434224830909da11c40858109085a271c13988a305be059c2b181c3144e07543ae4167861213b4238810b085a271c1df827311461f440f287ef14e6085453d887309d21314263824508e616543ba87a906aa103c0b34449877e1b5455784490b62269a224c1e514f60d94371410d89da0c2413988a30efa1d5408686190fa21b7416f83de821b0fe43b7877d061213b408986dd05be1e740ea8355144e15ac3dd85b90b1601f408641b5836a07e2209c2d3099209cc18487d10af61fbc4e682c500e2139c05783ff0acd0f7e2b185870f82276c05f81c286a303441ae885906a105fe218817e874f132416986f514422252086c32d13b6097412a8935021907c605f895c80f701ec08681f112690e3e0c98333013611321a8c0d113a50ac61588835105217ec55183a6868b089c2a6415b8562249203ec0bf135501ee27c84f509de148c086807d00f6056c52784c51275084644a8617047907161d283a309d1070e16f85630b0e1f04513832d01a2071412e82550f8d018e03b87050e220af40e186e700c604a4556898b085d070e03b82bd0d9621b438883f90e261c2c38b81d506aa1c6422d8365090211ac5328a7a81ab13b450a406385620bc441a827100c6035430341298d1a04a417d86270353076c0ee8606832b062c0abc2e3065d04a634682fb052501de094807703521bec074819502ad06a603b87150e861b0418481a90f4904a603b87930e861b0438a8309032a1e6c3d281a90df60ad436f81290f4506a613989290ae21ed436f82df035104a60e681e310fa1dc205ec5a10a8604a203bc34500ee065405e86eb01d2055e15a84c3091600e601c8296817b01dc3828195068a055c13987410d621d1c0f781c3016e1d1446f86d30ac61f4405e83e10549070e03b86b10e0a1d1c0f78195068a055c139874107ba0d3c3a281d10906116c23585df0fa217ac05e82a507c2233a0abc6b10e0a1d1c49485710f6a17840ab80b7095d055e1ee8745069e0842094c48506ca28a205ec48308b617ac28c84df127101de05e86ad06120d140ca86bf00ee1aac0e180f90b4621dc3434077885a1ab4184862d0d661ae427680770d0e062c170831f1202161c2c4858d0fa21fbc3da85d7139a21cc2748109021613142638245144e1f040da802709e60da42d384130762112203bc6ad04e60a0c18484ed01c60f7c211886b01f21abc264823d0c46163c2bc85810dea2734162817501f604cc0948157006201da05ec345032a02f41a880f9155a0e3c43b84ed08a61e7c11e85a30c461a242c7898688a709ec27681ef114e24843e8842d0b0e27621c7c7130dce168c15a838f0d190d4627681c30df21b9c216830906a229d42c3874d0dfd0d460e182f313fd070e0748452817b0d1405e81c301f20b4c139830909da12dc4b086231461070e435827309da0c2425b86890dba062c170842d06a1) (q (ReplayFast.packedGroup 6 0xec43b0829e83db287c34341158796064421780c709da096419985870b12162c3e887ef0f7e153c0e281150a22267c1ef409b903a1a32002c00506121b2a04cc19109fa097c011c5291501001600381af065a0c940c884ed013203e4264880b085600140118079111e09dc1c740798b16163429485d70fa6047a011c4ed032201e405b83310d52015412f83330b0e16242c5858d0b1e1fbc2f085290a9e175c08e844d14ee0ec436586d1053d0016318809901f213b40c8809b066613244058431074600140f685d10bb6174c3e887ef0a0a1efc272811f07a608fc011834304c21cdc36541ed813203e427681910136103419984c9101610c41d181ed03fe0acc11d812883db0644276844d0132001407c809b066613244058431074607b4356823b84c208fc11d84e50fda023a0f6c4ed0322026c264880b08620e8c27681910666095c28a8535081a10ac365827b12ea03fc09d81ed009e047c29287d10af61fbc4bb400581f213b40c8809b081a1324405843108560e8c05b80c701760cc412585d10fa215ec3f7800509c9092e0c884ed089a02ec06380f90136132440581ed8d521b44276819106661b2c206843108560e8c12b8a370a2a144429a813b0b2209ec216843107461324276840f0a5613cc2b885750ae615f42a1861d0bfa133423183af06ce11e424186e081371324405843108560e8c2c3858b0b1a1f442bd87ef0a52175c2728981078202dc06180c701760cc4002c4c90d9609ec04782450a22103c002838b059102660c884ed013207b40bf86310496026c04b880e84ef26dc08f417f89da10c40bf880b0ba61efc471424b813207b416082e704ee258c1598293006a171405a824b121d09de0c884ed071209da173c19109da0a5415982e7071317442ed85d30fa21fbc28287bf023e1b441e988e30046139411f841285cf0a541598277832213b44bc844d07821f74354825709f6145428885af0b060b9c370883f076a0e244be8395073216c42dd82770fa2103a1e0c44d130a161c2c4858b0fde1efc29483c083db064405b829505661b2c1e5842f03da097c354442f807e00f4020873287970644276843102fe040c40585d109661eda0f6c0b7052a0acc160819109da0f2c2e887ef038a07b21e5c0b7052a0acc160819109da25e40f6c6a9016e0a5415980c70186095c28a85110b060b9c19785870fa21b442074099832213b419985870b12162c2c6858f0fa21fbc3df85e10a52153c2eb8981130a05fc22681ed14ee0ec404c811f023a02dc14a86d10d960acc354829f8176031c0e28213041607bc0f4829f141213cc2fa85a70912131422e851d079611b20f6c44d130a26040e281ed0781104e0e28412878326040e2811f07a625f41a183c083db02dc063829505661b440f684138a22103e36583df0d5107b636586a9022b07b41058115054d0f7e4de88ec866b0b8c19a87db029d0f061b883b50b5a16ac29e8503098a126a1d4c2590d290cb60d780070df60f041968025030f0c24373402585a213b40c3868b0822030c0c8832f0b12162c2c685390f7e14a42eb8024830f0b44179819109da061c197405f93fe0ea2012c82b02a2009402f43c38046017a1e0c1af000e1bec19683a909da0bcc4d780f9060618ac0c3c5870fde061a196c1af000e1bec19683a98d16030c1d486f8865b001c4ff41af80c6001c334867f065a0e9c33181af0cca0acc217842d0cf906be33f83a70cc606bc05b867d075313b41d443a785f60ac20d7c67f09da0e9c17d82f1035e133c20143a78cfe1a0c158866303161a04335832d09da120c23b8666868b076c0ee8608803f0bec19882fb12c6007a198c2b3052909e617f83030cda0bc448784d1080a26ea13bc04f0055001e0318007017f1d0c337873f021e02fa120c8690d21017e1e9844d023e02644be8371076a017c28685ae821f0b443c184d0817f1c143ef874081730c9448f400780c602fc33d8793032213b408780f911f2132418182750dea161c2c4857b0fde1ed444384e5048212543a8864b0f2a23d444a81c903b202e40ea8006821f1e4c50e869d05c203043ca86db03aa0a3c3dd858b0e220c243ee40d5820e11c205fc063017e043c33f82d101aa08561848714836f09640e581ab065506c61e083c30275043e03180bf0cfe06c408782ff060603e413b84d083632a6439683030cfe043e48a80d58e2a19e43cd40bf80c613b40db80c9032225bc07c81b106120c3408782d105e608542c485270ba60cd405f88c1023e25e404b88cd0a420354346421581921ed441b85bd08221a240ea86a2821f06c41868309036e13b40c880c900c60cc419288370b12149c2e98335017e230410a844681ab0354208810e827f04fc42b4277924e10920d8c1b700c606c416883308363064406484ed065e18fc2c385890b1612cc25c827304ee09e43f787b50f7e14a451f84e7116216f40c980bf118210c401481b086630b8416f868905be1dea0dbc063036e0cb6184866a836f06dc03186670662198c19682f30cda13b431286710cee1a0433581d507be0844209433181aa19f2196c063036e13b415886630fea104418f88370b110ac6268841b13750a6e3da885c845f161c3f78884842b18342168521021f043c0f8c27903e106de16f80630ccd064e1a383430ea222c433840bf807e) (ReplayFast.packedGroup 6 0x195c05286e103f2082c1118225044e12140ed85150a8a119429a873d03f606c4180420184121a8c05284a083bb0054089800507920774378826101f20c0c10082d50da908061e4811304c203e4100823b10c61a5a11dc6d50226098407c823b0e1509de00b800f107508ee0c1860b0ee9080617d86970daa060c12c832b0b0e1f44385827b114e1dd20eec00503ba1bf43648355090e016c10041dd82260f2413081dd05a2218c3ab41dd8792044c13080f9060609dc0ee827f053d07761aa81dd050a218c344848704750a1624382fb12f608ee11d86a484ef09dc38b427f85f61a8c370818313620964456427784fe09dc04d427f85f61a3413bc355090e030c4d885270f7e178445c894711750986178820909a2105c00b800f0032078407a8298840309640e688c70d2907761848183018626c429285270a521f443df85e10b16023c1428201065504ce17f8aad121e13442028956802b001400a823102661c2c3b98775061227a2099c23103ba1ea438c848706aa04cc31e41dd8462077418489290ae21ed40528a2683bb1214118871703a20d5422d846b0bd215b41478895019e03e4104868c826715a43e18a2c802b098400281dd0dfe1dd43d48719056a0c243cf80150d4a1b8c1df8355090e096417181cd08de17a42f3858f0b720cac09988b883bb001413b81dd0ee627dc36a41dd800a077424283f70dfa0ad43ce8365053e0bc407c827f0dc10a7e2688417102109fe12c81ef0c1609ec465817507d224120eec48503de00141aa823b07ee1b2415a81dd0db909de1fb86e70e161c5c15a87131556078a130c6670cea1a0424383550cd608ec341425785e2134420b89ba8477116c12c81cd0e4e2282118c2d105c21a6a10ac68b0413108443441f980b616f44b88569065225b20eec1e314be02620cfc3b707e6122c1bf8a390709055e1a6830682572a1438b401587ee067c070815702560a5c01781e100de0054041811083b705ec2d441d7858606e40fc41638612161c2c587d10bd61d342a78233119e0f8c0b1402b80ea075c028802b12bd05fe2db87c305e9037e10d81c105e20a5c06f80f882af067c070813081bf02dc264827b0c05034e06980de8267051c1e641158bc2256a06cc48f103503461df855a8177024c12884ac80f7070403d409989020de202fc68703ba1772014c45b0906256a012c6a903b607742e2400587920c8c0318007004a19fc37d800500520bc439684c90e2a1e9413d879b0f46235c1df8a2480530c0c178872c800b009401486c106460f2400386fb000a070402f40798d4225640ab405f85660a4a014c215004a1b7c0e687a2804b0c8c03183c9000e00a4334818700f2009402f40798646018c1e48007042a00a40c3866901321a2c05d8079135d02ee01483230792001c0318669030e034404cc4ed028a030c2088a75013205fa03cc1cd0df901de07f85a4805303641598115005201dc17882fb01f201e4343407781b2045412b82b3005207b405d86a880530454099811504ae08540e08299016e01dc1928191085e0824014811f0686253c2934077822a13b412b821503820a6405b809900ee05fc208809a80ef13b43ee844104621b2a014c4ed01320644104817f023e110429285270fa21fbc3df807700520f4a08ac32300c6036415982610cc9036610a81c10526095c11d80f901b20c8c03181150cca007c33185a30cf9036611d80f904ee01e406c821503820a4a13bc32300c609861308214847708ec10a425784ae0852130c9170d01095e184830301f208ec15986ad0d9607343b2423b83822902104c4ed013208240bf8440842b0c8c1e48004807f00fc3e441af8fd6221203bc4ed04be095c11d4005835e001403b82150186060c38a86df05c609843d2879b0f460efc083845b0232141c29285270a5214b426a84350fa21efc2c584bb054e0f44195827f04fa07d41ae825d0c99098617181830e2a0cbc2c5852913921e6a125c0350f9a03d203bc005065a1a8417d821500ee08fe4b182b314ae19ca03bc0050d821a8436f82590e2a2a6439687a304f601dc3d241c59226254408d4005865a06bc002813385e203e408ac0d900f310440618303032213b403c88c881b30bec17880f906060b440c884ed065e161c3f7868e81771044061819109da0362002c1af032213b4196800501760bfc184830301f2243c099809b018610441718335029e096429d85390a5216d42e9811f07860f4a05dc19109da02ec061841101b3065403cc07902fd02ee06c80f9032213b416a832f0b1a175c4c2858b0a52260426485870fde13944a48071038a15ec3e8809b04f621fc0478887058a091411380bb01fe04ec29a85370a2a01e43aa893a8177064427682d5065e161c2bd809b04f6221c3e8808f037213243f782c50b1a175c4c2858b0a5226044a48071018e02ec09d85330eaa13ca06cc4ed022a02dc04d895301b207b404c823e81b3258c1598293006a1a7c06c85f8847f0644276825906660c940bfc58d0bae0644276817f078104560c884ed04e20acc08a809b03da096404c83330b16163429485d70232040c19283c0822b09c4159809b03da0c9408a423b838a23b41ef84b3149d04560c884ed04b20ccc2c685d7130a162c2a785290b1217842c387ef0b1e10bc08a8055031e082c2268a7703de))))) (q (q (q (ReplayFast.packedGroup 6 0x2a420d5c183018206ac1974023804604720dbc2590f95065650788d680b31a3434b86a100b601620b1c6f90dce1bec07ec309020e172a02cc309020e080201cc71f0ad1007e0b183230072056c0318059003e03f4361401f80b21ea400f803902c6065402c832300c61c5c3b2823102b624a42b887b51256204414780b70e41016601c81630646018c0ad805901fb0af4052c41d036d016600f803902c6065405280590d8902be4118a2680b30c8c031815b046207441918063043203e455684c904ea22542b187bb0fa215ec2c5899d058a0b0c38c841d0c2a1864057815f00b21ec410383f502ea212202cc1e903a222542b187d1061e1e243dd858b0ad213fc13a80fd0bca117410d8849042605d402c89b30ee9086e12c825f045101660298058843307441e487890ec21c640e1830904e618f4352879f0ac615a43e8855d0dc618642e68259021608d403a8ab0814b007c01c8163032a0c8c031815b08b608643568231083a029451385690f86286423642198646018c0ad82310906074422d8a32832b0c8c0ad86fd00c610740ca82bd036f06dc4e141958dfe1aac37389f70d91058e01c8163000a0c8c38880630f2a08c410c8309000a18f42b187d112521e5a0b1c01f000a1bda0adc3f700c500e600f866902b61a04341866b0612058c33f84ed0cfa10b401c866303160b844d0855882c7116c002867b0cd608c420e87f707b202dc1a787c10ad21f0c4d0846c82b719a434086250ce219dc002867b07da19fc33e83ef0cea19ac0ad80390cc5056e170815a807300140e1866d1342084200fc0050072007a06ec45b05de229a01cc2b50cf60ad401c867f09da19ac18482b30cca19dc33886250d020374341848302c503761d38663032a199a01cc41d13e2134200fc01f0646037403183f101d2239c01c40dd800a007c191806301ba086632886bc81bb1c443cb879513ee1b6a00fc0050cf60864332886d043219941f6867f0cfa007c33180dd036219b206eca4104e203741a242198d0619ac34089f70ccd075e13d87d10af61fbc047888709ca091424a81d7093e15242ff421584f623444c3403f82be02bc01f40b585fe0c24556890f05e2290413882cb006a02d4515420d82ea100a0ebc27b0992075c047420b85e61a22100c4ed142107ee2408a9e83f30c4c49041eb869226920edc2df12990766240822083930b8442641c390d628720d8c3030b45067e2418938831b0b5c11640d983a223f2069c4850e45031e159821e80d301a421b409194aa220a02bc0e101a500ae20e852e802b0bc43644005802a00141e4802b0f52194434087170eca1e741a6810700fa1dcc50685c70af2186443f86fd01f20bc414f402b800a00ac11880570122031c06480d9015a1e7a0c4c1d50db903660648713117216ec2b685bd03aa1b2a063c005002a194434140ad8f821f8445c4057800a0054328802b04620f241a6805700fa067c33a407d891a036202bc45b09020d5405680c9111215c42df8a53018e0c241398a0d13f60624150807d0efa1d540ec81c903ea13cc42881db00ae23ea063c48108b623ac38940ad86aa120422d866b13420622048c005002a024434182310f3e063438c4091903e1dd2015c005002a00ac0d8865103d619a437686350dce1be41848107077e070c34589ff04120b4407c84c904f621fc04889d10ae2117c21984350afa1efc16288b9015a031c2d241eb8ca21e7c341871902f6041c35281c38306030c4f688b883631bfc15981b70ee900ae0028015079206c4246834d0056070c0f586f101b30fcc1db8a4301b107ae4ef83f30e1605ec08386970306030c08c85250a4e1f443df887f123e03e42038a868057001401586e70df2041c50685c70b7e15e43df887f117203e406182148057120400a845b056600ac1df821b05e203e455684c9012204a406188ea812309ec180402b800a00540bd82b306aa120422d877d0eaa1c4c36e830903d603e413d80910ae2149c15182a103e607d434f8183018600ac08f805710a107ae1788a4109a213740eec417002d070e37c876f056606de24888e48363116c00280150362194431286710cee19a4335867d0cea095c13c801f077e12041aa836501f2198c264827b038506c6248881f11ca0acc334419f8e161dbc0c6c3090cf1037e139875a802b005400286c301be044c0c686ab0192067c2b585b902ae1adc45c86be833f08c405285bc831b037c08980150d8600141e4815704c21adc07c817b0d0e1ab436287b305ae1aa422d80c303060c0c1aa802b012216242b8832b0622023c43f825d04aa07cc07f836882f70bec43140df802a001433280df05a208c435582b510520864149868705c6009206fc015000a199435686c307920d34362819f08b61adc3d9835501be1aac052818881bf0d5435683f7056a1afc1df80df03c500ce0898156802b001400a83c9069a067a00ac1dd00661dcc00a80f913261dd200ac033000a0054104869703061b540198005002a07743b981d1046216f42b484ff0ac607940648259036e253426d84d906160744322874b0ed203243ba87b30996084c106893100aa07ac1df810507cd00ce00a800503ba08c4064805b058e0f2410080f904ea23ec0ba811303061a8c21080330652132418189970ac615ec16182c50ad213fc0c6817b0f0a) (ReplayFast.packedGroup 6 0xd3402c841d0fee01c40aa89b280ef041c3244071801e007c089832300d30edc034816c80b30d3403e4033801e00cc00f405191ce0acc0ab40238606016200bc6d911ae06bc102400f8046005c00781ff00a2007c08e810501f201c427686fb122a09d40c64071899204a40c182d304ea01e40a2818d03221f742c3858b0fa215ec3f78a730a522674162890300e2139c06283ff1202075c43f81f300ed06363cd87a30e2a235c36f857103aa1ed451341838df21bec20086e6820b0f240e1817b00f30414276879b0e2a01e43504105826605e408380d5020a1a820bdc68b10e2058a0bcc6f904321a7a099c6e70e261c540bc868c82531c2c378876f01aa1dc208ec22d002d01e608381048047007c007801700460acc02889df023a03e403c81b70edd01e603c84ed0f361e8c38a87a504f6041c22d848106ca235c2ba85770a86168423a84d707d501e61598079026610040d88128826713243be87550c9e1e74389879f0dba09ec24082d50fba161c2c587d10af61fbc2ce808f10fe221c52c84e709ca07cc07f8227085611cc2a6855706e501e63cd87150f4a1b7c1b281950b0e01e417d823e823b0bc413883d509a1008e15983ed0149005e0118051002d04160c180c10ffd005e1918005002e1bdc00f87910f2a041434e820901f209d438888d70ae21ed43e28894820b03043888107139d008e011800f003e044c1fd89de8047003c1598051003e04cc00287910f2a1e5c22d848106ca008c07c871104f6041c46b81950aea15dc2c385430b4205ec23a8a930d3a135c464402385e2290426881dd154500563cd86a10dbe1c5412c818c801f014400f801501f2008c002800f0d6e1bc43b9876f0eda0b4c0e882110ee20fb420e87750f66081a007c023000a005400786bf0d7a1abc11686c100b3288c11e400f8046016c007805909da1bec3d18a830371016602c81910df6284c36f405980b21bd42c385890fde1ed40ed879d047a1e8a02cc6c905aa088200bc0070ded003e02d8023000a132400a800f00b20fb420e81cf002e05d40c1832908b20eb408281b9023a1a8c076836107b106e60e884870aa2076a082c6fd0dfe1b24243836507661a5200bc4c9000a01641f6805b020a0b4c13a8017023a02dc47d411d87da1c84408401785a6107402d81d1090e005c2f2845b0dc5041620e83230dfa24fc2688017135e0bf202cc05b06461bdc3ca87910ef21d4447c827503a2121c0ed85630ad615a42bd852d09fe0b0c109820f0472097c19481b9018a041408e400f8876016c01180050992005402c83ed083a003c0ba8455084e139c311858f0ada261c36486e103b7074444a400f883a003c49f832e839f1e7437c879f03a2121c169820680b3044c37b8795039e0744409820d140d008e01186b70ede01640dbc77109da10043854059900205ec385818d0d2d008e01181db00b21afc360819109da08f443c862280b3016c0db895900b213b43d186a105ae005c36f41b785f61fe202cc05b099225640db805905ae06c445581070e2906de34f82d7036d076e011843b02f608c402d811f03060b5c0db81db150a281447441db8e2e005c36541b78f3a005c36e411f8d3e1a3454286a4801f0fb42c58529023e02dc44e8721001e0d820c3c6bf0d0e1ab420681070b0e1f4443f40238266008c0c384ed035700143c94187800a1e443c984010e2104ce002876c8047001435e879500b61b6c16a8017030605ec34e401784b21d3c34a401582660f2400b822d0386005435b86f10ee61dc434b81d109da008a00ac133002e08b41e481c312b2005427686c10df61e8c350891500b6074409fc0c111a900560998017045a0f240e18959002a04fc35f82310d0e05e621682e101820c7c117863e827f0f240e1813f09a224ac011870e827f016c168832f1256162c0d5854f0d460ea41054015802a134420c88ae80470b840d5401585a2088400a401782660f241788805027e070c2688959083200ac00b800f0faa006444b86ef09da161402d810704b2008a09fc7170d5a1c2c38a848700b60644276809b0d960b8c0db4133800a1af43c887110eda2a143cb4051803e0c0c02880f8820303040ed405186121c2c184800500a213b438880b5845a1c52028c101016a0c2417f86e700a205e4114405186122acc1848101016a04cc373822d12b21b2c38b870d0c721c4c38a81d50d1a10b4060805111a904ce00283090e2102d615980b482030c2438581330202087c19382ff030e07ac354813f00b61a24060892b11a907ae099810109da087c0c38005064e0c2448c81eb10d608c402d88d501821a32118c6c1045b0fb44fe41eb86461af4003805b0412128434e413386120bfc168813302f207ac114c13f151d07ae364817985be1b9a099c3090265040617f821f02021b54364813f0d521a2402d84a103a2195c3ae878502f1040610f83090e2e1ab438586e703aa121c02d81b70942064434682090e29014614780510ad615a429685d70f8604641cb844b081604040f5837108d9088635586fd090e016c0db421f86120bc409941b7839a06da10dc7710f361c5454287a4839f060c0608966832b041c3e881e5032905e60c180c1094223ec08f81cf02f102be18480af0fb908660c180c105c2205a103c45b0bc905e629486430b1605e2100c98112a2)) (q (ReplayFast.packedGroup 6 0xfcc39f87430e8202fc2048690817f0efc1af817880d7130414a4069875600c40ad80690e72043c33787450c1e0a1c1478275018205b4120871c80d300c41f783f907e602fa018c0310e8901961b2848503de09cc14385630ad21f442f584ff114e0a9423c889f06320c5c0848463030100c601780310e92130c38280990dd609cc15e86b10c7a158c3e885eb0e821d1c0f788a708b624440cf82a507c2137c28c40318132043c375402f8986007c337802f0e7200c43a1801d0e8e1d04382810706ca2a140c186b10b8e0acc28286eb000e0f6c211816d142e1a42018c02f0e7219bc261801f0e821d1c382818905661bac3fb873f019228342e3856d01d900be261801f005e0edc018834d02ae0e141ed82170829014622d84830fae2382018c02f00a21c14375873f0cde03241db834d070a0dfc3a0804d069e041c1df89b4805f19bc26186410e761cd43a1802f00621bac159801d0e0a1ac43a38741069a10b40f7810707060d3c032873f126e171c2df85050af21efc0c782a50466265413e8a091059019600f816680631d0c337801f000e1d041ed8705021e108c0b688dd006500be07880310e8600bc37584c3003e01ac10b800707ba0dec390885280631d0c01784c300ca0afa017c66f0986007c159801d0e0a1d04216810701e201ac018802f07ba0a6439f888d006f171c282817912fd007e00f80370e72122c07584c300d21bac04c82b305220d34077806b01e3028404283b914dd03be1c1882f07ae1342034c0370e72122c07584c300d219bc090834d1036018a034c0b70e821d240348743000e0f240878705020e0534324818506261a440e1871c80d3043c3a080690e7e00dc39c83b7091603ac1a683850e0a01343f24069806e1ce41db874102260a0c24580eb003e02dc0878069069a03cc1c28705083e0134083827308b205d408b40db86261922034c3b70916036c1a6815706fe0f5c03440eb806e1ce41f783f301d6001c37540eb806e1ce43a083f90cde1c141f7873f07e61d0c05b80eb0b62079432c893681d70efc4a5891f080e291201bc745006e1d0c05b870501e21bac04c866f0e8203ac083873f01de1a4450b852503ca00740a4874681e31d1c38280370e8602dc3a480630cde043c3a087c106ca041c2b181e5030503b608787c08153237c2b487c309fe121c0e8845b0da6227c1b7846a806f02a43a080370e7e1d1405b80ea81531bac08780370e7e1d1437580b70e8202b4382403787da0dac4fe402d83ca041c0ca84db07d5007e00f8743006e00b405b874501da1bac087870504e602a439f80f10e8e116c0c881a90e720d54240818c8353122c1c3419194ce1baa0c6c83d051903c61f98739015a1d02054c3ed083a02a2076c745003e1d0c078873f0132014439c80b70e8203ae04c866f0e0a22e42d881e5141a1d1a00fc0b701da026407880eb0cde1cfc34884110e0a007c3a040ed8876018c375843b031a03b4003418d8dd6043c05b8705031a15943e0418d8e0a19bc05b8691142e1d02003c0070e910626358866f02ae1ce40c3ca850e8d058e01881628133026439f80e90fee018a04cc09907f20ad443e40998e8a0ad439c809900c60fdc3a0829713c61d1a04cc745016e038434880990e8622f42db87c305ea1d1a04cc0b70e8a0ad438287410e8e194447386b10e7207bc04c4183885a0faa0bfc27503aa0b64143417b883226ea0bcc0c3142d05b606480c10e7e108c3484169950a1d020b1c169025905862e385f30e5505563fd8598829b25143e04133943a03e2019c0330f8104a612681fc823b041c3ff40fd81fa1e7a00fc01f142d0416061817f1179040613982750e0503f637f86790e310356000801c818b09d448540af8822053a04bca5312a225a203cc15d02c1017e45c89c101a1016606480df0067041c4a24025877e141a011c73d0d7d007e2d9891e802f0e844f5877c801f0a0411288868003003c0008017100a007c01184ed004a0c243fc817b01aa05e2012c02309da003c0008017100a007c04d81450266134420c80328047000400b801580561342007c00f0002005c40283ef003e00540ff82b312c61fcc43a8293154a06a401284dd00be0b8c07e4017800a007c38887910612041c01181ab09da10b400b4023800a000426884170c21005600a80010046134420c870f05c61bba019c30912ad008e00f80150002134420c802b11b603f444b4015803e031401981ab09da00143c88711085a0c2454e839280030164168800f06d6007c00a81ff0202058c082819109da02bc011842d01fa03e410087170e1a0bcc36580790d1a0754186830b018212840e4828f012e15ac28485110a02175c00080750a621ebc09e814c815f0b443ce8713031202ba082c79b0e2a1e8c1848107020a191c30c410585a2280c5134101800a003c00f801505a20bc407c8101004620843c8410180b20014007801510421e4a00ac05905a2007c00a8163023a040435f80fd0d590406276801f03220b4408080f90dea008c2c4879d0f6a076a080c4ed03220b44179810501fa1b2c080868c823b016416886c10f461c5418489e90f49005602c82d1003e0bc417d80f9155a00542768023030e1b7438982150f3d005600a86c0820b1b74080869e818b001435e407d809a1784038c9430705016600783f30066) (q (ReplayFast.packedGroup 6 0x3203fc0130022002403f404980260024008804900ff181400086608093123402480450572205202bc19d008a004c023863700ae0ab4093407980b624ba018c0b7019e049c0ce85dc801b00343d2807f001a1e9406a874700f200c40d38459094e212a03cc031001a0fdc3d2403180f200343d2868300621bfc05f8797083a1c64043893f0e621e7c00e87f7020e0c4c05b8648817f007434180310dfe03243c4865b0f3e1c6400f891f080e021c49f8731062603f2043c2ed09a1003601886ff0f52003436281d1010e1cc413a80bf0d4a0b6c143856b0a5a03543a380e10eea024c341879f006e1c62070c0310dfe1ea400686c503a2021c3988275017e1a9416d82870ad616e429680d50e8e23dc45f868301321eb41898718817f03543a382f901c2134205dc2eb013e06840cb8787022d027e19d809f0681021e08d8086813f09bc3c3409385762182043c0d50e8e0bb4352809f012603543a3865d0f160c74134833b010e0b3204fc6a500621bfc3d4800d0d8a074406a87470cba024c19c80eb0e320bfc341827301820a2c2b187d1120e1e7a049c0930d06134442384190f2e048438c409381aa0aec3a3400d8cba10ec06a8747001a0b4402c406d856e03aa030c48f04d60ce41a08061037a04a410e406182d6027c1be80ba80b309ac24682b9098621ec19c813702d61e1c049824d04a2099c256837d017d003606a8747091a0ae42618059103e003202cc0d50e8e0ae4135843b0062123402c833f05fe130c341806107de03f43cb4061891a03543a382b9001a130a02cc2b909861c64135865d02ea04dc09c813f0d06016403087b900da093c52e405980621bfc1f7879f00b21e5a09fc2b90986207c0928060827305d401886ff0cba065c4f086a50d060304019879e826f0214041809f1496099a09ac2bb07e2130a091c05b027d046e0708868806300c403c40e18836211a018c2af006102c63e8830f09ee13cc09b80b080630bdc01887a500fe20ca018c0310e3220cc423841b08321a940908796814309c4520831d02a60c6a03fc417108d00c632e807f0d0628d408d80a10f4a1ea437186c5039a0bfc43080990eea00c40ce86a508220a5405b89d480631ea451a811b10c21ecc3ba865d00fe02843d286e30d8a073417f87190ec20d04129878b04de1eb418e816f0e6209ec26480ad0f3e10b41df8123024e02dc07088b90d4a16c42dd85b705ba04e42bd87ef0a32157c3e182c3006213ac22e82230719048e0378123121902860d3884b07ee0d0412380a1012605cc25584568143020c050834a823720d435d85ee81e709ac19c407f8cba01fc07987a480ff046c341807f0f2e1c6419d865d067209a40cb86a5024310ec3cf850f0b6605e208dc33b0cba278408bc2690671043e22f81e9044a06ea03fc07f106503ce19c833b04d2066a03fc419108d01e63a380010f59003632e801d0002001c135807900c2003403f8067024a0cfc3c380bf01df0944251407f8002001c135806d010a29c2030c26b037a08740fe8249049a1ee419f400d801a018452e81fd049e0ef4256407990960eea010c185027d007e08380c904e616c42dd87d103ca15b42828907054a244c145811b023201e41218a1b00420254284807f06ca151c00f40ed84ea132428c40eb86820ce40d2878681c713241628887026a04dc49e4099813200643ca86bd05761e5c430876d0f221c441b685ed0bc200a436d40ad947628f200cc2bb07e2130c24580c701d2006446d89c280330aec1f884c30916031c06b80e701c60f6405680190bdd02b615d83f1003a130c24580ad018e038c1ec80d701ce02dc07580ed0c02006620c801881db10643ea80a913d2219c34b40eb8d861dcc3ce86fd03de24a405e89fd0f45038e0738360818f29841ee800b02c502f62168575017a15da056c0e3033a272a04cc2bb103e0264388876d0f2e09ac24686510f3229443c98791085a0d9405682d105da1ca426480bf05ee09ec24b86f709d6188c310861f0ada16842a183e5096a11f40f388d8817f1ee4256833f125a0ef2056c3390682278412887b881330aec545406b83aa0b940c6828d06a60d642b1849314f101a64f48680806308d41ce846e803f080c0da4007803e1ac400386eb013219bc38280bf0e72061c3a0402f88b60d542438727113d001e0878283003e1ac40038705057e00bc0ad8030805f11fc24587450e8e1ce40e8863d08b6158c2b485eb09fe1f0c2e7401f800e0af424684c1005d001e00f80070cdd007e034848d02b6130a003c741003e1bac382806b0e7e032439f801f0dd6001c39c810f015a1d12035c107003e1bac003873900d2123426183ed0e861d243a3842d06ca0fac2e385050af221fc38e886b0d2200de0608a16803f001c39c8069091a130c00f80990cde007425f87450e0a1d1c0e0810706ca291c39f83ed0e86060c2e3857910fe147a003c069091a130c00f88e7108a0fbc3a1866f0e7e001c37580c7085a1c140358037126d01a607687470d621ce4034874501de1d0435886eb03a212143828a8503de0db433780eb0be503be04c866f02d21c12034c4bd0e8e01a435840ed8e8e1ac4245806881d709cc2b685790aa6210c1528165041d02fe245874700d301a43758705013219bc05f81690e7102fe03486eb0e0a0264337803107de) (ReplayFast.packedGroup 6 0x9ac25682f710f6018409f812081571bdc15780ab0e52064407586bc83231e4438887990626026433d8107001a08cc2b885e10db600a43ca418b8dee0abc3c88711098600343cc849701de064435e80ab0e520c4c04c818b0cf502ae174807f067202ac0244191855e03aa0c5c107150a08cc3b685770ae601442d0861d085a0f9c25884ea831302e426140178cea189433886630cd619f416d8064801f005c0074081802e0202058c0170161019600b8064803f005c00f4045802e01120c3c0170f7900fe00b803e8303005c49d4173802e124a0b6c017073505ae00b899482d3005c27d4167802e14420b2c01709ed058e00b885082b7005c284415784f60c4c0f7875282a7201c03c4137866e04da0a5c08f054a24cc33640f38d3a1d6c33140eb85ee03ca074c0e907e20ad4063406b880e20ca00bc70d0efa0034035878508b603ac2f885a102961de400b86f307460e841f581070cee0ad41f880e910fa031a0a5c3a3074227aa035c06b001a1df400b86f307460e840a58779077e0f942df87bf0f0a120424187690d72207c15989df0cee03544a5873b12fe01820a5c00d002e1bcc3c2848109061da441086b880d71df406a800d002e1bcc39d82af05ee0e8c1d08295106602dc203802b13e61de2016c02d00d5003e16e800e8103120c0404079890a01e2087c1c7021d052621d81ac828f10ec212413f88760fea09cc43b0779001622b8004826f1164002412d882e0012094c44f0009049e0d3800482431144002411b876e001207ec421000902e61fb8004814b0fb4002406d8346001202cc2ed04d601b2028c3f3000900b6006801787460e840168779002e1ae4028881f0cee035439d82b914aa1c34002877d04e627444fa87df05fe1a64168805680a300b43bc87690f0a0e941d0839f08b612041aa89dc802f0e8c1d0801700a21da40be878480a30e8c00b85c30a8616fc3df85c70ada1df41df80b90e76014433b8893080e021c39288a90dad01461d283a1109e11fc23d81ef0e1900b600e80fd014a00141d080e500a20fc41f786770ed21df408d86b900b21c3417c8107005a1a64292801282370e8c1d0839f00b612141bb859903ca17ac1f284b501d5014608b86b900a21e1208bc48d11e501461d283a100a102961d183a507da107400e80010e76021c392870d09920c4c27586230af224a405240fd81fa00143c6841d07da0e8c000873b010e1c9438681f903de029635c82b9014903f608b85d10fde03f408b85d103ca101c00e83a3074a0e841cf880d09620f943be411787460e7c2218979080e046c08b827501f221a4043869903161cea08dc3a3073e110c20385630fde03f600e80e509c6021c07e411787460e7c22189790f0a101c08b86990296051c144411790d21c940bf86d681fb132439240eb87420e9423a40e581aa001a071c2e900e102ee1aa8602800b001406a8742800b003405d87a308b6001437d82f701ca1b0424182af0f36200c32a8793016e23ac04987708177001437d82af0cfe02ec07189df0d81038e43e821a8177001437d867f01d603f408b86c10f361e4c3d180bb080e038c35080c3123e16c42f581e50fa21c543d3800d020e24dc0cf84e10465045e15782f700c103f61fd80eb805602ea071c0050df62a5c31940e18332012205dc00510661bea04fc2ed0029003e007804481230b94554400581221e4c04f80050f4d02e6002801c813f024400e87430f2602ec33f80b905a20bb407c809f0f3502e63c98743017619fc06486530f021e6c38a801f017102fe203808681771e8c3cd80bb010e03e413a80930ee2134416882f90dbe1a840ea80cf10aa22e205dc7a3080e1b7c3cd83bf03aa024c3b881fb0019027e38a83130cf1024600e802b0f46027c360809107e2207c4e1409180021d0c01586df010e03e433f879b02fe158c3e880910e29027e00087430056021c07c86df05b209d44c4800c8123041c43f408b86ca244c53282f4811307942f58a5a810307bc22d827301920f1442186d31246041c08185630ad20d9c2f584ff0b2e28bc115805509f5002600480ba80ff002404f406d801201b2030c00900c10166004805880e3002407540638012278202bc00904c9012e0048390809300243c5404780121e1a022c2dd01c500c61b3898280370b94190401381822792008c2f705560d02004c049001a00240098011003a0004302801b006216141f780450c020abc43e40458012004c008801d000218140188585012618ec1398009002600442e481ef003600c42c283ef0bf2012c0228609020e1764152845b090607442b885e1091601c2018c01d00260044004801b0bf2172431d8045008e000430280310c120fc415d800d025a234c1b285d9016e1b4c30040318026004400480bf0bf1006e008800900260384304801b05760244031401b80fe004c004801101c218242e485d90026002400880810116022440c88610b0a17e4018801b0c0100c631d80450026002402380110062242445c401b8026004400485f9077e0d54048801b0c760a0c02b85dd08220f342d885eb06da0032070c009002600442fc801300120044040808b0112206406a86050c761724048801b0bb2229435a8600812301240098009002217e40098009002201fc02580910b0a011c02288410c1202fe2e4863b150a)))) (q (q (ReplayFast.packedGroup 6 0x9c20cac12b0ee5064624686c2831f07440b5417d85a2026c172801482571e74095868082f707340b5c18b0bce167c2ef81e506aa0d940f183bf01a202e41b9843d03f5033e067804d10ca1a7a044c3bf0111020606486d30086074404041638cea191404086b681df03bc19f411f8d2e047c331415980a221f20a4c7bf0bc20f3c25a895a826f01544cc41318ac61f44478412f8cc6041c34f40b3825e02cc098412d8e8a058c397411b816e033c32a866881970be41584003800605ca016c3af0321000e00180cb005902ee53483e4811b05ec4194085810a02340a440698d0a0004337812d02b2046c33a88330cd20bb4336827509920be433182d1001a01a4052867d0cf61fd405d868080d3003408b86650cd60c4c034411b8236014409b887c82b31344096c12d13750556172865e814f00dc06088c280fb029c03e8570826b09d416d865e823b12b404ec4a5027100a600680290df1022e0aa81588053022c3348029013a12343558a850dcd022e04e848d0d561c0437e802902d6022c1f886f90dee028e1b2817d14f5027637e845b0052120438080010dd60274334816b026a1be437b842d06ca0d541df8a7b0b82170c0be83ad0a861aac23a826b1239027638080010dd61b9c01486fd0902027437c8a850d560ae408b826b014a271437b81e71416291a04ec09d0df1016e02d811d005d027638080010dd61b9c37e845b005212041b5842d150a041c53186ab013a125c15c826b03ce12b4051813882e3030c45c402980521bc41f786f70df20efc0288701085a063c33480010dd61b9c49b85bf0f7e252c0b8418f8de20fe4014417980b600ba0b8c68b05f227fa0b5c0b90115054e041819902e202b2045c6e7003a000437582bb0986022c18980f905da12a4038411d839a0052045c6fd0052000437582bb0df2003408b80990d5600540e681e2805300a406a86ea80531bc437381170d56024c334848b001a00741a686f901c6046c37e86ed0c6a00a402ec483085a041c0f782a50466054c2e385050aa6063c07889bd02d500a62b885e10052005202cc5410a86016402e850b0a8d01de03b807f0e7d01de3fc82f9000d01b6036834080b311d423c824503ed00ce0f788f0802b065401986c9055e01dc00a805787de21f200ac0330d920bdc02c805709a2101c36e8689002a1b6c061891f0b7614140bc86ca80ef1b5402b868900661b2417b86e1002a016400684d10dde106408286da80af00cc36480d90ddd00ce365827300661a2404586dd05f20ae402b86e505fe005402c861300ed022e019868900b21b8400a86a90dba229403bc85f0db500ce02c86e1002a030401986a911be15ac29680370db900ce36e82b900b2030400a81850646047401982ff05a2209c19c4015801a1b2c00a80a50db6014436a86dd00b2041c04586e0802b016436586dd020e1b8400a86db01161b540cb887c802b065402c81130056005441980770d91065e0ca82b90d520abc36481d100b2044c318836b01021b6c03b80148113007c38440598d96199c00681970db6016435481ef003a000436780930daa1b740ec86e080a712141b281ef077e0f342d885b703ca17ac0448541085211e4084837306ea118c23083af00a6061a0cbc667032e122c1f8878f0ddd065e09a8195832a007202cc48d00b1062601589c280b3003415e81890dca000440f84c30d961b3c36a83f10dba01641b286db077e1b3453d86e104f613242d0845b097501de1688667032e1b3c17682f90d9a1a2437280c10d961b741898076832f0004372419580021b3a077c0ef095906461a984668317116c240894082cb0f1c08483e682c70bb426889271021054e25c829d07cd050e176867b02f61342099c127067d048637388250d1900c6083810302ca058c2c8803081eb0b2c167831d028503c60e9876281b3106c31940ab89220144261407f808e01fc15d82b90cf61c4435e8273001a07bc055807f05721af4388800d03de011c13982bb0cf603643c88107054a15dc29680130d3a27bc14386db05b204ca075c11b01c70dfc1c280f106c50366006807f05721af438882bb0cf6011c3ca863d11be0b44060869d00da0e0417f833d04a60362053c273101208aa03fc00d0f3201fc04c82ff0e220c4c3948a4900fe02643cc871106261ca417f8049033229f203fc07f0cf6011c3cc80a70d7a1c44189872900121a743fa86db03de09cc00d80ab8ac61f4415281070f21029e17f879904d60ce4388831305da1ca203fc67b008e01fc35e848d0986029c02887910e22241c03085770a5a0be401b869c814f01fc35e848d0986029c34e813f00da0be443d40a780fe1af433d80470fea1c443c88107023a05d443d82d10c9101fe023867b00fe122c26187910e22014449485710aee1ed429680370db61a7400488a90e5101fe33d80470eda1e540e8871102a624a2023c6f705ee011c245876d091a1af437b82af001a01fc19c82ff013219ec3888a850f2101fe03f8729008e1e5424686bd08fe00343cc86db039a094c0ab871080ff011c245876d091a1af437b82af001a0ba44cd800900fe0a540e08035016e029c02487cf033203d2053c17501c619ec38888b30fc601e2023c6f7055e062c05580eb0e520ba4023807f04de029c25640eb8dee0abc05582ff0132062c26181910d7a) (q (ReplayFast.packedGroup 6 0xa2009c0d5000e000c052807f00260354003800300120004034800d058e016c0904013801a03540038003014a01fc004800100d2004c31686bf0d0e1ab407e8089106600a2009c001000601a406a8007014a01fc004826b001e1a7c17c806c801f0efc08682f705f200a434686290111002606a8007001a000c0ac8001001e1dcc351812b01aa001c00680010d021b0c0c8811704d602ac05287170ee61e7403f8107141a0d9406185c7038a14140268119043a29340ba824d067d000e06a800700020074001800900fe1a0400786a3030a030c38b879d020e10b4012400f85f2231440840098006003400080130d86002443e81948013000c00986c301aa001c42f800107de003c00a86a30d021dcc4198008801f000c2694009805200160e580048007007406a80070012000c007807f00ae0354003807f00261afc00686b706ca1ab408381830b8e141442f8687006e00a429f8832802703540038001091a045c13583ef10be0274077808514dd003e1e48003001203540038001001e00a417b8013022e018409f401381aa001c0048003001e00a417b801d1066101c0f680c30d5a1afc2168964801f005400680d5000e075400783c9000204fc08b86ad0d7e291c0b1400f81aa001c1b5848b10fa003c009801700c207b200bc2d105f21f7c346401381aa001c43e86bf0d3e0be4030400f83aa03240c2841101220b9446a88370ad6013429385010b72004c05781510aaa057c03a80730d7e056c13582371499000e004801d01aa001c00086650196003408b80150cc619ac33e80030792104408d83bf027e0f3c03085bb05ee0bb42b6802902fe03e2001c42d08b600040658663002a189433d814307de023407c86750052132413d848106ca05fc05d8a6d005a15b404580028013007406a800700020024065800d002a07340078675003219ec0a180f9011a005c0144019814619f2007c00d0906116c00080d5000e032c331801510fa0fbc33e867b077e046c208802f079d002e0e684c90906116c0f78561062609ec2b8857501ba098c2a18593044a144a004c00f00520744005801d01aa001c006845b003221f41f7807f010205f438985bd077e158c2b580ed0b7203e42aa80090d19006606a8007001a003c014800b0ede005400c869700ee0be4452809a8033030401c8090801f002c00e80d5000e00540068027028a00d4021848b0c8a1d2c3b7801901f21c2c24181cd03de0174189815704f615c42ba825b0afa13fc078800e8087130c32a83d5106500d6013814501aa001c0068483002a0a0c0ff801d0002011c0618411006a065c07c8561029215c201ac00d0906116c00a8713123e00be2db87c312b5009e06a8007001a0054141800b003a009c02381210906116c017800901f2158408a8570805f18a4349869f00ba10b4136402781aa0f2403b80570d2d002e06a800700020dac0058029004e0bdc01787f9023d00be00a81cd01aa001c006804702f20482013c0d5000e002c006802905ee041403f84d10832236c5428896803307fc1748899052a1f3c01a8a8703c206fc07a400b81aa000400a82c703a20dac03b811f000b061417281228003001424682bd003a00040038093022e02e4005806304d6293407780670271002e0028117017209ac049848d057a002c19f812504920472005c005022e02e41358093091a0af4128811c800b001404980e4800b039415d8027000a006400e82ff0626035c07c4005804e039415d800d000a01fc00587ab0ee6195c3ae86c30f3a12140f7842d06ca02f406885c30a82150c477847908f6118c230849d005e010c154810b0212059c0b484ef03020d5c029404380520bdc19180f9025a0284543402f8f5610b44fa808f0d46002407c400b81ca01fc15d800d000a009c3d9800b005209cc021802f0eee1dbc1df804501f2002400a81550d2d011618984c901b900be0e882bb031e034c054802f01f602dc06740438f660aec35f86b702d6010648c86a880170aec00687b300fe0bdc00586bf0d8e1adc216805f00f605aa005c01500fe0aec006845b008207bc0e6800b0eee1d2c3b7842d077e20cc203827708d21f644fc83fd0bbe179c24c835d06b607942dc8165079e061c05b830504e203e2005c015057600340bd87a1039a062c2f385b90bd2157c2ef857b0eaa20cc20381fb116e225c25c80b701b209c434f80f9019a043c16e83130b9a0112002c0e501720aec09384c3000a04cc1a0800b05da24b2005c2bb0172130c0028133024e01240568111001601bc0594027804e02e402180e50576045c261847f001a001409982ff01321c5c38586ad002a05ec3894049810605bc0564005824e012425581530009009e0068113018e01c407c80e501260aec38d87170e161ab4264845b0902045c1f8807f0e260d541df842d06ca05ac068805f0176009c2e1828100b101c607280c705760bb442d8070818f00740008007018e03e415d80930e2e1c2c38980a301320bfc06bc2ed0676038403840c783fe010c00e84c900021c1438b870b0c721c4c15d845b0f660d9421680a30e220fc407480c7005202dc07380d704ea05f40e8818d051a181c05d835306b215b40d98173011712640b040438126001c000871a8083010c01e804101161912098c70b0ee61dbc08381ef026218f20cbca410496) (ReplayFast.packedGroup 5 0xabc0148007000201fc005898d001e198c35188a50d3d003e03f801300060abc01480c9001e002c4c68011012e0efc00f80bf1125004600782eb118a225a007c0f90022003c009c0010195003e07c8001000e000c1578029001201fc005898d001e032400980df0ac615ac3e8857b0a5a16e44ce830f062213f418a819302ce05a4298816d003a0c4c43f82c501fe04ea009c003055e00a400980f8802300040018007055e00a4004807f0016003c4c686a709920c4c008801385b20052008c663019218a407986490ac615ac07f81030fa215ec29685b9061e0b1427e8315027614c40b3400f84e6040448d809a8017000c1578029000201fc003800b0cd609cc00a81550cf9002e00182af005200043fa807f000e003c07c81350015003e003818500fe000400182af028a03dc01487f50822002415c82c1002a0bb426881df12320b9400d829b004207c42b581470a4e00f4026804f0a0216e41fe8141023200ec0a781930096057c09e81b309e1002e00381850822002400182af00520ae407c810105b6265c06288ff106e158c2b584b1096a00f402780550a4e140408c814f135a002c00a857b1232089416181bb03d2090c01f400b868e02c421c400980060abc01482b90d5a00043328323000e00241e486bf002a246403b868705ca029a004c00305720abc01486ad0002001c03f8665019209cc35f843f00820a2a003c01501ca002c004848b069a001a004c00f0ede003c3898011001e00340058003055e00a448c8009000209cc0f780790a961f4401187a1013e052a008c00f00161afa007c00d0016000c157802912320c8c004800f00221b0c35686b7148e041c03f807700561a1c04382e50182036c07c40118002000c00682af00520c8c004801102621dcc38582e5010201dc08f401180060abc0148009000204ac54282c7016a01fa007c71b02ee1b1a005c00305720392003c001000d00260008068800f0144075400381aa001c0018159001e1dbc0098697028a003c00181590e1600343bb8001001203540038011022e0624005807e8023003c00181590e16000433a8107028a00343bb800901aa001c052807f077e030c00581ff04d6005400b8011005209cc172814d078a0d4433c87e502ba02540fa815a8023004409488328017191433a86b7010200a400a8197001603e2009c2f9118a09da007c0d5000e004c00681170012000c0ac800100d2062400a807f002e062c2f385b9003205c400740198d7e05e438940138012000c06a80070002029403f801300d2030c006835501aa001c00a8017031617a42f3856d0b7202441e9806b0051005e0e081d51062))) (q (ReplayFast.packedGroup 3 0x237c00789230ac615a42f584ff002a28bc07881370061005e08380370ade00ca009c00305720004005800507de122c006834d01c60eb400e8009055e00a4003866b0e2e1c4c0be81850182074422d8483085a1794147840708890016000800300120abc0148007002619ac002870a802700040018009055e00a400380130d021dcc002c0050029004e00182af00520024003800103a2004c34286250ce219f433a801505ca019400640138182237c2b5852d006e22d43b740118002000c00482af00520ae434686a30c5e04bc08f800f80060abc014800b0012122c1f7800d08b607bc019834d090601f2005c0090006) (q (ReplayFast.packedGroup 1 0x44006801d00260014340801502860b9407c831313d100160048005001a004c0f78003055e00a4139836b000e030400b864f0eaa1e740e8845b0906) (ReplayFast.packedGroup 0 0xe50016217c00583c90012000c15780290002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1723844 : (runProg 6 (evenMask 217) (s1723844,get4 s1723844 0) p1723844).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H4 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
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
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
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
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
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
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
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
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3213 := (m.upC 62 0 [63, 60, 54] (by decide))
  have Z3214 := (m.upC 62 0 [63, 60, 46] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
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
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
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
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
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
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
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
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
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
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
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
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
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
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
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
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  intro h28 h44 h58 h60 h118 h120 h122 h123 h124 h126 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u54 := (R u118 Z2753 118)
  have u117 := (R u126 (R u120 (R u118 Z2781 118) 120) 126)
  have u114 := (R u126 (R u120 (R u118 Z2790 118) 120) 126)
  have u102 := (R u126 (R u120 (R u118 Z2793 118) 120) 126)
  have u86 := (R u126 (R u120 (R u118 Z2794 118) 120) 126)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u59 := (R u123 Z2999 123)
  have u127 := (R u124 (R u123 (R u121 Z3026 121) 123) 124)
  have u115 := (R u124 (R u123 (R u121 Z3027 121) 123) 124)
  have u107 := (R u124 (R u123 (R u121 Z3028 121) 123) 124)
  have u91 := (R u124 (R u123 (R u121 Z3029 121) 123) 124)
  have u62 := (R u126 Z3158 126)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s1723844 := ⟨⟨⟨⟨⟨(R u1 Z5 1),Z971,Z2299,Z3830⟩,⟨(R u71 Z319 71),(R u57 Z1253 57),Z2650,(R Z3954 u114 114)⟩,⟨Z497,Z1554,Z3337,(R Z4033 u127 127)⟩,⟨Z769,Z1867,Z3596,Z4118⟩⟩,⟨⟨(R u1 Z38 1),Z1023,(R u126 Z2371 126),Z3885⟩,⟨(R u71 Z366 71),(R (R Z1363 u28 28) u59 59),(R Z2830 u56 56),Z3973⟩,⟨Z586,(R (R Z1605 u91 91) u127 127),Z3425,Z4052⟩,⟨Z798,(R u37 (R u7 Z1971 7) 37),Z3658,(R (R Z4146 u107 107) u127 127)⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R u7 Z1145 7),Z2444,Z3909⟩,⟨Z452,Z1447,(R u124 (R u123 Z3088 123) 124),Z3992⟩,⟨Z644,(R Z1658 u128 128),Z3477,(R Z4071 u107 107)⟩,⟨Z864,(R u57 Z2070 57),Z3719,Z864⟩⟩,⟨⟨Z179,(R Z1205 u56 56),(R u57 Z2499 57),(R Z3938 u127 127)⟩,⟨Z478,Z1512,Z3231,(R (R Z4011 u86 86) u114 114)⟩,⟨(R u7 Z722 7),(R (R Z1761 u102 102) u114 114),Z3550,(R Z4093 u115 115)⟩,⟨(R (R Z913 u86 86) u114 114),Z2185,Z3776,(R (R Z913 u86 86) u114 114)⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),Z982,Z2330,Z3840⟩,⟨(R u71 Z327 71),(R (R Z1311 u28 28) u58 58),(R (R Z2668 u56 56) u60 60),(R Z3961 u86 86)⟩,⟨Z509,Z1560,Z3351,(R Z4037 u91 91)⟩,⟨Z773,(R u37 Z1874 37),Z3615,(R Z4122 u115 115)⟩⟩,⟨⟨(R u1 Z45 1),(R Z1046 u5 5),Z2383,Z3897⟩,⟨(R u71 Z370 71),(R Z1367 u59 59),(R u120 (R u118 Z2898 118) 120),(R Z3980 u86 86)⟩,⟨Z594,Z1626,Z3434,Z4056⟩,⟨Z804,(R u101 (R u71 Z1997 71) 101),Z3670,(R (R Z4153 u114 114) u115 115)⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R u71 Z1165 71),Z2459,Z3920⟩,⟨Z456,Z1473,(R u57 Z3118 57),(R Z3999 u86 86)⟩,⟨Z667,(R u37 (R u1 Z1678 1) 37),Z3506,(R Z4078 u127 127)⟩,⟨Z873,Z2117,Z3733,Z873⟩⟩,⟨⟨Z186,(R u120 Z1217 120),(R (R Z2563 u54 54) u58 58),Z3942⟩,⟨Z482,Z1527,(R Z3236 u59 59),Z4018⟩,⟨(R u71 Z736 71),(R (R Z1817 u107 107) u115 115),Z3568,Z4103⟩,⟨Z919,(R (R Z2194 u44 44) u59 59),Z3783,Z919⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z995 u28 28),Z2342,Z3866⟩,⟨(R u71 Z332 71),Z1326,(R u124 Z2693 124),Z3965⟩,⟨(R (R Z545 u91 91) u107 107),Z1565,Z3384,(R Z4041 u91 91)⟩,⟨Z777,(R u101 Z1898 101),Z3620,(R Z4132 u107 107)⟩⟩,⟨⟨(R u65 Z65 65),Z1087,Z2392,(R Z3901 u86 86)⟩,⟨Z410,Z1434,(R u57 Z2924 57),Z3984⟩,⟨Z598,Z1630,Z3443,(R Z4060 u115 115)⟩,⟨Z810,Z2026,Z3707,Z810⟩⟩,⟨⟨Z156,(R u71 Z1175 71),Z2479,(R Z3924 u107 107)⟩,⟨Z460,Z1500,(R (R u126 (R (R Z3207 u122 122) u125 125) 126) u128 128),(R Z4003 u86 86)⟩,⟨Z678,Z1723,Z3512,Z4085⟩,⟨Z879,(R (R Z2141 u44 44) u58 58),Z3758,Z879⟩⟩,⟨⟨Z247,(R Z1229 u86 86),Z2610,Z3946⟩,⟨Z486,(R u126 Z1533 126),Z3321,Z4022⟩,⟨(R u71 Z749 71),Z1831,Z3574,Z4107⟩,⟨Z928,(R u124 Z2265 124),Z3791,Z928⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z1018,(R u126 Z2361 126),Z3881⟩,⟨(R u7 Z341 7),(R (R Z1339 u89 89) u122 122),Z2817,Z3969⟩,⟨(R (R Z569 u28 28) u44 44),Z1572,Z3390,(R (R Z4045 u91 91) u115 115)⟩,⟨Z790,(R u37 Z1909 37),Z3652,(R Z4139 u127 127)⟩⟩,⟨⟨(R u65 Z71 65),(R u7 Z1132 7),Z2406,(R Z3905 u91 91)⟩,⟨Z443,(R u124 Z1438 124),(R u57 Z2928 57),Z3988⟩,⟨Z609,(R Z1654 u128 128),Z3452,Z4067⟩,⟨(R u1 Z823 1),(R u120 Z2056 120),Z3713,(R u1 Z823 1)⟩⟩,⟨⟨Z160,Z1193,(R Z2487 u128 128),(R Z3928 u114 114)⟩,⟨Z472,Z1505,Z3220,(R Z4007 u86 86)⟩,⟨Z704,Z1728,Z3528,Z4089⟩,⟨Z884,(R (R Z2164 u105 105) u122 122),Z3763,Z884⟩⟩,⟨⟨(R u7 Z303 7),(R u57 Z1245 57),(R Z2618 u59 59),Z3950⟩,⟨Z492,(R u126 Z1542 126),Z3327,(R Z4026 u107 107)⟩,⟨Z761,Z1856,Z3579,Z4114⟩,⟨Z940,(R u124 Z2269 124),Z3822,Z940⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z6 1),Z973,(R u101 Z2304 101),Z3833⟩,⟨(R u71 Z320 71),Z1288,Z2651,(R Z3955 u115 115)⟩,⟨Z499,Z1557,Z3338,(R Z4034 u91 91)⟩,⟨Z770,Z1868,Z3602,Z4119⟩⟩,⟨⟨(R u1 Z39 1),Z1025,(R u126 Z2374 126),Z3886⟩,⟨(R u71 Z367 71),(R (R Z1364 u28 28) u59 59),(R (R (R Z2858 u115 115) u117 117) u127 127),(R Z3974 u114 114)⟩,⟨Z587,Z1606,Z3427,Z4053⟩,⟨Z800,(R u37 (R u7 Z1973 7) 37),Z3660,(R Z4147 u114 114)⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R u7 Z1146 7),(R Z2456 u44 44),Z3910⟩,⟨Z453,Z1469,(R (R u124 (R Z3104 u122 122) 124) u128 128),(R Z3993 u114 114)⟩,⟨(R Z647 u69 69),(R u37 (R u1 Z1666 1) 37),Z3479,Z4072⟩,⟨Z866,(R u57 Z2074 57),Z3721,Z866⟩⟩,⟨⟨Z181,(R Z1206 u56 56),(R u57 Z2503 57),Z3939⟩,⟨Z479,Z1514,(R Z3232 u59 59),(R (R Z4012 u86 86) u115 115)⟩,⟨(R u7 Z723 7),(R (R Z1763 u102 102) u114 114),Z3563,(R Z4094 u115 115)⟩,⟨(R (R Z915 u86 86) u114 114),Z2188,Z3778,(R (R Z915 u86 86) u114 114)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R Z991 u28 28),Z2333,Z3841⟩,⟨(R u71 Z328 71),(R (R Z1312 u28 28) u58 58),(R u124 (R u120 Z2690 120) 124),Z3962⟩,⟨Z512,Z1562,Z3357,(R Z4038 u91 91)⟩,⟨Z774,(R u37 Z1883 37),Z3616,(R Z4123 u115 115)⟩⟩,⟨⟨Z61,(R (R (R Z1072 u69 69) u86 86) u117 117),Z2385,Z3898⟩,⟨Z387,Z1431,(R u120 Z2904 120),Z3981⟩,⟨Z595,(R Z1627 u28 28),Z3436,(R Z4057 u107 107)⟩,⟨Z805,(R u101 (R u71 Z2000 71) 101),Z3689,(R (R Z4157 u114 114) u127 127)⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R u71 Z1169 71),(R Z2460 u44 44),Z3921⟩,⟨Z457,(R (R Z1495 u89 89) u125 125),(R u57 Z3123 57),(R (R Z4000 u86 86) u91 91)⟩,⟨Z668,(R u101 (R u65 Z1692 65) 101),Z3508,Z4079⟩,⟨Z875,Z2126,Z3752,Z875⟩⟩,⟨⟨Z188,(R u120 Z1226 120),(R Z2565 u58 58),(R Z3943 u91 91)⟩,⟨Z483,Z1529,(R Z3237 u59 59),Z4019⟩,⟨(R u71 Z739 71),Z1818,Z3569,Z4104⟩,⟨Z921,(R (R Z2195 u44 44) u59 59),Z3784,Z921⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z996 u28 28),Z2344,Z3868⟩,⟨(R u71 (R Z333 u69 69) 71),(R (R Z1336 u89 89) u122 122),(R u37 Z2714 37),Z3966⟩,⟨Z546,Z1566,Z3385,(R (R Z4042 u91 91) u107 107)⟩,⟨Z778,(R (R (R u101 (R Z1904 u69 69) 101) u102 102) u117 117),Z3644,Z4133⟩⟩,⟨⟨(R u65 Z67 65),(R Z1098 u54 54),Z2394,(R Z3902 u86 86)⟩,⟨(R u65 Z415 65),(R u124 Z1435 124),(R u57 Z2925 57),Z3985⟩,⟨Z599,(R Z1631 u28 28),Z3445,(R Z4064 u127 127)⟩,⟨Z811,Z2029,Z3708,Z811⟩⟩,⟨⟨Z157,Z1182,(R Z2482 u128 128),Z3925⟩,⟨Z467,Z1501,Z3213,(R Z4004 u86 86)⟩,⟨Z685,Z1724,Z3515,Z4086⟩,⟨Z880,(R (R Z2143 u44 44) u58 58),Z3759,Z880⟩⟩,⟨⟨Z261,(R u57 Z1239 57),Z2613,Z3947⟩,⟨Z487,(R u126 Z1536 126),Z3322,Z4023⟩,⟨(R u71 Z751 71),(R Z1839 u44 44),Z3575,(R Z4108 u114 114)⟩,⟨Z932,(R u124 Z2266 124),Z3792,Z932⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1020,(R u126 Z2365 126),Z3882⟩,⟨(R u7 Z344 7),(R Z1340 u122 122),Z2821,Z3970⟩,⟨(R (R Z570 u28 28) u44 44),Z1581,Z3401,(R (R Z4049 u91 91) u127 127)⟩,⟨Z794,(R u37 Z1910 37),Z3653,(R Z4140 u107 107)⟩⟩,⟨⟨Z87,(R u7 Z1135 7),Z2435,(R Z3906 u91 91)⟩,⟨Z444,(R u124 Z1439 124),(R (R (R u57 Z2929 57) u58 58) u59 59),Z3989⟩,⟨(R Z621 u5 5),(R Z1655 u128 128),Z3454,Z4068⟩,⟨Z833,(R u120 Z2057 120),Z3715,Z833⟩⟩,⟨⟨Z161,Z1194,(R u57 Z2490 57),(R Z3929 u115 115)⟩,⟨Z473,Z1506,Z3221,(R Z4008 u86 86)⟩,⟨(R u7 Z710 7),Z1729,Z3530,Z4090⟩,⟨Z892,(R (R Z2166 u105 105) u122 122),Z3764,Z892⟩⟩,⟨⟨(R u7 Z304 7),(R u57 Z1248 57),(R Z2619 u59 59),Z3951⟩,⟨Z493,(R u126 Z1545 126),Z3328,Z4027⟩,⟨Z764,Z1857,Z3589,Z4115⟩,⟨Z943,(R Z2271 u107 107),Z3823,Z943⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z976,(R u101 Z2311 101),Z3835⟩,⟨(R u71 Z321 71),(R Z1309 u28 28),Z2657,(R Z3959 u127 127)⟩,⟨Z500,Z1558,Z3339,(R Z4035 u91 91)⟩,⟨Z771,Z1869,Z3613,(R Z4120 u114 114)⟩⟩,⟨⟨(R u1 Z42 1),Z1028,(R Z2377 u102 102),Z3895⟩,⟨(R u71 Z368 71),(R (R Z1365 u28 28) u59 59),(R u120 (R u118 Z2888 118) 120),(R Z3975 u115 115)⟩,⟨Z590,Z1614,Z3432,Z4054⟩,⟨Z801,(R u37 (R u7 Z1974 7) 37),Z3663,(R Z4148 u115 115)⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R u7 Z1148 7),(R Z2457 u44 44),Z3915⟩,⟨Z454,Z1470,(R u57 Z3116 57),(R Z3994 u115 115)⟩,⟨Z652,(R u37 (R u1 Z1672 1) 37),Z3501,(R Z4073 u114 114)⟩,⟨Z869,(R u57 Z2076 57),Z3722,Z869⟩⟩,⟨⟨Z183,Z1213,Z2511,Z3940⟩,⟨Z480,Z1517,(R Z3233 u59 59),(R (R Z4016 u86 86) u127 127)⟩,⟨(R u7 Z725 7),Z1773,Z3564,(R Z4101 u127 127)⟩,⟨(R (R Z916 u86 86) u114 114),(R (R Z2191 u44 44) u59 59),Z3780,(R (R Z916 u86 86) u114 114)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R Z992 u28 28),Z2336,Z3854⟩,⟨(R u71 Z330 71),(R Z1313 u58 58),(R u124 (R u120 Z2691 120) 124),(R Z3963 u91 91)⟩,⟨Z515,Z1563,Z3359,(R Z4039 u91 91)⟩,⟨Z775,(R u37 (R Z1888 u5 5) 37),Z3618,(R Z4130 u127 127)⟩⟩,⟨⟨(R u65 Z63 65),(R (R (R Z1073 u69 69) u86 86) u117 117),Z2388,Z3899⟩,⟨(R u1 Z392 1),Z1432,(R (R u120 Z2910 120) u128 128),(R Z3982 u91 91)⟩,⟨Z596,(R Z1628 u28 28),Z3437,Z4058⟩,⟨Z806,Z2011,Z3690,(R (R Z4161 u115 115) u127 127)⟩⟩,⟨⟨Z141,(R u71 Z1172 71),(R Z2461 u44 44),Z3922⟩,⟨Z458,(R (R Z1496 u89 89) u125 125),(R u57 Z3124 57),(R Z4001 u86 86)⟩,⟨Z673,(R u101 (R u65 Z1698 65) 101),Z3509,Z4080⟩,⟨Z877,(R (R Z2138 u44 44) u58 58),Z3754,Z877⟩⟩,⟨⟨Z189,(R u120 Z1227 120),(R (R Z2566 u54 54) u58 58),Z3944⟩,⟨Z484,(R u126 Z1530 126),Z3274,Z4020⟩,⟨(R u71 Z740 71),Z1819,Z3570,Z4105⟩,⟨Z922,(R u124 Z2261 124),Z3786,Z922⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1008,Z2356,Z3875⟩,⟨(R u7 Z339 7),(R (R Z1337 u89 89) u122 122),(R u37 Z2716 37),Z3967⟩,⟨Z548,Z1569,Z3386,(R Z4043 u91 91)⟩,⟨Z779,(R u37 Z1906 37),Z3645,(R Z4134 u114 114)⟩⟩,⟨⟨(R u65 Z69 65),(R Z1102 u54 54),Z2401,Z3903⟩,⟨(R u65 Z418 65),(R u124 Z1436 124),(R u57 Z2926 57),Z3986⟩,⟨Z602,(R Z1632 u28 28),Z3446,Z4065⟩,⟨(R u1 Z814 1),(R Z2034 u56 56),Z3710,(R u1 Z814 1)⟩⟩,⟨⟨Z158,Z1184,(R Z2484 u128 128),Z3926⟩,⟨Z469,Z1502,Z3214,(R Z4005 u86 86)⟩,⟨Z690,Z1726,Z3519,(R Z4087 u107 107)⟩,⟨Z882,Z2156,Z3760,Z882⟩⟩,⟨⟨Z264,(R u57 Z1242 57),(R Z2615 u59 59),Z3948⟩,⟨Z488,Z1538,Z3323,Z4024⟩,⟨Z758,(R Z1842 u44 44),Z3577,(R Z4109 u115 115)⟩,⟨Z935,Z2267,Z3794,Z935⟩⟩⟩,⟨⟨⟨Z35,Z1021,(R u126 Z2367 126),Z3883⟩,⟨(R u71 Z361 71),Z1353,Z2824,Z3971⟩,⟨(R (R Z571 u28 28) u44 44),Z1582,Z3408,Z4050⟩,⟨Z796,(R u37 Z1912 37),Z3654,(R (R Z4141 u107 107) u114 114)⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R u7 Z1137 7),Z2437,Z3907⟩,⟨Z446,(R u124 Z1440 124),(R u124 (R u123 Z3086 123) 124),Z3990⟩,⟨(R Z625 u5 5),(R Z1656 u128 128),Z3456,Z4069⟩,⟨(R u65 Z840 65),(R Z2059 u102 102),Z3716,(R u65 Z840 65)⟩⟩,⟨⟨Z162,Z1196,(R u57 Z2493 57),(R Z3930 u115 115)⟩,⟨Z476,Z1508,Z3225,(R (R Z4009 u86 86) u107 107)⟩,⟨(R u7 Z713 7),Z1732,Z3531,(R Z4091 u114 114)⟩,⟨Z904,(R (R Z2167 u105 105) u122 122),Z3769,Z904⟩⟩,⟨⟨(R u7 Z314 7),(R u57 Z1250 57),(R Z2620 u59 59),(R Z3952 u107 107)⟩,⟨Z494,(R Z1547 u86 86),Z3333,(R Z4028 u114 114)⟩,⟨Z765,Z1862,Z3591,(R Z4116 u107 107)⟩,⟨(R (R Z969 u91 91) u115 115),Z2276,Z3824,(R (R Z969 u91 91) u115 115)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z977,Z2329,Z3837⟩,⟨(R u71 Z322 71),(R (R Z1310 u28 28) u58 58),Z2663,Z3960⟩,⟨Z503,Z1559,Z3341,(R Z4036 u91 91)⟩,⟨Z772,Z1870,Z3614,(R Z4121 u114 114)⟩⟩,⟨⟨(R u1 Z43 1),Z1032,Z2382,Z3896⟩,⟨(R u71 Z369 71),(R (R Z1366 u28 28) u59 59),(R u120 (R u118 Z2897 118) 120),(R Z3979 u127 127)⟩,⟨Z593,Z1616,Z3433,Z4055⟩,⟨Z803,(R u101 (R u71 Z1988 71) 101),Z3665,(R Z4152 u127 127)⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R u71 Z1163 71),(R Z2458 u44 44),Z3916⟩,⟨Z455,Z1472,(R u57 Z3117 57),(R Z3998 u127 127)⟩,⟨Z665,(R u37 (R u1 Z1677 1) 37),Z3505,(R Z4074 u115 115)⟩,⟨Z871,(R u57 Z2080 57),Z3724,Z871⟩⟩,⟨⟨Z184,(R u120 Z1215 120),(R (R Z2562 u54 54) u58 58),(R Z3941 u86 86)⟩,⟨Z481,(R Z1525 u62 62),(R Z3234 u59 59),(R Z4017 u91 91)⟩,⟨(R u71 Z733 71),Z1787,Z3566,(R Z4102 u127 127)⟩,⟨Z917,(R (R Z2193 u44 44) u59 59),Z3782,Z917⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z994 u28 28),Z2340,Z3861⟩,⟨(R u71 Z331 71),(R (R Z1314 u28 28) u58 58),(R u120 Z2692 120),Z3964⟩,⟨Z519,Z1564,Z3382,(R Z4040 u91 91)⟩,⟨Z776,(R u101 Z1895 101),Z3619,(R Z4131 u127 127)⟩⟩,⟨⟨(R u65 Z64 65),Z1077,Z2389,Z3900⟩,⟨(R u1 Z398 1),(R u124 Z1433 124),(R u57 Z2923 57),Z3983⟩,⟨Z597,(R Z1629 u28 28),Z3439,(R Z4059 u114 114)⟩,⟨Z807,Z2022,Z3696,Z807⟩⟩,⟨⟨Z155,(R u71 Z1174 71),Z2474,(R Z3923 u107 107)⟩,⟨Z459,(R (R Z1498 u89 89) u125 125),(R u126 (R u118 Z3204 118) 126),(R Z4002 u86 86)⟩,⟨Z675,Z1712,Z3510,Z4084⟩,⟨Z878,(R (R Z2140 u44 44) u58 58),Z3756,Z878⟩⟩,⟨⟨Z190,(R u120 Z1228 120),(R (R Z2567 u54 54) u58 58),Z3945⟩,⟨Z485,Z1532,Z3319,Z4021⟩,⟨(R u71 Z748 71),Z1822,Z3572,(R Z4106 u107 107)⟩,⟨Z926,(R u124 Z2263 124),Z3789,Z926⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1013,(R u126 Z2358 126),Z3880⟩,⟨(R u7 Z340 7),(R (R Z1338 u89 89) u122 122),Z2806,Z3968⟩,⟨(R Z567 u28 28),Z1571,Z3388,(R (R Z4044 u91 91) u114 114)⟩,⟨Z787,(R u37 Z1907 37),Z3651,(R Z4135 u115 115)⟩⟩,⟨⟨(R u65 Z70 65),Z1129,Z2404,Z3904⟩,⟨Z440,Z1437,(R u57 Z2927 57),Z3987⟩,⟨Z605,Z1644,Z3449,Z4066⟩,⟨(R u1 Z817 1),(R u120 Z2054 120),Z3712,(R u1 Z817 1)⟩⟩,⟨⟨Z159,Z1187,(R Z2486 u128 128),(R Z3927 u114 114)⟩,⟨Z470,Z1503,Z3219,(R Z4006 u86 86)⟩,⟨Z700,Z1727,Z3524,(R Z4088 u107 107)⟩,⟨Z883,Z2161,Z3762,Z883⟩⟩,⟨⟨(R (R (R Z296 u69 69) u86 86) u102 102),(R u57 Z1244 57),(R Z2616 u59 59),Z3949⟩,⟨Z489,(R u126 Z1539 126),Z3325,Z4025⟩,⟨Z759,(R Z1843 u44 44),Z3578,(R Z4113 u127 127)⟩,⟨Z938,(R u124 Z2268 124),Z3820,Z938⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1022,Z2368,Z3884⟩,⟨(R u71 Z365 71),Z1355,(R Z2829 u56 56),(R Z3972 u107 107)⟩,⟨(R (R Z572 u28 28) u44 44),(R (R Z1604 u91 91) u127 127),Z3424,Z4051⟩,⟨Z797,(R u37 (R u7 Z1962 7) 37),Z3656,(R (R Z4142 u107 107) u115 115)⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R u7 Z1139 7),Z2439,Z3908⟩,⟨Z450,(R Z1441 u91 91),(R u124 (R u123 Z3087 123) 124),(R Z3991 u107 107)⟩,⟨Z635,(R Z1657 u128 128),Z3469,Z4070⟩,⟨(R u65 Z843 65),(R u57 Z2067 57),Z3718,(R u65 Z843 65)⟩⟩,⟨⟨Z164,Z1199,(R u57 Z2497 57),(R Z3937 u127 127)⟩,⟨Z477,Z1511,Z3226,(R Z4010 u86 86)⟩,⟨(R u7 Z716 7),Z1753,Z3534,(R Z4092 u114 114)⟩,⟨(R (R Z912 u86 86) u114 114),(R Z2169 u122 122),Z3775,(R (R Z912 u86 86) u114 114)⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R u57 Z1251 57),Z2647,Z3953⟩,⟨Z496,Z1553,Z3335,(R Z4029 u115 115)⟩,⟨Z768,Z1865,Z3593,(R Z4117 u107 107)⟩,⟨Z970,(R u37 Z2291 37),Z3825,Z970⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1723844 ok1723844)
