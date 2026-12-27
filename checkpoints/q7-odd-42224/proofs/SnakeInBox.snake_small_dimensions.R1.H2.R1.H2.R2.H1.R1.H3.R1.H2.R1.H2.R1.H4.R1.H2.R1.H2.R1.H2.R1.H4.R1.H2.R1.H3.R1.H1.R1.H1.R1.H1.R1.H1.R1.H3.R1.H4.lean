import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s2446799 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 125356540198966) (lf 155653) (lf 155653)) (lf 11879702697) (lf 1810525) (lf 2089201)) (node (node (lf 2214731785) (lf 16913129596) (lf 2214731785) (lf 2214731785)) (lf 139100906021037) (lf 1044961022799544484) (lf 3490121)) (node (lf 981886983952621714) (lf 98531217785703672605851654) (lf 16040960235) (lf 3506553)) (node (lf 56628540137507) (lf 101553901283135817486237712) (lf 13651140118577370775602) (lf 125354526933016))) (node (node (node (lf 13221568645) (lf 131953878499386) (lf 13221568645) (lf 13221568645)) (lf 1466531) (lf 8265136760400524181660) (lf 3416479)) (node (node (lf 10537345171) (lf 138552827412566) (lf 10537345171) (lf 10537345171)) (lf 11732412989545260630046) (lf 1908841) (lf 3473749)) (node (lf 14966579351) (lf 8560262142083443769540) (lf 68726792429645) (lf 3506559)) (node (lf 3288670245) (lf 14698569875) (lf 7986798647) (lf 14362574934))) (node (node (node (lf 22541666230281) (lf 15436636262) (lf 22541666230281) (lf 22541666230281)) (lf 105015642742935) (lf 1585320401457348640) (lf 3326235)) (node (node (lf 954848893111255172) (lf 139653412798566) (lf 954848893111255172) (lf 954848893111255172)) (lf 1548465) (lf 57731139051561) (lf 3514795)) (node (lf 11208532131) (lf 1794243) (lf 1957999) (lf 13422878792)) (node (lf 102815948431523) (lf 12618104422856248573974) (lf 16980599019) (lf 116559507521576))) (node (node (node (lf 112711552966797) (lf 138551887888456) (lf 112711552966797) (lf 112711552966797)) (lf 9224227824150620029098) (lf 8634112179769926238370) (lf 3359035)) (node (lf 1253401) (lf 55531042086981) (lf 132506789388457) (lf 3342703)) (node (lf 11611185315) (lf 663631) (lf 13577312605488510992432) (lf 16912539772)) (node (lf 7449468971) (lf 136904298930389) (lf 139105067180221) (lf 117659287601196)))) (node (node (node (node (lf 1335429) (lf 138550679928886) (lf 1335429) (lf 1335429)) (lf 11879686289) (lf 53332555767885) (lf 2072817)) (node (node (lf 5436088337) (lf 123159530176596) (lf 5436088337) (lf 5436088337)) (lf 12684992669) (lf 57731273482311) (lf 3260747)) (node (lf 6375612447) (lf 8486430125394151096454) (lf 1941613) (lf 3375485)) (node (lf 100616656707747) (lf 8855446076609906966728) (lf 1859795) (lf 138548666662936))) (node (node (node (lf 1613957) (lf 13422362691) (lf 1613957) (lf 1613957)) (lf 12282388627) (lf 1826911) (lf 3211529)) (node (node (lf 14295474323) (lf 131956428636256) (lf 14295474323) (lf 14295474323)) (lf 17114325179) (lf 57731273498665) (lf 3424599)) (node (lf 53328528744465) (lf 8560262142083443769480) (lf 139104127639781) (lf 1277959)) (node (lf 92919941079177) (lf 1531274456545771588) (lf 16712016089) (lf 16107405424))) (node (node (node (lf 79791760533807327459983364) (lf 16912449603) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 104465886920854) (lf 8302034753247350751392) (lf 3227941)) (node (node (lf 47832446984211) (lf 138555109113976) (lf 47832446984211) (lf 47832446984211)) (lf 680003) (lf 66527500509225) (lf 3457381)) (node (lf 11476983971) (lf 1679437) (lf 62129856897071) (lf 14228185172)) (node (lf 26941055131685) (lf 999917878962176150) (lf 16846250171) (lf 126455112319016))) (node (node (node (lf 647215) (lf 14362001487) (lf 647215) (lf 647215)) (lf 9224227823600260169882) (lf 59930430971973) (lf 3326269)) (node (lf 10268893321) (lf 117111747322053) (lf 136905372803273) (lf 3457393)) (node (lf 125905692598437) (lf 1712335) (lf 16175194289) (lf 92369177608216)) (node (lf 11745452199) (lf 136904298930377) (lf 69826438225983) (lf 136350985551916)))) (node (node (node (node (lf 1335443) (lf 109963645616186) (lf 1335443) (lf 1335443)) (lf 132503030800529) (lf 12839492372788973043788) (lf 1974497)) (node (node (lf 14027071633) (lf 136353669906516) (lf 14027071633) (lf 14027071633)) (lf 16980091053) (lf 108203214782563847118569510) (lf 3178833)) (node (lf 6375596055) (lf 12101532530700077023300) (lf 68726792478821) (lf 3473789)) (node (lf 127005875314855) (lf 6107603027) (lf 8523817079) (lf 12215091254))) (node (node (node (lf 188423) (lf 14227767363) (lf 188423) (lf 188423)) (lf 1548453) (lf 53332690001951) (lf 3211535)) (node (node (lf 14295474329) (lf 126459138850916) (lf 14295474329) (lf 14295474329)) (lf 105015911309487) (lf 66527500755017) (lf 3359067)) (node (lf 10805813393) (lf 876623) (lf 139104396091597) (lf 11543830572)) (node (lf 1044931881915957384) (lf 119311307530437) (lf 8389615723) (lf 94569274638376))) (node (node (node (lf 110511187435657) (lf 13422420040) (lf 110511187435657) (lf 110511187435657)) (lf 8120623129) (lf 6778806307) (lf 3522857)) (node (lf 100615985504407) (lf 1728707) (lf 136905372803303) (lf 3424615)) (node (lf 55528088969251) (lf 7315497029) (lf 110620845065368920025317422) (lf 15033491552)) (node (lf 33538124849165) (lf 119311441764553) (lf 68726792364093) (lf 139649252048936))) (node (node (node (lf 1433745) (lf 15302516836) (lf 1433745) (lf 1433745)) (lf 1548475) (lf 13134568224772871192612) (lf 3178821)) (node (lf 972865490711134344) (lf 125908377247941) (lf 9150666052579048063176) (lf 3359091)) (node (lf 11611185285) (lf 1712209) (lf 8892402629997261095088) (lf 10201096216)) (node (lf 1450033) (lf 9150593986187843240136) (lf 14093884496544365527102) (lf 12214362166)))) (node (node (node (node (lf 4630618117) (lf 117660227125306) (lf 4630618117) (lf 4630618117)) (lf 3959840803) (lf 123709890863261) (lf 3252619)) (node (node (lf 1269907) (lf 125358687682646) (lf 1269907) (lf 1269907)) (lf 69823216705583) (lf 1071984270166999206) (lf 3342673)) (node (lf 14966595743) (lf 12101532530700077006856) (lf 62129722662957) (lf 3383707)) (node (lf 8486285992611741450374) (lf 14698586323) (lf 8523800679) (lf 13423050824))) (node (node (node (lf 1237127) (lf 15033172035) (lf 1237127) (lf 1237127)) (lf 4228309015) (lf 105784551419033653416149022) (lf 3326223)) (node (node (lf 1286277) (lf 139653278580836) (lf 1286277) (lf 1286277)) (lf 12819341489) (lf 62129454227529) (lf 3375457)) (node (lf 15100813465) (lf 1794253) (lf 139104127590573) (lf 12483354682)) (node (lf 58827831877675) (lf 1761367) (lf 8523833435) (lf 13087604776))) (node (node (node (lf 7379382255801213173892) (lf 123158724870216) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 94905178124558541550665770) (lf 15772459235) (lf 3522861)) (node (lf 118209782145171) (lf 55530505183301) (lf 136904835915945) (lf 3441003)) (node (lf 55528357404677) (lf 14027432133) (lf 62129856946257) (lf 16107233392)) (node (lf 97318390292645) (lf 123709622509721) (lf 14020088513050138345532) (lf 109962706092076))) (node (node (node (lf 1695919) (lf 16107823216) (lf 1695919) (lf 1695919)) (lf 12685107373) (lf 128108474179749) (lf 3342663)) (node (lf 1270064576834289691) (lf 8412670172895966150788) (lf 1925227) (lf 3408249)) (node (lf 1368103) (lf 53331750363153) (lf 1007715) (lf 13892780056)) (node (lf 62125695672337) (lf 104576584825608357357961242) (lf 17114587327) (lf 13893025846))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 126456051843126) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 132503030849705) (lf 53332555817045) (lf 2089185)) (node (node (lf 3288473609) (lf 17046683727) (lf 3288473609) (lf 3288473609)) (lf 1548461) (lf 1062975421309026468) (lf 3162443)) (node (lf 8117414157133615939724) (lf 98531217821735768159698950) (lf 16040943843) (lf 3539321)) (node (lf 56628540203047) (lf 132506252353737) (lf 2056419) (lf 126454038577176))) (node (node (node (lf 1155205) (lf 136351925076026) (lf 1155205) (lf 1155205)) (lf 1466515) (lf 9298167940976811344028) (lf 3449251)) (node (node (lf 1253523) (lf 139652339056726) (lf 1253523) (lf 1253523)) (lf 12819325111) (lf 62129454243941) (lf 3490133)) (node (lf 14966841503) (lf 7969930299079227113608) (lf 68726792429613) (lf 3539327)) (node (lf 26940786647049) (lf 8043744303020015894674) (lf 7986667575) (lf 15033663584))) (node (node (node (lf 40134926016521) (lf 16107724912) (lf 40134926016521) (lf 40134926016521)) (lf 104465887019174) (lf 12986944728738600452128) (lf 3178785)) (node (node (lf 1237015) (lf 136355548954736) (lf 1237015) (lf 1237015)) (lf 104466222547104) (lf 66528037642313) (lf 3375461)) (node (lf 11476967587) (lf 1925315) (lf 62129856929895) (lf 1105999)) (node (lf 1053937981860438178) (lf 119311441649815) (lf 16980599003) (lf 117659019165736))) (node (node (node (lf 918828892453707908) (lf 139651399532616) (lf 918828892453707908) (lf 918828892453707908)) (lf 9224227824150620029082) (lf 1876069) (lf 3522875)) (node (lf 2214797335) (lf 55531042021381) (lf 136904835899593) (lf 3375473)) (node (lf 15369281699) (lf 647239) (lf 13577312605488242360368) (lf 17046683655)) (node (lf 7449600047) (lf 123709622493337) (lf 1139548160517701820) (lf 123156845821996)))) (node (node (node (node (lf 1597573) (lf 139650191573046) (lf 1597573) (lf 1597573)) (lf 16174686381) (lf 68725987057749) (lf 2072801)) (node (node (lf 5436219409) (lf 125358553464916) (lf 5436219409) (lf 5436219409)) (lf 16980091053) (lf 108203214782563847118798918) (lf 3293515)) (node (lf 4228112411) (lf 8486466157489704943750) (lf 62129722712165) (lf 3391869)) (node (lf 127004935774371) (lf 8855446076609906966672) (lf 1859763) (lf 139648178307096))) (node (node (node (lf 13221798021) (lf 13423370312) (lf 13221798021) (lf 13221798021)) (lf 12550824099) (lf 53332690034775) (lf 3227913)) (node (node (lf 1745043) (lf 136354475212896) (lf 1745043) (lf 1745043)) (lf 12819292335) (lf 66528037642343) (lf 3473751)) (node (lf 1297054836638023696) (lf 8560262142083443753096) (lf 139104127639725) (lf 1278087)) (node (lf 792726454291169416) (lf 186923151433810) (lf 16712007896) (lf 16644276344))) (node (node (node (lf 92918464454789) (lf 16913031292) (lf 92918464454789) (lf 92918464454789)) (lf 855784546461073558) (lf 1859683) (lf 3211559)) (node (node (lf 47832447049751) (lf 139654620758136) (lf 47832447049751) (lf 47832447049751)) (lf 811075) (lf 136904835916005) (lf 3506533)) (node (lf 15235113123) (lf 5436448837) (lf 69826572574767) (lf 14362001415)) (node (lf 24741897609229) (lf 972895731106496662) (lf 16846119099) (lf 131952670539816))) (node (node (node (lf 9961593105864873607174) (lf 15033172047) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 1548349) (lf 13134568226422340206660) (lf 3277119)) (node (lf 14563877015) (lf 125907840344261) (lf 136905372803241) (lf 3482023)) (node (lf 11342749829) (lf 1695943) (lf 16175177961) (lf 94568200896536)) (node (lf 12819226791) (lf 123709622395033) (lf 14093884496544902529118) (lf 138550008840236)))) (node (node (node (node (lf 1597587) (lf 12482895930) (lf 1597587) (lf 1597587)) (lf 16174686353) (lf 123709890977949) (lf 1144052860462170336)) (node (node (lf 7674638256168252833928) (lf 138552693194836) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 16980091037) (lf 128108608413863) (lf 3211601)) (node (lf 6375858207) (lf 99135754491495030974873608) (lf 59930565189677) (lf 3506557)) (node (lf 127005875298467) (lf 5704933395) (lf 8121147495) (lf 12483526714))) (node (node (node (lf 319495) (lf 14228676692) (lf 319495) (lf 319495)) (lf 12617924772) (lf 69825498701855) (lf 3244303)) (node (node (lf 1253509) (lf 131956697071716) (lf 1253509) (lf 1253509)) (lf 140200551833775) (lf 66527500754985) (lf 3277149)) (node (lf 15100813469) (lf 12175328519692063703106) (lf 139104396091565) (lf 12214255623)) (node (lf 1044931881915941000) (lf 14295916741) (lf 8389615707) (lf 100066832859176))) (node (node (node (lf 110512261177481) (lf 13893173320) (lf 110512261177481) (lf 110512261177481)) (lf 8120508441) (lf 7181492323) (lf 3309867)) (node (lf 118208171548823) (lf 1859779) (lf 132506789404873) (lf 3457383)) (node (lf 55528357404707) (lf 5167947789) (lf 132507192090855) (lf 15301640199)) (node (lf 59927477723173) (lf 136903762043093) (lf 1711436586065690716) (lf 100067101294636))) (node (node (node (lf 1302663) (lf 15435874383) (lf 1302663) (lf 1302663)) (lf 12685107373) (lf 13134568226422339960868) (lf 3227973)) (node (lf 1269787) (lf 125908377182341) (lf 8855486620552901755048) (lf 3391859)) (node (lf 15369347237) (lf 62128917192781) (lf 1007735) (lf 13087473688)) (node (lf 62125695688749) (lf 8265118743802991411352) (lf 14093884494345342271550) (lf 13087719478)))) (node (node (node (node (lf 4630814725) (lf 123157785346106) (lf 4630814725) (lf 4630814725)) (lf 3959840787) (lf 139103053717709) (lf 3285391)) (node (node (lf 1728659) (lf 126458199326806) (lf 1728659) (lf 1728659)) (lf 69823216705567) (lf 1044962122311188646) (lf 3375445)) (node (lf 10671579287) (lf 128107668906183) (lf 68727060930637) (lf 3408255)) (node (lf 8486322024707295297670) (lf 14295916691) (lf 8523800663) (lf 1278031))) (node (node (node (lf 1368199) (lf 15033983072) (lf 1368199) (lf 1368199)) (lf 3691307031) (lf 9371954918371161129118) (lf 3522835)) (node (node (lf 14295474309) (lf 131956831289446) (lf 14295474309) (lf 14295474309)) (lf 1564861) (lf 62129454227497) (lf 3408225)) (node (lf 15100813457) (lf 1925325) (lf 139104127393965) (lf 1105987)) (node (lf 10994736874783114616866) (lf 12618104422856248672326) (lf 8523833403) (lf 109962437656616))) (node (node (node (lf 1207006482650996740) (lf 125357748158536) (lf 1207006482650996740) (lf 1207006482650996740)) (lf 94905178124558541550665754) (lf 15369789603) (lf 3178801)) (node (lf 118209782210711) (lf 55531042054213) (lf 128108608430249) (lf 3211631)) (node (lf 10773096719422698307588) (lf 14832738501) (lf 62129856716849) (lf 16643981319)) (node (lf 8707709976289488486564) (lf 136903762043081) (lf 1711436585126035516) (lf 11543371820))) (node (node (node (lf 927837191354318982) (lf 16643981391) (lf 927837191354318982) (lf 927837191354318982)) (lf 12685107357) (lf 130307497435301) (lf 3408201)) (node (lf 102815008792731) (lf 1630279) (lf 7449976939) (lf 3424633)) (node (lf 56627600613411) (lf 62127843385361) (lf 1007699) (lf 116558433779736)) (node (lf 62125695639569) (lf 14967087323) (lf 2089213) (lf 116560447045686))))) (node (node (node (node (node (lf 1106053) (lf 131953610063926) (lf 1106053) (lf 1106053)) (lf 11879686313) (lf 68725987057755) (lf 16980582641)) (node (node (lf 5435957257) (lf 17047347326) (lf 5435957257) (lf 5435957257)) (lf 1548445) (lf 1062977070777794724) (lf 3195211)) (node (lf 2214846487) (lf 127008023060679) (lf 16846282987) (lf 3187075)) (node (lf 88858040197222780681601030) (lf 123709085524113) (lf 2056403) (lf 131951596797976))) (node (node (node (lf 13221601413) (lf 138550948364346) (lf 13221601413) (lf 13221601413)) (lf 12550856883) (lf 9298167940976811278492) (lf 3514795)) (node (node (lf 14295441555) (lf 125359358771296) (lf 14295441555) (lf 14295441555)) (lf 12819325103) (lf 66527500755045) (lf 3359063)) (node (lf 1318945) (lf 8560226109437932765320) (lf 59930162339885) (lf 10200743943)) (node (lf 89464347790445215167578120) (lf 1744981) (lf 2039929) (lf 15302099044))) (node (node (node (lf 40134926082057) (lf 16643981379) (lf 40134926082057) (lf 40134926082057)) (lf 104465887019158) (lf 1585320401457250336) (lf 3277089)) (node (node (lf 47830433718291) (lf 138554572243056) (lf 47830433718291) (lf 47830433718291)) (lf 565315) (lf 66528037642281) (lf 3391845)) (node (lf 12013838499) (lf 1925339) (lf 69826572574827) (lf 1695879)) (node (lf 1053944579064430763) (lf 118211661586583) (lf 16980598971) (lf 123156577386536))) (node (node (node (lf 647185) (lf 14227767375) (lf 647185) (lf 647185)) (lf 9224227824150619963546) (lf 59930162520133) (lf 3244349)) (node (lf 1261025489527685128) (lf 97926090784102505085681668) (lf 136904835899561) (lf 3408241)) (node (lf 11611218085) (lf 778319) (lf 13577312604388730732592) (lf 17046757502)) (node (lf 11879702699) (lf 136903762026697) (lf 2089087) (lf 125355869110316)))) (node (node (node (node (lf 1204359) (lf 12482797626) (lf 1204359) (lf 1204359)) (lf 11879653521) (lf 68725987057741) (lf 2040049)) (node (node (lf 11879456905) (lf 126458065109076) (lf 11879456905) (lf 11879456905)) (lf 16980091037) (lf 108203214782563847118798886) (lf 3342667)) (node (lf 6375596059) (lf 1646665) (lf 68727060930667) (lf 3416479)) (node (lf 100617059377319) (lf 1728595) (lf 1728691) (lf 11275567144))) (node (node (node (lf 1105927) (lf 1597519) (lf 1105927) (lf 1105927)) (lf 12550824083) (lf 69825498701915) (lf 3178765)) (node (node (lf 10537345157) (lf 138553498501216) (lf 10537345157) (lf 10537345157)) (lf 12819292319) (lf 62129454243913) (lf 3490135)) (node (lf 10805829785) (lf 647245) (lf 139104396091621) (lf 11274616839)) (node (lf 1044931881915957412) (lf 186922681647172) (lf 2056315) (lf 16912711804))) (node (node (node (lf 110512261111941) (lf 17046683715) (lf 110512261111941) (lf 110512261111941)) (lf 3691323417) (lf 6913040483) (lf 3309863)) (node (node (lf 100615582834835) (lf 139654889193596) (lf 100615582834835) (lf 100615582834835)) (lf 1614019) (lf 128108608659657) (lf 3359079)) (node (lf 8338730055520019054755) (lf 6241787981) (lf 69826438324327) (lf 14362402902)) (node (lf 33538393350181) (lf 999917878962077846) (lf 9372081034554964132026) (lf 136350717116456))) (node (node (node (lf 1187975) (lf 15034081376) (lf 1187975) (lf 1187975)) (lf 68723570860077) (lf 13134568226422340206628) (lf 3350935)) (node (lf 119307817394327) (lf 125908377215173) (lf 132506789159081) (lf 3506545)) (node (lf 15369314469) (lf 1827023) (lf 16175177905) (lf 100065759117336)) (node (lf 16040452263) (lf 136904298930329) (lf 14093884496544902529086) (lf 139649520484396)))) (node (node (node (node (lf 1597603) (lf 13893058618) (lf 1597603) (lf 1597603)) (lf 8855234388183685070992) (lf 139103053766869) (lf 3187075)) (node (node (lf 10109185075051814371347) (lf 139652204838996) (lf 10109185075051814371347) (lf 10109185075051814371347)) (lf 1564735) (lf 131407143526599) (lf 3244369)) (node (lf 10805829783) (lf 12101532526851584983048) (lf 68727060930661) (lf 3539325)) (node (lf 127005875364007) (lf 6107619411) (lf 8121147479) (lf 1278019))) (node (node (node (lf 581639) (lf 14362001475) (lf 581639) (lf 581639)) (lf 1499191) (lf 69825364451415) (lf 3260687)) (node (node (lf 14295441541) (lf 136354743648356) (lf 14295441541) (lf 14295441541)) (lf 140200551833759) (lf 57731273269289) (lf 3318163)) (node (lf 10805780625) (lf 1695949) (lf 132507057627309) (lf 12214919222)) (node (lf 58827026571307) (lf 14832836821) (lf 8389615675) (lf 102265856147496))) (node (node (node (lf 110512261243017) (lf 116561655005256) (lf 110512261243017) (lf 110512261243017)) (lf 1531963) (lf 6913024035) (lf 3326251)) (node (lf 118209782161559) (lf 1613893) (lf 132506789404841) (lf 3506535)) (node (lf 55528357437477) (lf 7315628109) (lf 9372026984762365821102) (lf 15301927012)) (node (lf 90673421184014633310388236) (lf 123709622509769) (lf 1711436586065690684) (lf 102266124582956))) (node (node (node (lf 1433735) (lf 15436734566) (lf 1433735) (lf 1433735)) (lf 12685107357) (lf 130307497681061) (lf 3211591)) (node (lf 32437673615379) (lf 7822338331541218279556) (lf 9150666052579047833768) (lf 3252619)) (node (lf 15369281669) (lf 53331750395921) (lf 974947) (lf 109961363914776)) (node (lf 62125695688745) (lf 9150593986187708924056) (lf 17114718431) (lf 109963377180726)))) (node (node (node (node (lf 1122437) (lf 125356808634426) (lf 1122437) (lf 1122437)) (lf 1499315) (lf 121510330736797) (lf 3326211)) (node (node (lf 10403111059) (lf 131955757547606) (lf 10403111059) (lf 10403111059)) (lf 69823216672815) (lf 1071984270166769830) (lf 3391829)) (node (lf 14966579355) (lf 119310502125705) (lf 68727060930605) (lf 3441023)) (node (lf 1384489) (lf 14698602707) (lf 8523800631) (lf 1695900))) (node (node (node (lf 1630343) (lf 15301640259) (lf 1630343) (lf 1630343)) (lf 34638307581975) (lf 1843297) (lf 3522841)) (node (node (lf 1745053) (lf 136354877866086) (lf 1745053) (lf 1745053)) (lf 1564849) (lf 66527500738633) (lf 3440993)) (node (lf 1335331) (lf 1794255) (lf 9298240007368016167116) (lf 1597575)) (node (lf 10994736881380318601250) (lf 12618104422856248672278) (lf 8255266875) (lf 11274936360))) (node (node (node (lf 95118293082253) (lf 131954818023496) (lf 95118293082253) (lf 95118293082253)) (lf 94905178124557991190806554) (lf 15772475619) (lf 3211569)) (node (lf 6715326495144419672198) (lf 46734143692805) (lf 136905372803301) (lf 3285391)) (node (lf 11342749859) (lf 15906480325) (lf 62129722499121) (lf 16644104312)) (node (lf 8707709976289488437388) (lf 119311441666201) (lf 16980599021) (lf 13892943916))) (node (node (node (lf 1187857) (lf 16644694136) (lf 1187857) (lf 1187857)) (lf 16980091067) (lf 1062977070778040516) (lf 3424585)) (node (lf 120409073885339) (lf 56630687899719) (lf 7181459499) (lf 3449251)) (node (lf 56628003282983) (lf 62128917192721) (lf 811091) (lf 117657945423896)) (node (lf 11215841098488869093392) (lf 14967070875) (lf 17114800353) (lf 117659958689846))))) (node (node (node (node (node (lf 1204357) (lf 136351656640566) (lf 1204357) (lf 1204357)) (lf 132503030833321) (lf 68725718605909) (lf 2072825)) (node (node (lf 3288604689) (lf 117661971955796) (lf 3288604689) (lf 3288604689)) (lf 2072765) (lf 1892455) (lf 3244363)) (node (lf 4228128799) (lf 7896134315035445444742) (lf 15772442795) (lf 3219847)) (node (lf 88859811120685952352403462) (lf 132505178546321) (lf 2056371) (lf 136349643374616))) (node (node (node (lf 1351813) (lf 139650460008506) (lf 1351813) (lf 1351813)) (lf 12282388643) (lf 9298167940976408625308) (lf 3547567)) (node (node (lf 1286291) (lf 126458870415456) (lf 1286291) (lf 1286291)) (lf 12819325087) (lf 57731273498697) (lf 3408215)) (node (lf 53328528793625) (lf 8560262138234951729288) (lf 132507057873069) (lf 10201653272)) (node (lf 97318121824421) (lf 51132995625029) (lf 206716307161192) (lf 15436316774))) (node (node (node (lf 79790579942186610048679940) (lf 16644595832) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 100617260679318) (lf 1585320401323032608) (lf 3326241)) (node (node (lf 47832447000599) (lf 139654083887216) (lf 47832447000599) (lf 47832447000599)) (lf 581699) (lf 62129453998121) (lf 3424613)) (node (lf 15235063971) (lf 1053962173398220994) (lf 69826572574823) (lf 14227767303)) (node (lf 1417261) (lf 999917878962176198) (lf 17114816699) (lf 125355600674856))) (node (node (node (lf 647199) (lf 14228774996) (lf 647199) (lf 647199)) (lf 9224218816401005428890) (lf 55531981545509) (lf 3277117)) (node (lf 10805780631) (lf 97926681079912863791333380) (lf 128108474212521) (lf 3441009)) (node (lf 95119098552453) (lf 909391) (lf 16175194349) (lf 10470227992)) (node (lf 11879702695) (lf 136903762026649) (lf 69827243663455) (lf 131952938975276)))) (node (node (node (node (lf 1335431) (lf 13087752250) (lf 1335431) (lf 1335431)) (lf 16174686377) (lf 68725718556749) (lf 2040033)) (node (node (lf 14026940553) (lf 131955623329876) (lf 14026940553) (lf 14026940553)) (lf 12684992669) (lf 108203214755541699262988326) (lf 3391821)) (node (lf 4228112407) (lf 44535120453701) (lf 62129722712109) (lf 3441021)) (node (lf 127005338443943) (lf 5839167571) (lf 137454121795762) (lf 11544002604))) (node (node (node (lf 73735) (lf 1695939) (lf 73735) (lf 73735)) (lf 1466533) (lf 69825498701911) (lf 3162383)) (node (node (lf 1286297) (lf 139653010145376) (lf 1286297) (lf 1286297)) (lf 17114325175) (lf 62129454243881) (lf 3539287)) (node (lf 10805813401) (lf 745551) (lf 132507057823917) (lf 11275395112)) (node (lf 1044928033423917192) (lf 186923151433796) (lf 8523849851) (lf 17046929534))) (node (node (node (lf 92919001391241) (lf 17047249022) (lf 92919001391241) (lf 92919001391241)) (lf 8120623145) (lf 7181475939) (lf 3326247)) (node (lf 118207768879251) (lf 1630403) (lf 128108608659625) (lf 3408231)) (node (lf 1351717) (lf 6241755205) (lf 69826438291503) (lf 15033171975)) (node (lf 59927477755949) (lf 999917328870719638) (lf 2072701) (lf 138549740404776))) (node (node (node (lf 1302673) (lf 15301640271) (lf 1302673) (lf 1302673)) (lf 173726931304492) (lf 13134550210374361710628) (lf 3547567)) (node (lf 119307280507017) (lf 125907571875973) (lf 136904835670185) (lf 3539313)) (node (lf 125905424130181) (lf 1958095) (lf 16175145169) (lf 102264782405656)) (node (lf 16040583343) (lf 136903761928345) (lf 14093884496544902398014) (lf 102266795671606)))) (node (node (node (node (lf 873787397950718084) (lf 116560715481146) (lf 873787397950718084) (lf 873787397950718084)) (lf 3959873587) (lf 139103053766813) (lf 3227907)) (node (node (lf 1237139) (lf 123159664394326) (lf 1237139) (lf 1237139)) (lf 69823216705591) (lf 1071984270166999238) (lf 3293521)) (node (lf 12819112095) (lf 12101532530700077023240) (lf 62129722662989) (lf 3359103)) (node (lf 6715398561535624495238) (lf 14430150867) (lf 8121147447) (lf 1597596))) (node (node (node (lf 1122439) (lf 14362894422) (lf 1122439) (lf 1122439)) (lf 3691405335) (lf 69825364418591) (lf 3293455)) (node (node (lf 1745049) (lf 138553766936676) (lf 1745049) (lf 1745049)) (lf 9371806279240076607646) (lf 66528037642341) (lf 3342687)) (node (lf 123705863905425) (lf 1679555) (lf 139104127590605) (lf 12482723847)) (node (lf 58826892337187) (lf 990910679573217476) (lf 8523833451) (lf 11274838056))) (node (node (node (lf 6198790635083801870468) (lf 117661166649416) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 34638710399027) (lf 15504023779) (lf 3457325)) (node (lf 100615985488019) (lf 46734412161093) (lf 136904835915977) (lf 3359083)) (node (lf 55528088969221) (lf 100344827939109294114897932) (lf 1974385) (lf 15436144742)) (node (lf 90673421238059478307602444) (lf 136904298930391) (lf 1711436586065559612) (lf 13087637548))) (node (node (node (lf 1433759) (lf 16107044943) (lf 1433759) (lf 1433759)) (lf 16980091067) (lf 130307766132901) (lf 3227975)) (node (lf 1270064574955216914) (lf 8412634141899923931268) (lf 9150666052578913616040) (lf 3375481)) (node (lf 8412490009117514285188) (lf 62128917192777) (lf 974931) (lf 10201194520)) (node (lf 62125695672361) (lf 6376104027) (lf 17114718399) (lf 12214460470)))) (node (node (node (node (lf 11074084997) (lf 126456320278586) (lf 11074084997) (lf 11074084997)) (lf 1532083) (lf 9298167940976811344076) (lf 3350935)) (node (node (lf 14161240211) (lf 136353804124246) (lf 14161240211) (lf 14161240211)) (lf 69823216672799) (lf 1071983720075411622) (lf 3424597)) (node (lf 12819095703) (lf 128106595147913) (lf 62129722466349) (lf 3473791)) (node (lf 26940786663461) (lf 14430134419) (lf 7986798679) (lf 14228357204))) (node (node (node (lf 1122313) (lf 15302418532) (lf 1122313) (lf 1122313)) (lf 105015642841255) (lf 1585320401457348688) (lf 3195163)) (node (node (lf 1745029) (lf 138553901154406) (lf 1745029) (lf 1745029)) (lf 1564833) (lf 66527500738601) (lf 3490145)) (node (lf 2885984291) (lf 1925327) (lf 9298226494919463764140) (lf 13422362631)) (node (lf 102816082665643) (lf 12618104419007622332438) (lf 17114833147) (lf 13892911144))) (node (node (node (lf 112710479126669) (lf 136352864600136) (lf 112710479126669) (lf 112710479126669)) (lf 7010609527555859234970) (lf 15504007331) (lf 3326257)) (node (lf 7895918115861830975622) (lf 55530236715013) (lf 132506789388489) (lf 3309935)) (node (lf 125905424130211) (lf 13758931085) (lf 13577312605488510992464) (lf 16912449543)) (node (lf 4228259887) (lf 136903762043033) (lf 139105067180253) (lf 116559775957036))) (node (node (node (lf 5435957261) (lf 16912449615) (lf 5435957261) (lf 5435957261)) (lf 103916399599773) (lf 1062977070778040484) (lf 3457353)) (node (lf 981871590655615122) (lf 98530627489893313900199942) (lf 109412288176133265261609002) (lf 3473785)) (node (lf 56628540153895) (lf 101553310987325458780586000) (lf 811059) (lf 123155503644696)) (node (lf 11879702701) (lf 14698569883) (lf 2089209) (lf 123157516910646))))))
set_option maxRecDepth 524288 in
private def p2446799 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2472521c6ff11ce11ca331c66f0cc5198638c86609483036412246f18962169a36dc7190de107060e082608d0b0ccc2a886850e0e1b6a51fc7170ded28f621483c69477036c1224a3991be174a51bc5930956169a51ac0ff04c528ce21b8435123928c621f830f077528be035812b0c5e1c1432146dd91be175a335c5af0bad18d6335806a84cb1b7431a425f84ca161c12f49e78b22279a516c81b104e10bc40c42f9859a0be2515c38f07551c2e1b7836b09391886310870a92fb091412180d112f90a9e13a82a694530a54513c5410bd9240e2a08902944b0ab4155807a929708344a542b585660ad403d4a2381aa03c2510c5a7077e1a9437b4a1f809e024a4f2c9e508d928761c783be9437148c28e88b294330ddc2b2442788ae125a211c4270672108a4d9c04d1365285e1088a1580a606c21cac39508560eea509c5af0bdd28462ca85a68ce71bd43394a0f8b2a283625b85a6927701540d846fb8df61bf4373462b8dea18aa354c93b0d511a361e583cd073a10ea1e4c68d0665045e123824503d6045a18ec3c9063a0f3a16eca0b131a175a0c0c4ad05ba2834247848b0302150c4724a0d88a611544724a0b88160eaa504c57b0755278616d89e0940f0b542848482940b10a41e74a038bb226341d54a018baa27fe48b856493fb062448d42a7854e03ec12f41ff841207fc03d465b83fa196c03549fb8d9211aa4afc5d30d93257c36449f9850608ca31ec5150ba9189e313863c8c6318c403549f785fa27d6226848a823b047408049f380d61a44382862e93c7064412148d98b7e278c46c87d0856f07ac15b49f18b4e1b144d349e38b7e278c4f848e98b0e004404b88e9048e07ac12249e38b7e094c4f149f18c0e232a4f7c58713db05b411949eb86ee111a4f4c0d9048d236642787650b0e23643d749e78b2e202a343c687066527962ba85a693c71e2c05787ae93c3113423549df81aa0f2a4eec4ef13b70fbc2d549d985b612e423949c5813a27124ebc3df0b552756226851908d9274e23789d18afa0eb24e7c2db1271273616d83ae93970a54121468981aa091202fc05f0205186e199861b0d1127260bc848e938f02e43d749c5823604024d7c2ef090100864d7816f035e11fc240835d00420bd24e1c4c706ee0c5a4e0c0d5048d26fe22b8305099a126a4b2c4d712c9261e2da82970b3a261c2ea43b387660bd24dec46d0af217522e5c26104be172c08d80fe8d070dcc1be833300b61a0c382862c8d4b1c6435249bb844a0a8c13149b984e226de10f82328cd718d436e866a936b12dc28a85a711be17524d9c16f035d26c605b8766935f05bc1798480935b034403d49ab816e1e7a101c20300f5185630a8683066526a62a3842f0be1269e226846c934b0df42b249a38616136c18349a18b5e17524b2c30512ca162424d499f871e0ef22f9c315010a0c422f8c5f30ae617c24cec5bb04b12636387869f8dfa1a7a0dfc1bf1319266e057878c9333151c2af49978b06178a4cac77b132702f43b3499188b611fa4c7c6850665236614988d8931b0ac4130494f854a253a4c5c42f0bdd26263c680af0ed1236611980a711b1261e2f789858e2e1c224c1c1b1028206ca4c0c40b088d25fe151824492fb063403d497b8382076a4bcc15f035d25de22b847c92eb05844b5497382ca081c0d949718ac625be37386238c461bec2d3496d832206ba4b5c291046525a646e832706520bac1c546218c42259e37c85a692cb0c141e549638b5e148c2ea49618b6a175a4abc95706b1195e0eb86570ba9257e375871092bb08140b281b292b70bb424049598312089c123495786520c9c174838a92ab1134252846e92a7005c4a8c2cd059e0c9a4a7c2a700f525360c682ab0491045e08b807a91bb0da41b583288caf1c4437586568d8b2374362494b840201ea4a4c56508e6251e37289458e1a1b124a1c15d046525061548262927f0884119493d850e08ca1acc329064e0d6417c493b8c461af249cc38f075924de182849a8c7f1c1c31f4935840a05940d54933840a083c3f349318d3a1be2497c1650fc920ce4198016925b1d24433807a925720ac3a088d88d8f1bf4363480f901e1ce400b4929841e06c2493c3ef07ba227a492c4e702da06ba491c5eb0e2e1ae2490c58b0901247e14b85ee923b01ac19986310e0e1a1248dc243048e047c06f46bf8d821afa48cc70b0e1a1aea48bc8ef0dc924562b089138bd6244638b86e28da31bf436847178e321c5a487c21d048924362e2858e92171bf437d490988ae133c24c4907891a241636686f6920710a42f54901843a0644121849b093a11740f7855491ff0ef447ec71d11f71bf435448f9872e0f1a378c6f10b0123de02e81dc8c7319e430fc06b0c3e18e247ac149033523ce16a83ac91e314bc0b9847e8d470f7c42b46258c4a1a8a477c70d0e1523b63ba80af0f3123ae05e87988d9b1c6436648e9802e066430cc097048d185e003801102ed000e00186190c2d239e37586c88d3b1c3434e48e580060ccc30b86f50d0d238e0b6847e91c316d42ea461d8006187c30e48df8e16237638686f88cb718bc382865a91b7059411948d982ba05ac00b48d789aa06440d848d59022207440b88d385b60ea21a1c343002d234606383be8307060c2a4848c919f233c45884ab1165233e25b84a51175) (q (ReplayFast.packedGroup 6 0x1d7e2a38a7080bf296402f88c90ebe25a630688c48ebf202441288930ebe17fc466475f8ebe07dc3f5828312d229da52ec705014e1eb24b4c7ad02e205844b4475f8ebe22dc54d87ac8ebf1e2430788ad09762a643af8861008a0b6c1bb83190cf61a744a28a5c8ebf1d843af8a7d0f5a0a1453b8141004e25a23afc60f115a16ec43f88490ebe0f6c2d584d7117e151c2cc844d153a05e424686cf0d9a19fc4a286e30e3e27142368563150e17ac28b837d0532295254ec3db0b56135c45f844d0c1e22b410e8243048e0a5415d80d9150e29dc38d8027128a1c1423681610a321faa54dc28514ee05d40b1896894fb087453e4a99829e055453b82830fd52a1e2dd8a7b131622fc53388a080bf2964303805e8d2f151c2cc85ea8c9b0dfc34b864c94930c1424f49c58a16113c23649158722100c1d5470d8a8a142c2b043c5853617ba02fc807043a208c43e82870bf6182411988cb118616ec52483c50b82170c41d805f0f550bae17584cd08f9017e10e875d10fa255c0a08243048e28944e2805e878b087411983c50bc511d6257854712290f16013821d078a0304008809b02ee11d42c743c58a12053c10e875d12ae029c0a381630282246c2c788b50486091c25d82950e1a0f1424f88bd14ca1134543871a952f24442b04a958b8214a42f14a9392ae1eaa4eac7d3100227544014a91893e21d2420c00b10812a1654283ca951f0bec2a08496951b05542364a8b8486091c08f8a89812e037a543c94508d9251e4a38560950b036c1b683c6950707ac0cc4a818b76262a53fc457099611fa53ec619123529ee2dd8a6494f3138c1ed85aa94ef08741194a75892e126c0f6855494e70c1422b89bf092e07b42aa81970a02050423f4a718bd623f41dd494983ee14641bb894894df15042b04a6d8a8a19ba535c2fb0621262e2cd898a94d30a4c3b34a6787b6135c2d54a658b32151c2f6495192a21d9a52cca5914c709343c44a618c6619dc1804a5f8b4205fc254844d091d297626082db13a5296e33e871c9087002c4214a598c0e295a41dc00b1075295e126878694ab10b4219891c8cab002c32a4a5380261b5a525c393075529263d588f512af02e405386f48dbf14644ec45f5879a0f2c2fa895680d701ac36f8550942f08844c7c161046525d6110870492d3029c38249578b12125a4a8c0a70df92506053872a91d3029c00b484f86e62472425c4c11491195600980150d6906ee32a81ba908f005400986fc90870054009880e9083005400986d8907f01144e1483b802a004c37a48378c0e1eb2419c1f70ac920be1b18639060520b60aa89d486bb120423f835d05e90856037821484e70a8c13982c303fe20ae0688a168fe7081416147d788b2163a3dcc5c704c11e5e2e389408ee7114436d41818b4206023a8c96912a11d1600688e88e7b168c52540178eb2005a383c7510e0d1c163b087048dfb1c9c37e46f58eba1bd2379c7350de51cae3a488328dd71d3437546e98eae1ba236cc72b0db11b5e3aa86d68da71d9436946c18e5e1b0235ac7310d691ac63a086b0876700a41d9471986d625d21a3c745068d19b63a1866c859f00f4167470d83de255a21dc03b08750c2e1b5830a860f0dac183430986d60c22356c7450d590c0e1b1830286030d8c18042ff86c60bfa181c2c706050c06163830085ff0b1c17f43478e7a0d1a00ac015068d002e00583468027004c1a340179086005a383c83b002d1c1642580168dfb1dcc00b46f5908e005a379c7f3002d1bae41b80168dd3210400b46d98f2e005a36bc83f002d1b4e42780168d831ee400b46b58fae005a358c82b002d1ab641780168cdb20b400b43418682005a167c2cf002d0b461688016866f0cdc00b42cd859a005a169c2d3002d19a633686688cbf19b432f46558cda1952327c66d0c9d191e33686468c8319b432043338d6a0cca035c6b500d51a5e35a86968c931bd432446778dea19da337c707131d18be382862e812b19bc04a46518cde194232cc66f0cb119f637e867c8b031c342c043578e1a0d5a347c6c10d591a0636086808d171bac374467f8dd61b4a31dc6eb0cfd18de38c863687f31c641fc45818de6160227fc6d909fd18de36b84fe87f31ac41fc43578d1e0d5a199c68b0665025631d809480d718dc035462f8c5e01aa319c63300d5255e2fb85010ace15520c0c2d7030125464a8895691d3004c474468386c21a0a010c00b00411a161b3868486b325441ac4a17844a09120c1c5a10305269e2768a1687670b341d9496587b625924d1c4a5134d25d616789a2837f08940df492580aa24920c3c033030d0616019818487030d841c042e7858a0b9a2a8c3670aa110e61b2843885cb0b141724049805e0122023c02f008d0c0e01a8302860300d418042ff806a0bfa1bfc36106fd23d6110897485eb0b3417a4057806e015a02cc03700b10e2e1b4838a87130da41c440df8072037a06ec03901b910ee0f488f4833300ec0cc41978076065a0cdc03b03350db61b6843a87470b441d142f7859a0bda2aac36f0aa91186169846086170b3c1854307859e0c1a184c2cf061129462a3844d0919293e50485d6949b0c1424b4a4b871e031c1de426584ca01aa31ac5ed0ac207d42f58561022607ec150c6350541292616d8314948f12fc26288b2948b157c2b2854503f6) (ReplayFast.packedGroup 6 0xf4c47c4b298cea0bfa108c1e90421070611581c0842305240e142038422080a593c165043e09e41194b25804e0302591c21d048525fe112897e939705e44e549ad85fe19dc3434639891a122c0be863905fd25065128243048a06544d645138a262502590c22704520b3258fc5090a3a14543ea881d163b119c0b9858b044608842418029101d2c6e2f589110abd2c662d784a109c6135c40e881f0a2a11342e987090e1e1c4436686c715d71a2c575846c962f268448b8560962b0a3c53b816111ed2c4e58385231623239c38885d4961f166c21785ea961b175448b855e951f166c352871707762a3c2f54b0b875e245416b891c9613102c2eb870f0d3e2732583c52315192c16387869f15e12c0e24d849703db07b40cb4b0185b6130457fc46b0afa0ea2573cae70fc629dc0b08ada95fb14740fb8a009247248c21f492182e624842334afb82ea1ad257cc60f0fc52b6656e8ad895ef1e9c4fcc0b913f12bd63c880b90de52bce05c86b08acf102c2b385d293030df4094898095e30e3c5054a9986ee131c2e9870f0e221c4c33e868b0d7e270c2b2855f087e07d40fd854715312bbe20585d30e1e1a7c3638a77029e11b4576c57d14152bae2a385990ac2067c24648e994ee05c40b088e895971c3c4e8c69f0d8e23c64e8846a8003000442343a18742088c2c745678e1e1a7c1d74001958e017c2da8001098a12cc26484bf0942094c3c087750f061e1422b88f10ed609b422b86110efe102c2eb870f0d3e0ebc1d582d5071e11f43be856714992af63d78ab3814e1b4a550c6f90d3a24e2522c577141527e63d380a70dd1274e14287929283113c5464111849e1db2082c1050222110247bc0b91281086e10d83930b0121ce227846a8e4f15f4247467186ce0d8c2258457159621ca327c0a7017219b2228c68708a2000a000c001108d18563378ac315422472286ca090ba50b9e26981bb88be064c24c40f58466088c1108ab28003017c129877b0b6a0004127876d043a03d43c281bb05ce145428e87810ed6119e0b989f885cf1754387869f0b4e15dc2c8878b0c06282c3bf40f58c0203d20ddc26b049e1db410e826d0ed61d9c4c78ab681eb1e2c2c885a6800316d437c88ef049e1db400085d50bae102c3b3877f050a18443c285150a3a2b643c04001849e1db43bc872704d609b43b5876715b21e0455b813d02c2000428485150f0a082c47b82c28003093c3b6826b04da2b643c086ff0d161be447787030ca21bdc38b87770e4a1dc42da85d30816101c207877f0c22180c3c2878b0a1a164455183c903760f2434e80010c3a251434e82e302ae274a000c6150ce20f24327871715461984000821b072603d41d686db148a2474045808506f61584173854708ce061c0d240f584360a6c07a825c8a1b1d9c13586f911de1bdc38b85b50a1a174c205877f0c061e2c2c88545157a17b2574c2970bd92b9e3d1828f0fc52b960f8856095c715142f64ae1858628ec0ff4adf855e091256ec28505061e3a56dc7a3014e02e4383451b881e146c2e94ad9843a08cc56bc17502e6058c56ac6b5014e1e3a569c36106ca10fa55dc2230de521be16482c5075117ce1c883aa8bbb0d841b3855e82a311440a842eb90de20f43a9891c80bf017c2f987b50ed21f3c55d82510f660a1c10e8233050e009c10e86090f96130c25b84ab0f761f1c3e48a9502c6115c360809b0b1e170c2ee82eb14b12aee3b487cf04a20a1c2fd860b0c121f443e287cb0b22169c37b86f90e2e1a744a28aa3078a1ecc10e8233004e1efc3978ad300fa28943c680a715761b02569c7c1122a1ecc39687bd0c621e343db87bd043a08cc05380b9029e1b0454f81630f8d2b462a1848a91ef23dc5124acf81721c122f9c05f0be62b3612987889597164c2454a9f938a2a7c28b866e95930874157824293e727cc1bf40139102005400580130e0917ce02f85f3158f094c3bd46438b8617043bc800b0c8514c656385308a6714cc29d8a52958f14b429b8a5390f200540058013002d14c645988710a6200540058a52958b16544cf45f380be17cc4234ac3853e0a74318415182a211b2560c0a7156702e4407484784a61dba2f9c05f156617ca321c7790b82170c42345f39572182c3bf85910c121e1426285a70df21a7448a82870c161dfc2c886090f0a13142d386f70e2e0f1455186ff0d161c0435f86810b761ddc39287710ece2af42f785ed14f62a042a285f314da07ec2ad862f14aa190c2048abf8256111a2f9cab7050e14242f185c30b821e0c30487850c161dfc3bc87770e4a1dc422f801506921a1c52a8677060623d43b585190f02058c4cb82eb05aa17cc3ba4a6d8aca29b41be8630957b0a5414b876d043a08cc55b8abb8282090a55cc5fb0f152ade05380b90df92ad620184409567094c02f4ab185220a4c3c7477385a20b4c2c742198792185430e867104321dcc1734aaf8bf6220a556c3ab069e0eb2555c60b0c1222a2554c2c9058a0eb2539c4cd14e52a9e30587fe87f30e44201842d07f1042608381090bdd2a961b383650bd50f162dd8433078929b62b2856106e629b2551c5bb05322a862a585ec953f271423982e10cdd265e4cb848280bf017c3e786070f9929663df8a58953b02e43604a9b814e1e3254cc433105d2a1e28b868694b3002c00a80130d81))) (q (ReplayFast.packedGroup 6 0x1a2c35f85ff0abe209c2a2859d03422954141812483430b640d0847283472074250819d061a02a43f78607104a1cdc406881304d617fc3068827104213cc2d7859d06ee145424385d30e121c3c38887130e2e19f4363868b0d7e15942af81f103f607d42a281250866295441782d90626068c23941259426110c14a8125058513763038825030220641ef860f10362df42d584a10996137440f882106ee17fc413863509a316bc2e98917133106063078181103e02a4186819d0e720ee418386a91386207459c881b0c0e20941c788d5104213442d549c3903a181c41283ed07ce206c40b838f11aa02ea354c4cb08ae12d424d8b0307ce00240a0835c896b132c2d5418196720604215c60f103506061c782fd096a02a43f7817f0b460ee41868607104a10f42058b35103a06041d482d505ae10ac35583bb0bfe28b2215c81b05fa12d405487ef02fe168c1dc8607104a1cdc40688130c7619fc2478491089615e4229842b104213742ff847d145a14241dd85d311de1a9a215c2fd06ee270c2a4804308561aa421f442b886210ac48e4181871e206c17e80a90fde168c39b880d10261a6c35086a50d9a18ec1df839501921834410837703020c4259ac463089a2cfc2478b1f8cfe1a824ffc9ff0bb5235616d84b9061a145423183a508162354350869f11ce1c3c58ec46b161715e42e94a9989de2a161f285aa91f3152c2a2891c863f007401381ae815302a41dc831f0e7223e453e491386ee12b44cc48f98c0e20942ff88270b5e02a4307881b0c1a208431a88f9166a174a47cc8270b5e1c245828717102e2c3c2a3881f03262cea31ac607163e20921fdc4d909390bde40780b90f2502a605480bb8c1a2082054c8190bfe209c0548817017620441ed86350b5502ee30388250bfe209c2d7860f10360c7c3b78737101a204c5b5881d01761ed426382f68177181c412831f0ede183c40d85ff104e16bc5b5881d061a02ec2d583fb095a207c22b81910042126c1e18b73048d0fee30388250b5e2dac40e8737101a204c17bcb1d06ee102c2d785d30e1e1c44389869f0d161afc2af8981088e152c2a28127161502ee30388250b5e13945bb881c8153181c41288190bfe209c2d7860f10361ce41e985ab094218d440883770152139426c881d103e0c2428a85470b3223e44cc8429122502a640c860f103617fc41383d30b5618d4408837709420e5c30388250b5e0c7c3b787390f6a011405484cb103e0c242a3859911f22a1421483fb0bd60edc39082d50d020c62054c7b5102220641cb8825104e16bc2ab87390e6e20742798515153210041db8793017602a417b8b21101e0ce419d845f0b9a163a31ac4a10c0e20942d782350e6e204c53c8b6309ae20743da881f0a2a11342a3859916de1b0c36387170dce18d25bbc607104a2dae28a82db0acd2c76284851d163a1f525b1c3db1659248e47789a0863f183c303882510360c7c1f783df0b520f9c4088819102e102c1c785ff0c1a209c51688210b5e166c1bb843f12461ae435d85470d3a207c59f8457151d0b761c7840b05b9296e38789df8d3e282a2fcc6bf14620ea218fc5ab063e2dda1e6c0d513be0f342c685f904890c7e06a83b91036181c41288150e6e17fc306882716d620842d7831f14b6132c26c8493102220743da8b7d0492145454c82bf16c52dde2d5881b0c0e20945bb881f09a2135c2658821102220741bb851516fe17fc5168b7d1233174c48c843e96ff181c5bf882496ef16ac40d8607104a18344108a5b0bfe204441385af16ed2dfe2d78b748d531aa41dd4b7d88162ce25bdc4a30b32151c4fa4a51894629424fbc59b0a8e27da5b9c229044e203a5b2c5151039296e26b881f14b62dcc5b24a399472169a5bcc607104a183c40d8b3588162cd25bbc43d0bfe296c41385990a8e030c06a8819145a0bf458788fd07812dce11a8607104a167c271881d0a2a113427787b509421cdc4098b6f0d861b1c38b86e716e62dd62ff882696e7151c2d7863496df181c4128b0708da1f540a78aeb850629da52dc607104a121c250831f1032167c52d84ef09c61ed440e844d0a2a183c2ff8827145a151c2d785eb0e361c7c4a2867f15d5296e5b78487063e206440884a10b52296a5b8c69d1415296e17e8607104a03c430785ff007e206c41383770a8e16bc18b8a5b161d0c7e1ef88150e72183c2ff8b6b06120c7c0788b6f825e1e4a5b6c3cb078e048404b80dc96d70f341e5868d0b1a048c51d496b82ca25aa47fc243048e0a5406188ff0be118b618583db06110bd653f82f508f9016e317862d00b52da61bb844496bb16dc5ae4b67871e0eea543c50b150d2d9606a881896c700fc0784b61872e0eda5afc54714ca17c42db8a5496bb16e448e4b5b885e29544178b5985b20c425abc57d09152d5622e858e96a716e42f5484f86fa213a238c57d08e10bd601582f496a30ddc2638562969f14642b04b4d81621e4a5a5c69d14552d2612687ee968f122c36a86d10d1e1c741dd8b458af62c3a5a1c69d0d4d2d06365862512712cfe1c783a511a92cf605980a3101d2cee05580bf101d2ce605b8816966f0a1c4f649fd844227f259ac817017a1e4a541ca83121d2cce54b8b0e90872054294853710852cc622b849a965f1fbc2da880884d309a4130827501fd2cb627785aa9657) (q (ReplayFast.packedGroup 6 0x53c4ef4a5d807200ec12342b3831a0acc1214a2d911e02f43d449df8a2a2c4459d401f835a007c0d847278e4e0efa06fc191048d027604e80de93b72d2412181b100a6289226ec5990a8e145425184dd0ac20a5437182430d9a05e448b4903860a293448183c68e93128c2a38b3285bb1d2416e878911fb29a444dc94313d10b763a482dd171a1dfa26ec5af0a2a137216ec7490bfe1e2c5b1877d05ba2cfc2acc38f13be102c21785af0e1e1af438e85d3087e1564587474993b6297427785ab07d22a6410e82dd16c6181c3a48285057603bc12280c30f461e7c138806b0b76226c45088bf0b3610bc2a3899f11fa17aa44dc285169a1e823a4c4ef14ba181c2d583e91532087416e8b6314ee27b40a7815d02d61d2407780c1001a025c53e890f17360a5444d88a7170a229244dca2d08162e4444d474994ee05743a48b87165a2b6c071c59b01c5297652e89db8bfe271e55e89db0466088c11089c70da529765b18a5d17121ff4307859b0ffe038c5bb4b8997122e7c54c879f050a08cc11088f6973f05ac0ae8b9d015602f436c4b9d91ee1e7a5cdc3e50f3d2e2652e8b630c1e2e245ccc7a3050a2e5e05380b912861c1a5c4c59d01c61e84596c285014e02e437589438442250a071c42f01c529765b18b8915322cb45ba83e916d6181c450842f14ba1cf44dc88fb00d61c745cac29715012e4e05586f2962b1e7c58a87de9723053c0b68b8311312e3e10f8b270466009c0ae8ad4971b0fa45964abd82ba05ac55e4b8b8dae029c3d24b89852620225c0c5c5043e09f413142938f220a4c0538b431697088457a4b438f22029c119815d15e927a655b876692db05740b589e885bb183416e40e3871e2d2c0718b4314150b7630788a9152e2dfc2d78b8112da26e40358a99111e28b416e8297100925b63078a9716fe22a42d7815d02d605b40b2801711661f9c291896d015627fa5c3c761014e02e44fe870485bb0b7453b4b4b88162d2a3a4c749014e27f447b4b8196c62de25a5c44116961aea47fc38f0b3e10bc5c0854702f223fa53ec21d0bfe181c53e8b6b119a22dc45088bf02f22e025c2cb8308162b6a5c1c51516761b2c36386250e1e14321bcc51506f22cea5c0c5470b36245c36a86d101861c74122829513512dfe306860711892df630688ba96872d0c4cf4b798c1a22725bbca990ff52dd6303889296e70a5c53d4b6f8c1a005a5b5c60711592d9614287a2969b102c13585ff160a19ac4ed4b49806e00ec0d84b47871e1e8252ec15d02d6297259fca990ef52cee28a8b39889a128c2364b358c1a1e1258cc59b085e1a9438b899f0472262a581c6cd158316645284a978bfe183446342dd84d60b72454c60d115128b62d7840b13162d2c38d49ff8c1a223a4f4c72b014e1e7a4e1c9c30a3a1f4a4edc2850f5d275e477896293871ff43ff88090ff616bc4b6c40b160a174a36ac42f0a8e245c36a86d10d1e1c745a283bc922f1134251848c920313bc46ac0550365210602981b28ab7213c2ad863681bf046c06f431b89320c6c24f4827844e064c12345f7803a03c2249c493061115a611382ce892b06b404681ae823f064426c84950bee047c2b481b0903f08a44f445f78b16117412185f70aa9206e0c884d907f612641e1858b048d07be22b816f02be0b3c24d411f806e064426c870b07f6126c2c1858b08be091c1218773023e07bc025807a81df13642d581910e16087412382430072047c40d80ef07860fec24d85f703de160c22f890100f61dcc101804b11ad03be0c8821d048e00e426c85ab1236276c077830712da126c0b5815d0b061dca40dc21d03221862406c79d10811d7e17e859b085e2d1c2bc857d14e11ce643e85290a6e20ea24ec4db060a127239bc163127d114622784508d8b151c24646a9841a0804512807b0c6b034412445f58d8a11b227dc0d101e113ce10781ac81eb09ac3c9816d01e9021604180850ac913a61e985aa80d7274c03587b50f2603d40ae8ac089bb128c0d144438a2a2682215c7d50a4620721bcc6c91341048609080dc86270884111880e84770c142fa40a9952e17b2035c06b01522d220d1ca650a8e2a5a0d0c4d713b502ee27189da80d72dd405d87b500d620443038825034213a44108b79163106863b7806b13b6204205dc06b102227743b7406b8ede02ec3da842b0342207c26c81a3103208ec25a85ff00d508ee4e185aa8347068440f84d913ad06860d084e513ae2ce440c82fd01521fbc2d0843d0c0e20941c7860d104217fc40c8827145a16bc3af41a181521fbc2d0830d0c0e209440e84a70342275c40c82fd169a205c2058b3f166a1a6c11d86a51439068627581a110420ddc3038825094e2df42688b748343181c41284eb09ca2d94410412582f2053c0d6410589ca16aa035c1a307be20641f38817071e181c41283ed1036102c41381a101521fbc2ce85af0e6e204c34d869f0d4a1c5c38786bd133e0eec50985eb0ba6049408282fd053a156427d837900d5068e1ef881907ce205c1c78607104a0fb4505881a83430f7c1f68a2c830313642d541259036181c41283df07ce28b440b840b087d02ee05d876f0302183c40d881907be16ac303882516fa13740d1881d094202a43f78737101a204c1bb851513fe176c0f881fb03ea07dc384870f0e221c4c3ea87170d8e) (ReplayFast.packedGroup 6 0x21e62a384af03ee147458b470b85b614541d4856d931a174a0cbc197093d0da62658aa680272bd443e801310f20da41b7856d0ae21c2c3bc8253041e1efa378c80d014e02e44c786ac8adb21f443c856d0f7e138426a84ed10e221d442985930c021844304888510da1bc444086f90d3a23bc3df897313ce219a0b3c167004607724f3c9e70156250c52449e784d60a0c4b187dc92e7102c4e6456d8ada21f24afc16102e21ab240ac287164a29da385c33d067e0cd44f3401395ea21f4009856d867a0cfc19a8a3c8ad7164c4f8452f867a0cfc19a826b101a29dc39b852e8a7f0cf419f833504d62954119880d0a5f009c05386ac8a570dac03c836f092e1c2c22f8196884f2bbc43342078816257c454401390f21efc2138013040e0cf419f8335051e2032103c87d09d6081c0b28233165e06b2009c8790f7e109c009856b040e05940d640138f7e15b443c84270a5e21c419e852b002615ac29f86f9102a1fe42d384bd04a2214c4b980550ef120562b68871032221d425285a68adb164c2cb8b428a7f23bc284833d067e0cd459388150b6a174c406861110da02f42058866884f1efc43c8af510fa15ac2b687dd0a120dac19f833506de182430088810a7e22142c8816d137206cc07a89a10e1e242c5c586f1084e21d25c5c16d067a0cfc19a80550ef209443fc8a7716970a144064b4390ea06443fc4b2f86d601e41b7858b043a088424b819a95eb183443c4aa786d60dbc2134967928a259a542c247012e1ab252dc27d0465295613587368de31bc44294a49817e1ab2523c867017a203251ec25314071de44f3c0af1019270e2748a85060d267e3e58a471185265e37d85608fdf1fbc59c427f8456058413f823292cb12ec0ab82e3054d251e34e894511e123461c788d091771b3438b8b7b0d2e0bec51e480b916a230c28a88c88f73231c46286838b5e262a2e6c5cd0d0622c425788b28d0712a425d88ba8b9b1f1c3e584a30f91130626084bb098e216a260c8b309822172153c51508e5037606e85cc81fb102c07e857304cf169c117c9fd0df103f62058b1f0ba615dc52d40dd814e2d2c0a7822f168602e40578af50f66267c0a18737028e050434182a701ba099c07e87ff0c1e2952133c2a90f7103f640089d5100a12ec3e9851903ee0e944058b570fea265c14a894704ce03f44e1858f12ca0e8a4e1c5730af216bc5468809128a1be430385a7100d259640581a310060c144b2849f100e15044f380a8928f10f440087d30a320e944a3499793aa201421e88010fa614641d28261128f16b42e288091386102c4cb85d28d07029c1178af50e6e20045a187b313aa20145a580b9133e1a0c3e947ef8a8e251a341c7ef097614643418a49100e181c4048b2f04da102c589857d14051a0e3f787ff154e180c3078809165e202c403826d0b2226d2117c0a7045e2d2a0eac68303a92d5e16d894896972d2c1194b1f881628e255dc429052a284a55bc4bd169129c620583ae8caf148c0aa865694ab201c524c253015e1db2519c2211575078e2f781e30bd527f634e88ef0a19275605c80af014e1db4379860d13aa201a4fbc2530f652756110825316861eca4cfc0a702c21bca4cbc8010e1e1c44363868b13b227542b087f50a8229222e6c0bd0ff514d63b9834306821732293c0a712862b3a009c5350a4e004a30ac59d0c2925260aa894890370b1c4cb469189b2206a317c40b0b5e175c3848717161e1a941c7859b085e0eec387869f07521c4c35f8a311316078c4cf810f06ce00c4220843f011218cc33b8301069618bc34885470701086616282189387270c4044615954a18522adc3610ab51b562cf86d49293131c4a448f986ce23e2427c361109d11d62cc847493c30d9451949ad8b3629c246ec36514a91d4646e8750932f0d944d6411794ba045a010c997004107be26781ee91ef003c4fe48e9894627da07ac26d01e91d1614788e8800f001c3a248a9894e27821fcc5b907f120be01a882e9077183c4544823817a23da299c0af156d14ae29585328cab1f7432a471990fa20ea249c03b09250c4e10f83128c5b00f431645d9807a1c62185c03d06150c2601e830880d701ac411439387220e4c30e85d895a305240cc45d98cf20f2417f8ad0875b2c7c1d6455d8d9217622adc55d0ab50a9615282670286070a1dfc4ad05fa1a943668b57077d2e2611486f4970f064459849db841a21024d9c2db075924de15182250485106e26d8191060a106c24d820d04022e1a20dc19109b6106c49b49ad885e10b44d6499789ce26ca20dc58b0322136c4ed44158a3207cc2b0400b85e6120c4cb8459082a106c0054b31899e2cc25adc4b906ee16bc28a85d312321c3c3888713086619f434586bf0abe111c2a2854b02522d6a368c6d10e3a29ea5c3c58b1709246e52e891a85eb115c24b8a750676140417a4307807a0c1a5c2ca25147601ea24ac49500b206ba5bbc225031a0ac4121475f848616341e3404b841a012c0d9431f895a151c3af41e78012007418f8029036612040f38457033526164c28a7a969b117c0c5849896930b6c47849d793ae1c6a4fec01113f92cfe1cf80d9079d206e40d85aa96671e9405c8b8a93f302fc36c44ff8f4e250c4fc41b98a8606e427f4b2d9286029c05c86ac957b00e401d824894fb02ac05f86fc94d3)))) (q (q (ReplayFast.packedGroup 6 0x2b2c4d04bcb86e20c8a510c49f09320bec2508a2096230b6c28a8b11054d0cd619a8a649793296c0518b84978f053c5da8bb10a32268a5e2c15d0e092f0e05787a49783058c0ba801686df0e3c1b74bbf815e1ea24a3c4b705b6169c4a386f88ba3174445446a18d42296c04d802705a128d61a285c914692ef60aa85190fdd2eee51287cc97731e340b586d8970b05b45c24049809206925dbc27904f61e3a5dacbb502ca05740b586b4976b1ec40b881610d8126460b18990976729dc4878243004e025c0a087068a4f149c3d64a5b843e296a327c64f0f352e9613c8173046509fe13f87e8959f029c567427f84fe1eaa4abc2db174a174a13fc27f12ad2ec60b5815d002d2ebe14987b2975b029c05c8016953b1e343d8827f014e2a725d5c21f04c12ea610e896a9507025c541881e928305740b586fc8d33187c46e869912812e9e17083ae86ab16e421685ee869f0d3c1aa4569814602cc369444588b215a2040c08108892d2e5a587a0974b11c43874ba383d60982238c6c70d3e11c41d44ba18166028c3824b9f815e1e3a5cdc79916c61e825c8c0af0db127d625289f48dc3250c584468581461b622a8c36706ca17c21bac84f0aa21a1437083750c3d28fe2a38a3e971b23e45ae85ec9717058436c497b82c225ea379c0a301661bca237c35900560c9a0abc15708dd2e260b181750de92d560b18b548ba317441d4452f8a5e0c02486c5af0a3623e21aac35508e507b624d8497028207b2350c21f12191256350857909292d0e0438b4288df0b8c2374b8582ea058c3604b5582ea1bca4aac2db12a918ee31d86fe95431bdc2d34a3f8d9a1c5c24685790d2d25e625e82db1542169a03cc0790779254e2d38a3f0d2d241617684e7064d0bbe482848e81230154273897906520c9c1778953164203340788091022d2d2e3d387a9063e1e62087c10f07790ffe1ff83a2895311342548b069687022c2224ab5885a2ad2474c6210bad0eb61c782db075a23a2598c31f002d2cbe05180b30e0d2cb62528620964b05740b5872a962f02bc3d34b09814602cc3954af5814602cc3754ae1815e1e8a568c0af0f3d2a9e05787ac952b050411943e7913e0f9c4434a85844a0984164c24303d307a456842c7858e0b2441a842f07750f0654287e0806300c401a83c0931f00dc4c74a91897e169a546c1710e0d2a162178ac494d3028c530c0b30db129562178b6694a30d8c5304a49815e1eaa523c0a301661bd251ec62f0f5928ee3e1862f0f8117e61c7871b0e421a7434785f885eb132c17a42b1814202b4375424b832a0ac41254a2582ba05ac37a4a038b822d524f3c45f13cd2216008888492e702ac05f8772929f162c0c88973129d26fe01484808d530dac00a8a028c470644354412d826a04b403d423b915e166c44b40cf899e0f741828055137e08ec193818b019e188a501c8670df927c629c848293cf064c24d42b580f60ad451d49df94ba0ad43fc4979831225e24c7c05100f5234e2bb88d292fb1e2c2ce876c92e7133c01045d9893e176424c45698a52120a00fc58b0322126c00f856892bf257c45984bd10b9257e26184b710b5253e0c885691661252e1cf858e8ad308a42b44941870210fa178c2f305e2239e1a38867002a0b32442c193123522061138b8890fb102c2b6487990c613bc3e8441b8c1e17fc457412182420f1a009c013083521d6009894a8017004c00546a980261aa2438c013170921b600989408407004c101485380262b820ffc01303fd0056009801484e7004c139480d8026289215ac01305691fe6009897c822f004c08b468d80261a323f9c013129d01ee009807a83df133c0f747dd80520eda24ac8e708d507be22b81ef004212523dfc457152a29d22b6c56d14151e7626c84d70f751de615f82448d5b17042e187188aeb15d435646f1897611b2356c51909762a32311c2ef05990d36220834d088914fe10e8b3685030a042f1452f8c3a19e2295c12f0fe5004e3ce8285165a004a268c515096e2c7a213c377095a102c26842078a2a081a009c0130f7d0206040831886df0bf41dd436b817220321b4c51d0ba90a961528262867f05fc528433d8c461c7219ac71d032f242c51b4013867a0cfc19a8a030026094c43e40798af61a5a009c0130506109a009c52b032e1fe42ff88850c0e22042d7819d067a0cfc19a8b4b043a01e453b802700260da439b81991509004e0a7801306d60dbc438817713be05040a38a908a57065c3fc8607110216940ce826b14ee009c21387dd0a5e09b40bb806b028224da213c1970ff229dc10e85ff110a181c44085af0c1e21b4009846712be21c405584bb0a2a109a0cbc19d06d601e41b782350ef209ac29f88750a561f74356858b0442065a356c33d067e0cd4378452b833a08d429f88750a56135c429836910e2183c4368013067a0cfc19a8b57148d14fe3bc85ff110a167430388810b4a004c257854702fe1ab43ee81f70a3a09b42b0806b0dc6087c366853f122e21c2356c77904d60cf419f83350d5a1bc2433c0a710191de643386ad8442088c356824d01661de2433c2350bfe221430388810b5e183c436819d0026155c43c887506d214ac26b88710982214c1bb8b0915fa219c3ee8283046602ac4af48798bfe221430388810b5e004c43c87dd0506119c1198a6910e1) (q (ReplayFast.packedGroup 6 0xdc07a874109de1d441f782dc81eb2d8407a874d14ba1cbc511875d001e0014006870715ee0cec2ff875914461d7403a803d00761d942aa831f07f61d5a07acb1701e906be511875d00da00f401b800509de0f6c3a840f594461d7452e872f001e00140068b610e0e2bdc3ac833b067201d4039803d007600dc01c87650aaa0db434683fb079e2cac1ed82c90b1a16143958741095a151c1bb86070b521d840d881af0b5e07c415e820503ca081c2b1873104d21d54372851d01ea248a5b0ca230c1e1d7252ec92914b92c5e51185ff0eb92bde511800d0aae1d74007800516dd24a6126873489d7288c3ae84eb007600dc4944797843e09c43cb4ae9880e17ca54bc5330db129760078005001a28fe36c800f0a65288e002800d001e1b64057800f17de094439a41298252111a4f8c5150abd1cd639a8005146629724b0c4c30b4d247e3c287cb049a201208ec099023923062da8368917f015406a83dd129a04b20dfc28b0b8a09cc0df812c917b1c4c3658bfc877b10bc3528717077a1a0c0618295048922c62058960914f102451f488d88161454286480382d227c2076c12d01da25321eec3dd144511860c484608f9316cc20285d28f4f147441945cd8b76247a1b4c26d06d10b2654b82c889ff08cc2c58b8c859313fc4018bc30f4e029c2e682c88f07087c4f646e9928a15d22e6c0b912861ba2164c24d0f9107960ec81e50385027610e80ff0b8a098404e82c889ff2bdc27f88bd162e1e0c5ec801100120304142894304a61f2227fc5ff1182183c4538bd9111a2a5c303860d16fa22fc2d784ff15ee067439b88b10b9a14545774a97850a1e9a545c6c7151526f6477894502aa26f2545c515097211aa297c3bd0776031429743fd91be176a1afc29b0df10be602a84db035d04761fe811c804b00941af82f882df05bc025401f89aa007c4f149d7855e2fb21dbc3b7095115764eb8682876f148c2ae4353868e00541b58867059a0b441db41d78a4a075c1a9847280f3166c352871700f112462a4817d0921293e2dd8ae893f70264131473d885e0e3c39e8b710d4d1b2636484a88d2b20ec3178a9683f727ec2e941f583f607d448e45b18b6214442e946738ce61a5214dc69d11de293a086c29b04b604342f74971864a0dc44b849578a46255a14cc5370d5107ae10e81eb151509661ef810483c30a6412c81e10bd90f4e1e98b608fdf14643f74c07877a0eec065897a8ebf1b3438b8ac116f6299434b817905f60a54214875e980b181c3f449bd8a4626f2601c17502c60b42215c5a711be10aa600c4a50dad10ae2eb85db0b6a10aa520c16d09c206ca36ec6dd146d05160a08145048508a61148a4097ff1454445446182be06b2108c94301722b5204ec22504c6118404e821097fb174c2bc86f085970b2c34380c50cee0c0450e4bfb931a2bca5d3c409174d2fe60298324905b12bc41641eb83d6066246dc21d11b5080e1b2820290d321a45fc406180c205940ee4b6797f622f2101c36316ce21a2049c20301252fee0c98a92956702e45594bf9906a1d2c48e4a5594aa1ffa5cbcb970f8925de4bb899115ed2e3e5db8b8e97ef2b5405c878e97eb2a942d7887e8127014c0494bf3815e1dea5f8c4bd0b4d2ee60518943015e1e4c5dc8a5a97df003400286fc95a32b443bd4bed843a1a225f5c14115152a262e28a8384fa178a473c9431739015e1f280568fbb004454142e98fba0edc17488e6811f005c0b087e680af138c17683270642023c05f805683d70874545807703d62a244874be98172029c4a1872a97cf1cdc5d64bdb97b61f025f2c891017a1eaa5eecbdd11252f8e12687fe97c302f43c7427b84f61e7a5efc179158100d601a802f062d2f7605e87ac971702f405580bf171527e605589f897b702f43c64bd9817a1e9a5e3c6d903261e9a5e2c0bd0f452ef6119822110450a062e28280805700ac1664abd816a005a3b9c0b71125141e0b58bc4806700d4019848e88c309141198943157a036401387728297141c0a584608423171413e821f04c22e04108823312862af40138099068508465d4821104912ece34e8945169113fe27f87c887ff027c1ff4b8d937e0d72579c51515e528fe170851715fd0e4e1c7839280830d840204a2183ee2ef20dcc50f03711a665698698872715dc1c945518aa22e32253c59514410dd61b38374862b129c18a4041805e0102429c19d178d1fbe25187ee8b7b2af442944518b3228fa165c2cb08a10efe2cf83be837316f40dc41e782de079a000c19d0001295610e8bb294a3166c52a4885844e221219fc599067d0dbe2cf836e92f700d4528427984f225ea06ec28501b9092e112824a97af0a1c4a14a33843a28ca415c787098a1da207fc0af044a171413e8b8104c2028c55e8a5b0166050c1a0882b01fd2f5601c80db00f52f4e0618a1c954f2a9c3c44bd1881e14842e94b8b97161e3a4f9c9f30f312f3e0b68a7697872c5c3c14af385b612e44784acf92862eb24d6cbc30f011746434838f06c60d9c1b289ac862b0b6c1c782fd062a19ec34e89450ba127ce0538af28d6f2b3c3d642c5858a0b2c23544398d6e10e2020c041008a27ca5dfcbbf0f092e9610f8ba4979b009c00b4bbd895e2ef2420c4ed0406210403d4b1189722c423a2c7e70e8a1ea2524ca490f0d2b2e16d85150972) (ReplayFast.packedGroup 6 0x25da1b4c72706d90d2e1828b6c85cb13b446a42cb82ba062c26a84f28523064c564423b86960b94339837e83eb15cc2bc85f50b4d01065cc87c515c21dfc02082531155042e2da836911be258207cc4e7135d039626d8756803f064410789a70242007a062c45b0591025622b858e80831d745b280410ff22292020c4a7008202545b2883b14421f8c3d18a17014e2a34311409596ca22bc2538095055e2f8a04ac24d14a901061488bc5111220ec28a84a709761d3c41c886b0f460a14311814f083617fc34688590e9a225c11d838f0e860b8c17082cb0d5e1a9c35588fb0d1e189c4a2868b0e3a22f40a886f1138a101c2bf88e5018a025402084370216284a020c86b10720f24320874f03ea03e42b08565154623e4020808901c90b2e5e2888910760a4428a87a3050a188c0a7841b0d1a21643a688970e860b84171838f0bfe08ec25384bb0e9e20e443584990d8e0544378852f086a0b2a24ccbc5111220ec14885150f460a14311841b0d1a216426b84a709761b9c56d845f142e05043f186a109310b2e22782ca8e872f144448291094e12ec5a082a6894f2e643e243a382aa1b7a148c29116d622aa148c8ad15562f1445682870e861f143f9824f04a61ffc3bf821d14ee028c1488759165e053c3f188a503ee1fbc2538827068a233c06a83a28ff31cdc56d4759915a0a1c3ac47f3915a17ec45744a78e861f140aa81f70aae2f1444488ad050e093c12987ff0efe087453b85fb165e22bc0a081470fde0b444138071018603542aa8897071e129a3aecae10efd0a464568291142e2cba3acc737165d1d0e4568bd715b51cee02780f08e6b155424f473188be089c2c7426381ea098a393c01f009e04820e9c1d3039a158231ac2bd0c6a0d02383c19303761bb651482428d1b16bc3768bfb0d191bb628a8acb04d61b2c34086c30d9a1e8c25c8b97008a212c17d86ed14420cfc57380dc8ddb188c3d18b970d8e1b9c56d845f0282058424f8af90d43150401b468d8a2a18f413589d9029e188e119822115b514d635286cd0e4d140e5bf8a0b107513ae17d830511a22272116c0b30146005a115c22b045a005a002c005117d06fe00281be81db00140764487800a300a015c0050055024e002809287f7001442043cb800a1a82048c00501210d1e0028622819f001406742b5800a0ad2096c00502590d0e0028972802700140094341800a21d219bc0050a690ca6002887085a7001459042d1800a1cc20ffc00503fd0b3600282cc859300141694289800a0d02139c0050685081e00282d083f7001419b41af800a09ca090c0051019042600287f881eb00143f9407b800a01ea03ac45709961202039c7e7051202e40538bad011e24fa036cbff111d00f63c889d5100900ee2198109088100e630685a90ea100de0fb8560805b13b41c38bf8801f04841e5400d881612e416d8515040e15ec2be81fa800b0034002800f090e00b401b85ff0da500b624385a9005900de0078005001a1d64243802d09de1ac41fd82c916c21c1c039803d0072179418f868d0dd500b61fd87590592003c002800d16c21c1c2438073007a00e458b86d3005a00dc358831f0eb900de01680f516c201b43ac84eb0716121c01e803707de0ca2016c00f001a001437e8759007600dc24381b1040a1ad45b0870705922c5c36983fb0a8e07c439a85a101ea01d4039806d0e761d0c01686070e0a16bc28e81af0d620ddc18f84ad1226140c37581a316361b94376834709d20a7c14e842d11de1afc27c892d0a36260448e41af801e00340028759090e181c38286fd162e1b4c2758b610e0e1cd403a807300da06bc54c86eb0e7a24b2281c00f000a00345b087070eb20b241fd85470e6a168401e803906ee0c7c25686eb16360e7450243fb8eb213ac2438075007a00ec26c83fb0936140c58b8554925302c436c475d8dd60f7c3464759801e00340028a3f001e003400289290d81121e511875c859313ac3ac409d890e02720a5c487029506860d082c883d7121c0f542f985f20b2200fc01f05911f7624387dc929f2d3416444a7894e0b2206fc0df0591248e4f182c8830306041644909970e0b22481c4871695235e2438a8483db07b416442f585ea0b22125c24b0591209e41382c8919f280c16446238c460b22442c8850591033e06782c890db242416447bf929e0b223cec9e7059117662ec82c88ecb1e7416441e9890e07a23b0c7bf059107be0f782c88027004c164411f823e0b223abc90305911a4634882c8893b1274164431b86360b22077c0ef059118b6243862c8eab2934164475194ea0b223a6ca6705910fee1fd82c8896b12d41644741951e0b22398c86d05911cbe53f82c885cf0b9c16441bb83760b222a9ca730591001e2438006832b0654164418f831e0b220c5c18b0591064e0c982c8860b0c1416444f58aa60b2222fc45f059106460c882c88997132c16444d589aa0b22267c4cf0591136626c82c889b7136c16444d789ae0b22266c4cd0591134e26982c88877121c21d4199890e06620cdc4870335127e24f82c889331264164449b89360b2224bc497059113c624388ce88bb1174164445788ae0b22185c4870615125624384f08613121c184436d91ae0b22134c48709e9081e16d840b0e1612541d440f5800a2d8452e872f15ee288c3ae806d007a))) (q (ReplayFast.packedGroup 6 0xae15c816302da00fc15a85c30b8217142c385830b9e11f4015886701460d6c02f82bf014e025c12282eb065f1f343c3832d849a201a175c78d0347094c3b3403f8572053c46c85bf0b8617042e285ad08c6142429b85e10a5a14c423b88430a72177c23d8867002a0dac32a82cf0ec216642a382eb0d62181c39c84ab170a07dc0d1856112e20a5414b86ef007e2d5432881a505e305e459142eb8b82170c231853111b2178415c84770b7e177c296853710ce0dac00a82cf0ec2151c2cc85390caa14242568b8503ee0bac3038b8885d7265c2d34215850e29da03bc07704290b0614b83348573161c49e42b58b8617042c3858305e20ad424185e104650ad601382b502c60ae215ac5c10b860ad452c80b70c86181c12986ac857302ac0fd42b58b82170c178858302da120c2f089ee8567001c5c2429b870a0c8a101cad90fca2b74303860d0fd601cc28a816f89762bba07cc009061a116c0b683a506ba133c51b86f911de08844f68add118209c43c9404b8c02033c15780f90096033c1c78593043a27b427885a716e21be207cc40b04d60a0c14282710c021ea451b86dd0df216d407c87d4823705b449740f9881614744fe40dd8a9207cc2b1404b8096033e06e87908097164c10e8adf0566033c025820d068208145ea811b0fc21e5c2fd881911420b0413689ed01f1012e0678b23031208742c9804b166e27b413586b702cf102c1af85a68097019430080cf164605e40c4821d0566164c2d285fb0b4e1bdc37c86cd0d3a2514477816f081621bc0b388b3113a11342d882b50452123c00b8bb10096125418682ff0cea2ba44fe83af06a219ba0b3c8ef0d3a059c446889882cf102c477869d0452223436b829b13fa09ac2848a1b02ce1f920b7c0650c02033c59181790312087415985930b4a212445088c5116e0ad41148917089a214c3828543091e012c48a8495061a0bfc33a88a70cdd03e6205842a819f128425584a5019e180444e40cf9646062410e82b3056a08a430088b302de005a034c329024206345914067843a133c0b689ed1246064415c81ac80cb14bc43d80f910fe17744328331065e0cb4034806700ca0d844288363019e184443b836705d6180c44185af17ea174438e890b0b4e28dc25084c50932115c3de87510eaa140447140cf81f20d8c297887b0bba219443f86230d721c5c5fa88830d7a242c2d386a504060d844288331065e0cb4034806700ca180443b8367146e131417587bd019e004c3bb82510fed0d8e07c887f0bba21942bb86050a5e0d8c43d43618a5e21ec1b2836106c71644301888286c30d94297887b0bba219407c887f06620cbc196806900ce01941b0862705d6184443b84c312c20d8c37f817302da1a2c3ed87a70f790d8e297887b09860d8a1b2c52f10f603e443f85dd10ca188c35c86bd0e2e242c1b28bf512c2220c300887686cb193c3de852f10f6177443280f910fe188c35d869d08160cc4197832d00d2019c032836506c215cc2c988d312320bac284845702da133c23f464f8a5e21ec2ee886501f221fc31186bd12160cc4197832d00d2019c03284c904a6169c5088777049e164443487f713ae220a302c40b15a62dc435d452f8b4a03e443f85dd10ca18142058ad30d761a7452285dd10ca03e4297887e8c77135c2d54367896e25bc07c887f06ce0d8428a84b70abd1816307887a8bbb02f43cd436386ce0d8c1b085a70dee1c0437f86cd0d021a2c3388311140e157a24cc4ab09860c1442840f981f22f5c32740f98bba19b43de8605093203e438e890b0c7503e607c83650d2e2aba302c0f9096612bc302887a893315e42b980f909321b3437b86070c7621ea302c60510ed18ee07c8a370bb903e607c8aae8c4f0d8c1b084bd05b60c4431d85a681f319b407c88510bba1644313860a8ce7164419ec33d0bd514fe304828708ae27b42678bd70a7e088c0f382730ea103e607c866d8c0e21ea2eec60910ed03e6304887701f22abc2c8860b0b4e1c042ee86bf08022b4a07cc28706620cbc196806900ce019426284b70f7a0bac4f6816d17ae115c11180f90cd9177655785910c1221dc14386f70bba1c5c28486730bc517762c88331065e0cb4034806700ca0d941b386f70dfe1c5c34585eb0bba16ec26284b710261ef43c182ea8b47168c60346ab8a2a22f201cc5ff007107862dd81e08d43041c517410d8b760432248c4af09211a360ce8bb8812701bc04944a789da129a309c59d149d17362ce85cc889301c4096443d887a184a1f8c43d07e10fd621e83f4884b10f42124421887a108220fc43d083d0fce21e83f2871710f41c54389887a0e22211c43d084501062248040826f04dc020413b82760102209c413008104e609c804087b30f6402043d587aa01021f5c3eb00810e161c2804087070e0c020441988320102308c61100810f8e1f1804087db0fb4020460f8c1e0102301c60300810f5e1eb804087c30f840204133826601022fec5fd0081182e30580408ce70d941b385ad0b7e17ac4414641860a126a313c36506c2130c31385a70a121bdc38087170d7e2fd4552843f0b5a16ec2008a831025189e261896f0bb9188e2058ad287d30fa4020452f8b4a14bc02085cf08162b4c2ff86b911061c5c5fa452f8c1e21ea253c20f127512661b1836709150db624b87510a02) (q (ReplayFast.packedGroup 6 0x83c21e4031849e00c40cd80c9052a0a5c03c82510b2e032c2d387010d7e1bdc352803105d61be434e829d029610bc304822b145a02241c783a91462168a115c60904ee171420087a9025e0b0c1a0844901f608ac01181028063165c06585a70dfe1a2c38086bf04a201e4064829d053e0a5c14a842f006218e4044837d080215942848261047a2a243b7426181920a5c21785970196169c38086bf053e0a7403c825100620224200837d0c721bfc34585650a12093c54487b4847b142454485090f260a3429587d50a32207401585e2846f296c3da876f17ae2cf2065c24f04a2032414b8295050e032c0a585c5043e2e0452d8261028602640138a96819712dc0658769046e1ed2044c0890881027e1af86b3013d00c621786f70d4a00c41dc82c70e021afc38b823d12f6168c1ca8b4504bb23e423c834c847b10bc37b86a500621c0435f847916d1027e208843e80f3094412783b901920a5c14a8079013e052e3048820813f0a1c10f819b13da027a03cc0c9085e28dc25586f700f208f4228409f8b8a0a1c10f8b8104c2052c2c7809f0c9e0ffa11bcbc90f8d066e30487ca8193195c12e80c904a210bc2f28597046a14fc11b85a70dee1a9438b8b1906de2e5434189a90f7216b4412878910c2083c27684a7043e09c402a8983033610ec5d1423784ba094412784fd071e0324217859713161c6c390868f158a294411b84890b0114fe128824f13110976128824f1312165c1288287071e032421785f90dee169c29f871b0e421a3c5628a51046e122412e85808a7f0a1c29f45f984a20a1c38b853f972a032a064c24f04a2032427e80c90b76093c12882870a0f032c4c440c98772032418386570b2e093c128842f0bca262c58c869b0dee169c51585070bf214fc304895e8bf3169c3dd85f90986102c3e583ab8c121f3a064c24f04a2262412782510cae032438b8b19172a13f414380ca8193094432b838f0d3603241d5850788162a9a27ec5af0b761e2405185068193094414380c904bb16ec065c68d11f903262cb82510cae0a1c34d830d071e10bc1dc85e513161c8c38d87210cc61a3c1638ac514a2032c064823705f60c042c0853f0cea18fc1d5840308120d4407b84fd089e097434687808caf094432acad1016e264a24cc4990ef5193e05b80bf0dfa2f5c3b445078f9e141c4dc88248113022421f4639885e2d0a319c0ab017e07ea24eca1713f10dd62dd85910b4e1bdc38b898b0f4217bc21685ed0a820f1438086810e521e5419a8191154615142a8882f06ea12745ac879885e317ec3d785910b4e1bdc36686090f5218cc1788ac08c671e34318c1911645189e3c6828311b5188e10e85910b261ebc15789228c3f165c12885a70ece128425e88d50f31186e0c889368c33088c4a546058e6e2aca2fac593095e11340aa85190bea2a422f0c5b102a2174c2bc846b02ae0b8423e45df8b1a088c00745dd815e1e2a2e8c05510c5161e273895a88930d0410680fb04c50e0e4a2869d096e1454478432b89da0e0c195411787ba035422481168b0b1a744a28afe815b02b405086d28b07115c267816d137d15fe04b81210489075e0518b24821b09b4470407f8b26188202dc999122229ea00cc7170cc209b42d7851902aa07dc25d8afd1626195c2ba81d708e615fc03f8aa30032043402d4573812e2c9213dc27b102d15262cb89b48a870934568453d84a61f02298c2510ff514be18284f68a5b0ce41a2853c89e309443bd44df843e27ea24cc893050e1b82010c45702da133c492802106b90f5e1f483d7060d014602881210d11124e10e858e8567000c159402b8c0e00aa032c065150d11fe03286a088fb0194472447b80ca2d72150c065054111e60328a2e872701941c9447780ca196a215c06516b50f3e0328b5e80b7019402d43c980ca18e21d7c06514d90d9e0328ac286cb019448e421980ca08621b1c065153d0cce032833286bf019430d435180ca19ba198c06507910b06032861e84cb019413242b980ca18c215ac0650d0d0ace032863283330aac0a0819884d324240c8881f060d010e0c8886c80570ae40b6802b15362e12015c2b50572058c0ba85c50056203c051884680570ad415c817302c605d401586b5014600be129876a80570ad415c8331005600bc051803f84a60442017c24f16a900ae01f82b3056a23642c8830d0056128415c816302ea05b42df85c10b5a16142c3835f005e011402186090a6609a41a885a70dee1be438b869d15460b042498363048a025c36c4363852a09042f685ef0a8a10a41e783610dd6028c3be436195520e3c55689e08583160c160435f91b20ad42c882b3061a00ac25082b902c605d40b6814f0b7e17042c1860904d2169c3818651034a05e4160c2c116460b3c155873486a308b43c2433183ee0ae419880a30c122f02198c25305d718243c242c18b0e186215ac2b902c62a4a159c02b057205b41598b890f9a217c05184cd0f0e0934003880685670ae40b688d90b8a16b415a87b50f76133426f82b30f960b043d942b5857223643048479094205cc0b181750b5a161c15a80a30d6a0b3c3588bc103ee13341278b550a8e28dc19a86ff052a1a2c122856301d603a45e542b582c605d40b682530dfa1dd4266824f000e1db201fc2b902c605d40b682b50f82224439580a3158d) (ReplayFast.packedGroup 6 0x90a11fc92317be090a11ec44d0a8e2dec235830f0abd08461cb821d016e23dc1a142038e620d0a0ebc16315f506ce26d823c8363116c2c340ad8d3a087411980a3015a273c3f241a9843a270405980a3152a1ad20d3c42d0b722ad40f18089007611e2076c0ed0fa603c40c4c24d0f621e3c56e821082e7115c24b875103da1404397413787ca18ea076cc050fd61fa45f087df0bfe1fb42d780ed04d604dc10e82330f1e080c0538bb481db042460287eb0fd217fc3f685af01da1f9c09b840b0c5e175c3f0870902e61f6453c83db0e9a1d7c3f2417381da1f9c60287eb026e003456c87e4829701f409041378c1e1fa2084cbe10fbd03c65cf876a81db18343f440e9871e10bc3a0401984da110c38487150e1e196436380188127048415f83870125039e4c288c081bf039c06f8bba81cf2a4c49f82850f55037e05387aa819b064426d8b23016b0ab40908341142902b6059817302c61ad2048c307093d018e03d898f026e0a6c07882fb17a5013e10e80de805b0bec1774005809e028c0488005016a0cac2c9802d033a018c5c28c0112ce06745c286d7029e214c4aa84a70d610246056823f05460abc14a802d004e06240bc80050656164c06680a3138e300419b80910c12005a066c16d005902b6016818d025a069c05640bb8f4228f43d740b5805a02dc0eb406382d600b2027c15d005900160318005009e00b4051892a8143102c5c14005805a0cac02a800509de2a6405d83ef061611ba031c19d005a028c5dd404f80c603544a6804f12b204b405a80f080c7028406680e700c5033607480a080c702840688341005a018c09080ad84620b0a031c0ad01da02bc05080d1068200b401380cd061a05940ae81fb0712018c50f410584e60a240fd842506a503b6306802d0142033451240ad814203441a080ad048206c4308802d004e0284066830d0656183c37a815f092902b6016802701a20d04066814f06561844161860b0c06183c461826b1192232c37a837902be22d2050c94d025a013c07880a1113e02b41f18891005a009c4408adf11960cac30888c3075a05b445a40ad81420c341b740a181420fb2027c02d0352013c0908248814318342ff895906560c34016802701d602b415880a1166103ae48187ae816b0f7c52340a5924e1a8c42f40918a8e0cd42d38579120d01a602a83eb01e100b60768189005a01a42ff8a4680d303b40c4856901da062401680690c1e291a034c21501d603b40c4818d043a04b4034802d15ea0cac04888c916fe041418f88b710c223fc54c889281230cac07580ed0312063410e812d00d200b457a859f0b5e0244523860d014a27fc1c78503077a1a6a048c0eb01da05e40c4818d043a04b40348af5085e0cac2ab831f0d2e10f438f81050cfe0d3402a890109f60d02016c32b043a03ac076818d025a01a41858189005a024405a88a280d3035439d8068816b0cac2c9860113be2b7c15786030bf60f3444e820d019a0b0c45084ab0dd609ac0b380b5110d0246016832b0b2603ac076818d025a062410e810905760334068824101d20d0416181b304d6128404886b110c602d430185fb10aa059c430409181d603b40c6821d025a00b408482bb01d203441a081b309420904161807b019a0cac1dc830b0b26062404882e50296180c2fd82fd016a24a217ec5a70df223bc34e80b30dae005c382888d0e55052e1dc830b02961b4a15dcadf0ba203c2084c02d065603b40c48179043a04240618adf0ad1042617e84b10b260c8a016c32b0b2603b40bc81090576030c06880e9068206cc250802d05fa0c8e29a8aa0805b03b40c682bb01a201ec07580e9019a030c084818902f20cac05983b906160b34139828903f61ac4016832314a602441c286d50dad0aee076818d025a03ac2fb818907290426076818d025a0624075821d021203c42fb80a3009e01a4375414b80520c8c1ac8384821303b40c480d515e903b631a81ab009e0484074824881d703b40758121057a013c0d581b3031216a452340eb81d6243a076c0ed043a0cac2d282bb029618441f581090586048402781b313da1252084c21d041a0af4084414b8b4a08741b4814b041a01a41b7c0b707e1052e1b782bb01da083c0a58121009e06ac0d981890ade287c011839581462e421b4c369041e0b921b4c5a5043a0dbc10689df06d10dbe15d85a501da0b0c1578369842a10f21acc5a5050e10f21a6c85d10b62b0443142bb843a0aec0758244868f2634458432b83220d1c19581ab009e0b1a195c34706d206441638071043a248c051815d02d627041578273059215542ec42c7843a0b42130c39b040d08f622f818b0c8102960528abc847309443b340f981f2093c115c0a30f1a2f5c53040f980f2165c3d685af049e1e3409c80b70166028c36c815d01f20fac02a80f1018608ac39b892509ce032c0c588d5052e083c19a87a8845701e42cb87a50456187c507820f0f5108ae3d2879f0dee1be437f86a50d3a1a2c50e893905f60b541ac832b0646128426d87a906e2151c4f840f98f3e1e6407c89790f4903e63cc815d0f3e03e422d835d09c21ea2097c20f1481032639b8a6880f300c40648297052a10bc2f285a50196195c1c78251047214fc56286a716e21e243d6812f00f1066e05c81630df9052e10782c2819709c44e940798586))))) (q (q (q (ReplayFast.packedGroup 6 0x242c255804903ae1dbc14887250ee216ec55183c50a8e1a5c0e681c10372213c17785630a3e07e446e41c1975200920ccc4c3096e1dd405a878080930e1c14380490056087410a873702ea1bf404b809b048a091c0cc80948093012455c40f383ee2d3a024c60b06de18243c285a510560a1c15d85c5137603cc3c082910ef6169c37f868b0df2251438186510dee1da411a877107f20d8c314864b03820094416837503ee090428c837d0ac211cc0a8854b05c6061c02441c185760a1c15185c50382085404e83cb02e2137c18342bb86de1dec30487850522182c2d2882b0b4e1be44a28781138a0a1c34e86f70e2e1c943b8876f043a085401385fb122a2e9c3c582bb15460f1450b83650dfa01f42bf4387829e08521b7c3a506dd0dd628c883284cb12ac21785bb12a504ae13288dd0c8a04ac5b4436f82121d9a15dc7690f0e1e043c284b70b22009430b81770a3207dc5108307110a064c5918937052a1dbc2dd80a90a820aea120c4b712ce1b7a05ac0b504810da61b486fc86db05d426689ae85230a441b4c00913d10d6620585150ad90a462ca877d0b221e2c10e82910dfa036456f42918b261644148878a86a723d4012434d916e13943e7434b8b2627d20b4c4e702d223520bec4af0a8e0ddc1be83730d4a1b3438b81cd068611442f885eb02fa15e42bd85b708f6122c1a8810f16510d0e257854706ee0df41b9842f08660f2422988dd10361242116c737045903c61e880f08657118c25d84c107b62de2192c29704da157218fc799098e1ea2187c01506d6219c167430788be0b22179c85508162182082c283142e183c17980ab020a05c40fd8289017a1092082c0ab074a2ef408242f38506285c17942fd849a033a082c0bf076a0412179c423014e02e40fd8289083d0bc628e856085df213c2af41b988a606e2021c04303221efc37642e98b222cb44b1410f8862043a173c217052e2672134c385008105ee22a817b0d8907be134819103dd0b4e1d885a908ae0bcc01c849705a614143eb42e588ae0db215fc501092d05ce2658172856f102c2e942a785b616bc28a870b0ba615f4545870e84170ddc1358add0f4e26f4372415b8416009209fc13f02b506ae04481e30d3103e6205869d128a23bc52587c90bc1039e2d7840b02aa255a034c0690f56183c03480f90f5a16d43d287ab035608e456e80e704fb17fc3d740e78b6a08e4135863d0e121c5c36680e7052a0a5c3c8821d047d039e073868309b213a43d04239928627e20d5c7a50a2a1e7c205800d0ba62c145cd40f98c0e1eaa069c44d05b60b841c940698f4a09f43d682bf0b6a067403487910c4e0a9c136802480d308e44d585970b6a145425b8255163e165c25b80a301661b640ae80690f32024e2d382db012501a609c823500aa01a40d580d30f42180c07c89c683570d040d582c30c060ada15fc27d0f5a16d43d2826b054e15243c842b1852e039a153c623136909f60ce87a504fa0a363c8822b84a208ac3b3427d896e06742fd860b0f5e0bc425b8295024201f41ba42498cee01920ebc2a30c36027613e809c839f02dc3fd41cd885a2d4a0d8c1cf039a268a0d4cbaf1011024622f819305ce02420c4c1f91349057e0af81b0825b1e2c03c877c82370f941744109817a173c084408b8a8e0bfc33c8677023626642b0808b06e60b0414f83ce8237143c28f881b16a60ad2084c1090f82046c5ba88908237094c5f94109851a2fa2078c397069503b62d885d30a420cc2056c4bd063e169a049c3830df1009601280f0805f24c45384025804a06243e94025804a1f6418580ed005e132425e81d6805f02b4076812d0fda164404980250fb20c2c0a781090b4e1be44a2802f0f621844305811b0fce1fac16d82a6805f00bc07640ad95ba04b43f680ed0b2200943ec8109000a06a43d887e10992169c05686f8825b180c049c30b025a1fb41578145043a024c56f41d782361ec2096c12d01da164401287d903ae1ec426485a70dee1a94187802e83af04b406180ed0b2200943ec830b021206741838bb50dee036435283c0825b087418581d7048d00960788025061604b412481d782822fda096c30b05ca067404b8bb48127009c04b86b4805b04b4195402581da0ac415787ed0b220a8c3ea8295061600943f08a810e3a242c1a182fd0ed61ec40518a9103ad009615f82af0fda0a8c3ea85bb01da164409082ad05560a541858109074a0cac1a683350fce0e1c1a9811b02da0bbc049805309da269c22685a7004a0c940bc802c869b0d343b543538ed60b9617280ec8657263c1ee42b181da2e7c3b582b1052a0abc15187ed0faa16ec30887e7066a0caa1a6c0ed065702d417242b186160ac40a28229004e1ad20ebc1d70fc90ac65cf876b06561be43f082b1068703b417e82e4856318443f380ed0b2a169c50782b10fc90cae5cf830b029e251401386110fce182c3f58ad715aa1f9459d888480c70e3c1f5807111e6018a191c5af052a04842f785ed00fa10d421b890c863f24c44e64115822a01ea187c10901da030c06a83c086172b7453b430781da169c25e84b100ce1f9217ec0ed055e1fb42c885a705de1f6418384bd096224243f242ef8942048405a89db094a046a172c2530f610aee0dd852f093d02d60c884db01690ac607684c509561ec4120c1910f7e) (q (ReplayFast.packedGroup 6 0x1ada0ffc0a703fe20da14fc60710c107fe30780a7051e173c047800d0f31023e3068072801f038411a828f0c1e0304047824910460b34167820716de17fc30386d30e0a1cf420586eb001e16a41ed81ff0d620a9c36b429d8816003428a86b10ba6068438786c71671034e17180d28533138c4d7428f97160e9456e8bbd038d0a2e56e8232850702dc53e42819012298c3e74279849a1eea12ec099004b2dfc4614017802e0092018c031004905a60b48024820b041401241c7893a009203bc1c700ed092650b8024837f06fc01242479006009211bc1c70c2d082646d8024840b2e9401241ff924200920fec467004907ae2de802483bb07fc01241af835e00920edc95d0049076649a802480bb017401241d183b200920e2c205004905de0e381768387071c0e141c1838e07120dcc1db0049066e0ee802482e314e4012416182c200920b2c171004904b60b2802482230824012408f851e0092039c099111e2314095812d118e01cc3d4828517cd01ce461808b1166044440281c100d606e4039885d0336135c0128283002e285c575817103d61f7404741c1854625fc4dc8145012e2f32039c5ab037221741ed889d0d2a09b403941b981161f2c0738744822322cc46185af0816022c3e581b900d604443c28017004a039c192826d10ba22741db874c837306e40cd8072837326e401380730b3a08d445985af0816022c3e581c701ce286c0bb885d0ba6051c384870f0d4a1b1c25481ed034213ac3c2407380e61ea20cdc8b30b5e102c04587cb01ce286c42e85d30d92135a096c0990bfe230a095c0990c1e230a088c08b049a1f2a00bc283002d042634e8a70802f028c0598a17002d026604c8bbe813f289c24f40998116094c3e5409584f20092045c7a9050a2b3a043c6d1158101862c88060810716442a384ab067902062c884b700c3169c37c869d1229011e2db8ae28063028c0598a17059a120a005c0610c1607043b68031008e002c29b835b0bf6181c3c3812d0106162c0404083890618640b181750df9002e041804703821db414380610c161aa429484590bf6181c3c3812d0c32021c1cb858f04421bf40ba800a810f020c018860b0842021c1108532810f020c01880470d5217ec3c580870ede16ec0e0876d052e18243c286070f0e182c19a842100c2116409686190b1e2cdc0cd855307661112043c04703821db4303808b0f0d00c6041828700c2178c01887810a520a62041c1c10eda0a1c03080830bf600c430486070f021e1c043876f0117087c040cb370101021e30581c10eda1e1c096878512fa1e2c1a285bb052e021c19a8457099a0c143a8408783821db414b839d0f0e178c284860b0e4a1dc43ba84c306ee016c22b80950742088437e80bf0ef60fd42d3800f0dee1c0437f82fb0e2e1a0435f868b0c262a8c1e28311062e151416b80850255020e20b8766806307042fd878b0c12181c04187850f0e00c43b740478f02070404386090bf6181c3c2878b0f0e00c60188046810f1e043b780838bf6181c3c581cb0f0d0206127876880630c340408049006102062f2860b00921db4088812d0ed206cc03081cb0ede09dc10f823707962c9c4a0845d01320a92018c76d049e12dc305876d00621c943b88a37089a151c2ce86f70dfe1b3438b868b16f6060c0e682ff011619e433b865f00ca157c2b0837d03f9011e25b860b0eda16743b8877506ee258437b87010dfe1b3438b86bf0d16011c19f8547089a244c0e685630306142428585190a2e00941a8865d03fa021c22384010501011e3b68775049e182c3b6859d12c21bfc34587010d7e1a041bb84b70062173c3928771013e0a7c14e8047085a10fc3b384030211011e1bb80470a8a17a4041808104b9027e305876d0b3a258437f868b0e021afc34086f9128a1bdc38b8377096e00c42e7877106aa06e42bc85b7008e179c041831108d60924181408385b20b6c04f40478abe158c03286770c560c0c188831705be020c02341b98eda167430589610dee1c5c1aa86ff0d161c043408377096e00c43b885ef0bda10cc2a581b906220c64181882f049202120dcc76905b606e43bd41cb839607043b6824f03721da20e5c1cb004a07043b682970b76182c2f2812d0b4a167439287710ef618243c284b7066a169c37b87010e2e1a042e68aa3078a17b41aa84290a8215144278247051607442c5824f12d61da2145c77b0eea0fd416d8a6b078d091e2ce82970b7612dc2d386f70e2e17b42a086f90d3a0cd42f2812d0b120e340e889b30ee90746127875509b61da20e5c1c10eda182c392877106de1dec17582970b3a146425b82470396169c20482e106e61be44a2835703a211ca0e5c2970b3a146425b82470b4e102417083730dee1be4330894506ae0b9c0e5847283732f5c53e406185d600ac3c08061004a07043b685c50ede16fc3c582970c860d244be860b0e4a1dc40dc82478a3212dc2d386f70dfe1c5c3458aa3078a0d542a881f9075d0186321828b0a76091c3b4820500c21d9a123c1c10eda093c0dc41c1809206e63038786833308741198beb03d5012630587250ee20a441b7877b0c121e1402481d70ede0e1c0dc81990b4e1bdc37c8717128a17ec3c585bb15460f1402187810c620a54090835500fa0d8c15c41b9957218243c2860b146e1bfc34586f70e2e) (ReplayFast.packedGroup 6 0x32c15180bb01d61e944f68a7702ea030400384de81d7008c00187ad009616bc03a87ab0b2612941748b1f0b4e184437c86ff0f522514345854703a62cea05dc767012a1e4c03a87ab0046000c3d6804b0b5e164c56c89370f4a05e42528b1f0b4e184437b8b030f51025610e80750f56008c00187ad009616bc2c98729012a02ec56c87a5094a11342d386f70df21c5c4a288ef043622a423585d50ba62f4417183a7080e1b6c10c82570a9a17b205dc0750f5609b417482530f4a27b43c64095843a01d43d5802300061eb402585e50b2609ac56e89a105d21c3c3d2825312161e342d38a3702da128425887a909e61e640c689db0c220ca405d402380061eb40118add0a461e9428e87a9019609ac28480750f5608c4075809501461d9c129878d09c2121416a8611068e29c2075c0750f5602cc0148767090a138407540958046000c3d68add0a461e9428e87a904d6142403a87ab0b261b644c884a102ce1842011c50900061eb401187a90a3a14543d2873703fa088c09786d88047142404a80230f4a01d43d58767074a04bc060822313da03aa097c027005208cc2c584828047025428480030f5a148c03a87ab0ece008c09680ea8047056c1d2819b004603041118232812b142400187ad009616bc03a87ab0b261e5439480e101921e94252844d0a46144429080b302b6028c36c813d012a1e4c308840b0b4e1bdc37c8701005e1c5c10d86bf05c6078a025c0030f5a1ebc02581370a3a055a02ac0750f56164c13580cb0b6a1b7447487a90962129425987990f4a1e3402a812e826f1ebc09b81578c021ea209bc0750f561ebc30180030f5a102c1178a368097012c3b380750f561ebc30180030f5a102c56e8601177e28dc37c869d11de1434018c5090a2a1e940fe8ad70b1600c2025c0750f561ebc30180030f5a049c02580ea824f01d412887aa81d7094c3c6409d849e08aa001c0030f2601d43d58593074a18242fd860b0f521ebc13285bb0f420cd414a82970f222fb41148814800701d43d580030f1a093c3c882a30139000e13b87830006019630487a880071e9422680750f5612942c987950e5217ec30587af0a8e169c37b86f90dfe1b3438b89450d160734075879300d216ec3c6821b02fa05ec0ab800300ca2662075c0750f561e9407585f5049e094c3c881bf0ecd03ae03a87ab0f1a075c14640e984a21e4203ac8370bfe049c3d28137096a068426584570c1a1ea4004851d00ea1e340fb87af0b5e03ac3cf82b70e121c44074868b0f4229e43cc831f143103ae25a84cb0c1a270c0758172834318342fe83e907c20f5c17a41378c1e09f409387a50c1a1ea4004851d00ea1e340fb85af08ea10a421787a114f21e64184842716561e7a093c60d0f52002403a878d024e288413e4127824e1d9c0d087990c1a1ea4307800d1355049e03a878d0012055430687a9024e1e6409b863b0e9a1e7c1f487a108161aac3128af0824f038403a878d0c1a1ea425d846300121e54394824d019e17fc307821d0f5e082c006842b129208cc3cf840105aa08dc01383d3110a1b62092c62d0b5503ae16982e480eb183c41b80750c1a1ea403480eb0f321e94006879f01df032c11c40eb906e03ac07781370f221e7c5b185ff13ba1ebc15d876681d718343d480750f4a20dc28a84ef061a2e6c2ff87af0b5e151c1028b0f03e21c6c38f89450cfe2ce40928ac080eb183c41b816d01d61e7c03a81ff04121e4a075c4e50bfe05b430684e91386049c54c80ea824f115c25a8039057e1cba03ac5ff0f5e18343d485cf02da0674394840b017618bc335825917361c2438787110e261d9c38b869f0d161afc4f58981024e077c03a82d514e1077e1bb85af0a8e12b42138a650ac614740ef84768413032c4db42058b5e14543a441e3834e11f207bc0f70c7e0ae2044c40b0b5e10bc4c584410112078c23f420384d602ea0ffc26d001105c647582f282df09343ba410581161f2a02fc21d0422080a008c481090612842848b1e80130a3c0048011162a1fea008c009019e181c147860d00e62b741248105002217fc307821d061608240fe816502de1c1404b897f0ef2017a0b7c1711666145400688630f7616bc0b74171829e1834599840b0a2a2e0c3a6863b02e21a7c312870f0d56174c2d787d082e3102c5048a2b15de0cac3e140118c0e02bc3d68009016628cc051828f0c1e2b742ff828b03fa023c1248569029e2c2436b85af0539003e05187668013003c0048add049214cc3428add049227a2007c009017202cc3b34009851e1694008800f02ca05c403580090c0e023a0b8c21f176e08ca004c1710c1e07fc008800f0172059400480e10bfe181c14582a70f42081435b840b0b6a145400682990ace27f4414873f10c615dc1c882e10d761c6c14b898100762a8c2a842a7871e1adc14cc5b506b10816186858d046a0f6c3a685ab0bbe1adc17d840b0b6a14542e989fd0e121b3c45d8a5f10f105c611a8011001e07fc0b88009166505c60b285a5040a01ac145802902ca01d430780b9001203842c584810532120c2d483090a1205c42ef86b70b6a2d1c43e41ff851e004400780b90f3d004614780a70f3e07fc111801103fa2cca0ffc60f014e088c14781ff054e173c205808f0bfe0a2c0a78b830e9a1ebc15dc73d0f410a9e00882a58c0e))) (q (ReplayFast.packedGroup 6 0x18c42d874d15e222620d1c08112862cca0d0c6f70e2e1c0435f803b0355065e1118974831b257c07588b50972217a0c5c2510f1100561b5830f002a219c164849e82fb16bc51c417b813a09ca0b9c3fd0b4d05a6252856a80cb12fc03286f91521059e0ab89f70ed9055e12782510ed1000e02e8002829b16441e284bf0a3207dc5518061075d014e193832100a60e2a081c40b045e283a001c1030005050e20c800280bb017400141318262000a09ec275000504e620e800281f703ec00141378bca10f2011c603004504d6154802282670abc011412f8c02008a093c5fb0045045e2e380228113166c0444115844e1c1a01bc4c5006d044625d837481e712ec079410d8116247a07fc591141903e622b836c81ef002413f40ef84e21e0a075c08b133d03a60a181e481ab2cd43c340d180122242065c1e101ee096a064cb67126d03060228786817f104c00140bd8732170c24940bb850e162c1838027046502e60e282c2816b02fc5c940b18322246a057c243048a065408a40a78f9a183408240918122026e2ff8022812301a43e0860d020a00242d28081012201ac2dd80a704421cdc11987c7029e181c3e7826d0135029e05380af012a2e12057c0a700420022053c0810466088c050c6c1013b02e4001409b86f22c443dd874d0c7628ec1f44091810226dc01380910d8202560538002812302044db814f00d21f0439b814702821f1c49b87b300861da430681050c0e183c3e780a1001a1cf43b287bb0c821f0a028c21d00a2045a042c1c90866156a03fc1f70b5e147415b807f08e90206142800280ff12bc2a385990e121c44366868b0686158a033c0b10005018e0fb851d00c5008e0018067138e008c3e840758266000a033c0670836232a034c0bd0005019e4658009138e1f4430688c703ee21343b18003050a181445c81550976146405e8ab3112a088411981470282181c5ab88cd10c603e4050863b0dca29bc18d4063898e2862021c0af000500c60d2808506fd008e12985dc8043009c0bb400380061e7c03a87ab0042000c3cf89b100ea1eac001879f04720a1c3d680ef004609443c880310f522304034870f032e019a018c0750f5609443c880030f3e08e414387ad01de008c01887a50a4600ac086819109aa007c38784f30f321b1c485814f097a2792018c20f00061e7c27080ab017e118436c402b8b26148c25286210219008e001879f15ba071a010c78d016e068a007c5090371000e018876700421e4c011802b0f5a000c03a87ab04e203243d2851500861e442cb824f0f1a01fc007806302ba0be44a38798801f00c4007407f80421e4c018876700ea1eac00180430f22093c3c6818b0146018e0188a610ecd010e138821f054624dc4bf82d1014606540c980d10b9604d451a81c3035d00c60108793000601d43d5825304a21e3430d8790804301d43d58023000600843c880310ece094c031403180421e4403a87ab006216442ca87af13ae1e82018c0750f56008c0108791000a1e34262804300561eb420585b511d22c7c135826d00610086021802b0f5a16d40118003074a01d43d58597049e0944268878d0ece1e9422b80c90042028c56e818b02161b641b687988087010c30187ae808700ac3d680750f56008c2c880430e361c74477890b118225843cc807f0f222b6450687a480ff008c03a87ab049e09443c6876700d207140b44043804601d43d5800300861e4412782510c261e343b3854100d2133c051894f0b061b62021c00300ea1eac10e80430f1a094c3b3807f0f42270405180b3178d010e015802300ea1eac2c887ad0b6a000c021806880ff01d43d5821d0056008c2c887ad00061e54394813905a200143c684c50b4e1be447788c106462b7408882c280ab053c4dc402d896e2eca011c7a9004618043d740238f52000c016878d0596008c53487668047008c0938790804700b43c687a9041e000c26a8191003e1e640d6861100ea1eac2c8802b0f5a102c0568022805b1ea401587ad000601d43d58253049e1d9c3c8821d05a201c403786010f5e16bc2c8807f052a020406487a50c2212fc2d386f700aa1c5c3cc898b005a1e82040c00300560874168860100fe0a8c038826b01022b7414a80a3016601d43d587af0b2200ac3d685af043a000c19b8307032602442a084f50bda070438d814d11de058c4b187a48103087406a8827014602cc19b407f800608741688213026a18040158bed0c22080c161406591de251458385231615015601587ad05b600ba015c0750f5600ac04e8790805700ac03a87ab00aa1e341298767054603fa02ac1d7005701943c9860b000601543c8802b00c71e340028069016a07ba015c0030bf601543c887af00c61e9422b802b042a124c04d848680c701d43d58591098a169c37b8717078a2a8c37c89450f22000c3ca8729070e02041b182b900fa094c163876680ab01d404e87aa80971be434e86f70d4a018c03d402382da1e92003c26f0cd20cc2001c0750f56000c3d68007012a1e940648023095601543d4840b0c21008e03a87ab00061eb40258023000e02543d280c904d601fc4d0409581d6001c01180030f5a012c2d780750f56164c56e80c90f4a129458f81390c221ea42a385930b4e0cd437f82950d162b94161400780ea1eac3b380e90ece0e9410e80950f26) (q (ReplayFast.packedGroup 6 0x1364318804f03220fcc15e80d9164a06b2052c025002e16bc03f85190a8e16640c184dd161a2c6c38b81f303f209b421982a114c9022603f802501e60214006874710620ddc25c81c1002e146404480a50ef610ac202840d03ae16bc136898714022c3421981f911f102960608017038202240c0807f004a03cc042800d0dc20f7c1f3832504f5022603f802501e6021400681c1002e0ac40eb4085804a005c07985af0b9e070406080a900fe146442a82f3056e1c2438786cd0e2e1a7c04287f5043a08fc57882950556215c532818109b2013c0c886910786036408f849a810b01fc0128519002e03cc2d782b70e261afc387869f0e121c5c05488290e7e0704060859d010a060401d80890eea260452580a500d626e40a7847114162e9c2f982e311f21854065857d0c6d032e0da81b705650296012807f0a32005c2d782b70e261afc4c0859d0e121c5c330826d019502260708089014903ce0e080fd018301a4054885f004a155c0c6875b108a005c03f8519112204d42d7800d01be067451081f7074613dc36186cb0d8e1c5c340870f0dce01d428d85d30f4e03cc3868401080e0dc41bd854111f20ad41a886770182056440381bb152505662ce83671425030600b807f085210dc020889f06060f64060884a826b2244054885f004a01fc46480df16ae182a064c46b02b207e411d40a9826a183c3ad80170152009403f80df1442006403581c90192033a0e4c1c901bd060e03f80250946005c2a385190d861b8c3848182826b01a409a8025002e02a403f81e1033a2884021874d03ca07a43a3801900d626e404e8177110a0bf20f4c0170102009403f84bb0b5e146457782fc83cb005c012877b0ab21df20f0c13500860b740e041d780d6074e4b689b88197261c14b8217085a032a0c1cb3b03a6268209ac069004a02a400b85af00fe146444882b70e1e1b1c06f84bb160e15f443e4085802e1674388868b0e1e1b1c38487170d9a00942d7807f0a32151c22684a316761a5c0c185610abe073404240a9802e0094054804301fa070408a807f14421d34303824d019e221435b411580161e2207ec08112860a92054c07f004a005c07e85191192037c0ce8a2103ee010c3c3824d019e085411b8a93017622140c98145060a24dc24f829500d615042dd80f301521ba437240fd810212ec0e08943054a037a012c0fd004a04aa07ec0250c21029e16d8a430b4d009601280a70131039e5eb8282814f029c07380fd004a01a429e40fd8102029c03488e681cf1954053c017014e16bc03f8523004a16442058b1f056e019425084a5097a1c2438b80810b22010c04a809d01a6094401e81150d82007c35840d38ed20b2c37e40a78c12029c35b80250102250c0f240a7808618243c44025814e00942e7806900e5029e3068be5014e005c06985af00fe148c30682b701ce1c3c42f869f0d8e12a457884d3113e0c1407e81ef02071e7454940fd814e010c06ac24d01a9029e05380810c1a04d2069c609043500ae20485250409005e00b802b04a603f2015c22101fa005c01580090432008c03f822b00121d6c422819d020609340678b2303d2075c03585b517ca12ec28a840b056e089438786cf0d8e27440a880d310f9040e0048133065903f6011821903c200ac03f812f01d6041428a80fd00d22b7404a809d04921caa00bc023043200ac03f8103002e145402181c7097e093c06782910425005e015812f002d080e16d8108802f005c3c241038046086401581c700fe04bc07581050a2a195410185930b2e033c1488209020508964a282c5000d0866093802b15ba092435b402b80d20864015807f00460894117824f04a612ec28c80cf00861dec1488202845f00ac10c8043024e2b32015c2190056026c021878704570934403813316ce2c8a113c09b024e2322112c221025e0262110c12f0136230a10dc96911910866011807f024e078410c87cf0a4604bc07580fd17b5040e10181030b2e1f0c3d9813317d90866015820900fe07840938023025e041407585190086033c2cb8219031508260998630826b250c54941318f8200143fd402b80fe049c09a802b02aa04bc10485f5118900ae011813500fe010c093812f020a14642c984a5042200ac10d813104062f6a098c203019e01a40988816843701fc25280230b260866128821384062652108c081041f149c3e74135824e010c03f812f03c2067404d87871192230c25486c70e1e2304035813503ae087c0f4824d0486201a0f0c09b01bd05ee0f08768827b02540bd4131827a04d408b8b771376089407d81af068204c2105c13d11ad08262918168840b0b842c242038816099a0ffc68b022107be403860d100903ae2d2807f096e03aa08ec11d0005079612987ce83c70f543e141e184a21eca0efc24f0079075e1388117175507260218a5682030404296819a838f002452441c38d3a251455b41c181221f320dfc0430357182c3c4400791de176c4778945163a174c2d882e10b6616d4003407f80fe26b20d1c5af080a10b40d0415d8956151c51b86fb05e101fe0d5880100fe020453b407f80fe22d4599815d034504c609882c2835f098c07d807a835701fc12888b48347094c3e3407f8c1e01a4445809b0c0e22dc0d187c70c1a002450d88b3107a1d4c2d7807f056e1c3c388869f0d16) (ReplayFast.packedGroup 6 0x3c069818f073e025c00a400f802e16bc2c8800500fe129421d800f163d006608280190c12224a00cc10500260eac08280170b22001403f893300420c345f886f90086182400c8add025a142435b809d033606e40a4805d00b20762010c005020a182443084ed15ba04b40ed801d032e08ca00cc1c300fd00561fd831d0232048c1614013800a002406f400d853e217a002c005074a00540338994800b01fc0098155004a005c006855701d6164428c8043002a1dec0538004802b00341298012800b010c00b80250aae01fc28c800d01d6001400a859100262a4437f868b00561e9c03281550df225141a78151058a1c0c3288a2103ee1dec203806106c6192c34981870061004e00b8005004a00342ab80eb0b2201fc009801901262f6a00cc0690026005c0028025001a155c075859100fe146408585a70df200b40e98816802701a40218017000a16bc012800d0aae03ac2c8807f0a32005400c87b70e5a02043e0876901fe05f44da80750dee1be437f8407081e09b435287170d3a251434587b5002600ac01087c3006e0b0c0f880770aca1c341a886750d260c041bf8a1d00fa030c063807b04961eca010c017004a155c03f800d000a005402180190f82164407f86f907060b544a280130b5e26d413687b500ea02043dd83d5060a008449b82a312fe036c0ca82c300f6023414d4021808600640bd800c8033003400c88550ef6008406685308043006400b80250aae0034002801500b5006600b80250aae01fc0068005002a16bc2c880190eea26d4040807504da009c408861b04a21fd200cc00d004209ac03a8027019a033c128800d000a005c2c880250aae03ac010826b04da01d401385a70df21bfc345802b0d3a1bdc38b85af0e4a1dbc10f80190efa00dc161820d0682080407d81af04be17240748232806f0a5407a80470bde01f41b04019802e00342c880250aae03ac2d380550031009e00b80050b5e009400681830e2e299414a82c303e20572010c017000a16bc012800d0b2226d403f40158b9e02a2009c017000a16bc006859100fe00944da81b102b900160128017001a164403f8005002605541298241002a06ac3058772802b2fc41bb81ff0dfd004e0028013010a2f72009c60b008600141868025002e00342ab80eb0b2201fc2d2851917e20ddc37f80270d16157c2a0801309ee055c3d9821503760082009c00d00fe009428c8005002e16445f886f9005a2f5c2ab80eb06ee1bfc345855f0a82009c02480e7015600dc05d8013017a064402f86330b820052024c00d00fe009428c8005002e16445f886f9005a009c24c8037002608542b9804e806f0944006402b804a005c006855701d6029403f40278dfe1a2c37c89450dee1b340128017001a155c075807f0a3208f2002c00d000a009c0158253035500ae03f800d004a005c0138a21000a1644305886100c2202402882c7114201c4037877300962a42013c005004e182c3e74027804e00140158861101203345ee807f089a005c0128547001a155c075851901fe1bdc37c86ff02d21b344a2868b02a62b0423585610abe10540c282e103f21932015c0050c15009e002800d008609440d540198df2251437b8717004a005c006855701d6164403f851908e611b40fa82d5089600da002c025002e00342d28557000a04dc00680270032094c024401980c2006403f8025002e28843fa87330fe21ff401580f10ff5009e00c819d0112087410a80b7004e05dc0a089c10e96221c41a802a8113018439987f10056073a002c2110112009400b800d0aae03ac2c8807f0a3200143dd87b3042a053c11b80270d82051c0a080430b4e05a40fa86f7110a1c5c0a28305052a027a009cbd7016a1fea002c07f004a14640068bd7000a004c149821d042a053c04a81690161004e0068bd7004a01fc28c8293042a053c0b5809502d2004c3584005800a1bca044c089002e003401285570153169409b40a58a961052044c00d0086002e128800a810b009400b800d00fe14642c88bf103861be2030c24f0019016e00b800d0b2201fc012855701d6169c37f868b0df2251428c8547089a05a42b080c90abd00de26d83d5060a06cc0728327073e0134103401980fe00340128017144205542ab80eb0b2214642178a0f03ea1bdc37c86ff0ce61a9438b89450d16152c4c580190de100ae01281f700fe055400b800d0aae03ac2c8851900c22a4437b87030df21bfc38b8659128a00ac345814d02a2144c2398333006e044417186530a9606f40ea4019831215f41dd810f12f50036060860f001a033c02d80170b5e009403f8085097600641bb8afd04da01ac1358a21033a022453b4019802e0034042802500fe016c510819d01521cfc3fa801900d626e4044c937004e064c0bb400d80d201fc042802500b6022400685428113005c03f8085004a12ec02d85af0b9e0554054851910aa0bcc15b86ab0e1e18943638aed160d016e060860f004a01fc04284bb03ee055400b85190112010c052837702221b8c37786e50dce1c5c32889450cfa15d406587891012011441f81a502f22c8c49b8295024201ac540807d00b60f14551882e8197181c06040a5818202a414f4089810a010c1268114810b0304307806901e6070406080a9004a01fc04284b906ee00343a380890ff604c410e80a50302)))) (q (q (ReplayFast.packedGroup 6 0x18340408031024a004c0398041001e033c00e8a630121010601c80470331007604d8081006e02540188009001e024401c81f70a3a16bc23a842f013a1baa009c0070c1a004c1f280490082014c02c804d06720cec09c801c80af02040388a76801f0204007405596e600e2015c043005600943c382fd01bd013e01b86b680570204015806d14ed00ae0408167001f003c00a8033005a162c015403980b6015c02785ab00aa020453b8037012a009c01c405b80b6015c027806900aa020401b8051012a0054013806680b7015c02d804f00aa020401b85ab012a00e613982cf0071015e02b807b004b02040128a7680f7010c02b8077843a0204119806d806e025404e80770089015e021805700da0cba03cc037174101de12986fc80e30254022406f813a0c4a012c025152501b602b819d01bd019e16781ec80af015c0678167049e266a02bc05500ae00540158033810200b401b822300660b32032c51d02e5006600c808a80030314000406181de0002008c01100010016002834c80bf07f4000405d845a000202dc0f9000101660af800080af133c000405588ae0002028c4ff0001013e26580008097091c000404980ae0002023cbcf000101165c2800080832414000403b86ba000201bc737000100ce0f38000806329e4000402f966e0002016c9ed000100ae2408000804f05d4000402582c6000200fc4830001006e242800080331384000401789ca000200ac16d0001004e1768000801f139c000400789c60002002c4630003003c0038069000214f400980050029004e034800f00021fec000800701c213c2007c0690002001406840078caa0006009800f074a001c000801900862b32009c001000e182412e40018026006c0028001042a02545da40018aae003c2d28001026e005a009c01b0026003c00382510351006e00782530027004c003800500861e2410a835302ca2542009c017001e004c03f801b0086072a00dc01b000a004c55885068037033c127800e8027001c553400f800a002400280071192003c10a81611525003e403800f049a004a007c005038d001e00280090086006c00782530002005c2c8807f001e2a4437b87170b5e102c38086bf00761be434e886f11de1b3425f817d0a4214442688725034e080c08480ed06a2068423286470d2610bc40d877d000e087400f807d02420ca459189c90329007e1c08abe800f001c007401b800a2b741248a92801f005c2d783a5000201fc009800f0b221342003c001002e164403f85af081612fc474826b09a2077a000c005000201a4068800500120004002801b0002037c00080430f0e0934403800501ee0094000806b108a005c2d785cf00ea001456e807f0c22230c40584bb0ba6001c38786e50d3e1b1c0138b0110be007c0a180bf0e3213e403f869f0d8e12ec0a889650eb6211452589d10c3a0b845748330804b1004000806b0b9e01d40028add00fe1844461880b0976009434d86c30dc6009c00f8b4910bd009e03f84bb002e151c59d856103e2067c1618295010d009600280010c22230c200806b0e2e009c00f8024804f1c5c366821d002e01fc53d89cb1581007e00f88851525007e10e807515ba007c1ea8121023a09a2012c07f0002005c0028611118612ec2e7880b043a06743c3807515ba217c27b82db008a00944e8867b0e1e212c22182fb02060c5453d889f052a07aa012c69d128a2bca00dc0090007182c46440018002000c12986548007000432a806900021f0403a861101d6182c449806d002e164412887fb00360094001401b800a2e3a000c01b000a2b7403a824f019e010c00082a30586077407d825f03a20c2a000c0690036184404c807f04a606fc28a801700ea12fc2c88001004b10040be401b8036008630881048037010c03a80050c16005c01085af004a01fc28a84b70aae2b742c880ff02fa26d437b86f90dfe1004203840f0e2e2514016868b003609bc12a8aa300061eec01382c303e215842a38add0586077410e81eb048a221406b80a0804f1cb403f8515096e005c07f86f90d3a1bdc38b859102fa100403a8005052a0484509804700fa0e1408e836103c60102001c00515ba071409680b9012a0484156805d0202000a012c00515ba033c128889b02ad006e03f82c5000a005c33286670c920d7c22789c510e6151431b801b027d0086305800515ba083a00fc1eb027602ba00ec2610235003e00b80190b5e004c2c8807f000a102c00787b70e5a010c3b4801d0f76055c3d9801f00422c7c2d385110a421bdc0d08717085e1f0c1828025004d008600b802101c61f0a010c07f002e164400e87bb000a0c1401380210049009e5da830a804b08a455d8b3e8043005c2d7807f0e361a7447782b708d229c200fc72d0f6e102c00b85af0b2201fc22684a5163e169c28885210dee068c0d086cd0866206c1a5848f0a9e05e41b2814b1645007616d802f17e1003e00c840b0026005c2c8807f015a004c00c8043020a0014007801d002a1fd200ec00502b613b400e8021003e2b7401e40218816005c2d7859100fe11342528b1f0b4e142428885210dee1be438086cd0d3a1afc019886f0342206c1a585410a9e15c446e8371025100763b68015825a0c2a007c00f04a21dd2007c10504a213b400b8079046a00140ad877d15ba04b40ed801d09e6) (q (ReplayFast.packedGroup 4 0x3200cc0190eda094c01c801710121fc400387f5000212ac2cc87b3005e169c2c58a330dee1c0437f80290e2e1a0435f868b009600743054019802e002e005818a8003005c0108019000200ec143824f043500ee03c860900b9006600b80210032086c304810c8043201430488088033005c01f81050c12062a00bc043019e008400c8017049a183c3c34035800e05ba010c03f0033010c00b8031019e006401040318c1e037a00cc039003201d40408035056200c4037802c806300e425685470e5a1da40188a37018e0efc37b4035807202042d78035066a0a5414b80b90f6900d60308a9c8043005c0104019800e00d43dd4017808600e40208017003200ec28e8427019e093432a403b8aae173c00481368033020400b803d01aa00fc00b40019336028c00a8007003202cc00080b70075005e01c85af0b3200460038081012a00dc022823300d2027409e858b00a22e7436081fb059a0a2400b80110e31010600387f5000e23b40038279006b0204003894313e500c601c851d0b5e164c0ae8335010605f40f981f902260fdc1608438805700e409981170415007601c85990a8e07341bb8913006a158c06e851f0a1e07e41e7836511ba041c5b44007800e181c0154013849a037a007c03909560192003c0430056183c01c802b000e) (ReplayFast.packedGroup 3 0xda2000c003000a000411340038072168400180050002026c52b4003800a0704030800300d500160218001000a002409388088013002c002c0cf0002093c01180390b26000c0408095006e01144dc82f6800716d400840018086033c00c8001002e000c0ce80050c160a02002c039095e05fc2a38599006a298c1438005001207dc01b8b510dc61b3438b848d00aa112c1e5806a800b004c3c340038032005c002860f0005001601c801700320704006806100d6005400080550e3e1a2c4898509000a2f5c017858b0446181c00f80290de9001601c8001002e00640e0800d1226142400a88c9000a00cc00d400d800e))) (q (ReplayFast.packedGroup 2 0x87402f805700c60262003c0390b26173c0028001043a017c003817110ba003c135826d005a00ac408400580860014001c0030c0e0026040804e800b000c01c85cf0002087402f800700d2020404a808f14ee00dc28e8027173a109c35840038002009403b80018086033c0008005010200c404a8037049a) (q (ReplayFast.packedGroup 1 0x18440028001004a04ac01c8001043a017c0ae81f700ad0016002809b000a001c0938008800f00040128005025e001c01c84b10b26169c37f868b0002) (ReplayFast.packedGroup 0 0x218003000a008c002860f000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2446799 : (runProg 6 (evenMask 217) (s2446799,get4 s2446799 0) p2446799).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1.H4 := by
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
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
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z546 := (m.sepC 11 (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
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
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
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
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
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
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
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
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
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
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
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
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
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
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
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
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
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
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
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
  intro h14 h28 h44 h58 h64 h74 h90 h96 h122 h123 h128
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u26 := (R u90 Z1288 90)
  have u92 := (R u28 Z1394 28)
  have u32 := (R u96 Z1606 96)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2446799 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4044,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u96 Z1213 96),Z2329,(R u128 (R u96 Z3299 96) 128)⟩,⟨⟨(R u7 Z339 7),Z4129,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1535,(R Z2591 u122 122),Z3658⟩,⟨(R Z651 u69 69),Z1788,(R u101 Z2729 101),Z3863⟩,⟨Z932,Z2034,(R (R u57 Z2929 57) u58 58),Z3954⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4061,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u121 (R u90 Z1270 90) 121),Z2377,Z3331⟩,⟨⟨(R u74 Z467 74),Z4145,(R u74 Z467 74),(R u74 Z467 74)⟩,(R Z1574 u32 32),Z2647,Z3712⟩,⟨(R u71 Z749 71),Z1865,Z2770,Z3885⟩,⟨(R u28 Z981 28),(R u121 Z2109 121),(R u57 Z3014 57),(R Z3972 u14 14)⟩⟩,⟨⟨⟨Z158,Z4094,Z158,Z158⟩,Z1384,(R (R Z2458 u44 44) u64 64),Z3449⟩,⟨⟨(R u74 Z488 74),Z4161,(R u74 Z488 74),(R u74 Z488 74)⟩,(R u128 (R u96 Z1647 96) 128),Z2663,Z3763⟩,⟨(R u65 Z840 65),(R u101 Z1898 101),Z2806,Z3916⟩,⟨Z1054,(R Z2195 u44 44),(R u121 Z3136 121),Z3990⟩⟩,⟨⟨⟨Z293,Z4112,Z293,Z293⟩,Z1495,Z2537,Z3589⟩,⟨Z546,Z1729,Z2686,Z3825⟩,⟨(R u90 Z895 90),(R u37 (R u7 Z1962 7) 37),(R Z2881 u64 64),Z3936⟩,⟨(R u7 Z1145 7),Z2261,Z3193,Z4009⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4048,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u96 Z1222 96),Z2340,(R u128 (R u96 Z3305 96) 128)⟩,⟨⟨(R u7 Z343 7),Z4133,(R u7 Z343 7),(R u7 Z343 7)⟩,(R u96 Z1540 96),Z2597,Z3666⟩,⟨(R u7 Z714 7),Z1814,Z2753,Z3873⟩,⟨Z945,Z2058,(R u121 Z2942 121),Z3958⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z4079,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,(R u121 Z1277 121),Z2382,Z3352⟩,⟨⟨(R u74 Z473 74),Z4149,(R u74 Z473 74),(R u74 Z473 74)⟩,(R u96 Z1583 96),Z2651,Z3719⟩,⟨Z776,Z1869,Z2784,(R Z3897 u14 14)⟩,⟨Z999,(R (R Z2138 u44 44) u58 58),(R u128 Z3095 128),(R Z3976 u14 14)⟩⟩,⟨⟨⟨Z163,Z4099,Z163,Z163⟩,(R (R Z1392 u92 92) u123 123),Z2483,Z3491⟩,⟨⟨Z509,Z4165,Z509,Z509⟩,(R u37 (R u1 Z1677 1) 37),Z2667,Z3780⟩,⟨(R u65 Z849 65),Z1905,Z2813,Z3922⟩,⟨Z1077,(R Z2219 u123 123),(R u121 Z3149 121),Z3994⟩⟩,⟨⟨⟨(R u7 Z316 7),Z4116,(R u7 Z316 7),(R u7 Z316 7)⟩,Z1499,Z2553,Z3604⟩,⟨(R u74 Z574 74),Z1749,Z2690,Z3829⟩,⟨Z903,(R u101 (R u71 Z1988 71) 101),(R u128 Z2894 128),Z3940⟩,⟨(R u71 Z1167 71),Z2266,Z3231,Z4014⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4053,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1227,(R Z2354 u14 14),(R u128 (R u96 Z3310 96) 128)⟩,⟨⟨(R u71 Z369 71),Z4137,(R u71 Z369 71),(R u71 Z369 71)⟩,(R u90 Z1544 90),Z2619,Z3689⟩,⟨(R u7 Z723 7),(R Z1839 u44 44),Z2758,Z3877⟩,⟨Z952,(R u57 Z2070 57),(R u57 Z3000 57),(R Z3963 u14 14)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4085,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u90 (R u74 Z1331 74) 90),Z2389,Z3384⟩,⟨⟨(R u74 Z479 74),Z4153,(R u74 Z479 74),(R u74 Z479 74)⟩,Z1590,Z2655,Z3733⟩,⟨(R u96 Z798 96),(R u37 Z1880 37),Z2793,Z3902⟩,⟨(R Z1021 u92 92),Z2145,(R u57 Z3110 57),Z3980⟩⟩,⟨⟨⟨Z185,Z4103,Z185,Z185⟩,(R u28 Z1404 28),(R u57 Z2497 57),Z3515⟩,⟨Z525,(R u101 (R u65 Z1703 65) 101),Z2678,Z3787⟩,⟨Z868,(R u37 Z1911 37),Z2829,Z3926⟩,⟨Z1093,Z2251,Z3178,Z3998⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4121,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u96 (R u90 Z1527 90) 96),(R Z2566 u58 58),Z3632⟩,⟨(R Z597 u92 92),Z1755,Z2694,Z3833⟩,⟨(R u90 Z907 90),Z2011,Z2908,Z3946⟩,⟨Z1182,Z2270,(R Z3235 u64 64),Z4036⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z4057,(R u1 Z42 1),(R u1 Z42 1)⟩,(R u57 Z1253 57),Z2370,Z3322⟩,⟨⟨(R u74 (R u65 Z418 65) 74),Z4141,(R u74 (R u65 Z418 65) 74),(R u74 (R u65 Z418 65) 74)⟩,Z1568,(R Z2642 u123 123),Z3696⟩,⟨(R u71 Z740 71),(R Z1844 u44 44),Z2766,Z3881⟩,⟨Z966,(R u121 Z2096 121),(R u57 Z3010 57),(R Z3968 u14 14)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4089,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u28 Z1347 28),Z2404,Z3390⟩,⟨⟨(R u90 (R u74 Z483 74) 90),Z4157,(R u90 (R u74 Z483 74) 90),(R u90 (R u74 Z483 74) 90)⟩,(R u96 Z1634 96),Z2659,Z3758⟩,⟨(R u96 Z803 96),(R u101 Z1891 101),Z2797,Z3908⟩,⟨Z1032,Z2170,(R u57 Z3117 57),Z3986⟩⟩,⟨⟨⟨Z189,Z4107,Z189,Z189⟩,Z1469,(R u121 Z2519 121),Z3534⟩,⟨Z535,Z1724,Z2682,Z3805⟩,⟨Z883,(R u101 Z1932 101),Z2862,Z3932⟩,⟨Z1103,Z2256,(R Z3183 u58 58),Z4005⟩⟩,⟨⟨⟨(R u71 Z332 71),Z4125,(R u71 Z332 71),(R u71 Z332 71)⟩,(R u90 Z1531 90),Z2583,Z3651⟩,⟨(R (R Z623 u5 5) u14 14),Z1763,Z2700,Z3859⟩,⟨Z917,Z2029,(R u57 Z2923 57),Z3950⟩,⟨Z1198,Z2299,(R u128 Z3247 128),Z4040⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4045,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1215,Z2330,(R u128 (R u96 Z3300 96) 128)⟩,⟨⟨(R u7 Z340 7),Z4130,(R u7 Z340 7),(R u7 Z340 7)⟩,(R u96 (R u90 Z1537 90) 96),(R Z2592 u122 122),Z3661⟩,⟨Z702,Z1791,(R u101 Z2738 101),Z3864⟩,⟨Z935,Z2054,(R u121 Z2939 121),Z3955⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z4062,(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,(R u121 (R u90 Z1271 90) 121),Z2378,Z3333⟩,⟨⟨(R u90 (R u74 Z469 74) 90),Z4146,(R u90 (R u74 Z469 74) 90),(R u90 (R u74 Z469 74) 90)⟩,(R u96 Z1580 96),Z2648,Z3713⟩,⟨(R u71 Z751 71),Z1866,Z2771,Z3886⟩,⟨Z982,Z2112,(R u57 Z3015 57),(R Z3973 u14 14)⟩⟩,⟨⟨⟨Z160,Z4096,Z160,Z160⟩,(R (R Z1389 u92 92) u123 123),(R Z2459 u64 64),Z3469⟩,⟨⟨Z493,Z4162,Z493,Z493⟩,(R u96 (R Z1653 u92 92) 96),Z2664,Z3775⟩,⟨(R u65 Z843 65),(R u101 Z1899 101),Z2807,Z3919⟩,⟨(R Z1072 u69 69),Z2205,(R u121 Z3137 121),Z3991⟩⟩,⟨⟨⟨(R Z298 u69 69),Z4113,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1496,Z2541,Z3596⟩,⟨(R u28 Z552 28),Z1732,Z2687,Z3826⟩,⟨(R u90 Z899 90),(R u37 (R u7 Z1971 7) 37),(R Z2884 u64 64),Z3937⟩,⟨(R u7 Z1149 7),Z2262,(R Z3209 u122 122),Z4010⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4049,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u96 Z1223 96),Z2341,(R u128 (R u96 Z3306 96) 128)⟩,⟨⟨(R u7 Z344 7),Z4134,(R u7 Z344 7),(R u7 Z344 7)⟩,(R u96 Z1541 96),Z2615,Z3668⟩,⟨(R u7 Z719 7),Z1817,Z2754,Z3874⟩,⟨Z947,Z2061,(R u121 Z2943 121),Z3959⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4080,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u121 Z1279 121),Z2383,Z3353⟩,⟨⟨(R u90 (R u74 Z476 74) 90),Z4150,(R u90 (R u74 Z476 74) 90),(R u90 (R u74 Z476 74) 90)⟩,(R u96 Z1584 96),Z2652,Z3721⟩,⟨(R (R Z779 u14 14) u32 32),Z1870,Z2788,(R Z3898 u14 14)⟩,⟨(R Z1017 u92 92),(R (R (R Z2140 u10 10) u44 44) u58 58),(R (R (R Z3102 u92 92) u122 122) u123 123),(R Z3977 u14 14)⟩⟩,⟨⟨⟨Z179,Z4100,Z179,Z179⟩,(R Z1393 u123 123),Z2488,Z3500⟩,⟨⟨Z512,Z4166,Z512,Z512⟩,(R u37 (R u1 Z1678 1) 37),Z2675,Z3782⟩,⟨(R u65 Z856 65),(R u37 Z1906 37),Z2815,Z3923⟩,⟨Z1082,(R Z2220 u123 123),(R u121 Z3150 121),Z3995⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z4118,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1500,(R Z2562 u58 58),Z3610⟩,⟨(R u74 Z576 74),Z1750,Z2691,Z3830⟩,⟨(R u90 Z904 90),(R u101 (R u71 Z1997 71) 101),(R u128 Z2896 128),Z3941⟩,⟨(R u71 Z1172 71),Z2267,(R Z3232 u64 64),Z4015⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4054,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u96 Z1228 96),Z2359,(R u128 Z3311 128)⟩,⟨⟨Z386,Z4138,Z386,Z386⟩,(R u90 Z1545 90),Z2630,Z3690⟩,⟨(R u7 Z725 7),Z1841,Z2760,Z3878⟩,⟨Z958,(R u57 Z2074 57),(R u57 Z3001 57),(R Z3964 u14 14)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4086,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R (R (R u90 Z1336 90) u92 92) u122 122),Z2392,Z3385⟩,⟨⟨(R u90 (R u74 Z480 74) 90),Z4154,(R u90 (R u74 Z480 74) 90),(R u90 (R u74 Z480 74) 90)⟩,Z1597,Z2656,Z3746⟩,⟨(R u96 Z800 96),(R u37 (R Z1888 u5 5) 37),Z2794,Z3905⟩,⟨(R Z1022 u92 92),(R u74 Z2152 74),(R u57 Z3111 57),Z3982⟩⟩,⟨⟨⟨Z186,Z4104,Z186,Z186⟩,(R u28 Z1414 28),(R u57 Z2499 57),Z3524⟩,⟨Z526,(R u101 (R u65 Z1704 65) 101),Z2679,Z3789⟩,⟨Z871,(R u37 Z1912 37),Z2833,Z3927⟩,⟨Z1094,Z2252,(R (R Z3179 u58 58) u64 64),Z4000⟩⟩,⟨⟨⟨(R u71 Z327 71),Z4122,(R u71 Z327 71),(R u71 Z327 71)⟩,(R u96 Z1528 96),(R Z2567 u58 58),Z3635⟩,⟨Z599,Z1758,Z2696,Z3835⟩,⟨(R u90 Z908 90),Z2025,(R u57 Z2919 57),Z3947⟩,⟨Z1186,Z2271,(R Z3236 u64 64),Z4037⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4058,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u57 Z1254 57),Z2372,Z3324⟩,⟨⟨(R u74 (R u65 Z422 65) 74),Z4142,(R u74 (R u65 Z422 65) 74),(R u74 (R u65 Z422 65) 74)⟩,Z1569,(R Z2644 u123 123),Z3707⟩,⟨(R u71 Z742 71),Z1852,Z2767,Z3882⟩,⟨Z969,(R u121 Z2100 121),(R u57 Z3011 57),(R Z3969 u14 14)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4090,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u28 Z1349 28),Z2432,Z3410⟩,⟨⟨(R u74 Z484 74),Z4158,(R u74 Z484 74),(R u74 Z484 74)⟩,(R u128 (R u96 Z1636 96) 128),Z2660,Z3759⟩,⟨(R u96 Z804 96),(R u101 Z1892 101),Z2799,Z3913⟩,⟨(R Z1046 u5 5),(R Z2191 u44 44),(R u57 Z3118 57),Z3987⟩⟩,⟨⟨⟨(R (R Z269 u5 5) u14 14),Z4108,(R (R Z269 u5 5) u14 14),(R (R Z269 u5 5) u14 14)⟩,Z1470,(R u121 Z2523 121),Z3545⟩,⟨Z538,Z1726,Z2683,Z3820⟩,⟨(R Z885 u26 26),(R u101 Z1936 101),Z2869,Z3933⟩,⟨Z1124,Z2257,(R (R Z3184 u58 58) u64 64),Z4006⟩⟩,⟨⟨⟨(R u71 (R Z333 u69 69) 71),Z4126,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u90 Z1532 90),Z2586,Z3653⟩,⟨Z628,Z1765,(R u37 Z2703 37),Z3860⟩,⟨Z921,Z2030,(R u57 Z2924 57),Z3951⟩,⟨Z1201,(R u101 Z2304 101),(R u128 (R u96 Z3294 96) 128),Z4041⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4046,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u96 Z1219 96),Z2332,(R u128 Z3301 128)⟩,⟨⟨(R u7 Z341 7),Z4131,(R u7 Z341 7),(R u7 Z341 7)⟩,(R u96 (R u90 Z1538 90) 96),(R Z2593 u122 122),Z3663⟩,⟨(R u7 Z710 7),Z1799,(R u101 Z2740 101),Z3866⟩,⟨Z938,Z2055,(R u121 Z2940 121),Z3956⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4063,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u121 Z1274 121),Z2379,Z3337⟩,⟨⟨(R u74 Z470 74),Z4147,(R u74 Z470 74),(R u74 Z470 74)⟩,(R u96 Z1581 96),Z2649,Z3716⟩,⟨Z758,Z1867,Z2772,Z3895⟩,⟨Z993,Z2117,Z3052,(R Z3974 u14 14)⟩⟩,⟨⟨⟨Z161,Z4097,Z161,Z161⟩,(R (R Z1390 u92 92) u123 123),(R (R Z2460 u44 44) u64 64),Z3472⟩,⟨⟨Z497,Z4163,Z497,Z497⟩,(R u37 (R u1 Z1666 1) 37),Z2665,Z3776⟩,⟨(R u65 Z845 65),(R u101 Z1901 101),Z2808,Z3920⟩,⟨(R Z1073 u69 69),Z2211,(R u121 Z3138 121),Z3992⟩⟩,⟨⟨⟨(R u7 Z306 7),Z4114,(R u7 Z306 7),(R u7 Z306 7)⟩,Z1497,Z2547,Z3601⟩,⟨(R (R Z568 u10 10) u44 44),Z1734,Z2688,Z3827⟩,⟨(R u90 Z901 90),(R u37 (R u7 Z1973 7) 37),(R Z2885 u64 64),Z3938⟩,⟨(R u71 Z1158 71),Z2263,Z3211,Z4011⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4051,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u96 Z1225 96),Z2343,(R u128 (R u96 Z3308 96) 128)⟩,⟨⟨(R u71 Z366 71),Z4135,(R u71 Z366 71),(R u71 Z366 71)⟩,(R u96 Z1542 96),Z2616,Z3670⟩,⟨(R u7 Z720 7),Z1818,Z2755,Z3875⟩,⟨Z948,Z2064,(R u121 Z2944 121),(R Z3960 u14 14)⟩⟩,⟨⟨⟨Z88,Z4083,Z88,Z88⟩,(R u121 Z1280 121),Z2385,Z3372⟩,⟨⟨(R u74 Z477 74),Z4151,(R u74 Z477 74),(R u74 Z477 74)⟩,(R u96 Z1585 96),Z2653,Z3722⟩,⟨(R u96 Z790 96),(R u37 Z1873 37),Z2790,Z3899⟩,⟨(R Z1018 u92 92),(R (R (R Z2141 u10 10) u44 44) u58 58),Z3105,(R Z3978 u14 14)⟩⟩,⟨⟨⟨Z183,Z4101,Z183,Z183⟩,(R u28 Z1402 28),(R u57 Z2490 57),Z3505⟩,⟨⟨Z522,Z4167,Z522,Z522⟩,(R u101 (R u65 Z1692 65) 101),Z2676,Z3784⟩,⟨Z859,(R u37 Z1907 37),Z2817,Z3924⟩,⟨Z1087,(R Z2221 u123 123),Z3155,Z3996⟩⟩,⟨⟨⟨(R u71 Z319 71),Z4119,(R u71 Z319 71),(R u71 Z319 71)⟩,Z1509,(R Z2563 u58 58),Z3613⟩,⟨Z579,Z1752,Z2692,Z3831⟩,⟨(R u90 Z905 90),(R u101 (R u71 Z1999 71) 101),(R u128 Z2900 128),Z3943⟩,⟨(R u71 Z1174 71),Z2268,(R Z3233 u64 64),Z4016⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4055,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1231,Z2361,Z3318⟩,⟨⟨(R Z410 u10 10),Z4139,(R Z410 u10 10),(R Z410 u10 10)⟩,Z1553,Z2632,Z3691⟩,⟨(R u71 Z736 71),(R Z1842 u44 44),Z2764,Z3879⟩,⟨Z961,(R u57 Z2076 57),(R u57 Z3002 57),(R Z3966 u14 14)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4087,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1341,Z2394,Z3386⟩,⟨⟨(R u74 Z481 74),Z4155,(R u74 Z481 74),(R u74 Z481 74)⟩,Z1598,Z2657,Z3756⟩,⟨(R u96 Z801 96),(R u101 Z1889 101),Z2795,Z3906⟩,⟨Z1027,(R u74 Z2156 74),(R u57 Z3112 57),Z3983⟩⟩,⟨⟨⟨Z187,Z4105,Z187,Z187⟩,Z1447,(R u57 Z2503 57),Z3525⟩,⟨Z529,Z1712,Z2680,Z3791⟩,⟨Z877,(R u37 Z1913 37),Z2856,Z3928⟩,⟨Z1099,Z2254,(R (R Z3180 u58 58) u64 64),Z4001⟩⟩,⟨⟨⟨(R u71 Z328 71),Z4123,(R u71 Z328 71),(R u71 Z328 71)⟩,(R u96 Z1529 96),Z2574,Z3644⟩,⟨Z611,Z1760,Z2698,Z3854⟩,⟨(R u90 Z910 90),Z2026,(R u57 Z2920 57),Z3948⟩,⟨Z1189,Z2275,(R u128 Z3245 128),Z4038⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z4059,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,(R u121 (R u90 Z1265 90) 121),Z2373,Z3327⟩,⟨⟨(R u65 Z424 65),Z4143,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1571,(R Z2645 u123 123),Z3708⟩,⟨(R u71 Z746 71),Z1853,Z2768,Z3883⟩,⟨Z970,(R u121 Z2102 121),(R u57 Z3012 57),(R Z3970 u14 14)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4091,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1358,Z2435,Z3439⟩,⟨⟨(R u90 (R u74 Z485 74) 90),Z4159,(R u90 (R u74 Z485 74) 90),(R u90 (R u74 Z485 74) 90)⟩,(R u128 (R u96 Z1641 96) 128),Z2661,Z3760⟩,⟨Z811,(R u101 Z1895 101),Z2800,Z3914⟩,⟨(R Z1049 u5 5),(R Z2193 u44 44),(R u57 Z3123 57),Z3988⟩⟩,⟨⟨⟨Z287,Z4110,Z287,Z287⟩,Z1473,(R u121 Z2525 121),Z3546⟩,⟨Z540,Z1727,Z2684,Z3823⟩,⟨(R u90 Z892 90),(R u101 Z1937 101),Z2875,Z3934⟩,⟨Z1128,Z2258,(R u128 Z3186 128),Z4007⟩⟩,⟨⟨⟨Z334,Z4127,Z334,Z334⟩,(R u90 Z1533 90),(R Z2588 u122 122),Z3654⟩,⟨Z635,Z1773,(R u37 Z2719 37),Z3861⟩,⟨Z924,Z2031,(R u57 Z2926 57),Z3952⟩,⟨(R Z1203 u32 32),(R u101 Z2317 101),(R u128 Z3296 128),Z4042⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4047,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1221,Z2335,(R u128 (R u96 Z3303 96) 128)⟩,⟨⟨(R u7 Z342 7),Z4132,(R u7 Z342 7),(R u7 Z342 7)⟩,(R u96 (R u90 Z1539 90) 96),Z2594,Z3665⟩,⟨(R u7 Z713 7),Z1813,(R u101 Z2745 101),Z3868⟩,⟨Z943,Z2056,(R u121 Z2941 121),Z3957⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z4064,(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,(R u121 Z1276 121),Z2381,Z3339⟩,⟨⟨(R u90 (R u74 Z472 74) 90),Z4148,(R u90 (R u74 Z472 74) 90),(R u90 (R u74 Z472 74) 90)⟩,(R u96 Z1582 96),Z2650,Z3718⟩,⟨Z765,Z1868,Z2783,Z3896⟩,⟨Z997,Z2122,(R (R (R Z3073 u44 44) u58 58) u64 64),(R Z3975 u14 14)⟩⟩,⟨⟨⟨Z162,Z4098,Z162,Z162⟩,(R (R Z1391 u92 92) u123 123),(R (R Z2461 u44 44) u64 64),Z3475⟩,⟨⟨Z503,Z4164,Z503,Z503⟩,(R u37 (R u1 Z1672 1) 37),Z2666,Z3778⟩,⟨(R u65 Z847 65),(R u101 (R Z1904 u69 69) 101),Z2811,Z3921⟩,⟨Z1076,(R Z2217 u123 123),(R u121 Z3144 121),Z3993⟩⟩,⟨⟨⟨(R u7 Z315 7),Z4115,(R u7 Z315 7),(R u7 Z315 7)⟩,Z1498,Z2551,Z3602⟩,⟨(R u74 Z573 74),Z1735,Z2689,Z3828⟩,⟨Z902,(R u37 (R u7 Z1974 7) 37),(R u128 Z2887 128),(R Z3939 u14 14)⟩,⟨(R u71 Z1161 71),Z2265,Z3225,Z4013⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4052,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u96 Z1226 96),Z2346,(R u128 (R u96 Z3309 96) 128)⟩,⟨⟨(R u71 Z367 71),Z4136,(R u71 Z367 71),(R u71 Z367 71)⟩,(R u90 Z1543 90),Z2618,Z3672⟩,⟨(R u7 Z722 7),Z1819,Z2757,Z3876⟩,⟨Z950,(R u57 Z2067 57),(R (R (R u121 Z2945 121) u122 122) u123 123),(R Z3961 u14 14)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4084,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u90 (R u74 Z1322 74) 90),Z2388,Z3382⟩,⟨⟨(R u90 (R u74 Z478 74) 90),Z4152,(R u90 (R u74 Z478 74) 90),(R u90 (R u74 Z478 74) 90)⟩,(R u96 Z1586 96),Z2654,Z3724⟩,⟨(R u96 Z796 96),(R u37 Z1879 37),Z2792,Z3900⟩,⟨(R Z1020 u92 92),(R (R (R Z2143 u10 10) u44 44) u58 58),(R u57 Z3106 57),(R Z3979 u14 14)⟩⟩,⟨⟨⟨Z184,Z4102,Z184,Z184⟩,(R u28 Z1403 28),(R u57 Z2493 57),Z3506⟩,⟨Z523,(R u101 (R u65 Z1698 65) 101),Z2677,Z3786⟩,⟨Z864,(R u37 Z1910 37),Z2824,Z3925⟩,⟨Z1091,(R Z2222 u123 123),Z3158,Z3997⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4120,(R u71 Z320 71),(R u71 Z320 71)⟩,(R (R (R Z1521 u14 14) u26 26) u32 32),(R Z2565 u58 58),Z3620⟩,⟨Z581,Z1754,Z2693,Z3832⟩,⟨Z906,(R u101 (R u71 Z2000 71) 101),(R u128 Z2902 128),Z3944⟩,⟨(R u71 Z1175 71),Z2269,(R Z3234 u64 64),Z4034⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4056,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u57 Z1248 57),Z2365,Z3321⟩,⟨⟨(R u74 (R u65 Z415 65) 74),Z4140,(R u74 (R u65 Z415 65) 74),(R u74 (R u65 Z415 65) 74)⟩,Z1566,(R Z2641 u123 123),Z3694⟩,⟨(R u71 Z739 71),(R Z1843 u44 44),Z2765,Z3880⟩,⟨Z964,(R u121 Z2093 121),(R u57 Z3003 57),(R Z3967 u14 14)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4088,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u28 Z1344 28),Z2401,Z3388⟩,⟨⟨(R u90 (R u74 Z482 74) 90),Z4156,(R u90 (R u74 Z482 74) 90),(R u90 (R u74 Z482 74) 90)⟩,Z1605,Z2658,Z3757⟩,⟨Z802,(R u101 Z1890 101),Z2796,Z3907⟩,⟨Z1030,(R Z2164 u122 122),(R u57 Z3116 57),Z3985⟩⟩,⟨⟨⟨Z188,Z4106,Z188,Z188⟩,Z1448,(R u121 Z2516 121),Z3531⟩,⟨Z531,Z1723,Z2681,Z3801⟩,⟨Z880,Z1931,Z2859,Z3930⟩,⟨Z1102,Z2255,(R (R Z3181 u58 58) u64 64),Z4004⟩⟩,⟨⟨⟨(R u71 Z330 71),Z4124,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u96 Z1530 96),Z2580,Z3645⟩,⟨(R (R Z621 u5 5) u14 14),Z1761,Z2699,Z3858⟩,⟨Z913,Z2028,(R u57 Z2921 57),Z3949⟩,⟨Z1195,(R u37 Z2278 37),(R u128 Z3246 128),Z4039⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z4060,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u121 (R u90 Z1268 90) 121),Z2376,Z3328⟩,⟨⟨(R u65 Z431 65),Z4144,(R u65 Z431 65),(R u65 Z431 65)⟩,Z1572,(R Z2646 u123 123),Z3710⟩,⟨(R u71 Z748 71),Z1854,Z2769,Z3884⟩,⟨Z971,(R u121 Z2106 121),(R u57 Z3013 57),(R Z3971 u14 14)⟩⟩,⟨⟨⟨Z141,Z4092,Z141,Z141⟩,Z1378,(R (R Z2456 u44 44) u64 64),Z3443⟩,⟨⟨(R u90 (R u74 Z486 74) 90),Z4160,(R u90 (R u74 Z486 74) 90),(R u90 (R u74 Z486 74) 90)⟩,(R u128 (R u96 Z1642 96) 128),Z2662,Z3762⟩,⟨(R u1 Z817 1),(R u101 Z1896 101),Z2804,Z3915⟩,⟨Z1051,(R Z2194 u44 44),(R u121 Z3132 121),Z3989⟩⟩,⟨⟨⟨Z288,Z4111,Z288,Z288⟩,Z1494,(R u121 Z2529 121),Z3551⟩,⟨Z541,Z1728,Z2685,Z3824⟩,⟨Z894,(R u101 Z1938 101),(R Z2880 u64 64),Z3935⟩,⟨(R u7 Z1137 7),Z2259,Z3192,Z4008⟩⟩,⟨⟨⟨(R u7 Z338 7),Z4128,(R u7 Z338 7),(R u7 Z338 7)⟩,Z1534,(R Z2589 u122 122),Z3656⟩,⟨(R Z647 u69 69),Z1787,Z2722,Z3862⟩,⟨Z926,Z2033,(R u57 Z2927 57),Z3953⟩,⟨(R u96 Z1210 96),(R u101 Z2320 101),(R u128 (R u96 Z3297 96) 128),Z4043⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2446799 ok2446799)
