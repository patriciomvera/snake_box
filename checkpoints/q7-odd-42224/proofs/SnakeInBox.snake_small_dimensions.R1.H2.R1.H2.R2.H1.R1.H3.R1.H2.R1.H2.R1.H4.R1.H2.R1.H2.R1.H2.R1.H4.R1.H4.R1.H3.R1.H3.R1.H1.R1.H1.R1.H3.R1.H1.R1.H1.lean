import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s2477551 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3473749) (lf 286739) (lf 286739)) (node (lf 130303739076749) (lf 138552693194836) (lf 130303739076749) (lf 130303739076749)) (lf 5839167571) (lf 1941613)) (node (node (lf 1433745) (lf 12214255623) (lf 1433745) (lf 1433745)) (lf 532535) (lf 6510288921) (lf 1153054011731804368)) (node (node (lf 119307280490633) (lf 105564391079976) (lf 119307280490633) (lf 119307280490633)) (lf 140200551866543) (lf 140202833862875) (lf 17114816747)) (node (node (lf 8338730055520019054755) (lf 12482895930) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 114912455598217) (lf 61029942616163) (lf 3350935))) (node (node (node (lf 10000343173) (lf 3514795) (lf 10000343173) (lf 10000343173)) (node (lf 11745452199) (lf 139653278580836) (lf 11745452199) (lf 11745452199)) (lf 12544200348022960848916) (lf 139104396091597)) (node (node (lf 10403094675) (lf 15301927012) (lf 10403094675) (lf 10403094675)) (lf 138001528610971) (lf 6376087579) (lf 2007219)) (node (node (lf 102815008776339) (lf 12483657786) (lf 102815008776339) (lf 102815008776339)) (lf 17181450430) (lf 12986944728738600452128) (lf 139105067180221)) (node (node (lf 1026915284316102788) (lf 123158187999296) (lf 1026915284316102788) (lf 1026915284316102788)) (lf 1794243) (lf 9076843046387410583718) (lf 3178785))) (node (node (node (lf 1237127) (lf 3457393) (lf 1237127) (lf 1237127)) (lf 12550824083) (lf 1761367) (lf 140203907735787)) (node (node (lf 117108525670547) (lf 13892780056) (lf 117108525670547) (lf 117108525670547)) (lf 106115557187741) (lf 53332555767837) (lf 2023543)) (node (node (lf 846763051944411276) (lf 12885426228) (lf 846763051944411276) (lf 846763051944411276)) (lf 125907840344261) (lf 1153045214430691536) (lf 14093884494345342271550)) (node (node (lf 1384489) (lf 16107724912) (lf 1384489) (lf 1384489)) (lf 14832738445) (lf 7047258185) (lf 3522871))) (node (node (node (lf 86321394720901) (lf 3359103) (lf 86321394720901) (lf 86321394720901)) (lf 100617327796375) (lf 1777753) (lf 62129722695761)) (node (node (lf 100615985504407) (lf 13087506460) (lf 100615985504407) (lf 100615985504407)) (lf 69823216705567) (lf 139103322218653) (lf 1144050110474928310)) (node (node (lf 999903581552459926) (lf 12214362166) (lf 999903581552459926) (lf 999903581552459926)) (lf 8486466157489704943750) (lf 57731139018789) (lf 141304358904001)) (node (node (lf 1342130966160039970) (lf 14362992726) (lf 1342130966160039970) (lf 1342130966160039970)) (lf 101553901283135817486237712) (lf 1049465172316979368) (lf 3457353)))) (node (node (node (node (lf 1335429) (lf 3408215) (lf 1335429) (lf 1335429)) (node (lf 1062944631225090188) (lf 126458199326806) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 102157552558725185994768402) (lf 68727060930637)) (node (node (lf 927837191354318982) (lf 12886007872) (lf 927837191354318982) (lf 927837191354318982)) (lf 4362510361) (lf 119311441764505) (lf 974931)) (node (node (lf 118757524684936) (lf 11274936360) (lf 118757524684936) (lf 118757524684936)) (lf 7084410014100092207262) (lf 140202833862815) (lf 16846119099)) (node (node (lf 10773348921001831055364) (lf 123157785346106) (lf 10773348921001831055364) (lf 10773348921001831055364)) (lf 8560226109437932765320) (lf 108203214782563847118798886) (lf 3383707))) (node (node (node (lf 11074117765) (lf 3457381) (lf 11074117765) (lf 11074117765)) (node (lf 16040452263) (lf 138554572243056) (lf 16040452263) (lf 16040452263)) (lf 121510330785941) (lf 139104127590573)) (node (node (lf 12013723795) (lf 17046757502) (lf 12013723795) (lf 12013723795)) (lf 9224227824150619963546) (lf 14832853147) (lf 2023603)) (node (node (lf 981886983952621714) (lf 1409103) (lf 981886983952621714) (lf 981886983952621714)) (lf 680003) (lf 123710025212113) (lf 139104664395965)) (node (node (lf 96218610196643) (lf 138551351017536) (lf 96218610196643) (lf 96218610196643)) (lf 5436448837) (lf 62129454243941) (lf 3211559))) (node (node (node (lf 79790579942186610048679940) (lf 3506547) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 4094074901) (lf 103367511432038939215151126) (lf 140203907735727)) (node (node (lf 117108525670533) (lf 125354526933016) (lf 117108525670533) (lf 117108525670533)) (lf 139100906021021) (lf 68725718491165) (lf 974903)) (node (node (lf 990895282651824268) (lf 647220) (lf 990895282651824268) (lf 990895282651824268)) (lf 125908377247941) (lf 6778806307) (lf 140204310388927)) (node (node (lf 3288670245) (lf 13893173320) (lf 3288670245) (lf 3288670245)) (lf 647239) (lf 7047028777) (lf 3277119))) (node (node (node (lf 112711552868493) (lf 3473791) (lf 112711552868493) (lf 112711552868493)) (lf 855784546461073558) (lf 48934106603545) (lf 13577312604388730732592)) (node (node (lf 118209782145171) (lf 116558702215196) (lf 118209782145171) (lf 118209782145171)) (lf 106115691405495) (lf 139103053652125) (lf 2056315)) (node (node (lf 53330676293661) (lf 13893025846) (lf 53330676293661) (lf 53330676293661)) (lf 57729259987013) (lf 13134568226422339960868) (lf 141304224555201)) (node (node (lf 102815948431523) (lf 15436734566) (lf 102815948431523) (lf 102815948431523)) (lf 132506252353741) (lf 7449976939) (lf 3260747)))) (node (node (node (node (lf 1335443) (lf 3211615) (lf 1335443) (lf 1335443)) (node (lf 1433647) (lf 125359358771296) (lf 1433647) (lf 1433647)) (lf 14698602707) (lf 139104396091627)) (node (node (lf 5436219409) (lf 647175) (lf 5436219409) (lf 5436219409)) (lf 532521) (lf 123709622493385) (lf 811091)) (node (node (lf 32437539397651) (lf 123156577386536) (lf 32437539397651) (lf 32437539397651)) (lf 1581121) (lf 8265145767599913156766) (lf 1711436586065690684)) (node (node (lf 95119098552453) (lf 139650460008506) (lf 95119098552453) (lf 95119098552453)) (lf 647245) (lf 128108608643271) (lf 3211535))) (node (node (node (lf 13221798021) (lf 3457383) (lf 13221798021) (lf 13221798021)) (lf 11215908654132681310224) (lf 121510599237781) (lf 8855504637150434525356)) (node (node (lf 7748434236364146507923) (lf 10200973336) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 33539064504349) (lf 16846119067) (lf 1859795)) (node (node (lf 85837127663781805736230924) (lf 15033794656) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 1859779) (lf 141302345474265) (lf 9445872513899808129212)) (node (node (lf 127005338443943) (lf 1695811) (lf 127005338443943) (lf 127005338443943)) (lf 14027432133) (lf 7584161895) (lf 3309867))) (node (node (node (lf 110511187370117) (lf 3219847) (lf 110511187370117) (lf 110511187370117)) (lf 4228309043) (lf 119311441649815) (lf 9372026984762366017742)) (node (node (lf 954848892909928580) (lf 139648178307096) (lf 954848892909928580) (lf 954848892909928580)) (lf 139100905906333) (lf 139103053766869) (lf 7986798679)) (node (node (lf 6375596055) (lf 15033172020) (lf 6375596055) (lf 6375596055)) (lf 8412670172895966150788) (lf 15369789603) (lf 9445881521099733975230)) (node (node (lf 128104447385737) (lf 125357748158536) (lf 128104447385737) (lf 128104447385737)) (lf 1695943) (lf 132506789404873) (lf 3195205))) (node (node (node (lf 918828891648401540) (lf 10201653272) (lf 918828891648401540) (lf 918828891648401540)) (lf 1107989974220062870) (lf 5973401673) (lf 132507192074449)) (node (node (lf 7896026205551422750854) (lf 126454307012636) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 106115691372719) (lf 9298167940976811278492) (lf 8389615675)) (node (node (lf 2885984291) (lf 125356540198966) (lf 2885984291) (lf 2885984291)) (lf 99135754527523827993837576) (lf 130307497435301) (lf 1157564759124213952)) (node (node (lf 129205167055019) (lf 16913129596) (lf 129205167055019) (lf 129205167055019)) (lf 123709085524113) (lf 16040960235) (lf 3211601)))) (node (node (node (node (lf 1089541) (lf 3375457) (lf 1089541) (lf 1089541)) (node (lf 3154468903) (lf 139653010145376) (lf 3154468903) (lf 3154468903)) (lf 1744981) (lf 139104127639725)) (node (node (lf 114358941221000) (lf 14227767303) (lf 114358941221000) (lf 114358941221000)) (lf 94905178124558541550665770) (lf 1008925627905638600) (lf 2023669)) (node (node (lf 102815008792731) (lf 138549740404776) (lf 102815008792731) (lf 102815008792731)) (lf 12953567420) (lf 53332690051161) (lf 141304224768237)) (node (node (lf 774711505958748292) (lf 12885549120) (lf 774711505958748292) (lf 774711505958748292)) (lf 1679555) (lf 131407143297191) (lf 3227927))) (node (node (node (lf 188423) (lf 3211631) (lf 188423) (lf 188423)) (lf 12550856883) (lf 9003002018649834406036) (lf 62129856897071)) (node (node (lf 46732801187861) (lf 10201096216) (lf 46732801187861) (lf 46732801187861)) (lf 68723839311925) (lf 68725987057755) (lf 16980549861)) (node (node (lf 103914386137229) (lf 16912842876) (lf 103914386137229) (lf 103914386137229)) (lf 55530236715013) (lf 1013431976714764496) (lf 14093884496544902529118)) (node (node (lf 127005875364007) (lf 14362894422) (lf 127005875364007) (lf 127005875364007)) (lf 14832738501) (lf 7047274537) (lf 3375413))) (node (node (node (lf 110512261177481) (lf 3441021) (lf 110512261177481) (lf 110512261177481)) (lf 4228309015) (lf 9076798002144061571222) (lf 9372022478413690945710)) (node (node (lf 84023517438318590189256710) (lf 100066027552796) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 69823350956091) (lf 139103322218709) (lf 17114783927)) (node (node (lf 14966579355) (lf 16912449588) (lf 14966579355) (lf 14966579355)) (lf 98531217785703672605851654) (lf 1876069) (lf 141304359002353)) (node (node (lf 1044928033423917192) (lf 139651399532616) (lf 1044928033423917192) (lf 1044928033423917192)) (lf 62128917192781) (lf 132506789388457) (lf 3227975))) (node (node (node (lf 647215) (lf 1409031) (lf 647215) (lf 647215)) (lf 3691421721) (lf 5973385289) (lf 9445818464107210014928)) (node (node (lf 2214797333) (lf 11544100904) (lf 2214797333) (lf 2214797333)) (lf 140200686117023) (lf 69825498701911) (lf 17114833147)) (node (node (lf 12013838499) (lf 139650191573046) (lf 12013838499) (lf 12013838499)) (lf 128107132035271) (lf 9003056068993060733092) (lf 3227907)) (node (node (lf 95119232770189) (lf 123159530176596) (lf 95119232770189) (lf 95119232770189)) (lf 8265082710607389065360) (lf 16040943843) (lf 3227987))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3490133) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 130304812884109) (lf 139652204838996) (lf 130304812884109) (lf 130304812884109)) (lf 6107603027) (lf 68727060930667)) (node (node (lf 1302663) (lf 12214919222) (lf 1302663) (lf 1302663)) (lf 450601) (lf 5973286937) (lf 1153054011597586640)) (node (node (lf 84122707067016) (lf 11274838056) (lf 84122707067016) (lf 84122707067016)) (lf 140200551866527) (lf 123710025195679) (lf 17114816731)) (node (node (lf 1351717) (lf 13893058618) (lf 1351717) (lf 1351717)) (lf 128107668906121) (lf 57731273482311) (lf 3449251))) (node (node (node (lf 11074084997) (lf 3375461) (lf 11074084997) (lf 11074084997)) (node (lf 12819226795) (lf 131956831289446) (lf 12819226795) (lf 12819226795)) (lf 12544200349672429617172) (lf 139104396091565)) (node (node (lf 12013707411) (lf 15436144742) (lf 12013707411) (lf 12013707411)) (lf 7010609527555859234970) (lf 14967087323) (lf 2056439)) (node (node (lf 120407194820755) (lf 12886310976) (lf 120407194820755) (lf 120407194820755)) (lf 17181450428) (lf 12986944728738332016672) (lf 139105067049149)) (node (node (lf 1368103) (lf 125357211287616) (lf 1368103) (lf 1368103)) (lf 1925315) (lf 9076870068535266164902) (lf 3277089))) (node (node (node (lf 1368199) (lf 3482023) (lf 1368199) (lf 1368199)) (lf 837769598262853778) (lf 48934106587207) (lf 132507192090799)) (node (node (lf 86321931657349) (lf 116558433779736) (lf 86321931657349) (lf 86321931657349)) (lf 139101174472891) (lf 68725987057741) (lf 1040503)) (node (node (lf 990878240020267148) (lf 548916) (lf 990878240020267148) (lf 990878240020267148)) (lf 125908377215173) (lf 1859683) (lf 141304358887615)) (node (node (lf 2751782949) (lf 16913031292) (lf 2751782949) (lf 2751782949)) (lf 15906480269) (lf 7047258153) (lf 3359035))) (node (node (node (lf 95117487743109) (lf 3383707) (lf 95117487743109) (lf 95117487743109)) (lf 105015642742935) (lf 53332287348821) (lf 13577312605488510992464)) (node (node (lf 118208171548823) (lf 109961632350236) (lf 118208171548823) (lf 118208171548823)) (lf 69823216672815) (lf 139103053717709) (lf 974937)) (node (node (lf 53328528793629) (lf 13087719478) (lf 53328528793629) (lf 53328528793629)) (lf 1646665) (lf 13134568226422340206660) (lf 141304358772929)) (node (node (lf 96218878664867) (lf 15034081376) (lf 96218878664867) (lf 96218878664867)) (lf 101553901350691461298487312) (lf 1080992019110232232) (lf 3162443)))) (node (node (node (node (lf 1597573) (lf 3424599) (lf 1597573) (lf 1597573)) (node (lf 1062952877763674252) (lf 131955757547606) (lf 1062952877763674252) (lf 1062952877763674252)) (lf 14430150867) (lf 13429734148749317144652)) (node (node (lf 1187857) (lf 1105987) (lf 1187857) (lf 1187857)) (lf 532533) (lf 123709622509769) (lf 1007715)) (node (node (lf 118757524668552) (lf 13892911144) (lf 118757524668552) (lf 118757524668552)) (lf 9371810785588751483038) (lf 140202699612375) (lf 2072701)) (node (node (lf 95119098552483) (lf 125356808634426) (lf 95119098552483) (lf 95119098552483)) (lf 8560262138234951729288) (lf 108203214755541699262988326) (lf 3293449))) (node (node (node (lf 13221601413) (lf 3359079) (lf 13221601413) (lf 13221601413)) (node (lf 16040583343) (lf 139654083887216) (lf 16040583343) (lf 16040583343)) (lf 117112149942421) (lf 130307497500845)) (node (node (lf 14161207443) (lf 85772107743256) (lf 14161207443) (lf 14161207443)) (lf 9224218816401005428890) (lf 14967070931) (lf 2056419)) (node (node (lf 1286173) (lf 1695916) (lf 1286173) (lf 1286173)) (lf 1614019) (lf 141302345490653) (lf 9445872513900345131228)) (node (node (lf 100616656707747) (lf 139650862661696) (lf 100616656707747) (lf 100616656707747)) (lf 6241755205) (lf 7047274597) (lf 3309863))) (node (node (node (lf 84122371432581) (lf 3252619) (lf 84122371432581) (lf 84122371432581)) (lf 3557072917) (lf 103367511405016791359471638) (lf 140203773485287)) (node (node (lf 702645114753925252) (lf 126454038577176) (lf 702645114753925252) (lf 702645114753925252)) (lf 106115557073053) (lf 123709890978005) (lf 8523800679)) (node (node (lf 2214846487) (lf 1695796) (lf 2214846487) (lf 2214846487)) (lf 125908377182341) (lf 6913024035) (lf 140203773386943)) (node (node (lf 92919941079177) (lf 116561655005256) (lf 92919941079177) (lf 92919941079177)) (lf 778319) (lf 132506789404901) (lf 3350935))) (node (node (node (lf 95118293049477) (lf 3506559) (lf 95118293049477) (lf 95118293049477)) (lf 1107989974220161190) (lf 53332287348809) (lf 132507192107241)) (node (node (lf 118209782210711) (lf 117658213859356) (lf 118209782210711) (lf 118209782210711)) (lf 106115691405487) (lf 9298167940976811344076) (lf 8523849851)) (node (node (lf 87045020344130017658339344) (lf 116560447045686) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 48933703852103) (lf 134706081112293) (lf 141303419248833)) (node (node (lf 129204227498147) (lf 16107044943) (lf 129204227498147) (lf 129204227498147)) (lf 123709085556881) (lf 7449960547) (lf 3293515)))) (node (node (node (node (lf 1597587) (lf 3277151) (lf 1597587) (lf 1597587)) (node (lf 3288719403) (lf 126458870415456) (lf 3288719403) (lf 3288719403)) (lf 14430134419) (lf 132507057873069)) (node (node (lf 9731940489) (lf 1695751) (lf 9731940489) (lf 9731940489)) (lf 532505) (lf 123709622493337) (lf 811059)) (node (node (lf 50031738724379) (lf 125355600674856) (lf 50031738724379) (lf 50031738724379)) (lf 4362592317) (lf 9371954918371161129118) (lf 1711436586065559612)) (node (node (lf 125905692598437) (lf 12885450816) (lf 125905692598437) (lf 125905692598437)) (lf 876623) (lf 128108608643239) (lf 3244303))) (node (node (node (lf 7231862348606289805445) (lf 3506535) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 3691421747) (lf 121510330671253) (lf 1957999)) (node (node (lf 1220629) (lf 100065759117336) (lf 1220629) (lf 1220629)) (lf 68723570860085) (lf 9224371956933029675162) (lf 1859763)) (node (node (lf 121506572230805) (lf 15302230116) (lf 121506572230805) (lf 121506572230805)) (lf 1613893) (lf 141302345474257) (lf 9335178535360133824700)) (node (node (lf 127005875314855) (lf 1597519) (lf 127005875314855) (lf 127005875314855)) (lf 14832771277) (lf 62129454243913) (lf 3326251))) (node (node (node (lf 110512261111941) (lf 3375485) (lf 110512261111941) (lf 110512261111941)) (lf 3691405351) (lf 122609976533143) (lf 8855513644349823500462)) (node (node (lf 954848893111279748) (lf 92369446043676) (lf 954848893111279748) (lf 954848893111279748)) (lf 1135012671898730652) (lf 121510733455517) (lf 7986798647)) (node (node (lf 6375858207) (lf 15301640244) (lf 6375858207) (lf 6375858207)) (lf 1630279) (lf 15772475619) (lf 9445881521099197104318)) (node (node (lf 92919873962120) (lf 126457259802696) (lf 92919873962120) (lf 92919873962120)) (lf 1827023) (lf 132506789404841) (lf 3227973))) (node (node (node (lf 918828892453707908) (lf 10470088732) (lf 918828892453707908) (lf 918828892453707908)) (lf 9076653868811560468630) (lf 5973401625) (lf 141303419347177)) (node (node (lf 1253401) (lf 131951865233436) (lf 1253401) (lf 1253401)) (lf 106115691372703) (lf 9298154428528259072156) (lf 8523833451)) (node (node (lf 6644080675) (lf 126456051843126) (lf 6644080675) (lf 6644080675)) (lf 99135754527527676485877768) (lf 9003074085041039229124) (lf 1157564758318907584)) (node (node (lf 1053937981860438178) (lf 17046683727) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 132505178546321) (lf 15906726115) (lf 3244369)))) (node (node (node (node (lf 2483200005) (lf 3408225) (lf 2483200005) (lf 2483200005)) (node (lf 7449468971) (lf 126459138850916) (lf 7449468971) (lf 7449468971)) (lf 12544200349672429731908) (lf 139104396091621)) (node (node (lf 1204243) (lf 14228185172) (lf 1204243) (lf 1204243)) (lf 94905178124558541550665754) (lf 1008925627905638552) (lf 2056437)) (node (node (lf 102814874558611) (lf 139649252048936) (lf 102814874558611) (lf 102814874558611)) (lf 140750441922748) (lf 53332690018385) (lf 141304224768221)) (node (node (lf 1026915284316102818) (lf 13893107776) (lf 1026915284316102818) (lf 1026915284316102818)) (lf 1794253) (lf 9076870068535266394310) (lf 3326231))) (node (node (node (lf 319495) (lf 3285391) (lf 319495) (lf 319495)) (lf 12282388643) (lf 9002984002601856041108) (lf 69826572574767)) (node (node (lf 46732801122309) (lf 13087473688) (lf 46732801122309) (lf 46732801122309)) (lf 68723839311901) (lf 68725718605853) (lf 16980549845)) (node (node (lf 121506572181645) (lf 17047060606) (lf 121506572181645) (lf 121506572181645)) (lf 97926090784102505085681668) (lf 1153045214564942040) (lf 14093884496544902529086)) (node (node (lf 6715398561535624495238) (lf 15033983072) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 15906480325) (lf 7584161893) (lf 3424565))) (node (node (node (lf 110512261243017) (lf 3473789) (lf 110512261243017) (lf 110512261243017)) (lf 93696104730988573316399126) (lf 9076770979996205891734) (lf 1974385)) (node (node (lf 87421443301523) (lf 102265050841116) (lf 87421443301523) (lf 87421443301523)) (lf 69823350956087) (lf 123709890928797) (lf 16577781975)) (node (node (lf 12819095703) (lf 17046683700) (lf 12819095703) (lf 12819095703)) (lf 127008023060679) (lf 57731139264581) (lf 141304359002337)) (node (node (lf 127554691580040) (lf 14227767375) (lf 127554691580040) (lf 127554691580040)) (lf 62128917192777) (lf 128108474212521) (lf 3342663))) (node (node (node (lf 9961593105864873607174) (lf 1409159) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 450613) (lf 5973385241) (lf 1153054011731837160)) (node (node (lf 84122774184073) (lf 11274715176) (lf 84122774184073) (lf 84122774184073)) (lf 105015911309487) (lf 69825498701855) (lf 16980599019)) (node (node (lf 11476983971) (lf 105565599039546) (lf 11476983971) (lf 11476983971)) (lf 119310502125705) (lf 9003074083391570215076) (lf 3252619)) (node (node (lf 130303739125901) (lf 125358553464916) (lf 130303739125901) (lf 130303739125901)) (lf 8855378520966094717072) (lf 16846282987) (lf 3375445))))) (node (node (node (node (node (lf 1106053) (lf 3539285) (lf 1106053) (lf 1106053)) (node (lf 846771849111306380) (lf 123159664394326) (lf 846771849111306380) (lf 846771849111306380)) (lf 5704933395) (lf 68726792478821)) (node (node (lf 1433735) (lf 12483354682) (lf 1433735) (lf 1433735)) (lf 450585) (lf 123709622509781) (lf 1007735)) (node (node (lf 118757524684948) (lf 13087604776) (lf 118757524684948) (lf 118757524684948)) (lf 140200551833775) (lf 140202833862871) (lf 17114816699)) (node (node (lf 55528894275619) (lf 116560715481146) (lf 55528894275619) (lf 55528894275619)) (lf 8560262142083443769540) (lf 61029942616135) (lf 3514795))) (node (node (node (lf 13221568645) (lf 3391845) (lf 13221568645) (lf 13221568645)) (node (lf 16040452267) (lf 138553901154406) (lf 16040452267) (lf 16040452267)) (lf 121510599237843) (lf 132507057627309)) (node (node (lf 14161191059) (lf 16107233392) (lf 14161191059) (lf 14161191059)) (lf 9224227824150620029098) (lf 14832853203) (lf 2023651)) (node (node (lf 981871590655615122) (lf 1597612) (lf 981871590655615122) (lf 981871590655615122)) (lf 565315) (lf 12986944727638820388896) (lf 141304224719037)) (node (node (lf 56628540203047) (lf 126456722931776) (lf 56628540203047) (lf 56628540203047)) (lf 1925339) (lf 9076870067985174806694) (lf 3178789))) (node (node (node (lf 1630343) (lf 3359091) (lf 1630343) (lf 1630343)) (lf 3557187605) (lf 52232775721031) (lf 140203907735783)) (node (node (lf 117108525703317) (lf 117657945423896) (lf 117108525703317) (lf 117108525703317)) (lf 103916399599773) (lf 68725987057693) (lf 974951)) (node (node (lf 990895282651873428) (lf 1597492) (lf 990895282651873428) (lf 990895282651873428)) (lf 117111478853765) (lf 6913040483) (lf 141304358756543)) (node (node (lf 22542605918217) (lf 17047249022) (lf 22542605918217) (lf 22542605918217)) (lf 1695823) (lf 7584161865) (lf 3391803))) (node (node (node (lf 95118293082253) (lf 3408255) (lf 95118293082253) (lf 95118293082253)) (lf 135802505322663) (lf 48934106603593) (lf 13577312605488510992432)) (node (node (lf 118209782161559) (lf 10469629980) (lf 118209782161559) (lf 118209782161559)) (lf 69823216672799) (lf 121510330736797) (lf 860249)) (node (node (lf 53328528777241) (lf 109963377180726) (lf 53328528777241) (lf 53328528777241)) (lf 44535120453701) (lf 13134568226422340206628) (lf 141304224686305)) (node (node (lf 102816082665643) (lf 15301640271) (lf 102816082665643) (lf 102816082665643)) (lf 123709085556937) (lf 1080992018976014504) (lf 3195211)))) (node (node (node (node (lf 1204359) (lf 3473751) (lf 1204359) (lf 1204359)) (node (lf 8707709974640019669132) (lf 138552827412566) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 14698586323) (lf 13429788191944845590604)) (node (node (lf 5435957257) (lf 1597575) (lf 5435957257) (lf 5435957257)) (lf 434217) (lf 123709622509721) (lf 1007699)) (node (node (lf 1269787) (lf 116559507521576) (lf 1269787) (lf 1269787)) (lf 9371810785588483047582) (lf 140202699612319) (lf 68726792364093)) (node (node (lf 125905424130211) (lf 126456320278586) (lf 125905424130211) (lf 125905424130211)) (lf 8560262142083443769480) (lf 108203214782563847118569510) (lf 3326217))) (node (node (node (lf 11074183301) (lf 3408231) (lf 11074183301) (lf 11074183301)) (node (lf 1071961176664260774) (lf 139654889193596) (lf 1071961176664260774) (lf 1071961176664260774)) (lf 121510599237829) (lf 139104127393965)) (node (node (lf 12013756563) (lf 92369177608216) (lf 12013756563) (lf 12013756563)) (lf 9224227823600260169882) (lf 14967070875) (lf 2056403)) (node (node (lf 33537319477269) (lf 14228488276) (lf 33537319477269) (lf 33537319477269)) (lf 1630403) (lf 123710025179345) (lf 9445872513900345131196)) (node (node (lf 127004935774371) (lf 13423370312) (lf 127004935774371) (lf 127004935774371)) (lf 7315497029) (lf 57731273498697) (lf 3195179))) (node (node (node (lf 92918464454789) (lf 3449251) (lf 92918464454789) (lf 92918464454789)) (lf 11363464594523139899412) (lf 103367511432038939215052822) (lf 131407411994799)) (node (node (lf 954848893111279762) (lf 131951596797976) (lf 954848893111279762) (lf 954848893111279762)) (lf 139101174472877) (lf 139103322218715) (lf 8523800663)) (node (node (lf 6375596059) (lf 14227767348) (lf 6375596059) (lf 6375596059)) (lf 7822338331541218279556) (lf 15504023779) (lf 9445881521099734106334)) (node (node (lf 128104447402149) (lf 117661166649416) (lf 128104447402149) (lf 128104447402149)) (lf 909391) (lf 128108608659657) (lf 3547567))) (node (node (node (lf 112711552966797) (lf 3539327) (lf 112711552966797) (lf 112711552966797)) (lf 1107989974220161174) (lf 6510288983) (lf 141303419363565)) (node (node (lf 6715326495144419672198) (lf 123155772080156) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 106115691405471) (lf 8265136760400524181660) (lf 8389615723)) (node (node (lf 87046201075363972919787536) (lf 117659958689846) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (lf 57729796874311) (lf 130307766132933) (lf 1157564759124345056)) (node (node (lf 129205167038635) (lf 16107823216) (lf 129205167038635) (lf 129205167038635)) (lf 132505178579089) (lf 7449960491) (lf 3342667)))) (node (node (node (node (lf 1597603) (lf 3318163) (lf 1597603) (lf 1597603)) (node (lf 3288719399) (lf 131956428636256) (lf 3288719399) (lf 3288719399)) (lf 14698569875) (lf 139104127639781)) (node (node (lf 14026940557) (lf 1105999) (lf 14026940557) (lf 14026940557)) (lf 335897) (lf 119311307448473) (lf 679987)) (node (node (lf 10404368998033204142098) (lf 126455112319016) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 4362592289) (lf 9371950412022486253726) (lf 14020088513050138345532)) (node (node (lf 125905424130181) (lf 13087801408) (lf 125905424130181) (lf 125905424130181)) (lf 12175328519692063703106) (lf 131407277777063) (lf 3260687))) (node (node (node (lf 1105927) (lf 3195245) (lf 1105927) (lf 1105927)) (lf 3959857203) (lf 9003002018649834406084) (lf 69826572574827)) (node (node (lf 29139004497941) (lf 102264782405656) (lf 29139004497941) (lf 29139004497941)) (lf 68723570860061) (lf 1810525) (lf 1728691)) (node (node (lf 121506572230797) (lf 15436447846) (lf 121506572230797) (lf 121506572230797)) (lf 55530505183301) (lf 141302345441489) (lf 9445872510601273245884)) (node (node (lf 100617059360931) (lf 1695939) (lf 100617059360931) (lf 100617059360931)) (lf 15906513101) (lf 62129454243881) (lf 3178801))) (node (node (node (lf 92919001391241) (lf 3391869) (lf 92919001391241) (lf 92919001391241)) (lf 3691405335) (lf 9076798002144061571270) (lf 9372026984762365821102)) (node (node (lf 1237015) (lf 11544002588) (lf 1237015) (lf 1237015)) (lf 1135011022429847708) (lf 139103053766813) (lf 17114783975)) (node (node (lf 10671579287) (lf 15435874356) (lf 10671579287) (lf 10671579287)) (lf 56630687899719) (lf 15504007331) (lf 9445881518900173848766)) (node (node (lf 127554691580068) (lf 131954818023496) (lf 127554691580068) (lf 127554691580068)) (lf 1958095) (lf 128108608430249) (lf 3162439))) (node (node (node (lf 647185) (lf 11274616839) (lf 647185) (lf 647185)) (lf 4362526773) (lf 53332287332425) (lf 141303419347153)) (node (node (lf 1677910037) (lf 138548935098396) (lf 1677910037) (lf 1677910037)) (lf 140200686117047) (lf 9298167940976408625308) (lf 8523833435)) (node (node (lf 11208532131) (lf 131953610063926) (lf 11208532131) (lf 11208532131)) (lf 114912455614661) (lf 9003074085041039229092) (lf 1157563658807279808)) (node (node (lf 1053944579064430763) (lf 17047347326) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 132506252353681) (lf 16846266603) (lf 3342673)))) (node (node (node (node (lf 4630683653) (lf 3440993) (lf 4630683653) (lf 4630683653)) (node (lf 7449468967) (lf 131956697071716) (lf 7449468967) (lf 7449468967)) (lf 12544200349672429731860) (lf 132507057823949)) (node (node (lf 1812127763) (lf 14362402902) (lf 1812127763) (lf 1812127763)) (lf 94905178124557991190806554) (lf 977398781112287384) (lf 2007267)) (node (node (lf 120407060603027) (lf 1409076) (lf 120407060603027) (lf 120407060603027)) (lf 140750441922748) (lf 12986944728738600517712) (lf 141304224768189)) (node (node (lf 1026913085091496068) (lf 116561118134336) (lf 1026913085091496068) (lf 1026913085091496068)) (lf 1925325) (lf 9076870068535266394278) (lf 3195163))) (node (node (node (lf 581639) (lf 3375473) (lf 581639) (lf 581639)) (lf 12282388627) (lf 9003002017000365523092) (lf 110620845065368920025317422)) (node (node (lf 86321931657363) (lf 109961363914776) (lf 86321931657363) (lf 86321931657363)) (lf 68723570810909) (lf 53332555767885) (lf 16443547861)) (node (node (lf 121508719730837) (lf 12214255668) (lf 121508719730837) (lf 121508719730837)) (lf 97926681079912863791333380) (lf 1153045214564942032) (lf 14093884496544902398014)) (node (node (lf 8486285992611741450374) (lf 15302418532) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 13758931085) (lf 62129454227529) (lf 3506485))) (node (node (node (lf 7379382255801213173892) (lf 3506557) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 105015642841255) (lf 9076798002144061472918) (lf 62129856946257)) (node (node (lf 100615582834835) (lf 105563585773596) (lf 100615582834835) (lf 100615582834835)) (lf 69823216705591) (lf 139103322218701) (lf 16577781943)) (node (node (lf 14966579351) (lf 102266795671606) (lf 14966579351) (lf 14966579351)) (lf 7896134315035445444742) (lf 57731139264549) (lf 141304359002305)) (node (node (lf 127554691563656) (lf 14228774996) (lf 127554691563656) (lf 127554691563656)) (lf 62128917192721) (lf 132506789159081) (lf 3375433))) (node (node (node (lf 1187975) (lf 425991) (lf 1187975) (lf 1187975)) (lf 4362526761) (lf 6510288969) (lf 1085498367919587536)) (node (node (lf 119307280507029) (lf 100066832859176) (lf 119307280507029) (lf 119307280507029)) (lf 105015911309471) (lf 105784551419033653416149022) (lf 16980599003)) (node (node (lf 12013854883) (lf 13087752250) (lf 12013854883) (lf 12013854883)) (lf 128106595147913) (lf 9003074085041038983332) (lf 3285391)) (node (node (lf 103915460010125) (lf 126458065109076) (lf 103915460010125) (lf 103915460010125)) (lf 8855446076609906966672) (lf 16040943787) (lf 3391829))))) (node (node (node (node (node (lf 1204357) (lf 3359063) (lf 1204357) (lf 1204357)) (node (lf 1062952877763674276) (lf 125358687682646) (lf 1062952877763674276) (lf 1062952877763674276)) (lf 5839151123) (lf 68727060930661)) (node (node (lf 1433759) (lf 12885426183) (lf 1433759) (lf 1433759)) (lf 4362510377) (lf 119311441764553) (lf 974947)) (node (node (lf 972861642219094152) (lf 109962437656616) (lf 972861642219094152) (lf 972861642219094152)) (lf 140200551833759) (lf 123710025162911) (lf 16846250171)) (node (node (lf 55528894275589) (lf 117660227125306) (lf 55528894275589) (lf 55528894275589)) (lf 7969930299079227113608) (lf 108203214782563847118798918) (lf 3547567))) (node (node (node (lf 10000375941) (lf 3424613) (lf 10000375941) (lf 10000375941)) (node (lf 12819226791) (lf 139653412798566) (lf 12819226791) (lf 12819226791)) (lf 121510330785989) (lf 139104127590605)) (node (node (lf 10403111059) (lf 16912539772) (lf 10403111059) (lf 10403111059)) (lf 9224227824150620029082) (lf 16846135515) (lf 2023635)) (node (node (lf 981886983952629915) (lf 13423181896) (lf 981886983952629915) (lf 981886983952629915)) (lf 581699) (lf 123710025212121) (lf 141304224653501)) (node (node (lf 88858040197222780681601030) (lf 131954281152576) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 1053962173398220994) (lf 1908841) (lf 3162407))) (node (node (node (lf 1122313) (lf 3391859) (lf 1122313) (lf 1122313)) (lf 4094074917) (lf 103367511432038939215151174) (lf 132507192058031)) (node (node (lf 117108257235077) (lf 123155503644696) (lf 117108257235077) (lf 117108257235077)) (lf 139100906021037) (lf 68725718556701) (lf 974935)) (node (node (lf 990895282651873420) (lf 13422362676) (lf 990895282651873420) (lf 990895282651873420)) (lf 125907571875973) (lf 7181475939) (lf 140204578824383)) (node (node (lf 3288670247) (lf 13422420040) (lf 3288670247) (lf 3288670247)) (lf 663631) (lf 7584161833) (lf 3522875))) (node (node (node (lf 112710479126669) (lf 3441023) (lf 112710479126669) (lf 112710479126669)) (lf 135801968320663) (lf 5973401685) (lf 13577312605488242360368)) (node (node (lf 100615985488019) (lf 13892812828) (lf 100615985488019) (lf 100615985488019)) (lf 96111964126363120197550110) (lf 139103053717661) (lf 7919698008)) (node (node (lf 53328528777233) (lf 12214460470) (lf 53328528777233) (lf 53328528777233)) (lf 48933166964805) (lf 13134550210374361710628) (lf 141304224686273)) (node (node (lf 129204361732267) (lf 15302516836) (lf 129204361732267) (lf 129204361732267)) (lf 114912724066449) (lf 1925227) (lf 3244363)))) (node (node (node (node (lf 1335431) (lf 3490135) (lf 1335431) (lf 1335431)) (node (lf 1062952877763625100) (lf 139652339056726) (lf 1062952877763625100) (lf 1062952877763625100)) (lf 14295916691) (lf 132507057873125)) (node (node (lf 5436088337) (lf 13422878792) (lf 5436088337) (lf 5436088337)) (lf 434201) (lf 119311441666201) (lf 1007667)) (node (node (lf 32437673631771) (lf 117659019165736) (lf 32437673631771) (lf 32437673631771)) (lf 9371806279240076607646) (lf 140202699579551) (lf 1711436586065690716)) (node (node (lf 125905692565667) (lf 131953878499386) (lf 125905692565667) (lf 125905692565667)) (lf 8560262142083443753096) (lf 108203214782563297027211302) (lf 3162383))) (node (node (node (lf 13221666949) (lf 3424615) (lf 13221666949) (lf 13221666949)) (lf 62126769446953) (lf 134705007239381) (lf 9298240007368016167116)) (node (node (lf 14161240211) (lf 11543969816) (lf 14161240211) (lf 14161240211)) (lf 1548349) (lf 14698569883) (lf 2056371)) (node (node (lf 51131384569877) (lf 14362706006) (lf 51131384569877) (lf 51131384569877)) (lf 1728707) (lf 123709890961617) (lf 9445872513900345000124)) (node (node (lf 100617059377319) (lf 647235) (lf 100617059377319) (lf 100617059377319)) (lf 7315628109) (lf 57731273498665) (lf 3244331))) (node (node (node (lf 92919001325701) (lf 3187075) (lf 92919001325701) (lf 92919001325701)) (lf 1499191) (lf 122610110881991) (lf 140203773452463)) (node (node (lf 954846693886673028) (lf 138548666662936) (lf 954846693886673028) (lf 954846693886673028)) (lf 139101174472861) (lf 123709890977949) (lf 8523800631)) (node (node (lf 4228112407) (lf 14362001460) (lf 4228112407) (lf 4228112407)) (lf 8412634141899923931268) (lf 15772459235) (lf 9445881521099734106302)) (node (node (lf 128104447402121) (lf 123158724870216) (lf 128104447402121) (lf 128104447402121)) (lf 1712335) (lf 128108608659625) (lf 3178821))) (node (node (node (lf 918820095555379332) (lf 10200743943) (lf 918820095555379332) (lf 918820095555379332)) (lf 1107986125593821334) (lf 53332287348761) (lf 132507192107217)) (node (node (lf 7895918115861830975622) (lf 125354795368476) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 140200686117051) (lf 9298167940976811344028) (lf 8389615707)) (node (node (lf 1335331) (lf 123157516910646) (lf 1335331) (lf 1335331)) (lf 99135754527527676485877828) (lf 130307766132901) (lf 1157564759124345024)) (node (node (lf 129204361715875) (lf 16912449615) (lf 129204361715875) (lf 129204361715875)) (lf 132506252353737) (lf 7181459499) (lf 3178833)))) (node (node (node (node (lf 873787397950718084) (lf 3342687) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 7449485359) (lf 138553498501216) (lf 7449485359) (lf 7449485359)) (lf 8043744303020015894674) (lf 130307900350637)) (node (node (lf 14026940553) (lf 1695879) (lf 14026940553) (lf 14026940553)) (lf 1531963) (lf 123709622395033) (lf 13651140118577370775602)) (node (node (lf 87421711769747) (lf 131952670539816) (lf 87421711769747) (lf 87421711769747)) (lf 141300197744829) (lf 1843297) (lf 1711436585126035516)) (node (node (lf 125905692565637) (lf 109964048269376) (lf 125905692565637) (lf 125905692565637)) (lf 1695949) (lf 128108608413863) (lf 3326223))) (node (node (node (lf 73735) (lf 3309933) (lf 73735) (lf 73735)) (lf 3959873587) (lf 8117540287063797563540) (lf 69826572574823)) (node (node (lf 46731190542357) (lf 105563317338136) (lf 46731190542357) (lf 46731190542357)) (lf 35738221977629) (lf 53332555817045) (lf 9224480056518695862450)) (node (node (lf 121508719730843) (lf 16107536496) (lf 121508719730843) (lf 121508719730843)) (lf 55531042054213) (lf 9445746397716005191888) (lf 2089087)) (node (node (lf 127005875298467) (lf 14228676692) (lf 127005875298467) (lf 127005875298467)) (lf 14027432077) (lf 7047274569) (lf 3326257))) (node (node (node (lf 110511187435657) (lf 3416479) (lf 110511187435657) (lf 110511187435657)) (lf 4228309031) (lf 8191327264458147414166) (lf 9372026984762097385646)) (node (node (lf 84022336846697872777953286) (lf 10469408796) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 1564735) (lf 123709890928845) (lf 17114783959)) (node (node (lf 12819095707) (lf 16107044916) (lf 12819095707) (lf 12819095707)) (lf 98530627489893313900199942) (lf 15772442787) (lf 9408965512754617893054)) (node (node (lf 1044928033423917192) (lf 138551887888456) (lf 1044928033423917192) (lf 1044928033423917192)) (lf 1712209) (lf 132506789388489) (lf 3211591))) (node (node (node (lf 647199) (lf 11275395112) (lf 647199) (lf 647199)) (lf 3691421737) (lf 6510288981) (lf 141303419314385)) (node (node (lf 2214797335) (lf 139648446742556) (lf 2214797335) (lf 2214797335)) (lf 140200686117039) (lf 1826911) (lf 8523833403)) (node (node (lf 11476967587) (lf 138550679928886) (lf 11476967587) (lf 11476967587)) (lf 119311039013063) (lf 8707908163813707907236) (lf 3162371)) (node (node (lf 1053944579064422562) (lf 117661971955796) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 8855446076609906966728) (lf 15906726059) (lf 3195219)))) (node (node (node (node (lf 4630814725) (lf 3490145) (lf 4630814725) (lf 4630814725)) (node (lf 7449600047) (lf 138553766936676) (lf 7449600047) (lf 7449600047)) (lf 12544182333624451366932) (lf 132507057823917)) (node (node (lf 10134659219) (lf 15033491552) (lf 10134659219) (lf 10134659219)) (lf 105015911211163) (lf 1794139) (lf 2007251)) (node (node (lf 120409073885339) (lf 12215222326) (lf 120409073885339) (lf 120409073885339)) (lf 140750441922748) (lf 12986944728738600517664) (lf 139105067180253)) (node (node (lf 1026915284114751620) (lf 117660629778496) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 1794255) (lf 8781695141208057757862) (lf 3522845))) (node (node (node (lf 1122439) (lf 3408241) (lf 1122439) (lf 1122439)) (lf 12550824099) (lf 9003002018649834291348) (lf 132507192090855)) (node (node (lf 117108257235091) (lf 10201194520) (lf 117108257235091) (lf 117108257235091)) (lf 106115557187757) (lf 68725987057749) (lf 138554908639444)) (node (node (lf 121508719730829) (lf 12482723892) (lf 121508719730829) (lf 121508719730829)) (lf 117111747322053) (lf 1153045214564909264) (lf 14093884496544365527102)) (node (node (lf 8486322024707295297670) (lf 15436636262) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 15906611405) (lf 62129454227497) (lf 3522869))) (node (node (node (lf 1155085) (lf 3539325) (lf 1155085) (lf 1155085)) (lf 105015642841239) (lf 9076798001593970114710) (lf 62129856913489)) (node (node (lf 118207768879251) (lf 10469531676) (lf 118207768879251) (lf 118207768879251)) (lf 69823216705583) (lf 123709890863261) (lf 16577650871)) (node (node (lf 14966841503) (lf 105565330604086) (lf 14966841503) (lf 14966841503)) (lf 8486430125394151096454) (lf 59930162520101) (lf 141304358904033)) (node (node (lf 1400875) (lf 14362001487) (lf 1400875) (lf 1400875)) (lf 101553310987325458780586000) (lf 1080992019110461640) (lf 3424585))) (node (node (node (lf 1302673) (lf 1105972) (lf 1302673) (lf 1302673)) (lf 4362526745) (lf 53332287234073) (lf 1153054011731837136)) (node (node (lf 119307280507017) (lf 102265856147496) (lf 119307280507017) (lf 119307280507017)) (lf 140200551866551) (lf 123710025195735) (lf 16980598971)) (node (node (lf 15235080355) (lf 109963645616186) (lf 15235080355) (lf 15235080355)) (lf 128107132035269) (lf 1892455) (lf 3293443)) (node (node (lf 130304812884133) (lf 131955623329876) (lf 130304812884133) (lf 130304812884133)) (lf 1728595) (lf 9224444023324234498218) (lf 3424597))))))
set_option maxRecDepth 524288 in
private def p2477551 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x19e5e6871b0e3a1bfc37c89c513ea2ce445486fd0d5e1a8c5de828d04f60a3c48d897911a2030c05e8017051606ac4d5826b04de056c1788bbb0112019c0a34bcf851e23425decbcd0e361c7437c89c513ea2ce45de8148979b1be414589ab12762f2e1668322979317743414bc781ba005a5bec7690f130a2c4d547858df227144fa8b390df61ab434d8b7c8abb1bfc37c8991046a27144fa8b390dd21aac34d87fb10061e243c288450f7a1a5c373824d0b4e15740c18a210c4e15d25e2c1ab04d51fa61a4857a8efb0e543be87e8978701b41074bc18d5a1a6c19f848708692efe110817b03ed2ef6036893a977705540944bb9868e15e25c4c54d0b9e2e225dbcb99032a07642ba8579077600941a64bb581ca09bc0828109176700845494bb181ca09ba5d7c54d0db60d6c2e685a096671bc416e86cf16661c425d6c5cf03a910ae215834c97571b3437584f9097e1cf45988712975315943458710973b13445ce4ba790c6201a0d0c23905d20a9a0cdc19b001206825d2c4a902491f263ca883b0f912e8e0ca81d89743065c0c78016973f0d2421a4b9d881a10f25cdc54d068617342bc4b998d7a06541a58578972f038c22c4b958c7e154c2cd4b9389fe2e462088454971f03840444b8d8ed61502540ca810f852e2e2068434971306342ba4b878c1e2e162a78572970706cc2d04b81818e10ea5bfc051068a0e2a5beca59067e10d25bdc3f50a7d2de6072835b08b52dde2a2856496eb0d842ea835c96e71bac3884a67846a0acc1268a670e212dc633687430ca908962f88655045608941524b6f82b212b4289474188021122046c371011a0dba39fc7410d0a1cfa5b6c6f705312dae11481da96d3216439ac84d0ffd1cc6398869b0e692d9e02080dd002e2d960d58b4696c70ffc22c4b5796ae022408c82fd054d2d5e0f28b56969307945a44b618ed60c825afc319044e076a5aec3430ae52d6e31b866295671d745594b598fca0e525abc2fb054907ee0fd814696ab0bf40444b538db209b25a8c0bf02052d3e2d386e6860709ec4b6430186020c0c0444b4d8a0a1b5c3a84b4b934616ec4d34a9384762a4a5a4c11901112d1e0c581d2968b07a41554b43818a139c35d840b08712d0608f83a695d70bac5754b3f89f21cf259ec1af05f609a259dc6b108712ce637d86fd074d2cde35d84e7059e1cba59ac3ef092e1502599c73d16632a844294b2f85ee0be40444b2d83b605d40ee4ab7956e20aa595c2e904d92ca60d5826e964f06bc0444b258572233a591c19303b92c86120823f002d2c7e0c681d895b70b3456d4b1d8c5215d258dc61b0ae92c663118682962f0eec1dc872a962b06cc0ec4b138df21caa588c4670dcd2c3e2dd86e6855b1c141564b0d86b61b6c22d4b0b8b762c2636386e6960f06ac00b4b058de21c4a581c5990ead2c06421885a95ff1da41914afd8d7a0d0c2bc4afb835608ec1374af98356074a57bc5450b56159a57ac2f50db21d3a579c01706560cb41c549b5872e26d41e783d106a20e22578c32306320bd43b64aef840a081c1e1806e95db1b143734aeb85da0222572c1af15ca0bc4574c6a904e12b9e0d5823b04d12b96178826895c706bc0ed479f879e0f441c647878f0e1e7a412c85710492b860ee81db02ea067a56fc6230e592b76206843895b71cb439a86fb14b12b1e35e86b10aa22b1c21d4ad988ce100420f4ad78c3e0fbc3b5868295ab1b5c22c4ad386b61682568c49502112b3e24a80bf020d2b3642887ac9597064c48e49b7936e005a564c3ef07192b1e05f8016958b103c0584827909a209a561c97d110a005a560c75b13412afe24b8108957b2a8440c4abb8aae1ada55cc15902492ade431883c956b01ec1ca879110a21f92077c26b04de056c0774ab38df21cb240fc821103d2ac628f8aaf90aa215c40d4aad8816116a555ca49107d2aa63328739154f2a8441e482f909a20ba552c0dd04d91f063c387c0954713040b4851e9543218c4304a9f905e21344334a9d8a9a173c2ce4a9b82aa029c0764a9989f21e244038448952f13e428f4a9582f22a4e11e80169523139c3994a8f88922a36433880b909a202a545c11b05552a2626f84cf074d2a1e23989cc950b1e1c3df4a8388161152540c86310a529fe4cb8a7d8516251a53dc0bf081e10e253cc4c70e2529de0c181dc94eb16e44e94a7385ea1eea3cbc8450d2d1e0603d87810f2d29c6262851e94df015445e4a6d82f606fa3ddc2f9011201543dd4a6b8c3e15d2534c4010d2d299e3c1885894cb1e144014a63841e082c0bb81f69493215c42a477b94921dea530c8631055297e2ec81dd012e1a0a52dc0e513991dee3a88a5b128d1de6001877b0ef12976421882894b70a2c13d899705ea259252cc4d109c60e9a52bc27b12c91ff642b87fc94ab01fc040830894a7000c1ca877910961f9a528c3a509e51eee0ed81dd02ea06fa3c1c7830f75293e3788710949b0fd43404a498db229244b24a4b8f1e213c3da4a4984f6251a523c2c5053e082a522c7010e060e9a521c5ab0b86274c0d989069483174c51fc1b303b528f61d180169477069431c8588947328e4236847d139928e65028471139d28de2368481118928d64fb846d13f128ce1a1843494630a04145893c945f28bc50d85b1143928be2dd85ab144509fe13a827f1161) (ReplayFast.packedGroup 6 0x17ac1d487e306790686233840104f61c2c20c84b515322afc08184ef016604f4099841d1006208442e871318021ba43758991034225e254cc0d50b4e119c14684b508321c2c6468a9903ba13bc24b810b013e323e01680d0991b100448d86eb0e26214c42c8863109a201c3ff8741083a13e40598911092e042a54cc04101aa169c233840104f62cb40ee8c8d1482258c4bc8bfd0dd6125c389896f1532214a646c0d508ce100413d8c8f0dd61c4c4298863100e1d04646844a991f01044e28979144e03742d58017032a2882646c4010dd613e4389885310b2218c42688450ffe1074059824502161a5c24b85831425321e072805b157d317e36184790dce09ec14685a70b6e17044ba89171446287436e81b318be15346434c8b8b6217144e94c558db63152644ca9304dd321e2ce8bf585ae18cc39d4bd1894a128c22a4b938d862f422fcc48b118222ec36d85d506b62e4c6428bf5074e17e42d081b304f622ca642c3b907660e12641c6c31906232c36d835b161a117435884f70e7218cc2ea859a99071b0c31b87390e7613dc16b827b11661b7c6034c8180b62afc072827b12c510862ea835b0716115419983ff084131fe17982f1011131f613d828d11f931ee356874c94eb29d42e485b7122931e6195832d070929d653a8906960f1b6402a804f152631dc136826b01ba2c1a63bc305060e022263ac8891336265436c810b021202cc06a80e501c2267c200841d0ff6218c403844909ee14fc1fa83e901122914182875098e70fc429f4c7188c211e42338997133e31be02d8c6d81ca0422635c889132a1b1c362899f134a31560d98bb48eab015404c47538eaa1a8c3a94a51873a294261ac5b713492a9623b86d90bb222244cd87bb060a0c1c61a8089018602f402a8b2d002d1eee444899b1896269436286e70b6e265c02d8b83165a065400b8a9515490dde3b08323027a04fc1bb8041007e040a1bbc7610bb231a419082f905ea0bdc04487bb18aa01542a68c1b021602641bb835c98d30f541e7868098cf169c2d585c1134a30ac4cb4c65821a0502631c5bb0aca1a1c3734c498d12100437388c50b6217144658c491179318611c82c1054d314e23b824b18a61b9a2bec57d0d3a15da125c859109a1ffc373824b0d12107262fc917036609ac13886b301aa03942d08a0b06a610042254c5d87320e842754c5b8046040a62ccae504e2040c02181b300aa27a404444f585ea038427a81370631315e0d8864f0b39315602a810303ba2cb406f8195002d314e342871298a315342cd4c4f8bae15ca27ac161020a040c287805b093113be27a839b09dd313636c826b04e21abc07280e10ea2128c2884c4b8b9e06cc2a6826b04e2168454980e506ba2e8e0298ba2989306cc5d74c478a9a306a622c8850111310e27b8458988315342a7865887d7019461f8017009a064404c820507d607b41d34c3f831630f60f48204987707a40c04c398d321a740d886470b3930de02c81da986b0c1c182808900aa040c13181da986708d4159824c97070a3c0ee805b116d1fc634c869d17051f8e3e887cf10a2213c3f887e307c20e5404784b90a3d30c6375873c985f01940a447d390961f4a616c27b12bd30ae0d98c2980b6076a613c65f0dcd30962e286e6984709245fb4c21851a250260fc38716ea0e3a60ec46d1615306e36a86450b35306623086e6982f18843954c1588b61174208851298270f040374c118de2303e2628712980f301c22c47ed8fda0e52606c6a70869302e27384389813102c2438438980f1ad4136437b88b20dec22f4c0597ee2da43894c0385e60222600c2b316092ffe35885a4887f1ad421d4437886e1a7c21f4bfd80b6042c5968bfb81861c5605e80168d271a3c3498715105215925fcc05b07152fde25f841c97eb0d6c5c9859b0aa60e9a5f9c68d08392f5e19b8bd697e31c545f2cb6908392ce63888b01955619a2077c1ab01dd292e1188a4b00f529662b18829960220a238dc6070e21019e37c8067140627144fa8b3912b6296419f89d917ca1c6c50786c717d311c43734a598df2019c50189f50df6271452c827b051e25e45f488d08e332b6c38c86f913ea1bec4e280671406296459c88a90d5a1aac34d83490af610f44ad8bf1174224ea5f8c0bf179d2fbe3c8807a97d70ec43414adb8df21a6c4e289f51672019c5018beb13562b6c49d4bed8a8a161a5f4c6ad0d3610d45f4843c95b718b456d4beb8df20a2c4ad47858df2019c50184950f092fa645489c5018e02fc00b86af0d4603f413781ab17cf0a3448d4be58df2019c50189c513ea2ce42e08be5069228825f2c6f9138a27d459c86ab0d36169c2e285c114562884310857282b30564094455d8c4e15725f1c0df01612f860d9826a97bf0ef42bd4bdd8b9615d25edc0e904dd2f6636489788fcf1f9c1ca4bd78a8a158a534c54508021b4420f8a690ff6218c4224bd581ca116a5ddc0a717752f4e05c84c108ea0cdc2114bd18d8a289a5e6c6ab0d36176c2ba4bbd81ca09b25bec5cf0ae9019e37c895b00ce283c38dc6f913ea22a44e286fd0d5e1ab4351828d04f60a3c145891b12f223444d580e515ca09bc13681b305e6022402a8109091a123c289835f08bd15761a0857280cf1bfc37c89910d8e119c2008bcd00ce23dc15880b90aba2df420e84c11431)) (q (ReplayFast.packedGroup 6 0xccc2d385c50e2a25c264fc96508f2327c65dc7630ed62f646128974992f25a44418419057e325c63e831906462bac299853100aa1d54085810900c632ea64bc2bf12d2220c4b18a8903da1c1c64b8c7d06320c8c57585330ea9331e54481ed0e0e082c64bc2c5192d0dde1bb8ca6998309ec4b743778e1610642778c2d059632bc15483770d922f644418c7d15ae0c8c18c8761165e01943aa83b307ed1c562be861f12e919de3b086450cf50dde61682a90f421c2c20c8caf18ba13bc13d828f18fa2b5c4b288830cee257415986e70b8a17044ba897106ee191c4bc467785960c6419182ef15d61db403280550eaa30fc33b867503ba291c0c887150281205e3e5881686cb14741b284468f4311e423b89ce82d701ec0b5878f109e1e8241dc61f032615f22ccc9ab0ee21cec319867a855330b441d8ad7194e1c2c20c82a9092e09ec63e8cc112c6016c0858abf013e166452880d10012064401381dd03a6176c2ea81bf044208241df862e8b33016c165813b01860c6400b8599198b089c5a34cc387a60f3c29f4cc1808200fc55f445788ae1a9c22e4ca5896a30046528991057a32fe375871297fb176c5fe44f3872e0e7c2794cbd892e0fc402b809900ca018c55f810b1977027c068483b95ae20ec6534cb597f6050241dcc2d05521c2c20c8cb509de0b2c18c47c98f9201ea3cac83b0f2932de1d983fc996b32dc385841909de0b2c65a870b083232bc5978cb98eda0c8a65bc70b083213bc1658c5d00fa020402b806501320ecc27584a9028202f4061801718fa16660c58b2d168e08142ea8a6c8553166456b42a385521abc1514bd98d862f624dac47708f6231a2ccc59900b631f22ccc4190b3226d463e4cb584f6220a659c47708ce28125a4cb49041532c619983d706a60e22657c397073e13aa656c6c70d9225b24dac70b18ba13bc2ee81db03ba2cb40218cad16be0c6465385dd164606444da8017017a040c0ad80a7011201940a04cad8596329a2cccca70b3231f2655c6250cfd328604c83c100ca13ca2ccc59900b62b5e13d828f1165166638584190ed632842ee8ad70b3232a60c881dc8b330fbc2ee8683077e1064654848b06a216641c4435186560d422ccc681065a01141b0859903b532a663c8351071d329e13d891e863f0bbc18f4ca592fa2a2446d4ca1872e0e7c6508ca3825613ca650c8e7193f0b2c1914c9d8c82184c33f4c998e0e0e9a64bc06b026a2c841554c6581be11625b0c9a30b56269254cc0650ea915de0c9854d0aed112e200841c86d30354072890f0802112c1b4841a952b242c16b82e918fe0c5c47f809318ca0a6a323c4b50dd61c4c42c884d0ffe217c3e687bf10a6218c40386c308321c2c373827b048a191c4e488bd111e26b44b28a4300aa013c63f8a9306420c64593876b0dbe13bc4e789cd0932327a521c9ad111e169c0ed8b2d03ba290c0c18c9913a1191e25a86eb0e26216442687ff048a1b0c37385a704f6217c3e687bf10a6218c40384190b6e170454a8963110625a4459897112e6191c0ed8b2d03ba06c40c18195049a005c05980b90216040c46c80db01be022424c83f50ed6133c54c46478a9a25a44418963096a1bac389885310c6218420c804f0c8e1a6436d8c9706ba25b40e5859f0c661ce439d84f905ae2d844b74647809e01542a6841912d2220c4b184b50dd61c4c42f87cd0f7e214c43188610c8e072c0d881ad0112005c06d8c970d42328c34f834d194215dc2548c9d0c0202c44b680b308022fc2651c3b9077e15da650c3a7069a183c2bb4c9d882612a425180b10202116264bc5750af20efc1a64647809e01542a689691106258c0ea85a10b3a060c0c6835d0c66191c126801701be1ce439d8089017213dc16b8c9711b12a5664e88bb10e2230446588c90dba06cc520854d03aa16840118a95031a0d745ed8016993b1c2c6508c9c848b1a54122841c9943106401f8055009e328436e81b3194631fc1908b270ed631745494ca387aa0f442d14ca1809e015401f8419137e27a45498c7f06420c64593876b0dbe13bc50984991412327e09e810509f203543a04c9d94822cb40ee88a3137e286c0c18c99832a093400b80b31931322623c8c89193e290464e4c9f991222a44e289f500aa013c5498c7f164e1b7464eca27193716dc3734b2784da09ac0708b26991322a44e286c10d8e2e4c50781b3148203940278c88993303740814c97863204dc0b04c9380b2014c0448a93192306bc1354c03896a13dc25187390a3a13ac31983d7077e19f254cc6810d060efc2f883a683431c2c20c828d03423244373846108ee324c3b58a990bba241463e83230642300c64ac2e905a9324e2778c5d113e24442ee8bfc99230a3413d870b0b4e2a642778c5d1806016c0ed8b2d03ba010c5fe848f12da290450485ab140e065400b8c8d81ba320605e810298070a3443b890b121e31f424780e50dbe04240828bb500ae014405e8a93002e09b40da8c029533125c3b583ef0a7e0f4c25183210d021a0c0af83bf0be214541d38c811209068614683630cb612d4220840108ce1b9c0d0805b1216246c481890918fa1bac389885310aa21644318857109a2114430881b0ffe107420d80b3048a02ec05c869711a6156c3f18911092e133c3b583ef020a14fc07085148fc71bac27c87390a3a) (ReplayFast.packedGroup 6 0xaf405c8bf1003222244ca870b083213cc5288137164e08e411d8a9305a6064402781d3035e09840fb8103004e081209bc2a90e16106409a84ef148a00642798a5100aa04dc57787af12f612a41f54bf18db21b7c4d5899f0dd62f1e2008467176b2f943894aef847222244ca81370db21c14136826b01ba06ac00b80630eaa14cc2948750826f01543d78a45026e0faa3d7c46108ce0424072899e826f01540408a451482196409b4019851e22dc00c8779851a240209fc1830409006609f897b0de208d4385813505a60b5c46e80b9057a22244c98887083213cc27782a9096a29145da8c7713563004429885f10c61f343e188610f7e0a6414d873b1866077c0b885ed043604440c181e115de1ebc00c8778976b0aa43858419026a13bc522813f12f6020403f8055061631c425489a710072c3c4d181930abf2d3c0ee44a98e16106409a84ef055231c436c8055148a1bc446e80b9057a12d41fa8a410ebe31d465089a50a4e125c24684a7132e267c3a685b708020d54319841d17e21fec401860110c62084341882b0f7a17642c38c330abe268a09fc2d7026a237415e88890e16106427984ef055212d411c82ff05f60bf44d580890dd61b0c389885310c6218439d828d12020a3c45b86330d8622244ca8055026e269c31b89a50dba06cc0e9826f031606445e3413787ea0ddc04c813f0402077209ac2a9095204dc09a4a99851e0a344564a9581ca115a545c983188904de1658319059612d416b828f051a0c8c3b585330a621dd411a86f10566300442988630f860a6c14c810d03be2a2c032813b026e042c082803f152a039463f805b13c227b44e486c708ce3092545c6f10282082c10280b30c02060c533477585d2260c44288b511fe2a6463f4137918221c463f413589520aa4147828d116e240409b8775148a04d41f5c3eb134d04d615484a9051e22dc1468901148a1dd44cd8995026e04d409e86e7196a265c24b8a8980b6042a522c6c10d8e31ac246899e8eeb11e42338997190e267a1f5c889133626546648b0f18cd04d615484a913362654544828f116e0a34480813715e225ec37884df096a3004429886310c204d44d586d90ebe1dd209ac99b132a2a2430988890d860ddc09f86330bfa190c39c820b09ee019409a808901c205821bbc5a70bba1b9c23c8996827f19ec299867c826f266c4ca8a89111212d416b8137134e0ddc162813f027a25ec3788c0110a6218c43083eb135631dc58387550a5e042a1f5c88913362654361873b0c6618dc4d286dd0366154c2d2859d16ea12345da437785ae266c4ca8a891112133c26f84b506ee25ec11a86f10566300442988630f860a640ef83eb13561b6463b8a4500ca1d5410585330a5217c43a643eb826e269c25a84cf132a266c4448a8906ee25ec600885310c6218437882d70d8632bc39d86170be217cc31b89a3134a2c3c36e81b30b4a11845da8b750b390dde11c870703da2d5454583ea826f0b5c4cd89951512222425a861306ee26ac37586c3195e0abc162813f026e04f4389897b10a608d443187c310c20a6439d81df0c6608240c5819118b932be375899b132a2a2444484b5198e25ec11a82b31802214c43187c310c20a6c14c873b021a077c319820b040e04ec035818b18bb2a4c00b80dd01621ac435685fe95e308e4162870703da0a923baca450c821d3a1bbc75f06ee31da254c7750cb612a416582a90e162bc2138c2f504e11dd625482cb0e16106465782a918ba11dc44f877498bb0a3462e803f0086229443b8a4103b6228c644c5a715d9317616583190e1610641478c4d051a0b2c65782f505e231fc03283230eda332c04c8c5d116a22b446882b300b2191a62ec70b083232bc63f809905ea1db416b828d18ba12d464486eb0d861d5402b804b122223fc5498235056630045d58853121e218c36f80e50f8609bc54a86e7017a29d40db801699970ecc33a84eb074a298a644c28d12361d541f98c8913b131361658b6185d20c623bac461196626d43d080e506321666084805718fd12a620c82a9096a268423b8599095225ec600885510ae206c147828d116e240466489a503661c2c32d8775134222245b089ab0d862c3c4d1819317592d866578b61189933263628c038b621b9a5b0cc5d195e2c1c36c84b5060a31dc032875507ae0ecc28e84eb148a0fdc27b83a50e9a194c2ea8a3e96ab0b1411c8b54954b07a400b4599934211dc3858419195e317415484b5134e2a944d586eb0d8612a44bd82b31802214c42a828f051a218c42b88b71202218440d86e70b4e300c2cc82d7196a265c02d8a4116462d8265ac8890b6e1704633c9a51346312e36e8c4a8b33169c4d586c30dd6268420c870b175616644cf83bf0c3e1b7c07284eb134612942e085ab08be265c1ad89a4895322243858419195e0aa411c82c5051e0a3445b890109522d565ab86a3164e0bec5aa44a9858a31740328c3f0eaa0ecc27584a919692a964d389a108ee22243858419195e3174154828f051a22dc4808b07154a29044d189a518ce2bb264fc61f0af90aa61548ca6863f0b0418f417f82fe05f435b4c97857a0acc46d471584f625a21bbc3f519390aa656b8377055212d4616827b12ca11e464b895d046a0acc600885f10b21f3442687bf0ffe327c46c80b9049a108c0c1824b0ac2))) (q (q (ReplayFast.packedGroup 6 0x1efc3ff840509ea02cc3b786c30d8e26ac4cf8b070ee30394081476f851a24044cd89950dce169c65a89971706016c0c88b67020513d625f82b3132a2fc4619842318a615842d387bb134510164d084bf1802216442687ff10be1f343df885310c621843e1828d12020acc3788235185a22244cd8993110e000438582d705360a640868189016605140a181fd0406019463b89ab0ee21b0c39d86e70c66169c33d8b83134e17144cb4189897e0acc6198bf70846314c0b884050ac2007c00181890eee213c3d24377960609ca0f2cc2d047222244cd800103ca269c1bb88dd057a131c05c8bf1051a24043b789a1148a13d4593826b00aa06cc3d7879089eb269c444899b0e160bec17e84f501120154401476f97e208e423b876f04d606cc3c8ccc913491dbe23b888913360b5c17f82fb05fa26ac04486c317560154587899f134603940c9810906f6077227ac477134222244cd82ff05f60bf43b784f501110dde61688891336265400082c5051a24045aa8065185e30fc5fd41e5985a08e4444899b132a00040f288dd057a131c05c8bf1051a24041bb89a10f2209ac1368b27035603741fa801700c61d523c8ca451112266c20c82fb05fa022402a83f50f5e290452189a5092e191e64d899686ef2fc411c888913362654323826b04da2c9c0d581b301ba01544d280170d8a06441bb81dc8c8f22244cd82d705fe0bec17e89ab01121b0c5d58055133e290407289a5021218f62478c190b6e265a0f2c2c503ca0bec17e808900ca12840a386250c262d02298c8630f2d07ee2a0853d091a14520f2c1fb03c913d623084790a820fc44cb441583d20a920f2c2c503ca128427a806d00d607e420a44f5858a2d240a344a1858a0194617820b017a030c552441596420a8c152811f193107ee16286250c260e9c08f81fb05450796162820f00ca0792154c70705490796162820f040e2f0c03581e503d207b45908089002e0e9c08c80bd01b61054058429f83d606020d0c3f10a7104d61ca863d0fca214441c4019858a051c14f820480030aa400c89230002235415e870b083213bc495887b096a04d43b1876b0a6614c449d89370dd61c4c42c884d0ffe0a3447c84a1034222bc23d8c5e8343068463f8b27063208e416a44a18dba1b7c49a892f06d3119c66441a180aa1d5408583c1004e01ca09ac0010e160c8464a83228003000409a411589ee1152000c115096a04ac000892b10f60c64160813d124230044298863100e21840d087630ed614c449d810b020a0394146892f11f2119c02d8c4a8343045425a812b00021c2c20c8319027a0abc495887b124a24c4146847711f2068449b876d19921b6458384f5126a316408581b301ca076c2ea8498834303cc3b0893b0d8606843234135851e22ba08ac4b502560c84000c92b10f624a443c82d705ea0ba463f893b1242022c37586c3046a0acc600885310c61f0c4308b6d05361cec61885ed04360534250807b0f2221443ce87ad022a00040f04019855204d41b480188bf3119c23d88c489e71b7c075826c894f129c251875088430efc1e0820a86d30da4210870b083213cc52884ef18ce1cdc63c8c97194a0a3c429885f10b222ac45a88630f9a213405c8235105621843df87ff049a060c190828f051a22b445d88710d861bac210870b083213cc27784b50ed614c44668c5f08f2119c37288bd118a320c36f80eb192617e40ee81d31196176c0d186370b1215144644c7986d2108463ac2bf063131ae020804311521b641394c6786d21084385841909de2f3c622c763064114ae357826a88432a6417482f505ae1c2c20c84f314a213bc25a8ca510a62164431884d10c21ffc5e786eb0d861cec618863309ee31142958c5f08c211e4233847b117a231445588cd00b21b7c05c86370842232a62fc6c30dce0a3c45588cd017216ec20e8c49119114ae3b5852a988b31fc603c28f10e114ae1fa8a4d0a7e0dee2d38c1886d31c2c20c84f314a213bc25a836906320c8415f87630ed614cc298852b194a216442687ff188a0dec233828d121e1b7c0728c0686f72f9c36186e7051a169c4698917017217142d8841d0846315448a83ff08020ccc36e890f071e03941bd4c55851a241a622c85310c6218440383210ed61d8c18c82bf055e106452d8c4518be11e4233845d00b62afc08580e501ba26e460f802f01a111764d689cd0dbe3154072835f08b9317e36186e70b4e312c02d8c79157e0e3c0ee803116cd312e36186e70dd6317458785c5191627444d68c4a98bb317c4ea4c458832296c4e283eb00b62afc08580e516ce00bc60f4a4380aa1d54084810b00c60374068436988321c2c52d84f309de12d416b82f505d2325c63f8cbd14862f9c37586c30e26214c42c828d10c621344698907100e21843ff80b908f230c420e86e709ee0ffc200836914ea243c36e848d08b1296e0068041000a00fc068810294870ba464b82f50e1610642798a5109de12d402a8cbd05a63294429885f10c61f3440388610f7e0fac37586c3188a08d452186e708c211e42338a5b0211290e52185c518bd31164c78aef92fe12a623c8c2487d7217c3e687bf1456264447b89d9046a02e423c85c504960932169c05505e20bd43b583f514820c8c3aa8659040619fa09bc28f116d00663bc828f116e12d4154813511ba) (ReplayFast.packedGroup 6 0x20ac43087bf1866060c0b882d706421dac4668c8301d6324c0ee81d30bb617540d188c9048a232a0c4c6e50dc6119c23b847908c20a3464b81890496131c22e890b120a243c488890701ca16643e4445d88ce11e423084190bda1e743b886eb0e26214c431886108ba1f1c02d8abf0f2a03944f047c7935a1f244e647958216042404f80e501c203444dc89cd005a00bc0e98c1f035e0fc4044445d85ae30c427b8539079e11741f88c7e8ee3283c63789d88bdb11846598c6f0f4105c63788299053630c439d85ed02e2086c08781130796078427e88170f65158617a82658ec20c82125c8d311c623b464388ea831309ec20c8c7d11b225744b2896f12da131c600805b03120bb44298abf021625d44bc886301be20ac068802d03ba074c2ed85d5034625c44b982458c6e07ee2a2858881770a3c64b80bb098e02e40fd87e30dce169c1228a99116a300442f88590f9a21343df87ff1866107421181830ac20ccc4648c49193e2332122cc970fc607ec12282f506421d843b84245992e1f8c37385a703f60a3412586eb0e26214c42f885910c61f34426880710c21efc3ff8245083a108c12683ff08020ccc0c18265193e1e5448b890f1992171407289150f8e31523cac245049a060c37385a70f2a075402d81b319163172132c859109a1ffc21186e710be1f343df8245049a1584146891310b221343ff84230dce217c3e687bf048a09342b089e70306107420083ff0b4e1e540ea8055009e06bc1328089140e26f454984f284cb31fc131826507a60f4422f89e08fc71a143448bb48ee307ec36c828d0dce169c3b888ff122e300466485bb10be216448a89130f9a21342a687bf0ffe30cc20e8423030610041998579121e1a845de47718dce169c0fd87711802217c42c87cd109a1efc3ff8c330f2a060c02d81d50366322c4f689c1160d1dc62d3897d1306263c58385bb03ba064c4c543eb97e61c4a125cc9713222f9c600885f10b21f3442687bf0ffe30cc20e84230306092c2b086890666169c51087950afa016c30f83ea83f709ec63e8ad712ba300442f88590f9a21343df87ff1866107421181830496158434483330b4e25c43ca857d00b6187c4b285c512e902ee146828f04f6325c46d88ab11b2234c11a86f113263004429885510b2218c42b884d100e2114430881b0ffe26c447b86c30dce20e405980bb10f2239c47288df11c2196c0fd88ed0ee21f8c47586df01ca09b4081804f15251f8e20084f90d2e106c2ad83650fc51dc647382d718fe2eac02a877111d520e660086e70b4e216442687ff10be1f343df8c330846060c2b08333107223bc2be861f11e526c647388e10db20bd458383210ec223cc66488f10366074c13581911525264e46988e7097e23b43ce88f70d8607ec43cc8f3161e23bc0c988398dce33242d388f1036607523e4c48d0dbe03940848105176609b2169c0550abd07ee3ce876b06420bcc63f82d307ea0e940fd479d85ea3112176c7630a0a14ea0d0c01903ca000415f827b06320b5c17482eb05da0bbc63e8ad712d223640448bd912f20af426380b900aa1bac389885310be216443187cd109a21843df87ff186213dc3ca846108f211dc4b281a112dd1e5637382450b4e29dc12647758db60d6c2cd467586b62fe227ac79500f506263b58b34803307940008419059600641478ad7063223040c484f48c5f1b64382875685cf1f2417344f585960bc41798c7f00ca051c0a480a1019e04a4004802d074a13d22b5c1b1045913d60fb8204894301340e94189859613d4575401983ca0b2c00080f304f60a34191831905ae00641e983cf112626c44b4877503120bd44f189f50ed614e436189ed0747118424b829d984a272200cc2cb06320b5c191828d0e1600641d18c7f05ea0bc41798065185e051c05e80c3021a04a41cd83a5074212c42578a63002e2a4c5b884a10ed618bc5d08551040a077c0bd88030ad6246c47f89171726245437582350c6e0a7439d87c510ae2192250c06505ea0b5c07982cb0e161db433a87750eaa21d4481818912210e8e385801905960c6416b8323051a09ec63e8963110225844ae818912de1d8c3b5879d00ca01ac1d1847908ce25944b6805b157e056c06f8089198a005a1d1c76b12ea1d8c5ec8963161e25c41d18cbb12c90e8e24b8bfc83130acc3788235097e11dc600885310be216443187cd109a1f0c3df87ff05360a6408681890166051200cc2cb063209ec1748aeb18fa258c0328c2f0942006405e80c3074515ae36e859d0ad61ada401c055168d1f962e185c714391f1e2478b0c8f7707ac10347af89ee1d5a3d6cc01021a217c14d87a58f9a1f1a3cec14702921e740ab80a1061e04a4111839b074a0e841028ba10c5d1e760a3820b02ae088c187479790c61f0a1d1c755187e064c1918675076a005c1d1862e8f2315440c041e583ca04da3bbc6ab0b391dbe074826c89eb019400c8149028e00b408d80ce83cb30b4146890118e20792202c05b132d07960f2897b185a101446e84c70172300442f87cd0f7e30cc0c184f5049510161468901185a101452286e7051a2404444899509ea064c0c8818b1346005c2e080dd017a265c24b810489eb169c146890103aa2e0c0d98c35132d1016146890103ca25ec6168889133626544d084bf1802217c42c87cd109a)) (q (ReplayFast.packedGroup 6 0x20de16e873a8c17182c1ca88369883120c4e54c398c6a1cea5a9c2f516a530d62a685cd0ae930be36186e6983f15442bd4bff93e200540058013109d21ce4ee887294431bf437d88c1001628825feca9911612fee35c861b0e552fe637d86fd1485299e5f88a6694db29b45f9c6230c5a2fba5f8c61b0c4e2fbe4f680150016004c00b4a67943a279c31080150016299a5f3c9570c36254a5f1c6c70e812f0e37d86fd148921864308922976f0b3448e4bb3923a18b430c8a4497571b2449e4ba185ca0b8c5f74b9d8b8e1b9a510c8c10df61bf45104a198eba1da450c4ac1958226aa5cdc3c7079a199a5c1c32f06621ada1ecc3d9097a14721d5c41d0756107a5bfc7690ece28525bbc6290d721cca5b3c3cd07961ce227dc6f709f62d9a5bac6f705be18ec39d4b719216002c00a801310552dbe31b86cb0e71100e20184b708392d9e170873c96c70d046274b59868217342b94aa98b6a18dc5544b57954e19925aac6fb0c2a1cca439c00b10e5290e4cd8a42938b002c4e24b4986a618cc2cd4b418c4e18545224b3f8dee0b645834a459296291259ec969002a002c009884a96771bdc5834b358dee2c0a591c59b0b4208a422e4b218e722a342234b09896e12f43f64b078d9a2cfa581c6cb0c6e1cea563c77f0fb20c9a552c5450b152a6e0ab815f09652a4e1668a878c461cc2539cbff08bd29b649589370c4228ee0058a3a94cf004c41a4a5192961cc439786110c421bf4522c0150026002c4234a43802a004c005884890c31cbc37e87310c5a18644cd8a43002a2182001c0030f620782521c72f0e621bec37e862d001528ee0098015102928d61ad859b0d621152519caa10e75288600a80131099271600a80131071270e27b8b6290e70054439481390260cea4e0c5790aea0eec1a649bf8daa192c2cd415582aa029c07849bd8d361ab421c49bb8d3a2cea204c0bf01ba048408184091373015404449b785d231d2154c1e9055200524d9c9e3090223024c9c99313c526c64e4847d13c526b61f88098932b21342398842932711b44f0498b93162a1c45e498b88e2120c4624983890211f445e497d88ae116436d818892c71af42a786b6855b08e417f82ac928b090411f83a0924b015c1f98098920b1af451948e1817e2f8a3e3c11f0e121f1a46fc2fd0842082c1de843c85fb0efc1dd843c8233046417e82a291b708e417f88bb8e0a0a92450c04d0131226e35e857a8243090420780db024202c2446caeb01120464151487b847e0aaa43cc69b0d5a10ea2d1c6a10d6a10f22cfc59f0d4a168a439c0131089218e10582050c26187c00a800b03392186009884890af0bdc539431f8ec20c7a403c2c5100d21563788a66802f229400b4851913e2142427c8a7109d2136438884c9097220c425484991122122423c87f108d211644d89b69087227442248419146210a41cc873108120d64508838906322a441a482b90ee20c240ac87b10551f2e4478814885700bc21544fd87a213f21d3c897074d19b644a87ca865b011419645ed845619b21acc0430bd9092e1e8824a83cb0f440f2418987a20622193c3c9064d0d5e1e48356864f0c9c1ac4357864e0d5a1d3c88d074d005600a83a68017002c1d3401380260e9a00bc9c1002d21464dd8016909f270c00b484d9176005a425c963002d21264ca8016908f251400b48459372005a421c9bf002d21064708016907326f400b4835938a005a418c905002d20ae4928016902b26b400b47cb9366005a1d0c3a1002d0cb61968016865f0cbc00b43998732005a195c32b002d0cc619880168f6f1f2c3db47b38f961eca3cdc7cb0f351e363e5878c872b20541ca4003902a000a3c5c8150f150ca642583288f33212c3cc47d990961f623c7c8510f1d20864288b58901f214441a47d190a21f4203dc84f00f51e9e42787a68fab213c3ea47df909a1f7a3c9c8570f251f1642b87c48ff3208440747f7908621023f5c84310611f8642187e08d2f212434b4793908e1a5a194c7f906511e3e3fb8328872b1fac1ca407b8f1e01ea3bfc79300f5000e3bf80028cdb1d0c2f8866d08b90d962358364902f002c5db480784722d5a09ac3cd026908961ea82248fff0cc456347cd88da2c223e4c6d314751f1e1748c608f87177461b47bf8daa315a2bbc5cf0aed10ae195842a8f2b12545bf47718b562dda27ec32d16e9102611c8b3c834f1764591403b8076069a06bc03901ad0ca6194840887c30f1c1f0433d864a0cf219dc3cb09f90126192833a806f00dc0244359807a0d621abc03d06ad0f7e1e383de87c70f1c1f140d98072036232cc5d31871195e1ea8c408cab0f3c65b462f85fe18ba329c6bd1735194635d8b9c869b0cac1a6405d807e01721fdc3cf07f50fe61e783f887fb0f3c1fe43f7879e0fda078c04101e103b602080ec8bdb088453641bd808606f22ccc3d50ca506ee02181ba837f010c0df4515996628d2289c3d30a25105e1978416869f0cac1a7451187aa194222ec3d50ca90d861ea865686bf0f4c28a435d87a61442125c32d06c10796196835c83430f5432c4189865a0d7a0b8c3d316dd02ee0208a9a8033079400080190342325c14780bb08c211e423b84670dc61b940c488c115ae2a6445588bb136a17e445a88bd098e02e43ce86df046a1bc46008bcf10a6217c43187cd0f86) (ReplayFast.packedGroup 6 0xacc48e4d479a8e09ac0ed805918fd1a5617486949a9f014c6a6c19503b935261da83fc996f05a42608cb69557118c25f84f90dd6216440e88670e1e147432e8c5881eb1b3427c80f481f30e9427640f78c0e2aaa07ac40101ea03e407b8d4917ed03d623784bf0a3e206440d8ba70ffa1d0407a846899f7181c67d8d448d2b0b0418c43eb8d2a0faa6a5c23b047a21221f5c3eb049935266558740957b12d455e4d47807e010c0ed4d458c0e350e2a285a90ac932de65b851e9a7b1b3427c8ba715421d0412c8b0684ff09fc45942458d96091269cc23d1a710e5e36583969a7331fc69e42799a7209e44af4d39851234e269ecd3d011135061ea83d30e9934fe2f881a0872f18dc4298a61072d034e27c8637072e20cc41787f910ce034c224425b846e0b7412d43978a8a16a42c44279928209e445b4351872e0f3c1e88351070934f6073826c9a7309fc49e4c7980b607723a2c05903b91b8e24a843682fb21dc4858d371a7234f454c8c7d01ca1b8c55f805100ae31fc134826d02fa08f441546e3953231f407286e30dca34f469c8d3708c2244423b890d081631e467b8b7908b20d4c469891509ee1d1448d8d3f122e1d9c48c86eb098a0af4389885315421cf416b8d4104d11d1620580e505ea1d146a0c26d02fa1a8411e8ccb105534fe27b891b0c6e34fc43487eb19ca163448981a3120a09a425182f30a2534fe39c873f0dee0b5c47f823904d92d6e42d87f710a62a842d4863716b6146c39c4d3d9532241c69c846110ee11e463e890d01ca31e40828189018e02fc4158d3b847606dc1374d398dbe31f269bc28b120134d60828021021134ce5988c308e8b1b7c13782690d6a1d1422c42758f06240413a88fc8f070a1c13b895e86a300941a843eb8f7a1e0c532885907d534c611d832c9a5f001c008819c9a5b02e405a88c2996b1bac558c4c515610ade15e82b71351303e3758c0e97b708f45ed4ae98a9a06540c6832d0b41271647389c484d32ba41344b2186aa1b3423584f9196a1a2c3488b209323264415a88f69a57088c113818098f70f441e983d50dae31ec22f4bdf87862f7a121c015048534a6009800b0195090e009800b074e090c5c14d1f8e2a252a376c6130f75181637686050e21107e20f86910ac5329607e826e92ff0374567488581ca1b7c2448aac84e3347c145897b04f60a3c4ae88b504e2329444242718d821b1436386c3131a261c4c881b301ca09c2442cd1f110a262413d895d051e22d4373846108fa11b44bf8c6f130d349e23e86e69a47016c08448859a3e0a2c4bd827b051e257445a8885194b17042d585bb12fe26344c7892180b62902442cd231a4e221402d8abf0216027c072898708ce261465280c715862d1c49048859a46349c3ce89910d8622144bf8d25130a11c44c380e5081625f457281090a0e01545454d278f3a30bc4c84d2588f21b9a691c461091a125c4c3897f0d8e34862e086e699e712ec6794aff859a2bfa68fc28d11fd2e3e36e8b8e9a3b190457a4ca583563294085421781c2042210ac217042a162268dc26f0d6a2b5268cc5cb1a25345e05c8d15866e2b62689c54d1a231ae42b94d0f841e081430981f69a1b18fc2a987749a1718fc2a9859c9a13072c1c44d078a9a2ebc62787749a0b153430f81930aee15d4107802b0d7a0ef41a64d0385ea0c6a623c5cb188d34061ad8c7899ff14143af874c96bb1af45ae4cfd851a24fa67dc82916e52af639e8abd0a3d2d5e581863716ad33e65508b0299ef03140824cf58d4e10ea679c6ef0e2533c616b831898bf13dc62f4b0196021c5a677c6030dda1c4231dc63b0c6a2ad2602c401097e3012558cab10e2533b6012803103b133ae2fb81f694e305945384cb7996e206a674c81f06ca106a673c0e517aa115c35a874504d91e663878aaf0a39101e203879901ad33962d486cb0c6e2fb2122c5a90489338e06a810899c30e1c199856284e708ec36e81b704e5337e39986ab0ae9337622d845502ba027c0764cdb87720d4260ac45708b6305435a815f09e52a3e135826f05ae0354547873e997b32f42b94cd98216027c0784cd18de6334266bc401088d33561b7858714c21f72669c40b0869334637a8ab4999f0d4c0238372999b154c35b4ccb818e10ec0128106998f134421c4cc5868a2e0265ec031069907162d68545038932ee37e84d10e5d32de3fe841c956f13e428e480d956e161a0e2c809101a20943f087eb0ace0dc40e2858a996b161c419882f0ff2219c22380d38d1a3162066c0cd000e034a659c4c1195f100420e844719571ff44044ca5818e02fc5614c5f98be1d32650c18f032e28f264cc54d0b412c6e2ec8b1a992b125421d4be592ba1bc44bb4a79816e131c5f28a78992708846494415847e1052153c24102360a9a649c17b03e52cae11c8b2a990f10e4641c02f069d2e3e63f826b04da06e45c74c798dbe03945564c75847608f419543ed87da32aa638c6bd068615e4633c69d0d6210ea630c739154e198a555cb731556199262fc6330b0d317652e885b0e21316636684f90e71315e3888aab0cc52d263668ba71542111c5a4873898a715cc2ba8031069a0fa43414c4f845206ea625c8d705962472234c4690895054627b8c308297052c0a8851e94f31bc415a8a7898931904380874c988b1b742aa81b70b39)))) (q (q (q (ReplayFast.packedGroup 6 0x237a45dc201117636ac162800f001207c40f4820d041608143e28601030626e41748dad9b5a36c61418daf851a24f26d6c8fb04f623f245dc6bb117536ae10082c5187d369e5a28d2b9a6e23ea67dc291128126e616b89b905fe2d145f2c90116af0a0447e4b4585223082523c27b12e526e62d785b513720a1e5238957050e269a523c22f12aa0a1c4d2422f845e26ac143895a93730a444d44945851a2552117c6eb16062d5c432822f104a35144d145b591f6244c48c8917123624542da890090f7136c29c47e986f21674125420d831e0c04106460b831e18ac3f4430d8dd62c1a180c6170c1508060f4800f001207c4162823f00da019400a8aeb0602155c43d870702ae201c1868d2b045608042ff48bb801e00240f882c50dfe139c39988638c5a186400a47c584161894431460b8c5600522f4c957160625522dac2b919f516be2f485af143616d450e45af8b5e16fc51145e99226245c2d489148ad3181c2b44519868a032421d43b58e5a0efc397421189a2138c59e41f1858a047c3848945168904ee17788ba826b1a041da867a821b0c64086891f0276220c4b48aeb00ca051c523811f0c4a184c59e410d827626e40a2810d123e0524032895d152625dc49e82b3046a2f9432d888312d2259c4b086ed06460c644bc876b05ae055c4b7829b01122f643cb87c50422214c432871103e21cec39e83af097217a428c860b026a30062d586e6937304ec48f8a9312ee24f41888883003225ac0628ad6911b11dc373441f866e11e420f46ed8ec20c8a09dc13b12790c7e2e186e6843f1cf410f873883e3300465f831f12b904ee1918da70622220c4b4800112d631cc0f8813b0566257448f861303da082c032888c827707c46d38311000225ac3b089790dd61dac4b7813b096a1c4c4298aa1110625a456b8c7d06320b5c583896d091233dc085815b137107c66d38311000225ac63984e50ec225e4375876b12de04ec25a808103e21c4c429879715422b5c63e831905ae0bac583895d12da08d4244829b19ee042c08680df009e0504425807103161bb20f8c6430102220c4b482b312ba247c3838aeb03e20a9430986b30bfd36a6000896a9b4f25dc6ccc767064504ee09d891e90f71c1c43d431f863e25e26c6c60f0ae931ce27284d3167904ee09d83bf0c262cf4269896b0c4625dc49e8311000104ee639813b0416083c0bb884b017a35b44594c7382760c44064802d127a25ac1078623000225da632c061029130ee282841318c92ffe11f8555031630ea5bcc6250c262ffa5adcadb0fdf1aec268872a8fb3015408144098d962d6a1b2c00d0811053e36f8b7880f70f441ea859e807312fc375871310a62a8462c8463174e100436684f9088e216439a841b10ba207c1b28b07043e1d040a783cd0072147c28e808f0efe1f6419383a900f61fbc31b83e098a701146394a8f8d9a2a3a60dc76b18a5034e36880d2866b1b5460d4325864a0cd269ec4631a7918ee1e6863a95531b2c5544d39832a3662682c00d1a7130162318c049747172c682488d85822232154c23f0551205e5d1881696f3123c5bc4ae98b9e2ba2608c2b51821337e35c8cde9a0f173468347bb8c2e1eea6c3c6bd1b19360e3548d8297af16b45eb435186a21e7a6abc5db1aad353e2ed8d4e84b71b3c12d4d5d8db2357267fc6d719fd2f5636f8bd497bb15345ee4b1b8d722c6a5acc54d16b12d8e30e8b6297c7119c5f148e1882623825edc6df17b5359636f8d649a330a546c34d0d8ba234325f9c61b1a312d5635c8b5497e318645f94ac18c2a2fc250cca1915812a4e3b38a92937f154c4df4a3b925628ea090c0bf024113f602284fc849701141254189808a06223ddc18f0f7526b603289ac837b05ec0de4da58d321a944e04da383da0aaa6d0c3430875367e30c872c81e301fc02a80f102110ce619c81870acd36761d883fa98e731cc0c44d9b8d4a1a642ba40ef851e03ba6ccc5db068e355c6a4857c9b2f06cc36e8c989b1f18a41074d8985d208e41354d4783221282569c6dd15a503be14a8d871ada0a4c4a08d8901dd2b4e0d985d51b322b4a077c947090203cc6c7895301de365a5d1c5db174503be43f81b30dba2ebc07785db1296353c6a3823d108d366635986a5036617546a34d97999225526cac3170e55364e58589529b23176c2b94d8f8d862c3a6c6c343170b176c5c24d8b819203044234bb78c0e2edc4ac4d898b8a1b0c24086e69933173c64c4d87851e23ea6c2c82f10ce2cd26c1c6b504c2117a6c0cae3035e360401181d483cb01140f24d81810201745714d7f98fe13cc0444d7d85d209aa6bdc239035e0bec1354d79804a07726bbc2cf09d21cc26bac26b1ae71ad422a4d71859a0c6a6b7c04d03b935b61478285127935ae489895304ee25c26b4c5b30c6e2c82552c5ad154903be00880ee9acf0d3c21e4d65882603a422f4335866a0ce4529427f84de056c135427984f209fc45b40f9873a03e2557c02503a511fe23f83db155d306e60d864503ca113c3a6480d901a198a6b1c8290e2d358621d843907720d3a6afc041008609ba557c165098a149455787169abb06bc182826a98bb181c62e8d449ab7075401181da81df08ec0774d59809a32a25e2c23b178903d623780f49aaf014c1a383889aab18042b943eb87d62ed26a9c9391aa3) (ReplayFast.packedGroup 6 0x1b2c31b80f710a6315c5308aa1012208545b78b0302a6292a539c20d07a20f542d385b118a227a2485c275121606cc03d4a3386aa111a4f6c2f50ead26c62338b0a845f18242648716825f0f441e983d5045d04b6097812d0a3d26b623686e68c630f441e9863093270f441e98a9484fb264c36b827c91b7103c19748bb89f232da0ddc3370c0e106c5b4870e82f705ec0dd427d93c60f441e988ba841b27b413e820d079e0f5433e48bb88c2264c23b8a8313b91f9606e826e8f8b1b7c5de436786ce26ca1a8c3d107a61214312427d840208344f683cf07aa266c13e890b0ba617744f4867f0d8a1dac1a8463181ca117a013c191004e083a2dfc3d107aa1aac35185a486fb1224541427d9336169c4f68283052a25a4460827d0ec21dac4fa86c306ce1b9a1bcccf1160d0d9e1e883d308c20de213ec20d13da0f3c1ea867e841b0d9c106827c84af0f441e983d50d821b0c36286c90d8e27d44f4896913c21d4c1be8c7b0d56098c2d2420d93da095c3398367041a169c31889f50d8616fc369c3d113c622344ee86e7132622144d9463187a60f5431845bf8b7e1b9a12bc36713da0f441e986d313ce170c3e28c690ec21dac4fa89e30d8622344ee825713d2083436e86e708c22a0c4c9425793ce170c1e886c505060a544b488c10dce095c44289928f8b09f41b346d393da187c495439f88c2330c4c94379952a264a1b3c9ed12560e7c5f88b7912160d9c30f89e70c021b4c33987c506f227a42d586c503b6252c15c828f13362304373876b00b626c23e2c37913d207540c187711296209c145885913362dcc3b089f48da70de44f485ab0d8a0f3c1ea86810bba1b9c1a885bf88c2330a1b3c9ed1256187c4f3839f17e22de44858601079e0f540d184210b7e1a042d385d30bba27a44e4894b0e2a1b4c145899b06ce1c443cfc2af06450d9e2a2885310b229844138aa50ac60d9c37346d38dd21bac1be89f48c630bd43a946258dbe2a0a2dfc94b13da19cc48584211256187c4f3827b12d206cc4f485ab0dce0a2c2df876b1335108636286c9084116fe23085af136616d602d879e8b5f0d4413d842193d206cc4b4441586860e121bec6d91a810de62e9807a86a327244d88c9a85530a3c46042878402266a13ec291133509de4858275851a252a12bc9dd08c211e41a889c8845f1b6c539420d850625a2100c28b129507c60c6818b0c6104ee270872e823308ac1b040cf8276033c6e28bff17ca046409d413f8fca245a09dc2c503d20804117813b03e204fc16b84150d4608fc6d941f18c4a082a09fc2c5040207a409d8c3f11b635f4007800903e2083462682c5027e095c300820a84af16bc38582870b6904ee1178d7d058a003c00481f103d20804106823f04ea04ec61f820b040a180431281831b560b5c12b8975117625c212bc2571ad609dc4ab895512b618dc6a186d30dd628cc41142578b5e246c489891511fa245c37586cb0a8a18dc6a1882314c22a842c482570e7509d61178d7d058a003c00481f103d20804106827d03d230fc10589010c4a09d2117c2c503d2080410582c5040207a4007800903e230fc15482d71afa083411f837d084208bc489890102763714102891b122a060c3e2422f858a08040f4800f001207c400a8c3f0c260df42108379027e08ba1bcc2c5001e00240f881e9040208342d785bf1b8a268a09fc2c5027d08be210837d0c020b14007800903e20aa416b8d7d03d2080410689ad12820de44d2822f11b609f24d6c421001e00240f882c5040207a461f82a905ae35f4106823f027637141748d6b050622ee4b989790f8b35143758cf9104510861be800f001207c400a8613058a080461f82a9134e245c174897504ee255a1bec00f001207c400a8613058a08040f48c3f041a35f41488275019e2d5a13ac3110e1607a461e818311f616d446d827486f3033c6e28bff04e90bee000899c82330a3408c42a1857200e208ccdc517fe2d1447d40cf83d20804162820b0dba06dc2aa8d7d0e1622ec007800903e2033c2108dbd002a1c1c2f88807188a169408c837d13590466162800f001207c40f48201041a2ffc3e280cf0842005410585f10bca3112067c2c5001e00240f881e9047e15540db8bff04021f1410586dd0232236c45d8011028e05240678dc705f60a840448225188a169413780e501f607941bc80989b8f1b740db826a9b8b26dc00788bb1afa2ffc1888dc5121a006447d4dc5917635f41888db7001e09ec00c896a9b87255c6e0c27b12e932e6007800903d20b1410081f11afa1c2c11f813b17fe1f1465c4dbf84f625aa6dec42109d51e0e366894e84fb1e0c13e411594c22a846728b6f06a604526bec2c5001e00240f881e9040235f26dccb45120135f661f820b10c626e64ac88df851a246245dc20111762ffc4dc88df1afa36e26ddc941050224f26dccb4505d236de141893c84fb24f413e89409b6b256413d897691bf07a445d82c5082a1ab434d800f001207c41548bff1afa237c0628d19116135f610088bb17fe0a344dc4201801e00240f882c500da08041544bff835a2ffa4dcc23f11f60b140f488bb040a05d4145890118fa1b746be40f78c6e03da45dc23f058a22ec20a800f001207c4154806d03d226e40628dab0d4609e46d9c26b02ea08126d5c2c5063126e6356869b058a)) (q (ReplayFast.packedGroup 6 0xf4617a8311055e0acc15e88b5115622bc38282390f8e201c5788dab18d6347c42683d100322a944614dc7859a22ba68fc00b002a347a6e2c0970cf92e0635e8b8097b31b1c361828f0d822f644688a0f01ca0a3448d81b317b609bc11d8831009e074c0c8893a9b7b06cc1344b8186962e026d9c54d0b9e1efc68444538b4a114c3ab4dab8e0a0a9a6bfc34b032e226a6bec0b30205316e344841b083a0ccc0598c5b0af135ae4b88965073e25aa6a1c0e51655113e3a6844f0b3535062e9867a9a631c0c285874c9a53037c0834b1d8d72064c58e4b4389122d0a68fc01310993426082810b01c601540444d058016004c00a883499ff0b1c3964c4d8df2141462684cd09ba192c1214cf983662c7c04486b31987193c27e486381ca1234282845708b21ab44314cb98c5215ea641c1b70b412c7e6af841507a501860d58b1e80670654030803298ff258c1a4439f88ea0e7a63dcc7b08c611d44e64c7b93ee11ac4e54c778096042a3eac05701111f3e19387d50f9d31ce0d98b6904dd205e2e7881698d3013c083802d03a52c9659288b6912f225c36586cd1411319615e88d898a706cc5ed829c8a5706cc17a852b0ea131463008577123d313637c875b0e991dde3228776988311ec62047778ba61dda27ec5a509fa167261ec5d30c8a167a3bbc77719fd30563ae8d02930f283415989868573267415c8a0097cb0b2c49a4bbd8c2a15ea5c7c6c50d8e28225bcc2af05662de44ae891f01920644035820503da31cc0a44b79855e0acc4ae891f0e0a0bbc5ff82a710952da635981b30b42356c5554b578e02258a5a6c6870cc6159431981830b3e333c0eb4b2f8b9e15345cc8af50d6d2c9e27189f496472c8c50e85c113a92c8e2e285bb13a12bd60d98aab19312bae0d7808895a70d242bc4aab847a34c2552c0c909ca3192539c2b111e929ae0058013002a210a4fac0130016005442849f1801606624f6c6c7195a278c505434986960d244f4c3a713cf004c00a832a93c71d843228af493c3004c00a800b108127761a4862b0af927263228cfe938b027c06549b3868a10da4cdc0150f95264e2e485c713a925a6020804508b5252e020804304d124ae0c98934912f225c513490b8a9a064c2bc48e78c6623063008c56912f1b4450748938c8a167243dc2cd123d218e0228505169a314c20a485789c6290a13bc1930a9a29aa067c40b04ed01ee03d80ce900f01ec65c477380f62b4a38ac07b10c50c0603d83008da701ec694424380f6090a318c07b1a0916fe03d8d7e8b6b01ec60a45af80f62e3a005c07b0015004e03d801286cb01ec1b2401580f60052210c07b18fd105603d8c7687ab01ec59743d380f62c9a1e8c07b100d0f3e03d8aea878b01ec42b408980f602221d1c54d0c3e2d721cfc6890d0a12fc0dd42b7856e23d415c88dc853b173c14e4367886a00bc21c4351886a10e458b8c82855329742b1429d95d20752143c54d16aa2c8a13ec09703b509de243890484af0d1c19542158ee61cc2106c343086d080627384d109c62712097c0d501ef08e4137407b80f603dc4f882570d8604bc4fa88c10eba0a4c4cd407b841a01ec4ee821513c611dc3738cc90b8a27a44e482011a3d085613b820d042a169c2d885c513d227241008969050a230424b85b4842b01ec4ee8215118211ec373421580f6277410a8d251391085624b8cc300f6277407b89f10ed21b9c4cd8467050227844c9896880f703dc4f8807b04fa1da4143407b853a26cc03d8215139101ee14e89b300f50a761e8829d13c2221468f429d855208344f1846d1616279c1cf829c8553083423082a91182125414e42a9851e252a03dc07b0dcd09f607b89f1079e0f4c26c853c842b3094106407b841a16c42dd89e900f6279a100c2770baa242a07bc21501ee27d4100899b04ee0f4c1ea86c108421b1436489e912d216fc4f6421584fa03dc4fa820d19921b9c4f485bb0daa08544f3427d81ee27d4100899b08c209f43b18cc2842b09dc1e883d506cd04be13b84210d8a1b1c36489e913c225a4072812e81ef0834100870b0cb60f3c1e987370d8608543b682a9129603dc4ee8001074614e207bc94b041a196c39b870b042a1db415480f70d86124c1cf89c90b8a1b9c238827b13c20d444b442a991820aa44ee847b01ee1b0c10686e7199229cc6b686dd13d10d9e2a685cf0b350aa646080f7041a0aa41cf89c90b8a0d9a1cfc27707a20f3c2ed841486cf1b0c24186e68553083432d87370e1608543b686c308c2124414e40f792960aa44a58201112e03dc4ee8019125503de106865b0e6e1c2c10a876d1296279c3618277079e0f4c249887b11ce0af413d8b0f01ee25a44f48351121617544f084711391085610a894a84eb1b0c124c5bb1119085613a836713c2100410a8201000208341cf89e3155612fc01c8735049210721cfc3cf07a614f21b3c6c304ee09ec147896911821b7c4c980e50c62123424786b50b5e09ba13ac9dd12961c5413a89e106ce279c36186df06a229cc36943679296083413a89e10d8609ec4b4835106ce2c3a13ac6c3042a09d41e289e880f709dc2e7807b07a20f3c1cf43c5841a09dc1e883cf0dce2c2c2d385c513ce01ec4e4839f868634243294275842a3324106421588820e7a07bc20d0b521514303820104ea224c1e286eb16e6) (ReplayFast.packedGroup 6 0x369c477846117b208e45c88af1169a13e42008c3b02d20a2c260851f127e0b646264b91847608f46d3805b1722040a575c94b15d609a25ecc48f00b6118413781ab17b22bc427c8401020602cc65b8c3a98a3147c2608c3a989b20645d38aa1088e1cfc2c286e698770a2c46b4bd9820602f45c8c0c30eed2e26477846116f32d3453ecc9b14f92d361458954956305a455841c5866e071259fc6ff19fd06f611c82a504d608840de4b29892a251a578c28b129d1f5601f87d495ab18845224ac78c52307a4f6c22b09f926ae0b482bb1561112e26080b9089504be4cf84f903661b745d38aa110c61a3437b8449025e25ea477c8ef134226ac4a08da703661b742308ac7133e27b44bd82350dee218c432886b0ff21b9c2d38a07092a267420087df0f260d4c2a185a093db23bc6d38ac7133e06cc36e846101ee037407f8a41134e27b42ea81d515d22c2c4d14ac7836603945ed86871092013c0e981911245281e4cb81e50b8232644d149ed88c230944cb49bf8516254247ec94f03ca32646c948ef9b4e06cc36e8461051626fc47e89bf11dd27260618846937f1b7423080e5169e31ca47ec495128e079464c8d2112a523be0d9849911cf016c2ea81da90f713e45d38aa117c62cfc06a80f7127d218e27c81b30dba2c1c39c82d70c6609ac35984fc8fbf13e466b47bf87922b1a342c3b90d09114e06284528f5f0a2c14888fa8f07144c22f47778516211a343c6dd1a751a165f9861b069a00c45ee46778dfe1cb22cbc1b30dba174c2d086b304de03fc5204451940e23bc27c84508b27243c01c890c8b231004432886b0ffa1fe4674452b817a030c42744a1817a030c4214453817a030c4224451880236aa0b8c41301d202c40b88d64889f134c2728a4487b71bec66643d18aaa320a176c0470f06256a023c6c1051e1b143648047171e2e4c465897307a2284c431876305d90f460238b8f0d8a1b244b9828f119603945c986890d0a1b0417682f51a8609b44c686a10d6a08f411d884115ea27f423b83d10642013c3ae8103144a02cc25f82b317690f46362804706ef0a3448a437381ca1224442818900b62b3c08380c715562ca442042ed8d8a011c139c28b1349011e364828f0d822f64146804704e632b445988fd1106141424689bf18760ddc1b983110ec60bb429f83b307f602041908d0906460bbc1e8896b000225dc3948c4c87a304f426c80c705aa212c0d6880286ef123428286450ba61d7c4e48777149a1d4c3568227172e02221b9c6c9073e09ce0238bd90d8209cc0d984a10a0a0dcc072848d1a350dce3608bd9008e09cc250850506e21d8c2954273808e0a345ec86c7051e1b04456890f01ca1414246845715aa1ad4356837705ea34da023c28d17b21b2414786c104e632b445988fd110626fc1e8804706e625d43b086450ba619dc09a86811a622cf419083f9012e1c042a9861305ee0774570844f005a34221b9c6c904e61b045ec8cad051e22cc14688fd137e259402389710b820f444b7847d10f625dc34386851ad6181c1ed848908160dcc3888c5710b2216c31987df104e1fdc2b18c630666060c48f845108a6164c2c88c6703a603ec22d445388a6165c2d28ccf03a5165e2058489110606c42cb845b1a12037c063884a88a706b45a38ccf0b4911462448883169a07740d681b1009e212c05f8d0886e72de4632404787a21b24146827311fa32b45ec86c10b9e011c4ba87610c8a19dc09a8d310c1e2cf2023c6c917b209cc14788b3051a23f443d897707a20dcc4b786c1195a26fc4b2847d07b61714229896b097e011a1b9c2b30f5e0bbc4ae40478b9e153436089bf12ca220c34486850e262ed442c80b30fbe1cd46d9841b0666011c2cd863318a2315a023c35308a20dcc02381028f5f0abc18c44538d9209cc3608bd9195a0a3c459828d11fa26fc4b285c512de0f6c44185cf0a9a1efc43d89770d0a12242058b810d7a342406280bf11b2212c15e81ad1712239c54e43d18d9209cc1cfc28b12bd09ce250887b17b21b0c14786850d8209cc0d9839f05ea09a413580e518a61dcc35986af118e233c46488bd1b9a278c1e888cd0c0e0f6c62b863308a50e7e13981b3094221ec360837101ca2f6c13786a10d6a08ec40b814f15ea0a2c4d089a91092268c4cb899d009e0e7c52089a686e30a3c14588b684e7128443d828d17b20a3c34286c1115a246448880e50516240417a8d4304da09cc13488ff0d661a8435786b5047a0acc4f1814f15ea20ac48b8907121a0f6c23e84bf073e1c4c489885910ba1cd440f8c5b0a3a16543d7403786e2023401b44a190f60a345ec86c7051e1a1436088c5141a243c0d98d7105ea36246de8bc5129609ac4c380dd01c233e435986af102e210c2508b6909fa27b450380290b4e18cc303875507ae315a43dc6c915e22f64145895f0eba21ec19149bf891e0d6c02d85d50cea26fc1c683b1167a142c5c84af197b22bc43ae8dc985ea0c82578caf117b21b046b880e51b92372c0d98bdb04de08ec1458849000a10546a389229b9b169c4498b2295eb0394244888519960cb240bc6a10d6606cc40b8af49b970a3469b4dc995e235c4072828d1b7a34da6d5c0b9196d35c63638c6b8516267a578cbd9051e0a2c552c8b70eba0bd46b888ae900f138c68f47c781ca12244428d351555))) (q (q (ReplayFast.packedGroup 6 0x366a07bc0f7073f0e7c49e427f817e09fa2dac2a50b6a0aaa3a0ca3b16aa24ca39fc4d106911bd623e89068afb0d1c2be463b8e7e1cf437a863a8c8f1fec20d463d85a22a1a2dac15702490906120811b1b46004a18ac6a91ae50c4e2688b2685b300ac1a742b78b42166c0ba8c4e8553200434582a885430cdc57b42579ac200c421d413388fa326a07bc0f712b603dc3c4412f8d722b1a07bc8ef1b4e0c5407b8133128226a412b86dd0366191c4cf846d025e214c3e68a0700b620cc64088dc84af26a437589411b4e0c544d2825711ba0adc60784c510a62174550881f0542092c4cf84f908da00e43e68b6f0a3a326c4ce85ab134e0f5c4cb8cb313450a8636f80e50b6a348c0c44257934a25044448da7062a0a84125899f08da095c64d80d501ba265c02d82d910f6267216cc46d09f2100401c874110121ff461142a18dbe34c2099c0f71b4e0c5409986470c7a0a840628cf701aa23f40d986dd15e213e4373828b0b4e2564375886310d61fe4224844d07fe0d4c3f885a10872154c22742a18a2a2bc427c82a101aa0a2c4a689590e822a3418942a183661b74343826f18d208f442288470542213a099c0f702660b6431ec8fd15e213e414588d70c7a256216cc0f702660b6447ec46d15e121ee69d8d3705910b666d382d91b4e0c5468d8c4d16f10b6602d8b78859328bc37341339b4e0c5436f80e5190616d46988afb0166062402d821502660aee23b8a7c842b2b3c063832c82670a2c4a688d712b212fc15d86eb13862ac207bcda7062a03dc4a081330dba06cc323899f09f211b43738a0700b620cc46e82d9133a0b2406e82149067346c10ac22514822d2a099cda7062a2694099824b042a267a16cc46d08961fec5d38ce317c50b2602d8afb020e2b3c13fc0c7109108562368c9b042a265a12bc46d193631444cb4215911235c460089a282670c5436f85b518de062207bc257026603dc35d821481ef04cc07b8256844b06cc36e85cf15d22c5207bc3151b4e1b7407b8647042a2bc427c846d0516235c0b482250d6a08f411d8239108e24fc1b386f705b22af2112c1b30dba09bc13f826b01ba08940278055108e02242aa89ec844b1b740d9826f01ba11b4520895711fa175458a8ae91b25085618a8da70dba191c0d98af109f20a2c4a688d710f620645514133862a369c12b86dd01ee191c41986dd01ee191c0d9869d0d421a6c27e827f04d608ac044830b00aa0b24520810b044a117410a85fd02660aaa419c1b30dba20cc06284e7181626ec35a84fd04fe09ac11580891243015408548338a2a0a2c4a7894d09f21004373883312a62c2c2e089571242251a419c1b30dba205c54e8633151d191e0d986dd01ca16d45ed8afb18d20cb212bc2570d721aec34f86990d420c5467c8cff1b662d342d5854501ca16d422c826f06a613dc0d1828b0b16253446b883308ee191a67cc2570d761a646d383151a62145467c86b919fd34c664180bd1a6134ee02d8d6884af095c69d846d19f135a62ee87951ad134ee69d86df15e1114602d8d3684af34ec36f824b1b4e0c5412b845100b633fc69bc3430bb60e2a228c6df1a6d095e12b8d3b0dbe092c6d383150a2a11446d0805b0bb60e2c03083471ad61dda6d0c51516f1095e69d86a7062a302c12b86df1b6533e61458daa84af34ec36f824b1b4e0c5467c805b1a360a2c43f89530bb60e2c030825699f30c5469d86a718161b7c67c4c0b818a302a69dcda11a760a2c4aa894f0b5626b266bc5dd19ad35a65968af29a77369c69d805b1b42039457d8d69051625544a68dcd8b5622326d9c28b12aa14546004dab980225526d0cda701ee0c5469d8c6f049633fc6b8c05b0bb601841c5834715e635ae06e810898df0c546374d6981ca102c5678af49a770c540c485b51a6f28e45bc4d3181ca320c2da8afb01860cb207bc0410086020c042894b01ee0c2a68dc0dd017a041a67fc28b12a533e663d8b7899d3153c2ff4aa388c62a8a621cc4316dd31960628c6499af0fcc1c645b581ca16d2667c0dd1589215e2688856999b077c0c04cb38686175c1c24c9988da24ba4e1c9c31769320e072810499030adc6074c658d76139c16889bd0e65318e35e8da098af1ad45558bd4862b0c544ad83150f11314e05e884094a702e4659445192a611444fd409d813a294a4dfcd69002d26ae0d781d2862b0c54477c9bf1341191e40f8aa28c7b1bac4d5431398620c4c01c4315862a23bc4d28da708c218f432384610832126402d86e7199216ac4d389a3034e248a323c99d092a191a628c05b0dce169c2d589a300c22e2464088488c7b23bc31e89a49713013c0618102862b0c545c4849514f92e4664d894694fb0a2c4a6431591de2d3418a8da708c229f4247805b18a6314406e8b9098a72bc461d828b12b20aec01c4c519b4e016c6408da700b61184081805b18a529f62308a7c82e308f40b84315862a03746d38b8900b623bc2308c4d969a2e4637385a70b560a2c4a9881b80c2353c423431597222e2424788ef08c2315c5788b4d189a0c54578840109f22d3414586990d4a235c260851f10361ff420d86e719920ccc2d385ab12a62f9c2b94c4d989a05a461d4c4d880213e46268c5098af23bc5a68da71712016c2308103017a314e0618b4f0eee01841458bd99802254a5c8cb89091e) (ReplayFast.packedGroup 6 0x15744f0411d80b60b3c3fa89e109aa04745968840823b02f408e81448dc31ae42e3891500b6169c45186fb0c2a153c5c28575031a34ec13980bd059e2acc0858103091e037405480ab0dc21ada019c05b068e030c0ca8033095a352469c838f091e092a526c60f0c3a002a10fc6eb197e087c429492b8602307a132c6990d4a228c132892b0dbe35e424c8c1b0ed6183c19082f1084206845264d798d4e1a6435288a3173235e402a810101fe10845758ae706420c6413488410ece072c1b280e70aea381e30f82d49af32cb40ed884104ce2d42132c3c504c924ae34c86a50dc212244958da51af215e2702c7670e592df600e833c83b3016c2ea81d88afb15345be421580b6122436f80e5110a2bec10a8106895b176c2be4159895a0562701c047046a1bdc2984d6f832a35ba700c5d3009a2de26ffc41301be116a6feca09142628944aa88f1061b0c3415e88651492303a558c01f1561303634c8c0c9bf71ad465549e7868a0cfc4f34df9950e176c2288b99031a0cb2539cdf7192e29ca6fbc959056a235a6fac0470d8e253a0cdc19b02ea13f252cca59124537ce1d380150016004c195832f086920de37b88369be31d3c57bc2230bfd296630c8af688df207423747f394b21c3a3e9c7d30fe537be1f9868091b7153432989051732063446d4ded89f2113268ac6d91a290536170829b029a1cf26f5c6b908c211e469888c28cef0b0c33b480789a2201a3f3c71709861f9a6f4c6e71bcf011c4584de58b7615a26f1c823154229846728b6f088a1b9a09bc941005a30844808de3026d086e16f829904361cea6f1c0bf1bc62122449c6d51125378e0c589229b47064c49140a18142028c6d14d7594c22a841228ce516062dbc0d1835305ae13dc6ba4b4b8bb22d2a661c1b1198537863628c0096ab2d544808295116d2d561498b549bbf020c073832a9bbb11ec5874ddb8c3a1a0a0f9c1f305592a8e30b8aa29bb31abc3ab447f88fe251a3b7c23d0edd04c60c989ec80bf017c098447f8c0e11fa6d0c3491b4130f60d98c3c97e306340ea4a6d97e229b4308893699bf104428584589793337c4ac4ac187e62f22119c233046a257250ecac114ce184450e4dd780b20e2268ac2ff04d532ae1d3801319c5324e68a8cab0f7d2ae62568ab88bfb17f46494dd596ce1bac4f74da38e0e368a015c3bd005532f665e85749ba701ec4204dd18b822fa26e7c95506b6253a54bc00d000a2132164ca7d0d860b22237c46f152d27a61b38435067e27a26d9c6eb0e3534c635686fb0dfa34c26d5c6fb0625368630e85729b271c2435b478f86761e3c4084d8d834609126b4cd69087135ce06481489ad7088421b4d69886a0d9c060832a9ac3153c6c64c7184420d3c1dd8208950f0d0c2ed8afd150e31c26a1c5dd165926ce06389b297bb15342e58bdd0ae60f4469dc031065534c61a48434843f2a8410f4c77818e31da68dc0c10192213238ac7150e65340602d804f1ac133e62db85ab13a1339e50680e5119d338e005801517052c563618b1499bf1ae44a94c819902247258ec5cf163932062d385b10b7632025b4c47116d1294e0238a52965f1af45974c738dba31ca547c6dd151d112e231844a8d53118c3544b1f8db22c7a33ac5d50ce904be0c7812e8c171b7c6a145918d7a182a235c46b0b21335e24a8d3a996b0af465a43518d760d425b4c6d11935294e2318a52965f1b745974af588162bd2547c5cf18e51f7e36f8ce684830b1412046a98d9a1f7a026c6a916d100ce02680328ceb123c33a43738dbe0dca3f4c7e903c9039e11e80e694670b4454747bf8da228ca01ec03d0f7d331624a8cc4998f016466b4c87890e340240bc6a9102d09de2e582769217173c48543a38b960e8a305c5510c152c9e36f8b26951b145c546431389b20c4a4f6c6b913d90f4636e83d085b3070463e4221877a0b620bdc22102f530ae2d38a2f18562c8a640c95312aa2c762a68b1c98df171c45647f58d721fd2628c04101d602225d8c6df1761313e3158617148931363118b3e9737189c51d499b8026002c4cd4aa78c5a2cf2120c11b04820512267cb67154e2e6a120c4cf09be09043838012962b0a4c1644ac98d021a0c30881a0946b177451881af03a9039e0738117016128c62ee87450111239e36d8a34859328c45f087af05160b240d98ac911ce251a564c1b305162b2458a80e517b61a1c6348846962b0d8c14581e51b2e302c4a94ac986c62c5424681e51b2e165c5918d2485930a2c3d78be1162a31344a3849700b631b402d8b15092e0a2c43f8af10496119c6b88ac9059131361458bed12a9272605e89c89847119c5874c0b8b823492564c5dd159128ce200846514652fb623c8c9a97c30a2c4584bbd8802119c20e4b798dba2f825aac291115900ae015834c962b1cdc1888b149697187c3414b27882603a422c47f589d21fd258ac29301ee2af44584af78c5a290a3fac6270e651e363c687f4958f18a466f4abd851603dc09b4329865214c2558c7d300911a165fd868517e52a8e2a78574951f13a43168732951b12044da88c2950f031c3ff49ed8a9e2ef24e1c6bb081a331a4ddc4d1168123f66438cd290f723f44af439f873e21ec47ec27b128121ee140839e90c716ac5f640f790c6250414080f690c709ec07b48338322062c42547f18326)) (q (ReplayFast.packedGroup 6 0x2d344d28a6511461084401893480c3299408e89fd018e02fc42081ab144a00cc5098b4d134a1e7451386eb00c203e45738bc501f630340e98b2d15f20ccc0c185a7143615a4414871a829729944aa827b12e604744fe828d122a0dcc50480f9008e042c02d89d319162fa208eca25126a25545a688a3003101860198a1312aa0474512824100c227f208ec03314262d344d28769023901861578b4d12aa000415e82b3126a23c4030898c823b2d343cf89a481f325545a680331426299424989fd114603e43de8a2481f300cc5098b4d134a035e57f8934819b0b0c191406194ca2d344d28c1f023a0522019c9551502255452380cd02e2288c4aa804705160a3448a8033144a00044fe837304962824236806108a22e12030c46d02e22aca019c955051a245463689d300b6323450480f90d321a9c36c8a2709f2018406a826701ba00cc4fe8cc510822d1c49a406192aa0a3448a8c6d13a6323450480f90db2289c27c846d0496016c0b8824f01e6033425a804702060424059843113fa00cc5de8caf0e6a0c9c40e87db0a3a052c373879b07ae169c51780d71aae018404d884081f3255414589a5051a245463689d3191a016c06681710a2e29dc513878505ea30543ae842d0e9e129c167835d010e038410b8599020610c407c4a7792aa0a3448a8c6d13a63234504846d049605c451184f9184e035401989fd08a229da019c46d02e2288c4aa804717c620243fe844b0dce23c40198a2e984f255414589a5051a24546468a0909f211b402d81711446033425a80471656263437b8103021202cc21889fd177a1fec39a8aa1103a1ce4613851c991b016c6294c6d92aa05c45118ba5808e251623e8c24885b1b6437c82f50eba1d42151c42d0866042a08cc3a50b6a1acc2ff811906c20a8c0438ba4832f065c2bd42a585d208e415248cb859a367a08ec07b11460472139c4bf16090336066827308c2120423688cb1412255413d8c8312e509ce0b88273145e25124f0c2d115211b8e02d848f021509ce066817114462554023827313fa0a3c46589e106861b8a5e9c19319712be60c68af888a312542284ac7859a2dda3dec019126909ce49a895506ee255423b8047169e064c4aa81711446011c3de88cb18f2274c6458d24819b05c45118bd3126a31b42d385c7145e322c48a819304e631e4066427382e2288c63685c7122a24d4517819317a627f44aa82730622169c45182cb158e00645124c6d97a627f423b894498a7123c6364c1f817a030c6e94bd392aa05c4511804711461ef446580bf018e2104146827b122a25cc1b98a0908da2acc0c68ac1170b322c3734ac1892a2a1a559ca2314ef2c2c50d417192aa0ddc4aa8a4702e2299646587bd851e2552132c3f3010217743408d3f158105c65a689a502e2156428b88a304ca2acc16b82f50842289c02a87bd13a617743a287c3124a350c1318be502120c8c24787671bf91ef64aa80470f7a169c69347bd84ca23c44aa8b4d134a2acc174898d056208d4451842100aa05c453b81dd165a076c1318103016600b412688410f7a02fc5328bd313f92ace55988a3169a26942b08a2702e2156402d85dd03ba2cb4571831906420abc3b38a2517ca24940448b85042e1b7c24a8d3914112f960fe8029033d2e16451863101122104070802d02052ace0b889d30b8211f44a2c955054f011c373426592aa011c13285a70bba349c4e94265969a269445182a7165a076c132842104c61f645c48c5284cb2d3413289a4854f2d344d288a300aa1084132cbe5063105c65a689a512aa228c50d8945122a17645c289730cee05c414788cb054e016c0278055108208f406e80bd020a099421083d2854f19dc0ee8195191a21020b8cb4d134a286c1538945122a17645c289730cee2acc512895502e22634174828f1196182c5048c1f03ba0654420856106ca289c69cc03913f9307e11c804f00aa210458f80dd144e2bac01c812113f905c64aa8a8111e22d344d28a1b156628942ec8b8512e6304442f8a850cee228c60f8171009e01544208421047a0374134826d039636941328379817e04120b8cb4d134a286c2ec8b8512e62acc51288f112aa304442f8a85183e062428b829718361d845138853154219dc37881a703ba0b540c1819506f230cc4208a09016605c260fc67712aa016c6a781dd1082060c06e8d7d1865306e60d805b034e0b541914c1b8bb20c8c16a861f10762d2c0c983b114be0fe25c2c27b12a92ace4aa88a304f60a341478973122a232c2ec86570cee21043fac04f1a9919de0d58bf08caf1d9c30d85d90cf61ae406e8ae50ac20c840d0865708420e743ec8ac1017e32f2153cb4d134a25541538a250c361d9c35c87f50cee23c4158898c854f0abc5a689a512aa228c15e82b311e224d44c6807b15660476032806b00da0f3c420811d054d2ace451861f00f6255410781971082046c0a080c1003227f23fac61b0ece1ae46bb82cf0fea1cb2548c6bb15212a0614788ca8ddf1d6458944b98dde12e438749e193a6322c69347f58dfa1bec4f0446f8e6a11ba384c5a715fa29d2370c0dd047a1f6458f455d85362a043884241944a0abc15e82b3126a23c44c684db00f6157442080c1048115760358d72823b1c2438389e08067196c2d385c7122a145c01986b90dc209cc08e86ab0dfa) (ReplayFast.packedGroup 6 0x146b4494b800a2a1a49ac005146121c60028870922b001451a490b800a35c2478c00519ad239e0028d08866b001419a45bf800a16fa46dc00518e922a60028ca08b5f00142d748a7800a2e0a195c00506550cc60028330874300141d048a5800a2bca451c00514790cbe002832e873300141cc489f800a25f200cc005003110860028420882b001420a43d5800a0f521e9c00507a50f3e00283ce8fff00143ff43c5800a0f12044c0050111227613d8956912f0a3c466489598ae1fce0728d348f07011c4ab4273835a09ca086c95f11b204344ba4691890e115207cc005052621341888399074228f439b86c301ee03e435d851709260c4c6f9468d8dbe2f54072848d0f0516f62ee83f31bad15fe21683a703660902022c4bf0b7a0cdc30380450d1a1a443f941198afe0462132c57f04c9195e2bf86568e1315fc384403391b600ca449ccc30065066e0cd80328afb15f401941d983b200ca447ce010065222e4498032911330f40194883972a00ca43fc57f159121de473803290e32f74019484196f200ca41ccd97006520a658e80328d0b1a1401945978b2e00ca40bca07006506f62bf81bc844b089401942b7856e00ca3fecc8700651a1e343803287b70f6c01947bd8afe2e3a3cfca9d00651e6640b8032809b013401947859a8200ca13bc27700651dd62bf8b928ee715fc44b46dd9b7a00ca36dcb2f00651b564f180328d83242c01943d187a200ca33ac6750065196663980328ca728fc019464f951e00ca27ec4fd00650a1e143803287470e8c019429d853a00ca326c773006517a62bf85e88c972ffc019414f829e00ca322cae900650cd619a80328c7f2e8c01945ef8eea00ca2f6cd130065178e68380328bc3343401945df9a1600ca2eacbf30065174e62380328ba32d2401945af8b5e00ca2e7cb590065173661a80328b97311401945a58cb200ca2b5c56b006516862bf8a748aef15dc019459f8ca600ca2cecbad0065166e5d780328b332c3401941b9837200ca0d8c1b1006506b60d68032836f06dc019435b86b600ca2cac595006515be32780328ad3192c01945558c7e00ca2a9c64d006515362aa8032836706cc01945118daa00ca218c6db00650f162bf83c4885b174c01944038b9e00ca1dbc5d500650eae2bf85e0874f1b7401943778b9a00ca1b9c5d100650d662bf835886c315fc2cc41bf8afe06fa154c5a5006509ce2cf80328497167401942418b4200ca0ddc59b006506862bf8510831315fc51741738c8a00ca0b8c57f06c1052e2a9803282771534019411d8afe092a06bc57f034102762bf85de810b15fc0c44083948200ca03ec5cb006501862bf85e2808b0cdc23a84bf03760aa420d4043898a1e62002c00504f621fa020c60f0cf100fe1db83fa806b169c199834f0ac617542a28032801f11b46644005800a21fa006c6a30d321d9c56f4005980e0014120800d0d821b9a006c883000a1b740198043007e169c2dc81db10ed0016441800f000a00340a5811d00fa052c43f804701ae220c0228043001e0014020800d006a0abc158881510720184422826f0d661a8435780830ed21d9c42888a508ee33244518b4f0b41020e519872f119613541d3406189ce2a4c4528061008a010c020826f04d21acc3578b3701062a42030c045001e0014020800d08c22ab467b8994806b052c06b8883006a21fc021800f008209bc13486b30d5e01843b38317114a021435d8045008600fc0208103021210c42308733010733242f685a511450186020804304de1abc43f86bb007e003c002828f10e20a3443b8103021210c4397872b059a076c0e9856f033d00d64418043001e0014020800d108a09bc35a803508c225a4233889c806b21fc007808511060104021814b00fa09a413786b50d5e1a8406b82d7001e0034002884510fe296c01f8041059e040c08480b3006a1da409d40358dee08d4023888b112a00d40078005001a2144030889d080213e4583886d10ca21ac54287a50ffa1e4c3fc824d16da0a6c2018ad9075605cc5f1801f0bde0272030c73701060114020845f0a26128c397876700c222920a5c00f001a00140a5411d90620bd44a540d780fa229c08e888910fe035c4418043008205c4359826905ae0bd445482b3008e22740228043007e003c0028041001a301c081810904e6227c55f8493111e211469285a70b6e16844514273801e00140068039061a114c41c4241807e0104230810882e3357c44140d7914e003c002800d01ae052e3bb884881af003c006800501ae211403e887f0566011c4418045008601040a5887104de09a435a8c5705ae0bd422f848d115213dc4288c31166209ca0a5c28f10fd035e43f8883008a003c4428085851e2a5a03ec883010601f40428a8b001e001400680d705d2212408ec00f000a00343bb40f9962a211206bc94b110501860078005001a122424788450952223a019c03314262d344d280d700c2288c0198a13169a26943b5811d01f22e341fa895511460c842108a46823b25541bb8033142604744fe84cb00c2288c4aa80f9148e2d344d28033142629943b5832111461584179837308420d7c5bd4061823a27f407c8033142629945a689a512aa196c13d828d12e624541b9824b029602fc063884102e20c84573806101f614cc1518b2d15f20e1c2ef41718356))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1fac146828f04f60a2c48488bf12ce2664013807513d5009e5b3886514921d9c2ec876b13de1fd433b80050cda033418c82e905e626040138c1111c903362ec87f50cee19b411e80dd0ed600143b389ef16ce219452482af062e32fc3888c0f04da12fc30088e50d321a9c2b984531bbe009a03cc0770a8a27942a5868b008e0a34147827b0516242445f8967133203344f78dd510ca21a452487eb00ea27ac2ec87f50cee0c8c33682af0e221804341832105d20bcc21083f5004e306a03ac07900ea0f341e485b1099e163401d82310f4e1ed2066c28b133209ec4b3828f117e0a3448480770a8a27942a5868b0a860e4c1c8807907960f341e483c7008e1c2c06689eb0b6231845b388690fd6163401d87a9101e1832066cb1b0bb2195c30d818d12fa344203bc3cb079a011c03b89e50b561f9c41788670f3a27ac13d828b12ce26642b089f31baa1ce43b380cc8f3b011c03b89e50b561f9c494882f10ce0f2c1e683c9078e203413d828b0c0e259c4cc89ef136e0b344c08c1513e61bdc5b7407780ee0a2c4cc407780ee163e146890880ef163c4f580470b621f9c14788bf105e219c1e580770bb6271c44880050f3a27cc6ea8b6f0ed2033606686f71301224623e8cc88f3b1e7431d4077808e163c4f580770c7709ec4b340778b621f9c4178867135e0e4403b807511220f2c33b87f50cda037411e8b5313e637545b7863b0dee0b5c4c082c30631163e1e683c9008e0a3448485d9051e09ec14588bf12ce26642b0867713e61fd433686571baa21a43f587e70b1e16dc0d18c29138d1f9e1e483cd0b0d181630287e690a3011c55e47ff868612543ff46e18022002406546558d3233d228ac0a111522a8a07bc2bf064500160028911051a2542013c0dd017a1f64370808915d60bc407b400590a2195449880270e1623bc4788a110326145400281d303aa01542ec84210eda0c82002c02710a2195449888ef11e228440c98311147e06cc4a8801913f2001450d89cf0b6e268228ac65510a223bc49888f11422064c1888a3f004e14542b08a1512a200644fc8005184a273a478c8510caa291c51f85150dcd231e512808290a325bc13d89508cab231c14789508a2b2544230851513f20a3c13d88c712de26d450d8a39023a016c4bf893116ca23c442880c7068a26cc4908655070d26d623089b5145e28e24dac1b3074e03945ed8afb18d2214228ac41904f626d428a896e94b7025404b8209177e075a523c5a70b56170451389ce948310c41ad8cdc8f5b08d415986f10292050425a87ac947f011c4a84a3d845206fa51ac5dd18f128ce5df82088fcb08f43f243df874e3622024c3a900921f4c1ef4a318bb62ee2517c3b7144f016c32948899112020c02d81e48f8706cc3e18421111d28661dc83b3071d252e1a186bd00b6252c228818d032a0474452840b142f02fc21d488b80fa04ec4454a138a2205cc3a74a0582761ada4fac2b3149d27a61ad8dfe93cf05cc3a64027804e25422ccc4870b31009e013893086271aec18989e893c31d542d749a194721b9a4c4c6151b0d25ce21687670c2223b62aa867a884b015408443838d6a1a9c212842902160154152c42107a5082e24a897283b32f142108b2d0126025c3aa41318ece305a013c28b1342285c4f386bb059a289c146891102620c4c50981d90d561ab437e86ff13ea18b4105843d086a009c05f8101092a0e645a38b2d031606b42bd809c84170ef41058a6304460c620ecc9a1051a24440988313059a1aec397873316ee286431689f5081a07640c8818b10a229ec05f84951acd07661468911008e330420686bb059a1ccc316860116ee289c50a89b713121bdc0ec8651086a02fc06382a510a107665088333070606cc0ec81d3009e0d3a1c1c5bb143615145028de30ac50a960d581d303aa0e0c04e81e78a9a0e9c11d86b68263268416686bb0df6232c50c813103da0a9466041318c321bec4f088ed0d760b3439983a5144e0a344888989046a0ac413d828f12de231c0f3831908420bcc02a812716ca0a8c0988a2f041e07740e980630366098c4288acf013928be0c18191049a2144059823d199d286e10a80851109079e5138a150c320a3c463827b12de1ee455081e71052361c50d8a391991079e3dc8aa114c2289c50a828f118e09ec4b78047142230ac37381e7143615146728a050886380a0f3c619059a1aec1d381e70322062c428840f047a0f6a0f3c1b308c2081c0ec81d303ce28e402a804f18ae16fa513c2cd0d761d9c3118a931b561cb2019c495006528260b9878493cf279c14589a093cf282450b89e706452896447805508411e8621083208a2b145464687a094130a344888a0914270a3c4634a09942e0a2c4d08b7f14262822511c0e104d1286e3058c8d01ca262404286f7166a2dbc16b84f70f8a360c1344a1393f2332428a87a104f632344b74a099412330411d823d0366214402781d3032224c2504c9a1008e09ec4b785af074e06cc02a826f0ca6039420183b7140a28446e889ce940f06cc0ec49fd81c202224f3c2cd1261278e158824c8b9706dc2e58bf504d516d615e8c0e80f700440f4807b0b69274e24a8060934b138c2688bee932b0a3c4ab4005800a2b0232bc0050cad00ce0028032931b00144f3497d800a34ea4b9c0051bf125a60028ce292ab) (ReplayFast.packedGroup 6 0x1b4e4b288bd120e0a963aa82878d461abc15241f184c60c820ccc6ab0d72189c5ef80c1059a083a060c0c11b721ebc060c0610e32030409bcb1514f903063558b1b00c21bf437d86b91486189c5e6857d133a03044cb40f988f23322060c4791992269a030c7190dfa1bec35586b90692030409b857b0c4e004c00a800b01f2290c0308b40826f030409b88fb00c234aa09bc19909c61ae437d86fd069207c4356843d018204dc0308287073202fc148c29511610a1e37d86fd0692030409b8061025e247209bc6b90332138c37d86fd06921ab421e8291026d066635c86fb0dfa0d240f880c10e32004c00a819883e31bf437d86ad005a002c271843c833303e44248061148903265218013002a002c07c40c18d721bec37e83490d562f4c06080c90bb6249a064c6fb0dfa0d24355880f1a21030637d86fd06921be435186ad0d561ae40648d110af22e6431387210c361c7c0f88013087a0cb45a0828703320302100c12b0195032637d86fd06921ab435586b908061764064857b0c4e1c7c0098015001610f40cc8b410183032c09580c08193176420186fb0dfa1c640ca818d039a0324079819909c62f0c009820101f2215a064c7190df6032423a89a501de201a064c6fb0dfa0d2435186ad0d5e1ae421e80c9108e22c404f826f1ad903261b885a7051e018420186fb0dfa0d2435580c9113606540c681cd040301842ec8403018204ac37d86fd06921a8c35686af0d72080421e81990196027c13d826f1165080637d8475112226920ccc6fb0dfa0d2438c86ad0d7234c421e8491091202fc4df884281931c6437e86fb0d7215643138a670e3e288431b8d31092212245908a6a80c30184060c6fb0dfa0d24060883b0b4e1ae41008d3108c20a9a060c6b90df61bf41a486ab17a6235435c86fb0dfa0d243568201087a1aac5e980c1173615ea060c0c10192063440a40618df61bf41a4883b00c204ac0cc86fb0dfa0d2441d85a700e9066635c84750332124469841998df61bf41a486ad0d561ae423a83c9087a1b4c370862711361cc401682cd0331018637d86fd06921ab435c8061087610f42718013002a002c3e585db092a2a62030c6ab0df61bf41a487410256214444d8419005a20dc06588bf01e60634030837718a920de05f8837051e22f245fc6ab0df61bf41a487410256214444d802d0832032c3e580f306ee176c03048518df61bf41a486ad0d72189c38f8013002a002c698843d0f96125406547418df61bf42ac820110a2189c39086290e81214635c86fb0dfa0d243568201087a1aac44d802d106e238c06087cb025e249a41bc3770bb6106468c8060901f1bf437d86270e4718a451d40618df61bf41a486ab00c20e4c30d889b101e0c8c37d86fd06921a8c35686af0d720b343918d31087a03f4016819902ea09bc63e480f8df61bf41a4880f1075018637d86fd069220ec030880f900e371c40740618df61bf41a4883b00c21ab441b84950e46241241dc6fd0df61aac35c8d110af2189c314801513e120de37d86fd101e138c1468b70901f1bf437d86b9101e189c30d88731442274c698480f8b4e1ae4398876700c212c46988461092a37a2258c28d121912be25784b10d6d2036142895e8fcf1d1453781dc8f6b062437347a987e200123d3c48f0a0e02243ea83f107191e7623e8d208bc30fbc1e384ff06b617844c683848957128c25584348edb102c47e476b86ee04ec5ae476986b61a423b2c31307221844395476389ba1cc23afc3ef0d05009e01389488eb70e4423a872e8eb3125c29a47118d96326a2d4c5a91bc51576378855c84371bdc10d414d8dee0532366c311003119b61cd8da08c7712544a54313878e0c4a306c6cd1bd9163e2ee8c288a97123c4f445438d9e20da1c8c3c707210a5e14b8a728a83176441d453f892a26ca1c9c7670725145e28b876c8933145c24c449b8a2e126a278c51709e113b628b84ec89d7145c27543f98a2e0fe21fec51707f90fde28b83f68a27145c289435d8a2e0d72277c51709dd001629f80048a7314e4002453d8a7a001229dc53b000914de29b80048a6b150400244ff89fe0012266c4cd0009132e2658004890b1214002448d891a0012245c48b0009125e24b80048a6714cc002452d8a5a0012297c52f00090fd61fa80048a5314d400243f187e200121f7c3ef0009149e29480048a0f141c00245098a120012281c5030009140628080048a0b141400243e987d2001226bc4d70009137e26f800489bb137400243e587ca0012270c75f0009136e26d800489b3138400244cf8a4e0012249c76b00091246249800488eb136400244538eca00121e6c75b00090f2e3b1800487931da400243c7892200121c9c7590eca2142013c0270b1d033635c86270b9d00ce1db8032804f009c31d407785863662013c02700ee271c1db8a2701990e4635686fb0dfa0c4a120c43106b60902066c28f117d01de03b85c5051a242401380470dce0a3c13d846108e222fc4b389df036622545d840798d7a064c2be4077851a24244f58027051e09ec14588bf12ce231c4cc407588fa0a9a013c02713e609ec145896713320bd4190828d12120a2c4cc828f117e009c4f9827b12ce15844f585b10ec600143e689df191a286c4e389db08ea3322013c0770a8a27942a5868b0a86011c03c8b6710d2)) (q (ReplayFast.packedGroup 6 0x9ce364824f0dce33242d385b70b56255c5f389470b1e1d9c33d805b165a28f2038c285050609ec140846d0d9201c420c88b111f625041de895904e6251c3738dd10b8a254c5e4895700c21d9c342427384f60a0c47d86c908da0a04142807111620ef44ac894104e61bdc49f807712ae32043734273850609ec47d83b7050a22c402d83630d9211b41408071077a25644a08943080213e439b8b071a7a219443587fb10321fe43738be30d52035412a8353064e1e4c3eb83a9096a12dc25e84c10efe235c2f38547059e254c5e48b5f020601844f2845d04e627221dec40109f21bac61884bf1a7a21ac23587fb10321fe44a3841b0a3a1aa402d83b719610ea6200846b0f9e0a5e20e841b0a3a156c1d48b7c80e301c4142828304f61b244a688b111f61af44a98dd1128e0a5c05f815480e31b2413d8283050a11b44a688b111f601c414b89470dce37442d3895302762e6442381ad031a167214bc05b092a042c0638847035a2d1c48e4071850209ec4a0828311f60a1445886c9017e01c44ac829702aa251a14bc46d0dce0a5c6e885c512a6279c4ab429789c6134408b801312e6255a0aac05b092a042a08bc46d184901c613d8285116202fc1408941050623ec36484f908da110439b824f0e161bac618886510d6292440f86e713d201c408b88d7052e131449f870f123a180418c8079079e254c4908dd11651045e05f840f022e1c3c25a8439087a05140a48495023608844a3893f0b8a354431f8956822f169c300870d0a3a0f5c3308957063219f41158555089e051408d8117061d01c605f840f0022001c6078b73197e235c30084b512aa10f40a28149092a055411083bd0fb201e403849e9855e303c625403392a6253445888fb006601844a389e50b8a255a4f3c76711f9279630d8732811f023c28e49e189260c824efc3931899276e1e483229027124c191477d8efa204a4e9c4930cf50f7e0d983de939f187c3c24093812a024c1c449c780c6083a3acc3ef0eb126fe02d89d8936b176c57e49b38dbe108464885be91cb124c47249af88ee332232ec3d70cba33821c7c5dd07de0e3a2efc42d0366177a4d0c0dd017a1f640738088933328b4366893a9303030c05e883092df1aec23a872a92cf0a344a642258c9e037411249518e9e0fd420a48919122230a33cc573076219e2494c5b71251252e280883a9293133426e8872926f141c00249318a760ecc00249299a4e141248fc4710e21244636f8d74921311b44fb48fd80c22fea478c6c71ba10e361f7838c91df0fd400248e587ea1e8246ac3f50cfd232e2ee875e917f1b5c28287508e871a0c3a1867c8ec70e9c3b1489188e627da3d3c4cd09ba03222cdc49701ca166c1ad845703721e9a42bc0e50212225402b84210f89214635e8d6115a51a4620684cb12091786205843106b61a441b985e080831554020483b8a22279a3b4c43108161da241bc6bb0df21d7439788cb04211c660f58619040d03e630c8aa68183135c2658b3c80c303e403080c10e32368c480471981f22d12302cb151299018638c80c100c218140e087ae8c0b2c5448681931259009e01386049043009c66842e7804e0b9a0b5c02702d5203e0138a4a864b009c19247ed804e2c223cfc02717411e060138ab4872b009c1ca477d804e1df23bfc02710411c7e01387ec8b9f009c3c044f5804e13d20ccc0270efd03e637e86fb01f220dc428880f0e3e066438c85cf0d9603e4030894d0b7222322e7c0f900c2203c38c86b91076173c3cf8851851a03e241dc0f90dfa1bec41bc28d14891e7e4a689470d861d062e48d248e3f03e4166828d12391bfe3e282f30d19189e16b82dd04d624f2143c3e90a6903e607c8627050e0b3447c428781f2189c40786ab0d720a1c1a08d90850f1c7437f82cd050e247237fc80f0d5617645f58d10850f0b340308719050e295c37f85c5126d1bfe3618d251b7d0a1e0608195031a0e6440780610d461abc35586ff13aa27fc23c828f0e3e2334688828700aa0ef41d880988e4720e40d98bdb03c91bfe38c86c3059e0abc060818300c21be437e86fb0dfe1ba435186ad0d5e1c8c11a8aef13091c8e39182d708420bcc178812708ba1d043b1c1b30f3d1d066648b0308c221b4542824d016602c449080e913151c8e36188410ede09b42d880dd0da7262c37340f980c2203c06086fd0df61aac35c8873002600540058b7112fa15cc6c884030bb21f2c07c8bee8c4f189c060819300c224b440781990e321b0c23b86d3169e203c38c86c30d5634441dc83410e62251c3b38c2512ad1b4e407819908ee1c6436186af0d560a3c373827b0b4e34441de83b906820ec439886d3072617142db88cd13c225d2390ccc9126d1c7e20181cd04de03743904627901e066403086ab0d7223ec486804708ee189c39883b9169e15ca313c80f033201844868477008e1ae41c9891719921b9c2e785758b8a241a152c42104d906661e4876281830184060894d0dfa1bec52286b90d562d042bd8341128e15d42d387190d863492060c6fd0df61aac35c80c100260054005832b0e4615ea060c19901821ae43558bdf0c4e15ec1d883b9051a0a3c13d83410da61c7c2ba80610e320a9454c8b1b0afa1c8666488cc833309ec0cc891e854b169c36182a51a4a243238fc06108f237ac48682a512d5) (ReplayFast.packedGroup 6 0xf641ed81cf01f607742d38be905a606bc0e780e1011202c41ec80fb01ba03541ed81ab0346002406980c7089d034e220811d0656228c1d083990f9616f41c38bef12160fc441a846d01a5113e05882d3035e0f640e780fb01c207742d3808901ba00241ed8441023a06ac22689cb108a00bc1c383f108da2bb2226c6c51621073e1ed80090d8a02c416981af07b206ac0cd81091a6a016c02a81cf08420f4c22687cb017e272c6d2846718022742226c3db082f2da400443db87b602c416981af07b206ac0cd800907be042410b80dd01ca022408e89cd108631e4063802f0b4e27dc1c383f108ee2bb21efc05b00aa26cc4e643db80121b1405882d3035e0f640d5819b0b6e0f7c0848d3500aa26cc42180bf07b50f7e00485b70d8a02c416981af07b206ac06e80e51086031c1edcd2513ed0f66490838393fa0412169c19b1762074c027805508420f4c13486a501ba038404482d3108606040f1892e85a700240cd8bb103aa169c0e9805b009e015458f842107a61a9413480dd01c202243b98be90f9606040f189268163118400486c501620b4c18c42fd817a005e664801685a70b4c21040b1801211840588c8918f102c60cd83170f8a002423080b1083212644f0810119922752080c0090d8a0f6469240b180121b1423080b101fe157a058c38303360c5c3e28009020202c424c812193c20f241ed40b183362d4c18b8ae70f8a002405880c7017e0f7a058c491062e09a40cd826d0d4e1a645a98ae715ca1f1400486c508c2040c3ec804f07be02c43b387b48163022409089a105aa02c421e834f18e20e740fb40b1934202240588c13073a28ca080c317033609b4353869916a62b9c57283830f8a002439383db13c219cc24c81dd009e0154080808905fa0d3c21e80b107bf210c3e5891f106102c64d080b1024613c21c1c317033600241c181d50cee07743fa81af00aa03fc080808907a61a9434c86a71b4a366c2bc87270656377c1ed81211c0d0f76251835c8707169c1c1800887b711845a98517092233244ff419b8012066c0e981dd04c2169c084838388c22bb212fc6f11809089601788da833708f411d804f108e011c02a842100b61f2c004819b026627820cdc23d0476013c00b823d00b608ec02787cb001216cc42380470336210c44a8d270919066e2d9823d0476211c0238be8801328bc0d9800903a6167402780550b5e108411e823b0dba211c41a88a30f960e841cc80e5008e37445354009801201540e8804d0b5d0026227807f0102194c2d382250306231c1ef81b3074e28bc079825f10822ec413782d705ea037417684510012062c2a6819b0c6611741ce83a50be217ec1af841707060f6c230810b018a01cc3aa83d707ba24cc2268ce708e2275a226c6070cc620f441f8aa1104a29242b28ba90d161cec4c843db85da2d3c329438390820e9c35d83db070636543994417945e105c0f386bf089a31ec235872913b511ae2308c7b079214ea228c1b304be2ec442082f505da0e9c13780dd089e020432985a7118e11440168c1902151146451833108ba13f212fc44f00fe1ad411e823b04be039436e810305ea00b455583a10d19097e11d823d0d66113c04088c703660e9c27e845105ea097c22e8103005a228a228c3a70d6606cc27e823d047625f42278081044a231c51786dd06420c645f2875508a2042c01688a3073211741fb83ca88a303f4294849907ee0ecc2d1444f8ca6169c1d38a2f0b5e1084359823d04761b7407080e50112224c17686e708c2042c01687cb08e2210a1eec8c7145e2754505847107b9113617686e6883b01543d043dd93aa0f643c186e687b32c8c2db83bd907208943b1864f0f3221040f28055045631421b6c47d08da27546468a0a85cb10dc6ce80970215085602d821508a2047411242e3881e0cba16dc4c711e50b062078345065d0a5e2a681ad048109664a386cd124d09561af853c82d70f1c1f78534825b0e6c1f4853d02be0d7a07ac497151101c613d803381ea251c019895900e20b6c4a082dd127e0b5c3648259063213e423682af0582235c2628c0f0dce214c42e8ba7103e11341b6851c81eb00cc4ac807105b6250416e893f10fa0b5c23686c901ea253412a895305060a1447d88b100b62c3c4ab85dd18f20c640aa82bf005a2b8207ac6eb00e20b8c17282db09f211b420080f5007234f425f87fb10322fdc047851f025a05aa12ac55906c6106412a8441023a0a0c14283a884ab0954139c28311f509561a186bd0d822472128c95717ce3812019c46d0d921b9c23684f900e20b5c16d82dd04e60a14141827b0d9209641ee8819077a1fec12882e305ca250c43e8941127e09543cf85cf058617142dd87d1007a251c306880b0ff2219c019840107b2208434b8c590bd61fb414b403392a604ec3858bc90b4e253401989bb16b90f7627c846d174e2f8c226893f06a609542e285bb07510ef61de83dd12820b3c46b43dd863225021dec167127e148c1ee8254864f0654518408f811e147a12ac327128101c612a844100e20474142828304f611b43648b690dce16ac1d4c94d116223ec4a3845112a5095613d846d0d920ea44ac86eb0dce100403884f90d922c1c432886b0ff22f8c35482550b061e4a1d4c07104e70a14141827b050211b445888fb04e62502193c07712ad))) (q (q (ReplayFast.packedGroup 6 0x37407080e504c625f4044811d012611840bb8029002e04060c8891c81fb20943b84093816206bc096800901ca04740d580dd12fa07341c583d9005a07c2014c0b1035e04b413183210012039408e80e1011206ac06e897d04ce098404d841902ee024c07e83cb079200a207ec419016206ac4be81af0112002408e817708c20c6419080fd00521c9438e88a7032a062457640fd816206bc190831903560024188875d01fa0d74092810105aa064400c884e820326dc15685fd0c5d03f61d2870307420d843ab8191157207cc16a409381361064058812d01ca098c0d580dd12fa06bc0708089001204740bb80fd06320c8413381cd0d2a0b3c01483cb09320e2404983e702020e9438183610eae05641ee8142820304a4275814280530c840588517092e14a408087cb005222820bbc1a113c104b60d5809b083202c40048103021202cc016846102ee108417a825d03360c8c0e7819f017a25f419688a307420e641978cc90dfe2fbc09681a18b7a12620cfc461016200240cf819303421d9c39041a18012118405882e9034233240c182171452325c0908cc905b5085e058846105ea0ba40d08183025a085c64b84bf0241085e058819f032624e20d0c2f508c200240d087671331067e05881ab00120c440cf8019045a1b1410b422d80121d9c1e48189199208b20e7c1cf08c2002410fc6c517b1073e56580b0833705dc17a8421021211840048317033633244ab8265128e16dc20b419b82ee0c5c08484610206026c00486c50162066c0e781931796085e6008a1e839f040c058809b083206ac08481770336073c64782e908c200b40e6800915c20b5432b872083433324515419b81620abc17482f508c200b405981ab0306002438586cd05aa260417e8121097e04b20bbc10303362d4c0bb419b81620c6401680b3039a06ac04d841903061acc350823d04720894647884715860b2c0e788551aaa2b820bbc10306320abc190810908c2026c00487c5034205dc4a7819b05a6278408089468337256c01c819b12b21d9c4ab41a18f8a0c641578321035600240d0821f11d6085c0cd876711e5087e15780b31302073c25086eb1809085e47588f7007223d20d0c0b1005a06ac16989e102021f2c05e88e282ef09b435287c50162040c18c82af06420424230802d0166073404d8183001205dc16989e1079204044eb89d9098e04820bbc2af030613040bb8517059a0b0c3938ae11a220ccc2118805150a04e4664898e82ef060c3b3899909821b140908a0d09f2112c52987fb100a2a84542824d0dce1a3c2c28c5882431bac1f5409b82ee2cb40d08217108a026c11e80dd129a040c0848b53016602f447481211406118444c80090d8a02c40c182d708420ba40458985046a04e437b82b10f7233243cb8aa113fe0a6c089810f025a2cec39d821b0dce16041948198825b12340964121816211845a981830012093c3e28321063227dc1578121140602cc44c86c50622066c27c89ff0ece28041868c0f098a32d442f821f02ce058c542813905cd085e0bb81a115c602c40048031005a00a408183d901c20394044811d03b6228413183210a5212642de83b2834302c40048a1b0342085c0c8892f16d2249a151c2f31445085e0d0841d0012286c59681f18f962da442141a18012286c08e841d092a1e5459688a482ef002436280b10b4e07340f88c8d0bba0ecc228897f02ee068410b89ad1085085e05880090316085a116c0090d8a0db437341a18012323408e8495070e25fc1f883e508420c842998c0d178a09ac45183a10d4237ca0bbc97f092a177464680b1039a169c4be837f067e05dc0c581a1191a002410bc6c519321b9a0d0c009089e085c15180c50a6a14e403983cb06be1d541d2842101120684116445183e232342ee85db13ee27fc4fd8c1d08a111ae1af853888a3002405881f1191a17741d982d301ba12f21d9c11d006200b40c8892d092a14fc2278921070e0ecc1fe41f18162073400481f108a212dc27e8195005a0274081856101ca11aa27ec0b1097b21140c5892c896f002411e80dd17b62d4c235c9f7123e280a228c00901621074228846b096e20c42b0809d0326205225bc0090162062c0c6809d0ac224ea235c451083a0024042888503e202c42358843031624ba235c91f001111460f880090162065404e8561032224ec00480b103220214442891f125d113e248810a83e302c44e5841d089e1f2c0ca81f0889f02c40c681f0883b03745a841f1801202c42d386c503e21a64353841d1832095a20ec02d017e10720f8c0b1039a1f940f8841d8f96062c49341f1816206444934139846a278a096c4210162072c081802d1026124c472875503fa04e409641cb8162072c02a842104d1034e05f80c7108502c600480d303e202c408481dd0b4e105e3ba8c1887832b340f0412d80e60f0409643db92ae17644a940b181621072169c05b092e04220f8c2d3016207c20e7c2cf0a55066e2d886d10dcd034e6e480b18012066c05882d3035e105c08e83d90356034c0e783db141d105e072842513650f6e00486c50ec22d4c1e587df141603742d88843111a031c4fb41cf81620b4c0d783d90336034c20b81cf01f607742d380dd00121b140d583db135a0f2a1edc831018e113450141cf96a626fc08440d380121b1405882d3035e) (ReplayFast.packedGroup 6 0x26c03980e7123a041c0318424820f026c03980b112a6125c478894680c701545b280dd0312211c0d98d5900c6048c04c40e7824a03cc08382c912b61b6404d8b1f082a1abc11e823b0ea2211c284804f011206bc073412580e603cc08382c912b625344a9809b016213844d8895682470fc409241078246041c06380bf02d1048e08380c7017e211c11d807312a602c4220805b00aa251c58f82ed1ba1041e04d8491020e01541c18107009e016c04d849100e606bc48e8123108e103c3f286991a01048e0d7823b0316078c0c08c7118cd041e04d844e81c31ad435383d280e7026c039804f01c225342488101818e042a070c12300e6013c04d80e10922031c08340e181c2176c058810112990386039800701c101ce2ac817901ba01cc1ed80e080e701cc0588441162a253410a81e5128e066c41c417980e61564058844101e60704327811d02f22c541d4819b88e233220bcc0730ab2026c1ed8677108e181424883788287016c24b838c80e7026c4ad86d902f206ac0d98847047a037458f826d00aa10940a18461025633244ab83f5034e066c0398098833715644ab83db0c3a1d0a0bcc09b12b61b643f2884704762bec0c6855117e2357458f8d150f22176c02a818903ea17dc1ce8123129a12445ab819b1135026e058844102f2026c10a81e5128e2da441c419b8856042a070c6770fea211a04dc0b108da026c07089530336022402a81d10106073a0cdc0b10336256c23686c7013603745a780b108822b8c02d804f03ca251c423891f07a1066e0bc809b01c2037405884410db2072c0e68089082a2c7c0d78bc50d421ad4423804f018e33b45b5843d07ba066a0e6c09b03a206cc0e641d192a602c423686c7180107360c4891c839702c423686c7169d05a60b488468343060c3b8419b8db210546ec8b1e8313037402a8d4716ca211a0bcc09b129a02c4231812312a6073c079809b129a02c409182c912b6254c3638441033622220b4cb651239048e06e80b10202016c2ed881a82031b1c22081e5128e2fb441c40e78202074a04dc09b15ce09a40d7816911ae039c4e4812282d306843ec80b3034201540bc894d098202c4231840102d2026c36e86d1088204745de8cb70e6a13e440e895b0a4a062436c83d70b4e005c1368225071106860588179129a118c20081cb0166068436c88bb12b506860bc80b101361b743688ae704da1acc350823d108e34d40d084410931072e04d817901621b743688ae7088205dc58f86b30d4208f4423804f020e12640d0c3270336254a091c0b10882048a0bcc0b101361b745738179108e02fc0aa8b69128d05e6058809b0dba1b4402780c7020e118424a8b9081cf235c0a18b891b160224423840f01cd048e082810300b6126204dc179039606840d981af016225342318415060e1b44220811d039a026c0c48cc90b4e16ac4ab89530b7a24d41f98122839b1b442db8188839705dc0d0c179034206ca0bcc0b1088203cc0e0817903960c140bb841908da07344238687023a2da404d83a900b6350c0e7cb0b12ad073605887e5074e2da404d805b12fd072e0bc80090396211c11e87e50db205dc05f8ac502ae0d9418541cb95f61a1c36c8177034302c45b4809b00b62b420bcc1cf18d2013c058844105da0dec0ed40b181e602c40728075033e068424784890396021416486590b4e07344ad80b101ca1b7c0d0848f039602140d98afb17b60cb432c807502f2067c24485a7039a073e20a8d47123907360238188839702c40d0848900ea29f405881a1091e01d4145894700ea0a2c0588b1501ca1b7c0e5845f02f2256c3a581cd03660aa43598bb0839b1b1449441cb8162068435a8bb10366123c23086c5002e1b9a0d0c179016203940848d3500b6015462b8bb1035e06cc0d08088833f05e405880e5091a067c62b8bb1035e06cc212808905a606860af80851529067e058848d0fe505e605880e50f8a05e42468d3518ad05e605880e50dba286c03a81790d8a066e2d5818985761b9a0bcc17901621f1435086b300ea123c62b832719fd05e605880e50dba1b1404d80171a4d01d605886df01ca2bec0048941031221240cd8997033e11842468179002e01d20bcc04702f1067e00480b10dbe039457d81891092013c084419b809e314a0c4c0b1191a00240588bdb0366104c4cb808517aa123400b800900ea25020bccb4f0cb105de302895a8287235c4e487d8825b0e741dd80691465048e2b8874281ff2bc44cf40b1929e0024635409b801229fa014c04f1951005e2d385b10b6e16ac4ea89d1002e069c4934017802e064c493401780aa013c33b87cb047a2c7c4ec8009132e005c06e823d00aa02fc562802904da2bac352812310a100a602a815703aa06bc0444017962a272a004c0090162005c02d8029031a33e4004801700b6072c07d80b1005205e40c5818d03a2076435380ff0d32095c49686c5089a34941ef40298162005c0e580e501ba008c02d81f10011005e0588009002e0a8c0148c8d01ca1b7c5d88bdb010a040c084826915f61ad422f802d091a0bd41d0851281270fd429a40298162024c0c5892f0136119c01440938162024c085802d02120374004801703b6169c04d86c51622210a092c3f50139024e2308029802e076c2d38aed0011005e04d8419016200240d781ab025a)) (q (ReplayFast.packedGroup 6 0x16dc1b1808506c612f43738d2508c2262c54188c2843b1b6417a821d076a347c25384b8876b0ed425cca9303350ed637c83b50e52340a1dac38d0769098e6f3817304c61aac34d87010e06347c25c88c9097a1d4c1f68414897301f419ac61d0cf1098e36c83631bce1b54509883b097212f4464888b00fa174c09d861d0c1e098c19a81e519be347a25ec5c11ba2349c28288c4897328245aa44b789ba347a1f6c3ed033512863088621019112661b888b089070f1c48244738c5a066a231c9df033511461ba872a88971bec510880717810b46168819a88572ddc0cd43eb9052066a0f8c40b081e0b8c0f2864503e10b1e163819a878b187c0cd40338d321a6c3a8803311620a4c6b682f5128100ce34d883b07d6021420d86990ea21d3434f806312820bd449e828311f60f142ec86710d7e10ac0198491000910ae244845487d71a6c41d86990ea2018c4a082f507d5106e20d842580c6250220dc38d0dd90fae49e8d6d050622c447d85dd07890e8e362886280c70a4c03188b086eb188c0cd406385021ebc031893c86271aec27186ee857f17643f84033806625040318dba8067251c6fa8945129e002449e803312b6251c2368df512ae1d840cd86e70f3a16dc4a98173139d0aee14089408327176c0c98c7882db13d43d1816c84fb0e8c0cd426d87de125c3ac84a30009095e2ea86b911fa1cfc1f5418f831e066a112cc63041a1ad4207840d077e25a2109c0150016004c19641d9852623220d0c54d066104660c9819a812f1a0409a83f904fa020404b8115965a06fa083c19b057e24fa065c9530b82251a051c0e50d321a841368c5300ae1082050c23705ba2db2048c21303c101262ac848508162a8408a8b6f0d32303427b876d076214e200fc481003e01241e4829312810126230848108e6253c23d894d0906251c00f80f30122012405040918d760e4423a872b0c02253c048895b019e254c20d8cd30666102c1a98dcf06ea151429b856309fe208c3b28a6119ca255a050c6bb08ea334c6048391081611545568cdd09fe041c112831315760762048c6bb08ea334c36b8505079a2a0c1ba8536803f120c4a3847b129a11cc4a784810526250400f895b07960aec3808703148a135c5e0401f88f62534239894f0816120c4a3848108c203cc00f89530d7a0d0c13089050876136c26b8a450a9e0a5447d8d87064e17d406580a312c6012636f8d6c803f007c4ac8293128211ec4a68473129e102c241894709021184024809112ae124c1f789370142180412e842a81432dcc6b68d1910b2245441381a081231bac6d988531ada1b7c08a404988e6253c2418947052625046b6864d1a31007e4ac86eb0526250423d894d08e6253c2058483128e120423080f3055e012449f8df71aa6136c12b80cf12ae254c303801f086216641ad84550a0e13fc5dd8147028a01940368d8b14820224522854d036e154c154401f929a102c31b801f154204542a186df1279007e2a285bb104620f400f4049855e1cdc23d894d08e6253c2058483128e1204230804912a61af41a18261120a10ec26d84d7148a1c1c0cd8515189e07b405085d702320dda024c2af05262504240842512b2255c303848108e6253c23d894d0906251c20d8293128210ac22585450c6e11444328869104a1fdc00fc7710ac61994331801f01220122228c957128225643758cf11605112e3268d6c88570a5447d44258926107607b819a883716ac2f085bb12ad105e16b8c3087e7327c0cd43eb80c21a120cbc19703350f9e5e5819a853b1c8c0d9829c87c712fc38743df8da20d545d38a6118be1efa1eec64112a232721edc61115a904c6271813087a30afc0cd43bb896a14d21d9cb3f03350e96231841a8733175c229875e81f325ac062819b18ca270c07c4397851e09ec455800911b10e36166819a8713256c0048bce806f0f8c3c68036870725bc37d86fd01922b6a1bfc48515050dee48788ad110a24320cfc90312c2067c45c437981622214487436d9232243c45688d31686243201dc03b006e1e2c3d543659152066a1aec62903350d464b28009120d0cfe35d86ad0df61bf44c6843c831b06340f8432980e22312186cad71ada22c2185c03312790bf64fb807112d50bb64b582e784f6253216dc93d05ab00cc4a742c180e2257214bc6bb052d0aee2458505117e1ea41ea42ad892e042a14bc3c90eb5009e30385451a8a1c5c25c856309862ac401341678bba19ea0b1c16702c6203a133c40b090a10e2130c3c70d2102ee05d889e849b19941268662833724740cd8ca683a301840e842178faa314a0cdc19b1239039e0d983b701cd066e0cd821684bb124c46542578926136c0b5424d8122203a116c3a703661e6413542278ec214f210ec7610e0234720fdc1a303f606ca01dc5870b16087401d421792460a2c48e4215858210da0fac1b70a9a0dcc12041f3876e0a5a0f8c5511369066e146828f033623e20ecc4e712a9074635c8a04839f134437e840d06a107362688b8a8397100423184f90ba1066e00488ae8313039424488850dbe102c0428ccb08b22aac3e28bb118a6089c0af87d482f312440824169872623f443f84e307f1050e210831704c904961cb8db282470b346c7410786ce271421c403180622aba073cc370841026e2ee814280e71404266853c80c7) (ReplayFast.packedGroup 6 0x640cd43c3987e066a1b6c8030335069e0d3819a86c32c640cd41f983f2066a0f1c1e3033507ae0f5819a8407080c0cd43578c2e066a035c06b033507a60f4819a841308240cd406d80da066a034c06903350cce315819a840f081c0cd420f841e066a166c613033507fe0ff819a8317062c0cd41fd83fa066a162c2c5033506f617481bc859715dc0cd42b984560d8214fc9951199091e2ab829e8423255c108889680cb01940cd42318d9a066a108c89d12ea0024102c9a70516255a0f7c0df020906a66c282448303155c0d481ef0301061e244840b19a629ec1b3832a800706140c3800283f7074c0ea805b013904062ed863a81f308140cd40758862152c1ad805b076e07cc03a402788da11f423b846104f60a2c14680f902fa06244b6896b12ca31f402d802706b610c41db81f30a9601d63ca88a4804f118423b847d08da0a3407c827b051605f40c48c7d12ca016c4b58101008e118423b847d08da0a3407c827b051605f40c4896d12d6259463e805b00ea1b9469180e301be212c0fd897902fa06244b2805b165a176c4b88d4312ea25844b5819b168e068c0d4808902aa022c06288d9042225dc26286071ac6181c2a2802710a6216c53087f70b12162c31c835306ae19743ed86690f6e08c2108c2cd106d07ee4b2884b165a176c4b88d4312ea25b4230819b10662d1c0d18359024a09144bb882d0d760b3438c8825040a081c10883c30c0200d46694191968e066a0c4c0b1121a243c48387fd0146062207cc0750dca0a34145827b08da120423e847708c2011c45e88b7118628dc4598a990dbe01fc46780f9116a1a5459582e91af622ac07580e9178a13144268d4f119203f449a88cd0c0e1c5c42d8a5d0fd607ea07ec191033503e6240827b116628dc36f807f119e11f445e828b116e2a643268477118601d4372828d08da118402386f101fa22ac2628c1110a6217c42c8a61150a209c12388c90a8a066c03b80f903f6060c0c88c5d1866159c42688cd01660ccc59385dd086e286425184f083f722f445b819b00ee03e432685450dbe26ac0e981dd034607ec2ee858b119a0d4c1ab86070c72197455687db160231443db808b0461091e455840b117a318c2ed80b30dc204e407c818315c626d43f386b30b7d03f613d88b30dbe01fc467828b116e2a640cd840b059601dc68d80fd1366019418c82d70f5903f6350823d0a320cac21d40f980a6016442680f7847a26ca03bc23b035626cc02c8b4680eb09ec236848108fa11dc23080f700ea233c51b88b30dbe01fa03ac28d051609ec0be807705620db403a839701f225da03bc27b05160a340be8247055e0ae44b6896b12ee259463e895d08161aec02d8077198a25d40cd883712f2064c4b8810b017e20cc42581d303d207cc0d18207048a180407e882c857302c4487860b11fd03de146828b04f611b423e870b05660af415c819b098603dc0bec95f0162240207bc28d051609ec07b8075072e25b44b280c50dc503de487817d01ee23fa261c2bd05661c2c13d8481164a22cc45a869511550ae62368477130a0ae454689f70c1625aa260c6f31871007e00f88b08213270c52c409f8212027c08544bd929a0d0c1308c4f1135112e1f785d70d050d1635e86b1198a1ffa18dc92b03350b0e2658a4284cb0b2c0cd41ed83da066a10ec4b700ff2f8445b826508360874466807f151a33246f485c50b7622f411688c884cb106c10e88cd00fe2a346f38c6f0dcd087603f821d11920994456841b151a379c18f4265843a23245f088b70ece106c6f382c3182a0c6c21082650f3a22f2161cbe1071a22da10ecbe1116e1d9c35c861b00c2371c396416985c608f435b407f97fa2f8445b841b00fe01844588345053a112c46687670bb223f410e8d8102d20b0c4038d6f084e236c4b1444b88362f8403f8345117a379c4a24345916e01844c484bc85871aec3b388fd170e201a03fcbe1116e0b0c45a86bb0836232426088d10dee130c45e807f0842112c1a281a3035e13ac4668767064113ae275824508c228dc417840b18a2219c621434588422f1413582690d6a08f44268053068a13d446684eb08c228dc21d8c51005a26aa27ac5dd1ab5112e6f387c30c9a233451b8b0e80ff130c45e805900fe06cc1db81da80ff2f8445b84c1098622f413288cd00b201fc16188b511a21bdc20d88c90d76379c2758461146e35d42258823107a13d4300819b059a2d9439984d10a262c9c4268191138d13d631b85bb0ee2198c0c1851b03a61ce454f81fa89d716ec6f442658ece09943e144c3883623246f3879c89832f8455244bd900e129e563819a85870b0c5b0441b91620dc41eec38d13b508b6073822c876b18640cd42638a8a098a0e6c6bb0399050e0a180e6844f176465e422388a6088c11383b50c22190433d422786ea089a131cbd707be208a113c4530df22fec46488b1044e0fbc131422788a61a0c111c6f908a60f7411386110c822c4c34e86990bfe31243a782230a122354044422787ba196c1138699094e1bba113c4530df20f7425e874d0ce2089c1b8841a897b114c37c83dd17f623242808d1f0c4222c454c88cb04c722f41318ad687bb0ed437c845307ba114c25e8281116d12f610e84b795ae22c21eec8b30db20f740cd44a786ea23321dac4cd096d098e6f386d904c6)))) (q (q (q (ReplayFast.packedGroup 6 0x541c484530076133447e80ff050200dc2308255128226744cf837505fe1cc40c2836f058e12740f28997017209c419b86f7046a29a41468597120100de229803b0736032401b80f3002a05da01bc4530076133428d803b006e13dc12a801508a613341b781cf05130dd40c2c45300760e6c0c241cf871223f437e81e5039e0a041648941133a267c4cb80b919260dd4395828d0d3a0a2201bc453006e00ea144c57f1201095601d84ff08221b7c12a841b01ca123422c4255802a095435d80f302ef0dc40bb42558076133437e845308a105de0bb894081ff114c01d80e3873603261ba83828077114c00a838900361284064847507060fa401d8683085a2d5424882868193006c00a8389026e114c07180c907d200ec07f8901085a0d8207fc01b002a0e2409b8c2081c700541c4801b08a600ec09b85550f0a36e201dc0150036114c01d88fd08ea038c145817681c7186c2298015071223f43d3847512820e6407f87788077038c3088453003600ec1ce81858706232c0c240e380760fbc00a83890036114c06486210d0617740718185802a0e2409b8db881c70e444b7403b88a6006c00a838901c603243d3862100760a2412a83e90cfe035c043818484ab12141434185802a114c12a403b88a6006c00a838901c6032431083e90d060eac0e08cf9083204dc140803b132d038e00a838919f2114c1ce861107060a04144813701c6265c1d581c10077250400a838908f20cdc2a286c308a60bfc1b780b907aa1cc425a84230ff6200453087e114ba0a8419c8371030a03cc13d803b06aa05f21eac0b908f20cdc163827b12f61bdc1478235083629a40be42ff88a6136428d4289933a253414482c881c700541c484530c220e741c1828119f2021409b899708a6038c1b040eb891a239a071c61108a619ec1fa83d7002a0e2423c83370a8a1bec30886c308a618cc3218cd501120d544cf850705fe14bc22b80e301d6203420d42ff8e561a6434f8455128212341b84281826e268a113c5ab0b72244a111c48d0d3e1a642838b96838b190c57b40ff8c220e742a786b9044d023635086af0e5501ce522827b1679005600a801b88a60f9a00ac4530036005426e8286802b0f540398a4300260054005877680e7006c2298501006f133429d401b86ea006c111829300670dc44a0401b8066114c296801b02e619fa00dc0330a0a03fc22986f90066133c3778bfb0e16006c4d1828b1791006e22986f907be173c01985050f7a125c07984cf0dde13dc230865b14fe1a6464983550f7e20240e28825006e006c150403387aa1be4229807307d20fd4297808d05021d3433786490dde022434f8157006612cc1458a428503114c34c8280811b1be43a887530d3219bc58940738df2023422987510ba61b641ea853d00e61782140c3751625023622983d5011a17420ecc28f1281023620a86f908a620ec23083d50cb6023420c82930836125c246877b0a7a01cc25a84dd0b7a005400580130b6e0cc41408a550db207646828a1d0d7232f42ec87ae85030bfc140408d87aa114c0468491129214f2046c3d508a60dd404685ce882b10541ea85d30baa13342f0c4dd05030a0459e45d588a614f22e9c45307aa174629e85bf899a137452143d58df2114c32086110b7e1d3434c8b1307aa14bc33f43d58c82114c2df87530ba223bc1ea45d188a6190437c85bf0e9a1b641cf45cf94fa26722dfc6110c82114c33f85090c221be4229852707ea1bbc044869d0d3237c22dec4cd09ba29aa2d9c9570516255c514800113fd0bee4a082fb135116b602386cf1279168e0238baa8b33166413d894d162a25022ccc95f162a25aa2c8ca490abe1c6c15e88fa8b0f037408245858816121c631431b8686098418d444d8b5611322c1c94b071116061ca87b08aef218426e84cd17f2296439640f180aa027c078415382a60932062c0c506dd15c61b782e312a90996132836e8713256c13d838888570184215420b8d7a0d0c10580bf081e32520f9c48f086207ca0f8c839080606cc09d83a70db62e640f844db89b60dba1c4c95b0f1215c448d838912f106d60da81e30f2115c6146895a8acf0ad45824565856a293a2b1c3c912dd11961e881e9040d0dbe232836f11ad119661d88dc87bf0f344b743af8d862dd20f9c3b700b607cc2a588a4872f124c3ac436f851a0e5c46941df83be081a18dc18f06350c4e1f48dda84c7124c24284cb09fe14ea0edc0b112d9023639b8b5b0626154201bc5ad066e1514232835503b20f7c13183af0fba023401b836e822b04540ed41f783ee08222b0c86f1102221c00488748abf084448b4551802a15422abc55703d617fa2adc5d91ac110ce219802f19b5154e23b831e88df11bc23445518026002c149884c842b085421c41d98802151419b83df0c8d066e0ec89a280ef01dc0cd44bd897a066a15fc2bf0335064e0c9819a805300a40cd454d989e066a091c123033504b6096819a8a8f35fc0cd407b80f6066a2a1ca5b033501e603c819a8a831b040cd452b8c96066a006c00d033514a65b2819a8a4b1c540cd4247848e066a291cb4b0335147e551819a8a3b15040cd451b8c7a066a28cc833033504be097819a8a2b27740cd427784ee066a180c301033513f63dd819a89eb351c0cd44f18b22066a275cd0f0335130e4db819a8033) (ReplayFast.packedGroup 6 0xb3409e8311001636d417482c308271b144a38bed1299080e40982fb07ea080c3aa42fb85f20bdc044419b86c230b20aec5dd07de124c3404037892e016c07a8433071d002e1668001085a0efc01b83390c32160c0ae800b0026068201bc001078a00541df842d0286066c0ea81b1027a0c44249841d13c21a0418783230a5e0fbc0ad82af061a041405983bf0c0236d401b82e98996030413d8a44806f12d465f8859006e0b0e13d8da8806f209c39a80cb006e25320cdc3bf002a07fc409813d827a0d84161415d867218642c185110c2d050e00082fb0c460f140ae8143033616ac36283710357007c373414385f6057400084b5002a204c15784ed13c20b5c21082f302860fd43148623010a0ba427b84a3099e0d7c36f862b035603a4209845a8c571b0c05b88cf1a6632fa311c42d03660752174c0011026057417d89e108420fd4249800508c218a40a184ed077e02140d58d65093a132c166801283570ba40d586228c53080c45046238e221f2a174c2e903a918864678551851e2562276c49308530bd419042fb85f607fc40942fb82ba0efc17d84cb059a0cb62a88a4285f7005409e415d80020054004813d000200241df84cb06c213b209ec36105f500061df80150f5e04f448c88fb0002243426582cd16e104f630f8da7051a36b41df815d08c22784093c4930646005417a842105e60fd400284a306be320c09e8ca30852049a0aec493077e057435a869f0d4e1ab42528cab0be2278417a842107ea1a04174c5a7185d05760ae84cb09b62784093c49109260bd421082f305d20fd463b8127000a0d7c22887c717aa2ec44708085036e0cb20aec49306460efc00a86210946133c651813d020a057407289e106be0bd2310c49313c20bd42108c2f087e17244a3461f9a322ff230ec42105e20fd406b86808c37138417a85ca8c331444355851b0a0a185e10981ba8c2b36dc47d461391b616ba308c4771211183e35d8cba87b71aec52884e309a22f0c1ed872c84af095c30d807d11d917fe1c68d988bfb0dcc6f745f7816e30ba13fc1c1049e05f413f89410bee17f44cb86870b6e17fa302c9a7002a26a22ffc27f008e17dc5f489968bfb03ec29445f78356016c0c845f58dce011c4a0414780ca051a1fec07d0cf50e2e0e78adc858b031426d843685570e2c1c2805907f9054e31b885310b6298455087f70f922dbc0a98b0283d30b140f4807b023e0aaa2f5c52505c5179e22d815d0a250e9620083a48bc3052c2b485d105520cbc0f245df8316175607e88488573174415c85ca87a71a6435083d30ba70c1404444ef859a19fa276c2cd148504ae09584ec81a304ac068436f825613ba037c12b00dd049e0958126828305041b74147828e0dba0a2c14506dd0b46168836e89b313641b744df89be0dba032c06506dd01ae035836e8187030c1b7413d827a0dba273c4e706dd0b3e167836e817b02f41b744e589ca0dba274c4e906dd047e08f836e8237046c1b745178e6e145a187c737061d144e39b851282e31cdc0b840d78e6e035a22ec73708b90d7e39b835e87131d5c1c445d18e9a0e222e5c751071116f63a783888b531d4c1c445098a120e221e5c3cb071115a62b483888a1b14341c442f985f20e2217bc2f707110c161828388860f0c1c1c4450b8a160e22287c50f071115be2b7838885df0bbc1c442f585ea0e222cdc6490711165e320838882e705cc1c445878e920e222c0c74b071115fe3a383888a971d841c4452d8eba0e22288c5110711146e38183888a0b1c041c445018dae0e22270c6d907111376382838889ab197c32e44d38476172a17fc2ff0a69089635e8224806b156401a43178d8e16a2150c317054109b6249826c822f1b1c08b42a788ee0a9a232c18f08c9050e17a8142895b0ddc2cd44a78dd61cea113c709044d12863618ddc87d30d841f4431b8d7a0c6a098c6bb026106d60c781b480f708fc03d4017802e1682235cd990b9d114e2ec867688a3125c42b443f892e1ea2020c07d008110e60048d8087bf1bec1ef42898a9e0a22006c38d00190afe1e282be88470184253441f874e177a20ac4310a9506560ca84ac827f1b7c3b74095842204fa01fc095007d0fa64a08b4504f605f21d9c72b0766137412143df8c2a33a21eac01512ad082e1a2820a879b02fc2c343ab85c6285a1ccc50107110e461e6838887071af41ce866c86c30a2c031435586b208221a8c0c911850b16162836e868f10b4014433989c20e2219bc6bd04c20f1c1a183ef0bae32cc5c382130cda1ac4071432f8a0a0e2203ac49500e90bfe1e6846a833b067413d897100120a34489419d851e232207cc19d01f233ac10742c9881a12442658438858f125c163414982920dba163c05702150a8621083f50d0505ae249816a85130d5c2a3417b82f617fa140ca0d00e225da12ac28f118508e626a836e80db01b41b741f58472364a0e7c4d306dd065e1d3835b03ea152c0a7832f0d3e10445268870830b031c63b810b0b5e0094350843e82ef251c05b88bd01ff09ec1468350817713fc05d84b281c71af426b8b9e81930a3c4a640b781e60a3c00f40b5868e065a01dc299053607840898580806f254c20f8946803702dc05a894c802b006c01d845301c600dc00a8599071100de00a838904aa00dc07f80c9059203cc144849c8193)) (q (ReplayFast.packedGroup 6 0x140ec83a311f604542af8607011a00242d1893d10fa131418882b50de2304458782490f3a214c42c885d08c211b44a6894714c2209c40f894f00b6140403a854518ba1f240c181fb0346162c2c4835309aa0df458084f702c6148208ac0090b46152c191879d128e016c2ee858f146a04d408a822903fe059a1d1c3a90746157a1e9c3d302690e8e023879d07460f4e2d583b5804e1b9a1d1c13501fd0a9e0ec8005033a0a9c182854b0abe0e8c1d488b08747157c1d183a9808e009c58743a384ca23ec4a68319018a055417d806d07ee01943aa42a783b2001423b83a3054e22c447d80090b461b9a1d1c31703b206742d585c1011a04d412c431d85ea2f12125c3b718f1052e288814b0ad2092a18bc1d9062e25641838959051a0cb448c431783b20c2629683e6860f0a3c467413582e604d2182c26506450bfe146829085f30a3c45642f7953223ea169c23910e50b462448d0102150ae6486800912d5090e17a8242850f0bd429742438a5a0b3c18e4155818a055210bc0271bc107f60d987e50bbe281a0ecc361033a00146d381d903fa08444a088b703360a5c3e685ab0b8210140414203965a25f20fec5bb1282009c2fa41bf88e617f2076c2d10e5a1cbc11c8a6c81c3253c3fe8946810f039469a8c570f8a021c1828216812b02243ea8098807f01944924005800a00fc1c6803f07960c8a046c19d0b760252002c03f09da00146da40698a02160a002c005099e00fa002c203007e0bec07082f905ee0bd417783cb011a0e8c1fa83a9000a14f42bf85870b2e000412e80ed050e01a20adc271127d01a6191806902b503b6265842f09ae090a034c05501e21d5435f806903fa090c0e984a502fe06fa046c203007e0bec17c82f501c20f2c0ce82110b76181c0468323055e03b4143c48d061903b6280853b1262001425a83d70e2e216c3fb86630c6603b42e8408d811a0a1c078830c840700fc070858107320cbc17a8d6d0405056e143849d07ea056a101c03f05f60be417a819d040608440468287057222c4078c49101e10ae66568b0f15ae1184078408d811a0c32101c2fb07960fd433f83ed09de080c68f4287995a2c8c08f894f02af2fa44a3411f846236fa070c0e1007d04264f0895681c313b46d640d589ae0a1a046c05b092e3364169403f86c200fa043c30709e5019e2708316807f369c04389a900ce0e444a0819b06e200fc2e7896f04fe1244084403f810e26a41c88941033613841b8829700ce369c0ce808d132e00fc2e5843f060e174a01fc08713520e444a08371033a369c0cd8297011a265c24b803f0172119c220804700ce14241cc8a5901aa1cac1e983f105fd035627b805b092e12d42938caf01ea0d4c2198386811b0e444a0803f09c2019c1b18d17089a1fec0d98ba70fca17842df808d0ba2172c2b783070112015427a852910910236233840109c20e444a0804709ee0e642248a5901aa0234137403f802a0e4403382d109b215dc39886a10d321a7c52c83b5073212cc15c85d10b9614ec29e811f02ae15bc24b803f061205240d98ca4810f25041b889410c5a369c248819b09c209fc1ec8081010e06bc18283d304d6038429a8d4a862f06bc18b4639977e0822317c6c70d9205f2316c5cf0c5300644a045fd876a2dc2292cc0b128d106e20d88ce86e7144428285e0826b152c1b985fd026a14922f9c3d1063100de01b8396874710b41e583a28a6b00c421d42c589b6124406282c5077e042c08281450702029c0ac8538877f136c24880c5077d06760ce8361134512f616b8b3501cd08fe2f985f10bdd07a611f81e8888b0bec2e544438dfa1fba0cec19d12a50eae0a48103028208e45dd415b82b614d21d4c53d000219fa036c4e500da05221d1c1730d0204d41fa8524862f0c14135429787d20dc210fc40d1489026e2428c0d06fd018e04d821f0d8a018c5c8421f8136007c2388063128d026e04d85b915d9026e04d8461003e11b42388467128e071e4a68343068a1af413084bd031e15342a383ab108d026e10f801f07521b14230847108ce251c4a6809b07de071c39e84f719f6094e2498004838f00544ac81c110ca29245a28dad072e130c25a84db0ace24fa04dc467129a11c44a383a912a6255c31b8317168a17a443487eb0746091422281c3038e2aa46a28bb7052e2562031c441023a1b1447d806312a615141d4809b042218dc66483610bd22504432886900121fac49e83a3048a110c129879287531b142368bd880c723ec220811d01e615641d48cc90422026c0388063127a00244a043a988e2119c1d446178a0a172a2dec46d156d109e213834b11b631fa0b4c54f031e151c0b483648a4b14440b982fb0c3214922c1c32f0b95050e0dd814303c914be2a583208a4b05cc2a585bc89db0bd4267c3cb0641129e03580c30291117e6b58148877f0efc162445b8d76031416889c30a490efe110814886bf0054196c0091b69056e00080050cfe128c1af858081db1ab428d85050026084c197850108aa117c24685a902b60cb417a80ec82870cbc28085d0827b0cbc280837e8017310423c88bc8003002c2f8866b0c66050c00083bf096a0054186813d1026278415782d7045605cc161c5ad1b6a129c5988cbe845708ac06b811502bb015417d400b80020efc00a82cd027a05740a18015077e) (ReplayFast.packedGroup 6 0x1b0c4a3893f1b5a1594587885308e22a844a786df01ca012404ac4d3022a05e203ac0030382130c6d6404f851a000a018c0310522000a018c00303822a62001c0311a5600c447d80c1033a00c404e85bb000a1b0c248804f1232181c1888875120601d463e8451098623fc159823513ea214c42f885b0f2e2a8454287f7029a0ebc12686330c6e18d40c283a701620684415823b036e16bc151826b05521fa404082c705ae0254059855d16da019409c8111000502c605f80dd02f101ae4de81e900d501d6060819d0062027400286c30922013c48c86eb0cb6241c10185e50b22219463e83cd11e20de448780850dbe061403a409d806223ec01882f8809f0e341e484750c1e06fc3984031818200c4027809d084a027402d83c70516066c13f897f07b226ac29485d4813b03d41e3805b013e055432d8005033a074c375809d022a07cc0c881a3048a049441782af10ce0c6416b85e8813b0014375819d0012196c15e871b04f6214c28c8a61049636340fd404f809e0d844a08371009f0c4401880c1000a067436185bb009e181c04e830d024e0a3c43788b5056608d44fa885310b61e5c55087f7075e053425e824d0c6e0edc0268840813b130c186406b829210dc0a2806b02360caa027c41b051e05aa018c031009e0d844a080b10335013e0028031001212442d682030182196c20c819d03a6181c027893d128e027449f8565056a0b7411b8853161e2ccc2ae8797154211c4089810f014213041d781c5067615241e08810813b0f4418c83cf00aa248408a852b013a2cb2027c0c10062067432d8b230406074c30380050dd600242d6831108320af413d80ff0e362c3c4b0888110a6216c238879715421fdc0ed8249046609c40a6821b049a18cc31b863504ba0b5c07d844f02f203ac02780df0ad6078c42540fb8816002424880bf018e212c0d681f306da03ec44f85070112078c2b5425d833a001437582bd0e36214c5508797043621644138b0f08e2181c2ae83a316da0444089854900060c946f242498012124400283d106320b5c17583cf160603ac63b852b017e212a0e9c3dd065900c6018841b018200140ce86c30b760ea20b5c959071a0f2423a860f17661cc2018c0050d8603040ce86070dd60c340938371051e130c45a82b3046a27d4587885308c2262c3cb840b122206cc5ed816b0d4208ec42680fd0062074c010843a82d706cc5ed80051366210427a82d7109a06845b6818b1999049e0ce85bb000a1b0c0d540c181821ebc0b584910182157c480849301aa23ec63e89e1012710840938092840709941df416b85ee03061b0816b018221ea0b5c16b0922157c12485dd00b628d44bf8203071d09260b580c101630d84058899711e206720e2c6c30dd60ad416e8237074505ae060849905260304019415f86c200ca060c55f06be05ac01b8493083a124406a8321001207140af8347069e09ec12e800501aa0304039853b0a060924255415f838a09ec0ce85450926107400481c504660014190830502b6204c15785ad092225940af88f103b5057e00282d70926035437584190882098c1d18b3d10a60b340af41c5800a00242d68493092203544a380cb0dce0714238894f04c6291412ec2cd04b907160ce8493060a10740ad8009127a08dc002832105ae204c15785ad0922035437584190a8a018c4a78263148a0b341d1885302bf32fc25a853b0eda057c34e869b038a0c3a1d1c797154214c40a6829b0e7a0444089878e84bb15543c2416b8abe0e8c12e800102d50e8e1d188b1019617dc00243a9816e1b9a1d1c55f033a0a3c45e830d074623c446243a38926067445e85c10746021440982af000a1b0c00a848508161b7c22a84f70dce278416b84210c560fd41dd43a3902610b4447862303fe0a821afc55f002a0d84302891906be0054310437d84b2173c173c2e70571096612c88fb05a6001409b801884b30014361819d0f3a0b4c1be82590462157c1d4894707461f0c49e43d38c6221321d4c231050a22c21d1c0050d8637340ce425986fa0b4c23b80050abe1b0c0ce823107461e7412c43a38012001436185dd00b624f40148b2d00e2211c4a78bd908290df61698005026e18a2169c55f05a628042e7838d08d50c5e5e882ef8bce1152169c005026e0b4c2af89410bfe2562169c55f000a04dc16989190bfe2402169c0050d8606743ce827b000a04dc23b855f05de0dc414782d285df0bbc00485ff12ed0bbe002819d132e257c02d80830b5630ba169c8cf001a0872153c4e905a507ce0d68190805f19d424781f3005e2a22120c6eb18621cec27b863310ed08fe2f7823f048208a422e42498b4a0c3a0ecc885129d059e373819d0b561f0c065407589a620aa022c5010a36142c2e54005808a0a5418b800502ce01d402280f3003e07640ce88fb0492255c6b682ef02b60ad4153847e85df0bd42f942a7961e33243268df48493076402280f300ea007c0ce8d6d05ea3784447416783b201141328d6d02c70bd418c4075851e011618b81d9000a067403a81c10b860a34458816312ae36b417a87cd129e1f1409f86a10d6a08ec57a894d08ee0114664814f128d058e2a58283085224f208ac0bf018e211a03ac1d9000a0674153807511620ea42af80470f3a0f4c45e407583b2067403a815b05de17ca03ac317033a))) (q (q (ReplayFast.packedGroup 6 0x1c44a7840b091203044ac86bb071a008c2af802f128a251c02d8cc50186062c596819103460914416882506b2081c3008473176600d40e640c389120322017c07f000a000c038802e818301fc4a788fb00060014361819d001a1bac26280c10186157c30386e708121c3a061c4890006030c23e894700b6163c51a817501fa032608a8d29108d030e61780048183000c002807f005f1b0c0ce879d005d020e0ce85c10b56000c002830b005d01fe03f808306e22a640018027000a1b0c0ce86e70f3a16ac04687c30129020e56b807f9282000c18688b109020014361829511f603bc0b3895680471d9c1ed400d80460a2c0118003033a085c00680031b723084002807f049e1b0c1d381b3010605f4053c1fd088211b440b86e6810700341b8802280ff00340cd8023884a00360068295001a000c24080050d8606740118b0f0e16000c169855f09ce12e2011c00d052a0034147802280eb000c00284f709f21da4487402380460014006800309021b0c13288fb0646059c28b4023804624f4142800c80470a3c006c003004601d404180a700fe003436f88cd146e3322053c24f006603544a68093851a0ae2041c00500461b2c0ce8003010616ac1da88b0810701d413280090986020c062831905e210841798065029205040e78129000e004407c408380ea0c1400280230d96099401980030196067203ac4b700ea00cc06a82ec80eb0c340118075000a000c6d8808300e209ec06282650006001447d894f02aa122420580850216340422f8699062d020e13283110006032400240758066230c4b582830181008e01980c3074e008c03f800901aa0136258894c8047030c1d382650006001407380eb012622b40d983230a2e020c311841f085a223c011818b00ea0134210884d04de029c0a340eb84ca000c002830500120314261851706320bc421082f300ca05240a081cf177604a43438d2f09d5039e06182650066000c002819d11860c1436180cb8a2e0c642108065124a1e744e540c38006001406180cb01aa22cc03888c50862087206ac6bb09ce09940628149094e03541108651087a1ab42f540d5818a1aec2738495067e116c10a40cb80660bb2061c30d000a36c413283110006030c064c09d0219030e001800500e209ec06080c50006001447d894f060a1224205851711ce169416840c1800600141be809d860a196c28b407589ca073c68f404f82b60672017c8fb129e00bc4a340338066001420c8003033a09d412c4033800600140ce86c30aa500c64a7860b19f9000e001803112ce000c01885cf00660b9c461403380060324018c033168a00cc14a828d116200cc146803104ca0a0c49e83230926255c0ce80050d8612a403a831e8067001400181370066250400c8005000604dc0198941033a18144d88296806700c400286c3033a099402780330646124c2af80c111f6027454c80ff08a2308c48740c180120c64118801f1992027407380948067013c0188265061a36b418c88130462255c04e894700b603d424b8033013e030c49f8847079e01941e1409d800a1b0c254403385ae016c07a8497013e030c42380330321013e01882650132013c191841b0792154204cc3dd1b6900ce002819d034606a40d64031800600cc4b380330062000c4a6828f04f60ae446140378dd62c0c1db8240806700cc17f803681270a344584037806e001401980310d86000c049855f061a026423d828f02ce346204cc2311161025645e828f128d024e26380050dd61b0c0ce85bb0c0e1c3c373830d10a6118423d800b0bf2244432688ac806f00cc20d8093051e00da049c033083606742508004806700c400286c3033a00cc0e085c31b5a0a343738c0b00eb119c4a38451129d01261468048806f0f544ac4033806200143618003026e067403a80330126006447d80950abe00dc292409591f6002449e887d000a1bac361819d0c0e349438786e7128e119c4a7802f0a8a054a049c08d046223ec01b80ca806700c40248033006101d601884c700bf0124019c04f04f600ca027c00907ba2462024c3dd12b100ce1ee8976806300c400185cf000a04dc01986050dd6131c4a083e901720af45e340338062000c2e7819d13620fa2018c005000604dc019400380062d1402482650062136c24880c500d60b12024c09d009200c42488003051a255c084849301aa024a024c003033a00c40e08049009e181c14680751b5a24fc05882b50aca214c42c8a611542209c04a84cb09ae291402f82ad058e0144423823b01821dc42d7405f80620674001804f051a012400281c10b86181c03a8dad127e0ad42b2885314c22a8442c8827012a132c26b8a45096a0ebc42f87870f2e1b0c43e80f3062202cc08a823b01821dc434985af029a022c02b83f102da017c04c40c1847600140ce81830386091c12281b6812b00c4058819d0c0e00143618491000614fc423823b01821dc42d783a7036e0fc404a40c18476001437586c3033a181c2e181c30392091459c83a7036e0f5c04ac62702a214e2027c003051a05aa024c005000606742e186c3009e05ac3758607009212d438786e710a602745508005006205ac375865b000607042f286c3092206744a38471129e1b7c0728911012902766d88002809301d40ce8031009e05ac30380050dd6196c00181c10bca) (ReplayFast.packedGroup 6 0x5a44d28a6b022e266a013c39304ad0036006807f008600ca006c07f004e0bd4267807f004e003417a80a9036a01ac12c8047076902a60d4817d03fe0c62041c373030a052a03fc00d004e066c63e85110066008c09d819501fa046407781dd03aa103428d8055036206b435b82fb01120e8405680a90a1a0582035c03304160902013c027006602fc021c00d008609046e54043801a00cc1058dca804f02fc00680330012237c37580bf001a1b0c0118033006a00241d3813b00fe020c30080dd01f20a34035890f16e2214c2068aa1004e124405884cb029220ac21a80eb09a5009e146855f0dd6145c01387cd18b213e4182865f0085020e05f8033004600d403f800d0d86002409d81a903d2079412c828d121e26b4058882b0476063c04141b780c207c43bc41b58a9605cc064825080d7180406e80f913ea2dc403588fe824b018401181b5024a08ec0db818f048e087c0f341b58276080c0f483a705c6211c11e81be806700341868033051e0032041c3a70276035419581b5036e020a019c49900662a620e2c32911650306060821082b3008c082843b10f203e46fd402f8922031426d8175005d02fe0e2825d001a011c16c8c7d04f6157c10589650b8a2e9424886e708e225b40ac8519017e07ba12cc99304b2157a0acc13b0046065407781d5099606b40c3414788fa05da077c02301de05640a341c5801a008c0e28c7c84bb2b5c0064259932615d2001c4270005095e12b8002838f071c001416982d2000a128c3fd0005038e071800284970a240014249866e000a05ac0b5000509161ef8002832f065c0014241877a000a11ac465000508b62ad800283e307c4001420b8416000a112c313000508862c28002843b0c6c00141b5836a000a08cc1190005086e1168002842f262400141938326000a10ac345000508361b2800284070d7400141fd87d6000a0fdc2cb000507d615f800283e7112c00141e98a8e000a0f1c5150005074e1808002831f063c00141d18906000a0e7c4230005073621580028393318c00141c584ee000a0e1c453000506360c680028247048c00141bf83a2000a0d4c76b000501860308002834f0cd400141a384c2000a0d0c4ad00050016002825080830104001419d864e000a080c101000506663918002819b033400141958806000a0c8c57d000504ee09d8002831717b400141898b9a000a0c2c377000505f62cf800282f3178c0014175841a000a0b6c59d000505ae33b800280fb01f400141679a22000a0aec1950005056e291800282b3147c00141578a3a000a0aaccbd0005054e69b800282a32704001414d93da000a097c12f000505265c08002828f0d24001414598b6000a067c0cf000504e66c38002825313f400141279b4a000a092c4f10005046e57e8002822b191400141139a9e000a086cb5d0005042e5b1800282130fcc00141059136000a07ecb99000503ee0d3800281f30d5c00140ef8af2000a075c56d0005039e2eb800281c3001419e40dd8666000a06dc34b000503562bd80028197153c00140c9878a000a060c5d90005029e35c800281470d04001408d8686000a03cc5db000500f652f800280471af4001400d884a008c03c80030d7a00d44a78df5006623ec03f89570b8e003401e8156801b000c35e803311f600d403f89570b8e253c6fa83a7027626b4248800d016206140f28847031e08ec0db81b50107091c22e82a880ff000c1d3813b0d7a01f41c1827d078a15cc0f2854710e2236c44180bf01ba2b14257801280f322c40198d1880eb12d42b384da80d7000c35e840d03e900ce00183a7045a0a72011cd6d116224f415d893d004600cc1e58273009f000c201811903ba057419040338b4624f40198272807b000c288876b0b3e12541ab854d031e146c08a82248067000c35e819304ee00c64a3894512ad008e49e802304e500be00184910d7a031413284db028a29ec035815905ca14e2011c00302761af42018b99023201e42a0854d0b3a07740d881ad00aa022408a832b01b60414164848905a9003600182610a9a1daa002c55900070d84019807f0006173c00682b9051a0012006c00304f60016019894c800706740068941004616ac0018005004e30ba011c00d00fe00bc4a0824f0006001436183a7051a24040be81b3014d0036017807f001a008c018811d033a16ac00180050d8626b41468378806300cc2208885010a0a341b18188801b01fc01780230012093c0798003051a158400689190d7617fc01a808d0f9a243a006c19d001a130c138823505620014001828d0012093c07986c3006613142da879d10a621744838797174e2a8440f8075043613ec0c4846d011e00f2011c003000a00c44ac838d0986008c02789570dee020c051800f129d028e002819d08161b7c24480e5110a11641a984f719ca2a7c5b74031833a002447d85c3000600c43e6894e8063020c00488fb00060014361800d0882102c36f848901ca22140188459010a304427b80a3198a214c62b8aa1082e1f12041c003000a067400488fb0b861b0c373879d08da038201ec005000613e401e81990c1a101c2234035891203941e6868715e900be017819b005e01fc13d8c7d0006009c00286c3033a1b9c3ce85ab01fe12541258a89017e1462017c9411b6201fc00286c3033a000c49e88fb0106)) (q (ReplayFast.packedGroup 6 0x2ed404486e907a206f201cc003001a00c4004801b121e11b43de86e7000608542d385b1021a03242af40319b5a064c006401b801a064c02b8dac801b188430f8003007e1314006811d146e00c41a8849b061a006c45888c5057a34b401c8047180a138418e85b10de2084445a8cc71af6044c1e9401b800613140b2828f0036253c234846f08021cd453c881d127e29c466484dd09ee08442a5861a801b188430f804b061a00fc262807906a22a3403b8d2d051e05ac089884d047a04fc4d982f50e8a060c006407780f2046403b81130e8a03dc423404b861a00fc30f84870442023402581130401012e011813f164e0bcc17a84ab0a2500fe01f8959009601960c988de807f00fc025807d00ca01c403f8451010e0a34001895706d2253a043c4970126071a03fc04b00fa36bc025828300fb0c440c9806511f601ce00c890c80e3039c03f40578dbe0394629848f00ae2254152403f8096064c6d6826500960c1401f851702c500fe1328319007e1082036c23111f50196132806480d736b410582ec80cb008c0468495018a08540e488790caa01b41c586b5081e32ac106815880970c3430f826500f204643a284210631010e355869b0215010635280338d561acc0658caa80630c3400ec18d00f2046408981d502361d1419881af0d4a18c2006c2bd0241000e001800d00d601046d34003801a01ac00e8003008217fc0218259049e0c241ee86c30062223403e403186121b0c1ee85ff0061009e4a28946800700340358041003a17fc025825904861b0c0398033111a073c1018003054e0834013404b830a0b3c053813b0406130c0c58189016a184c0c7897d00ca015c05e83aa808703340c280a7074e000c09d820307ba073c0c580b500e2236c0df4033859e073427482390406010c1d38003000e08f4009834d037e053405580af014a09bc0a085950065011e23b87e311190076006806b008200746d34041945e090200ec06b001a0024020801d0096237c02582bd008e002400181b5096202e40438259111a13b2043c4c30012021c2768089851a243c12f88fe8097256400488fb013a251c2e48003129a11e426382f5074e04ec261893f0de20ad437387130d1237d442c8bb501ca04fc3e2873501661a1c13488470d421abc08181b9028a012c2ca80890a1e0e2204ec003129a002447d813512ae171c0438df5011f2c444a7401d80d60034004801d013e237c047809e803b0034035801d013a0024051409d8d86000c4a681a1129e119c00488fb030a01fc5ce8956803b0104035800d003a002446f800900061bac15e84c5096211dc05c8bb5051a0ffc0a78592803b1b0c006806b0012000c4a6895911f6007423b8b9c8083010404e800c808301ac00680090082028e04788de8127093c049409f80062534361809f128d01063618041128e000c4a6806b001a027e004874111f501060068041013b0bd404e4087891e021a04ec26506310106035800d001201044dc408f8462023a020c04100d608c4006808f849e01f6001809280831b0c035800d0012000c4a688fb00fa0684020894f12ae119c5ce407d80d6003404e801d8006253425f84770dd606141b183a70276255c0cb894f09f2072c3fd881910a60e945de85bd011e0f8c1d6801d07c21f4c070406b82be01ac00683a70c3e06640d98195022a0752035c00d0436187a027c3cb0a360e6421f8444801b0034027806b03fa0e442888061014e080c03e872b099a0eca035c00d00d6013a03dc09f01a101ce1e48061014e1364167872e80d7000c1ee8598809f36b4039806b001a0c340cd83cb009d00d6064803480e736d4001806b026e30b40358003023d01ae6d6806b000625342d1800d0106251c03984a9042101ae6d68195000604dc4a0800d02760464041830d03ba05b40148055036205440938089044607940dd807b08ba0e7407c806a80f7124c064841d00f5020e0c9830c80fb04ec2b4850501f2020a039c07d00e5020e0bd80828083124c1cb83ef04da010426f8a4480ff124c1f780c90d0501ce039869b027605cc19c81a70c3101ce288813b02e60ce40a14071894a04aa021c061014e1ccc05380030276062c1dc8154801b0e7c00683091b5a000c021896b12ee08c449e40438b460034186827b0006253423b8193009e251c2a58c250421003600681fd1b5900ce0fc8244804f029c001813b01aa00ac091400d800600342e78279162a257c03883e8801b010c0018027001a0b6c17e8281061a00cc054828105660b044c3403387a236b40c98032804f037407c8072801b0c340218027001a36b403dc003032a04640fd806b03aa00ac1ce8638801b10c4247835b001a1a7c177402780860f440138dad0067000c08c803303f5009e1e8800d0d3601ec0bc811903f6057410380a3065607b4009400d801a009a021c07f061a032428b804305b636b413d819304222e944b24043800610446d6819502320c140ea802903ba0dbc0d8804300aa1a6c0448a9b064102a601c830280ff0c341cd8dad00d7064c001819503f600a41a640438192000c09d8195023208fc0a84035821200ce015820e804f10c409d818506b60adc0c4400d82320642001c00d017e049400181b703fa1eba001c00d040606a405f8125004e0e9c0308033004604ec01a81cf0ac61344271800301aa) (q (ReplayFast.packedGroup 6 0x94183831100320952012c003010a008c242840b09b6038c1b3802d025237cc27f837f0c4a1a8c05d401f910a36b200ec49313c2204c001861d059a0a8200bc003000a157c249801500260c44064801d003e283448780190182046400489f70cf6005c190401f800603cc2af8493002a00040428311091a007c48c801906f631f200fc0030192000404280c102ae07d408c80090cf600a46ff802506420754115832b0046102c2fd817e803b000c2af800509260004042801d016e262c45e88ad08f203040fa811911860894011837f045a13fc68f401d80061b1464d80010129004e0018005003a253c009865b11f600044a383dd02322564375801f001224f401385e9199221b443284790f4a29244a6802b006224fc11b82b50aca0a6430081de8063000c18c848d0816052407180090232000404283cf00aa030c0ee82350252074c07582e909fe026a015c0030002251c3758cc908f22534011865b0bd22194524886d0f4a1f04079894f12860abc1e88cbf19de08bc679893f096a1c7c05082370536061c3cd87b30222043c0b780d903c2069412d4027801224f416b82dd020e0c6200fc003003e332200ec0130cb600044a3801b08f2007c017894c803733240014013800623ec2af80c10002251c2db80c90232274c009800913c2009400bc22b004608b2009c0030d8a06aa007c493060900364a788850825001600180050d8a003c006894500023152006c00d0005003e001800f000a0004009400f800a003c18680030d8a251400080fe801b1b140008026800b0014006801d002e0a1c01c40178006000400b86c5003500760078dc1000a00346d680030a9600040608321012e165c115400f8002251c23e800e801b007420c800d0c3d00760008983001e225c00283510a96187c0648001018204640ad803d03c60fe2007c0030d8a00045c840058006003c4d78004801f000c002801d08ee1b2c000800f002e1b9a007c00308ee10643658001001e009600180010422030408c8157019207540158354803b000c00289af0006001423b84190d960004006800f8b421b9a006c0010422030408c8157001a03ec0ea802507a20174096834c801b00040064005801e01340078005003a000c0008085110a000c2d08c2f008e1bd200ec00f15320072016c0230ae1007600180010b42000c36580010037349c4a3400f800a002400d800f06a1006e0018001000a004e00489831991003e00080050012084406084390006008c08c815701f6032411680db00ba035c6e2400d823208440608034800b0c3400280030d96000409980fe800b000c3658001128e051c64d400180020f74000830900360014006800f00ae000c3088cc8801f000c0008013042a02340538203025e02d41718c95001e034a00dc005001a000400d83e70ece00e200dc00300121b1447d85b9135a015c4a7400d800a064c6d6400580020f740008309000600345468cc900020f9c00287671199001603080a7071a0a3c002400d801a187a009c08d00c2029c20580cf04421b7c24384d109c60c5c01982130d6e05340168aaa801b02340008079001a004c00e81c5051e0b6a009c21700f20234067848709a2138c10982aa801b0184053876706ea04c40b3844300810006006800100610036310800180260004001800d007e1b14022801b0086012c0048050808700341e58497007e0cbc280853b1262013c651401b8006006c0214045801a1064276806a8003004c00186cb001a00fc0008045009600242288051809a000c00485b100da0a34047404b892e36b403c805b01ea00a403d4045801a012c15680c70089012e0068051008b000c20c806b0162040424b81c7043a0a34415400180060034022800100870474021800d092e00fc1cb83ef01ce321412984a31945000600684511b860e5c2498000808b0924021c95700730a342af4001800207ca01bc22901ad004e0068013004313b4186401b801a0f2c245832f0a021ea417d804500d21ab4282845504260f9402185b30a6d004e00180210026006c66485f91121006e30f803f00360af403b80828037000c375801b004200e43658cbf1992214c00f8aa1051e09ec01b8b6f11660b5c27b86df164e2f14089884c8073000c2308cc880430034038829e8037004c01f84c706a1004e17f80030072047400681a3007e008402584d700362a6400684d707960f1c0d1808d007e01e40c68153070a0164029852705f60b8c2d481c90402004c2f8813880970f1c01181d102ea1ac42078201033a0bda010c003001a09242af8039023a068c01f86eb004212d426b801b057a1c4c4298aa116060b5c17c83c7011a01e41c285330641008600182490abe18dc37583c7011a008c0e881750d62103c1008021033a00b41c388fb044e04141eb82bd118100e600683c70492068c01f840b01c6012c01c81c11532000c365801f1806255a01cc0cf096a0884011855f0072006a025c3c70816038c0d183cb027a0cbc28087a904260bec30b4039851e22b400186eb057a32fc4298aa116060b5c1478d1f061a032c09f819d0401006e52288fb01f204e2006c01b001a00c603289588037006c01880030b721f3401c4047800616e4617846d00730a344a74031800600340188009007e131400d890f11f611b415e8039121a164c20080b909c2) (ReplayFast.packedGroup 5 0x1b080030002002c002894106d20a5a002c001001a029c102836112820e4c0048011000e118c3bc8061014e03b41ba80150182055c08c815b045a2c5c33d8543000a166c03781f6801b0d8400089a912820064005400986c20004102800d1b7200240608157038600a4195400d80020e7a005c00b0002173a005c36100022d1400480011202002c13f839e8017000c0008941001a0a5c2388cc9000600040048901001612441cf83d9001a250414b84710b6e03040148d4b185e019a005c001168a002a006c0010012000c4808101132d002e1b080090002240431780090002000c0808133132d0016001865b018203240ab815b0cf60ec406b80050102075c1c083f8801300040af4005806e000a000c005001213b40028099000a002c004800f1b5a000c0e083cb00020214118832105f609ec00682b8801f185400183cb0002021419082fb0826003609e80f080170024002802080130014004804900160024002828d000600340e086c5000202144a38615095233244a6847103b1003614680030dd6000404289571b6e278416b80630019002e17f8009800a002c00980090002006c23881768013000c000855f0012241c23880168013000c06484930182056c0078009023200a411283f503aa01bc1aa401380060004005844113161b1460180030002002c220898b0abe004c00bc5a1185d004e00280c1003a0c32005c0050026005c005801f121e09ec0ed401f80be000c3628001010a008c483801f09522432011c025000604640048027057a1bac1ee848d01e616c432d80010622008c20580e30292006c13d819f0ac200ac16b831907a2257416f82e1005a2dbc4328a4919e633bc5b9822f00ea1e04300818701160fec0378539041213fc0f58b3c805b000c07983110ac2067c246840b0292038c08c80090c6e196c000808509ee115c18a837f01be1a8c425802d10b61fdc12686010c0618243be849f167a155c0c08170805b33cc677822f0ef900ae001827b000205dc01182bd0dd616c431b86c516060b0c436886510d212d425d84c90f4a29243f587f7030e33bc5b9816f072a18043d8823512ba08cc14c803b01220864333836b0b19009e00183dd0b62196c3628001005e009c4eb8d251401009e32d802f062201cc012c009023d002e00b800b000616c436280010da5002e00180170b621b1400080250dce02dc00588c2804b009400283dd002e004c1838003000a121420580e30046000404286eb003602dc18686df0986189455688b509ee13fc0748b6f1a3e21941258a49040201d41334025800a004c13283dd0002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2477551 : (runProg 6 (evenMask 217) (s2477551,get4 s2477551 0) p2477551).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1.H1 := by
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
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
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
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
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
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
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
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
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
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
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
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
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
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
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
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
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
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
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3917 := (m.pairC 2 0 38 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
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
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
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
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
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
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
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
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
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
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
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
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 38 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h22 h28 h58 h60 h64 h80 h88 h90 h188
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2477551 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3712,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1121,Z4138,Z1121,Z1121⟩,(R u57 Z2067 57),Z2753⟩,⟨⟨(R u71 Z321 71),Z3905,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u60 (R u28 Z1401 28) 60),(R u60 Z2242 60),(R Z2910 u88 88)⟩,⟨⟨Z587,Z3984,Z587,Z587⟩,Z1594,Z2411,(R u121 Z3142 121)⟩,⟨⟨Z859,Z4054,Z859,Z859⟩,Z1857,Z2595,Z3328⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3763,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u71 Z1167 71),Z4157,(R u71 Z1167 71),(R u71 Z1167 71)⟩,(R Z2142 u58 58),Z2793⟩,⟨⟨(R u65 Z418 65),Z3928,(R u65 Z418 65),(R u65 Z418 65)⟩,Z1489,(R u37 Z2291 37),(R u121 Z2934 121)⟩,⟨⟨Z637,(R Z4001 u22 22),Z637,Z637⟩,(R (R (R Z1657 u80 80) u88 88) u92 92),(R Z2459 u64 64),Z3193⟩,⟨⟨(R Z916 u90 90),Z4072,(R Z916 u90 90),(R Z916 u90 90)⟩,(R u101 Z1898 101),Z2644,Z3469⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3829,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u121 Z1280 121),Z2170,Z2834⟩,⟨⟨Z473,Z3950,Z473,Z473⟩,Z1529,Z2342,Z2999⟩,⟨⟨(R Z699 u80 80),(R Z4019 u90 90),(R Z699 u80 80),(R Z699 u80 80)⟩,Z1750,(R Z2487 u80 80),(R Z3236 u64 64)⟩,⟨⟨Z970,Z4096,Z970,Z970⟩,(R u101 Z1940 101),(R u60 Z2661 60),Z3579⟩⟩,⟨⟨⟨Z284,Z3880,Z284,Z284⟩,Z1381,Z2223,Z2871⟩,⟨⟨Z525,Z3967,Z525,Z525⟩,Z1569,Z2371,(R Z3050 u124 124)⟩,⟨⟨(R Z754 u80 80),Z4036,(R Z754 u80 80),(R Z754 u80 80)⟩,Z1817,Z2557,Z3299⟩,⟨⟨(R (R Z1046 u5 5) u22 22),Z4117,(R (R Z1046 u5 5) u22 22),(R (R Z1046 u5 5) u22 22)⟩,Z2034,(R Z2697 u124 124),Z3656⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3718,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1125 u88 88),Z4142,(R Z1125 u88 88),(R Z1125 u88 88)⟩,Z2086,Z2767⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3910,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u28 Z1406 28),Z2253,(R u57 Z2921 57)⟩,⟨⟨(R (R Z597 u80 80) u92 92),Z3988,(R (R Z597 u80 80) u92 92),(R (R Z597 u80 80) u92 92)⟩,Z1600,Z2418,(R u121 Z3150 121)⟩,⟨⟨(R Z887 u22 22),Z4058,(R Z887 u22 22),(R Z887 u22 22)⟩,Z1867,Z2616,Z3341⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3780,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u71 Z1174 71),Z4163,(R u71 Z1174 71),(R u71 Z1174 71)⟩,Z2150,Z2797⟩,⟨⟨(R u65 Z427 65),Z3938,(R u65 Z427 65),(R u65 Z427 65)⟩,Z1497,(R u101 Z2311 101),(R u121 Z2938 121)⟩,⟨⟨(R Z651 u69 69),(R Z4006 u22 22),(R Z651 u69 69),(R Z651 u69 69)⟩,(R u37 (R u1 Z1677 1) 37),Z2463,Z3203⟩,⟨⟨Z944,Z4077,Z944,Z944⟩,(R u37 Z1906 37),Z2648,Z3500⟩⟩,⟨⟨⟨Z162,Z3840,Z162,Z162⟩,(R u28 Z1300 28),Z2193,Z2841⟩,⟨⟨Z484,Z3954,Z484,Z484⟩,Z1536,Z2349,(R u60 (R u57 Z3003 57) 60)⟩,⟨⟨(R Z704 u80 80),(R Z4023 u90 90),(R Z704 u80 80),(R Z704 u80 80)⟩,Z1755,(R u57 Z2497 57),Z3255⟩,⟨⟨(R u28 Z981 28),Z4104,(R u28 Z981 28),(R u28 Z981 28)⟩,(R u37 (R u7 Z1971 7) 37),(R u60 Z2667 60),Z3610⟩⟩,⟨⟨⟨Z289,Z3884,Z289,Z289⟩,(R Z1388 u92 92),Z2227,(R Z2885 u64 64)⟩,⟨⟨Z535,Z3971,Z535,Z535⟩,Z1580,Z2375,Z3105⟩,⟨⟨Z774,Z4040,Z774,Z774⟩,Z1821,(R Z2567 u58 58),Z3306⟩,⟨⟨Z1054,Z4123,Z1054,Z1054⟩,Z2051,(R u37 Z2703 37),Z3666⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3752,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1129,Z4147,Z1129,Z1129⟩,(R u121 Z2102 121),Z2781⟩,⟨⟨(R u7 Z344 7),Z3917,(R u7 Z344 7),(R u7 Z344 7)⟩,(R u60 (R u28 Z1412 28) 60),Z2260,(R u57 Z2926 57)⟩,⟨⟨Z605,Z3992,Z605,Z605⟩,Z1606,Z2430,(R (R Z3180 u58 58) u64 64)⟩,⟨⟨Z902,Z4064,Z902,Z902⟩,(R u37 Z1873 37),Z2623,Z3384⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3789,(R u65 Z71 65),(R u65 Z71 65)⟩,(R Z1203 u22 22),Z2156,Z2802⟩,⟨⟨Z436,(R Z3942 u90 90),Z436,Z436⟩,Z1506,(R u101 Z2322 101),(R u121 Z2942 121)⟩,⟨⟨Z678,(R Z4010 u22 22),Z678,Z678⟩,(R u101 (R u65 Z1704 65) 101),Z2473,Z3208⟩,⟨⟨Z950,Z4082,Z950,Z950⟩,(R u101 Z1932 101),(R u60 Z2652 60),Z3524⟩⟩,⟨⟨⟨Z182,Z3868,Z182,Z182⟩,(R u28 Z1342 28),Z2205,Z2853⟩,⟨⟨(R Z491 u90 90),Z3959,(R Z491 u90 90),(R Z491 u90 90)⟩,Z1546,Z2361,(R u57 Z3013 57)⟩,⟨⟨(R u7 Z723 7),(R Z4027 u90 90),(R u7 Z723 7),(R u7 Z723 7)⟩,Z1763,(R u121 Z2523 121),Z3260⟩,⟨⟨Z1012,Z4108,Z1012,Z1012⟩,(R u101 (R u71 Z1997 71) 101),Z2679,Z3633⟩⟩,⟨⟨⟨(R Z296 u69 69),Z3896,(R Z296 u69 69),(R Z296 u69 69)⟩,(R Z1392 u92 92),(R u60 Z2231 60),Z2891⟩,⟨⟨Z545,Z3975,Z545,Z545⟩,Z1584,Z2379,(R u57 Z3112 57)⟩,⟨⟨(R u1 Z817 1),Z4044,(R u1 Z817 1),(R u1 Z817 1)⟩,Z1842,Z2586,(R Z3313 u124 124)⟩,⟨⟨Z1064,Z4129,Z1064,Z1064⟩,Z2055,(R u101 Z2729 101),Z3690⟩⟩⟩,⟨⟨⟨⟨Z35,Z3758,Z35,Z35⟩,⟨(R u7 Z1141 7),Z4152,(R u7 Z1141 7),(R u7 Z1141 7)⟩,Z2117,Z2788⟩,⟨⟨(R (R Z386 u80 80) u88 88),Z3921,(R (R Z386 u80 80) u88 88),(R (R Z386 u80 80) u88 88)⟩,Z1469,(R Z2270 u124 124),(R u121 Z2930 121)⟩,⟨⟨Z628,Z3997,Z628,Z628⟩,(R (R (R Z1653 u80 80) u88 88) u92 92),Z2436,Z3186⟩,⟨⟨(R Z911 u90 90),Z4068,(R Z911 u90 90),(R Z911 u90 90)⟩,(R u101 Z1890 101),Z2639,Z3425⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3820,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u121 Z1274 121),Z2166,Z2813⟩,⟨⟨Z459,Z3946,Z459,Z459⟩,Z1513,Z2332,(R u121 Z2977 121)⟩,⟨⟨Z695,(R Z4015 u22 22),Z695,Z695⟩,Z1728,(R Z2483 u80 80),(R Z3232 u64 64)⟩,⟨⟨Z961,Z4088,Z961,Z961⟩,(R u101 Z1936 101),(R u60 Z2656 60),Z3563⟩⟩,⟨⟨⟨Z186,Z3876,Z186,Z186⟩,(R u28 Z1347 28),Z2219,Z2858⟩,⟨⟨Z515,Z3963,Z515,Z515⟩,Z1557,Z2367,(R u121 Z3038 121)⟩,⟨⟨(R u71 Z746 71),(R Z4032 u90 90),(R u71 Z746 71),(R u71 Z746 71)⟩,Z1788,Z2541,Z3292⟩,⟨⟨(R Z1020 u92 92),Z4113,(R Z1020 u92 92),(R Z1020 u92 92)⟩,Z2025,Z2686,Z3645⟩⟩,⟨⟨⟨(R u7 Z316 7),(R Z3901 u22 22),(R u7 Z316 7),(R u7 Z316 7)⟩,(R u28 Z1397 28),(R u60 Z2237 60),Z2906⟩,⟨⟨(R u28 Z558 28),(R Z3980 u22 22),(R u28 Z558 28),(R u28 Z558 28)⟩,Z1589,Z2388,(R u121 Z3132 121)⟩,⟨⟨(R u65 Z845 65),Z4049,(R u65 Z845 65),(R u65 Z845 65)⟩,Z1850,Z2591,Z3321⟩,⟨⟨Z1108,Z4133,Z1108,Z1108⟩,Z2059,(R u101 Z2738 101),Z3701⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3713,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z1122,Z4139,Z1122,Z1122⟩,(R u57 Z2070 57),Z2755⟩,⟨⟨(R u71 Z327 71),Z3906,(R u71 Z327 71),(R u71 Z327 71)⟩,(R u60 (R u28 Z1403 28) 60),(R u60 Z2243 60),(R Z2911 u88 88)⟩,⟨⟨(R (R Z593 u80 80) u92 92),Z3985,(R (R Z593 u80 80) u92 92),(R (R Z593 u80 80) u92 92)⟩,Z1595,Z2412,(R u121 Z3143 121)⟩,⟨⟨Z864,Z4055,Z864,Z864⟩,Z1864,Z2597,Z3333⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3775,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u71 Z1169 71),Z4158,(R u71 Z1169 71),(R u71 Z1169 71)⟩,(R Z2143 u58 58),Z2794⟩,⟨⟨(R u65 Z421 65),Z3930,(R u65 Z421 65),(R u65 Z421 65)⟩,Z1494,(R u101 Z2304 101),(R u121 Z2935 121)⟩,⟨⟨Z638,(R Z4002 u22 22),Z638,Z638⟩,(R (R (R Z1658 u80 80) u88 88) u92 92),(R Z2460 u64 64),Z3194⟩,⟨⟨Z917,Z4073,Z917,Z917⟩,(R u101 Z1899 101),Z2645,Z3472⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3830,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R Z1282 u90 90),Z2172,Z2836⟩,⟨⟨Z477,Z3951,Z477,Z477⟩,Z1530,Z2343,(R u60 (R u57 Z3000 57) 60)⟩,⟨⟨(R Z700 u80 80),(R Z4020 u90 90),(R Z700 u80 80),(R Z700 u80 80)⟩,Z1752,Z2488,Z3246⟩,⟨⟨(R u28 Z972 28),Z4100,(R u28 Z972 28),(R u28 Z972 28)⟩,(R u101 Z1941 101),(R u60 Z2662 60),Z3589⟩⟩,⟨⟨⟨Z285,Z3881,Z285,Z285⟩,Z1384,Z2224,(R Z2880 u64 64)⟩,⟨⟨Z526,Z3968,Z526,Z526⟩,Z1571,Z2372,(R u60 (R u28 Z3062 28) 60)⟩,⟨⟨Z762,Z4037,Z762,Z762⟩,Z1818,(R Z2562 u58 58),Z3300⟩,⟨⟨Z1050,Z4119,Z1050,Z1050⟩,Z2035,(R Z2698 u124 124),Z3661⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3719,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1126 u88 88),Z4143,(R Z1126 u88 88),(R Z1126 u88 88)⟩,(R u121 Z2093 121),(R Z2776 u22 22)⟩,⟨⟨Z334,Z3913,Z334,Z334⟩,(R u60 (R u28 Z1407 28) 60),Z2254,(R u57 Z2923 57)⟩,⟨⟨(R (R Z598 u80 80) u92 92),Z3989,(R (R Z598 u80 80) u92 92),(R (R Z598 u80 80) u92 92)⟩,Z1603,Z2420,Z3158⟩,⟨⟨Z891,Z4059,Z891,Z891⟩,Z1868,Z2618,Z3357⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3784,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u71 Z1175 71),Z4164,(R u71 Z1175 71),(R u71 Z1175 71)⟩,Z2152,Z2798⟩,⟨⟨(R u65 Z428 65),Z3939,(R u65 Z428 65),(R u65 Z428 65)⟩,Z1498,(R u101 Z2313 101),(R u121 Z2939 121)⟩,⟨⟨Z652,(R Z4007 u22 22),Z652,Z652⟩,(R u101 (R u65 Z1692 65) 101),Z2464,Z3205⟩,⟨⟨Z945,Z4078,Z945,Z945⟩,(R u37 Z1910 37),(R u60 Z2649 60),Z3505⟩⟩,⟨⟨⟨Z178,Z3854,Z178,Z178⟩,(R u28 Z1302 28),Z2194,Z2843⟩,⟨⟨(R Z487 u90 90),Z3955,(R Z487 u90 90),(R Z487 u90 90)⟩,Z1540,Z2356,(R u57 Z3010 57)⟩,⟨⟨(R u7 Z710 7),(R Z4024 u90 90),(R u7 Z710 7),(R u7 Z710 7)⟩,Z1758,(R u57 Z2503 57),Z3257⟩,⟨⟨Z999,Z4105,Z999,Z999⟩,(R u37 (R u7 Z1973 7) 37),Z2674,Z3613⟩⟩,⟨⟨⟨Z290,Z3885,Z290,Z290⟩,(R Z1389 u92 92),Z2228,Z2886⟩,⟨⟨Z538,Z3972,Z538,Z538⟩,Z1581,Z2376,(R u57 Z3106 57)⟩,⟨⟨Z779,Z4041,Z779,Z779⟩,Z1823,Z2578,Z3310⟩,⟨⟨Z1056,Z4124,Z1056,Z1056⟩,Z2052,(R u37 Z2712 37),Z3668⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3754,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u7 Z1132 7),Z4148,(R u7 Z1132 7),(R u7 Z1132 7)⟩,(R u121 Z2106 121),Z2783⟩,⟨⟨(R u71 Z361 71),Z3918,(R u71 Z361 71),(R u71 Z361 71)⟩,(R u60 (R u28 Z1413 28) 60),Z2262,(R u57 Z2927 57)⟩,⟨⟨Z609,Z3993,Z609,Z609⟩,(R u28 Z1607 28),Z2432,(R (R Z3181 u58 58) u64 64)⟩,⟨⟨Z903,Z4065,Z903,Z903⟩,(R u37 Z1880 37),Z2624,Z3385⟩⟩,⟨⟨⟨Z87,Z3791,Z87,Z87⟩,(R u57 Z1239 57),Z2161,Z2806⟩,⟨⟨Z440,Z3943,Z440,Z440⟩,Z1507,Z2325,(R u121 Z2943 121)⟩,⟨⟨Z685,(R Z4011 u22 22),Z685,Z685⟩,Z1712,Z2475,Z3209⟩,⟨⟨Z952,Z4083,Z952,Z952⟩,(R u101 Z1933 101),Z2653,Z3525⟩⟩,⟨⟨⟨Z183,Z3873,Z183,Z183⟩,(R u28 Z1343 28),Z2214,Z2855⟩,⟨⟨(R Z492 u90 90),Z3960,(R Z492 u90 90),(R Z492 u90 90)⟩,(R Z1549 u90 90),Z2362,(R u57 Z3014 57)⟩,⟨⟨(R u7 Z725 7),(R Z4028 u90 90),(R u7 Z725 7),(R u7 Z725 7)⟩,Z1765,(R u121 Z2525 121),Z3261⟩,⟨⟨(R (R Z1017 u88 88) u92 92),Z4109,(R (R Z1017 u88 88) u92 92),(R (R Z1017 u88 88) u92 92)⟩,(R u101 (R u71 Z1999 71) 101),Z2680,Z3635⟩⟩,⟨⟨⟨(R Z298 u69 69),Z3898,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1393,(R u60 Z2233 60),Z2896⟩,⟨⟨Z546,Z3976,Z546,Z546⟩,Z1585,Z2380,(R u57 Z3116 57)⟩,⟨⟨(R u1 Z821 1),Z4045,(R u1 Z821 1),(R u1 Z821 1)⟩,Z1843,Z2588,(R Z3315 u124 124)⟩,⟨⟨(R Z1072 u69 69),Z4130,(R Z1072 u69 69),(R Z1072 u69 69)⟩,Z2056,(R u101 Z2732 101),Z3691⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3759,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u7 Z1145 7),Z4153,(R u7 Z1145 7),(R u7 Z1145 7)⟩,(R Z2138 u58 58),Z2790⟩,⟨⟨Z387,Z3922,Z387,Z387⟩,Z1470,(R Z2272 u124 124),(R u121 Z2931 121)⟩,⟨⟨Z631,Z3998,Z631,Z631⟩,(R (R Z1654 u88 88) u92 92),Z2440,Z3187⟩,⟨⟨(R Z912 u90 90),Z4069,(R Z912 u90 90),(R Z912 u90 90)⟩,(R u101 Z1891 101),Z2641,Z3430⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3823,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u121 Z1276 121),Z2167,Z2815⟩,⟨⟨Z460,Z3947,Z460,Z460⟩,Z1516,Z2339,(R u121 Z2978 121)⟩,⟨⟨Z696,(R Z4016 u22 22),Z696,Z696⟩,Z1734,(R Z2484 u80 80),(R Z3233 u64 64)⟩,⟨⟨Z964,Z4090,Z964,Z964⟩,(R u101 Z1937 101),(R u60 Z2658 60),Z3566⟩⟩,⟨⟨⟨Z187,Z3877,Z187,Z187⟩,Z1367,Z2220,Z2859⟩,⟨⟨Z520,Z3964,Z520,Z520⟩,Z1560,Z2368,(R u121 Z3039 121)⟩,⟨⟨(R u71 Z748 71),(R Z4033 u90 90),(R u71 Z748 71),(R u71 Z748 71)⟩,Z1799,Z2544,Z3293⟩,⟨⟨(R (R Z1021 u88 88) u92 92),Z4114,(R (R Z1021 u88 88) u92 92),(R (R Z1021 u88 88) u92 92)⟩,Z2028,Z2689,Z3651⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),(R Z3902 u22 22),(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R u60 (R u28 Z1398 28) 60),(R u60 Z2239 60),(R Z2907 u88 88)⟩,⟨⟨Z574,(R Z3981 u90 90),Z574,Z574⟩,Z1590,Z2392,(R u121 Z3136 121)⟩,⟨⟨(R u65 Z849 65),Z4050,(R u65 Z849 65),(R u65 Z849 65)⟩,Z1853,Z2592,Z3322⟩,⟨⟨Z1112,Z4134,Z1112,Z1112⟩,Z2060,(R u101 Z2740 101),Z3707⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3715,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1123 u88 88),Z4140,(R Z1123 u88 88),(R Z1123 u88 88)⟩,(R u57 Z2074 57),Z2758⟩,⟨⟨(R u71 Z328 71),Z3908,(R u71 Z328 71),(R u71 Z328 71)⟩,(R u60 (R u28 Z1404 28) 60),Z2250,(R u57 Z2919 57)⟩,⟨⟨(R (R Z595 u80 80) u92 92),Z3986,(R (R Z595 u80 80) u92 92),(R (R Z595 u80 80) u92 92)⟩,Z1597,Z2414,(R u121 Z3144 121)⟩,⟨⟨Z873,Z4056,Z873,Z873⟩,Z1865,Z2600,Z3337⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3776,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u71 Z1171 71),Z4160,(R u71 Z1171 71),(R u71 Z1171 71)⟩,Z2144,Z2795⟩,⟨⟨(R u65 Z422 65),Z3932,(R u65 Z422 65),(R u65 Z422 65)⟩,Z1495,(R u101 Z2307 101),(R u121 Z2936 121)⟩,⟨⟨(R Z647 u69 69),(R Z4004 u22 22),(R Z647 u69 69),(R Z647 u69 69)⟩,(R u37 (R u1 Z1666 1) 37),(R Z2461 u64 64),Z3197⟩,⟨⟨Z935,Z4074,Z935,Z935⟩,(R u101 Z1901 101),Z2646,Z3488⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3833,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u28 Z1291 28),Z2175,Z2837⟩,⟨⟨Z479,Z3952,Z479,Z479⟩,Z1534,Z2345,(R u60 (R u57 Z3001 57) 60)⟩,⟨⟨(R Z701 u80 80),(R Z4021 u90 90),(R Z701 u80 80),(R Z701 u80 80)⟩,Z1753,(R u57 Z2490 57),Z3247⟩,⟨⟨Z973,Z4102,Z973,Z973⟩,Z1958,(R u60 Z2664 60),Z3591⟩⟩,⟨⟨⟨Z287,Z3882,Z287,Z287⟩,Z1385,Z2225,(R Z2881 u64 64)⟩,⟨⟨Z529,Z3969,Z529,Z529⟩,Z1572,Z2373,(R u60 (R u28 Z3072 28) 60)⟩,⟨⟨Z771,Z4038,Z771,Z771⟩,Z1819,(R Z2563 u58 58),Z3304⟩,⟨⟨Z1051,Z4120,Z1051,Z1051⟩,Z2048,(R Z2699 u124 124),Z3663⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3721,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1127,Z4145,Z1127,Z1127⟩,(R u121 Z2096 121),(R Z2778 u22 22)⟩,⟨⟨(R u7 Z341 7),Z3914,(R u7 Z341 7),(R u7 Z341 7)⟩,(R u60 (R u28 Z1409 28) 60),Z2256,(R u57 Z2924 57)⟩,⟨⟨Z599,Z3990,Z599,Z599⟩,Z1604,Z2424,Z3178⟩,⟨⟨Z894,Z4060,Z894,Z894⟩,Z1869,Z2619,Z3359⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3786,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1177 u88 88),Z4167,(R Z1177 u88 88),(R Z1177 u88 88)⟩,Z2154,Z2799⟩,⟨⟨(R u65 Z430 65),Z3940,(R u65 Z430 65),(R u65 Z430 65)⟩,Z1499,(R u101 Z2317 101),(R u121 Z2940 121)⟩,⟨⟨Z664,(R Z4008 u22 22),Z664,Z664⟩,(R u101 (R u65 Z1698 65) 101),Z2466,Z3206⟩,⟨⟨Z947,Z4080,Z947,Z947⟩,(R u37 Z1911 37),Z2650,Z3519⟩⟩,⟨⟨⟨Z179,Z3861,Z179,Z179⟩,(R Z1313 u58 58),Z2195,Z2845⟩,⟨⟨(R Z489 u90 90),Z3956,(R Z489 u90 90),(R Z489 u90 90)⟩,Z1541,Z2358,(R u57 Z3011 57)⟩,⟨⟨(R u7 Z720 7),(R Z4025 u90 90),(R u7 Z720 7),(R u7 Z720 7)⟩,Z1760,(R u121 Z2516 121),Z3258⟩,⟨⟨Z1000,Z4106,Z1000,Z1000⟩,(R u37 (R u7 Z1974 7) 37),Z2676,Z3620⟩⟩,⟨⟨⟨Z293,Z3886,Z293,Z293⟩,(R Z1390 u92 92),(R u60 Z2229 60),Z2887⟩,⟨⟨Z540,Z3973,Z540,Z540⟩,Z1582,Z2377,(R u57 Z3110 57)⟩,⟨⟨Z783,Z4042,Z783,Z783⟩,Z1824,Z2579,(R Z3311 u124 124)⟩,⟨⟨Z1058,Z4125,Z1058,Z1058⟩,Z2053,(R u37 Z2716 37),Z3670⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3756,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u7 Z1135 7),Z4149,(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R u121 Z2109 121),Z2784⟩,⟨⟨(R u71 Z364 71),Z3919,(R u71 Z364 71),(R u71 Z364 71)⟩,(R u60 (R u28 Z1414 28) 60),Z2264,(R u57 Z2928 57)⟩,⟨⟨(R Z621 u5 5),Z3994,(R Z621 u5 5),(R Z621 u5 5)⟩,(R u28 Z1612 28),Z2434,(R Z3183 u58 58)⟩,⟨⟨Z906,Z4066,Z906,Z906⟩,(R u37 (R Z1888 u5 5) 37),Z2627,Z3386⟩⟩,⟨⟨⟨Z88,Z3811,Z88,Z88⟩,(R u57 Z1242 57),Z2164,Z2808⟩,⟨⟨Z452,Z3944,Z452,Z452⟩,Z1510,Z2329,(R u121 Z2944 121)⟩,⟨⟨Z687,(R Z4012 u22 22),Z687,Z687⟩,Z1724,Z2478,Z3210⟩,⟨⟨Z954,Z4084,Z954,Z954⟩,(R u101 Z1934 101),Z2654,Z3545⟩⟩,⟨⟨⟨Z184,Z3874,Z184,Z184⟩,(R u28 Z1344 28),Z2217,Z2856⟩,⟨⟨Z493,(R Z3961 u22 22),Z493,Z493⟩,(R Z1551 u90 90),Z2365,(R u121 Z3036 121)⟩,⟨⟨(R u71 Z742 71),(R Z4029 u90 90),(R u71 Z742 71),(R u71 Z742 71)⟩,Z1773,(R u121 Z2529 121),Z3262⟩,⟨⟨(R (R Z1018 u88 88) u92 92),Z4110,(R (R Z1018 u88 88) u92 92),(R (R Z1018 u88 88) u92 92)⟩,(R u101 (R u71 Z2000 71) 101),Z2683,Z3642⟩⟩,⟨⟨⟨(R u7 Z306 7),Z3899,(R u7 Z306 7),(R u7 Z306 7)⟩,(R u28 Z1395 28),Z2234,Z2899⟩,⟨⟨(R u28 Z549 28),Z3978,(R u28 Z549 28),(R u28 Z549 28)⟩,Z1586,Z2381,(R u57 Z3117 57)⟩,⟨⟨(R u65 Z840 65),Z4046,(R u65 Z840 65),(R u65 Z840 65)⟩,Z1845,Z2589,(R Z3316 u124 124)⟩,⟨⟨(R Z1073 u69 69),Z4131,(R Z1073 u69 69),(R Z1073 u69 69)⟩,Z2057,(R u101 Z2734 101),Z3696⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3760,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u7 Z1148 7),Z4154,(R u7 Z1148 7),(R u7 Z1148 7)⟩,(R Z2140 u58 58),Z2791⟩,⟨⟨(R u1 Z398 1),Z3924,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1473,(R Z2273 u124 124),(R u121 Z2932 121)⟩,⟨⟨Z632,(R (R Z3999 u22 22) u90 90),Z632,Z632⟩,(R (R Z1655 u80 80) u92 92),(R Z2456 u64 64),Z3188⟩,⟨⟨(R Z914 u90 90),Z4070,(R Z914 u90 90),(R Z914 u90 90)⟩,(R u101 Z1892 101),Z2642,Z3443⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3826,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u121 Z1277 121),Z2168,Z2829⟩,⟨⟨Z467,Z3948,Z467,Z467⟩,Z1519,Z2340,(R u121 Z2980 121)⟩,⟨⟨Z697,(R Z4017 u90 90),Z697,Z697⟩,Z1735,(R Z2485 u80 80),(R Z3234 u64 64)⟩,⟨⟨Z966,Z4092,Z966,Z966⟩,(R u101 Z1938 101),Z2659,Z3569⟩⟩,⟨⟨⟨Z189,Z3878,Z189,Z189⟩,Z1378,Z2221,Z2862⟩,⟨⟨Z522,Z3965,Z522,Z522⟩,Z1566,Z2369,(R u121 Z3040 121)⟩,⟨⟨(R u71 Z749 71),Z4034,(R u71 Z749 71),(R u71 Z749 71)⟩,Z1813,Z2545,Z3294⟩,⟨⟨(R (R Z1022 u88 88) u92 92),Z4115,(R (R Z1022 u88 88) u92 92),(R (R Z1022 u88 88) u92 92)⟩,Z2031,Z2692,Z3652⟩⟩,⟨⟨⟨(R u71 Z319 71),(R Z3903 u90 90),(R u71 Z319 71),(R u71 Z319 71)⟩,(R u28 Z1399 28),(R u60 Z2240 60),(R Z2908 u88 88)⟩,⟨⟨Z576,Z3982,Z576,Z576⟩,Z1591,Z2404,(R u121 Z3137 121)⟩,⟨⟨(R u65 Z851 65),Z4052,(R u65 Z851 65),(R u65 Z851 65)⟩,Z1854,Z2593,Z3324⟩,⟨⟨Z1119,Z4135,Z1119,Z1119⟩,Z2061,(R u101 Z2742 101),Z3708⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3716,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1124 u88 88),Z4141,(R Z1124 u88 88),(R Z1124 u88 88)⟩,(R u57 Z2080 57),Z2764⟩,⟨⟨(R u71 Z330 71),Z3909,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u28 Z1405 28),Z2251,(R u57 Z2920 57)⟩,⟨⟨(R Z596 u92 92),Z3987,(R Z596 u92 92),(R Z596 u92 92)⟩,Z1598,Z2415,(R u121 Z3149 121)⟩,⟨⟨Z884,Z4057,Z884,Z884⟩,Z1866,Z2615,Z3339⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3778,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u71 Z1172 71),Z4161,(R u71 Z1172 71),(R u71 Z1172 71)⟩,Z2148,Z2796⟩,⟨⟨(R u65 Z424 65),Z3936,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1496,(R u101 Z2310 101),(R u121 Z2937 121)⟩,⟨⟨(R Z649 u69 69),(R Z4005 u22 22),(R Z649 u69 69),(R Z649 u69 69)⟩,(R u37 (R u1 Z1672 1) 37),Z2462,Z3199⟩,⟨⟨Z938,Z4075,Z938,Z938⟩,(R u101 (R Z1904 u69 69) 101),Z2647,Z3498⟩⟩,⟨⟨⟨Z141,Z3835,Z141,Z141⟩,(R u28 Z1299 28),Z2191,Z2839⟩,⟨⟨Z481,Z3953,Z481,Z481⟩,Z1535,Z2348,(R u60 (R u57 Z3002 57) 60)⟩,⟨⟨(R Z702 u80 80),(R Z4022 u90 90),(R Z702 u80 80),(R Z702 u80 80)⟩,Z1754,(R u57 Z2493 57),Z3252⟩,⟨⟨(R u28 Z975 28),Z4103,(R u28 Z975 28),(R u28 Z975 28)⟩,(R u37 (R u7 Z1962 7) 37),(R u60 Z2665 60),Z3596⟩⟩,⟨⟨⟨Z288,Z3883,Z288,Z288⟩,Z1387,(R u60 Z2226 60),(R Z2884 u64 64)⟩,⟨⟨Z531,Z3970,Z531,Z531⟩,Z1574,Z2374,(R (R (R u60 (R Z3073 u58 58) 60) u64 64) u188 188)⟩,⟨⟨Z773,Z4039,Z773,Z773⟩,Z1820,(R Z2565 u58 58),Z3305⟩,⟨⟨Z1053,Z4121,Z1053,Z1053⟩,Z2050,Z2700,Z3665⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3722,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1128 u88 88),Z4146,(R Z1128 u88 88),(R Z1128 u88 88)⟩,(R u121 Z2100 121),Z2780⟩,⟨⟨(R u7 Z343 7),Z3916,(R u7 Z343 7),(R u7 Z343 7)⟩,(R u60 (R u28 Z1410 28) 60),Z2258,(R u57 Z2925 57)⟩,⟨⟨Z602,Z3991,Z602,Z602⟩,Z1605,Z2427,(R (R Z3179 u58 58) u64 64)⟩,⟨⟨Z897,Z4061,Z897,Z897⟩,Z1870,Z2620,Z3382⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3787,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1200,Z2155,Z2800⟩,⟨⟨(R u65 Z431 65),(R Z3941 u22 22),(R u65 Z431 65),(R u65 Z431 65)⟩,Z1500,(R u101 Z2320 101),(R u121 Z2941 121)⟩,⟨⟨Z671,(R Z4009 u22 22),Z671,Z671⟩,(R u101 (R u65 Z1703 65) 101),Z2472,Z3207⟩,⟨⟨Z948,Z4081,Z948,Z948⟩,(R u37 Z1913 37),Z2651,Z3521⟩⟩,⟨⟨⟨Z181,Z3866,Z181,Z181⟩,Z1341,Z2201,Z2850⟩,⟨⟨(R Z490 u90 90),Z3958,(R Z490 u90 90),(R Z490 u90 90)⟩,Z1542,Z2359,(R u57 Z3012 57)⟩,⟨⟨(R u7 Z722 7),(R Z4026 u90 90),(R u7 Z722 7),(R u7 Z722 7)⟩,Z1761,(R u121 Z2519 121),Z3259⟩,⟨⟨Z1006,Z4107,Z1006,Z1006⟩,(R u101 (R u71 Z1988 71) 101),Z2677,Z3632⟩⟩,⟨⟨⟨(R Z295 u69 69),Z3895,(R Z295 u69 69),(R Z295 u69 69)⟩,(R Z1391 u92 92),Z2230,Z2888⟩,⟨⟨Z541,Z3974,Z541,Z541⟩,Z1583,Z2378,(R u57 Z3111 57)⟩,⟨⟨Z811,Z4043,Z811,Z811⟩,Z1839,Z2580,(R Z3312 u124 124)⟩,⟨⟨Z1062,Z4128,Z1062,Z1062⟩,Z2054,(R u37 Z2719 37),Z3689⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3757,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u7 Z1139 7),Z4151,(R u7 Z1139 7),(R u7 Z1139 7)⟩,Z2112,Z2786⟩,⟨⟨(R u71 Z367 71),Z3920,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1447,Z2267,(R (R u57 Z2929 57) u58 58)⟩,⟨⟨Z626,Z3995,Z626,Z626⟩,Z1636,Z2435,(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z909,Z4067,Z909,Z909⟩,(R u101 Z1889 101),Z2630,Z3390⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3816,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u57 Z1248 57),Z2165,Z2811⟩,⟨⟨Z453,Z3945,Z453,Z453⟩,Z1512,Z2330,(R u121 Z2945 121)⟩,⟨⟨Z688,(R Z4013 u22 22),Z688,Z688⟩,Z1726,Z2482,Z3211⟩,⟨⟨Z958,Z4086,Z958,Z958⟩,(R u101 Z1935 101),(R u60 Z2655 60),Z3551⟩⟩,⟨⟨⟨Z185,Z3875,Z185,Z185⟩,(R u28 Z1346 28),Z2218,Z2857⟩,⟨⟨Z514,(R Z3962 u90 90),Z514,Z514⟩,Z1553,Z2366,(R u121 Z3037 121)⟩,⟨⟨(R u71 Z745 71),(R Z4030 u90 90),(R u71 Z745 71),(R u71 Z745 71)⟩,Z1787,(R u121 Z2532 121),Z3263⟩,⟨⟨(R Z1019 u88 88),Z4112,(R Z1019 u88 88),(R Z1019 u88 88)⟩,Z2011,Z2685,Z3644⟩⟩,⟨⟨⟨(R u7 Z315 7),Z3900,(R u7 Z315 7),(R u7 Z315 7)⟩,(R u28 Z1396 28),(R u60 Z2235 60),Z2902⟩,⟨⟨(R u28 Z552 28),Z3979,(R u28 Z552 28),(R u28 Z552 28)⟩,Z1588,Z2382,(R u57 Z3118 57)⟩,⟨⟨(R u65 Z843 65),Z4048,(R u65 Z843 65),(R u65 Z843 65)⟩,Z1849,Z2590,Z3317⟩,⟨⟨(R Z1075 u69 69),Z4132,(R Z1075 u69 69),(R Z1075 u69 69)⟩,Z2058,(R u101 Z2736 101),Z3699⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3762,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u7 Z1149 7),Z4156,(R u7 Z1149 7),(R u7 Z1149 7)⟩,(R Z2141 u58 58),Z2792⟩,⟨⟨(R u65 Z415 65),Z3926,(R u65 Z415 65),(R u65 Z415 65)⟩,Z1487,Z2276,(R u121 Z2933 121)⟩,⟨⟨Z635,(R Z4000 u22 22),Z635,Z635⟩,(R (R Z1656 u80 80) u88 88),(R Z2458 u64 64),Z3192⟩,⟨⟨(R Z915 u90 90),Z4071,(R Z915 u90 90),(R Z915 u90 90)⟩,(R u101 Z1895 101),Z2643,Z3458⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3827,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u121 Z1279 121),Z2169,Z2833⟩,⟨⟨Z470,Z3949,Z470,Z470⟩,Z1528,Z2341,(R (R Z2998 u90 90) u124 124)⟩,⟨⟨Z698,(R Z4018 u90 90),Z698,Z698⟩,Z1749,(R Z2486 u80 80),(R Z3235 u64 64)⟩,⟨⟨Z969,Z4094,Z969,Z969⟩,(R u101 Z1939 101),Z2660,Z3570⟩⟩,⟨⟨⟨Z247,Z3879,Z247,Z247⟩,Z1379,Z2222,Z2865⟩,⟨⟨Z523,Z3966,Z523,Z523⟩,Z1568,Z2370,(R u121 Z3041 121)⟩,⟨⟨(R u71 Z751 71),Z4035,(R u71 Z751 71),(R u71 Z751 71)⟩,Z1814,Z2548,Z3298⟩,⟨⟨Z1023,Z4116,Z1023,Z1023⟩,Z2033,(R Z2694 u124 124),Z3654⟩⟩,⟨⟨⟨(R u71 Z320 71),(R Z3904 u90 90),(R u71 Z320 71),(R u71 Z320 71)⟩,(R u28 Z1400 28),Z2241,(R Z2909 u88 88)⟩,⟨⟨Z581,Z3983,Z581,Z581⟩,Z1592,Z2409,(R u121 Z3138 121)⟩,⟨⟨(R u65 Z853 65),Z4053,(R u65 Z853 65),(R u65 Z853 65)⟩,Z1856,Z2594,Z3325⟩,⟨⟨Z1120,Z4136,Z1120,Z1120⟩,Z2064,Z2748,Z3710⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2477551 ok2477551)
