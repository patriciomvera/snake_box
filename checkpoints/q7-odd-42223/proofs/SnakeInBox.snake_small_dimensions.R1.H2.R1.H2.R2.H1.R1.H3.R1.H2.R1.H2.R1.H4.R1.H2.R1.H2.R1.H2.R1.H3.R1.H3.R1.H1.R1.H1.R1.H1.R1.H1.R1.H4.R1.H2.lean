import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s2444683 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 105015911211163) (lf 1040471) (lf 9518817198302440767492)) (node (lf 10268876933) (lf 14027432133) (lf 3211601) (lf 10268876933)) (node (lf 15100813457) (lf 1826911) (lf 94568469331996) (lf 15100813457)) (node (lf 97318390292621) (lf 8855486620552901755048) (lf 136351656640566) (lf 97318390292621))) (node (node (lf 1237127) (lf 12819325103) (lf 2072812) (lf 1237127)) (node (lf 84628054144109948558278664) (lf 62128917192781) (lf 3506545) (lf 84628054144109948558278664)) (node (lf 95119098552483) (lf 1603340847951945764) (lf 100066832859176) (lf 95119098552483)) (node (lf 16040452263) (lf 132507057873125) (lf 13422477384) (lf 16040452263))) (node (node (lf 95118293049477) (lf 12752191648) (lf 3195149) (lf 95118293049477)) (node (lf 88521223397525) (lf 120960776175764) (lf 11543830572) (lf 88521223397525)) (node (lf 30239321546787) (lf 57731273498697) (lf 109962706092076) (lf 30239321546787)) (node (lf 169328347742228) (lf 9298240007368016167084) (lf 15301640278) (lf 169328347742228))) (node (node (lf 14026940557) (lf 1630279) (lf 3522857) (lf 14026940557)) (node (lf 12819095703) (lf 136903761928345) (lf 16912539772) (lf 12819095703)) (node (lf 97318121824421) (lf 132506789404901) (lf 123157382692916) (lf 97318121824421)) (node (lf 136901614297269) (lf 1974385) (lf 139653278580836) (lf 136901614297269)))) (node (node (node (lf 10872733828) (lf 12550750362) (lf 712759) (lf 10872733828)) (node (lf 12147990677) (lf 13758931085) (lf 3490145) (lf 12147990677)) (node (lf 11476967587) (lf 123160269275294) (lf 109961632350236) (lf 11476967587)) (node (lf 1062946280693907596) (lf 15906726059) (lf 13893058618) (lf 1062946280693907596))) (node (node (lf 22541666230281) (lf 12819292319) (lf 2089087) (lf 22541666230281)) (node (lf 10330573015638421438472) (lf 123709085556937) (lf 3449251) (lf 10330573015638421438472)) (node (lf 125906229436579) (lf 129757943210148) (lf 11274993704) (lf 125906229436579)) (node (lf 62125695672361) (lf 130307900350637) (lf 136352864600136) (lf 62125695672361))) (node (node (lf 647185) (lf 565315) (lf 3424537) (lf 647185)) (node (lf 990879889489084564) (lf 66526426882073) (lf 12483354682) (lf 990879889489084564)) (node (lf 100616656707747) (lf 62129454243881) (lf 125355869110316) (lf 100616656707747)) (node (lf 101167217803412) (lf 62129856929839) (lf 16912449622) (lf 101167217803412))) (node (node (lf 14027202705) (lf 1646665) (lf 3350935) (lf 14027202705)) (node (lf 53328528793625) (lf 68725987057755) (lf 94568200896536) (lf 53328528793625)) (node (lf 8560118009301034123400) (lf 136905372803303) (lf 136351522422836) (lf 8560118009301034123400)) (node (lf 101717107875993) (lf 13577312605488242360368) (lf 139653412798566) (lf 101717107875993)))) (node (node (node (lf 13221601413) (lf 3959791645) (lf 16712007896) (lf 13221601413)) (node (lf 47830433718291) (lf 663631) (lf 3424613) (lf 47830433718291)) (node (lf 24741763391523) (lf 12986944728738600517664) (lf 125354795368476) (lf 24741763391523)) (node (lf 11879702699) (lf 62129722712109) (lf 126456320278586) (lf 11879702699))) (node (node (lf 110512261243017) (lf 105015911309487) (lf 140203706269886) (lf 110512261243017)) (node (lf 7969822190145161576596) (lf 8855446076609906966728) (lf 3187075) (lf 7969822190145161576596)) (node (lf 125905424130181) (lf 131407277777063) (lf 131952670539816) (lf 125905424130181)) (node (lf 16174686383) (lf 139104396091597) (lf 1695830) (lf 16174686383))) (node (node (lf 1187975) (lf 11953832472922519257092) (lf 3195163) (lf 1187975)) (node (lf 6375596055) (lf 66526426767385) (lf 1106006) (lf 6375596055)) (node (lf 127005875364007) (lf 62129454227497) (lf 138550008840236) (lf 127005875364007)) (node (lf 104465954168998) (lf 140203907735783) (lf 131956428636256) (lf 104465954168998))) (node (node (lf 15944596496403) (lf 647245) (lf 3227973) (lf 15944596496403)) (node (lf 10805829789) (lf 15101305037) (lf 109961363914776) (lf 10805829789)) (node (lf 129205167038635) (lf 128108608430249) (lf 109963377180726) (lf 129205167038635)) (node (lf 12416622745) (lf 1085498367919390896) (lf 138555109113976) (lf 12416622745)))) (node (node (node (lf 188423) (lf 8389042221) (lf 136904768684216) (lf 188423)) (node (lf 100615985504407) (lf 1695943) (lf 3408241) (lf 100615985504407)) (node (lf 55528894308389) (lf 1013431976714764448) (lf 138548935098396) (lf 55528894308389)) (node (lf 11745452199) (lf 62129722662957) (lf 139650460008506) (lf 11745452199))) (node (node (lf 9887797121270329483268) (lf 140200551833759) (lf 3252619) (lf 9887797121270329483268)) (node (lf 102815008792731) (lf 1777813) (lf 3441021) (lf 102815008792731)) (node (lf 8412526040113757855906) (lf 130857387475110) (lf 98967589650476) (lf 8412526040113757855906)) (node (lf 11879653521) (lf 139104127590573) (lf 16644694136) (lf 11879653521))) (node (node (lf 1433735) (lf 15369609413) (lf 3326247) (lf 1433735)) (node (lf 14966595743) (lf 16711885001) (lf 15301927012) (lf 14966595743)) (node (lf 10920940892388331929636) (lf 66528037642313) (lf 109963242962996) (lf 10920940892388331929636)) (node (lf 104465886920854) (lf 140203773452463) (lf 126459138850916) (lf 104465886920854))) (node (node (lf 29138736029701) (lf 1925325) (lf 3457353) (lf 29138736029701)) (node (lf 10805813393) (lf 16980353229) (lf 136349643374616) (lf 10805813393)) (node (lf 1053937981860438178) (lf 136905372803273) (lf 123157516910646) (lf 1053937981860438178)) (node (lf 16711622825) (lf 991335) (lf 16711622825) (lf 16711622825))))) (node (node (node (node (lf 1106053) (lf 12752216234) (lf 1040439) (lf 1106053)) (node (lf 12147957909) (lf 15906513101) (lf 3408225) (lf 12147957909)) (node (lf 8264866511433774596240) (lf 53332690034775) (lf 98966515908636) (lf 8264866511433774596240)) (node (lf 130304007577771) (lf 9150666052579047833768) (lf 138550679928886) (lf 130304007577771))) (node (node (lf 1368199) (lf 12819325087) (lf 2072796) (lf 1368199)) (node (lf 10330573015638421454868) (lf 62128917192777) (lf 3539313) (lf 10330573015638421454868)) (node (lf 99517145063587) (lf 13134568226422339960868) (lf 102265856147496) (lf 99517145063587)) (node (lf 16040583343) (lf 139104396091627) (lf 123158724870216) (lf 16040583343))) (node (node (lf 112710479093893) (lf 12752126112) (lf 3211535) (lf 112710479093893)) (node (lf 88521223397517) (lf 1777753) (lf 12080021511) (lf 88521223397517)) (node (lf 30239724216359) (lf 57731273498665) (lf 13892943916) (lf 30239724216359)) (node (lf 101167217803412) (lf 8855504637150434525356) (lf 15435874390) (lf 101167217803412))) (node (node (lf 11879456905) (lf 56630687899719) (lf 3391797) (lf 11879456905)) (node (lf 14966579351) (lf 1117015867454455960) (lf 17046757502) (lf 14966579351)) (node (lf 92919941079177) (lf 136904835916005) (lf 125356405981236) (lf 92919941079177)) (node (lf 12416639145) (lf 13577312605488510992464) (lf 131956831289446) (lf 12416639145)))) (node (node (node (lf 10000343173) (lf 3959857197) (lf 2039929) (lf 10000343173)) (node (lf 12147925125) (lf 15906611405) (lf 3514795) (lf 12147925125)) (node (lf 11476983971) (lf 1843297) (lf 13892812828) (lf 11476983971)) (node (lf 1062946280693858444) (lf 16040943787) (lf 12482953274) (lf 1062946280693858444))) (node (node (lf 40134926082057) (lf 17114325175) (lf 17114710238) (lf 40134926082057)) (node (lf 88520954929289) (lf 123709085556881) (lf 3473785) (lf 88520954929289)) (node (lf 99517413531813) (lf 127558718357668) (lf 123156577386536) (lf 99517413531813)) (node (lf 62125695639569) (lf 139104127639725) (lf 138551887888456) (lf 62125695639569))) (node (node (lf 647199) (lf 581699) (lf 3473689) (lf 647199)) (node (lf 990879889489084556) (lf 66526963769417) (lf 1105999) (lf 990879889489084556)) (node (lf 100617059377319) (lf 57731273269289) (lf 126455380754476) (lf 100617059377319)) (node (lf 12148048020) (lf 69826572574823) (lf 17046683734) (lf 12148048020))) (node (node (lf 7674638256168252833928) (lf 99135754527527676485877768) (lf 3547567) (lf 7674638256168252833928)) (node (lf 53328528777241) (lf 53332555816989) (lf 98966247473176) (lf 53328528777241)) (node (lf 8560118009301034107016) (lf 132506789404873) (lf 138550545711156) (lf 8560118009301034107016)) (node (lf 136901614297257) (lf 13577312604388730732592) (lf 136355548954736) (lf 136901614297257)))) (node (node (node (lf 11074183301) (lf 8389091373) (lf 16712007864) (lf 11074183301)) (node (lf 30238650343447) (lf 647239) (lf 3457381) (lf 30238650343447)) (node (lf 55528088969251) (lf 12986944728738332016672) (lf 126454307012636) (lf 55528088969251)) (node (lf 11879702695) (lf 68726792478821) (lf 131953878499386) (lf 11879702695))) (node (node (lf 7379454313395251101828) (lf 105015911309471) (lf 3162371) (lf 7379454313395251101828)) (node (lf 7969822190145161576584) (lf 8265082710607389065360) (lf 3219847) (lf 7969822190145161576584)) (node (lf 99517413499013) (lf 130857454854342) (lf 136350717116456) (lf 99517413499013)) (node (lf 11879686313) (lf 139104396091565) (lf 15302516836) (lf 11879686313))) (node (node (lf 1302673) (lf 11953940561512599404548) (lf 3522845) (lf 1302673)) (node (lf 10805829787) (lf 15101272265) (lf 15033171975) (lf 10805829787)) (node (lf 6715398561535624495238) (lf 66527500738633) (lf 139649520484396) (lf 6715398561535624495238)) (node (lf 104465954168982) (lf 132507192058031) (lf 136354475212896) (lf 104465954168982))) (node (node (lf 29138736029715) (lf 745551) (lf 3211591) (lf 29138736029715)) (node (lf 10805829785) (lf 16980386013) (lf 10201251864) (lf 10805829785)) (node (lf 102816082649251) (lf 136905372803301) (lf 12214460470) (lf 102816082649251)) (node (lf 16711622837) (lf 1085498367650955440) (lf 139654620758136) (lf 16711622837)))) (node (node (node (lf 319495) (lf 8389042205) (lf 2072701) (lf 319495)) (node (lf 86871620378758) (lf 1827023) (lf 3441009) (lf 86871620378758)) (node (lf 55528894341157) (lf 1013430876934635680) (lf 139648446742556) (lf 55528894341157)) (node (lf 12819226795) (lf 68727060930605) (lf 704579) (lf 12819226795))) (node (node (lf 86321394720901) (lf 12819308705) (lf 3350935) (lf 86321394720901)) (node (lf 10604478619) (lf 1810629) (lf 10201653272) (lf 10604478619)) (node (lf 8412490009117514285188) (lf 1908841) (lf 100067101294636) (lf 8412490009117514285188)) (node (lf 16174686377) (lf 130307497500845) (lf 16913129596) (lf 16174686377))) (node (node (lf 1433759) (lf 13758931077) (lf 3408169) (lf 1433759)) (node (lf 10671579287) (lf 14564270233) (lf 15436144742) (lf 10671579287)) (node (lf 10920940888539839889416) (lf 66528037642281) (lf 12080242740) (lf 10920940888539839889416)) (node (lf 12416639157) (lf 8855513644349823500462) (lf 131956697071716) (lf 12416639157))) (node (node (lf 99516339658901) (lf 15705161932) (lf 3490121) (lf 99516339658901)) (node (lf 15100813469) (lf 14832738461) (lf 138548666662936) (lf 15100813469)) (node (lf 1053944579064430763) (lf 136905372803241) (lf 125356540198966) (lf 1053944579064430763)) (node (lf 16711622809) (lf 991319) (lf 16711622809) (lf 16711622809))))) (node (node (node (node (lf 1335429) (lf 12752216218) (lf 843863) (lf 1335429)) (node (lf 99516339626117) (lf 14027432077) (lf 3440993) (lf 99516339626117)) (node (lf 1335331) (lf 53332690001951) (lf 100066027552796) (lf 1335331)) (node (lf 130303739125925) (lf 9150666052578913616040) (lf 139650191573046) (lf 130303739125925))) (node (node (lf 1630343) (lf 17114325179) (lf 16980476124) (lf 1630343)) (node (lf 10330573011789929414664) (lf 62128917192721) (lf 3252619) (lf 10330573011789929414664)) (node (lf 125905424130211) (lf 130307766132901) (lf 109962437656616) (lf 125905424130211)) (node (lf 1450033) (lf 132507057873069) (lf 125357748158536) (lf 1450033))) (node (node (lf 112711552966797) (lf 104465954111648) (lf 3326223) (lf 112711552966797)) (node (lf 121506572181645) (lf 66526426882121) (lf 12080701492) (lf 121506572181645)) (node (lf 56628540153895) (lf 66528037642343) (lf 11543429164) (lf 56628540153895)) (node (lf 12349513892) (lf 9298240007367613317292) (lf 16107044950) (lf 12349513892))) (node (node (lf 14026940553) (lf 98531217821735768159698950) (lf 3473717) (lf 14026940553)) (node (lf 14966841503) (lf 6376087579) (lf 85772107743256) (lf 14966841503)) (node (lf 128104447402149) (lf 128108608659657) (lf 126455917625396) (lf 128104447402149)) (node (lf 12416639129) (lf 13577312605488510992432) (lf 136354877866086) (lf 12416639129)))) (node (node (node (lf 11074084997) (lf 3959857181) (lf 206716307046488) (lf 11074084997)) (node (lf 1237015) (lf 14832738445) (lf 3539297) (lf 1237015)) (node (lf 93469629776035) (lf 53332555800657) (lf 10469687324) (lf 93469629776035)) (node (lf 7449485359) (lf 130857723322538) (lf 123157785346106) (lf 7449485359))) (node (node (lf 92919001391241) (lf 17114325167) (lf 17114710206) (lf 92919001391241)) (node (lf 6789122479188201341064) (lf 123709085524113) (lf 3506553) (lf 6789122479188201341064)) (node (lf 99517145063557) (lf 129757741613220) (lf 125355600674856) (lf 99517145063557)) (node (lf 11879702701) (lf 139104396091621) (lf 139651399532616) (lf 11879702701))) (node (node (lf 647215) (lf 1613893) (lf 3490073) (lf 647215)) (node (lf 990879889489035404) (lf 53332287234073) (lf 1695879) (lf 990879889489035404)) (node (lf 127005875314855) (lf 66528037642341) (lf 131952938975276) (lf 127005875314855)) (node (lf 1499191) (lf 110621361574202983892762670) (lf 125359358771296) (lf 1499191))) (node (node (lf 1812127763) (lf 99135754527527676485861384) (lf 3178821) (lf 1812127763)) (node (lf 53328528777233) (lf 53332555702301) (lf 100065759117336) (lf 53328528777233)) (node (lf 102816082665643) (lf 136904835915977) (lf 139650057355316) (lf 102816082665643)) (node (lf 136901614297241) (lf 132507192107241) (lf 138554572243056) (lf 136901614297241)))) (node (node (node (lf 13221798021) (lf 8389091357) (lf 16711876792) (lf 13221798021)) (node (lf 47830836387863) (lf 909391) (lf 3539301) (lf 47830836387863)) (node (lf 55528357404707) (lf 12986944727638820388896) (lf 131951865233436) (lf 55528357404707)) (node (lf 12819243183) (lf 59930565189677) (lf 136351925076026) (lf 12819243183))) (node (node (lf 7379454317793297612932) (lf 140200551866551) (lf 3195139) (lf 7379454317793297612932)) (node (lf 7969822190145161560200) (lf 8855378520966094717072) (lf 3391869) (lf 7969822190145161560200)) (node (lf 125906229502117) (lf 130857454854310) (lf 138549740404776) (lf 125906229502117)) (node (lf 11879686289) (lf 132507057627309) (lf 16107823216) (lf 11879686289))) (node (node (lf 1433745) (lf 15369576645) (lf 3178789) (lf 1433745)) (node (lf 10805829783) (lf 16711950553) (lf 15033491552) (lf 10805829783)) (node (lf 8486322024707295297670) (lf 66527500738601) (lf 100067638165556) (lf 8486322024707295297670)) (node (lf 101167352037526) (lf 140203907735727) (lf 138553498501216) (lf 101167352037526))) (node (node (lf 15944596496389) (lf 876623) (lf 3342663) (lf 15944596496389)) (node (lf 15100813471) (lf 15101304989) (lf 125354526933016) (lf 15100813471)) (node (lf 129205167055019) (lf 136904835899593) (lf 13893025846) (lf 129205167055019)) (node (lf 136901614280857) (lf 1085497268139327664) (lf 139654889193596) (lf 136901614280857)))) (node (node (node (lf 581639) (lf 8388976669) (lf 208915598770268) (lf 581639)) (node (lf 100066162565254) (lf 1958095) (lf 3457393) (lf 100066162565254)) (node (lf 55528357404677) (lf 1876069) (lf 94569274638376) (lf 55528357404677)) (node (lf 16040452267) (lf 68726792429645) (lf 15033172035) (lf 16040452267))) (node (node (lf 95118293082253) (lf 104465954111648) (lf 3482023) (lf 95118293082253)) (node (lf 12483543195) (lf 1613973) (lf 10470088732) (lf 12483543195)) (node (lf 8412526040113757855876) (lf 62129454243941) (lf 102266124582956) (lf 8412526040113757855876)) (node (lf 16174686353) (lf 139104127393965) (lf 17047347326) (lf 16174686353))) (node (node (lf 1695903) (lf 15369543813) (lf 3424553) (lf 1695903)) (node (lf 12819095707) (lf 16711884953) (lf 16107233392) (lf 12819095707)) (node (lf 10920940892388331929608) (lf 62129453998121) (lf 13893009460) (lf 10920940892388331929608)) (node (lf 101717107974313) (lf 9372026984762365821102) (lf 136354743648356) (lf 101717107974313))) (node (node (lf 10537345173) (lf 5436448837) (lf 3195211) (lf 10537345173)) (node (lf 10805780625) (lf 16980353181) (lf 139648178307096) (lf 10805780625)) (node (lf 1053944579064422562) (lf 136904835670185) (lf 126456051843126) (lf 1053944579064422562)) (node (lf 9150418326558640242840) (lf 991287) (lf 9150418326558640242840) (lf 9150418326558640242840))))) (node (node (node (node (lf 1335431) (lf 104466155389082) (lf 843831) (lf 1335431)) (node (lf 10537312389) (lf 15906480325) (lf 3473761) (lf 10537312389)) (node (lf 11208532131) (lf 140202833862815) (lf 102265050841116) (lf 11208532131)) (node (lf 792728653582860428) (lf 16040960235) (lf 109963645616186) (lf 792728653582860428))) (node (node (lf 22541666164741) (lf 12819292335) (lf 16980476124) (lf 22541666164741)) (node (lf 10330573015638421454856) (lf 101553901283135817486237712) (lf 3408249) (lf 10330573015638421454856)) (node (lf 99517413499043) (lf 129757943210180) (lf 13892911144) (lf 99517413499043)) (node (lf 62125695688745) (lf 139104127639781) (lf 131954818023496) (lf 62125695688745))) (node (node (lf 918828891648401540) (lf 12349472928) (lf 3408153) (lf 918828891648401540)) (node (lf 720662262378037388) (lf 48934106505241) (lf 12214919222) (lf 720662262378037388)) (node (lf 88859811120685952352403462) (lf 62129454243913) (lf 123156845821996) (lf 88859811120685952352403462)) (node (lf 12349513876) (lf 1957999) (lf 16643981398) (lf 12349513876))) (node (node (lf 11879587985) (lf 113263121064070) (lf 3522869) (lf 11879587985)) (node (lf 1318945) (lf 1810525) (lf 92369177608216) (lf 1318945)) (node (lf 6789194545579406164104) (lf 128108608659625) (lf 131953475846196) (lf 6789194545579406164104)) (node (lf 16711622839) (lf 111225344864161882050265136) (lf 138553901154406) (lf 16711622839)))) (node (node (node (lf 13221568645) (lf 8389091381) (lf 136904835801273) (lf 13221568645)) (node (lf 30238247673875) (lf 15906480269) (lf 3391845) (lf 30238247673875)) (node (lf 1351717) (lf 12986944728738600517712) (lf 123155772080156) (lf 1351717)) (node (lf 7449468967) (lf 1941613) (lf 125356808634426) (lf 7449468967))) (node (node (lf 110511187435657) (lf 17114325151) (lf 17114579134) (lf 110511187435657)) (node (lf 7969714099905612644488) (lf 132505178546321) (lf 3539321) (lf 7969714099905612644488)) (node (lf 125906229469349) (lf 1892455) (lf 126455112319016) (lf 125906229469349)) (node (lf 11879702697) (lf 132507057823949) (lf 704591) (lf 11879702697))) (node (node (lf 9961593105864873607174) (lf 55530236715013) (lf 3522841) (lf 9961593105864873607174)) (node (lf 2214846487) (lf 66526963769369) (lf 704519) (lf 2214846487)) (node (lf 127005875298467) (lf 62129454227529) (lf 136350985551916) (lf 127005875298467)) (node (lf 855785096552431766) (lf 140203907735787) (lf 126458870415456) (lf 855785096552431766))) (node (node (lf 1220629) (lf 114912455598217) (lf 3195205) (lf 1220629)) (node (lf 53328528744465) (lf 68725987057693) (lf 102264782405656) (lf 53328528744465)) (node (lf 102815948431523) (lf 136904835915945) (lf 102266795671606) (lf 102815948431523)) (node (lf 12416622761) (lf 132507192074417) (lf 139654083887216) (lf 12416622761)))) (node (node (node (lf 7231862348606289805445) (lf 3557138461) (lf 136904768684216) (lf 7231862348606289805445)) (node (lf 47832447000599) (lf 1712335) (lf 3342703) (lf 47832447000599)) (node (lf 55528357437477) (lf 123710025179297) (lf 136349911810076) (lf 55528357437477)) (node (lf 16040468655) (lf 68727060930661) (lf 138550948364346) (lf 16040468655))) (node (node (lf 7379454317793767399558) (lf 140200551866543) (lf 3227907) (lf 7379454317793767399558)) (node (lf 10404369013426501148690) (lf 1777861) (lf 3416479) (lf 10404369013426501148690)) (node (lf 125906229436549) (lf 127558852591782) (lf 139649252048936) (lf 125906229436549)) (node (lf 16174686381) (lf 139104127590605) (lf 16643981391) (lf 16174686381))) (node (node (lf 1302663) (lf 13490495621) (lf 3211559) (lf 1302663)) (node (lf 12819112095) (lf 15101272217) (lf 15301640199) (lf 12819112095)) (node (lf 1384489) (lf 57731139051561) (lf 102266661453876) (lf 1384489)) (node (lf 855785096552431766) (lf 140203773485287) (lf 139653010145376) (lf 855785096552431766))) (node (node (lf 29139004497941) (lf 12175328519692063703106) (lf 3424585) (lf 29139004497941)) (node (lf 10805813401) (lf 139103322218701) (lf 131951596797976) (lf 10805813401)) (node (lf 837765199746654370) (lf 136904835899561) (lf 12214517814) (lf 837765199746654370)) (node (lf 12416524441) (lf 1040505) (lf 12416524441) (lf 12416524441)))) (node (node (node (lf 1122439) (lf 12819325111) (lf 16980476124) (lf 1122439)) (node (lf 1253401) (lf 1712209) (lf 3482023) (lf 1253401)) (node (lf 88255274414894044026257412) (lf 1603340847951945796) (lf 98967321215016) (lf 88255274414894044026257412)) (node (lf 12819226791) (lf 68726792429613) (lf 15301640259) (lf 12819226791))) (node (node (lf 112710479126669) (lf 12752191664) (lf 3547567) (lf 112710479126669)) (node (lf 85837127537679366701088780) (lf 14832836757) (lf 11275395112) (lf 85837127537679366701088780)) (node (lf 1368103) (lf 66527500755045) (lf 11543273516) (lf 1368103)) (node (lf 1482805) (lf 9298240007368016167116) (lf 15033172054) (lf 1482805))) (node (node (lf 927837191354318982) (lf 1026932878649892996) (lf 3457321) (lf 927837191354318982)) (node (lf 14966579355) (lf 123709622395033) (lf 16644104312) (lf 14966579355)) (node (lf 10920940892388331913224) (lf 66527500509225) (lf 12080300084) (lf 10920940892388331913224)) (node (lf 101717107974297) (lf 9372022478413690945710) (lf 138553766936676) (lf 101717107974297))) (node (node (lf 99516071190661) (lf 7315497029) (lf 3244363) (lf 99516071190661)) (node (lf 15100813465) (lf 139103053652125) (lf 92369446043676) (lf 15100813465)) (node (lf 1417261) (lf 9150666052579048063176) (lf 131953610063926) (lf 1417261)) (node (lf 1531963) (lf 1040487) (lf 1531963) (lf 1531963))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xbae17583030621 0xa8615082ed0629 0xbb6091812d0011 0x118a100c2010311) (w 0x17de2538303896e 0x9dc21b84a508fd 0xbe413d45f98002 0x17f61d8827a8bf7)) (q (w 0x1194249c49f0925 0x10e421b45ff8642 0x12cc22144378002 0x10e6000804f086a) (w 0x104a300c37b0825 0xb7420a460383c2 0x12d20f6c1ed0c0b 0x4240be44b5896e))) (q (q (w 0x10ba0bec18b0312 0x7d430246078456 0x3d4080805e83eb 0x182e0db82428c13) (w 0x1112306c2ef0621 0x10ee23a804f0876 0x812222c0890395 0x49400444758172)) (q (w 0x118c25b84468c1f 0xb242d04447814a 0x119e21f846688c7 0x184609481370011) (w 0x9ea309c38f0841 0xbf42134615876e 0x18561d386148c2f 0x71a15dc2bb0659)))) (q (q (q (w 0xaf419646198106 0x12262458488857b 0x108a30dc3630825 0xeac2fd461d85fa) (w 0x1886210861f8846 0x26a311c2b70655 0x18960e881d501c2 0x9dc22184b308f9)) (q (w 0xafc211447d809e 0x18a606f80ba8c4f 0x1042315c6110395 0x1324004462d86c6) (w 0x124625484908c5f 0xcaa318c255064d 0x1304004463384aa 0x18d61dc84208983))) (q (q (w 0x114231bc4df0011 0x89410244518966 0x18ee09181c48c73 0x1264247c4b7091d) (w 0x18f60d7805e896f 0x73a229c43f08a5 0x5240ea463f844e 0x18fe0a5863e8c83)) (q (w 0x10b2111c22300bd 0xb6420b46438456 0x191e09581c48c8b 0x722324c22b03a5) (w 0x10f4255464b85da 0x19361e8842c887b 0x71220fc3b3083d 0xfec294464f824e))))) (q (q (q (q (w 0x4d41dc83288ca3 0x194e09381ca8773 0x108a32ac3a304f5 0x66c02f42f385e6) (w 0x195e0a5805e8337 0x5ae0b4810702d5 0x1966116822f00bd 0x74a32ac3b10ca9)) (q (w 0x35c0cd465b846a 0x34c0cdc2050412 0x88e11082228cbb 0x14ea0b9c1730405) (w 0x80a32fc56f0416 0xf2c1f146618462 0x19860b686608cc7 0x17c05c82330409))) (q (q (w 0x4642ee42338cc2 0xd7c20646658ad2 0x19a61fd850c8ccf 0x65e033819700bd) (w 0x10b2157c2af00bd 0x6c402f466b845a 0x8ac326466d837a 0x19be04c805e8c9b)) (q (w 0x19c6098825d0655 0x17a319c3650c65 0x19d606c867380ce 0x1609c80050279) (w 0x104a09cc21f0409 0x5140ac413d86e6 0x25c2e546778686 0x19ee168840c8cf3)))) (q (q (q (w 0x19f61ae82a304d5 0x12b4226c48b0899 0x1a0620680a30cff 0xb4433d867f0149) (w 0x2ac0b3467f8056 0x3ac01580a88157 0x1a16247845a8d07 0x112e22f849f0895)) (q (w 0xc5213bc47f04ed 0xd84194447f8546 0x1176254845c8d0f 0x742344c1f30825) (w 0x10f422f468b829a 0x117e0ac840d087b 0x71a346c36d0821 0x7ec302468f8112))) (q (q (w 0x13e221804e83f7 0x103221fc43f089d 0x1122221c1c10bee 0xb3434144498952) (w 0x11fe166847e889f 0x17a2fbc0eb0629 0x1892341c1b5035a 0x53c31246918292)) (q (w 0x1a5609f815c8d27 0x10e234bc1190381 0x742049c093011e 0xfec2e546998296) (w 0x1a760fc84188d37 0x19dc34fc6850641 0x7bc0e146778686 0x161420485ca8d43)))))) (q (q (q (q (q (w 0x18fe0f1863e8d47 0x11c2352c3d10665 0x10cc0004471894a 0xe2c0bc44338962) (w 0x12c6264805e894b 0x18f2353c2a307d5 0x89c02f463d8372 0x38402f46a98452)) (q (w 0x74404c86568d57 0xf441f9465783a6 0x894121436b86d6 0xfec1fe85768d5b) (w 0x89423a866c8d5f 0x86c107850688eb 0x11d623a86ac8d63 0x10b2359c3870859))) (q (q (w 0x5c410146b5879e 0x12c62c484b08d6f 0x1ae60108023039d 0x8c0ec46bb80be) (w 0xa340c446bd8042 0x5bc101428d8516 0x1b06141806a8d7f 0x1b0e1aa835b0bb5)) (q (w 0x2362c14502b5 0x8ac1224001886a 0x12960ce84a4886b 0xf7a01ac01f0069) (w 0xa6c18443df853a 0xf7614e83dc8613 0x54a0aac02302a9 0xa741ed41538046)))) (q (q (q (w 0x276010809c87b7 0xac204dc0210135 0xa5c15942b1852e 0xa5e14b82b48567) (w 0xca01bc01f006d 0xa6c33a4033803e 0x65e14e8196856b 0x942132c01d04c9)) (q (w 0x92412942518492 0xf3614a83cc84a7 0x51a148c291054d 0x17432e401b8036) (w 0x24e00c809280bb 0x11e20a3c1e90cad 0x127c24e42a7893e 0x11ee245847a88f3))) (q (q (w 0x118223bc4a908ed 0x12cc220446188d6 0x11ae259846e8883 0x1162000c4b30001) (w 0x92c132445988d2 0xa64133424b8526 0x99e012800884cb 0x9ea14cc4cb0011)) (q (w 0x12fc0044469899a 0x122e271800888df 0x2224ec4d90011 0x136c004449f897a) (w 0x12ce26880088953 0x2225ec4c70011 0x138400444bb8976 0x132e26a8008897f))))) (q (q (q (q (w 0x172266c4dd0011 0xd7c33f405d80ae 0x136604e80ac89ab 0x88c02f80b9040d) (w 0x13760d681b509b7 0x13ca32bc2350405 0x13c2162c2c505a2 0x12ea162c2c508c6)) (q (w 0x13b2168c4cb059e 0x74a231c579059e 0x79411e86830132 0x36c04e44f1843e) (w 0x17341aa852a813b 0x19760f981c68a57 0x92a33ac11702bd 0x159a149c2930876))) (q (q (w 0x117424d443b83e6 0x6a41f5467f87d6 0xac166867c8d8f 0x19f6015867c8d93) (w 0x1532365c3690825 0x24a2a1c5430bfa 0x24e05480a30052 0x1b36015835d02bd)) (q (w 0xa601480ef0151 0xf72077c13f02b5 0xf7619983370342 0x1282367c1e10389) (w 0x12dc1f246d18912 0x1b562ba827a8da7 0x7440ea80e10135 0x1bc04680a48daf)))) (q (q (q (w 0x43c09f81c903aa 0xc82052c15f02ba 0x157413d46d9822e 0x1b6e1db83a70abb) (w 0x296230843f0149 0x1a0a36ec1e70825 0x1b7e12382410452 0x10042e346e183ce)) (q (w 0x4cc09384be8dc7 0x8a433646e58aa2 0x1ba609981c28dcf 0xfa2293c52704f5) (w 0xac151815d031e 0x12ac23c84af08c2 0x76c0e346eb834e 0x13c1e482768ddb))) (q (q (w 0xc52027c001086e 0x76c0e240ed81da 0x44e08983208793 0x17f221bc3fd0aa9) (w 0x9ea2d9c5db0b66 0xeb41db85b58b6a 0xecc1de85b48bfb 0x16ce2fe85b28767)) (q (w 0x7422ddc5bb04f5 0x115408f46ef8456 0x4440a08158823f 0x91c37382408223) (w 0x4a4260414183b6 0x71409ac137026a 0xcd60a7833488ab 0x56208fc433023d))))))) (q (q (q (q (q (q (w 0xc420c6c18f031a 0x902067c0cf01a2 0x722068c1e70456 0x6840a9418f83c2) (w 0x1b9e1cf86d88343 0x19da224c4490909 0xe6433b46f1822e 0x10e2379c1170352)) (q (w 0x1b62048c0950122 0x5443374095872a 0x79435481d103a6 0x9c03a80a8872b) (w 0x1d60f98414804f 0x5e221cc1e70829 0x18ba085c1990216 0x1852337c1370252))) (q (q (w 0xa9c24346f58b12 0x1be60f081c68def 0x112e0af844b014d 0x108237dc3570056) (w 0x16242fd46f58dea 0x1a460ee86908bf7 0x161a37ec2d90821 0x195421046ff85b2)) (q (w 0x25c22547018b12 0x108c1d585fa8897 0xb5420a45fb8842 0x18be045862e8e07) (w 0x15ba382c1f90825 0x1c1e2c586dd0812 0x91a384c5fb0a79 0x1c3607c870b8372)))) (q (q (q (w 0x57a387c4050b15 0x45c015869f8d3e 0xdb429185870352 0x163c387859106de) (w 0x108429e838f0dea 0x13bc38085930bf6 0x161e383833b03f6 0x1a322c7c6cf0aad)) (q (w 0xe641f245fb85b2 0xa8c1ae83e88d1b 0x1bd6180842a87d3 0x113a380c36f0825) (w 0xadc193470780ee 0x1c461bc86fc856f 0xccc1ee8387056d 0xc4e1518312856f))) (q (q (w 0x7121eec683047d 0x98c1354713821e 0xdb4322426b868e 0xdde1bb8412868f) (w 0x3e407886a907b9 0x14f40f386e107bb 0x162426486b10432 0x74a2c3c5870b2e)) (q (w 0xfbc321458981aa 0xe5c08c832087df 0x18060f586008e2b 0x1a4626486910c5d) (w 0x1a440c781650ddd 0x7b42c584010b32 0x161c2ab860303c2 0x155c0f0860482cb))))) (q (q (q (q (w 0x161c2c7418f8b0e 0x163e2c385570cde 0x8ac321833103a1 0x1324349862e8cdf) (w 0x1bb42c3855703c2 0xe040c785870aae 0x155c30182690b1e 0x105437f81650b0e)) (q (w 0x5962c3855703c2 0x180c1b4870f0b21 0x5962c3855702ca 0x10620c7c363082d) (w 0x46433b441986f6 0x161e03781c68993 0x5942b784090b15 0x111e223869682cb))) (q (q (w 0x10ba2c7c2c30829 0x7e432c8241056a 0x10b215ac1b9035e 0x16461e8842b01ca) (w 0x65a317c3610d49 0x8ac120823f0b12 0xdac2c882ae8cef 0x3e4078805e855f)) (q (w 0x16461d8842686d7 0xd84193469185fe 0x19ae1ec866a864f 0x165a349c2170e11) (w 0x9422cbc6930436 0x75a219c43308da 0x6bc354805f0132 0x8fa0ebc1f70372)))) (q (q (q (w 0x4a40e2446d8456 0x166410a851a8d27 0xac16680a88ddf 0x19562dc86548153) (w 0x1852069c0d30ce5 0x142c13d46158b72 0x49413383368a17 0xb8431241318262)) (q (w 0x53419b802504ca 0x752133c36f082e 0x36c04d42e1829e 0x189619e832081b7) (w 0x19ce11683d50859 0x2da37fc21f047d 0x4b424540b785ca 0x4b425d42e58246))) (q (q (w 0x83c10985388e13 0x15ac10585508e1f 0x36c0e947178e1e 0x22c0044719840a) (w 0x8401181d48e37 0x12ee04584ba8e3b 0x1c7e091812d097d 0x91c11f822d06d5)) (q (w 0x75407081d08e43 0x1c9604581c88e47 0xdaa393c12d0389 0x1ca611f8241035e) (w 0x1cae08d83990c49 0x157a17fc2ff0849 0x8c40e8472d8802 0x87c0e842318296)))))) (q (q (q (q (q (w 0x9601282648e5f 0x1c62132c265056d 0x12dc33142b7843e 0x108225bc3990e56) (w 0x10042944663874e 0x1cc61b383368e33 0x1c36394870d0d51 0xc82394c14d0e61)) (q (w 0xa0414b43418682 0x1cce2de827a8e63 0x56239ac3ab0841 0x5b4101473788c2) (w 0x334020848a8e73 0x5960b285948e77 0x17f22cac5b904f5 0xeac1d945b9874e))) (q (q (w 0xc9e1d683268767 0x150a02ec05300b9 0x7414943b38766 0x7ae0f58266803b) (w 0x4c211cc2390b11 0x924219413186ce 0xa4e0f1870c84cf 0x2421b3c35d0dd5)) (q (w 0x7bc32340198032 0x13e14a804e8123 0x9e61e082790789 0x16ea14ac3570ce9) (w 0x10e21e0c3af0742 0xde432243c585aa 0x65403186aa86f3 0x7e00f82470482)))) (q (q (q (w 0x1a440cac3a30da9 0xe9436a44338842 0x62c1dac3b50a87 0x15540db81330082) (w 0x15bc109820f0a76 0x3322fec4330b06 0x80a33ac0f90076 0xa2c2a146918712)) (q (w 0x62c08484bc8a87 0x21c0db80c50312 0x1aae09384bc818b 0x652062c5430189) (w 0xbec36a41958516 0x1bae17e85828a87 0x10821d0c3a10651 0x8642c14195832a))) (q (q (w 0x1554062853b032a 0x5d410140c58112 0x83c2b781758446 0x150c02a84c70aea) (w 0xf426d41958dd6 0x6dc1d281710312 0x83c10c856f0a76 0x131c2ba8543032a)) (q (w 0x196435a41958dd6 0xe9626385750b0a 0x160226dc3f70b09 0x31435ac4db0cba) (w 0x91a386c1950aaa 0xe960f983a5037a 0x91c12081bd0cb1 0x6dc109853a8e7b))))) (q (q (q (q (w 0x15f415785708e7f 0x131c2ba83f90cce 0xa7c37a830e855f 0x122420e838f07e2) (w 0xabc25384ad096a 0x148439f8243045a 0x1cf40f881ef08c6 0xf3c2b783a50b02)) (q (w 0x15d4386842908ea 0x155437582e7098e 0xbd42bc8543032a 0xabe1fb8580853f) (w 0xa7c1b586730d69 0x155406284c70aea 0xe8c21240c5832a 0x32405c85fc832b))) (q (q (w 0x5d405e429f818a 0x131c02f80c50192 0x11c14f86d50aea 0x15ba0bac0c5019a) (w 0xbfc2c1853b0426 0x5d406280cd051e 0x5ce0b984bc851f 0xa3c11180b900be)) (q (w 0x10c06484c70aea 0x10e0ba80c5019a 0x160c10c80890aa9 0x10c0bac53b0866) (w 0xa3e10c85548087 0xa3a14fc42909b5 0x160412382ff83e6 0x10c0de853b053e)))) (q (q (q (w 0x160c0ca86d4853f 0x5d4066803f053e 0x2f20cac043018a 0x3240ca858508ea) (w 0x15d4021805302ea 0x1112021c0c5098e 0x5d62fe80430d56 0x5d40cac20f0aa9)) (q (w 0x314021841f0b06 0xed410041758ade 0x15d4111803d0196 0x10c0db80c5098e) (w 0x10e021860b02ea 0x81c06183b50311 0xb64160417582da 0x5c0b94037806e))) (q (q (w 0x7cc0fc8005006e 0xf4c2be4005847e 0x5e19d833f07e6 0x123c0f786e70a41) (w 0x103410c84a70aaa 0x16040e38463002e 0x15ec07c80c3000a 0x3041438283075e)) (q (w 0x1b541d88583018a 0x3ec0ba853b0d22 0xdac078866d01ee 0xa3c26385750086) (w 0x1a4436a83b10b06 0x3c433681750a76 0x10c263857506d6 0x3c4336823e800b)))))))) (q (q (q (q (q (q (q (w 0x5e02184c70aea 0xdac33982af0b09 0xbfc02184c70aea 0x1400b84250b06) (w 0x19b40ba853b018a 0x131c2ba836b01e2 0x15d40cd40058086 0x10c00280f9098e)) (q (w 0x5e1078582800b 0x11142aa80c5083e 0x155432f80050ade 0x160a01bc005088a) (w 0x142b782130866 0x83c35585548187 0x107c2c1856f0bfa 0x1401b80c30a76))) (q (q (w 0x108c00b4005818a 0x14111856f018a 0x15d402180f9098e 0x8ec34740178aaa) (w 0x1600b8043000a 0x1b4a00bc49b07c9 0x88410340378796 0x30e11282028087)) (q (w 0x3161ad84910641 0x93c00084570035 0x18941918113034e 0x118424786cd02b6) (w 0xac33d84af094e 0x10f4366400186b6 0x108a0adc35b0cf6 0x5d621081738516)))) (q (q (q (w 0x11120cdc3bb04f5 0xea40cd4201824e 0x1b34151867e8337 0x100420185768477) (w 0x89414fc6a3051f 0x5be0b78203043e 0xabe29484010a6d 0x17742f583970be1)) (q (w 0x62626e818885ff 0x1892187c1e70e5d 0x1b0c2f54037806e 0x191401243238a62) (w 0xa6c21585bc867f 0x7bc31d429b853a 0xe960f981c4853b 0x1bb21d4c21f0405))) (q (q (w 0x10042d843af8112 0x39e07382468763 0x1b5a14dc3b10535 0x7c430c43b1820e) (w 0xf2e0f181d0876b 0x142a076c2a501d9 0x1b62152c2fd05f2 0xfc61cc83cf86a2)) (q (w 0x15dc2e283690db9 0xe5c2ff81c0883f 0xc3a212c11906a2 0x12540b2846101de) (w 0x4641cb8321041e 0x9940118336861f 0xd8c0c7833f0c8a 0xa3c0f3813d0b86))))) (q (q (q (q (w 0x1b8c20083ff0852 0x108c2e4426587ee 0x8340b244298802 0xbf415b850d0867) (w 0x27c2bb85c903ce 0x10a4200840307ee 0xac1a385a08853 0x17040f38351061e)) (q (w 0xffc1fb85c30aee 0x100413284290806 0x99420f85c284cb 0x171c200840307fe) (w 0x5a2132c40107ee 0x1c62034c06500d2 0xffc2e181eb04ca 0x97a0b4c28f0802))) (q (q (w 0x5a42e3400f801e 0x5920b4c3f70802 0xa6c13d42658416 0xd1e14d8620851f) (w 0x9ea20fc1690d45 0x107c112829b0d66 0x10a60f3842102ea 0x82c21ec4090a89)) (q (w 0xd1c21481650cbe 0xb02214c40b03ce 0xc2212dc08704b6 0x179a22bc25b05aa) (w 0x160c2dd840707ae 0x136e20484b288c7 0x1acc0c444bd897a 0x12f413d804102e2)))) (q (q (q (w 0x144a0c4c29b0d7e 0x1414285840707ae 0x101c1eb84a884f7 0x62400184c708d2) (w 0x1afc231821b04f6 0x10242e44189885a 0x1432231c58304f7 0x107a234c5050812)) (q (w 0x89435141898312 0x10a40b481890a53 0x4c066418983ce 0x14c60228187051a) (w 0x115a2a1c1e7083d 0x81c26e828d0172 0xbec06542078536 0xdac35686830172))) (q (q (w 0x1afc25e820702da 0x81e14d8045085e 0x81c00184db098d 0x118c10d84690d7e) (w 0x6240f384290a86 0x6260f381690a52 0x118a103c0bd018d 0x102c0c48165041e)) (q (w 0x17d20c4c1e70852 0x14ea146c5530432 0x6242318219087a 0x1cca0c4c42903ce) (w 0x10a60ba84210756 0x88a02fc29b00bd 0xa6c11942238536 0x10f614d86088467)))))) (q (q (q (q (q (w 0x1aea22bc29b0cd9 0xa6c0a344bd8536 0x11d614d8474828f 0x1aa226dc29b0cb1) (w 0xa6c27845298536 0x137614d84dc89e3 0x1b7a2a1c29b0d05 0xa6c0a045758536)) (q (w 0xe5614d83948283 0xdaa2d8c29b0dc1 0xa6c15a436b8536 0xf7614d83dc856b) (w 0x75a149c29b0525 0xa6c06941d78536 0x16ee14d872081a7 0x187a0cdc29b0335))) (q (q (w 0xa6c31e45bd8536 0x7e14d801e8bfb 0x171212cc259051d 0x10242d0429b880a) (w 0x10242e245718ae2 0x15e420485be8bff 0x179c20285c88c13 0x182616a86088c33)) (q (w 0xa3a30fc4050aed 0x10242e1462185f2 0x101c30f46258afa 0x173c20285be8c3f) (w 0x15ec20485c08c7b 0x143420285128c8b 0x197e21085d48cb3 0x54a312c61f0c49)))) (q (q (q (w 0xb6420a4153820e 0x10841d183b28cdb 0x1c0c31e468387c2 0x150402c82328c7b) (w 0x83c10c8165097a 0x19c081861d0b56 0x8ac068823f0472 0x624205809f0ae2)) (q (w 0x104c1b681690b5a 0xeac2a940d18312 0x8ce28d8733042e 0x191428882b70865) (w 0x69423684688473 0x11840e0815f00ee 0x464190849508ce 0xeac28e415f8056))) (q (q (w 0x57c27f8527042e 0x18741c782330472 0x5a404f842102ea 0x107c015830e82bf) (w 0x17d429b85ef0bc2 0xdbc19d840b02d2 0x62430d841306d2 0x8e633b86428467)) (q (w 0x19da187c4e108c6 0xc2220fc6430e3a 0x894120842f01e2 0x59420f846908c7) (w 0x8cc187820f0436 0x186c18580d102be 0x624209833b06de 0xadc31240d18816))))) (q (q (q (q (w 0x187432c820d02ca 0x57e0c4840b013e 0x8ce2d6837d0a6d 0x16c20afc0d102bd) (w 0x146c2c282b787ba 0x17a4146821b080e 0x1962187c4e30bea 0x83c10d816508c6)) (q (w 0x5a40af830f0c32 0x34418581890816 0x57e38185d681a3 0x57c20a866f0c11) (w 0x5a40c480d10826 0x3460c480d10c7a 0x57e08c83550885 0x5a4068869b0be5))) (q (q (w 0xc3e32885328313 0xf762f284050b8d 0x172212bc2570581 0x53c36b444387f6) (w 0x170c31785c488c7 0x5d42ca4469804a 0x179432183d708db 0x12f62048581080a)) (q (w 0x138e0b480d10be6 0x153c2b8c1850cad 0x83c10c863102ca 0x17a2d8c63306ca) (w 0x1af431b82e70cea 0x4e4330841d0172 0x5942a784b902de 0x86403784910a2e)))) (q (q (q (w 0xd44190821b041e 0x177433282ff084a 0x8ac0df83e10b62 0x3442f881690be6) (w 0xbfc32685ea85ff 0x10242c084050bca 0x3440b485f30b8e 0x18dc17d825a85ff)) (q (w 0x153c0b786b70b2a 0x83c10c851702ca 0x10242c0822b0436 0xb8c0b485f30b8e) (w 0x17c417f809f01a2 0x96e06885c709c6 0xa405480e90039 0xb9c13f841c803b))) (q (q (w 0x5a42e540a984a6 0x1722074c25b07f6 0x142a0b4c3fb0c3a 0x7041d383b700ee) (w 0x18cc1b2810f0c62 0x103425784670b86 0x94e1ad83fb07f2 0x170c12a83270b89)) (q (w 0x94e1fd83f904a6 0x10fc28687070b41 0xd6c1fd840d095e 0x94c1fd83f908d2) (w 0x96c1fd85bf059e 0x96c1fd81690b92 0x1dc0af416981d2 0xb3c1fd850d0b82))))))) (q (q (q (q (q (q (w 0xe3c32f415f8c3a 0x70423284930642 0x173429580770232 0x96c30e815f0a1e) (w 0x57e12d81690886 0x18c42c585710a89 0xd94357820f0432 0x19f20b4c3fb0c66)) (q (w 0x12bc21f8367003a 0x762d084ad08f6 0x11cc160846b0151 0x19f4136824b049a) (w 0x1684171802b0546 0x740378079013e 0xc741fd83f901a2 0x12b423d84a7096a))) (q (q (w 0x5a4167835b081a 0x170c12d815f01d2 0x7612d83fb07f2 0xfec1fc816908d1) (w 0xfe400e85c304b6 0x57c074825b07f6 0x7612d83fb0b7e 0x129c24787150b81)) (q (w 0x741fd835b081a 0x1e612d815f059e 0xfec357864d0b89 0x96c07480790153) (w 0x182c35e836a80f3 0x123c38a85e30ce6 0x864206854b094e 0x15f42ec822b06aa)))) (q (q (q (w 0xff41fc82cf00f2 0x740af80e904b6 0xb0c12b82d080f3 0x10340b785a305ce) (w 0x16342a38001083a 0x1bc03984b9094e 0x1244247820f0432 0x174438a8397084a)) (q (w 0x1734295864d0232 0x167426985cf0af2 0xff41fc809f00f2 0x740af80e904b6) (w 0x129c24787148003 0xb3c10d840d0a22 0x86c287407386b6 0x2a4074407380e6))) (q (q (w 0x57c00e800100e6 0x86c289401d84b6 0xfe40af8001003a 0xef4147400184b6) (w 0x190c1eb828e803b 0xfec1fc86af0b86 0x1e6106851880e7 0x17c42e380d10979)) (q (w 0xbdc21140a981a2 0x2a41fd85c900e6 0x1a52054c0010312 0x90c23081d9034a) (w 0x199c26a84af011a 0x17a074c02b06be 0xbc418d82ab0d7a 0x17c01f80cc82bf))))) (q (q (q (q (w 0x57c01fc2b90d7a 0x10f20b4c2f101f6 0x86c28b41c18d7a 0xf5c183859502d2) (w 0x1794321866b085e 0x10242c0822b080a 0x2a406885c701a2 0x57a054c0010312)) (q (w 0x3a4357415f8382 0x1dc01f850c81d3 0xb4c18b85a101d2 0xc1c1ec815f0586) (w 0x10b435785c300e6 0xfe1fd83f9085e 0x62401f822b0d5d 0x1ca01fc0a90002))) (q (q (w 0x40c4803f05e2 0x10242e340018152 0x4187403f8b02 0xedc147400181a2) (w 0x2a63188073874e 0x109a074c3ab051d 0xd342d2415f8b7a 0x8d40ec416986b2)) (q (w 0x176c1a985a68383 0x8ac1e5416982d2 0x10242c0824b829a 0x94e00080d10b8e) (w 0x4129824b0d5d 0xfec2e140018312 0x40c4c3dd07f2 0x1004279400181a2)))) (q (q (q (w 0x10042e440d189fa 0x94e37185f28497 0x95e276840909e5 0x342074c0e90a8d) (w 0x346000829f03da 0x34412b81e7083d 0x17a068c1fb0002 0x94a079c0fd01e6)) (q (w 0x79411c425381a2 0x94c00084f909be 0x346068803f01a2 0x172a0ebc14d03ad) (w 0x94e06883fb07ee 0x8ac0f286b90471 0xfec00086af09e6 0x15b2000c25301a2))) (q (q (w 0x1572068c0010e5a 0x4b431b423985f6 0x4dc31b42538246 0x3401942578252) (w 0x14c06b80ad001b 0x14e09984ca8067 0x31e10380dd018d 0x145a103c3a3051d)) (q (w 0x4b4259425b85ba 0xd0c373427f8246 0x2a61b280a8853f 0x18da155c4010a89) (w 0xa9c25540818102 0x4dc094846e854f 0xb461d185268573 0x682171c3250841)))))) (q (q (q (q (q (w 0x68619b8333020e 0xee2008c01104bd 0x4dc254425f86ca 0x4cc0e542f18252) (w 0xbfe09984a885ef 0x2ea187c07f0dd1 0xbfc0e240bb81ba 0x16f430b40dd8c9e)) (q (w 0x80c05d820885ff 0x188400e84268177 0x14e02981ca803b 0x1432104c27f0385) (w 0x1844319427f8802 0x1fc09b81c2864b 0xc9e091870880ff 0x1474099812708dd))) (q (q (w 0x48c09684c086a7 0xae2095c3530256 0x4b424f412f825e 0x94c29942b989fe) (w 0x45c1cc803684a7 0x4cc0938636806f 0xd9e01680b486a7 0xf7a1dbc6550841)) (q (w 0xee61f983f50746 0x81a1e5c12b0389 0x2ea103c42102ea 0x421eec3c30712) (w 0xeb41e040118512 0xf060ef81c48513 0x1cea19ec33d096d 0x384019441f82de)))) (q (q (q (w 0xde1a180368067 0xda062c3970189 0x18ec15c40378352 0xae622c849681c3) (w 0x95e04182570391 0x26a17fc2ff09c9 0xdec208409b81aa 0x116604584be884b)) (q (w 0x132a043c0870199 0x22c31b44658116 0x1414203851288cf 0x11ae31381c688d3) (w 0x11f2239c3750df9 0x125223dc59b099e 0xd0c14f81170e6e 0x11ee2d7847a8687))) (q (q (w 0x56223ec0df0611 0xf9a249c351022e 0x6741ed44958936 0x97c28e419d8716) (w 0xd3429785250a5a 0x97e1a2835b06b2 0x742172c2e50389 0xe8c2ed43db846a)) (q (w 0x130224bc5b90b66 0xf402f4085810a 0x5bc265417d82fa 0x66e0cd82bc896f) (w 0x124a0e8c1db03a1 0x12441f842bd8352 0xdac0b6804287e3 0x136c01d80c68087))))) (q (q (q (q (w 0x19c4307403b844a 0x67421640c78c66 0xe4c20e44938406 0xbde04582f68727) (w 0x12f600083fb0abd 0x132e2b582150a05 0x1e626586b100f1 0x91c11f80fd0445)) (q (w 0x133e02180ca8997 0x12a2043c041010d 0x134e00980830762 0x17f2178c2f10389) (w 0x8a612382410452 0x76c0e284d30dd9 0xbc617885d889a7 0x12a631d87270951))) (q (q (w 0x144a26ac1b1047d 0x3742a5821d0d1e 0x134c1fe857c81bb 0x19b41c0841289bf) (w 0x179425483e1063a 0x81c2f344a989be 0xbc425485e301ba 0x7cc1fe85e481bb)) (q (w 0x376269857d01ba 0x1072178c39b0d8d 0x42410142e985d2 0xdce1b986dc8953) (w 0x88a269c1f70995 0x137e1208247037a 0x3e41b5822309a9 0x42b244d589be)))) (q (q (q (w 0x79c15b40dd81ba 0x9040da8222856f 0x30402144e3848e 0x11fc22487068087) (w 0x13c607984f08893 0x8120d1c1a307bd 0x142e21783df8c52 0x88a15cc2b90799)) (q (w 0x7dc26582410372 0x8c10f81d8879b 0x15c02884b10042 0x1c72010c4c700b2) (w 0x1312011c4c703b6 0x842708023041e 0x83430e849e80a3 0x131402880070006))) (q (q (w 0x1b12001c0210046 0xa1414b40078056 0x9040d981fc8043 0x102400140238486) (w 0x186c06e400389a2 0x15e197838280a3 0x37202cc36901b9 0xcbc1bf41d986c2)) (q (w 0xa5e1e880dc850b 0x372199c33301b9 0xce406e4337866e 0x55619781548673) (w 0x3721b0c36501b9 0xdc406e436586da 0xdb61b780dc86d3 0xe021b1c36301b9))))))))) (q (q (q (q (q (q (q (q (w 0x53406e436f865e 0xdc61eb80dc829b 0x3721bfc3d901b9 0xf4c06e43318662) (w 0x53e0a780dc8703 0x3720a8c15101b9 0x18cc06e43838c5a 0xf4e35280dc87a3)) (q (w 0x37219ac33501b9 0x63c06e4395872a 0xf5e38080dc831f 0x3721ecc5fb01b9) (w 0x7ac06e44b18d0e 0x131633580dc83d7 0x372098c13101b9 0x1a2c06e40a98152))) (q (q (w 0x6261978188898f 0x372231c46301b9 0xb8406e41d783ae 0x6860d080dc85c3) (w 0x372192c32501b9 0xcbc1dc44cb8e52 0x11a619784688773 0x372249c32f0925)) (q (w 0x31c06e44d18d96 0x376197819c818f 0x220cec32f0345 0x6a41f240098006) (w 0x1414002857e8347 0xcbe1b1832a800b 0x42c06d81850781 0x76c0e886910cb6)))) (q (q (q (w 0x13c20c2c6390186 0x1a4432b810b0332 0x66600181e507b6 0x1a4408580db0381) (w 0x36e0cc81390cae 0x16d4266828b010d 0x1a4410d851506d6 0xc06d86bf0cc2)) (q (w 0xc21e86ac8217 0x42c0c285668333 0x42c1d985ec8217 0x36e34880db02fe) (w 0x662085c5fd03f9 0x16d20c1c18302da 0x424197418582ea 0x11f20ccc279094a))) (q (q (w 0x16d414381990306 0x10bc31c80c30926 0x894359842d030a 0x66623e8638830b) (w 0x7f4084844507bd 0x90c0c885fd02f2 0x60c16b83170482 0x18e406f86b30332)) (q (w 0xc11280db030a 0x904085824282f3 0x18a404480c100fa 0xa2c14381790582) (w 0x18e435980df0b6a 0xc11280db030a 0x3060618225085e 0x88a02fc00300bd))))) (q (q (q (q (w 0xc22b40c38006 0x42e001819681b7 0x11d20a3c003028d 0xc26d41798006) (w 0x61600185288307 0x150a0cbc00309b9 0xc2ba41998006 0x50600181408383)) (q (w 0xdaa111c0030729 0xc15a42798006 0xa2e0018292850f 0x34a149c00305d9) (w 0xc2dd40d38006 0xbb600185fc856b 0x3ca18bc0030e35 0xc0eb40f38006))) (q (q (w 0xdae001864a83af 0xc921cac0030c55 0xc0be43258006 0xee001803a82fb) (w 0x31a1d9c0030c21 0xc26740c78006 0xf6e00184d28783 0x13521efc00309bd)) (q (w 0xc15b443d8006 0x111600184e2856f 0xf32021c0030085 0xc11443cd8006) (w 0x30606085928007 0x3042f784010b89 0x354033805e8183 0x1b22033c2410326)))) (q (q (q (w 0x142a06ac47f0dee 0x7e41bb4229844a 0xf5e0fc83d686ef 0x131a22bc09900bd) (w 0x644069447583d2 0x80c09c80030dfe 0x5340e740d3843e 0x64606182048273)) (q (w 0x3cc07e8227028d 0xb40c28146844f 0x11f624b8420828f 0x18c2069c1e301a5) (w 0x77c03f436186c2 0x77e1d684b080ff 0x14a1d6c35f0cf5 0x84428740538ca6))) (q (q (w 0xe8c1ee858d01d2 0x18841d381750e6a 0x175430e84210846 0x7cc1d8813a81d3) (w 0x4ee1d2865d0026 0x71a1d8c3b30c45 0xf1c00b43dd88ca 0xf7632783dc802f)) (q (w 0x3a410e868f0a1d 0x11941ee854688cb 0x2e41e043dd83e6 0x6060cb81990302) (w 0x5e21e0c13f066d 0xd9420b417984f2 0x151c10c80e8882f 0x64e0c9815288cb)))))) (q (q (q (q (q (w 0x15e207ec0fd06cd 0xf742e983af07fa 0x87428784650ac2 0x7221b3c54701d2) (w 0x5e428543dd83b6 0x7740e441798ce6 0x77625b83668393 0x3cc0a580ab0c7d)) (q (w 0x52e0cb81868157 0x9aa0c3c1f1061d 0x1ce413c4197858e 0xbdc0ee4465810e) (w 0x7761b380010ac2 0x158404482150a1d 0x3a40ee858d0002 0xd9c000856100a6))) (q (q (w 0xd8c36e81a080a7 0x776214855281d3 0x14a1b3c3d90049 0xf1402942f385e6) (w 0x31e1b480c6878b 0x14a169c2d300a5 0xb5402940fb81f6 0xb5e16b805285ab)) (q (w 0x14a17ac2f500a5 0xc1c02942a98552 0xab61568052860f 0x14a16fc2df00a5) (w 0x3d402940ff81fe 0x406080805281eb 0x14a18dc31b00a5 0xc2c18440538632)))) (q (q (q (w 0xac618582b08613 0x40a159c30b0565 0x7fc03c41038616 0xe0f1800280f3) (w 0x162207ec1f701f9 0x8940bc40d781ae 0x2ae0fb80aa82f3 0x1a0ffc1e10dad)) (q (w 0xd9434440078696 0x1ce03984208617 0x1d218cc4050b5d 0xfec2d7434b85aa) (w 0x1be4045829886d3 0x10242b981e108c6 0x16dc000855b03ea 0x12418c847b06d2))) (q (q (w 0x9cc138804d0096 0x12b4206404984ea 0x1360d4815a8097 0x12ba0adc1010309) (w 0x12404940a5814a 0x78602482768127 0x17e200cc0490031 0xb5420840498092)) (q (w 0x9ce041865284e3 0x786128847103c1 0x6f608081bd0485 0x111411f81010185) (w 0x9d61f7843484a3 0xe5c06284b90839 0x3d4080805e84ef 0x37e06f83088533))))) (q (q (q (q (w 0x8fc120805d05d9 0x35c06d405d83de 0x35e0ed81410dfe 0xf420a0c1ef05c9) (w 0x86c2fa41318262 0x14dc119870485cb 0xc6621485f48467 0x16140d484c90ad9)) (q (w 0x105421c85ef03e6 0xb6438883d90bc2 0x154c134823308e6 0x17d4210838f0632) (w 0xbee17d87328467 0x9e411084650915 0x88617d816f083e 0x5b4141806b00bd))) (q (q (w 0x4c298800b0316 0x11406580b90916 0x884021873302de 0x15b2021c2fb0302) (w 0x1040a581330002 0x5bc021848b02e2 0x10e07980b48083 0xa342cc80410a35)) (q (w 0x10620d820f0436 0x45c14f8685000d 0x6d43878164800f 0x91c1208183044a) (w 0x15543478504808b 0x127c09987248297 0x1c7c0e2416f8c9e 0xc416d80b482e3)))) (q (q (q (w 0x10840ba82d08063 0x62e0d780f28303 0x7120d7c68f09fd 0x5bc28040e181c2) (w 0x42405d416f8426 0x3860f780e08177 0xa4c23a822b01a1 0x59c0168222836b)) (q (w 0x7a40a681d7036a 0x3f422b80b082cf 0x2aa07ec0f303d2 0x146a001c0030316) (w 0x6140e740ab84fe 0xc0f48163005a 0x2b43208080805b 0x7a431f80f3005a))) (q (q (w 0x3cc01680b305ba 0xa12016c1e90c7e 0x145a056c637024a 0x4842a7807d042e) (w 0x55c12986370ad2 0x2d420c80030026 0x2b40b540b383d2 0x59c05981ed0c6e)) (q (w 0xb404c82ed04d2 0xc0f480b50026 0x62416e8147044e 0x12a4001402d82ce) (w 0x8c407e4099843e 0x26431b801305b6 0xb42d4800303d2 0x7a411380308133))))))) (q (q (q (q (q (q (w 0x153a016c02d0b52 0xb404081210416 0x55c00182530ad2 0xe0f6809902ca) (w 0xb607f82d70169 0x22018c20d0a29 0x14ca040c133024e 0x53436b40038006)) (q (w 0x266299800303c6 0x5240b084670391 0x14cc0f18722815b 0x2b629982ed015a) (w 0x15a2059c2190be1 0x592056c0ad0002 0xffc2f940fd8426 0xe1c0ce41218456))) (q (q (w 0x74a092c3f307ea 0x78c090823d0136 0x14cc0018099015a 0x26607186488007) (w 0x18ec12984670d41 0x153a056c53303de 0xc22071c4e903f6 0xfbc20940e581ca)) (q (w 0xf142a74121886a 0x5262038058828f 0x51c29d82710a9e 0xe0a0a3c54d0a9e) (w 0x153a0b0c40705aa 0x18406641638822 0xbd418d82c10e62 0x1bc03b850101f6)))) (q (q (q (w 0x151404b82c7088e 0x9a429c83e10a92 0x38c0b0851d0056 0x14ec0f981f9028e) (w 0xd9203bc54f03ce 0x58c03b8541080e 0xb542a781e70a76 0x21437640778a9e)) (q (w 0x153a042c5390a02 0x10542a7414785aa 0x1d203bc14700ee 0x153c0a3c1f308d6) (w 0x13020b0c0010a72 0xd9c1e941638116 0x429c405980b2 0x616347850082cf))) (q (q (w 0x1dc071847f01d6 0x6262a7816703e6 0x1dc0c482ef0309 0x59c0f981610aa2) (w 0x11dc24281858a9e 0x1dc15182cd04da 0x6261ae80e30056 0x153c0b381f30b0d)) (q (w 0x6407380a0833b 0x1a9c0d281a70356 0x15241cb8113049e 0x11dc23c826b00a2) (w 0x121c2a2843f091e 0x6142468483090a 0xb340b085510a7e 0x38c01580770546))))) (q (q (q (q (w 0x153c0b381f306ba 0x14f200cc19d0312 0x8942808077842a 0x154c143823f056a) (w 0x6428e81f90556 0x660b085510a9e 0x1b3c042810703fd 0x153c29c80e3013e)) (q (w 0x1504336854e810b 0x7cc0b340198032 0x21200cc54f0032 0x101c29d80d700ee) (w 0x7cc26881610aa2 0x15342a780010a72 0xb6420b40198032 0x12e226804a80ef))) (q (q (w 0x3ba042c3170395 0xaac2a940a1821e 0x41c0b140e38456 0x429c86ed0792) (w 0x429c80e303a2 0x39e07a80da81c7 0x8fa033c067047d 0x10b2073c24101ce)) (q (w 0x14ea077c42b01ca 0x6600c80e307fa 0x10a071c38b0671 0xbe0f88083005e) (w 0x17da021c0270125 0x3fc05a40f585de 0x62c1e640b585be 0x55c09586a082c3)))) (q (q (q (w 0x58e00185808257 0x59e1cc867f0d99 0x15c0a780e30219 0x95412e8009004a) (w 0xecc194832d04b2 0x38e106859680af 0x6421187350549 0x140a0c4c20b030b)) (q (w 0x3860ab818901c2 0x146403c81ef02dd 0xb5420a407981c2 0x3ba0b7c1f901c3) (w 0xcfc19b4189870e 0x6760ba855c8317 0x620d5c2f90b21 0xb642ac41b5836e))) (q (q (w 0x15542038058836f 0x7220ebc1e70393 0x7ec27541c98456 0x15541f7823e83d3) (w 0x13440e48413080e 0x98c2af41c983ae 0x7b61e380ee83af 0x155420383630665)) (q (w 0x941f483c70c86 0x7fe13481c90ace 0x126c23b81d70d91 0x8860e4856703fe) (w 0x884074c0e9065d 0x1b241368261049a 0xb0c0ff849b08ee 0x159c1ae81570546)))))) (q (q (q (q (q (w 0x5720ffc02b0392 0x102c022840f0782 0x118407a850304f2 0x1b2413084a10912) (w 0xa8c24d8477098a 0x128c0e4856706ba 0x1572022c2c30056 0x108c17c80ef06e2)) (q (w 0xf9a022c0450ad6 0x1a9a0aec61303da 0x5742b541ed872e 0x159c1ae82a303da) (w 0x5760ff85630392 0x11423b826b0abd 0xb0c015815d0936 0x1160e485670546))) (q (q (w 0xf5c0aec4050abd 0x1552022c0450a3e 0x157c32181ff8812 0xf436083be8443) (w 0x60c117803502fa 0x9e412180870d5a 0xf8a043c61d0472 0x89e1cb80f50da2)) (q (w 0x140c113819d0ad5 0xf1c1bf8371010e 0x147c0d480190442 0xc741a7815d07ae) (w 0xa8c13482c3013e 0x1140d281c90ace 0x75c1bb80e8810f 0x11dc130826d049a)))) (q (q (q (w 0x3d4177848501aa 0xd7415182c301d6 0x6431a856b0056 0x1141bb851f0352) (w 0x7242b380870ac6 0xd4005803a81ab 0xf41dd82b100d6 0x1ab40c1822f02fa)) (q (w 0xdfc1b882790486 0x1554134809f080e 0x147c0d48019056e 0x159c043856306ee) (w 0x140c02281a50392 0xc22005c22101aa 0xd60f386070132 0x2e16a800b036d))) (q (q (w 0x157c005843903fd 0xee068800b83d2 0x157a022c1c10031 0x1ae01d85690592) (w 0x154032816b02a9 0x59a032c2b300d2 0x45c1ab81a90546 0x21e0f8825680d3)) (q (w 0x26601d84bd0ad1 0x53426581310049 0x356327801881a3 0x72074c3fb09e5) (w 0x16c081401d8d6e 0x83417f405b80aa 0x76c32784ba8207 0x87c00e41318dda))))) (q (q (q (q (w 0x7408184ee803b 0x13ba00ec13109d6 0x10841c483a90422 0x6430e84e50c42) (w 0x1a3200ec423003a 0xb641b741038352 0x12ec19386a08263 0xff42764155853a)) (q (w 0x67c11f415d803a 0x9419c81530326 0x55415f836f0386 0x7cc20a841305b2) (w 0xe8c1c3815d09f2 0x740ba8421051e 0x54c331828e82a7 0x54e21182f90846))) (q (q (w 0x7c41878273097d 0x57603584ea82ab 0xf6a0a9c15309f5 0x5b400c416182c2) (w 0x15fc14d81ea82cf 0x8642f6416b8bfe 0x5f61fe857e82db 0x60e0b585eb0516)) (q (w 0x83400c86470acd 0x164c0c185150422 0x60c018419383de 0x64c2b340318b26) (w 0x34c0be40318062 0xc60b585eb0062 0x62069c1330031 0xef400c4127824e)))) (q (q (q (w 0x5ae0bf817a8267 0x11a0bbc17f02ed 0x6cc00c404782fe 0x5f60bf83c282f7) (w 0x620c1c3ab0031 0xf400c4193835a 0x6763298018807b 0x620cfc6610031)) (q (w 0x1afc00c41998332 0x6ce1008018835b 0x620dbc3530031 0x8c00c415f82be) (w 0x66e0cd80188047 0x6209dc17f0275 0x61c00c41c185ee 0x7261288018830f))) (q (q (w 0x1c5a048c0910031 0x20400c417f82fe 0x75e1a380188103 0x72a00cc1550031) (w 0x5560ce800901a6 0x5920a4c1490b09 0x20404241e9842a 0x101c2c140858366)) (q (w 0x60e0c1828e8367 0x9120f5c0810749 0x101402c4125824a 0x48202cc5850aee) (w 0x26e0f386490136 0xf5436e80f304e9 0x79c02086430136 0x101c2bd405980b2)))))))) (q (q (q (q (q (q (q (w 0x7ac10981b281e7 0x5940f984d10136 0x102c000800b02f2 0x38204dc1fb0842) (w 0x104c04d83ed01de 0x2e000800b03e6 0x84c04dc1eb0075 0x81c0d940ef841e)) (q (w 0xc740fd813b09a2 0x401d81eb02ae 0x14d430081b28243 0xee20bcc4d10242) (w 0x6ac032812500b6 0x6ec30082d90c3a 0x7ec005837b084a 0x4840bc818109a2))) (q (q (w 0x1961f0847c80b7 0x4f42ef412180b6 0x105416a805b0242 0x87410d809a80b7) (w 0x10f407781648137 0x102c04d850901df 0x1bba04dc37900b6 0x16401d83af01ae)) (q (w 0x134420984070292 0xf7a005c00b00b6 0x3ca02cc0c30202 0x10142e040c3827a) (w 0x30e26880c306e6 0x12e424887130681 0xe7c268809b083a 0x26e02d80c303d6)))) (q (q (q (w 0x26c177827f0015 0x2e347805b01c2 0x26e02d840b01dd 0x86c28286ff0d61) (w 0xec10c81b5080e 0x26c268805b0016 0x7cc000803a8017 0x712005c00b00b7)) (q (w 0x1c405140818102 0x30e03781548137 0x145a020c0410ad9 0x8a428d40d78cd2) (w 0x1e603c850704fe 0x612077c17b0391 0x16c07040f380d2 0xd601a84688243))) (q (q (w 0x16c205825b0829 0x126c0f680e0824b 0x7ac0d4805b08ba 0x14541a880010076) (w 0xa5403c84ff0016 0x142409284e50056 0x6a402d841306ca 0xec0f5800b0a2a)) (q (w 0x49603c84ff0002 0x9a41b7860308d1 0x401d8125063a 0x19b2092c00b00f2) (w 0x496092850900b6 0xa8c01581970a19 0x1424353849b08ee 0x144402d841306ea))))) (q (q (q (q (w 0xe6c0908349024a 0x401d81eb0352 0x2c28a807909fe 0x48412d84e48243) (w 0x48602d840b082a 0x4841b183b1031d 0x401d81250a22 0x3cc272412180b6)) (q (w 0x1dc28480e10c0a 0x1e427f800b0a2a 0x14428881210a32 0x16c070803500b6) (w 0xecc1e440358156 0x1e624786e680b7 0x9b2055c08302a9 0x66a070c2a30596))) (q (q (w 0x45413340f3826a 0x456190831f023a 0x35a017c055005d 0x1640734035806a) (w 0x148c0f7855680ab 0xae400d40598b2e 0xaf40c680950226 0x12bc2538461091e)) (q (w 0x7aa00dc399022e 0x19742f94095843a 0x17d206bc0350112 0x7ac20a821d0c4e) (w 0x39e06b85f303e6 0x17d420982e30385 0x1bea089c1f3012a 0x4ec2d685850cf2)))) (q (q (q (w 0x105410e82c30466 0x39c08985e1022e 0x6a40f980d701d6 0x50429b800b0bde) (w 0x35e04f85f303d6 0x35e06b834b0be5 0x17cc06b81f509f9 0x216042803481af)) (q (w 0x35a073c0fb0069 0x22401a40d78d36 0x15b410b81dc8113 0x35c2b682e501ae) (w 0x17d406b804081f7 0x10607d80350c3a 0x62a06bc2f50069 0xd207dc14d06da))) (q (q (w 0x47610b81138c3a 0xd2090c1330305 0x7c058407d80fa 0xbe0178222803f) (w 0x1a4c097872508dd 0x49610981ea8163 0x10840ba818902f9 0x2c416a81250a6a)) (q (w 0x7ac00581f300ea 0x1d62058165055e 0x71404580bb08dd 0x7cc03a81c70d1e) (w 0x14cc1fe852080eb 0x10da058c1db00ea 0xec2b440bb8002 0x177c06385aa824b)))))) (q (q (q (q (q (w 0xd6c1a683590a6a 0x22e04584b2818f 0x4ce0b382990045 0x15ea04fc09f0589) (w 0xb6c017413587fa 0x4ee1fe8582805f 0xd209ec2190249 0x2cc0924141875e)) (q (w 0x33606680348293 0x1a8204ec09d015d 0x48c24e40af825a 0x74403381d28247) (w 0x2c1db406783b6 0x13e400584f6829b 0x16a400585a682f3 0x86030802082f7))) (q (q (w 0xc8a030c00b0875 0x7ac0db40318062 0x40e1a881028303 0x3820c1c24903c1) (w 0xd6c0d140e186b2 0x31e1a280c6830b 0x1020c4c2350081 0xf54020418b852e)) (q (w 0x63e1158040831b 0x1020cbc2250081 0x8b402041a386fe 0x6ce11780408357) (w 0x1020dbc2370081 0xc1c02041bb86e2 0x77621880408393 0x1020f0c42d0081)))) (q (q (q (w 0x10ac02041ed885e 0x2e605c80348083 0xd203dc07b0069 0x3dc01a41f585fa) (w 0x3e607c803481ef 0xd201ec03d0069 0x32401a40f181e2 0xd606580348193)) (q (w 0x32e0f080e50081 0x102072c3c703b9 0x772020c3c70602 0x2240e341ff8312) (w 0x812100c21d038f 0x37e0c481ff01be 0x62603e80d70581 0x49201ac03d0069))) (q (q (w 0x7fe0b2803d8416 0x78207ec0fd0be1 0x63c0f64205831e 0x6cc0d5805e841b) (w 0x83e07382468357 0x109a008c0110199 0x9f40c1421f83ea 0x4600881888307)) (q (w 0x80a110c63b08b1 0x42b5416782ce 0x8960c782448447 0x782113c6e50385) (w 0x110c2f842298316 0xa9c1d6422b83f6 0x16a2070c02b01c2 0x5a401885dd069e))))) (q (q (q (q (w 0x12e025802682d3 0x8b617681c903d9 0x12720b3c1b702cd 0x48a069c0d3024e) (w 0x2542ef4123825a 0x2560f981c7028e 0xa62080c1010e15 0x49e11f82410326)) (q (w 0x19a096c0d30389 0x8740964067831e 0x64405c805e825b 0x2e609681c680bf) (w 0x1272096c6c30a59 0x6c402f41918382 0x64e07381bd0486 0x177405c81db0269))) (q (q (w 0x6cc06d40b9812a 0x7c407b8241048e 0x3de1da84f481b7 0x3fc16f801f0169) (w 0x36031800c803f 0x73c17083ff031d 0x2e421185de80c7 0x170209ac2e7016b)) (q (w 0xe440c2804f060a 0x1262cf84d70092 0x3b402482eb0b81 0xb3c07583110542) (w 0x124047809a8093 0x1b0c0d480270222 0x15ec29682cf01d6 0x7c40ed81ef09ea)))) (q (q (q (w 0x10fc2ed80950bba 0x12b424484af08c2 0x13e09a84ab08f2 0x50c02480710125) (w 0x12c0d4859f0222 0x18a024c0eb059e 0x4c051849d011a 0x1242bd86ed00de)) (q (w 0xb3c0758159027e 0x6a408780950bba 0x3dc0e281230a5a 0x714091852d0d86) (w 0x2542ee85db009e 0x12242578461087e 0x4d42558479095a 0x126096840c8027))) (q (q (w 0x13e04a85dd03de 0x122031c6c30819 0x177402781c50246 0x3da009c013012a) (w 0x17740098049859e 0x1942ef4013812a 0x18a009c0130172 0x12604a85dd0092)) (q (w 0x7c40c380d50939 0x23c08f8158809f 0x10c34081a70286 0x6fc082819d00de) (w 0x10fc2308191004e 0xf242bd8049095e 0x3ac167859f09ae 0x97c296804f09ea))))))) (q (q (q (q (q (q (w 0x2e42ef85db0122 0x34c04a85dd0026 0x177c00986830026 0x7d405a40138172) (w 0x4e00980b90bbe 0x9e022815b024d 0x2e42ef801305e5 0x10e0d582428027)) (q (w 0xa62022c19703c1 0x7240cc40498346 0x18e0f6804f8486 0x2f401a4065832e) (w 0x1f4008403581ae 0x662008c0d705ae 0x91c120808f8366 0x4c00085628123))) (q (q (w 0x24e0cb82028027 0x17c07c81b90479 0x124032405f8462 0x1a6414c4049808a) (w 0x83204ac18f03c6 0x894176809b8392 0x1122051c1e3012a 0x1bc06640b581d6)) (q (w 0x34e17984fa8173 0x2ae0f580ab09f1 0x7240cc80350085 0x35c16a806500a6) (w 0x9bc04e403581ce 0x440c4831b0192 0x35c07382d700fa 0x8c04782468023)))) (q (q (q (w 0x21401a801103fa 0x26c0cc401181ce 0x440c782430047 0x3426c403581ce) (w 0x83c00f82410066 0x39c03d81f10386 0x7e0cb8192801b 0xce0a581f30b01)) (q (w 0x3a021c2190a69 0xc6c016828104de 0xb5c03e81e50312 0x492007c0d701ce) (w 0x6840e5402d8002 0x11a029c385004a 0xab415481cb002a 0x56169831b0582))) (q (q (w 0x7c11481b30179 0x542d4800700a6 0x14cc2f8858109f2 0x3406480cd0696) (w 0x35c016808900ce 0x1e00980e7006a 0x65c0b3829900c5 0x7e14c8242802b)) (q (w 0xd2c092821b000d 0x10cc2038048806b 0x49400383c50b06 0x49410b80350696) (w 0x89201ac0070696 0x540f440238046 0x11e01a85f1000e 0x3fc0f2818f0481))))) (q (q (q (q (w 0x17c410e80468093 0x392003c007006a 0x6940cc83e50392 0x11e0718556806b) (w 0x242029c3fd000d 0x147a031c0ff03e2 0x6542b740658432 0x4203dc197031e)) (q (w 0x18c03d812703ca 0x15540f2802680f7 0x9e03d80630436 0x7741cb80c5002d) (w 0x6640da81c909ee 0x90a00bc355034a 0x1ee10d806381ce 0x13ac0c78119002e))) (q (q (w 0x81200bc01300ce 0x5c276407d831a 0x5e0298007004e 0x8e0f280ff0045) (w 0x160a013c52109ce 0x9c00b80d30046 0x342aa401780a6 0x5c0298219001e)) (q (w 0x13aa006c017043a 0x34276821900ce 0x160a006c01700a6 0x14c00680d30092) (w 0x5410a856e801b 0x3e003801107fa 0x854023819f003d 0x12ac23c803500c6)))) (q (q (q (w 0x19c000806b081a 0xd541cb800f031e 0x3600680070026 0x1ea007c18f009d) (w 0x1abc0c781c90332 0x1f42b34011800e 0x19c00782990022 0x834003800d0d5e)) (q (w 0x1c32880070d5e 0x63c1fe856e801b 0xf1c0f08213032e 0x45c062849b0206) (w 0x460c786ae801f 0x171200ac3f90451 0x44007801507f6 0x3e003800d0026))) (q (q (w 0xff4290806700c9 0x36003800d001e 0x1e0068443000d 0x58a006c16f0b8d) (w 0x55c006816f0812 0x4cc101400d800e 0x4610a8058801f 0x3408081ef0175)) (q (w 0x560d58007031e 0x18a008c1570021 0x8740074017845a 0x17400b840b03ee) (w 0x3c10e80ee801f 0x44093400f802e 0x1c00b800f043a 0x892006c015001a)))))) (q (q (q (q (q (w 0x340f18095045a 0x9ec006c007002a 0x1c051800d0b06 0x4c1a68030800f) (w 0xbcc003400d8816 0x5d41c3817c800f 0x85c092400f8842 0x1604005857e8023)) (q (w 0xe4c0c1831e802b 0x32a00bc2e9062a 0x1041f1401f801e 0xdaa011c2a30626) (w 0x8742b540278112 0x7840cb81fe8063 0x1060fd85ea806b 0x7a024c14d0bd5))) (q (q (w 0x14ca027c0070016 0x474092405380ea 0x8fc06c810a80b3 0x65c02281ed0482) (w 0x4940a481f904ca 0x3c01a406380b2 0x18c299800f8016 0xd609280630086)) (q (w 0x59410280dd0125 0xf84379820b0b02 0x494009800f0092 0x2c0b6400f806a) (w 0x1141e381028087 0x124424d820b02ca 0x3c05980430e56 0x3e0098125006a)))) (q (q (q (w 0x1260cb81e300bd 0x9a007c3f9001d 0xafc057402783de 0xa7405684150012) (w 0x3c211805303de 0xce0df80328013 0x17e20981310829 0x17a030c5eb00c2)) (q (w 0x1bc42c0405f83e6 0x53403081a900be 0x6fc009800902ae 0x3c0338421071e) (w 0x18e07c81aa8013 0x91a004c3f90011 0x172031c23f00c6 0x5202ec165032e))) (q (q (w 0x3c1f08067080e 0x6ac078824080cb 0x7bc03181b905da 0x14c02e821100a6) (w 0x1860df806080bb 0xd0c02fc05f0be1 0x6a40338033028a 0x19402e815700c2)) (q (w 0xce009800f0012 0x55c019821d00bd 0x3c004806500ba 0x44c0a4400987f2) (w 0x117424a400f83f6 0xf642d586cd0546 0xd4410c81a909f6 0x1141e380430732))))) (q (q (q (q (w 0x3c059803d02ca 0x46c00480070226 0x85c01a8013024a 0x12405d400f824a) (w 0x15ac28f82130aae 0xce00780010226 0xff4186801b0819 0x9dc24d82f1030a)) (q (w 0xd5408b839f07e2 0x65c11485670037 0x15ac019817f0aae 0x2400380130226) (w 0x11a019c001001e 0xd628f81610422 0x45201ec0970abd 0x129c247868100e2))) (q (q (w 0x78c09c4043881a 0x23401e8555031e 0x11e415080230086 0x3ac25684ab0912) (w 0xd40ae84eb081a 0x81c2b3800d0732 0x3c00480070026 0x428f80330986)) (q (w 0x3601980010062 0x6141e38205086d 0x159c1cc83f10936 0x3c0068031040e) (w 0x3601980010026 0x1c007c207003d 0x9e013800c8047 0x3410e81ef02e1)))) (q (q (q (w 0x32013c023004e 0x8740d74031876a 0x8c01385350162 0x13c2f54027801a) (w 0x2c2f64033840e 0x87406d40358be2 0xcc01a8041001a 0x1c00780348067)) (q (w 0xf602280fc801f 0x106c004800b0316 0x69434f400b801e 0x5ec015821d00c6) (w 0x7cc20983d90676 0x3c1cf800b0bd6 0x34004803302f2 0x2e0098027022e))) (q (q (w 0x81c00680670275 0x3c00f85ec801f 0x12007c00b000e 0x341fe821d00ce) (w 0x17c2002c00b001e 0x2e04481130cba 0x7c2f8400f801a 0xf8400480070616)) (q (w 0x78200fc00d000a 0x160c0c781d10662 0xac07585c90896 0x13ec0f984130b1e) (w 0x7c01185f10b56 0x240038031001e 0x4c1a88117001a 0x3e01380050352)))))))))) (q (q (q (q (q (w 0x7e1a880790931 0x7c08183c70079 0x16a200fc41b0616 0x7c32e84f90476) (w 0x340048089076a 0x6a41a88399022e 0x3c0038013004e 0x3e007821d000a)) (q (w 0x4fc27d82cf08bd 0x160c0c781d10456 0x45c00683fd0046 0x9c0d4801306a2) (w 0x6c0038005001e 0x240138005001e 0x75c002c0070026 0x4aa006c2230013))) (q (q (w 0x2429a81ef0442 0x13ea007c005001a 0x1400680090032 0x17c40ed813a8033) (w 0x224113401b83d6 0xff42f8401f8036 0x161c340402383d6 0x74c046801f01d6)) (q (w 0x6c0118583031e 0x3c1aa8019059e 0x340f580090be2 0x2600280070026) (w 0xa006c4bd0059 0x7e4290400383ce 0x14042800c801f 0x2ac1da80e88033)))) (q (q (q (w 0x2c200dc005001a 0x1400683cb03de 0x8e0cb81e8803f 0x119c10a81ad02c9) (w 0x64011815503d6 0x8e002800d0012 0x2da013c1810791 0x114401c80bf00da)) (q (w 0xe7414884810882 0xa434080cf002e 0x12bc229843f089e 0x12d410a804b091e) (w 0x3ac30682ef094e 0x1034256848901ea 0xa606182cf06aa 0xa41cb847f002d))) (q (q (w 0x6417780eb0096 0x12b424784b50912 0xb3c1aa840d094e 0x3400d801f0046) (w 0x4c00380050012 0x8640898034800b 0xfdc0928217024a 0xfdc0024007800a)) (q (w 0x5e0a680348013 0x5200cc4030009 0x1c04486ed0806 0x5c10e8007800a) (w 0x5e0f981c6802b 0xd421082110181 0x1c10e8007002a 0x3a003c00507ee))))) (q (q (w 0x2c01640038006 0x3e00b81248017 0x49404486ed007d 0x3a00ac00b0432) (w 0x2e00580150432 0x56056800f8022 0x5400bc0370025 0x119a00ac005000e)) (w 0x76c376802f08c6 0x3c00a80190b02 0x2b 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,53),(1,1121498020094328872),(2,1867902),(3,15301738541),(4,1867897),(5,8053432348),(6,180),(7,12080578605),(8,98964099932189),(9,1867876),(10,1117018065403314221),(11,8412287316893551140905),(12,1867831),(14,139100503080984),(16,131955422724237),(18,1638599),(19,100617461628972),(22,1474680),(29,16711581748),(31,16644489336),(38,36574175336290705454956569),(40,136904567095398),(41,99517077585960),(42,132503702012000),(43,74962256316237807839781032),(44,139100301492269),(45,15369429173),(51,12282404990),(52,34155881083305462564462617),(57,2072805),(59,136902688047206),(63,1031424932129742981),(64,12349513772),(67,1117018613817221240),(68,12147925020),(69,99516675170390),(76,1474612),(79,109959283679257),(80,10921224683490514378760),(82,62643601717871994527055767083008860168),(84,139103590490214),(86,136351589531688),(90,279803768724151298359854080025),(92,990879888347201557),(93,12215287929),(99,1134975283939385449),(104,125906363687014),(105,83571205996568),(107,14831845404),(111,1071959527933329505),(112,36574175444392491486617625),(115,10805313564),(121,125906229305388),(125,1121497474567315558),(142,16978976813),(144,16980484140),(146,12080578612),(151,125906229436456),(157,138550679928953),(158,98964436090925),(160,12282404892),(163,16980582581),(167,100616522457190),(168,100617059360870),(169,99516003876888),(170,12147916844),(175,16980344876),(177,136347495350312),(178,12483231802),(180,1117024664285675625),(181,1053944579064422445),(185,16980484301),(187,837765199679471661),(205,125905088454700),(208,8560181062994285076582),(221,131407411134566),(235,2072620),(236,132506789388390),(239,1139543212245155942),(245,16711589932),(253,2039961),(256,101167217483821),(259,2072817),(260,828761848581095510),(271,16980475932),(285,2292179711696774707165239630397465),(293,16912474236),(317,16912449591),(324,132507057823868),(327,1917132),(334,12148088995),(349,129757741818020),(362,16711884896),(377,2072672),(385,3416373),(397,990910679237263456),(402,125907571744870),(410,1071984266945257574),(412,130855172620390),(414,38387564200851426981093421),(421,16711589984),(432,129757741654118),(433,136904835899494),(435,16711737446),(448,132507191599206),(458,15369412756),(464,1085496718383685796),(470,1693419985244069913),(473,15369412773),(484,12282405028),(487,13134590746619499880489),(491,16711491686),(494,100617461989524),(543,3547417),(551,84628386370159656615223316),(554,125906430894124),(560,3547433),(563,1116992224263053432),(566,139104865828984),(583,3416421),(607,138549337817212),(778,1139547061073256568),(783,1491047),(785,127558718529700),(817,16980467941),(843,1387164214124421140),(846,136904768684201),(870,89464679944432381115793433),(877,1139541013222031412),(878,16712007863),(886,12282405012),(919,102816686727334)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2444683,get4 s2444683 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2444683 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (w 0x3c029837d0d39 0x1a007c01505b2 0x4200bc005002e 0x54005807703e6) (w 0x162005c00f002e 0xf3a007c5f1015a 0x6a41f58499091e 0xa8c1f08169001e)) (q (w 0x1c1cc800b0b52 0x3e2f882f30026 0x41c23340118432 0x76c37683c90e5e) (w 0x4409280190b02 0x3e007821302ca 0x3ea008c05904f5 0x16ac2c182a3067a))) (q (q (w 0x4400180590a6a 0x2c00280070026 0x12001c00f024a 0x4f400182f30496) (w 0xa7404582088007 0x3c00281f30802 0x802001c00300a6 0x4742d5401183e6)) (q (w 0x47427d40158016 0xe640fd80150476 0xd440d48117001e 0x5e00380130006) (w 0x49400581470b55 0x4a00cc00f002e 0x640a9800700d2 0x3c00b812503f6)))) (q (q (q (w 0x2e434b40178006 0x116c18d83030042 0x85c36680e701ae 0x7ec16a80d3002a) (w 0x45c00583e1024a 0x1c00181a90026 0x5c1a5800f002e 0x440924003801e)) (q (w 0xfdc001800f0432 0xbcc2f84003800a 0xc013802c800b 0xc0f5803e800f) (w 0xe004802d0012 0xe0018009000d 0xa003c089072a 0x1c10e815501e6))) (q (q (w 0x8740aa40098176 0x119c094819a8017 0x1c005821d0006 0xe82003c009024a) (w 0x17c2004c00303b2 0xa003c0070276 0x344001400b864a 0xf240978002801f)) (q (w 0x115410e81408023 0x5aa009c00303b6 0xcb400140158702 0x6612e8002802f) (w 0xa00dc1290005 0xcac001401f826e 0x8e1d380028043 0xa013c6db0005))))) (q (q (q (q (w 0xa2400140298c2a 0xbe0548002805b 0xa018c2bb0005 0xecc00140338c46) (w 0xde0288002806b 0xa01cc3630005 0x77c001403d83b2 0x10603f8002807f)) (q (w 0xa021c0570005 0xd8400140458cc6 0x1260398002808f 0xa025c0870005) (w 0x4c04c400380b6 0xb40234013800e 0x75405083dc805b 0x29c227808d00de))) (q (q (w 0xeb4257843f08c2 0xac1af81db01d6 0x6400f8020809f 0x43400480148033) (w 0x12fc00d814f066a 0x13ec04f804f00aa 0x16ac01e81db0102 0xf7400d84be8013)) (q (w 0x640048083002b 0x440a0803d005a 0xac05283ac8013 0x10400a4019813e) (w 0x16ac00c84fb0106 0x17b406381a90016 0x440ed80810012 0x1c04c80130be2)))) (q (q (q (w 0xec0f98036800f 0x106c000c001000e 0x15640708566800f 0x109a004c51f09d6) (w 0x8c147400b804e 0x4e01480468023 0x4200ac0070275 0x12400a401182e6)) (q (w 0x17c4022846c802b 0x5a003c007002a 0x159c126804d021e 0x81c28f85590012) (w 0xfa004c01d0006 0x5e0078043006a 0x75c00780470011 0xbcc0008011000e))) (q (q (w 0x40eb811d0002 0x87c17380b48013 0x106c090815f000a 0x16a409285eb023a) (w 0x58c0098003040e 0x734000801d0012 0x4400b4003800e 0xf5c0d08032800b)) (q (w 0xc01c841106ce 0x1c01c86dc800f 0x75c00040038006 0x260178000800f) (w 0x1c000811d0015 0x54406f81768017 0x6ec1c683390212 0x1c008828f0062)))))) (q (q (w 0x2c012800105f2 0x2600a800907ee 0xbca002c0050001 0x400a80050012) (w 0x1c02c8000800b 0x12c0014001800a 0xc0fd8001000a 0x2001c3ff0003)) (w 0x19c00640018c3e 0x30002 0x0 0x0)))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 5 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1.H2 := by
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
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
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
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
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
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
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
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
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
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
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
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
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
  intro h28 h30 h58 h59 h64 h73 h96 h105 h107 h109 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u94 := (R u30 Z1500 30)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u59 (R u57 Z2919 57) 59)
  have u49 := (R u59 (R u57 Z2920 57) 59)
  have u25 := (R u59 (R u57 Z2922 57) 59)
  have u122 := (R u121 (R u105 Z2933 105) 121)
  have u123 := (R u121 (R u105 Z2937 105) 121)
  have u125 := (R u121 (R u105 Z2940 105) 121)
  have u113 := (R u121 (R u105 Z2942 105) 121)
  have u89 := (R u121 (R u105 Z2944 105) 121)
  have u5 := Z3893
  have u69 := Z3894
  have u97 := (R u105 (R u101 (R u65 Z1703 65) 101) 105)
  have u106 := (R (R (R u105 (R (R Z2112 u73 73) u97 97) 105) u107 107) u109 109)
  have u42 := (R u106 Z2117 106)
  have good : Claims4 f s2444683 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1487,(R u59 (R u57 Z3011 57) 59),(R (R u1 Z18 1) u5 5)⟩,⟨(R u106 Z481 106),(R u101 Z1932 101),Z3690,(R u106 Z481 106)⟩,⟨(R u96 Z804 96),Z2382,Z3961,(R u96 Z804 96)⟩,⟨Z1105,Z2696,Z4047,Z1105⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R u96 Z1581 96),(R (R (R (R Z3206 u94 94) u122 122) u125 125) u128 128),(R u71 (R u65 Z125 65) 71)⟩,⟨Z568,Z2025,Z3831,Z568⟩,⟨Z891,(R (R Z2563 u49 49) u58 58),Z3982,Z891⟩,⟨(R u71 Z1174 71),Z2780,(R Z4106 u107 107),(R u71 Z1174 71)⟩⟩,⟨⟨Z290,(R (R u96 (R Z1655 u94 94) 96) u128 128),Z3373,Z290⟩,⟨Z679,(R (R u106 Z2169 106) u122 122),Z3902,Z679⟩,⟨Z919,Z2650,Z4005,Z919⟩,⟨(R (R (R Z1312 u25 25) u28 28) u58 58),Z2801,(R Z4141 u107 107),(R (R (R Z1312 u25 25) u28 28) u58 58)⟩⟩,⟨⟨(R u71 Z364 71),Z1765,Z3515,(R u71 Z364 71)⟩,⟨(R u71 Z748 71),Z2269,Z3936,(R u71 Z748 71)⟩,⟨Z997,Z2674,Z4027,Z997⟩,⟨Z1424,Z2859,Z4157,Z1424⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u73 73) u97 97),(R (R (R Z1498 u89 89) u94 94) u125 125),(R u59 (R u57 Z3015 57) 59),(R (R (R (R u65 Z34 65) u69 69) u73 73) u97 97)⟩,⟨(R u106 Z485 106),(R u101 Z1938 101),Z3762,(R u106 Z485 106)⟩,⟨(R u65 Z843 65),(R (R Z2430 u107 107) u109 109),Z3968,(R u65 Z843 65)⟩,⟨(R Z1126 u94 94),(R u101 Z2736 101),Z4055,(R Z1126 u94 94)⟩⟩,⟨⟨Z158,(R u96 Z1585 96),Z3211,Z158⟩,⟨(R Z572 u28 28),Z2048,Z3861,(R Z572 u28 28)⟩,⟨Z899,(R (R Z2589 u113 113) u122 122),(R Z3991 u107 107),Z899⟩,⟨Z1195,Z2786,Z4111,Z1195⟩⟩,⟨⟨(R u7 Z306 7),(R u37 (R u1 Z1666 1) 37),Z3434,(R u7 Z306 7)⟩,⟨(R Z701 u94 94),Z2233,Z3908,(R Z701 u94 94)⟩,⟨Z945,Z2654,Z4011,Z945⟩,⟨(R (R Z1338 u89 89) u122 122),Z2810,(R Z4145 u107 107),(R (R Z1338 u89 89) u122 122)⟩⟩,⟨⟨(R u71 Z370 71),Z1818,Z3613,(R u71 Z370 71)⟩,⟨Z765,Z2332,Z3941,Z765⟩,⟨Z1021,Z2678,Z4031,Z1021⟩,⟨Z1428,(R Z2884 u64 64),Z4161,Z1428⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u30 Z1508 30),(R (R (R Z3099 u122 122) u123 123) u128 128),(R u65 Z68 65)⟩,⟨Z497,(R u37 (R u7 Z1962 7) 37),Z3778,Z497⟩,⟨Z865,(R Z2458 u64 64),Z3974,Z865⟩,⟨(R u71 Z1158 71),Z2757,Z4060,(R u71 Z1158 71)⟩⟩,⟨⟨Z187,Z1590,(R (R Z3262 u123 123) u128 128),Z187⟩,⟨Z595,Z2058,Z3866,Z595⟩,⟨Z906,Z2627,Z3995,Z906⟩,⟨(R u96 Z1217 96),Z2793,(R Z4117 u107 107),(R u96 Z1217 96)⟩⟩,⟨⟨(R u71 Z319 71),(R Z1734 u42 42),Z3443,(R u71 Z319 71)⟩,⟨(R u7 Z723 7),Z2243,(R Z3924 u107 107),(R u7 Z723 7)⟩,⟨Z961,Z2660,Z4015,Z961⟩,⟨(R (R Z1389 u89 89) u123 123),Z2837,Z4149,(R (R Z1389 u89 89) u123 123)⟩⟩,⟨⟨Z441,(R u37 Z1873 37),Z3635,Z441⟩,⟨(R u96 Z787 96),(R u106 Z2366 106),Z3948,(R u96 Z787 96)⟩,⟨Z1058,Z2683,Z4038,Z1058⟩,⟨(R u96 Z1432 96),(R Z2909 u128 128),Z4165,(R u96 Z1432 96)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R u30 Z1518 30),(R (R Z3104 u122 122) u128 128),(R u7 (R u1 Z99 1) 7)⟩,⟨Z525,(R u101 (R u71 Z1997 71) 101),Z3827,Z525⟩,⟨Z879,(R Z2484 u128 128),Z3978,Z879⟩,⟨(R u71 Z1167 71),Z2766,Z4064,(R u71 Z1167 71)⟩⟩,⟨⟨(R Z270 u5 5),Z1598,Z3322,(R Z270 u5 5)⟩,⟨Z628,(R u106 (R u105 Z2147 105) 106),Z3876,Z628⟩,⟨Z912,(R (R Z2646 u113 113) u123 123),Z3999,Z912⟩,⟨(R u96 Z1225 96),Z2797,Z4127,(R u96 Z1225 96)⟩⟩,⟨⟨(R u71 Z328 71),(R u106 Z1755 106),Z3506,(R u71 Z328 71)⟩,⟨(R u71 Z740 71),(R u106 Z2263 106),Z3928,(R u71 Z740 71)⟩,⟨(R Z992 u28 28),Z2664,Z4022,(R Z992 u28 28)⟩,⟨(R (R Z1393 u89 89) u123 123),Z2850,Z4153,(R (R Z1393 u89 89) u123 123)⟩⟩,⟨⟨Z454,(R u101 Z1892 101),Z3656,Z454⟩,⟨(R u96 Z798 96),(R u106 Z2372 106),Z3957,(R u96 Z798 96)⟩,⟨(R Z1072 u69 69),Z2690,Z4043,(R Z1072 u69 69)⟩,⟨(R u96 Z1438 96),(R u59 (R u57 Z3001 57) 59),(R u96 Z1438 96),(R u96 Z1438 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z1495 u89 89) u94 94) u125 125),(R u59 (R u57 Z3012 57) 59),(R u65 Z19 65)⟩,⟨(R u106 Z482 106),(R u101 Z1934 101),Z3759,(R u106 Z482 106)⟩,⟨Z806,Z2383,Z3962,Z806⟩,⟨Z1106,Z2698,Z4048,Z1106⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R u96 Z1582 96),(R (R (R (R Z3207 u94 94) u122 122) u125 125) u128 128),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z569 u28 28),Z2028,Z3832,(R Z569 u28 28)⟩,⟨Z892,(R Z2567 u58 58),Z3983,Z892⟩,⟨(R u71 Z1175 71),Z2781,Z4107,(R u71 Z1175 71)⟩⟩,⟨⟨Z291,(R (R u96 (R Z1656 u94 94) 96) u128 128),Z3384,Z291⟩,⟨Z680,Z2223,Z3903,Z680⟩,⟨Z922,Z2651,Z4007,Z922⟩,⟨(R (R Z1335 u89 89) u94 94),Z2802,(R Z4142 u107 107),(R (R Z1335 u89 89) u94 94)⟩⟩,⟨⟨(R u71 Z366 71),Z1773,Z3564,(R u71 Z366 71)⟩,⟨(R u71 Z749 71),(R Z2274 u107 107),Z3938,(R u71 Z749 71)⟩,⟨Z999,Z2675,Z4028,Z999⟩,⟨(R u96 Z1425 96),(R Z2880 u64 64),Z4158,(R u96 Z1425 96)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u30 Z1505 30),Z3052,(R u65 Z63 65)⟩,⟨(R u106 Z486 106),(R u101 Z1939 101),Z3763,(R u106 Z486 106)⟩,⟨(R u65 Z849 65),Z2435,Z3970,(R u65 Z849 65)⟩,⟨(R Z1128 u94 94),(R u101 Z2742 101),(R Z4057 u107 107),(R Z1128 u94 94)⟩⟩,⟨⟨Z161,(R u96 Z1586 96),(R (R (R Z3258 u123 123) u125 125) u128 128),Z161⟩,⟨Z577,Z2052,Z3862,Z577⟩,⟨Z901,(R (R Z2591 u113 113) u122 122),Z3992,Z901⟩,⟨Z1201,Z2788,Z4112,Z1201⟩⟩,⟨⟨(R u7 Z315 7),(R u37 (R u1 Z1672 1) 37),Z3436,(R u7 Z315 7)⟩,⟨(R Z702 u94 94),Z2240,Z3919,(R Z702 u94 94)⟩,⟨Z948,Z2657,Z4012,Z948⟩,⟨(R (R (R Z1339 u89 89) u94 94) u122 122),Z2811,(R Z4146 u107 107),(R (R (R Z1339 u89 89) u94 94) u122 122)⟩⟩,⟨⟨Z386,Z1843,Z3620,Z386⟩,⟨Z771,Z2333,Z3942,Z771⟩,⟨Z1022,Z2679,Z4032,Z1022⟩,⟨Z1429,(R Z2885 u64 64),Z4162,Z1429⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u30 Z1509 30),(R (R (R Z3100 u122 122) u123 123) u128 128),(R u65 Z69 65)⟩,⟨Z499,(R u37 (R u7 Z1971 7) 37),Z3780,Z499⟩,⟨Z868,(R Z2460 u64 64),Z3975,Z868⟩,⟨(R u71 Z1161 71),Z2758,Z4061,(R u71 Z1161 71)⟩⟩,⟨⟨Z190,Z1591,Z3317,Z190⟩,⟨Z597,Z2059,Z3868,Z597⟩,⟨Z907,(R (R Z2641 u113 113) u123 123),Z3996,Z907⟩,⟨(R u96 Z1219 96),Z2794,Z4121,(R u96 Z1219 96)⟩⟩,⟨⟨(R u71 Z320 71),(R Z1737 u42 42),Z3458,(R u71 Z320 71)⟩,⟨(R u71 Z733 71),(R u106 Z2260 106),Z3925,(R u71 Z733 71)⟩,⟨Z964,Z2661,Z4016,Z964⟩,⟨(R (R Z1390 u89 89) u123 123),Z2839,Z4150,(R (R Z1390 u89 89) u123 123)⟩⟩,⟨⟨Z443,(R u37 Z1879 37),Z3644,Z443⟩,⟨(R u96 Z790 96),(R u106 Z2367 106),(R Z3952 u107 107),(R u96 Z790 96)⟩,⟨Z1060,Z2684,Z4039,Z1060⟩,⟨(R u96 Z1433 96),(R Z2910 u128 128),Z4166,(R u96 Z1433 96)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R u30 Z1519 30),Z3158,(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z541 u73 73) u107 107),(R u101 (R u71 Z1999 71) 101),Z3828,(R (R Z541 u73 73) u107 107)⟩,⟨Z882,(R Z2487 u128 128),Z3979,Z882⟩,⟨(R u71 Z1169 71),Z2768,(R Z4087 u107 107),(R u71 Z1169 71)⟩⟩,⟨⟨Z284,(R u96 Z1638 96),Z3328,Z284⟩,⟨(R (R (R Z647 u69 69) u73 73) u109 109),(R u106 (R u105 Z2148 105) 106),Z3896,(R (R (R Z647 u69 69) u73 73) u109 109)⟩,⟨Z913,Z2647,Z4000,Z913⟩,⟨(R u96 Z1226 96),Z2798,Z4129,(R u96 Z1226 96)⟩⟩,⟨⟨(R u71 Z330 71),(R u106 Z1756 106),Z3509,(R u71 Z330 71)⟩,⟨(R u71 Z742 71),(R u106 Z2264 106),Z3930,(R u71 Z742 71)⟩,⟨(R Z994 u28 28),Z2665,Z4023,(R Z994 u28 28)⟩,⟨(R u96 Z1421 96),Z2855,Z4154,(R u96 Z1421 96)⟩⟩,⟨⟨Z478,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u109 109),Z3658,Z478⟩,⟨(R u96 Z800 96),(R u106 Z2373 106),Z3958,(R u96 Z800 96)⟩,⟨(R Z1073 u69 69),Z2691,Z4044,(R Z1073 u69 69)⟩,⟨(R u96 Z1439 96),(R u59 (R u57 Z3002 57) 59),(R u96 Z1439 96),(R u96 Z1439 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z1496 u89 89) u94 94) u125 125),(R u59 (R u57 Z3013 57) 59),(R u65 Z22 65)⟩,⟨Z483,(R u101 Z1935 101),Z3760,Z483⟩,⟨Z811,Z2389,Z3963,Z811⟩,⟨Z1109,Z2699,Z4049,Z1109⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R u96 Z1583 96),(R (R (R Z3208 u94 94) u125 125) u128 128),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z570 u28 28),Z2031,Z3854,(R Z570 u28 28)⟩,⟨Z894,Z2580,Z3987,Z894⟩,⟨Z1182,Z2783,Z4108,Z1182⟩⟩,⟨⟨Z293,(R (R u96 Z1657 96) u128 128),Z3390,Z293⟩,⟨Z696,Z2231,Z3904,Z696⟩,⟨Z926,Z2652,(R Z4009 u107 107),Z926⟩,⟨(R (R (R Z1336 u89 89) u94 94) u122 122),Z2805,(R Z4143 u107 107),(R (R (R Z1336 u89 89) u94 94) u122 122)⟩⟩,⟨⟨(R u71 Z367 71),Z1791,Z3568,(R u71 Z367 71)⟩,⟨(R u71 Z751 71),(R u37 Z2291 37),Z3939,(R u71 Z751 71)⟩,⟨Z1000,Z2676,Z4029,Z1000⟩,⟨(R u96 Z1426 96),(R Z2881 u64 64),Z4159,(R u96 Z1426 96)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u30 Z1506 30),(R (R (R Z3078 u28 28) u58 58) u64 64),(R u65 Z64 65)⟩,⟨Z493,(R u101 Z1940 101),Z3764,Z493⟩,⟨(R (R Z859 u89 89) u113 113),Z2446,(R Z3972 u107 107),(R (R Z859 u89 89) u113 113)⟩,⟨(R u7 Z1139 7),(R (R Z2748 u113 113) u125 125),Z4058,(R u7 Z1139 7)⟩⟩,⟨⟨Z184,(R u96 Z1588 96),(R (R (R Z3259 u123 123) u125 125) u128 128),Z184⟩,⟨Z593,Z2055,Z3863,Z593⟩,⟨Z904,(R (R Z2592 u113 113) u122 122),Z3993,Z904⟩,⟨(R u96 Z1210 96),Z2790,Z4113,(R u96 Z1210 96)⟩⟩,⟨⟨(R u7 Z316 7),Z1712,Z3437,(R u7 Z316 7)⟩,⟨(R Z704 u94 94),Z2241,Z3920,(R Z704 u94 94)⟩,⟨Z952,Z2658,Z4013,Z952⟩,⟨Z1341,Z2832,Z4147,Z1341⟩⟩,⟨⟨(R u1 Z398 1),Z1844,Z3632,(R u1 Z398 1)⟩,⟨Z773,Z2344,Z3943,Z773⟩,⟨Z1051,Z2681,Z4033,Z1051⟩,⟨Z1430,Z2886,Z4163,Z1430⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R u30 Z1510 30),(R (R (R Z3101 u122 122) u123 123) u128 128),(R u65 Z71 65)⟩,⟨Z500,(R u37 (R u7 Z1974 7) 37),Z3783,Z500⟩,⟨Z871,(R Z2461 u64 64),Z3976,Z871⟩,⟨(R u71 Z1163 71),Z2760,Z4062,(R u71 Z1163 71)⟩⟩,⟨⟨Z191,Z1592,Z3319,Z191⟩,⟨Z598,Z2060,Z3874,Z598⟩,⟨Z908,(R (R Z2642 u113 113) u123 123),Z3997,Z908⟩,⟨(R u96 Z1222 96),Z2795,Z4125,(R u96 Z1222 96)⟩⟩,⟨⟨(R u71 Z321 71),(R u106 Z1752 106),Z3488,(R u71 Z321 71)⟩,⟨(R u71 Z736 71),(R u106 Z2261 106),Z3926,(R u71 Z736 71)⟩,⟨Z969,Z2662,Z4017,Z969⟩,⟨(R (R Z1391 u89 89) u123 123),Z2841,Z4151,(R (R Z1391 u89 89) u123 123)⟩⟩,⟨⟨Z451,(R u37 Z1880 37),Z3651,Z451⟩,⟨(R u96 Z794 96),(R u106 Z2368 106),Z3954,(R u96 Z794 96)⟩,⟨Z1064,Z2687,Z4040,Z1064⟩,⟨Z1436,(R Z2911 u128 128),Z4167,Z1436⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R u30 Z1520 30),(R (R (R Z3179 u58 58) u61 61) u64 64),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R Z545 u73 73) u107 107),(R u101 (R u71 Z2000 71) 101),Z3829,(R (R Z545 u73 73) u107 107)⟩,⟨Z883,Z2541,Z3980,Z883⟩,⟨(R u71 Z1171 71),Z2770,Z4089,(R u71 Z1171 71)⟩⟩,⟨⟨Z287,(R u96 (R Z1653 u94 94) 96),Z3335,Z287⟩,⟨(R (R (R Z651 u69 69) u73 73) u109 109),(R u106 (R u105 Z2152 105) 106),Z3898,(R (R (R Z651 u69 69) u73 73) u109 109)⟩,⟨Z916,Z2648,Z4001,Z916⟩,⟨(R u96 Z1228 96),Z2799,Z4131,(R u96 Z1228 96)⟩⟩,⟨⟨(R u71 Z331 71),(R u106 Z1758 106),Z3510,(R u71 Z331 71)⟩,⟨(R u71 Z745 71),(R u106 Z2265 106),Z3932,(R u71 Z745 71)⟩,⟨(R Z995 u28 28),Z2666,Z4024,(R Z995 u28 28)⟩,⟨Z1422,Z2856,Z4155,Z1422⟩⟩,⟨⟨(R u106 Z479 106),(R u37 Z1906 37),Z3663,(R u106 Z479 106)⟩,⟨(R u96 Z801 96),(R u106 Z2374 106),Z3959,(R u96 Z801 96)⟩,⟨(R Z1075 u69 69),Z2693,Z4045,(R Z1075 u69 69)⟩,⟨Z1444,(R u59 (R u57 Z3003 57) 59),Z1444,Z1444⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z1497 u94 94) u125 125),(R u59 (R u57 Z3014 57) 59),(R u65 Z26 65)⟩,⟨(R u106 Z484 106),(R u101 Z1937 101),Z3761,(R u106 Z484 106)⟩,⟨(R u65 Z840 65),Z2418,Z3964,(R u65 Z840 65)⟩,⟨(R Z1123 u94 94),(R u101 Z2729 101),Z4053,(R Z1123 u94 94)⟩⟩,⟨⟨Z155,(R u96 Z1584 96),(R (R (R Z3209 u94 94) u122 122) u125 125),Z155⟩,⟨(R Z571 u28 28),Z2034,Z3859,(R Z571 u28 28)⟩,⟨Z895,(R (R Z2588 u113 113) u122 122),Z3989,Z895⟩,⟨Z1189,Z2784,Z4110,Z1189⟩⟩,⟨⟨(R Z296 u69 69),(R (R u96 (R Z1658 u94 94) 96) u128 128),Z3433,(R Z296 u69 69)⟩,⟨(R Z699 u94 94),Z2232,Z3906,(R Z699 u94 94)⟩,⟨Z943,Z2653,Z4010,Z943⟩,⟨(R (R (R Z1337 u89 89) u94 94) u122 122),Z2806,(R Z4144 u107 107),(R (R (R Z1337 u89 89) u94 94) u122 122)⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z1813 u97 97) u107 107),Z3570,(R u71 Z368 71)⟩,⟨Z758,Z2329,Z3940,Z758⟩,⟨Z1017,Z2677,Z4030,Z1017⟩,⟨(R u96 Z1427 96),Z2882,Z4160,(R u96 Z1427 96)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u30 Z1507 30),Z3098,(R u65 Z65 65)⟩,⟨Z496,(R u101 Z1941 101),Z3776,Z496⟩,⟨Z864,(R Z2456 u64 64),Z3973,Z864⟩,⟨(R u7 Z1148 7),Z2753,Z4059,(R u7 Z1148 7)⟩⟩,⟨⟨Z185,(R u96 Z1589 96),(R (R (R Z3260 u123 123) u125 125) u128 128),Z185⟩,⟨Z594,Z2056,Z3864,Z594⟩,⟨Z905,Z2594,Z3994,Z905⟩,⟨(R u96 Z1213 96),Z2791,(R Z4116 u107 107),(R u96 Z1213 96)⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z1728,Z3439,(R u7 (R Z317 u5 5) 7)⟩,⟨(R u7 Z710 7),Z2242,(R Z3923 u107 107),(R u7 Z710 7)⟩,⟨Z958,Z2659,Z4014,Z958⟩,⟨(R Z1388 u89 89),Z2834,Z4148,(R Z1388 u89 89)⟩⟩,⟨⟨Z440,Z1857,Z3633,Z440⟩,⟨Z776,Z2345,Z3944,Z776⟩,⟨Z1054,Z2682,Z4034,Z1054⟩,⟨(R u96 Z1431 96),Z2892,Z4164,(R u96 Z1431 96)⟩⟩⟩,⟨⟨⟨Z87,(R u30 Z1517 30),(R (R Z3102 u122 122) u123 123),Z87⟩,⟨Z503,(R u101 (R u71 Z1988 71) 101),Z3825,Z503⟩,⟨Z877,Z2468,Z3977,Z877⟩,⟨(R u71 Z1165 71),Z2764,Z4063,(R u71 Z1165 71)⟩⟩,⟨⟨Z192,Z1594,Z3321,Z192⟩,⟨(R Z625 u5 5),(R u106 (R u105 Z2145 105) 106),Z3875,(R Z625 u5 5)⟩,⟨Z910,(R (R Z2644 u113 113) u123 123),Z3998,Z910⟩,⟨(R u96 Z1223 96),Z2796,Z4126,(R u96 Z1223 96)⟩⟩,⟨⟨(R u71 Z327 71),(R u106 Z1753 106),Z3500,(R u71 Z327 71)⟩,⟨(R u71 Z739 71),(R u106 Z2262 106),Z3927,(R u71 Z739 71)⟩,⟨Z970,Z2663,Z4018,Z970⟩,⟨(R Z1392 u123 123),Z2843,Z4152,(R Z1392 u123 123)⟩⟩,⟨⟨Z452,(R u37 (R Z1888 u5 5) 37),Z3654,Z452⟩,⟨(R u96 Z796 96),Z2369,Z3956,(R u96 Z796 96)⟩,⟨(R Z1070 u69 69),Z2688,(R Z4042 u107 107),(R Z1070 u69 69)⟩,⟨(R u96 Z1437 96),(R u59 (R u57 Z3000 57) 59),(R u96 Z1437 96),(R u96 Z1437 96)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R u96 Z1580 96),(R (R (R Z3205 u122 122) u125 125) u128 128),(R u71 (R u65 Z115 65) 71)⟩,⟨Z546,Z2011,Z3830,Z546⟩,⟨Z889,(R (R Z2562 u49 49) u58 58),Z3981,Z889⟩,⟨(R u71 Z1172 71),Z2771,Z4091,(R u71 Z1172 71)⟩⟩,⟨⟨Z288,(R (R u96 (R Z1654 u94 94) 96) u128 128),Z3339,Z288⟩,⟨Z674,(R u106 Z2156 106),Z3900,Z674⟩,⟨Z917,Z2649,Z4003,Z917⟩,⟨Z1288,Z2800,(R Z4140 u107 107),Z1288⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R Z1761 u97 97),Z3512,(R u71 (R Z333 u69 69) 71)⟩,⟨(R u71 Z746 71),Z2267,Z3934,(R u71 Z746 71)⟩,⟨(R Z996 u28 28),Z2667,(R Z4026 u107 107),(R Z996 u28 28)⟩,⟨Z1423,Z2858,Z4156,Z1423⟩⟩,⟨⟨Z480,(R u37 Z1911 37),Z3665,Z480⟩,⟨(R u96 Z803 96),Z2375,Z3960,(R u96 Z803 96)⟩,⟨Z1076,Z2694,Z4046,Z1076⟩,⟨Z1447,(R u59 (R u57 Z3010 57) 59),Z1447,Z1447⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
