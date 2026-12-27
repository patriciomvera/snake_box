import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s1445055 : Store4 := (node (node (node (node (node (lf 155653) (lf 116561924391109) (lf 16980484331) (lf 3383707)) (node (lf 5972877333) (lf 12470404365078758055954) (lf 17114783959) (lf 5972877333)) (node (lf 3020201989) (lf 53332555767885) (lf 17249067261) (lf 3020201989)) (node (lf 94905178115550791936065562) (lf 9445746397715736690848) (lf 3408193) (lf 94905178115550791936065562))) (node (node (lf 24740957888517) (lf 57729796874249) (lf 69826438324327) (lf 1884262)) (node (lf 1286173) (lf 1761367) (lf 16980599003) (lf 1286173)) (node (lf 102816082665643) (lf 139103053766869) (lf 3178761) (lf 102816082665643)) (node (lf 8389107757) (lf 13134550210374361710628) (lf 3227987) (lf 8389107757))) (node (node (lf 3288473613) (lf 5436448837) (lf 1153051262549885104) (lf 3288473613)) (node (lf 4228112407) (lf 6510288983) (lf 139104127525053) (lf 4228112407)) (node (lf 8707709976289488437388) (lf 53332690034775) (lf 3424537) (lf 8707709976289488437388)) (node (lf 8523341871) (lf 1108016365787996358) (lf 3318163) (lf 8523341871))) (node (node (lf 1946329107) (lf 53331750363153) (lf 2056439) (lf 1946329107)) (node (lf 270365) (lf 6241869851) (lf 115457101795695841518534718) (lf 270365)) (node (lf 1450157) (lf 140202699612375) (lf 3244337) (lf 1450157)) (node (lf 1441222253663977520) (lf 7315742763) (lf 3309935) (lf 1441222253663977520)))) (node (node (node (lf 4630585349) (lf 56630687899719) (lf 139104127639725) (lf 3539327)) (node (lf 1261056276323008520) (lf 1744981) (lf 2056315) (lf 1261056276323008520)) (node (lf 1417381) (lf 53332555702301) (lf 3162371) (lf 1417381)) (node (lf 1126004373065261210) (lf 7181475939) (lf 3547567) (lf 1126004373065261210))) (node (node (lf 112711552868493) (lf 128107668906183) (lf 17114718443) (lf 112711552868493)) (node (lf 103914654638235) (lf 103367511405016791359471638) (lf 17114816699) (lf 103914654638235)) (node (lf 1417261) (lf 139103322218709) (lf 3162383) (lf 1417261)) (node (lf 103916399599773) (lf 9003074085041039229092) (lf 3473749) (lf 103916399599773))) (node (node (lf 82209907429036952849055752) (lf 7315496973) (lf 974899) (lf 82209907429036952849055752)) (node (lf 10805829783) (lf 5973385289) (lf 9445872513899808129212) (lf 10805829783)) (node (lf 4228259887) (lf 69825498701855) (lf 3244315) (lf 4228259887)) (node (lf 12819325103) (lf 128108608659657) (lf 3473761) (lf 12819325103))) (node (node (lf 172037) (lf 15101206733) (lf 2056403) (lf 172037)) (node (lf 270353) (lf 16846135515) (lf 140203773386943) (lf 270353)) (node (lf 417811) (lf 1144037465621479582) (lf 3391797) (lf 417811)) (node (lf 55531042054213) (lf 16040943787) (lf 3252619) (lf 55531042054213)))) (node (node (node (lf 1122313) (lf 15436677319) (lf 16980484301) (lf 1409068)) (node (lf 50031738724379) (lf 12544200348022960848916) (lf 8389615675) (lf 50031738724379)) (node (lf 1908873) (lf 68725718556701) (lf 3252619) (lf 1908873)) (node (lf 499771) (lf 1876195) (lf 3424585) (lf 499771))) (node (node (lf 253969) (lf 8560226109437932765320) (lf 1144045712696983726) (lf 253969)) (node (lf 121508719730829) (lf 9076798002144061571222) (lf 70926889607261) (lf 121508719730829)) (node (lf 59926672416781) (lf 139103322218653) (lf 3293455) (lf 59926672416781)) (node (lf 103916332482716) (lf 9003074085041038983332) (lf 3408215) (lf 103916332482716))) (node (node (lf 11879587985) (lf 14832738501) (lf 811091) (lf 11879587985)) (node (lf 12819095707) (lf 123709622509769) (lf 70927023595583) (lf 12819095707)) (node (lf 12819243183) (lf 12913288357932669026334) (lf 3440925) (lf 12819243183)) (node (lf 140200551866527) (lf 15638257865) (lf 3375461) (lf 140200551866527))) (node (node (lf 5704425477) (lf 14027399313) (lf 16980549845) (lf 5704425477)) (node (lf 123705863938193) (lf 9224371956933029675162) (lf 9445881521099197104318) (lf 123705863938193)) (node (lf 169328146415636) (lf 106390194929471084095471648) (lf 3522869) (lf 169328146415636)) (node (lf 55531042021381) (lf 59930565189677) (lf 3375485) (lf 55531042021381)))) (node (node (node (lf 13490069641) (lf 44535120453641) (lf 139104127590573) (lf 138552693194836)) (node (lf 120407194837147) (lf 9003002018649834406036) (lf 8255266875) (lf 120407194837147)) (node (lf 58827831877675) (lf 105181121517887267174711324) (lf 3350935) (lf 58827831877675)) (node (lf 499757) (lf 1876069) (lf 3260747) (lf 499757))) (node (node (lf 1433759) (lf 181426532859980) (lf 1153052362330144944) (lf 1433759)) (node (lf 4228128799) (lf 1777753) (lf 14020102025498287898684) (lf 4228128799)) (node (lf 103915460010125) (lf 139103053652125) (lf 3227927) (lf 103915460010125)) (node (lf 1564735) (lf 9076870068535266394310) (lf 3178845) (lf 1564735))) (node (node (lf 5570224147) (lf 15906480269) (lf 2023669) (lf 5570224147)) (node (lf 1318945) (lf 123159866671304) (lf 115457138711704186634747966) (lf 1318945)) (node (lf 3288702993) (lf 123710025195679) (lf 3309867) (lf 3288702993)) (node (lf 8657559613) (lf 1908937) (lf 3457383) (lf 8657559613))) (node (node (lf 5838725143) (lf 6107603027) (lf 8523800679) (lf 5838725143)) (node (lf 1400997) (lf 53332555816989) (lf 70927023841377) (lf 1400997)) (node (lf 16510337174) (lf 9445746397716005191888) (lf 3277119) (lf 16510337174)) (node (lf 117111747322053) (lf 59930162339885) (lf 3473789) (lf 117111747322053))))) (node (node (node (node (lf 17314234372) (lf 125358017413317) (lf 15906726061) (lf 3408255)) (node (lf 1261025489326342152) (lf 14430150867) (lf 2089207) (lf 1261025489326342152)) (node (lf 6778363941) (lf 68725987057749) (lf 141304359002337) (lf 6778363941)) (node (lf 105016045559963) (lf 9445746396616225063072) (lf 3440961) (lf 105016045559963))) (node (node (lf 9887797121270329483268) (lf 99135164195684672269221896) (lf 69826438291503) (lf 2064508)) (node (lf 85835946946058649289785356) (lf 52232641470487) (lf 16980598971) (lf 85835946946058649289785356)) (node (lf 12550774955) (lf 121510733455517) (lf 3211529) (lf 12550774955)) (node (lf 8389107741) (lf 13134568224772871192612) (lf 3277139) (lf 8389107741))) (node (node (lf 3288473609) (lf 6241787981) (lf 1007735) (lf 3288473609)) (node (lf 6375596055) (lf 5973401673) (lf 9445872513900345131228) (lf 6375596055)) (node (lf 1433647) (lf 69825498701915) (lf 3490073) (lf 1433647)) (node (lf 8523341855) (lf 1908841) (lf 3342687) (lf 8523341855))) (node (node (lf 5704425491) (lf 1513254010118275088) (lf 2023651) (lf 5704425491)) (node (lf 6509830173) (lf 6376087579) (lf 141304358887647) (lf 6509830173)) (node (lf 11879686289) (lf 140202699612319) (lf 3309873) (lf 11879686289)) (node (lf 1441222253663977504) (lf 7449960491) (lf 3482023) (lf 1441222253663977504)))) (node (node (node (lf 2483134469) (lf 179227241021511) (lf 16980484325) (lf 94568469331996)) (node (lf 1269787) (lf 12544200349672429731908) (lf 8523849851) (lf 1269787)) (node (lf 1876133) (lf 68725987057693) (lf 3187075) (lf 1876133)) (node (lf 1126003273486385306) (lf 7181492323) (lf 3178821) (lf 1126003273486385306))) (node (node (lf 112711552966797) (lf 119310502125705) (lf 17114718439) (lf 112711552966797)) (node (lf 103914386186381) (lf 103367511432038939215052822) (lf 16846250171) (lf 103914386186381)) (node (lf 59926672416811) (lf 123709890928797) (lf 3211535) (lf 59926672416811)) (node (lf 139100906021037) (lf 8707908163813707907236) (lf 3490133) (lf 139100906021037))) (node (node (lf 9731940489) (lf 14027432133) (lf 1007715) (lf 9731940489)) (node (lf 12819112095) (lf 6510288969) (lf 9335178535360133824700) (lf 12819112095)) (node (lf 7449485359) (lf 69825364451415) (lf 3277083) (lf 7449485359)) (node (lf 12819325087) (lf 15638257893) (lf 3490145) (lf 12819325087))) (node (node (lf 696341) (lf 14027432081) (lf 1859795) (lf 696341)) (node (lf 794657) (lf 14832853147) (lf 9445881521099734106334) (lf 794657)) (node (lf 1387141673934684180) (lf 1843297) (lf 3424565) (lf 1387141673934684180)) (node (lf 46734143692805) (lf 9224444023324234498218) (lf 3449251) (lf 46734143692805)))) (node (node (node (lf 4899020805) (lf 15436792007) (lf 16980484269) (lf 1523770)) (node (lf 10404368998033204142098) (lf 12544200349672429617172) (lf 8523833451) (lf 10404368998033204142098)) (node (lf 127555161325704) (lf 68725718491165) (lf 3260675) (lf 127555161325704)) (node (lf 4094124061) (lf 15772475619) (lf 3162443) (lf 4094124061))) (node (node (lf 148437157003280) (lf 8560262142083443769480) (lf 16040960233) (lf 148437157003280)) (node (lf 8117288054694580748428) (lf 9076770979996205891734) (lf 14020102025499227553852) (lf 8117288054694580748428)) (node (lf 90673421238059478307651620) (lf 139103053717709) (lf 3326223) (lf 90673421238059478307651620)) (node (lf 138551150198956) (lf 1892455) (lf 3490135) (lf 138551150198956))) (node (node (lf 7674638256168252833928) (lf 15906480325) (lf 811059) (lf 7674638256168252833928)) (node (lf 14966579355) (lf 123709622493385) (lf 69826975096895) (lf 14966579355)) (node (lf 1071961176731410602) (lf 12913288357382577635358) (lf 3490077) (lf 1071961176731410602)) (node (lf 17114325167) (lf 15638241481) (lf 3424613) (lf 17114325167))) (node (node (lf 1278101) (lf 15101206673) (lf 16443547861) (lf 1278101)) (node (lf 88521290514576) (lf 1810525) (lf 9445881518900173848766) (lf 88521290514576)) (node (lf 1387141673934684180) (lf 106390194929471083827036192) (lf 3359035) (lf 1387141673934684180)) (node (lf 11953868503918762827780) (lf 68726792478765) (lf 3391869) (lf 11953868503918762827780)))) (node (node (node (lf 13422952585) (lf 57729259986953) (lf 130307497500845) (lf 1753174)) (node (lf 120409073885339) (lf 9002984002601856041108) (lf 8255135803) (lf 120409073885339)) (node (lf 58827831894059) (lf 123709890978005) (lf 3449251) (lf 58827831894059)) (node (lf 499741) (lf 59930162520133) (lf 3342667) (lf 499741))) (node (node (lf 11678236816) (lf 1794253) (lf 1071986469257216176) (lf 11678236816)) (node (lf 2080595991) (lf 53332287348821) (lf 141304224768237) (lf 2080595991)) (node (lf 8707709976289488486564) (lf 8265136760400524181660) (lf 3277079) (lf 8707709976289488486564)) (node (lf 4228341807) (lf 1108016365787996386) (lf 3277149) (lf 4228341807))) (node (node (lf 1220629) (lf 8707854109071898083468) (lf 2056437) (lf 1220629)) (node (lf 2214846493) (lf 1794139) (lf 115457138711704186634616894) (lf 2214846493)) (node (lf 1369121227842879504) (lf 140202833862871) (lf 3326251) (lf 1369121227842879504)) (node (lf 8657559585) (lf 1925227) (lf 3178861) (lf 8657559585))) (node (node (lf 1252047977422446610) (lf 5704933395) (lf 8523800663) (lf 1252047977422446610)) (node (lf 1859755) (lf 68725718605909) (lf 8658083965) (lf 1859755)) (node (lf 1531963) (lf 8302034753247350751392) (lf 3326271) (lf 1531963)) (node (lf 125907840344261) (lf 68726792233005) (lf 3506557) (lf 125907840344261))))) (node (node (node (node (lf 872488965) (lf 125358554316997) (lf 139104127639781) (lf 3473791)) (node (lf 1261056276323024916) (lf 14698586323) (lf 2023655) (lf 1261056276323024916)) (node (lf 6778298373) (lf 53332555767837) (lf 17249067233) (lf 6778298373)) (node (lf 855787295844155546) (lf 1859683) (lf 3506497) (lf 855787295844155546))) (node (node (lf 95118293082253) (lf 110514274869385) (lf 1648378493627318318) (lf 2080894)) (node (lf 85837127663781805736280084) (lf 103367511432038939215151174) (lf 17114816747) (lf 85837127663781805736280084)) (node (lf 129205167038635) (lf 139103053766813) (lf 3326217) (lf 129205167038635)) (node (lf 8389107757) (lf 13134568226422339960868) (lf 3391829) (lf 8389107757))) (node (node (lf 3288604689) (lf 6241755205) (lf 974947) (lf 3288604689)) (node (lf 6375858207) (lf 53332287332425) (lf 9445872513900345131196) (lf 6375858207)) (node (lf 3288719403) (lf 69825498701911) (lf 3522841) (lf 3288719403)) (node (lf 69823216705567) (lf 57731273498697) (lf 3408225) (lf 69823216705567))) (node (node (lf 237589) (lf 123709085556937) (lf 2023635) (lf 237589)) (node (lf 53328528777233) (lf 104576584825608357357961242) (lf 140204578824415) (lf 53328528777233)) (node (lf 1450129) (lf 140202699579551) (lf 3326257) (lf 1450129)) (node (lf 1441222253529661472) (lf 16040960235) (lf 3359091) (lf 1441222253529661472)))) (node (node (node (lf 4630618117) (lf 127008023060679) (lf 15906676941) (lf 1277980)) (node (lf 32437673631771) (lf 12544200349672429731860) (lf 8389615723) (lf 32437673631771)) (node (lf 15369347237) (lf 68725718556749) (lf 3195139) (lf 15369347237)) (node (lf 1126004372998013082) (lf 15504023779) (lf 3227973) (lf 1126004372998013082))) (node (node (lf 112160656195725) (lf 128107668906181) (lf 16040911023) (lf 112160656195725)) (node (lf 103914654638229) (lf 9076798002144061571270) (lf 16846119099) (lf 103914654638229)) (node (lf 59926403964965) (lf 139103322218701) (lf 3244303) (lf 59926403964965)) (node (lf 139100906021021) (lf 9003056068993060733092) (lf 3539285) (lf 139100906021021))) (node (node (lf 10805715085) (lf 14832771277) (lf 1007699) (lf 10805715085)) (node (lf 14966595743) (lf 123709622509781) (lf 9445872510601273245884) (lf 14966595743)) (node (lf 4228243499) (lf 69825364418591) (lf 3326235) (lf 4228243499)) (node (lf 17114325179) (lf 15638257865) (lf 3514795) (lf 17114325179))) (node (node (lf 1946329093) (lf 15101206729) (lf 1126035163149254866) (lf 1946329093)) (node (lf 6509830161) (lf 16846151899) (lf 9445881521099734106302) (lf 6509830161)) (node (lf 169328817618980) (lf 106389051217826615441096736) (lf 3473717) (lf 169328817618980)) (node (lf 55530236715013) (lf 1941613) (lf 3187075) (lf 55530236715013)))) (node (node (node (lf 4899086345) (lf 1646665) (lf 15906480301) (lf 1638472)) (node (lf 10404369013426501148690) (lf 9003002018649834406084) (lf 8523833435) (lf 10404369013426501148690)) (node (lf 1400875) (lf 105180088500219139439820828) (lf 3285391) (lf 1400875)) (node (lf 8389107771) (lf 1892579) (lf 3195211) (lf 8389107771))) (node (node (lf 1302673) (lf 8560262142083443753096) (lf 16040960209) (lf 1302673)) (node (lf 8117414157133615939724) (lf 9076798002144061472918) (lf 14020102025499227422780) (lf 8117414157133615939724)) (node (lf 90673421238059478307602444) (lf 121510330736797) (lf 3457297) (lf 90673421238059478307602444)) (node (lf 138551150198940) (lf 108203214782563847118798918) (lf 3539287) (lf 138551150198940))) (node (node (lf 1812111379) (lf 15906611405) (lf 679987) (lf 1812111379)) (node (lf 12819095703) (lf 119311374647496) (lf 69826438225983) (lf 12819095703)) (node (lf 1450033) (lf 123710025195735) (lf 3522845) (lf 1450033)) (node (lf 17114325151) (lf 1908965) (lf 3457381) (lf 17114325151))) (node (node (lf 1237015) (lf 1728595) (lf 138554908639444) (lf 1237015)) (node (lf 123156108132508) (lf 53332555817045) (lf 9408965512754617893054) (lf 123156108132508)) (node (lf 169328817504276) (lf 106390194929469984315408416) (lf 3391803) (lf 169328817504276)) (node (lf 11953940561512800755716) (lf 68726792429645) (lf 3416479) (lf 11953940561512800755716)))) (node (node (node (lf 1155085) (lf 44535120437257) (lf 139104127393965) (lf 1835104)) (node (lf 102265185861787) (lf 9003002017000365523092) (lf 17114833147) (lf 102265185861787)) (node (lf 1342130966160048171) (lf 139103322218715) (lf 3514795) (lf 1342130966160048171)) (node (lf 1024061) (lf 13134568226422340206660) (lf 3178833) (lf 1024061))) (node (node (lf 1187857) (lf 15705260236) (lf 1153052362329948336) (lf 1187857)) (node (lf 4228112411) (lf 48934106603593) (lf 141304224522429) (lf 4228112411)) (node (lf 8707709976289488486540) (lf 9298167940976811278492) (lf 3375385) (lf 8707709976289488486540)) (node (lf 4228341791) (lf 1071984270166999238) (lf 3244383) (lf 4228341791))) (node (node (lf 172051) (lf 1712209) (lf 2007267) (lf 172051)) (node (lf 270367) (lf 6376104027) (lf 115457138711704186097745982) (lf 270367)) (node (lf 11879702701) (lf 123710025162911) (lf 3457325) (lf 11879702701)) (node (lf 8657444897) (lf 7449976939) (lf 3211631) (lf 8657444897))) (node (node (lf 14429708439) (lf 6107619411) (lf 7986798679) (lf 14429708439)) (node (lf 15167996068) (lf 51133398294557) (lf 8658083937) (lf 15167996068)) (node (lf 94905178124558541550665770) (lf 9445746397716005191840) (lf 3350935) (lf 94905178124558541550665770)) (node (lf 125908377215173) (lf 13429720636300764741676) (lf 3539325) (lf 125908377215173))))) (node (node (node (node (lf 2483101701) (lf 1630279) (lf 130307900350637) (lf 3506559)) (node (lf 1261056276323024904) (lf 14698602707) (lf 2023639) (lf 1261056276323024904)) (node (lf 1315106069726666756) (lf 68725987057741) (lf 17249050849) (lf 1315106069726666756)) (node (lf 1126004373065261226) (lf 6913040483) (lf 3522881) (lf 1126004373065261226))) (node (node (lf 112710479126669) (lf 119311039013063) (lf 16040943847) (lf 112710479126669)) (node (lf 85837127663781805736230924) (lf 103367511432038939215151126) (lf 17114816731) (lf 85837127663781805736230924)) (node (lf 15772115115) (lf 123709890928845) (lf 3244301) (lf 15772115115)) (node (lf 8389107741) (lf 9003074085041039229124) (lf 3424597) (lf 8389107741))) (node (node (lf 5436219409) (lf 7315628109) (lf 974931) (lf 5436219409)) (node (lf 10805829787) (lf 6510288981) (lf 9445872513900345000124) (lf 10805829787)) (node (lf 3288719399) (lf 53332690001951) (lf 3195163) (lf 3288719399)) (node (lf 11732696719070832476190) (lf 15638257893) (lf 3440993) (lf 11732696719070832476190))) (node (node (lf 5704491029) (lf 14027432137) (lf 2056419) (lf 5704491029)) (node (lf 6509830173) (lf 14967087323) (lf 140204578824383) (lf 6509830173)) (node (lf 483379) (lf 1008928926708973726) (lf 3375413) (lf 483379)) (node (lf 1613893) (lf 16040943843) (lf 3391859) (lf 1613893)))) (node (node (node (lf 4630814725) (lf 14362935495) (lf 15906676909) (lf 138548935098396)) (node (lf 32437539397651) (lf 12544182333624451366932) (lf 8389615707) (lf 32437539397651)) (node (lf 11879620745) (lf 51132995575837) (lf 3227907) (lf 11879620745)) (node (lf 1548349) (lf 15772459235) (lf 3162439) (lf 1548349))) (node (node (lf 112161730035853) (lf 7969930299079227113608) (lf 17114718383) (lf 112161730035853)) (node (lf 121508719763613) (lf 8191327264458147414166) (lf 2072701) (lf 121508719763613)) (node (lf 59926672416805) (lf 123709890863261) (lf 3260687) (lf 59926672416805)) (node (lf 139100905906333) (lf 9003074083391570215076) (lf 3359063) (lf 139100905906333))) (node (node (lf 10805715081) (lf 15906513101) (lf 1007667) (lf 10805715081)) (node (lf 10671579287) (lf 119311441764553) (lf 2089087) (lf 10671579287)) (node (lf 7449468971) (lf 12913153249393756520478) (lf 3391773) (lf 7449468971)) (node (lf 140200551866543) (lf 1908967) (lf 3539297) (lf 140200551866543))) (node (node (lf 5704491029) (lf 123709085524113) (lf 16980549861) (lf 5704491029)) (node (lf 123705863954589) (lf 14967070875) (lf 9445881521099733975230) (lf 123705863954589)) (node (lf 169328817618964) (lf 106390194929471084095537184) (lf 3506485) (lf 169328817618964)) (node (lf 55531042086981) (lf 68726792478821) (lf 3219847) (lf 55531042086981)))) (node (node (node (lf 1188989885118226436) (lf 40136939708425) (lf 139104127590605) (lf 1736788)) (node (lf 102815008792731) (lf 8117540287063797563540) (lf 8523833403) (lf 102815008792731)) (node (lf 32438747504683) (lf 105181121531399715726917660) (lf 3293443) (lf 32438747504683)) (node (lf 8389107771) (lf 1925347) (lf 3244363) (lf 8389107771))) (node (node (lf 1433745) (lf 876635) (lf 1153052362330144976) (lf 1433745)) (node (lf 2214846491) (lf 9076798001593970114710) (lf 14020088513050138345532) (lf 2214846491)) (node (lf 103915728511141) (lf 139103053717661) (lf 3211543) (lf 103915728511141)) (node (lf 1135011022429847708) (lf 108203214782563297027211302) (lf 3359067) (lf 1135011022429847708))) (node (node (lf 1812127763) (lf 14832738445) (lf 13651140118577370775602) (lf 1812127763)) (node (lf 14966579351) (lf 123159866687688) (lf 115457138711704186634747998) (lf 14966579351)) (node (lf 3288719405) (lf 140202833862875) (lf 3178789) (lf 3288719405)) (node (lf 1144019321196232862) (lf 15638241481) (lf 3359079) (lf 1144019321196232862))) (node (node (lf 5838659603) (lf 5839167571) (lf 2023543) (lf 5838659603)) (node (lf 123156108116112) (lf 68725987057755) (lf 2105473) (lf 123156108116112)) (node (lf 1564823) (lf 123710025212121) (lf 3244351) (lf 1564823)) (node (lf 11953940565911115702276) (lf 68726792429613) (lf 3441021) (lf 11953940565911115702276)))) (node (node (node (lf 24740957921293) (lf 57729259970569) (lf 1957999) (lf 1867876)) (node (lf 119859250970779) (lf 9003002018649834291348) (lf 16980599019) (lf 119859250970779)) (node (lf 11745468587) (lf 123709890977949) (lf 3547567) (lf 11745468587)) (node (lf 4094009373) (lf 13134568226422340206628) (lf 3211601) (lf 4094009373))) (node (node (lf 1140957193) (lf 1679437) (lf 1153052362061512880) (lf 1140957193)) (node (lf 6375596059) (lf 5973401685) (lf 139104664527069) (lf 6375596059)) (node (lf 8707709974640019669132) (lf 1826911) (lf 3408153) (lf 8707709974640019669132)) (node (lf 8523341883) (lf 1108013067185963206) (lf 3277151) (lf 8523341883))) (node (node (lf 5704425491) (lf 53331750395977) (lf 2007251) (lf 5704425491)) (node (lf 6509830175) (lf 6241869907) (lf 115457138711701987074490430) (lf 6509830175)) (node (lf 1450159) (lf 140202833862815) (lf 3522861) (lf 1450159)) (node (lf 1441185969645944864) (lf 7315742819) (lf 3285391) (lf 1441185969645944864))) (node (node (lf 14362591383) (lf 5839151123) (lf 17114783975) (lf 14362591383)) (node (lf 1351717) (lf 68725718605853) (lf 8658067553) (lf 1351717)) (node (lf 94905178124558541550665754) (lf 9445746397716005126304) (lf 3375425) (lf 94905178124558541550665754)) (node (lf 125908377247941) (lf 15906726117) (lf 3359103) (lf 125908377247941))))))
set_option maxRecDepth 524288 in
private def p1445055 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x1472286c5ef0a1914a62f685288b1317b42c7455f8b12157a2c8c5eb0b21115e2fa84568aeb17d42ba45358b9a16ca024c5e3009114c62f185d885cb180417244578bce115a172c5b705c90a062d082808a5b168c14040498a6a0122019c531006514a629480328a2f14b401940038a2e000a289c5130005196e193865a8bb70a14385442d879e10b2297c52f006514de00186c70a6d0ad618882b48a1b143400145938aea17d4301457382fe159c1fec6010ae5032e02880ca847308e42c985ed0bb60ff22f2c35b04da0b441bc45dd8c0217920aec16302b9143e04980030a1e15222cac239084a16542f785dc85d30ba417384ee8eb717e40b74759896a1d5e32681748b4f169c25a475583521d4e2558125030d1d4621484ec8e9f093412a843c8e9b103c1d5474b869a0d2c33742b5834e01bc39b42af855e119415a4749891612d2297c5df0a5d0bae17482eb03111d1e20a843c8e8b122c26d4743879a10ac21f47418852100c21e46b389020d6c16886b309dd1cfe10682ac8e7b09dc14640d1891603421f2c43f088209541f2823c89e7074c0ea803a89e313cc23084f08e671ccc1d143b187da042c1d5c3b108ba0eaa39dc3d3074d1ce622484470e451cde068816e8e6b10ac275456b871a1c92068c56b01a212d2399c1e704691cc603a833f05611cbe22e872d8212048c07e442d88b2117421683ba82e7059c0cb81728e57116422e83be8e53122c27c84da8a1317b428480028b1b17a42c6472783aa13b2392c47f08560ee2391c16f0e431964146471f88e20cdc38ec29d052e0a0c16b471b861612d22cdc59b04711c660b787178ad2020a38ac2c700d61c4e04487118ad205ba387c167032205ba386c47702f11c2e19082f08d17065c345429f837205e214bc29708be0a7a2a1c543073d1c261c586328e0f0c0c1464705889a0a32325c1970c951bee0f486fa8bf3115414645d5896e169e2d3828c8a8717e42ea415182a2150a2a0c5eb0a811c0e05680728a8b0f3c1df451f8a3e1512295c52b00651c062b480888dff08241c383b48cb711a422d838304960a520c9c1930cb51bf624e86248b2f165c11c465b81c2078a2d2c65b0b491bee1c3839c8df30b1c0758084858b0c1416246f38742114414742c5858a1bca37bc26907051bd60f4867c8de707a414946f188ce116c377c3d707511bb6035828e8d7b040c35e839c8b3316ec28ac2390a2a16620a0c02b02811bae067809e8dd317342a146e788de119c1c786350985149e29385408d4b1a9425946e5873e112c25946e389fe03ac33384b28dc301ac0ba45af8c0216ba36fc1a502d915e601981c70a5e177c2bc46dd819a014401d4671879219c236dc46f0816130a36cc355050e0ab236bc285052917fe2ff86010acd1b561c783a68d23127434846d387b21102368c1f905291b3e20086ca8d9b09c401d46cb882208f2285c50b0b2608e2364c167032205b2363c5ef0a191b1624584b281a317ac2fb409d81a2027207bc4c9098e100420886a881eb03d401a80f68d8709dc15344df80d60b240b78455051d012e089804b0035137626f844309b91b0624b817c8d7f112422784da8d7b18f40b6415f885e057c21f45a78bee13362f585a68993132422d84cc8d77108426b41c9889e12d204bc1c90076025c0e581888d7307f41d3455384f20bec148451d8b2a08e20e4c1210392061a0e8c51d0aa5073e0e781d100751ade28186b586b6120427746b388d20ac20c5c12303151ac619b847105060a62357c34509b505760ae803a8d5b06b426346ab88d60a62102c6950409099613283828d53128411e46a785c60b841b8468387ae1a0a352c4db0cc617c2351c659051d1a8633b81e48a9f17d42a7469f83ca1a7633b81748d37102c1d4469982c2104c220469786f20e0c06680f28d2b094c12884c28d2712742614691885613b2347c4a903191a3624583f709651a2e24884b48d13113425a45f98bc617e2343c63d074105462e685fa81970544065803a8d0b057c01d468388e61a0a2aac51f0aa915762f1855c8ce311cc0fe86708d0707f41c8868182160eb233fc1a70616029a33ec277051d19ee24082b08cf308341df46758a6e151e2f7854682d7066c33a816b0cef18b42c046758336077a339c26d0705174e2f585d28cc31014330467187220eb2337c033047214ac2f785948cdb0cac14c466b866e131a334c3290531199e32281e48b9717342e545f386de17cc2fa85c48ccb16040f2465f8cbe17fa331c6010bfd198620b823c8cbf18042bf45718a3e15c232ec283055915a62b4865b8bea14fa32cc5ab0add195e18884b48bcb179422b46558066005c29485ed0a4114ce01281408a3300cc28c85328ca70c2c1b74651834a040c0b6464f83ce0a3a326c51b0bed16ae28e85aa8c97059c0b740f9828203e409e464781d6191a324c64503c5191e0f184b50c8b1604321c5f50be51906139837e8c7f027417845d78c02175a293c5eb0b05023e00180330a1a17bc2954023814e0294011808f0a4e1446001850f8a22143a31ec56d0c77178c2ea45878a3e161a31cc1cd036118de2fa85a48c6b0c74196823c8c67000c11c850f0bd2165a318c3290985146e28d856a8c5f09cc0b2843e8c5b17d42b440ef81e203bc01d462b89d210f2314c2f906820dba313c1fd0529) (q (ReplayFast.packedGroup 6 0x1fb436284b507ea0bdc337472d833a18b4321817502da1ef44024427872a1cb2201c415080608f21f5c1250806109c1f542bb860a01bc13b82bb0e45170604d85c08f1b11ac3c6480f8a0a203a2d2c0670b4919a614186688beb11ec2fa464789fe191a3d5c47d0f550abe23f82ae8f83066c3e04369890e0da23ebc4150fad1e2e247878a8bc7068c2f146d588e61b5237dc3c50df519a623886688fa712043e9469b88de1a6a0fdc40d03f51a3e27e868e878f102c1e345a58622169240ac4090989204e32684b883db07b408283a08e230b0c388808490230b1c27f8303033a1c82407c27307020de402883e4901b185c141861a90170e1c1e2839e8f5716bc2eb87ab0551118e231845907510efe24283be84530adc11482b08dab07f41eb86d4877f0f2c1df48098ae2173a162c06705891fee0ab87fa81db09840768374900f09841b948058fda1f122fac3450bea1134152428b896e17dc26685d305150fa61f4818c90070fb41d3442388f2070421184d89003019c18885a68fff068434647fd8c6e1cf22fac4fd0be91fee297854b0cde024c24c817e819f033c03f47f980d2004c044411b8b2e046c28b4669859a19a23fbc357094e13ba293c1910a4d1fd624587f3861617ca3f8c48b0e351fbe316864302da113c25b479585060b3423883290f2919ce16986728fdb12341f784b285f30be41a1836e8fd70e2431945438a861a323e3c2ff0f8d1fa608183f70dbe113c25947e78eca05e2343c299052a016c0f3868702e91f960a4837506de011c06285168c6311c431847e386b6120415647e183c60a7e03a829e8d23140423f869080c304142c7850d00c205ba3efc10302b50f1e1e387dd871a11bc1d347db8672104426547d9884e0e4c1dd47d782c205023eac26d087d1b363a187270d9915ae1e3856a8fa70d6c28284ea8d7311cc35c4727885611fc393409981320bc23e8c25d087d1f3e1ec83e48f9b006411847cb891a0fcc259470781d613fc0f246898c8618dc18184ff0d121c1a3e4c65f0ef50d361a68744855f083415747c7891e12d23e2c4b50966091c17b85968f870d1c1a0866e8e2f1c5c0ba47c180ca0384380c70102e91efe0ba816d0f7b01a42c747bb8a56145c286858f00ba05ba390c06b0e4217f42fb8571099a1d6a390c06b039212d41dc844d0e411ee638485bd0b1e1772394c1c1038619ba2f9c5f30969194e331872881c7038c32947b78c5a05d23dac345068e15e23d9c1a103c11ec624281788f4b1e943bd47af84ee0a923d6c28305291eae22883b48f530c8414c47a78d2a08023d2c67702dd1e8e24f84c48b6318dc2d845a581c20a342d280848f4317742b34601854e1804042479f8d2a080a1dfc38d077d1e6637e86da8eeb127c236469b87aa1a6a06fc0df03c51c5607587148a4f078c33b877484cf099c12d400780d21a7c0f280070a4d05c60348799011214fc316863702e2003c376479d820a05c23ccc00700121e62342c1650d091dee27e877a8f370b2403380e10336021429f84df8c5a18dc26f47998d4605c2398c6e90b960214398836e8f2f09b411a479584060a5237bc3270ded0f061e082510bbd1e4e13e827f0c65023e03c8077011d1d1e0b1826b0e8d1d462558505039a120c3a8445d88ba11ac14d46678cce12e23c8c47b068a135a1cec4b30c9a05b2145c39d08a20a2a3c7c17d02fe0f84049854d0b351e2e13c82fb0f1612d233ec2bf0cf91cf615f873c81b7023406d80a48e0f0b1c38346478606191a3c6c45f074d1e2e2fb84cd05151e062828780848309042cb40b7837a078c05b817e8b2b052c2ca4789871617723c3c429094a13aa2ccc485072a0eea18ac07b010d054e2cc8314823f047c0a947858b5e0aa23c1c0e90a2d1e061ad864109e613c23bfc44d0932126c122859a8efb00ac12d477b81d6078a3bcc26906fd1dde136837e8eeb059c1dc47738b1e165a3b8c0e9011116ee07381e28a2b0c5c122c28d048a0a3a18bc5150b760c5a3b7c0dd037a078a3b6c41908de132a061c0dd018602123b5c27905ba0a323b4c06b0e1d14de29b807a838b125c1a481c48ecf01ac357c1910d5d1d9603a80848ec709e417a828c838b071426d41fb83f61cea3b0c01d00a51d7e23d861a8ebb06fc0c9470b80ea05e2357c70f037e1aba350c70f03221a82363c1bf0e1e064407586af8cee078a1b4c36905651aae0e081c30a2d1a3e24b81bf0be9189e13b82c70df20a9c300c5af0a790da603e83690559178617a83010b35097e130825f0bc117d623d86ae8bdf11bc30f45ed882613222f0c343069219ba271c27b05190ee6035816e855f0abc15984e3077110962f08424877311ac1dc45eb85620a1c11e45598006156408e45e9813e02d22f3c4c70992127c250841d0479149e29380888bc70c2c07380a48bbf116c23482988bb709cc28283828bb309cc28284408a6706a429945c38a32170a2e6c45d0d55170625682f08b6f0d5417845b388e60e3c23645a3839a1a3a2d0c4730c4d163e0b485108aaf073425481868783116c234829a877b0ef423183c0820f142428885570b2e0fd408340978352025a2bec4a10bb515ee2be857a8acb15f42b2455b8afa156a2a6c57d0a9914962be85248067170401940038b82000a289c5df0a250a062f482808a7317a429c451d8bde) (ReplayFast.packedGroup 6 0x10ac1de42ed893a06bc335420d82021eea0ebc44309fe1c6a096c28310b1012e03586f8803711e4310847b0c360bb41068615088e11242698623033a006c14482c9077211d42b7851b079616ac2fb86ed0806079c1d8401b89a6188c0ce812d08f2188423d861b05da0834267844908ee185c16684730c3e0c6430983d102de1b24328805b00ca03fc308860d06560a5c1e7842d02c2044c101801b009603bc11d80350166075c375817887a3185c18c8613037e0bb4239861f09a6188c27d819d025a0dac22184490ace146c1fe85830bee05fc3ae84030e921fb417083f502a50c6617684730c3e134c311844907a211cc30f862309f6067428d85f70d1a0c62269c4790c4211ec30d82ed041a1854223844908e211bc30b861f00d60b2442185ad0ae20ee438781990632184a096c4790c4211ec30d82ed041a185422384770c3a13f407588450596187c096862308e2185c03587671086184c2d6851f0df201d40bc81b9109104b617688450c3e11e4310847b0c36083430a82cb0892067409684d30c260f4632883198e5e1842106c3d1041a1caa176c47708f2188423d861b069218541768623088e11240ce831905920ee42b785ab1086187c1e5865c86330bb431184fb033a11ec30d83190886112430b880d059a183c0b785670a3616e41fe85830bee184c420876f0e92100c0df80e9048e05f40bf81e107c20b840a2866e8c1f016c032866d0c1916e631184fb033a11e431084770a3617dc3a482f3052a0e4c30f87ff108d04b60cb84f90886112407586c7037e2104034805d0afe16041fe862d0c8605f40bf816d0e92100c1f0812d05c2041a18cc2ed0c46187427c847b0c3611e43108443089211dc075819d0632215417b85b90c261b1c0df884100d201742bf858107fa18b4321817d02da100c1f0812d020d16e6176862301d62154185860d05e611ec408880d0c2e067423c86210c36112423b885d00b60a6414e82cf0c2a0e4c30f84d30ca205b430880ff03521f5c10144d381d613e42b7851b0b96160c2fb877b0382070c26988070f790e4e1c681ff08da12ac256823c8633187416583490c290bb6176847708f2188423d861b06320d2430a82c900d6111c22184490726184c3b481bf0322159c2b7873907fa16ac179817f0dda210c04581e70c3e0f2c3ee866106aa0a1c25082f087270bb423b84790c4211ec30d83190692185416484470892128c1c983b90ade16ac376884303ce187c1e5838d0fba11b414386608727128c0c781990336184430683310996102420e823d06aa215a1a4c3d10cf10c66176861d058e01ac23c862108ee1b1c30984a310ba063c0cc819b0c2218341e787d908261f6c265832504790bb623d861b0c2e0c6416686b108ee133c23c84af05da0854406862108861124283883510b605bc3098567037e0ff40be81150652141c166829506520b343b68395021603f218cc477099e11e423d84af0c2e0bb430e82cb0886112427e80eb0726184c36381bf03222104034806500ba15fc2c283fd0b9605fc42985090a260b842dc854b0632024c1a48242872711dc267847908f612bc30b82ed0c3a0b2c10a880d0c42128c236838d0726183c42e805b00ca18340d687db04061c7a42ec0eb089211dc3d2816f03721d962b781790dd21d92307c18f0332066c307884c8d8f13f436346b180b60194358860c90b7128c236838d0726213c3cfc79f05291dd622382c909c519761c6877485db188c2388289101a186c3108615059e0bb4194865d05290346068816c87d70e4c25583ea8cf30e5433c4859859e1682354c49f0d51215e14385c09007127c40a467580ae024c33a807a8eeb0674223844900d60ee4164856f0a3616ac2fb828f0806079c401476d8cd21e5412986950cb601cc05684c88cbb11c410681f90db208f41ca877486d3063c0c881990c261844251876c85db188430d880d0c2e188c30a8471041a0e5432e836905da11b242ac4fd088606742f984b509a61922429c0eb09fa110c22486af037e0644420805d0afe16141fe85cb02fe0dbc17185130692152c04948518c2e183419b862284870dbc12183728c3314e403d460f8c1e213c30b460f8c32183c19a83230479213e19083330479213630b86230c2211c4251884b8826132a424c58703c60664423c4270c2121060df8840908b11bc23986231022185a41ac18f033a066c0c886230c1a20d4309484383d21bb2420c19103c520fe0f38230907b0824152483b89be180a08ec11d030101b603681749073108411c4837866206b426445bb833616ea419c5710d91100e0ce84028dcb0564337464583421ecc322868c8ad30304042440389f61b120c5c56d0a3618ec2fb86e4827f01fc3d841238ad20212084c18b080606a40918833021204fa41ac4a308e219aa419c18b0056009411e84ab012d20c60fc8335052920be03280e10d3d20b62628255098d20ae31285050c3920a63168643104f07240b7406d80da163a0c5c1a9013612b40c544e380d60a3202fc05f09c5093e21f824f0871209610882b68f1b0f4c3c648238202163a1ffc3ff085210f2410c09b0169207e20084c882e706941fb810302e520761ff83a882e712440b9864d096d206e256809b0311206620084c4902f14bc29d807a8ca71dec329857e8f7f06743df47bd8916))) (q (q (ReplayFast.packedGroup 6 0x7be2d986ea823f07d410585890b15043e1fe86c08037127c25086ea8007000c00d811f0c4a0a6c1ad838d06d6111c2218449021e187c0f7862304de185c1dc856f0a3616ac2fb83b10c2a20ac16883d904da0de417984b707da0fdc22081610c2109be137811f0006006c312829b06b611dc14482cd05060ab4158807d0a0a10bc1ec826d0076203c18d837884df043c30f811f0006006c312829b06b60e341b58447089209bc30b83b90ade16ac1d8861510560f641dd426f823e000c00d862505360d6c23b8289059a0a0c15682b100fa141434283d90fa907be087861f023e000c00d862505360d6c1c684470886112424e85030cba1ad430b81b9039a074c279806b0772184c01e85670ade146c1fe81d10b56160c0bf817d07621854168826f07020de406c80ef05e60cb418e81df0c1a0a4411e814501b602440f783db0cdd043e08f80030036189414d835b071a0dac22484770606188c1de84050c2e01ac1dc856f0a3616ac2fb882b085210bc087861505921dd438182f30c1a03bc320837f09e609a4222c7f70479043e1ea844708860b44136837905e60a4425b81e707da0eac3cb810f0881101614d8289059a0a0c15685a1064e0c6c35c43bd823e000c00d862505360d6c1b5882b07aa0eee278862f09e50c0e08f80030036189414d838d088e1124281865d060611bc30b806b077215bc2d583bb080a0e3c34982f30eea0a4430a81e70e750eee11e831d0f310c6624e850309d5047e08f873685eb0f3c3954197879e0c62001c19705360a8439b80030c2e01ac30e82c7088611241c683b90e72159c2b7830505ea0ff4374804b077606e40e6861302fe02ec33a43bb8c3a000c30b8449071a0ee42b786e9009601d4386438d833606640c883698c1a18440848612832f1cdc30e8003032e185a115c325067208f20cbc8110c460da430f806b058e065c223844904560ee42b785ab0762185428086910e4e1a140e986cc845706640c8822a86d30b1c22384491022188c1b483b90ade16ac37681e7078d0c5620283ae85db103411e429b8c3611f4310422b908e184a0ffc2f7020d075e1238238823f0f3c2158598823b14042634113839a05e2001c7370886112423b861d01d60bb40ce84ff02260a8408e86150596047c034805d03fe05b407f822b0c3e194400185130a22158c29d88050bfa161c28f870703c605240eb422b8c3a21141ea822a83ff187439b81130542185408f805d00b60b2c27f819d01d6110c23b856f0a361ba42c185f70e0e078c25984b50292091c17982f703fe187c40287ed07ee14e42cd856503af056c01880150629047e16584ff033a03ac00d8443089205bc38985670ade146c00a83fd0dd2160c2fb80850e0e078c25984b503ae03040a4824705ee15e4337867507c2060208ec113054213fc0ce80eb0886112423b829b0c3e0474034805d071a146c3288611000614440b08563100a17f42c3870703c606e40a4815b007a05e403e803b085e047a1c6c4ff0886134a08ec4ff033a03ac00d8443089205bc2b3856f0a360ff437485830bee1c1c0f184b3096a075c3f68149048e0fdc17b859b0ab615942bd815b0062010c0e380830cea04720ffc2830c3a211438e81ff0d8e1294253823c8457089423384a5094e1bac1d6422585061b1a089c4ff033a03ac22484770c3611f41608621079e10ac1de83bb041e0e3430f844500b601a402e86b102da194407f861102c2044c115822508b91ac6221851b09a717dc32c4445889211dc0b7856f0a361ba42c187e101090bb61448737088a112423b8623093a11c43ec862108fa186c40687bd0a020d9426986150d62187c1e2876100b6019430688510e3e0bb434981e70c220fb435e47618c3a188c39b849d0fb2188423e861b051211c440687bd0a0211dc1b284d30c2a0b2c108816501d611240b787130ade004437481d10b96021403a82b7067e0d84367869305e6214419b836d014e03d412e87608d63127423886c689a70594222844909a60b3c1ec801904e2187c3588441046a1a640b783ed03ce18442b681030c760e8a3ecc7370c46127423b83cf0a0210ac348872709d61a1421c86cf06c2074c1de86cd041d1ef6311849d031e066c0cc81910c1a2144308861309961074204823d06c217023b6c1ad03111d7606781788e6f006c312472f85060b3c418469b82161a6a392c2cd0dd61eb2132c32705a60992381c44708921c0a38dc2d107010c0e237832d06051c0e18881a70e451bae0ff823c8607105c3494197888e112424e84a90c46184c18181970e451b1e1c8846c8d7310a411e467988e2131c4168321047919c621587d28cbb140c32e43cd84da0f32335c18b02d91976238849d06b60b341948669098e1c0c1be42ed88e20bb2156c61708ee1884108847d0c3620341ad82cd0559155e18e823c879b10ac1e6843686d3063c0cd819903220da430686110c260ce4192823d024a155a32cc51110090f261e68724873b12a4236429b8512110c224847303fa0e74310847d0c362034167885905360bcc02d8736873b110c22483c9071a19c435c80ff07da0e72307c5010db516e6257819b10a20da2269c4770506216419983210b6608f21b2c4f309de13b41b28475885e00ea216c5ab07610f4637e866a879719641d8c2c91085087e10f839e8633) (ReplayFast.packedGroup 6 0x1efc3ac44ad8586067427d81e904ee1bb43c5875a844712b436c41f7833a13ec24580eb068a17cc17b8307041207dc21082230f21054603281510e490e9e20683a6817f13ec17180be8447182430186070b0e190c2e587070f961f520fbc5970cde163400a826106e6173c2e3851f0b221fe40fb82228f1f18bc01d42e381c2019435740bf82ce06fc0ce8003091613ec2bf858107fa198c316864302fe1d1432584030d1602fc171805d0f1d1b6614186d90b661c123f4c05d102d1f860ce81c303821eea3eec75f02b217f428b85710f7d1f6e2a185810a7e079404187d9802a056a2a1c1050206067427d85428fab01140ad47bd882a11023bec2c3033a0e1c10483c505be00541da47118b2e0674394858f0a22005402e87128d3b0414081819d09f6038403281e30b02150e316864302de100c3f687c702d2041a1dac00301121c4c29e84550b5e175c1da82a485bf070404786ab0b1e1c42068c4fb078a06741c385430382070c2458013002a056c355876d0f7e0b7c068818a87eb067400183f48cd70384032869d03c51016245834508090fd61a2865284fb0b7413e82a481a30fd406843ef84d210543be42df80061efc2c787a081a3115433580d107de0b7c0a9454387ee150a18dc38f103909be18d826e8db7141c36d44d58652141c2f68631050a1b3a232c4650d0d0e4e1c9821088af067400181010f9604bc2cb87b30b1e115c2c043b589aa0ed21f5c50707d606ac20e85578aae13223d4c1ab09911e9e28381910332066c30986110c1a104c41b47a3892e1122256c469095612b43cfc6eb05290636255818c8f3b146c2fb84028b33166419485070d9e177c318478f848e1e3a3cbc31f04791e0e05d8057102d15260e1819b00c6019c07086750a921aac00f80a3014e0bf404a477585a20842396c3550d611a8e0d681ab0c150f1e0ab86a2834b06941e344f989fe1cb20d3c4f9034d159600185648ee706943f446a383421a8a249c48b09250c9e0d68326834f069c3fa4449800611222f6c4710f3d0ef627d83bc890b06942f6406f834e01ba202c4ff08090d962418364869312141a4464589f619123b6c19b105d1c7e283871e8bcf06bc2f340e789fe039a392c4f90fe11c16239872481bf06b406f465f8356197a23ec47d0e0908ce00c8232880f11bc203411d893a04723b0c4a30ed90f3628283cc873b120c1ce475f89f61ffa18ac46f06290a6e240829a8227120c0894757890a188220bc46f082d018e031816902dd145603e803a80db15c42aa806d02de028c005858e892b038403380848187030c3b5866e8927124c24a844d0a291bd626c81e710751bbe0ce848b09f61f2c28e85970cea159c28d86630b06108c37781e28d1b067427d868d02061d5a377c0dd0ddd0af615e86f4883b0cb420e84c88e9717c42fe85af0cc6161c382842309b2078c21080e90e951d6e0ce84fb0b5a13342b885f707721b8436287ff0fda05a408281068eb303743c140b581de02d22a9c06b05f61d6403582fb096a17f42fb8571099a0ee42a98739801e163a0a8c15101090ef607083bc86d301040ad41a383460da239bc6cf047a1cae19684c28e3f03dc196831d047a1b3c3d1470d8f4e1516237850707aa102c37383a6872b12141ca85448caf068c32b470584ee0af441e470385f612d22bac48b0aea190c360812b09651bbe074852a8dcb0a2404d46d787aa187a363c6130d7f042430644178672105a2e1c5c3069d145628a87048d7b052c0ad45e78bce200c115432789460c9c358c32510ad105e20b84ca8d5b128c35646a38f961b9233bc105020e163c02e87a4878f190c3e583c68a67067424584fb0afe160433186431052136420182fb061a108411c8105078d0ef618883bc812f025c0b18532878f18b4414816f05f61dca128c6db04a20f1a33ac3b910461b8232fc409024a04ea06fc3251041026e30b809b0c3a2044311409b8c3a185c07584fd0ece184c25180df05e60c1430681ad024e187c1c6809b0206192204dc61d09fa03ac3b386130c1a01ac0ba856f0a361ba42c186f90ef601d40dc809a8cbb07c4376464982121842291c45502d2210c2868523002d037e30e8617058e13f403580eb071a110c2c0853f0b8a037c3bd81e50df20dbc3f283450a7201ec2b1c1690ac518a62a480948bdb19441fb88128b27164c3604315871e0c522ccc471050a1ea2030c52b0a2e0184036407180e207c435185988ac7018c2b1459980e21e72073c0e70346078a2c4c0e709fa0c2c1de457b835e17b22b1c27b0e45056e019856302b50ef60d186490e91011602283bc8acb1244224423387b208ca224c1670891156e0f1857f0b02198c31686bf02d908ce13882328a77030415344d3848618a4337445d894611c423643bd808e0dca1dbc3bd1081051e0a383b680df0c4403744498f421b22223c6130d1e197c42044438c5a18dc3ad412788de102c265409b835a128c3b68179030e026c22c81270fb608f220dc15903c9101e20586ee880b039c0d187f287a311c40d783d081cb039440340df8386037a036c06d02d909461288201078d0ef633b86c887771d4c427884c80df01bc24582b508aa169a193c6cf09950c0e3af8624855b09c43a1429b894e0d8427542918206187a137c3270479082e23983af0836101c11e831b0dad)) (q (ReplayFast.packedGroup 6 0xf3c310841f0dfd045e30a861b0c3e184c0b38191041e184408186c90ace0ff40be8119022e0e54310411782061b242b6863b070e0f14405844903da0fe43c9403382ce064424b81bf0c2a02d4171860d035e184408183b70d92037407485670ada146c1fe86630c76160c0be84d903c2046408b812b0066202c21241a784ee0f2c3b441a38c3e186c05a81a30c2e11c438f80b509461854161818f035606b4308860d020601943e081750ada18ec283863107da1b3c40582850eae11741c2821f0745068e30a80b504ee0ec428387a70b5a15c437080ff020618440b084130356107432f8556832b15fc2d786630be90546234849f09421e7a0a3c7c90d1d04561a280650e0205d4009856f0ada1ba42e5863b010a090c17c837300ee1fac110821d0741043e3ae876081fb122c32384fb03c6078406e80e902ae14bc28c85bf080a0d3c35240b58c4602d40a9861502a2051c15081950c2204340d38617101a11cc0d1860d03ae184c05f81670ef61874166866d0722016c07e816f022a043c2b341d78c2a188c05a815302a2065430881a70c2e068c35f41a7821a000c24584fb07aa1d340f384df0b02180c0f181e109b2037407486bc832b188c05a8153028e121c15081510c2a065430b81a30c1a075c3098223034e0b2c30e41d788e613ec1ea80030542054c05f81670ede1dec0f181e10c3a03a40ab8575065614bc30185bf0e8a042c1a7831b05b61c120d3c0b50c2a188c0a98151028e0a840ca861709f6068c3068473101a000c243839304461874075877b0ca616042c1833f0686190c2a084030e921f2c3fc824705e6165c2c785c10f4a1bac02d871c8347188c05a8153028e121c0a884fb05c6162430982230c39065600184fb0592069c39082fb061a13e42c0860303c607843a280dd01d2055c2e14153832a068a0a3c61b0c2a02d410783bf0c42082416184cf060605441cc8623091613ec0fb83f5041a09fc0eb81e303c2037407483130c06181c30286430a6a14c42018749048e09f40a983df07ba051c0ad43138846056a0ebc48b09f615fc2c086630c861d1426c84030e920d2c21081d684ff122c27d80e100ca078c2bf85810cc6190c41484d908061f1c1898838841b0fd427d827f084e161c2b881e303c2037407481570a2e08343df427f891613ec07080650cd6078c2bf85810b06198c3168643105215043a2816f08061f1c18980850546114c22b41f785860e64311848b09f60f5439082fb061a1d2c20186ef0c2208e408683dd0dea1d320a8c0b50c4618540dc81bf0c26068c0fb82a1090e09fc30b880d0446187407582cb02a2183432482cb01d607040e184fb076a106c2fe84030e921f2c12382f7078e001c388441b81d6161c28f87070112021c0ac87e8876b07040e18013002a14641da85fd0ae21eea1dac4fb08061d2417b840484ff06e40df861303460b2413f860d0b4e0b2427d8721061a0bec03584f90a7e0ed400a8770876b07040e184fb0b261aaa13fc4fb00dd07de05a820f077e188430a861b0586133c18181bf0c2607040e183990c4612ac0fb827f0c22043435f8209058606e407080650b660224389853d0a7e114c22a85af0c860ed41548403078601d41f6846302f109fe10482c3038213ec20d827f084e15c42da80e90eb21efc322c1010fc116d628f82c30ff21912213c5b50bfa1d2413e84268c8b070427d85870a3e07940438159011d09fe10482c30382004c00a86ab011e1f84288856704fe1e1220dc2c309f6038403285b301121f042a081010b06106c16f45b380ca0384009801505bd12ae16181bf0c2606e4311848b09f609dc400860d0956169e308810d03521a72255c4fb0e420c3417d806b0382070c24584ab09f214fc04480e90eb2164e33786750c9a1f2a27cc06b09be07ac0d244ab8382070c00980150d5619bc33a858f07161e82213c6c50e921f2c1238152834706840d1440587f60fcc2cd42238506088c1378393895616ca111c2cd050611cc3d6839304450ece17d82790b4d02d6311861f016a0eca0d3c48b0c8d02d605a861d01d6188c30f848b09f6069c001819d01a2078c32985810686190c27c88050fda19dc36241a78c2a02d430e82cb01d6187c31181b9080a026c0ce86d90506184435f8151890e069c0a8833f00ea0adc3d88210880b185405a861d0596188c30f861b080a183436c8648816b188c30f80b50767184c0ca81bf091613ec00180bf02ce03441a6c8410ede0784074815b029605142c984d8816b187c31180b5030a183432480d1833a13ec3af81030c8a17f40ab87dd0b0e03740f140b58c3e188c36c8611016a109c31040b58c46187c36c8611016a121c150836b0c2a0ecc108834d0c2e203416682b300ea1afc0ce84fb0db207040e180e100ca1f6c03280e1033a034438b434d89f6187c36c8611059201bc35f40b58c46185430d80b5030a1834324800309f61d7c08186450be2055c3ee866306991a763eb84ad83521d5440d823c830b067427d869d0cd502d630d84ad0c2e0b0c0dc86d90c221df431087b100ea033c3c5860d03520cac3aa881b030a08f4090802b01691e2e0ce80e100ca021429f862d0a8605d23bec6d90c221afc10483c5070e0b0c0ce80e100ca0ed4009877c8db307040e1819d09f61d7c08185fd0fba161c2b881e50b23) (ReplayFast.packedGroup 6 0x1ac15f83b30e420c3403985810c5a18dc0d286e1001e19f2039c1e303c203740748157078e145c2fe85710ce901be0a981bf0c2601bc30680730c2204340b0840f012a06a40a0407380d613ec03980e902b2079434f8581020220a418681a480e707040e1848b09f61aac28c85530cea10143ce406f80d607040e181bf091613ec0708657062217f42c385710aaa0794053854906d1018630b86e50c3e185c311806f0c3601ac346819d002609b424584fb0692188403083bd0c1a01cc0f181e10c9203740748613062617fc387407380d6067400185810a661eda030c06b0d1a18440b0801307b2122c27d84cf037206fc0e181c10c260184306809503521d540158415027a10ec090843080c301ac0ce80e10cae0c442fe85870ae215540f2807300c101be035868d0c22067424584fb057e09dc037872107661834179875b0dda079c1f780950212184c05ac767017e1c3c0b380dd01d207842b3815b07fa05143604095837206fc2568612803707040e180eb003501ce02080a6806706b4039402d812a028a00fc0490c25006e032830b0e4a20a42fe85810ae215540f28061008219fa00ac26d04661a5a009c6150006006c30981bf092e06440b380130c3a03ac27e82cb0ef615fc2c1858507fa198c2a085cb02fe1b040e284d909b61fe401983e3029e0d0c12f83750a1e14441848596802702d40098471002a1c7a00dc0b500360054009801f01ca184423884a31096213c20484af051221440cd8125066e0ccc30e84fd02c204ec09e80ff005a19ac3b6803d038607040ad40e5816a005400984a301ca049c427838f0d3503960cc80b500360054009801f0c3a13f40758471051212bc30f8103018606e4087866b067e1834428832681870a0c243845d094603ec0c3401f89460a0c2388329059a19a4265829504a61e5433083550d6201ca009c0150036185405a861701360b2403587a70e3e141c22d845f08de187c0f480130c2606fc24b81670ed2159c2b783fd0b5605fc149808b05e613242db86ce8027026c05a86170f4e185400a871f08de187c0f484df0a7e117c22c85070592006c00f860d092a004c03a8611082613241f5821105660ddc15b401f8a0e20dc39686ce802b000c30a818f003e184c0df849702ce005430e80eb09fa0b2c3bd857f0b060ff4331854102fe1b040e284d909b61fe41f1814f068600cc2ac812903620284287403380ba015c04240158036005405a847106520b3401981510db500ce05a8015003619a402d8283065211c41668295003e184c0b38497037e063c001861f0f2a00cc12584f702de0de437b8567067e0d7405680f30cc613840d8841f0e8d007e00f80b50036005414184870722117200fc0b5035a183403280e1035618442518015031e006c15086150c3e040c0ba856f0ada146c37481d10c76160c00f861d09fa0b2c3bd876d010a06e40e0815900ea1ec43c18621014604c4405401f859a135200ac18f0c2a02d430b809b059201ac00f8613037e125c0b387690ace15bc2b6851b07fa16ac31d858302fe05f40618611035e1834070808d0e26077c00a80cf828a056a061c61306d6185c0358615059212bc094811903620284061861f0a8a079c3768293040209e411f8316818701ac164810303d20ec4149845104f20e8c1fc8316803f02d404d86170a0e063c30a84a3035606b4308860d0026187c237870c8027038403582c90006040c0f487c102ea137c00980150ade15b429f86030b5618ec1d882930a461bcc226845104f20c3c1e283a307e21ca40b581570b2a030c270401b816a186c067846f003e184c0c880490c3a006c38f4049837e051a00dc01f0c2602d4067846f099e0c0c30d86150036184420c81af0c1a039427b86e700920ca4318849f094208f43758269075e04e412d40e580ca03840b38191092e06fc16181930afe160c1fe86630a8205f426c87f9011202140a78015011d006e00f80b5025206c419880cf016a012436d801b0a89012600f8613019e185430d82c3016a185c13b876900d615bc2a285ab0c9d007e06786150c360b0c05a84af0946045430e86e501d613f41a28617003e049c179884f10a20dbc2e785870b7603ac1a284fd06de173c2aa81b90ea60624308808b033e0194052401f822a187427e84cf0606033c30a861b0586083c05a818f035606b4308860d077e1884104801f032a16ea00fc2c309fa0d1400f820900ca03ac0e181c1022e05d408082de803f03ac00a815904c2007c07280490b91045e1a285670ade16bc33185cb054a134c22686ba822b02d425180cf08de151420585070d2a18c410040cf8c36045c30e80eb09fa111c30d81170c3a0d1427e80eb0dca026c30f8615058602d4257812b019e043c308884d02c2213c428865f033603fc08a410f8332040c2ad40cf816a185430d861f022e187407584fd02561b9404d84af0372033c1dd8610819f185430f81b9016a186c08b861d01d613f409584a30312033c3d88621078a0e1c04d84710dca0b5c16184af0332040c08a860d10a21194087412b8586063c0d581ad0c2218340818114822f187c30d8615016a068c30981a70c2e11c438f80b50c2a186c30f81a30c26069c30b8497037e133c1818507022e058420981af0c62183424f84a100ca08f438782690ace1a6421e85d70786)))) (q (q (q (ReplayFast.packedGroup 6 0x15bc0e185290b9600b200fc0130036005401080390c3a04b4093861b0946007a01cc1fd08e20ca416980b50b420a14019c6610e75008600d801508e20a2425780130042183442880330c2206bc2f3884b09761aa40fc802b04cd00ce019861d09fa03ac00d84af002a0a2401088510c1a187c238803902060edc30984a309961b3c14285c110360cfc0dc810e8073187427e80eb003606b43098103076d00ce00d801508e212bc144802110a2183438f8013002a0b4c00d85990a0e02b43394021802a0a2400d84af01c200e430e84fd033601943578613004200cc308884d109e1d4c0dc81cb0cd6057407f865e8067008430f80390c3a13f407080650d5e184c0cd80150036004c10a810302ea1a7c335856f02b2055c0dc81c30b96030c294861b005b167401940218c3e00e430e84fd01c2019435786130336005400d8013042a06ac308810307b205d434f866b0ade05540ac81570386172c294859d004200cc037802d109e12f426083e7087100ce160834506e6090c131402d88e20a2440680330531008627e80e100ca066c34f815902ae19ac0e1852b0a8e05d42b785cb03a21ba435780150026085415c82cf0f820be4042861b0caa01dc010802c80df0a2430d880d090e117201cc0a10c3e006c00a847100260ca416980390b32141c136871f00b618c40c783ed0d9e104c142829503ce01840d881750ada18ec1d18385070e1d5c22e403985a60ca423884690da21aa200ac0130c2e005400d80390c1a1b94205846f0a0e1b9c19881fb0d521b6a01cc6170dca185c03380e10142004c00a83d30036102c237850704da1c7c3738441086e063c20381fb02aa03fc09b81b10dc2128c2b7851b0db607442c182f3063a077c052823d0372022c1f440158c2e006c0098039002a000c04d806b0f4e0dac283826d00c21b842b3856f0a36198c2d58583012a1834198838306f2036419f81df02aa01bc1ec86cf087e0d5420f861b09c20afc24940958c2e006c04d87a70026141c13680610dc2146c2c1856d0c7615bc374806b002a00e430f80e103be025430d84870692188404b808300ea09b4283806f0d9e104420083550bd5025e1c3801100de0fb41ec8732812b0afc051406f82aa1b4a00ac6170036004c04d850704da018400a87a70dc10056009801b0c2e00e40dc81bf0c26026c035850704da0184037860d002a1344070861f0ade15b4374863b012e0afc30d8349012a188403a807d070e020c00883d90d0a08d422081e707da0e8a04bc56f0b561ba42b385af00c2185c03580030f8212540088075012a186c33e87af03ce081c1174095890e05e2037c50700dd0056136850701421db40aa83d908821b3c18e8379002a0d541ac813f042500e630b861f0036004c10a84cf057200e427b84fd0c3a09b4168861b060609dc04a806100d61e9c37085670ade15b428d83fd0b5e1ba42d5855d0b06138c376824505e607c4051860d092615ec308809701b207743bb833f054e01dc05f861302ce1e8c0bf82e10fd502fe41b83ed0d9e04d400e80de812f1c0404281df00f2025a051c2770dc215bc2d586ed03e2138c179806b048a146c2c186e90036004c10a80e10f82125417e81df00ee01e43f587a30c26025c30884130f51025e02181570ca9025630b8013007213f430e82d10c3609dc267830304da13dc15c801b03b2076c268806100d61b8438085670ade00442d785ab0f5e1bb410381e707b208c201cc03900361e9c04d40398572185c30f801b0026000c04d806b06d6141c13682d10c3609dc01c80610cd61b8430685670ade146c19886630b56160c24981e309b6036419f877680c3187c081861107b21a6201cc01b0a0e004c10a81b9037e070c0e0861300c2184401c860d00df06b441b881b0d9d0186283841303561d4c20e84c905d608f201cc1030dc21db43e0856f02b216ac32e86548037006c03086830025006e01c861d01d6188c27d861f033a0254308801b03c6162405f86c68037188c04a8611007218740ce84fb037e006c36340398146004c0308039016a07f4239862302a60b4c144848b09f6025c2f885fd07a6198c2c38571075a01bc0f181e101fe052c2c840a38026018401c80b503fa0b4c0518611021a082a05ac2d308d60e3c13785a081470184009803903fa11cc311815305a6025c2fe85870ae20f5c051860d065616842358680814713ec070806503ca05d40ac8644812f0184009803903fa188c0a982d309f61d2436282f307da1e342d040398c3e188c04a8611033a000c24584fb0072061430681090c2602fc0b3834c8073187c31180950c220674009806105a613ec0dc81bf0386070430981090c1a0384032803903ca1db42a1858080730254308819d0c1a13ec0b0801307b209b403280e10c26000c24584cf02b600f402080970bfa18243a4840305e60fb421d841f09ae0cfc1bd80f30192031c01c87b1086204940c640978ae215540ba816f014e028c082816905fe163c31440958db20342037c4cf09b2137423b847908f60c0c19f8621101a1cfa030c62300c2185c037815309f6025c309806b012a02d204bc06f077a18340a98013012a1844086840f0de2025a04ac06b09f602542c0862d0c8620a433a87cb05f60c342cb409589f6122c04a800303c6078407e80dd01d2055c2a98516812b) (ReplayFast.packedGroup 6 0x1e0416a8142800303a410a800f000601ac0398621021e09dc15f814b0ace15bc1fe85ab0e7a19f412282f305f612c4013861302ce007c0bf83870716166c285854d0b1607d4000817101ba024a087c60d0c36043c09180f109e501ce03580730b0218b4414876905e6184c013c4a9039a009a09ec5050bc901ce00781e301b2048c30d82bf0e420bcc17d830d001e078c06c85050eee0d5c136838303c2055430680730c221d0411e83ef082a08b422041238a0a09b41ad871a81d301ac07482bf027a051c06e80790246052a09ec0e9090615fc2d7813d0c42185419f847c828f000c03580e9057e09dc1b58013028e188430a82090296159c2b785af0b560a9415486ed0e7a09143b5835100ee07ac25887b88297183428284830ed2184c25481cd0ea21fdc013832f0479051e14480e905420b5415f8505001e1c840f182f301b2050e1be83830bb60d5c1348141890608f427984a501a103a630d8483001e0d6c30a8139027a078c06e80e8827b14142c0862d0c1a1da409e861281d3003c0f180e901b207841ad85050422120c164872105e60bec186864106fe01cc134815b0286145415b8469050e1ae43e9413f89d218ba09ec4a900ff13ac277842f039e03bc03f831f0c8104ee1348415022904e627f861d09ee1834241861b06b6043c0e9813909e5043e27b810f0d6904e6077864101fa0c7c11e84a500fd04661ec862e82271ddc16a837c814b09541bf409b858e187203fc4eb085208f4197877880e3188c344861c80c7150424a404982ce1c8a007c00f007f004c312403380ce147c044806701c2147c2aa8495014a029c01f8782802b10a409b823c801f120c00a80eb01d201ac00782bf000609dc08c801300921bf40dc861d0a061fdc277833f06be018c30981bb0ed2059c28c85670ade16bc2d586c30cfa1dfc0f385dd070a023c03881eb0c3e1854237803280c70a8403f8112802b0e3400a40398a0215ea00ac00f00d60afc00182770026012437e81b90906005427b84ef067e180403a80770226184c3b481670ace15bc0b887230b560bcc1228167000606e434887990c42187c1c385dd0932126c3194015801e01ac15f800304ee046400980150a7e150431686370b060ee43b4867d03ca00e40a48577038d0056035800f057e09dc0428089002a184c0dd81670d4205c4021808e802b003c15f806b01360212007c01300921bf40dc800f0d6e186a007c1b90092004c37e8015001e03ac30e4015858e04e430d400f8c360e3409d8013009201ac0dc800f09ee00c429f862d08861b843b482f3060a184c00a8799052100c624087e6801f004c02486fd00d606e409e853f0a8218b431b84430b06018c37083b90ed21d8c180830503ca1154309860d02921bb40d6881b001e00e431985610aee0f6c0e3823d0062105c3ef861e827b000c024806b0372004c05c8085011204f40a480430a32205c2bc806302d209ec2b186910ace178431084990f1104f600381e50b0218b40318536827706e400980490dfa04e635b861c81ef140407b84c5064a1b3a024c0490c4504de20883390d2504d6241829e825714043fb823d08220cb4349411f860a0292024c0130c4a0124090409784d6058c3de4049890606e4035804903b6025c25486130ed215bc374811f057e1f9a08fc049012e12a430987690ade07443748167037a06ec0ed84f7033a01ac0dc861b021e0d6c18880a709e210bc21580e500ea14540428719007a0b24061c0050ca9025e0dc819d009213dc04b848309de0cfc001806b03b60afc13b860100ee01d406184910ed2059c00f85670ade1c4c39181710b5e16ac17d830d0fd61ebc1478709042e047a061c1130c25025e1b58013012d01260dc80c30952184c0dd81bd0912067425486130ed2146c2fb84b3096a0c342b785ab02ce000c15a806b021e09dc33e801f07be0e6c0ce87690a3617dc024806b0cde08e407483c70d41043e25284a70c361834087823c8233031408c41279052160205cc0b90ad1049615e85b108f9030e0ce81b90026049415f872105e60c44013c4830a0a13b4214842f09de0d7c35a87f7051208f430680d101de09a401380c30bb504961b580968243204430e4119817203043004117847a08fc33741158a0a0d7c272815d0879043e282835b020b09a4197810189e20dfc21780ee81fb03bc197864081cb0d6c23084690d66209206fc53f0df1034628284ef09da0d7c23a40c989de0d7c063c07f02f102d61b5882b09de13b43fb835f0169030e16a802d8d0a00b205fc155005902d6217842901de00ec11e832f004e17a2056c277057e026c2d240a38a2200f428b409b80ea044a04bc82b0d6a186a04ac82b0d6901be05e80410af10126247870280731ce4370402d8032014a010c04302b5007e0b387a10c95006e250831d0db50056351881f0992104c365881b0c15004e00a82890036004c010802d0c2210642dc8039003e1b54427403980420054144801b002607f401686110b7200e430e84fd035e06ac3068613037e0124335861b01fe04b418a884e805b004c00d801500420664016801f0642213c33086d4805b004c00d8015004200b4096884f09821b52016c1990026006c00a80210072187427e80eb03fa085430d80490c2606b4306806507ae102c1d580ff0eda05d4335815902ae)) (q (ReplayFast.packedGroup 6 0x184c248876902ce159c2b7851b07fa07442c185f702fe05f405380db03be12dc048814507c20924337402f88be1164052402380021164282878708b6183400e801181de03f43cb8640800b049c0f14001800a000427b806701c2003c0f185810a021414038400d84e21b4a002c48300260004002804d0dfa187404d80e1001a1a44215872703a613ac19f868508560c1414486cd0c2a094430f82c5099a171c1e787d106d9003600080050c3a0c1403380e1001e003430d80230c42003430d801104ee120c0098001000a013437e861d060a026c033802f09de07340248612805f120c173836703aa035c0bc401180020014026861d060a026c03380e100261a4c3cc83ed0826187c308873d02ae05642d685a90a3e155431d84950112029c37d80790185003600080050c3a0c1404d806701c2003c150801103be16042c1854f0c6e150408f80a70526125405d8057001a14da008c01300020284002804d0dfa013c1b282a10906187418280f50136038403184eb0022104c208840b086a184430f8157006616b41628615005e02fa008c48300260004002804d0dfa1e1c0aa80a1009e0d9430e830501ea026c0338289002208f4143807d00ea017c24a407d8cf60adc06e82d9044e1102008c155060a019c070801080c705540098001000a013437e83650c3a0c1405080f50136019c070828906c20cec008c24d04ae014c008808900bf110c29f404f8906131c34986cf050e0d8417884ef03060272026c61d00ce003c31180710b02039a00ec48309e6034200dc3c30bb1001624180010142004c00286fd003a0d5c39a801a803b000405080130dfa007430d80af00ce038400786cf0e6e0504261842904e60bcc21e81550047077c3fe858080370074109848305120c7400d83570fee1a4c08984eb09e610cc21a804f06f20b541028230803b02bc028848306b61adc3c381d50e6e0c74074400580020384311831100ce007430d873d0b5a155405382bf0a3e0224002800f0b0e077c0218277009a014430984910baa04c4124802280a3120c3a881cd0889013600e800101c2188c18880670c361cf42d68555014e0afc28f8089000a003c2c381df008609dc11f804d0c2612442ea81310045013600e80010c4602b430d401d89060d6c3c380010142013423484a7047a09a400e82b905920e041bc867b0c2a01f4079805100c50076241835b0f0e129c11e807309060d6c3c384a7047a12a430982a10002188c188806701c2028400780b109e6139c01e8747036e00740ef858100be18dc2fc401d800202c4273862109060d6c3c384a7047a09a4254848908d20c440aa801d0e9e036409e8614816312a430984a70912120c1ad878705420c4403380e1001e0394278807500fa10bc2d284950076115413c853d0a7e00f402f83fd0a9e190c0ef817d01b612dc0a283e1022d0136241835b0f0e1ad41b28273009a0ae4164838106f218540658063047a0a1c0bb867a80c708ec3e7404d86ca09cc35a81cd0ce2120c1ad87870c460004026823d050e018c22a85a500ea029605282b680c7188c3098491007a0a8418880e1001e017c0ef806307da12dc2f885fd07fa00cc0a2817c80c7188c05081b50039017e248831100ce03842c0805f0a9e190c0538249096d0076188806701c205540588441003a0374053807500c61542074c28706b618fa026c6b5039a184c1b2803d05420004311831100ce0384007823f009a115414685ad0b0e147c2aa803303be02240538157000a008a026c23f0c461ad40e6861306ca09cc01e82a100020c4403380e10142003c026825504ae017c0ef81b50161037615b8229042102c60aa84410c2603e430881730dad017e248831100ce003c2bf85810b060ff42a7854102fa036c24a8637051a017c13c86190235013631186b5039a184c248836504e619c4310835b05420c44050813d0c821854065804d01b206d405840d987da103430f81e9078a0a2a058c06701c2003c12d80f903ce184414985ad0b0e00cc0ab81de815f104439540a58eea0ac2039c26908560f3c12784f1086e032c052402d87da0fdc36b85d8804f0dac415401582260d5c1af803b0d0a09cc2ed82d502320f6401684290bb2096411e4001800214043068027090601ac00980010dfa003c04d807305e60ce419284430b0214fc2e280af047a00543c384ed03aa0d9a057c2f30906187407b822b06ca03ac05780b10f0e02240ef833f002205541b6825d00a501ce013801300021bf426386ad035e184c03980778ed2159c04d856f0b5601ac374851b0b060ff40b3800f0c22187430d80eb0e2a012c3b1827703be010c03b8079048a1fea039c02700021ab430987690ade146c2c186e90d26004c37e84c70906004c37e800f0c3a1b3c1b280eb00960a6c143836103be01d4215843505e20adc10880a9015602fa013c60d00020cc43498401026e120c11e812b09e60d5c07886408003188c0008120803f124400f40018002003c282800300d601cc09c827701ba0afc0a5826d0ace15bc28d87430b5e16ac2c181550e7a077c17984b101b2009c1bf8613067e007c1528385040e0f2206ec00100e604e413b82a10c2a083c0a5856b0ade10b430f4073800210ac0398483001e0a24306861505921c8417980dd01b203c429384f30c2612a406840dd8a0a) (ReplayFast.packedGroup 6 0xd623888190cf100be215847f06b60a6c3c3807304790066240835b027a1e1c13740178c2e186c40682cd0fc50046075805f0091003e0318016800f000430b8611000e11c419b800f07da1404349400f8002185c017861f00221874075810303320cdc238849d090600dc30986c90ada146c31d85830a02130c3678285001e1a1402681b903a613cc00c805103bd006624e84710a02130c36782850c3e015c1ec86cd003209c43108213070e00d4118405785ae17b2028c49d066e11c428084c30d9e03dc14d8361085610d42be8621015602a440580bf0c2901363678501093a13b42778691085e10d421983610c42084c01d838710160e8c30a81e70f9900de0008617066e11c40d6811c8023000430b849d0a0618c4281849d003a1b3c200803706ae0042017c0010c2e0cdc02640098d060b5a003c611099e188c0d080070c3e0fdc081802f0012122425484a7094a184c11e816700c61b2430e851b0bee12cc27b802304d2057c077837f06be13943c7402f82060fdc0d080010c2e0bcc195833506461fbc30e823d0b02171407584ff00c60f6c38381e3090a12e40ac81570af202f4062844f08a611542f885fd0bee0b941b885710ba61efc12083a28013184431180070c3e040c1fb81a10002185c267802f01d613fc03180170c36012c2b7856d0a36062c37485cb0c76160c2fb870703c612cc3e584b902b2055c2bc80c5089e112c247830701820e8c28e859703ce167c2c6805105720b2c14b81f300b6002438c4051810e0dcc1108262809713fc075810307ee068400086170ca21dcc0ba805108a617f42fb85fb00b601a40ac81570b0e147c2e985cb0f76078c1d1839f018203140f3829705720b3c043837304421852017c6110c46040c1fb81a10906133c30e802f0c2606cc24881670d92146c2fb84b309ee02d400e802300ad00be311861102060fdc0008617005e012c30d405182060fdc0d087730f7e17f42c3855f03ca1ecc099814d0eb1012e0e6861d0906133c41584ed083e10ac21780510c4203bc37b8265057218540bc83c51016082403a87ab0ba100be0e6861d099e0252003c6110002185c239802f000e119c25384a50dd6042c1ea83ac805f000430b84730c460bcc19583350646187411e84ff0096184c1ea831b0d1603fc41985fc800f184431181a10002185c01780eb09fe012c309849100c60fcc030861b0582017c38380070b0218b4321803f0f89017e1fd83f302ce124427f81a102b2055c09787c30d9217cc2b3851b05ee0ff42c180b70cdd012e00086170c4613fc07581a1099e05ec02f861b0582005c1f983fb00921c1c00385810c5a190c01f8597091e1f1201fc58f007d01261fd83f3058213fc0758003034205640ab812f0f8601242b3856f0a3616bc37485cb0b060dcc1b781e305ee15e428e80c10b3e0aac043821904c5012627f80eb03421b7c3df844f0b2e0bdc2f94017858213fc07581a1002e012c3834017858213fc0758003034205640ab8049002e159c28d85af0b0617dc0f184b30f6a15e4226853a80930b0427f80eb0006113c22a84b30be217f42d7858703c61ed429d8578802f000c0b7806900ba023c3dd8509068e148400b80490965005e16085f10bfa17ec2d7851f0b960aac04383730432005a02fc4730506017a031c167092213fc0d084b30dc617c42fe815902ae0ff42c38571016e192c295806900ba1432030c4730906089202fc391073900be267882b0c3a00bc0d98483099e00741ea80b500af03c431784e90c8100be30e848307aa00ba026c49d0c1d012624787cb096612e422783070091012e2c086670dc6001c316830705ee113c24680498b2e00fe0b7805d0a2100e61fb8103101500be254802f006604fc0e7403583ce0e8a019c4ed0fee0344214816500630bb42ec402387b20f3c1ea86150c42187c1fb81030ca2005631e880a801f0d8c04c400d82760412000c38d007e0004007801500d6000c22d84590c46186c280800d0c3a00c430981cd004500c6006861d001e186c15f8277002a188c035816700920aec179860d007201da011c4ef067e1c2c313400d801e186c00a86230002008c22c800d08561a4418c81cd06ae184c36781a7079a1852006c00f0c36005431180010046116c22c82130c420074139806b001a07343098769034e15bc30a85ab00320f6441f867c801b059428087f709de1b3c19f800d024a185200ac1210a0a01ac007800108b61164144861b003a09dc15f803700620734309804905e60c4430680f1002900c600e8035018d00be282807e804717bc311400f8002008c017800f0c46187428080eb006210ac348829b039a1b3c30987690a36160c0ef8155079e10e2018c00108b6003c011862300d600bc04d85010c3a0d9401e846f0c3e03ac22f8459051218841c38033042a09c403087010dc2159c2b7856d0a360ff437485ab0c76160c025803103be01d40e68155009a01f430983ed097e1b3c0b383a305e207c4045801702fe14943bf404d86c21b3c315403380d6187422f845905120b641088615056607a403a84df01bd00be1ad845b0ce200bc28286b501aa1f4c217803b00ea11643c38623002211bc31a860d0c3e04f430a81e90f35008e090800108b614141ad86710fa61ad4217802f01aa003c035802301c20c4401d803d039a))) (q (q (ReplayFast.packedGroup 6 0xcfc1a082a3060e13d42ee842b0e12188200ec007001a004430681090c2606f40dd86230922187427b819d0002185c26782a1002a01a402e800f00c2005e32c861e801f017403481670006000430b81290be217f42fd83fd0b0e147c2e581e502b6010c0238017010e0b2c30a800f0c3e007411b86a70ab2060200ec51307fa143c29681810bba0e242ac4017808e020403d804506ea14e416e85bd06a5005615081bd0376188c248800d0c3a001c27b819d0006000430b81290c9600bc35080210ade146c17b815b05720b2c37485f70086185404183d9001e01d4157861f0c420e1c402801f00b20a02008c505001b001c241800d0002185c24e80110356184c26783d10c1a0194070847108260584349863105e6213c30e874108521e1c12e8439067e0f6430a82cb06da2024387400580ca0c2c002400d800e188c24180010c2e058400680e100ca005430d8017005213fc30e801d08b611a425484a7094a184c11e826f0c96105413480230ade10f437484e70fcd00763118017005213fc30e8001000e00340708065002a0674094801d004a00f40e686130922059c32585670a360ff42c1817d02fe077c04680ce80530004003800d01c2019400a819d0252006c0028613061612a40e680250c39005e00080070c4600340708065002a186c24186170372005c27f861d0fee009422d846909521294309826f047a192c0118764802f0004003800d01c2019400a861b033a185c094801708b611a425484a7094a184c11e802f00420bcc011401783720004003800d01c2019400a861b033a120c277833f004a187418582c1105217140714015814205840ce8483002e187407a84ff061600bc0028613037212a427684ef06ca10a41b0823d005209ac04b811100a5003600380010c2e04a430681090c260054015861d01d613fc006801a8057058401584a7094a08f420a813b04d210f4273810480570cac0b08025003a03c413986410e8213a41ab87470479006e0b38491033a078c2bf858107fa18b4321817d02fe192c364868b09660f8402a82e100d2041a006c60d002a001c24181b9003613fc30e87f7004a1294006823c804b120c064401b8372183400a861b000e0424309819d0002185c094801b08b611a425384a5047a0cd420a80230042016c2ef829d03f2092c16b8115020100860de81bb02ce1a84010871280470ae4161829503f2185200dc0070c1a042430981bd037606e400a861b02ce12440ce84830002185c09484ed09de10a4217833f0032016c02e801b0c3a0b042f982f305ee0c1c011803b007a056c297866f0e0e1b8c2a583e10afe024c1fe818080470d8c06980cd047a00ac059401b890613b421784ef003a0cac07787f706be009404f80b2803306f40dd8167000e04a4350815b007a010c00e87130582187200ac0070212184c0b38491033a04a400080170c3a03ac27f801503c615fc2c083fd0c5a190c0be817f0c961b2434584b307c2015403481fe802b000400b861d09fe03ac30b8283000e05840ce8483025206e40848613037604d40de801508b6129c252823d066a105439786150032016c034805d053a092c0bc843d085e028c28a401982ce1a843ec8718802b001c0848613037a06ec00080170c3a13fc075819d02520d9401e815b0e0e1a842c080690c5a1eea008c471102a19e2007c3d9021a07f43a64007800e003c28080010c2e11c424e8483006a18e40d884ef09da10a442786930d9e0a14177839d01f6168a007c0190c36001c3068611099e188c008800f1055004631180190c36001c3068611099e003c30e860d00ca03840cf80010c2e006c1698615041e065c3108023003a00440b28285005a00c400a402388ce116c25484a7094a184c11e81670e1e008c2b6863b006600e430f40338dd60e9a008c01d02ca09cc01680370022005630f8103002a05d2008c01d09060f54018803306ae0bc40dc81cd0116184c24881670ae61c3a007c06501c2067c16084ff0616003c41480110cc9006e30680650c3600fc00d827508d20a1400e816504e600b401b8379067e00c430f81030096012430a404b82ea15b431d85670b5e000c1618701054a085c10d83a4806309cc0b283d507fe00c201fc45b08e6007430f816507ee040c0ba856d0c7600fc024c233055a084a01fc615041e202c17a86208037006c25484a7094a184c137823d02ce0a54134865b04a6008c34b815f06f21b742ec401b803a0594139803706f20a5400d835703f21ae408c403785e609bc3a883ff0c2605cc30f401b803a09cc2418379052a0d5c236838503de187c101810304a6006c3434019800e006428080070032000430b849d08e20a0c241846d009e0e5c4274019803213dc311860d01c218440cf84cf10560c2c0328829000a16040f2815902ae00bc2bc80bd0bc615440e8851b0bf6209a017c68b0c9a192a00cc623054218340708611033e000430b84cf002e187427f830b00320ae4167861500ca20a400285810a7e171405c81e5010a03b40ab87e50f0615e403685fd0d15006630686230002005c30e830b09fe185c14180e10c22067c2418065105200142c081b903ca055400c861507b200bc096861f07ee204c025402f85d20cf412683e4803320a42e2853f05961cc43fc87e50ade00fa00bc2a10c2e005c00c802f0421) (ReplayFast.packedGroup 3 0x67401080150582186a001c623001a13dc0ce84cf002218740018065061620a4017858103ca052400485fd039205bc2b781d10cfe01bc2f14009829201940ce85710aaa05d433f85e30016010405e87ba80070034008861d0372188c00384f70906067400086170252183408486130922059c0dd81bd003a186c160801900b601a402e80030d160bcc18382f7001205b42b7851b0dd2172c2c181e502b6011419f84f5085618840218709010e0a8c2b2400989660fb430e80ff002e11cc1ea80090b9a0ea2001c2c10c46001c00684f70906067400181290be217f42fd85870a3e172c0f2815b0086011c022808706ea)) (q (ReplayFast.packedGroup 2 0x4430e80eb0036184c08480050c19000600684cf000203ac41540018c46001c00684f7033a000430b84cf0006116c23484890952129c2528613047a06ec0de80270c3a002402d806500d201741e0860d066a0a7437581f90c3e0b5c150800f0cb1002600684cf000e04a431184f7000612a430980270c3a) (ReplayFast.packedGroup 0 0x98625001a140400684f7000e04a4311819d0002)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1445055 : (runProg 6 (evenMask 217) (s1445055,get4 s1445055 0) p1445055).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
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
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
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
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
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
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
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
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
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
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h58 h60 h81 h84 h91 h92 h120
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u81 := posOk (f:=f) (i:=81) ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mpr h81)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u81 (R u65 Z22 65) 81)
  have u67 := (R u81 (R u65 Z26 65) 81)
  have u73 := (R u81 (R u65 Z31 65) 81)
  have u97 := (R u81 (R u65 Z33 65) 81)
  have u7 := Z300
  have u71 := Z301
  have u17 := (R u81 Z811 81)
  have u83 := (R u91 (R u84 (R u81 Z945 81) 84) 91)
  have u20 := (R u84 Z970 84)
  have u27 := (R u91 Z1341 91)
  have u28 := (R u92 Z1394 92)
  have u90 := (R u92 (R u91 (R u84 Z1422 84) 91) 92)
  have u96 := (R u92 (R u91 (R u84 Z1425 84) 91) 92)
  have u76 := (R u92 (R u91 (R u84 Z1428 84) 91) 92)
  have u124 := (R u92 (R u91 (R u84 Z1429 84) 91) 92)
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3933 u60 60) u124 124)
  have u12 := (R (R (R Z3957 u60 60) u76 76) u124 124)
  have u26 := (R (R (R Z4031 u60 60) u90 90) u124 124)
  have u32 := (R (R (R Z4076 u60 60) u96 96) u124 124)
  have u33 := (R (R Z4097 u60 60) u124 124)
  have u39 := (R (R Z4126 u60 60) u124 124)
  have u103 := (R (R Z4127 u60 60) u124 124)
  have u89 := (R u121 (R u91 (R u81 Z1276 81) 91) 121)
  have good : Claims4 f s1445055 := ⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z1760 u66 66) u97 97),(R u120 Z2781 120),Z3881⟩,⟨(R u12 Z550 12),(R Z2086 u33 33),(R u121 Z3037 121),(R u12 Z550 12)⟩,⟨(R u26 Z881 26),Z2340,(R u120 Z3292 120),(R u26 Z881 26)⟩,⟨Z1472,Z2486,Z3615,Z1472⟩⟩,⟨⟨Z264,Z1837,Z2817,(R (R Z4159 u60 60) u124 124)⟩,⟨Z652,Z2170,(R u121 Z3137 121),Z652⟩,⟨Z1051,Z2361,Z3351,Z1051⟩,⟨(R u32 Z1515 32),(R Z2565 u58 58),Z3701,(R u32 Z1515 32)⟩⟩,⟨⟨(R u7 Z337 7),(R u37 Z1906 37),(R u120 Z2911 120),(R u7 Z337 7)⟩,⟨(R u7 Z722 7),(R u12 Z2230 12),Z3204,(R u7 Z722 7)⟩,⟨Z1128,Z2383,Z3434,Z1128⟩,⟨(R u32 Z1562 32),(R Z2645 u83 83),Z3756,(R u32 Z1562 32)⟩⟩,⟨⟨(R u26 Z446 26),Z2029,(R u121 Z2935 121),(R u26 Z446 26)⟩,⟨(R u32 (R u12 Z770 12) 32),(R u37 Z2285 37),Z3237,(R u32 (R u12 Z770 12) 32)⟩,⟨(R u120 (R u84 Z1221 84) 120),Z2420,Z3547,(R u120 (R u84 Z1221 84) 120)⟩,⟨(R u32 (R Z1628 u28 28) 32),(R u37 Z2710 37),Z3824,(R u32 (R Z1628 u28 28) 32)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1773,Z2788,Z3886⟩,⟨(R (R u12 Z572 12) u28 28),Z2117,Z3105,(R (R u12 Z572 12) u28 28)⟩,⟨(R u84 (R u81 Z891 81) 84),Z2344,Z3317,(R u84 (R u81 Z891 81) 84)⟩,⟨(R Z1496 u89 89),(R u57 Z2493 57),Z3620,(R Z1496 u89 89)⟩⟩,⟨⟨Z289,Z1852,(R u120 Z2834 120),Z289⟩,⟨Z681,Z2194,(R u121 Z3144 121),Z681⟩,⟨Z1076,Z2367,Z3382,Z1076⟩,⟨Z1534,Z2589,Z3712,Z1534⟩⟩,⟨⟨Z360,(R u37 Z1915 37),(R u57 Z2922 57),Z360⟩,⟨(R u71 Z736 71),(R u12 Z2238 12),Z3208,(R u71 Z736 71)⟩,⟨(R u7 Z1137 7),Z2392,Z3445,(R u7 Z1137 7)⟩,⟨(R u91 Z1590 91),Z2676,Z3761,(R u91 Z1590 91)⟩⟩,⟨⟨(R u26 (R u12 Z454 12) 26),(R u120 Z2051 120),(R u121 Z2940 121),(R u26 (R u12 Z454 12) 26)⟩,⟨(R u32 (R u12 Z775 12) 32),(R u101 Z2310 101),Z3257,(R u32 (R u12 Z775 12) 32)⟩,⟨(R u57 (R u26 Z1245 26) 57),(R Z2432 u103 103),Z3564,(R u57 (R u26 Z1245 26) 57)⟩,⟨Z1726,(R u101 Z2742 101),Z3854,Z1726⟩⟩⟩,⟨⟨⟨Z141,(R (R (R Z1814 u67 67) u97 97) u103 103),(R u120 Z2793 120),(R (R Z4014 u60 60) u124 124)⟩,⟨Z609,(R Z2142 u58 58),(R u57 Z3112 57),Z609⟩,⟨(R u92 (R u84 Z1016 84) 92),Z2348,Z3322,(R u92 (R u84 Z1016 84) 92)⟩,⟨(R u32 (R u26 Z1501 26) 32),(R u121 (R u81 Z2523 81) 121),Z3654,(R u32 (R u26 Z1501 26) 32)⟩⟩,⟨⟨(R u7 Z304 7),Z1867,(R Z2858 u103 103),(R u7 Z304 7)⟩,⟨Z698,Z2219,Z3161,Z698⟩,⟨Z1092,Z2371,Z3388,Z1092⟩,⟨(R (R Z1547 u90 90) u96 96),Z2593,Z3718,(R (R Z1547 u90 90) u96 96)⟩⟩,⟨⟨(R u71 Z368 71),(R u101 Z1936 101),(R u57 Z2926 57),(R u71 Z368 71)⟩,⟨(R u71 Z745 71),Z2254,Z3221,(R u71 Z745 71)⟩,⟨(R u71 Z1163 71),(R Z2406 u39 39),Z3454,(R u71 Z1163 71)⟩,⟨Z1595,(R u84 Z2683 84),Z3775,Z1595⟩⟩,⟨⟨(R u26 Z460 26),(R u120 Z2056 120),(R u121 Z2978 121),(R u26 Z460 26)⟩,⟨Z799,Z2325,Z3261,Z799⟩,⟨(R (R (R u26 Z1312 26) u28 28) u58 58),Z2459,Z3570,(R (R (R u26 Z1312 26) u28 28) u58 58)⟩,⟨Z1732,Z2760,Z3873,Z1732⟩⟩⟩,⟨⟨⟨(R u84 Z186 84),Z1825,Z2797,Z4138⟩,⟨Z629,Z2166,(R u57 Z3123 57),Z629⟩,⟨Z1032,Z2354,Z3328,Z1032⟩,⟨(R u32 (R u26 Z1511 26) 32),Z2541,Z3666,(R u32 (R u26 Z1511 26) 32)⟩⟩,⟨⟨(R u71 Z330 71),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),(R u120 Z2907 120),(R u71 Z330 71)⟩,⟨(R u7 Z713 7),Z2223,(R Z3184 u58 58),(R u7 Z713 7)⟩,⟨Z1119,Z2375,Z3425,Z1119⟩,⟨Z1553,Z2641,Z3742,Z1553⟩⟩,⟨⟨(R u1 Z402 1),(R u101 Z1941 101),(R u121 Z2930 121),(R u1 Z402 1)⟩,⟨Z758,(R (R Z2275 u76 76) u124 124),Z3233,Z758⟩,⟨(R u32 Z1196 32),Z2412,Z3524,(R u32 Z1196 32)⟩,⟨(R u32 Z1610 32),(R u120 (R u84 Z2692 84) 120),Z3789,(R u32 Z1610 32)⟩⟩,⟨⟨(R u12 Z500 12),(R u57 Z2070 57),(R u57 Z3010 57),(R u12 Z500 12)⟩,⟨(R u81 (R u65 Z843 65) 81),Z2333,Z3267,(R u81 (R u65 Z843 65) 81)⟩,⟨(R u91 (R (R Z1393 u83 83) u89 89) 91),Z2482,Z3610,(R u91 (R (R Z1393 u83 83) u89 89) 91)⟩,⟨Z1749,Z2772,Z3877,Z1749⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u3 3) u5 5) u17 17) u33 33),(R (R Z1761 u66 66) u97 97),(R u120 Z2783 120),Z3882⟩,⟨(R (R u12 Z567 12) u28 28),(R u121 Z2093 121),(R u121 (R u91 Z3038 91) 121),(R (R u12 Z567 12) u28 28)⟩,⟨(R u26 Z882 26),Z2341,Z3293,(R u26 Z882 26)⟩,⟨Z1476,Z2487,Z3616,Z1476⟩⟩,⟨⟨(R Z270 u5 5),Z1840,Z2824,(R (R Z4165 u60 60) u124 124)⟩,⟨Z673,Z2183,(R u121 Z3138 121),Z673⟩,⟨(R u81 Z1054 81),Z2362,Z3352,(R u81 Z1054 81)⟩,⟨(R u32 Z1516 32),(R Z2566 u58 58),Z3703,(R u32 Z1516 32)⟩⟩,⟨⟨(R u7 Z340 7),(R u37 Z1907 37),(R u57 Z2919 57),(R u7 Z340 7)⟩,⟨(R u7 Z723 7),(R u12 Z2232 12),Z3205,(R u7 Z723 7)⟩,⟨Z1129,Z2385,Z3437,Z1129⟩,⟨(R u32 Z1563 32),Z2647,Z3757,(R u32 Z1563 32)⟩⟩,⟨⟨(R u26 Z450 26),(R (R Z2034 u39 39) u56 56),(R u121 Z2936 121),(R u26 Z450 26)⟩,⟨(R u12 Z771 12),(R u37 Z2291 37),Z3245,(R u12 Z771 12)⟩,⟨(R u120 Z1224 120),Z2424,Z3550,(R u120 Z1224 120)⟩,⟨(R u32 (R Z1629 u28 28) 32),(R u37 Z2716 37),Z3830,(R u32 (R Z1629 u28 28) 32)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z1788 u3 3) u33 33) u39 39),(R u120 Z2790 120),Z3961⟩,⟨Z599,(R Z2138 u58 58),(R u57 Z3106 57),Z599⟩,⟨(R u84 (R u81 Z894 81) 84),Z2345,Z3318,(R u84 (R u81 Z894 81) 84)⟩,⟨(R Z1498 u89 89),(R u57 Z2499 57),Z3632,(R Z1498 u89 89)⟩⟩,⟨⟨Z293,Z1853,(R u120 Z2837 120),Z293⟩,⟨Z686,Z2195,(R u121 Z3149 121),Z686⟩,⟨Z1080,Z2368,Z3384,Z1080⟩,⟨Z1535,Z2590,Z3713,Z1535⟩⟩,⟨⟨(R u71 Z361 71),(R u101 Z1932 101),(R u57 Z2923 57),(R u71 Z361 71)⟩,⟨(R u71 Z739 71),(R u12 Z2241 12),Z3209,(R u71 Z739 71)⟩,⟨(R u7 Z1139 7),Z2394,Z3446,(R u7 Z1139 7)⟩,⟨(R u91 Z1591 91),(R u84 Z2677 84),Z3762,(R u91 Z1591 91)⟩⟩,⟨⟨(R u26 (R u12 Z456 12) 26),(R u120 Z2053 120),(R u121 Z2942 121),(R u26 (R u12 Z456 12) 26)⟩,⟨(R u32 (R u12 Z777 12) 32),(R u101 Z2311 101),Z3258,(R u32 (R u12 Z777 12) 32)⟩,⟨(R (R u26 Z1309 26) u28 28),Z2435,Z3566,(R (R u26 Z1309 26) u28 28)⟩,⟨Z1727,Z2748,Z3861,Z1727⟩⟩⟩,⟨⟨⟨(R u12 Z156 12),(R (R (R Z1817 u67 67) u97 97) u103 103),(R u120 Z2794 120),(R (R Z4062 u60 60) u124 124)⟩,⟨(R Z621 u5 5),(R Z2143 u58 58),(R u57 Z3116 57),(R Z621 u5 5)⟩,⟨(R u84 (R Z1019 u83 83) 84),Z2349,Z3323,(R u84 (R Z1019 u83 83) 84)⟩,⟨(R u32 Z1503 32),(R u121 Z2525 121),Z3661,(R u32 Z1503 32)⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z1869,(R u120 Z2886 120),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,⟨Z700,Z2220,(R Z3180 u58 58),Z700⟩,⟨Z1098,Z2372,Z3390,Z1098⟩,⟨(R (R Z1548 u90 90) u96 96),Z2594,Z3722,(R (R Z1548 u90 90) u96 96)⟩⟩,⟨⟨Z386,(R u101 Z1937 101),(R u57 Z2927 57),Z386⟩,⟨(R u71 Z746 71),Z2260,Z3230,(R u71 Z746 71)⟩,⟨(R Z1177 u83 83),(R Z2408 u39 39),Z3456,(R Z1177 u83 83)⟩,⟨(R u91 Z1597 91),(R u120 Z2685 120),Z3778,(R u91 Z1597 91)⟩⟩,⟨⟨(R (R (R (R Z487 u66 66) u73 73) u76 76) u90 90),(R u120 Z2057 120),(R u121 Z2980 121),(R (R (R (R Z487 u66 66) u73 73) u76 76) u90 90)⟩,⟨(R (R Z805 u76 76) u96 96),Z2329,Z3262,(R (R Z805 u76 76) u96 96)⟩,⟨(R (R u26 Z1313 26) u58 58),Z2460,Z3589,(R (R u26 Z1313 26) u58 58)⟩,⟨(R Z1734 u33 33),Z2762,Z3874,(R Z1734 u33 33)⟩⟩⟩,⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u76 76),Z1828,Z2798,(R (R Z4144 u60 60) u124 124)⟩,⟨Z635,Z2167,(R u57 Z3124 57),Z635⟩,⟨Z1038,Z2356,Z3333,Z1038⟩,⟨(R u32 (R u26 Z1512 26) 32),Z2547,Z3670,(R u32 (R u26 Z1512 26) 32)⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R u101 Z1891 101),(R u120 Z2908 120),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,⟨(R u7 Z716 7),Z2224,Z3186,(R u7 Z716 7)⟩,⟨Z1124,Z2377,Z3427,Z1124⟩,⟨(R u32 Z1555 32),(R Z2642 u83 83),Z3746,(R u32 Z1555 32)⟩⟩,⟨⟨Z440,Z1957,(R u121 Z2931 121),Z440⟩,⟨(R u12 Z759 12),Z2276,Z3234,(R u12 Z759 12)⟩,⟨(R (R Z1205 u20 20) u56 56),Z2414,Z3525,(R (R Z1205 u20 20) u56 56)⟩,⟨(R u32 Z1616 32),Z2700,Z3810,(R u32 Z1616 32)⟩⟩,⟨⟨(R (R Z519 u3 3) u27 27),(R u57 Z2074 57),(R u57 Z3011 57),(R (R Z519 u3 3) u27 27)⟩,⟨(R u81 (R u65 Z856 65) 81),Z2335,(R u32 Z3268 32),(R u81 (R u65 Z856 65) 81)⟩,⟨Z1447,Z2483,Z3612,Z1447⟩,⟨Z1750,Z2773,Z3878,Z1750⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z1763 u66 66) u97 97),Z2784,Z3884⟩,⟨(R (R u12 Z569 12) u28 28),(R u121 Z2096 121),(R u121 (R u91 Z3040 91) 121),(R (R u12 Z569 12) u28 28)⟩,⟨(R u26 Z884 26),Z2342,(R u120 Z3298 120),(R u26 Z884 26)⟩,⟨(R Z1494 u89 89),Z2488,Z3618,(R Z1494 u89 89)⟩⟩,⟨⟨Z287,Z1848,(R (R Z2829 u39 39) u56 56),(R (R Z4166 u60 60) u124 124)⟩,⟨Z675,Z2191,(R u121 Z3142 121),Z675⟩,⟨Z1058,Z2365,Z3359,Z1058⟩,⟨(R u26 Z1518 26),(R Z2567 u58 58),Z3708,(R u26 Z1518 26)⟩⟩,⟨⟨(R u7 Z342 7),(R u37 Z1910 37),(R u57 Z2920 57),(R u7 Z342 7)⟩,⟨(R u7 Z725 7),Z2234,Z3206,(R u7 Z725 7)⟩,⟨(R u7 Z1132 7),Z2388,Z3439,(R u7 Z1132 7)⟩,⟨Z1569,Z2650,Z3759,Z1569⟩⟩,⟨⟨(R u26 (R u12 Z452 12) 26),Z2048,(R u121 Z2937 121),(R u26 (R u12 Z452 12) 26)⟩,⟨Z773,Z2299,Z3251,Z773⟩,⟨(R u120 (R u84 Z1227 84) 120),Z2427,Z3551,(R u120 (R u84 Z1227 84) 120)⟩,⟨(R u32 (R Z1632 u28 28) 32),(R u101 Z2729 101),Z3833,(R u32 (R Z1632 u28 28) 32)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z1799,(R u120 Z2791 120),(R (R Z3977 u60 60) u124 124)⟩,⟨Z602,(R Z2140 u58 58),(R u57 Z3110 57),Z602⟩,⟨(R u84 Z903 84),Z2346,Z3319,(R u84 Z903 84)⟩,⟨(R Z1499 u89 89),(R u121 Z2516 121),Z3635,(R Z1499 u89 89)⟩⟩,⟨⟨(R (R Z295 u66 66) u69 69),Z1858,(R u120 Z2839 120),(R (R Z295 u66 66) u69 69)⟩,⟨Z690,Z2217,(R u121 Z3150 121),Z690⟩,⟨Z1083,Z2369,Z3385,Z1083⟩,⟨Z1536,Z2591,Z3715,Z1536⟩⟩,⟨⟨(R u71 Z362 71),(R u101 Z1933 101),(R u57 Z2924 57),(R u71 Z362 71)⟩,⟨(R u71 Z740 71),Z2250,Z3210,(R u71 Z740 71)⟩,⟨(R u7 Z1143 7),Z2401,Z3449,(R u7 Z1143 7)⟩,⟨(R u91 Z1592 91),(R u120 Z2679 120),Z3763,(R u91 Z1592 91)⟩⟩,⟨⟨(R u26 Z457 26),(R u120 Z2054 120),(R u121 (R Z2945 u89 89) 121),(R u26 Z457 26)⟩,⟨(R u32 Z778 32),(R u101 Z2316 101),Z3259,(R u32 Z778 32)⟩,⟨(R (R (R u26 Z1310 26) u28 28) u58 58),Z2457,Z3568,(R (R (R u26 Z1310 26) u28 28) u58 58)⟩,⟨Z1728,Z2753,Z3866,Z1728⟩⟩⟩,⟨⟨⟨(R u12 Z159 12),Z1818,(R u120 Z2795 120),(R (R Z4111 u60 60) u124 124)⟩,⟨(R Z625 u5 5),Z2164,(R u57 Z3117 57),(R Z625 u5 5)⟩,⟨Z1023,Z2351,Z3324,Z1023⟩,⟨(R u32 Z1504 32),(R u121 (R u81 Z2529 81) 121),Z3663,(R u32 Z1504 32)⟩⟩,⟨⟨(R u71 Z320 71),Z1870,(R u120 Z2888 120),(R u71 Z320 71)⟩,⟨Z702,Z2221,(R Z3181 u58 58),Z702⟩,⟨Z1102,Z2373,Z3395,Z1102⟩,⟨(R (R Z1549 u90 90) u96 96),Z2615,Z3724,(R (R Z1549 u90 90) u96 96)⟩⟩,⟨⟨(R u1 Z392 1),(R u101 Z1939 101),(R u57 Z2928 57),(R u1 Z392 1)⟩,⟨(R u71 Z748 71),(R (R Z2273 u76 76) u124 124),Z3231,(R u71 Z748 71)⟩,⟨Z1182,Z2409,Z3458,Z1182⟩,⟨(R u91 Z1598 91),(R u120 (R u84 Z2686 84) 120),Z3780,(R u91 Z1598 91)⟩⟩,⟨⟨Z493,Z2064,(R (R Z2998 u90 90) u124 124),Z493⟩,⟨(R (R Z807 u76 76) u96 96),Z2330,Z3263,(R (R Z807 u76 76) u96 96)⟩,⟨(R (R (R u26 Z1314 26) u28 28) u58 58),Z2461,Z3591,(R (R (R u26 Z1314 26) u28 28) u58 58)⟩,⟨(R Z1735 u33 33),Z2770,Z3875,(R Z1735 u33 33)⟩⟩⟩,⟨⟨⟨Z247,Z1831,Z2799,(R (R Z4150 u60 60) u124 124)⟩,⟨(R (R Z646 u69 69) u73 73),Z2168,(R u121 Z3132 121),(R (R Z646 u69 69) u73 73)⟩,⟨(R (R Z1046 u5 5) u17 17),Z2358,Z3337,(R (R Z1046 u5 5) u17 17)⟩,⟨(R u32 (R u26 Z1513 26) 32),(R Z2562 u58 58),Z3689,(R u32 (R u26 Z1513 26) 32)⟩⟩,⟨⟨Z334,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),(R u120 Z2909 120),Z334⟩,⟨(R u7 Z719 7),Z2225,Z3200,(R u7 Z719 7)⟩,⟨Z1126,Z2379,Z3432,Z1126⟩,⟨(R u32 Z1556 32),(R Z2643 u83 83),Z3753,(R u32 Z1556 32)⟩⟩,⟨⟨(R u26 (R u12 Z443 12) 26),Z2011,(R u121 Z2932 121),(R u26 (R u12 Z443 12) 26)⟩,⟨(R u32 (R u12 Z764 12) 32),(R u37 Z2278 37),Z3235,(R u32 (R u12 Z764 12) 32)⟩,⟨(R u84 Z1209 84),Z2415,Z3531,(R u84 Z1209 84)⟩,⟨(R u32 Z1626 32),(R u37 Z2703 37),Z3820,(R u32 Z1626 32)⟩⟩,⟨⟨(R u91 Z538 91),(R u57 Z2076 57),(R u57 Z3013 57),(R u91 Z538 91)⟩,⟨(R (R (R u81 Z859 81) u83 83) u89 89),Z2336,(R u32 Z3274 32),(R (R (R u81 Z859 81) u83 83) u89 89)⟩,⟨Z1469,Z2484,Z3613,Z1469⟩,⟨Z1752,(R Z2776 u56 56),Z3879,Z1752⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z1765,Z2786,Z3885⟩,⟨(R (R u12 Z571 12) u28 28),(R u121 Z2102 121),(R u121 (R u91 Z3041 91) 121),(R (R u12 Z571 12) u28 28)⟩,⟨(R (R Z887 u17 17) u20 20),Z2343,(R u120 Z3304 120),(R (R Z887 u17 17) u20 20)⟩,⟨(R Z1495 u89 89),(R u57 Z2490 57),Z3619,(R Z1495 u89 89)⟩⟩,⟨⟨Z288,Z1849,(R u120 Z2833 120),Z288⟩,⟨Z678,Z2193,(R u121 Z3143 121),Z678⟩,⟨(R u81 Z1067 81),Z2366,Z3375,(R u81 Z1067 81)⟩,⟨(R u26 Z1519 26),Z2588,Z3710,(R u26 Z1519 26)⟩⟩,⟨⟨(R u7 Z344 7),(R u37 Z1913 37),(R u57 Z2921 57),(R u7 Z344 7)⟩,⟨(R u71 Z733 71),(R u12 Z2236 12),Z3207,(R u71 Z733 71)⟩,⟨(R u7 Z1135 7),Z2389,Z3443,(R u7 Z1135 7)⟩,⟨(R Z1579 u27 27),(R u120 Z2674 120),Z3760,(R Z1579 u27 27)⟩⟩,⟨⟨(R u12 Z453 12),(R u120 Z2049 120),(R u121 Z2939 121),(R u12 Z453 12)⟩,⟨(R u32 Z774 32),(R u101 Z2304 101),Z3252,(R u32 Z774 32)⟩,⟨(R u57 (R u26 Z1242 26) 57),(R Z2430 u103 103),Z3563,(R u57 (R u26 Z1242 26) 57)⟩,⟨Z1712,(R u101 Z2738 101),Z3835,Z1712⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R Z1813 u67 67) u97 97) u103 103),(R u120 Z2792 120),Z3978⟩,⟨Z605,(R Z2141 u58 58),(R u57 Z3111 57),Z605⟩,⟨(R u84 Z1008 84),Z2347,Z3321,(R u84 Z1008 84)⟩,⟨Z1500,(R u121 Z2519 121),Z3642,Z1500⟩⟩,⟨⟨(R (R Z298 u66 66) u69 69),Z1866,(R u120 Z2841 120),(R (R Z298 u66 66) u69 69)⟩,⟨Z694,Z2218,Z3158,Z694⟩,⟨Z1089,Z2370,Z3386,Z1089⟩,⟨Z1546,Z2592,Z3716,Z1546⟩⟩,⟨⟨(R u71 Z365 71),(R u101 Z1934 101),(R u57 Z2925 57),(R u71 Z365 71)⟩,⟨(R u71 Z742 71),Z2251,Z3211,(R u71 Z742 71)⟩,⟨(R u7 Z1145 7),(R Z2404 u39 39),Z3452,(R u7 Z1145 7)⟩,⟨Z1594,(R u120 (R u84 Z2680 84) 120),Z3764,Z1594⟩⟩,⟨⟨(R u26 Z459 26),Z2055,(R u121 Z2977 121),(R u26 Z459 26)⟩,⟨Z788,(R u101 Z2317 101),Z3260,Z788⟩,⟨(R (R (R u26 Z1311 26) u28 28) u58 58),Z2458,Z3569,(R (R (R u26 Z1311 26) u28 28) u58 58)⟩,⟨Z1729,Z2758,Z3868,Z1729⟩⟩⟩,⟨⟨⟨(R (R Z164 u3 3) u20 20),Z1822,Z2796,(R (R Z4137 u60 60) u124 124)⟩,⟨Z628,Z2165,(R u57 Z3118 57),Z628⟩,⟨Z1025,Z2353,Z3325,Z1025⟩,⟨(R u26 Z1507 26),(R u121 (R u81 Z2532 81) 121),Z3665,(R u26 Z1507 26)⟩⟩,⟨⟨(R u71 Z321 71),(R u37 Z1885 37),(R u120 Z2906 120),(R u71 Z321 71)⟩,⟨(R u7 Z707 7),Z2222,(R Z3183 u58 58),(R u7 Z707 7)⟩,⟨Z1113,Z2374,Z3424,Z1113⟩,⟨(R Z1550 u96 96),Z2620,Z3733,(R Z1550 u96 96)⟩⟩,⟨⟨(R u1 Z398 1),(R u101 Z1940 101),(R (R u57 Z2929 57) u58 58),(R u1 Z398 1)⟩,⟨(R u71 Z749 71),(R (R Z2274 u76 76) u124 124),Z3232,(R u71 Z749 71)⟩,⟨(R u32 Z1184 32),Z2411,Z3488,(R u32 Z1184 32)⟩,⟨(R Z1603 u96 96),(R u84 Z2689 84),Z3784,(R Z1603 u96 96)⟩⟩,⟨⟨(R u12 Z497 12),(R u57 Z2067 57),Z2999,(R u12 Z497 12)⟩,⟨(R (R Z810 u76 76) u96 96),Z2332,Z3264,(R (R Z810 u76 76) u96 96)⟩,⟨(R u92 (R u91 Z1373 91) 92),Z2462,Z3609,(R u92 (R u91 Z1373 91) 92)⟩,⟨(R Z1737 u33 33),Z2771,Z3876,(R Z1737 u33 33)⟩⟩⟩,⟨⟨⟨Z261,Z1834,Z2806,(R (R Z4155 u60 60) u124 124)⟩,⟨(R (R Z651 u69 69) u73 73),Z2169,(R u121 Z3136 121),(R (R Z651 u69 69) u73 73)⟩,⟨(R u81 Z1050 81),Z2359,Z3339,(R u81 Z1050 81)⟩,⟨(R u32 Z1514 32),(R Z2563 u58 58),Z3690,(R u32 Z1514 32)⟩⟩,⟨⟨(R u7 Z335 7),Z1905,(R u120 Z2910 120),(R u7 Z335 7)⟩,⟨(R u7 Z720 7),(R u12 Z2227 12),Z3201,(R u7 Z720 7)⟩,⟨Z1127,Z2382,Z3433,Z1127⟩,⟨(R u32 Z1557 32),(R Z2644 u83 83),Z3754,(R u32 Z1557 32)⟩⟩,⟨⟨(R u12 Z444 12),Z2022,(R u121 Z2933 121),(R u12 Z444 12)⟩,⟨(R u32 Z768 32),(R u37 Z2281 37),Z3236,(R u32 Z768 32)⟩,⟨(R u120 (R u84 Z1215 84) 120),Z2418,Z3534,(R u120 (R u84 Z1215 84) 120)⟩,⟨(R u32 (R Z1627 u28 28) 32),(R u37 Z2706 37),Z3823,(R u32 (R Z1627 u28 28) 32)⟩⟩,⟨⟨(R (R (R Z541 u67 67) u73 73) u76 76),(R u57 Z2080 57),(R u121 Z3036 121),(R (R (R Z541 u67 67) u73 73) u76 76)⟩,⟨Z864,Z2339,(R u32 Z3280 32),Z864⟩,⟨Z1470,Z2485,Z3614,Z1470⟩,⟨Z1755,(R u120 Z2780 120),Z3880,Z1755⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1445055 ok1445055)
