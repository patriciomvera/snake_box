import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s1564056 : Store4 := (node (node (node (node (node (lf 141839281831940) (lf 8707709976289488437388) (lf 121510666272924) (lf 3285391)) (node (lf 14026940553) (lf 105015911211163) (lf 132506789159081) (lf 14026940553)) (node (lf 85837127663781805736280084) (lf 630853) (lf 1711438235333132348) (lf 85837127663781805736280084)) (node (lf 10773096719422698307588) (lf 123709085524113) (lf 3506487) (lf 10773096719422698307588))) (node (node (lf 11074183301) (lf 35737416622121) (lf 106390194929469984315408416) (lf 3219847)) (node (lf 86321931657363) (lf 106115557187741) (lf 892973) (lf 86321931657363)) (node (lf 6375858207) (lf 57729796874311) (lf 3227907) (lf 6375858207)) (node (lf 100617059377319) (lf 103367511432038939215151174) (lf 3375433) (lf 100617059377319))) (node (node (lf 92919001391241) (lf 106114751766673) (lf 1603338648525766692) (lf 1638472)) (node (lf 118209782161559) (lf 12953575599) (lf 111225898279995991999184976) (lf 118209782161559)) (node (lf 35736342700049) (lf 1925325) (lf 3162383) (lf 35736342700049)) (node (lf 89464347826477860678582280) (lf 48934106505241) (lf 3473749) (lf 89464347826477860678582280))) (node (node (lf 385041) (lf 93696104730989123407855638) (lf 1908841) (lf 385041)) (node (lf 84628054252200188107210772) (lf 35737953509409) (lf 811091) (lf 84628054252200188107210772)) (node (lf 106113677861009) (lf 14832738445) (lf 3178785) (lf 106113677861009)) (node (lf 59926672416781) (lf 14832853147) (lf 3440993) (lf 59926672416781)))) (node (node (node (lf 10872832132) (lf 4228243495) (lf 1576312652513886238) (lf 3441009)) (node (lf 7674638256168252833928) (lf 855787295844155546) (lf 109412288176133265261609002) (lf 7674638256168252833928)) (node (lf 121506572230805) (lf 13423386756) (lf 16040845503) (lf 121506572230805)) (node (lf 1368103) (lf 745555) (lf 3391803) (lf 1368103))) (node (node (lf 1122313) (lf 35737416572945) (lf 1013431976714764496) (lf 3441021)) (node (lf 1237015) (lf 1564735) (lf 130307833036972) (lf 1237015)) (node (lf 10671579287) (lf 99135754527523827993837576) (lf 3293443) (lf 10671579287)) (node (lf 127005875364007) (lf 122610110881991) (lf 3490121) (lf 127005875364007))) (node (node (lf 756688309946753156) (lf 132504104607913) (lf 108203214782563847118798918) (lf 1966192)) (node (lf 963857191877664914) (lf 12819325111) (lf 111225898279994892218925104) (lf 963857191877664914)) (node (lf 87046200935750735069642768) (lf 5436448837) (lf 3326223) (lf 87046200935750735069642768)) (node (lf 1044928033423917192) (lf 123709622509769) (lf 3408215) (lf 1044928033423917192))) (node (node (lf 11678236816) (lf 105015642742935) (lf 57731273269289) (lf 11678236816)) (node (lf 119307280507029) (lf 96718788228421268288241696) (lf 7986798679) (lf 119307280507029)) (node (lf 1335331) (lf 62127843418185) (lf 3408169) (lf 1335331)) (node (lf 97318390292645) (lf 6510321755) (lf 3539297) (lf 97318390292645)))) (node (node (node (lf 2483134469) (lf 11745452199) (lf 15101321375) (lf 3391859)) (node (lf 10403111059) (lf 35738222026781) (lf 1941613) (lf 10403111059)) (node (lf 8117414157133615939732) (lf 179226167279687) (lf 15973728446) (lf 8117414157133615939732)) (node (lf 56628003282983) (lf 5570600981) (lf 3408193) (lf 56628003282983))) (node (node (lf 40134926082057) (lf 97318524526761) (lf 1013430876934635680) (lf 3383707)) (node (lf 47830836387863) (lf 35738356211759) (lf 16175194347) (lf 47830836387863)) (node (lf 14966579351) (lf 8560262142083443769540) (lf 3449251) (lf 14966579351)) (node (lf 1384489) (lf 122060287959190) (lf 3260747) (lf 1384489))) (node (node (lf 9887797121271134789636) (lf 3691405347) (lf 131407277777063) (lf 117661166649416)) (node (lf 13745439023113) (lf 12819292319) (lf 1085497268139327664) (lf 13745439023113)) (node (lf 106113677910169) (lf 7315497029) (lf 3326231) (lf 106113677910169)) (node (lf 58827831877675) (lf 14564384921) (lf 3539287) (lf 58827831877675))) (node (node (lf 5435957257) (lf 35737953558569) (lf 62129453998121) (lf 5435957257)) (node (lf 972865490711134344) (lf 106115624304816) (lf 1900760) (lf 972865490711134344)) (node (lf 11208532131) (lf 62128917192721) (lf 3375405) (lf 11208532131)) (node (lf 130303739125925) (lf 794717) (lf 3457381) (lf 130303739125925)))) (node (node (node (lf 11074084997) (lf 16040452263) (lf 1843297) (lf 3539315)) (node (lf 1946361877) (lf 4362575917) (lf 7584194605) (lf 1946361877)) (node (lf 6375612447) (lf 14362935495) (lf 8657838145) (lf 6375612447)) (node (lf 56628540203047) (lf 1531272257321074708) (lf 3522881) (lf 56628540203047))) (node (node (lf 110510650499205) (lf 132503030849705) (lf 7181492323) (lf 1409068)) (node (lf 10256777044239291965458) (lf 106115691405487) (lf 16040911023) (lf 10256777044239291965458)) (node (lf 53328528793625) (lf 8560262142083443769480) (lf 3227913) (lf 53328528793625)) (node (lf 57727112241161) (lf 6510288983) (lf 3211601) (lf 57727112241161))) (node (node (lf 112711552868493) (lf 1499191) (lf 130857454854310) (lf 112711552868493)) (node (lf 31338296188949) (lf 70922862583869) (lf 974899) (lf 31338296188949)) (node (lf 123705863938201) (lf 15906513101) (lf 3490073) (lf 123705863938201)) (node (lf 129205167038635) (lf 1008925627905540248) (lf 3318163) (lf 129205167038635))) (node (node (lf 9731940489) (lf 1405158271937331240) (lf 15638257865) (lf 9731940489)) (node (lf 102814874558611) (lf 1613893) (lf 8658051165) (lf 102814874558611)) (node (lf 2751766563) (lf 114912724066449) (lf 3359031) (lf 2751766563)) (node (lf 6936768500368374268044) (lf 761885) (lf 3408231) (lf 6936768500368374268044))))) (node (node (node (node (lf 1204357) (lf 3288719399) (lf 1826911) (lf 3309935)) (node (lf 11879587985) (lf 855787295844155546) (lf 15638012073) (lf 11879587985)) (node (lf 85837127663781805736230924) (lf 565253) (lf 1711438235333001276) (lf 85837127663781805736230924)) (node (lf 95119098552483) (lf 132505178546321) (lf 3522871) (lf 95119098552483))) (node (node (lf 13221666949) (lf 62126769446959) (lf 123710025212121) (lf 3375485)) (node (lf 86321931657349) (lf 103916399599773) (lf 132507057873069) (lf 86321931657349)) (node (lf 10805829783) (lf 57729796874309) (lf 3252619) (lf 10805829783)) (node (lf 127005338443943) (lf 103366625961301253300994070) (lf 3408201) (lf 127005338443943))) (node (node (lf 110511187435657) (lf 132504104607917) (lf 1603340847951675428) (lf 1753174)) (node (lf 100615985488019) (lf 12953575583) (lf 111225898279995991999184944) (lf 100615985488019)) (node (lf 53328528744465) (lf 1925339) (lf 3211535) (lf 53328528744465)) (node (lf 89464347826477860678565896) (lf 6510288969) (lf 3490133) (lf 89464347826477860678565896))) (node (node (lf 148437157003280) (lf 93696104703966975552176150) (lf 7584161895) (lf 148437157003280)) (node (lf 84628054252196339615170568) (lf 70922862534705) (lf 811059) (lf 84628054252196339615170568)) (node (lf 123705863905425) (lf 8707854109071898083468) (lf 3309861) (lf 123705863905425)) (node (lf 90673421238059478307651620) (lf 14967070875) (lf 3473761) (lf 90673421238059478307651620)))) (node (node (node (lf 1089541) (lf 7449600047) (lf 1576312102422495262) (lf 3457393)) (node (lf 1543675923) (lf 103366643761306) (lf 16040960235) (lf 1543675923)) (node (lf 121506572181645) (lf 13691822212) (lf 1949918) (lf 121506572181645)) (node (lf 30239321546787) (lf 679955) (lf 3277119) (lf 30239321546787))) (node (node (lf 40133852209157) (lf 62126769446953) (lf 1013431976714764448) (lf 3473789)) (node (lf 30238247673875) (lf 35738356244535) (lf 1957999) (lf 30238247673875)) (node (lf 12819095707) (lf 99135754527527676485877768) (lf 3326211) (lf 12819095707)) (node (lf 1035923583082487970) (lf 122610110881943) (lf 3162443) (lf 1035923583082487970))) (node (node (lf 900812294652502148) (lf 132503030800529) (lf 108203214782563847118798886) (lf 117659958689846)) (node (lf 963870386419851410) (lf 12819325103) (lf 1085498367919587504) (lf 963870386419851410)) (node (lf 88521357631641) (lf 6241787981) (lf 3522833) (lf 88521357631641)) (node (lf 1044931881915957384) (lf 15101272279) (lf 3424599) (lf 1044931881915957384))) (node (node (lf 1187857) (lf 12752183462) (lf 7584161865) (lf 1187857)) (node (lf 119307817394327) (lf 96718788228421268288176160) (lf 7986798647) (lf 119307817394327)) (node (lf 2617548835) (lf 62128917192781) (lf 3424553) (lf 2617548835)) (node (lf 130304007577771) (lf 6510321755) (lf 3375461) (lf 130304007577771)))) (node (node (node (lf 2483200005) (lf 12819226795) (lf 14967070935) (lf 3424627)) (node (lf 84672462880915) (lf 4362575931) (lf 7584194667) (lf 84672462880915)) (node (lf 8117414157133615939724) (lf 179227241021511) (lf 15973728446) (lf 8117414157133615939724)) (node (lf 56628540153895) (lf 6241689621) (lf 3440961) (lf 56628540153895))) (node (node (lf 9740205152083120300036) (lf 106114751783085) (lf 843875) (lf 1245208)) (node (lf 47832447000599) (lf 35738356211743) (lf 16175194343) (lf 47832447000599)) (node (lf 14966841503) (lf 7969930299079227113608) (lf 3514795) (lf 14966841503)) (node (lf 31338833174565) (lf 118761685827734) (lf 3293515) (lf 31338833174565))) (node (node (lf 95117487743109) (lf 3691405331) (lf 128108608413863) (lf 126458199326806)) (node (lf 31337759301653) (lf 1581121) (lf 1007735) (lf 31337759301653)) (node (lf 123705863954585) (lf 5167947789) (lf 3375385) (lf 123705863954585)) (node (lf 58827831861283) (lf 15101272265) (lf 3162463) (lf 58827831861283))) (node (node (lf 5436088337) (lf 35737953558553) (lf 16175145191) (lf 5436088337)) (node (lf 972865490711117960) (lf 106115624304800) (lf 1007723) (lf 972865490711117960)) (node (lf 11476983971) (lf 12396644407632368042000) (lf 3391789) (lf 11476983971)) (node (lf 130303739125901) (lf 6510321693) (lf 3506533) (lf 130303739125901)))) (node (node (node (lf 13221568645) (lf 16040583343) (lf 106390194929471084095537232) (lf 3252619)) (node (lf 1677893637) (lf 4362575901) (lf 7584194637) (lf 1677893637)) (node (lf 4228112411) (lf 15436677319) (lf 70926084087873) (lf 4228112411)) (node (lf 10847144912193109418018) (lf 1531274456344330260) (lf 3547567) (lf 10847144912193109418018))) (node (node (lf 92919001325701) (lf 132504104607919) (lf 6913024035) (lf 1490998)) (node (lf 100615582834835) (lf 106115691405471) (lf 1080995317913796782) (lf 100615582834835)) (node (lf 35736342732825) (lf 8560262142083443753096) (lf 3178765) (lf 35736342732825)) (node (lf 31338833158153) (lf 5973401673) (lf 3375445) (lf 31338833158153))) (node (node (lf 95118293049477) (lf 31339772698647) (lf 1071984270166769830) (lf 95118293049477)) (node (lf 31337759285257) (lf 35738356162593) (lf 1007715) (lf 31337759285257)) (node (lf 106113677893777) (lf 15906480325) (lf 3522841) (lf 106113677893777)) (node (lf 1053937981860438178) (lf 6376104027) (lf 3342687) (lf 1053937981860438178))) (node (node (lf 14026940557) (lf 94905178124558541550665770) (lf 15638257833) (lf 14026940557)) (node (lf 120409073885339) (lf 5167980613) (lf 8255283261) (lf 120409073885339)) (node (lf 3020202019) (lf 123709085556881) (lf 3408183) (lf 3020202019)) (node (lf 8707655931444491223180) (lf 123709890977949) (lf 3457383) (lf 8707655931444491223180))))) (node (node (node (node (lf 1335429) (lf 4228259887) (lf 53332690034775) (lf 3375473)) (node (lf 14027071633) (lf 104466222637226) (lf 1080992019110232232) (lf 14027071633)) (node (lf 88521223397525) (lf 112713432342661) (lf 1711434935858593852) (lf 88521223397525)) (node (lf 95119098552453) (lf 132506252353681) (lf 3227961) (lf 95119098552453))) (node (node (lf 13221798021) (lf 35737416605737) (lf 123710025179345) (lf 3391869)) (node (lf 83572884127876) (lf 106115557073053) (lf 132507057627309) (lf 83572884127876)) (node (lf 12819112095) (lf 57729259970569) (lf 3260675) (lf 12819112095)) (node (lf 127005875314855) (lf 103367511432038939215151126) (lf 3424585) (lf 127005875314855))) (node (node (lf 110512261177481) (lf 132503030833297) (lf 1892455) (lf 1835104)) (node (lf 118209782145171) (lf 105015911309487) (lf 111225898279995991998988336) (lf 118209782145171)) (node (lf 53330676293657) (lf 15705260236) (lf 3244303) (lf 53330676293657)) (node (lf 792726454291169416) (lf 6510288921) (lf 3539285) (lf 792726454291169416))) (node (node (lf 1302673) (lf 93696104730989123407757334) (lf 7047274569) (lf 1302673)) (node (lf 84628054252200188107210760) (lf 96716463925156082222497824) (lf 679987) (lf 84628054252200188107210760)) (node (lf 123708011454617) (lf 1712209) (lf 3227943) (lf 123708011454617)) (node (lf 90673421238059478307651596) (lf 122060556427418) (lf 3490145) (lf 90673421238059478307651596)))) (node (node (node (lf 872488965) (lf 12819243183) (lf 15101321435) (lf 3482023)) (node (lf 10134659219) (lf 104466155389082) (lf 16040943787) (lf 10134659219)) (node (lf 6936696433977169445004) (lf 1630279) (lf 1949886) (lf 6936696433977169445004)) (node (lf 56627600613411) (lf 6107619411) (lf 3350935) (lf 56627600613411))) (node (node (lf 40134925950981) (lf 62126769446929) (lf 1013431976714698912) (lf 3506557)) (node (lf 47830433718291) (lf 35738356244527) (lf 62129856929895) (lf 47830433718291)) (node (lf 14966579355) (lf 99135754527527676485861384) (lf 3350935) (lf 14966579355)) (node (lf 1035927981531660455) (lf 119311441649815) (lf 3195211) (lf 1035927981531660455))) (node (node (lf 9887797112474236461060) (lf 132504104607889) (lf 108203214755541699262988326) (lf 126456051843126)) (node (lf 1253401) (lf 12819325087) (lf 1085498367919390896) (lf 1253401)) (node (lf 106113677910173) (lf 5436448781) (lf 3326229) (lf 106113677910173)) (node (lf 1044931881915941000) (lf 14564384969) (lf 3473751) (lf 1044931881915941000))) (node (node (lf 3288473613) (lf 12752183446) (lf 7584161833) (lf 3288473613)) (node (lf 720660063086346376) (lf 96718788228421268019740704) (lf 7986667575) (lf 720660063086346376)) (node (lf 6644097059) (lf 62128917192777) (lf 3506473) (lf 6644097059)) (node (lf 103915460059301) (lf 761947) (lf 3391845) (lf 103915460059301)))) (node (node (node (lf 4630683653) (lf 16040452267) (lf 14967038111) (lf 3473779)) (node (lf 1220629) (lf 4094124077) (lf 893035) (lf 1220629)) (node (lf 8117414157133615890572) (lf 179227241136199) (lf 8657969249) (lf 8117414157133615890572)) (node (lf 56628003266595) (lf 1531274456747098180) (lf 3473729) (lf 56628003266595))) (node (node (lf 84122371432581) (lf 132503030849709) (lf 876643) (lf 1277980)) (node (lf 47832446984211) (lf 11732412989545260630046) (lf 16175194287) (lf 47832446984211)) (node (lf 1318945) (lf 8560226109437932765320) (lf 3547567) (lf 1318945)) (node (lf 22542605918217) (lf 122060220711062) (lf 3342667) (lf 22542605918217))) (node (node (lf 95118293082253) (lf 3959840803) (lf 131407143297191) (lf 95118293082253)) (node (lf 31338296188951) (lf 35738356260913) (lf 974947) (lf 31338296188951)) (node (lf 123708011454623) (lf 7315496973) (lf 3408153) (lf 123708011454623)) (node (lf 102816082665643) (lf 15101272217) (lf 3211615) (lf 102816082665643))) (node (node (lf 5436219409) (lf 31339772715033) (lf 132506789404873) (lf 5436219409)) (node (lf 10404368998033204142098) (lf 106115624206496) (lf 1007707) (lf 10404368998033204142098)) (node (lf 93469629776035) (lf 12396716473473078755344) (lf 3522861) (lf 93469629776035)) (node (lf 130304007577765) (lf 6510321693) (lf 3539301) (lf 130304007577765)))) (node (node (node (lf 10000375941) (lf 1450033) (lf 106390194929471084095537184) (lf 3449251)) (node (lf 1946329093) (lf 4094009373) (lf 7584194605) (lf 1946329093)) (node (lf 6375596059) (lf 15436792007) (lf 3187075) (lf 6375596059)) (node (lf 100616656707747) (lf 1531274456746983444) (lf 3211591) (lf 100616656707747))) (node (node (lf 110511187370117) (lf 97318390276241) (lf 1603340847951921220) (lf 1523770)) (node (lf 118207768879251) (lf 12953575611) (lf 1974385) (lf 118207768879251)) (node (lf 53328528777241) (lf 181426532859980) (lf 3195149) (lf 53328528777241)) (node (lf 89464347826477860678582308) (lf 5973401625) (lf 3391829) (lf 89464347826477860678582308))) (node (node (lf 112711552966797) (lf 93694038668630720082395158) (lf 127558852591782) (lf 112711552966797)) (node (lf 48930482233353) (lf 70922862583841) (lf 1007699) (lf 48930482233353)) (node (lf 123705863938193) (lf 13758931085) (lf 3195163) (lf 123705863938193)) (node (lf 1053944579064422562) (lf 6376087579) (lf 3375457) (lf 1053944579064422562))) (node (node (lf 10805715081) (lf 94905178124558541550665754) (lf 16175145161) (lf 10805715081)) (node (lf 981871590655615122) (lf 598085) (lf 8255152189) (lf 981871590655615122)) (node (lf 3020234789) (lf 132505178579089) (lf 3424567) (lf 3020234789)) (node (lf 8707709976289488486540) (lf 123709890863261) (lf 3359083) (lf 8707709976289488486540))))) (node (node (node (node (lf 1335443) (lf 4228243499) (lf 53332690001951) (lf 3408241)) (node (lf 14027202705) (lf 104466222637210) (lf 7181459499) (lf 14027202705)) (node (lf 121506840682651) (lf 13691846853) (lf 1711438234393477180) (lf 121506840682651)) (node (lf 94569074278532) (lf 712787) (lf 3359035) (lf 94569074278532))) (node (node (lf 7231862348606289805445) (lf 62126769446957) (lf 123710025179297) (lf 3416479)) (node (lf 85771907383428) (lf 103916332482716) (lf 131957302051020) (lf 85771907383428)) (node (lf 14966595743) (lf 99135754527527676485877828) (lf 3285391) (lf 14966595743)) (node (lf 127005875298467) (lf 103367511405016791359471638) (lf 3457353) (lf 127005875298467))) (node (node (lf 110512261243017) (lf 106114751733905) (lf 61029942616103) (lf 1884262)) (node (lf 819742003801809042) (lf 105015911309471) (lf 111225898279995991730552880) (lf 819742003801809042)) (node (lf 53330676293649) (lf 1679437) (lf 3260687) (lf 53330676293649)) (node (lf 1044931881915957412) (lf 5973286937) (lf 3359063) (lf 1044931881915957412))) (node (node (lf 1433745) (lf 93696104730988573316399126) (lf 7047274537) (lf 1433745)) (node (lf 84628054252200188107194376) (lf 96718788228421268288241712) (lf 13651140118577370775602) (lf 84628054252200188107194376)) (node (lf 123708011454609) (lf 53331750395977) (lf 3375401) (lf 123708011454609)) (node (lf 90673421238059478307602444) (lf 1810525) (lf 3514795) (lf 90673421238059478307602444)))) (node (node (node (lf 2483101701) (lf 16040468655) (lf 15101321431) (lf 3359091)) (node (lf 10403094675) (lf 1548349) (lf 130857723322538) (lf 10403094675)) (node (lf 8117288054694580748428) (lf 56630687899719) (lf 1818814) (lf 8117288054694580748428)) (node (lf 30239724216359) (lf 5839151123) (lf 3375425) (lf 30239724216359))) (node (node (lf 22541666230281) (lf 91882494649641645356941328) (lf 1013431976446263456) (lf 3539325)) (node (lf 30238650343447) (lf 35738356244511) (lf 1648378493627318318) (lf 30238650343447)) (node (lf 12819095703) (lf 119310502125705) (lf 3416479) (lf 12819095703)) (node (lf 1035927981531652258) (lf 122060287959238) (lf 3244363) (lf 1035927981531652258))) (node (node (lf 9887797121270329483268) (lf 3959873587) (lf 131407277777095) (lf 123158187999296)) (node (lf 18143619768341) (lf 12819292335) (lf 1085498367650955440) (lf 18143619768341)) (node (lf 123705863954589) (lf 6241755205) (lf 3277079) (lf 123705863954589)) (node (lf 32438613270563) (lf 119311441666201) (lf 3490135) (lf 32438613270563))) (node (node (lf 3288473609) (lf 12282282134) (lf 7047028777) (lf 3288473609)) (node (lf 972861642219094152) (lf 96718788228420168508112928) (lf 1908953) (lf 972861642219094152)) (node (lf 6644129827) (lf 62127843385361) (lf 3522857) (lf 6644129827)) (node (lf 95119232770189) (lf 6510321741) (lf 3424613) (lf 95119232770189)))) (node (node (node (lf 10000343173) (lf 12819226791) (lf 1008928926708973726) (lf 3506547)) (node (lf 1677893651) (lf 4094124061) (lf 925805) (lf 1677893651)) (node (lf 4228128799) (lf 127008023060679) (lf 8657969217) (lf 4228128799)) (node (lf 56628540137507) (lf 1531274456747098132) (lf 3506497) (lf 56628540137507))) (node (node (lf 92918464454789) (lf 106114751783081) (lf 811043) (lf 1376296)) (node (lf 10256632915856673923090) (lf 106115691405495) (lf 16040943847) (lf 10256632915856673923090)) (node (lf 35736342749209) (lf 8560262138234951729288) (lf 3178761) (lf 35736342749209)) (node (lf 26940786663433) (lf 1777753) (lf 3178833) (lf 26940786663433))) (node (node (lf 112710479126669) (lf 3959840787) (lf 130857454854342) (lf 112710479126669)) (node (lf 18143619751945) (lf 35738356260897) (lf 974931) (lf 18143619751945)) (node (lf 88521223381137) (lf 14027432133) (lf 3424537) (lf 88521223381137)) (node (lf 102815948431523) (lf 14564270233) (lf 3277151) (lf 102815948431523))) (node (node (lf 82209907429036952849055752) (lf 35737953443865) (lf 132506789404841) (lf 82209907429036952849055752)) (node (lf 102815008792731) (lf 106115489988768) (lf 1007675) (lf 102815008792731)) (node (lf 1351717) (lf 123709085556937) (lf 3244337) (lf 1351717)) (node (lf 130304812884133) (lf 761933) (lf 3359079) (lf 130304812884133)))) (node (node (node (lf 13221601413) (lf 35737416622125) (lf 106390194929471083827036192) (lf 3187075)) (node (lf 10182728842672787832836) (lf 106115557187757) (lf 893005) (lf 10182728842672787832836)) (node (lf 4228112407) (lf 1646665) (lf 3195139) (lf 4228112407)) (node (lf 127004935774371) (lf 1761367) (lf 3342663) (lf 127004935774371))) (node (node (lf 110512261111941) (lf 132503030833321) (lf 1603340847951921188) (lf 1572928)) (node (lf 100615985504407) (lf 12953575607) (lf 62129856946257) (lf 100615985504407)) (node (lf 53330676293661) (lf 1794253) (lf 3326221) (lf 53330676293661)) (node (lf 89464347826474012186542088) (lf 53332287348761) (lf 3424597) (lf 89464347826474012186542088))) (node (node (lf 918828892453707908) (lf 93696104730989123407855654) (lf 130857387475110) (lf 918828892453707908)) (node (lf 84628054144109948558278664) (lf 35738222010417) (lf 1007667) (lf 84628054144109948558278664)) (node (lf 123708011454621) (lf 15906611405) (lf 3522845) (lf 123708011454621)) (node (lf 1417261) (lf 14967087323) (lf 3408225) (lf 1417261))) (node (node (lf 11879456905) (lf 94905178124558541550600218) (lf 16175145129) (lf 11879456905)) (node (lf 1286173) (lf 4899512325) (lf 1711438235333132380) (lf 1286173)) (node (lf 2751766533) (lf 132506252353737) (lf 3473719) (lf 2751766533)) (node (lf 8707709974640019669132) (lf 123160135155916) (lf 3211631) (lf 8707709974640019669132))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe9a139c2730c65 0x195627680b3077e 0x195e23b81a50395 0x1a232cc5090999) (w 0x133a0a7c15d029e 0x6ba32dc3850496 0x19760e581cd02e2 0x16ba200c3430801)) (q (w 0x419e85210c36 0x198631385bc8cbf 0x17c22ccc5350b31 0x148c29046638c1a) (w 0x18842a145218002 0x148e00080630a3e 0x15e2332c61d0b25 0x19a62c786678c62))) (q (q (w 0x17ac335c6310bed 0x64c21f844b0cdb 0x19be275843302fa 0x1892338c3850859) (w 0x19d62c886738c4e 0x19de0a282e90a06 0x1972299c5330b85 0xb0c12480690082)) (q (w 0x5540b380688cbb 0x19ee0ad80688cf3 0x10720b9c173035d 0x14b42a4467d87ea) (w 0x167e2cf854980c6 0x14da33fc0550401 0x18c01985410c3e 0x1a0630784e68a6f)))) (q (q (q (w 0x73232ec2bf0cb9 0xfe4281468382ee 0x183c31886228d0b 0x143a307c4e70a06) (w 0x189c2aa4687857e 0x1a2e0d2845c8d13 0x10722bec61d0af9 0x160a346c3f3027e)) (q (w 0x19cc30345838a6a 0x1a4631385de8d1f 0x1a4e20e86258c4a 0xbba2f2c5e70bc9) (w 0x100c28746958cea 0x32234cc2a90d2f 0x1a6e135826f025e 0x16b234ec1310a1d))) (q (q (w 0x18c19e85430c42 0x15e431885528d3f 0x181631886048af3 0x142a350c6670acd) (w 0x18742f746a3881e 0x1a4634885bc8bdf 0x15722b9c6270ae5 0xfe4282455d8c42)) (q (w 0x1a9e1c383988d4b 0xc2a298c5310bc1 0xd5e19c833706ae 0x1a22f6c6270bd9) (w 0x14d42af46a9846e 0x83409280688abf 0x1aae2f3862c824b 0x1ab62f8860d0b81))))) (q (q (q (q (w 0x1432357c2bb00d1 0x67413746b1857e 0x1ad6306862a8d67 0x140a35bc4dd0a05) (w 0x19b422646b989ee 0x1af6168826c8d77 0x1a235fc3d709e1 0x18142fb46c18342)) (q (w 0x14541f884208bef 0x72c0b881cc8c0b 0xb0416180688d87 0xdde1bb84308d8b) (w 0x9b2363c4830d7d 0x8c403446c98592 0x1abe15c86ae8d97 0x154419e852d0b69))) (q (q (w 0x3dc16382868a5b 0x15460eb828a858f 0x1a2366c40f0a1d 0xe62367c2cb059a) (w 0xa12297c52f0b7a 0x16b419e42c5858a 0x24e07c80928b5b 0x1a2162c1d50589)) (q (w 0x7f2368c2c5058e 0x18742df46d38922 0xbaa36ac6290b7f 0xe9233ac5030cea) (w 0x16ac19e46d7870e 0x83c03445ab8a3a 0xe0c03446d98106 0x93411d80688db7)))) (q (q (q (w 0x8e611c80688dbb 0x1a236fc6670c45 0x20c03446e1817e 0x18042c546e3824e) (w 0xad603182b50a8e 0x16dc0a4803106e5 0x18c2a0851d0ac2 0x1cc0de81c30412)) (q (w 0x58412382f480e7 0x23c1f080fc8293 0x82631885c6811f 0x14760c98469037d) (w 0x6f623381930379 0xbc417b82c30cf5 0x64c12f42c3854a 0x304137456189d6))) (q (q (w 0x171e33285568b17 0x16c233dc05d0401 0x9aa293c33d0a4e 0x30413645b1833a) (w 0x1b9e1ea84308dcb 0xf1c374c03101cd 0x1ba609e86e88dd7 0x1a9a376c2fd0739)) (q (w 0xf0c37646ef85fa 0x110427083988ddb 0x1bce1f986ec8de3 0x1bd61e2814501c1) (w 0x1bde17e846b0885 0x10f237cc0c10765 0x17b42b446fb8866 0x1a2634485bc8dfb)))))) (q (q (q (q (q (w 0x11722d7c5af0679 0x108237fc189061a 0x19942b5470186da 0x1c0e0e182ed0ccb) (w 0x15aa374c0990dd1 0x694135456b8c3a 0x16dc30f85408e0b 0x15f42b0470780c6)) (q (w 0x150c031457d8b26 0x14d629a855a8a87 0x14022abc61d0aad 0x1aac2ac455b892e) (w 0x17c635a85f08ab3 0x12ac26646b589fe 0x17c421e47098892 0x90411980688e17))) (q (q (w 0x1c3e187844c8e1b 0xaec141c0f70505 0x2cc27682608577 0x1c4e34784c88e23) (w 0x1b541cb47158a02 0x1bea38cc5050e2f 0x62413746fb85fa 0xca431385a28e37)) (q (w 0x2ac29145bd8b7a 0x13741cb40ab815e 0x1c7e1e984f08e3b 0x19a4388472188fa) (w 0x1c8e1f883968cd3 0x1c9621c843b0cbd 0xf5c2418047066d 0xe64356843c8e4f)))) (q (q (q (w 0x1ca61c383bb05fa 0x1cae27a84f30cbd 0x1cb639186d50a05 0x119c0de86fd087d) (w 0x16d419e41bd8866 0x1cbe23f84f08b6b 0x172a398c3cb0761 0x115a298c41d0a62)) (q (w 0x186c29c44578966 0x172e05483a68a73 0xe361c684050741 0x60c0cf81d702e9) (w 0x60c0eb81f8833f 0x68c25c84588e67 0x1cd61c383a68347 0x1cde28184dd0729))) (q (q (w 0x170e2e186ab0a0d 0x222200c3410801 0x30407846ab8082 0xb3c16880688e73) (w 0x1aa612386a88e77 0xe9239ec40f075d 0xa8415d473f8152 0x29e01080a68577)) (q (w 0x13441af848b0689 0x2fc3604741899e 0xe5a360c26d04d6 0xe442204743870e) (w 0x137427f439189c2 0x12c425184cc8e8b 0x11d425984ce899b 0x1d1e02a810c88eb))))) (q (q (q (q (w 0xe522a3c6010a8d 0x1ac34f47498722 0x1d360ec82848e97 0x1c5c281474f8546) (w 0xd7c1b081fc8ea3 0xd8400e805e8ea7 0x17e02086ab01e6 0x1a21b0c1d70509)) (q (w 0x1a0211ac245046a 0x31413646818c62 0x1d5631485048d57 0x161a092c0830249) (w 0x64c0df45878c62 0x1d6617e83288eaf 0x23adc0370389 0x151c031451f8a3e))) (q (q (w 0xe1c05983a48a8f 0x1d7e207842a8ebb 0x112a3b0c2bf05e9 0x42404747638866) (w 0x4261088172811f 0x19ba0b9c3bd0eb9 0xf0c374421188ce 0x14ae29580008cdf)) (q (w 0x2292c5250001 0x151403140018a52 0x18e2a080628a53 0xcf203bc54b00ed) (w 0x17f4244433d8b66 0x150630884e68913 0x139a2a2c61309cd 0x185c273454b8c32)))) (q (q (q (w 0x139e30a84e68b67 0x169a244c6310911 0x18342fd45a78c1a 0x17f6306860a8bf7) (w 0x173a2d4c5e70b51 0x189c2c445cf8bce 0x150631385408b13 0x15122d2c61d0b49)) (q (w 0x166c2ba45458c3a 0x15be2cd856e8aeb 0x174a03bc59b00ed 0x187c031459b8c3e) (w 0x14f6310853c80c7 0x16b228fc6210a3d 0x186c2b245ad8c42 0x161630d85848acb))) (q (q (w 0x2292c6010a49 0x176419e40018bb2 0x14fe2c6853e867b 0x14aa2a6c58d0a99) (w 0x13b40b9452b8b1a 0x163615186d082e7 0x1ca2e9c2c10cb9 0x128c1a24073822e)) (q (w 0xf8414545d983fa 0x1abc141806887c3 0x179e21b86808507 0xa7c11982410505) (w 0xa0e01b80888467 0x9a300c2c90509 0xa320f9c1f303e2 0x3e4143460b8592))))))) (q (q (q (q (q (q (w 0x184611e86ca8c1b 0x19fa247c4b7091d 0xe1426846138546 0x88c249869e8c2b) (w 0xa8c02a81f88c2f 0x4a404880ca8c33 0xc562cf83148197 0x2aa2b5c56b0c11)) (q (w 0x1a640b940ab8316 0x173c0b9459f8e22 0x2aa30dc5810806 0xc5c19940ab831e) (w 0xcb41c984208c3b 0xc4238836d0dd6 0x1d621c9c145078a 0xdac34f461f88de))) (q (q (w 0x126624c86f68c43 0x1d7a313c38b072d 0x50c07346318796 0x10cc226465d805e) (w 0x1a662d286088cff 0x11021d4c3a90a15 0x9dc1c946cb85fa 0x17942c985a50aae)) (q (w 0xfcc1cb43938b2e 0x154a368c3c50132 0xe4c17646e98412 0xe4e13b822b028a) (w 0x10fa3acc08d0191 0x1984376475d82fa 0x17b42d1475f8aaa 0xfcc3af866e8ecb)))) (q (q (q (w 0xeb4137466f8132 0x7442d5853a8ebf 0x79e0f381e3009a 0xe5a3b3c4ab0a19) (w 0x147a1f4c38907d2 0x1a023b4c3990606 0x1dae0bc84370722 0xf6e1c483db072d)) (q (w 0x1db609b82af05d1 0xd3e1cb834f0731 0x9542f3476f8b5a 0xe722f3c5b50a56) (w 0x66a1a4c34b0692 0x504073419b82d6 0x5e421f434b805e 0x1dce154850c8ee3))) (q (q (w 0x103c3bac1730c85 0x1dde20186450c76 0x702383c70706e5 0x14a20b5c1c302d6) (w 0x2ac13047798282 0x8241d340ab84be 0x1dc621b87708ef7 0xca23bec2bf04d9)) (q (w 0x2bc072477f8062 0x50417741398272 0xe523c1c2290f03 0x5fc37847858712) (w 0x1bc62f686610606 0x1e1e2d784370a41 0x11323c4c4b10a15 0x10d421e478b89c2))))) (q (q (q (q (w 0x13dc14b86848f1b 0x34606882628f1f 0x1e4631485bf0729 0x1e4e31485bf0739) (w 0x51411586950a05 0x19da3cac4f70526 0xf14391467787e2 0x190423c86468f2f)) (q (w 0xcb42d286288f33 0x1e6e1f8836d09fe 0x125c236803105fa 0xfc43ca479d878a) (w 0x50c302479584ee 0x1d0a0a1c3c506e2 0x1e4c27f4743877a 0x1a9a3cfc3c507e2))) (q (q (w 0xa9431c46a7877a 0x173c2c047a18c6a 0xfb43c885028b03 0xf4c21847a38712) (w 0xe523d3c37f0f4b 0x11bc3d4c43d09c2 0x1a2407147ab85fa 0x12843ae47ad8732)) (q (w 0x10d418085e68ebb 0x1a041ca80970136 0x5cc3a184ed080a 0x93c10483c5070e) (w 0xfe43c9878e8bcf 0x5fc29547938132 0xe2c1c885b50ed6 0x127c24a84e509ae)))) (q (q (q (w 0x1bb43d587a3072a 0x16fc31182fd08de 0xfc428186290bde 0x18ac28043918786) (w 0x14ae3ae84a10cc6 0x130a3b5c4ab0891 0x1dcc12f47af8d1e 0x13ac0c9844b0956)) (q (w 0x1d94196477384ea 0x1e7417e84db087a 0xdb41e38031092e 0x1a5634a85068f3b) (w 0x14c61e2853102e5 0x1ec612882530a3d 0x2b605880ad0a45 0x9ac13681a90dc1))) (q (q (w 0x1b862fd857e8353 0x46c027853d0a85 0xc9a027c1010206 0x19ac2d38449097e) (w 0x1ca435385bb0b82 0x10cc1e384e9061e 0xf2c39e410185fa 0x8e612582388237)) (q (w 0x12fe388858102e5 0x11bc37686ad0885 0x1674188458185fa 0xe1c1c5844d0a3e) (w 0x864286431189ae 0x1c5c3c7473d842e 0x165238bc09907f2 0xa4c31e478f8bfa)))))) (q (q (q (q (q (w 0x1ed62a286288f67 0xa3414282a101f9 0x1ee633281c08f6f 0x3823b5c76b0a15) (w 0x1ba407047bb827a 0x1a2407046e9874a 0xe523dec13b072e 0x19842e447bf8d5a)) (q (w 0xe1c1cb83a10f83 0x56c12382f68f87 0xca40da844c8f8b 0x17b42d385fb0882) (w 0x1bd20dac5c90b9a 0x11c426346898d12 0x100c285447186da 0x119421981b4898f))) (q (q (w 0x139426b80aa836b 0x1f2604381cc8f8f 0x3c21b8c3710c41 0x19ac2d046218152) (w 0xe523e5c3270892 0xf3418d46918d22 0xdb420f47cd863a 0x1e7c06d879a883f)) (q (w 0x1e6e24b82fd08d6 0x72233ec13d0cf9 0x392010c0170042 0x140a3cfc2e90b8e) (w 0xfc439646938d26 0x13cc280472d870e 0x88c30b869f0f9f 0x1f3e24987ce8fa3)))) (q (q (q (w 0xafc28783ab04d9 0x1f4e26d84fe8757 0x141a3eac47b0d15 0x48c13647138e26) (w 0x19ac201876a8faf 0x1f662fd85c08ed7 0x1f6e20384050d3d 0xe523eec47308ad)) (q (w 0x1f862fc87df8cc2 0x1d9621e8765064d 0x13c23f1c3d109e1 0x1a6419647e588fa) (w 0x26c28f46998992 0x38e07187e7812e 0x1a860e086a104c9 0x13ac059830f0e69))) (q (q (w 0x12540bc865e8fd3 0x10bc1ef87408fd7 0x12403e807f0f4e 0xdfc19883390036) (w 0xfc420e404987a6 0xf34278437f878a 0x1fb60a2837e8e83 0x11323e3c2750f8d)) (q (w 0x160c2fd826309c6 0x1fbe27585d10b9a 0x138413186e10899 0xc3c3f783a709ca) (w 0x139627580b30782 0x148a3cec5150f39 0x19e20c5c18f0316 0x126c30b45238582))))) (q (q (q (q (w 0x1adc3cb4617845a 0x19cc33083f10a32 0xbcc371850e8d6f 0x1b8e12382370d8a) (w 0xbba3f7c5d70815 0x14123f8c1450a32 0x19cc330839509ba 0x142c099850c8fe7)) (q (w 0x1f5c36c41338966 0x1b6615f82f305e2 0x11d623a81330db5 0x19ea0a6c14d00d1) (w 0x56c0a646db847e 0x1d40908528829b 0x1d61028421083a 0x1f5e25c82c10a19))) (q (q (w 0x10f221ac4350f0d 0x14023c3c39909c2 0xbc23fac4f3092a 0x1c7427f47f7857e) (w 0x84c10b81748ff3 0x85e348841a8427 0x1a4a197c32f0631 0x8f40c347fb87ea)) (q (w 0x7240e58003000e 0x9bc1d6832f0d36 0x9bc097806909e2 0x1a2c13584590436) (w 0x722197c47b034a 0x3ca0e4c1c700fe 0x72c1eb8125014e 0x2ec06080410632)))) (q (q (q (w 0x4bc03481c9065e 0x1164137826b0436 0x29e23d81a50d16 0x140a197c3f90e85) (w 0x103428743ad87e2 0x4a609480c8881b 0x1a2e24180450399 0x112a139c2730c75)) (q (w 0x143a3fec43308c6 0x1a436282f5024e 0x1af40618008824f 0x49c31f8273033a) (w 0x18fa061c73d00d2 0x1a2c061427384e6 0x8740e6803f038e 0x118c21f403f8906))) (q (q (w 0x1cec13540c38866 0x6940e580450fff 0x9b4201873e9003 0x143239fc2bf0a1e) (w 0x20161608803896a 0x9ac17a81a10299 0x93c31e4807857e 0xaa415e82671013)) (q (w 0xa40e581890a1e 0x14d40b980df0806 0x16ec2e286670412 0x13b404c813d0da2) (w 0x191431a83870166 0x18cc10e82730c86 0x13c41e683d3076e 0xbc2405c63b0906)))))))) (q (q (q (q (q (q (q (w 0xa5c31f863d056e 0x9e214bc28f0536 0x145411785770b0a 0x1c6428181e105c6) (w 0x1fb2036c06d07e2 0x18fc28782e30806 0x18f4321873f0592 0x40c03684d309ee)) (q (w 0x157c31485e1052e 0x16ec2e285bf0412 0x87404c813d0da2 0xfc412c84f1076e) (w 0xc0c3406d8c6a 0x5c409180c9053e 0x9ac13682f505e2 0xe1c3214123856e))) (q (q (w 0x191427883cd00da 0xf4c31981b11016 0x18fa036c48309e2 0x786036821d100e) (w 0x72c19a81a50f99 0x1cec17c8365008a 0x179428783950842 0x18a431684030b7e)) (q (w 0xe1c1f885030d26 0xb7c17086430c8a 0x87427b81e105c6 0x13c41e683d3076e) (w 0x82436b41e18906 0x191c3f684e90bba 0x143c0d280a90806 0x1914164826b04da)))) (q (q (q (w 0x48c321863f05c6 0xfc10e81e10c7a 0xf341e983b70c66 0xbc201fc48309e2) (w 0x9cc1508123857a 0x18a42df85e683c3 0x1e8425085050c46 0xa3c27b83f10c76)) (q (w 0x8be07f86430c8a 0x1f1410e86c505e1 0x78431e8273045e 0xf4c1e6806d007e) (w 0x120c10e863309e2 0x1b63e086d6807f 0x1d0a0f0c35b0615 0x82433086d701a6))) (q (q (w 0x8be20e85dd0bbe 0x8ba13cc0710a6d 0x1c8a117c3bf07e2 0x8bc06c80d500da) (w 0xfe43a8406d870e 0x170c1cb40d58132 0x1c7a06cc09907f2 0x940f0422f8906)) (q (w 0x1a2c18e833509a2 0x49c23a80450706 0x13c41e688050492 0x1a7413642978906) (w 0xb7e39d8069056f 0x92c11c873b056d 0xade24188008497 0xfc4261868f09fd))))) (q (q (q (q (w 0x1c7c32242e3892e 0x24409443978906 0xa5614a86388123 0x18ec28a84ed00d9) (w 0x15dc36286968aef 0xedc1cb82970c92 0x9cc27883cd0c86 0x13fa2c2c6330906)) (q (w 0x93c27b82670dbe 0x143c15482bd0c7a 0x13b405985c38806 0x15dc28a83f1092e) (w 0x72c32481890c76 0x16140228247052e 0x13c41db83cd0c86 0x18cc2418273072e))) (q (q (w 0x1b42748646848f 0x143c1358403034a 0x19d22bbc3c5057e 0xb2431e87b309ee) (w 0x74c24445858552 0x14a42498521086e 0x1ecc17582ad0fb6 0x74e20385150c7a)) (q (w 0x24425d848d0519 0x9ac13681a50342 0x144c25581d30913 0x18cc0a2839f007e) (w 0x1ff20e9c2470806 0x16742908313032a 0x16b42d783710956 0x134c27987350a26)))) (q (q (q (w 0x101c202836b03a6 0x34c04b809b0806 0x1e5c3f681430c0a 0x19ac2cc85bf0bca) (w 0x18bc314862d0412 0xe1c1e2831f0c46 0x145431981450b0a 0x65601f824707e2)) (q (w 0x13dc28984890c79 0x101624b84fe83a7 0x74c036c40300d9 0x16140ca840509a6) (w 0xe7c2bb863f028a 0x91c1e283f1007e 0x65632485150c66 0x190a0e9c5f70985))) (q (q (w 0x65624181950e82 0x191c28784e900d9 0x51432182b70b0a 0x18fc1e6824b0a32) (w 0xf140ca829709e2 0x120c38f864507e2 0xfe1238633007e 0x9aa036c78b074d)) (q (w 0x141a0cac1a1059e 0x4f41fa84210c4a 0x91e2f885068343 0xb8431685e50c09) (w 0xa5e1f887130a0e 0xade33086730e6d 0xa5e1b683c3052d 0x91e1f882470df5)))))) (q (q (q (q (q (w 0xb8425584c7083d 0x179430484c90982 0xb861b685f30bde 0x1b8c178852305ed) (w 0x1b0c25981ae87eb 0x21403e84cf0396 0x1fdc40282f7024e 0x18f220fc47f0dc6)) (q (w 0xea418c44898542 0x142a1d4c4570966 0x1306278831b089e 0xe7427b85bf0ea9) (w 0xa7c04c83f90c7a 0x131e14786390f42 0x1bec053c0a70c8d 0x170428786630eee))) (q (q (w 0x1fcc1ce82bd0b92 0x3fc04c83f9054e 0xbf426381df051e 0x17bc3d442a7878e) (w 0x148e28286290b7e 0x1bdc3c6817b0cbd 0x1dda0bdc2fd08d6 0xc3c21686470faa)) (q (w 0x16a4196832906ca 0x5ec2f585f30412 0x11ac06d80970136 0x36e32282fd078e) (w 0x99c0bdc2a90a1d 0x18ec3bb81890166 0x82423d87d508ba 0x191c27184d50cce)))) (q (q (q (w 0x1a9c08087290b76 0x18c4321831901b6 0x148c1f383f707da 0x57c150863d09ee) (w 0x11ac32282a70c6a 0xf1c17e84c7051e 0x122431a42a7892e 0x14543cd81a109ee)) (q (w 0xf1c24b82a706da 0xfdc06d41a1851e 0xe64321831907ce 0x14cc3668639072a) (w 0x18f42f982c90546 0x137427a84f7087a 0x53c17e83c709b6 0x145c14b8645032a))) (q (q (w 0x68431f849708d6 0x1f5432340db851e 0x18c42f783190df6 0x148c28083e70c52) (w 0xbf41e3814f01b6 0x145c14b8645032a 0x68431f849708d6 0x137429140db851e)) (q (w 0x18d414bc3f901b2 0x9cc31f851701b6 0x125c01f828f0342 0xbf431983c708d6) (w 0x68614d829681b7 0x1914366812904d9 0xb8416482870c1a 0x136c27b843d0c7a))))) (q (q (q (q (w 0x4a628b846b092e 0xc3c2f580d30ef5 0x191c37d810109d2 0x190c18c83870faa) (w 0xc6a069c3c708d6 0xf2c08d84f108f6 0x4a43cd864501a6 0x18fc28b81a10c6a)) (q (w 0x11ac24b803f04e6 0x36c17e8633078e 0x191428a879281a7 0x53433c863d0c6a) (w 0xbc417b82c1057a 0xbf406d80d30dc6 0xfc3208633078e 0x36e2e785f281a7))) (q (q (w 0x40621384250111 0xe1c1fc80990e31 0xbc4160814c8253 0x173c2d941a185ee) (w 0x145c3274297874e 0xb2428642a78a2a 0x1122212c63d05c3 0x124425586fb0cda)) (q (w 0x10cc274830f0cb6 0x190c16f861508ca 0xf2c0ca824b0c8e 0x192423f84f10752) (w 0x34c01f82730c82 0x26415286348913 0xd7c27b87190952 0x12441c3863d07ce)))) (q (q (q (w 0xaf428484b1085a 0xe1430a8643051e 0xf2c1fa82f50cb6 0x13c433c8127076e) (w 0x192423f8249100a 0xa9624480d30c66 0x6ba1fac0d30c91 0x2140e586c30ec2)) (q (w 0xbd2244c2490102 0x31c03e83b50a12 0x131e03280070d86 0x72c0fb8019030d) (w 0xeac26381af038e 0xc6c24484d1099e 0x49c1d483d9083e 0x11fc124880509e2))) (q (q (w 0x61e152803f07ea 0x18fc1ca85190e89 0x17cc2f785330c52 0x19141f883b7087a) (w 0x190423282fd054a 0x13c41d486470866 0x71e0c3803f08fe 0x14cc22584d70729)) (q (w 0x11042f585f30cd6 0x7340e581770312 0x132c26884ab0102 0x119421981c70922) (w 0x92c32383f105fa 0xedc1d4819505be 0x13c413986410c8a 0x61c152803f08fe))))))) (q (q (q (q (q (q (w 0xc62069c0d30c92 0x61e3ea81a50ebe 0xbf43f480db0881 0x11320e3c43308ca) (w 0x10cc38741cd84b6 0x119433f41f788ca 0x96e04c86f28497 0xa9631d82750c6d)) (q (w 0xbc417982370299 0x37e05480de846f 0x3f216fc1850eb5 0xa1c0448363020e) (w 0x640f681e903e2 0x14e0298003004a 0x10bc214815d0801 0x3f625d831b0702))) (q (q (w 0x1392083c59305d9 0x14120f4c19308d2 0xefc3dd41ed8be2 0x145428343bf8166) (w 0x10060ec828a87eb 0x92a20fc7df0b45 0x25407744898312 0xca41cc80a90052)) (q (w 0x8242d48533074e 0xbf422085eb0be6 0xc3c1c3843308ca 0x1f641cc44c78776) (w 0xc3c1dd82fd089a 0x1ef21ccc433070e 0x160c2a544cb87f2 0x1bea294c71109af)))) (q (q (q (w 0x8f416f457788ca 0x7a613a81e885bf 0x1e0a1a5c2770695 0x13d43d1458584ee) (w 0x12623e80488b5f 0x1fb22d9c4a50db5 0xeec3f445cf8a32 0xe4e28d83928bcf)) (q (w 0x1cb22fbc5190f29 0xf040e346058772 0x189628c8676838f 0x131a123c465048d) (w 0x145417144c789d2 0x2ae13a80aa85c7 0x1f42188c4e10621 0x11ac3ce464f845a))) (q (q (w 0x132e04c84ca8cdb 0x193a07ec06701f9 0x3ec1f2464f8a2e 0x3942bc826487cb) (w 0x61e0c384f08af3 0x151e2a3854f0171 0x7e233ac0fb050d 0x19cc3fc467783aa)) (q (w 0xbf429146798cc2 0x16c100467f8942 0x1a3e15e82848d17 0x1bc2313c0970c4d) (w 0x3ec2a8469d8136 0xf5c18c45518546 0x125c22146c387a2 0x1b6e15183608da3))))) (q (q (q (q (w 0x17660fe84a50bb1 0x18ca36fc0550d9d 0x1762371c2ed028a 0x4ac36f8551046a) (w 0x75c15182850516 0x1a403f80f28bb3 0x4ae0958125041a 0x1bc6324822b0c6d)) (q (w 0xcec19984790639 0x12440bb843e8de7 0x1cca37dc1fd03f2 0x1b7c1b0470f8c22) (w 0xf3430e46df8546 0x19041c986448c3b 0xd7c08947138c66 0x18fc138863a8e33))) (q (q (w 0x1bdc1f386b48e47 0x125c184864106c6 0xff41e983768613 0x116425582e30c8a) (w 0x18fc28b830908f2 0x130c0c784ae8613 0x17fc333860904be 0x10fc2d685eb0bde)) (q (w 0x134c26d84f509e6 0xd1c043830909be 0xd1415481250d9e 0x18ec28b848f050a) (w 0x142a881770c7e 0x8cc391821d088a 0x75c36f82a303fa 0xd120c7c46d092e)))) (q (q (q (w 0x97e0eb8551091e 0x18042ec818f0c91 0x18020c7c2a303ae 0xc62184c1d70546) (w 0x122c285845f081e 0xdde3a983ff068a 0x8ac0e1856b0985 0x10ac01482a70c7e)) (q (w 0x13bc255850901e2 0x32c18c845f08ba 0xfc42c040cb82ee 0x32c31886410c8a) (w 0x5dc0ab8115012a 0x18fa065c72308da 0x29408a814f0e26 0xb2c36783770196))) (q (q (w 0x1c142828b0552 0x63c0fa83090922 0xa8c002855103ae 0x136c37d40cb8dbe) (w 0x130c30382e30bda 0xa9c31f822b0c8a 0x53c3d241c388da 0x12ac36f821b0386)) (q (w 0xa8c2a883450ea6 0xd141ac836103ae 0x32c23c84590916 0x15440c781f50922) (w 0xae41b040cb8546 0xbda0e1c2a3029a 0x70c0eb82a30466 0x32e0b880cb0387)))))) (q (q (q (q (q (w 0x7d61e984790675 0xa8c0ff8171031d 0x18ea0b8c6df03ae 0x136412e418f8612) (w 0xc0c368425d84ca 0x292132c46d02fe 0x45432280a58dce 0x1400383e707e2)) (q (w 0x1c04780a4854f 0x2cc350408f800a 0x4ac27686330062 0x142c211840f0c86) (w 0x4541af83450916 0x1eaa047c271011e 0x132430386610bda 0x23c32283c306da))) (q (q (w 0x125c115851708da 0x105c22a850a811f 0x1e6430e81f5066a 0x1114153808f0c82) (w 0x1fc041800503c2 0xa2c1668189010e 0x63c06581f902ea 0xa1436786df0aa2)) (q (w 0xd8415481d70546 0x18ea041c2a300ff 0x191c3008723037a 0x8ac169849102ee) (w 0x21e15181d70106 0x5d410986010359 0x1c3c1b08083010e 0x1b7c0eb828b01ee)))) (q (q (q (w 0x199c12e40838546 0x1c3c0418636810f 0x1b7c0eb828b01ee 0xd1425186490546) (w 0x70c31f40838aa2 0x1c3c31b40838106 0xa8c14580f70dbe 0x20c12f408f83ae)) (q (w 0x18ec24b81bc814b 0x1c8c32480cb8c8e 0x8d404780a50c02 0x7f40bb821d0466) (w 0xa2c07b808303fe 0x20e15181d70dbe 0x1c8c31f822b0195 0x8340d68174811f))) (q (q (w 0x5dc0d881f9050a 0xa8c0eb86df011e 0x23c2ec8648811f 0x2963998636811f) (w 0x1c62065c08f0c6d 0x60c38781ff01ee 0x1b6c05281250196 0xa8c0eb86df011e)) (q (w 0xa8c0eb868f0106 0x23e15181d70c02 0x18fa052c11f01c1 0x5c4252864900fe) (w 0x23c0e180830546 0x1fe047819f0c6e 0x20e1e983cb0631 0xa843e286af046d))))) (q (q (q (q (w 0xc3c35d8576811f 0x61434540cb8866 0x5c60c9825c8257 0x13fa0bac0bb04dd) (w 0x125c1ca818f8daa 0x1274280419f85fa 0x6f611582e6835b 0xe820e1c49b0a0d)) (q (w 0x158c0c041d7861e 0x8b417740018002 0xfec1f24147828e 0x63e0c787968303) (w 0xcea0f0c6630879 0x7d601c830506f2 0x194a0fec4e90c95 0x7f20ffc64d09da))) (q (q (w 0x105c28741fd89d6 0x7f60fe81fe841b 0x7fe0a2851b05dd 0x146c3804213844e) (w 0x97e36c86b08467 0x143c07d80f7082d 0xae625a8068854f 0x1cec287850d082a)) (q (w 0xcee24184f08613 0x63e1f88515031d 0x1a6a18ac3150651 0x12cc35141a7834e) (w 0xdde25b86b086bf 0xf9623b84b308b5 0x108e2c584530df1 0x1402115c22b08e1)))) (q (q (q (w 0x10c034443f8f5e 0x6a639d81a888a7 0x116608d87210635 0x195a22dc73b0d81) (w 0x14641d6445f8472 0x55c03443ad89a6 0xac411182e688e3 0x123e209850a88ef)) (q (w 0x12de0b0815100d1 0x1af22a8c41500d1 0x15442874563817e 0x69e00381a68aa3) (w 0x28e05080a30011 0x1bb22b5c6910465 0xbf42f686610e92 0x176614c86388b03))) (q (q (w 0x1fea0bcc1790a41 0x1a209fc13f0536 0x2da290c0f90e8e 0xbf40da40b78a9e) (w 0xbf43df84408a9f 0x52c23845ff8866 0x1040ab80ec8297 0xa46148863488e3)) (q (w 0x14ba273c5fb09cd 0x18440e2452f85fa 0x22c1d341838306 0x119c3ae408b871e) (w 0xe0c19c41c58866 0x8e40e546318902 0x8c1ab464b88fe 0x194e18184408c9b))))))))) (q (q (q (q (q (q (q (q (w 0x7862e084db03c1 0x194a32bc19303ed 0x9419b417f82fe 0x64c3b1402586ae) (w 0x3e42008344866f 0x8ce1e1823286af 0xc9a175c13505d5 0x100623582fd083e)) (q (w 0x1740f783e107fd 0x19da0f7c10d0222 0x1fc00442318462 0xffe21984e687c3) (w 0x150414b85f90399 0x73618784650866 0xa5e1f7836b0841 0x61a1b5c0a904d9))) (q (q (w 0x914309418788f6 0x66432343ef8b1a 0x2ae3d880aa883f 0x8a4083c557020d) (w 0x2aa114c1450cba 0x159c2b486670d3a 0x139e0a085428157 0x15da309c35b004d)) (q (w 0x11941cc4653892e 0x19761f685028733 0x19de1c383bb03ad 0x92a342c29b0d09) (w 0x1e1a125c66b0e36 0x140431485bf0bde 0x382345c49705fa 0xff41ab45598ab2)))) (q (q (q (w 0xc4383468f87f6 0xdcc262402f805e 0x16c07c80088d23 0x44603f81150222) (w 0x37406b8349005d 0x3760a78112805f 0x17f40e0802f0991 0x18a4315856f0b7e)) (q (w 0x4dc3bc402f8c5e 0x2642ac8684822b 0x2b407143498276 0x15bc2c2816b0a86) (w 0x222071c5990a6a 0x2ac0df4559806a 0x452055c18b0a86 0x1a8411080ab02f2))) (q (q (w 0x2ae09b81410316 0x2540bcc3bb0ddd 0x10dc04b8000837f 0xcb421e87870056) (w 0xae1e382fd0dee 0xe9a21bc13709cd 0xef4059825d0dfe 0x172c12544e7870e)) (q (w 0x16ec125c30f0412 0x3922e5c3870dde 0xbb2019c09b0066 0x982176c141045a) (w 0x13841cd469b8f62 0xd5e15183568737 0x18c20fbc4e903ed 0x13a433b4631808a))))) (q (q (q (q (w 0x1a3e151868e8cef 0x51a1ccc4e90731 0x146c11541478a36 0x146e27686568457) (w 0x32a19bc467066d 0xf4421140cb88ca 0x119e15185208847 0x44209fc519027d)) (q (w 0x9dc11441118546 0x148627685288453 0x14a0e6c4e90399 0x13ac19b405380ca) (w 0x32e27480ca866f 0x1602294c4650bfd 0xcfc02945818786 0x316062809280a7))) (q (q (w 0x18da015c46b0055 0x127c21e427784ee 0x10cc26b85608bff 0x2de29280b689af) (w 0x3920c6c18d0159 0x12942684107820e 0x18c2db83748a4b 0x17602e80dc80c7)) (q (w 0x3761f683890ea1 0xdd631a82a30c71 0x1f9a32bc6730ab5 0x1a863a8860f04aa) (w 0x1502357c3ed0f09 0xc5c32146b58f62 0x1fac21e43178c8e 0x110635784350882)))) (q (q (q (w 0x18e235dc0450111 0x1af604a86350222 0x70a32ec4f50cb9 0xd4429341c387ee) (w 0x140c28382b709e6 0x1612368c6730cba 0x1a7a1a5c34b0b8e 0x141a1a7c0dd069e)) (q (w 0x1fd434f83f7093e 0x177c1bf45858cba 0x137426545c78d6e 0xd5402743498692) (w 0x39c081806f001a 0x1c742e285350abe 0xfe404c86850a0e 0x341a9804e86ab))) (q (q (w 0x39c081839d00de 0x18a429a855f0b7e 0xfe404c83550c5e 0x19cc38e8684801b) (w 0x3417785910cc2 0x98a006c3f90132 0xdca027c4d502da 0x82c26284c30646)) (q (w 0x82c348406f80c2 0x44026406180c2 0xe8a081c1e503c6 0x1a9c1908409019e) (w 0x16e403780610b5e 0x13429d853d0b36 0x13142618011069a 0x16fc2fe81e503c6)))))) (q (q (q (q (q (w 0x18a431582090aea 0xe1c24e86230c5e 0x46103820b077a 0x1314261832100c1) (w 0x15cc10486070742 0x175c08184090ae2 0x16ac293853f0b6e 0x136103820b0b6a)) (q (w 0x7440e787e7069d 0x8e435d406189ee 0xd2c06e869e80df 0x1a7c32787808207) (w 0x143420882b882db 0x66c03941cf8a1e 0x10fc38a802f095a 0xbe317856f0926))) (q (q (w 0x40c04d80d701c5 0xabc149862f005e 0xef41c387170556 0xab408a856505b6) (w 0x53c1fe8670805f 0x188c104877480e7 0x38e03581ce81af 0x143c20180d7056a)) (q (w 0x1852081c2a90d9a 0x10440e7823908fe 0x1ac2c241158a1e 0x19241548103039e) (w 0x40c159863a8207 0x66e31881ce8207 0xd1437483fd0d79 0xef405984ed0962)))) (q (q (q (w 0x14342068403070e 0x73c0ae817b0c86 0x192431a863b0d9a 0xaa416b829b0532) (w 0x5ee16980cd04e6 0x40c0e8c2b10c75 0x150a081c63d02f6 0x26c32387250d6a)) (q (w 0x5cc37485c9012e 0xfdc32183870166 0x1854248850507da 0x35c0fe823908fe) (w 0xcdc31b41e380d6 0x17342fd864703cb 0x73c0f1864302e6 0xb4c06682730566))) (q (q (w 0x12ac28784110806 0xaa4366850d0966 0x40c16e817b0c76 0x11fc26841038c7a) (w 0x66c024417b8472 0xedc1e383bd0ca2 0x12cc18e81d10206 0xaa436680cd0a1a)) (q (w 0xd1c1a241038c92 0xacc071869e8337 0x18ec0cd82a90562 0xaa4286840d0962) (w 0x40c27984f50c92 0x40e21b82ee81c7 0x17442cc85ad0c2e 0x1974280864302e6))))) (q (q (q (q (w 0x100c06b87cf0386 0xacc28b86cd0a1e 0x9cc31d82a90562 0x66e07182d3019a) (w 0x1f9c3d8804f0a81 0x85410786d283a3 0x1ac0388069098a 0x17f407281d10a86)) (q (w 0x17242e685350b06 0x12ac36b86e90ba2 0x2cc27684030822 0x2c02d8387077a) (w 0x24321850f0a1a 0x1b3430682b10566 0x176431a863b06c2 0xa3c16a82d70536))) (q (q (w 0x33413982a90336 0x38c28b863d05a6 0x16642d6810280e3 0x35c2e881c30c9e) (w 0xef405984030dae 0x145c36686430a1e 0x13cc28b816c8207 0xacc081416d89ea)) (q (w 0x33413982a90562 0x13d427984d305a6 0xc9413c41038c76 0xe5426184c50372) (w 0x19842fe80e504c6 0x17242e685350b06 0x100c25581730ba2 0x143400583bd0166)))) (q (q (q (w 0xacc00486430a1e 0xd8430686cd0562 0x13ec27e86350c76 0xb5416b829b0bb2) (w 0x134c26e8103051e 0x9cc154807109be 0x145c31e82d3019a 0x1a5c349407181c6)) (q (w 0x19140a283f101c7 0x1c41548645078a 0x66e28c86448207 0x1d2a081c0710206) (w 0x1054283806906a2 0x177c3218673056e 0xf141f885cf0a62 0x12d42018645028a))) (q (q (w 0x5b20dcc50f0a1a 0x177c2cc86730386 0xfc41b884210bd2 0x13cc3228145078a) (w 0x13cc0dc864909ea 0xaa4081819b09ea 0xac416980cd04e6 0x40e038863b0566)) (q (w 0x12441be817b03c9 0x105427f834500d2 0x190c33586730826 0x14c432385dd0bbe) (w 0x12c425a84b30b9e 0x143c28684030956 0xc5c198416d87e2 0xbe4171846108c6))))))) (q (q (q (q (q (q (w 0x190c20583cd0d5e 0x13c2a2419b8c82 0x66c1c380b309da 0x176c28f87b10956) (w 0xd942a485430a26 0x10840a182330806 0x16fc2f2862706fe 0x188c314862d0cce)) (q (w 0x192420283f1078a 0xb4c066827302da 0x2c32283f10c76 0xa3c1b0860d0012) (w 0x13e2ec829b0c6a 0xd1403483470e95 0x14c43218413082a 0x143420184b1096a))) (q (q (w 0x111c06841438a1e 0x180c02884af00ee 0x1a7c2d5833d0a76 0xe5426284c90602) (w 0x199c33086790bfa 0x17742f485df0bc6 0x50c32483710842 0x137427984f509f6)) (q (w 0x2c02784df09a6 0x18341e283f10012 0x17641b086350c8a 0xb5416b829b0532) (w 0xacc081828f05b2 0x18f4038863b0562 0xb4c06682730552 0x13c155863a809f)))) (q (q (q (w 0xd8c00d804a809f 0x8742488101022a 0x166433982ef0a02 0x190433b85d10b92) (w 0xff402b87a70862 0x33406a863502ba 0xef41c3850f0806 0x73c1c286cd0c86)) (q (w 0x191c20684b1068a 0x40200dc50d0966 0xbbc072821d0052 0x15c2cc85350862) (w 0x18d42e8815d07fa 0xef420183490dae 0x1c605486c880a3 0x6c27b863d00a2))) (q (q (w 0xd140e783850a1e 0x191c274840d0962 0x190c027850d0966 0x1dfa00dc2a90d9a) (w 0xd8c31b82f908d2 0x15c1fe8385022a 0x103425883450c6a 0x1b34321830f039e)) (q (w 0x14628684b30c8e 0x169c02884910aed 0x19dc2e485cd0bda 0xff4028c7a70c82) (w 0x6c09a813b0c6a 0x12c425983450c8e 0x143c201850d081a 0xaa43668643077a))))) (q (q (q (q (w 0x62427487fc8037 0x15e382826b0c8e 0x1bc42c286230cd6 0x1de3248643045a) (w 0xbbc068c6570b21 0x1de32480770203 0x1c14162874d0975 0x89c378863906ea)) (q (w 0x12e40a741038c92 0xf9c24e86470d7a 0x140c28080e109d2 0x82433985570dae) (w 0xbbc2c785910b26 0xabc08f863d0206 0x13c28784030a1a 0x35431a801b0c92))) (q (q (w 0x1b343218387077a 0x81408040d58552 0x143425580d500ee 0x192415486cd009e) (w 0x3408140778036 0x19241548205044e 0x82403886d6801b 0x18f400682ef0b1e)) (q (w 0x143403b84d309ee 0xef4027850f0806 0x6c15486cd0c86 0x130c24d802e80e3) (w 0x17f402b863708da 0xaa4311862b0cd6 0xbe16d8419009e 0x19743e781c30d3d)))) (q (q (q (w 0x13c12c82b5005e 0x1b22017c141026e 0x1b341ba860d0192 0x15e28784110c6a) (w 0x18f402b80110359 0x1064066802f055a 0x143425586cd0c86 0x6c32482a9009e)) (q (w 0xb6c0a081370276 0x70c026402f80e2 0xad402b8011093a 0x13cc27a84f70c7a) (w 0x50416d802f09a6 0x1924038813b026e 0x190c1c383bd0036 0x96415480cd0d9a))) (q (q (w 0x142008c419009e 0x73c07f83fd02ba 0x6e3668643077a 0x190402483d30c61) (w 0x2641fc87c3061e 0xd14274801b0c6a 0x12c41de8647063a 0x73c32184030966)) (q (w 0x334366850f0a1a 0x145c324801b881a 0xd8c0f58088805f 0xdec0888023002e) (w 0x53c1a2800907fa 0x1fc02a860d0cea 0x18d4162858d0e9a 0xa6c3d985d90c02)))))) (q (q (q (q (q (w 0x34c13b4017851e 0xbc00b80110047 0x4602782a9019a 0x61a026c1170149) (w 0x2443644051845e 0x6dc22540578c16 0x47c31b846101ca 0x124415a817b09a2)) (q (w 0x141c10e820509b6 0x5143f88693075a 0x19ac1f883c50a32 0x17a429a85990bba) (w 0x1c62e785df0ce6 0xfbc07c80530011 0xa1c31a807f094a 0xa3c14d85d90c02))) (q (q (w 0x191412c863d00e2 0x12ac28784030022 0x1434259864700d6 0x1c61be82a9009e) (w 0x1c414984f70d25 0x104c20a84b1068a 0x143c28683090806 0x14640a2804f0552)) (q (w 0x4432283f1078a 0x124409583e080e3 0x874378863906ea 0x7fc10983f5018a) (w 0x2642cc86730c6a 0x171c2f485df012a 0xfc428c81450b9e 0x1b4432e87ee80ef)))) (q (q (q (w 0x3417785910ce6 0x1dc20181210a26 0x14640a2804f0552 0x192432283f1078a) (w 0x36008864300e2 0x18440c286130cf5 0x296029802680ef 0xc43208379060a)) (q (w 0x25401480770c6e 0xd1408f804d01ca 0xd8400480fb0e9a 0xb14034805501f2) (w 0xaa4147828701ee 0x14b2026c5d90c7a 0xfa433c80b90926 0x198431385190dea))) (q (q (w 0x1da05cc3c507e2 0x29203bc055006e 0x19041bc83050072 0x25403b86370456) (w 0x13415a820b0172 0x177c2f185350bfa 0xf140a282590bd2 0x15407c83610012)) (q (w 0x3ec3a68345068e 0x1764162806900d6 0xaa4147828701ee 0x13614d86350c7a) (w 0xc1401c861d0975 0x100c1b286410a26 0x1341bf84210466 0x3e41a280690012))))) (q (q (q (q (w 0xd8431a80fb01ee 0x1804143874d058a 0x34147829b0bb2 0x51402782a90c7a) (w 0x19141f883c50a32 0x4432180710c92 0x14e401986f4801b 0x189c03a82330a8e)) (q (w 0x16fc2f281ff028e 0x18a431685990a6a 0xabc2fb85030c5e 0x3414984f7055a) (w 0x13c12c80710c92 0xf1428c81450c86 0x8c008864507e2 0x914292400d819a))) (q (q (w 0xd64141403386fa 0xe602c86110256 0x13a4104836b0dad 0x12cc2e786470bba) (w 0xaa4287850d0806 0x44322800d077a 0x127434a404d809e 0xd241438375044e)) (q (w 0x34c13680a90122 0x125c34a4059819a 0x51402c82770de2 0x16632483f10a32) (w 0xa6c14382a70c69 0x18f40268059051e 0xef41cf804f0552 0x1360088645001a)))) (q (q (q (w 0x13414984f701c5 0x19140a2851907e2 0x341de80110552 0x460668022801b) (w 0x8e24682150975 0x1da026c4bb0a19 0x193a01cc039020a 0xd12027c1c30cba)) (q (w 0x2bc20540598962 0x179413085d70b9e 0x16442cb86670da2 0x137c26984f50b1e) (w 0x5141f8862505d2 0x1d6347811280e3 0x13a038c00d00e1 0x163c31182e70eda))) (q (q (w 0x3742044077801a 0x10dc2a487e70bb6 0xb9c12881370406 0x1664388825d05d2) (w 0x34311862f0cce 0x19a2052c0b3077a 0x51431282e909be 0x166417640af801a)) (q (w 0x2bc006862f014a 0xb9c09b804e814b 0x1f9c3b740b985d2 0x121c0b784090baa) (w 0x19c2062c3dd023a 0xfb435040d587f6 0x9fc26c84e301ea 0x10dc2ae806104f6)))))))) (q (q (q (q (q (q (q (w 0xb9c3b68141043e 0x161c2cc85bf05d2 0x1404311862f0c52 0x1da2030c4f7001a) (w 0x146405740dd8fce 0x9ec062827c815f 0x14842bd85890cc2 0x2cc1278261097e)) (q (w 0x31627b83bd070e 0x1c2070c2c904d5 0x145c0de4071878a 0x31627680c481c7) (w 0xd943a183e70859 0xe9c1958403019e 0xe1c274830f0cee 0x1ee417240f5826a))) (q (q (w 0x60402c86a281f7 0x2bc0384059881e 0x13d405240718a32 0x13c2ed80d70812) (w 0x3423b82e70a92 0x100c33b404f8a2e 0xcac17d8062814b 0x6341d340638652)) (q (w 0x7ec248854f0196 0x64002800b03ba 0x15426680890096 0x87411082250c72) (w 0xe1c1e38637019a 0x1ac2748641061e 0x7040c880628033 0x12e23485690b46)))) (q (q (q (w 0xe9c20480cf07b5 0x16842ed82090cee 0xe1c1e380630a92 0x3d2057c4e9061e) (w 0x159c2b682090b52 0x198405781910382 0xf1c20c81370096 0x12e18784690062)) (q (w 0x16941d380b100c5 0x163c2c981910412 0x6402582e501f6 0x1cec0a7806b070a) (w 0xc3c27482cf0592 0xf1c018838708d2 0x18dc3218647005e 0x106400686350c82))) (q (q (w 0x1a5c2e7402f897a 0x165c31e85e50592 0x146431282e909ee 0x18e0068645028a) (w 0x132a022c0450669 0x73a057c3870166 0x12e428640b18e76 0x72a067c0690e76)) (q (w 0xcba06bc12500fa 0x3d62aa86610132 0x1c631d80710c89 0x19cc13084df0ab5) (w 0x3ee2c785910cce 0x17bc2cc86290171 0x116205cc00d0bea 0x18c038410186be))))) (q (q (q (q (w 0xec43e683b480c7 0x406080806280e3 0x1a407e844f09e1 0x1cc4097850b0436) (w 0x103c366811b0796 0x200a07ec0630202 0x10da080c0690d9e 0x198406e825d0332)) (q (w 0x172412982510b06 0x5cc25f86e90ba2 0x2cc1de8387001a 0x64405640dd89da) (w 0xd12056c16b0382 0x1cc0ae80d581aa 0x100c36782cb0f12 0x31406e86350c7a))) (q (q (w 0x6c20c800d015e 0x2be07e8643077a 0x37623287210c81 0x13a411785cb0c81) (w 0xbf401885bc8227 0x18dc320830f02f2 0x18ec06e81130092 0x190c1de80cd015e)) (q (w 0x2be32380fd063a 0x122c284807301a9 0xb3423f817b0cb6 0x1b3c0ae83850596) (w 0x18dc0f4864081ab 0x31431e80d50092 0x17aa062c419019a 0x124432085770496)))) (q (q (q (w 0x13a41c3817b045e 0x1e7c33280ac8227 0x6401882e70096 0x12431b8641005e) (w 0x1ac1c2815d0226 0xb4416782c901ba 0x18d4062863b0162 0x191c05780990136)) (q (w 0x12f400680cd063a 0x3f432183bd0036 0x11cc04184f08033 0x6603180190fba) (w 0x166403080e30001 0x1a04317825704aa 0x3427b80770ab6 0x4dc027402f81b2))) (q (q (w 0x13b407d82e905da 0x12628b800d0166 0x40c261878f05cd 0x18f4164850d0956) (w 0x30c21e8303005e 0x34274843308c6 0x145c24b80d90172 0x12431d83bd070e)) (q (w 0x106432180190c92 0x12ac212402f81fa 0x17f428084c309ee 0x38c2c885950ce6) (w 0x14431b86f108da 0x12431d802f0c8e 0x190c3248517092e 0x6407e800d0832)))))) (q (q (q (q (q (w 0x136c345401980c6 0xbe24b846b0e52 0x1f1a00cc0110031 0x19843cb839d05fe) (w 0x1bac2a985550cce 0xfc40a2800d0452 0x12e34487428093 0x88409c851d0629)) (q (w 0xdc0c28026809f 0x163c0c58086804f 0x88c29b40378136 0x101c04b803680a3) (w 0x169424b802a806f 0x177c2f086610bda 0x17640ef836d0466 0xae1f881450032))) (q (q (w 0x18341ab82cb00b9 0x1a202ec0f90d1e 0xff4141842d0822 0x8040ec84a706b2) (w 0x16c118814f03f2 0x1443714061830a 0x3342a9858f01ca 0x35400d4051828a)) (q (w 0xd140c285b28037 0xa1433a800903b2 0x722031c07f0c1a 0xd1424784b30212) (w 0x8fc10086190946 0x18c367803300aa 0x2340f7407788fe 0x12cc2688071010a)))) (q (q (q (w 0xa2c209848f03e2 0x61400480f906ae 0x18c367803300ee 0x1fc23f823f0036) (w 0xb3402e80c68067 0x1b3420781810762 0x192401586450796 0xa3c06686410066)) (q (w 0xa6c31a85d90f66 0xcea015c0190362 0x7d40344033879a 0x7540ec80f7068a) (w 0xa1433a82870012 0x10ba02ec07f0c1a 0xe04031c40f029e 0xcc0154071879a))) (q (q (w 0x2401c83448057 0x1d3c3068675050e 0xac164858d058e 0xa6c31a807f051e) (w 0xae00c85d90f66 0x12941be80530401 0xe4c0348649046a 0x7641a280f700b6)) (q (w 0xa1c004864503aa 0x183436682850cea 0x1fc00c828f001a 0x103c03980588067) (w 0x15e201cc6cf0596 0x191c05484eb0326 0x123c00484b30126 0xc1c1a2807d03e6))))) (q (q (q (q (w 0x76414084a5021a 0xc403f86190402 0x8d436780550c82 0x168c0274053859a) (w 0x160438185550ad2 0x12404a805302ee 0x19140a283f10a32 0xe7c147800d0072)) (q (w 0xbf401883c70c76 0x1b3c035864108de 0xf2c03140398032 0x19b434c864506ca) (w 0x19243788517092e 0x11bc01982cb0072 0x19041e3803105fa 0x11f423c804c8073))) (q (q (w 0xa1402e81d503b2 0x13fc14b872a8093 0x1a742f286270ee2 0x165c33085ed0ce6) (w 0x125c23686e30b22 0x14643f286490de2 0x19140a283c507e2 0x12416586cf00e2)) (q (w 0x340668039079a 0x18d42ec87b3051e 0xe600c86370536 0xcc32083cd0091) (w 0xac31b80390592 0x18d42ec87b3051e 0x9a015c0190536 0xd641ad8283020a)))) (q (q (q (w 0x16c034823d0256 0x7540ec834501ee 0xa1433a82870012 0x2013c07f0c1a) (w 0x71c04b809b032e 0xfc4025846509ca 0x6c3ee86450c8e 0x18d42ec81df0f66)) (q (w 0x190c05981b10536 0xac18c80190c82 0x2407c80748003 0x6e03f814f00c2) (w 0x19140a283f10ad5 0xbf400086490036 0x190c1de83870c82 0x8f402a82cb0056))) (q (q (w 0xa6c31a80270d9e 0x642ec87b3051e 0x1bc0d780d68003 0xce241838308ea) (w 0x1a6c273841f0a85 0x144333820904ba 0x14c402584070136 0x145c322814507e2)) (q (w 0x120c01986490036 0x13b40598001063e 0xef403f800d0c76 0xb2c0d8802b0c86) (w 0x8f402a806b059a 0xa6c31a80270d9e 0x642ec87b3051e 0x1ecc14780270592))))))) (q (q (q (q (w 0x6414d86350bb2 0x1bc428b81068003 0x26c3ee80ab0c92 0x11bc3d68647012e) (w 0xc6401882fd03d2 0xef41c3800d0c82 0x190c31d80b309da 0x5c437083368037)) (q (w 0x142c25584b30c8e 0xfc428c85310806 0x343908645028a 0xf4c10640278166) (w 0x19d4143804901ee 0x10bc30d81708067 0xf4c1c0814f0f32 0xc7c31d80b30e3e))) (q (q (w 0x12c01b86e28073 0x19140a283f10a62 0xb2c367806b0072 0x192437885170066) (w 0x18ec059801b004e 0x1ecc147800d019a 0x190c14d86350bb2 0x832006c0190c6e)) (q (w 0xb2416380170cea 0x18d40158001001a 0x6414d87b3051e 0x6941f240018022) (w 0x460ce8182801b 0x12a200bc6ad02f1 0xefa00cc33f0686 0x8c286401b8132)))) (q (q (q (w 0x125427f4027850a 0x1c2c27f402b89e6 0x6e07a801a8067 0x404287812d050d) (w 0x160c13140378d9e 0x13dc33f40398a96 0x10cc0c980388093 0x12e06086c88073)) (q (w 0x1afa026c4a103d9 0x1b7417a404f88fa 0x13c413680eb017e 0x13602681c480a3) (w 0xc2a029c0bd0765 0x10f200fc01f06ba 0xbc202cc49708d6 0x5c24c405d8476))) (q (q (w 0x13d41f584fe802f 0x18e122855880c3 0xfc420d82b70bbd 0x1b142a8406b8a32) (w 0x1c615e82f280df 0x1c40a682bd00b9 0xf3c39c405d8542 0x1d61f886b880e7)) (q (w 0xba03bc3c30a45 0x17c42ad402f8776 0x20e018875680fb 0xe52043c2bd0a19) (w 0x14541f8819f03c2 0x46c2fd0786 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,532505),(6,1085494517078352041),(8,6752287546632903573640),(11,4169356013961134506004),(12,15906594988),(13,3579060194257251049497),(15,1613965),(16,1044928033423794309),(17,131957436235947),(18,8560262138234951475336),(19,1080990367158337723),(21,208915800088668),(23,4722875437461193326612),(25,38690127719668059659272260),(27,132503769145488),(28,2474746156627640514803049523650582),(31,110512261234745),(34,70125372288515545213771921),(36,31435465907246824509890605),(37,118210050842777),(38,4501469475328311533609),(39,16174882969),(40,8892375584757178097817),(41,972895730300821651),(43,963873136876798104),(44,1603343596328132676),(46,132504104689821),(47,36724304899068945175001638352756875409),(48,1711438234393518171),(49,596749969461467362784718192773),(53,29319919509901367119978556),(54,59489889687644719326815724927050891286),(55,118210453422224),(56,106115490078880),(57,7933005275836261277832),(58,1711438233655017531),(59,302090014420122049140979433532),(62,1607855443903651900),(63,102815948365981),(65,6003850765341599136528846695989273),(67,15973490875),(69,103367511405016790553763859),(70,4169450606599229554761),(71,106115422822557),(72,117658147291287),(81,89070979195029),(82,1540353675020132425),(83,100616656617574),(91,16321753078515690612342788),(101,486445390443913254),(103,127005875224720),(104,1445725857318314044),(105,11342643257),(107,8560149530649933652113),(108,38689611120749906065858585),(109,2924887),(111,84630378686068663586553864),(112,12550856870),(113,96718234826099057001693225),(128,132503701799056),(136,8117409660681015500948),(145,106115490078896),(147,106114684666000),(148,36876222391330711082868761),(153,16175128735),(159,4501442454831938150429),(164,869299193029795985),(165,95668317429913),(166,106114550341789),(185,1540282755446136857),(186,100616455266451),(188,186922815791124),(191,1603338648525545477),(195,127007016280233),(197,16624242828372074685399044),(199,36876406948848939760295956),(202,12282355881),(207,38690127742179460055187529),(208,106115489988765),(209,127558852403369),(211,1040449173949014168),(212,127005875183760),(218,849262534061875136229701877801),(223,186926976655433),(226,195719982325801),(230,2474709013893174714384166626451506),(233,108505815185863076356096048),(235,846786653983331405525146026057),(243,3345258796717459880927393157022775789674954756),(244,3800421132487614603289),(251,1612345297286537254),(260,3383639),(264,4058770141604397555753),(267,316941969976585270538791419972),(283,869299194304995485),(284,132503030800542),(291,4722852928260760215612),(293,1022593785159866996892843524169),(301,1531277204519100441),(303,12953551031),(306,195720653381637),(328,85766269542459),(330,11543224379),(338,100066832883737),(347,15385161068809510486076),(349,869297543829512349),(353,869291496784109725),(367,779215655408902277),(368,15973441719),(373,96720005997258559044681776),(392,886396504000045374724523704324),(411,1612349146650828841),(443,129208119992503),(454,103367511445551387431854150),(456,4722915975355397799977),(459,13490266208),(460,463918595274227732),(461,1531278305306116116),(468,1085495069049037000),(469,119311441600695),(506,14020034462157290307644),(511,13245311748956096184370),(512,34155549001384689297596486),(529,1049465721200238745),(538,445905846233350148),(543,316949526464015212561981472816),(544,7221379649562027008760442112851972),(553,905319193217540233),(555,132506722296006),(557,100616656593040),(559,8892371075658583097480),(563,463042169349179571497212215443),(568,6235706646178032681105),(570,1085494517279621294),(580,13208620922791908679750),(588,1603343594650181668),(603,106114550341785),(608,122060287836359),(611,7969682547216201883684),(619,2474746156627640541825197379305513),(653,13208332675371313324073),(656,2474696634190365848155684715511833),(657,36876222463391055779233852),(660,3800443658733900865572),(661,38690127701650360064385065),(663,1878049428628643860),(664,316941969976585269987223273497),(665,3514709),(666,3547417),(672,15385134061506068627506),(678,3350805),(679,103669742927474992215539753),(685,1711438235333173308),(688,93695551328666912121307177),(689,12282224793),(698,3547437),(699,195720318345289),(702,97020097332607142351749161),(709,118209782268057),(716,3547457),(719,103374594950220451957587993),(723,3481929),(724,3514697),(728,104465886945443),(730,224307486343244),(737,3914822001822126052416221417357334),(741,55312710142889826166841364),(745,72846340956965638994469017),(748,11543257149),(754,3514721),(755,12618036865012607672345),(758,3416421),(759,3449189),(765,3481959),(767,1603338648525840452),(770,4722915975356337324052),(774,855787295844049043),(775,316949526648428601305979125810),(783,12101460469257546833928),(784,972865490711019543),(787,1531274456746631187),(805,1085460430070202504),(806,70125667436420724633542792),(809,195720653889609),(810,103366736637259346346434585),(812,8892393615649570021552),(815,3911115109376611991556),(816,3416405),(817,3481957),(821,3383655),(823,3578997143861528338457),(825,3416445),(827,1540287703718486089),(830,106390194929471083826618393),(832,15237560108916392214578),(833,1044931881915711525),(835,14899749047),(838,106390194929471083826913309),(843,1556575),(850,1711434935858331677),(852,106114751733918),(853,118210252169363),(855,186923084349508),(856,15973490871),(857,100616656674966),(864,855784545856987280),(865,14564253849),(866,12953575568),(867,13490266265),(868,12550856854),(869,1603338648525807652),(871,12819325072),(878,132504104607902),(882,118210252169369),(886,1531277205794529300),(888,131952670154801),(889,7969957324525483360392),(892,972895730301067417),(894,2924841),(898,127006345191593),(900,59487841456460034544122383587886252102),(902,106114751766686),(906,316949526464006203162092863536),(915,905332389907341465),(919,16175005865),(922,12618104419557713690646),(925,12819292304),(926,1433767),(940,963857191877664917),(942,1603338648525578281),(944,106115154444448),(946,267426484172910318936398544964),(947,1556591),(949,124825944775242850415403078),(952,1603340847951454243),(953,7261870192367526728186099535257625),(958,12953510038),(968,1715922041469288516),(972,15637200968),(976,106115556016156),(982,217902232402538437629331013640),(985,12482781245),(986,14056968488198980911154),(987,65893578467996486855803026),(994,869298093518200977),(996,8560230595443091972232),(997,19608344260406572436250161416688418884),(1001,1711438234393534556),(1003,15503728815),(1006,16175128774),(1007,1878051628054626372),(1008,1616842849667137604),(1009,15571017881),(1010,16175005897),(1011,216056316764181),(1022,13208400243661858463782),(1023,12282282128),(1026,16174817455),(1027,869295345208991901),(1028,12482699315)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1564056,get4 s1564056 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1564056 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0xc6a049c4730c8d 0x111418e40ab888a 0x2be2598646815b 0x12ea058c45d0c8d) (w 0x11140d540b9888a 0x30623d8646817b 0x191a061c4450ba5 0x111424240c5889e)) (q (w 0x3560d28646818f 0x191a06ec4b90c8d 0x115432340eb88a2 0x3de22b864681eb) (w 0x191a07cc1a30c8d 0x4cc32340fb8fba 0x40e23a864681fb 0x191a082c3a90c8d))) (q (q (w 0x61c32341078fae 0x43621186468213 0x191a089c3770c8d 0x6a4323411588be) (w 0x46e0d38646822f 0x191a08ec7050c8d 0x33c323400d801a 0x9e2228026819f)) (q (w 0xca011c4450045 0x125c04684dd09c2 0xfc428a846b05fa 0x12d416085108067) (w 0x12041c18044811b 0x48c0a8870c808b 0x19ac036407180e2 0x36c2bb406d8412)))) (q (q (q (w 0x36e18784e90e6a 0x142a08fc76b0b75 0x5f424c40af815e 0x48e13880e28243) (w 0x4961c383ff0a35 0xc62095c4f90729 0x360068115008e 0x162023c6dd0205)) (q (w 0x40e2e084db0cc6 0x456049810509e1 0x9aa038c29f00e1 0x1b0c278412f81d6) (w 0x1912099c09301f6 0x57c322413787a6 0x4ee1e586448273 0x19120a0c3d50c89))) (q (q (w 0x103c322414382b2 0x51e2088644828b 0x19120a7c3810c89 0xf243224151870a) (w 0x576213864482b3 0x19120afc1650c89 0x54c322415582aa 0x5960b3864482a7)) (q (w 0x19120b1c1630c89 0x10a432241678862 0x5b6215864482d7 0x19120b7c42d0c89) (w 0x106420b4171885e 0x5ee20c83d882ef 0x20a0c0c4e903ad 0x13ac26b408388d2))))) (q (q (q (q (w 0xe627580388307 0x92a0c2c4e90b95 0xc6407b418789d2 0x13843b240f78126) (w 0x2140b5418d8802 0x5940b8408582da 0x53c199416b829e 0x6460a2850e829f)) (q (w 0x1a20cbc15102e1 0x38a0aac15502ca 0xaac071c2710afa 0x4ba0ccc293049e) (w 0x4ec1d7412f818e 0xc0432f419b828a 0x13fc26d843d02fe 0x5fa0d1c02b0ee2))) (q (q (w 0x5fe04e83030736 0x1e603d80790669 0x5f40e286fd0105 0xa5431e407b84ea) (w 0xbcc36282bd0482 0xe92041c28f05ee 0x119a0d2c38f016a 0x1b3c16582cd02ae)) (q (w 0x28615180a10c1a 0x54e0b1815300d1 0x5220d3c3df02ed 0x1b2a0d4c45b057e) (w 0x59a0d5c43308ca 0x44004405f80be 0x1f421e401185be 0x10cc28b849709ee)))) (q (q (q (w 0x28c238407d88c6 0x58c07841ad8c6a 0x1b1c05540f18082 0x1be4321858b01aa) (w 0x6be32183d10c86 0x6de14886c90c79 0x1c9c241864d01dd 0x1e4403a40ef87ae)) (q (w 0x101c05b41b98a32 0x954104873504ae 0x181409f8623002a 0x13dc03a81b90c1e) (w 0x3bc320830f0a32 0xe7c05680cd04b2 0x1b2431e80d509d2 0x6bc1dc83870082))) (q (q (w 0x67439d81ad07e6 0x9bc06a843304de 0x2de07f81b6802b 0x67405b81ad0e75) (w 0x56136801504de 0x1cd42e685fb03ed 0xee41eb8641061e 0x62406a81af09d2)) (q (w 0xec07980150152 0x3be3b387ca816f 0xdb42748433061e 0x47432082fd08ca) (w 0xee432583d70c92 0x3cc05b803b035e 0x2de00a80bf0076 0x2405b81570d81)))))) (q (q (q (q (q (w 0x2de00a80bb0b62 0x192401986c70c81 0x2fc22d80410c96 0x5405d8009033a) (w 0xce401287c8823b 0x961eb84830d82 0x10cc231836d01dd 0x122432540ef85fa)) (q (w 0x3bc2e686490bf6 0x94320830f0e6a 0xee41cf80ad09d2 0x8405b4025835e) (w 0x9406a80a70182 0xec00a80bf0152 0x35c0794025823a 0x19041eb84830042))) (q (q (w 0x1cec32586490066 0x47401d802504d2 0x4200ac015017e 0x4605f80bb0082) (w 0x190404a8517005d 0x5041cb80f30bb2 0x5422d81630082 0x42c0b34021835e)) (q (w 0x10404480f300be 0x6240ba402582c6 0x741cc86b30012 0x760d7809501d2) (w 0x173424885fb0e11 0x3b405483a701b6 0x11941878025003a 0x7c02286410776)))) (q (q (q (w 0x2b427484330112 0x1924006823902a2 0x6bc1c3839f0042 0x116c0b1804100ca) (w 0x540a0400d802a 0xe5c1cc8640803b 0x4404a818901aa 0x3400e80f101e6)) (q (w 0x5422d804102c6 0x314285400d835e 0x561a181768023 0xbd200ec4f70251) (w 0x7340c1401f82aa 0xd9c016865e8043 0xc9c194843b0872 0x169c1c6844d016a))) (q (q (w 0x1704104866b00da 0x13b41c383950b76 0x96234830f0326 0x1d8436e81470a1d) (w 0x1f14362402d857e 0x1aa400f402f846e 0x1edc096850e8077 0x1102020c2bf051a)) (q (w 0x13841c580458bfe 0x13fc24f85b480bf 0x5ac362402b8056 0x1b60ac81450322) (w 0x197a053c18b04c5 0x2a61ca838b0712 0x19bc31c82c30c69 0x96431b82a500f6))))) (q (q (q (q (w 0x20c02487a080f7 0x1740a681a10c7a 0x1a0a024c80501fe 0x198c07381ab0052) (w 0x96c2e285c10a6a 0x12431a813d0132 0x1bc126807b01a6 0x11940198649100a)) (q (w 0x4ec1e683f10c82 0x37a03dc633076e 0xa942e2877d0a6a 0x19bc09e809904b6) (w 0xeba05ac3c30062 0xd9405bc2f50cb2 0xe6419682430c86 0x12440d981bb0c72))) (q (q (w 0x198c2bb81ab0eba 0x10cc1ce85c10b4e 0xc7c05582fd08ca 0x18cc25b83c307e2) (w 0x20143978637016a 0x2da05dc0330c92 0x124431c86430486 0x15dc3ae830f06ca)) (q (w 0x169c331861f065a 0x2ac219846f05fa 0x5a400440b7863e 0x14c03780a9006a) (w 0x1dc3218495093e 0x17041ca84dd070e 0x2740798029016e 0xfc417e80bb012a)))) (q (q (q (w 0x12dc041846f0786 0x18cc09980ab100a 0xcc32481b1016a 0xafc0284029863e) (w 0xf4432180250c76 0x18cc099802909de 0xf0c1f882fd016a 0x960d880330c92)) (q (w 0x13407e40298cde 0x90c36e80830c72 0x11bc4028049029a 0x18f427b83c307e2) (w 0x146019864900ba 0x5ec082807b0c75 0x924397847f100e 0xc7c06680510c6e))) (q (q (w 0x49a028c0330c92 0x41440280c30292 0xc7c124872f08fe 0x17a029c0330c92) (w 0x15ec33085ed02fe 0x13dc12781830ac2 0xaa415e80250c7a 0x12417a863b0c6a)) (q (w 0xf0c1f882fd0ec2 0x9623780330c92 0x5f402684dd0a51 0x20c01282430c72) (w 0xfc44028133096e 0x18dc01986490786 0x14431a402580a6 0x9601286330052))))))) (q (q (q (q (q (q (w 0x41403d83ab0c75 0x1cbc23f805302f6 0x192418f80250c6e 0xa609d80258066) (w 0xc2c0bb8453029d 0x141a083430192 0x1a405e80b9000e 0x143c13582190262)) (q (w 0x2b415f86b10efa 0x1e82002c4f10906 0x13dc2f2852b0cfa 0xfd41e2863d0c5a) (w 0x100c20986330082 0x8c147851507e2 0x64428786e50d56 0x125c15f86b104be))) (q (q (w 0x18dc00284330c92 0x13c423087990906 0x84431c40058c82 0x9c043829f0956) (w 0x9941884007857a 0x19ac34085ef0ee2 0x93c27f86230c52 0xfc4003863d09ee)) (q (w 0x192424b806d0a2a 0x18dc0c984eb08c2 0x10cc002863b0906 0x9e27887990c82) (w 0x99c0b080430c41 0x18cc28682a90d8a 0x17e43fe87730956 0x13dc12785410af6)))) (q (q (q (w 0x106219819309d6 0xe1c02080070c79 0x18dc2308649092e 0x9c32184f10906) (w 0x18ec32084f10f32 0x1840d14005800a 0x19842f686730c4e 0x1f9c0c7400787e2)) (q (w 0xc4c26f82510b3a 0x15ec2e486550b3e 0xe1c1de8515000e 0x12003c49708da) (w 0xcda002c6410fca 0x12ac06e802783a6 0x18f423682cb0a1a 0x2401e80f28083))) (q (q (w 0x52c050807f0146 0x19042ec829b0c6a 0x1431f80010c66 0xf6002863f0f66) (w 0x1ffc31d81990081 0x10624b85170e7a 0x143409680230519 0x18ea024c6cf0a1e)) (q (w 0x12431e81990ac6 0x106324804100d2 0x1bcc15482eb00e5 0x12ac1b285990a1a) (w 0x1c5417c863b0c5e 0x1f40cc855b087e 0x125c28b846109ee 0x19c01e80430c92))))) (q (q (q (q (w 0x120c31b86f10082 0x18cc3cc864108fa 0x13c4002863f0002 0x13a40e987fc8087) (w 0xb840c486430956 0x342024c0e10096 0xaa4071812309be 0x18ec01384ab0a1a)) (q (w 0xf4021863d0092 0x145c24b804100ce 0x11f431b86f10c92 0x13c423087990906) (w 0x18fc32080010c66 0x2c04f4005800a 0x284376854d0012 0x1984339802b00fe))) (q (q (w 0x13741c583890c6a 0x1ecc14d85d90bbe 0x334035841b042e 0xf0c1f8851905fa) (w 0x22401a80088017 0x1540ab807f0142 0x176401b8635048a 0x18a013c28f0536)) (q (w 0x284004803700b6 0x4ca004c07f0546 0x2431c84a1048e 0x1a3420e8635026a) (w 0xbf401382b70bbe 0x19241e183f10a32 0x2600583650066 0x18dc321847f0fc5)))) (q (q (q (w 0x13dc0dc8391070e 0x146417e863d0f66 0xcc32483c307e2 0xe1c3f084488017) (w 0x12ac1d78643061e 0x1194055843309d6 0x2420180af0a16 0xfc41e186490016)) (q (w 0x1417e831f0066 0x1b3c0a98196804f 0x1f7a015c50f0596 0x6040b385c907ce) (w 0xeec07d815102c6 0x190c18c8101070e 0xac2018145028e 0x67a015c005063e))) (q (q (w 0xe1c17e83950206 0x3c21a40358776 0x69419680590886 0x170410485a70cc6) (w 0x13b424b846b0b76 0x136c2f68058801f 0x89c26487150c0e 0x25408886390bb2)) (q (w 0x59c1b2800f02f2 0xeec24b846b05fa 0x18d41fb83ed07ce 0x50c28b803507f2) (w 0x145c01a83f90c6a 0x514260819a806f 0x18d201ec005063e 0xfe4201816d0286)))))) (q (q (q (q (q (w 0x190c01a803707ce 0xac3248517007a 0xde013800505fa 0x48c31b80c109e1) (w 0x1f42ad862f0b32 0xf615584f70a2e 0xeec010872f0c6d 0x2ac0cd8643070e)) (q (w 0xaac01e8649022a 0x18f43d984f7049e 0xbf418f8027006e 0x13ac0924021800a) (w 0xde0cd8642804f 0x18f427b824f004e 0x18dc002831f0156 0x18ec27880930e5e))) (q (q (w 0x1401282fd0056 0x9e31d80210c7e 0x18e431a829d0d49 0xda015c071011e) (w 0x18f41278681070e 0x13ac21984970056 0xbd40a386a88057 0x13dc31e82bd0a1e)) (q (w 0x17ac2f786290056 0xc7c05580c70aee 0xae324849702be 0x190c26183bb0255) (w 0xbd40c884ab043a 0xaf429986090a1a 0x16431e85f30bde 0xbf426d84dd09ee)))) (q (q (q (w 0x6fc0794037892e 0x1a41dd8081001e 0x5140a383650c86 0xfdc0b681670806) (w 0x41c28283e707da 0x57c17e86290106 0x1c34161400f892e 0xfe40b68635028e)) (q (w 0x514008403d87ce 0x148c1dd86430336 0xbf40418107007a 0x18e42788461000a) (w 0xdc00785ef0242 0x125c01580c10c6e 0x13c423080270c92 0x8431f802502be))) (q (q (w 0x4ba007c0050c76 0x57c15f86b1005a 0x1418f81a9004a 0x14ba008c00f09e2) (w 0x13240798607012a 0xf9c0b383650102 0x145c1c383bb006a 0x1bc43218163092e)) (q (w 0x24c08681170c92 0x342788461000a 0x16ec2f580448043 0x6142a7808b0026) (w 0xeec18784c7030e 0x1be432184e9070e 0xc7c01080ab0866 0x13c4230800505fa))))) (q (q (q (q (w 0x4431f800d0c6e 0x1a5c004400d801e 0x18fc006800b0592 0x3600780050022) (w 0xf44007c0010c65 0x3e027800e8023 0xfc4004811f0729 0xe1c17e81410016)) (q (w 0xc3c23280010c66 0x190c1db84e90866 0x3dc00786410022 0x412004c011001e) (w 0x24c40280fd008e 0x9b4108863a8017 0x143c28681310956 0x18e436286370942))) (q (q (w 0x90c12686dd0492 0x3e004863f0016 0xa7c31a801d0c79 0xbc400c815b051e) (w 0x190c284817705ea 0x60a008c49100ca 0x18da009c1b1054a 0x93c0098521007e)) (q (w 0xaf431d863d09ee 0x4428782a9057e 0x49c1c184d1099e 0x18cc1c38805001e) (w 0x13c23e81370c86 0x2c21983b7079a 0x1482007c0090c7e 0x462198387039a)))) (q (q (q (w 0x44009c0290c85 0x3c320800b076e 0x18f412784f70552 0x18fc15f863b057a) (w 0x940a040118012 0x18fc00886330033 0x4600786410012 0x190400480190c7d)) (q (w 0x2340aa4019801e 0x18ec33b802d0806 0x18cc1db81e9036a 0x2c18784e905fa) (w 0x5ec32080090c7e 0x2e00c800f073e 0x18dc1248805003d 0x18fc1cf817b0016))) (q (q (w 0x64008800f0012 0x1904004863f0026 0x431f4009801e 0x18ea007c0250017) (w 0x554321802d03d2 0x18fc01288050336 0x13c404980010156 0x18cc002831f0c6e)) (q (w 0x243978009001a 0x26358863a8003 0xaa415e880904c1 0x93c27b80388023) (w 0x18f400482750166 0x190c1c3800b010e 0x4c43be40098c6e 0x2e439e826a8027)))))))) (q (q (q (q (q (w 0x1a1c00981770686 0x17ec3fe4013857e 0x192412782630afe 0xf8c0bb40198002) (w 0xa8415d82890a1e 0x18d400c863d057a 0xa9405981930036 0x12ac01180130c76)) (q (w 0x2c00086370012 0x1ed2004c64309d2 0x18f403a84f7049e 0x18d4017808f051e) (w 0x145400583870036 0x52009c0010c92 0x1ac413680b90262 0x18ec0ca82bf0d0e))) (q (q (w 0x2401f84330026 0x2c066800109d2 0x3c32083cd0c86 0x1e40a6810e8013) (w 0xc06c830b0c6a 0x1d6407a828f067e 0x33c0bb81a70192 0x1ac412f8515092e)) (q (w 0x244098826b020e 0x192415f826d0a1e 0xe1c00580cd0002 0x20c1fa40038c86) (w 0x14c42e481350ce6 0x170c1f8851502e6 0x2cc00580b10312 0x4324851509da)))) (q (q (q (w 0x4324849707e2 0x1a00ac63b0f32 0x43248637054a 0xfc43e940078c76) (w 0xfc24b80130a2a 0x13b406680010c92 0x19542e48673000e 0xc31d8015061a)) (q (w 0x190c1c380090f32 0xedc0078641079a 0x100c1b2816e8007 0x8242d483a5065a) (w 0xfdc22085eb0be6 0xbf41c3839507ce 0xdbc27180a6800f 0x39419680590232))) (q (q (w 0x14d42d38663074a 0x16ec2e285c10412 0x26431a8139000e 0xc43d6809b012e) (w 0x11ac27680b3070e 0x51c01d400785fa 0x26060850f01f2 0x192400480070c6d)) (q (w 0x4dc32083b70002 0x190c05984ed0022 0x2600580030276 0x179c2e485ed0ca5) (w 0x190400086490012 0xc09d8643026e 0x25c1fb84348013 0xe5435780590136))))) (q (q (q (q (w 0xe1c33085ed02f2 0x34c152400f85fa 0x964007857b0012 0xedc06680010c92) (w 0x4ec32181370c82 0x29428740098006 0x1abc0f340118212 0x26431e85750a66)) (q (w 0x15c2fa85f30136 0x76c090817d002e 0x87438680670c72 0x51c3b08083019e) (w 0xda41b7849702ba 0x44c17e846b065a 0xc430f830f0236 0xafc2e480110c6e))) (q (q (w 0x19241db800f0b46 0x4dc32086430002 0x18ec06680030276 0xafc287800b0012) (w 0xe00580090c76 0x125c0c480cb01d5 0xafc278826b0d62 0x1400580010c92)) (q (w 0x3c2e440098006 0xf0400086490bce 0x2431d8003000a 0xa942bd80068023) (w 0x94060800f0c6e 0xf04000864909e2 0x44004863b000a 0x632003c0030016)))) (q (q (w 0xc3423582fd092e 0x5c41f383650336 0x143c3628165010a 0x43248145078e) (w 0x190c00180050016 0xc0028025000e 0xcc32440038016 0xf5c00240018002)) (q (w 0x40a040058c82 0x340018633000a 0x30c66 0x0) (w 0x0 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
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
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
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
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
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
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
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
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  intro h26 h50 h63 h89 h92 h105 h113 h123 h124 h125 h128
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u113 := negOk (f:=f) (i:=113) (fun eq => h113 ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u114 := (R u50 Z2541 50)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R (R (R u121 (R (R (R Z2945 u89 89) u105 105) u113 113) 121) u123 123) u125 125)
  have u58 := (R u122 Z2946 122)
  have u126 := (R u124 (R u122 (R u121 Z2973 121) 122) 124)
  have u106 := (R u124 (R u122 (R u121 Z2975 121) 122) 124)
  have u90 := (R u124 (R u122 (R u121 Z2976 121) 122) 124)
  have u60 := (R u124 Z3052 124)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3903 u26 26) u90 90)
  have u67 := (R (R Z3904 u26 26) u90 90)
  have u33 := (R (R Z4020 u26 26) u90 90)
  have u97 := (R (R Z4021 u26 26) u90 90)
  have u39 := (R (R Z4023 u26 26) u90 90)
  have u103 := (R (R Z4024 u26 26) u90 90)
  have u42 := (R (R (R Z4025 u26 26) u90 90) u106 106)
  have u62 := (R (R (R Z4032 u26 26) u90 90) u126 126)
  have u127 := (R (R (R Z4033 u26 26) u63 63) u90 90)
  have good : Claims4 f s1564056 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z1128,(R (R Z2380 u106 106) u126 126),Z3823⟩,⟨(R u71 Z367 71),Z1487,Z2692,(R u71 Z367 71)⟩,⟨Z675,(R u50 (R u42 Z1729 42) 50),(R u62 (R Z3180 u58 58) 62),Z675⟩,⟨(R Z885 u26 26),Z2055,Z3578,(R Z885 u26 26)⟩⟩,⟨⟨(R u65 Z69 65),Z1187,Z2461,Z3868⟩,⟨Z467,Z1529,(R u62 (R u50 Z2771 50) 62),Z467⟩,⟨(R u7 Z725 7),Z1824,Z3321,(R u7 Z725 7)⟩,⟨Z948,Z2191,Z3652,Z948⟩⟩,⟨⟨Z184,Z1222,(R (R u50 Z2565 50) u58 58),(R (R Z4022 u26 26) u90 90)⟩,⟨Z529,(R u127 Z1588 127),Z2880,Z529⟩,⟨Z775,(R u101 Z1892 101),Z3382,Z775⟩,⟨Z995,Z2232,Z3712,Z995⟩⟩,⟨⟨(R u7 Z305 7),Z1364,Z2647,(R u7 Z305 7)⟩,⟨Z569,Z1623,(R u57 Z2926 57),Z569⟩,⟨Z801,(R u101 Z1940 101),Z3469,Z801⟩,⟨Z1092,(R u101 Z2311 101),Z3760,Z1092⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R u7 Z1146 7),(R (R Z2406 u39 39) u63 63),Z3828⟩,⟨Z386,(R Z1497 u125 125),Z2722,Z386⟩,⟨Z685,(R (R (R Z1762 u97 97) u106 106) u114 114),(R u127 Z3257 127),Z685⟩,⟨Z917,(R u57 (R u42 Z2070 42) 57),Z3591,Z917⟩⟩,⟨⟨Z141,Z1199,(R Z2482 u128 128),Z3876⟩,⟨Z493,Z1553,(R (R Z2804 u114 114) u126 126),Z493⟩,⟨(R u71 Z742 71),Z1842,Z3325,(R u71 Z742 71)⟩,⟨Z961,Z2201,Z3658,Z961⟩⟩,⟨⟨(R Z188 u67 67),Z1226,Z2615,(R (R Z4030 u26 26) u90 90)⟩,⟨(R Z541 u67 67),(R u127 Z1592 127),Z2885,(R Z541 u67 67)⟩,⟨Z780,(R u37 Z1906 37),Z3390,Z780⟩,⟨(R Z1020 u92 92),Z2254,Z3718,(R Z1020 u92 92)⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z1384,Z2657,(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,⟨Z576,Z1629,(R u57 Z3013 57),Z576⟩,⟨Z811,Z2023,Z3509,Z811⟩,⟨Z1103,(R u42 Z2330 42),Z3764,Z1103⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u71 Z1167 71),(R u127 Z2418 127),Z3835⟩,⟨(R u65 Z424 65),Z1503,Z2753,(R u65 Z424 65)⟩,⟨Z701,(R (R (R Z1787 u3 3) u33 33) u39 39),(R (R u127 (R Z3261 u125 125) 127) u128 128),Z701⟩,⟨Z924,(R u42 Z2126 42),Z3615,Z924⟩⟩,⟨⟨Z161,Z1209,(R Z2487 u128 128),Z3881⟩,⟨Z500,Z1558,(R u127 Z2834 127),Z500⟩,⟨(R u71 Z749 71),Z1865,Z3333,(R u71 Z749 71)⟩,⟨Z970,(R (R Z2219 u105 105) u123 123),Z3666,Z970⟩⟩,⟨⟨(R Z272 u5 5),(R u57 Z1250 57),Z2627,Z4106⟩,⟨Z548,(R u127 Z1598 127),(R Z2911 u128 128),Z548⟩,⟨Z790,(R u37 Z1911 37),Z3430,Z790⟩,⟨Z1032,(R u124 Z2259 124),Z3724,Z1032⟩⟩,⟨⟨(R u7 Z341 7),Z1399,Z2666,(R u7 Z341 7)⟩,⟨(R Z597 u92 92),(R (R Z1654 u92 92) u128 128),(R (R u124 (R (R Z3103 u92 92) u123 123) 124) u128 128),(R Z597 u92 92)⟩,⟨(R u65 Z840 65),Z2031,Z3527,(R u65 Z840 65)⟩,⟨Z1109,(R u62 (R u42 Z2341 42) 62),Z3780,Z1109⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u71 Z1174 71),Z2435,Z3841⟩,⟨(R u42 Z453 42),(R u62 Z1515 62),(R u50 Z2766 50),(R u42 Z453 42)⟩,⟨(R u7 Z714 7),(R (R (R Z1813 u67 67) u97 97) u103 103),(R u62 Z3280 62),(R u7 Z714 7)⟩,⟨Z935,(R (R u42 Z2141 42) u58 58),Z3619,Z935⟩⟩,⟨⟨Z180,Z1215,(R u57 Z2499 57),(R (R Z3999 u26 26) u90 90)⟩,⟨(R Z519 u3 3),Z1581,(R u127 Z2850 127),(R Z519 u3 3)⟩,⟨Z765,Z1869,Z3353,Z765⟩,⟨Z980,(R u42 Z2224 42),Z3690,Z980⟩⟩,⟨⟨Z289,Z1341,(R (R Z2642 u113 113) u123 123),Z289⟩,⟨Z558,Z1610,(R u57 Z2922 57),Z558⟩,⟨Z797,(R u101 Z1934 101),Z3437,Z797⟩,⟨Z1058,(R Z2271 u106 106),Z3756,Z1058⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z1416 u26 26) u60 60),(R u124 Z2681 124),(R u71 Z361 71)⟩,⟨Z631,Z1712,(R u62 Z3161 62),Z631⟩,⟨(R u50 Z868 50),Z2050,Z3572,(R u50 Z868 50)⟩,⟨Z1123,(R u62 (R u42 Z2348 42) 62),Z3786,Z1123⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u7 Z1135 7),Z2382,Z3824⟩,⟨(R u71 Z368 71),(R Z1494 u89 89),(R u124 Z2693 124),(R u71 Z368 71)⟩,⟨Z678,(R u50 (R u42 Z1732 42) 50),(R u62 (R Z3181 u58 58) 62),Z678⟩,⟨Z891,Z2056,Z3579,Z891⟩⟩,⟨⟨(R u65 Z70 65),Z1191,Z2462,Z3873⟩,⟨Z477,Z1534,Z2783,Z477⟩,⟨(R u71 Z736 71),Z1830,Z3322,(R u71 Z736 71)⟩,⟨Z950,Z2192,Z3653,Z950⟩⟩,⟨⟨Z185,Z1223,(R (R u50 Z2567 50) u58 58),(R (R Z4026 u26 26) u90 90)⟩,⟨Z531,(R u127 Z1589 127),Z2881,Z531⟩,⟨Z776,(R u101 Z1901 101),Z3384,Z776⟩,⟨Z996,(R u42 Z2234 42),Z3713,Z996⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z1365,(R u50 Z2648 50),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,⟨Z570,Z1624,(R u57 Z2927 57),Z570⟩,⟨Z802,Z1957,Z3495,Z802⟩,⟨Z1098,(R u101 Z2317 101),Z3761,Z1098⟩⟩⟩,⟨⟨⟨Z35,(R u7 Z1149 7),(R (R Z2408 u39 39) u63 63),Z3829⟩,⟨(R u1 Z389 1),(R (R Z1498 u89 89) u125 125),(R u101 Z2729 101),(R u1 Z389 1)⟩,⟨Z696,(R (R (R Z1763 u97 97) u106 106) u114 114),(R (R u127 (R (R Z3258 u123 123) u125 125) 127) u128 128),Z696⟩,⟨Z919,(R u57 (R u42 Z2074 42) 57),Z3610,Z919⟩⟩,⟨⟨Z156,Z1200,(R Z2484 u128 128),Z3877⟩,⟨Z496,Z1554,Z2806,Z496⟩,⟨(R u71 Z745 71),Z1843,Z3327,(R u71 Z745 71)⟩,⟨(R Z966 u67 67),Z2203,Z3661,(R Z966 u67 67)⟩⟩,⟨⟨(R Z191 u67 67),Z1227,Z2616,Z4042⟩,⟨(R Z545 u67 67),(R u127 Z1594 127),(R Z2907 u128 128),(R Z545 u67 67)⟩,⟨Z785,(R u37 Z1907 37),Z3399,Z785⟩,⟨(R Z1021 u92 92),(R u124 Z2255 124),Z3719,(R Z1021 u92 92)⟩⟩,⟨⟨Z334,(R (R (R Z1389 u89 89) u92 92) u123 123),(R u50 Z2659 50),Z334⟩,⟨Z579,Z1630,(R u57 Z3014 57),Z579⟩,⟨(R u1 Z814 1),Z2025,Z3510,(R u1 Z814 1)⟩,⟨Z1106,(R u62 Z2332 62),Z3775,Z1106⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u71 Z1169 71),(R u127 Z2420 127),Z3837⟩,⟨(R (R Z436 u89 89) u105 105),(R u62 Z1504 62),(R u62 Z2755 62),(R (R Z436 u89 89) u105 105)⟩,⟨Z702,(R (R (R Z1788 u3 3) u33 33) u39 39),(R u127 (R (R Z3263 u123 123) u125 125) 127),Z702⟩,⟨Z926,(R u42 Z2135 42),Z3616,Z926⟩⟩,⟨⟨(R Z164 u3 3),Z1210,(R u57 (R u50 Z2490 50) 57),(R (R Z3942 u26 26) u90 90)⟩,⟨Z503,Z1559,(R u127 Z2837 127),Z503⟩,⟨(R u71 Z751 71),Z1866,Z3337,(R u71 Z751 71)⟩,⟨Z972,(R (R Z2220 u105 105) u123 123),Z3668,Z972⟩⟩,⟨⟨Z285,(R u57 Z1251 57),Z2630,Z4142⟩,⟨Z549,Z1606,(R u57 Z2919 57),Z549⟩,⟨Z791,(R u37 Z1912 37),Z3432,Z791⟩,⟨Z1041,(R u124 Z2266 124),Z3750,Z1041⟩⟩,⟨⟨(R u7 Z343 7),Z1400,(R u124 Z2678 124),(R u7 Z343 7)⟩,⟨(R Z598 u92 92),(R (R Z1655 u92 92) u128 128),(R u62 (R u57 Z3110 57) 62),(R Z598 u92 92)⟩,⟨(R u65 Z849 65),(R Z2033 u39 39),Z3528,(R u65 Z849 65)⟩,⟨Z1112,(R u42 Z2342 42),Z3782,Z1112⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u71 Z1175 71),Z2456,Z3854⟩,⟨(R u42 Z455 42),(R u62 Z1516 62),(R u62 Z2767 62),(R u42 Z455 42)⟩,⟨(R u7 Z719 7),(R (R (R Z1814 u67 67) u97 97) u103 103),Z3284,(R u7 Z719 7)⟩,⟨(R Z943 u3 3),(R (R u42 Z2142 42) u58 58),Z3620,(R Z943 u3 3)⟩⟩,⟨⟨Z181,Z1217,(R u57 Z2503 57),(R (R Z4017 u26 26) u90 90)⟩,⟨Z522,Z1582,(R Z2855 u103 103),Z522⟩,⟨Z770,Z1870,Z3372,Z770⟩,⟨Z984,(R u42 Z2225 42),Z3707,Z984⟩⟩,⟨⟨Z290,Z1349,(R Z2643 u113 113),Z290⟩,⟨Z560,Z1614,(R u57 Z2923 57),Z560⟩,⟨Z798,(R u101 Z1937 101),Z3439,Z798⟩,⟨(R Z1072 u69 69),(R u37 Z2278 37),Z3757,(R Z1072 u69 69)⟩⟩,⟨⟨(R u71 Z364 71),Z1469,(R u124 Z2682 124),(R u71 Z364 71)⟩,⟨Z635,(R u42 Z1723 42),(R u62 Z3167 62),Z635⟩,⟨(R u50 Z871 50),Z2052,Z3574,(R u50 Z871 50)⟩,⟨Z1125,Z2359,Z3789,Z1125⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u7 Z1137 7),Z2383,Z3826⟩,⟨(R u71 Z369 71),(R (R Z1495 u89 89) u125 125),(R Z2696 u114 114),(R u71 Z369 71)⟩,⟨Z679,Z1751,(R u62 (R Z3183 u58 58) 62),Z679⟩,⟨Z902,Z2057,Z3583,Z902⟩⟩,⟨⟨(R u65 Z71 65),Z1193,Z2466,Z3874⟩,⟨(R (R Z490 u90 90) u106 106),Z1540,Z2795,(R (R Z490 u90 90) u106 106)⟩,⟨(R u71 Z739 71),Z1834,Z3323,(R u71 Z739 71)⟩,⟨Z952,Z2193,Z3654,Z952⟩⟩,⟨⟨Z186,Z1224,Z2594,(R (R Z4027 u26 26) u90 90)⟩,⟨Z535,Z1590,Z2883,Z535⟩,⟨Z777,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),Z3385,Z777⟩,⟨(R Z1017 u92 92),(R u42 Z2236 42),Z3715,(R Z1017 u92 92)⟩⟩,⟨⟨(R u71 Z320 71),Z1366,(R u50 Z2650 50),(R u71 Z320 71)⟩,⟨Z571,Z1627,(R u57 Z2928 57),Z571⟩,⟨Z803,Z2011,Z3501,Z803⟩,⟨Z1100,(R (R Z2325 u105 105) u125 125),Z3762,Z1100⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u71 Z1163 71),(R u127 Z2411 127),Z3830⟩,⟨(R u65 Z415 65),(R (R Z1499 u89 89) u125 125),(R u101 Z2742 101),(R u65 Z415 65)⟩,⟨Z699,Z1765,(R (R u127 (R (R Z3259 u123 123) u125 125) 127) u128 128),Z699⟩,⟨Z921,(R u57 Z2076 57),Z3613,Z921⟩⟩,⟨⟨Z157,Z1202,(R Z2485 u128 128),Z3878⟩,⟨Z497,Z1555,Z2807,Z497⟩,⟨(R u71 Z746 71),Z1844,Z3328,(R u71 Z746 71)⟩,⟨(R Z968 u67 67),Z2205,Z3663,(R Z968 u67 67)⟩⟩,⟨⟨(R Z269 u5 5),Z1228,Z2618,Z4045⟩,⟨Z546,(R u127 Z1595 127),(R Z2909 u128 128),Z546⟩,⟨Z787,(R u37 Z1909 37),Z3420,Z787⟩,⟨(R Z1022 u92 92),(R u124 Z2257 124),Z3721,(R Z1022 u92 92)⟩⟩,⟨⟨(R u7 Z337 7),(R (R (R Z1390 u89 89) u92 92) u123 123),(R u50 Z2660 50),(R u7 Z337 7)⟩,⟨(R Z593 u92 92),Z1631,(R u57 Z3015 57),(R Z593 u92 92)⟩,⟨(R u1 Z827 1),Z2028,Z3514,(R u1 Z827 1)⟩,⟨Z1107,(R u62 (R u42 Z2335 42) 62),Z3776,Z1107⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u71 Z1171 71),(R u127 Z2427 127),Z3839⟩,⟨Z440,(R u62 Z1509 62),(R u62 (R u50 Z2758 50) 62),Z440⟩,⟨Z704,(R (R (R Z1791 u3 3) u33 33) u39 39),(R u62 Z3278 62),Z704⟩,⟨Z930,(R (R u42 Z2138 42) u58 58),Z3617,Z930⟩⟩,⟨⟨Z178,Z1212,(R u57 (R u50 Z2493 50) 57),(R (R Z3962 u26 26) u90 90)⟩,⟨Z509,(R Z1579 u63 63),(R u127 Z2841 127),Z509⟩,⟨Z758,Z1867,Z3339,Z758⟩,⟨Z973,(R (R Z2222 u105 105) u123 123),Z3670,Z973⟩⟩,⟨⟨Z287,(R u57 Z1253 57),Z2639,Z287⟩,⟨Z552,Z1608,(R u57 Z2920 57),Z552⟩,⟨Z794,(R u37 Z1915 37),Z3433,Z794⟩,⟨Z1051,(R u124 Z2268 124),Z3752,Z1051⟩⟩,⟨⟨(R u7 Z344 7),Z1402,Z2679,(R u7 Z344 7)⟩,⟨(R Z621 u5 5),(R (R Z1657 u92 92) u128 128),(R u62 (R u57 Z3111 57) 62),(R Z621 u5 5)⟩,⟨(R (R Z859 u89 89) u113 113),(R Z2035 u39 39),Z3534,(R (R Z859 u89 89) u113 113)⟩,⟨Z1115,(R u62 Z2345 62),Z3783,Z1115⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z1182,Z2458,Z3861⟩,⟨(R u42 Z458 42),(R u62 Z1520 62),(R u62 Z2768 62),(R u42 Z458 42)⟩,⟨(R u7 Z720 7),(R (R (R Z1817 u67 67) u97 97) u103 103),Z3318,(R u7 Z720 7)⟩,⟨Z945,(R (R u42 Z2143 42) u58 58),Z3644,Z945⟩⟩,⟨⟨Z182,Z1220,(R (R u50 Z2562 50) u58 58),(R (R Z4018 u26 26) u90 90)⟩,⟨Z523,(R u127 Z1583 127),Z2859,Z523⟩,⟨Z771,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),Z3373,Z771⟩,⟨Z992,(R u42 Z2227 42),Z3708,Z992⟩⟩,⟨⟨Z293,Z1362,(R (R Z2644 u113 113) u123 123),Z293⟩,⟨Z564,Z1616,(R u57 Z2924 57),Z564⟩,⟨Z799,(R u101 Z1938 101),Z3443,Z799⟩,⟨(R Z1075 u69 69),(R u37 Z2291 37),Z3758,(R Z1075 u69 69)⟩⟩,⟨⟨(R u71 Z365 71),Z1470,(R u124 Z2690 124),(R u71 Z365 71)⟩,⟨(R Z647 u69 69),(R u50 (R u42 Z1726 42) 50),(R u62 Z3168 62),(R Z647 u69 69)⟩,⟨(R u50 Z877 50),Z2053,Z3575,(R u50 Z877 50)⟩,⟨Z1126,Z2370,Z3801,Z1126⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u7 Z1143 7),Z2389,Z3827⟩,⟨(R u71 Z370 71),(R (R Z1496 u89 89) u125 125),(R u37 Z2719 37),(R u71 Z370 71)⟩,⟨Z682,(R (R (R Z1759 u97 97) u106 106) u114 114),(R u62 (R Z3184 u58 58) 62),Z682⟩,⟨(R (R Z915 u90 90) u114 114),(R u57 (R u42 Z2067 42) 57),Z3589,(R (R Z915 u90 90) u114 114)⟩⟩,⟨⟨Z87,Z1197,Z2468,Z3875⟩,⟨(R (R Z491 u90 90) u106 106),(R (R Z1551 u90 90) u126 126),(R (R Z2800 u114 114) u126 126),(R (R Z491 u90 90) u106 106)⟩,⟨(R u71 Z740 71),Z1839,Z3324,(R u71 Z740 71)⟩,⟨Z958,Z2194,Z3656,Z958⟩⟩,⟨⟨Z187,Z1225,Z2601,(R (R Z4029 u26 26) u90 90)⟩,⟨(R Z540 u67 67),Z1591,Z2884,(R Z540 u67 67)⟩,⟨Z778,Z1905,Z3386,Z778⟩,⟨(R Z1018 u92 92),(R u42 Z2238 42),Z3716,(R Z1018 u92 92)⟩⟩,⟨⟨(R u71 Z321 71),Z1367,(R u50 Z2651 50),(R u71 Z321 71)⟩,⟨Z572,Z1628,(R (R u57 Z2929 57) u58 58),Z572⟩,⟨Z804,Z2022,Z3508,Z804⟩,⟨Z1102,Z2329,Z3763,Z1102⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u71 Z1165 71),(R u127 Z2414 127),Z3833⟩,⟨(R u65 Z418 65),Z1500,(R (R Z2748 u113 113) u125 125),(R u65 Z418 65)⟩,⟨Z700,Z1773,(R (R u127 (R (R Z3260 u123 123) u125 125) 127) u128 128),Z700⟩,⟨Z922,(R u57 Z2080 57),Z3614,Z922⟩⟩,⟨⟨Z158,Z1208,(R Z2486 u128 128),Z3879⟩,⟨Z499,Z1556,(R (R Z2832 u39 39) u63 63),Z499⟩,⟨(R u71 Z748 71),Z1853,Z3331,(R u71 Z748 71)⟩,⟨(R Z969 u67 67),(R (R Z2217 u105 105) u123 123),Z3665,(R Z969 u67 67)⟩⟩,⟨⟨(R Z270 u5 5),(R u57 Z1248 57),Z2626,Z4072⟩,⟨Z547,(R u127 Z1597 127),(R Z2910 u128 128),Z547⟩,⟨Z788,(R u37 Z1910 37),Z3427,Z788⟩,⟨Z1028,Z2258,Z3722,Z1028⟩⟩,⟨⟨(R u7 Z340 7),(R (R (R Z1391 u89 89) u92 92) u123 123),(R u50 Z2663 50),(R u7 Z340 7)⟩,⟨(R Z596 u92 92),Z1632,(R u124 (R u122 Z3092 122) 124),(R Z596 u92 92)⟩,⟨(R u1 Z830 1),Z2030,Z3515,(R u1 Z830 1)⟩,⟨Z1108,(R u42 Z2340 42),Z3778,Z1108⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u71 Z1172 71),(R Z2430 u103 103),Z3840⟩,⟨(R u42 Z444 42),(R u62 Z1510 62),(R u62 (R u50 Z2764 50) 62),(R u42 Z444 42)⟩,⟨(R u7 Z713 7),Z1799,(R u62 Z3279 62),(R u7 Z713 7)⟩,⟨Z932,(R (R u42 Z2140 42) u58 58),Z3618,Z932⟩⟩,⟨⟨Z179,Z1213,(R u57 (R u50 Z2497 50) 57),(R (R Z3981 u26 26) u90 90)⟩,⟨(R Z514 u3 3),Z1580,(R u127 Z2843 127),(R Z514 u3 3)⟩,⟨Z764,Z1868,Z3351,Z764⟩,⟨Z976,Z2223,Z3689,Z976⟩⟩,⟨⟨Z288,(R u57 Z1254 57),(R (R Z2641 u113 113) u123 123),Z288⟩,⟨Z557,Z1609,(R u57 Z2921 57),Z557⟩,⟨Z795,(R u101 Z1932 101),Z3434,Z795⟩,⟨Z1054,(R u124 Z2269 124),Z3754,Z1054⟩⟩,⟨⟨Z360,Z1411,Z2680,Z360⟩,⟨Z628,(R (R Z1658 u92 92) u128 128),(R u62 (R u57 Z3112 57) 62),Z628⟩,⟨Z864,Z2048,Z3547,Z864⟩,⟨Z1120,(R u62 (R u42 Z2346 42) 62),Z3784,Z1120⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z1184,Z2460,Z3866⟩,⟨(R Z461 u26 26),Z1528,(R u62 (R u50 Z2770 50) 62),(R Z461 u26 26)⟩,⟨(R u7 Z722 7),Z1818,Z3319,(R u7 Z722 7)⟩,⟨Z947,Z2170,Z3651,Z947⟩⟩,⟨⟨Z183,Z1221,(R (R u50 Z2563 50) u58 58),(R (R Z4019 u26 26) u90 90)⟩,⟨Z525,(R u127 Z1586 127),Z2862,Z525⟩,⟨Z774,(R u101 Z1891 101),Z3380,Z774⟩,⟨Z994,Z2230,Z3710,Z994⟩⟩,⟨⟨(R Z298 u69 69),Z1363,(R (R Z2646 u113 113) u123 123),(R Z298 u69 69)⟩,⟨Z568,Z1617,(R u57 Z2925 57),Z568⟩,⟨Z800,(R u101 Z1939 101),Z3458,Z800⟩,⟨Z1076,(R u101 Z2304 101),Z3759,Z1076⟩⟩,⟨⟨(R u71 Z366 71),Z1471,(R u124 Z2691 124),(R u71 Z366 71)⟩,⟨Z652,(R u42 Z1727 42),(R u62 (R Z3179 u58 58) 62),Z652⟩,⟨(R u50 Z880 50),Z2054,Z3577,(R u50 Z880 50)⟩,⟨Z1127,(R (R Z2376 u106 106) u126 126),Z3820,Z1127⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
