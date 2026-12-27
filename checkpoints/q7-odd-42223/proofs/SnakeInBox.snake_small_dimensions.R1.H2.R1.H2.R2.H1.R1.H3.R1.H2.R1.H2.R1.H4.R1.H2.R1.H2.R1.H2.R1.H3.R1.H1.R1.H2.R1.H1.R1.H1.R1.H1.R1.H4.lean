import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s2296181 : Store4 := (node (node (node (node (node (lf 1161964988953313284) (lf 13691846853) (lf 136355549880520) (lf 3187075)) (node (lf 99516339658901) (lf 101553310987325458780586000) (lf 2039929) (lf 136349911810076)) (node (lf 29140078338053) (lf 136903762043081) (lf 3162383) (lf 15033172035)) (node (lf 3557187605) (lf 53332690001951) (lf 3260753) (lf 16912449638))) (node (node (lf 110511187435657) (lf 99135754527527676485877768) (lf 68727060930605) (lf 10200743943)) (node (lf 10805780617) (lf 48933972254741) (lf 8523833403) (lf 136350717116456)) (node (lf 15570698409) (lf 1794139) (lf 3178789) (lf 138551887888456)) (node (lf 171527303921688) (lf 12986944728738332016672) (lf 3539287) (lf 171527303921688))) (node (node (lf 1687696) (lf 1794255) (lf 69826572574823) (lf 1032199)) (node (lf 85837127663780156267462668) (lf 12618104422856315822162) (lf 1720444884832141406) (lf 138550008840236)) (node (lf 90673421238059478307602444) (lf 53332555767837) (lf 3473717) (lf 16912449615)) (node (lf 68723570745373) (lf 1603340847750348836) (lf 3506533) (lf 68723570745373))) (node (node (lf 1220629) (lf 663631) (lf 9445818464107209818288) (lf 136349643374616)) (node (lf 53328528777233) (lf 66526963769429) (lf 3187075) (lf 548922)) (node (lf 62125695672337) (lf 123709890928797) (lf 3375433) (lf 136353804124246)) (node (lf 2105505) (lf 66527500754985) (lf 3506545) (lf 2105505)))) (node (node (node (lf 4630814725) (lf 98530627489893313900199942) (lf 7449960491) (lf 3416479)) (node (lf 98966516727957) (lf 132506252353737) (lf 140754200363224) (lf 98967321215016)) (node (lf 10773348923201055662084) (lf 136904298930389) (lf 3293455) (lf 16643981379)) (node (lf 3557072917) (lf 105784551419033653416149022) (lf 3342675) (lf 16107159664))) (node (node (lf 24740957921293) (lf 128107668906121) (lf 59930162339885) (lf 12080021511)) (node (lf 32437673631771) (lf 12544182333624451366932) (lf 1711436586065690716) (lf 11543199788)) (node (lf 32438747504683) (lf 14967087323) (lf 3522857) (lf 14362001487)) (node (lf 11585104750433446281242) (lf 9445746397716005191888) (lf 3342687) (lf 11585104750433446281242))) (node (node (lf 5436088337) (lf 5436448781) (lf 1958094) (lf 98966247473176)) (node (lf 121508719730829) (lf 1777753) (lf 141304224751857) (lf 109963242962996)) (node (lf 1062952877965025420) (lf 68725718556749) (lf 3227961) (lf 117661971955796)) (node (lf 12684992669) (lf 13208400242012188368966) (lf 3424615) (lf 12684992669))) (node (node (lf 29139004465171) (lf 1712335) (lf 974931) (lf 94568469331996)) (node (lf 10805813401) (lf 66526426865689) (lf 3285391) (lf 14227767354)) (node (lf 11879686289) (lf 139103053717709) (lf 3490121) (lf 15033221216)) (node (lf 581699) (lf 62129454227497) (lf 3424627) (lf 581699)))) (node (node (node (lf 581639) (lf 14362984647) (lf 68727060930667) (lf 3539325)) (node (lf 1761433) (lf 5839167571) (lf 140754200363224) (lf 11274936360)) (node (lf 26940786663461) (lf 136903762026649) (lf 3490073) (lf 13893173320)) (node (lf 1540277) (lf 1843297) (lf 3473749) (lf 1540277))) (node (node (lf 95118293082253) (lf 8560262142083443769480) (lf 132507057627309) (lf 14227767303)) (node (lf 1278107) (lf 120960776315076) (lf 1711436585126035516) (lf 13892943916)) (node (lf 26941055131685) (lf 1810525) (lf 3457325) (lf 819279)) (node (lf 33539064504349) (lf 9445746397715736690848) (lf 3473761) (lf 33539064504349))) (node (node (lf 11879456905) (lf 14027432133) (lf 13577312605488510992432) (lf 10201194520)) (node (lf 8117414157133615890572) (lf 48934106603545) (lf 17249050865) (lf 117659824472116)) (node (lf 7449468971) (lf 123709890978005) (lf 3350935) (lf 131955623329876)) (node (lf 139100905971885) (lf 62129454243941) (lf 3457387) (lf 139100905971885))) (node (node (lf 29139004497941) (lf 1712209) (lf 679987) (lf 109961632350236)) (node (lf 10805780625) (lf 66526426767385) (lf 3449251) (lf 835642)) (node (lf 132503030800529) (lf 8265136760400524181660) (lf 3260747) (lf 15033417824)) (node (lf 55530505183301) (lf 66528037642313) (lf 3252619) (lf 55530505183301)))) (node (node (node (lf 40134926082057) (lf 40136939708425) (lf 68727060930661) (lf 3441023)) (node (lf 1677893641) (lf 5839151123) (lf 8389615707) (lf 123156577386536)) (node (lf 2751782921) (lf 136903761928345) (lf 3522845) (lf 13422592072)) (node (lf 3557105689) (lf 53332690018385) (lf 3408215) (lf 3557105689))) (node (node (lf 647199) (lf 876623) (lf 138554371571884) (lf 835591)) (node (lf 51129237020685) (lf 120960574849172) (lf 1153060608667254972) (lf 11543543852)) (node (lf 59927477723173) (lf 68725718605909) (lf 3260721) (lf 16107044943)) (node (lf 68723570860061) (lf 1603340847951945796) (lf 3375461) (lf 68723570860061))) (node (node (lf 7674638256168252833928) (lf 13758931085) (lf 132507057856689) (lf 123155503644696)) (node (lf 18144022470681) (lf 66526426882121) (lf 17249018081) (lf 131953475846196)) (node (lf 26941189365801) (lf 121510733455517) (lf 3227973) (lf 123159664394326)) (node (lf 1548465) (lf 66528037642343) (lf 3408241) (lf 1548465))) (node (node (lf 29139004465157) (lf 53331750395921) (lf 8121147479) (lf 123155772080156)) (node (lf 29140078370853) (lf 119311441764505) (lf 3178761) (lf 1032250)) (node (lf 3557187603) (lf 1826911) (lf 3457357) (lf 16912449636)) (node (lf 55531042086981) (lf 136905372803273) (lf 3449251) (lf 55531042086981))))) (node (node (node (node (lf 4630585349) (lf 14228750533) (lf 131957033337000) (lf 3219847)) (node (lf 117108525703317) (lf 101553901283135817486237712) (lf 8121147481) (lf 138548935098396)) (node (lf 55528894341157) (lf 119311441666201) (lf 3211535) (lf 819267)) (node (lf 29140480991253) (lf 69825498701855) (lf 3342673) (lf 1032294))) (node (node (lf 110512261177481) (lf 99135754527527676485861384) (lf 62129722466349) (lf 10469212167)) (node (lf 119307817394325) (lf 51132995510293) (lf 8255266875) (lf 138549740404776)) (node (lf 15570641032) (lf 6241869907) (lf 3162407) (lf 13422805064)) (node (lf 171531867324440) (lf 12986944727638820388896) (lf 3359067) (lf 171531867324440))) (node (node (lf 1187857) (lf 14631420108) (lf 69826572574767) (lf 85772107743256)) (node (lf 85837127663781805736230924) (lf 12618104419557713788998) (lf 1720444884832075870) (lf 11543756844)) (node (lf 130304812884109) (lf 68725987057741) (lf 3506485) (lf 16913129596)) (node (lf 12685058221) (lf 13134568226422339960868) (lf 3539301) (lf 12685058221))) (node (node (lf 15944596496403) (lf 647239) (lf 9445818464106941382832) (lf 138548666662936)) (node (lf 53328528744465) (lf 53332287332377) (lf 3195139) (lf 13422362682)) (node (lf 11215841098488869093392) (lf 139103322218701) (lf 3408201) (lf 138552827412566)) (node (lf 17248526513) (lf 57731273269289) (lf 3539313) (lf 17248526513)))) (node (node (node (lf 78582687194285503361908741) (lf 98531217785703672605851654) (lf 13355992209000642732074) (lf 3441021)) (node (lf 116558702772373) (lf 123709085524113) (lf 17181909224) (lf 11274764328)) (node (lf 56628003282983) (lf 123709622493337) (lf 3326223) (lf 16912449603)) (node (lf 33538661720085) (lf 123710025195735) (lf 3375445) (lf 138555109113976))) (node (node (lf 24740957888517) (lf 8560262142083443769540) (lf 110016382146554406048989228) (lf 475143)) (node (lf 32437539397651) (lf 12544200348022960848916) (lf 1711436586065690684) (lf 11543273516)) (node (lf 58827831877675) (lf 14832853147) (lf 3195179) (lf 14362992726)) (node (lf 11585104750433446215706) (lf 8302034753247350751392) (lf 3375457) (lf 11585104750433446215706))) (node (node (lf 5436219409) (lf 6241755205) (lf 1974385) (lf 10201022488)) (node (lf 6936696433977169445004) (lf 53332287348821) (lf 141304224751841) (lf 12080242740)) (node (lf 1062952877965025420) (lf 51132995575837) (lf 3277113) (lf 123159530176596)) (node (lf 16980091053) (lf 13208400242012188368934) (lf 3457383) (lf 16980091053))) (node (node (lf 46731190509587) (lf 1695943) (lf 974899) (lf 98966515908636)) (node (lf 123705863938201) (lf 66526963769417) (lf 3326211) (lf 14362001466)) (node (lf 16174686381) (lf 139103053717661) (lf 3162443) (lf 131956428636256)) (node (lf 680003) (lf 66527500738633) (lf 3473779) (lf 680003)))) (node (node (node (lf 1122313) (lf 1646665) (lf 62129722712109) (lf 3359103)) (node (lf 1753240) (lf 6107603027) (lf 140754200363224) (lf 13892911144)) (node (lf 2751782949) (lf 136904298930377) (lf 3522841) (lf 116561655005256)) (node (lf 12617949332) (lf 53332690051161) (lf 3490133) (lf 12617949332))) (node (node (lf 112160656195725) (lf 8560262142083443753096) (lf 139104127393965) (lf 14362001415)) (node (lf 1786011) (lf 990910679573102740) (lf 140754468831452) (lf 116559775957036)) (node (lf 59926403964965) (lf 53332555817045) (lf 3522861) (lf 1695844)) (node (lf 68723570860085) (lf 9445746396616225063072) (lf 3490145) (lf 68723570860085))) (node (node (lf 14026940553) (lf 14832771277) (lf 13577312605488242360368) (lf 13892780056)) (node (lf 6375612447) (lf 53332287348809) (lf 17249050849) (lf 123157382692916)) (node (lf 7449468967) (lf 139103322218715) (lf 3547567) (lf 136353669906516)) (node (lf 139100905971869) (lf 66527500755045) (lf 3309933) (lf 139100905971869))) (node (node (lf 46731190542357) (lf 53331750395977) (lf 1666398940255895602) (lf 13892812828)) (node (lf 123705863905425) (lf 123709622509781) (lf 3514795) (lf 16107044922)) (node (lf 16174686353) (lf 9298167940976811344028) (lf 3293515) (lf 835684)) (node (lf 55531042054213) (lf 66528037642281) (lf 3375481) (lf 55531042054213)))) (node (node (node (lf 79790579942186610048679940) (lf 57729796874309) (lf 62129722662989) (lf 3473791)) (node (lf 10330573015638421438472) (lf 102157552558725185994768402) (lf 8389615675) (lf 11275108392)) (node (lf 3288670245) (lf 8265118743802991411352) (lf 3178785) (lf 13422608456)) (node (lf 8120606761) (lf 53332555735073) (lf 3424599) (lf 8120606761))) (node (node (lf 647215) (lf 12175328519692063703106) (lf 1957999) (lf 16107044871)) (node (lf 51131384569877) (lf 1761367) (lf 139104060407996) (lf 11543560236)) (node (lf 59926403915789) (lf 68725718605853) (lf 3375413) (lf 16107823216)) (node (lf 33538661785629) (lf 1603340847951945764) (lf 3391845) (lf 33538661785629))) (node (node (lf 1812111379) (lf 15906611405) (lf 141303419347153) (lf 10201366552)) (node (lf 53328528793629) (lf 48934106505241) (lf 17248952545) (lf 136351522422836)) (node (lf 62125695688749) (lf 139103053766813) (lf 3211591) (lf 14362116182)) (node (lf 1548449) (lf 62129454243913) (lf 3441009) (lf 1548449))) (node (node (lf 46731190509573) (lf 62128917192777) (lf 8523800679) (lf 10469802012)) (node (lf 55528357437477) (lf 123709622509769) (lf 3211529) (lf 13422362691)) (node (lf 3959840787) (lf 53332690034775) (lf 3178833) (lf 1032292)) (node (lf 55531042021381) (lf 136905372803241) (lf 3473785) (lf 55531042021381))))) (node (node (node (node (lf 4630618117) (lf 1630279) (lf 136355079848104) (lf 3375485)) (node (lf 117110136316053) (lf 101553901350691461298487312) (lf 1693419988264484952) (lf 10470015004)) (node (lf 55528357404677) (lf 136903762043033) (lf 3244303) (lf 835651)) (node (lf 4094074917) (lf 69825364451415) (lf 3227987) (lf 136355548954736))) (node (node (lf 110512261243017) (lf 114912455614661) (lf 68726792429645) (lf 11274616839)) (node (lf 972865490711117960) (lf 12544200349672429731908) (lf 8255135803) (lf 11275321384)) (node (lf 127555161366664) (lf 6107586587) (lf 3211559) (lf 14227767375)) (node (lf 11584825526706189451290) (lf 141302345474265) (lf 3211615) (lf 11584825526706189451290))) (node (node (lf 5435957261) (lf 1679437) (lf 69826438324327) (lf 92369177608216)) (node (lf 88521223348365) (lf 12618104422856315822150) (lf 1720444884563640414) (lf 12080070708)) (node (lf 103365905588364) (lf 53332555702301) (lf 3522869) (lf 1032271)) (node (lf 12685058205) (lf 61029808136231) (lf 3359079) (lf 12685058205))) (node (node (lf 29138736029715) (lf 778319) (lf 9445818463007429755056) (lf 10201579544)) (node (lf 10625473221738958618640) (lf 66526426865737) (lf 3227907) (lf 647226)) (node (lf 11879686313) (lf 123709890863261) (lf 3424585) (lf 14362329174)) (node (lf 140750106263712) (lf 66528037642341) (lf 3359091) (lf 140750106263712)))) (node (node (node (lf 73735) (lf 98531217821735768159698950) (lf 1941613) (lf 3473789)) (node (lf 116560313385109) (lf 132505178546321) (lf 17181909208) (lf 11274838056)) (node (lf 1324083581899038726) (lf 136903762026697) (lf 3522835) (lf 1032259)) (node (lf 11363464594523139899412) (lf 123160269373646) (lf 3391829) (lf 16644030584))) (node (node (lf 42334217805837) (lf 7969930299079227113608) (lf 139104396091597) (lf 13422362631)) (node (lf 50031738724379) (lf 12544200349672429617172) (lf 1711436586065559612) (lf 109962706092076)) (node (lf 1342130966160048171) (lf 14967070875) (lf 3309867) (lf 15033172047)) (node (lf 1548349) (lf 9445746397716005191840) (lf 3408225) (lf 1548349))) (node (node (lf 9731940489) (lf 7315628109) (lf 62129856946257) (lf 10201096216)) (node (lf 8117414157133615939732) (lf 48934106603593) (lf 17249050873) (lf 13893009460)) (node (lf 3288719399) (lf 68725718556701) (lf 3359035) (lf 14227898452)) (node (lf 16980091037) (lf 13208400238713586106406) (lf 3506535) (lf 16980091037))) (node (node (lf 46732801122323) (lf 1827023) (lf 1007699) (lf 10469457948)) (node (lf 10805813393) (lf 53332287234073) (lf 3350935) (lf 15033172026)) (node (lf 11879653521) (lf 139103053652125) (lf 3195211) (lf 136354475212896)) (node (lf 1613893) (lf 66527500738601) (lf 3506547) (lf 1613893)))) (node (node (node (lf 40133852209157) (lf 44535120453701) (lf 68726792478821) (lf 3383707)) (node (lf 1253401) (lf 5704933395) (lf 8523849851) (lf 116559507521576)) (node (lf 22542605918217) (lf 123709622395033) (lf 3277083) (lf 117661166649416)) (node (lf 1482900) (lf 53332690051153) (lf 3539285) (lf 1482900))) (node (node (lf 253969) (lf 647245) (lf 138554573168844) (lf 15033171975)) (node (lf 1286173) (lf 120960776315028) (lf 140754468831420) (lf 117659287601196)) (node (lf 33538393350181) (lf 68725987057755) (lf 3522863) (lf 835663)) (node (lf 33539064438813) (lf 57731139018789) (lf 3514795) (lf 33539064438813))) (node (node (lf 14027071633) (lf 14832738501) (lf 13577312604388730732592) (lf 116558433779736)) (node (lf 6375596059) (lf 66526963769431) (lf 141303956250849) (lf 12080414772)) (node (lf 11142328842871013457958) (lf 123709890977949) (lf 3178821) (lf 138552693194836)) (node (lf 139100905906333) (lf 57731273498697) (lf 3285391) (lf 139100905906333))) (node (node (lf 29138736029701) (lf 62127843418185) (lf 8523817079) (lf 116558702215196)) (node (lf 15100813465) (lf 119311441764553) (lf 3522821) (lf 16643981370)) (node (lf 1080961228892078224) (lf 9298154428528259072156) (lf 3342667) (lf 16107044964)) (node (lf 46734143692805) (lf 62129453998121) (lf 3408249) (lf 46734143692805)))) (node (node (node (lf 79791760605864921497911300) (lf 99135754527527676485877828) (lf 62129722662957) (lf 3506559)) (node (lf 10805780629) (lf 1744981) (lf 8523833451) (lf 11275124776)) (node (lf 89464347790445215167578120) (lf 9150562459341049888920) (lf 3277089) (lf 131954818023496)) (node (lf 8120606745) (lf 12986944728738600517712) (lf 3473751) (lf 8120606745))) (node (node (lf 9961593105864873607174) (lf 1695949) (lf 62129856929895) (lf 16643981319)) (node (lf 85835946946058649289785356) (lf 52232775721031) (lf 14093884496544902529118) (lf 131952938975276)) (node (lf 90673421238059478307651620) (lf 53332555767885) (lf 3391797) (lf 16643981391)) (node (lf 68723570810925) (lf 13134568226422339960868) (lf 3424613) (lf 68723570810925))) (node (node (lf 5570207763) (lf 14832738445) (lf 9445818464107210014928) (lf 10201382936)) (node (lf 53328528793625) (lf 66526426882073) (lf 1157563659344281824) (lf 138550545711156)) (node (lf 26941055115281) (lf 123709890928845) (lf 3227975) (lf 14362132566)) (node (lf 2105533) (lf 62129454243881) (lf 3457393) (lf 2105533))) (node (node (lf 46732801187861) (lf 53331750363153) (lf 8523800663) (lf 10469818396)) (node (lf 55528894308389) (lf 136904298930391) (lf 3227913) (lf 1695811)) (node (lf 1482805) (lf 69825498701915) (lf 3211601) (lf 16107044966)) (node (lf 97926090784102505085681668) (lf 132506789159081) (lf 3506553) (lf 97926090784102505085681668))))) (node (node (node (node (lf 4630683653) (lf 56630687899719) (lf 7449976939) (lf 3391869)) (node (lf 117110136348821) (lf 132506252353741) (lf 141303956185305) (lf 94569274638376)) (node (lf 55528894275589) (lf 123709622493385) (lf 3260687) (lf 16107044931)) (node (lf 4094074901) (lf 69825364418591) (lf 3277139) (lf 138554572243056))) (node (node (lf 109961364504713) (lf 114912455598217) (lf 68726792429613) (lf 11543085063)) (node (lf 1269787) (lf 12544200349672429731860) (lf 2072701) (lf 98967589650476)) (node (lf 127555161366664) (lf 104576584825608357357961242) (lf 3227943) (lf 14228774996)) (node (lf 11585104750433446281258) (lf 141302345474257) (lf 3318163) (lf 11585104750433446281258))) (node (node (lf 5435957257) (lf 5436448837) (lf 69826438291503) (lf 94568200896536)) (node (lf 121506572181645) (lf 122060287959238) (lf 14093884496544902529118) (lf 12080144436)) (node (lf 129754989985965) (lf 68725987057693) (lf 3178809) (lf 1695870)) (node (lf 16980091061) (lf 65427854647335) (lf 3408231) (lf 16980091061))) (node (node (lf 46730922074131) (lf 909391) (lf 1007735) (lf 92369446043676)) (node (lf 10625756950164884619280) (lf 48933972287513) (lf 3252619) (lf 1695802)) (node (lf 132503030833321) (lf 139103322218653) (lf 3457353) (lf 15033204832)) (node (lf 565315) (lf 62129454227529) (lf 3391859) (lf 565315)))) (node (node (node (lf 319495) (lf 13826064583) (lf 62129722712165) (lf 3506557)) (node (lf 116560313417877) (lf 132506252353681) (lf 16712007896) (lf 109962437656616)) (node (lf 1384489) (lf 119311307448473) (lf 3473689) (lf 13422420040)) (node (lf 12617949332) (lf 122610177982670) (lf 3424597) (lf 16912466044))) (node (node (lf 9887797121270329483268) (lf 8560262138234951729288) (lf 139104396091565) (lf 1695751)) (node (lf 10404369013426501148690) (lf 121510599237781) (lf 14020088513050138345532) (lf 11543371820)) (node (lf 1417261) (lf 122060556427418) (lf 3326251) (lf 15034081376)) (node (lf 33539064504365) (lf 9445746397716005126304) (lf 3440993) (lf 33539064504365))) (node (node (lf 10805715081) (lf 100344827939109294114897932) (lf 13577312605488510992464) (lf 109961363914776)) (node (lf 8117414157133615939724) (lf 66526426882133) (lf 141304224686305) (lf 116560312827956)) (node (lf 7449485359) (lf 68725718491165) (lf 3391803) (lf 14227914836)) (node (lf 103915996946589) (lf 1908841) (lf 3359083) (lf 103915996946589))) (node (node (lf 15944596496389) (lf 1958095) (lf 1007667) (lf 10469531676)) (node (lf 15100813469) (lf 66526963769369) (lf 3416479) (lf 819258)) (node (lf 16174686377) (lf 9298167940976811344076) (lf 3244363) (lf 138553498501216)) (node (lf 46734412161093) (lf 57731139051561) (lf 3539315) (lf 46734412161093)))) (node (node (node (lf 40133852274697) (lf 48933166964805) (lf 59930565189677) (lf 3408255)) (node (lf 2214797333) (lf 6107619411) (lf 8389615723) (lf 117659019165736)) (node (lf 3288670247) (lf 136904298930329) (lf 3490077) (lf 123158724870216)) (node (lf 12617949332) (lf 53332690051105) (lf 3359063) (lf 12617949332))) (node (node (lf 647185) (lf 745551) (lf 131957301805228) (lf 819207)) (node (lf 33537319477269) (lf 118761551593620) (lf 140754468700348) (lf 123156845821996)) (node (lf 59926672416805) (lf 53332555816989) (lf 3178801) (lf 1695846)) (node (lf 68723570860077) (lf 59930162274341) (lf 3539297) (lf 68723570860077))) (node (node (lf 14027202705) (lf 15906480325) (lf 141303419347177) (lf 117657945423896)) (node (lf 1318945) (lf 53332287348761) (lf 17249018097) (lf 12080431156)) (node (lf 1450033) (lf 139103053766869) (lf 3195205) (lf 14228111444)) (node (lf 1135011022027194524) (lf 57731273498665) (lf 3375473) (lf 1135011022027194524))) (node (node (lf 46732801155093) (lf 62128917192781) (lf 8121147495) (lf 117658213859356)) (node (lf 15100813457) (lf 136903762043093) (lf 3547567) (lf 16912449594)) (node (lf 3959857203) (lf 9298167940976408625308) (lf 3440973) (lf 16643981412)) (node (lf 55530236715013) (lf 66527500509225) (lf 3424633) (lf 55530236715013)))) (node (node (node (lf 92919001391241) (lf 99135754527523827993837576) (lf 68727060930637) (lf 3539327)) (node (lf 14563877013) (lf 46734814781461) (lf 8523833435) (lf 131952670539816)) (node (lf 11812544648) (lf 9150593986187843141784) (lf 3326241) (lf 136352864600136)) (node (lf 8120508441) (lf 12986944728738600517664) (lf 3490135) (lf 8120508441))) (node (node (lf 1695889) (lf 1794253) (lf 69826572574827) (lf 16912449543)) (node (lf 85837127663781805736280084) (lf 103367511432038939215151174) (lf 1720444884832141422) (lf 136350985551916)) (node (lf 90673421238057828838834188) (lf 68725987057749) (lf 3424565) (lf 16644694136)) (node (lf 68723570810909) (lf 1603338648727093284) (lf 3457381) (lf 68723570810909))) (node (node (lf 10109185075051814354963) (lf 15906480269) (lf 8892402629997261095088) (lf 131951596797976)) (node (lf 53328528777241) (lf 53332287332425) (lf 3162371) (lf 12080627764)) (node (lf 62125695672361) (lf 139103322218709) (lf 3342663) (lf 131955757547606)) (node (lf 2105521) (lf 66527500755017) (lf 3482023) (lf 2105521))) (node (node (lf 46732801122309) (lf 62128917192721) (lf 7986798679) (lf 131951865233436)) (node (lf 55528088969221) (lf 123709622509721) (lf 3326221) (lf 14227767363)) (node (lf 3557187621) (lf 69825498701911) (lf 3244369) (lf 16643981414)) (node (lf 117111747322053) (lf 136904835670185) (lf 3539321) (lf 117111747322053))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1e461f283d30ef9 0x1e443b983d90ee9 0x1da41ec876a8f27 0x1d2416a874a8f2b) (w 0xb5417786568f2f 0x1d6416c87168f33 0xb5417587148f37 0xdec1cf479b8f36)) (q (w 0xd141d1479d866e 0x7cc152479f84ee 0x1e8637186ef0dd2 0x1e8e28086010a6d) (w 0x17d229ec6090a79 0x1e9e30387a58c12 0x118a3d4c1ad0955 0x12aa3d5c28f02e2))) (q (q (w 0x13c429f47ad8936 0x1ebe0e384b48a7f 0x15ba3d8c35f0965 0x411d84e50be2) (w 0x65a3dac1f90f67 0xd8c12147b780c2 0x18242c647b986a6 0xd5c1b482428f77)) (q (w 0x1efe2ef85be8f7b 0x1f0e1dd87c18a82 0x139600084e709c9 0xf427186030a05) (w 0x2ac05484e78002 0x1f1606180bf0056 0x122a3e3c0910e29 0x1840ca47c987f6)))) (q (q (q (w 0x1f3630a85c48f97 0x7c08f47cf8b72 0x1f4e04281948fa3 0x181a3eac3110919) (w 0xd7412147d78c12 0x13cc2c947d986a2 0x1f7629f860a8fb7 0x1023efc3050e29)) (q (w 0xd1c1cf47e181ee 0xf4276850a8fc7 0x52a285c55f09db 0x21c0cb47e58062) (w 0x140430084f88fcf 0x11ca27cc03d003a 0xd3425647e98bca 0x1fb63ed85428fd7))) (q (q (w 0x12b42f286150c09 0x13dc2a247ef88e6 0x1fce16e87148fe3 0x1fd61b283550485) (w 0x166a3fbc40d0969 0x1fee30c87f98bf2 0xdac25d47fd8582 0x20061bf839e8fff)) (q (w 0xf2a401c7cd0be5 0x17e42fb48058b8a 0x202630a8612900f 0x17e42e4480b8b72) (w 0x203640485d68b93 0x2046228880f897a 0x16b2409c7d70bb1 0x205e30388158c12))))) (q (q (q (q (w 0xc442474819873e 0x16ce2da85b29037 0xada40ec36b096d 0x180c2b6481f83da) (w 0x208601e823b0a06 0x208e24682f70125 0x24a412c6150bad 0x20a604a88278576)) (q (w 0x16aa415c2f70919 0x118a416c4bd1012 0xc0c3b0482f82de 0x133436d48318632) (w 0x5bc09248338dba 0x20de07a8698906b 0x1022dec5f90b79 0xc3c3a948398e4e))) (q (q (w 0x1334249483b8632 0x20fe1488472907b 0x17d2249c3190925 0x70c0c848418f76) (w 0x21160b2811e9087 0x211e0b2816f0d79 0xe8c40ac8150b19 0x212e0e381929093)) (q (w 0x21360df834d095d 0xb3c427c2910551 0x13c627885ae90a3 0x8c411782510405) (w 0x214e18c848e8463 0x123a42ac42f0969 0x216618c885787fe 0x1bda42dc1c70321)))) (q (q (q (w 0x16ea42ec1c1036a 0x21862ec885f8c12 0x16ea431c4550786 0x177c29845bb8f4a) (w 0x146627b85188a63 0x183a3d2c3191079 0x177c2c8483d8b6a 0x59409348658b7e)) (q (w 0x51c12f803290cf 0x13740f24033828a 0x21ae3e083be90d3 0xc44436c4cd0919) (w 0x21c61e983be90df 0x792439c30d091d 0x177c306487589a6 0x21e624d84ac90ef))) (q (q (w 0x21ee24a84270955 0x13bc43ec5f50909 0x9ac101822c89df 0x642116c23d04d2) (w 0x2206323887f83a2 0x220e12b82550965 0x12da442c1ad0321 0x72c25a48878396)) (q (w 0x632444c4d1085e 0x20942e2488b8fda 0x2236266848a904b 0x492447c33f0745) (w 0x2024302489187fa 0x22561b582b49127 0xdac44bc1cd096d 0x226e0e981909133)))))) (q (q (q (q (q (w 0x124a44ec0870329 0x2040c9489f87fe 0x228e1bf84c09143 0x145a44ac0831129) (w 0x103425944f389e6 0x15b62b6823a8a2f 0x113a452c42f028d 0x3d443a48a78882)) (q (w 0x22a62fc858e90eb 0x3f43bb48ab8c16 0x11bc26048ad8db6 0x12840d3446b88d6) (w 0x131423384c2915f 0x87c023821c8987 0x131614882c0808f 0x1152458c4950955))) (q (q (w 0xdfc26148b384fe 0x15ac11d48b58882 0x10b412144e189c2 0x22de0b980408ad7) (w 0xeca45cc0250249 0x12da45dc4db01ea 0x1e9c25548bd838e 0x22fe1f28419090a)) (q (w 0x12b2460c6150b2d 0xdfc19f84c11126 0xee2461c47d092a 0x13a42b848c5879e) (w 0x11dc3c144e98476 0x231e1fe84648ae3 0xaa2464c1cb0d85 0x133425c48cb80ee)))) (q (q (q (w 0xc5c24648cd8396 0x2346182848c919f 0x213a469c1f30559 0xb7c46948d583e6) (w 0x1f446bc34111a7 0x7cc1f383c291b3 0x23761e783ba91b7 0x20fc2c586150bc9)) (q (w 0x20fe148847f0552 0x8ea46fc84911a5 0x13243e4456f8ade 0x12142dd83ba91c3) (w 0x239618c848c91c7 0x64a473c7c10319 0x23ae0e388e9810a 0xf2476c2070791))) (q (q (w 0x13dc28948ef8a06 0x144e20c84aa89ef 0x16fa288c83d0a21 0x21de25485bf90ee) (w 0xee2478c0df0745 0x23d625588f38b7e 0x1e8e0b187a30079 0xf3247bc1690081)) (q (w 0x10643bd48f9840e 0x12ac409845491f7 0xfec47d878891fb 0x23fe26b87c891f7) (w 0x1364480c2fd0919 0x241645582a69207 0x7cc1dc4907895e 0x242e23682a69213))))) (q (q (q (q (w 0x1eca486c33f054d 0x94117490f887a 0xee2117c31907fe 0x7cc154891190ca) (w 0xeea489c291059a 0x11bc25789158b7e 0x24661e78120922f 0x63a48dc013023d)) (q (w 0x6cc43c491d838a 0x243445584ac923f 0x15d62ba823a9243 0x126c491c3470959) (w 0x249e213877a924b 0x12ca494c7cd0c09 0x13c42cd492b885a 0xafc460856089e3))) (q (q (w 0xf6c103859b843a 0x13f62f884fc925b 0x11e4497c3e50909 0x15662f885589263) (w 0x24ce30084df0001 0x130249ac4790909 0x182c2544937892a 0xa5c1bd82be9273)) (q (w 0x5dc0d9818c86f7 0x24f601181249277 0x40c3b3493f82e2 0xddc11f83729283) (w 0xdde213876686e7 0x1dd24a1c4670959 0xb0a4a2c4270842 0x11a415349478522)))) (q (q (q (w 0x18242fa84850312 0x182c2fc858f0c0e 0x12b423682a49293 0x17e4304860b0b1a) (w 0x12c24a5c5f70bea 0x12122c9c593107a 0x20f617089491286 0x32a4a1c1030cb5)) (q (w 0x7c02c494d814e 0x254646085f2929f 0x1c6a4a9c16d0081 0x1a724aac68f07c2) (w 0x25564aa83f707be 0x255e08180f90d35 0x8b24acc2cf0eb5 0x8b60cd8693004a))) (q (q (w 0x9405287f5011d 0x8b40be819b0d2e 0x1a6a116c0f5062a 0x24c403080a5004a) (w 0xa44167819b054e 0x3d418a8091045a 0x181c30485f5053a 0x12c430585f90b1e)) (q (w 0x8b619881bd0842 0x11d44adc441097d 0x199424a865d12bb 0x12c430286150c26) (w 0x8b419881bd0842 0xdfc160422d833a 0x1e541ec87830583 0x11e414882cf090a))))))) (q (q (q (q (q (q (w 0x17d430286150b2e 0x108425886070c12 0x2443ae4795837a 0x17d424283d912bf) (w 0x108425886070c12 0x11d42b84961837a 0x257624a895c8ae3 0x19724b1c7710ed2)) (q (w 0x12144b0896587b2 0x1e542b8896305c2 0x17d430286150c26 0x108425886070c12) (w 0xca41634795837a 0x674116879492c3 0x257438d422d8662 0x1c6a3cac2e50e46))) (q (q (w 0x12124aec3d907e2 0x8b42b8895d0f2a 0x185430486130bea 0x108425886050c0e) (w 0x1d7a116c1bd0662 0x257616787958122 0x258e153818108e5 0x2574048875f0522)) (q (w 0x18542fc85e50b1e 0x11d425686050c16 0x8b432f8789092a 0x8b60ce81bd0662) (w 0x18434c83150149 0x163c26282a706fe 0x182c30a85f90b2e 0x1a9424a84ad0c0a)))) (q (q (q (w 0x66c19888350522 0xdca2cbc3cf059e 0x165c4b3c0e901ea 0x258a2cbc4a7053a) (w 0x18542fc85e50b1e 0x125425686050c16 0x12142cb80250d4a 0x66c1988291059e)) (q (w 0x179613688b68b2f 0x1794232825b0485 0xa241d8826d0652 0x1a5a2f2c31509b6) (w 0x25a60cd89638122 0x25a441ac0251069 0xff441a496b879e 0x25a24b6c699106b))) (q (q (w 0xb844b685e507fa 0x66c2cb896b090a 0x6f4253829d12ce 0x19741e9865a8b2f) (w 0x165c32c82e1090a 0x118c21d84be8bcb 0x185430983fd02de 0xcc424a84ad0c0a)) (q (w 0x19124b4c28909b6 0x17944b4896b8336 0x165e0de85970cca 0x12b42588495124d) (w 0xcc42fb85f90c16 0x165e2b88597037a 0x104064828f129d 0x7940b780f503ae))))) (q (q (q (q (w 0x13be27786068193 0x1be22f2c01f0081 0x17dc2fc860b123e 0x15c43c183df090a) (w 0x249e39182e50662 0x1cdc02049698b2e 0x604153496d803e 0x25b4092418188e2)) (q (w 0xf7c32e896d82de 0x18242fa8485079e 0x125425684750c0e 0xf3c092496f8662) (w 0x1c4432785e512e3 0x17d423a848512de 0x125425686070c12 0x3222f2c16f0662))) (q (q (w 0x193c38b896709b6 0x179417282e10e22 0xa74253817d02de 0x1a3a064c1bd025e) (w 0x6a24b7c2e50336 0x774345804d129a 0xa9a026c6930082 0x2554242494d8522)) (q (w 0x17d4064896f12ab 0x11d425686070c12 0xcc42cb8969092a 0x3260ce822d037a) (w 0xefa116c031129d 0x2d41ba429f853e 0x201630a88048b2f 0x1baa3fac7f50cd9)))) (q (q (q (w 0x25a637686f906fe 0xdbe11e824106dd 0x1d620a4c25d0291 0x196212ec2e1059e) (w 0x141a4b7c2e105d2 0x23c05245078baa 0xa2c01080590062 0xdd2047c31512ce)) (q (w 0x12b21bac23d0482 0x1be40df8973892a 0x1fd6198891f0fea 0x25d613682690761) (w 0x146a4bbc4410de1 0xf407285010c02 0x14e62ea85388a37 0x25e61ce8215057d))) (q (q (w 0xa922d4c5510b51 0xe14410497b853e 0xfc4242497d870e 0x6fc0d9866c92ff) (w 0x11dc1ec84849303 0x261607e87749307 0x94e129825b08c1 0x261e12e809112dd)) (q (w 0x1a944a7828d124d 0x116c0a549278336 0x6cc46189629313 0x249c4a786990d16) (w 0x3b424084dd0336 0x129c14e836f0082 0x6cc01185e4924f 0x249c32586450cca)))))) (q (q (q (q (q (w 0x79426e898900b2 0x120402080ed0062 0x6740cd81c906de 0x4822f2c4a7053a) (w 0x261c2f2492787fa 0x191407e865a8bcb 0xdbc47b85e49313 0x12a21b7c29d094e)) (q (w 0x194c02045e58f4e 0x1a2c11680409317 0x25fa116c6e70c96 0x1cec3888479059e) (w 0x24402080250e56 0x31c4c580a5009a 0x15342fa81450062 0x181430386150c12))) (q (q (w 0x5dc24d81b3123e 0x136c1d383a5045a 0xcc40ce819b03ca 0x1a4a026c1c901de) (w 0x1caa063c0410336 0x5a406343a58122 0x13602680c782ca 0xdba1d3c19d12d5)) (q (w 0x17141e4404d809a 0x10340a3436f8c2a 0x241648284ac8b8b 0x253c224814308c1) (w 0x50e26d828f03ca 0xb941f889490319 0x1a14391817700fa 0x154c2a287890df2)))) (q (q (q (w 0xb3c3e3496b8c22 0x11d44b8848505ca 0x181c30485f512d6 0x7c04781430fea) (w 0xdd41b9833102fa 0x2604253829d12ce 0x25c60cd86a492d7 0x1a3c2fa82e512a9)) (q (w 0x12b4303819b0c12 0x25ac4b8849508ea 0xcc44c08041011e 0xa74253837506e6) (w 0x674332408f82fa 0xf3c164848492ab 0x136c14787ab0762 0x259432f47ab81ee))) (q (q (w 0x259623a8485033a 0xba432f84410cb9 0xde402087ab12ca 0x11d425f89370876) (w 0x184c2fa8955092a 0x181430386150c12 0xa741ba83730fea 0x5223d5c3a7094e)) (q (w 0x23c3d5414984b6 0x4b2026c04d018e 0xf428186030a56 0x24dc204815101aa) (w 0x184c45781a9097e 0x247c30286150a9a 0x125423a81770366 0x10436186a90086))))) (q (q (q (q (w 0x23e35886af0c4e 0xb1a063c3e10d75 0xcc4047450386f2 0x17ca026c0c9009a) (w 0x18543f4408f9012 0x14ae1ef84848193 0x1482357c0c90a75 0x408484df0c02)) (q (w 0x20f414a83b50012 0x6cc49d890d055a 0x18542a64109867e 0x7e00f884489bf) (w 0x87a21ac4db0869 0xeac397452183e6 0x42403080cc8f57 0x15142c781a9014e))) (q (q (w 0x154c2fc854d0bea 0x184430586150c12 0xb8448f86050c0e 0x6cc24d8177067e) (w 0x189434686990213 0x137422d822d129e 0x7240978481094e 0x52c21a8031012a)) (q (w 0xc406780b3047e 0x7940cd84a70082 0x22fc39944358392 0x11d439d82c908b7) (w 0x1cbc3a384db0756 0x8b4084849b0366 0x9b4134862f0dfa 0x2540cd81e5086a)))) (q (q (q (w 0x4260e4812f009a 0x342116c4e30001 0x7240208031011a 0x5f4084819d0ca6) (w 0xf2084c04d053a 0x3f433d44358a0e 0x50e0a1804089c7 0x19ea283c9830cf9)) (q (w 0x11d40a1867f117e 0x19cc19f86790d0a 0x19fa317c49b0cce 0x24433b45078a0e) (w 0x50c33c88c30dfb 0x17d434285070ce6 0x18bc48f86070c12 0x260433686430cce))) (q (q (w 0x1dea0a1c19b033a 0x24ec1568949076a 0x154c2fc85450b1e 0x1be448f86110c16) (w 0x181e48584ac8a0f 0x17e4304860b0b1a 0x12122c6c5f70bea 0x11a448245f79232)) (q (w 0x17dc34d462f88ce 0x6040c683b50336 0x121430885530a8a 0x182c2fc858f055a) (w 0x18bc2838495095a 0xd3403e89810b1a 0x11041e541438286 0xe242d4852e8303)))))))) (q (q (q (q (q (q (q (w 0x2a40568265025a 0x24dc25f840902a2 0xed624d81a70352 0x1d92283c09104b9) (w 0xa2c020452f8122 0xeac13487c70a8b 0x1854309893706f2 0x14bc24a84ad0c0a)) (q (w 0xb3c17282c90a0e 0xb3c4c086fd069a 0x184c1da45078906 0x255430286150a9a) (w 0x192c1a68177123e 0xb3c24185070c86 0x26040ce814305c2 0x426097804d0212))) (q (q (w 0x50e13682690f55 0xe3a1dac26f0891 0x9b41c6438f84da 0x97612e8796871b) (w 0xa02142c2610509 0x44104428184c2 0x82e008820a8413 0x6a106c0110419)) (q (w 0x3400e401b801a 0x7f60f381fc803b 0xa0a1c4c2650711 0x7ac14d428384c2) (w 0x436007810c8537 0x24fa224c3d30775 0xb5449a450787fa 0x3600684f88a9b)))) (q (q (q (w 0x25e227cc47f1259 0x6d43e2458d85a6 0x627580008b1f 0xf2005c4f50015) (w 0x140401e44eb8a0a 0xf6284803c89eb 0x55202fc50d00bd 0x15cc11d41558a6a)) (q (w 0x14062bc824e8477 0xa6a127c577049d 0x162414d45058b0e 0xa6e2c2829a8a13) (w 0x102a193c5a3064d 0x173c205450d8ba2 0x14d62f384728817 0x11ca2b9c5e908e5))) (q (q (w 0x17b423945778bde 0x11ce2f584728af3 0x102a193c615064d 0x177c2b3440b8c2a) (w 0x16162ef85ca8acf 0x14022c3c5df0bb9 0x177c28645018bbe 0x15a62da85688a1b)) (q (w 0x153a2c4c5b50b3d 0x182429a454f8c12 0x15962fc85648a6b 0x14ca2b9c5f90ae5) (w 0x154c29445338aa6 0x2e2a9800a8a53 0x55202fc55300bd 0x180429141558aa6))))) (q (q (q (q (w 0x13d630084f48a47 0x8b22a9c6030aad 0x180c2b6422d8c06 0x15762f8855c8aaf) (w 0x1522293c5f10a4d 0x17c414d45498be2 0x15b62ea85808537 0x8ea01ec5a70079)) (q (w 0x154427f423b8b4e 0x147e2a8851e89ff 0x822000c5510001 0x7a4105420983d2) (w 0x8360f4820c8417 0x82a104c2630411 0x98c106420b84c6 0x83e135820e841b))) (q (q (w 0x199a108c26b0421 0x125c2b744e389c6 0x12c4255833b069e 0x1a6c20c869e8aa3) (w 0x96c12b82b88b03 0x5e60bc84e48b3f 0x166010828d00b1 0x168e17782eb0c9d)) (q (w 0x168c32c82f10e2d 0xb6417886568b47 0x169c3f9864e8b4f 0x199417887228b4f) (w 0x16d616a872a8b53 0x1e643ac82dd0cb1 0x1c44175872e8b97 0x16d62da872e8b9f)))) (q (q (q (w 0x174639782ef0ca5 0x8322eac41d08a9 0x1152106c2630a16 0x71c36a45dd82be) (w 0x177e206841d0972 0x139a2f3c0fb0775 0xc0439044e78252 0x202425f45e98ec6)) (q (w 0x17b605980ce8bd7 0x1482096c52d0259 0x9dc410452187de 0x143e2b3850e8a5b) (w 0x236a244c3010911 0xa42c745ef883a 0x13ce2a184f30186 0xa9a2f8c833110d))) (q (q (w 0x6b425b45f7852a 0x1ac42b586bc8bf3 0x57401481408c03 0xdf41c1882082bb) (w 0x72c21784b88c07 0x1cc48e86828c13 0x7cc1df461380c2 0x256a317c3ef0c2b)) (q (w 0x11f4451479788f6 0x1eae21f85568f33 0x1f1613e82730c05 0x1f1e1bc8271075d) (w 0x15d23f4c85b0c91 0x218a3f9c333067a 0x1fd60af841d04f6 0x63403e88970c85)))))) (q (q (q (q (q (w 0x7cc1df85c30fe2 0xc041e7864f0cb6 0x123424581af01f2 0x13340bb88870c8e) (w 0x12f43fd82be907b 0x228e0e680d090c7 0x924036807f0f65 0x12940a0818d08aa)) (q (w 0x14cc3f885d90946 0x16e42e1885f0192 0x107432e847f0776 0x221c32381af02be) (w 0x1944310864d07d2 0x87a124c29102ee 0x1f342b483cd0232 0x11fc1df85b90b82))) (q (q (w 0x193c32e820703e6 0x122c16483cf07f2 0x2624124865f091a 0x133441e86570cb6) (w 0x1e5a124c64b0fd2 0x12843cc483d8942 0x1cc1a082a6925b 0xe34163493585c6)) (q (w 0x25264308450927f 0x11524a7c6cd0485 0x13dc04d49558a2e 0x9ec1d185b712b7) (w 0x259606f83410032 0x3ec49a88650775 0xafc3e3822092d7 0x175c2ed88c10aca)))) (q (q (q (w 0x1b223e3c20708fe 0xbf418086d312ca 0x1b524b2c0730592 0xf3c36985df12d6) (w 0x1b7a2efc6d10522 0x145c228496b8882 0x1b5c14887c712d6 0x177c18986c90032)) (q (w 0x73433589650da2 0x57c16483cf096e 0x17c4353848d0916 0x145e2668249117a) (w 0xefa2efc5c3077d 0x158a3e3c5910f7e 0x87c1df896590be 0x15ea4b8c1f312d7))) (q (q (w 0xeea270c28309c2 0xbf4369497987ae 0xab410383410da2 0x17042b487db043e) (w 0x1b5c00c81f3077e 0xf3c1fc80730d92 0x1b5433580fb0592 0x734353848d0916)) (q (w 0x22f436c84b70be2 0x145e12484cd0a2e 0x232a2f8c44b0805 0x24d24bfc5430fb6) (w 0x262e3b4875d0522 0x145a4c6c8f703c9 0x22f2124c2490332 0x6643674517899a))))) (q (q (q (q (w 0x92612486550a2e 0x20461ee84411021 0x263e1498333054d 0x12f24c8c40f0775) (w 0xde44c9c44108f6 0x265e0cc86da932b 0x926124866110b6 0x1b724ccc3130919)) (q (w 0x1b024cdc6630332 0x267607d81910386 0xdfc23e88c10989 0x26860ee8190933f) (w 0x158c4d1c85f0c5d 0x640f9827b0446 0x9ec46f49a58e42 0x7ec0bd87b2934f))) (q (q (w 0x263c4c8853503f2 0x162c2dc86170552 0xa441bf899f097a 0x1e043b1844108f6) (w 0x1d04385863f0602 0x269425082c9079e 0x12fa4cfc2c9079e 0x1efc11188db089a)) (q (w 0x162c2c888090ace 0x7cc148847d0552 0xbf439087630032 0x26744cf876f0626) (w 0x1de425082c9079e 0x1e3c309848d0916 0x266c3aa89a10cc6 0xfe4245499b8dee)))) (q (q (q (w 0x1dbc1cd809a933f 0xab4103876305fa 0x15a43ed8223043e 0xefc2e185c109ee) (w 0x1e044ce81f30032 0xfe43bc82c90e42 0x135c245848d079e 0x1e1c0cc86dd0c26)) (q (w 0x1d54331878b1336 0x73433342498492 0x150c3ed8935096e 0x79447b86868737) (w 0x184e34981ad035e 0xe6a47bc1cb1319 0x1a5c34c818d0522 0x1dc180831312ae))) (q (q (w 0x255c0c6439b899a 0x1dc4aa85e30fe2 0xe6c347827b079e 0x184c34988f70d0e) (w 0x5dc266848b091a 0x137c09888ae92ab 0xe8c27985ab031a 0x199c352834101be)) (q (w 0x55c0ad81e5039a 0x1894348827b12aa 0x1a3c16480770d1a 0x1a4c47b86870736) (w 0x5dc266848d0c26 0x7cc4bf818c89e7 0xa4403b869b12ae 0x13cc34c82fd0d2e))))))) (q (q (q (q (q (q (w 0xb240bb839b0d1e 0x23dc3438613091a 0x6321cdc693099a 0x1a3c0f984f390d6) (w 0x1a7c1fc869b12ae 0x184c47b86870736 0x1a4c266848b079e 0x1a6a1cdc17700ee)) (q (w 0x41c1df461383e6 0x1a541cd864490d7 0x255620d856e8737 0x1a2c1cd85170d11) (w 0x145e2b986188737 0x15ce30d85850791 0x1a824bfc6930485 0x92612486a30736))) (q (q (w 0x3221cdc1f90aad 0xe6c1df499b852a 0x110c25f439b9322 0x9dc3d549a18942) (w 0x13023d5c45508a2 0x3224d2c4a10706 0x99425e49a983d6 0x34c26049ab84ce)) (q (w 0xccc1be832681a7 0x5ec4cd43278526 0x7ac0f382a89337 0x134c268876a935b) (w 0x26c61168524935f 0x26ce153824b0551 0x26d6130826708a5 0x26de3c484cf0ee1)))) (q (q (q (w 0x65a4dcc4d30ee1 0xccc1cf4197835a 0x26f60cf82489377 0x26fe0bd82950a69) (w 0x11543d5827f11dd 0x270607283a28f57 0x1fa24e1c0e10745 0x26f612489bd0336)) (q (w 0xeea4e2c19f0c95 0x10cc4a749c781fa 0x11e426249c98d4e 0xf841f687729397) (w 0x1dd4399856a939b 0x10cc39d8242939f 0x1c9c12149d1885e 0x27561bc84c093a7))) (q (q (w 0xaa24ebc7430485 0x15d4000829500ce 0x276620d840f076e 0x9244de819f0cc5) (w 0x276e45b81e4937b 0x1f9402049dd838a 0x277e46082c28fcb 0x1a224f0c43d0791)) (q (w 0x1914351819d10b6 0x2082124c249137a 0x26f639887030c6e 0x113a4f1c4190e99) (w 0xa924f2c26104ce 0xe724f3c1eb03ce 0x19a24f4c26104ca 0x12fa4f5c1c50386))))) (q (q (q (q (w 0xbc438949ed887e 0x27c614982a493df 0x174a4f9c91d0d09 0x196a11dc42b0476) (w 0x11d44f6442b8832 0x17cc404849b0cca 0x7ec07f83be8ba7 0x44fac85f13db)) (q (w 0x174c23a85751336 0x196426d865f0cca 0x12a419f83390692 0x1944310864d0936) (w 0x196c2fa87d70be6 0x197c0b587e48ba7 0x196c2e9840d0832 0x6dc0dc86470c86))) (q (q (w 0x197a2e9c653035a 0xcfc32c84db0856 0x1f5c2e984ab095a 0xeaa2e9c49b0bea) (w 0x104260828b06f2 0x199423a84849337 0x27e626d896f13ef 0x120c327899b0cc9)) (q (w 0x27dc16482e512de 0x12ac30288090ca6 0x266e4c1865c8907 0x197c442842b0905) (w 0x120e24d85d313f2 0x120c2e9c3a70c91 0x120e124819f0caa 0x1bba4fcc2950f65)))) (q (q (q (w 0x5ac08449fb8832 0x120e24189c493fb 0x1fae24d81b90fd5 0x6b40db898d0c8d) (w 0x201c4cd49ff8ca6 0x126c21584ab0c16 0x1fac4ee86428857 0x197c4fb85f50fae)) (q (w 0x194c32a89ff0856 0xecc2a2864e8857 0x10ac16482e512de 0x120c0cf86550ca6) (w 0x67c2e942498492 0xde449b42498492 0x120e14a82a88857 0x9264e682491389))) (q (q (w 0x151630588a90549 0x266e30588a90559 0x24324e2c0ad064d 0x4441e549dd85c6) (w 0x27de220847b08a2 0x12a411185650c15 0xb024ffc33f04f6 0x27fa160c29108fa)) (q (w 0x10641f4801903e6 0x37c4474a0185c6 0x2fa501c2e704f6 0x223a502c0a901b2) (w 0x281e171827f01c6 0x280a504c2d11299 0x1642501c7eb102e 0x266c2544a0b8ace)))))) (q (q (q (q (q (w 0x213a506c2e3067e 0x240c35b484f85a2 0x240c3ae4a0f8d6a 0x7243534a118ed2) (w 0x72433c4a138cd6 0x1dc36f4a158d6e 0x230445482a70582 0xcfc25486050c16)) (q (w 0xe7250bc29105a2 0x57c47e482d905a 0x15142564a198842 0xee22a2c2930672) (w 0x179a50dc1f307de 0x70c0f24a1d884e 0x266c3f54a1f82d6 0x24cdc073069a))) (q (q (w 0xa5414f857501fe 0x15141528425082a 0x7cc1f788d31436 0x12b430585bd1152) (w 0x20822a2c2df067e 0xb7c156898f03de 0x12ac409844e9443 0x11f41bf84bc9447)) (q (w 0x1efc30684aa944b 0x28a650e8427144f 0x1142515c4d7143d 0x28be4588a2d9026) (w 0x16f42c389f70775 0x1814305860d0f9a 0x1bbc37884190952 0x1bba4fbc495079e)))) (q (q (q (w 0x27da500c6e31402 0x136437c86ed067e 0x12f4406844e9463 0x28ce0e2866c901b) (w 0x13ea51ac1c903c9 0x131227dc1fd0aa6 0x1eca2a9c8210702 0x179a51bc2970532)) (q (w 0x8041584a39882e 0x282446985e89477 0x1b744ce83be8bd3 0x7cc2c881990f7e) (w 0x1a8c390877911a6 0x1cc1e787c907f2 0x1de2243c4870682 0xe8c2d687bb11a6))) (q (q (w 0x28f63c382e304f6 0xf2c1c0810b1041 0x113413f839f0f3a 0x26441dd83a303f2) (w 0x1f343df85af077e 0x11fc2c585911152 0x1de43b185e9133a 0x28f439083010f02)) (q (w 0x1c2c31f81990dba 0xb8c03983cf0e82 0x121c3c3834101be 0x9ec42485e88703) (w 0xb8c1ff87210ef2 0xe0435145e98f0e 0xd0406f80730bd2 0x8221c0c76f090e))))) (q (q (q (q (w 0x243c1e444878a16 0x824116855a8a17 0x7e4285c50b0bd3 0x103c3d9479d83f6) (w 0xf2c08b8452921f 0x16ac2d887cd0b0e 0x1e7251ec3cf0746 0x24d44c78a09052a)) (q (w 0x16b43e687bb055a 0xd0417180730b56 0xf2408584868f3b 0x26444fc4a3f8796) (w 0x1eec42f89f5126a 0xe0c1bf8a3f0b8e 0x9fc3ce839f06fa 0x110423d8a3d04ee))) (q (q (w 0x66436e899d0f1e 0x269c39083ff0d46 0xf3c3a0870b0c7e 0xd0406f82e300e6) (w 0x1e763c087790ede 0x1e1c4d3c4d70919 0x213a1c0c3810f3a 0x26743b183bf10ca)) (q (w 0x1cc0cc86dd1202 0x1a8c390877903e6 0xf3c26a83fb07f2 0x15742b7479d8702) (w 0x2664201499d8412 0x1364087879d0702 0x13641c049f98702 0xf24226821c947b)))) (q (q (q (w 0x162c2c887cd0ace 0x11fc1038913109e 0x1d8a520c1f305ce 0x1de451e8a411202) (w 0x1a8c1ff87210f02 0xe043ce878713f2 0x1021c0c3cf00e6 0x21941e1479d82e2)) (q (w 0x27e60f983ef11a6 0x1b3a51ec2f7058d 0xc3c15b4a438322 0xbdc4b4839e948b) (w 0x802523c6ed0592 0x95410048839106 0x159c2d84255856a 0x12dc37387bc9493))) (q (q (w 0x292e184848c8f7b 0xa7437182cd0f41 0x132c5254a4d8522 0x29464ef85b8949f) (w 0x11fc14881f30772 0xa92529c2cd040e 0x295e1dc8a5590ca 0x221a529c3d514a5)) (q (w 0x12323dcc6e70f72 0x6643454a598996 0x71c1fd86c514b7 0x103420e84b50de6) (w 0x192c26587b90d52 0x1ee63778a59062e 0x1ee452eca530de1 0x1ba452c83130dc6))))))))) (q (q (q (q (q (q (q (q (w 0x1bbc48086eb149e 0x1ee6265848b0996 0xa9c15f87bb0b31 0x1b12480c3410522) (w 0x293e03080771096 0x104076816d03c9 0x37c1a088de94bf 0x13343738a5f0cda)) (q (w 0xbb41fd86f304f6 0xffc37187b90dda 0x237e527888d0dde 0xd0408187c711a5) (w 0x7340e5866d0d52 0x293c42d86c511be 0x7cc1e787b90dda 0x223437783ff0dc6))) (q (q (w 0x66442d86c48f8f 0x16f448448df8d16 0x1ba43e388de949f 0x192a3e3c4cd1056) (w 0x1f1e26687c711a2 0x186415f846d1449 0xf242e685c90b12 0x9ec4b484f891bf)) (q (w 0x1bbc37986f103e6 0xb243dc86ed07f6 0xa4418c86e3111a 0x1bac43683110dd2) (w 0x1ee44b444f98f8e 0x4541e64a618f8e 0x159c2c283bf043e 0x4562cc859d10be)))) (q (q (q (w 0x11fc1038a61057e 0xa44164888d079e 0x13e434587c70dd6 0x1ba418c86e303e6) (w 0x1bbc378886d0622 0x11bc09b818c89f3 0x161c25e88a708a6 0x16dc2d888090fe2)) (q (w 0x25a422083a10b56 0x1bac23f86ed0df2 0x1bac16b888d079e 0x72c35481ad0f8e) (w 0x37c0e386c500e2 0x1ee437681cd0cda 0x296a09bc4f90c96 0x4dc13d86e307fe))) (q (q (w 0x71c362888d0de2 0x13e432587b90dda 0x16c61fd8a5a826f 0x71c36281370de6) (w 0x4de27c864b111a 0x64252dc2130805 0x1fdc46e4a61826e 0x223426685910f7e)) (q (w 0xcc425b47f7826e 0x3f403b87f71412 0x13343778a610d8a 0x13e432587c70dd6) (w 0x12323fbc6e9026e 0x1fdc34583ff0636 0x1ee427c888d099a 0x20941e444f98f8e))))) (q (q (q (q (w 0x13343de84f88f73 0xc342464137826e 0x1ef61bf839c89f3 0x122a3e3c357096d) (w 0xf5408a47f787fe 0x124e1fc8492822b 0x1222412c0fd12f1 0xdbc2dc48dd87f2)) (q (w 0x10bc0e884b492f3 0x14b613f852c94c3 0xad2531c49f0979 0x55c08f4a6586ae) (w 0x161c11184530026 0x299e30e861b0ad2 0xee2534c49f1041 0x106c0f888a710c2))) (q (q (w 0x12743014a6b84f6 0x29b622087970986 0x1baa537c3310561 0x103c4aa4a718122) (w 0x2926524821c92ab 0x8741e487cd0ac1 0x29d614882be94e7 0x29a253bc1f30dd1)) (q (w 0x20541524a69893a 0x1ff63fe84c2902b 0xac253cc27b0741 0xedc25748839106) (w 0x162c302818d0556 0x15de2bb80c90fe2 0x29ee25b84570975 0x1aa407e88430d89)))) (q (q (q (w 0x4dc37b8a1d0776 0x29fe24a84be94fb 0x16e440486f90882 0xffc34583cf14fa) (w 0x1bdc23f86ef0832 0x11045174a81826e 0x1fee3fd82c49507 0x25a410382d3144a)) (q (w 0x11ec22080910dd6 0x24da542c3910df2 0x1bdc37c89690ff6 0xaec0cf86f5026e) (w 0x81c169847f0722 0x1bbc3ea8a768ff7 0x17942424a7789ae 0x29f440584bc8bcb))) (q (q (w 0x2a1e1fc848e9017 0x135437682ed0dc6 0xe4c4054a898592 0x1bc44fb847b0882) (w 0xf3c1ff84190d16 0xbb4371848f0dde 0x136437c86ed092a 0x4dc37b8a890de6)) (q (w 0x2a0453843938592 0xb24247880b8de2 0x135c37983930c96 0x1b8c1698a7093ef) (w 0x136437683930c96 0x1104476439393ee 0xf440c049f788fa 0x11ec22083c88303)))))) (q (q (q (q (q (w 0x23041624a8187a2 0x202c54286e29513 0x202e379848f0dda 0x27ee09b89fb0ded) (w 0x1be2278c4f1057d 0x1bdc4058a85892a 0xe72405c4d7026e 0x1bc2545c4a9102e)) (q (w 0x1634152480b9016 0x25dc416458d8b66 0x1bcc24a847d04f6 0xcfc26b86f912d2) (w 0xc4437186eb0dd2 0x1bb44058319060a 0xe4e1c981370dee 0x10644fb89291161))) (q (q (w 0x24a637886ef1017 0x12c21c9c4d90725 0xc045004969902e 0x12543758a31091e) (w 0x1bb409b86f70df2 0xffc115497789b2 0x1b8c13881ed0602 0x242445383b9040a)) (q (w 0x106437883d11502 0x16f430287cd0dde 0x1a2c30685870c16 0x1be424a84ad12ee) (w 0x1bdc26c86ed067e 0xe4c32586eb026e 0x2806180885692ef 0x28340c880770d89)))) (q (q (q (w 0x4dc37b841903e6 0x12541c9864b0dde 0x1bdc26c86ed0df2 0x25de4bb81ad026e) (w 0x28042478a310d15 0x1bdc4bb86e30602 0x16e24bbc6eb026e 0x110423d8a7d0bd6)) (q (w 0x1bbc34586f10832 0x4dc37b84951402 0xde44074a31879e 0x110423d82c7114e) (w 0x1bbc378820f0832 0xf3c51886e304f6 0x136437682f7091e 0x1bdc37586f9092a))) (q (q (w 0x2644ff480f826e 0x10640f983e7141a 0x25c06e8a208133 0x281c1d18443087e) (w 0x22a42c385b3089e 0x12a4305860d0c1e 0x25e13d833f092a 0x203e40789770dd1)) (q (w 0x209c40784d70de5 0x37c3f143938726 0x9ec1ed88a68fc7 0x291c40b84ac901f) (w 0x4dc37b86f9092a 0x206640c84ac902f 0x209e14880771219 0x2486148833f1241))))) (q (q (q (q (w 0x25de221843f1041 0xae24ffc3ff10e5 0x24743364a0783da 0x1dc03986c51443) (w 0x24a437b4a3180c2 0x1232494c3cf026e 0xe4c2454a478726 0xcfc17e86ec951b)) (q (w 0x1bdc42782ad0dd6 0x102427c2c9026e 0x1aa44c68a8f81da 0x1b9c0d68981037a) (w 0x2a461c981370dee 0x154a2d8c5b11519 0xf34212841502a6 0x24241bd80470792))) (q (q (w 0x7cc1ea847f040e 0x1f342b387bf0de2 0x1e842c585911182 0x1bb4148833f0dde) (w 0xc1418b86e30dd6 0x1b942d8864b0632 0x4dc37b862b0dc2 0xdee52382c9053a)) (q (w 0xa7419f89110f41 0x7cc1f382130832 0x106452e86ea8aa7 0xdec37981370dee) (w 0x154c2368a0c8b63 0xbf432586ed00ee 0xb240f985b1060a 0xdec3798419148e)))) (q (q (q (w 0x12a22d8c1370dee 0xcfc454860b150a 0x1bac32586ed104e 0x1b8c18083190626) (w 0x4dc37b84190b62 0xdec3798a470592 0xc2440b437b8dde 0x2a3c33683470b63)) (q (w 0x2a4409b86f70dce 0xe4c24683090dda 0x18ae06b837b0dd2 0x1f243458a290ddd) (w 0x1bdc24a89290de6 0x122c1e78a91026e 0xc34371882b0dd6 0xdec3748393091a))) (q (q (w 0x37c2d846e18df2 0x26340e4866d068e 0x1bb431586e10d52 0x12343ea83090c96) (w 0xe4c09b86f70dce 0xdee548837b0dd2 0x208a2d8c419138d 0x1b861c9862b8faa)) (q (w 0x7cc24687cb109d 0x1ba448485c10fb6 0x1bdc20c83cf0dc2 0xffc37186ef026e) (w 0xdec36283930916 0x1bb419f8a4c8f43 0x192c18283170dd6 0x24242e087db0f42))))))) (q (q (q (q (q (q (w 0x1bbc20c86e10dd2 0x4dc37b83ff0dc6 0xe4c24583cf091a 0xa442a986ee8dc3) (w 0x1ba437186eb0dda 0x1f5418c8305062e 0x123416481370dee 0x210c35445538726)) (q (w 0xe4c52d848a8f43 0x29f240bc6f30dc2 0x18450485910f7e 0x1bbc375833f032a) (w 0xc3418086ed0dd2 0x27ec40b86e30626 0x1b8434585530c96 0x123409b86f70de6))) (q (q (w 0xdec362848b079e 0x28743d045538726 0x1e863fd86e28dc3 0x234c2c887bf0dc1) (w 0xbdc3748a31067e 0x4dc37b87a10dd6 0x1f2434583cf091a 0x122c37883f90dc6)) (q (w 0xdec36285530dde 0x282c42741378726 0x81c0f98a31043e 0x240c18486eb0dd2) (w 0xf3c00c81370dda 0x1f24345848d0592 0x1bc437783f90dc6 0x4de1c9848b0aa6)))) (q (q (q (w 0x81c23f8115128d 0xc1453b86e90dd6 0x1bc409b864b0faa 0xfe434586e30dde) (w 0x123416485530f92 0x164209bc3930916 0x13c41ce437b8b0a 0x13c60f9859a8727)) (q (w 0x8722a9c4990959 0x1e5a2cdc3b912ca 0x217c1dc46e19012 0x1e8620a87b28dd7) (w 0x1fee171833f073d 0x124240bc2070589 0x16fc458482389b2 0x213e1ff820e904f))) (q (q (w 0x2872494c2f7091d 0x4324b2c5f510be 0x7924e3c22d0a4a 0x5bc09049fb81d2) (w 0xdb421684ba9417 0xf0e07e83c29463 0x291e03e81f310a1 0x1556499855503f9)) (q (w 0x24ce19b837d0739 0x1a2c09b819b0de9 0x154e19d8552949b 0x10252dc6e712a5) (w 0x29343738a5b0fa2 0x4dc37a819d0c96 0x296e48a887a949b 0xe7252ec0250801))))) (q (q (q (q (w 0xdf41cf4a7784f6 0xa4c1544337866e 0x12aa4ecc3b713b2 0x12a253ec497082a) (w 0x6d40d44a859216 0x1be40dc8684951b 0x15ae39f856a9523 0x237a549c4d1105d)) (q (w 0x81c23e82d306fe 0x205640a839c91bf 0x1b7a54ac6730485 0x1dec391875711b2) (w 0x248e24a8922952f 0x195254cc3471031 0x48a54dc07d00e2 0x282254ec12100a2))) (q (q (w 0x182c3034a9f869a 0x14fe2a1853f0fb6 0x110445885eb0c09 0x2a8624a85eb88f6) (w 0x12f2551c893126d 0xf4422088a70732 0x18342c386051012 0x22e61ff88b88733)) (q (w 0x9a413582030455 0xb2c32b4203847a 0x1d62552c6550cb2 0x1d22553c2e305a2) (w 0x2a94553874b05ae 0x2a9e1e883ca954b 0x2aa622086050f9a 0x26a555c7d710f5)))) (q (q (q (w 0x11ec55445118a22 0x1d42556c4a91553 0x135c3b54aaf89ae 0x2ace26b87889563) (w 0x2ab20c0c47b0301 0xeea556c419092a 0x2ade20c8ab587a2 0x1d5255cc4cd0edd)) (q (w 0x135c3af4abb899a 0x14fe29f818c957b 0x1e1a55fc4d70ef9 0x2ada560c4d7099a) (w 0x2a12413c419104e 0x17042de87db0c16 0x1ff2561c419156e 0xa4423f837f0882))) (q (q (w 0x2b1650080928ffb 0x2b1e039834d1209 0x1cc1a68593054d 0x28be20c8a2e8b27) (w 0x2b261ff83131045 0x2892565c49b026d 0x1864254839d089a 0xdfc24a860b0b5e)) (q (w 0x1192226c2cb067e 0x22ac4864acd84ae 0xcfc0c281890962 0x2b3e26b848a8313) (w 0x2b4629a86171449 0x1144409c8130951 0x102569c419067e 0x6dc3534ad58046)))))) (q (q (q (q (q (w 0x11045684ad78366 0x10645138ab695a3 0xd1c4b483a295b3 0x95415b496981be) (w 0x2b6e2df84b084ab 0x113a56ec20714a1 0xf9c52747b98f72 0x6f4081818c949f)) (q (w 0x2b8647984ae95bf 0x2b8e176827b12d1 0x2ad2572c0731481 0x2b9e20e810311ce) (w 0xa441a68073120d 0x15e62c4857895d3 0x12f2575c3b508c5 0x9c0914aed892a))) (q (q (w 0x7c40fb87b28247 0x23e61ea88f895df 0xe82578c1670241 0x11ec32e427d84fa) (w 0x2a740914af38cca 0x2a761fd8ac50247 0x102a57ac8c1057d 0xf541e6440b8256)) (q (w 0x2aae555861695ef 0x235a449c8931079 0xd044248af980e6 0x110446f484981be) (w 0x125404c4afb87b6 0x299c41e409985da 0x2bfe41e813695fb 0x28ea580c1851161)))) (q (q (q (w 0x24fc581c23f0652 0xbdc107893f947a 0x43414a89b0960b 0x2b4c0a681070312) (w 0xf4420c8aad1586 0x1c64220833f092a 0x1bec316810f0e36 0x2c14389807705c6)) (q (w 0x2b141c888290e2a 0x7ec2f44829812a 0x26fc2c282ad1502 0x20f430b861b0f76) (w 0x17a623d81370942 0x26c626681cd14bd 0xc6c15d83410bd1 0xe4404a829d00ee))) (q (q (w 0x123416486fb0c5a 0x19c438c871b099a 0x2ad22f4c7111362 0x24a561c103083a) (w 0x1c842f48713160a 0x25456286c91052 0x66436445e98722 0xd0450448298d1e)) (q (w 0x199c34a869700e2 0x1234547830d0602 0x2c1e34984cd11ee 0x1a8c2c08b01156d) (w 0x18145618687160e 0x664225858b0b72 0x2c0624a87968b03 0xc0434a87fd0d2d))))) (q (q (q (q (w 0x133424682c9061a 0x16044048b010d46 0x1a740cc869b0332 0x45c56945818332) (w 0x20cc24a833f155a 0x1b5c36a8441091a 0x1a24240848f079e 0x2b4e2f488290b02)) (q (w 0x44c2288861156d 0x1142580c419022e 0x217c2eb8ab70236 0x2c0455385c70f9a) (w 0x1b5423d84410832 0x12341e786d71066 0x120456986cf10e6 0x17a441485810d12))) (q (q (w 0x1b443fe86d695a7 0xb2418683010d9e 0x17a4414858115a6 0x17a60e586a68b03) (w 0x2b4e0e6836d0971 0x160408782130be1 0x1b4457d86d69603 0x2643678929160f)) (q (w 0x223436e85810daa 0x19aa580cb010332 0x26442486dd1362 0x84c1c88b050d9e) (w 0x2c1c366827b05da 0x1b542c08b010d12 0x2c2604a8092960f 0x17640c2885f156d)))) (q (q (q (w 0x125420c88a71446 0x21844534b0b8882 0x229a586c41d1586 0x1fc42c3818d076e) (w 0x12fc30f861b14ce 0x4dc25081770362 0x1d8c4d8867700e2 0x2bec395875b1616)) (q (w 0x9ec176847b0882 0x1e044d8867c876f 0x9ec17680991092 0x2c143a787730e6e) (w 0x2c242c082130722 0x1d341ed8b0a8133 0x2762424c27b0e9e 0xefc0088263002a))) (q (q (w 0x7cc4d68a730446 0x1aca4ecc3e700ee 0x28f43aa8abb110e 0xe8c53c833106f2) (w 0x26c433a4b0f84f6 0x2c14588c7550e4e 0x229c4ec8b0f01be 0x217c2b485b30bae)) (q (w 0x171c2e687cd0f76 0x11041db8b0d154e 0xbb4109839108f6 0x162a589c3e704f6) (w 0xf6c220847b100a 0x26c433d48058b02 0x277449a8779162b 0x186425f4b178e66)))))))) (q (q (q (q (q (q (q (w 0x2c5c23683cb0b92 0x110423d874d00ee 0x2c661c8875b160a 0xf6c13d8b0b1625) (w 0x84c58c8213041e 0x20f2589cafb07b6 0x2c4a58cc5c90c32 0x20162c08b07100a)) (q (w 0x217c2b289d9149d 0x15962ec85db0f76 0x17660f9891b0445 0xe8c3bc83411629) (w 0x1de2447c733111e 0x14dc4d881630842 0x37c07184f50cf6 0x1ccc398888f01ba))) (q (q (w 0x114c0ab814d0bb2 0x159c2c385af114e 0x9ec17685911152 0x37600783db0882) (w 0xab42ba81f50001 0xcfc04b8411083e 0x26b44c7800f07b6 0x26a04bc2ed00ee)) (q (w 0x1f3427b83c90432 0xe8c15685ab0b6e 0x26c433d80df0682 0x2c5c14a80970ef2) (w 0x9ec17687330e62 0x1dc1ed844108f6 0x88c287809a812f 0x12f43018397002e)))) (q (q (q (w 0x11b4131840f029a 0xaa453988a708a6 0x7cc2b288d314ce 0x3744d6809714d6) (w 0x11ec13d82ed00ee 0x25e00783db0882 0x2c3c2d5880915fd 0x2c441078b0d01be)) (q (w 0x84c04b874d1092 0xf6c1db827b05da 0xf6c40283b7160a 0x2c042c082130722) (w 0x1a8a04bc099160e 0x1a745858403111a 0x84c225869b07ce 0x2c04583809704f6))) (q (q (w 0x67434440978b02 0x67c4cb40998d42 0x202441e86c481bb 0x1b5c36d89830be6) (w 0x1b720fac6db05de 0x86620c841d0bd2 0x11420fac09703e9 0x26721cbc41d02b6)) (q (w 0x21121dbc37f06fa 0x1afc207c73f15aa 0x2a041cb84868823 0x16f413f87cd0bb6) (w 0xf445618b0d0b72 0x103c35f877f0882 0x1cf431e837f0706 0x2024261440f8e3e))))) (q (q (q (q (w 0x16e45618410883f 0x103c3bf8441083e 0xaa2207c19d0e3e 0x594090441183e6) (w 0x1dfc2008b0d0d7e 0x84c13d83e70896 0x24f2207c19d081e 0x103c3bb441f82da)) (q (w 0x37404c81f5033a 0x7243f24097812e 0xf6c103836e83eb 0x121e0488760881f) (w 0x143e17682d30cc2 0x71c0c980610135 0x15961ea83ba8a6f 0x1b422c0cafb0eb5))) (q (q (w 0x90a2dbc6c915f6 0x7dc43545d98e8e 0xfec26a84908bd3 0x20162df84ae8fcb) (w 0x124240fc061103d 0x1e24559884987f6 0x7cc52883be90d7 0xb34103829107aa)) (q (w 0xaa61bd82a8911f 0xec41bdc329071d 0x215626488549237 0x142e14982950a15) (w 0x90a37ac1370de9 0x1b9c121493d8e7e 0x18262688608932f 0x2624cec9eb1425)))) (q (q (q (w 0x1364558409981ba 0x18064e8860081bb 0x272a106c0110419 0x127c19349ad859e) (w 0x272e1ea8908864f 0x27124ecc4d11179 0xf444fb44a5894a 0x24960dc8924938b)) (q (w 0x28da4fbc3db1481 0x79c2aa4a1383d6 0x16c61ee85b08aab 0x2b92490c2cb1241) (w 0x9941db4a3787a2 0xdbe23f836e876f 0x218a301c2650c05 0x9944be486388fa))) (q (q (w 0x204623d881092fb 0x25da296c2610a59 0x9943e2497784ce 0x29060f38aee8f8b) (w 0x1fd2447c47f111d 0xb2c16047f587ea 0x29460f387b28583 0x1fd21dbc1e9076d)) (q (w 0x11ec1cc47f581f6 0x1ff616587fc8733 0x275a533c3170fc9 0xe0434144318862) (w 0x2ac626c8a4a94d7 0x50a56ac3f910e5 0xb34482414386ea 0x20821bac34d0522)))))) (q (q (q (q (q (w 0x22c42568425066a 0x12ba572c49514fa 0x40c24d893b0fba 0x2b823eec1bd084e) (w 0x2b7a577c42703e6 0xcfc1564aff82ee 0x2c2e1f589089603 0x2c3e19f82e10bc9)) (q (w 0x21ea588c3d30909 0x7cc3fa47a78f4e 0x2c5622089489627 0x17da58bc08f0f31) (w 0x1dc153406780ce 0x1a7c57d86a48bef 0x12d412d84b69637 0x1dd41f7871c963b))) (q (q (w 0xfa41fa8718963f 0xf4434e4b1f963e 0x1df2590c69b0d3e 0x1dd2591c3d707d2) (w 0x2c84591877307ba 0x1b643cb86d69643 0x1a5c58d869c9647 0x2c9621982429637)) (q (w 0xeaa593c4950f31 0x10643c54b2986c2 0x1b62595c7770f0a 0x19824c2c69f130a) (w 0x8142814b2d80ee 0x1f344048a811326 0x1dcc07e86d6840b 0x2cc620c8772965f)))) (q (q (q (w 0x252258acb151569 0x252620e8ac307a2 0x134c0778367075d 0xb9410187109667) (w 0x14aa101c7270592 0x1b32295c7110b9e 0x21d429545cf8322 0x217c2fa819d0ca6)) (q (w 0x173c23b81030776 0x2cd616c848490eb 0x67432980910e56 0x40c1dd885f0bea) (w 0x11dc43a81c70d9a 0xff41fd87110e7e 0x9bc549816f079e 0x273c39b840d04d2))) (q (q (w 0x8f421c873b0482 0x1caa43ac6930d62 0x1ea40c84a93858e 0x2cde24a87468f53) (w 0x90411e81b3132d 0x9c04080329673 0x2ce4366818f023e 0x194a019c03f035a)) (q (w 0xbc408f89750142 0x201c242852b0592 0x1c4401984ab0c16 0x9bc2318b3707fa) (w 0xf4c23b816704d2 0x115c57840338e6e 0x1a4c399840d0066 0x21d412089d10862))))) (q (q (q (q (w 0xfec09040338e76 0x21d4019873f02ce 0x2092019c73b0d26 0x1b3201fc495144e) (w 0x6b439b803f0386 0x904218840d0e8e 0x21d60d986f48143 0xfe3a38481007e)) (q (w 0xcfc43bc8771395 0x103401f85ce95e3 0x274421880a10e6e 0xfe019873b0482) (w 0x1caa050c4c90915 0xc4418287270522 0x3240cc848d0ca6 0x16e437a84a102ee))) (q (q (w 0x11ec24086cd104a 0x13243a3885b0e6e 0x1cec11e803f0872 0xfe3998033081a) (w 0x16d2218c0f512e9 0x10c432949758122 0xb2416e85b513a3 0x80c1af83a89673)) (q (w 0x80e134826d0592 0x17d432989750909 0x11dc224885f033e 0x21f259dc73307da) (w 0x112459d885f0406 0x10e407d873708ee 0x9bc231816b0d62 0xfb42068269047a)))) (q (q (q (w 0x210c36642038e66 0x1cdc3998b3b01fa 0x80c26d84d10872 0xcc206873b047a) (w 0x2742101c03f0e7e 0x2cee242819f0592 0x1f5c41287a90d99 0x17423d4cb3710be)) (q (w 0x17d424285b50122 0x1ea42fa45b58f52 0x11d439b85b51676 0x10343a183cf0e8e) (w 0x115c01f873f0066 0x16d6399873b0406 0x71c0c9809d03c9 0x67c0cd86530d9a))) (q (q (w 0xfc39f80330b6a 0x1cec101845708b2 0x8f40db89968067 0x1ac43998a290482) (w 0x9a4137846102d6 0x2cdc1e780330e76 0x1cec26887ae807f 0x20448e409d8066)) (q (w 0x27401f87428407 0xe9201fc19b0d9a 0x12142f988090f32 0x1d1c397847512ea) (w 0x1d0c59b803f09b6 0x66c32986cd013a 0xfe1e7873b033e 0x9b416482dd1525))))))) (q (q (q (q (q (q (w 0xba44e8409d84d6 0xfc39f423d8592 0x70c43d86b0807f 0xe92120c191035a) (w 0x20240ce8653164e 0x116412086cc88b3 0x1d0c2f985f50fae 0x13443a3872f0a56)) (q (w 0x1cdc230847709b6 0x1a4c1fe816f0e66 0x1cec134826f007e 0xb1a01fc73f0066) (w 0x1166135826d05e6 0x1a4a295c19b0e7d 0x78c2e7852b02de 0x1cec01f845d08be))) (q (q (w 0xfe13782690066 0xdfc1038115057d 0x1cac0f1c1f30522 0x123439382c9060a) (w 0xfec34987330faa 0x1d1c23d83f90e22 0xcc26b845d0e6e 0xfc39d826f04d2)) (q (w 0x71c0cc86cc8a57 0xfec3498653096a 0x9a401984d708ba 0x14ac39d803f04de) (w 0x287454485b88b6b 0xdfc103847f05da 0x1ea42da87428f53 0x1a4c1e787330e8e)))) (q (q (q (w 0xfe4388873707f6 0x11840b586b108ba 0xcc137803f09ae 0x14ac329873b04d2) (w 0x1b9c25084be8b6b 0x87c1e383c50e8e 0x20242948569023a 0xefc2dc85c30b82)) (q (w 0x1cac51e872703e6 0x194c17680190b6a 0xf3c135826d0a56 0x1cdc1fc871102ae) (w 0x11840b586b101f6 0x11741fd86930e66 0x9bc134803309ae 0x1c9a08ec73b007e))) (q (q (w 0x6416d8ab112e2 0x5ac35880fb079e 0xfec349873308c2 0x1cbc481872b040e) (w 0xfe43888737023a 0x9a401984d708ba 0xce39d803f04de 0x194c137c3170861)) (q (w 0x135c08e872f0066 0x1cda019c03f0e76 0x476388803f95f6 0x4721e2c7fd0e6d) (w 0x2344397872b11ca 0x1d1c0cc865304de 0xfc019411d8066 0xc341e28726807f))))) (q (q (q (q (w 0x1234019803f0e22 0x210c358403f8e8e 0x1c9c38887331626 0xfc3958a3d0602) (w 0xcc135826d091a 0x12a201fc11d0d9a 0x1064152811d9156 0x266439743c583e6)) (q (w 0x17c4019403f807e 0xfe01f810f0916 0x28a21e3c1c50321 0x1ac4399852987d2) (w 0x13343a184950066 0x210c442803f0e8e 0xcc41387368a57 0x17c657d87108b6b))) (q (q (w 0x1b3439980fd0b69 0x1b3424088750a56 0x13343a1452b8a56 0xfe3a3803f0a56) (w 0x1cca295c1d50975 0x66c2e745b58832 0x1b322e7c03f0e7e 0x1cfc2e781c70336)) (q (w 0xe7a2e7c743007e 0x12aa05bc0bb016e 0x27432940bb8842 0x6b451486b08e77) (w 0xcc1f981911086 0x1cfc0cd86cd166e 0xfe39985cf007e 0x1a4a2e7c1cf1141)))) (q (q (q (w 0x1b84302403f807e 0xcc20c8aa08d27 0x1ccc20c8af08f53 0x1cdc01983010e22) (w 0x9b451e8727092a 0x9ac13682c704d6 0x18742c482c08f5f 0x11043d7872b144a)) (q (w 0xb0624a80330e6e 0x1ccc20c83d10771 0x1c9c186822b03da 0x185c1ff885f0582) (w 0x1cac57d8a250e22 0x9a424a84410f5e 0xcc39b803f04d6 0x27143e789ca8457))) (q (q (w 0x1c9c39982c18832 0x136439b80331496 0x240c3958ac90e22 0xfc3a3822b0e5e) (w 0x260c20785f28457 0x8ac39f847505b2 0x12a2207c0330882 0xc1c1d483310b6a)) (q (w 0x20243eb8a250e5e 0x9a413685f30bea 0x1c440198441092a 0x2ce439f440f881e) (w 0x260a2dac2bb0456 0xcc115873f081e 0x1cba207c7370b6a 0x24422c8653012e)))))) (q (q (q (w 0xcc207872b02fa 0x121416482c688b3 0x1b34120860b100e 0x9ac13683e508b2) (w 0x8ac39f84750066 0x1c9c399840f0e56 0x67404886528483 0xeba207c22b0e7e)) (q (w 0x1166134826d01ea 0x230c4548187054d 0x1164397844d067e 0x134019819d0ca6) (w 0xa442da822b0e7e 0x61e120840f0e56 0x19cc22d81b90dcd 0xba423a84950066))) (w 0x8ac39f82410ca6 0x81f 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1842008532686258180),(5,130868728892618215167950853),(6,193140408490553001469529890820),(13,9740061028098951421956),(14,9740205152083120300036),(15,95119098454161),(25,1695856),(30,14942214005766452543494),(31,1695912),(35,99135754527523827993837585),(38,995364245246484533),(44,72845197015620544632070284),(47,15975249690491451768851),(51,12544200349672429264915),(71,3137913),(75,810717759499149337),(76,136351522816025),(78,113807574376473),(80,139104932995304),(91,106389051217824414605484053),(93,14020088513050473627693),(99,774685663407996969),(100,1860053724232826930),(105,14093884496544901898271),(110,141303955193952),(132,53199119357137855168815157),(134,161631296618535),(138,6957158679035360798895278043725865),(142,1535796200598241372),(145,127556771979416),(150,1819512526661320747),(155,2039866),(161,76170296584038411727503456),(164,995408230208635053),(170,15975375790182915981350),(174,742796666782169733297973993489),(188,14647012061241271173124),(192,13208440776058035019814),(195,1153035312584171573),(196,309517654397539377514107281445),(203,12147916861),(241,21103888012464947428256283774805418025),(250,1062962773569675421),(254,11953868503918762827780),(257,12147990681),(258,1022603762376655272967687430245),(260,179226167279687),(261,179227241021511),(262,3763523139640452431888),(263,1638599),(264,1753287),(268,6973679969924859863092),(277,16711803005),(278,1769950938648330244),(279,9187383881097264046233),(280,8560262144282467025032),(285,2271899778577775274351287710793772),(286,9445746389463023165525),(288,1153035312584171604),(292,66498742254984565988728873),(295,126941195970631135958433804),(297,9445818464106203160752),(298,118761551626388),(302,1008923978503233625),(311,1153058408905695385),(318,106389051217824415410814993),(320,12396644407632368042000),(321,12396716465226405969936),(322,12396716473473078755344),(333,14647120165776485146642),(335,107598235323379625314517013),(340,13245158608425414328340),(352,314474553079777633937241317449),(403,15237582615369187237914),(411,106390158035981287140098077),(439,15237506058024617959494),(441,1135030266232471708),(442,309521885268959629844599250964),(443,1008875043323379757),(445,14967087318),(448,76171514163677233965932569),(452,12913153249393756520478),(454,15034212570),(455,14967062742),(457,2393564522011669832017055712936006),(459,111225344864159682825412653),(460,7727912532637671866965966688362585),(461,65305546110558776927524043133746167844),(466,13892788310),(467,92369178271797),(474,239),(475,38387305919409498479984711),(481,107598382910851808959569961),(482,2535603291981925496576195246571593),(483,1482909),(517,124826092376219787238793261),(519,9445665296634264674429),(520,102762421305909871135760404),(527,127556839088273),(533,1720497661725876342),(536,1153045214162182297),(538,14794640053176776130566),(548,13134626775416653520932),(550,126941897095542867908812885),(556,1153045214430617753),(565,210015244501043),(569,1909593320133902386),(577,12544182333623511449619),(579,136349710483542),(580,1153058409375523017),(585,1153058409979388057),(594,124826276785104381853261853),(609,210015244632158),(610,12618104422856315822165),(623,3383611),(624,2271892346101135253292025345753104),(625,756690502862282780),(626,1787965337157812228),(627,12961311744027297408760744597151334404),(628,14794766178158820032578),(629,14610172612439680614406),(630,15089787958356128956422),(631,1715937986401337432),(632,160630559199384287956843076351652633583686),(633,257522056057331805708234293268),(634,14351918195407746891782),(635,3547417),(636,140754200207561),(637,9777152703221035737092),(638,3252489),(639,3350797),(640,128452353245149422426816524),(641,118761685827679),(642,14757800630218742456338),(643,132504641413265),(644,15052948535398095282194),(645,267898183950914175001258628602374615798462124728041476),(646,15680281962288046235690),(647,1116958684795838537),(648,14056815318527750864904),(649,14020088513050473963580),(651,1724945735411712050),(652,3547421),(653,193132549993065123368197554182),(655,3350817),(656,812119194395164532798566768648),(657,3186983),(659,3252519),(660,37783433377473434097131561),(661,1139540462862180509),(662,2292174757820739162940200003551238),(663,10268688470),(664,3481901),(665,3547437),(666,1878068122742308914),(667,84634142240725252475920392),(668,3285297),(670,3416373),(671,2535529008023191561223478373023764),(674,170161456236168507727740851050985552158726),(676,3252537),(678,1693419987324903511),(679,3416379),(680,980563363679057017564230549533),(681,1711436583984922653),(682,25390246441303524050518020),(683,14499618272979467206722),(684,3252549),(686,3252551),(690,13134568225872584187940),(691,3481929),(692,3514697),(693,9335169526511678734456),(694,3285329),(695,14610298737421724516418),(696,991351),(697,14130737445697665949766),(698,15053020595190753755202),(699,170161456580979376626012010572018648236052),(700,1544801750316892210),(704,64682217331340772526268489),(706,3481959),(707,3481969),(708,3514711),(710,4783975407857349893058365734189857319774994505),(711,3166831055063687135480226230583240020671463430),(713,309517654065484471737709207577),(715,9298154428528259072029),(717,267426484283590783378655854660),(719,130306423758996),(721,1008916277895307353),(723,963880281621602393),(724,900803496814518361),(728,107599010140683813456879657),(729,3514721),(731,529898789746523374932995088436),(733,3088741),(734,3449189),(735,3121509),(738,103365905588333),(740,3449191),(741,1008923974476701785),(743,99517413433497),(744,1008920126186004569),(745,810740302104961048),(746,111225344837136434384470061),(748,14631403646),(750,111225344855152482161369129),(751,1945612220407250980),(754,309521886523486864888958779480),(755,13134568226422339772457),(756,13134550210372683866117),(757,38388007008284187879596092),(758,8117549280515801194636),(759,107598567364772951415431204),(760,62569290434705825607721047),(763,102762089264516544363667481),(764,140754468700221),(768,1139541012483276844),(769,2576128492272046993798200480104454),(771,940937193163656650380506791956),(772,139104395952301),(777,756651471541936168),(778,13134550210373489336356),(789,17181909205),(791,13134536690777708634148),(841,1715941285204729959),(855,1391679362986295346),(880,1860056473280585831),(885,1878060425221546052),(890,983098),(894,85772175327260),(925,113809655013465),(968,131949516365925),(969,16107118697),(970,131951663906902),(971,1720444884832100455),(972,1720444884831969367),(973,1008923977697927257),(974,132504977023145),(975,106389641527145573267013661),(976,20771398466877200190820725608786477060),(977,193133457167108237248782532614),(978,1139547610493296793),(979,13909417057455933194285),(980,7637524072394820198460),(981,33615953909756450349072306871418365109981552033798),(982,1711436585125773371),(984,1153060608667295957),(985,262470492037476332790507159556),(986,17614319690375003757726382730969661444),(987,12617949205),(988,292188005484524000307753648198),(989,3416405),(990,106390158035981836896362576),(991,3481957),(992,2924853),(993,1391671665465532452),(994,2576128492272047016320048250077190),(995,1153060607526346940),(996,140754200436905),(997,1482773),(998,3383655),(999,2941285),(1000,96768365895825),(1001,14295670937),(1002,140754200207513),(1003,3416445),(1004,123709890928846),(1005,3514709),(1006,37782658519623655907237908),(1007,9187455939787927240776),(1008,15101182113),(1009,106390084249006641569308697),(1010,1121528813467664553),(1011,117110606307485),(1012,139098421887000),(1013,1711436583582261277),(1014,2793781),(1015,37783433399986485908176946),(1016,3547445),(1017,123314344747336099095494722),(1018,34155881083305464107999273),(1019,140754200109225),(1020,3449175),(1021,106390084249006641368006681),(1022,4685981958111478079573),(1023,1139540462392541341),(1024,106390158035981836896362528),(1025,3088743),(1026,13171538285659498971196),(1027,3449209),(1028,3383679),(1029,2576175538829575279716924261998652),(1030,2576168112700828914875934930878544),(1031,111225861386506744732852297),(1032,314473646385435442063478226985),(1033,1661896990164615260),(1034,240188780772721990180549558340),(1035,103367511472574634463518793),(1036,309521885637935054162676383776),(1037,136904768659609),(1038,1153060607123488925),(1039,118761550553109),(1040,2150158270771006118235229424582662),(1041,136904768757976),(1042,13134568225872584024105),(1043,38388006967746293205008420),(1044,900818892795478041),(1045,140754200223957),(1046,2576168112700718175857000131002448),(1047,9445818464106941382825),(1048,977391630326628438),(1049,1157524068603199540),(1050,132504641413273),(1051,756693258352721960),(1052,14228258900),(1053,977391630326628436),(1054,1720444884228038715),(1055,302088502672506680650905305108),(1056,3088725),(1057,1482925),(1058,11611218056),(1059,97318121373740),(1060,1153058409979510953),(1061,16980025492),(1062,114852565098906732856778781),(1063,136904835653801),(1064,12544330953511867547668),(1065,136904768561305),(1066,1139547611097170093),(1067,136903694819497),(1068,136902687924377),(1069,2072757),(1070,138542559109149),(1071,3416421),(1072,3023205),(1073,314473646274691918979631038534),(1074,2924885),(1075,127554960040072),(1076,76171477301769266433228960),(1077,1121515065813483632),(1078,16980582616),(1079,139104932765849),(1080,13134626772667739963428),(1081,136904768659657),(1082,68727530299445),(1083,309521886043803961129003819081),(1084,1711436584052031547),(1085,14020097521898190503981),(1086,1873563973359304792),(1087,16980025517),(1088,1139510221727957016),(1089,9445872497405791477960),(1090,1482813),(1091,140754468700333),(1092,16980517037),(1093,12580949703387970306068),(1094,16980582632),(1095,3800484190580992712740),(1096,1085478022927425672),(1097,1715941284600668219),(1098,1139529467276009625),(1099,140754468700317),(1100,140754468642973),(1101,16980025501),(1102,14295670941),(1103,1153058407294771353),(1104,103366241001625),(1105,9335043381186522153100),(1106,1139543209493790893),(1107,111225861386506744800010320),(1108,3449173),(1110,1116991671687782437),(1111,11585127268431583133738),(1112,1711437685778645052),(1113,111225344855152483302244369),(1114,14093884491596093464663),(1115,16174923953),(1116,1121506819946389657),(1117,8892344074404938514585),(1118,140754468700341),(1119,309521886523486867637536489532),(1120,3383639),(1121,4686035998007800537148),(1122,1603409567697117252),(1123,77380144848943669944123561),(1124,139100905521196),(1125,102761941677051505598177305),(1126,1139547610761887917),(1127,140754200305817),(1128,140754200223897),(1129,102762421346446116274118676),(1130,102762421305910970848714772),(1131,102762421346442267177754644),(1132,102762421346442267177951261),(1133,107598567396306945705582628),(1134,1153058409979502793),(1135,38387453524891685003911241),(1136,139104932995241),(1137,36574359961389869128417316),(1138,140754200109209),(1139,13171245513746675957780),(1140,117110606307481),(1141,139102516584601),(1142,108203214782563847118708809),(1143,14462598659850004201478),(1144,106389051208817216625811481),(1145,1715930838636208196),(1146,37783433354957087979372604),(1147,1153060606653604000),(1148,108203214751036999385817126),(1149,9187527980337723318381),(1150,309521886228293921512698118192),(1151,16712081577),(1152,2393564522011522253559766091800596),(1153,16711950551),(1154,309521885453440587979123294228),(1155,2535603290470436162648534027829268),(1156,13134568226422340100169),(1157,12544339963460102823956),(1158,102763306790159455309414420),(1159,18777556473199826381465015018365960196),(1160,1535786853541388356),(1161,32644834507273716128882708),(1162,1715930838636208164),(1163,309517654655852345188011106340),(1164,11812544617),(1165,77379554485583715747102880),(1166,12147990676),(1167,1711436584052023349),(1168,37783433305408145155653652),(1169,14020097521897922068509),(1170,1711436584387567645),(1171,132504641470633),(1172,136904768676053),(1173,1153060609002799309),(1174,1720444883154165819),(1175,13872496543863264813144),(1176,13872496541113680330839),(1177,106390158035981287140491293),(1178,12544222866021097381913),(1179,1720444885033467998),(1180,1891580571160510556),(1181,11363757331797655191572),(1182,136354073247864),(1183,75263897385251419312423110),(1184,1008859096646262821),(1185,684576283438653464),(1186,131949784834093),(1187,12618104419557713813574),(1188,34156213151735780800331821),(1189,113945870599076777038479420),(1190,12544200349672563974164),(1191,119860459110452),(1192,3088727),(1193,13825876137),(1194,119687825596956837415600194),(1195,92362533871653),(1196,963836847422382165),(1197,15975276702193544232968),(1198,8855126272651542863957),(1199,10268491862),(1200,995415928669397190),(1201,92369245093928),(1202,13909408038711806238761),(1203,1135028616360632473),(1204,309517654397539374763851620377),(1205,257522056795260124798828969992),(1206,1085495064887763046),(1207,1008889887535603797),(1209,1711437685778513980),(1211,2576145827663652890332513010057222),(1212,13171506753864769265734),(1213,59157542089216054855065195877165727765),(1214,2576128491667288936085706539925510),(1215,119860459012136),(1216,85770296074293),(1217,1693419987928932440),(1218,1080962877890625573),(1219,123153423212629),(1220,756688303839027224),(1221,102766959772414902783942681),(1222,1153034766922391712),(1223,12544222869320035377172),(1224,13134590746069945851940),(1225,14093884496544566927454),(1226,14094316844858177626215),(1229,37782178872757490272149529),(1230,103907338846236),(1231,140754200436937),(1232,14093884494345543311407),(1233,15385039467770273931300),(1234,14093884494344469569567),(1235,16712081624),(1236,1860053724232704050),(1237,1720444884832141391),(1238,1540297599323136085),(1239,141304223629408),(1240,1139547608748204189),(1241,12544182333624451440660),(1242,1657386792259280944),(1243,1157564200911765600),(1244,141304223744096),(1245,106389051217826065685323808),(1246,32040223973968166032490512),(1247,15385134061505196023827),(1248,58491873388690326251051778699778261008),(1249,106389051208817216625811473),(1250,108203546837467422882717769),(1251,19948973304261589440970756),(1252,9335119974267567374380),(1253,13134568225872584286281),(1254,8121032745),(1255,1139541012483276900),(1257,119860996178004),(1258,1720497661725851766),(1259,138553096503420),(1260,139104395952309),(1261,1153054009583960224),(1262,102763306790157805840179220),(1263,15237542078024470118470),(1264,108203214796076295335501894),(1265,954831848063475796),(1266,1657386792527921231),(1267,1531274456747122755),(1268,1585320401323098191),(1269,103915995889692),(1270,13134550210373489074181),(1271,7822320273704750841881),(1272,12544200351321898524740),(1273,99515735457820),(1274,15385052987366054371333),(1275,279805582444985181619504750612),(1276,2190750330402161762012256058769428),(1277,1153024870512304281),(1278,72844163925875579257790517),(1279,136903493492905),(1280,136903627710633),(1281,309519165554800378403080085529),(1282,703177749821822150881258446868),(1283,120960574455877),(1284,12544200349122673451028),(1285,16175136937),(1286,309521886043776930733535469588),(1287,1121490871658397740),(1288,136896043548758),(1289,32039744327098153717252100),(1290,1008910226822627356),(1291,445696197576091852202434011161),(1292,309521886228275893918706802729),(1293,13134568224771998818345),(1294,13134644787616005070889),(1295,1153054007906115744),(1296,99515734900764),(1297,309521886228302930912586891324),(1298,14093884496544365551703),(1299,1607853794636169276),(1300,37783433336941037450797097),(1301,1121528810514522272),(1302,14056927951404959334448),(1303,314474553079809160784839671856),(1304,1139543210634739869),(1305,103915996004380),(1306,1153018273241235613),(1307,279805582444985181619504783385),(1308,13134563722822712401961),(1309,990910679573168328),(1310,1121518367436087494),(1311,3991994022093162792972664185696610467493052422),(1312,262473817026211141840734928902),(1313,116560849698868),(1314,959377234703098004),(1315,841835800446736092254993555485),(1316,106691540900119108827791428),(1317,140754200305877),(1318,475189),(1319,15532667476201741918281),(1320,262470492037476334439774601220),(1321,3984960646214058680393),(1322,13171389648178554486852),(1323,267426484283608802176017252420),(1324,139104932864216),(1325,314474552895314696797960904740),(1326,9150666052574953808009),(1327,1153034766922358941),(1328,1153060609002479789),(1329,14093884494345342271579),(1330,1139531116745236628),(1331,1121528813467279513),(1332,2576170576490284032236265043787782),(1333,76171514163694828769681433),(1334,519972560441794387891579454375607220174854),(1335,118761551593565),(1336,10268360762),(1337,2393596711475411629306548742307908),(1338,103367511432038939215175750),(1339,106389641527148872808988745),(1340,106389641527148872540430368),(1341,1139543212514050236),(1342,1711436585059000380),(1343,1720444885033468014),(1344,13208440776058035019846),(1345,314474553079800153585719148592),(1346,940937193163728710173769506836),(1347,136905372664009),(1349,309521886043776935682948923472),(1350,94905178111042244170719258),(1351,13825745053),(1352,85770363707453),(1354,119860458913820),(1355,102766516987549622677020701),(1356,309521885637935051961773850653),(1357,954846687443263509),(1358,136905372278936),(1359,102763306745121806009704468),(1361,1715941285406097502),(1362,1008923978503487577),(1363,108203214796077944535818278),(1364,14056991003448674394150),(1365,14130777986340447813677),(1366,38388006967746293205270566),(1367,1157562007659872340),(1368,16711950549),(1369,141303955308656),(1370,13134590746619634556964),(1371,13134644792563942072356),(1372,1157562008465277024),(1373,1157562007659970644),(1374,1157562007794090070),(1375,141303955193958),(1376,141303955292272),(1377,13134590743870720876589),(1378,136902687924376),(1379,309521885305853122939820679193),(1380,136904298799273),(1381,16711131259),(1382,77380144830929271703249072),(1383,16712081640),(1384,2576168112700828883344689084383282),(1385,1153060608667132061),(1386,136905372639433),(1387,810742499315785787),(1388,37783433377474536360345636),(1389,1607853793696514108),(1390,107900983296126195266633801),(1391,93091900251237576618647572),(1392,309521886043808464728631050300),(1393,309519165960682791220285775897),(1394,4237314471934450431324449309025285611068719110),(1395,279805582444863566835836362772),(1396,2535603290470288584192343247396889),(1397,1153054011328954544),(1398,14093884498194169970782),(1399,2535603289261842402441629530554413),(1401,10201522200),(1402,124825944730198607066185798),(1403,108203214751036998446268454),(1404,102762421346442267177754649),(1405,4685981958111478079561),(1406,230051983825172150297876859747769747275835),(1407,93091900251240875354857492),(1408,102763306790159455309299732),(1409,1004423127924121800),(1410,1121519466947715272),(1411,75262273670896483157049369),(1412,1753113),(1413,13134626775416519172169),(1414,314470925970277396722475245613),(1415,309521886523486864888958820437),(1416,13872496543862593724504),(1418,314470926117855854012699901988),(1419,1697926886695116887),(1420,1616862092798517307),(1421,8855401018066328952872),(1422,140754468577468),(1423,131954817966121),(1424,16107503721),(1425,14094393435189236678708),(1426,1139541012484047021),(1427,1720444885033295959),(1428,68010268680586249578479773),(1429,1135043461646319725),(1430,9150269673679700271125),(1431,98962891939877),(1432,68727060930662),(1433,1139534415682732189),(1434,13872496543862660718665)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2296181,get4 s2296181 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2296181 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x121422dc3e50e65 0x1084254860b100e 0xebc0b283310d62 0x9a413680ef03ca) (w 0xfc23a84950066 0x1cfc120865305d2 0x1b3420781c50456 0xf945874187830e)) (q (w 0x11d424a840f8832 0x61c39787330b6b 0x904115873f0066 0x1c4414883c4830f) (w 0xbfc18a83310e56 0x1cbc218823d08b2 0x9040c387330b6a 0x8ac39f84950066))) (q (q (w 0x125444288be830f 0xcc115873f08ea 0x1cfc07a873a847b 0x8ac253818709ba) (w 0x50a120c0330896 0x50e16484a70406 0x294218c02504a9 0x194c0a18459810a)) (q (w 0x8f41648241013a 0x61c26e8391007e 0x1cfc399844b094e 0x1cda04ec0330456) (w 0x2ca433981bf0f52 0x1ccc134826d0616 0x137407a809d0d9a 0x112c11584a7030e)))) (q (q (q (w 0x59408441438066 0x22fc0de86b1047b 0x1c9c02683ab0592 0x9a413680f50286) (w 0x1cfc23a8495007e 0x8ac253818709ba 0x1b3439980330896 0x6743294143813a)) (q (w 0x1cfc04e86cd0286 0x204ec7470456 0x1cda03ac06500ea 0x17cc40486e7107a) (w 0x9fc4e141438066 0x50e0a18746830f 0x1432115c4a10351 0x20c15a4241887e))) (q (q (w 0x1ac622d80328b6b 0x1c9a366c31714b1 0x9ec57e473b9396 0x240c393872f03e6) (w 0x1104135826d147a 0xcc3a3803f0e6e 0x217c39d46e78dce 0x271439785c71496)) (q (w 0x1c44373872b15f6 0xb241e783ff0e66 0x1d1c019848d0916 0x1d0c266803f0e6e) (w 0x1cba39dc40d013a 0x217c56145f18be2 0x27444687428f53 0x28dc3d887268f5f))))) (q (q (q (q (w 0x2bec3978b330ce6 0x1ccc3d783ff0e22 0xcc134826d0ca6 0x133401f87370e8e) (w 0x17c2339c09d0e86 0xcc339889f04de 0x133401f87370e8e 0x1b9a137c09d0e86)) (q (w 0x194c1718733079e 0x1c9c44687110e5e 0x28f4500890311a2 0x133439d826f0e56) (w 0x1d0c01f826b04da 0x2184227403f813a 0x24c4399426b9396 0x1cfc019814304df))) (q (q (w 0xb24179872b007e 0x9a4136835f0752 0x9ba134c09d0e86 0xcc397814305aa) (w 0x9b61d2803f0e7e 0x17440a186b10909 0x9b601f873f04da 0x1d0c13684d304d1)) (q (w 0xb3c1d2409d813a 0x2743938143090a 0x1212134c03f0e7e 0xba4242426d85ca) (w 0x1c9c0a182690ca6 0x116c01f873f013a 0xce01f873f0066 0xcc3a3847b0e6d)))) (q (q (q (w 0x1dfc1fd877c8067 0x2760f988ca807f 0xdac1ab83691529 0x1dbc17e87628287) (w 0xfa41dd42698f16 0x1a744ff871a84df 0xe941098b04874b 0x11ec0cc847d0eba)) (q (w 0x7cc48843a59562 0x15c092445b813a 0xb9c38b412580a6 0x5f404b45d185c6) (w 0x194e23d87690be3 0x1df208ec11d13b9 0x2543298673953a 0x194e23d81990d3a))) (q (q (w 0x1c6c1e782e708b5 0x1e0420c8ac91046 0x194c3f2877d14b2 0x11a434e874f0ee6) (w 0xe961d2819908f6 0x5f44468097007d 0x1da40cc869d08ea 0xe9423e875d05fa)) (q (w 0x21d4482445b88f6 0x11a42338653867e 0x116c3c046b188ea 0x1d3c3b480770d62) (w 0x11ec3ae82f705fa 0xe961d282c908fa 0x24f222dc40d1221 0x1dfa358c35706d2)))))) (q (q (q (q (q (w 0xe9623a847b074a 0x2ca373c35b0bb1 0xcae06580d10656 0x1f82020c0330081) (w 0xcc45b47118066 0x90e01982428e4f 0x276a395c03311ed 0xcc3ce472f8066)) (q (w 0x1cde019898c8e67 0x297a39dc033151d 0xcc4d8473f8066 0x7d601981f48e87) (w 0x2c923a3c0330fb1 0xcc4a9479d8066 0x1d9423f87828067 0x1ec61b482428f5f))) (q (q (w 0x1f6635a847f0d75 0x220a3f0c47f0ebd 0xf5c38d47e586ae 0xf5434e482387de) (w 0x272411c8230d1e 0x664352409d85ce 0x66434a4861874a 0x22ae26c87709107)) (q (w 0x1e3a45bcb050f5d 0x22da47bc3a5099a 0xb8c32948b793fe 0x22ac45b875700ee) (w 0xe94234846709b2 0x194e47b88610902 0x25fa45bc4190ecd 0xd6c4e948f786b6)))) (q (q (q (w 0xd9c33a4911896e 0x272c3b449538e96 0x6c437a49718ece 0x272c432809c92eb) (w 0x1e0c3bd8757131b 0x1c8c1ff86a4932f 0xe9423489969333 0x1cee39d8736932f)) (q (w 0x103420e88c90969 0x1f244cb87890ef6 0x20ac180872310c2 0x12343c1847f0eca) (w 0x265a430c653074a 0x21843c786a511f6 0x1ebc415848b1332 0x194e32983a50332))) (q (q (w 0x1e3208ec33f0239 0x11fc3bf48618ae2 0x11e43ae48c98ec2 0xd5c49e499788ee) (w 0xe7249ec4b7163a 0x6c434149b18506 0x27461ab85d89387 0xf024edc35b096d)) (q (w 0x2cac25549dd8f7e 0x1f063e083c0946f 0x1cfa464c9971191 0x6cc3744997839a) (w 0xba44f74a598eaa 0x6741d2878c93df 0xdb425d43a58ca6 0x11f43ae46538866))))) (q (q (q (q (w 0x2bcc04887af08f6 0x7cc16f82a48f5f 0x28b42554a5f88d2 0x1d241698712945b) (w 0xb2c16f87149513 0xd6c1214a899512 0x23d60f988f4951f 0x124249cc33f1271)) (q (w 0xbe444a4a93860a 0xe961d287ae912b 0x5023d7c0f10081 0x1caa0a0c423005a) (w 0x40c35b442389a6 0x1c8c23e87149543 0x2bc624a8a989593 0x18743dd85890b19))) (q (q (w 0x1a522c6c2910c2e 0x1c8257ec6971186 0x251c3194b059186 0xdfc53a49478022) (w 0x9f6070827c9627 0x25324d6c8c11359 0x12124a6c34100fa 0x10b44a74b2587da)) (q (w 0x12840bb80c89653 0x1d8418887489667 0x12dc58e86e6966f 0x2cee0f981149673) (w 0xefa59ec7d30e95 0x1be259fc1f314aa 0x12842604b418936 0x2d1646184869687)))) (q (q (q (w 0x81c24289510589 0xf4c277495187be 0x16de2db86d8968f 0x1daa480c07d1201) (w 0x2d261fd8767138a 0xa440f982a91389 0x2d2e14c82c28553 0x1b0a5a6c4ef0959)) (q (w 0xdf44dd4b4f883a 0x2d463eb89229377 0x14aa5a9c3d70eed 0x244368452b86d6) (w 0x2d5e1eb8a1c96ab 0x26b624289ad0be5 0x1ad43568afb0d79 0x2d6e07e888e96b3))) (q (q (w 0x19f433f8afb0ce1 0x2d7e201881a96bb 0x264a401c8030909 0x90a5b0c485011e) (w 0x9525b1c4b706ae 0x1e4c4d64b658106 0xb541658752935b 0x2da60f9887096cf)) (q (w 0x23de25b8b1d11ed 0x10341988a550785 0x1c7a1e1c4b5096e 0x1ec252ac77f07c6) (w 0x128437a47b186ae 0xa8e15183be96d7 0x28c425b835b129d 0x127c4bb4a318992))))))) (q (q (q (q (q (q (w 0x12fa5b6c4c30982 0x29da534c97714d2 0x252253bc37f05a6 0x99426149498882) (w 0x1b42414b6f84ce 0x2dc61e983c88907 0xf0630585bd0781 0x19525aecb5d0ced)) (q (w 0x19324b7c2ef12de 0x7ac0f386ff1196 0x127c1be84c083d7 0x2dce21984ba9197) (w 0x6325baca8f096d 0x9dc1d149439286 0x7e41564b77867a 0x2f601480bc96f3))) (q (q (w 0x26c25bdc7c90d31 0x26c627686030b06 0x23da4e7c9cf0969 0x132634f86670992) (w 0xf060f983c10951 0xc961928295015d 0x23de14882cf054d 0x11225bec3d70bcd)) (q (w 0x2dfe43d84270b7e 0x2c5607d841d1629 0x2e0622083d1145d 0xdbe242836f0be5) (w 0x1d8a5c1c3fd1415 0x7a41e44b858122 0xd2c0fc82a4970f 0x1e5c04789829713)))) (q (q (q (w 0x2e362de89ca9717 0x162a47ac41911e9 0x81c46a89df93be 0x5400585de971f) (w 0x2c52005c02b020a 0x79c1dc401587ba 0x99c13288628bbf 0x16f41df486384c6)) (q (w 0x218a58ac4ad0c16 0x90a431c7290522 0x10cc25c4b9186a6 0x2c7421b4b9386c6) (w 0x149c0864b95896a 0x235616688d48a4f 0x7cc5cbc3e70771 0x2e3e1488b8e9733))) (q (q (w 0xd261a484250951 0x2e6e1ec83e50ee5 0x802440c8810c91 0x70c0c7425984b2) (w 0x25be1c8896e973b 0x23e2287c2eb0a1d 0x75432948f988fe 0x2c4e23e8b128ca7)) (q (w 0x2c32124c10f0491 0xb2c4804b0d87a2 0x9ae1ed826a9203 0x2bc2154c2cd0551) (w 0xf6c4054af1837e 0x1636169858c9017 0x15da005c1f70015 0x2dbc5344577874a))))) (q (q (q (q (w 0x142e234850a94d3 0x2c4a4d8c9e91361 0xb2c4a64b138596 0x24061d28900929b) (w 0x5259fc3d5167d 0x1bc005401582be 0x142e148850a8017 0x2dbe0fc841b0771)) (q (w 0x198a5ccc4191731 0xee25cfc7630122 0x3c1e64ba1884a 0x2443ad4ba38022) (w 0x2c561eb8b14974b 0x1d525d3c7d30ea5 0x2bec32b4ba98fa6 0x1e7425d4bab8cba))) (q (q (w 0x2eb60bb86f48f3b 0x1d6252dc42714b5 0x24fa5d7c2ed05b6 0xf74347493f85ee) (w 0xfd438d4bb187b6 0xa125d8cbb10d3a 0xae2142c4f50af6 0x40c52d44f584b2)) (q (w 0xe0c2358a8c8af7 0x144a235c4a10152 0x111425f4a8d892a 0x2ed60ff82429767) (w 0xb5c4004bb78562 0x27c619c89f09003 0xee259ac3eb1669 0x5123d0c9f10f42)))) (q (q (q (w 0x12543a040c5818a 0x15b428a41459356 0x15b6213867a8a2b 0x9941318a750e51) (w 0x27c61a080be9357 0xf2a5dcc293054d 0x16ec4844bbb87b2 0x1b9e1b686e6977b)) (q (w 0x2efe17482e30ed9 0x2de251bc7d7146d 0x40c46d433d867a 0x2a7e0398a9e91b7) (w 0x2de620c83e71225 0x15925e0c10709c9 0xbdc3ac4bc38206 0xd5c4bf4bc58e96))) (q (q (w 0x2f2620c8ae2978f 0x194e0ea86531221 0xee2488c36912fd 0xba4497424b8496) (w 0x2f2e24d8a28925f 0xeea5e6c3ed1451 0x133435f4bcf884e 0x2f4e1a38b4c97a3)) (q (w 0x12d25eac3ef1439 0x219446a4bd7899a 0x2f6e11f843897b3 0x4f609481590279) (w 0x1464299815d0b1e 0x109c24d84af0c22 0x163e06f8347036a 0x9ba5eec23f086d)))))) (q (q (q (q (q (w 0x54425f426f8b7a 0xaf42424151834e 0x20243e68a811326 0x2f7e42f85f50b72) (w 0x174a1e0c4270781 0x3542604be1838e 0xdfc16240d58352 0x1eec3eb860697c7)) (q (w 0x15fe2ac857e8c0f 0x125e24b84150951 0x2f9621081c10961 0x12a25f3c27b1431) (w 0x230c5594be991e6 0x37c5784beb81ba 0x2fb62df8b5695e3 0x20025f7c3fb091d))) (q (q (w 0xa3457548018b5e 0x25e44124bf180a2 0x25aa5f9c3a507ae 0x1f6c1564bf5840e) (w 0xd34254860f00e6 0x2fe60cd878c97ef 0x2fee36e81b90cd5 0x270e5fd89811385)) (q (w 0x7dc29d8a1315e9 0x6ec279818d03e2 0x72c42a4af58206 0x15ce2b984c690ab) (w 0x2ff647c87cf0ac9 0x2e825ffc8ff0ea1 0xa6414b8a131482 0xb4c1038be29803)))) (q (q (q (w 0xc4442b4c0388f6 0x3014601871c980b 0x21ac593861d0b12 0x2c0c1c6486b8622) (w 0x24a4500884f058e 0x136406e886b157a 0x1f5455f84d71582 0x2f8a435cbff0622)) (q (w 0xb4c103861d0b12 0x11ec0488abd164e 0x37438e87890efa 0x187643787d50f0e) (w 0x24a63b580dd1495 0x1dd2581cb9d0d79 0x2c9c30b885f16ae 0x1df43c481c70f0e))) (q (q (w 0x64c0428b031252 0x2c0e3af869f010a 0xacc198891f0de5 0x217c3eb83bf03da) (w 0x24dc3ba89850c2e 0x12344398ac1079e 0xdfc3be847b0622 0x1d7c3c4861d1252)) (q (w 0x185a30ecb030db2 0x2d4659381bf16a2 0x2d445ffcac10fa9 0x1874041867f0db2) (w 0x24a43c4875f1606 0x300230ec7510122 0x24a642f85350bd2 0x2f54402c4271009))))) (q (q (q (q (w 0x2f5626b87d49607 0x20e418b828f1235 0x259c0f281c906e6 0xdce0b584d711a2) (w 0x22ee45d828f0081 0x19d45a8874b062e 0x246e26b88d10e92 0xdcc48d80e91469)) (q (w 0xdce3aa84d702d6 0x233a48dcaab164d 0x6f448d874b09ae 0x1d243aa83730d66) (w 0x2bd21b9c4d711a2 0x5dc10383ef074a 0x2f8c520811492cf 0xdc4190896700d2))) (q (q (w 0x94c0e686e90cea 0x20e4078817303ca 0x18c4392843b088a 0x1d3c10383a50d2a) (w 0x1acc3a5837f0e26 0x15cc25086e8822b 0x29044b54253874a 0x2ff44e981190642)) (q (w 0x18c4392840d085a 0x12cc10383ef01fa 0x1ba433a896700d2 0x1acc08a8a7b039a) (w 0x1c4c34a86310e4a 0x1d3c222874b06fe 0x20e407881e4822b 0x94c08a81cb02d6)))) (q (q (q (w 0x1d2c164820706fe 0x2234366848d0e9e 0x1a5438983ef06e6 0x124c26b88d10e92) (w 0x1d52078c75709ae 0x28ac0e386b316ae 0x20e208ac4d703ca 0x28c0c9411982e6)) (q (w 0x5ce26b81c703ca 0x217c08a80a30329 0x5cc3aa8b270c2e 0x233c182874b0e92) (w 0x1d5c3a78119091a 0x135c34a80f10d9e 0x21ac30e8bd50e9a 0x2a405584e68147))) (q (q (w 0x2a625081a9115e 0x2f92078c80516ad 0xe945994115868e 0x5ce19680b28233) (w 0x6a6250812b0481 0x228a120c419172d 0x6cc37842538106 0x1dca1b9c781065b)) (q (w 0x1df456a871b1606 0x1dca273c3470936 0x1c6c43983cf143a 0x10843058ae30b7a) (w 0x1972273c4e7022a 0x1aec273861d8fa6 0x7140e186f10cfa 0x139e3c081ad0d3a)))))))) (q (q (q (q (q (q (q (w 0x19743b98bc90ce5 0x139c4ff871b0fa6 0x227433e81ad0f02 0x2bbc38d44e7838e) (w 0x1dcc1e783f90ce7 0x262c32e46cd959e 0x2f9a402c3190602 0x22a4402871b1762)) (q (w 0x1b343be81150c16 0x20e634e83410722 0x2024252846b0a59 0x110c302843f09be) (w 0x57c2108a19145a 0x2afc1e787830fd6 0x1a7441c848d091e 0x14b624d87050c72))) (q (q (w 0x215c3b983cf0ce5 0xf143b94673891e 0x1974182875d0522 0xb24402871b1406) (w 0x45430588a90ce6 0xd0429688ff0efa 0x19f43c086bb0936 0x7140e381c30de2)) (q (w 0x6b41c884e70e9e 0x241c210877c878b 0x1aec24d834d0d9a 0x71c0e186f10f02) (w 0x19743ae80730522 0x6b4164831705fa 0x19f2273c3c50ed2 0x136424684e7038a)))) (q (q (q (w 0x1d3a273c3c50ed2 0xf143b484e71562 0x23cc43d43c58322 0x2e0c34e44e7884e) (w 0x804273879307da 0x6b41e2877f0ee6 0x70c35d81c70f02 0x1e0a296c78303da)) (q (w 0x1c6c3b983eb09ce 0x6b40f6852d03fe 0x71c3c081c30d76 0x163a0ffc3c50efe) (w 0xcc09044e781f6 0x2f4c34e83cf0a5b 0x1c1431c82ef09ce 0x1da22c7c49b0e6a))) (q (q (w 0x15c43b9858f0e8e 0x1e0435d81ff0562 0x6b40e381c30de2 0x24432e83c50efe) (w 0x654030889d0cfa 0xfac3b941ff8322 0x1c6c1e2877f0b1f 0x2d3423a88608ce7)) (q (w 0xb2424d81b90ce6 0xd1c1e2877f05ea 0xbcc3b4889d0cfa 0x216c3c041ff83fe) (w 0x7fe37881ff0ce7 0x2440ff83c70115 0x109c3b9408b832a 0x210c0d686bb0956))))) (q (q (q (q (w 0x23da0ffc49b0322 0x184042874f069a 0x197410181950cfa 0x22c3ae877f033e) (w 0x282c3c846cd878a 0xf3c366869d0ee6 0x182c4548807090a 0x1dfc04588c903fe)) (q (w 0x18743a741ff878a 0x1dfc0ff82cf05ba 0x22e045875d078a 0x7920ffc8a91001) (w 0x22c33943c58066 0xd04478408b8de2 0x122c18c84028c3b 0xc042464673891a))) (q (q (w 0x1d1e5ec85ee8d9b 0x2ea3c8c8d10eb9 0xcd425440bb836e 0x40c3b948018932) (w 0x7cc3b948058d76 0x21ae3ea865c9073 0xad2451c3110921 0x1e644af42f985f2)) (q (w 0x143c24285f31012 0xfc1fd83fd0e36 0x1e0c250896d079e 0x1b5c22583a50de2) (w 0x9444848af8116 0xa341fe8aea9123 0xfe0ce803e9193 0x5bc57581250081)))) (q (q (q (w 0x112c04586d7007e 0x1dfa01fc8af0cba 0x197401f84d7033a 0xfe04586d7115e) (w 0x1dfa457c1cd13f5 0x6640cd865d0926 0x2b4a478c08b0dae 0x66443548f3885a)) (q (w 0xfc34e808b0dae 0x23c42a2871a90d7 0x1dcc39a87050c72 0x1b5c0d9803f0d3a) (w 0x1d3c378849b0116 0x23cc5ba486b90d6 0x21ac3c088f3839a 0x241e0cd877e90d7))) (q (q (w 0x1b5c01f869d10d6 0x1fb449d486b8116 0x1f444588d88fdb 0x1dfc38d87d50e9e) (w 0x6640cd88f10cba 0x1dcc01f869d01fa 0x21ac33e81b102ee 0x21ae378808b0dae)) (q (w 0x241a478c3f9159d 0xfc34e886b09ae 0x12da01fc08b0dae 0x25c3c1486b899a) (w 0x22c0ce86d6920f 0x211452e812092cf 0x63408186bb02ca 0x1dcc49885ff0fe2)))))) (q (q (q (q (q (w 0x1b5c24080610efa 0x2443ae82d50116 0x19f40d8819b0d3a 0xfc4b3865d0106) (w 0x22c36b86f102ee 0x1df4045890692cf 0x1e0a483c65d007e 0x21bc3c0496d94ee)) (q (w 0x20c33e878316a2 0x259c3bf808b0dae 0x262e186886c92cf 0x241a4b3c967120d) (w 0x259e4b3875d0122 0x6224fdc92112bd 0x11bc236853f1662 0x18401f877d13f6))) (q (q (w 0x1b5c2668781067e 0x62638d82df0116 0xcb6045832d0dad 0x62626687810312) (w 0x63229fcb2f0a7d 0x1fc404586d7165e 0x1bc40bb891f0c22 0xcb419f80610d3a)) (q (w 0x22c36b84cd0f02 0x84411849fb8e9e 0x27ec1ff80251402 0x1d3c48381890632) (w 0x2de43b9418992ce 0x122a118c03f0efa 0x103446249fb8312 0x23542c887bf0966)))) (q (q (q (w 0x27ec3b981f300c2 0x227c38d89670e9e 0x18411887810312 0x227c38d89670e9e) (w 0x8c60c487910312 0x5dc4a680f91115 0x72c378867d0d76 0x1d3c03086d7039a)) (q (w 0x62425b808b12ce 0x17e43c882310d3a 0x11bc29f49fb8312 0xcb43c882cb1242) (w 0x1a744fd8781067e 0x1d3c03086d70462 0x6260c4808b12ce 0x259c0c4808b0119))) (q (q (w 0x6260cd869c811b 0x15ba118c9770985 0x2d0c378453f9782 0x202404586d7074a) (w 0x1dfc17084850be6 0x1b5c1d2874f011a 0x1972490c9670116 0x27ee0488967833a)) (q (w 0x2642501c08b0dae 0x280c3ae4a199782 0x2343bf892106fe 0x2343bf8b9b0f06) (w 0x257a046c03f0efa 0x197430588070a9a 0xd1c0ce81bf0962 0x1df404586d70832))))) (q (q (q (q (w 0x72c35d4921807e 0x2876206841d0976 0x40c35d81cb0f39 0x22c36b8a1d077a) (w 0x1e041598a6503da 0x217c04687731242 0x1e4c16a84850bea 0x1b5c1d2803f0efa)) (q (w 0x36c11849218116 0xdfc1a283a104fa 0x1e0c13d893314ee 0x18e4490830f0e36) (w 0x16cc2f988090e0a 0x1d7416a84850bfa 0x1df43c9808d05f2 0x22c36b83a5007e))) (q (q (w 0x36e04586d712ce 0x1d72118c977097d 0x17d43dd88f713f6 0x2864410427d890a) (w 0x1f413e43a189d6 0x36c3a782e10682 0x1e4c04586d7074a 0x106454240db807e)) (q (w 0x62c258427d867e 0xcfc20c827d0776 0x17d43eb885f0f76 0x1bc213ec3a5090a) (w 0x1b5c0c581830456 0xa920c1c0a70116 0x264414f82a30f6a 0x33405383270306)))) (q (q (q (w 0x1b403f865d01d2 0x1cd4382863900ee 0x1eec2f984df011a 0x73424285f510be) (w 0x36c33e8783074a 0x1dcc3c9827d0f02 0x22c36b803f0efa 0x280c589875c80db)) (q (w 0xe6c0f9855b0416 0x230439a8705077e 0x1eec4c7885f0be6 0xfc3be84850bea) (w 0x1fe04586d7074a 0x3a401283030149 0x674148865d0eba 0x7cc38d86f10232))) (q (q (w 0x2cbc34e85f3011a 0x19f404586d70ee6 0x120c48740a781b6 0x1c1431c80a70772) (w 0x1eec4c7885f0e6a 0x41c1d284850bea 0x1df43c1806d00fe 0x1b5c3b9803f0f26)) (q (w 0x217c3b98b6f0116 0x1df43c984850bea 0x22c36b83a5007e 0x107429586ba80db) (w 0x1dcc01f877d081a 0xee203fc0db0cfa 0x1dcc046807f140e 0x1e4c24285f510be))))))) (q (q (q (q (q (q (w 0x22c36b83a5007e 0x1b63c0806d0e9e 0x1fe0e4816510d1 0x1fc35d8103179d) (w 0x66c32e869d01d2 0xe4403684a7033a 0x36c33e87730902 0x1e4c24285f510be)) (q (w 0x22c36b83a5007e 0x1d7417c874e80db 0xbbc16a82e10cba 0x8ba036c08d00da) (w 0xcfc43c40a78422 0x60e41c82a481b7 0x2443ae88c30f05 0x16bc4b6418b865a))) (q (q (w 0xd044a6820b9152 0xfc3be808b0dae 0x19f43a184028423 0x1b43bf803f0422) (w 0x223424683190e36 0x62c3c084cd0f22 0xad20c5c06d0efe 0x2340c5874f0622)) (q (w 0x1b6483806d0efe 0x1d3a046c1c90e75 0xdcc36b418b8f62 0x29dc3ae42118116) (w 0xfc3be80910f06 0x8ae38d806d0662 0x12a4117c26f0c15 0x1dcc59784950832)))) (q (q (q (w 0xcc401f877d0f06 0x22c436878100da 0x182c48f86f084df 0x22c36b874f149e) (w 0x1e0420c806d0662 0x1dcc5b2803f0efa 0x123c1ff871b10da 0x154213ec26f0d3a)) (q (w 0x19f42a487d7037e 0x8ac13e81a30b5a 0x1dcc20c848f07fe 0x21b43c0826f0d3a) (w 0x22c36b87350e0a 0x120404a803f0efa 0x1b419881828457 0x1c6c3ae820b0522))) (q (q (w 0xc4418c83050e9e 0xfc3be822b0592 0x26b20c1c06d0662 0xfc04586d7074a) (w 0x1b41bf818b05aa 0x60c3bf80910eba 0x614258418b8f06 0x17d442f87d70776)) (q (w 0x1dcc3c984191262 0x1b4198808b0dae 0x1d7416a803f0efa 0x1dfc0c587810122) (w 0x1074462403f8306 0xfc483406d8d76 0x19f40d6873e807f 0x106424a8bf711ea))))) (q (q (q (q (w 0x60e1f381f305ce 0x1efc03687110845 0x223450888d50b22 0x1dc0f981830f02) (w 0x1d3c3b9877d0f06 0x2b145258a9d0e36 0x6643bf84d90d3a 0x1da404586d7033a)) (q (w 0x12da036c65d007e 0x13643b441839722 0x2e4c0c14185807e 0x134c01f87690396) (w 0x2ea0c1c03f0ed2 0x233c3bf418b8936 0x3d421188048417 0x1da4036808b0dae))) (q (q (w 0x291c3b9422b807e 0x8ac0c685430fb6 0x5dc4cb867d00fa 0xc5438d84d30de2) (w 0xc2c3a782ff0eba 0x22c36b819b0d3a 0x1da403683170efe 0x2cd43b9422b807e)) (q (w 0x1d7418a871b074a 0x1dfc04586d705fe 0xfc3b4806d062e 0xc542c7871a84df) (w 0x1da403683170efe 0x2f3c3b9427d807e 0x9bc2fa885f04fa 0x8ac3c0823d0d76)))) (q (q (q (w 0x1a74185874f01ea 0x1b418b877f0336 0x22c36b803f0ed2 0x1e0411e880484df) (w 0xc2c3a780f50456 0xc5c3bf819b0d3a 0x1b5c01f876900da 0xf12115c26f0116)) (q (w 0x6b401f876901ea 0x134c108426f80da 0x62401f876904de 0x1b5c18b877f0456) (w 0x1b401f87690116 0x6ec0c186ba8423 0x22c36b83670cfa 0x134c2fc803f0ed2))) (q (q (w 0x1b5c1b9803f0ed2 0x233c3b441838116 0x6160368185007e 0x1b407a823d0311) (w 0x22c36b803f0ed2 0xfcc019869c8457 0x126c0c1842111fa 0x5bc0c4418382ae)) (q (w 0x9be3bf808b0dae 0x60c13881df0765 0x8ac35d826f0efa 0xfc3b4806d01ea) (w 0x1b5c3bf804d0422 0xb3c4af41838116 0x22c36b83a5090a 0x182c403879300da)))))) (q (q (q (q (q (w 0x1aec3be849b0176 0x3d404586d70212 0x22ec036803f0ed2 0xfc3b4806d0306) (w 0x1b5c3bf804d0422 0xcc0c441838116 0x1bc20c4c08b0dae 0x60e3c081850306)) (q (w 0x1b40c2c7d10081 0x1b5c0c4819b0d3a 0x2ac43bf408b8116 0x1da40c1874f0116) (w 0x20242604183807e 0x134c045820a8313 0x1b401f87690306 0x1b607183a2807f))) (q (q (w 0x7cc16f833f14ad 0x22c2368be88117 0xcfc1f381f30832 0xe0c069839e8117) (w 0x77e4f187508307 0x2bc2054c1b50151 0x6cc379420b86fe 0xdfc51e875e8423)) (q (w 0x6fc491422b86f2 0x1284223857284df 0x83c481893e84fb 0xa8e48186d2853f) (w 0xcb65cc85bf1519 0x12040c888750da5 0x1a621b9c32d035a 0xe6e32c8199158a)))) (q (q (q (w 0x171a1f9cac3007d 0x1f245a4876b0f52 0x122c2468699178a 0x1962211c7670332) (w 0x1c5a241c1990faa 0xa7432c8ac50846 0xfc3d888870d6e 0x2ae43ea84830d32)) (q (w 0xfa211c76f0ee2 0x6c40c64483967e 0xa9408c858a8a57 0x1d6414881f3059a) (w 0x1d9c198813711a2 0x154447287168aa3 0x1f444588d48aa3 0x73435b86790206))) (q (q (w 0x1c5c25b81ad0396 0x154409b817711ca 0x15463b388d10eb2 0x6b40e58aa109e5) (w 0x4dc0bb84b70ae7 0x2f5a2c7c3d503e6 0x103408186b70396 0x16443df8971077e)) (q (w 0xf542c78331055a 0x1d9c0f982e7007e 0xe6c38b458f80ee 0x1d2c2a886590b1e) (w 0x1334211876f0ee2 0x24412e44238ede 0x1bb22c7c9830aa3 0x2443ac82910232))))) (q (q (q (q (w 0xfc2c785f30e96 0x1db43b789b9135e 0x4d4228458f8846 0x67432c41358272) (w 0x108c3b6858f0b5f 0x2b4c54784b88b1f 0x66c3b645f9839a 0x10232ec4230c73)) (q (w 0xfa33ec16f1192 0x1a7633e871707be 0x15ca35dc7af0e5d 0x232438b876703e6) (w 0x22bc33c807d0082 0x5bc35d86ed02ee 0x2e2a2b9c74b0d3a 0x15443b8803f0942))) (q (q (w 0x1bb43b685730ed6 0x1dbc32c865d0d32 0x1bb22a8c58f0846 0xf4c01f457382ee) (w 0x1db40ce85508b1f 0x112401f45518846 0x48411484008cbb 0x1db2114c2b1023e)) (q (w 0x1bc6211869d8b5e 0x2443ac8bdf0771 0x1d9c0f6803f07ca 0x1db437684a10452) (w 0x10340b288890ed6 0x1a641d281cb0976 0x72c25b89b90c72 0x154421186f10f62)))) (q (q (q (w 0x134449542298ede 0xac404f82b88c73 0x1182378c7b1013f 0x1e6c43e470582de) (w 0xfc438809110be 0x40c38b83eb03da 0xe943788bb50ece 0x154421186b70eda)) (q (w 0x2eda378c2290ede 0x1bc434e47118f62 0xb24532469d8846 0x17d40c6848500c2) (w 0xe942e1885f0fe2 0x10402180a88de3 0x137c3f8818d00f2 0xfc22485b90b86))) (q (q (w 0x6b420686790dda 0x12cc44c85730ee2 0x1c0439689af096e 0x1adc08183570c6a) (w 0x1bb40bb86f08ae7 0x7b425d83bd035a 0xf9420e809f086e 0x1d9c08185730896)) (q (w 0x8fc1ab819d0cb2 0x154411486b70d3a 0x27e3b784230eda 0x1dbc04f885b0da5) (w 0x217c0fc83b8813f 0x108e06e848c8453 0x12540c881ad0bd5 0x1dc4211809f0832))))))))) (q (q (q (q (q (q (q (q (w 0x2c22211c03f0ece 0x2bba211c42305ee 0xdcc3b54551869a 0x1d2c04f871711fe) (w 0x109c35b45738ee2 0x6440d681c315d2 0xb242b98a010eb2 0x108c3a583c70cf2)) (q (w 0x15ce3b8809f092a 0x1daa34eca010e2d 0x16443df824117de 0x1c5c2e881f3055a) (w 0x27c1a6857310ae 0x1a641e3867900e6 0x15ce3b384230e96 0x19e435b834d01e1))) (q (q (w 0x17460d681c50386 0x1d2c04f8acb0322 0x108e01f85730846 0x1d9a2b9c5d1013d) (w 0x12543b844238846 0x27c3b385730ba3 0x15ce2118659167a 0x1c5c378cadb1395)) (q (w 0x27c3b388590832 0x6b43a584230cb2 0x27c0408679069a 0x1a640ca80850e96) (w 0x108e21186590ae6 0x1c6e3b580dd0f91 0xfc2b986990846 0x1f0c0c644238322)))) (q (q (q (w 0x1bc6378803e8ae7 0x1eb239ac1f3107d 0xd34258474f8366 0x6645bd475d837e) (w 0x1db422580dd0cb2 0x27c21083ba8ed3 0x1dc23b7c3e70206 0x1dbc2de860b1162)) (q (w 0x1c5c04f8421037a 0x1dac3b687670736 0x16be35b85af0ed2 0x6f43b4c827007d) (w 0x1dc435b8103013e 0x2b742b2476f8ece 0x109c1668291007e 0x1d9c3a587590e2e))) (q (q (w 0x1f5446889410926 0x1adc3b7876b01ba 0x16be2d7809f074a 0x15ea3b7c7a71669) (w 0x1d9c2bdc1bd07a6 0x15ec01f4773807e 0x1db43b987708af7 0x16be35b809f0b5e)) (q (w 0x1b4a3b9c9651649 0x24123bec5af0406 0x1d2c12e834d0522 0x108c3b68061010a) (w 0x2443ac85af0da6 0x27c3be86790382 0x16bc36981950d6e 0x22fa12ec09f0ba2))))) (q (q (q (q (w 0x27c01f84770ba2 0x16bc36984230eda 0x181410287708ba3 0x1adc376849b0176) (w 0x9742e582c9013e 0x16bc36984230eda 0x27c0e085d1007e 0x2ee3b3876b0d6e)) (q (w 0x1b4a20fc41f0081 0x2ec33c85af078e 0x108c0cf876c8177 0x97432c85af0da6) (w 0x119c47145cb8d32 0x7f42bf82808ba3 0x2e0c2d14281848e 0xf4c5ab84850d32))) (q (q (w 0x11d405d825d0d6e 0x22c430588070b7a 0x16bc36984230eda 0x1d9c3b8803f013e) (w 0xddc35b809f0382 0x19e21bbc09f0d6e 0x16bc3698377113a 0x15fe42f887c86ef)) (q (w 0x282c1fe871712e2 0x19641bb874b177e 0x172c05d847704ba 0xf4c04f86b7084e) (w 0x1b4c211876d0ece 0x31205dc03f0b5e 0x16fc42640c58392 0x1dac0f984190482)))) (q (q (q (w 0xffc1fd87170ece 0x1a7212ec09f0922 0x12c430585bd1732 0x1d9c04f80dd0832) (w 0x168e432824086ef 0x1c5c3b581f30556 0x124423683ff07f6 0x6fc3b3837704ba)) (q (w 0x97603e809f069a 0x22a415581ed014d 0x29e3ac82910c16 0x37405388b70eb9) (w 0x2a941668717113e 0x261c3b6825d0eb2 0xb2414e834d00fa 0x30141cd40a7813e))) (q (q (w 0xaae45b809e84bb 0x1fbc29284990aad 0x54c0f88c01021a 0xf2412085e902fe) (w 0x27843b38af70aca 0x181430587cd0b7a 0x1cb438086350962 0xf6c04f83a5021e)) (q (w 0x1c5c01f82070556 0x54c293417f84ba 0x278457b83c90ade 0x1d3c376424187b6) (w 0x9042e387d7059b 0xe94087872d0e02 0xfc10382ab013e 0xcec3b3825d0e2e)))))) (q (q (q (q (q (w 0x27c0df817f069e 0x5fc048875882ff 0x1f5406e80a70e96 0x2eba06ec0a70e96) (w 0x83c06e8659127e 0x29c3a5825d0e2e 0x9442280ba814f 0x67432c80910f36)) (q (w 0x1b4a053c0a70eda 0x2ec05380dd9086 0x2ec0ce80dc814f 0xcb43b340dd8cb2) (w 0x27c21186d3037e 0x24fc40587588483 0x9043a5876704bb 0x83c3b58771037e))) (q (q (w 0x2a7401f86d30e2e 0x3743b68423158a 0x168c15640dd813e 0x29c45c871703e6) (w 0x1f404f834d01ba 0x1b4a120c4230da6 0x17d43eb8843059a 0x27c0538419090a)) (q (w 0xaae2c780bb0ae2 0x37415588910ed5 0x24a2155c0bb02ca 0x2442f4875902f2) (w 0x154c53e834f0ade 0x210c36981bf095a 0x12142fa885f0fae 0x1c0431a8771092a)))) (q (q (q (w 0x15c404f80a70e5a 0x1c5c06e858f0176 0x1d62053c7670556 0x9043a5893f02fe) (w 0x2ec0b284230da6 0x1d9c053876d041e 0x1db406e88b90e36 0x29e05d8165014e)) (q (w 0x7e05d801f0081 0x1c5c04f820f04b9 0x1d2c01f87670ee2 0x1bb43b383730366) (w 0x1b4c38b876b0ee2 0x27c2118ac5153a 0x115c0fa40dd803e 0x484062807f02f3))) (q (q (w 0x73c48e81650e7e 0x3743b6819d0da6 0x29c33c801f0cb2 0x7e05d809f094e) (w 0x66c36988430175 0x1fe00f86990eda 0x1d9c053c0fd0ed1 0x1dc437681b30ed6)) (q (w 0x7c34c84230da6 0x15ca062c09f00fe 0x1fb446a40dd922e 0x28543ac807d0dda) (w 0x234407e874b0e2e 0x1d9c3ea84930d76 0x66432c80c509ae 0x27c03f84230da6))))) (q (q (q (q (w 0x7c34c80bb025e 0x1fe07e8826803f 0x8ea04fc0b50111 0x2bec01f40bb8a7e) (w 0x6f40818768818b 0x2c744e884b682ff 0x9cc1a183a2839f 0x98c13383c883eb)) (q (w 0x12f425086e48477 0x8ec2e486190e8a 0x99c1d2873107a6 0x1334472424184ca) (w 0xf540f98a7284bb 0xaae133826304c2 0xffc3d242cd8e62 0xdce26c873c865b))) (q (q (w 0x1ee21bbc2e70555 0x1ce4398839b8832 0x98c13083cf07f6 0xa441c943db84ce) (w 0x1c94394801f067e 0xb241888305062e 0xe4e132826304c2 0x1c3c54482ab0e49)) (q (w 0x135c2498a931146 0xaae533801f07f6 0x7c55883770e49 0x1ce43a2870f012e) (w 0x6643488a9d158a 0x1cf41d2817d0ca2 0x26d21bbc7310482 0x217c2eb8ac302c6)))) (q (q (q (w 0x2a0429c85c70f9a 0x68c39c854b07a2 0x98c1d2810f0556 0x254398803b006e) (w 0x58e120873d06ee 0x1f5416489ab0e49 0x1d04266886d11a2 0x17242c4861915da)) (q (w 0x1a441eb823b0b9a 0x99413383a502c6 0xddc39882410e7a 0xe4c24741638e8a) (w 0x9060b1803e8347 0x16ac3a288090289 0x129c19f82ab93d2 0xdde2408373003e))) (q (q (w 0x51630c81450e89 0xb8c1bb43938ff2 0x108e14884f086ef 0x7a189c313003d) (w 0xdce240837306ee 0x15844048aed0e89 0x7a1bbc26504ce 0x134c00f4307860e)) (q (w 0x11b6265801e88af 0x7a077c0ef003d 0xbf400f43098612 0x126626c801e85fb) (w 0x7a265c4cf003d 0xd7c00f4317862e 0xc2e185801e86bf 0x7a267c4d5003d))))))) (q (q (q (q (q (q (w 0xd9c00f44d389b6 0x3ae075801e86cf 0x7a1b0c361003d 0xd9400f436386c6) (w 0xd761ae801e86cb 0x7a143c287003d 0xa2c00f42898512 0xa3e147801e8517)) (q (w 0x7a18ac315003d 0xbfc00f42fb85f6 0xbce179801e85ff 0x7a07ac0f5003d) (w 0xd4c00f435186a2 0xd561aa801e86a7 0x7a1c5c38b003d 0x3cc00f40f781ee))) (q (q (w 0xece1d9801e81e7 0x7a1d4c3a9003d 0xebc00f43ad875a 0xeae1d5801e875f) (w 0xe3200fc3b1003d 0xe4418d438d8722 0xc7e1c8831e8637 0x13721b8c39106e1)) (q (w 0x11ec43043918722 0x13561af89528763 0x236a26cc4d70925 0x11f45f144db883a) (w 0x94e074825288fb 0xfa26ec3070e21 0x3c4e343db87b6 0x35625080d489e3)))) (q (q (q (w 0x9f20a8c4a102a1 0xf445ef427d88fe 0x14e623d89508a4b 0x2bd229fc47f171d) (w 0xd4c121454b8482 0xeca2b9c3630ac3 0x26f22d1c31501ea 0xec01c803707ca)) (q (w 0x16be11c8237046a 0x15822dfc35f096d 0x1b2a2e5c4b7163a 0x3dc02046358482) (w 0x123233cc72f0cb3 0xc2424646998592 0x98c13084228d3b 0xa24232442384ca))) (q (q (w 0x1ade1e983b888cb 0x1b2a369c3170919 0x58e01f816310b6 0x1232372c2fd0919) (w 0x1541d446ed88da 0xd441214701875a 0x203420c89bc8e23 0x98c130839a8e2f)) (q (w 0xe6e0b1874104ce 0x1cf238dc3d1007d 0x11d43a2472d8d3a 0x1d6619482b08e97) (w 0xfc1e485c90289 0x1d2c0b1826704c6 0x1cb40a2c7310b1e 0x1cb624c873c8b93))))) (q (q (q (q (w 0x11d438b85c90b5e 0x134c3a28739092a 0x99c13085c90e5a 0xec01c803704ca) (w 0x1d0411c8237046a 0xf4c11d426782c6 0xbbc01f83d31006 0x1cc413387d30ca2)) (q (w 0xfa11dc5710c6a 0xfa2d7c74508f6 0x2b5439c45c988fe 0xfc39883d70736) (w 0x1cf418688570d22 0x88231ac5af0476 0x1d04131826106ee 0xdde31a870f02c6))) (q (q (w 0x641bb83ef1379 0x8d401d8039006e 0x18d43878239046e 0xf6c24743778b5e) (w 0x1d0432883770d22 0x1cf417b85af02c6 0x29244f443778476 0xadc1e7833103da)) (q (w 0xddc042881b05f2 0x1b2c133826304c2 0xbdc31a870f0482 0x95215bc23b0e7a) (w 0xadc1768651010a 0x904365826705ee 0x18d4387823b0e7a 0x58c1c982c48477)))) (q (q (q (w 0x1c3c11d872905a6 0x98c2d782670c6a 0xb3401f423b84ca 0x108a120c23b0e4a) (w 0x95611d87250b92 0x1ce4398847f0735 0x122c1e783f9007e 0x2792131c6cd0e52)) (q (w 0xe6c20c84671026 0xfe401f87390e62 0x98c396833f079e 0x1c940b187410902) (w 0x218c3a242678476 0x119c24782c90602 0xade133823b0e4a 0xadc1b988530ca1))) (q (q (w 0x58c3a0826304ce 0x1942131c23b0e4a 0x58c3a083730346 0x68e245823b0e4a) (w 0x1eec0d18a5f1379 0xcfc16f89e90b5a 0xe401b848b0e5a 0x8e411b82350076)) (q (w 0x58c3a0823b0e4a 0x68e131870f0902 0xb7c40a81f31379 0xdc1328261067e) (w 0x8dc11a803b0072 0x1d0411d87250472 0x11a4131870f02c6 0x1ca412a89bc84c3)))))) (q (q (q (q (q (w 0x1cb4246869905fa 0xec01c803704c2 0x120411c8237046a 0x68c1e782630e1e) (w 0x98c120870e806f 0xaaa01cc699006e 0xe4396833f05be 0x1204131870f006e)) (q (w 0x8ec39281630e82 0xe6011811e806f 0x58e020803b8066 0xde01b81450e79) (w 0x2d320a2c1970961 0xdfc4c941978372 0x8d614383b28347 0x3211bcb2d0ea5))) (q (q (w 0xdc275400d806e 0x8ee01b856e8473 0x23ba01ec0370079 0xdc21a4241806e) (w 0x98601b84ec84ab 0x155a131c0370ae9 0xdc2744265806e 0xaae01b8a5084cf)) (q (w 0x1eaa15bc0371041 0xdc2a242cd806e 0xdce01b8a3e85f3 0x29b21bbc0371425) (w 0xdc3f94393806e 0xf6e01b8a408737 0x1e8a1f7c03715c9 0xdc2854423806e)))) (q (q (q (w 0x119e01b851a886b 0x1eca142c0370509 0xdc3d044e9806e 0x138601b84e089d7) (w 0x2552273c03709cd 0xdc60044ed806e 0xe8601b83a08a17 0x2ea054c0370151)) (q (w 0x139411c4037806e 0x7627d801c8177 0x7f60fe85590475 0xea426ec38b09b9) (w 0x146e0cf878c89f7 0x15160558063017d 0x155e0e280ef0e5d 0x1be22acc4790a5d))) (q (q (w 0x70c0d686c31796 0xfb40cd86df11d2 0x15be0cf86650ef6 0x1d5c2bac2cf0a5d) (w 0x15be0cf86650ade 0x2c922d7c0f1007d 0x19943bd856f0ab2 0xd4c4e9456f833e)) (q (w 0x135626a84b68b93 0x19d231ac797007d 0x1192328c6b30ca6 0x2a74441446587fa) (w 0x17261b185c88ca7 0x71c3598a290ea9 0x128452181ad0386 0xfec34a874d0dd2))))) (q (q (q (q (w 0x1d5c3678acf079e 0x1a4432986548d23 0x194c22580a28ca7 0x194e23c8b348147) (w 0x12f234cc85b0ea9 0x24432a408f811e 0x1c3e370803e8d97 0x159238bc1c3028d)) (q (w 0x6e42a947258226 0x59e0b388c68aa7 0x2b605580ad09d1 0xf12394c4df0151) (w 0xfa396c04101ee 0x12542944731802a 0xedc1404529836e 0x4140b08215048e))) (q (q (w 0x264c1dc81a91446 0x11044138a831502 0x20242de803f07a2 0x1814305860d0f9a) (w 0x125437481b70316 0x1acc3a8841d0eae 0x1ce634c874d1086 0x1cf61ff83130921)) (q (w 0x14e23a0c0a30e71 0x1dba3a2c2d906fe 0x155c33a86990382 0x1ce442186b30e8a) (w 0x1d043a984770e9a 0x1cfc33a474b8eae 0x12ac34a81ad0382 0x109c42f87d716ae)))) (q (q (q (w 0x121417886ca8957 0x1acc24a84ab0bea 0x1d341e984771086 0x1d2c3a487410ea6) (w 0x1eb2255c7570d32 0x296c3aa4699836e 0x3ec35d81ad038e 0xf4c39c88430d66)) (q (w 0x1b2e3a087530e9a 0x1d5c36588350d29 0x1b2e25587130e72 0x1ce20b8c1711191) (w 0x1a5425587130cfa 0x1d4c3658655033e 0x1aea255c03f0e82 0x3ac052467d838e))) (q (q (w 0x1ce619883ae8d97 0xa3c40489d5075d 0x2d345e985f30662 0x12ca39fc495090a) (w 0x109c378474186be 0x1a143c786c3069a 0x1dec10181c70386 0x1f4c42c87230eae)) (q (w 0x1baa378c191035a 0x13a2375c3eb03e6 0xab4149829500f6 0x1e323a5c7bb054a) (w 0x9b43aec6f10ab2 0x1f4c3ab877b07d6 0xab23b3c6f10f1a 0x2e743428061069a)))))))) (q (q (q (q (q (q (q (w 0x1dae3e987570b9e 0x1dac36184271211 0xb943bd83eb03e6 0x1bc43c687d30eae) (w 0x1dae2fa885f0f76 0xcc41a084cb0965 0x10a420b87890e96 0x1a14585840d083a)) (q (w 0x6440e881d30d86 0x17d442f876b0f1e 0x19040f982e50ece 0x1f4c3ab877b0e1a) (w 0x26da0e9c6f10f1a 0x64425981d1169e 0xcc41a683410f1e 0x10343e987570ef6))) (q (q (w 0xa94148852e83a3 0x7463e9875703a2 0x1b0c213889b0f1d 0x1a12297c77b0b9e) (w 0x1e320e8c52f03a2 0xee43ae86f10afe 0x1dea0e8c1d10ef6 0x15fe378878d0b1e)) (q (w 0x2d0458741d183a2 0x1d5c297889b0f1e 0x1d74378878d0fa6 0xd043e588f68a5f) (w 0x1d942bf852f0d0a 0x1f4c3ab83150606 0x74c39186f10f1a 0xa9c14a84e88607)))) (q (q (q (w 0x1c3432080611772 0x109c5ce86c28b9f 0x1f5c24b85cf028a 0x216c3c784850bea) (w 0x1e3429786850682 0x7ec0fc875d0de2 0x1f4c3ab877b03a2 0xa2411941458afe)) (q (w 0x3d4052452f87fa 0x1c8c1818025028a 0x10d401f45cf83a6 0x1f342e78061054e) (w 0x1c3432084850be6 0x7e43ae86f10f1a 0x1f4c3ab877b03f6 0x51429787890afe))) (q (q (w 0x940e881ed0606 0x1b2a0e8c1d30e46 0x216c3c7452f8102 0x1a140e8834d0b9f) (w 0x1d5c18181450a5e 0x74c39180250fa6 0x1e342bf8484804b 0x12120a2c75d0de2)) (q (w 0x17d40a241d18b1e 0x1d5c2ba80250f76 0x96378878d0fa6 0x122a0a2c4d3143d) (w 0x2a445e441d39332 0x43c0e980250cca 0x1e243bd848d0612 0xc0e1e386850f92))))) (q (q (q (q (w 0x1e3c45e82af1095 0x1d92157c48d0606 0x27fc5008757153e 0xfa181c0250cca) (w 0x1e34177852f9306 0x22a440387230606 0x454210860b15c6 0x1dea181c0250cca)) (q (w 0xfc1d88bd307a6 0x94332878d05de 0x2acc3e443b18936 0x1b0a1d8c7890762) (w 0xc0e1d883031086 0x62c30588070a5d 0x16a21d8c8430d86 0xec601283b102c6))) (q (q (w 0x1592297c0250125 0xfc21d820712f2 0xaec297456588c2 0xecc1ae84388a5f) (w 0x1d5c0c882f303b6 0x129c3bd83eb0aa2 0x2e0c26987230d86 0x15fe14780408aeb)) (q (w 0xed423045758aea 0x1d942ba8041051e 0x5bc26988430a5e 0xc0c24d83b10f12) (w 0xec634286f91522 0xb243b288fb15d1 0x1b9424582af0956 0xec43c688ab091a)))) (q (q (q (w 0x1994548849b0606 0x1e3c37c8685004a 0x2d32012c3c710b6 0x73a157c2eb07d6) (w 0x6643324303899a 0x27e439188e50763 0x1a1403e840d01fa 0xd4c198877b0dce)) (q (w 0x12dc25a8b1d0bb2 0x21fc36f452f8f1e 0x73c3ab878f0a5e 0x73e3c7821303a6) (w 0x17dc03081930dbd 0x2df42e087db1412 0xb243b2877b0522 0x1d5c24686cd007e))) (q (q (w 0xcc40e786c309f2 0x74c25a84b7081a 0x1b7a0e7c78f0426 0x1e3c0e781c70332) (w 0x13a20e7c21303a6 0x125c1dc89ed03f2 0x15d60d986f88a5f 0x121200dc5e90035)) (q (w 0x134c39645a985d6 0x17de22b872c8bb3 0x19ea365cb8b007d 0x1241ce46e78832) (w 0x2dc233439d873e 0x16ac486839d073e 0x198a05bc33f0b16 0xeba1cfc6490366)))))) (q (q (q (q (q (w 0x1bc611f8287071e 0x1c3618382890765 0x3ce079828b003d 0x2f723aec8170ebd) (w 0x6bc5734767825e 0x1db61a686068ed7 0x6123b7c4d30f09 0x1f7c38f41858066)) (q (w 0x2d7434247719062 0x1dfe46187788efb 0x1e063bd8afb0ee9 0x14aa3c1c3d50c29) (w 0xc2c052452b82ee 0x10a42cd479181ea 0x5dc3b5459b83e2 0x1e6e14784008ed7))) (q (q (w 0x6aa3d0c28f0765 0x1e6a0d2c1a508de 0x61435041ab8516 0x105c5a584e888df) (w 0x81c5e185e90852 0x16242e3885f07aa 0x222a2c4c8f90b9a 0x1a822e6c94d00fa)) (q (w 0x144449140338066 0xb24179851181be 0x10e412d82570562 0x65403083b508c2) (w 0x1ddc20085510ea6 0x1e2c3c68495079e 0x71434086bf0e3e 0x1afc0db819103ba)))) (q (q (q (w 0x9c37a80531086 0x48433081630126 0x47c009885b0f16 0x9e350803308de) (w 0x95e168842715d1 0x134c3c688270f09 0x15945ed838e876b 0x1c7c1b083d5075e)) (q (w 0x76c283828f03ae 0x209c3c285d90082 0x4bc25383a50f1a 0x40c1da82bb084e) (w 0x1e321dac6db037a 0x1b6c0de83b51236 0x40c48c83ba876b 0x1d428445658db6))) (q (q (w 0x2bfc25780650646 0x16f406487f10c16 0x126c2b285b90b86 0x109c1da86f502ee) (w 0xe94330863d0e12 0x19636d81bd053a 0x62a03ac83d0f19 0x1943bb43239126)) (q (w 0x82e16b820a80cb 0x91c06c89930509 0x88410f809b0092 0x47c1e7801304fa) (w 0x13dc2b386190242 0xb142d0859d0ff2 0x1c424d83a5040e 0x22415a40138416))))) (q (q (q (q (w 0x102401e812c8093 0x3540d38151097e 0x247c30284df1012 0x1e3424a83a50c7a) (w 0x10c37a81b302ee 0x2261988041007b 0x1cec1c881790241 0xf41a386810392)) (q (w 0x185a01ec6bf094e 0x134c3c28075146e 0x1e3424a86f5094e 0x3660d5812480eb) (w 0xc1c3b080130e3d 0xecc1bc82c905e6 0x72434080d9075e 0xf407b80750e5a))) (q (q (w 0x1e3437a81b30112 0x18f403286bf0082 0xcc01f846f0cc2 0x4e01386db0d42) (w 0x1ddc08188e71785 0x8c38f8741081a 0x1a0435f8071023e 0x115c0d681cd0396)) (q (w 0x1bd40bb80410bee 0x1e3404b8784807b 0x2c394853a80cb 0x5dc08183d5031a) (w 0x72c35f877700e2 0x24f438f8681035a 0x1942688507132e 0x10c3c686f5007a)))) (q (q (q (w 0x1b6c31e87090082 0x11bc33080130f16 0x9c3508033007e 0x105421280368027) (w 0x2b842798293052a 0x1f740f9844b0aee 0x18f438487770802 0x6cc24d871f079e)) (q (w 0x6bc08184f2806f 0x17640e48680807b 0x1e2c01b833f069a 0x7cc01e86bf0c12) (w 0x1c7c1e787770802 0xe601c804080cb 0x4840328331006d 0x1bd40bb878b0072))) (q (q (w 0x72c45240378db6 0xf540f9803d0d7e 0x10428387770e3e 0x17da01cc6f502ee) (w 0x1dac35f81cb012e 0x1ddc3c2878d0db6 0x8dc37a80370072 0x9c36d80130ea6)) (q (w 0xfc23786610d42 0x2aa454640138066 0x1040ee8170804f 0xde29586f48067) (w 0x191a01cc4d115d5 0xc243594065830a 0x1af435a8b590552 0x17c417e40758d5a))))))) (q (q (q (w 0x123435e83ff00ea 0x1d603888ff111a 0x1ad2044c6690d86 0x1b0c2208091144a) (w 0x49626b86be81b3 0x362096cbd10d81 0x16c435c40d99012 0x1a1c01f80d90b72)) (q (w 0x1a9a06cc499092a 0x1afc0c280d90fa6 0x1b0c09286bd025a 0x191c35f87d50c8e) (w 0x1afc369864681b3 0x2c4c59d86b882f3 0x1ab435a82070fb2 0x123418c82c90d86))) (q (q (w 0x1a1c0bc803f11a2 0x1acc32386bf030a 0x444228417981b2 0xfc2208181156e) (w 0x18343e685bd0b0e 0xfa425486050c16 0x1af40c286870832 0x364359833f024a)) (w 0x4b436184950c8e 0x5e424c86b902f2 0x5e60cc80d98d7e 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1842008532686258180),(5,31435797881070761627820037),(6,21762362033678585266511876),(9,16643981352),(10,4685981958111746170921),(13,59156000626086176626979050356182482953),(14,207996898847158481117142654980),(15,9445732883617782431840),(18,12148088958),(19,38388006967746293205008422),(25,132504641577129),(27,11363734810499842547732),(28,1139543212446843056),(29,13490266257),(30,257522056057327302108606996500),(31,102),(32,144),(35,99135754527523827993837585),(36,8117540287061783969944),(38,995364245246484533),(44,72845197015620544632070284),(47,15975249690491451768851),(50,94569341747224),(51,12544200349672429264915),(54,106389051208817216625778705),(58,2854839792542954113561051979161094179386531865),(63,314474553079777633935429115945),(68,348491185613153578316628014081213408313369),(69,4612194980717128228937),(70,17181286557),(71,13909417055807807012958),(75,810717759499149337),(76,136351522816025),(78,102762421292397422382063641),(79,98966248267805),(80,139104932995304),(81,136905372631124),(83,38388006967745190941859881),(84,52174774864003530460004865782107389956),(86,262466260354309242285340016644),(91,4594123668199565049686077480882302210483093510),(93,19948973259214048160956420),(94,703168077861741313346922250257),(98,572019281593294921),(99,774685663407996969),(100,1860053724232826930),(105,14093884496544901898271),(106,945881095376874730880709836831),(108,94566053412888),(109,14020088499304699232315),(110,2535568626940742411780187117355028),(117,88521223381088),(119,10805813344),(120,309521885859327508242703425577),(121,77379443782593024921575520),(122,10805780576),(123,10805715040),(132,53199119357137855168815157),(134,161631296618535),(138,14020088508101597437981),(140,1860056470595788853),(142,309521886043776930734474993684),(145,127556771979416),(146,1157557606929072172),(150,1157519670556688428),(154,111225344864159680141041701),(155,2039866),(158,742796666782232786991896141860),(160,742798178566701107933872422941),(161,139103053717532),(162,1085467027609747552),(164,995408230208635053),(168,945881095376874730880709836847),(170,15975375790182915981350),(174,742796666782169733297973993489),(177,1646761),(179,77380144848943669944098985),(184,1153054009248260241),(185,1826971),(188,774685110162522153),(191,4686036006804832821293),(192,13208440776058035019814),(193,7748752016770491319457928920629279),(194,1384601),(195,106389641527147773028442129),(196,1860056473280626782),(197,1711436585461309485),(203,2535603294400404379149354473578525),(209,115457101795693092269727831),(210,1414163272302936090),(212,128453054316015210740539437),(231,9445854472555881005081),(232,1693419988264460376),(233,1153058402260811816),(239,1080980467190964308),(241,21103888012464947428256283774805418025),(245,12544740816812287483957),(250,106390084249003342296588320),(254,262470492258837264976979705860),(255,103065612032041606598361113),(257,12147990681),(258,1022603762376655272967687430245),(260,179226167279687),(262,3763523139640452431888),(263,1638599),(264,1080932637562347573),(268,6973679969924859863092),(276,15385071003414905397325),(277,616566682972501012603239931999),(278,1769950938648330244),(279,14056927950304977428516),(280,519972560624373217361769049915664109797382),(282,77380144776890474221011040),(284,1783450743219552262),(285,1783483732595408962),(286,52292277418474293611372597),(288,1765436344710070278),(289,1786060),(292,8117522243524337016873),(293,13134568226422340165709),(295,126941195970631135958433804),(297,9335043410323580330124),(298,1805968741356404742),(299,2535603288354631497357650615836697),(300,13423386765),(302,139104932667545),(304,1841997538375368710),(305,1837526928123854914),(306,1769972933713297474),(307,1806001730732261442),(308,9298136362446528184406),(309,279807698323495990643430916169),(310,13872496543862660702281),(311,14020097521897922011165),(318,314468205850249235565514285103),(320,29017319088586640263872516),(321,12396716465226405969936),(323,132505178579040),(324,132505178546272),(325,114912455172192),(327,132505178087520),(333,14647120165776485146642),(335,136903627808968),(337,1121514516795621428),(341,32039854976032446888329220),(343,2535603294400404365641304639086652),(347,262470491963644309505084358662),(352,314474553079777633937241317449),(358,4103509998749566693001990584835884055947100166),(377,119311441764448),(380,20771662138204163540961468759979401222),(381,119311441666144),(382,136903762042976),(383,119311441272928),(385,1139547609218121854),(387,119311307448416),(388,136903762026592),(389,119311307055200),(393,136903761928288),(394,119310501748832),(395,136903761535072),(397,8006850814871858249825),(399,9150562459340244189281),(401,4686036006804967088173),(402,10404346509174138716187),(403,15237582615369187237914),(405,846764701413179532),(406,1139547608412659865),(411,106390158035981287140098077),(414,102762421346443917250895892),(420,14020088513049668526157),(424,121510733455456),(425,139103053766752),(426,121510732996704),(430,121510330736736),(431,139103053717600),(432,121510330343520),(433,139103053652064),(434,121509793472608),(435,139103053258848),(439,299617156877492785294344904774),(440,8154442781860312612961),(441,487303957775044286251545894066902337191942),(442,309521885268959629844599250964),(443,3911101602428839051268),(445,14967087318),(448,76171514163677233965932569),(452,12913153249393756520478),(453,122610245099616),(454,14967062625),(455,14967062742),(456,1157563659344281697),(457,63473212944554978990662307416054562822),(459,111225344864159682825412653),(460,7727912532637671866965966688362585),(461,15053020599040051159106),(462,12986944728738600517649),(463,9297969744649518538776),(464,32519671564290554878401720823532250727829821587462),(466,974901),(467,92369178271797),(468,9445732885817342951520),(469,8191345279406278180960),(470,9445732885817342558304),(471,9445732885816805687392),(472,83571339862057),(473,9445723876418527690848),(475,38387305919409498479984711),(480,309521885785499995703800602660),(481,348491184375758212094285534785086683521065),(482,140750106206368),(483,1482909),(493,32040260867454665727557638),(503,517250301749810843667092567156061236232198),(505,1603343596529295405),(517,124826092376219787238793261),(519,309521886523486867637536563285),(520,102762421305909871135760404),(527,15570903209),(529,14811038588914364519153670),(533,1720497661725876342),(536,7969952799482157629577),(538,487303126885849981736859885184426168074244),(548,13134626775416653520932),(550,126941897095542867908812885),(555,17249050720),(556,7969952806080301236377),(557,1535857772041379908),(562,77380144848939819975647328),(563,13903864545800483934175238),(565,945881095376780154737839562781),(566,141304224751712),(569,1909593320133902386),(574,12618144956902229598278),(577,30528771542542451175137316),(579,136349710483542),(580,1153058409375523017),(585,1153058409979388057),(587,1711436585059000412),(588,17249017952),(594,124826276785104381853261853),(597,140751716917332),(609,210015244632158),(610,12618104422856315822165),(612,76473745415943099095777308),(613,141304224686176),(615,141303956250720),(617,17248952416),(618,9445872479805551312924),(620,136905372541081),(621,107598567364772951415496749),(622,9335056922225732558944),(623,3383611),(624,277330608654923735874344075280),(625,756690502862282780),(626,1787965337157812228),(627,170157966931473173767296646545133709459462),(628,32039854976030797620887556),(629,32522202727454805609121757346289518554656458981380),(630,14610330273066020192322),(631,1715937986401337432),(632,2435177405305369804804),(633,257522056057331805708234293268),(634,990909029432852621),(635,3547417),(636,140754200207561),(637,5192923322693596071585074254520416),(638,3252489),(639,3350797),(640,128452353245149422426816524),(641,118761685827679),(642,14757800630218742456338),(645,59153181376103936929467167917584990212),(646,15680281962288046235690),(647,136345952133193),(648,2576175533993281511753678300807176),(649,14020088513050473963580),(650,2760987),(651,1724945735411712050),(652,3547421),(653,136347897896985),(655,3350817),(656,812119194395164532798566768648),(657,3186983),(658,7241134702150326969737905976418391),(659,218256145448999),(660,38388006967745190874685481),(661,11363460090922572947476),(662,1900713),(663,34714633589413412906289726707159777054411808980998),(664,3481901),(665,3547437),(666,1878068122742308914),(667,84634142240725252475920392),(668,38387859348752758580371529),(670,3416373),(671,31133566493744192247373844),(674,703177749821822151431014260755),(676,3252537),(677,723417223406447722152504546967678337627906010561407778822),(678,1693419987324903511),(679,3416379),(680,2535603289261842370909834196656157),(681,1711436583984914461),(682,25390246441303524050518020),(683,1153054007905984608),(684,84121096233079),(686,3252551),(688,139103053643872),(691,3481929),(692,3514697),(693,9335169526511678734456),(694,702630268661768220),(695,1693422737513455657),(696,991351),(697,16980353120),(698,69277621657653),(700,1544801750316892210),(701,4686036011202879332397),(703,16174948448),(704,64682217331340772526268489),(706,3481959),(707,3481969),(708,1315884179831807273550189578498682649886113798),(710,948297736983371661381382873161),(711,8121032805),(713,309517654065484471737709207577),(715,9298154428528259072029),(717,257522056795291653844847083565),(719,130306423758996),(721,9445723872020011360352),(723,963880281621602393),(724,13872496543862660800585),(727,37783433323425290766360617),(729,3514721),(730,990910679572783257),(731,594275903767840261855075115060),(733,3088741),(734,3449189),(735,1153060607123488864),(738,103365905588333),(740,1139532215987470420),(741,140754468438112),(742,240186664894157129163659837469),(743,12147736700),(744,37178933551661625973080100),(745,810740302104961048),(746,111225344837136434384470061),(748,132503768997984),(750,111225344855152482161369129),(751,1603340847951945795),(754,309521886523486864888958779480),(755,13134568226422339772457),(756,13134550210372683866117),(757,38388007008284187879596092),(758,8117549280515801194636),(759,107598567364772951415431204),(763,139100838764640),(764,140754468831389),(768,1139541012483276844),(769,2576128492272046993798200480104454),(771,126035128795223068785475604),(772,139104395952301),(777,756651471541936168),(778,13134550210373489336356),(782,106389051190801168848887833),(789,17181909205),(791,13134536690777708634148),(794,210015244730481),(796,139104395952333),(808,9445872492998885212188),(809,1693419987123494985),(812,1319008),(814,1603347995045961764),(825,1153058409912008857),(828,140753663131744),(830,1153060609002479769),(840,1121528812594167860),(841,1715941285204729959),(844,1711436585125765165),(846,140754200207456),(855,1391679362986295346),(856,1139547059999383672),(859,13134626775416653520964),(861,140753663131801),(869,572024231006445656),(870,140754200223945),(873,140754199715936),(880,1860056473280585831),(882,140754200223840),(883,702630268930727964),(885,15385129552409084469321),(886,139104932790368),(888,77380144776889374709383264),(890,983098),(894,85772175327260),(896,9445732885817342435424),(898,9445818464107209818281),(902,77380144776888824685133920),(903,227057674961009),(904,121510330728544),(907,129754520223917),(909,7584161893),(914,107598382906348209667645479),(915,1974449),(917,140754468315296),(918,140750106206304),(919,140753663131808),(920,572019281861386281),(921,16174686377),(922,2474709017822220544144455143669780),(923,140750106239136),(924,9445732879216514170973),(926,1153058407294771296),(927,2854823444201132726360750957301262814703747101),(928,1153060608667197536),(929,139104932405405),(930,4686017986908497043529),(931,279804977465557526442846486548),(933,69288159443514293685006177339160371206),(935,1711436585125765173),(940,1004423127924121796),(942,6937178360349613552965757243686985),(947,131957301927981),(948,4686036006804832878628),(949,34155954888288459867660308),(950,126035128777207019330576404),(951,1157561451730042976),(952,977365239832690760),(953,309521584181288442545259782185),(958,8855401035662474616860),(959,76167012559129655122763836),(960,8854901081124295598153),(961,13134545706773861965860),(968,959350843202666592),(969,16107118697),(970,131951663906902),(971,1720444884832100455),(972,1720444884831969367),(974,1139531666635063469),(975,106389641527145573267013661),(976,77380144776890471200989280),(982,1711436585125773371),(983,1319065),(984,16980353237),(987,12617949205),(989,3416405),(990,106390158035981836896362576),(991,3481957),(992,1391671665263935524),(994,2576128492272047016320048250077190),(995,1153060607526346940),(996,140754200436905),(998,3383655),(999,2941285),(1001,14295670937),(1002,140754200207513),(1003,3416445),(1005,3514709),(1008,1080981566299963495),(1009,106390084249006641569308697),(1010,9445872496856035664072),(1011,117110606307485),(1012,139098421887000),(1013,1711436583582261277),(1016,3547445),(1018,34155881083305464107999273),(1019,140754200109225),(1020,3449175),(1021,106390084249006641368006681),(1022,4685981958111478079573),(1023,1139540462392541341),(1024,1711436585126076507),(1027,3449209),(1028,3383679),(1030,2576168112700828914875934930878544),(1031,111225861386506744732852297),(1032,314473646385435442063478226985),(1034,240188780772721990180549558340),(1035,103367511472574634463518793),(1036,309521885637935054162676383776),(1038,1153060607123488925),(1039,118761550553109),(1041,109962437927013),(1042,13134568225872584024105),(1043,38388006967746293205008420),(1044,900818892795478041),(1045,140754200223957),(1046,2576168112700718175857000131002448),(1047,9445818464106941382825),(1049,1157524068603199540),(1051,756693258352721960),(1053,977391630326628436),(1054,1720444884228038715),(1056,3088725),(1057,1482925),(1058,11611218056),(1059,97318121373740),(1060,1153058409979510953),(1061,16980025492),(1062,114852565098906732856778781),(1063,136904835653801),(1064,12544330953511867547668),(1066,139104932995245),(1067,136903694819497),(1068,136902687924377),(1069,2072757),(1070,138542559109149),(1071,3416421),(1075,127554960040072),(1077,139104932823228),(1078,16980582616),(1079,139104932765849),(1080,13134626772667739963428),(1081,136904768659657),(1083,309521886043803961129003819081),(1084,1711436584052031547),(1085,14020097521898190503981),(1087,16980025517),(1088,1139494272098467864),(1089,954855485616857113),(1090,1482813),(1091,140754468700333),(1092,16980517037),(1094,16980582632),(1095,3800484190580992712740),(1098,1139528917520195737),(1099,140754468700317),(1100,140754468642973),(1102,14295670941),(1104,103366241001625),(1107,111225861386506744800010320),(1108,3449173),(1109,141303955308640),(1110,1116991671687782437),(1112,1711437685778645052),(1113,111225344855152483302244369),(1114,14093884491596093464663),(1118,140754468700341),(1119,309521886523486867637536489532),(1120,3383639),(1121,4686035998007800537148),(1125,1720444884563533915),(1126,1139547610761887917),(1128,140754200223897),(1129,102762421346446116274118676),(1130,12544240881519320178708),(1131,102762421346442267177754644),(1132,102762421346442267177951261),(1134,1153058409979502793),(1135,38387453524891685003911241),(1136,139104932995241),(1137,36574359961389869128417316),(1138,140754200109209),(1140,117110606307481),(1141,139102516584601),(1142,108203214782563847118708809),(1144,16712081609),(1145,140754468872349),(1148,13208332683068834390054),(1150,309521886228293921512698118192),(1151,16712081577),(1152,29319919505400516405796893),(1154,309521885453440587979123294228),(1157,12544339963460102823956),(1160,9335047916675744989224),(1161,32644834507273716128882708),(1162,1715930838636208164),(1163,309517654655852345188011106340),(1164,11812544617),(1166,12147990676),(1167,1711436584052023349),(1169,14020097521897922068509),(1170,1711436584387567645),(1171,132504641470633),(1174,1720444883154165819),(1175,113643491687327865349251097),(1177,106390158035981287140491293),(1178,12544222866021097381913),(1179,1720444885033467998),(1180,15495828038946902515797),(1181,11363757331797655191572),(1182,9445872512798752735352),(1185,762617005594787612362706976788),(1186,131949784834093),(1187,12618536781614682906631),(1188,38387564200851425169113133),(1189,113945870599076777038479420),(1190,12544222867120810532893),(1191,119860459110452),(1195,92362533871653),(1196,963836847422382165),(1197,15975276702193544232968),(1198,8855126272651542863957),(1200,995415928669397190),(1201,92369245093928),(1202,13909408038711806238761),(1204,309517654397539374763851620377),(1205,257522056795260124798828969992),(1207,954846692007223385),(1209,1711437685778513980),(1210,65974791741469),(1213,59157542089216054855065195877165727765),(1214,2576128491667288936085706539925510),(1215,119860459012136),(1216,85770296074293),(1217,1693419987928932440),(1218,1080962877890625573),(1220,756688303839027224),(1221,139104932765897),(1222,267426182052122370021991555097),(1223,12544222869320035377172),(1224,13134590746069945851940),(1225,14093884496544566927454),(1226,14094316844858177626215),(1227,140754468282525),(1229,37782178872757490272149529),(1230,103907338846236),(1231,140754200436937),(1232,14093884494345543311407),(1233,15385039467770273931300),(1234,14093884494344469569567),(1235,16712081624),(1236,1860053724232704050),(1240,263409273004556988532299159350387844598478189591920646),(1241,12544182333624451440660),(1245,106390158035981287140532256),(1247,15385134061505196023827),(1248,58491873388690326251051778699778261008),(1249,1135006072613347387),(1250,108203546837467422882717769),(1252,9335119974267567374380),(1253,13134568225872584286281),(1254,8121032745),(1255,9445872496304399974500),(1258,1720497661725851766),(1259,138553096503420),(1260,139104395952309),(1261,1153060607526142109),(1262,1914089222038913060),(1263,12581210931410294685766),(1267,1531274456747122755),(1269,103915995889692),(1270,13134550210373489074181),(1271,954873080286224409),(1272,703179261901438377002587602964),(1273,99515735457820),(1274,15385052987366054371333),(1275,279805582444985181619504750612),(1276,2190750330402161762012256058769428),(1278,72844163925875579257790517),(1279,136903493492905),(1280,136903627710633),(1282,703177749821822150881258446868),(1284,12544200349122673451028),(1285,16175136937),(1286,309521886043776930733535469588),(1287,1121490871658397740),(1291,445696197576091852202434011161),(1293,13134568224771998818345),(1295,1153054007906115744),(1296,99515734900764),(1297,309521886228302930912586891324),(1298,14093884496544365551703),(1299,1607853794636169276),(1300,37783433336941037450797097),(1303,314474553079809160784839671856),(1304,76473745654644879027052596),(1305,103915996004380),(1308,13134563722822712401961),(1309,990910679573168328),(1310,1121518367436087494),(1313,116560849698868),(1314,959377234703098004),(1318,475189),(1321,3984960646214058680393),(1322,1117002666804584489),(1324,1135023659967553589),(1328,1153060609002479789),(1329,14093884494345342271579),(1330,1139531116745236628),(1332,519972560543231192594929497751953101422598),(1333,76171514163694828769681433),(1335,118761551593565),(1336,10268360762),(1338,103367511432038939215175750),(1340,106389641527148872540430368),(1342,1711436585059000380),(1343,1720444885033468014),(1344,13208440776058035019846),(1347,136905372664009),(1348,963886881912397913),(1349,309521886043776935682948923472),(1352,85770363707453),(1354,119860458913820),(1355,102766516987549622677020701),(1356,309521885637935051961773850653),(1357,954846687443263509),(1358,136905372278936),(1359,12544348967910376710169),(1361,1715941285406097502),(1363,108203214796077944535818278),(1366,38388006967746293205270566),(1367,1157562007659872340),(1369,141303955308656),(1370,13134590746619634556964),(1371,13134644792563942072356),(1373,1157562007659970644),(1374,1157562007794090070),(1376,141303955292272),(1377,13134590743870720876589),(1378,136902687924376),(1379,309521885305853122939820679193),(1380,117661166919752),(1382,77380144830929271703249072),(1383,16712081640),(1384,2576168112700828883344689084383282),(1386,136905372639433),(1387,810742499315785787),(1388,37783433377474536360345636),(1389,1607853793696514108),(1391,93091900251237576618647572),(1393,309519165960682791220285775897),(1396,2535603290470288584192343247396889),(1401,10201522200),(1404,102762421346442267177754649),(1405,4685981958111478079561),(1406,529902416081260367648156778536),(1407,93091900251240875354857492),(1408,102763306790159455309299732),(1409,309521885785499989105858420777),(1410,623982230776722281728435617852),(1411,75262273670896483157049369),(1413,13134626775416519172169),(1414,38387564200851426981093421),(1415,309521886523486864888958820437),(1416,13872496543862593724504),(1417,12618144956902162473030),(1418,2535603288959610947528625515470884),(1419,1697926886695116887),(1420,1616862092798517307),(1421,8855401018066328952872),(1422,140754468577468),(1423,131954817966121),(1424,16107503721),(1425,14094393435189236678708),(1426,13872496543862459400233),(1428,9335137999113988505652),(1429,1135043461646319725),(1435,8006850782430895980628),(1436,1153060605445513342),(1437,6957158679035360798901875314835497),(1439,255046176864330879080394727460),(1442,614064505584184886568753471548),(1443,14056963984599689240664),(1446,309521886523486862689130184764),(1448,4686035998007800274973),(1449,1116958685332824105),(1450,98966314860596),(1451,13134644787066249257001),(1452,594275903767804233058056151084),(1453,31133566489239492302905385),(1455,9187559529729337131161),(1456,2576168113607707760536243699171416),(1457,1153060607123620028),(1459,1117009262330716247),(1460,107598862521694126921556004),(1461,8523833464),(1462,63473212956937401587384682294651518982),(1464,108203325499060384929980486),(1465,1139531665762648237),(1467,106389641527145573804253216),(1470,13134568225872583958569),(1471,314474553374925539114781876260),(1472,38388006967746293205008432),(1473,16174882985),(1474,138548733771862),(1475,13208400242012188368963),(1476,102762421305909871135793181),(1477,4686022500404802936920),(1478,15532644955454825996361),(1482,1153060608935428268),(1485,8121098345),(1486,12148121748),(1487,138546787303448),(1488,13134644787616005333060),(1489,1612353544764841991),(1490,10268475478),(1491,1116992223658836052),(1492,1135006622168350804),(1493,64683139731600350143651864),(1494,8053497907),(1497,14093884496544902504551),(1498,119861063262405),(1501,108203325499062034667200550),(1502,13909331477518141268041),(1505,107598382906348209667743789),(1507,9335047913926361940008),(1508,309519165702428374188352053273),(1510,37783433413502231116095529),(1513,2535603294400404379152103252656157),(1515,139104932954300),(1517,138554371694764),(1520,9334903773995784413208),(1522,14020088508101261893661),(1525,77682670951800163743211580),(1526,14056981990751726837801),(1528,9445818460806325608585),(1529,33249445000048515221987369),(1530,2109625644956490476506807215095816),(1531,309521886043736398336889167897),(1532,136347897995305),(1533,9297969746848541794356),(1535,1121513415472283760)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2296181 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x69e35f84990915 0x19a435980730a7d 0xb6c24685570612 0xfc0d383f90d5a) (w 0x126406c81790d4e 0x5e635c86bd0d7e 0x5e434383fb034d 0x1afa0bcc6bd0d7e)) (q (w 0x64a0bcc179141e 0x18403986a7133a 0xfc4fb8193931a 0xa4418986ad01b2) (w 0xbf435a83090d66 0x5e435c84190d7e 0x5e635f8499091a 0x1afc0d3c4990919))) (q (q (w 0x1ae40c989128357 0x126406c848b079e 0x1acc14883130d5a 0x6ac17e86b50612) (w 0x1ae20c9c40d0d7e 0x664361868700ea 0x71c0e686a70cd2 0x126406c819317ae)) (q (w 0xfc35f81790d82 0xfc4cb808880eb 0x129c09686b901b2 0x66434340898d7e) (w 0x1a9a044c0d90112 0x1afa044c08910b6 0x1a9a096c6b30c56 0x1b0a0bcc0d90332)))) (q (q (q (w 0x20ac225821316b2 0x1afc04586b3007e 0x1ae403a80890d82 0x6ae24586be8327) (w 0x64c35686bf07fe 0x8de4ce81908417 0x1a1c06c81990d4e 0x13e435942858416)) (q (w 0x1ab436686be8553 0x22142c942c58326 0x10640cc82910d4e 0x36416b80890d82) (w 0x1ad414282a900ea 0x1afc1058687058a 0x64e35c81930d5a 0x1afc0c987c90d79))) (q (q (w 0xa1602180408417 0x8da154c7c90d0d 0x256c2ca42c582fa 0xb1406f807315f2) (w 0x237435686b90032 0x364096807505c6 0x1a1c0c986bd0d7e 0xc6c246420b8416)) (q (w 0x1afc10581ab07f2 0xa740c986bd00ea 0x5e406c8095025a 0x1afc0c986bd0552) (w 0x5e63878604825b 0x1af403a833f095a 0x4b43618495024a 0x2ab20c9c0890d82))))) (q (q (q (q (w 0x1ae451788270222 0xfc1e786870882 0x224360887313fe 0x1afc09681250d7a) (w 0x1ab45e486b88357 0x36433483470356 0x1af404486c100ea 0x1acc09686c3024a)) (q (w 0x110401f41ab8326 0x6ac44e80968417 0x36436181930d66 0x4b409286bd00ea) (w 0x1b0456b86f480eb 0x6b40c880750112 0x194343407580ea 0x19603a819b033a))) (q (q (w 0xb3c32380910d69 0xf340a9810c8113 0xbcc15840d98792 0xee410a844e821b) (w 0x12ca092c4411502 0x115c2df412d86d2 0x6ae02584228327 0x134c07783610e19)) (q (w 0xaa62698464842b 0x25f2024c3070091 0xbcc35e86b51342 0x9341d78701051e) (w 0x12b449284070662 0x76c0ee86c11162 0x1aac31381ad038e 0x12fc2fa87d70086)))) (q (q (q (w 0x17cc40484c106f2 0x93603a84750942 0xebe03281910d4d 0xb643c880210d59) (w 0x31c03a84850a9a 0x191c04280910d6a 0x93403a8475033e 0x19a402086c30d52)) (q (w 0x1a9c1d786b3113a 0xf3c20f402180ca 0xed61f586b8818f 0xb7424280c70d5a) (w 0x1d436184750d6a 0x1212063c1850c8e 0x191c03a82f1076a 0x81430243b5830a))) (q (q (w 0x1ae435e83cd8a26 0x1ab417a803f02e2 0x8434380c7076a 0x71c0ee824d0d82) (w 0x11d425083af035a 0x1d402086c30d52 0x194353889d0cd2 0xfdc34340218d66)) (q (w 0xa3402986ad024e 0x31e1e7807508c6 0x10ec0638b9b0d79 0x2d343028809097e) (w 0x216c36087eb069a 0x77403286a7133a 0x12841d781ad03b2 0x10436186a908ea)))))) (q (q (q (q (q (w 0x222032c0750042 0x194010807505d2 0x19607781e48043 0x1d607584d30e5d) (w 0x22622881ab089d 0x31e14a8ba109d5 0x125c254842504c5 0x49e04282b281d7)) (q (w 0x113a0b8c2f30569 0x10dc3ff41ab872a 0x77608183bc83b3 0x12da126c4cd1131) (w 0xad61b5828d89a2 0xbd617682eb0cc1 0x20c1b584f504a5 0x1f9c04c86490426))) (q (q (w 0x1922129c1cd049a 0x1b641cac097030a 0xad412987e70dbe 0x832129c1cd0326) (w 0x8740208043107a 0x192c4d082bb03da 0x19944cb84d10cbe 0x1844a142b5874a)) (q (w 0x5dc4d282b50572 0x1fc42b4864b035e 0x17fc2fe8bab1012 0x9ec1f884850be6) (w 0x13440ce865f0cca 0x61417a89970026 0xe941b58021021e 0x2641d38660856b)))) (q (q (q (w 0x3143b042b982fa 0x134444a878d0f0a 0xbd615a82b91132 0x134417a819b1635) (w 0xad415c88951132 0x7340c98253049a 0x94e0ce8a42849b 0x1d4c15ac1850caa)) (q (w 0x195217ac1cd0e86 0x66c0cf86cf1142 0x161c2ea43af839a 0x4dc496861b0e9a) (w 0x195446887490eae 0x9ec1fa815f0332 0x28c25587510d9e 0x1a541d787531576))) (q (q (w 0x195217ac4a705ea 0xebc0cc87530da6 0xed622b84ab0d9e 0xbd41da85f70d29) (w 0x936010824d039a 0x7341d782b50d29 0x19545628882856b 0xbd441d848c85eb)) (q (w 0x1d4c55d84ab0d9e 0x9342538713056a 0x97c0f085ec856b 0x226411f836b0ffe) (w 0x13440ec41e1856a 0x7761f281dc83b3 0xad212fc1611165 0xad440e81e103b2))))) (q (q (q (q (w 0x7860c2868e83b3 0x3020ecc1cd03b1 0x414214813b015a 0x14643df8b691396) (w 0xb9415685950b22 0x279c3a540c183e6 0x10a420b87bb03e6 0xa5414984e8856b)) (q (w 0xebe19982a486d7 0x258a1dac37d14c5 0x24432243f1830a 0xbcc16344018d2e) (w 0x73c181831a880f 0x67400984cd10da 0x9436f84a7021e 0x73e0c286650bee))) (q (q (w 0x1d0c181c19d0025 0x1b7c0c28665021e 0x7cc22d4409804a 0x28043ab8a97096a) (w 0x4c26681d31056 0x43c3bd83d1033a 0x1e240c286650bee 0x1b7c2048685039e)) (q (w 0xfec18141cf804a 0xf1402080550072 0x1b7c0e784d102de 0x61408780250cca) (w 0x8242ae84ec8073 0x2a041da8a250112 0x269425084411342 0x211202ac47b1746)))) (q (q (q (w 0x190a011c0410046 0x19aa0e7c185033a 0xc0e0e781d390b6 0x190a204c143096d) (w 0x58c338441f830a 0x15c432188bf05e2 0x6dc0104423830a 0x108e24d88430846)) (q (w 0x1a0c21181cf0cd5 0x222181c67b0606 0x3544d0820b8416 0xe94311810f0847) (w 0x202426f81b302ee 0x1d3c30685870c0a 0x116e342812f0832 0x16f422d83f30041))) (q (q (w 0x1c6c20c874f0c16 0x7cc0fc843487e7 0xfce1f9866a886b 0x116e33883ff1119) (w 0x9ac0b281cb0b89 0x20ac58686750042 0x19ac225877d04f6 0x133401f84410426)) (q (w 0x19d40e5840888c7 0x14d456182910042 0xe944e285c710be 0xbf4436446f899a) (w 0x118c2378677092f 0x116c01f81770942 0x116e33583f30d06 0x12d4231c1cb0041))))))) (q (q (q (q (q (q (w 0x1a12237c40d083a 0xc0c340867b08b6 0x116e191803e8607 0x1a0c0c889eb0d0a) (w 0x2b62181c30310b6 0x6dc24d86df0206 0x126403243238646 0x156407805480cb)) (q (w 0x1b7c3e688090bb6 0x6cc2dc85bd0d8e 0x106424d8ad9156e 0x1b8436f44eb87a2) (w 0xcfc4ff86ce89f3 0x181440784a90d92 0x126c36f84f90bae 0x7240b280650832))) (q (q (w 0xfce19183f30042 0xe3202ac3d100a9 0x1d9451e82f70eb2 0x9ec511843d0a16) (w 0x1d5c4ff820f0e46 0xee40f6843500aa 0x3242de85871746 0x41c3e688091352)) (q (w 0x13ac302860b0c1a 0xe940bb81b30e9e 0x2d40e483f300ca 0x5941e884190936) (w 0x15608783230042 0x1d9451e89610719 0xc4421e82b10a16 0x2b8c13d86651446)))) (q (q (q (w 0x27fc391820f03da 0x2b6400484350eae 0x177c1dc86050f9a 0xf44289860b0b7a) (w 0x1a72191c6410832 0x1d5c19183f38932 0xe940bb80c9086a 0x1f3418186410dbe)) (q (w 0xee400485df0c0a 0x1064289860b0b7a 0x1544e18ad907a2 0x20243cb849b094e) (w 0x1544e185130c0a 0xf0202ac49b094e 0xc8e24a833f01f6 0xcc419f82b10d9d))) (q (q (w 0x18141dc84a903da 0x125420c86e10b72 0x1b741e784990dbe 0x1b5c36a848d10da) (w 0x14ba1e0c6d9091e 0x217c3eb80671002 0xf02275c33f0f76 0x175a1e0c6c9150e)) (q (w 0x84c40785b7040a 0x20ca27cc6d90782 0xcc41d945078902 0x14be046866a8a13) (w 0x13e624a84f9007d 0x1b6424c84190dbe 0x1b54246850709ae 0x1b6420c84f88a9b))))) (q (q (q (q (w 0x1b5428386df09ae 0x141c24644f98932 0x159644b866a8abb 0x221c010457780e6) (w 0x15dc4fb803e8b63 0xc5c32485070dba 0xc2436782fd0da2 0xd8c4a745078aba)) (q (w 0x141e36e850706a6 0x18e22aec3170a99 0x734518457786d2 0x17043ed8af90cd6) (w 0x5ac01045b78f06 0xcc41a085648b7f 0x171604586d48acb 0x175636483190781))) (q (q (w 0x285c20c88f10db1 0x192418986df092a 0x1b4418686cf0baa 0x17561e086c90602) (w 0x1b5c1fc87fd0db1 0xc0436883130916 0xf04364830d0d9e 0x120436f85d51066)) (q (w 0xcfc25443c18daa 0xbdc27c882a8bab 0x1b4406283c089f3 0x762062c6df09f2) (w 0x23401044f9811a 0x1b3c2e283c08bdb 0x2c1c36f40c5818a 0xa442b288148b8b)))) (q (q (q (w 0x1f5436a86cf03e6 0x234436882d306fe 0xf0413d86dd1066 0x120436f85c50c92) (w 0x1cac01040c5818a 0x1b4416086ce85a7 0x141c2a682fd0612 0x3141e086df0daa)) (q (w 0x2b3c36c42c1807e 0x78c36745078582 0x153418886d10592 0x135c1e0855d11a2) (w 0x1a2436f847b0daa 0xb0436c850707f6 0x1184206872483c7 0x9c42cc885f09ae))) (q (q (w 0x6417685670442 0x81c1ea83c90876 0x16742c288f908f6 0x141c1fd86890daa) (w 0x78c32482c10db2 0x1b6439386df0782 0x1b7c103847d0582 0x78c32483c105da)) (q (w 0x26740b581468793 0x272c07d840d0042 0x1eec42f89a315f2 0x16f424a893888fb) (w 0x103421789cb0dba 0x88c138816b08c2 0xbb436f847d0ac6 0x1a240f186490032)))))) (q (q (q (q (q (w 0x1b3c0f9850707f6 0xb0436c84d71056 0x1b541ea83c90da2 0x16dc36e454d8782) (w 0xf0436f832301f6 0x141c1fd86890daa 0x78c32482c10db2 0x16443df87828abb)) (q (w 0x2343358af90226 0x842a6843b0796 0x1b3c23e85c70aba 0x1b7c23d84d71056) (w 0x1a2436a83c107aa 0xb0436c850707f6 0xf2436881e30c92 0x8426b852e8793))) (q (q (w 0x1b421e5c2c10db2 0xf2c03982a30a7e 0xf0417383c90daa 0x1b42151c1e30c92) (w 0x135c4b582070dca 0xfec344801907aa 0xf2416086d90a0e 0x7cc0f1864905ce)) (q (w 0xa8a0f1c3c10daa 0x1a2436a81e301f6 0xb0436c850707f6 0x78c34e86ce83c7) (w 0xb0436c84d70792 0xd744a741e3807e 0x12c14042a386a2 0xee4228844f0012)))) (q (q (q (w 0xf942dc85d70892 0x78c36d8441040a 0x1b6436a8419007e 0xb243628bfb042a) (w 0x1b4417886c905de 0x125417486cf05ba 0x260f186db0dba 0x262025c4950799)) (q (w 0xfc02586d91706 0x1b4417886c90592 0x78c36d86dd05ba 0x2636f86d50012) (w 0x13ea025c4dd058d 0xd7c36882b1044a 0x89614484fa842b 0x1b2400482150095))) (q (q (w 0x1b4417486cf05e2 0x78c36d82ef05ba 0xbbc00484570592 0x1b22004c1e30db6) (w 0x7a025c6d507d6 0x2d1c43d421581ea 0x7042c942c188ea 0xf26045865a8783)) (q (w 0xf261e48ac50c9d 0xf261e488ff0cbd 0x264a1e5c1850125 0xaec1e543cd8a2e) (w 0x1d441fa871288fb 0x125421384ae87eb 0x153c30b84c689bb 0xdfc16b8a98898f))))) (q (q (q (q (w 0x168a27dc49501be 0x28c3a845078512 0x19ec0e280748a2f 0xe0c1b94075869a) (w 0x110413d827f06fe 0x2024261837387ba 0x39a261c4410f9a 0x1212073c2550a3a)) (q (w 0xa2410a408f811e 0x14be23b8b70842b 0x53e22a814f089d 0x822a6c19d0f19) (w 0x5dc01e454f90fe 0x196c3c1864e807b 0xe9a2aecacf07f2 0x132c2e545638bee))) (q (q (w 0x2a403c818c8acb 0x16e42e184df0fe2 0x10343a0459982ee 0x19845b48bc30caa) (w 0x1824010865b0206 0x132c2b988bd0c92 0x1040218599007e 0x190c0d686210c9a)) (q (w 0x40c2b2864b039a 0x22f432480210cb6 0x19942b986090996 0xae42b280330c9e) (w 0x132c2b988bd0c92 0x16761898a868b33 0x195454d87350cb5 0xb2417e83090cae)))) (q (q (q (w 0x734321803f091a 0x192432581770942 0x16642ce864f117a 0x132c33285730aca) (w 0x190c54d87468acb 0x12dc32481cd0206 0x159432f8655117a 0x195c189864f08da)) (q (w 0x15cc376830905fa 0x196c23685730b62 0x1842cf8a9a88db 0x192c3b5803e8b33) (w 0x72c01085650cbe 0x167e23686610ac6 0xe9c4cb85990c85 0x11b433085730966))) (q (q (w 0x158c0e5859f086e 0x19842b285730966 0x10de324865b08da 0x17bc236c5bb04d9) (w 0x216c21b456387ca 0x15cc259443788ae 0x15ce53080208acb 0x147453c893301c9)) (q (w 0x9ec12a8603056e 0x68400d822281cb 0xadc27e854903e2 0x111c22287c50472) (w 0x193446584c1097e 0x2694250810f0c42 0x104021803f086e 0x17f4404885f0ad2)))))))) (q (q (q (q (q (q (q (w 0xfac24285f30bea 0x10dc32d857105d6 0x8200dc64b0cca 0xec3274223908a) (w 0x2d8200dc0410036 0xee1ec837f0942 0x22f212ac41d0bb9 0x21fc2e944fd8f62)) (q (w 0x54332451d8036 0x8400d8645007e 0xa3432f451d8a3a 0x6c5f087b10a3a) (w 0x17d40e8401b8cb6 0x40c29581d18a7a 0x72c324802100fa 0x10dc4b78571038e))) (q (q (w 0x192c32d801b0caa 0xa3626889970c86 0xf14020804f023d 0x47e268816f051a) (w 0x1fa2146c9890fd1 0x199208fc11f074e 0x260c2f98809107a 0x197c00d896f007e)) (q (w 0x6e3258437023e 0xbdc32a846f04d5 0x193c13d8afb0cae 0xfc1ff865b0882) (w 0x10dc266886d0916 0x6c33088e10cbe 0x1ff4332411f8cca 0xc3432a8657086e)))) (q (q (q (w 0x197c08f84030602 0x6c330848d0916 0xafe2bc82be88df 0x166a28ec0790a95) (w 0x14741bb453d84e6 0x105c2228bf28a3b 0x5dc15f853d0a3a 0x190c42d84a10c92)) (q (w 0x81c1bf88990c96 0x191431086570636 0xfe432783cf0592 0x122c57986650cb6) (w 0x8421b811f10da 0x6c330846f10aa 0x216c46c86488a3b 0x17043ed88f30c86))) (q (q (w 0x147441586550aba 0x47c146865b086e 0x198424583f90c9e 0x133401f846f0036) (w 0x39208fc01b0cc2 0x14cc2d9846b02ba 0x10fc22184df1012 0x20342eb85e30bc2)) (q (w 0x9ec20e81b504aa 0x5ac0a48608851b 0xad41dc41498396 0x9b40f985f510be) (w 0x2c741b8416b87d6 0x9842c142b5917a 0x8961af822488df 0x1b3a28ec46716ed))))) (q (q (q (q (w 0x51401045498956 0x23a22aec0f5028b 0x2432445798386 0x1c02d84e48013) (w 0x263c1d7839d0472 0xc9c3dd85b30306 0x17cc2fa85fd1012 0x16e04784850886)) (q (w 0x11d422083d9011d 0x127c23a805a811f 0x192a02dc29306fa 0x1a2a193c1b305de) (w 0x6cc193819b030a 0xebe0cd83f0864f 0xebc1ecc11f0cc5 0xc9e16a82ef064e))) (q (q (w 0x109c0818a270891 0x126c01180210cb6 0x120415c803f064e 0x6c33182eb0c9e) (w 0xfc4177864b05de 0x602011c2d50336 0x8ac3ae43279632 0x1e0c28b830905ee)) (q (w 0xffc42782c90e3a 0x1e1c01f848b10da 0x1d42115c5c30b42 0x1b34186875f0b9a) (w 0x170c31744438626 0xc440cc865e8b33 0x110c38e85990a2e 0xe94115869f10da)))) (q (q (q (w 0x5dc0d78ac10206 0x1e1421387870dea 0x145c3ea865e835f 0x1fc4295807d00e2) (w 0x1bd42fc867f035e 0x103421387871582 0x1d7a0d7c7850206 0x2be44a6871d0d9a)) (q (w 0x110e0cc869e8457 0x8442381cb028d 0x14ac4e58103081a 0xfc1ff86f50e3a) (w 0x1fc4038848b0886 0x13342c887bf0b2a 0xdaa221c7750f0a 0x21340648415084a))) (q (q (w 0x41c1d2849b02ee 0x41e454860b0b16 0xdae46c88e50e39 0x1e142ccc317034d) (w 0x16543f880368b37 0x1e1403e836b006f 0x61434f80fd0b36 0x6fc461879486d7)) (q (w 0x1e141b58ac11566 0x1dd21b5c7750b36 0x1d7c500871d11ae 0x1cc24c8ac1153e) (w 0x1fac37a459b8cbe 0x2b042cd88a90c16 0x61432f459b8f0a 0xa7e500829e8b3f)))))) (q (q (q (q (q (w 0xa6402f85a10585 0x17e0bd80ab00c6 0xa7e28b829f0795 0x182c45488d30ee9) (w 0x1e1c19f81b301b6 0x1bd456287430e3a 0xa7c03b80950902 0x7cc1ea803c81b7)) (q (w 0x2343ba80210797 0x1bd438e829f007e 0x36c24c873d0902 0x23614f80770cfe) (w 0x1dc01f83cb0ee9 0x166c39e871d053e 0x23414f8481012a 0x1fc4083852a81b7))) (q (q (w 0x41e1a682ad0b2a 0x41c3c381cb0bed 0x36c010877503e6 0xb9c03b87070c76) (w 0x2342cd873d0e3a 0x1bd414f8481012a 0x9bc3c440db8902 0x23406d88a90c16)) (q (w 0x1c741ff84888397 0x72c54f88d70ebe 0x254046859b00ee 0x1dd406d8481053e) (w 0x1e1c221822a8397 0x166c3ba80db0396 0x25414f8481011a 0x23442d86d8811b)))) (q (q (q (w 0x72e0e385f681b7 0xf1c33f859b0fed 0xa7c04a808d0db2 0x211c38b422b8902) (w 0x272c20689450042 0x1c7457c85910f7e 0xf1c33f803f0456 0x1e1c04686d9053e)) (q (w 0x81c4ef422b81b6 0x1c7416882911412 0x1b9439e875f0fc2 0x36c3c3834d0456) (w 0x19fc2cd803f00e6 0x120414f8095078e 0x167c3ba808d0db2 0x36e11e8020811b))) (q (q (w 0x7344ed86010bf1 0x2340ce87848457 0x1b6211ec1850cbe 0x1e1a14fc23d078e) (w 0x6e401086d910fe 0xa7c33f81b50362 0xf2e4a288b0853f 0xf3c24285f50fae)) (q (w 0x210c3c380210246 0x11d411e86d910b6 0x1c74178829f0f12 0x2343c286f302c6) (w 0x9b2091c1850cbe 0xb941f581f31296 0xa7e4218020847b 0xffe091819f0d3d))))) (q (q (q (q (w 0x1eec42f897b1601 0x1edc5804443867e 0x1eec19f894b035a 0x11d42ac44898bea) (w 0x48c34f8775164a 0xa7c5ab803e8ab3 0x1e1c091869f0eea 0x197c2ac85f510be)) (q (w 0xffc32f885b12ba 0x251457443ff8ea2 0x7140e1867f0042 0xc5c32f8191035a) (w 0x1b943af848d0592 0x1d443c484950932 0xfa2acc3ff0f0a 0x2514254859b97da))) (q (q (w 0x125419f81230d3e 0x168614f859f8eea 0x1e222dbc0190a21 0x1d443c385590b42) (w 0x70e0e180208b43 0x820e4c1c90041 0x10bc010416982d2 0x75e09781d6885f)) (q (w 0x820a5c14b0041 0x10cc0104147828e 0x5d609781748867 0x820b2c1650041) (w 0x4bc21c41d583aa 0xc601880208873 0x822ddc8670041 0x42401045c5919a)))) (q (q (q (w 0x172e30480208213 0x822e9ca1f0041 0x2e7401045dd8e6e 0x178e42a80208bc3) (w 0x2f6a2f7c79d0041 0x27f401045f1825e 0x182644480208bf3 0x820b3c1670041)) (q (w 0x4bc126461996e6 0x189e0978b94849b 0x82097c12f03b1 0x15e401041498292) (w 0x76609186728043 0x10d22bcc85b0f0d 0x7fc504443583f6 0x1b842dc41ff81be))) (q (q (w 0x162c4f3462b956a 0x1ac153462f9352 0x61435242a7852a 0x48c34f46398cca) (w 0x67454e80128c83 0x17602e85048c8f 0x141631081850c49 0x2cfa334c1b3026d)) (q (w 0x1d94544833f0522 0x19943ea88d10146 0xfc39180fd0332 0x1a1c24983b08d0f) (w 0xec63e486a50ef6 0x23b2343c0fb111d 0x230440b469f87c6 0x1aa646887628d4f))))))) (q (q (q (q (q (q (w 0x71c355c77f0ef5 0xa7c34386bb035a 0x1aec0e386a88d0f 0x1a1c3b2875b0646) (w 0x71c5824323853e 0x1c8c3b886bb035a 0xc6418284ab0646 0xc8e240848d0faa)) (q (w 0x1c8c39081b31185 0x7342e686708d0f 0x1c5435d8687035a 0x124c38c80fd11a2) (w 0x73435d449382ee 0x2c4c4808b3b0cf6 0x81c16f83a506fe 0x1a1e5ad877a8b9b))) (q (q (w 0x2cec35581ad0d75 0x81c3438b130b9a 0xbe22e6c2df074a 0x18bc468875b0c66) (w 0xe940d9833f0936 0x18be24982df02ee 0xf40e6807d0ced 0x23443ad81f30d76)) (q (w 0x173431786a90bc6 0x28a249c49307c6 0x78c24985cd8faa 0xc8e09b84d70646) (w 0x71c231895703c5 0x1a5c57e86a3111e 0x1a9434d868f035a 0x1aec3ea88d10b9a)))) (q (q (q (w 0xc8c26c84d7030a 0x23441c74323807e 0xa3c00f83b30652 0xc8c18b84cf01ea) (w 0xa7c0f143238082 0x133e0d981b70927 0x216c26cc19903c5 0x1e3c47086a50b9b)) (q (w 0x24a317c3230cca 0x216c53546338646 0x18cc415848b0d22 0x6640f184d7016a) (w 0x1cbc06b85368d0f 0x1a0a29bc4d7038e 0x170c27b8537078e 0x135c41586910f06))) (q (q (w 0xa7c07d803f0032 0x227418d453783c6 0x14dc42d8683091a 0xbb40cc81e30d0e) (w 0x14de26b83230426 0x1a1e567885b0701 0xfe4348c85b0e41 0x136429b84d70916)) (q (w 0x14de42d81e287f3 0xfe619183f907b1 0xc8c33188e10c89 0xf409b46a987f2) (w 0x23841e7868f03e6 0x178c03b88f10142 0x71c34384c88143 0xfe435480a103c6))))) (q (q (q (q (w 0x1a8a050c8e10896 0x135c05084c98f92 0xfe426440a187f2 0x13c42c444c989ae) (w 0xafc0058299052e 0x172c4ec81e302ee 0x1284312868d08f6 0xb5c103837f04fa)) (q (w 0x1bd43338577178e 0x1204347882309f2 0x20ac47f8697007e 0x132456a84d70146) (w 0xfe435480a10146 0x22f426c40a18c5e 0x135c19187b10cb6 0x1de405088ff0d36))) (q (q (w 0x2843bc427d8142 0x7344ed89ce85af 0x66434381e287f3 0x196c27cc5170993) (w 0x135c1fc867b0646 0x28413e82d70896 0x9f4470869a84fb 0x1a6a050c0a105ae)) (q (w 0x13e213ec4d70f92 0x9f4191865b0612 0x135c3bc83f90cf6 0x135c24680a10896) (w 0x78c03b853e85af 0x238434b86670aae 0xb5c26b8323086e 0xc2428b82fd0592)))) (q (q (q (w 0x1a8a1fcc44b0142 0xfe423ec76308fa 0xfe601f80a105fa 0x1a0c0cc855703c5) (w 0x13e626b83230cc6 0xc8c27c85cd086d 0xf621fcc0a107f2 0xc2428b83230992)) (q (w 0x13261fc844b0142 0x2384039853f0d2d 0xb5c1918437007e 0xc2428b82fd0592) (w 0x13241fc844b0142 0x132405082fd08fa 0x11f6081853687f3 0xfe626b83f90919))) (q (q (w 0xc8c32780770a6d 0x145c1fc859d0e42 0x112c05084d70d3a 0x276c37882428993) (w 0x13e607781cd06ce 0x3f408c853b0a55 0x13e4338868703c6 0x1c5414886f50992)) (q (w 0x1a7417e868f0a2e 0x135c240848d0f92 0x1c8c191864f0896 0x2842ce83f90e42) (w 0x2eb40f140a185ae 0x95a16bc481053e 0xa4406482d70382 0x1c640508a9f0b16)))))) (q (q (q (q (q (w 0x112c4d383090a2e 0x1c8c24a83230c9e 0x19c438a8ac90142 0x16fc0e4806485af) (w 0x5dc3578afe80cb 0x155c16b430980ee 0xc240f143f989ae 0x1254191864f07f2)) (q (w 0x1bd456480a10e46 0xb5e16b80650902 0xb5c184c69d0145 0xa4418442d789ae) (w 0x1c6438a84d705ae 0x11ba16bc4d70dca 0x30c022828302a2 0x18742388469140a))) (q (q (w 0xb8c49a8073067a 0x22a42d9882b0a2e 0x1c5426f88090a32 0x1814308860b0c1e) (w 0x18b4267892509f6 0x2ba1fcc34701be 0xe0c02282830a2a 0x18744dd89f10186)) (q (w 0x1cc19e80670ff6 0x22a42d9851705c6 0x182c307882b0a32 0x13ec25687150c22) (w 0xfe41a380df092a 0x7040df849280cf 0xf1c338406780ce 0x193c39182d700ce)))) (q (q (q (w 0x28422584d70646 0x193c54e882880cf 0x267c38c80670646 0x81c290406789ae) (w 0x1a9401f85670032 0xc6c15288490b22 0xa7419f81f30522 0x2843bd821309ae)) (q (w 0x19c191866505da 0x126c58140af8eca 0x1a1437a8a91068e 0xec40f1829f113a) (w 0x2bc05188ff0d4a 0x19c05084d70902 0x1cc4f940af8ef6 0x109c07d89f900c2))) (q (q (w 0x1a940cc81e3053e 0xc8c332806707f6 0x20ac28b833f0ef6 0x28422584d7015e) (w 0x1d92057c4d70916 0xa7c37280fb17ea 0x1a9400c819903c6 0x2b3c1e783fb007e)) (q (w 0x1a7428b82e703e6 0xc8c332877b015e 0x2be033844b09ae 0x4da16bc1c10aa1) (w 0xec6050831b899e 0x87c10385570ced 0x155c33343f98032 0x17042b482d707f2))))) (q (q (q (q (w 0xa7c37284271396 0x2bc24a84d703c6 0xfec1e782e70142 0xb5e03381f3007e) (w 0x109c27984711319 0xfe603b81f30206 0x19433381070de9 0x1dc346862507f2)) (q (w 0x12040f982d70332 0x19c17383b10142 0x19601f83fb079e 0x19ea083c29f09b1) (w 0x1d6c2ab8291158e 0x1a6c0cc81e30dca 0x125426b83fb00ca 0xb9c05083b1015e))) (q (q (w 0x19626b848b00ce 0x40c21389dd0b21 0x11c43e08ade85af 0x1dc08182d7013a) (w 0xc2204ec42703e6 0x16aa032c4d700ca 0xc2617687e30d4e 0x133c44e88c30a2d)) (q (w 0xc2433d86f509b2 0x284032848106fe 0x9f422580af08f6 0x1cc2db430980ce) (w 0xf1c33d42ed85da 0x78c37a84cf05da 0x1d6c41585170332 0x135c240827d0612)))) (q (q (q (w 0x19405780a10896 0x51a13ec03f00ce 0x10343058973035a 0x234c50685bf1152) (w 0xcfc24a8077013a 0x109c43b409d83e6 0xcfc04e81e3053e 0x2bc032849500ce)) (q (w 0x19601f80a104fa 0x194051882b0c65 0xc6c17c406589ae 0x125403388ff0c8a) (w 0x193431080a1015e 0x196c26b882b0a2e 0x194191844b0c66 0x19626b86330dca))) (q (q (w 0x1532033c38b1769 0x19428d409d80ca 0x27436f80250d4a 0x2861f685e6813b) (w 0x2454240874f0de9 0x12641e78195018a 0x28e20c848d091e 0x2be20c822f0a25)) (q (w 0x1bd42fc80e90c95 0x642062c1bd0366 0xc0c336427d9466 0xc26032867f05db) (w 0x1a1424a8981015d 0x19ec184866709c6 0x1a1218dc0650cfe 0x199c01f8323802a))))))))) (q (q (q (q (q (q (q (q (w 0xc6c0f1829f0612 0xc6e33d80650cfe 0xec618d84cd0d05 0x122c24683130805) (w 0xfe61d8830900ca 0x1a0c415898b0ef9 0x1941fc83b10636 0x1b343fe86768637)) (q (w 0xc6c33a848b0806 0xec401f868507f2 0xc26032867f0612 0xc6e184819f0d01) (w 0xc8c1d8c7af05a5 0xc6e33d831b0c86 0xbb618d82ed0ccd 0x27b427284ed114d))) (q (q (w 0x128433389bf0986 0x161c1da866d0606 0x17d42fd880910be 0xb8422084850be6) (w 0x188c17684570d0a 0x1a041e984770cde 0x12fa176c67b0612 0xc6e184868108ee)) (q (w 0x3ec07183b1023d 0x7e413c88710746 0x8e4260837d09d2 0x188c00084e50736) (w 0xbb433f84d10cde 0x217c4f685fd0b66 0xc6c2238445134a 0x17d42f98809137e)))) (q (q (q (w 0x1a041e98477090a 0x38e33d84a10612 0x52454a83530b95 0x11240fc8263082e) (w 0x1a041e9866f077e 0xbb433f867b0612 0x8e607e81d28293 0x524149811903a5)) (q (w 0x26fc4f680e30002 0x12142f985f510be 0xf4c23b866f0c46 0x1a0433682390942) (w 0x38e342867b0612 0xba416786fd0c85 0x38e184868101c6 0x74a0a4c1850ccd))) (q (q (w 0x38c0a48643033a 0x199a071c3090d02 0xc24340819b039e 0x109c2df81468293) (w 0x103407186830cf6 0x73c373867e839f 0x70a0e7c0e30d06 0x38c34181cf0ada)) (q (w 0xaaa0e7c1490cd6 0xd240fd83391766 0x1f5c4df83b90952 0x17cc2fa880910be) (w 0x188c33d83d3090a 0x1a0c342849508ee 0x1a0417481cf01c6 0x74e321866d0612))))) (q (q (q (q (w 0x2e2c11cc2cf0df9 0x2c3c07a81450cfe 0x19ac23b867b07a6 0x125418486810292) (w 0x73c07186830d0a 0x8e40e9414583a6 0x19b20e7c3090d02 0x1a040e782c1036e)) (q (w 0x38c34186850612 0x134c28340e3828a 0xfc071867a828b 0x73e23a89a081c7) (w 0x15520e9c40d028d 0x8e61dd83b9020a 0x52433581c709a9 0x1a6413e427981c6))) (q (q (w 0xaae21381490cd6 0x109c18480a10d01 0x1a0c155860b0b7a 0x8dc33540a184f2) (w 0xff433842378292 0xfc160812105e2 0x19ac0c881ad046e 0xc24340816f0292)) (q (w 0x9f418186430cfe 0x19d40a4866b0fa6 0x9e4341867b01c6 0x9e4050866684f3) (w 0x19b2050c2370cf6 0x9f213cc2370a52 0x19ac13c86670606 0x1a0c33f867b0292)))) (q (q (q (w 0x1a14050845709a6 0xf4c27786988143 0xfc13cc477084e 0x1a0c13e82370cf6) (w 0x5243358191038e 0xc2434080a105de 0xaae1f585a884fb 0x1dca13ec27d083d)) (q (w 0xb5433d82ed87da 0x244341867708f2 0x67c32180851096 0x8dc050827d0cce) (w 0xc2434081490cd6 0x68a050c0e30cea 0x6e43d640e3892a 0x68e0dc88788293))) (q (q (w 0x15bc1f68965053d 0x1b9211bc77b0f1e 0x2d5c3bd427d8932 0xa7c01286a5007e) (w 0x1e2408a860b0b7a 0xad2181c29f00ca 0x133447484b50ece 0x194181878f038e)) (q (w 0x28215ac0b5053e 0x166415a82038406 0xc0e1e380a0856b 0x1e3c184c59b0229) (w 0xa7c0328789099a 0x1e2218dc0250d4a 0x1dec2e780650612 0xa7c01286a50606)))))) (q (q (q (q (q (w 0x247405043098f1a 0x1c8c3a3806100e6 0x1a743b283130eae 0x3ec455827d091a) (w 0x9435280650f12 0x1dec184878d053e 0xc2415a86648613 0xd8c30c42b58f1a)) (q (w 0x3be07780a08613 0x94352885b046d 0x3fc0634025856a 0x1eec19f8443054a) (w 0x3e40a040c790be 0x1f44c740ff82be 0x66c36f414185c2 0x21bc3324237804a))) (q (q (w 0xad601286df0332 0xec43b287470e45 0x199426688d111ca 0x3f403287890332) (w 0x1d5c03e80250dbe 0x9436f877b056a 0x1f406e42b58f1a 0x28a191c1bf069a)) (q (w 0x22ac1a380dd00c2 0xc8c3ab87d50622 0x3f420c81990cca 0x1e3c0df877b07d2) (w 0x1e2401286df056a 0x28e11b878d00ca 0x8de0e684cd1671 0x1943c480fd015d)))) (q (q (q (w 0x126c01286df0aea 0xc402042b58ef6 0x72407480830656 0x1e3c15a81368657) (w 0x2fe405180a1046e 0x4a051c0250dbe 0x614332413780ca 0xad61b080a0846f)) (q (w 0x1e34051819d0c71 0x120419cc0250dbe 0x4c3a186a48693 0x1be21b0c0a30692) (w 0x19432086df0ed6 0x941a48013007e 0xe21a4c77b0146 0x284038834908c6))) (q (q (w 0x1a9401f86df06c2 0x1a9411b80a3004a 0x1543bd42378146 0x1e3c01286f9007e) (w 0x2743208339046e 0x28c35281850cca 0x1560e480a0804b 0xacc041c0830141)) (q (w 0x12a204ec331068e 0x12540f6809d0d26 0x6ac254409d8832 0x202430585db097a) (w 0x2741dc85b90b7a 0x11ec24a841907a2 0xdcc229409d8882 0x181430687cd0b0e))))) (q (q (q (q (w 0x28e1ee844108f6 0xcc41a385b50141 0x2024071803e8357 0x1bd448f80e38c0a) (w 0x6ac14f81e30902 0x38c01242378842 0x8de11b802481c7 0x9424a80e30951)) (q (w 0x1d6c3ba81ab046e 0x1943ba40e380ca 0xce60c28402846f 0xfa071c09101c5) (w 0x2760718025013a 0x1fc449d881f1629 0xa7c30881e3130a 0x1bd426780f112e6))) (q (q (w 0x38c04e8641007e 0x125424081850356 0x2aba04ec065004a 0x133c012809d014e) (w 0x61404e86950e9a 0x1a54294874c814f 0x29c0f1829f030a 0x1bd4012809d155e)) (q (w 0x2b0c3a6409d8902 0x1943a88549007e 0x27604e848c814f 0x38e1d9837b003d) (w 0x2ba04ec09d034d 0x296407e8025092a 0x1943a8874d094e 0x28820d5c09d0622)))) (q (q (q (w 0x78c14f80810a52 0xd1c050874d0356 0xdfc13d81df1516 0x1c4c3a88305166e) (w 0xc4403284810632 0xc5c1648025092a 0x61434a41ab813a 0x27418881ab0693)) (q (w 0x6ae0c286a2813b 0xd86188886d013a 0x29c0b2846303c9 0x1d344e285c710be) (w 0x1d243898afb01ea 0x1a54468803f065a 0x19041b087551576 0x29e04e802500ca))) (q (q (w 0x7c437a84a10519 0x18c409787f50142 0x1d443a684810dfe 0x3f41bf83b100ca) (w 0x12343a682c9062e 0x29c04a871307ea 0x15241d280650eaa 0x9455d88d10e92)) (q (w 0x27455d88e5013a 0x18fc12e862c825f 0x1e420d84e882cb 0x217c29588251322) (w 0x185c14b82990fe2 0x28451283cd0c3e 0x1bd419584a102ee 0x12643b1801506fe))))))) (q (q (q (q (q (q (w 0x21bc385848d0122 0xc4404e8481004a 0x2c8407e83a5025e 0x59403280a7021e) (w 0x945ff8441013a 0x59601f812f013a 0x2740b2886f0ef1 0x1a4274409d825e)) (q (w 0x1945af416580f2 0x84c09780a7021e 0x2bec3b1409d813a 0x1f4c0f140a78e42) (w 0x1de204ec12f013a 0x19a4461412f90da 0x1942d0875f03c6 0x131212ec4a7053a))) (q (q (w 0xa36226837f0ff2 0x2a2423d871d0e2a 0x1942c08311853a 0x16ac0c180b68657) (w 0x29d42c684471182 0xa441bf820711be 0x18ec3af83e31186 0x2a24188832b0c82)) (q (w 0x19424a829d012a 0x20b205bc47b067e 0x125416f827b0a06 0x1c64220847b067e) (w 0x9410780b7046e 0x2de01f809d025e 0x19424c83390921 0xb2c14640b7816e)))) (q (q (q (w 0x2e943bc83a5004a 0xa3604e823710da 0x10842ea80a31021 0x1a6c097815f092a) (w 0xa7c11b88590c6e 0x2dc14681e3007e 0x12da051c025013a 0x4be23183090ac2)) (q (w 0x2dc051849911c9 0x1d6c3c0803e8147 0xc5c18c80650e32 0x1a8a051c0a3060a) (w 0xa7c42c803f002a 0x8de220826a816f 0x2dc390827b007e 0x175205bc29f083a))) (q (q (w 0x2dc24a826b82f2 0x2de2cc829f083a 0x2b42146c5ed0141 0x5dc01f8b850522) (w 0x2dc0f183a50942 0x9404e80a30b32 0x9aa05bc4810dea 0x2dc24a826b8832)) (q (w 0x28c04e80250b32 0x2b0c26683b0816f 0xc263cb861710be 0xa7c20e847d0c55) (w 0xe4a184c30903c6 0x2dac1844311970e 0x28c05b84810613 0x10cc4bf40b7804a))))) (q (q (q (q (w 0x2de05b803e8657 0x762196c7f10a55 0x27414e85a1099a 0xeca0ecc065016e) (w 0xf0a19cc31706ce 0xc6438e8b1f03e6 0x15c19c82cb091a 0x7943af829102ea)) (q (w 0x13340e688d10456 0x3a403281230c82 0xc1412e83168247 0x72416b88d482eb) (w 0x2940f281f300c2 0xa2c02980570e3a 0x1d7c0ba80e901c6 0x284091878704ba))) (q (q (w 0x28c0ec81e306d6 0x27405b848100ca 0x3720e4c041004a 0x2941d980610662) (w 0x15c0d7859f037a 0xf3c074816900a2 0x48c3c381750922 0x1204032836b0142)) (q (w 0x15e46881c880a3 0x2af206ec0650421 0x1e1c06e8beb0122 0x1941b580a10246) (w 0x7640f180570902 0x15e04e80a3016e 0x40c1d281d10319 0x5dc526409d8376)))) (q (q (q (w 0x2de1a8897e8147 0xe8c242821b0559 0x24142d685f508d2 0x28206ec3410eda) (w 0x48e030808111ae 0x194320808b0d35 0x22e0e386a30d42 0xfc34d82050635)) (q (w 0x2a7c34b83010d9a 0x1bd424d81d90c8a 0x22a430281c50142 0x108419f84b10c16) (w 0x71c351829f0c82 0x1a3c0d686a100ca 0x764322408b8116 0x12bc30588a9153e))) (q (q (w 0x1bd434b834d0936 0x22c0e2827d0142 0x19040e386a30842 0x6b43508065053e) (w 0xb3c160869a8117 0x1a8c01280910d2e 0x70c04581ad007e 0x14420b4c645038e)) (q (w 0xa4015800d801a 0x1020bac0df0186 0x134c144823317e2 0x22fc34d41af85f6) (w 0x84c0ba81af0c82 0x11d45a683cf0d2e 0x944b986110a32 0x5d4309868e82eb)))))) (q (q (q (q (q (w 0x185c26f80d502a2 0x181c302847103da 0x11d44b98ac71336 0xba424d834d004a) (w 0x95c34d417580e6 0x1a2c24d816902ea 0x70c0e286a30142 0x22e04581ad038e)) (q (w 0x2da0b4c7d30c89 0xb7434b810d06ba 0x6540f680850c8a 0xf4c30585bd0772) (w 0x1a6c213827910f6 0x70c0458695035a 0x940e386a30d16 0xb5417784008117))) (q (q (w 0x70c045869b04f2 0xfc34581c70d46 0x19422d86408117 0x71c35186f5004a) (w 0x22e04586a1053e 0x6420bacb81007d 0x1f9c05041af8116 0x74604380a08393)) (q (w 0x1a84108c0650c81 0x8ae14f86888437 0x1722119c1e30db5 0x3d40f2425786be) (w 0x10b4265856484bb 0x4ac27442cb8486 0x1ec03580b9027e 0x1f6c4288b89054a)))) (q (q (q (w 0xef42e185c10a66 0x1ae14881f305ca 0x12ca03dc19d0d9d 0xc2c04940b986a6) (w 0x5ec00584e48257 0x132c09587e4827f 0xd4c45e80490596 0x12616584cb1132)) (q (w 0x8fc17982251475 0x4ae26582cb06a6 0x19415c81990c8d 0x126095804882f7) (w 0x124283830b0fc9 0x12626582cb06a6 0xd4c07a857f0765 0x1a6a095c4cb0596))) (q (q (w 0x1f404e4225830a 0xa960c28688813b 0xc84206806b01f6 0x1242a486290d8e) (w 0xfac09582ff0da2 0x6d436a85070d92 0x172c26588bd0d8a 0xd4c25982cb06a6)) (q (w 0x272035c2cb0996 0x28434d86950146 0x172c035819b030a 0xb2402482cb06a6) (w 0x2352035c0a10256 0x1d4c081807d006e 0x1ddc11987610e3e 0x1242e580a100d6))))) (q (q (q (q (w 0xd4c28388bd00ca 0x4ac17f84cb0596 0xb2c2658353112e 0xb2c1a98896806f) (w 0xcc2ec406b8996 0x22f403280990147 0x10dc16584cb06a6 0x1ac058412b806e)) (q (w 0xb2c1a9838b065e 0xa3c07b80e280d7 0xdc035831d0996 0x104024812b00ca) (w 0x10840e085ea806f 0x22740508495053e 0x5f401280950012 0x22f40ce80088093))) (q (q (w 0x254177835d08ae 0x6e4371406b93de 0x22058c0a10e42 0x4ae04a819d053e) (w 0x182c2de86b7007d 0x2c4095842710f6 0x5c4158808703da 0x1ac390819d0012)) (q (w 0xbbc38c835d004a 0xb244f780950b4e 0x27bc1648a3a80d7 0x27bc035871100d6) (w 0x66c0f0406b85de 0x126c1a68196810f 0x4ae51c84e88163 0x2820cbc3590141)))) (q (q (q (w 0x134433e41e186b6 0x2c7c0328a548597 0xb760db86f485af 0xfa16bc9cd05ad) (w 0x3144c042fb96a6 0x134c33c40c5812a 0x43c0328b208603 0xc5e08782b8860b)) (q (w 0xc1417d431b812a 0x105c20542fb939a 0x34606880a0860b 0x1d437781b71699) (w 0x11d40cd86d50aba 0xdc3bc84950e9a 0xc760cd869a80eb 0x14b434d4321830a))) (q (q (w 0x32197c19f079e 0x3740618151000a 0x2b1c03980df08e2 0x146426f819f1336) (w 0x60c30588a90c22 0x16cc23a86051012 0xba419f84ad0c1e 0xccc02d4005892a)) (q (w 0x1dc12680a0801b 0x61432d405b80e2 0x5bc269825c81bb 0x1cc06f80c2849b) (w 0x3fc20980e484bb 0x11ac0a882cd030e 0x12942d985310b0e 0x150c2a084df1012)))))))) (q (q (q (q (q (q (w 0xe940bb852b0a76 0x1f40dd815f01f2 0x3961a082df0332 0x2b207cc2871599) (w 0x19418b402b8056 0x2fc01580c281ff 0x1c2403287068057 0x1984032865e8187)) (q (w 0x44540803e850f 0x18f4032863a8023 0x1c7c032871c859b 0x49e185812685bf) (w 0x118422e87330809 0x2e3401f431780ca 0x19404643338c16 0x1ae178806a811b))) (q (q (w 0x8ca19cc0650ad5 0x19449e404b8096 0x3ce18a80f286a7 0x1902154c16f0551) (w 0x11d449743598332 0x6a620981a886b7 0x721b0c2e30c39 0x10740ee40038006)) (q (w 0x77618a8214803b 0x7f210ac3e904a9 0x11fc34f41e783ce 0x956251830483fb) (w 0x972182c4771775 0xb44574425d8682 0x4be22b812e85a3 0x19ca1b3c4790a49)))) (q (q (q (w 0x11ec01d437380ca 0xdee16c85388077 0x1cfa1c9c47b0799 0xb940b5439b88ea) (w 0x3060da80c082d7 0x2821b6c36d0141 0x71405040818102 0x7360e680a0838b)) (q (w 0x282074c0e90141 0xc405040ed81da 0xd561aa80a08063 0x2821b2c3650141) (w 0x33405041d583aa 0x33e06780a0819b 0x75a050c0cb0141 0x2d41b840cb816a))) (q (q (w 0x75e1d2854a816b 0xaca1b8c41d14a5 0x87a159c083056a 0x33a10fc20705b6) (w 0x2c4436a40cf8062 0xd040b543bb8466 0x7341b684b882d7 0x7340f084b886db)) (q (w 0x235c42082aa8787 0x3760ce80dc878f 0x7c428043cd8d36 0xd162148345005a) (w 0x12dc1ab8b290969 0x1a2404e869a87c7 0xb7616e878a813b 0xc020c7c081031d))))) (q (q (q (q (w 0x2640cf83f58116 0x71418043f980ca 0x100612d824287f7 0x102e18085f10385) (w 0x19415c80370c92 0x102c04c44138802 0xdc03284010826 0x102e048838e8803)) (q (w 0x286c3bb43298652 0x1d4c257860b0b7a 0x77400f871f0616 0x10424a828f0652) (w 0xcc435d81ad004a 0x19401b878b081a 0x1a8420080f509a6 0x12545a641dd80ca))) (q (q (w 0x17c42cb441388ea 0x96c01b855d0406 0x3cc1fb86c8883f 0x1b7401280410826) (w 0x6b41988037083e 0x3ce19484d30d76 0x104147840b003d 0xd4418580f509a6)) (q (w 0xca400f40f381e6 0x3d4020828f0653 0x3cc164835189a6 0x3ce20081dd0336) (w 0x1a2402680b70d29 0x77407986a307ea 0x614026c25b006e 0x198c5bf865a816f)))) (q (q (q (w 0x1b7421c85d281e7 0xf3c2098663033a 0x43c03280130242 0x96c198812182de) (w 0xb2401b8025035a 0x10414784d3003e 0x1342ec80b703b6 0x198c551897283bb)) (q (w 0x4841fac47500d6 0x76c01981dd06f2 0x134c2ec81ad004a 0x4c12d8331006e) (w 0x2dc026810f00ca 0x13624a85e48067 0xff414484d3105d 0x3bc0e281e4816f))) (q (q (w 0x7760e183008243 0xb964f782e50c9d 0x96c01b843903b9 0xc060d6830084b7) (w 0x1943c583f90cc5 0xa4424143f7806e 0xc2c17f87550ec6 0xcc439083510592)) (q (w 0xdc1fb86a301f6 0xa2418a832885ff 0x134c1fb80f505fe 0x96612c80d085ff) (w 0x20c0ea8a650bdd 0x96612c82b28653 0x79a139c2730689 0x1e19b802b000e)))))) (q (q (q (q (w 0x42c223815902a9 0x1c07089b10252 0x11ac5be88710852 0x202428c885f0b66) (w 0x17fc2fa85fd09be 0x18a436383bb0be6 0x1e36a80fb08ee 0x17ca070c2d50f79)) (q (w 0x2c5c1dd410b8312 0x4a6119847705aa 0x2adc10c81930db9 0xaf408981171022) (w 0x186c2c2852f0302 0x1b6422083671646 0xb3c36781290daa 0x68c36241178466))) (q (q (w 0x1f5c0a28331056a 0x55601b86dd0c2e 0xde407a84d3003d 0x45c14481550982) (w 0xb6416786c90d9e 0x4a411984770592 0x109412580ea822f 0xe1c1c2897d04c2)) (q (w 0x5141fc864882ab 0x134c2df84610066 0x217c5ab810f0512 0x29fc21d86d50bea) (w 0x1b741dd85f31012 0x5661198477006e 0x11c0fb850b0585 0x5540ac86c9040e)))) (q (w 0x29fc2608445088e 0x202442f87d70ad2 0x17cc2fa85fd1182 0x1b6401b86dd0776) (w 0x11dc31486c71716 0x1b54094823307c2 0x8f 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1842008532686258180),(1,25390246441303525526994953),(2,21104030033896805035555352717241294864),(3,74054083356629084577207948859318617483991074741318701479555833885),(4,98966247776308),(5,31435797881070761627820037),(6,21103948884453465863353383435060658182),(8,1612358493171130375),(9,16643981352),(10,4685981958111746170921),(13,139098422452248),(14,107598862566730122054246445),(15,9445732883617782431840),(16,117110136315948),(17,66526963769397),(18,126),(19,38388006967746293205008422),(21,3166850113202586542089211780778515587288694790),(24,79724055724060),(25,132507057758304),(27,16980516960),(28,1139514071160176743),(29,314473344153958017109110480955),(30,31435797858560461683138580),(31,102),(32,144),(35,445696802038979136571081916457),(36,64381978178845769152012313),(37,109963243233332),(38,314474553374993096960436306008),(40,348490519538775145419653658891383600488484),(42,12683935772),(43,2039961),(44,72845197015620544632070284),(45,9334381293209909403669),(46,14757800630218742456341),(47,292180448849430019954954149907),(50,2040049),(51,8228216247905823531104),(53,109959283679257),(54,106389051208817216625778705),(58,40047293622704604706036688284629532713),(61,954862085169905689),(63,314474553079777633935429115945),(64,99516071190556),(65,117108257234972),(67,900804046234386485),(68,61146779990770796269376243384201756678),(69,103915996905512),(70,16711491696),(71,38387896323316145659297880),(75,810717759499149337),(76,136351522816025),(78,3651249713083753617215835890581533),(79,98966248267805),(80,6936696432327499284508),(81,132504641413216),(83,623986464710450696023807156321),(84,52174774864003530460004865782107389956),(86,262466260354309242285340016644),(87,37783433377473434097098788),(88,309521584181288435398232989725),(90,8154442781860312129565),(91,1085498365570261088),(92,1153060608667246688),(93,19948973259214048160956420),(94,703168077861741313346922250257),(96,11053788212023593983007454858254727097043390726150),(97,8053981251),(98,8892019762996173054005),(99,567611759321180188354830473542636532998150),(100,1860053724232826930),(101,1135011022026154013),(102,8117414157133414563868),(103,66497856775236931906011164),(104,8117414157133011845148),(105,14093884496544901898271),(106,945881095376874730880709836831),(108,108209708072506589899702312),(109,51083019399838149267333164),(110,92916853538869),(112,106390158144070977000759376),(113,9445705860920506581088),(114,11601929379991342146194113539071326166418282749958),(115,29015916919841163460083718),(116,10805780508),(117,1010273924621969207202721513538),(118,10805714972),(119,10805313564),(120,309521885859327508242703425577),(121,5111543592280023051172340654440472),(122,10805780576),(123,10805715040),(124,77380144830927621898764384),(127,132501352128553),(131,136892150784025),(132,53198639584163750323068972),(133,1697926886695288926),(134,990910129817288800),(138,14020088508101597437981),(139,3651212576697218244912781516505129),(140,1860056470595788853),(142,309521886043776930734474993684),(143,16979787800),(144,1153021022221107228),(145,841853936252770927333008384073),(146,61151749790195932987001024692961976393),(147,8117526766917120106592),(149,484579372508107798026109017322984208121860),(150,1153060608667197645),(151,16979329068),(154,111225344864159680141041701),(155,16174219304),(158,742796666782232786991896141860),(159,540385680683099613050193973582640279920646),(160,102763159216208514900205597),(161,139103053717532),(162,1085488469965480032),(163,129754989985836),(164,1711436585125765149),(165,1062952877964754988),(167,13577312604388730732591),(168,945881095376874730880709836847),(174,742796666782169733297973993489),(177,1646761),(178,262470491963644313353307987974),(179,77380144848943669944066092),(180,959366237706846232),(181,2454463746420079467508283434311686),(184,990910129816895584),(185,1826971),(186,4686036006804832878640),(188,209465488916593),(189,132501352128537),(191,4686036006804832821293),(192,13208440776058035019814),(193,7748752016770491319457928920629279),(194,1384601),(195,106389641527147773028442129),(197,1711436585461309485),(199,103366240968732),(201,139102516641888),(203,121510733455388),(209,1711436584052023325),(210,1414163272302936090),(211,16711876704),(212,15680304481935383027757),(213,138548733771816),(215,12148080680),(225,12685058092),(226,12685058076),(228,117110606307356),(229,139100369002592),(230,16980090908),(231,14093884495994810753071),(232,117110136283164),(233,103365905063980),(234,139100904849436),(235,79328117748181007364750152732402959861144890747551750),(236,16711590041),(238,132503298637868),(239,1080980467190964308),(240,139103053766684),(241,16711581748),(245,12544740816812287483957),(250,106390084249003342296588320),(254,13208364209365737611305),(255,314466089824205014043193450516),(257,12147957788),(258,1022603762376655272967687430245),(260,179226167279687),(261,61147063951932887628474460295114506246),(262,3763523139640452431888),(263,1638599),(264,16711024680),(266,13577312600538829135913),(269,92367030714408),(271,812120101642940573180854738952),(273,11342512172),(274,10268475432),(276,15385071003414905397325),(277,92362466754600),(278,1769950938648330244),(279,14056927950304977428516),(280,519972560624373217361769049915664109797382),(281,12080578612),(282,77380144776890474221011040),(283,314470926117851349312487424073),(284,59152836570188007372324884591616868358),(285,1783483732595408962),(286,309521584181274926798374248508),(288,1765436344710070278),(289,1786060),(292,8117522243524337016873),(294,1085470875631951968),(295,126941195970631135958433804),(297,954866483216416793),(298,15237506059673750954029),(299,139103052759124),(300,36558151411982485228915427107492593692),(301,1085497817156722784),(302,85837312243827926678839308),(303,111225344855152483302219793),(304,1841997538375368710),(305,1837526928123854914),(306,1769972933713297474),(307,1806001730732261442),(308,9298136362446528184406),(309,38388007008284187409784917),(310,13872496543862660702281),(311,14020097521897922011165),(313,128452095013248739093880861),(316,37783396438949292283486253),(318,16711868512),(320,29017319088586640263872516),(321,12396716465226405969936),(322,17),(323,83570937692184),(324,132505178546272),(325,114912455172192),(326,17180229660),(327,132505178087520),(333,14647120165776485146642),(335,1482796),(337,995412627717619764),(338,98966314582056),(339,12544200349672429297683),(340,1085497266058633312),(341,13872496543862459473993),(343,2535603294400404365641304639086652),(345,7969952814325564178460),(346,121510329843740),(347,262470491963644309505084358662),(348,136350717378613),(351,302093036365695669094903758898),(352,314474553374925539116661047341),(354,12147064860),(357,139104395632793),(358,8053981191),(360,309521886043731894736724926489),(361,140754468208684),(363,13422633001),(366,1135043453592772653),(367,109959216758856),(370,7822320290749328597077),(374,37783396506503286693929001),(377,119311441764448),(378,9187433422339479076917),(380,20771662138204163540961468759979401222),(381,860201),(382,136903762042976),(383,72845934849334901295808557),(384,16174022717),(385,1482780),(386,13208413754460740575270),(387,119311307448416),(388,626472921155949139451162976357),(389,119311307055200),(392,34897343597548894954614540680345010597480643035142),(393,136903761928288),(394,119310501748832),(395,9445818464107209818312),(397,136342998949913),(398,92367097724981),(399,9150562459340244189281),(400,84120760516661),(401,309517654655852341339250524189),(402,10404346509174138716187),(403,4685981958111746285606),(404,76472675630912355271278620),(405,9335119974266762002472),(406,15975146109349960851476),(407,66527500730393),(409,1715930838434750537),(411,106390158035981287140098077),(412,1139543212782469240),(414,102762421346443917250895892),(420,116558500888616),(424,1085489020727926880),(425,9445872508950462038136),(426,121510732496924),(428,131948911960089),(429,113643713061767548745981977),(430,121510330736736),(431,139103053717600),(432,12986944723789992402969),(433,139103053652064),(434,121509792972828),(437,72541194421057839245467677),(438,1153060608667131932),(439,299617156877492785294344904774),(440,34155954888303855178162221),(441,140754199838873),(442,309521885268959629844599250964),(443,3911101602428839051268),(445,4686017986908295716937),(448,76171514163677233965932569),(452,12913153249393756520478),(453,122610245099616),(454,14967062625),(455,14967062742),(456,1157563659344281697),(457,38387896287281850478116914),(458,6641589044699036655668),(459,111225344864159682825412653),(460,7727912532637671866965966688362585),(461,348489189965958584760833857084741653069853),(462,12986944728738600517649),(463,9297969744649518538776),(464,32519671564290554878401720823532250727829821587462),(466,974901),(467,92369178271797),(468,9445732885817342951520),(469,8191345279406278180960),(470,9445732885817342558304),(471,84120760401973),(472,140754468151340),(473,9445723876418527690848),(474,14093884494345342296155),(475,38387305919409498479984711),(477,13872762256240608477236),(480,309517654065484471736702574617),(481,1153060608667246620),(482,140750106206368),(483,299617156545419856873569624084),(484,75261867955123449301213208),(485,14020606429757205610541),(486,66527164801064),(492,10201563160),(493,32040260867454665727557638),(497,77380587593322185016901684),(503,517250301749810843667092567156061236232198),(504,10268360744),(505,16711852128),(506,5111662442079802262282535971790908),(508,1085459877293981721),(509,132503298637852),(511,1080980470949159024),(515,999917329072046176),(516,1153060607123488796),(517,14967062681),(519,309521886523486867637536563285),(520,102762421305909871135760404),(521,38388007003775639376035900),(529,285879954274775806341176966572885670648414720812711942),(533,1720497661725876342),(535,139104396091436),(536,7969952799482157629577),(537,139104127393836),(538,59485244981182859689042600359226785798),(539,139098422247448),(555,17249050720),(556,7969952806080301236377),(561,16980090924),(562,77380144848939819975647328),(563,13903864545800483934175238),(565,945881095376780154737839562781),(566,13171520269061697740873),(569,1909593320133902386),(579,136349710483542),(580,113947936783036768215277636),(587,139104932782176),(588,17249017952),(594,124826276785104381853261853),(597,140751716917332),(611,11622020790667822612574),(615,136897586765883),(617,17248952416),(621,107598567364772951415496749),(622,114852638899389978756218925),(623,3383611),(624,277330608654923735874344075280),(627,170157966931473173767296646545133709459462),(628,32039854976030797620887556),(629,4649875533023782958030280638858654600973721606),(630,14610330273066020192322),(632,2435177405305369804804),(634,990909029432852621),(635,3547417),(638,140754468642997),(639,3350797),(642,2684551175),(644,9445705857618749947997),(646,15680281962288046235690),(647,136345952133193),(649,14020088513050473963580),(650,2760987),(651,136903425654868),(652,3547421),(654,3925084978689912448506078365042445257634086918),(655,3350817),(657,3186983),(659,218256145448999),(661,11363460090922572947476),(663,13208413752811003355206),(665,3547437),(666,1878068122742308914),(670,257522057127369075968637976621),(674,703177749821822151431014260755),(676,140751716122676),(679,16980025388),(681,1711436583984914461),(682,25390246441303524050518020),(684,8855392018015779160160),(689,299617156988159729041108475940),(692,3514697),(696,991351),(697,1153060609002479660),(700,131953543053424),(701,4686036011202879332397),(706,3481959),(707,3481969),(711,8121032805),(713,309517654065484471737709207577),(716,16711360608),(717,1715940184283258921),(720,1135039061721260144),(721,9445723872020011360352),(727,37783433323425290766360617),(728,140754468700204),(729,3514721),(733,127554691334188),(734,3449189),(735,16174686252),(738,1139547610761887788),(741,139104395952172),(744,37178933551661625973080100),(746,14020088513050138386517),(748,132503768997984),(750,140750106132524),(751,1603340847951945795),(752,12147916844),(756,13134550210372683866117),(760,138554371694637),(763,139100838764640),(764,72843684152901474412044332),(768,1139541012483276844),(769,2576128492272046993798200480104454),(772,16980516908),(778,13134550210373489336356),(787,1153060608935428141),(794,210015244730481),(800,16107044904),(808,9445872492998885212188),(809,1693419987123494985),(812,1319008),(814,1603347995045961764),(840,109963310497864),(841,1715941285204729959),(844,1711436585125765165),(846,140754200207456),(856,1139547059999383672),(861,140753663131801),(869,572024231006445656),(880,1860056473280585831),(885,15385129552409084469321),(890,983098),(898,9445818464107209818281),(902,77380144776888824685133920),(903,227057674961009),(909,7584161893),(915,1974449),(918,140750106206304),(919,140753663131808),(920,572019281861386281),(924,9445732879216514170973),(926,1153058407294771296),(930,4686017986908497043529),(935,1711436585125765173),(947,131957301927981),(948,4686036006804832878628),(949,34155954888288459867660308),(950,126035128777207019330576404),(951,1157561451730042976),(961,13134545706773861965860),(969,16107118697),(970,131951663906902),(972,1720444884831969367),(975,106389641527145573267013661),(976,77380144776890471200989280),(989,3416405),(991,3481957),(995,1153060607526346940),(998,3383655),(999,2941285),(1001,14295670937),(1003,3416445),(1005,3514709),(1010,9445872496856035664072),(1012,139098421887000),(1013,1711436583582261277),(1016,3547445),(1022,4685981958111478079573),(1027,3449209),(1028,3383679),(1031,111225861386506744732852297),(1036,309521885637935054162676383776),(1042,13134568225872584024105),(1043,38388006967746293205008420),(1045,140754200223957),(1051,756693258352721960),(1053,977391630326628436),(1054,1720444884228038715),(1059,97318121373740),(1061,16980025492),(1062,114852565098906732856778781),(1067,136903694819497),(1069,2072757),(1070,138542559109149),(1071,3416421),(1077,139104932823228),(1080,13134626772667739963428),(1085,14020097521898190503981),(1088,1139494272098467864),(1094,16980582632),(1107,111225861386506744800010320),(1108,3449173),(1110,1116991671687782437),(1112,1711437685778645052),(1114,14093884491596093464663),(1118,140754468700341),(1119,309521886523486867637536489532),(1120,3383639),(1121,4686035998007800537148),(1125,1720444884563533915),(1137,36574359961389869128417316),(1140,117110606307481),(1141,139102516584601),(1148,13208332683068834390054),(1150,309521886228293921512698118192),(1157,12544339963460102823956),(1160,9335047916675744989224),(1163,309517654655852345188011106340),(1164,11812544617),(1169,14020097521897922068509),(1170,1711436584387567645),(1171,132504641470633),(1177,106390158035981287140491293),(1178,12544222866021097381913),(1179,1720444885033467998),(1186,131949784834093),(1187,12618536781614682906631),(1188,38387564200851425169113133),(1190,12544222867120810532893),(1196,963836847422382165),(1200,995415928669397190),(1204,309517654397539374763851620377),(1210,65974791741469),(1214,2576128491667288936085706539925510),(1217,1693419987928932440),(1224,13134590746069945851940),(1225,14093884496544566927454),(1226,14094316844858177626215),(1232,14093884494345543311407),(1234,14093884494344469569567),(1241,12544182333624451440660),(1248,58491873388690326251051778699778261008),(1250,108203546837467422882717769),(1252,9335119974267567374380),(1258,1720497661725851766),(1259,138553096503420),(1260,139104395952309),(1267,1531274456747122755),(1269,103915995889692),(1270,13134550210373489074181),(1274,15385052987366054371333),(1275,279805582444985181619504750612),(1279,136903493492905),(1280,136903627710633),(1285,16175136937),(1286,309521886043776930733535469588),(1297,309521886228302930912586891324),(1298,14093884496544365551703),(1300,37783433336941037450797097),(1308,13134563722822712401961),(1309,990910679573168328),(1314,959377234703098004),(1318,475189),(1324,1135023659967553589),(1332,519972560543231192594929497751953101422598),(1335,118761551593565),(1336,10268360762),(1340,106389641527148872540430368),(1342,1711436585059000380),(1343,1720444885033468014),(1344,13208440776058035019846),(1357,954846687443263509),(1359,12544348967910376710169),(1363,108203214796077944535818278),(1370,13134590746619634556964),(1371,13134644792563942072356),(1373,1157562007659970644),(1376,141303955292272),(1377,13134590743870720876589),(1378,136902687924376),(1388,37783433377474536360345636),(1389,1607853793696514108),(1393,309519165960682791220285775897),(1404,102762421346442267177754649),(1405,4685981958111478079561),(1406,529902416081260367648156778536),(1413,13134626775416519172169),(1414,38387564200851426981093421),(1415,309521886523486864888958820437),(1422,140754468577468),(1426,13872496543862459400233),(1428,9335137999113988505652),(1429,1135043461646319725),(1442,614064505584184886568753471548),(1446,309521886523486862689130184764),(1448,4686035998007800274973),(1450,98966314860596),(1451,13134644787066249257001),(1457,1153060607123620028),(1459,1117009262330716247),(1461,8523833464),(1462,63473212956937401587384682294651518982),(1472,38388006967746293205008432),(1473,16174882985),(1475,13208400242012188368963),(1487,138546787303448),(1489,1612353544764841991),(1490,10268475478),(1491,1116992223658836052),(1492,1135006622168350804),(1498,119861063262405),(1502,13909331477518141268041),(1510,37783433413502231116095529),(1513,2535603294400404379152103252656157),(1522,14020088508101261893661),(1531,309521886043736398336889167897)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2296181 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x11e02381170011 0x11c13887050d11 0xd400b83890442 0xf7c26980090c92) (w 0x81c1b740178466 0x1b24119847507be 0x2c740f08242806b 0x1d9c05a4047896e)) (q (w 0x19445e84b5163a 0x2d626681c7053e 0x1c641488a010eb5 0x1dd41718ae30b26) (w 0x2a7c32d411780ca 0x1de413e80570eb6 0x76432d412990b6 0x182c4548129022e))) (q (q (w 0x25143a6834d095e 0x7140d68065053e 0x216c3bc86ef0936 0x2b8c4ff8718822f) (w 0xfcc03289450eea 0x71408b80570cb6 0x216c3bc8191035a 0x11040124117853e)) (q (w 0x161c01f83dd08a2 0x57c4a281150c1a 0x1dd414f81170d36 0xc0c42d877900ca) (w 0x1bbc24d82d0822b 0x9f43ad81ad038a 0x15c32d869d0e9a 0x1de4032829f128a)))) (q (q (q (w 0x64408a849910b6 0x45e0cf869a822b 0x4a608a87770e5a 0x17740aac0ed0081) (w 0x10402785ba82b3 0x2f4c1e7819f0d36 0x177437781590372 0x4a4177849508ea)) (q (w 0x13e01281150eee 0x5b4076891917a5 0x125409482ef078a 0x4543bb802508ea) (w 0x45c020804f036e 0x13e37781150eee 0xbbc1a3832f0825 0x4543bb81c5035a))) (q (q (w 0x76c1cd804081db 0x17d43eb818b0eea 0x7140e181ad090a 0x4543bb84750dde) (w 0xf3c5058792822f 0x4543bb869b022e 0x1ddc0cf8025009e 0x67c3bb404f822a)) (q (w 0x58c34d4117822a 0x1ddc027806b022e 0x3b40c8404f822a 0x125436540ed804a) (w 0x1dd401281150eee 0xba4076804f09a6 0x1d3208bc1150eee 0x45e0e281170392))))) (q (q (q (q (w 0x1dd42428049007d 0x22c4305880708ea 0x6b426981c3128a 0x9408a87770322) (w 0x1ddc3c9804f01da 0x13c07684d3022a 0x4543c987768093 0x4a405886ee8253)) (q (w 0x45c024874d05d2 0x3b4269802508ea 0x12608a8777009e 0x13e24a837d0215) (w 0x181440487991749 0x124101865a8163 0x196c058892481db 0x3b401284950092))) (q (q (w 0xb5c03a40b18dde 0x1d6164830b062a 0x1d4071c09101c5 0x4543bb8041051e) (w 0x2c407a84d3004a 0x196c11280490cb6 0x2f9414f40758092 0xd3403a87750fae)) (q (w 0x196c0ca80850e9a 0x1212058c0ed0092 0x17d4094809112b2 0x654042874d0162) (w 0x1d4024865b0ae2 0x1de2024c1150eee 0x15ca024c04910b6 0x19642ee407589a2)))) (q (q (q (w 0x1b540cd83cc8163 0x39438c40ed8092 0x18dc0c283190d36 0x1dd402486d50e06) (w 0x25c32d40e580ca 0x1dd41e780e5022b 0x1ddc032848d0916 0x12cc1ab874d01da)) (q (w 0xf0c02484630dde 0x2e601284b50172 0x25c32d80e50761 0x1943ba848d0092) (w 0x12ca072c48b079e 0x1bbc1b680e506c6 0x4a60768776822f 0x2e41218025022e))) (q (q (w 0x12419086d4822f 0x45c096874c82bf 0x11a05cc0b90486 0x6b402486d512ea) (w 0x9407286ee822f 0x1ddc097804701cb 0x10cc12187c70e9a 0x196a023c4630172)) (q (w 0xdcc3bb412d8332 0x12436a869b0336 0x12436a869b025a 0x14ea097c185025b) (w 0xafa0b6c2910232 0x22a412741898522 0xb40f789b304ea 0x6a4239402d8696)))))) (q (q (q (q (q (w 0x6241c2802d04c6 0x5b40c681010002 0x5dc02f80250942 0xa442fb86ef039a) (w 0x81c16d869d0e9a 0x125c38c875b00b6 0xe9438186370e7a 0x2e420680490daa)) (q (w 0x4b43bb803f011a 0x45c023812f0cb6 0x12404b80388003 0x4b43bb803f011a) (w 0xb6000812f0cb6 0x1ddc01680e50399 0x2bec012402d8002 0x1d6c246830d0e32))) (q (q (w 0x4016874d1056 0x4b43bb808d007e 0xb60ce865a8003 0x4b402480dd0da9) (w 0x147453440018002 0x196a01cc0410086 0x4266877702be 0x1ddc02486d5033a)) (q (w 0x196a000c001099a 0x3bc2ee404780ae 0x1ddc02dc49900aa 0x1b5406d831c8173) (w 0x37600087790092 0xad4185808304b1 0x3bc06e80b881cb 0x89c0b983aa81bb)))) (q (q (q (w 0xacc07280a5019a 0x33615a830b0106 0x2e402486d5005a 0x3743a680ef00aa) (w 0x15c08a8774805b 0x94076877700ca 0xb601680490173 0x43bc81bd0795)) (q (w 0x11a06ec0490daa 0x1b540cd87770332 0x372023c69b0092 0x194046803f0d26) (w 0x9424a80ed0eee 0x11c0008779005a 0x37601983a8805b 0x2652072c4990e79))) (q (q (w 0x1db417e82c70c2e 0x83c1ba82e70eb6 0x126434e803f0e9a 0x9424a81bf011a) (w 0x1c438c80010ef2 0x1b5402381850cb6 0x6094802d0092 0x11c00080e50eed)) (q (w 0x602480b901da 0x90a016c9eb031d 0x198a023c35506ca 0x185416f4049886e) (w 0x1192038c00105ae 0xb24172828901ba 0x2e60878012811b 0x3f41f484190645))))) (q (q (q (q (w 0x3741b5828681bb 0x40614585a281db 0x33a08ac35d0469 0x293436240cf82e6) (w 0x12dc0f08600822f 0x1a22094c1d5096a 0x249c327412d8a9e 0x57e18f8a3a825f)) (q (w 0x5b61e9847711c5 0x10d449a41738046 0xc031809a8313 0x1e7c12f81890472) (w 0x217c2d985870772 0x17ec3e684f70f76 0x17cc2ff85f50bfa 0x107417780df1306))) (q (q (w 0x4e412e400387ca 0x1efc3c183b90276 0x7cc2ca85910a32 0xb545aa406395f2) (w 0xd1c56d8b568137 0xce209cc4270382 0x4ee25a84b703c2 0x2ca20c4c19d023d)) (q (w 0x62e25b84b503c2 0x66c0c7c19f0c91 0x6a60ce8662832b 0x10f409880ad0349) (w 0x113c22a885d0dee 0x17ec26f858704e6 0x5b413d800b0be6 0x1c2c17780031306)))) (q (q (q (w 0x10741e9863f0cc6 0x1941b585168007 0x1e2c0328786836f 0x7862c7800083ab) (w 0xfa0f3c2110025 0x7442f041ef95b2 0x31e0f980c683a3 0x4ee26881cd0275)) (q (w 0x1e120fbc5170ea5 0x10209dc1d50276 0x407481e500a2 0x6641434051804a) (w 0x40c56080510433 0x7340f380010466 0xd4a028c13b03aa 0x4ee3c2875309a2))) (q (q (w 0x4ec56084090a2d 0x1460ea81cd00a2 0x6f4012859b10f5 0x8cc02881e70002) (w 0x1efc14a812a80a3 0x7e40fd8119094a 0x14ac01e853b0a82 0xf5c03e8103004a)) (q (w 0xfc00986f50002 0xb340618785006e 0x86201ec23300a2 0xa7401e8211036e) (w 0xf60ea80510466 0xefc0f686b10561 0xf5c08185410f7e 0x574054412b8002))))))) (q (q (q (q (q (q (w 0x16e42e184df0a66 0x6ec0008103104a 0x6de03c8177004a 0x121a0ddc2130aa9) (w 0xefc2dc811906ee 0x6dc21484170376 0x4ac295807900d2 0x943a981031076)) (q (w 0x170a034c00107ae 0x40c41281b7065a 0x5940eb412b8002 0xafc14b812b082e) (w 0x1d841bf82070a7a 0x1a416f80910a1e 0x5dc00983d701fe 0xdc01f86f50942))) (q (q (w 0xb3406180250f0a 0x8cc0288001074a 0x86201ec03d03aa 0xf4034c21100ae) (w 0x4ac37a403d8466 0x421382cd0186 0x32c35d40ff807e 0x3fc009412b89a6)) (q (w 0x1a41198051007a 0x1344397403d8466 0x3a40c286a3039a 0x5ec33140518c82) (w 0xf402886410312 0x1a60ce804880a3 0x73407fc4d10d75 0xf40cd805082cb)))) (q (q (q (w 0x942bd800080a3 0x14601e805102f7 0x8a20c4c1bd1799 0x5540f241b78852) (w 0x1b7426881cd02de 0x19220aac0510db2 0x1b740aa81650132 0x14436c803d0902)) (q (w 0x1a2404d82ec82ab 0x940008475030a 0x6ee01e805102aa 0x1f5c0ebc6990d89) (w 0x240f084850bea 0x109c02884750376 0xf401281550002 0x1a240d68a288377))) (q (q (w 0x125400081850d76 0x7960f0802509a6 0x2410cc1e10909 0x182c40381e50443) (w 0x55421381bb03ae 0x11d400080510db2 0xfc2028c025007a 0xd2452280870e8a)) (q (w 0x5dc295809d00c2 0x21c40f68185022e 0x17fc3f8819b0206 0x78424285f510be) (w 0x9423a80010046 0x6c0d44061807e 0x14401e819d00c2 0x1b22030c03d02f6))))) (q (q (q (q (w 0x952043c16f124e 0xa9c274409d888a 0x41a084a513da 0xc3c5374155804a) (w 0x7b40aa86cf000e 0x105c3dd885f10e2 0x5b42f985f50852 0x11d4364809b164a)) (q (w 0xfc1e986c70c52 0x45c0d6868901f6 0x134401e81850d76 0x18436e80250db2) (w 0x2d52003c00100a2 0x9401f80070e8a 0x2f2003c03d00c2 0xa6c02e82b70156))) (q (q (w 0x99c09f80c902a2 0x202426f80010476 0x2740da80250942 0x18c02ec74504e6) (w 0x16cc4d28337010e 0x17ec08b88090a32 0x12142f985ff0bfa 0x192400480df0132)) (q (w 0x120401f83d3000e 0x9402884750002 0x1b643638629007a 0x4e436b400780c2) (w 0x18e00081850d12 0x24043c2c1007d 0x18400381c100c6 0x144012803d0002)))) (q (q (q (w 0x1f9420583ac800f 0x190401b81aa80c3 0x5ec003803d0336 0x1a401e4063807a) (w 0x176204dc063000e 0x62432083a70196 0x18c04d84a7092a 0x144000803d004a)) (q (w 0xdc0954063800e 0x21ec30588070442 0x1b6401b86dd0382 0x11d4028800700c6) (w 0x1e0128001007a 0xb2c003403d8406 0x4c17d8a2880a3 0x1440ea84950382))) (q (q (w 0x940008065007a 0xf402b8784807b 0x1c42d81d4807b 0x109c2cd85d480a3) (w 0x9402884950002 0x7243a94063826e 0x19400381c500c6 0x8b409e824080c7)) (q (w 0x11ac2a284e700de 0x202426f834701be 0x3ec0ae85190c0a 0x21ec3088533084e) (w 0x1bd400080250382 0x30c0288063026e 0xf601e8287059a 0x15e425381c90b41)))))) (q (q (q (q (q (w 0x18e003803d038a 0x12540e083470b5d 0xf4320806300a2 0x1a01ec0250002) (w 0x64400340638606 0x26e0e0808680df 0x217c0db8a3902a9 0x2c942f985f50f76)) (q (w 0x1bdc31f870b07da 0x400381c70116 0xf4170802508ea 0xe7424f84e08117) (w 0x1d8c1bf80e10216 0x6dc2d98a390122 0x2c942fa85fd10be 0x1c2c351816b07da))) (q (q (w 0x61404580ff0c7e 0xb8401284750002 0xf640318341007a 0x9417080868117) (w 0xf4031808b0382 0x67c351408b8002 0x1c0e387211706 0x11d40458073078e)) (q (w 0x401e8063004a 0x1454192406f80de 0x2fc01480050506 0x7e41c1851904ba) (w 0xf0440c89690c22 0x12540e0892317ee 0x1cc1e3806f084e 0xb841a0808b01be)))) (q (q (q (w 0x9401e84750002 0x5a434a400580c6 0xb5408584848053 0x2443b1806f86fe) (w 0x11d40e386f70942 0x401e83d3004a 0x23a43aa408b800e 0x1c002808b01fe)) (q (w 0x198c26884fc8117 0x22c01f409d8caa 0x22e0038005013a 0x26945c1805d0e41) (w 0xcdc42d870b0dee 0x202428c85b31746 0x17fc2fe85fb0f9a 0x41e984850be6))) (q (q (w 0x37c177802508ea 0x14031803d007e 0x1d5202ec08b000e 0x276204ec4ab09a2) (w 0x1a8c4ec83571222 0x22c02e809d033e 0x176002803d000e 0x1952045c2ef010d)) (q (w 0x2f608780ab8692 0x125415787d3025d 0x704012834708ea 0x22c05e816f0002) (w 0x2f600081c1004a 0x9424a8bcd0051 0x22c05e80010382 0x18c002805d0382))))) (q (q (q (q (w 0x9401e8001000e 0xf447583fe800b 0xa60028787000e 0xa402ec19f0cbd) (w 0xa601e80050c82 0x19041018139007d 0x140148001000e 0xf4002864100ba)) (q (w 0x11d42368782800b 0x435183ed004a 0x3ec01f80370e42 0x61417f86a3028a) (w 0xdc02480510002 0x2142184029800a 0x5141008126807b 0x454052803d05fe))) (q (q (w 0xa404e830b010a 0x1c000804901ea 0x692014c00509a6 0xc5c056843b098e) (w 0x103421484170266 0x128423a83b910e2 0xf600083d3004a 0x1f6c05484710821)) (q (w 0x42dc85c109be 0x1ce4060405d804a 0xee401e841706f2 0x10c07b828f00ba) (w 0x40f983d309a6 0x28c390800b0082 0x1c2c31f800107a6 0xba401b86f710ba)))) (q (q (q (w 0x484014807300a2 0x1400384d302de 0x4341c7400b807e 0xc1c2f883a9176a) (w 0x1c14482a904b6 0xf600284d3006e 0xe2c07b811513ad 0xdc17984070082)) (q (w 0x254107809309a6 0x2c04e803d0052 0xa2005c005000e 0x14005805107f2) (w 0x1e1c0e381928017 0x1c028800b07fe 0xcc154400b800a 0xccc26e4029828a))) (q (q (w 0x940008427069a 0x19400584a705ba 0xb7c003824d038a 0x1162014c0050052) (w 0x19401487530616 0xa6003800501ea 0x9424a834d0b5d 0x6bc00084a705ba)) (q (w 0xa410180650016 0x1c3308ba7000e 0xde4046402980ca 0xfc21d8279097a) (w 0xa74585864f016e 0x202423a8495084e 0x21ec30585bd0c0a 0x134c0b781210382)))))))) (q (q (q (q (q (q (q (w 0x400580250052 0x1400381850c96 0x68429185468067 0x5f41dc821701b2) (w 0x18143e68427000e 0x201c1f584850b7a 0x2c0e0887b0c16 0xfc01284750002)) (q (w 0xcc2a4803d0c9e 0x43c0b78121030a 0x14269800702fa 0x10ac00f40338052) (w 0x3d423a83150512 0x70443d86051012 0x1400384d30406 0x400580250052))) (q (q (w 0x544073802a803f 0x245c0fc82a101aa 0x2c940ae8a39077a 0x1b8c34780fb07da) (w 0xd3411e862d0df6 0x137c23a8427000a 0x14cc28c86051012 0x182c40385bd0c22)) (q (w 0x2c01281c110f6 0x1f4c2a4402b8002 0x5f4101801f0056 0xa400284d3000e) (w 0xc04079401f8066 0x9401484a7000a 0x7c32280fb0016 0x7e01f80010066)))) (q (q (q (w 0x1a014c1c11451 0x4a015c00507f6 0x7041a6803f01e2 0x2c24a80010056) (w 0x1c32019c065004a 0x14626980ef056a 0xc1c1d480670219 0x3c419880930512)) (q (w 0x25401284950002 0xf40d784d3003e 0x1d4c02881c1000e 0x2c00280650066) (w 0xba40434051807e 0x14401581c1003e 0x176000800b004a 0x1742a4803d07f1))) (q (q (w 0x7c003817d00a2 0x2e201ec00509a6 0x1c9c07c405180ca 0x134c179810d1476) (w 0x17c22283da80bb 0xb6c103821f03fa 0x15a437a805d0ec2 0x1704198833b0f9a)) (q (w 0x645ab80f10b72 0xf5402881af080a 0x9424a800108f6 0xb7c1668005003e) (w 0x1940198753007a 0x2c01581c1000e 0x26c0154019807e 0x7c01e801900d6))))) (q (q (q (q (w 0x66000800b004a 0x142ac83f30f09 0x1600c80070016 0x1254000802900c5) (w 0x2c3c980250c82 0x264a002c019000a 0x994130849d0706 0xc42003c55b0abe)) (q (w 0x56c3e688091746 0x252413f82770b72 0x10745868441156a 0x40c1d28025000a) (w 0x1c6c01f80010466 0x92005c0050002 0xc0c0054019812e 0x143988012803f))) (q (q (w 0x189a014c001004a 0x734002844b08ae 0xce00f878b0057 0xcc01ec313034d) (w 0x6f40f7401f803e 0x125400082330206 0x22c2019c005004a 0xca028cab7026a)) (q (w 0x14200fc01f0606 0x10742dc85d70c0a 0x141e880250882 0x58414040338002) (w 0x2b12028c3b9020a 0x8244a686950692 0x2a045c383b5000e 0x1f3440487db1746)))) (q (q (q (w 0x170413f827702b6 0x2b0c58689490b72 0x141e884410426 0x176012847b0002) (w 0x1d8c1a0807303fd 0x280405a87550cc6 0x17411981d9035e 0xfc0128029003e)) (q (w 0x12aa01ec029007a 0x1cc4000405d9576 0xf60128005007a 0x14340d7860301c9) (w 0x5840988233048e 0x288c5c383970772 0x2e044c98ba31586 0xf4423d8b5715b2))) (q (q (w 0x1f34014841d0882 0x182c2de86051012 0x704289860d0b0e 0x12540028001003e) (w 0x7e01e803f004a 0x2b1401ec0970c89 0x94002802900ae 0x17c42b81ae80bf)) (q (w 0x69c00f8029061a 0x7e014801f061a 0x9400280150001 0x7e00f8015807e) (w 0x144e282690919 0x9401484990002 0x143b586f480bf 0x15c54d803f0002)))))) (q (q (q (q (q (w 0x17a015c0290056 0x136c01f85b90f9a 0x2c01587550e42 0x1400f82330002) (w 0xac00583f28057 0x14119817f0052 0x92005c0250002 0x4002841d046e)) (q (w 0xae002827b007e 0xa400f805d0d22 0x216c053405f8016 0xbdc5b5820480c7) (w 0x107440780630bae 0x17c34880050002 0x9400f800b0052 0x7c348405f807e))) (q (q (w 0x216c3b1401f8016 0x9f402e801f06e2 0xa4005805f007e 0x126434e8001000a) (w 0xca005c02900be 0x9400fc4950dc2 0x2e005803f000a 0x10740818173007d)) (q (w 0xa6000800b000a 0x9401483950d11 0x940008731000a 0xfc40244029800a) (w 0x10740b682e9059e 0x408180050016 0x102019c029007e 0x1a8c22b835f0202)))) (q (q (q (w 0x1a402ec349030a 0x614034405f8016 0x2c019805f0d1e 0xce005819b0052) (w 0x1402fc83d0049 0xd6c2f98809007e 0x40c286c50092 0x9401480050016)) (q (w 0x113a031c0330d12 0x11040b6845100a2 0x161c2fa885f083a 0x112c3c984850bf6) (w 0x2c23a8001000a 0x174004803f004a 0xcc364802900c6 0x9400280010e62))) (q (q (w 0x119c49982b68053 0x14143018a7901a6 0x53c0f8819d04f6 0x177c00e899104be) (w 0x202442f85b30b0e 0x17cc2fa85fd0bf6 0xbac155827b0ba2 0x40c2258793083a)) (q (w 0x14012800b08ea 0x94451d401d8002 0x115c1af83b30562 0x3d418581850d46) (w 0x40c2b182130692 0x14012800b08ea 0x74034801d0002 0x76005819b0016))))) (q (q (q (q (w 0x832019c60316d9 0x50c10e815f0576 0xcc122827303e2 0x1b3c0c286c5134a) (w 0x113c344843f0056 0x203c12f8215029e 0x17ec40485690b0e 0xaac13d85f30bfa)) (q (w 0x1204000841d05d6 0x2c225879308ea 0x18a41098005004a 0x2ef4136402b8d8e) (w 0x11d4000841d0067 0x94005844b0f26 0x27c0b84051800a 0x6142fb81cd0126))) (q (q (w 0xac02886cf06be 0x146014801d0dba 0x3d4185835f00c1 0x67c2b186490d9e) (w 0x115c028868901f6 0x84c00e86dd0056 0x2c23a80010052 0x216c00ec025000a)) (q (w 0x61400183028053 0x401486a3007e 0x5400e800b000a 0x1c82001c01d0396) (w 0x1a8a001c00302c6 0x1cc400e800310b6 0xe0008005004a 0x1e4c000841d0249)))) (q (q (q (w 0x14012800b0896 0x17d442f85f30f9a 0x121401f85fb0b0e 0xcc5d4401585e2) (w 0x11d4000841d0052 0x94005844b0f26 0x76001801d000a 0x7401480150cc5)) (q (w 0x2c225879308ea 0x7c0018005004a 0xe01f8025000a 0xfa002c2cf16a9) (w 0x61435086a30612 0x2e012800103ce 0x61410d826b0d29 0x94000800b092a))) (q (q (w 0xa7c04b811e8017 0x198a00ac0250006 0x54001829f0032 0x5600982110016) (w 0xa7c01280970791 0x296445840198006 0x1d2451286170fae 0x125425384411402)) (q (w 0x1c4c0008419004a 0x288a00ec03f0032 0x1254253844114b2 0x41f38419004a) (w 0x6400e803f04f6 0x4c14f82110466 0x6600a800b0006 0x6410d81af0079))))))) (q (q (q (q (q (q (w 0x2005c0250016 0x6741ec40198dd6 0xe9a00ec00b030a 0x7435184d10762) (w 0x76320800b0006 0x7e231842f028d 0x9c41d180d70789 0x1b242fe81670b66)) (q (w 0xfc19885730776 0x118c21785cb09a2 0xa601284750006 0x19040148b830e41) (w 0x48c2f0402985c2 0xc000801f0dba 0x1924039818a803f 0x13441988573055a))) (q (q (w 0xb8400184630b96 0xaac2fa87bb03e6 0xae01284750002 0x1b7400c81c303a5) (w 0x17d43dd801f0056 0x442380290556 0x190401284750006 0x1a8c03a86888033)) (q (w 0x2c001801d0032 0xe3416340198c82 0x1d5200fc961003b 0x190400180190c12) (w 0x2c3c0d681d28033 0xae0d9864a8053 0x674015858f0825 0xcfc17080250002)))) (q (q (q (w 0xce14f86488057 0x117c301827100d9 0xedc297843b088e 0x16cc5d189e70216) (w 0x17d42fe87cd0f76 0x103420a84250be6 0x41e98b0f090a 0xb84012849508ea)) (q (w 0xff4019803f067e 0x1b2201ec0030b7e 0x1904001803d053e 0x2c00c81850056) (w 0xfac014823c8057 0x125423a80010056 0x6419f800b004a 0xa632080030b7e))) (q (q (w 0x94062809115f9 0xae01486410032 0xb840f984890555 0xc015822a807b) (w 0xa1415b402b8052 0xedc297844700a3 0x13c08587cd0706 0x121420a84250be6)) (q (w 0x11d400083d3161e 0x1a341708025092a 0x1a2401e803f0c4a 0xa40158645033a) (w 0x6400584750002 0x67436e4029804a 0xdc001829f0057 0x61401b878b0cc6))))) (q (q (q (q (w 0x190401b82110d46 0x11d424a810a807b 0x1422027c379004a 0x76c02083f5051e) (w 0xb1c1bc804f090a 0x9423a803705e6 0xfac10785d9035a 0xde26980010c9e)) (q (w 0x23e414c85e909e1 0x202408c885f02a2 0x17cc2fa84df0f9a 0xfc01b86570ca6) (w 0x176432581ad02ee 0x674326864f07d6 0x9423a86410002 0x27541634037807a))) (q (q (w 0x12142f9880905e6 0x13e107802508ea 0x10ec0a9801712f9 0x81c47c803506f6) (w 0x99402785a50da2 0x52453e834f081a 0x6b402a81a30aa6 0x15a42ec803f0d8a)) (q (w 0x17d42fe87cd0fae 0x403584850be6 0x18a40128475092a 0xa7c02586c90d8e) (w 0xdc14f86490006 0x28c01e86410006 0x61410880130c82 0x86c1fc8644802f)))) (q (q (q (w 0x1e8201ac0170c82 0x134c01bc04106a2 0x5c3208837007b 0x88a00bc0350616) (w 0x24c17983ab00a6 0x6e40778041019e 0x22fc3628331035a 0x12540018009009a)) (q (w 0xf9401284750832 0x5e43a740358002 0x125401a819d0c96 0x9400b80010832) (w 0x12e001829e806b 0xfcc0094035806a 0x12e201ac035009f 0x115c1af87c71392))) (q (q (w 0x17da029c6dd08c6 0xa7c029405d88c6 0xd601a800300d2 0x13a030c4630325) (w 0x82a01ac185006a 0x20242c381cf01aa 0x1d3c302860d09be 0x1e2a031c1b302ee)) (q (w 0xcac25c406180c2 0x118c22b835f0f8e 0x8ac01a83a680cf 0x13e02780350006) (w 0x106431280630d15 0x11d400180670d46 0x15c35083e5004a 0x5c0008035009e)))))) (q (q (q (q (q (w 0x5e01a80030456 0xd600b810f074d 0x5c001819f0065 0xfcc15c4035806a) (w 0x1dba027c017021e 0xa7c11940638932 0xd4001804f00cf 0x66c0108052806b)) (q (w 0x13e0018017006a 0x23f4138842b0755 0x10641f680f50236 0x9424a84750002) (w 0x106418580170cba 0x16f415180350002 0x524302860b1012 0x10640cd86c50372))) (q (q (w 0xc01a8021009e 0x1b62027c0170002 0x3d400b819b007a 0xc01a830b0042) (w 0x2bc000403d809e 0x8cc0df8057115a 0x9424a80030042 0x18c01b8784809f)) (q (w 0xc01e8061009e 0x15c07a830b002e 0x3d40664017806a 0xc01a801700aa) (w 0x11d42238a7e802f 0xde22b82d2806b 0xf607a81850d46 0x5d4320404f8006)))) (q (q (q (w 0x6fc08485f902ae 0xa9400180250002 0xec2027c0f5009e 0xc0cd86dd08ae) (w 0x145a64053809e 0xd340cd81170372 0x13c1f68053092a 0x12c01284750002)) (q (w 0x14e0ce86c8809f 0x67404c805d0db9 0x13c00180490902 0x10640bc84a880c3) (w 0xd3401284950002 0x14e029864e80d3 0x862035cb830c89 0x201c029806b05d2))) (q (q (w 0x6b43f5823d0c16 0x190426980b1022e 0x11d4000800300d2 0x1841a68025009e) (w 0x13e025804f032a 0x5c027805d0d29 0x5e40a440538006 0x1d4401284950dd2)) (q (w 0x1d5425584d303be 0x14e00b804f00a6 0x14c367819d0155 0x2a9a029c04f002e) (w 0x42208ab70226 0x1b3a030c03f004a 0x13c00b804b0336 0xc162804b80a6))))) (q (q (q (q (w 0x12422b802a809f 0x154027803d0162 0x1b2a01ec04b0006 0xc0c280db0012) (w 0x22fa004c025092a 0x1a2c34b81b3059e 0x2434482b90122 0x125405884d30c82)) (q (w 0x402a80ef007a 0x9423a84810006 0x1b72004c04f0096 0x1b6201ec003053e) (w 0xb436e404f87fe 0x15405884570092 0x3bc023824880a7 0x11e00b80090096))) (q (q (w 0x1a6001804b0059 0x11d42fa885f00c1 0x13c0cf8053004a 0x12c02a80b109a6) (w 0x240cd80170006 0x1459240538f9a 0x1402985f2800b 0x4012847500d2)) (q (w 0x1602380090336 0xc025805504a5 0x140558017000a 0xb43674009802e) (w 0x240cf819b0caa 0x5c001804b000a 0x2624c80b0800b 0x1bd401f880900bd)))) (q (q (q (w 0x140ee8785005b 0x44419340478006 0x942208ab708a2 0x175c01f800107d2) (w 0x1e1459580470b72 0x1bd4253800303ba 0x7bc0314047800a 0x6cc45684950002)) (q (w 0xa7c11980250dea 0x38a025c0050006 0x1efc1478071062a 0x37429585410082) (w 0x12c146807d01da 0x25400088ad0dea 0xc14f823301ea 0x12e0028013000a))) (q (q (w 0x3d402580370f15 0x26201bc0050006 0xdc330810f008e 0x11e0028013000a) (w 0x19c3c5805d0571 0x140018037008e 0xa32023c057006f 0x194000819901da)) (q (w 0xa7c0f180050932 0x2132025c003006e 0x84420c805b02f2 0x9400084950096) (w 0xc01b829f03c6 0x1a8c23180088097 0x14e14f81e30332 0x1c8424889f704d1))))))))) (q (q (q (q (q (q (q (w 0x2401f84630702 0x84402d805301ca 0x12c024819900ee 0xa7c24c81e3008e) (w 0x140018001006e 0x242cc87528013 0x41a01bc005002e 0x1d4c01b86550006)) (q (w 0xde00b8009000a 0x137c40485870845 0x5dc3a786050c1a 0x1c4c3748a5907ce) (w 0x77c01b869501ca 0x1943188001094e 0x78c1d280250a2e 0xc0028753053e))) (q (q (w 0x16c201bc009002e 0x126401b875504ae 0x5c00280090ea6 0x2d1401240058006) (w 0xe441464009800a 0x8cc00481bf018a 0x142538003053e 0x104018814a8013)) (q (w 0x6e453840178006 0xe442df8799002e 0x13420684a70006 0xcfc1f68b4d035a) (w 0x2c942f98809092a 0x11d4000800505c2 0xa3200bc0250012 0x1aec02740378006)))) (q (q (q (w 0x1f5c00b803704de 0x2c945a685f5035a 0x11d4170840f07da 0x1254000829d0012) (w 0x26002833f004a 0x2c0148475081d 0x125414e80050002 0x260048017804a)) (q (w 0x24330831b002d 0x10940fc8a0c8053 0x1401284950002 0xa41818232806f) (w 0x60c0c382308053 0x11a414985ad0c2e 0x2cac1f4811d09d6 0x5c24a84a70f0a))) (q (q (w 0xdc171863d0e12 0xa4039833f0002 0x243308005004a 0xa40dc86f4808f) (w 0x13fc0fd802e8093 0xab402282830b06 0x1464454836104ba 0x1db4308860b0b5a)) (q (w 0x112c02482f9095a 0xa40398037008e 0x1c2431e866105c6 0x9424a80010006) (w 0x2400b8005067e 0xa1414189c08053 0x3ac132851f0afa 0x103c31088cb018e))))) (q (q (q (q (w 0xfb40268425082a 0x17d43dd89e70fae 0xcfc2fe85b30306 0x2c942f98809092a) (w 0x11d4000801705c2 0x5c0cf8005004a 0xbc0dc864a805f 0x5c00083ed169a)) (q (w 0x125419f847505c2 0xa40cf8005004a 0x1da2004c009002e 0x120401286f50366) (w 0x2414f81e301fa 0x1e5400080170006 0x1437a81b31186 0xa7c0f180650902))) (q (q (w 0xa601280090006 0xa1c20c822f0ba9 0x1401284950052 0xa7c0f180fd0902) (w 0x400b80030012 0x2414f81e30332 0xe2004c003002e 0x16b431e87091196)) (q (w 0x26940b287851342 0x8cc1d280050c2e 0xc01286f5053e 0x5e004878b0cc2) (w 0x1400b8b67090d 0x1e1200bc661053a 0x1bd425081650c6a 0x24012878b0cc2)))) (q (q (q (w 0xfa421a85348053 0x186c2c2803f0002 0xe9445683bf0052 0xfa437a81770942) (w 0x943c581650f0a 0x1c2400b885f0cc2 0x2400a863d0002 0xa7c1198005053a)) (q (w 0x1c3c29d40178006 0x1344250852b0f0a 0x1e2c01283b10dea 0x2400a88ad0cc2) (w 0x5c03e8005053a 0x5e001829f0466 0x43c3c5885b0131 0x1414e8009002a))) (q (q (w 0x1ff45cf4017802e 0x13340048005004a 0xfc00b8003051a 0x5c14f81e30332) (w 0xa7400480150006 0xb429d4029800a 0x5407e86f50a56 0x4002829d0012)) (q (w 0xa7c0f1802900fa 0xa1a00ac003002e 0x78c00a805706b2 0xc00b8065053e) (w 0x5e040884a802b 0xe2014c19b0029 0x1a2c00689a1134a 0x17cc40481850d1a)))))) (q (q (q (q (q (w 0xf9424285fd0b66 0x11d4000800505c2 0x940148505002a 0x6e00d8662805b) (w 0xb600a8009005a 0xe2017c0170d89 0x26842fe85b3001a 0xa341c8802f134a)) (q (w 0xc016844b0902 0xf9424285f31012 0x11d4000800505c2 0x18a43638025002a) (w 0xc1468391002e 0x112c00a8481000a 0x1fa4331402f805a 0xb60168009005e))) (q (q (w 0x14141d089a11499 0xcf448581830052 0x17cc404814100fa 0x1eec4f382a710be) (w 0xb41a081870bea 0xf9424285fd0b66 0x11d4000800505c2 0xf2017c025002a)) (q (w 0xe601780378012 0x116001854f022d 0x1eec4f382a70175 0x17f42d98341030e) (w 0x26944d085f513ea 0xf9424285f31012 0x11d4000800505c2 0x251a023c025002a)))) (q (q (q (w 0xe402280470122 0xf9424285f31182 0x11d4000800505c2 0x6c0168025002a) (w 0x4b2016c0150012 0xbc0018037030a 0x2204331402d805a 0x24001802f005a)) (q (w 0x141c88158805b 0x15422580150902 0x25c016402f8006 0xbc42d8025000a) (w 0x1e7c0c18230805f 0x37c03981871216 0x2024006802f0682 0x16cc2fa87bb0be6))) (q (q (w 0xb841f284850bfa 0x5423a8001000a 0x1f34008802d004a 0xb841f284850be6) (w 0x5423a8001000a 0x153c363400d804a 0x254006870b03d6 0x12142fa87bb005a)) (q (w 0xa74000800307ca 0xb8401284750012 0x15e2006c005002a 0x34004800300ea) (w 0x64014803c8023 0x1414e8009001a 0x134435d818e805b 0x13c01684630022))))) (q (q (q (q (w 0x3400c80030052 0x54002829d0012 0x198c02b878a8013 0x1d4c55d8650801b) (w 0x4625380090006 0x13d40a1830f0651 0x154074808301a2 0x2ca00ac1430006)) (q (w 0xc406880a1032e 0x296403f40298082 0x414f823303ee 0x243aa8003004a) (w 0x11140fa8602805b 0x269453f893708ce 0x17f440485b3006a 0x1c4c17582ab0be6))) (q (q (w 0x104021803100b2 0xb424083910b7e 0x18c43aa83490dd2 0x11ec00480050002) (w 0x3a41468025007e 0x20c014402d8006 0xc02a80e9005a 0x2b64267864a8053)) (q (w 0x8cc24a800101fa 0xa1c3308003053e 0x1b842eb402d804a 0x19144ff864f101e) (w 0x19841438419005a 0x125400486550002 0xfba016c005004a 0x1f5c01a89a5050a)))) (q (q (q (w 0x12142f985f51012 0x1924325839f0046 0x198c01683d3053e 0xc00280290c42) (w 0x9401f847b0002 0xd240cd80108053 0x2400b80150d9e 0x18a2008c029023e)) (q (w 0x111453f401583a2 0x14200bc02508ea 0xd44d283350686 0x17cc40486c5002e) (w 0x1417781e1090a 0xa601284750022 0x14400288cb0049 0x5c014804d084a))) (q (q (w 0xfc36289a5006a 0x78424285f31012 0xbbc23a8001002a 0xa7c0128011000a) (w 0x67400840158006 0xc0c03d4015802a 0x5600480150022 0x543aa81d10055)) (q (w 0x5600880090006 0xc00bc29f012d 0x940098211000a 0x8ca014c0150022) (w 0xae001829f0332 0x5601480150022 0x6432081430b95 0x6625380050006))))))) (q (q (q (q (q (w 0x2409d84cd0251 0x1a014c00300aa 0x82413b827f029a 0x103440788a708a2) (w 0x2e8c182852f0976 0xc2e587930002 0x11d40028441076a 0x15401f88b5004a)) (q (w 0x161c2f988090f9a 0x172c3c984850bf6 0x6423a82ef0286 0x940018005002a) (w 0x1e008819f0022 0xed4044852709d9 0x73c01f81810882 0x1f344048587134a))) (q (q (w 0x121437485f30bf6 0x54001801907ca 0xbbc01284750002 0x1c3188011000a) (w 0x1e008819f0012 0x5400380170051 0xc00280250022 0x6140ce864c800f)) (q (w 0x2437f81d10d8e 0x1a32008c0070006 0x74436380110336 0x2400386ff0006) (w 0x1540a1886a8023 0x2a043e785de802b 0x1c2c20c803f07a2 0x4438480c3002a)))) (q (q (q (w 0x400381e90dfe 0x1e0048003004a 0x45a008c4d107c5 0xa7c0f084130372) (w 0x1c012803d068e 0x14001803305de 0x25c0088640802b 0x54231819f053e)) (q (w 0x1400180250066 0xc14f86ce802b 0x560048015002f 0x12540df858f17a5) (w 0x9423a80070002 0x67400d80050046 0x1bc3684015802a 0x9423a84950122))) (q (q (w 0x61411583ed000a 0x6600180210002 0x24436882d50075 0x4402286d9007e) (w 0x9400c803d08c6 0x460018021000a 0x1a8a00cc2bb075d 0x17d43eb826f0336)) (q (w 0x1c1d782d5090a 0x614002802508ea 0x6e008800107a6 0x190416a837f011d) (w 0x293426886970942 0x6400d83b10336 0xc0c28011007e 0x4600a8005004a))))) (q (q (q (q (w 0xd240cd8009002d 0x4600480150022 0xc21983690b89 0x7411f8a3a802b) (w 0x83c05382f7003e 0x1401286a313fe 0x545b140178422 0x5600184cd08c6)) (q (w 0x161c2d981830111 0x3c0a683991012 0x1064302860d0c1e 0x6fc1378b81004e) (w 0x5400b8495068e 0x84401f844107a2 0x1c00280010026 0x9414f8233074a))) (q (q (w 0x1d82007c0110006 0x14003809116a2 0x8cc00781990cc2 0x440018025053e) (w 0x1e420d83768027 0x217c0c688251322 0xe4c30f86170fe2 0x2443b0837f144a)) (q (w 0x293425081b102ee 0xa7c11980fd000e 0x18f4000800f07ae 0x2409d8441000a) (w 0x94001801108c6 0x8cc009878b0572 0x43c0088003053e 0x3a009c03f001e)))) (q (q (q (w 0x209a00bc0110056 0x4143800d037e 0x5c0128011000e 0xa7c119800f01fa) (w 0x15c01f80010006 0x4c00a80110026 0x12540df80ae801b 0x3f40fb8025000e)) (q (w 0x78c00080050016 0x440068753053e 0x100a000c0030012 0x2aec44683b105ea) (w 0x78c08780010eaa 0x1d4c0058065053e 0x240028003001a 0x22))) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H4 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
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
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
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
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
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
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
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
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2614 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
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
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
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
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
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
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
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
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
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
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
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
  intro h28 h58 h64 h81 h91 h96 h105 h122 h123 h125
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u81 := posOk (f:=f) (i:=81) ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mpr h81)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u81 (R u65 Z22 65) 81)
  have u67 := (R u81 (R u65 Z26 65) 81)
  have u73 := (R u81 (R u65 Z31 65) 81)
  have u97 := (R u81 (R u65 Z33 65) 81)
  have u7 := Z300
  have u71 := Z301
  have u17 := (R u81 Z811 81)
  have u27 := (R u91 Z1341 91)
  have u92 := (R u28 Z1394 28)
  have u32 := (R u96 Z1606 96)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u89 := (R u121 (R u91 (R u81 Z1276 81) 91) 121)
  have u113 := (R (R (R (R u121 (R (R Z2945 u89 89) u105 105) 121) u122 122) u123 123) u125 125)
  have u82 := (R u113 (R u81 (R u65 Z847 65) 81) 113)
  have u83 := (R u113 (R u81 (R u65 Z853 65) 81) 113)
  have u85 := (R u113 (R u81 (R u65 Z856 65) 81) 113)
  have u95 := (R (R (R u91 (R (R Z1389 u83 83) u89 89) 91) u92 92) u123 123)
  have u75 := (R (R (R u91 (R (R Z1391 u83 83) u89 89) 91) u92 92) u123 123)
  have u31 := (R u95 Z1553 95)
  have u93 := (R u96 (R u95 (R u91 Z1580 91) 95) 96)
  have u87 := (R u96 (R u95 (R u91 Z1584 91) 95) 96)
  have u79 := (R u96 (R u95 (R u91 Z1585 91) 95) 96)
  have u127 := (R u96 (R u95 (R u91 Z1586 91) 95) 96)
  have u49 := (R u113 Z2488 113)
  have u114 := (R u121 (R u113 (R u81 Z2523 81) 113) 121)
  have u115 := (R u121 (R u113 (R u81 Z2529 81) 113) 121)
  have u117 := (R u121 (R u113 (R u81 Z2532 81) 113) 121)
  have u11 := (R u75 Z493 75)
  have good : Claims4 f s2296181 := ⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u17 17),(R (R (R Z1761 u66 66) u97 97) u114 114),(R (R Z2694 u114 114) u115 115),Z3866⟩,⟨Z478,Z2033,Z3052,Z3977⟩,⟨Z881,Z2257,Z3382,Z4089⟩,⟨(R u28 Z1291 28),Z2389,Z3692,(R Z4160 u115 115)⟩⟩,⟨⟨Z185,Z1843,Z2768,Z3895⟩,⟨(R u75 Z577 75),Z2132,(R u57 Z3118 57),Z3996⟩,⟨(R (R (R Z1018 u82 82) u83 83) u92 92),Z2276,Z3488,Z4112⟩,⟨(R (R u28 (R Z1415 u27 27) 28) u32 32),(R Z2460 u64 64),Z3724,(R (R u28 (R Z1415 u27 27) 28) u32 32)⟩⟩,⟨⟨(R (R (R u71 (R (R Z333 u67 67) u69 69) 71) u79 79) u87 87),(R u101 Z1895 101),Z2811,(R Z3937 u127 127)⟩,⟨Z677,(R Z2193 u11 11),(R (R Z3234 u31 31) u64 64),Z4015⟩,⟨Z1102,Z2342,Z3568,Z4128⟩,⟨Z1520,(R (R Z2566 u49 49) u58 58),Z3782,Z1520⟩⟩,⟨⟨Z440,(R u37 (R u7 Z1962 7) 37),Z2909,Z3957⟩,⟨Z773,Z2235,Z3318,(R Z4051 u93 93)⟩,⟨Z1198,Z2368,Z3652,Z4144⟩,⟨(R u96 (R u95 Z1642 95) 96),Z2656,Z3831,(R u96 (R u95 Z1642 95) 96)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1787,(R u37 Z2716 37),Z3875⟩,⟨(R (R Z487 u66 66) u73 73),Z2054,(R (R Z3099 u122 122) u123 123),Z3981⟩,⟨(R Z887 u17 17),Z2261,Z3388,Z4097⟩,⟨(R u28 Z1302 28),Z2404,Z3706,(R Z4164 u127 127)⟩⟩,⟨⟨Z261,Z1864,Z2772,Z3903⟩,⟨Z602,(R Z2141 u58 58),(R (R Z3179 u58 58) u64 64),(R Z4001 u93 93)⟩,⟨Z1025,(R u101 Z2304 101),Z3515,Z4116⟩,⟨(R Z1470 u31 31),Z2482,Z3757,(R Z1470 u31 31)⟩⟩,⟨⟨(R u7 Z343 7),(R u37 Z1909 37),(R (R (R (R Z2858 u87 87) u115 115) u117 117) u127 127),Z3942⟩,⟨Z698,Z2223,Z3301,Z4022⟩,⟨(R Z1126 u85 85),Z2346,Z3583,Z4132⟩,⟨(R u96 Z1540 96),(R Z2615 u49 49),Z3787,(R u96 Z1540 96)⟩⟩,⟨⟨Z446,(R u101 (R u71 Z1988 71) 101),(R u57 Z2921 57),Z3961⟩,⟨(R u96 Z796 96),Z2239,Z3324,(R Z4056 u93 93)⟩,⟨(R u96 Z1222 96),Z2372,Z3658,(R Z4148 u115 115)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z2660,Z3837,(R u37 (R u1 Z1672 1) 37)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R (R Z1817 u67 67) u97 97) u115 115),Z2755,Z3879⟩,⟨(R u91 (R u75 Z529 75) 91),(R u57 Z2067 57),(R (R Z3103 u92 92) u123 123),Z3988⟩,⟨Z971,Z2265,Z3437,Z4104⟩,⟨(R (R (R (R Z1336 u82 82) u89 89) u92 92) u122 122),Z2435,Z3712,(R (R (R (R Z1336 u82 82) u89 89) u92 92) u122 122)⟩⟩,⟨⟨Z287,Z1869,Z2795,Z3921⟩,⟨(R (R (R (R Z646 u69 69) u73 73) u79 79) u93 93),(R (R Z2164 u105 105) u122 122),(R (R Z3184 u58 58) u64 64),Z4007⟩,⟨Z1077,Z2329,Z3531,(R Z4120 u114 114)⟩,⟨Z1506,Z2486,Z3761,Z1506⟩⟩,⟨⟨(R u71 Z366 71),(R u101 Z1932 101),(R Z2881 u64 64),Z3949⟩,⟨Z704,Z2227,(R u96 Z3305 96),Z4026⟩,⟨(R u7 Z1145 7),Z2356,Z3613,Z4136⟩,⟨Z1544,Z2648,Z3806,Z1544⟩⟩,⟨⟨Z452,Z2011,(R u57 Z2928 57),Z3968⟩,⟨(R u96 Z801 96),Z2243,Z3333,(R (R Z4060 u93 93) u115 115)⟩,⟨Z1227,Z2377,Z3666,(R Z4152 u127 127)⟩,⟨Z1724,Z2664,Z3854,Z1724⟩⟩⟩,⟨⟨⟨Z161,Z1822,Z2764,Z3883⟩,⟨(R u28 Z560 28),(R u57 Z2080 57),(R u57 Z3111 57),Z3992⟩,⟨(R u28 Z978 28),Z2269,Z3458,(R Z4108 u114 114)⟩,⟨(R u28 Z1408 28),Z2440,Z3718,(R u28 Z1408 28)⟩⟩,⟨⟨(R u7 Z315 7),(R u37 Z1880 37),(R (R Z2804 u114 114) u117 117),(R Z3929 u115 115)⟩,⟨Z670,(R (R Z2168 u105 105) u122 122),(R Z3208 u125 125),(R Z4011 u114 114)⟩,⟨Z1094,Z2335,Z3548,Z4124⟩,⟨Z1510,(R (R Z2562 u49 49) u58 58),Z3775,Z1510⟩⟩,⟨⟨Z386,(R u101 Z1938 101),Z2898,Z3953⟩,⟨Z759,Z2231,(R u96 Z3309 96),Z4030⟩,⟨Z1183,Z2362,Z3635,Z4140⟩,⟨(R u96 (R u95 Z1634 95) 96),Z2652,Z3827,(R u96 (R u95 Z1634 95) 96)⟩⟩,⟨⟨Z457,Z2026,(R u57 Z3002 57),Z3973⟩,⟨Z875,Z2253,Z3351,(R (R Z4064 u93 93) u127 127)⟩,⟨(R u57 Z1245 57),Z2382,Z3675,(R Z4156 u114 114)⟩,⟨Z1729,Z2690,Z3861,Z1729⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R (R (R Z1763 u66 66) u97 97) u114 114),(R (R Z2696 u114 114) u115 115),Z3868⟩,⟨Z479,Z2034,(R u28 Z3062 28),Z3978⟩,⟨Z882,Z2258,Z3384,(R Z4091 u114 114)⟩,⟨Z1296,Z2392,Z3696,(R (R Z4161 u115 115) u127 127)⟩⟩,⟨⟨Z186,Z1844,Z2769,Z3897⟩,⟨Z585,Z2135,(R u57 Z3123 57),Z3997⟩,⟨(R (R (R Z1020 u82 82) u83 83) u92 92),(R u37 Z2281 37),Z3498,(R Z4113 u127 127)⟩,⟨(R (R u28 (R Z1419 u27 27) 28) u32 32),(R Z2461 u64 64),Z3733,(R (R u28 (R Z1419 u27 27) 28) u32 32)⟩⟩,⟨⟨Z334,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z2815,Z3939⟩,⟨Z678,(R Z2194 u11 11),(R (R Z3235 u31 31) u64 64),(R Z4016 u127 127)⟩,⟨Z1122,Z2343,Z3569,Z4129⟩,⟨(R u96 Z1537 96),(R Z2567 u58 58),Z3783,(R u96 Z1537 96)⟩⟩,⟨⟨Z441,(R u37 (R u7 Z1971 7) 37),Z2910,Z3958⟩,⟨Z776,Z2236,Z3319,(R Z4053 u93 93)⟩,⟨(R Z1203 u32 32),Z2369,Z3653,Z4145⟩,⟨(R u96 Z1647 96),Z2657,Z3832,(R u96 Z1647 96)⟩⟩⟩,⟨⟨⟨Z61,Z1788,(R Z2722 u49 49),Z3876⟩,⟨(R (R Z488 u66 66) u73 73),Z2055,(R (R (R Z3100 u92 92) u122 122) u123 123),(R Z3983 u93 93)⟩,⟨Z924,Z2262,Z3390,Z4099⟩,⟨Z1305,Z2409,Z3707,Z4165⟩⟩,⟨⟨Z264,Z1865,Z2776,(R Z3907 u93 93)⟩,⟨Z605,(R Z2142 u58 58),(R (R Z3180 u58 58) u64 64),Z4003⟩,⟨Z1032,(R u101 Z2311 101),Z3519,Z4117⟩,⟨(R Z1471 u31 31),Z2483,Z3758,(R Z1471 u31 31)⟩⟩,⟨⟨(R u7 Z344 7),(R u37 Z1910 37),Z2859,(R Z3944 u93 93)⟩,⟨Z699,Z2224,Z3302,Z4023⟩,⟨(R Z1128 u82 82),Z2347,Z3585,Z4133⟩,⟨(R u96 Z1541 96),(R Z2616 u49 49),Z3789,(R u96 Z1541 96)⟩⟩,⟨⟨Z447,(R u101 (R u71 Z1997 71) 101),(R u57 Z2922 57),Z3962⟩,⟨Z797,Z2240,Z3327,(R Z4057 u93 93)⟩,⟨(R u96 Z1223 96),Z2374,Z3661,Z4149⟩,⟨(R u37 (R u1 Z1677 1) 37),Z2661,Z3839,(R u37 (R u1 Z1677 1) 37)⟩⟩⟩,⟨⟨⟨Z141,Z1818,Z2757,Z3880⟩,⟨(R (R u75 (R (R Z541 u67 67) u73 73) 75) u79 79),(R u57 Z2070 57),(R (R Z3104 u92 92) u122 122),Z3989⟩,⟨(R u28 Z972 28),Z2266,Z3439,Z4105⟩,⟨(R (R (R Z1337 u89 89) u92 92) u122 122),Z2436,Z3713,(R (R (R Z1337 u89 89) u92 92) u122 122)⟩⟩,⟨⟨(R (R Z295 u66 66) u69 69),Z1870,Z2799,Z3923⟩,⟨(R (R (R (R Z651 u69 69) u73 73) u79 79) u93 93),(R Z2165 u105 105),(R (R Z3205 u122 122) u125 125),Z4008⟩,⟨Z1083,Z2330,Z3534,(R Z4121 u114 114)⟩,⟨Z1507,Z2487,Z3762,Z1507⟩⟩,⟨⟨(R u71 Z367 71),(R u101 Z1933 101),(R Z2884 u64 64),Z3950⟩,⟨(R u7 Z714 7),Z2228,(R u96 Z3306 96),Z4027⟩,⟨(R u7 Z1148 7),Z2358,Z3620,Z4137⟩,⟨Z1545,Z2649,Z3816,Z1545⟩⟩,⟨⟨Z453,Z2022,(R (R u57 (R Z2929 u49 49) 57) u58 58),Z3970⟩,⟨Z802,Z2250,Z3337,(R Z4061 u93 93)⟩,⟨(R u96 Z1228 96),Z2378,Z3668,(R (R Z4153 u114 114) u115 115)⟩,⟨Z1726,Z2665,Z3858,Z1726⟩⟩⟩,⟨⟨⟨Z162,Z1830,Z2765,Z3884⟩,⟨(R Z568 u11 11),Z2086,(R u57 Z3112 57),(R Z3993 u114 114)⟩,⟨(R u28 Z981 28),Z2271,Z3469,(R Z4109 u115 115)⟩,⟨(R u28 Z1409 28),Z2450,Z3719,(R u28 Z1409 28)⟩⟩,⟨⟨(R u7 Z316 7),(R u37 (R Z1888 u5 5) 37),Z2806,Z3931⟩,⟨Z671,Z2170,(R (R Z3209 u122 122) u125 125),(R Z4012 u115 115)⟩,⟨Z1095,Z2339,Z3563,Z4125⟩,⟨Z1517,(R (R Z2563 u49 49) u58 58),Z3776,Z1517⟩⟩,⟨⟨(R u1 Z392 1),(R u101 Z1939 101),Z2899,(R Z3954 u114 114)⟩,⟨Z762,Z2232,(R u96 Z3310 96),Z4031⟩,⟨Z1186,Z2365,Z3644,(R Z4141 u114 114)⟩,⟨(R u96 (R u95 Z1635 95) 96),Z2653,Z3828,(R u96 (R u95 Z1635 95) 96)⟩⟩,⟨⟨Z458,Z2028,(R u57 Z3010 57),(R Z3974 u114 114)⟩,⟨Z877,Z2254,Z3352,Z4079⟩,⟨(R u57 Z1254 57),Z2383,Z3689,(R (R Z4157 u114 114) u127 127)⟩,⟨Z1732,Z2691,Z3862,Z1732⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z1765,(R (R Z2697 u114 114) u115 115),Z3873⟩,⟨Z482,Z2035,(R (R Z3073 u58 58) u64 64),(R Z3979 u127 127)⟩,⟨Z883,Z2259,Z3385,(R Z4093 u115 115)⟩,⟨(R u28 Z1299 28),Z2394,Z3701,Z4162⟩⟩,⟨⟨Z187,Z1845,Z2770,Z3899⟩,⟨(R Z598 u92 92),(R Z2138 u58 58),(R u57 Z3124 57),(R Z3998 u127 127)⟩,⟨(R (R Z1021 u83 83) u92 92),(R u37 Z2294 37),Z3500,Z4114⟩,⟨(R Z1468 u31 31),Z2473,Z3752,(R Z1468 u31 31)⟩⟩,⟨⟨(R u7 Z338 7),Z1905,Z2817,Z3940⟩,⟨Z689,(R Z2195 u11 11),(R (R Z3236 u31 31) u64 64),(R Z4018 u93 93)⟩,⟨(R (R Z1123 u82 82) u85 85),Z2344,Z3570,(R Z4130 u127 127)⟩,⟨(R u96 Z1538 96),Z2613,Z3784,(R u96 Z1538 96)⟩⟩,⟨⟨Z443,(R u37 (R u7 Z1973 7) 37),Z2911,(R Z3959 u127 127)⟩,⟨(R Z779 u32 32),Z2237,Z3321,(R Z4054 u93 93)⟩,⟨(R u96 Z1219 96),Z2370,Z3654,(R Z4146 u127 127)⟩,⟨(R u96 (R Z1658 u92 92) 96),Z2658,Z3833,(R u96 (R Z1658 u92 92) 96)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z1791,Z2753,Z3877⟩,⟨(R (R Z490 u66 66) u73 73),Z2056,(R (R (R Z3101 u92 92) u122 122) u123 123),Z3985⟩,⟨(R (R Z938 u17 17) u27 27),Z2263,Z3410,(R Z4101 u127 127)⟩,⟨(R Z1313 u58 58),(R (R Z2432 u79 79) u127 127),Z3708,(R Z4166 u127 127)⟩⟩,⟨⟨Z267,Z1866,Z2793,Z3915⟩,⟨Z609,(R Z2143 u58 58),(R (R Z3181 u58 58) u64 64),Z4005⟩,⟨(R (R Z1046 u5 5) u17 17),(R u101 Z2317 101),Z3524,Z4118⟩,⟨Z1500,Z2484,Z3759,Z1500⟩⟩,⟨⟨(R u71 Z361 71),(R u37 Z1913 37),Z2862,Z3946⟩,⟨Z701,Z2225,(R u96 Z3303 96),Z4024⟩,⟨(R u7 Z1135 7),Z2348,Z3589,(R Z4134 u114 114)⟩,⟨(R u96 Z1542 96),(R Z2618 u49 49),Z3791,(R u96 Z1542 96)⟩⟩,⟨⟨Z450,(R u101 (R u71 Z1999 71) 101),(R u57 Z2924 57),(R Z3964 u93 93)⟩,⟨(R u96 Z798 96),Z2241,Z3328,(R Z4058 u93 93)⟩,⟨(R u96 Z1225 96),Z2375,Z3663,Z4150⟩,⟨Z1712,Z2662,Z3840,Z1712⟩⟩⟩,⟨⟨⟨Z156,Z1819,Z2758,Z3881⟩,⟨Z546,(R u57 Z2074 57),(R u57 Z3106 57),Z3990⟩,⟨Z973,Z2267,Z3446,Z4106⟩,⟨(R (R (R (R Z1338 u82 82) u89 89) u92 92) u122 122),Z2437,Z3715,(R (R (R (R Z1338 u82 82) u89 89) u92 92) u122 122)⟩⟩,⟨⟨(R u7 Z304 7),(R u37 Z1873 37),(R (R Z2800 u114 114) u117 117),Z3925⟩,⟨Z652,(R (R Z2166 u105 105) u122 122),(R (R Z3206 u122 122) u125 125),Z4009⟩,⟨Z1087,Z2332,Z3543,(R Z4122 u115 115)⟩,⟨Z1508,Z2557,Z3763,Z1508⟩⟩,⟨⟨(R u71 Z369 71),(R u101 Z1936 101),(R Z2885 u64 64),Z3951⟩,⟨(R u7 Z720 7),Z2229,Z3307,(R Z4028 u114 114)⟩,⟨(R Z1151 u31 31),Z2359,Z3632,Z4138⟩,⟨Z1546,Z2650,Z3823,Z1546⟩⟩,⟨⟨Z454,Z2023,(R u57 Z3000 57),Z3971⟩,⟨(R u96 Z803 96),Z2251,Z3338,(R Z4062 u93 93)⟩,⟨(R Z1231 u87 87),Z2380,Z3670,(R Z4154 u114 114)⟩,⟨Z1727,Z2666,Z3859,Z1727⟩⟩⟩,⟨⟨⟨Z164,Z1839,Z2766,Z3885⟩,⟨(R u75 Z573 75),Z2117,(R u57 Z3116 57),(R Z3994 u115 115)⟩,⟨Z993,Z2273,Z3472,Z4110⟩,⟨(R u28 Z1410 28),(R Z2456 u64 64),Z3721,(R u28 Z1410 28)⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R u101 Z1889 101),Z2807,Z3933⟩,⟨Z673,Z2175,(R Z3232 u64 64),Z4013⟩,⟨Z1098,Z2340,Z3564,Z4126⟩,⟨Z1518,(R Z2564 u49 49),Z3778,Z1518⟩⟩,⟨⟨(R u1 Z396 1),(R u101 Z1940 101),Z2906,(R Z3955 u115 115)⟩,⟨Z765,Z2233,(R Z3311 u127 127),Z4032⟩,⟨Z1194,Z2366,Z3645,(R Z4142 u115 115)⟩,⟨(R u96 (R u95 Z1636 95) 96),Z2654,Z3829,(R u96 (R u95 Z1636 95) 96)⟩⟩,⟨⟨Z459,Z2029,(R u57 Z3011 57),(R Z3975 u115 115)⟩,⟨Z879,Z2255,Z3353,Z4082⟩,⟨Z1288,Z2385,Z3690,(R Z4158 u115 115)⟩,⟨Z1734,Z2692,Z3863,Z1734⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z1773,(R u37 Z2703 37),Z3874⟩,⟨Z485,Z2051,Z3095,Z3980⟩,⟨Z884,Z2260,Z3386,Z4095⟩,⟨(R u28 Z1300 28),Z2401,Z3703,Z4163⟩⟩,⟨⟨(R (R Z189 u66 66) u67 67),Z1857,Z2771,Z3901⟩,⟨Z599,(R Z2140 u58 58),Z3158,Z3999⟩,⟨(R (R Z1022 u82 82) u92 92),Z2299,Z3501,Z4115⟩,⟨(R Z1469 u31 31),Z2475,Z3756,(R Z1469 u31 31)⟩⟩,⟨⟨(R u7 Z341 7),(R u37 Z1906 37),Z2824,Z3941⟩,⟨Z696,(R (R Z2217 u105 105) u123 123),(R Z3237 u31 31),Z4020⟩,⟨(R (R Z1124 u82 82) u85 85),Z2345,Z3581,(R Z4131 u127 127)⟩,⟨(R u96 Z1539 96),Z2614,Z3786,(R u96 Z1539 96)⟩⟩,⟨⟨Z444,(R u37 (R u7 Z1974 7) 37),(R u57 Z2919 57),Z3960⟩,⟨(R Z783 u32 32),Z2238,Z3322,(R Z4055 u93 93)⟩,⟨Z1221,Z2371,Z3656,(R Z4147 u114 114)⟩,⟨(R u37 (R u1 Z1666 1) 37),Z2659,Z3835,(R u37 (R u1 Z1666 1) 37)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R (R Z1814 u67 67) u97 97) u115 115),Z2754,Z3878⟩,⟨(R (R Z491 u66 66) u73 73),Z2057,(R (R (R Z3102 u92 92) u122 122) u123 123),Z3987⟩,⟨Z970,Z2264,Z3436,Z4103⟩,⟨(R (R (R Z1335 u82 82) u89 89) u92 92),(R (R Z2434 u79 79) u127 127),Z3710,(R Z4167 u127 127)⟩⟩,⟨⟨(R Z270 u5 5),Z1868,Z2794,Z3918⟩,⟨(R Z625 u5 5),Z2156,(R Z3183 u58 58),Z4006⟩,⟨Z1076,(R (R Z2325 u105 105) u125 125),Z3525,Z4119⟩,⟨Z1505,Z2485,Z3760,Z1505⟩⟩,⟨⟨(R u71 Z365 71),Z1931,(R Z2880 u64 64),Z3948⟩,⟨Z702,Z2226,Z3304,Z4025⟩,⟨(R u7 Z1139 7),Z2349,Z3591,(R Z4135 u115 115)⟩,⟨Z1543,Z2647,Z3801,Z1543⟩⟩,⟨⟨Z451,(R u101 (R u71 Z2000 71) 101),(R u57 Z2925 57),Z3966⟩,⟨(R u96 Z800 96),Z2242,Z3331,(R (R Z4059 u93 93) u114 114)⟩,⟨(R u96 Z1226 96),Z2376,Z3665,Z4151⟩,⟨Z1723,Z2663,Z3841,Z1723⟩⟩⟩,⟨⟨⟨Z159,Z1820,Z2760,Z3882⟩,⟨(R u28 Z558 28),(R u57 Z2076 57),(R u57 Z3110 57),Z3991⟩,⟨(R u28 Z975 28),Z2268,Z3456,Z4107⟩,⟨(R (R (R Z1339 u82 82) u89 89) u122 122),Z2439,Z3716,(R (R (R Z1339 u82 82) u89 89) u122 122)⟩⟩,⟨⟨(R u7 Z306 7),(R u37 Z1879 37),(R (R Z2802 u114 114) u117 117),(R Z3927 u114 114)⟩,⟨Z664,(R (R Z2167 u105 105) u122 122),(R (R Z3207 u122 122) u125 125),Z4010⟩,⟨Z1089,Z2333,Z3545,(R Z4123 u115 115)⟩,⟨Z1509,Z2560,Z3764,Z1509⟩⟩,⟨⟨(R u71 Z370 71),(R u101 Z1937 101),Z2896,Z3952⟩,⟨Z758,Z2230,(R u96 Z3308 96),(R Z4029 u115 115)⟩,⟨Z1182,Z2361,Z3633,(R Z4139 u127 127)⟩,⟨(R Z1551 u93 93),Z2651,Z3826,(R Z1551 u93 93)⟩⟩,⟨⟨Z456,Z2025,(R u57 Z3001 57),Z3972⟩,⟨(R u96 Z804 96),Z2252,Z3339,(R Z4063 u93 93)⟩,⟨(R u57 Z1242 57),Z2381,Z3674,(R Z4155 u114 114)⟩,⟨Z1728,Z2667,Z3860,Z1728⟩⟩⟩,⟨⟨⟨Z184,Z1842,Z2767,Z3886⟩,⟨(R u75 Z576 75),Z2126,(R u57 Z3117 57),Z3995⟩,⟨(R (R (R Z1017 u82 82) u83 83) u92 92),Z2274,Z3475,Z4111⟩,⟨(R u28 Z1414 28),(R Z2458 u64 64),Z3722,(R u28 Z1414 28)⟩⟩,⟨⟨(R u71 Z322 71),(R u101 Z1891 101),Z2808,Z3935⟩,⟨Z675,Z2191,(R (R Z3233 u31 31) u64 64),Z4014⟩,⟨Z1101,Z2341,Z3566,Z4127⟩,⟨Z1519,(R (R Z2565 u49 49) u58 58),Z3780,Z1519⟩⟩,⟨⟨(R Z410 u11 11),(R u101 Z1941 101),Z2908,Z3956⟩,⟨Z771,Z2234,Z3317,(R Z4033 u127 127)⟩,⟨Z1195,Z2367,Z3651,Z4143⟩,⟨(R u96 (R u95 Z1641 95) 96),Z2655,Z3830,(R u96 (R u95 Z1641 95) 96)⟩⟩,⟨⟨Z460,Z2031,(R u57 Z3013 57),Z3976⟩,⟨Z880,Z2256,Z3380,Z4085⟩,⟨(R u28 Z1290 28),Z2388,Z3691,(R Z4159 u115 115)⟩,⟨Z1749,Z2693,Z3864,Z1749⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
