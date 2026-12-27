import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1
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
private def s2457853 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 117658213859356) (lf 155653) (lf 155653)) (lf 10846928735012546469922) (lf 1630279) (lf 139104127639725)) (node (node (lf 14026940553) (lf 126456722931776) (lf 14026940553) (lf 14026940553)) (lf 130304812884109) (lf 51132995510293) (lf 69826438225983)) (node (lf 10330573015638421438472) (lf 11437512784544503578646) (lf 68725987057749) (lf 3375401)) (node (lf 18143888220177) (lf 106115557138589) (lf 59930162274341) (lf 3277151))) (node (node (node (lf 10000375941) (lf 98967589650476) (lf 10000375941) (lf 10000375941)) (lf 57727112224777) (lf 128107132035271) (lf 131407344877742)) (node (node (lf 29138736029701) (lf 1736788) (lf 29138736029701) (lf 29138736029701)) (lf 12819243183) (lf 103367511405016791359471638) (lf 3195139)) (node (lf 50031738724379) (lf 106115288703129) (lf 123709890928797) (lf 3473717)) (node (lf 123708011454621) (lf 106115691405495) (lf 108203214755541699262988326) (lf 3539303))) (node (node (node (lf 92919001325701) (lf 117659824472116) (lf 92919001325701) (lf 92919001325701)) (lf 128105521225897) (lf 1925339) (lf 1876149)) (node (node (lf 99516339626117) (lf 138553766936676) (lf 99516339626117) (lf 99516339626117)) (lf 106114751783081) (lf 53332287332425) (lf 3211529)) (node (lf 85837127663781805736230924) (lf 855787295844155546) (lf 140202833862815) (lf 3408193)) (node (lf 55528088969251) (lf 7084410014100092207262) (lf 7047258153) (lf 3506553))) (node (node (node (lf 148437157003280) (lf 139650191573046) (lf 148437157003280) (lf 148437157003280)) (lf 129205167038635) (lf 123709085556937) (lf 8523833435)) (node (lf 118207768879251) (lf 11363464594523139899412) (lf 123709622395033) (lf 3408153)) (node (lf 4228112407) (lf 35738221912093) (lf 1013431976714764496) (lf 3375445)) (node (lf 95119098552453) (lf 869299194305052832) (lf 16040960235) (lf 102264782405656)))) (node (node (node (node (lf 1335429) (lf 139648446742556) (lf 1335429) (lf 1335429)) (lf 127004935774371) (lf 127008023060679) (lf 139104127393965)) (node (node (lf 7674638256168252833928) (lf 116561655005256) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 8707709974640019669132) (lf 12544200348022960848916) (lf 17114710206)) (node (lf 119307817394327) (lf 855785096552431766) (lf 68725718556749) (lf 3162411)) (node (lf 87046201075363972919787536) (lf 139101174472861) (lf 13134568224772871192612) (lf 3514795))) (node (node (node (lf 13221798021) (lf 109962706092076) (lf 13221798021) (lf 13221798021)) (lf 10920940892388331913224) (lf 8560262142083443769540) (lf 974899)) (node (node (lf 46732801187861) (lf 125358687682646) (lf 46732801187861) (lf 46732801187861)) (lf 16040452267) (lf 122060287959190) (lf 3285391)) (node (lf 102815008792731) (lf 864792845361676440) (lf 139103053652125) (lf 3408183)) (node (lf 123708011454609) (lf 106115691372719) (lf 130857454854310) (lf 3285391))) (node (node (node (lf 110512261243017) (lf 1474612) (lf 110512261243017) (lf 110512261243017)) (lf 8560118009301034123400) (lf 7315628109) (lf 974951)) (node (node (lf 1237015) (lf 2064508) (lf 1237015) (lf 1237015)) (lf 106114751733905) (lf 48933972287513) (lf 3211535)) (node (lf 86322065875085) (lf 35738222026805) (lf 1008928926708973726) (lf 3342661)) (node (lf 55528357437477) (lf 35738356162593) (lf 128108608659625) (lf 3391869))) (node (node (node (lf 11678236816) (lf 117660227125306) (lf 11678236816) (lf 11678236816)) (lf 1053944579064422562) (lf 114912656949392) (lf 2072701)) (node (lf 100615985488019) (lf 11363464594523139899412) (lf 6376087579) (lf 3244315)) (node (lf 10805829783) (lf 68723570810925) (lf 1013430876934635680) (lf 3490133)) (node (lf 125905424130181) (lf 55531042054213) (lf 1941613) (lf 117657945423896)))) (node (node (node (node (lf 872488965) (lf 102265856147496) (lf 872488965) (lf 872488965)) (lf 127005875298467) (lf 1646665) (lf 1135037413527748780)) (node (node (lf 10403111059) (lf 126457259802696) (lf 10403111059) (lf 10403111059)) (lf 4228259887) (lf 990910679573102740) (lf 1040481)) (node (lf 7969714099905612644488) (lf 855785096552431766) (lf 105181121531399715726983244) (lf 3375405)) (node (lf 106113677910169) (lf 7084401006900703232156) (lf 57731273482311) (lf 3424613))) (node (node (node (lf 40133315338245) (lf 126455380754476) (lf 40133315338245) (lf 40133315338245)) (lf 128104447402149) (lf 8560262142083443769480) (lf 811091)) (node (node (lf 117108257235091) (lf 139652339056726) (lf 117108257235091) (lf 117108257235091)) (lf 8781505959783715651750) (lf 1777753) (lf 3416479)) (node (lf 981871590655615122) (lf 67623924883483) (lf 9298167940976408625308) (lf 3359035)) (node (lf 2886000675) (lf 140200686117023) (lf 1908841) (lf 3391859))) (node (node (node (lf 24740957888517) (lf 105565330604086) (lf 24740957888517) (lf 24740957888517)) (lf 32438613270563) (lf 14027432077) (lf 7986798679)) (node (lf 47832447000599) (lf 3557187619) (lf 103971162662587912732344344) (lf 3326223)) (node (lf 6936696433977169445004) (lf 33539064504349) (lf 106389051217826615441096736) (lf 3342663)) (node (lf 55528894341157) (lf 106115691421873) (lf 128108541542568) (lf 3359103))) (node (node (node (lf 3288473609) (lf 1523770) (lf 3288473609) (lf 3288473609)) (lf 90671650296583557193433100) (lf 5704933395) (lf 8389501021)) (node (lf 963870386017198226) (lf 12148056213) (lf 14832853147) (lf 3473693)) (node (lf 12819095707) (lf 106115557187757) (lf 7181492323) (lf 3424599)) (node (lf 8412526040113556504708) (lf 11953940561512800755716) (lf 68726792429645) (lf 138548666662936)))) (node (node (node (node (lf 2483200005) (lf 123156577386536) (lf 2483200005) (lf 2483200005)) (lf 1384489) (lf 57729259970569) (lf 140203773485287)) (node (node (lf 46730922074131) (lf 117661971955796) (lf 46730922074131) (lf 46730922074131)) (lf 7449468967) (lf 52232775720983) (lf 794689)) (node (lf 7969822190145161560200) (lf 106115288719529) (lf 123709890977949) (lf 3309873)) (node (lf 106113677893785) (lf 34638576148527) (lf 61029808365607) (lf 3359079))) (node (node (node (lf 40134926082057) (lf 100067638165556) (lf 40134926082057) (lf 40134926082057)) (lf 128105521160359) (lf 876635) (lf 2072805)) (node (node (lf 117108525703317) (lf 138553498501216) (lf 117108525703317) (lf 117108525703317)) (lf 26941055115281) (lf 48934106603545) (lf 3514795)) (node (lf 51131384569883) (lf 105015911211163) (lf 123710025195735) (lf 3211583)) (node (lf 93469629776035) (lf 140200551866543) (lf 7047274569) (lf 3375481))) (node (node (node (lf 918820095555379332) (lf 123157516910646) (lf 918820095555379332) (lf 918820095555379332)) (lf 10994736881380318601250) (lf 15906611405) (lf 860249)) (node (lf 10256777031044749778962) (lf 3691405331) (lf 119311441666201) (lf 3227927)) (node (lf 8117414157133615890572) (lf 68723570860061) (lf 123710025179345) (lf 3244363)) (node (lf 99517145063587) (lf 106115557105825) (lf 7315742763) (lf 85772107743256))) (node (node (node (lf 9731940489) (lf 116561118134336) (lf 9731940489) (lf 9731940489)) (lf 97318390292621) (lf 48933972369429) (lf 139104127525053)) (node (lf 13745439023113) (lf 34638307581975) (lf 53332555817045) (lf 3178789)) (node (lf 14966841503) (lf 103916399599773) (lf 57731139264581) (lf 3178841)) (node (lf 56628540153895) (lf 117111478853765) (lf 13429788191944845590604) (lf 102265050841116))))) (node (node (node (node (node (lf 286725) (lf 123155772080156) (lf 286725) (lf 286725)) (lf 10847144907794660253730) (lf 56630687899719) (lf 139104127590605)) (node (node (lf 11879587985) (lf 1572928) (lf 11879587985) (lf 11879587985)) (lf 6936768500368374268044) (lf 12544200349672429731908) (lf 115457101795695841518534718)) (node (lf 88520954929301) (lf 11437512780695877238806) (lf 53332555767837) (lf 3408169)) (node (lf 35736342732825) (lf 139101174472885) (lf 13134568226422340206660) (lf 3293535))) (node (node (node (lf 11074117765) (lf 100067101294636) (lf 11074117765) (lf 11074117765)) (lf 10920940892388331929636) (lf 128107132035269) (lf 139654017663150)) (node (node (lf 46730922074117) (lf 138552693194836) (lf 46730922074117) (lf 46730922074117)) (lf 16040468655) (lf 103367511432038939215052822) (lf 3219847)) (node (lf 10404224882845128286226) (lf 101716973658265) (lf 139103322218701) (lf 3506485)) (node (lf 106113677861009) (lf 106115691405487) (lf 108203214782563847118569510) (lf 3178861))) (node (node (node (lf 92919001391241) (lf 123157382692916) (lf 92919001391241) (lf 92919001391241)) (lf 6789194545579406164104) (lf 15705260236) (lf 1745077)) (node (node (lf 117110136348821) (lf 139653278580836) (lf 117110136348821) (lf 117110136348821)) (lf 106114751766697) (lf 6510288981) (lf 3227913)) (node (lf 88521223397525) (lf 103366643761306) (lf 140202699612375) (lf 3440961)) (node (lf 55528894275619) (lf 9371806279240076607646) (lf 57731139051561) (lf 3539321))) (node (node (node (lf 1302673) (lf 105565599039546) (lf 1302673) (lf 1302673)) (lf 102816082649251) (lf 123709085556881) (lf 8523833403)) (node (lf 100615985504407) (lf 1387141674136125476) (lf 1794139) (lf 3490073)) (node (lf 6375596055) (lf 68723839311917) (lf 1013431976714764448) (lf 3391829)) (node (lf 125905692598437) (lf 869299194036617376) (lf 15906726059) (lf 105563317338136)))) (node (node (node (node (lf 1335443) (lf 94569274638376) (lf 1335443) (lf 1335443)) (lf 100617059377319) (lf 14362935495) (lf 1135037413930598572)) (node (node (lf 82814444134824463330082835) (lf 117661166649416) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 8707709976289488437388) (lf 12544200349672429617172) (lf 17114579134)) (node (lf 119307817394325) (lf 104465954168998) (lf 51132995575837) (lf 3195179)) (node (lf 88521357631641) (lf 103915996946589) (lf 13134568226422339960868) (lf 3228003))) (node (node (node (lf 1122313) (lf 116559775957036) (lf 1122313) (lf 1122313)) (lf 97318121824421) (lf 7969930299079227113608) (lf 1007715)) (node (node (lf 46732801122309) (lf 126458199326806) (lf 46732801122309) (lf 46732801122309)) (lf 12819226791) (lf 118761685827734) (lf 3318163)) (node (lf 120407194837147) (lf 1531963) (lf 8265136760400524181660) (lf 3473719)) (node (lf 8265006124671624773776) (lf 106115691372703) (lf 127558852591782) (lf 3309935))) (node (node (node (lf 900812294115631236) (lf 138550545711156) (lf 900812294115631236) (lf 900812294115631236)) (lf 8560118009301034107016) (lf 14027432133) (lf 974935)) (node (node (lf 30238247673875) (lf 2080894) (lf 30238247673875) (lf 30238247673875)) (lf 797232803100295312) (lf 5973385241) (lf 3244303)) (node (lf 103914386186389) (lf 35738222026781) (lf 1144036915530088606) (lf 3211591)) (node (lf 29139809902597) (lf 4362592289) (lf 128108608430249) (lf 3416479))) (node (node (node (lf 1187857) (lf 123157785346106) (lf 1187857) (lf 1187857)) (lf 1417261) (lf 123159329734800) (lf 8389615709)) (node (lf 118209782145171) (lf 1387141674136010772) (lf 6107586587) (lf 3277083)) (node (lf 12819112095) (lf 68723570810909) (lf 6913040483) (lf 3539285)) (node (lf 99517413499013) (lf 46734143692805) (lf 68726792478821) (lf 125354526933016)))) (node (node (node (node (lf 1409359877) (lf 105564391079976) (lf 1409359877) (lf 1409359877)) (lf 127005875364007) (lf 48933166964805) (lf 1957999)) (node (node (lf 84672462880915) (lf 1638472) (lf 84672462880915) (lf 84672462880915)) (lf 7449485359) (lf 1761367) (lf 1040449)) (node (lf 7969822190145161576596) (lf 104465886920854) (lf 105181121531399715726917660) (lf 3391789)) (node (lf 123705863954585) (lf 9298010295745849426076) (lf 57731273482279) (lf 3457381))) (node (node (node (lf 22541666164741) (lf 1409068) (lf 22541666164741) (lf 22541666164741)) (lf 101716705222823) (lf 8560262142083443753096) (lf 811059)) (node (node (lf 99516339626131) (lf 125359358771296) (lf 99516339626131) (lf 99516339626131)) (lf 1450033) (lf 53332287348821) (lf 3449251)) (node (lf 981886983818403986) (lf 94905178124558541550665770) (lf 1826911) (lf 3391803)) (node (lf 11208532131) (lf 105015911309487) (lf 7047274597) (lf 3424627))) (node (node (node (lf 95118293082253) (lf 109963377180726) (lf 95118293082253) (lf 95118293082253)) (lf 58827831877675) (lf 14832738501) (lf 7986798647)) (node (lf 47832446984211) (lf 3557187603) (lf 123709622509781) (lf 3358995)) (node (lf 8117288054694580748428) (lf 68723570860085) (lf 123710025212121) (lf 3490121)) (node (lf 55528894275589) (lf 106115691421857) (lf 128108407095464) (lf 3383707))) (node (node (node (lf 5435957257) (lf 138550948364346) (lf 5435957257) (lf 5435957257)) (lf 90673421184014633310388236) (lf 12470404365078758055954) (lf 8389369917)) (node (lf 963870386419851410) (lf 846777897163456660) (lf 14967070875) (lf 3490077)) (node (lf 14966579355) (lf 106115557187741) (lf 6913024035) (lf 3473751)) (node (lf 1368103) (lf 11953940565911115702276) (lf 68726792429613) (lf 94568469331996)))) (node (node (node (node (lf 78582687194285503361908741) (lf 125355600674856) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 22542605918217) (lf 99135754527527676485877828) (lf 140203773485231)) (node (node (lf 46732801122323) (lf 123159530176596) (lf 46732801122323) (lf 46732801122323)) (lf 7449600047) (lf 52232641470487) (lf 1729451534465105984)) (node (lf 1269787) (lf 106115288719513) (lf 139103053766813) (lf 3375413)) (node (lf 123705863938201) (lf 34638576148511) (lf 56631493189671) (lf 3408231))) (node (node (node (lf 9740205143287027277828) (lf 105565196386356) (lf 9740205143287027277828) (lf 9740205143287027277828)) (lf 101716705222821) (lf 181426532859980) (lf 2072789)) (node (node (lf 99516071190661) (lf 139653010145376) (lf 99516071190661) (lf 99516071190661)) (lf 11215908654132681342992) (lf 6510288983) (lf 3547567)) (node (lf 85835946946058649289785356) (lf 855787295844155546) (lf 140202833862875) (lf 3277119)) (node (lf 1351717) (lf 140200551866527) (lf 7047274537) (lf 3408249))) (node (node (node (lf 918828891648401540) (lf 126456051843126) (lf 918828891648401540) (lf 918828891648401540)) (lf 96218878664867) (lf 14832738445) (lf 206716105719896)) (node (lf 10256777044239291965458) (lf 3959840803) (lf 123709622493385) (lf 3277079)) (node (lf 2214846487) (lf 35738221977645) (lf 123710025179297) (lf 3260747)) (node (lf 125905424130211) (lf 7121298999747529801888) (lf 7449960547) (lf 92369177608216))) (node (node (node (lf 11879456909) (lf 117660629778496) (lf 11879456909) (lf 11879456909)) (lf 130304007577771) (lf 46734814781461) (lf 139104060407996)) (node (lf 10330573015638421454868) (lf 65424633159703) (lf 68725718605909) (lf 3211559)) (node (lf 8191210140627843104918) (lf 139100906021037) (lf 59930162520133) (lf 3359067)) (node (lf 30239724199971) (lf 125908377182341) (lf 13429788191944845393964) (lf 105563585773596))))) (node (node (node (node (node (lf 141839281831940) (lf 1277980) (lf 141839281831940) (lf 141839281831940)) (lf 96218610196643) (lf 179226167279687) (lf 139104127590573)) (node (node (lf 14027071633) (lf 138551351017536) (lf 14027071633) (lf 14027071633)) (lf 8707709976289488486564) (lf 12544200349672429731860) (lf 140203773386943)) (node (lf 101715094462613) (lf 11437512784544503480342) (lf 53332555702301) (lf 3457321)) (node (lf 53328528777241) (lf 106115557073053) (lf 13134568226422340206628) (lf 3318163))) (node (node (node (lf 13221601413) (lf 102266124582956) (lf 13221601413) (lf 13221601413)) (lf 10920940888539839889416) (lf 114912455598217) (lf 974947)) (node (node (lf 46732801155093) (lf 139652204838996) (lf 46732801155093) (lf 46732801155093)) (lf 11745452199) (lf 122060287959238) (lf 3227907)) (node (lf 10404368998033204142098) (lf 106115288604825) (lf 123709890863261) (lf 3522869)) (node (lf 123705863905425) (lf 106115691405471) (lf 131407143297191) (lf 3195245))) (node (node (node (lf 110511187435657) (lf 125356405981236) (lf 110511187435657) (lf 110511187435657)) (lf 8560081976655523119240) (lf 6241755205) (lf 138553767657652)) (node (node (lf 7822230218758660702340) (lf 1884262) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 97318390276241) (lf 53332287332377) (lf 3326217)) (node (lf 88521223397517) (lf 104466155389082) (lf 140202699612319) (lf 3547567)) (node (lf 29140078370853) (lf 1581121) (lf 7047028777) (lf 3187075))) (node (node (node (lf 1433745) (lf 109963645616186) (lf 1433745) (lf 1433745)) (lf 129205167055019) (lf 123709085524113) (lf 8255266875)) (node (lf 118208171548823) (lf 1387141674136125460) (lf 6376104027) (lf 3522841)) (node (lf 6375858207) (lf 68723839311901) (lf 1013431976714698912) (lf 3424597)) (node (lf 99517145063557) (lf 869298094524989600) (lf 16040943787) (lf 109961363914776)))) (node (node (node (node (lf 10872832132) (lf 98967321215016) (lf 10872832132) (lf 10872832132)) (lf 127005338443943) (lf 15436677319) (lf 1067481769849749676)) (node (node (lf 10134659219) (lf 123158724870216) (lf 10134659219) (lf 10134659219)) (lf 1433647) (lf 121510599237829) (lf 140203706269886)) (node (lf 119309428007061) (lf 104465954168982) (lf 68725718556701) (lf 3260715)) (node (lf 106113677910173) (lf 139100905971869) (lf 1062977070777794724) (lf 3375461))) (node (node (node (lf 13745036271621) (lf 123156845821996) (lf 13745036271621) (lf 13745036271621)) (lf 101716168335525) (lf 8560226109437932765320) (lf 1007699)) (node (node (lf 86321931657363) (lf 1753174) (lf 86321931657363) (lf 86321931657363)) (lf 16040452263) (lf 999917878962077846) (lf 3326211)) (node (lf 102814874558611) (lf 33539064422427) (lf 9298167940976811344028) (lf 3506487)) (node (lf 1335331) (lf 140200686117047) (lf 1071984270166769830) (lf 3482023))) (node (node (node (lf 1155085) (lf 139650057355316) (lf 1155085) (lf 1155085)) (lf 1400875) (lf 14832771277) (lf 974903)) (node (node (lf 30238650343447) (lf 139654889193596) (lf 30238650343447) (lf 30238650343447)) (lf 3691421747) (lf 6510288969) (lf 3260687)) (node (lf 121508719730837) (lf 68723839311931) (lf 1843297) (lf 3227975)) (node (lf 55528894308389) (lf 11806208975238779502624) (lf 128108474212521) (lf 3441021))) (node (node (node (lf 1140957193) (lf 125356808634426) (lf 1140957193) (lf 1140957193)) (lf 59927477723179) (lf 5839167571) (lf 68727732019293)) (node (lf 118209782210711) (lf 103915996881045) (lf 104576584825608357357961242) (lf 3391773)) (node (lf 14966595743) (lf 68723570745373) (lf 7181475939) (lf 3359063)) (node (lf 8412490009117514285188) (lf 55531042086981) (lf 59930565189677) (lf 126454038577176)))) (node (node (node (node (lf 2483101701) (lf 116559507521576) (lf 2483101701) (lf 2483101701)) (lf 819750800968704162) (lf 40136939708425) (lf 1648378493627318318)) (node (node (lf 1220629) (lf 138551887888456) (lf 1220629) (lf 1220629)) (lf 3154468903) (lf 48934106587207) (lf 1024097)) (node (lf 7969822186296669536392) (lf 106115288719541) (lf 123709890978005) (lf 3440941)) (node (lf 123708011454623) (lf 1564735) (lf 61029942616103) (lf 3506533))) (node (node (node (lf 22541666230281) (lf 138550008840236) (lf 22541666230281) (lf 22541666230281)) (lf 97318121824393) (lf 745549) (lf 679987)) (node (node (lf 86321931657349) (lf 126458870415456) (lf 86321931657349) (lf 86321931657349)) (lf 26941189365801) (lf 48934106603593) (lf 3482023)) (node (lf 981886983952621714) (lf 94905178124558541550665754) (lf 53332690034775) (lf 3440955)) (node (lf 11476967587) (lf 105015911309471) (lf 57731273498697) (lf 3539315))) (node (node (node (lf 112710479126669) (lf 116560447045686) (lf 112710479126669) (lf 112710479126669)) (lf 10994520702001000833058) (lf 15906480325) (lf 7986667575)) (node (lf 47832447049751) (lf 3959873587) (lf 123709622509769) (lf 3162391)) (node (lf 8117414157133615939732) (lf 33539064438813) (lf 123710025212113) (lf 3162443)) (node (lf 88255274414894044026257412) (lf 106115691389105) (lf 1925227) (lf 3178881))) (node (node (node (lf 3288604689) (lf 139650460008506) (lf 3288604689) (lf 3288604689)) (lf 90673421238059478307602444) (lf 1744981) (lf 14020088513050138345532)) (node (lf 1253401) (lf 1499191) (lf 122060556427418) (lf 3178785)) (node (lf 12819095703) (lf 139101174472891) (lf 13060772241828668530722) (lf 3490135)) (node (lf 30239321546787) (lf 125907840344261) (lf 59930162339885) (lf 98966515908636)))) (node (node (node (node (lf 11074084997) (lf 1376296) (lf 11074084997) (lf 11074084997)) (lf 57727112241189) (lf 99135754527523827993837576) (lf 140203773452463)) (node (node (lf 29139004497941) (lf 125358553464916) (lf 29139004497941) (lf 29139004497941)) (lf 11879702699) (lf 103367511432038939215151174) (lf 3162371)) (node (lf 32437673631771) (lf 101717107875993) (lf 123709890928845) (lf 3391797)) (node (lf 106113677893777) (lf 69823216705591) (lf 108203214782563847118798918) (lf 3424615))) (node (node (node (lf 9740205152083120300036) (lf 109963242962996) (lf 9740205152083120300036) (lf 9740205152083120300036)) (lf 97318121808009) (lf 1794253) (lf 2072757)) (node (node (lf 117108257235077) (lf 126459138850916) (lf 117108257235077) (lf 117108257235077)) (lf 97318524526761) (lf 5973401673) (lf 3383707)) (node (lf 85837127537679366701088780) (lf 104466222637226) (lf 140202833862871) (lf 3350935)) (node (lf 24741763391523) (lf 140200551833775) (lf 57731273269289) (lf 3449251))) (node (node (node (lf 253969) (lf 1490998) (lf 253969) (lf 253969)) (lf 102816082665643) (lf 15906480269) (lf 8389615675)) (node (lf 87421443301523) (lf 1482805) (lf 123709622493337) (lf 3293463)) (node (lf 4228128799) (lf 35738221977629) (lf 123709890961617) (lf 3342667)) (node (lf 99517413499043) (lf 869299194305118384) (lf 7181459499) (lf 94568200896536))) (node (node (node (lf 14026940557) (lf 123158187999296) (lf 14026940557) (lf 14026940557)) (lf 103915460059277) (lf 51133264076869) (lf 2089087)) (node (lf 10330573011789929414664) (lf 11437260579116744491030) (lf 51133398294557) (lf 3260711)) (node (lf 1318945) (lf 139100906021021) (lf 59930430971973) (lf 3178845)) (node (lf 56628540137507) (lf 1026932878649892996) (lf 139104127639781) (lf 109961632350236))))) (node (node (node (node (node (lf 1204357) (lf 138548935098396) (lf 1204357) (lf 1204357)) (lf 100616656707747) (lf 179227241021511) (lf 130307497500845)) (node (node (lf 14027202705) (lf 139650862661696) (lf 14027202705) (lf 14027202705)) (lf 8707709976289488486540) (lf 12544182333624451366932) (lf 17114710238)) (node (lf 88520954929289) (lf 105015642742935) (lf 68725987057693) (lf 3522857)) (node (lf 87046201075363972919820304) (lf 139101174472877) (lf 13134550210374361710628) (lf 3408225))) (node (node (node (lf 11074183301) (lf 105564659515436) (lf 11074183301) (lf 11074183301)) (lf 10920940892388331929608) (lf 128107668971721) (lf 974931)) (node (node (lf 46731190509573) (lf 123159664394326) (lf 46731190509573) (lf 46731190509573)) (lf 12819226795) (lf 999917878962077846) (lf 3252619)) (node (lf 10404369013426501148690) (lf 833265998702641304) (lf 139103322218653) (lf 3359031)) (node (lf 123708011454617) (lf 140200686117051) (lf 130857454854342) (lf 3211631))) (node (node (node (lf 110512261177481) (lf 126455917625396) (lf 110512261177481) (lf 110512261177481)) (lf 8560118005452542083208) (lf 7315497029) (lf 1040503)) (node (node (lf 7822230220957683957892) (lf 139653412798566) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 106114751766673) (lf 5973385289) (lf 3162383)) (node (lf 121506840682651) (lf 1548349) (lf 140202699579551) (lf 3227973)) (node (lf 24741763391493) (lf 4362592317) (lf 128108608659657) (lf 3219847))) (node (node (node (lf 1433759) (lf 116560715481146) (lf 1433759) (lf 1433759)) (lf 1053937981860438178) (lf 123159329734856) (lf 8255135803)) (node (lf 118209782161559) (lf 1387137825643986964) (lf 6241869851) (lf 3195163)) (node (lf 10805829787) (lf 33538661785629) (lf 1013431976446263456) (lf 3473749)) (node (lf 125906229469349) (lf 1613893) (lf 130857723322538) (lf 116558433779736)))) (node (node (node (node (lf 1089541) (lf 100066832859176) (lf 1089541) (lf 1089541)) (lf 127005875314855) (lf 15436792007) (lf 1135037413930401964)) (node (node (lf 10403094675) (lf 125357748158536) (lf 10403094675) (lf 10403094675)) (lf 3288719399) (lf 121510330671253) (lf 1040509)) (node (lf 6789122479188201341064) (lf 101167352037526) (lf 68725718491165) (lf 3309867)) (node (lf 123705863954589) (lf 139100905906333) (lf 1892455) (lf 3391845))) (node (node (node (lf 22541129293829) (lf 125355869110316) (lf 22541129293829) (lf 22541129293829)) (lf 92919941079177) (lf 8560262138234951729288) (lf 1007667)) (node (node (lf 99516071190675) (lf 138552827412566) (lf 99516071190675) (lf 99516071190675)) (lf 16040583343) (lf 122060220711062) (lf 3350935)) (node (lf 120409073885339) (lf 34638576050203) (lf 9298154428528259072156) (lf 3522871)) (node (lf 2617548835) (lf 140200686117039) (lf 130857387475110) (lf 3359091))) (node (node (node (lf 24740957921293) (lf 102266795671606) (lf 24740957921293) (lf 24740957921293)) (lf 32438747504683) (lf 15906513101) (lf 8523800631)) (node (lf 47830836387863) (lf 3959857203) (lf 5973286937) (lf 3293455)) (node (lf 121508719730829) (lf 33539064504365) (lf 53332690051105) (lf 3293511)) (node (lf 55528088969221) (lf 106115691421881) (lf 128108541542600) (lf 3473789))) (node (node (node (lf 2214731785) (lf 126456320278586) (lf 2214731785) (lf 2214731785)) (lf 59927477755949) (lf 6107603027) (lf 68727732019261)) (node (lf 963857191877664914) (lf 12685058197) (lf 14967087323) (lf 3440925)) (node (lf 10671579287) (lf 106115557187765) (lf 6778806307) (lf 3408215)) (node (lf 8412526037914533249156) (lf 55531042021381) (lf 68726792478765) (lf 1245208)))) (node (node (node (node (lf 4630585349) (lf 117659019165736) (lf 4630585349) (lf 4630585349)) (lf 1035923583082487970) (lf 57729259986953) (lf 1648386740300103726)) (node (node (lf 29138736029715) (lf 139651399532616) (lf 29138736029715) (lf 29138736029715)) (lf 4228243495) (lf 48934106587159) (lf 1024065)) (node (lf 7969822190145161576584) (lf 101717107974297) (lf 139103322218715) (lf 3457325)) (node (lf 88521223381137) (lf 35738356244535) (lf 57731273252903) (lf 3539301))) (node (node (node (lf 40134926016521) (lf 139649520484396) (lf 40134926016521) (lf 40134926016521)) (lf 101716168335497) (lf 876621) (lf 13651140118577370775602)) (node (node (lf 99516339658901) (lf 1835104) (lf 99516339658901) (lf 99516339658901)) (lf 35737416605737) (lf 5973401685) (lf 3490053)) (node (lf 1286173) (lf 105016045559979) (lf 12913153249393756520478) (lf 3522875)) (node (lf 11476983971) (lf 140200551866551) (lf 57731273498665) (lf 3252619))) (node (node (node (lf 95118293049477) (lf 117659958689846) (lf 95118293049477) (lf 95118293049477)) (lf 10994736874783114616866) (lf 13758931085) (lf 974953)) (node (lf 10256632915856673923090) (lf 3691405347) (lf 123709622509721) (lf 3211543)) (node (lf 8117414157133615939724) (lf 68723570860077) (lf 123710025212065) (lf 3195211)) (node (lf 95119098552483) (lf 106115691389089) (lf 7449976939) (lf 3277185))) (node (node (node (lf 5436219409) (lf 109964048269376) (lf 5436219409) (lf 5436219409)) (lf 97318390292645) (lf 48933972369477) (lf 16980484317)) (node (lf 18143619768341) (lf 30239992635415) (lf 1810525) (lf 3326241)) (node (lf 14966579351) (lf 103916399665325) (lf 1876069) (lf 3539287)) (node (lf 30239724216359) (lf 125908377215173) (lf 68726792233005) (lf 100066027552796)))) (node (node (node (node (lf 13221568645) (lf 138549740404776) (lf 13221568645) (lf 13221568645)) (lf 57727112241161) (lf 99135754527527676485861384) (lf 139654017663206)) (node (node (lf 46731190542357) (lf 126458065109076) (lf 46731190542357) (lf 46731190542357)) (lf 11879702695) (lf 103367511432038939215151126) (lf 3187075)) (node (lf 32437539397651) (lf 106115288703145) (lf 139103322218709) (lf 3424565)) (node (lf 123705863938193) (lf 96114251527134608856825886) (lf 108203214782563847118798886) (lf 3457383))) (node (node (node (lf 92918464454789) (lf 116560312827956) (lf 92918464454789) (lf 92918464454789)) (lf 128105521160357) (lf 1925325) (lf 1876181)) (node (node (lf 117110136316053) (lf 1867876) (lf 117110136316053) (lf 117110136316053)) (lf 106114751783085) (lf 5973401625) (lf 3178761)) (node (lf 85837127663781805736280084) (lf 104466222637210) (lf 123710025162911) (lf 3375425)) (node (lf 29139809902627) (lf 140200551833759) (lf 7047258185) (lf 3473785))) (node (node (node (lf 385041) (lf 138550679928886) (lf 385041) (lf 385041)) (lf 102815948431523) (lf 1712209) (lf 8523833451)) (node (lf 100615582834835) (lf 33538661720085) (lf 119311307448473) (lf 3375385)) (node (lf 2080595991) (lf 68723839311925) (lf 123709890896033) (lf 3195219)) (node (lf 99517413531813) (lf 869299194305118368) (lf 8255266859) (lf 98966247473176))) (node (node (node (lf 11879456905) (lf 125357211287616) (lf 11879456905) (lf 11879456905)) (lf 103915728511141) (lf 48933972254741) (lf 8523735135)) (node (lf 10330573015638421454856) (lf 11437512784544503578662) (lf 53332555767885) (lf 3309863)) (node (lf 18144022470681) (lf 106115557138605) (lf 57731139018789) (lf 3277149)) (node (lf 56628540203047) (lf 1026937276964839556) (lf 130307900350637) (lf 116558702215196))))))
set_option maxRecDepth 524288 in
private def p2457853 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1c40378031002a004c01582e70e3a1c7c39186b10d661ae43a086ef0ed21d54196875f90ee223c41483250586078c121475586ba0f32196c0c900d6004c00b802b065a1bb42e681e3104e0c94124873f858201a40c8811709621384386c48b0a0620b2376c87f064a10dc36ac5030fa90cb6037802d00be01740098017002200ac00180010a22173412383250bbe122c0a084b7065a036412a86d70bf31f1c38545df8a1a18e4442451190fe20bc19282c3048510e60178439005a07cc018802b0a221fba2ccc4870b2723a43dd45118a221de44244535848e1346191884888e711cc42281e3104111ce49f81df105d10e640d8641101910d628685030ebd0cc61918325107509b6126805d00be00b4017820105ee0be40f9811b0192000c000847301b210d4198834706ce0d841aa813904da14d412986a30df6080c21c893d005e00c40158592887301cc037802f006200b402f805d002a004c00b802b0daa1d843b187670d7a1ac435a87af0f0e1e4c21c856b0b1110e610082f705f607cc26887e50b321faa129c05f00061c2c21c82528a6b0d0c40844d189a2144641e8641111d134606484d10a0a251441d44d188da000c00084b30aa214d409386eb0d521c3412c85710bbe18da198c0c903e6017402f802d005e080417c82f7000211cc06c843505f601c40378031002a004c008802b000617e41e6873f0e821af435887af0dda1c4c38e814104ea0b8427385d904a610ec35187550eb61bec34f86a904061df43d186eb024e0cc4268856b0be6250c34c8510928711b431b44d19286134449ec7e70c861f7a268c81d10920c8c44984d110911c4641e81e7111d17e606481f300ba017c016802f04020be417b800108e6036421a807100de005400980170022000c38882e1127a1c7c39087550eae1acc35a869f0d461bbc38a87930f461bec0a08275040617642fc86718ad616cc2c345f98ce217e24a5c325110525260d388b6928714342fc4711819200b4017803100561c44017805f000603240f9805d005a080417c82f7000211cc06c84350056004400b8013002a00c403780711286139c12986a30df6080c17d850d0a0611b43af856b1292176421d875b0d521bac09383310c6e1ebc35e8761096e121a4a4c2750b12251e38a88b38f7a1e423afc75f116620f441d880d128b210c19286fc9167141440cc63d1129141624b8437127e20642828944886f22cc21b894589c2045a4a1c1410dde1acc3b286d50e231fbc2c9c8491126125c287c499114110de43f81a7116510d6038806f005e00c4016805f00ba00540098017002200ac0018001086a10dc2878355024e096437587a90e19143e38886b10e820f3428782e10e3e1acc37787150b251c4637687130b27050422482748a1f164c13a87170d6a1bc40a0850b0a1e1c423e8c499113621e437ec4e10df91d7e3f287eb0fb616662e685988dfb069c08b45938bea11242c981410dde1acc3b286d5896e122a239c05d00be00b4017820105ee01c403780150026004400180010daa1b5c36d869f0d461aa4373870b0eae1d7c37e8203127a10e4093825306620d5402e805f005a00bc10082f903e60324038806f006200540098017002200ac23981410dda1bbc37886b10d661ad43a087650e2e0f3413a85f50bee1f442c987d58986122a2c9c8931092164c3f747d183e60324388848b0962224c3f78849092e045c2828779927e22fa388c9411091164e24b84d08a0b204c0d3881889a3126444e893f1029126605f84df0229125e1908323102511ce3ea877900ba017c016802f04020bdc17d82f900e201bc01880150022000422485050a16143c13a87110e261af435887af0fa21d043dd83cd093211cc24d849709a21a0c2ca865a89a31f5434d4499893213442c949418c7a190c45145998fc61fac3ed87df063e166249fc5cd064616660f382468933164c24c86370b321a0c34d45938c6e164c32d44398872048412c42538eae1b9c02e8001024e094c21d493d86ce0b8438f86b30dde1c540a082750892139c2ec843a8403000c00080d704021b6c3d486fc8c0717f4301493b82e604c249cc7270fa61b7a49bc06108761b243e387568f3b1ef43ce472f8d761cba49ac7d30fa124ce3cc87b88ee31ef43b846038c06110a498c1f90b3d24be2928519088524b625f888a92570b94494c6bb0e49249e07e89258e3a1f2c3704923920a1c8a490c4b71115247e0d28068923b1ebc31b491b832201a248cc061007a1b1c3e286be8da3194c2cf863306051abe03086af0da1245e0c881a300d1245608d817a92270714171491183a20b8a487c16700d124360ca81a900d1242e392865b0d761f0a484c3e7090d241e0e682e2920b1ae43b449038d761daa480c2cf05c923fe1458287036a09a23e4c7cb0f9123f647d87b88f331f4c3cc48fb8fa61c9a0f6c007001607b209fc141027e014408f811d11f3001403086a10f8e1b2247bc2cf059a21941db885291eb001435386a491e71614478c72111df1eb43c948ed859a0b92475c3ad076e0e42474c7cb0ec5239e28b852308852396002843b0d4a1edc3ac48e3888214ba470c6b30e3d237e3e587ba91bb1eec46dc7cb0e3923660cf818f00d1235e1c281a107c107960ec81e500192356057800c91a7127c31a830091a322fc467c5b31189) (ReplayFast.packedGroup 6 0x41b382eb0e361c7c35e86b30e4e1bbc38a814104ea09c427384490bb210ec129875b0d461aa436b86eb01ae03640938655065d141e1258249036607c2177c6410a0e0bbc2d8863d0d560db446442ef8c820bbc28343d9874e0cfa177c32305ba046c31e82f1048e0bbc3d7825511090bc60f282f101250bbe191824b0c7a0c8c36e82ef07b2043a36ec32305e602bc00681b704120d0c46786ab06da0d5443946ab919217cc13a89470b150cbe16a832f05fd177e08b855189c222da12ac36d0be6143412a82748a6b1d9428188308a0f0c8c24c887f086e227428184c309161d8c3b286b10d661e1c377855102821a442998355118621b4268c3a70d1504e609c82fa88e71bfc06c86ab0db910d61b5850702810bee017881c84ef12dc139c46d090d09560a087170f5a1bc209cc13900ba017c016802f04020bdc17d82f903e6046c064807100de00c403580150026005c008802b001e09cc13b87ef00260054037807100ba017c016802f04020be417b893d05f607cc064803100d6005c0158435112609542d885cb09a220cc42488c503be15ac1218587057a1e3c03486b10f76196c34c84b1116e064c08b425589a2091c12a894f104110d60188893086a173445f4435805607cc009801500de01c402e805f005a00bc10082f905ee24f4239853484ef00b413b87ee865b16c42e585870ad61fb213bc02b0022005c009801500d600b4018802f00de032408d81f300ba017c10082fb001e01c417c82f7027209cc196843505ce1c7c39087230d661ad435c86ef0f261da413b8892867716c42e585870ad6220213bc94b04ed09fe20485aa84ef09dc2d885cb0b0e15ac462427785ba091c12485df104e075c13b82bd04fe0034034833b0efa21e219dc33b09621384245850310f90cee08b819302d621f419d850310c60d440a045df85860b0438680691056143e0c884df022d10d60158011002e004c00a806b005a00c4017806f0192046c0f9805d00be080417d800f00e20be417b813904e60cb4173871f0e461acc35c86ef0ed21d7c007802b00d600c4064851100de00b402e8013002e004400086ed086a0c942ef848b0912050425b84eb06a2036409384398dae1f1c37344358b9a091c12481e30e7e209a196c32d0fba1f8c34f87de865b10d43d186fa84e70cb41398361079a09c43a087cb0e250cb61b382e104e2143c38f42738fde10d44248893066210e419685b104e617cc2c4c63d11910cb60ec83310492220c160832d001910e612182470b62172c44182c1087109ce139858a887310e44624273928e09ca287c7bd0e2910d642483310ef221dc3888243048e0b042d880690322045c08784b1017e222421a848b092f164c32d432d815e09b60348191021d04e602e805f005a00bc10082f705f2046c038806f002a004c136832d0a1e125c49e880d0c86046c136832d0a1e125c017805f1036005400b80030272205224bc02f005a1f6c405805f1036093402e820105ee07cc06480150026005c0078003092e16244064497892e07744a6800c892f204c1bf849703722354179450f805a143c3f7469f8586077c18f82428a1f017c017826d065a0174016820105ee0be4064807100de00c400a801300561a7c423893d09a2143c41e86431111143e2878848908f017c017881b03e600c400a8013002e00ac00780030df6162617387210d6a1e4c2c4470990660b0c44146fb86621c2419886fb0f5e0b0c12181df03ae1f5441f47af9076126443c46fb90421264415469f80be00bc136832d10360174016820105ee0bec0f9811b019200c403580150026005c01580030d3e0b9c3d18139827216262c385890bb2095c38586a30df616cc101425583be212209cc26d00ba017c016802f04020be4038806f0026005c00180010f1e1e4c35886b50e821d9c1e6834b02720954244870b08da1a8c36b80d88f470cc4423870990ee20f441482c303be090a34fc05f005e206c02e802d04020bdc17d80150026005c00180010e361c8439186bd0d6a1ae43d787930ed216242ec82570e121c2c34f86a30f461b5c06c846d12861224336850b0bf5206e001856b0ada080c12b85f90df51c3623a8577026e209c40d81f10016031c0878115034e12c43864847866225444a981df10760b0c12485b10b96211c2b585870f1e1ac43dd865b0962130c08b81a71085254e12382430b62172c16182bd110201a42b585870f1e1ac43dd865b0962130c08b819310f9254619888271042206c4a7c1e5129b02bc04948318d661bbc0a0481b848e090c2d885cb058220c421cc0690ad606442c381170f1e12c435887bb0cb50cb602e805f005a00bc10082f700de0054009801108720cb440d894d0c7e20524a6c2e70e3e1acc377894f0a1a25324a7c14106d6253631c881e865b004c00a806f00e2017402f802d005e080417c82f7087224f413681f3006200ac19687e50fba1fac3f182c3128b078c2e68244865b004c00a806f00e2017402f802d005e080417c82f7087224f413681f3019200c4015800f065a144249ec35d0eaa0b8446d87408a231d7c288882f905e078c0ed882710560034192877d89be1df2417c87f105e2274192881183ae1f5626f800d0efb02c408a45118a22173412383250c7e21e2196c43904da017402f802d005e080417b82f903e6)) (q (ReplayFast.packedGroup 6 0x2124093c35d0276049c175438d815a0034131833d02960d1217dc2fb00d10cb61db830c85f709741dc833c85e3075c14142e180d2096610583b3061104e609d82e1024f2384377412589be0492049c09305f5049605c8110824709c413a85d904b1024e01681230272024c18f87e30d2e18f43f84093805a04e4007802b002e032408d812300621f9409387d9002a190c3f381250ece1ad43c982f10166024a178c1e5001a19043f5832d0ce2091c10487ec8273048c08d80c900560c8c17880b7021e06640cd80b7071a1a6434a813911090e3605b887d0d2e22e409cc38d02710bc6093880482730c8c17882f2824704e409380c9006201ac0158439024620ec41e87f50662210e37e819910861a4434a884d0dce212a374c7fb0dfa200a091c127019200c4035802b02461c8c35c8769024a1a9c4a584eb900a227c27584df10f2226c0cc86950d22228c45286e7871224f2353c8770ffa222419281990172043a275c115022e02e44674123824e00b402e80150026000439f82e701ae0b3c36c81230d4e1ba221cc849006210e439186b90ed20494275894f12a113ae21c87230d721da40928127019200ac40288a10172250c0884125824e00b402e8013002e000413b80d90dae1a8c373812509d6139c2444951911213744a84953822e066c4a8c6991119253e26f8013002e10e439186b90ed2253634c888e928f02e4402494383361f3a412c35b0692209249ec3df12370ebc1d8806891bf09240d9824a91ab0e8418648cf833221e245ec20b00d122d649184868873049c016805d002a004c00082eb05ce0d2416684390245229e12f8284913f13840cd81169123248c17442a7854e01a2093c02f024e207214ec20f048d04e601687ee824f00b43f78031112604e414e835d002a004c00b82eb0e421ad43c981270b96173440c412782721a5c093887f8c7623223aac6391191049e015801700260054035806f019204e414e812706ba0bac39086b50f2601c438e86b10e821a5c34c86930eaa0e5439186b90ed2223c43f831d023620cc1ca88c910ba0e5c438837b067d223e25884e109b2226c13988a690ff045c43f88b7032601a441981e3057a092a43fc3c5026e21fc0d588bb02da1a2a43fc19300d221fc15e883290ff09241068819917e19c446244398872035a14ec849027200c414e88118d2e206214ec13910220a72423c6b50f7d0a76064802b0646045c09c87cf03260454057806b001e00340f28069040a090c14e81b8905f1a244654821872e0f32409c4090955204627087cf8d3222da376c63d11711a7e3b287bd0ddd04e601681390fdd10de3d687ce886b2204338887e848b075c15e8205048904e609c8882865f081c18742ef92520b9a136c205048504e61778139026e0324037803100d600540098017002200ac0078325058610dc02c883d065e222413685b1086a214c3af80690322043c058800d03ae081c12144358c9a0b34173871b0e3a1c7c35e86b10d661c9c3dd86ef05fe196c1ca84b1022e0f740d38387111a10d444a426d85860c94125824903c6075c447800d0d3e02c4136432f85860c9440885b1065e214c3af86ec865f193416682e7065e1c7444686b1034e1eec08b84b10cb520461618325049609240f1888f0d3e01a40c88821022e223425884d7111611b424387670ed21ad435c87930e4619c4448820f10a61cfe16682e68d3f1c4c1068853119e224202cc2c3064a1a7c0ef837f00b20bcc0db88d4886f0bbc09c80c900de00c403580150026005c008802b001e042c3ee85b10b96173421b850e8a230eb4344450f8b96173428883250586143c376c0690322246a287c50f113e137c39f4511864a1d7c28882050dda1f5444f46ed8faa2272288c3250ebe0b0c13585110486204444f4437864a1bf41618813086e01a40c883ab07b60d1c1c386ec886f1bf421b882f104201a2409c3250dfa1d7c21b8813105f216445a82cd0ad6211a409c53510160d441d18870886f10dc45e8649065d1f7619286fd058609ac125824903ae204c41787d511be1cfc03484d90322226432587dd10aa246e1d583e28fbb0b34173871b0e3e1af435987270dde0bfc3ee8395070e0f6a46fc713041a227e42a889f119f0b342b585b3108f0b9c418c8f10b0d204e16183250496078c37e88130e7e12c426c806903222084453846d090e1da435c872305d60d1c1a883db074a21aa410c5350daa202c1a88761072a0eac1d286bd109e1c9c40dc64d059a0bfa409c32504921bf4389820d0556202c45a8859059a0b9c39087ad086e15ac2d987930b0d202e29a834707b9042e42482c303be0dfc192880b05e6042c1f2405985060a1422e805890171a7c1928117022a0644057800d040a01a23eec89b086a228a37dc3a500d11bb637d86ed0a1a22e23d1c7930f5a1d9a3afc20b0ebd1e1e10383088ef305ac034475f87520c2239fc91b022d1c4e160871184160922386c6b50e41143e034850f11391bee28186ed82821bbc359871f0eca0ba431a84888a6b14d436a46eb8f5a1c5a177c03111260bbc41946dd91be1e3a355c2c100d1125e19286fd105a1a5431e883485df0324039807100de00540098017002200ac00782ef024e2122224c7cb0f1d0cbe26184970da9094e0ed800c824f04e4038806f005a017400a80130022) (q (ReplayFast.packedGroup 6 0x4c00b80110056003c00083230006016405b810f0332066c43e86950c7a221202cc893022a0c8c24c82dd0216035c3d787ff00b2125c1b6894081af1a5409d86d50a06035a085c12306460b74374887d0216125c31e836d1171048e19186fd110504561918499022a1f4431e86951145045619184990246045409385350d2a04ee31e8806824f1ba4447869f0275045608a8535100904561918115015e003408b82dd0dd221f4085863d0322125c45c806904aa081428241238646153427086fd0dd2045c08a813b032602bc377806903ca003435982050f22141419d82468007000401888110002032401580030646227c34c86970dd9000e000800309c2048c09383650c7a1a6445c41238006138401580c900020c8c24c809300de004c00b80110246049e34c8802824704ec37786b30eca2532001c02b01920004035800f00060d1c19181230c7a201c1b1834d0fe609b43fc4123868e0d841a58365064618f4439826d1069000e402800f005603240008323022a02bc08b809300de01ac00a8013002e004409d86990dde1acc3c8869303ca00340018069032605b40b5868b1175000e1918205127e091c2e588188003024c064807100de00c403580150026005c008802b001e000441e812310ee0c9400187fd0d4e06640878117015a003409e8865024e0d1c1a7882905860f9209ec199064a0a1209cc12902f5049e2588199064a0b3c174871b0e461af435c87310ed209dc2458487111618b426b8335111a0e542808787112a214c1c4893d073a225a001c877064a000c432805f024e12c409c834706ce20a4161833d067e0f6c12e890e8273000c432805f064a04ec37786b30e3e1d9439f82e910a618d43af8787090e01a40068889032202c408741278006219443b8325022e0644034875f10a60b3409c834706ce09b44144123824e1ff409e831d10a61cfc39186b90ed2051434c888d09ba135c0918888828b1cfc38e86b10e82052443281ab068e0d6c414824d028a04420d5c3cd0d321a5c1ca888d112a066c1be81ab022105261a48820827b254c4a88953048a219409e814905d504f61a3835b1052051409e810e828b062c1538069057a09740a24245859e0d2417481498e461a6435c888d0ed2135c091c27711150006064806b0056000409181490662210c41d4149802a004c00b824509be13640a4831d064a214443c887b05c21cfa0a4c00f0056005c009801500d6032412284d909be138409b84eb04b20324015801700260054035824509be1364007825b0292043c0568347071a0f7c1f282c30582098c3b486b90e461cfc1dc83bb875601a2131c4df111e1a5413143b9909e0d3c411438d90f6218c0068277069e1da441386b903ae1c8c39f8851040e1c2412141498332062c43c887b10c601a413b834f0ece1da441386b50d720af43c987230e7e21441058149128a172c21a425b89b2137c12d832505d621e443d82e18e4a240c13b425b89b2137c270825b04b3096408782e10d2a1a441428885110e0df40d582f187720eec03442e190fa0a161b9805f07bd09660cc818b10f221ec034827704b21da442886b90e461cfa12dc4e104b609c634a88b684b7137c26c825b0332138409b84eb04c61da435c872305d20b3c439886b071224f4348887484c7066426c84df111e09dc34888af0dce22c212dc87910f6218c13b82cf112109361bc813d815a00340eb825f027a0d0a122c0c90056252c08b81991105080629e868a82930af43884145825a0514122413d8252052409e806883570e3419f812900d1048e000800f0056004400b8013002a01ac037807101922124091831d049a06ac100424d89c2098a0d5c35b068e06ac1268129031604440568693001a0d0c19f825f077620da126c0690d2609c41dc88ca848b0bc400641ab86920d7c1a3882510e606ac091831d109e1cfc39186b90ed21c8435a87930336149c092811110ce02b413b800d10d20914034853f0ac509160eb825b040a0af41228285128a16c42f4858b10d90806091831d05d61a5c38e871f0e461ac435986b90e821c543b483cd04020e5442e839710e20934094827185c201a2126c33f068a0df41bc824d04e220d2170c7cf071a066c088426384021da435c87230e7e1a6442c420189be25320d5c69910d504f615e82828247227c3e74001900a0044009801500de024c21c894b0002212206bc69f0279000e167835102710006007802b0022005c009801500d601bc0648093087200041a3835106ce21c4001883311060b0c1ed805f87461bea001c003104e1bf40c8882d00d20e8c160833d1016098c3ea882a800709b42708003032201a402ec25d07460cf2001c5d903550006007802b0022005c009801500d600c403780710192024c21c802f005a017c02e8003000204ec37786f10d661ad438f87650e2e1cfc17480d7040218d416786d70d461c2c3ec81230a1e0b8408b450f8962137c24388790a1e20aa170c2e10fd612c426f848710f2143e28787dc85c31fb4411816705c11fb615387f104b201a40c883b50fda209a3f8c85110460f4c3f6c271049a0d123f5c26d06e2220a3ecc84f10c61d7c37e806910d6064436a811709be219a2ecc167054d10e621c880484db045c08a82a702ce023c034800d057a075c13642a7867e0d0c0b582a68873) (ReplayFast.packedGroup 6 0x1a5446588b7105619a434a868f119622dc42c82cd0c9a104427b8791115a11b417d84e10fde029406884850ec21d8c3b487d30f961e24393876d0dc21c8c3858303024e03ec07e82e7052e059400a821b00de246217dc66908ea1a543478791115a232c45b885909ee21843f788270ace14cc2a082fb015220141c28865008a014c163808890cb246c03482bf07c10bee43087ef08da0b343268593090a16c43b087690fa61e243b68723093a0b9438b8401068e21c4218804505f52186236864d014a03442c984850b621d843b187d30f961db437084a101fa100401584308f231a5445b868f11960b3427b853d09aa20b40d381a10fde2014052879106d60b9242cc475096212dc26588ad0fde209c416482b8aaa20aa423c40909491c161738705044511ee318847b0b0d210e0f1858c907b11b42424835861a0c2c07188bc904f06640d3852c818f009c06340db81b6206634788ca8d5705d403445478c8e151a229c453089a10a212dc3df07ca05d4355414f87560ea403440db81b609c40a7825b1106217440e82cd0c9a0da427b81c512261c6c39187d30f121db43b487ef034e20a444984e1105a22b4236881908ca246c413482d8a7a159c415c465104920a62e284c70579209e16689130e461e243b4871b0fa61db40e2864d09ee138440c85550d1520662b385330a7a22b425b849d057a120c20085b107ce10a23fac437076a0b8a3f1c2cd1225096e13887e3110609ac23a866905ba0eb418d81a707be0f8c34586890aaa154c2a082a3103201fc08c8117029a02341c9880b04b6031c1a2800904cd1f8e06d87ee829f09c406d814f0fea1f8c1d683190d16155c2a083e310230b2435547f5863a220c0d383ad04b20f8c160868b0aaa154c40c46fd877a0efc034455f81ce045a0a7c27101b6053c3f788830aaa15742af826b0cd20b7437e8883064a209403180430fe91bf62ae855f064a1bf4164804304b20f9408c83a7029a0e4a37ec325089a157c40884690582012437e80e500d1053e06d87ef04e209ac44181a7029e0b2416088190aa6209648d868a90430a143dc48198ace1504034414f8cd20b740d3832507c60f941d38393029e2044021808890230c9448d83e2901710fc47147598c9a21723a3c46d09411b662f988be8a63083430e85a88a5b14c421e852c81b71a5444180db116d1a9631486270fd9036e05284cb06d213dc405871b0e3a1c7c39187d30f961ef43c487270e621b843dd87cd0ed2122c24286350c4e18b4236847108de196c33a868f0be617dc2f788cb014a132c40888ad08761d643db86a50db21d1c06d83f11126005c26a80fd019212a206dc0a509960fac20c80050faa03f40ad80db0d160e541d382ff10e206c419947918e3a1f2c3dd84cb014a1c8c3c48769090a189c32d85b109aa1e42408c53d1159202e1b484f705ca0bac38b86290c6a0b340e284850ec21f4c3b6868f10e2217440e88cb07420c64345830d0a6614f4064812711591e462b3817d014a1c7439187cb0f121b843b48791091600ac1f38432900f179413341b984be06e23ffc04704911ff6029819702b11a763e2869d00091fd608b8119011a03ca3f9c0cb01f91b0e3db86c28ebf0c643af47f185860f723f6c2e5124612123f5c31f05e51f761af88868ebb1d7421d47d9898a02943eac101124a0b923e8c2cf06920b923d7c2cd06051e8e2ff828a8f270e041794791814a04023c7c0b50f0f02b400644378c5e18cc33a84370b091d9631684848eb70b341314741819a032c47c473b839a1cfa38bc35312011c560f9830e8e230b9c386c63509091c16386870481af19d406b84848e17034432a83008df7100c2d046e5858e0afc0344437886e1e4a35dc6bb0dc91b2636480608de7249408046f18ad6167215ec2bd0cb51bb604781348dd305cc09a46e7908e1c1235ac6b50e091b8e09088e48daf23f432d46b1841e0c2a2c9c64b08da196c2c984848d531aa435887bb0cb6189431385870f46121a075c0eb061d1af632688608d731d6421d46b38c9a196a354c7630f1e1a8a353c4490e05153e2a780fa8837024420d46a38b0e18c4243469f89820fa424545db81ce0c322ecc0390201151e32488c68a6b0294243450f8c92131c282c5b90cb5140622e815889d7041c121449981be003224bc207061510e60e38228886b10ec354875a883b07dc1cc82fe883705bc09a43b98f121b8a1dac71f0e421acc35a87cd0f260ece33a862b0b090e361a7838c85130dec1308288871b0b3c48943658326247a1b1c0e7061d0d8620485c70b550d2e32981f905fd0cee32684cd0cb50cc62db81f904450b860fc85bd04490af646e82e2854f029417542858fa61db2136c3a1067d098e1b482e284b7023c278813084b3068c164832507c5095636687a90e75020e0418068849b0394254424581c601a2102c20f0b5506ae04182a300d1062e167834905c505262b58584828b103c2e5840a827b178431182af05520cf209dc5d70bb6160a093c46d093d01ce20e80730835048e0c58068822b198c199410b91e20b8a06bc7cd01271ef43b2402f8c9e0e741804001805e000440e40598a8e01a2018c02d00d204a41da833e805b09740184001805a00043f7403187660cf2008c5410d15000e35c86f28003024c064807100de00bc018806b002a)))) (q (q (ReplayFast.packedGroup 6 0x25e6096833e8e5b1c2c396873c84cf06dc1334795839a1e54319863112ef22d41734795839a1e524bac6cf0e5525ce04e835105c9259e18d814f06160c3410982448bdb17b44b34971829e0f8a4b7c2d705b21a824b6c53d094925ae2f988a492cb160c31884828ea70dfc4b2472d8ea61cb2139c4b904e525a625c883c92cf15b4452496587be0f94163891a92c700cc07e43f18e920fc24b0c2990526088a42cc2b310b1257e2b6858286c3224c45683611189107616a841c87370b54066839a92bb18c42d0456f8d7215bc47a495b85f2089a351c44911d20fbc0e786a281db03b4034434d869a0d4c41d47198702201215dc0610e320aea4acc0750201255e23784829113133c4444955875a0c3248ec56f1239242604a890892a70eb4100443992a623d4019843892a706f40fa82228f970bfc3e5830092a30eb418a83de929f00cc0e78228929b18b433286670a261d72460c6411181252e14b830287370e6c1804945862a250e1d6830a8e2b08940648714928300d40c08100927f192c093493d92360f82497c49f01920c32496c2cf1085247e3268838923b07042c244e589ca121427ec51309f903061118015044d02ce05980c10019243e2b985a08c0b20cc30288be8eff111c2454513890a111424344fd886a1dfc28944ed88de048427e84ed09cb11bc2728484920702943e8490190da061a0f5c1eb05e523c61c388ce91c70e541ed48d7811e03123cac5870f2e1e54494890505ce18d429a48cf87ca0f7c1d586e4918f07cc0648312917b060c40244c59246131245cc6cf0e4122c62b585b70b0922960e485848dbf0a1436f48a391d2122a262c4c5013e140c242489f8546188244dc687055e1a2a44bc6ad0e9a101a446c65303f216dc446454f81a211b4262871b0e460a141dc89050a9d22362b585a08a9f1cf42a7848490f31e44173408b88e2032c04542758572013c13a486788e21212300c6090c02110a421c0a505c91f2e0fb87ca906b1c2c39e8395105714cc34547d3849e23e23e5c1f50e811f1e1f5848a8f8b1cb43a984a08f7b07d40de82248f6f018c165464f8c9e0bfa3dac6190b4d1ece0b7809101e51ec630c85e68d4b0e8435247ad85860c941ed47a58922023c19f479f859a1dec172879191b61ca23c5c78b125a1f923c5c4bd099e1fa23c4c3b706891e161db833c807f00fc044478386e20afc163805f00d204a41a0477b859a0c02018c37900611cf632a8790800b1cf400246f78e7a1bda362c73d0d8901863c280608eeb1e143c1474f8f0a1d3a2bac7b70ae91d363db874c8d431f1c35047458f8e1e9235bc7c50d6d1c1e3a287068d971ef436546c78f961b1a399c7cb0e65006e3c4801a8ea71e243ba46d38f121d4a367c7ad0f3d13b63e984ec81171f4c04546378f6a18da365c7b30c6d1b1e3d886368aeb1e2c2ba44ed8ef613b2045c6d30115018636780608d6f1b1c03046ad8d96018200dc6b7003500163568004827f0d5409f4829863a20d22c9c4b70b251e4625c8790904f172442142898c020a220a4c5b3029100be16a802e8e270c6438948078552201a3d3c56b0b3d1e8e20485a68f2311b4068849e8db71b6c366c6cd00c11da632388ca8eaf046c0ab46a18d42001239bc1f904491cc640e86158b8222fa303c7bf11de162a2ffc7450e6d14be3e987308a5b171432d443b8fa6247212fc25f06790eee30385ff0885036e21d86150eae1f1c3d3401181b6004441941e385920b041ef818d00d100460f184750cd20eec2968883002214ba3b1c4b709961fa2352c31b06e20f7a297c66908ea14b4414852f0aae1a2c40c452f8cd211d4413882910561e8c29684f707c60c6440c87630a5e113443388710fde207416780a505ca1a9439287230cb61e242e28769112612143c8846d1159219e25884b70996159c29e87e890cb1c9432d476389de1a2a392c7c30f761d143e587250ec61c3638682e4905714b41b883e110ce2434297825d08b2116c14348278cd211d4413831b10520f8a1ddc1e304e2220c4158011857e0b1c1dd80690d1e0044465482b91ae20a61d688188edb012408c471f839a22fa38ec5e10d11078e06d81e310650bee2df865a83c709c417d868f1106078c42e84f70c9a0b343b687a310e2224c402865d098e02a441582e5117e1c7438f87230f961ef43c487bb0f9a1da432d8675091616c42e285e907ce210c40e47a386d60d4c3fc476d8eda0afc16388cb121a21e23b6c37111960e9c1f085570d15078e42e8893070a06840f182c71196219448d801083c70e140d083e511ae131c44684f70f460c9443887ef11960d4c49780a512361db402988bf0bfe078c14547a391ae0b3432684c7111a0e1443888cb103a0d4c497891b1052138402981bb0f4622fa447c35309c122360d0888d058e21e4465488d91ae21f61d388ca90f30e9c1b8801110c921de23d848290db018436387c50de90f0e032806307851ea630c8688895b10242564255873e095403046cd8f521b3235ec6470d7921ae166834a90cf13c419f48618c96193442b4859872a0f82416c371074e0f8217dc85d01b620cc17d888290570dac054876c8f231354416476d859a1934172871d0e3e1c8c3e587bd0f121eec3e687690cb61214245862d0afa19d2393c32507c91386166864d0b82073415e42fb8d1e) (q (ReplayFast.packedGroup 6 0x55c097812d001a078401f828908c6110a4b6c34910e51fee43183510ff5131632584c510f5250e4a18a469157192432588aa9287193442e83bf0ed2282c401c319041e250a262c64b0c92218445588af041e1312400c8bf0b7e224a32bc3b7062513161ae8349100221a41db84c50c4b0df419f44c582de0c4a1dfc64d077e1da426283ad10b9131626287690402290a262c6270c5225b405284cb0c4a131434a88030a1a0dac3f644c5916e1d54312896d014a0b7431386290e3e201426282e68c4b22dc34a88c90eaa25b426580a5077e0b7431386250c520e2432b88bf0e3e0b9c3918721120a23bc4ff89c30b0925b645088b70d2a21fa423c6dd0b0d0efe40e83bf099e224c3b48a0b077e132c4b643bf91061a5c1df471589aa211a1dfca4b08ea0efc3aa8a36877f1da4505864d0c9619245218a4d14161da429e82010d0e0abc50584d50ed203d416e8329149602943268649118a217430a88bf0e3e10241df86a907ce01a438a8465005610aa526c4d50a7a080420888c510ba0d8418384ac94971a5c525496d8c92192c45688a112da2312525ca49119125b626d896c949318ec45043f987f21242523c649118929162e288929487192c4564a41917e28f444949919322144251fc1290a9122ee45d8527101103fe0b080fe947b132429a4a3b90ba194c46248f391e60b8a504ca0910bd23360a8815909e204d23eec7dd1199007e00f83fc9473020404382488e2b18a417387230e420ee435a871501f928de45f8a3711251a9e3538586946f1e544504a3587ee124229ac3e90a6928ce00287508f5b06643d6498581a22612518c403093928060e68a00945f02dc3c94215836e0852516c0df061d28ae0e282ea9453149c1be867a8d8700ec36186ac944f07e417e47eb83be1faa327c2d50c9d28961c1867a94470bac27b83470cf5181e26383e90c0e196a510c1cd044905260a48720943f0b640658302943b13dc2b04a1b8a36110a50cc373130e017c0f14a17859a0b8a50ac16101f50c16004800b020a031217ec3050c520bf2509c6971105205640a85c1113928460d08270924b249407d4a0f897211b406884a0941b18cc31282fe8d7f1a7435f4a0b8f9e220a504c35f10a106e610481b8940f1b74338471f903a1c7c4244a05859a1c2a501c5b71189193e1ce864e940326f417349ff814a12124fec0a30d45219e04c886693f70e9c19e49f987460d020a4c8ef029127261f484c713910bbe17787c28f5701843d542658746099419e49f78be60fa404949f58f861eec494871191d21c424f9c12f067d178e2f1833c8d570f941ef82a100fe1aaa4f8c31b061927be29e84d70ac506e60eb81b88ecf07342b582cd0ca607e418187290e56112435a86cf0ece161a45cc5b70ad6194c0fc873b117216824f6c503015211b425987ec93d7178c1a244f5825e13d2308c3250086043a045c0990115182e305843f0c2125fe318897e8ee719543b947678b7a1d9a469c65511a5269632989a492ef02ac4bb44ed8cce13b2134c00904d1060e1ae818292e70b3c4b9408b85b2022a49fc4b7127d27a6300883290f30b340528879060518de385872f0c6d2576277854a8de715ac2368403096a0fa42d086f3090d0d0e1308342872f0d241cb879e8ee70c0c3b9872b09421b3c4ae49e781e6045a4f2c44b08d1278e1d0830a84ff172c13f47f1870e1fc20f1c1e307b91bee2da856b0df525961f283dd075e26aa459c46d0a1a027c06b40938cea1f3404988b312c9278610583bd0615277e4ae84a093bb083c187416f812205ba4edc3a107b903a60a780e887170e2c17940e980d203a4186416f82de03ba4ecc53b0d15275e00f83fe93ab14344b447958992170c3ca41ef800e002c0f749d3815202743f3425383d2094a0b3c167010516b62e584090b5927461aa8334939f071440749cd859a193415e49cb8152164a4cfc99f0605272624386310b0526f63148633137a196a4d9c64d059a0d9c4d9456f8ada15ba4e3c325138b0b24160814f00d20c4607183108efb037c3be49c38bd2270627b867a8dcf088c373865a937f0fa426386a8937b1b742c249bb8c3a0ebc344429d863a0a724b6c40912d926e618e80e3022d0a3e149828f0b3d26de17186330b0d26d60e188f49367074415e49b1815226be1f48276935b07342c549ab831a067403449a982aa054422d805a8e4f06643934991875a0f7c1ee89910355269e09584f4934b0d2c0fc86330b3d268e0a486dd0cb5268649985a2924f12e406882cd014a249c42148f983ee07d447c499f843603f24cec8fb0f320c0c2d080c91337100425547738ca61ddc3b9872f0d9e0c0c31985a0933317ac0e088e4932f03f44cac09901461a824adc6bb0e0e256c07f4993833202e408947678ca607e417084150b411bce3678766830702740c186f305d526460b4830c8f2b0fa43ca426983c2015c14582830bc609a24c7c2110625198605d800c8cbf197c330498d88da1272330c661126d262e3cc859c9163073445849898c6a189c3e54907859a241a4c3c19d05920f9249cc303127203f24c2c0a50f3d1e560528794930710ec38d46df893e1b7c07d41e783ce1faa4c0c345067a0dcc09846cb8d961f324bfc62708da11c42d0897d8d421d2c2024267854a099a4bdc1d305cd25de00a801712ed) (ReplayFast.packedGroup 6 0x1a2c3448533118a08dc43889030e36236c14287bb131a196c20085b1040a1cc211bc53308da0f1407a8237019205bc36f862511790b4630e88c4831708e452680310b3e06e431c88bf08da132c2d9856b0cb61ee43e182d112520edc4ab41838e46236c43b89050f7609dc32d85790b8215fc0c5894d09fa1b1401e8182847303b411c87cf1499211652388c88e2b2114460884a8b3f03b445642d18d161a242998613050a1e6424f88c70b3d03b634c88b713921a5c2658849119218e445f80a5006214f41008687055e12bc26a87150952234416880ed0cb6119450e8724895f00c426588010cb61f0c3dd892911d2210c31a8a3d11ed0b460528239095e03240ba879f00d2216c03580a50062132c2d9865b0f861eec49486bb11d2282442182a701fa074c16849c98c7a06e2499c9330cb521e604f89d48ccf27643d484428c3b01a437e861d0d1112be33384ae8fab165c32d466793ba12a227ec6650cce13f2388c4ff0e211f3e42e887911591b7615783c08b6b0b34167884e8ab305ac1e043cb876e0c2a1e3c61d11890ca62df865b0dba272211cc999079608e2139c2cd10b908e61e38a3b097211b40dc8a4d014a00c416e8395078a03d4517885d0d161a2429986df01921f3c11b887112060b3c38d872311b61f5414289050f7600ac4c682730cb6100420a83e70b62156444942378a822764249847513de0cb432b8239081e2314194823703e6082c310843f0bca17843c48a290262001c31c83ff117e15642da8892862726f415e4239861a0c4c11c83288ab310b42ac842e949b06e4523c63d1091290e2f282a90c4128ee51d88ac948311bc2424a3b872a08043e74a33840222da451c8a30f7527be4f78329065928560ae8a14945f029449184b91417034449247a38f4623124ccc693119524ee279893a9317201c34442db8bca099a128c2db04a204524abc90310e113ee27d856f0b0e26642c14197832e212227dc4fb12ad211e319884686030c5c2ed41ff93161ee20fec2ff060207fc0fe874094130734175475d83760baa2fbc5f70bde1d721fcc09d0f3d02f605e83f8940f1e4443545f18be2160a4f7c20f0625277626a840c938f131421548458c7218f442248ff85aa198c47f864e907b02a41ae88ec8d3f130434f46078b7e181a3b4c653107912ce2598768930b1134227867a8c6f195431b418b8062062a3eec3190fb9012e0ba804a8f3f00c43cf42bd80620af241ec5b7107920de32a883690f319544c2439780620e5a3b3c5bd0ecd16d632885b48df700c443c44b58ca212d21bbc6510df507761bb81dc8c23068c308477b80621dea3f5c37f0fd5270e1908a2e9047115c4114215854a0852244c6310911260e27b848885a70b4c172497b92de0c024b6c0c90e8d077e19181de89fb18b427e4953896e22b24a1c51909e9248e166884291ff0ccc479c1b10405239e01c82268717010c08c41df83be0e2a25ac46d096a28c2379c027001916d62da86f291b311b425b84849177125c00648a78146229a45ac2a911fd13f627e87648bff17fc3b548ab8d26220a453c03302012226238843a8e230fb4245453591b61c42168c63505a20b4c29a86a10d8200f21c5c0b70715221e3a3874b080d221605b8804910316cc37841af835e080a43dc049022121de05583ef116a21ba43ac0ab07de21bc491848a90df02ac4bd45c98b922312428c029001907ae05d81ea907b07e43d34481890215bc2c341dd83ba229a401c1cf100520de0fc86fa905302a44764823804a0ff2404ca33080d200e1f785868b9b143c1f48a06853b074417542538b92094c14e43f780920fdc2e6842e83170b3c0c547fb8c5e18ac479470d8ad616dc4b5434986b628aa0cbc34910e1048e02080b5032e048c08741978086065c087418b9306062a10bc8db11d21c320dbc217062606dc19e421786260cf415282168ed3140c054883c8e9f1d3c37f469f87d2112447488770d3d180e30188be8097018c0b5810f003b007402540318c9200c446243bf84b2016602c868a86cb1b9441940318c9a00c43f78a4310ba1da41b283ad01ce27c21b2c8830372282c1df8769148614f434386190c3a0d9447389ee8ff30d7440247f7841e271a3eec20f138e09223acc5430d0d1af630e81448c4f1bf441445478a661a32262c04500d10efe01887ee86bf0c744ee4031928600c4324864d0ed20d7c455895310b50d7e32683bf00621da44a1835f0a7a0d3442e435f900621821a6c3ad0d1500c652380310eb10a260dc888284ff132c4444031910600c40dcc697119105162d781450b5100c6018863b1486228431488430e4624141df820f04fe189c31c8a40825b18642d74031806228ec01885471156250c324888106920a244374031806204b43268a08825b00c435e8943077e03d4326812d10a214f41ae835b06921a1c3fb8823109e18642938a290c1213d4221403192860efc32380f500621f7409681b905130edc10041b985ba06e41a6835f10c506e64b68884825b192c43d835f098900c61a38943077e191c07a82dd0cd200c4262853d0c76080434383b70c3206e41de83b7025a1bf20dcc7fb06ba0d243fc412d8a4e236433d86390aca118c043807d0c1a05640ab826911ad00c61a3854d110e0d741ad8349101222ec41b8875037200c40cf82c500a6))) (q (ReplayFast.packedGroup 6 0x11744fd869f100e181c1548009112626ac20483df02b20414062432d88b2286a173c3a70e3a18e4404860d034211744c283df07c205642b48565021a150411cc811064d080612f8601001a04bc28d805705cd069e44183a7005a217409b80a9034e0dac1b388c91066181410088ad096e1b7c40e87090fe225a428188b700ba0c120d3c137059a19341d388290e46236c48287bb034e232410088ad096e12cc32d88b70c7223443338609120508061d384d11206150c300417790e2220c1d3802d10ba0d1c1b7837506e621244648805059a05dc45081a785d2069c4564177910621c41ba88c902ee069e100827082ef220c438836f10920e9c016885d06ea23241b9880506e20d1c33e88ad02ee1a543f78689116e17840d384dd0472183c227856885d302a428684b708da1fb2152c4bd0a0905de166803101ea02741fc80d1097e23b43fc871b030205fc3d5402d910600b40bb82a513d505de1ba88c906e20a943c4826713c6195c18d868b095e1a540bb800b116e080407742a586e60a9449d868a854b0dcc402837106ea182c464836f109220cc2f4885b01220cb418c881d038a1a5445b863f040222843b182e8805b220c13682a504d600b4464834d09e627a2016c8830f0a0a9413d802d04e20c16486882c854b0a9413687850bc6099c32b816f040222dc18283cb8d2a2322182c26d0f0a178c1338657054a05bc11489e309a21a7c34489030c76150c4cb8677100e26ac22183050a010a9618d83cb0bc61e1413382a5091d1f4e1aa87d292d30c9418f87ef1092027c00a8968936b072430349a78996196a487c405121d267e1b38a2a917b0d3c45e489f919614ee29d88b68ecb02741b588ec85d31434054836b01ae0ba439188e1120a1f34317c7650ce9035e317863501ad163e2c7889e918b163c521457f8afe231234fc58f0d3d091e12388c48ccf199c46246b18d622312129c253118906de2c781b68fef1fdc46247a98f522312096c12d11891f763ee88c486bf0d7c4624145828a2312256c4ad118926662c78a028b5b16b44624997937623124c7c98f1189259e4b388c48f631ec446247b58f6a2312298c5311189209e41388c49027204c462421384262312106c20d118916962d288c484130824462421184222312204c4091189186630c88c4841f083c46245cb8b9623122e3c5c7118918862c786208b5f16bc46245a98b5223122d5c5ab1189169e2d388c48c3f163c30f48d18b1e2342207c58f081d17462c785d08b9f163c2e7440d8b1e1032488c3a70d110526166891103a205224c5c2cd06ba02a43f64957838a16ec4e6494d87c20f7c16183268e9f0d44414445188a211a2373c6e700e2089239bc0390e6d080e203874f0405252e04781ae9287131c4e64925898e14b221bc32506ea20c41ef82c900bd0ed62f983b5086e244a481c6890d16240c403833c9207002c49d833e91fb0dac28682168abf0124073855f0ebe245a247c9170d491236246848f0231042648b81090ebd0fde26f83f6832f065c35c455f89b2157a47bc3e507be0b1c02f48e7859e0d4c17148c7864a20c202cc91b00b123061c487268b3f16fc4de859e917b0b3c0e8859e8dd30dd44ed408b823e022a30bc0cd02fe03ea100c3a70401018e031807f13cd115e1f283df075620421d9c50d11b10de61bc82e78c2e055a169c4490f920eca04bc09705a5091e02485cb048d04160868105095506be27986e8804b009422b83fe802b034405282cd00621d843b588fb050a24a435d8a0506061d1c17380fd01f6285414b899f002a01bc48c806108061bfc0d7489780620b3c331843a90ef03842554301875a0c0242dc3ad01be27c2418c3e507ba068c02f47d38cc60cd408a811d023e1f4a404c37d074e0f644f98a3f0d15036618182ff02c203623fcc7f906d620123fcc8ad03a61fba3e7c4bf0cb50fe606883f88ee700c43258840872f0d6c14e421b81a20e5a0d7c21b035d1a9e201877285c315ac1f485c30d4e0b823e3c65d08751eae47d894b04a907de068846d0f720a14250873d0f861aec47d83030e1607d40fc81f702ca225c2038035132e1d2a36fc64d0b82242c39d46cb8b82196a051c0a30f8d1b162de88e6882b1cec39088ef0d6a170c0e6856b11720b8420a85868d7b20c417446a98d9619d234fc33d14861a22312c2cf03a20d3c171461d80be178a30bc379135609744fc42fb899e0bea24ec707066107c621e84410c19037625e865a800f001c00580dd03e202bc08740d3896e11b449f849d01a620222cfc5bf099e0af2260c03107d213042df865b0d521eec04d80ab0892081434f457f841a1af215bc2b71039151632584030b721682114c315061505760e6822881ff057407f44ff8f56185a27ec4bf115913e61578068895f262c3c442c581da2282134c065058a09a2240c92511d908e622c860e846f074450b41d3941623b20cbc1d3136903b60768998830715144d340ed9392060c0cb80ec830703b40c189c90ff221220c1c1b901da272434c8237116e28a40c18600846f21241ad8832840b13fc27c84808317196c47e870a830714ec4a140ed93321a6445b8a4d047200c4052859f037218e445f866908da1a6426580ed076e12bc20886fd00d621c448182cf030503b60c580ed0472293401880a50b3e06e431c82dd0996) (q (ReplayFast.packedGroup 6 0x149c4c588048aff232c3aa855b11a21cc440084650afe01a22cfc0ed0fde193432d88cb034a064c034875511a215fc398459d9196145c29d8561010a064c44d806889ff18fc46842378c0608dc4f444b58aa21db2244c19910090d364028833069a21c2240c2c1122d00860aa802102ad0dde2e4881c85f3012426f8118853303ec32f80fc852f07442f9859e84ab0c6410789e280df0be414b809d11da1c8c1dc861701fa120403782548143072c050873e83eb034406686ad0e821d34487407980fa01e421640cb92de25ec17f80cb03ea1a82053c0a707de1224401427b80621eba0b1c09d06d600c428684cb0e4a269a09dc811059204a413d4073880615ac1f487b90f761f04142879908921b4c25a874706ee16740398163053204ec27f4317815e037c18b435f83a20d6c4db425386be037c129477583a227320ffc5b9054a100c0ff45d78b1e175c40843a5831a0e941f041fd80d607f237fc561089a158a0c4c36f074e1d9a09fc189027d15961d8891b102206a41f244e985aa198c2b283350dfe13a43ba85368dc7047c3714767863e0f741ef8195102119be4a883ad0cde26aa3b1c40b0b4d1d1629e84a48e6f068429e81a6850f22d4143471d8812174a2c3c37f0b0d1c0e0ca81a900d11ba60e8875a8dcb07e401c855f0d8a1ef40e382b505721d0236dc3730d8706841f046c1897e2262291c5170a46110a2edc0e70636252408b8045029e176a337c2130451199e20488ac8a9f00c416782e50e3623ec1cd854f0e1628bc49383990cbf01bc48042ef814a0bbc4d346579126183e263865a8c17019c3db42f78c660bdc2d0460588ca10aa2cdc28511f61934265846d01a210ec250859b060518060ca80688bf711940d485628baf150434645bd8812135421445999292044a042c561010a15722c3c315132115a62a889490ab5159e1aa82e081a7195406941fd8ca607f22b2c39d11fd0ed60e283b489671944259455f8b7a1cda174c36b05d112be19284ae89b3194451842a58ca20a921c5c32507150c1626c83048a9b0c6c2af44578632115a11bc35b046d02f626f80bc8a571534295446b8a9a11aa233c54d08cd15262a685488ac7159c45b45618ac622da2aec561116d156e2b488b6834b069445b41a9835222da0c7c18f116d064e0c988b6832b065445b45398a7222da28cc519116d145e28b88b68a2b145445b44d389a622da26bc4d7116d135626a88b68aaf157445b446388c622da232c465116d15562ab88b68aa7155445b453f8a7e22da2a0c541116d14f629e88b68a3b147445b45258a4a22da291c523116d118623088b68a43148445b419b833622da0cfc19f116d149e29388b68a3f154c45b44dd89ba22da282c51f116d06860d088b689b7136c45b4501881216aa275c5a312ea0c0a259c4b310420a92259c4bd146106461b8819083d70c840f544af922e082c275875e891f19a40dc44398f9223a41b6850d0c5d00d621c8227006a1ab2108c211128911fe16a87c68717068c1c5445990da062218bc3170c22053c18644558b9601243ee43d986d217cc0a4437980f2092a1a6c7830dca09e40948378865b14344fb4305881221da173c5990cb5059e18c83750dd20e8413683df0582059a170c2510fa50aa648b8116853b0b3c1a882e2851f1f0c49487bb144614d213dc05f067d09c61928031072a1e7c17f80c903e60ebc48d89170086045c1248243096216c40dd82bc84bb0dd4463423986ce0a720b4c31d0d6105861e288330e120e144b240d98db21622041c2850f32277a038c3a113b600ee1ef829f02d2020a01bc2dd0aee1c7c40e8999006e1e5411c4037903a26642b582dd0aee1c7c01b873f082a1c6c39088fb0d6a23bc401825e806f20744cc82dd0aee1c7c04d80370076241c38d825d0e4100de0fc856b059a00c43b383e905c2161c01b878d0f2e23ec3cc870710d620dc198816105221b6c06c403b815620740fc89990ad60b3416e85770e3e00c413886b511de1b3c1988a2104be22c42c3847b0ed209bc03887290bae111c363803b0cde1b043a285fa84e302ac40e89990ad60b742bb871f00621cac3df825f0e0611242c3847f0cb5097e0fc82cd00620c0c43581610662288414880710d85097640e88fb10d61e643b4829b03f20b34018830302c226642b582dd0aee1c7c35a88ef06622884458858708f601c42eb84470876197c27f423983f215ac1668031014a1bec39f88b90e0a0344066871b0e4210143cc86b50ea20a3c51080350d5d08062008409141e22b20c8c8f71062064437241a78aca22da0bbc4cf1125050e31d8056820b1a3c464405790322322016c87102ee220c1d3868b11060e9c016805707b21c7427981730886116422a81050f4a124449d80c3028602e41ef823907c1041644183a7005a015c1ec8173020a13742ad83df07c220443218326820b220c02b83d909e622dc082863b0c7e182a082c6010795015e4418057109218f44fd8105034e190430541a784f60974182410584e2232202bc8a111060e9c01681a7100a25e408288c90022080412f800d00ae0de409486e504e20684416420191920b741d38695116e068438e83df07c2183c22e844f02ae05642b4856502e6043411c4105874e25e442e82dd0c9a22842f4871d040220cc196863905ce22fc306891103a2) (ReplayFast.packedGroup 6 0xada0c9c25308ae0c740c9881107a20c4215bc0e3060e0964034428d848a232a129c481095d086e18e821b07c5091631383ad04b1086e4dc881083c3245c18e838b048a044a0ebc3b31009048e0918786834713bc2a4416989ba2282007c31d041e1fdc00781690485003e00781698086259a007c00f062e0792007c967034601ac12981bb041e0c740b48363072a0eb400781d703c218ec12a831d08ae0e4c05c8119040613720f0c7f704aa1154322889310e222fc42488ad114220cc167834f11820a3440280ab112226c2007c20f063a0d8c0b483ad061e037c1ca89670346019403582530fee095422a800d001e009c01181e1007e046410d8623087e1104233841b09ba155c0a9828d912621c445f8849115a232c4508833100a0b3c4d885ff0acd086e107814484071a444654193863a090c2578183808625c20b5c491089618fc1fe412d89a61d12095c1a5032601a206ec1e9001901ce01886930d3206e4465874d117e037431d88a101da04b43f784b10aa2135c4498801115a0fa432d846d0f861eec03982e7125223a422480950152120c1af880509ee20cc0c1819b0ffa055433d885d05a204ac4f4412d82d620141ae80dd0e9a1a4c46581b90d3203b405487ef0436060c42e828d040622b425b82b70b3a04b44f485230cf50ade0c1885d01ba1a4c46581b90062196c3e18725125213dc3e8867b10e227a41db84f4851b22fc01888931002131c1f4865b05ce1f0c31a892a843703b43f7816b100a02a406e874d117e1a4c46581b90d3200c413583970e46236c48287bb0436224c400860e843700c410d865b096e22b429e8a33035a1a1c157824d00d1086e2d888d10e62086c27b852311b2199c3da421b8cf614c410d855d0ab615040d2806884372614232860d00d217842a0868682d703743a688bf0d26232c0dc86990c76149c450867b01da17a43f7819b0ac2156c2a0853d0a7622b44f484b706b6074418985b111a21cc44008531024b119403440dd8e9a22fc34988cb03721a641a380dd012a04940b5838f0a4e0df4419887103a20b3c312871b050a18ec45080ed0fde066c2b085330a7a22b425b893f057a0324398887b100105ae06e81b9100a02a4524412581ba1a6409288050152027445084dd0fdd04961a3874d117e06e41c7837d106621c40e882cf02d503763a688bf03721a6401880dd04360b1446d87bb0cb62004092874d01ba086c0dc88bf058a1a6434988cb051a14cc29e853b115a110c15b8a48858b1f441cb887106f620ca15bc0310e361c8c46d8285120a1eec4c689af04ee196c200889307ce16c42308428851b1a640dc80dd0a461a4c46583c5010a1584343868b0dfa0bc4157855884371a640dc85230d26232c258821b084215842ae828d0886292434988cb0d3203b425b87ef115a064c51984f90eb10a36230863b0b3e224a10dc4b1010a14f429d88ad088612fc23187ef034a156a06ec74d0d26232c0dc869900620374135837b030621c442e87d111b61eec096865b096218ec45080ed096e131c3f788ad1126080e29e81ad0dfa28ca0d6c1a508ca158a096c5b111a21cc440087b50c32083c204814481bb0d1c3a688bf0d26232c0dc8699078a00c416e883303a20e5c38d88db11f61e643dd80dd100a0e44096839511d60bc442e82cd0f3e0bfc0b580c903e606b415e85b111a218642d441ad806219640d688ad0a7a1a1c25386130c32100437841ad90ba0fe425b84bd0fde228444981a50a0a067e232855a825b00c40cf40dd825a1d3445f8833072e236c3dd871b050a23ec0e883470d26232c0dc869900620df443882cf02d603740cfca330f5222b446883490cb505ae3a6869909620af440081258aa2136c16240dd859e1a640dc8527087e1d3434988cb006205ac456819f0ac2156c2998541024a1194449880101b904961ca82cf043200c437e846900d22174208828d04361e7c17f87ef019201240888125015a02d4450800d096e26340d682bd0b2e080a0cfc395033e066c37e87ef0e1621720b5c53d0ac20214343816b0c3601a2096c74d117e20cc1cb88db0f7623843a1872111de1ad40e883470d26232c0dc86990062207439882b70cb60574258802b066e0e5409683cd0a4e05f42b084218a7a22b41a4c4b714910cde45f8a330f5222b420785d10ce20a941f3842f112504b61e282dd0722207441982b7117e0e5c39086b503a21cc411181f311c21d0c1a3839506920cdc1e6812d0c321ec40be85a90cf2156c21085d28e9b18e40dc4349872a0b7441988eb0692281c42e46dd838a171415e457f834e15842a8846889eb1a4c46586990a761d3211bc2f11465060e2bf883305ea1a4c34c81b9119618ec450883d100a0e3c293867b046e14ec0c184f50d26232c1e2874d0dba1a1a3b6c0ed14911d36349873f8d16232a162c2c50fdd197e30c88ca8b2b07cc2d886130b2a16a2256c501095a07cc064827a8b3f131c450457f8afe22b446d87bb0e3623ec32686930d321a5c0dc88cb0a7a28cc3438395055e1dec064859f0a0a228407687ef09ae12a2301c56b117d167e465853d0eaa167c32d84b1010a1de42b0459f91a2200426a88128aff236c3dd864d09261a643498697037218ec45084b708da03b432d87ef0eaa20042a886030c9a196c465859f0ac215042bf460389ee))))) (q (q (q (ReplayFast.packedGroup 6 0x4c002869d0e921be40ea80a505be0fcc22380dc86c7269c4504361919218e418e43378c7e228218ec7ef0b76193418e87b9134e228419b887e86bf16ec359435d863a1ee21adc7990f7219343e743378fde1a5c30181231106206425f84cf0d2a0cbe45681b5112503e636280c112f903de38380f901ee004c4ad82910e810c763cc83178ed222fa187c5650ecd053e0a783dc860f278415941978c6211dc238846f032e1af20fdc39903f6206a173c8a91082215c2708816847b135429e85fa843f1924440421d8bc216bc38e85a8840318543aa866903720c1c0f981f90b6208743aa8a450c7e228425b864d043e20642d585a90d2a0f1c30c840111060c3c18b82010fde0b9c2a8823d08850c5e3bb892911ce0c463208848861f220c43883a70d1614cc29d898d08861ddc17386bb0c821fbc42480a505e10c260688995110d0c1e30a81f303f217141b042f181a212e407e42ed88da034438584b90f89036e49a86b901b610d42ba86830f02225c24d853685cf154409583f508c210cc2b18541098908f629d823c85c3194c4ce42c5859e0d444f642b7864a0ac2159c0c704a61a2a158c94907c5045616a839d02290aa647888328033170c26483e911d211244fe801909050a8622f81a6851b0dc441942538a822042128c2f10d161a240b988c50689060e0c1868a84931c34419405d86e2017211ec5fb104908de1d387f1120508d6192822f122e0ebc16083dc82eb0f7c1f283c302ea0a840344231870e20ca117c3df07ca0ec4408422792e621c210dc371070e21ca107c4d30949082e1aa866313a209443714207806224920f4c2cf0db9078617d87bb11d2133c052832883b71a1c34483b10a91070e43a80a5134e0bbc3dd81c311d22904433871111c9076623084428383120421b41b589aa14f451985fb123506962a889490231032e2e0864d03f21da44468a1f080a1d2c06586a112de0a6c0e083030dce07d2092c7030ac2156c2a081248327119411b4183835a0bc20b5c16b0ab505a629984b2803318c423885f109f5004e009801904490426284856b0b06200c336810909f5001e408823d000d04e61d383e112f228cc078c81101e2150409c413f8566089a091c64d0b7624cc090c64d0b7624c2084c2d91111041e284877e80cb11b42a88065008a00a44848118820725242a885db07be0f941d683ab029e021c0d6895d0ab500ee01d83dc807f083c2e5803e81d7174c3b140e783e61e9c107405189ba1662027c051009e0b5417040dd888a19d2063c0c70c020f8a063c1a907c502f61f183dd03420e4a058c4b90be622ca01fc3190756053c40887fe805301a426281a50c0a045c200896c8047048408e8936801f1a644418009863a002409f8123047a041c0c1400982460c7401f800901ce03ac0b4832f0de5002609180230326037c00486f30012008c0c980df02460374011838b063a048c0c980df00122144063800f081e00fc05e88110492173c215846b087a094c1014009818e008c007840f007e0c7405e8811005211d40918009036a076c08480b103c20e2c1d489e10562187c21f83ff08d610aa058c03f063a02f440880c70046064c08180b08213048c0ed803f063a02f4408822f0491031e01f831d017a20441248123001e04240ed85cf063a048c01189490232064c06f802908ea04240ec80c7063a252408c821b08ae053c0a6819e8213048c011831d1292046401384990325008e01f831d021228b401141098246076c084803f063a02f44088249001e173c2a880b187c60eb41014023821200fc18e80bd102209240078123001a25c40f48023084e173a01fc12304560c74105891701620c1c1f14023804600fa058c20b122e02c422b41b3875a232a058c12302d20bb405883a1075a009c18e822b0462081c0d985070f1e048c1768639072506ce1058917063a23c402b40b1863a048c105891704560f8a014c029114206cc3898123063a02c4013816901c620440348249060e09620d9c123063a06cc4e288de817b0eac18840b181620032014c00f02460c7411a854d005222843be80bd05520a3410142a9801e153420784df08562524232814f0435064e18e8192851b0c741d688ba817b0c743be84df0246214421180bd04060eb424b40bd863a2524246855a8053103c01480271142137c05e8245071610ac226846a846b08d44504253875a0c7434583e30a92252211ac253016208d40064253801e048c0f485ce848b252426e8118846b048c0ed822e8163037c0588168845f173c00741938ebe0aa20b4c31d0ebe245c087413f82460c741178043029e0c22091c123115a0a3412982b7063a08d408b869109ad048e12288cb02460c741298193056e08d408782c505a20c341d0820710e2224c09f83170cc1048e129831d03260adc11a810f040e082c091413f900a198c007819303e60c7415b8253046a045c2588457021e0b1418683d1049616c40b4846d061e1bbc39a8095029e01ac1ca8347078a03d417386330ae615c408a83350242047409f824f0d1e20cc1c388c8827f1b2435b89370bf21bd4285813f04ad0c3e20186510ee21e7426c867f0b450b9e23686510a8a1e6c36382cf109105a611a831d04a60adc08b82c502d108d60c98253063a010c11a897085a301242ef42c5848a080a15bc1930416) (q (ReplayFast.packedGroup 6 0x3c436d40b788ea29244388091063e212418c885d059a00c41e280070fde04dc4648353016e0254172871b0e4623ec1dc839b0d2a206429081a101ca22b406884bf0e160e6414c40b791921a5443888c9016e024418f884906a6001c3f785210342015c41988c90632217418f884901ca04b426d8125146a265c45f86d9029104b645684bf106604b4464414b89b604b644982970521039626980b98a7a158205bc09105860e1434a85210342056402980b5927a2062048c883001f001c3f780ed1495001e0038323064a064a003c007016e2124039888301221a544648389000e02dc42480731106003c048c007016e212403988830122078c0488007016e212403988830012217416681990172228405a80ad012a0d1c1c4814d02960dcc17288c910e21c6c47d80e511260b442a880c9005e232c09282c10561039603988830012217416682e511b61eec018800d0822131c287865b041220642d8853104b216ac034840b01ca15040bd4091800e02dc42480731106002442e82cd012a02441a3838907a20b94464871b11f609c440c4091800e02dc42480731106024446482351031024600380b7109201cc4418009033200c405c88a10a4e08d406388c10c7219ec0ba8709117e17a416881d10c0e224a003c12d1106066400388c90712024429388c107be05540b888108123001c464812d11060e24007c2350405001e0968883000e20cc38483850e4d001e34a800710920da4135812d1106002442e86690332003c25884dd09ae12d445088ad1126102c0088819143202443228235096a224c004885d059a08640cd8259056220441608541034e1a3423489e5087e113c31083770b19066e1e8891b00861844121824b019207cc2d886a70b910246166864d03760b8c15e871b0b6216e447d85ab03e608ac17f83950179001e09688830332077c1c089c303ce07940038726801f003c45f8311001e22fc039888303320e2c31c863f1192228400886951032158448d82530561003e048807311060b74007819b0232010c0208577096a044c12d83890c8a14840b54091801e066c08c80430082044c424884503be075c17989a9012207920ebc3811425003e00788a103ae0926321884883af003c45081d710ba15dc03988830332264c17c80c91002224c19d87b90f8623ec494877b072a09244198a490dd22322124c3850f59075e00486430327220c0398848801f15dc0c981130232032402488011126075c007885c83af0704039833b110613043dc81d111f620cc384877b070a238a0e0c6951089064e0cc8183910604b60398a4c8243103425540c783820972050c0af0fd501de1418832802701dc050801309ae16ec32681210a7a031c3b487a10e5e060c16a8a330d0e0e541578a27025603242b184a7081a04b40da819310c5060e29e81f90491031e06381d70e2904b605080770026135c090853d14661a1c157812b0ac60e540fc85bb0c9a0bd41e282df0e5623ec36787b90b46100409684a7114203941e081830cad0b7e29e8a270192129c206819310e1075e0508013024201dc2dd864d05be1a5c0eb42df8a7a135c0fc82d5049312a425280c9080213aa111c3951465075e05080130242220c51983a710e1075645f863900ad048609081238c7a015a090c849018f031c465868f0432075446440c780ee0284166801309ae07e4326853d018e0d2c1ca868a818f14f42dd872b0d9e168c20084a4811b045c046811880cf019c1d8860b018d038619087528027004c50980e0802722b400980e1044601dc05089490c9a16ec0fc8121112621242a883210c7e228425b865b02461ee43dd863311f623a418180c90226025405b81d6844701dc05089490026038442488bf06421da43cd881908921d4c124401381c222b432685bb03f204840508077112601cc2a888831292004c11188a0802716ec03b80f50c9a07e40908013052318fc45f422380e6220c16685bb0c9a0ba425b8011100a196c11187b9106623ec1c2886b072a0f8415f81251031088e1b4895681c30384464401383f21da40e687a112521cbc38380130e750386456863b01c21d5445f41d58c76228401b8639117d073e1ba833e8243100c4d082a481c315ac09184b71141028605084bb115a038405084c3066d038605084c311421a4405086950d3212ec26680770b76193409080c901ca03840ea84050e96073c39586cf062d073e0fc85bb0c9a0c0c368896f0f421e6c45f87070892073c11280170ce107560fc85a30f421cbc383830305fa09ec0ea82d5072a088c321883a84471a2c2a18689044623144c042238c7621ca090c0a1099a12c403b81f90b7619344cd85a30f421cbc38388bf01ea16ec32181211091075607a88c30242190c426412183f222e40e680138026097a07bc2230dce0a4415d40a181421a543aa40dd900a0e0442440a186ba0d7a03bc7ef00ee07e42dd864d01a212fc1ad86d70da101de18e87ef0b76193403b89a7066d01de3f78361063a15dc0fc85bb0c9a1ee43e187bb0f8223ec3cc89290f921b4c50f86d10242168c4d2862b0ae601dc26784050e961a84050831080ef16ec0fc870701f20a4406686bb00ee10143a587510d421abc019801312b101de14880cd0e0e1aec0fc85bb0abe1b9403b80f705760f242ec4077807201d403b85d9083e) (ReplayFast.packedGroup 6 0x1d12057c007100a027c26582fb07d21eec4748329091617a427b850d144a2322024c0bd007e060c18f8015114221c431e88c90cba02d405780bb03ca00341048641048e0124419837f061e015a05ac63d1192252418f88a10fd612d441986410093224c2638007100a22fc400832c807f00fc43840158092232c348804911961a3c4648a47114201244658871000e201400a87ef0d1e232405a8054802b21c4010804911960e7416a88a10306001c4028949064a0054424835101521e7c17280c911b60b443dd80b8802b0054456804900420bd406c84d703060c944a4817505a2048206cc0d903050056024801503062284010887105aa01244658663073a03943f783251292001c402835101521e7c07380c90b720b4444940e79142008443882d50092232c331846d096e193432d87b9087615ac0ea40e588da12dc32682ed0b3618dc3dc85910cb503661c18056818b001c402882905d2236c45687bb036a02e628788928093012405c81c0817b18f41e540b9914201242618007100a140c43880210c9a0d4405487250d2a196c46480b58c722342024c0211142060c4388007100a086402480b50fde132c05e884900aa16e444980b9036a22b205ec31f07060c3a05cc46d013e0b541a881d307f2249c0c0817f073225dc48c40b5914201240c180210c9a21c4003880512920c9411a803f07062124414871b11b623ec14287bb0a1e224c0da82d1115a032425b846d04f61f54250404990e2008416a82f51142060c00388051192197405a85b9112606d445680b90fde2524192804905a2154404680bd0a8203ca05ec9490bf6246c15b85611016175a05cc8790b361d8205ac8c9030621c401082d511420f140038805016a212402a801105d21fbc456894909ae02e205ac8a1000e2014464850d10e219741ac818300420b5418f80b5146622b405b87ef12920ac412c88110bae150421f880b0afd02de04f8592816b0c7c187837f106622840038805123602d4456823d1126131c196808e816b001c402850d0c9a11b432088bf01b215ac354408f8c8222fa02ac031011d0086450885d0306008431c88c90d2a024440c402190e2060c00487ef000e201401080550122232c323808f0029024618c83ad060d023e4b9805b91ba269a02ac183004222fc4388319007e001c40280090fde027c265850304061a5428883ad1322232430986b106160e0c32480e71092085c3cd403f800e20141a883591089008618c880111a200fc358400f89a612a2003c00f119622ac0078007002b048c4244007878a005400387ef00aa23241c4808f0342149c50c81e3130e18e41f28871117e0b0c4088709117a05c40bc889302ae00840d3846100b5023e007820280ab2064007c015000e1fbc09b800f00aa22840768883011e212401880a514320584117887104d60d3c1c482cf125a232438d88db0d2a004447d87bb01220d8c42e85b10a9e22b429e87370ac21354449850f0a620acc1ca891b05fe07cc51c408f802a003c00387ef00aa22840768883070208ba02ac47500aa292c4414055802a015450c887080ab18ec464800f002a001c3f7832b0cba01541358357011e0e044248031059e1a5429080e5115a12fc048885d01a202d41ca83d1123628143cf872911f6025446d87330f72239c19a865b0376046c2d8837902a502d600a863b0656232402a826b011e0e0400387ef10921a54290800f01ca22b425f8357017a20442a0814b0ac102461d6868b04a602f2047c00f002a08ba02ac01502c1003e00788c9091e2844441400f801e005444189ab07120ebc0f14015800e1fbc048831f0632212442e8031059a02dc45080b511920e2400a83d71356068410180c5132e19ec31c88bf11a20d8c177868b0f7207444f48533050a150c39e88ac802b024405a88c9071203c4438831f1092001c3f780b71142029418c885d059a0f1409b801507c2204416482c10e120d3c491854f0e3622b447d852f00b2232c1018663073a00bc29f83350192245200ac091016a23241c480f110e2001c3f780b71142132c18f884900620c6442e8137072a015446583c30406198c293867b0c7217a445f81e11126005445684d50ac214fc29c806913d20aac157834f029216b200ac0a5059a11b400a872d0c6e15b42724055812202d4464838901e221c418f8849000e1fbc05b88a1014a132c18c885d059a00c41e2813712360ec4062867b0c72023c2f488bf00a601540f088330c1a224c1a787750bc2153c0a485b10f4622b2062c4cb006213dc29385290a36110c2ea8639117e070c2d8880111a21ed430c840903b5023e33d863902ae056404780c5026a09a40f840b581e221c4048831f1092001c3f780b71142029418c885d059a00c41e2813700220d4c38b86950a9e1c6c46d81a1103222b429787bb0e6e14f44d385610b6213544008125016a0f3c5194125859208ec23489e5089e163205ac65d07c202d41ca807d0eae0cd2078c09106e602dc450831f109200c418c80070fde03c44648125074a04b41eb83a700be080c293867b0c7217a445f81e11126011c23280890ab6069c02984d503e2152a096c37306560f1436183e1040600b433d8147039d04961b9813a81e30dcc34a8819034204e205bc0910632001c05b83730c76232434a88190a4206841d3897901ca))) (q (ReplayFast.packedGroup 6 0x1934003881d134e00563208614801f1934003881d1142132c04f86951032003c3b087b9076614b445680b51125003e45088190d2a143404f864d01da220c003881d099623ec32088bf0c2a02dc4d388ad0f861eec29e86bb0e0e23a43e486a3001e185c4a0848510ce122c4c488f90c5e160436c80f6801f0d64006c4d110e1001e00a87ef007a23243b6803d119218f400a87ef001e0034441825510ba193401e88c906ea0cac0038849059a0094101802d074e073c33d82370d16240c31d863909e205cc0d182c3114214ac22d828b037608fc11682ef0a022002012c00f001a220c12a885d10920b3400a87ef000e201404e864d007a23241ba863b1142132c01f8041072a0e8c02f87030592012433d863909ee22fc012889305f60fa44514025914200543f7864d001a172c0238465011200942de804300f1012601e88c90c7622842f4800f001a095442e82cd002a1fbc326803d11920dd431c88bf027a078444985cb0f46169c021c8ad08020bb2020c03d1192003c31d88a1109200543f7800d04aa21743268375008217a431c88bf067a04f42f181e11126172c2d4820d04ce1c0c4a64041802a1fbc01e88c9001e18ec45084cb001a095442e8375000e201433d86390a460cf445f82650bca0984381883307be0f841b38775046609044008501028900fe007803d1192220c1ba800d065600b41d3867b0f52148a01ec015007a1fba00ac00f002a212431e803f11910056006800f00e6220c1928041119220641d38695132e0aca006c00d1192291c00688c9002a1fbc020c00f00e6031c441400d802a1fbc020884900e6220c004885d001a001c402836b0086052445f82cd001e1a3c46583a70d2a28cc12c8949056e031420788110bae22841fb8541087e13742348562808700543f78041109201cc4418325001e06444194041801e00543f7803f86461a3c465848f11060dbc34a830e801b19a400a87ef007e2124144800f0bd20f141b786410db220cc38480a103d60774006403f802a1fbc003880500e6220c004885d059a00fc2dc84ff112622841748695115a06d440c403f802a1fbc0398883064a003c34788cb074e00fc2f986950e120ac201fc00f00e6220c34788cb074e00543f7800910ba0b34003880506d6192445f803f11da236c34a87bb1466031432d88ad081e228425e83f7112500fe03988830d1e232c0038805012a02a44508695001e0e9c00a87ef064a0914158804304a2204200ac015119200f60078007100a1a5c34a88190d1e220c0c483a714662124456836b012212fc0038805013a003c195885d11da0fe4068806f0e3623ec13d4015801e0054465863b114203b44418375074e1a7a00ac0f50c92003c00388050c7618f431c88a1109222fc34988d1013e220c4d3816706ea1ee43e1885d11f624a434882cd10de08e4419805d0e0625341ca81fd00bd003e0078695119218ec00a400f8306003c42e809102860052007c0150492060c00a800f012a001c402809d0fde252419282f9048a010401e805109ba0e2c16e86ab07260b0c1f1891b00ad00f64a484dd0a0a05aa007c871000e20141a882d5002a060c00787ef02860b9438d88fb05ba00f413882b6807b08d44a484dd058620441c985410a0a1582007c87105aa001c402835105ca1c8c1dc871b11f6193400a839b007a232c01f800f115a1c2c06881d3072a0c0c07e817d030201241cc86ae809307cc45688db0f76196c465871b050a00543a880490a66128c20b8597080d01262d8868d0092158426d8893081616e42d540498a2a147422184ff0c31003e29e800f0192088c3cf403f8306133c25f832e807b0054010c67d028500560c183c510e2001c40282191142008432682d5002a00fc424835101520b9438d872311f614bc1428935120a012405884cb00aa0e6c276803d00da0164331839d0c9e0fe427485950d0501661e288cb0d36265c41a87d7115a1b34035805880db0b541cc82ff052a0454199869b0c5a19943eb8513086900f616a80a906a20b9438d88fb0c9a0e6c04580550e46241400185030daa06143ec81410832005c0368919007a07ec35f40b1807e2124450887100420b54003880501520d44172871b11f600540c187ef01721a4416288cb115a08d44cb80b1077d02e60c187ef064a00fc42488a110e2008416a8007100a02a41a882e511b61eec39189050e3623ec00a864d017222b425b846d04ee13b432d85130176232c11a899701620aca05dc52f11f6198c1ce864f005e045444b8295036203542bc85dd01b502e63f7803f10922284438802105aa001c40280a906a20b9438d852f11f600540c18219092602e44658663073a193c0178115066a0a54479811d023e11ca05cc235146602c61e882708093008401f884910e2001c40282d51142060c1e2866905d21a5400888ad00ae14f402487ef129202be26b8560809300fc42488a110e2008416a8007100a02a41a882e511c21f3432e850d0cea17a4334805705d222b432686950e46241438d88fb002a060c265805501160e6c276848b020e16c41f3857d117e06d44138531112620cc02c80a30bde17dc03588e503f61aba01fc641004201243f78007100a228405e803f03060c7c00a864d10e222fc05788930c7a232432e868f11960c3c1bf8833016222b405ac40909aa) (q (ReplayFast.packedGroup 6 0x1cfa0c7c7db0fbe0e343f041518852275c2184135864a12241f2402982a200a40f7813482e3059c33d4097808e055a002c097014a0a9c42181cb0c6a0014243851307e101060ab80410681042e28689ca80b3073408589ac807b00f42208059067a05c4098418d827e20ba0c5c94701661242047c4f7011e02ca0c4c65f02c216bc07d840a826f1584042818900d103fe07f80f6804b04dc0124131826e04c2099c137026505460a8880482af055c402415582aa20120c4c18f10090616293880483031494402417f8a3220120bcc18d1009011e023880482eb0674402417386e620120b3c389100902b6056880482cb14a4402412f825e2012094c1291009058634388ca82b31a3446541538a82232a0a6c61b1195052e1d888ca82930ebc4654147877a232a0a2c3c71195050e34288ca827f0edc465402386aa008a09ec479032d04ee0e6825e809f0d540274079897e01e209cc5fd0439020e3288082825b19440ff412b86d20ed2092c64d136903c632a80f082070c6c08141238c520bda090c4cf0bb100de0038036823b02a447e411b946e022a08ac5510bb5044e2a881ac80cb0a340324109800e1cc2083c0070e3d03fe03e845081fb27a433d8231032500ee18a822900760c3207dc53d119503e604e899e816b0d1c166864d0cb60af43e181c5125202d207bc159100903be1a780ee81e30b3410080a501a212e437d8221127103be48387910c9d03b610a85e681cf146c40240e586d21f8a070c2130b51002e00580ef131d02be29c80ae818b132c360405b80b60a9a046c0c5134e1f0c494808d1091032e41f889d1132205406540db9216089a06cc1c90b99035e41c885510a6203c2da84c70db9035641c885510ae16d44e784b70579034e41c89cb10ad033626b853f0499008e19989d1049e008a065c1d10c9612fc4de82ef1491031e2d986491345030e05284b908da035c3f64073801a212403980c2818b170404540c39092232400888a0818300c448f40bb8186201205cc0310d950236054823880c7023403140b78d56044a016c02d088502d64148015802a2012059c521100902c64a581a68147068440240a190e2073414e409986ca0f82049c31b04620aa448b83a9007e0f72048c2af0255023e0e485f306da0b4a045c007103901e6326818a80eb086c4194071850e20ca037c26b0c1501b6467883280cf2534419406591ee20ca02ec26b03d901661a1883280af09ac16d4053877620ca028c6a5106501261358806808f014c419404384fa20ca020c279106500fe15f8832807b09844194039850220ca01ac26b0c1900ce13582ca805b18244194029851620ca012c26b072500661638832802b0e14419400f86fe20ca006c8a1001a18f41e5800f098e12dc44988ad1392220c0da8056801f0a243f783cb002a1eec22488e90f720a14464864100ae001c40e8615117e2524190801901c2019c42e88330c9a003c36c81c90e1a224c48e858b036a15441f383ef115a019401480d312360f1c2a340159192001c40e88190372220c00c885d0c9a005432d40198642001c4a480e100ce20cc18083ad128a254445682b1053e0d1c1c0836f100a21c4286865d0c82192c003881d117e185436c81c913ee024c169889307ce1dbc2a88028801b162445080ed1106003442e831500320094419837f10320eb44aa803b128900960768883005a027c0128804805b09ac0768883062a001c40e84cb10320eb44aa8945042203241098033005a1dbc37080fd01f600e40be8893006a20140c281b5115a192c236882b093d00d618a8007070202cc1ed8793059601ec305864103da2332019c945062a25541b78070805b132c01688050872190436c402d81da220c012c3810cde206200cc8a1000e20742dd8649134e1eec22480190e1a023a00cc833114203b4441800d10ba161c40c400d9142001c40e84cb0c9a00342dd89a70f721eec012808f089223a400c83e902110096003881d004a19340fc85bb134e1ee447d8a1f0f861c1c35d87990026132c016834b141a0bf416b85a101a2033420280f90e960a4c01986a0805b001c40e80250c9a07e42dd89a70f7223ec3e187070d761e64142801309960a6c01680d1019a00cc065808e806703b445380c100ea0aea016c1f9143e0c0c16b802d132a258c35040258c9a07e42dd89a70f7223ec50f87c30e0e1aec3cc82850026132c0128035044a1b9c4b0803303ea289c181896f005900d60fc8a1f038e06f4350874b006a283417e85a101a2101201ac1bd03f2287c0e386a1053600b418180cd0e820ae401a402d85361ce43a580ed0c660b542d084050e7a1a040b2839e804b07e401c855f0dca1b143de81c7144e0ae415a88f501fe1ab2006c669001a015a007c64d000e207445f86d91369003645080250f7223ec142800f115a1cf429980ed1106003441a400f9142132c003881d001e00943e186bb100a00b44498039007e29143e086d30f7623a438387b911f603b444183810d2a068429e803d07d6028c20f84f7054100fe04c87f2807b03b4441853d001a001c40e80390c9a132c01e806b123628ca01ec7cb072a03fc1f088f9027d003616a800c805b03b4441864d000e20742658411005a22b434a81b4805b1f0c35d87b9050a03440fb874705ae0b6420383090e960bc401986a0804b) (ReplayFast.packedGroup 6 0x1c420685a50311022631d81610c2601e2042c0ad10aa20e4429835103c101e620580c1114201e44a9865a80f30b543dc87c311f624a417f874f03e6203400985aa80bb18ec1ca853301f6227c0a1805d10aa27a44e080d280bb18ec026c8a110e20b540608003096e196c3dc87c311f60a1449482ff131a1d3c0f98401101a0d2c2d7400390e20b5406080f500d6205c42080a1039a0d44054871b0e460af44df879f11f6000c258888b083a131423280890ab6013427b814102b6116202bc18500ad0116258819f02ed003e003800e8077011c04b894b01ed00761ef83dd032a06aa007c8c9011600740078183008a0644007801d008a22fc0c1803b0a6603ec0e485c10be622b425f864b137a196c3dc87c30f760a14494844904c625ac4248631062a24ba022c183117e00ec39f88bf0a6603ec43085c110ba22b425f80d10cb61ee43dd82850892127c318896a80770e5443e81b3021e00ec00f81c90b8217cc4de806b10ba193402280790cb6212445687bb001a134c0478084807706cc07d8861072a07242e085f309fa196c4de87b911f6217438588ac803b022c0078183003a06440c1800f003a00ec42488bf0306003c00e81b302a60d9403380fb039a0dac04e82eb11b61eec27e80b8803b22fc0c1801d0e7e21740a9836501f6017403fc84900c3190c006405d80ce17040e6836b059a13f415e401d917e060c42e810f00d621f41ca85c1078a193400e801f0cb61ee43e188fb0e0e0174438401d8c9a0e542e080fb09fa196c3dc87c311f60a14383801d00bb0b541cd841d0576253c3e5401f896217ec0bb401d8a6603ec43484bf01a2234a007c8c90fde022c0c1894900c2003c02e801d10ba0c6c01283e3045227c414f80e300d201fc00680bf0489007602e806103062524007801f003a0c6c06e83de803f22fc0e485c1030625242f983690fea0c4c27b84b10ac203ec42e801f12a6228200ec01d10710176007805d030502b640787db063625240794061801e01843f74067814600541f0406183060174030819110b901864a4815306ca0f8c18d885c80bb06cc42e400f9192022c007806100ce1fbc45f818300ba092426e89490b820f6409589b3002e13dc2ad856101f6227c4568443097a1184449405d801a0172033c00f0fde22fc32685c1072a060c43e810f00d60114124810f0be62284092889308ca01cc2b44061801e1fbc0c188bf039217042f982f5003a017426e818b07ce162c3cb892901ca212202ec8bf109217042f982cd02560da4270805908fa2282022c1c90be60b343ad812b06d21c6c390866b10e2016447d852f11de0cd4222841d0ef617b40af84e7126d003e00788c88073110c00bc65f105d003e0c180170fde003c4a4832103ad005e04580ad00ce060c45f801710920dac27084b100720d940ca8153008900e645f8067030602b406f82f5002e21241f1832707c20a3405088710e3613740228153007101160ac85610c26147428a80130087197c22140398f320f841a384e10c9a03ec44f88ad097a224c01c856b111a125423f403987c2017423280450ad2022428e80430072077c22140178b8219341e2839510fa043c035884906d60b3405088710e361c8432e88fb0a5e1ad447783350666206c3bd841d023e057c0d8806111f20aec387815d04ae005c0f640ad8116019c0c188bf015a037c05a836502a62124039856106d612c427040df92921fba05ac3e1114221242e083c50216004405a84b10ac203ec45640ad8306043c42488a1117e1fbc28683c501520dac00881eb112601be232856880cf0bd4033800d03060bd403388bf01160054051806f07c20d940a9884900e615841a684b1111d01be00a80a305ea21f40a5810f02920d941f2832700e6015e02380f7012e02b408681af026d00964a4831b03660f8c1ef802500de235402b814f01be04c20aac10f037500ee007803a8223054c0bd40f3837202de1b281530321007e05980a309ba251c18d818b0ab609142258425003d0176034804b828a20ba00ec7190146221419082f3032e02dc1ef805d00960074079406380fe018a033c183014600543218111064e019c0ea83e4822302cc0c180a309ba251c0d6818b0ab60554212811080db0c6c03641ed8bd6257a0f5c0310b7e131c43241e7948e212a09fc55b0a4605442e8865e80af063409f80570689079626581e3839a170405c87c3051e24a42f48a00812303ec0d0856101221cfa0a3c14d028d07860e685c107d2131c10388470579077e32f85e68223158408880fb0f650776018876502ee236c3dd852c83b7028c43e817307bd075e1f283df03ab052c1b24129812a0552020c129008106b605984dd128e06b20e9c68f10f9073e39f83e102a60d92097c87d025e0cfa0e3c4d501f612b20d2c87d105d016e018805a815f145c4a480ae82e306140b8414f913e064200ec07f003902de4a48551016e069201dc1b3007501b6036817902ea0d940a741c38592043a02bc0570615068e26b81a2838306cc41741bd81f61cfa0ddc82f07c6051401941b983660f8a0dac0310cb506b60c5882301ed068e07d856282a3114c0a84023873a008a0a3c147105d068607d8160833b03ec107419b85aa01e20ccc27f098e1f920cbc0a30e320f92087c14b029201a2079c119021e135c07941918366)))) (q (q (ReplayFast.packedGroup 6 0xe7444b8023009e082c2bd8001003500d645f808b009a0d9c27084b7115a102405481090fc61c8447785ed0dd61c6c29788fb09620b34025894903a2000c3fd805904ea0f9c1f6802310e20dd402b80350a4604e40f9881b10b21c1202bc3750cf603342918265094a154c4e3400f917e18ec007404d9092000c34788bf0116013446480438c76010a026c0030d26022c02588831192059c0c28171149200d62f48219117e0744001864708ea181c44981030ad201bc42e800f08c200d430e8871069e03bc27081f3096e04e4456404b8d22000a022c8ab0005002e00a804d0032015c1b2400380061a542c4800a803b197c2d4400b90fe007442488bf0116170400181cd0016228201bc0a90b6e1cec20a871b0e461c8447d89050d6a23bc053813a803b00744644029802a01b200ec01d0116228445f8849003e1fba00ec01d008a122445f808b0b82086401b8015000622840838849098606d40f187bb012a02ac04d88e90892081423d848307da012c33b80e702ca110c0148016809703f433d84e30bd215bc2c24045803a00dc049800f117d00a601b801d002a21f40a5810f06ca011c014400f9142003c424403780061a542c48849006e0f2c0014037806e042445f81d1008a000a01bc8bf0c7600dc04580438fde007c4504037803a1224021863b114222fc001801d006e059c04584c303c602e404a87c312520e34438887d002e012c1f08033025e110c03d816501ed00de00180370795015e087817907bd01361ee804d07c900de31e8036809b05d4087403780060f2c0458849117e00dc00f8a48806f00dc3f7404990fa05cc0d2873f07be0f740b681aa808b002c5244037806e02f40014037917e000c01b808b109207242d9800b14920f2a01bc01d0912001c00188bf109200dc0d9831b0796059c1ef403790ba011401b8a48808b16cc2b581d104e6011425884bb10ba0f6440f88af03f20b84380871b0f1a0cc4483826f114901160e886490b66031c32d82bd0be61f0c137881f093a217a021c489064a059c1ef81c30269007e05281e4803b220c34c8002801f00dc42e400b898602a428189f50369000e003800b001e060c00e838302ce0dd44388003037a007c0c881c102a604243b980430fde0c2c15680490e0601a402280568087060c007801f0322054c0e0800b129206e41518069010e010c0c18949001e00741c18849117e003c0c1801d06ea21c4167823103a2002c00f81b90322054c0e082a300d2021c0848613000606f41a38625057a1c6c39084b10f3223bc2ad8523002e103c10f8671027e104c449404389ba14142ad401f801e18ec00f8183001e00741c18003037a0dd4438804d0461007e007863b0306002c001800f0fde25241f1801d0706042445f81bd06ea059c118805d00f2055442480371141000e45f800f030600741ba838302ce21c4118834700160e540d9814b021e05241e983d102120304001804301f6007c02bc65b0f8624a44b988488087042431d806280070e0c1ba8231068e1fbc00180af01f6135c0d081130ac61bfc04886130102141408b811901ae110c06480950cbe1e7c009880c800718ec04583750706059c438823100f20b543f78347078a0724001806f1142212415e81e11241000e03c87ef09ee228400189cb10910076005800f0306007431e8042803b007441740438306003c43e810f0352002c1f2808700f6010c00c88bf10e20d540d983950c76042402e806301f6007c02b885c80c7031403c819b05cd0176043818303521fbc0d187ef0212060c00c88bf0352002c03c80630962015e4d988488087061407b80b102ad002e003800a805b025c46b80f68017003c0c1804303660c6c18a81bd0fde00b4005837510e218ec026c8bf02121dcc062865b0f8624a431288488093003c28280488017003c0c187ef0c7606cc0a781c1037a06440a9802d0016012433d85e9117e1dcc04680ca8093060c00781b30092005c29140498306003c0c885530a3e06cc0de85d1081e054408d8a4680170614051817107c217842c780350016117402480f702ae0cf4376402d8306003c0d981c1029e0644118805700ba1c0c33d814d0059010e0078043009901760a985550131010e021873f001e18ec42e88bf001e060c021882f00e2059c44f81530212252402b805d002e051429180690886118c2ad84b11366291a038c1830642010c00781091292015c45f863b07c20a8c019808700f601c402e80170a4601bc33d855b114217a42588893136604944064071830a03dc086855a80af003c0c18231039d010e0078043009b18f41934043801e060c31d83d7021e21f445f832100ae01340898071015e135c0d080910dfe0614438835501ae0174021407180ae060c190800f021218ec43e807100f30354427834f107101c60c1810f009a044c205800f0ba6015c1908109079e18ec1eb887d072a22fc02e85a70c26197c038807910e101c60c28171034e261401a404d80ae060c190800f021218ec1ea83d70292043c0a5887d072a0f1445f853301f6050c038818510e20d5402680d480e318ec45f806f01d60174407885501b2214a02ec8a1006e291a02bc183064203d40078109079e18ec1ea83d70292043c0a5887d072a0f1445f805710e2017408985d3010a022426b81a10122158c03e8677094a) (q (ReplayFast.packedGroup 5 0xf4017c02f032100ae003810503660f14208800100861a540a780a3002e2124018801100720da404587ef0886071426580a50042118415385bd034e1c6c39188ad0a66054c14283b9131a049c2008407019e169c2168751028a00ac37b8069020201ac0c34039814600f401781d9034d002e44f817f0ac1001e0118061008a001c03f810511922174021836b059a20a4174871b11b623ec3dd808b115a081c4498001038d001e0c1807f020a001c00f8045001600e4464803706d2228404581c510ba250c44940399192000405183c5003e0da4450801101160714139885d00821c6c47d81c7115a12dc15e820101e2206c3f783950aa215a400b856108c2227c221401d82fe06042214015814600bc2b0400b808a028c01e801500160c9c00e8039005e15840d3810d01fd00be00a80a302a600ec1b2810f00cd00760bf8181005e110c32f80ed003900e62a8806f0ac215a4087889f08c200e2022c0230795010e00f88a0803b0624000801c808321743f1808a807b21f414681ce8037006c0054037948a022a00dc08b10ba224c0ee87ee800b006c00240018b8e000201aca35000100be0298000805b0fec00040278b1a0002011c639000100861fa8000803f18fc000401b8aee00060258000801f028c032801500060f5402f8047012e00b407b8339004e01da001c0a300ce005402083648003006c450804500061a3c464801f001e028c00080150116000c32388bf0c7a291c0c2867b020e00d42f489e90c0e02bc44988ad0aa212dc2b086df09e604a200fc8bf01161fbc464801f148d003e00d88a10042003c01180030c8e22fc3f784cb013e022c2e089a70f7600bc0f381cd0a6900be01187ef0006191c04588bf0b82269c3e18929013e132c022800109ee079c50080550bd201d433d88c88047006c006800f117e022c2e080450002079c05481cd004626fc27b8893139600bc01a885f022a22ba01ac09310b900be27b80a901ea22fc39d80370e3623ec46485510002000c1188523115a102418284ab007a03240178870804722fc02280010152232411881e30cf612dc4f480af11590086006801b8042000a000c0610001003e347800280032124001868f000222fc464804301150006001868f0096000c3498883009a0d9c45f81d1000e2324084808b0002003c081811506ea22b443882cf06920af2000c08b009a0d9c45f8001001f224c0f08a48800321740078a490212022c45f804d06ce1f8c39088ef0bda1c8c482871b09c212c4166804b015212dc4568409006a17a42fa813d000221c41ba80570cf60f9c4c14001917e17d429788fb059a07440018663005e) (ReplayFast.packedGroup 4 0x7c0008003000a2284424808b115a14342dd89ca800b0f2c26a80fb0bf6043c39f400380c2232400083cb000a154405183c50116000c006868f001621241b480110ad201bc2b0846101f6054c22188ad00d212dc0a3895710b900364508551128e02cc01a40038796001400f85510d1e01cc00a81d3000500161e58005001a136c05980bb0069001646480010796022c2dd800510920da40e287ef00b6010a002c411078a007c424804300221a3c007802f000216ec324885d0fde09cc0fc84cb134e0bbc3dc87c30f76072c0df8799125223a44bf80050ce627fa013c27312250086000817304da05bc0db401d8266038c088400781160e344384001804601840c18021000e000408288c90012007434a8024803b0c6c34a8949037200644b34001800e008418d801f0912000408281b30796076c01483df068e212400bc8a10116224c43884c703d100060108007020a232400080270366122418d80090d2a06e40148017006600740374021830600844644027828a0382010c007020a00ac4248695004200dc02181630fdd00860d98017029e007c4e9836b0002010c28687ef0886008423085bd115a0ecc061876b0bd224a43ae80268057001c08281b3003e00ac4248695006e005c00e803106d2228404587ef038a016a018c0a3000e))) (q (ReplayFast.packedGroup 3 0x1aec00c8849000e0dac08e801b11261fbc04e8015024205f401e401b8002003432485bb0cb61f0c4948219081a03e448987e5031e1f9c319818d033a184c09687e8802b000432485bb01b5001e0008849002200640d98003008a0034324808b043216ec32d87c31252006c00381bd0029006e0d980b700cd00660008003008a00440068649011608642dd865b0f8624a4193884900320da401340198006006a00ac1b300410036000840d0f16067400640118d1e003e01188c8801b05dc0cc87e68017207c1c688728007008c46480610d1e000a002c94900120c6c0d98025029e06e4028803f00320d94074801c8007) (q (ReplayFast.packedGroup 2 0xc334800500520124424801709ba062c4a380b3005a05aa006c045000e00440008003081a224c045885d000207e40098613001a22b4007c0fb09ae1292006c0010b7219241528403097a1ee404188fb0f32048c17f8545072a18c40b48158800f003c0008003008a00440068649011616ec32d87c30f76) (ReplayFast.packedGroup 1 0x30819300c201140088007001a004c42280230002004c001840d001e0c6c0048895000a22bc0148049054a237400540138366252418d83df068e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2457853 : (runProg 6 (evenMask 217) (s2457853,get4 s2457853 0) p2457853).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1.H4 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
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
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z662 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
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
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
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
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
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
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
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
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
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
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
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
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3336 := (m.bitC 1 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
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
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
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
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h56 h58 h60 h64 h120 h122
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u124 := (R u60 Z3052 60)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3931 u56 56) u120 120)
  have u67 := (R (R Z3932 u56 56) u120 120)
  have u33 := (R (R Z4095 u56 56) u120 120)
  have u97 := (R (R Z4096 u56 56) u120 120)
  have u39 := (R (R Z4124 u56 56) u120 120)
  have u103 := (R (R Z4125 u56 56) u120 120)
  have good : Claims4 f s2457853 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3972,(R u1 Z5 1),(R u1 Z5 1)⟩,(R Z938 u3 3),Z1765,Z2788⟩,⟨⟨(R u71 Z367 71),Z4074,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1122,Z2135,Z3231⟩,⟨(R Z572 u28 28),(R Z1364 u28 28),Z2341,Z3508⟩,⟨Z769,Z1538,Z2560,Z3754⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3999,(R u65 Z66 65),(R u65 Z66 65)⟩,Z986,Z1850,(R (R Z2855 u103 103) u120 120)⟩,⟨⟨Z454,(R (R Z4136 u56 56) u120 120),Z454,Z454⟩,(R u71 Z1163 71),Z2194,Z3319⟩,⟨Z609,Z1432,Z2368,Z3568⟩,⟨Z800,Z1580,Z2618,Z3792⟩⟩,⟨⟨⟨Z181,Z4026,Z181,Z181⟩,Z1014,(R u101 Z1901 101),(R u122 (R u121 Z2981 121) 122)⟩,⟨⟨Z483,Z4156,Z483,Z483⟩,Z1213,Z2234,Z3352⟩,⟨Z678,(R Z1497 u125 125),Z2418,Z3615⟩,⟨Z868,Z1600,(R u60 Z2662 60),Z3863⟩⟩,⟨⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z4049,(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,Z1058,Z2048,(R u57 Z3117 57)⟩,⟨Z523,(R Z1309 u28 28),Z2267,Z3433⟩,⟨(R u7 Z722 7),Z1514,(R Z2482 u128 128),Z3707⟩,⟨Z902,(R Z1656 u128 128),(R u101 Z2729 101),Z3944⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3979,(R u65 Z22 65),(R u65 Z22 65)⟩,Z947,Z1799,Z2799⟩,⟨⟨Z386,Z4105,Z386,Z386⟩,Z1127,(R Z2142 u58 58),(R (R (R Z3259 u123 123) u125 125) u128 128)⟩,⟨Z579,(R Z1388 u89 89),Z2346,Z3517⟩,⟨Z783,Z1542,(R Z2566 u58 58),Z3763⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4005,(R u65 Z71 65),(R u65 Z71 65)⟩,(R Z996 u28 28),Z1865,(R u57 Z2922 57)⟩,⟨⟨Z459,Z4141,Z459,Z459⟩,(R u71 Z1171 71),(R (R Z2219 u105 105) u123 123),Z3324⟩,⟨Z628,(R Z1446 u124 124),Z2375,Z3574⟩,⟨Z804,Z1584,(R (R Z2642 u113 113) u123 123),Z3823⟩⟩,⟨⟨⟨Z187,(R (R Z4030 u56 56) u120 120),Z187,Z187⟩,Z1021,(R u37 Z1913 37),(R u60 (R u57 Z3001 57) 60)⟩,⟨⟨Z493,(R (R Z4163 u56 56) u120 120),Z493,Z493⟩,Z1225,Z2238,Z3384⟩,⟨Z683,Z1501,(R Z2430 u103 103),Z3641⟩,⟨Z877,Z1614,Z2677,Z3874⟩⟩,⟨⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z4057,(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,(R Z1075 u69 69),(R (R Z2060 u103 103) u120 120),Z3158⟩,⟨Z531,(R Z1313 u58 58),(R u37 Z2291 37),Z3445⟩,⟨(R u71 Z736 71),Z1518,(R Z2487 u128 128),Z3713⟩,⟨Z906,Z1726,Z2753,Z3952⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3983,(R u1 Z36 1),(R u1 Z36 1)⟩,Z958,Z1818,(R Z2805 u120 120)⟩,⟨⟨(R u65 Z424 65),Z4109,(R u65 Z424 65),(R u65 Z424 65)⟩,(R u7 Z1137 7),(R Z2165 u105 105),(R u64 (R u60 Z3270 60) 64)⟩,⟨Z594,(R Z1392 u123 123),Z2350,Z3527⟩,⟨Z790,Z1547,Z2597,Z3778⟩⟩,⟨⟨⟨Z154,Z4012,Z154,Z154⟩,Z1000,Z1869,(R u57 Z2926 57)⟩,⟨⟨Z470,Z4146,Z470,Z470⟩,Z1177,Z2223,Z3331⟩,⟨(R Z647 u69 69),Z1467,Z2381,Z3589⟩,⟨(R u1 Z823 1),Z1589,Z2647,Z3835⟩⟩,⟨⟨⟨Z264,Z4035,Z264,Z264⟩,Z1028,(R u101 Z1935 101),(R u57 Z3013 57)⟩,⟨Z503,(R u57 Z1244 57),Z2245,Z3390⟩,⟨Z699,Z1506,Z2457,Z3651⟩,⟨Z882,Z1634,(R (R Z2695 u120 120) u124 124),Z3880⟩⟩,⟨⟨⟨(R u7 Z340 7),(R (R Z4061 u56 56) u120 120),(R u7 Z340 7),(R u7 Z340 7)⟩,Z1097,(R u57 Z2074 57),(R u64 Z3172 64)⟩,⟨(R Z543 u67 67),(R u122 Z1334 122),(R u101 Z2311 101),Z3455⟩,⟨(R u71 Z745 71),Z1528,(R u57 Z2499 57),Z3719⟩,⟨Z915,(R Z1735 u33 33),Z2770,Z3958⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3992,(R u1 Z43 1),(R u1 Z43 1)⟩,Z970,Z1834,Z2843⟩,⟨⟨Z444,Z4132,Z444,Z444⟩,(R u7 Z1148 7),Z2177,(R u64 (R u60 Z3283 60) 64)⟩,⟨Z598,Z1425,Z2359,Z3550⟩,⟨Z796,Z1564,Z2607,Z3784⟩⟩,⟨⟨⟨Z161,Z4017,Z161,Z161⟩,Z1005,(R u37 Z1885 37),(R u122 (R u121 Z2977 121) 122)⟩,⟨⟨Z479,Z4151,Z479,Z479⟩,Z1194,Z2227,Z3337⟩,⟨Z662,Z1487,Z2409,Z3608⟩,⟨(R (R Z859 u89 89) u113 113),Z1594,(R u60 Z2655 60),Z3858⟩⟩,⟨⟨⟨(R Z295 u69 69),Z4043,(R Z295 u69 69),(R Z295 u69 69)⟩,(R Z1049 u5 5),(R u101 Z1939 101),(R u64 (R u60 Z3069 60) 64)⟩,⟨(R Z515 u3 3),(R u57 Z1251 57),Z2258,Z3425⟩,⟨Z704,Z1510,Z2466,Z3665⟩,⟨Z892,Z1646,(R u37 Z2710 37),Z3939⟩⟩,⟨⟨⟨(R u71 Z361 71),Z4070,(R u71 Z361 71),(R u71 Z361 71)⟩,Z1105,Z2121,Z3204⟩,⟨Z548,Z1358,Z2330,Z3488⟩,⟨(R u71 Z751 71),Z1534,Z2544,Z3725⟩,⟨Z926,Z1753,(R Z2774 u56 56),Z3964⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3973,(R u1 Z6 1),(R u1 Z6 1)⟩,(R Z940 u3 3),Z1773,Z2796⟩,⟨⟨(R u71 Z368 71),(R (R Z4075 u56 56) u120 120),(R u71 Z368 71),(R u71 Z368 71)⟩,Z1123,(R Z2138 u58 58),Z3237⟩,⟨Z573,(R Z1365 u28 28),Z2342,Z3509⟩,⟨Z770,Z1539,(R Z2562 u58 58),Z3755⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4000,(R u65 Z67 65),(R u65 Z67 65)⟩,(R Z992 u28 28),Z1856,(R (R Z2856 u103 103) u120 120)⟩,⟨⟨Z455,Z4138,Z455,Z455⟩,(R u71 Z1165 71),Z2195,Z3320⟩,⟨(R Z620 u5 5),Z1434,Z2369,Z3569⟩,⟨Z801,Z1581,Z2619,Z3810⟩⟩,⟨⟨⟨Z184,Z4027,Z184,Z184⟩,Z1017,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),(R u122 (R u121 Z2982 121) 122)⟩,⟨⟨Z485,Z4157,Z485,Z485⟩,Z1219,(R u60 Z2235 60),Z3353⟩,⟨Z679,(R (R Z1498 u89 89) u125 125),Z2420,Z3616⟩,⟨Z873,Z1605,Z2663,Z3864⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4050,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1060,Z2052,(R u57 Z3118 57)⟩,⟨Z525,(R (R Z1310 u28 28) u58 58),Z2276,Z3437⟩,⟨(R u7 Z723 7),Z1515,(R Z2484 u128 128),Z3708⟩,⟨Z903,(R Z1657 u128 128),(R u101 Z2736 101),Z3945⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3980,(R u65 Z31 65),(R u65 Z31 65)⟩,Z948,(R (R (R Z1813 u67 67) u97 97) u103 103),(R Z2801 u120 120)⟩,⟨⟨Z410,Z4106,Z410,Z410⟩,Z1128,(R Z2143 u58 58),(R (R (R Z3260 u123 123) u125 125) u128 128)⟩,⟨Z585,(R (R Z1389 u89 89) u123 123),Z2347,Z3519⟩,⟨Z785,Z1543,(R Z2567 u58 58),Z3769⟩⟩,⟨⟨⟨Z141,Z4008,Z141,Z141⟩,Z997,Z1866,(R u57 Z2923 57)⟩,⟨⟨Z460,Z4142,Z460,Z460⟩,(R u71 Z1172 71),(R (R Z2220 u105 105) u123 123),Z3326⟩,⟨Z629,Z1447,Z2377,Z3577⟩,⟨Z808,Z1585,(R (R Z2644 u113 113) u123 123),Z3824⟩⟩,⟨⟨⟨(R Z190 u67 67),Z4032,(R Z190 u67 67),(R Z190 u67 67)⟩,Z1022,(R u101 Z1932 101),(R u60 (R u57 Z3002 57) 60)⟩,⟨⟨Z496,(R (R Z4164 u56 56) u120 120),Z496,Z496⟩,(R Z1231 u120 120),(R u60 Z2239 60),Z3385⟩,⟨Z684,Z1503,(R Z2434 u103 103),Z3644⟩,⟨Z878,(R u64 Z1616 64),Z2683,Z3875⟩⟩,⟨⟨⟨Z334,Z4058,Z334,Z334⟩,Z1076,(R (R Z2061 u103 103) u120 120),(R u64 Z3161 64)⟩,⟨Z535,(R (R Z1314 u28 28) u58 58),(R u37 Z2294 37),Z3446⟩,⟨(R u71 Z739 71),Z1519,(R u57 Z2490 57),Z3715⟩,⟨Z907,Z1727,Z2758,Z3954⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3984,(R u1 Z37 1),(R u1 Z37 1)⟩,Z961,Z1820,Z2806⟩,⟨⟨(R (R Z436 u89 89) u105 105),(R (R Z4110 u56 56) u120 120),(R (R Z436 u89 89) u105 105),(R (R Z436 u89 89) u105 105)⟩,(R u7 Z1139 7),Z2170,(R u64 (R u60 Z3271 60) 64)⟩,⟨Z595,(R (R Z1393 u89 89) u123 123),Z2353,Z3528⟩,⟨Z791,Z1551,Z2598,Z3780⟩⟩,⟨⟨⟨Z155,(R (R Z4013 u56 56) u120 120),Z155,Z155⟩,Z1001,Z1870,(R u57 Z2927 57)⟩,⟨⟨Z472,Z4147,Z472,Z472⟩,Z1182,Z2224,Z3333⟩,⟨(R Z650 u69 69),Z1469,Z2382,Z3591⟩,⟨(R u65 Z840 65),Z1590,(R u60 Z2649 60),Z3837⟩⟩,⟨⟨⟨Z287,Z4038,Z287,Z287⟩,Z1032,(R u101 Z1936 101),(R u57 Z3014 57)⟩,⟨Z509,(R u57 Z1245 57),Z2250,Z3401⟩,⟨Z700,Z1507,Z2462,Z3658⟩,⟨Z884,Z1635,(R (R Z2699 u120 120) u124 124),Z3881⟩⟩,⟨⟨⟨(R u7 Z341 7),Z4063,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1099,(R Z2086 u33 33),(R u64 Z3174 64)⟩,⟨(R Z545 u67 67),(R Z1335 u89 89),(R u101 Z2317 101),Z3456⟩,⟨(R u71 Z746 71),Z1529,(R u57 Z2503 57),Z3721⟩,⟨Z917,(R Z1737 u33 33),Z2771,Z3961⟩⟩⟩,⟨⟨⟨⟨Z61,Z3993,Z61,Z61⟩,Z973,Z1839,Z2847⟩,⟨⟨Z450,Z4133,Z450,Z450⟩,(R u7 Z1149 7),Z2183,(R u64 (R Z3288 u56 56) 64)⟩,⟨Z599,Z1426,Z2365,Z3563⟩,⟨Z797,Z1565,Z2610,Z3786⟩⟩,⟨⟨⟨(R Z163 u3 3),Z4019,(R Z163 u3 3),(R Z163 u3 3)⟩,Z1007,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),(R u122 (R u121 Z2978 121) 122)⟩,⟨⟨Z480,Z4152,Z480,Z480⟩,(R Z1206 u56 56),(R u60 Z2229 60),Z3339⟩,⟨Z673,(R Z1494 u89 89),Z2411,Z3610⟩,⟨Z864,Z1595,(R u60 Z2656 60),Z3859⟩⟩,⟨⟨⟨(R Z296 u69 69),Z4045,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1050,(R u101 Z1940 101),(R u60 (R (R Z3076 u28 28) u58 58) 60)⟩,⟨(R Z519 u3 3),(R u57 Z1253 57),Z2260,Z3427⟩,⟨(R u7 Z710 7),Z1511,Z2468,Z3666⟩,⟨Z894,Z1653,(R u37 Z2712 37),Z3940⟩⟩,⟨⟨⟨(R u71 Z363 71),Z4071,(R u71 Z363 71),(R u71 Z363 71)⟩,Z1106,Z2126,(R (R Z3208 u125 125) u128 128)⟩,⟨(R Z569 u28 28),Z1361,Z2335,Z3500⟩,⟨Z754,Z1535,Z2547,Z3733⟩,⟨Z928,Z1758,(R Z2777 u56 56),Z3965⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R Z3976 u56 56) u120 120),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,Z944,(R (R (R Z1787 u3 3) u33 33) u39 39),Z2797⟩,⟨⟨(R u71 Z369 71),Z4077,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1124,(R Z2140 u58 58),Z3257⟩,⟨Z575,(R Z1366 u28 28),Z2344,Z3512⟩,⟨Z771,Z1540,(R Z2563 u58 58),Z3756⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4001,(R u65 Z68 65),(R u65 Z68 65)⟩,(R Z994 u28 28),Z1857,(R u57 Z2920 57)⟩,⟨⟨Z456,Z4139,Z456,Z456⟩,(R u71 Z1167 71),(R (R Z2217 u105 105) u123 123),Z3321⟩,⟨(R Z621 u5 5),Z1437,Z2370,Z3570⟩,⟨Z802,Z1582,Z2639,Z3811⟩⟩,⟨⟨⟨Z185,Z4028,Z185,Z185⟩,Z1019,(R u37 Z1910 37),(R (R u122 Z2998 122) u124 124)⟩,⟨⟨Z490,(R (R Z4158 u56 56) u120 120),Z490,Z490⟩,Z1220,Z2236,Z3359⟩,⟨Z680,(R (R Z1499 u89 89) u125 125),Z2424,Z3620⟩,⟨Z875,Z1606,(R u60 Z2667 60),Z3866⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4053,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1064,Z2055,(R u57 Z3123 57)⟩,⟨Z526,(R (R Z1311 u28 28) u58 58),(R u37 Z2278 37),Z3439⟩,⟨(R u7 Z725 7),Z1516,(R Z2485 u128 128),Z3710⟩,⟨Z904,(R Z1658 u128 128),(R u101 Z2742 101),Z3948⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z3981,(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,Z950,(R (R (R Z1814 u67 67) u97 97) u103 103),(R Z2802 u120 120)⟩,⟨⟨(R u65 Z415 65),Z4107,(R u65 Z415 65),(R u65 Z415 65)⟩,Z1129,Z2154,(R (R Z3262 u123 123) u128 128)⟩,⟨Z588,(R (R Z1390 u89 89) u123 123),Z2348,Z3522⟩,⟨Z787,Z1545,(R Z2590 u113 113),Z3775⟩⟩,⟨⟨⟨Z152,Z4010,Z152,Z152⟩,Z998,Z1867,(R u57 Z2924 57)⟩,⟨⟨Z467,(R (R Z4143 u56 56) u120 120),Z467,Z467⟩,(R u71 Z1174 71),(R Z2221 u123 123),Z3327⟩,⟨Z631,Z1455,Z2378,Z3578⟩,⟨Z811,Z1586,(R Z2645 u123 123),Z3830⟩⟩,⟨⟨⟨Z247,Z4033,Z247,Z247⟩,Z1023,(R u101 Z1933 101),(R u60 (R u57 Z3003 57) 60)⟩,⟨⟨Z499,Z4167,Z499,Z499⟩,(R u57 Z1239 57),(R u60 Z2240 60),Z3386⟩,⟨Z697,Z1504,Z2435,Z3645⟩,⟨Z879,(R Z1627 u28 28),Z2689,Z3876⟩⟩,⟨⟨⟨(R u7 Z335 7),Z4059,(R u7 Z335 7),(R u7 Z335 7)⟩,Z1085,(R u57 Z2067 57),Z3166⟩,⟨Z538,Z1331,Z2299,Z3452⟩,⟨(R u71 Z740 71),Z1520,(R u57 Z2493 57),Z3716⟩,⟨Z913,Z1729,Z2760,Z3955⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3990,(R u1 Z38 1),(R u1 Z38 1)⟩,(R Z964 u67 67),Z1822,(R (R Z2829 u39 39) u56 56)⟩,⟨⟨Z440,Z4112,Z440,Z440⟩,(R u7 Z1141 7),Z2172,(R u64 (R u60 Z3276 60) 64)⟩,⟨Z596,Z1421,Z2356,Z3530⟩,⟨Z794,Z1553,Z2601,Z3782⟩⟩,⟨⟨⟨Z158,Z4015,Z158,Z158⟩,Z1002,(R u37 Z1875 37),(R u57 Z2928 57)⟩,⟨⟨Z477,Z4148,Z477,Z477⟩,Z1183,Z2225,Z3335⟩,⟨(R Z651 u69 69),Z1470,Z2383,Z3593⟩,⟨(R u65 Z843 65),Z1591,Z2650,Z3841⟩⟩,⟨⟨⟨Z288,Z4041,Z288,Z288⟩,(R Z1044 u5 5),(R u101 Z1937 101),(R u57 Z3015 57)⟩,⟨Z512,(R u57 Z1248 57),Z2254,Z3422⟩,⟨Z701,Z1508,Z2463,Z3661⟩,⟨Z889,Z1637,Z2700,Z3887⟩⟩,⟨⟨⟨(R u7 Z342 7),Z4064,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1102,Z2117,(R Z3183 u58 58)⟩,⟨Z546,Z1341,(R (R Z2325 u105 105) u125 125),Z3469⟩,⟨(R u71 Z748 71),Z1530,(R Z2511 u33 33),Z3722⟩,⟨Z919,Z1750,Z2772,Z3962⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),(R (R Z3995 u56 56) u120 120),(R u65 Z64 65),(R u65 Z64 65)⟩,Z974,Z1842,Z2850⟩,⟨⟨Z452,Z4134,Z452,Z452⟩,(R u71 Z1158 71),Z2191,Z3317⟩,⟨Z602,Z1428,Z2366,Z3564⟩,⟨Z798,Z1566,Z2615,Z3787⟩⟩,⟨⟨⟨(R Z164 u3 3),Z4022,(R Z164 u3 3),(R Z164 u3 3)⟩,Z1008,(R u101 Z1891 101),(R u122 (R u121 Z2979 121) 122)⟩,⟨⟨Z481,Z4153,Z481,Z481⟩,Z1209,(R u60 Z2231 60),Z3341⟩,⟨Z674,(R (R Z1495 u89 89) u125 125),Z2414,Z3613⟩,⟨Z865,Z1597,Z2657,Z3861⟩⟩,⟨⟨⟨(R u7 Z304 7),(R (R Z4046 u56 56) u120 120),(R u7 Z304 7),(R u7 Z304 7)⟩,Z1051,(R u101 Z1941 101),(R u57 Z3112 57)⟩,⟨Z520,Z1288,Z2262,Z3428⟩,⟨(R u7 Z713 7),Z1512,Z2472,Z3670⟩,⟨Z895,(R Z1654 u128 128),(R u37 Z2719 37),Z3941⟩⟩,⟨⟨⟨(R u71 Z364 71),Z4072,(R u71 Z364 71),(R u71 Z364 71)⟩,Z1110,Z2128,Z3211⟩,⟨(R Z570 u28 28),(R Z1362 u28 28),Z2336,Z3503⟩,⟨Z758,Z1536,Z2553,Z3742⟩,⟨Z932,(R Z1761 u97 97),Z2784,Z3968⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3978,(R u65 Z21 65),(R u65 Z21 65)⟩,Z945,(R (R (R Z1788 u3 3) u33 33) u39 39),Z2798⟩,⟨⟨(R u71 Z370 71),Z4078,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1126,(R Z2141 u58 58),(R (R (R Z3258 u123 123) u125 125) u128 128)⟩,⟨Z577,Z1384,Z2345,Z3515⟩,⟨Z782,Z1541,(R Z2565 u58 58),Z3759⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4002,(R u65 Z69 65),(R u65 Z69 65)⟩,(R Z995 u28 28),Z1861,(R u57 Z2921 57)⟩,⟨⟨Z458,Z4140,Z458,Z458⟩,(R u71 Z1169 71),(R Z2218 u105 105),Z3322⟩,⟨(R Z625 u5 5),(R Z1444 u124 124),Z2371,Z3572⟩,⟨Z803,Z1583,(R (R Z2641 u113 113) u123 123),Z3820⟩⟩,⟨⟨⟨Z186,Z4029,Z186,Z186⟩,Z1020,(R u37 Z1911 37),(R u60 (R u57 Z3000 57) 60)⟩,⟨⟨Z491,Z4161,Z491,Z491⟩,Z1222,(R u60 Z2237 60),Z3382⟩,⟨Z682,Z1500,Z2427,Z3635⟩,⟨Z876,(R u64 Z1610 64),Z2676,Z3868⟩⟩,⟨⟨⟨(R u71 Z330 71),Z4056,(R u71 Z330 71),(R u71 Z330 71)⟩,(R Z1072 u69 69),(R (R Z2058 u103 103) u120 120),(R u57 Z3124 57)⟩,⟨Z529,(R (R Z1312 u28 28) u58 58),(R u37 Z2285 37),Z3443⟩,⟨(R u71 Z733 71),Z1517,(R Z2486 u128 128),Z3712⟩,⟨Z905,Z1712,(R (R Z2748 u113 113) u125 125),Z3951⟩⟩⟩,⟨⟨⟨⟨Z35,Z3982,Z35,Z35⟩,Z952,(R (R (R Z1817 u67 67) u97 97) u103 103),(R Z2803 u120 120)⟩,⟨⟨(R u65 Z418 65),Z4108,(R u65 Z418 65),(R u65 Z418 65)⟩,(R u7 Z1135 7),Z2161,(R u64 (R u60 Z3265 60) 64)⟩,⟨Z593,(R (R Z1391 u89 89) u123 123),Z2349,Z3524⟩,⟨Z788,Z1546,Z2594,Z3776⟩⟩,⟨⟨⟨Z153,Z4011,Z153,Z153⟩,Z999,Z1868,(R u57 Z2925 57)⟩,⟨⟨Z469,Z4145,Z469,Z469⟩,(R u71 Z1175 71),(R (R Z2222 u105 105) u123 123),Z3328⟩,⟨Z635,Z1461,Z2380,Z3579⟩,⟨(R u1 Z814 1),Z1588,(R (R Z2646 u113 113) u123 123),Z3833⟩⟩,⟨⟨⟨Z261,Z4034,Z261,Z261⟩,Z1025,(R u101 Z1934 101),(R u57 Z3012 57)⟩,⟨Z500,(R u57 Z1242 57),(R u60 Z2243 60),Z3388⟩,⟨Z698,Z1505,Z2439,Z3649⟩,⟨Z880,Z1633,(R (R Z2694 u120 120) u124 124),Z3877⟩⟩,⟨⟨⟨(R u7 Z339 7),Z4060,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1091,(R u57 Z2070 57),Z3167⟩,⟨(R Z541 u67 67),(R u122 Z1333 122),(R u101 Z2304 101),Z3454⟩,⟨(R u71 Z742 71),Z1527,(R u57 Z2497 57),Z3718⟩,⟨Z914,Z1732,Z2762,(R (R Z3956 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3991,(R u1 Z39 1),(R u1 Z39 1)⟩,(R Z966 u67 67),Z1828,(R (R Z2830 u39 39) u56 56)⟩,⟨⟨Z443,Z4113,Z443,Z443⟩,(R u7 Z1146 7),Z2174,(R u64 (R u60 Z3277 60) 64)⟩,⟨Z597,Z1423,Z2358,Z3531⟩,⟨Z795,Z1554,Z2604,Z3783⟩⟩,⟨⟨⟨Z160,Z4016,Z160,Z160⟩,Z1004,(R u37 Z1876 37),(R (R u57 Z2929 57) u58 58)⟩,⟨⟨Z478,(R (R Z4149 u56 56) u120 120),Z478,Z478⟩,Z1193,(R u60 Z2226 60),Z3336⟩,⟨Z652,Z1475,(R Z2404 u39 39),Z3596⟩,⟨(R u65 Z849 65),Z1592,Z2651,Z3854⟩⟩,⟨⟨⟨Z290,Z4042,Z290,Z290⟩,(R Z1046 u5 5),(R u101 Z1938 101),(R u64 (R u60 Z3057 60) 64)⟩,⟨(R Z514 u3 3),(R u57 Z1250 57),Z2256,Z3424⟩,⟨Z702,Z1509,Z2465,Z3663⟩,⟨Z891,Z1638,(R u37 Z2703 37),Z3890⟩⟩,⟨⟨⟨(R u7 Z344 7),Z4067,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1103,Z2119,(R u122 Z3201 122)⟩,⟨Z547,Z1355,Z2329,Z3475⟩,⟨(R u71 Z749 71),Z1531,Z2541,Z3724⟩,⟨Z922,Z1752,Z2773,Z3963⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z3997,(R u65 Z65 65),(R u65 Z65 65)⟩,Z980,Z1844,(R (R Z2853 u103 103) u120 120)⟩,⟨⟨Z453,Z4135,Z453,Z453⟩,(R u71 Z1161 71),Z2193,Z3318⟩,⟨Z605,Z1431,Z2367,Z3566⟩,⟨Z799,Z1577,Z2616,Z3789⟩⟩,⟨⟨⟨Z179,Z4025,Z179,Z179⟩,Z1011,(R u101 Z1892 101),(R u122 (R u121 Z2980 121) 122)⟩,⟨⟨Z482,(R (R Z4154 u56 56) u120 120),Z482,Z482⟩,Z1210,(R u60 Z2233 60),Z3351⟩,⟨Z675,(R (R Z1496 u89 89) u125 125),Z2415,Z3614⟩,⟨Z866,Z1598,(R u60 Z2661 60),Z3862⟩⟩,⟨⟨⟨(R u7 Z305 7),Z4048,(R u7 Z305 7),(R u7 Z305 7)⟩,Z1054,Z2011,(R u57 Z3116 57)⟩,⟨Z522,Z1305,Z2264,Z3432⟩,⟨(R u7 Z716 7),Z1513,Z2476,Z3699⟩,⟨Z901,(R Z1655 u128 128),(R u37 Z2720 37),Z3942⟩⟩,⟨⟨⟨(R u71 Z366 71),Z4073,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1113,Z2132,(R u64 Z3219 64)⟩,⟨(R Z571 u28 28),(R Z1363 u28 28),Z2340,Z3505⟩,⟨Z759,Z1537,Z2557,Z3746⟩,⟨Z935,(R Z1763 u97 97),Z2786,Z3971⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2457853 ok2457853)
