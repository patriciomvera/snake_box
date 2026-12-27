import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1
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
private def s2039369 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 136353669906516) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 12819243183) (lf 136903762043081) (lf 2072827)) (node (lf 3288473609) (lf 104466222497946) (lf 53332690051153) (lf 3440941)) (node (lf 88521223397517) (lf 565315) (lf 66528037642281) (lf 11543830572)) (node (lf 99517145063587) (lf 15906480325) (lf 132507192058031) (lf 13892943916))) (node (node (node (lf 11074084997) (lf 126459138850916) (lf 11074084997) (lf 11074084997)) (lf 106114751783085) (lf 14967087323) (lf 1148555360443678942)) (node (lf 46730922074131) (lf 12953559221) (lf 15504023779) (lf 3211591)) (node (lf 10805829787) (lf 125908377215173) (lf 136904835899561) (lf 2080775)) (node (lf 8412490009117514285188) (lf 123709085556881) (lf 1085498367919587504) (lf 17047126068))) (node (node (lf 22541666164741) (lf 3557187603) (lf 139103053766869) (lf 3162371)) (node (lf 99516071190661) (lf 103915996946589) (lf 1044961022799544484) (lf 3244383)) (node (lf 123705863954585) (lf 8486430125394151096454) (lf 62129722712165) (lf 94568469331996)) (node (lf 22542605918217) (lf 14430134419) (lf 2023651) (lf 15033983072))) (node (node (lf 9887797112474236461060) (lf 2015398) (lf 9298154428528259072156) (lf 3293455)) (node (lf 10330428900450345598984) (lf 1564831) (lf 62129454243941) (lf 3375481)) (node (lf 15235063971) (lf 12175328519692063703106) (lf 139104127639725) (lf 105564391079976)) (node (lf 1053937981860438178) (lf 1761367) (lf 17114783959) (lf 17047289928)))) (node (node (node (node (lf 1597573) (lf 125358687682646) (lf 1597573) (lf 1597573)) (lf 12819226791) (lf 136904298930389) (lf 2056427)) (node (lf 11879456905) (lf 137451705548954) (lf 123709890961617) (lf 3424565)) (node (lf 121506840682645) (lf 1630403) (lf 136904835916005) (lf 13422878792)) (node (lf 125906229436579) (lf 8707854109071898083468) (lf 9372026984762366017742) (lf 125355869110316))) (node (node (node (lf 11074183301) (lf 17047519332) (lf 11074183301) (lf 11074183301)) (lf 132504104607919) (lf 14967070931) (lf 1148553160883421374)) (node (lf 46731190542357) (lf 12685058221) (lf 15504007331) (lf 3457353)) (node (lf 14966841503) (lf 117111747289221) (lf 136904835670185) (lf 94568200896536)) (node (lf 56628003282983) (lf 132506252353681) (lf 1085497268139327664) (lf 13893107776))) (node (node (lf 40134926082057) (lf 11363446580124630417428) (lf 139103322218709) (lf 3326211)) (node (lf 117108525670533) (lf 1564735) (lf 108203214782563847118798886) (lf 3391845)) (node (lf 123705863938193) (lf 12101532530700077023300) (lf 62129722662989) (lf 13892812828)) (node (lf 89464347826477860678565896) (lf 1531270608053633044) (lf 1859795) (lf 16644595832))) (node (node (lf 112711552868493) (lf 66524816023605) (lf 12913153249393756454942) (lf 3408153)) (node (lf 118757994471572) (lf 17114325151) (lf 66528037642343) (lf 3506553)) (node (lf 29139809902627) (lf 1925325) (lf 139104396091597) (lf 116559507521576)) (node (lf 97318390292645) (lf 9076798002144061571270) (lf 2023639) (lf 16107044943)))) (node (node (node (node (lf 1597587) (lf 138552827412566) (lf 1597587) (lf 1597587)) (lf 1450033) (lf 136904298930377) (lf 14020088513050138345532)) (node (lf 14027202705) (lf 68723839311925) (lf 1013431976714764448) (lf 3277119)) (node (lf 8117414157133615890572) (lf 55531042054213) (lf 132506789404873) (lf 15033491552)) (node (lf 99517145063557) (lf 1712335) (lf 9372022478413690945710) (lf 138550008840236))) (node (node (node (lf 73735) (lf 17047535718) (lf 73735) (lf 73735)) (lf 106114751766673) (lf 53332555817045) (lf 8389599297)) (node (lf 46732801187861) (lf 16980091053) (lf 13134568226422340206628) (lf 3375445)) (node (lf 35736342732825) (lf 8412670172895966150788) (lf 7449960547) (lf 13892780056)) (node (lf 11745435815) (lf 6107603027) (lf 974899) (lf 125357211287616))) (node (node (lf 110511187435657) (lf 103366241058964) (lf 139103322218653) (lf 3514795)) (node (lf 7822122132367603810436) (lf 12953575583) (lf 135805726941383) (lf 3359079)) (node (lf 123708011454617) (lf 119310502125765) (lf 68726792429613) (lf 125354795368476)) (node (lf 792726454291169416) (lf 117112149942421) (lf 8121147479) (lf 116561655005256))) (node (node (lf 918828892453707908) (lf 35737953443865) (lf 140202833862871) (lf 3490077)) (node (lf 10537361555) (lf 106115691421873) (lf 57731273269289) (lf 3391869)) (node (lf 24741763391493) (lf 1925339) (lf 139104127590573) (lf 126455112319016)) (node (lf 8707709976289488486540) (lf 1108007568621101254) (lf 136905708339416) (lf 16913129596)))) (node (node (node (node (lf 4630618117) (lf 131956428636256) (lf 4630618117) (lf 4630618117)) (lf 26941055115281) (lf 8265118743802991411352) (lf 1139548160517701820)) (node (lf 10403094675) (lf 33538661785629) (lf 1859683) (lf 3547567)) (node (lf 6375612447) (lf 97926681079912863791333380) (lf 136905372803301) (lf 16107233392)) (node (lf 125906229502117) (lf 1712209) (lf 132507192107241) (lf 126455917625396))) (node (node (node (lf 1122439) (lf 138555109113976) (lf 1122439) (lf 1122439)) (lf 132504104607913) (lf 68725718556701) (lf 8121098337)) (node (lf 117108525670547) (lf 139101174472885) (lf 130307766132901) (lf 3490133)) (node (lf 87046201075363972919820304) (lf 98531217785703672605851654) (lf 16846282987) (lf 131951596797976)) (node (lf 15503515811) (lf 14430150867) (lf 811091) (lf 138551351017536))) (node (node (lf 7379382255801213173892) (lf 103366241058964) (lf 139103053652125) (lf 3162383)) (node (lf 1253401) (lf 17114341567) (lf 9076843046387410583718) (lf 3309935)) (node (lf 1335331) (lf 8560226109437932765320) (lf 139104396091627) (lf 138548935098396)) (node (lf 1044931881915941000) (lf 990910679573217428) (lf 16712130791) (lf 126457259802696))) (node (node (lf 1433735) (lf 12819341483) (lf 140202699579551) (lf 3408169)) (node (lf 1286173) (lf 106115624304800) (lf 66527500738633) (lf 3383707)) (node (lf 55528088969221) (lf 14027432133) (lf 13503521126143666798638) (lf 17047027752)) (node (lf 7449485359) (lf 136903762043093) (lf 16712007896) (lf 123159530176596))))) (node (node (node (node (node (lf 1106053) (lf 138552693194836) (lf 1106053) (lf 1106053)) (lf 16040468655) (lf 119311441666201) (lf 17114816747)) (node (lf 5435957257) (lf 137451705696426) (lf 123710025212121) (lf 3457325)) (node (lf 121506840682651) (lf 581699) (lf 62129453998121) (lf 12885426183)) (node (lf 125905424130211) (lf 13758931085) (lf 140203907735727) (lf 116559775957036))) (node (node (node (lf 13221568645) (lf 131956697071716) (lf 13221568645) (lf 13221568645)) (lf 132503030849709) (lf 14832853203) (lf 1148555360443678910)) (node (lf 29139004465171) (lf 12953559213) (lf 15772459235) (lf 3260743)) (node (lf 12819112095) (lf 117111478853765) (lf 136905372803273) (lf 2080903)) (node (lf 8412526037914533249156) (lf 132506252353737) (lf 8892402629997261095088) (lf 12885450816))) (node (node (lf 40134925950981) (lf 1482805) (lf 121510733455517) (lf 3195139)) (node (lf 117108257235077) (lf 139100905971885) (lf 1062975421309026468) (lf 3318163)) (node (lf 123708011454623) (lf 8486466157489704943750) (lf 59930565189677) (lf 105563585773596)) (node (lf 89464347826477860678582308) (lf 1744981) (lf 2023635) (lf 15302418532))) (node (node (lf 9887797121270329483268) (lf 16510337190) (lf 9298167940976408625308) (lf 3227927)) (node (lf 10330428900450345582600) (lf 2089151) (lf 66527500755045) (lf 3408249)) (node (lf 11476983971) (lf 1695949) (lf 139104396091621) (lf 13087604776)) (node (lf 1417261) (lf 12618104422856248672326) (lf 2089207) (lf 14228774996)))) (node (node (node (node (lf 1204359) (lf 126458199326806) (lf 1204359) (lf 1204359)) (lf 16040452263) (lf 123709622493337) (lf 2056411)) (node (lf 14026940553) (lf 1548349) (lf 123709890961569) (lf 3473717)) (node (lf 6936696433977169445004) (lf 1728707) (lf 128108608659657) (lf 1695879)) (node (lf 99517413531813) (lf 647239) (lf 8855513644349823500462) (lf 126455380754476))) (node (node (node (lf 13221666949) (lf 131956831289446) (lf 13221666949) (lf 13221666949)) (lf 106114751766697) (lf 16846151899) (lf 9408965512754617893054)) (node (lf 46730922074117) (lf 12685058205) (lf 15772442787) (lf 3490121)) (node (lf 1318945) (lf 125908377182341) (lf 8855486620552901755048) (lf 105563317338136)) (node (lf 10846892702916925472774) (lf 8855378520966094717072) (lf 1007735) (lf 116561118134336))) (node (node (lf 79791760605864921497911300) (lf 11363464594523139899412) (lf 123709890928797) (lf 3416479)) (node (lf 117110136348821) (lf 174826577051678) (lf 108203214755541699262988326) (lf 3457381)) (node (lf 123708011454621) (lf 12101532526851584983048) (lf 62129722662957) (lf 116558702215196)) (node (lf 97318121824421) (lf 1531274456545656852) (lf 137455464104146) (lf 16913031292))) (node (node (lf 95118293049477) (lf 31339638497305) (lf 123710025195735) (lf 3424537)) (node (lf 118757524668552) (lf 1581121) (lf 62129454243913) (lf 3539321)) (node (lf 55528088969251) (lf 1794255) (lf 139104396091565) (lf 117659019165736)) (node (lf 97318390292621) (lf 999917878962176198) (lf 2039929) (lf 16107823216)))) (node (node (node (node (lf 1597603) (lf 17047404630) (lf 1597603) (lf 1597603)) (lf 26941189365801) (lf 123709622395033) (lf 139105000063196)) (node (lf 7674638256168252833928) (lf 35738221912093) (lf 1013431976714698912) (lf 3350935)) (node (lf 1302559) (lf 46734143692805) (lf 132506789404841) (lf 15301927012)) (node (lf 125906229469349) (lf 1695943) (lf 1974385) (lf 17047060524))) (node (node (node (lf 188423) (lf 136355548954736) (lf 188423) (lf 188423)) (lf 132504104607917) (lf 68725987057749) (lf 8389533793)) (node (lf 99516071190675) (lf 16980091037) (lf 13134550210374361710628) (lf 3391829)) (node (lf 53328528777241) (lf 1630279) (lf 16040960235) (lf 116558433779736)) (node (lf 127005338443943) (lf 5704933395) (lf 1007715) (lf 126456722931776))) (node (node (lf 110512261177481) (lf 12617949348) (lf 139103053717709) (lf 3547567)) (node (lf 47830433718291) (lf 17114341567) (lf 9076870068535266394310) (lf 3408231)) (node (lf 123708011454609) (lf 119311039013063) (lf 59930162339885) (lf 126454307012636)) (node (lf 1044931881915957412) (lf 121510599237781) (lf 7986798679) (lf 117661166649416))) (node (node (lf 9961593105864873607174) (lf 66524816023593) (lf 123710025162911) (lf 3522845)) (node (lf 14698127515) (lf 106115691421857) (lf 66528037642341) (lf 3416479)) (node (lf 55528357437477) (lf 1053962173398220994) (lf 130307497500845) (lf 131952670539816)) (node (lf 8707709974640019669132) (lf 1108007568553951430) (lf 16712122600) (lf 2080847)))) (node (node (node (node (lf 4630683653) (lf 136354475212896) (lf 4630683653) (lf 4630683653)) (lf 62125695672361) (lf 9150562459341049888920) (lf 139104060407996)) (node (lf 1220629) (lf 68723570810925) (lf 6913040483) (lf 3178821)) (node (lf 2080595991) (lf 117111747322053) (lf 132506789388489) (lf 16643981319)) (node (lf 125905692565637) (lf 62128917192777) (lf 132507192074417) (lf 131953475846196))) (node (node (node (lf 1368199) (lf 17047683192) (lf 1368199) (lf 1368199)) (lf 132503030800529) (lf 123709890978005) (lf 8121098305)) (node (lf 117110136283283) (lf 106115557073053) (lf 128108474179749) (lf 3539285)) (node (lf 106113677910173) (lf 98531217821735768159698950) (lf 16040943787) (lf 138548666662936)) (node (lf 15503581351) (lf 14698586323) (lf 811059) (lf 17047224384))) (node (node (lf 7379454313395251101828) (lf 1556646) (lf 9298167940976811344076) (lf 3211535)) (node (lf 18143619768341) (lf 140200686117039) (lf 9076870068535266164902) (lf 3482023)) (node (lf 2617548835) (lf 8560262138234951729288) (lf 132507057873069) (lf 17046929436)) (node (lf 11745468587) (lf 972894631594852500) (lf 16712130775) (lf 131954818023496))) (node (node (lf 1433759) (lf 12819341467) (lf 9371954918371161129118) (lf 3424553)) (node (lf 85837127663781805736280084) (lf 869299194305052832) (lf 66527500738601) (lf 10201653272)) (node (lf 55528894341157) (lf 14832771277) (lf 132507192090855) (lf 105564659515436)) (node (lf 4228243499) (lf 123709622509769) (lf 17114833147) (lf 125358553464916))))) (node (node (node (node (node (lf 1204357) (lf 17047388244) (lf 1204357) (lf 1204357)) (lf 12819226795) (lf 136903762043033) (lf 17114816731)) (node (lf 3288604689) (lf 137451705696410) (lf 123710025212113) (lf 3309873)) (node (lf 121506572230805) (lf 680003) (lf 66527500509225) (lf 12886007872)) (node (lf 99517413499043) (lf 15906611405) (lf 140203773485287) (lf 117659287601196))) (node (node (node (lf 10000375941) (lf 136354743648356) (lf 10000375941) (lf 10000375941)) (lf 106114751783081) (lf 16846135515) (lf 1148555360443547838)) (node (lf 15944596496389) (lf 12953559197) (lf 15369789603) (lf 3342663)) (node (lf 14966595743) (lf 125907571875973) (lf 136905372803241) (lf 85772107743256)) (node (lf 1368103) (lf 123709085524113) (lf 1085498367919390896) (lf 13087801408))) (node (node (lf 22541666230281) (lf 11363464596172608782372) (lf 139103053766813) (lf 3227907)) (node (lf 117110136316053) (lf 139100905971869) (lf 1892455) (lf 3514795)) (node (lf 123705863938201) (lf 1646665) (lf 68726792478765) (lf 13087506460)) (node (lf 89464347826474012186542088) (lf 1531274456545771588) (lf 2056419) (lf 15436636262))) (node (node (lf 95118293082253) (lf 35737953542185) (lf 53332690034775) (lf 3277079)) (node (lf 87971199090824) (lf 17114325167) (lf 57731273498697) (lf 3449251)) (node (lf 1017906985415508131) (lf 1679555) (lf 132507057823949) (lf 109962437656616)) (node (lf 90673421238059478307651620) (lf 12618104422856248672278) (lf 16577781975) (lf 14362992726)))) (node (node (node (node (lf 1335431) (lf 131955757547606) (lf 1335431) (lf 1335431)) (lf 16040583343) (lf 136903762026697) (lf 2072701)) (node (lf 11879587985) (lf 35738221977645) (lf 123709890896033) (lf 3506485)) (node (lf 8117414157133615939732) (lf 1859779) (lf 128108608659625) (lf 14228185172)) (node (lf 95119098552453) (lf 778319) (lf 9372026984762365821102) (lf 131952938975276))) (node (node (node (lf 13221798021) (lf 136354877866086) (lf 13221798021) (lf 13221798021)) (lf 97318390276241) (lf 9224371956933029675162) (lf 8389599345)) (node (lf 46732801155093) (lf 16980091061) (lf 1876069) (lf 3195211)) (node (lf 18144022470681) (lf 7822338331541218279556) (lf 9150666052579047833768) (lf 13087473688)) (node (lf 11342766243) (lf 1728595) (lf 974947) (lf 117660629778496))) (node (node (lf 92918464454789) (lf 11363464596172608667668) (lf 139103322218701) (lf 3449251)) (node (lf 117110136283269) (lf 1581247) (lf 131407277777063) (lf 3506533)) (node (lf 106113677861009) (lf 12101532530700077023240) (lf 68727060930605) (lf 117658213859356)) (node (lf 97318121824393) (lf 119311307530389) (lf 2023543) (lf 2080835))) (node (node (lf 112711552966797) (lf 66524279119913) (lf 140202833862875) (lf 3490073)) (node (lf 118757994471560) (lf 4362592317) (lf 66527500755017) (lf 3187075)) (node (lf 55528894275619) (lf 1794243) (lf 132507057627309) (lf 123156577386536)) (node (lf 6936768500368374268044) (lf 1108007568621101266) (lf 8121147497) (lf 16643981391)))) (node (node (node (node (lf 873787397950718084) (lf 125359358771296) (lf 873787397950718084) (lf 873787397950718084)) (lf 35737416622125) (lf 136904298930329) (lf 139105000063164)) (node (lf 1204243) (lf 68723839311917) (lf 1013431976446263456) (lf 3408193)) (node (lf 2214846487) (lf 55531042021381) (lf 136904835915977) (lf 15436144742)) (node (lf 125905424130181) (lf 1827023) (lf 62129856946257) (lf 105565196386356))) (node (node (node (lf 319495) (lf 138554572243056) (lf 319495) (lf 319495)) (lf 132503030833297) (lf 53332555767837) (lf 8389533761)) (node (lf 117108257235091) (lf 106115557138605) (lf 13134568224772871192612) (lf 3424597)) (node (lf 53328528744465) (lf 56630687899719) (lf 16846266603) (lf 117657945423896)) (node (lf 15503532199) (lf 6107619411) (lf 1007699) (lf 131954281152576))) (node (node (lf 110512261243017) (lf 12617949332) (lf 121510330736797) (lf 3178761)) (node (lf 47830836387863) (lf 12953575599) (lf 9076870068535266394278) (lf 3457383)) (node (lf 7084274890716363292816) (lf 8560262142083443769540) (lf 68726792233005) (lf 131951865233436)) (node (lf 8560081976655523119240) (lf 121510330671253) (lf 1684412239321022550) (lf 123158724870216))) (node (node (lf 1302673) (lf 66524816023577) (lf 140202833862815) (lf 3178785)) (node (lf 10671579283) (lf 869299194305052832) (lf 62129454227529) (lf 3441021)) (node (lf 29139809902597) (lf 1679437) (lf 139104127393965) (lf 136350717116456)) (node (lf 8707709976289488437388) (lf 123709622509781) (lf 16712122584) (lf 2080975)))) (node (node (node (node (lf 4630814725) (lf 138553498501216) (lf 4630814725) (lf 4630814725)) (lf 62126769446953) (lf 9150593986187843141784) (lf 140204310388959)) (node (lf 15944596496403) (lf 68723570810909) (lf 7181475939) (lf 3227973)) (node (lf 4228112407) (lf 125907840344261) (lf 132506789388457) (lf 16644104312)) (node (lf 125906229436549) (lf 123709085556937) (lf 132507057856721) (lf 136351522422836))) (node (node (node (lf 1630343) (lf 17047715964) (lf 1630343) (lf 1630343)) (lf 132504104607889) (lf 139103322218715) (lf 8120967233)) (node (lf 99516339658901) (lf 139101174472877) (lf 1062977070778040516) (lf 3359063)) (node (lf 123705863954589) (lf 127008023060679) (lf 9224444023324234498218) (lf 17046896664)) (node (lf 8486285992611741450374) (lf 14295916691) (lf 679987) (lf 14228676692))) (node (node (lf 7379454317793297612932) (lf 16510337190) (lf 8265136760400524181660) (lf 3244303)) (node (lf 10330428900450345598996) (lf 140200686117023) (lf 9076870067985174806694) (lf 3252619)) (node (lf 11208532131) (lf 8560262142083443769480) (lf 139104127639781) (lf 94569274638376)) (node (lf 11611234467) (lf 990909030104334484) (lf 2040055) (lf 136352864600136))) (node (node (lf 927837191354318982) (lf 16845889691) (lf 9371950412022486253726) (lf 3457321)) (node (lf 85837127663781805736230924) (lf 106115624206496) (lf 57731139051561) (lf 10470088732)) (node (lf 55528894275589) (lf 15906513101) (lf 140203907735787) (lf 13087637548)) (node (lf 7449468967) (lf 136904298930391) (lf 16980599019) (lf 126458065109076))))) (node (node (node (node (node (lf 1335429) (lf 123159664394326) (lf 1335429) (lf 1335429)) (lf 16040452267) (lf 123709622493385) (lf 2089211)) (node (lf 10805715081) (lf 137451571331226) (lf 123710025212065) (lf 3391797)) (node (lf 121506572230797) (lf 1614019) (lf 132506789404901) (lf 1597575)) (node (lf 125905692565667) (lf 14832738445) (lf 140203773452463) (lf 123156845821996))) (node (node (node (lf 13221601413) (lf 138553766936676) (lf 13221601413) (lf 13221601413)) (lf 132503030849705) (lf 14832853147) (lf 1148555359906676926)) (node (lf 29139004497941) (lf 16980123837) (lf 15772475619) (lf 3408201)) (node (lf 12819095707) (lf 125908377247941) (lf 132506789159081) (lf 92369177608216)) (node (lf 56627600613411) (lf 132505178546321) (lf 1085498367650955440) (lf 109964048269376))) (node (node (lf 40134926016521) (lf 11363464596172608782356) (lf 123709890928845) (lf 3252619)) (node (lf 99516339626117) (lf 139100905906333) (lf 108203214782563847118798918) (lf 3375461)) (node (lf 106113677893777) (lf 57729259970569) (lf 68727060930661) (lf 109961632350236)) (node (lf 89464347826477860678582280) (lf 1531274456545771540) (lf 2056403) (lf 16107724912))) (node (node (lf 112710479126669) (lf 35737953542169) (lf 53332690001951) (lf 3375385)) (node (lf 972865490711117960) (lf 17114325167) (lf 57731273498665) (lf 3473785)) (node (lf 1351717) (lf 1794253) (lf 132507057823917) (lf 13892911144)) (node (lf 90673421238059478307602444) (lf 12618104419007622332438) (lf 2023655) (lf 15302516836)))) (node (node (node (node (lf 1335443) (lf 136353804124246) (lf 1335443) (lf 1335443)) (lf 8781505959783715651750) (lf 136903762026649) (lf 8389500989)) (node (lf 14027071633) (lf 35738221977629) (lf 1013431976714764496) (lf 3522869)) (node (lf 8117414157133615939724) (lf 1613893) (lf 136905372803303) (lf 14362402902)) (node (lf 125905692598437) (lf 909391) (lf 9372026984762097385646) (lf 136350985551916))) (node (node (node (lf 7231862348606289805445) (lf 138553901154406) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 132503030833321) (lf 1810525) (lf 8389599329)) (node (lf 29139004465157) (lf 12684992669) (lf 13134568226422340206660) (lf 3244363)) (node (lf 18143888220177) (lf 8412634141899923931268) (lf 7449976939) (lf 109961363914776)) (node (lf 127004935774371) (lf 5839167571) (lf 974931) (lf 123158187999296))) (node (node (lf 92919001391241) (lf 103915996881045) (lf 123709890863261) (lf 3482023)) (node (lf 6641530511650192507012) (lf 12953575599) (lf 128108608413863) (lf 3539301)) (node (lf 123705863905425) (lf 12101532530700077006856) (lf 68726792429645) (lf 123155772080156)) (node (lf 128104984289447) (lf 121510330785989) (lf 8121147495) (lf 2080963))) (node (node (lf 918820095555379332) (lf 66524279119897) (lf 123710025195679) (lf 3522841)) (node (lf 10671595675) (lf 96716463925156082222497824) (lf 66527500754985) (lf 3219847)) (node (lf 29140078370853) (lf 1925315) (lf 139104127590605) (lf 125355600674856)) (node (lf 8707709976289488486564) (lf 1108004270019068102) (lf 1693419988264484920) (lf 16644694136)))) (node (node (node (node (lf 4630585349) (lf 126458870415456) (lf 4630585349) (lf 4630585349)) (lf 35737416605737) (lf 136903761928345) (lf 139104999932092)) (node (lf 1812127763) (lf 68723839311901) (lf 1013430876934635680) (lf 3440961)) (node (lf 4228128799) (lf 97926090784102505085681668) (lf 136904835915945) (lf 16107044871)) (node (lf 99517413499013) (lf 1958095) (lf 7584194609) (lf 109963242962996))) (node (node (node (lf 581639) (lf 17047617648) (lf 581639) (lf 581639)) (lf 106114751733905) (lf 68725987057693) (lf 8389402689)) (node (lf 99516339626131) (lf 106115557138589) (lf 13134568226422339960868) (lf 3473749)) (node (lf 53330676293657) (lf 98530627489893313900199942) (lf 15906726059) (lf 125354526933016)) (node (lf 11745419427) (lf 5839151123) (lf 1007667) (lf 136352327729216))) (node (node (lf 6198790635083801870468) (lf 12148048020) (lf 139103053717661) (lf 3244301)) (node (lf 10256777031044682629126) (lf 12953575583) (lf 8781695141208057757862) (lf 3285391)) (node (lf 8264866511433774596240) (lf 7969930299079227113608) (lf 132507057873125) (lf 136349911810076)) (node (lf 1044931881915957384) (lf 990910679573217476) (lf 17114800375) (lf 125357748158536))) (node (node (lf 1433745) (lf 66524279021593) (lf 140202699612375) (lf 3211559)) (node (lf 14698111123) (lf 106115624304816) (lf 62129454227497) (lf 3473789)) (node (lf 55528894308389) (lf 7315497029) (lf 8855504637150434525356) (lf 138549740404776)) (node (lf 3288719399) (lf 119311441764553) (lf 136905708339416) (lf 117661971955796)))) (node (node (node (node (lf 10000343173) (lf 17047486560) (lf 10000343173) (lf 10000343173)) (lf 91882494649641645491191824) (lf 1794139) (lf 140203773386943)) (node (lf 29138736029715) (lf 68723570745373) (lf 6778806307) (lf 3342661)) (node (lf 6375596055) (lf 112713432342661) (lf 136904835899593) (lf 16912539772)) (node (lf 6641602578041397330052) (lf 132506252353741) (lf 1085498367919587536) (lf 138550545711156))) (node (node (lf 1122313) (lf 3557187619) (lf 123709890977949) (lf 7584096321)) (node (lf 117108525703317) (lf 139101174472861) (lf 1062977070778040484) (lf 3408215)) (node (lf 106113677910169) (lf 7896134315035445444742) (lf 1941613) (lf 92369446043676)) (node (lf 1384489) (lf 14698602707) (lf 2056439) (lf 14362894422))) (node (node (lf 7379454317793767399558) (lf 2015422) (lf 9298167940976811344028) (lf 3260687)) (node (lf 10330428896601853558792) (lf 1564847) (lf 1908841) (lf 3277175)) (node (lf 11476967587) (lf 8560262142083443753096) (lf 130307900350637) (lf 98967321215016)) (node (lf 15772000427) (lf 990910679573102740) (lf 17114783975) (lf 138551887888456))) (node (node (lf 1187857) (lf 16845725851) (lf 1843297) (lf 3522857)) (node (lf 88521223397525) (lf 106115489988768) (lf 66528037642313) (lf 11275395112)) (node (lf 95119098552483) (lf 14832738501) (lf 140203907735783) (lf 109962706092076)) (node (lf 11879702699) (lf 123709622509721) (lf 16980599003) (lf 131955623329876))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x5241fc32107ad 0x57e0af81e106de 0x4f60a4813d00f9 0xdbe301860506e5) (w 0x1b8c420c6f30d0d 0x211637986e29087 0x211e1d4823b0b4d 0x184a424c64d0d11)) (q (w 0x1b74357484b8892 0x213600083610c8a 0x213e21e844d06e5 0x1f2428c6f30d65) (w 0xb8c312485385d2 0x1104229837290ab 0x21662eb85f290af 0x1a2c42dc6db0d95))) (q (q (w 0x191242fc4b110bb 0x1a5a322c0010c8e 0x14942f946478dca 0x1400781a090c3) (w 0x1b4637c86d090c7 0x124a42ac5e310a9 0x103c2fa48658752 0x1bc637986f090cf)) (q (w 0x12fa434c6510d71 0x8442d4486b8ace 0x159c0cc84be90db 0x17bc32986ea90df) (w 0x54c03e48718d1e 0x5ec12248738286 0x5bc12248758536 0x21e6032807c90ef)))) (q (q (q (w 0x96243dc06503e9 0x1bb432a42598196 0x12e039804b0cb2 0xf6232ac14f00f9) (w 0x1a3243ec0b5077a 0x1bcc334487f90d2 0x1a3a441c6871103 0x221e12388858ca6)) (q (w 0x2226227843f06e5 0xfb2445c56f06e5 0x143426a488d8772 0xae412a488f8942) (w 0x952449c0c51123 0xab41294895855a 0x226605d8254912f 0x17ca44dc5dd0bed))) (q (q (w 0xf6244ec5d90a12 0x17ec30a489f8892 0x228e22b86169143 0x185430b856110ad) (w 0x196c37786ac90af 0x17d232dc07306c2 0x952356c5db07f2 0x17742fa48a5818a)) (q (w 0x184c2ae888a914f 0x1682445c5fb08da 0x1682454c2390ac6 0x1f8c03e48ab8472) (w 0x1ef400a48ad8e1a 0x22be42886e28f7b 0x210434a48b18792 0x22ce2b886148d2b))))) (q (q (q (q (w 0x952340c6e50d01 0x1a0434448b58166 0x22de2f083ec8d03 0x159c11983a30b51) (w 0x22ee1d783c89173 0x3f614e843701f9 0x94a21bc56b0c29 0x1bcc36448bd8302)) (q (w 0x2306112807c917f 0x1a0a422c8450d91 0x194c33946838db6 0x230e20b85f88ce7) (w 0x75a462c64f0d15 0x96a463c2250362 0x48c03e48c985aa 0x2322466c2011197))) (q (q (w 0x1b6c35b48cf8362 0xb4403e48d18d96 0x92442e84b285a3 0xb642f1862291a7) (w 0x126c27184b291ab 0x2366442824891af 0xa1237bc6db0ded 0x237612f88db8b7e)) (q (w 0xfba42bc5fb10ad 0x1b9a46fc33d0bca 0x1b5c35146e78c9e 0x23862bf86228d47) (w 0x1f2471c5fb0c25 0xb0c12948e58b06 0xe041bf861291cf 0x178c174825e91d3)))) (q (q (q (w 0x125c092815491d7 0x15ac2d44155891e 0x10bc30948ed845e 0x12fa478c53f11df) (w 0x61447348f38ac6 0x23de25084bc91eb 0x23e614682910f21 0x97a47dc87f0791)) (q (w 0xb7403e48fd859a 0x18ec40c48ff85b6 0x215c3a049018c7a 0x185a3a0c7590eb6) (w 0x240e22b8857857e 0x17f4482c5ff06e5 0x24261ce8496920f 0x97a485c5291185))) (q (q (w 0xacc30b490d85c6 0x24462ee825e921f 0x20f2168c2cf05a1 0xf62489c6010c0e) (w 0xa1a48ac4570772 0x3bc03e491783ba 0x11c42f086249233 0xb9617288529237)) (q (w 0x97a429c5fb0c49 0x1944338491d8bc6 0x19c623a86248ca3 0x94a48fc2df0505) (w 0xcf41f9418b8316 0x248e2f4825e9243 0x2462492c3210979 0x76c48f491983b6)))))) (q (q (q (q (q (w 0x3bc1708284923f 0x1ad2493c91f00fa 0x169a35ac6f50dca 0x2092494c583044e) (w 0x9123cec79d02ee 0x24b6259892b90ba 0x2b412385bd0791 0xd2c0418348925f)) (q (w 0x14bc29884ae8107 0x237c2e484d88a5f 0x15a44824531867a 0x241630d86170ab2) (w 0x163410682070505 0x126c25849318a66 0x234101807c9267 0x1d6416c88528407))) (q (q (w 0x11c431d862d0e86 0x1d6c2e685d10e9a 0x24d61d3807c90a7 0x24de11e822900f9) (w 0x1d0a49cc2a70c2d 0xb6449dc7590c62 0x15fc31086290bf6 0x173442984710eaa)) (q (w 0x1d342e787530eb6 0x2382429c5ef0ba2 0x1d5416c88e18bf6 0x18bc31c87430eb2) (w 0x1d4c429874f0c7a 0x17bc2e685cf0eb6 0x24f616c862290a7 0xe9c3a884f90e8d)))) (q (q (q (w 0x24dc2d085a70ac6 0x1bf416d82dd00fa 0x1d4249fc4df0e92 0x13bc271873f1152) (w 0x24fc31185df0ea6 0xa9c30a48a989be 0x1d4c27187510ac6 0x214c3ad88a90afe)) (q (w 0x22a42fd875a9153 0x24fe2e286229153 0x1d624a0c2d909a6 0x237a454c8a90c5e) (w 0x18f43a149438772 0x6d426c48a99152 0x18e44548754928b 0x155c25184bc9153))) (q (q (w 0x89e113807c928f 0x12fa4a4c46b07d9 0x11b431041838306 0x11ac1df83e89297) (w 0x253e2c2875a929b 0x1d6a4a8c5590b3d 0x253c26989538bbe 0x214c26f84a712ab)) (q (w 0x167c2be875a92af 0x138c3aa87510aae 0x137c4ab875309d2 0x12844aa495790a6) (w 0x13cc27487510ea6 0x137c4ab83a30eaa 0x255642988a90e9e 0x1cfc25089531289))))) (q (q (q (q (w 0x1d5427985010ea2 0x1d6a4a2c85309be 0xdbc4a549578afe 0xe041b9875b0bbe) (w 0xe8c1aa89570b3e 0x137c3a48745128a 0x255442988a90e9e 0x158c11c893a928b)) (q (w 0x1d6249dc59f0b4e 0x1d0c0aa8631109e 0x12520aac7490e8a 0x160c236807d0286) (w 0xdcc49d81550eb6 0xd7418e805500a6 0x1cfc3a883a306aa 0x13a427784e30eaa))) (q (q (w 0x1bf44aa89450ea6 0x1d3c26f87490e8a 0x23920aac8531152 0x1d6c3a1814302a6) (w 0x1d642358631092a 0x1d442b2856306e6 0x255c3a9834309c6 0x1bf42d385a90a66)) (q (w 0x239626f87490e8a 0x50c24a84750eb5 0x24ee3a486fd126e 0x167a4a2c57d12a1) (w 0x11b410183730ad2 0x213c247849708ea 0x18c43ac875b128a 0xe8c472893b0e86)))) (q (q (q (w 0x137c3a487450dfa 0x55442988a90e9e 0x17ec2c2893c82ab 0x124417986248407) (w 0x80c42786171116 0x1d0c3ac875b0bf6 0x1d4c4a9863b0c5a 0x1d5427984e90ea2)) (q (w 0x1d3c3a4874502aa 0x124a0aac8531152 0xb74179807d074a 0x254c31086250b0e) (w 0x13a431d87530e86 0x185c44585630eaa 0x1d243a286fd0c26 0x17ec42988a90e9e))) (q (q (w 0x1884094807c8407 0x15fc2ef88470c46 0x1cfc3a983a31252 0x13cc27d84e30eaa) (w 0x1bf42fd82030ea2 0x22a43a784df0e92 0x1d14427875b10a6 0x80e454874f0e92)) (q (w 0x13cc3a8855d0979 0x129c4a789510eaa 0x25541a983510686 0x1d243a286fd0406) (w 0x1d3c0aa83fb09be 0x18a2101c8531152 0x169c49b82dd08ea 0xbf2179c57f0bbe))))))) (q (q (q (q (q (q (w 0x1c21a8c14305ba 0x14c0498359064a 0x15941a8807d02a6 0x8e449488b90b52) (w 0x13bc271873f0ea2 0xe8c17987530686 0x18c43aa875b0e86 0xfec10187590c5a)) (q (w 0x1d243a286fd02aa 0x22a43a7885309be 0xdbc238862082ab 0x167c2698565067e) (w 0x1bf43ad857f0bbe 0x1d3c26f87490e8a 0x128427f87551152 0x13b43a984f90ea2))) (q (q (w 0x80e42981550e8e 0x134c3108471067d 0xd462bf85df06de 0x1284101839f0eb6) (w 0x13b43a984f90ea2 0x5543a384ff0eaa 0x214c26f88a90e9e 0x55637e87450e92)) (q (w 0x80e0ca832b0981 0x1284190850b0981 0xd6615c861686a7 0x1f2274c3bb07b9) (w 0x1b5c34844f3811a 0xb2e03982cb0cbe 0xbf227fc2a104a5 0xdca348c14d046e)))) (q (q (q (w 0x91237ec3850a6e 0xb3414248478536 0x1af637c86bc90a7 0x13a237cc0ad0499) (w 0x210c12244e98882 0x22a628c85f29117 0x241430a837f120d 0xcf428584d89173)) (q (w 0xd32472c4a10bca 0x19521a6c5030736 0x14340c146558282 0x77c0f941838942) (w 0x18bc41d49058562 0xffc202881f120f 0x18442d984b09253 0x193c37a86cb1277))) (q (q (w 0x1936344868b0c9a 0x184a323c6470cd5 0x19ae2e284a3109e 0x7d2336c6c50cd9) (w 0x5c40e4484f80da 0x24f60d6825c82e3 0x25162e788df1061 0x17ba4a5c17b1051)) (q (w 0x254e2e7894f89da 0xf224aac2bd0f25 0x173c4184957815a 0x256e20a85f492b3) (w 0x17c24aec04901c5 0xc3c1e5495f8a3e 0x258e099895c92c3 0xf2a4b2c4050be9))))) (q (q (q (q (w 0xc4445d49678622 0x12cc2dc83c892d3 0x25b621a896692d7 0x25be18884f5096d) (w 0x12ba4b8c4170bed 0x22fc33c49738936 0x22043594975896e 0x1acc364896a9103)) (q (w 0x25de31d88368d93 0xf224bcc6af06c1 0x16b42d784b311a2 0x1b2432586e30bde) (w 0x1b2605489628c97 0x19ea4bdc507097d 0x22bc1e3467b8dca 0x22be2e883af0bde))) (q (q (w 0x19f24bec1b504b9 0x105c2fa464f8c9e 0x1b9e373867c92ff 0x17c24c0c06d03e5) (w 0xde41eb49838a2a 0x17ba4c2c5c7092e 0x220c071488b9116 0x262613387ba930f)) (q (w 0x1b2a329c6530cdd 0x88403e466f8dee 0xcd426546cb8462 0x262e0a382d08def) (w 0x20a24c6c0ef0501 0x149429088370a8e 0x263e0bb88288a4b 0xf1a4c8c3fd0be9)))) (q (q (q (w 0x19f235ac6110d6a 0x231637c867d918a 0x9244c9c5bd078d 0x265e34386b3132b) (w 0x9324b9c31112e5 0x694130499984ce 0x26762da83c69337 0x267e29184110bf1)) (q (w 0x12ba4d0c433078d 0xc441e489a391a2 0x19bc25849a5875e 0x269e2db85bb0c22) (w 0x26a613780ad01c5 0x1eea4d5c6311079 0x18bc40f49ad8c76 0x97c10488ca935f))) (q (q (w 0x110421648cb84c2 0x26c631e87ba885b 0xac43c949b3903e 0x38c4418246936b) (w 0x26e620888a6936f 0x26ee0bb84f70391 0x1eea4dec0ad136d 0x29c4db49bf8c62)) (q (w 0x270e14887ba9383 0x27163ad828f0f75 0x10724e3c63d103d 0x10761ee83df0772) (w 0x91c4e4c87f078d 0x27362ee85f29397 0xfbc1f883bf08f5 0x177c2bf84d288f7)))))) (q (q (q (q (q (w 0xba61748622939f 0x188a4e8c1b504c1 0x1b7434e49d385c6 0x1bb432080008d3b) (w 0x8ec02981d68c83 0x27560ee816483af 0x275e0bf81dd03d9 0x7820cac195097d)) (q (w 0xc3c1af41e18a76 0x1ae44d483cb007e 0x1a3437986c50cd2 0x215229dc0ad0d0e) (w 0x120c3dd88558c0e 0x1254095853a93b3 0x137c1d189d90a77 0x1a1c37986e30bde))) (q (q (w 0x1eec238862d0f6a 0x9bc31787af0b5e 0x1ae41e383af0f5a 0x10bc056868d0d8a) (w 0xd441cf859e93b3 0x13b43d984a10afe 0x1eec3d889d90f4e 0x137c29f85510f6a)) (q (w 0x16d42f786110c5a 0x1bd435c83c70b5e 0x1bcc37286c50dc6 0x1e9434386890d1a) (w 0x18bc3d787050f52 0x10bc14d80ad04de 0x16a411d807c86a3 0x188c24284750b06)))) (q (q (q (w 0x181c2f182e30c4a 0x15343da851d0f76 0x1ad43d887610a7e 0x16dc2de817b02de) (w 0x1ebc1a88247049a 0x9bc31787a90e0a 0xd46217829b015a 0xb4430385e30ce1)) (q (w 0xe5c37f877900fa 0x167c11c823d0452 0xb4c31246718b52 0xbf24ecc6070bc6) (w 0x1c8c3bc82d10472 0xea4246848513b2 0x2472246c6710722 0x123441b8671859a))) (q (q (w 0x1bcc37185ef09be 0xf1c29f854d0d66 0x16dc2de816f0d6a 0x10bc123824d0b62) (w 0x24dc2d4448d8536 0x11d4387880d0a9b 0x27661ca848508e2 0x8e440584ef0ed5)) (q (w 0x1c3c26f85a905e6 0x12844e749db8fca 0x1f4c276880b13bb 0x1f944ed83a3067e) (w 0x137c40487bf0e1e 0x276e24483ec8fcb 0x13c441049df8bc2 0x171425e876f0fae))))) (q (q (q (q (w 0x125416e83fb0c4a 0x178426f887300fa 0xb7401e83f285bb 0x8f411483970afe) (w 0x277c2d4859f0472 0xb7626f87e50bc2 0x17bc26f83fb0a75 0x1b1435c83c70b5e)) (q (w 0x1bcc37180ad0d1a 0x35a1f9c26f0d0e 0xd1c4db80df022a 0x14ee38b826f015a) (w 0x14ec3ed83fb07d9 0x178435786dd0cc6 0xb743f4880d06c2 0x137c180830f13b2))) (q (q (w 0xd861d183f285bb 0x8e42f289db0b51 0x141427687791062 0x137c1d683610fc2) (w 0x1bcc37185af0bde 0xebc409826f0d0e 0x1a3436286b9078e 0x15321b0c42f015a)) (q (w 0x204c1b0848508e6 0xb743fa8723106e 0x14fc2a885550a8a 0x17bc308862d09be) (w 0x16d41d783b30762 0xf1c1d685bd0b5e 0x1b8c37a86b90796 0x1bcc37286c50cd2)))) (q (q (q (w 0x123434386890d1a 0x9bc056829b085e 0x16c42d789ca85bb 0x18bc338881e86c3) (w 0x117a16ec35105ba 0x12f21a8c46306ce 0x19c43d743ad8a36 0x117e16c825e87e7)) (q (w 0xd961b2836d08b5 0xa12231c3af07cd 0xb8c4be448d854a 0x151631783f28a77) (w 0x15361cb83910b4d 0x155631485bf0c4d 0x3b22dac04f0125 0xe5423a807d0072))) (q (q (w 0x18b43da45e1892a 0x18a6172825e8c4f 0x18a2331c5e3009e 0x9407246298bc6) (w 0x15f41b9843f00e2 0x16d41c3836f0c42 0x122424186290476 0x1c1433185e301da)) (q (w 0x18a2012c7a50f52 0x78c3138025029e 0x162a012c7050f52 0xe5c29c825d036a) (w 0xdbe2f185550c4a 0xdbc24284830bc1 0x1a4417e8239044a 0x96012815105b2)))))))) (q (q (q (q (q (q (q (w 0xbf41b7c2371181 0x189221fc48708ea 0x1cc416c843f0c0e 0x178c012872b0df6) (w 0x22ba012c54505ba 0x13bc3a1843f8162 0x15fc1b987b3089e 0x1ea43d2842f0afa)) (q (w 0x10843d6862704da 0x178c312862308e2 0x9433886070ec2 0x1552012c2e30a8a) (w 0xd52242c8ff08ea 0x1dba29cc3070612 0x9122a2c17b02de 0x16d62a889a70c9a))) (q (q (w 0x97a2f0c5e911f9 0xdec1aa462785a2 0x27443bc462986fe 0x1a1e31688368cc7) (w 0xb3417e4689804a 0xe1429983728d5f 0x97235cc5a70b52 0x9b443b46dd85a2)) (q (w 0x26c4e4824c8dcb 0x9b440980e9075e 0x24dc3bc847302de 0x54439187f50472) (w 0x151413685b48e2f 0x149c28d87791052 0x1ae22dac29b09be 0x125421085b50e2e)))) (q (q (q (w 0x1cf40a884130746 0x18bc40f87f50f9e 0x3a22dac29b085e 0xd84409809b1252) (w 0x18bc40f81510ba2 0x2c4152875a8e2f 0x1bcc166899705f2 0x141438b85ef0dc6)) (q (w 0x54414d816f04da 0x1aba38bc62f103e 0x54438b87790472 0x18bc40f873d0fc2) (w 0xf1a2dac5b5085e 0x16d43dd4717875e 0x9616e80250d12 0x169a16ec33d07d1))) (q (q (w 0xcc22dac5110afe 0x1942304331860e 0x1ae2344c093070e 0xdac22d45398a72) (w 0x109c14246b986c6 0x24640f84731884a 0x1cc422d83870216 0x116a085c6b906a2)) (q (w 0x42e398810b070a 0xa023f2c1770f11 0x40c09d807d03b6 0xd4415d86b90216) (w 0x15fc49f89ce8217 0x197e36b865e9233 0xd8e1b1836b08c1 0xdae1f585c307e1))))) (q (q (q (q (w 0x19d21f5c5e5111d 0xfc603986590dda 0x4260a381090215 0x17ba085c53f0b49) (w 0x8434445c389f2 0x224017465983ea 0xdfc1bd865903d2 0x41c078845b002a)) (q (w 0x77437e8103020a 0xa0c14289270e62 0x1ae41b2860705c6 0xf0c38287bb055e) (w 0x42417a41038c1a 0x18341e182bb059a 0x4260bb8822820f 0x41c119862f1031))) (q (q (w 0xd9601d825a820f 0x40e08182cd020e 0x40a083c2cd04b5 0xb8c3dd41038c5a) (w 0x18240ef828286f7 0xdec32cc2af08b7 0x40c3d487a51112 0x1a261b2807c8ceb)) (q (w 0x52c35cc2cd05f1 0x40e08186750576 0xdee1bd891d0f75 0xb3433ac2a305e9) (w 0xb3415182f68daf 0xe141c381f08ddb 0x1bf64c98246870f 0x1a64379868f0d66)))) (q (q (q (w 0x1892347c6eb0dc6 0xbe2359c4250842 0x1a22379c2cd0546 0xb341b186f30286) (w 0xf0c1a882210462 0x40c1bd86ed0c1a 0x97c2f187928207 0x94081877b059a)) (q (w 0x40e3048282804b 0x1f21b1c1dd0505 0xa12111c2350446 0x17ba11ac0f10c16) (w 0x16ec12446ed8a0a 0x223e2f1890c9113 0x233248ec5bb0961 0x190c00048cd811a))) (q (q (w 0x24a62e084c28c87 0xdea32fc65f00e5 0xcf426946d78dae 0x11c4248497d8bca) (w 0x265e16c82fc9327 0x1720f0c20703c1 0xc241a0405d8072 0x16461cb85908683)) (q (w 0xd0a19fc309067d 0xe5423e43438612 0x163e1cb858e88fb 0x16222c6c3970b19) (w 0xc1c1974589872e 0x162e1cb858a865f 0xeaa0dec03b0379 0xe402f43918722)))))) (q (q (q (q (q (w 0x16601c805880bf 0x16a02bc03900ad 0xc1c196405b8072 0xeae1718554865b) (w 0xcda06bc03301ad 0xdc19c4337806e 0xde01b833a8673 0x11a218bc301062d)) (q (w 0xc0418c433b871a 0x11a61c785788633 0x24ca0d5c0350355 0x1584482457989c6) (w 0x10b61dd842c920b 0x12320ebc52703ad 0x1794298448d859a 0x19ae186866a8a63))) (q (q (w 0x12a499c4471309 0xe5c49840318062 0x22e618388b88097 0x14e23a0c7450e81) (w 0x192400045398a9a 0x153632e80728003 0x1752039c66100e5 0x1b6c35445d58dbe)) (q (w 0x197636d86d48c93 0x19fa330c6c50d55 0x1bbc321467f8d32 0x1ce36180728c87) (w 0x52000c6930001 0xc1c00a430d861a 0xc2e1858014860f 0x52184c3090029)))) (q (q (q (w 0x1df400a436d86da 0x1a663b180148d27 0x52354c7cf0029 0x1f1400a46ab8f86) (w 0x1b163df80148d87 0x5236ac7a50029 0x1cb400a46db8f92 0x1bbe3e580148dbf)) (q (w 0x52396c7c10029 0x441b940158f8e 0x2600483728023 0xdca009c01306e5) (w 0xc0c19b43738e0e 0xce61818338866f 0xcda01bc303006d 0xe2c19c43038716))) (q (q (w 0xde1c58036866f 0xcfa19cc3930681 0xe4c1a1433f8726 0xc2601e83088683) (w 0x10b21a1c70b06e5 0x1c0434943738bfe 0xe4e37f86988717 0x1aaa216c7230d51)) (q (w 0x1c5436146938e26 0x1aa638786c48d33 0x1b52355c70d0f79 0x1c7436d46c38e0a) (w 0x1b5637d86de8d8b 0x1cb236dc71f0ddd 0x1c6400a46df8e22 0x1bbe2018944802b))))) (q (q (q (q (w 0x249a37dc7490e81 0x240d146ff855e 0x7b42ad85670026 0x9c03741a383e2) (w 0x1be00886aa804f 0x136a07bc0f706d9 0x1d4226bc4d70b82 0xf6a26dc73f02ee)) (q (w 0x263403e47018b8e 0x151c3b9470585a2 0x8c438247078ede 0x24a382c2a30442) (w 0x181c141470b809a 0xa02387c2e30e1b 0x10b2388c0ef05c2 0xf72389c9590372))) (q (q (w 0x191238ac3850702 0x123238cc23f0482 0x172a246c0f30c16 0x40c009472d8946) (w 0x7740de410383ba 0x97c2df85e70506 0xabc43d474184b6 0x1d262e383d88e8b)) (q (w 0x1d8e157806503d9 0x1df640a84fb0ed9 0x1e962ef858509a5 0xcb23dec1730391) (w 0x1efe26084bf0702 0xf2a3e0c53f0961 0x4436243138626 0x4c03747c38026)))) (q (q (q (w 0xd36024834c80df 0x17f42ff85750f85 0xe2a3e2c6170c36 0x17ca1c5c0110026) (w 0x17644c147c78a1e 0x17fc2ba80088f93 0x1f2e30b861b0bfa 0x94a3e7c0b704a9)) (q (w 0x10042f84927830a 0x25162a5896e9263 0x1b0a4b7c0ad048d 0x260e00980110012) (w 0x1a4a1d9c3b3078d 0x241c546938022 0x1e043c685690717 0x12428181c8930b))) (q (q (w 0x38a4d3c7dd131b 0x1f1209ac045026a 0x1f0a3e2c7ef0f96 0x15ac30d47c38012) (w 0x7124e4c2bd0f97 0x126c26549d9834a 0x277e18884b293b7 0x134c26c820b0b19)) (q (w 0x128428484be8b1b 0x278e10481bc93c3 0x27960548435078d 0x71a4f3c6bd0ccd) (w 0x5cc25849e99336 0x27a633f89e893d7 0x259a4f6c85b0961 0x12ca334c66910a2))))))) (q (q (q (q (q (q (w 0x1b224f7c6b710b6 0x19a605484350cd2 0x27c624d84e70961 0x7224f9c87f13c9) (w 0x5bc3f249f58cfa 0x1ea63d489828fcb 0xc6432bc69d0cad 0xbe416b86ca8633)) (q (w 0x16f44ab498385fe 0x1b3444288690492 0x185a4fbc4b30d9e 0x2403749f9858a) (w 0xc7428584bc80df 0xeb618e83ac93f7 0xec61d88431078d 0x24da218c51f1261))) (q (q (w 0xaf44c149fd85ae 0x4c008839293ff 0x15244bc43938012 0x280e29f86129403) (w 0x31c502c19704a1 0x26462ed8990940f 0x4e21c9c7670725 0xc342e5413987e2)) (q (w 0x15c441143f18616 0x5ae0b584b08ecf 0x1e263c685630f11 0x1a4a3b3c56b0ecd) (w 0x1f9c2b480130012 0x4400a46939046 0x563f580130012 0x523f3c5630ade)))) (q (q (q (w 0x38a00ac56b0aea 0x7123f5c045025e 0x1f9c3494a099336 0x282e2b186128d27) (w 0x1ba506c30f0985 0x4436d406f8fc6 0x1f8e3f880130012 0x178c3f8c2d904b9)) (q (w 0x7240ad81c6941f 0x5c6020817082b7 0x27f617f89fd05f1 0x972490c5e51241) (w 0xefc2e54a1182ba 0x284e16c891a877f 0x2856250850b097d 0x87a0b5c49f02d5))) (q (q (w 0x127e039821f8d0a 0x214418a817912d5 0x6e426a4179917e 0x1a1628885e70952) (w 0x1aaa4b5c1f7093d 0x23fa355c0c7016e 0x285e17c82ff0462 0x21ea24ec49d13d5)) (q (w 0x1284437487b8462 0xe8c1fd849690df 0x286640f87e11026 0xc740084a1b8ba2) (w 0xd542bd8023060e 0x6e4269835d129a 0xe8c1fd88e5067a 0x1fd43f088130942))))) (q (q (q (q (w 0x17342e889590e46 0x287e16882f8943b 0x237a510c2d905f1 0x176c2184a238782) (w 0x285e15a8a168863 0x9c4054813112b9 0x289e15b8254944b 0xbfa514c55113d5)) (q (w 0xbea515c233056a 0xcea516c2330576 0xf6a19dc3e301aa 0xedc4264a2f8b92) (w 0x150c24e43b5876a 0x10405280e2876f 0x1c041bf87488083 0x111c1cf8496814b))) (q (q (w 0x1c06015832e893b 0x27da518c99b0995 0x23ec12449f782ee 0x5dc4fb85bb0b72) (w 0x177413048fb84d6 0x28ce2ee88fc93ef 0x24ba51ac02901a1 0xd22497c84110a2)) (q (w 0x1b4432484c70b2a 0x269445d86b10d6e 0xc4424d85d3066a 0xff4238836a934b) (w 0x89e11d8226946f 0x1b6a11dc0f10509 0x12da36dc23b06c6 0xc4427e896711a2)))) (q (q (q (w 0x23ce28e88f292cf 0x136251cc6011415 0x8744c64a3b8942 0x1a5c1774a3d84e2) (w 0x278e4f18910947f 0x185445c85c50979 0x279c1f348b98ac6 0x17c620885f087cf)) (q (w 0x1be24f3c4090be9 0x49423e4a4190fe 0x23ee05688fa824b 0xf12521c67d1319) (w 0x214435f4a4591a2 0x24c62ed89308d7f 0x291e0a3823705fd 0xb4409d88c105ed))) (q (q (w 0x162a460ca47143e 0x145c2f94a1f85b6 0xb41964a478bb2 0x27c60bb89f09493) (w 0x24c2525c0a712c5 0xb2417749318a46 0x293e22083d8949b 0x2802528c3b907ad)) (q (w 0x292425e45418a82 0x100419c49e193c2 0x4a44914a018682 0xbda094c36b08f6) (w 0xb6409d836b8d96 0x24fc26e447b9442 0x98a49fc5df0afe 0x17c2524c5e70372)))))) (q (q (q (q (q (w 0x231451e45f18a46 0x294e20685f6918b 0xc4447d4a558a52 0x148629085f294af) (w 0xb441b54a598bba 0x9121b5c1470276 0x1774430491d923a 0x29762ee886694b7)) (q (w 0x29c09889871331 0x197435b4a5f84ce 0x119c232865a8cbb 0x196e42883c488cf) (w 0x1302530c5d712b5 0x166c2424a6382ce 0x17ba242c23d126e 0x11d403e459b908a))) (q (q (w 0x29962d285550752 0xba62bf85df05d1 0x18824eec50713b9 0x287e21086b3143e) (w 0x16d62da82e91269 0x135249ac13b00f9 0x25f226ac57b094e 0x24d24bec57b094e)) (q (w 0x141c4374935828e 0x299e0bb84b690df 0x1912534c50711ed 0x16ec2594a6b82da) (w 0x28c1234a6d848a 0x29be2ef88e08147 0x29c60da85e704b9 0x7e60fc81f70991)))) (q (q (q (w 0xc5a264c6010c2d 0x29ce25984b106ee 0x29d62c382db0c45 0x72253bc8450961) (w 0x1a6c18b4a798dce 0x222425946418c82 0xf5c1ec830f0136 0x24dc16d85b48d37)) (q (w 0x17ec17485df11c2 0x16d62f3862685d3 0x189e0e186e70bdd 0x14fc373c42f0c35) (w 0x23862ef8a749113 0x6d42f381d70db9 0x16ec53b85ee83af 0x16e425746dd8b62))) (q (q (w 0x27c12444af8792 0x96253ac1770482 0xb6417b42598582 0x4400480ce94ef) (w 0x29f60c4825294f7 0x816102820902c9 0x1f0a279c12109e5 0x29fe3f7855d0ade)) (q (w 0x272a540c639103d 0x282c541c28b085e 0xa3c3dc4a859172 0x29c3994a87853a) (w 0x18fc41a47338162 0x295a544c7bb0c6e 0x10e438b4a5789fa 0x2a3601183309517))))) (q (q (q (q (w 0x2a3e132826b0e55 0x2a3c3b082670e4d 0x133e26783388e4f 0x2a3e074801f01d9) (w 0x189202dc05b01d9 0x227a548c46d0c0a 0x14a444d489f87ea 0x177429485f29527)) (q (w 0x2a5e13387b8952b 0x12c24c4c9890f41 0x188a54cc49b09c2 0xbda16dc2db0b06) (w 0x83c49a4a9b859a 0xb8c488420f85ea 0x2a7e0c88250953b 0x2a7a155c2ab04a9))) (q (q (w 0x6442164a9f818e 0x2a8644c81818302 0x95a551c2e304b9 0xb9c12e4aa582ce) (w 0xec1304aa78362 0x2a5e54b879e9553 0xf6c1ec837f065d 0xa6c0bd824a9557)) (q (w 0x2abe05489a4955b 0x2ac631986350f5d 0x1bda4e9c60713a5 0x276a37bc4e50936) (w 0xafc46049db89ca 0x5ec2a58a989567 0x1d9413587969533 0x2ad616889228f2f)))) (q (q (q (w 0x16603b8059118d 0x278219fc03d067d 0x134c2c683690a66 0x840e944d38942) (w 0x231c0d8822500b2 0x1662ae86148043 0x74e16682a705f1 0x972112c50d1475)) (q (w 0x179c11248c7859a 0x170425f4225836a 0x20041dc880e93c3 0x22f454f842c9477) (w 0x442164a9f8f9e 0x184a55bc7f50026 0x19bc3084ab98ae2 0x2aee2b086148cdf))) (q (q (w 0x10b2045c08b00ad 0x196c3534abd8f9e 0x1a9e2e087be8cb7 0xf2401f809b01d5) (w 0x1b3433088690696 0x126c27283110966 0xf221a5c335075e 0xcd418884cb0cba)) (q (w 0x9121e4c49b075e 0x5144e2465d8cfa 0x108423e467d82a2 0x58e0b181bc8f7f) (w 0x258621789610979 0x27163fa8009156d 0x43403580f10859 0xce255bc2af0222))))))))) (q (q (q (q (q (q (q (q (w 0xf41a04339807a 0x9e1c180268683 0x133a500c03d1401 0x1fbc3e144cf8076) (w 0xe2e3c0838a8f87 0x1e223c0c4a70f49 0x15743f347678ece 0x562b080148f13)) (q (w 0x29a2355c0cb0d55 0x14444be47a58ac6 0x1fbe2f482608fcf 0x21ea4bec0151309) (w 0x15941d6487b8576 0x261625089fa875b 0x2a9a4bdc4a112f5 0x13944b949fb8bc6))) (q (q (w 0x24662ef891892e7 0x232a534c26b14e9 0x13ac4d248cb9552 0xc1618283b489d7) (w 0x11ea1dac2af0db5 0xa3c52f447b8576 0xc0618086408db7 0x119a270c4e1155d)) (q (w 0xaec1b5438d871a 0x119e13388c486d7 0x982320c371143d 0x179c4e848c58bce) (w 0x227e1dc889e934b 0x134a302c6050c81 0x5ec3c944d38bb2 0x190629f856b0962)))) (q (q (q (w 0x287e30084410c25 0x12f2517ca2f0979 0xebc4e54a5f8b92 0x1f8a53ac4350162) (w 0x1ef2553c56d0ab6 0x5fc4ea47bd89fa 0x19ec51f49d58952 0x126c2cd89ea947f)) (q (w 0x177e2ef8940955f 0x5a60ba81690c89 0xaaa0bac52314a5 0x199406b42ab817a) (w 0x3cc14240d78cbe 0x155c25f465f8c16 0x250630482868ccb 0x1b624cac8511329))) (q (q (w 0x236437546d980e6 0x12be18884ae91b3 0xf7420e851b14bd 0x169c1be85a087bb) (w 0x297e30382da94a7 0xa0255fc4510991 0xb4c38642cf859e 0x28605083b28e1b)) (q (w 0x9221d9c0ad078d 0x182c48b4ac18dba 0x1c6248bc2af01e6 0xe1430b40af815e) (w 0x2b162fd8ac38c2a 0x2b1e18d845507ad 0x13f42a389751319 0x1ee43d887610e4e))))) (q (q (q (q (w 0x1ed439587a70f2a 0x25d62a384b68f2b 0xa4402489f50499 0x27d631a879b0fb6) (w 0x27d2564c6350e71 0x1f6a4facac904e2 0x1f5a564c82309fa 0x2b2656484f70a06)) (q (w 0x217412649f593ea 0x1c9c14884f512ea 0x1d7c3b2876f0ee6 0x22fc34d475f93ea) (w 0x2a5c51e86791082 0x1e7c41388351592 0x1d7c3bb873b0fbe 0x84411186cb0f2a))) (q (q (w 0x26040f8816702fe 0xf5c1878381064e 0x3bc04d80bf0196 0x1804052845500da) (w 0xabc1b181030502 0x2960ee800d122e 0x9f405fc5dd0b95 0x7c40b088cd021e)) (q (w 0xe041bf83831302 0xabc0068007065e 0x250400940cb83ba 0x32c1eb8455020a) (w 0x1c48b82af1556 0x4a065c0a503ba 0xf5c26184550abe 0x21e2082c4a5030e)))) (q (q (q (w 0x157c4a081f3024e 0x81408283270026 0x2940658187094a 0x7740068917055e) (w 0x12ac30480be814b 0x245c0528ac70026 0x2fe2b98012814b 0x68a065c18504b1)) (q (w 0x1f2082c1f10ada 0x98416f815d0ec6 0x774157800d0e22 0x15d42b0801282c3) (w 0x814093807c830f 0x1b400984ab1282 0xabc0bf89d70ec6 0x5fe0ee800d122e))) (q (q (w 0x19400986090dfd 0x68e006891700da 0x12c26e83b9067d 0x5744fb404b8b96) (w 0x77415781ed040b 0x157c05f42598346 0x250422a8012817f 0x77448b82af021e)) (q (w 0x2b2427a876e865f 0xfe405243818b26 0x6e402543838772 0x14ac2f9404b8952) (w 0xabc05f870f0096 0x9f40ee85dd122e 0x88c100807d045a 0x68c466832f024e)))))) (q (q (q (q (q (w 0x7ca025c259001a 0x68c0ee804b040a 0x87440c404b855e 0x28440f640bf8eda) (w 0x12e025891084b3 0x245c111817f0209 0xa1c09381a3001a 0x19e60ee82af0506)) (q (w 0xf3e1e883cf0221 0xd7c1ab85150681 0x1f40448091079e 0x22620688cd0402) (w 0x49c04485dd02c1 0x68c0068383050e 0x2940ee85c70506 0x12e157804b081a))) (q (q (w 0x228a044ca89103d 0xb7c09e40a58c02 0x4144c582e30112 0x68c06588cd02fe) (w 0xabc006891703ba 0x20ec343883c8113 0xabc05282e3020b 0xcbc13e86790096)) (q (w 0x68c15780a50112 0x4243cd40898196 0x1b2c12c40cb8ee6 0x40c03683630b7e) (w 0xa04077800d122e 0x20ea084c1dd055e 0x12c15783630c0e 0x211446b404b8112)))) (q (q (q (w 0x5864898362824f 0x4240b08607137d 0x12c157808906c6 0x2260d789d48097) (w 0x20da084c70f1079 0x1c3441e41618e1e 0x2a9a0bfc63b0f72 0x244c33c41af830e)) (q (w 0xabc0d781f3030a 0x6be0d181dd122e 0x114438289010f69 0x20d400a861b03e2) (w 0x1c143d74015855e 0x61c30d81f108a2 0x540bf86390c76 0x3448b82af035e))) (q (q (w 0x1f8200ac1a303ba 0x180430a417f94ae 0x81441c41af855e 0x68c0ee81f3002a) (w 0x163a00ac1af055e 0x77408441af8e1e 0x245c00a8187055e 0x4262ee88c6802b)) (q (w 0x23120c3c6350f75 0x83412e42058372 0x9f6241862084b3 0xa1e41081770f31) (w 0x156c0b086350029 0xabc48b81dd0026 0x40c16687b482c3 0x245c009855b055e))))) (q (q (q (q (w 0xb34081416182c2 0x61a197c917055e 0x540ee832f0e1e 0x6ba0b0c161055e) (w 0x14f41118201040a 0x1824077816103e2 0x4c08184ab1282 0x3448b81dd0346)) (q (w 0x5741074103855e 0x68c006870503da 0x20da0b0c1dd055e 0xb340b04187830e) (w 0x6be31a883682c3 0x542c48161030d 0x774387810306d2 0x15b40f84161855e))) (q (q (w 0x18dc40c42018446 0x1c441008160841f 0x340ee81a30206 0x2b439b400d855e) (w 0x47406e41038ff6 0x36102800c823b 0x185a0b0c1ad13ed 0x24ac4f841a388a2)) (q (w 0xeac3fa41ad82ee 0x7920eec395072e 0x25920f2c21702de 0x57413042238bb6) (w 0x94c51a8254865f 0xa2c30d43698572 0x9321c1c24d085e 0x4cc4e0439582de)))) (q (q (q (w 0xf3e0608250872f 0x6240ce83bd0615 0x2be057824c87a3 0xf8a241c1771581) (w 0x4352453d866a 0x163e18889568b13 0x255c124830f14c5 0x22142d785b1015a)) (q (w 0x19e637188510dd6 0x1a962e483f711bd 0x29ca386c5cd04c1 0x220c12447118b5a) (w 0x1e123b1c0e30ebf 0x20d23cac8090ae2 0x1e463b387910ace 0x19762d8865d0391))) (q (q (w 0x1d4c056828f06c1 0x295c3ff47998ffa 0x1e7e10e88230f37 0x20e440e83fd1021) (w 0x2b414789ca8feb 0xff422887f70e9a 0x10bc2d785b10812 0x14441d18354908b)) (q (w 0x220e09889c090f3 0x15a443c0a7110d 0xc7c1bf8909010e 0x253443c87c306ba) (w 0xfec28887e70746 0x24c37f4057867a 0x7b40fa827f06fa 0x1b140018029003e))))))) (q (q (q (q (q (q (w 0x113c088810f0132 0x1f0c036800d0296 0x7741668659091a 0x152c27b89ea84ff) (w 0xc9619288f6863f 0x273218fc5ad063d 0x1e6c3ed48c58a1e 0x21fc124479b9046)) (q (w 0x1a3443489a0919b 0x295c12487df0faa 0x9ac2d785b1015a 0x193c504490182ee) (w 0x16c42e682490d16 0x21fc4b7491784d6 0x250648088269257 0x9224a6c5cd11f9))) (q (q (w 0x5dc27b854710be 0x4224bac5ad0b62 0x12c4367867f13b2 0x4260bb85ad0a8e) (w 0x51c09d82d51159 0x8443a582ff05ee 0x9144dd80a70516 0x16c4442867f0492)) (q (w 0x197209dc17704d6 0xfdc41f48ad8436 0x26c18788d29303 0x16b42d883d707b2) (w 0x1d7e3af896291a7 0x714514811512d5 0x4d406f80e30392 0x1a2c336864f10b6)))) (q (q (q (w 0x16b42d882490d1a 0x4d627e804904d6 0x38c08a8085093d 0x9fc3ab408581be) (w 0x1d9208ac28b053a 0x1dba13fc5170a2a 0x268a24fc5170a12 0x1c1c4b1c58f0622)) (q (w 0x1d943bb876f0702 0x164c2d785ad0ed2 0x1c1e2d783b28703 0x25ae2d880ad119a) (w 0xf5c1ec88e90e01 0x29c48a87568e03 0xac1ec49158136 0xacc052498b87ae))) (q (q (w 0x25bc43f858e9347 0x275617186b29383 0x27543d485370e1d 0x17ec56286170c2a) (w 0xfc229bc28b0f76 0x1cc400880090686 0x270c41e473183ba 0x1d6414887429387)) (q (w 0xca41ef49d5950e 0xa6c3bd43298192 0x44247cc8f90f72 0x1b40f683870052) (w 0x275e056897483db 0x27660bb85470961 0x1e4c4fac29b1079 0x28462b089c49413))))) (q (q (q (q (w 0xa443d94a35888a 0x217c1224a3d905e 0x20a441b817709ee 0x1854459853f0ad6) (w 0x4f242fc5ad0b62 0x77403e413d83ba 0xb460ee82d080fb 0xbca37fc1dd0dfd)) (q (w 0x77443942f383ba 0x19560ee865490e7 0x24da335c1dd0cd5 0x774465493783ba) (w 0x1a260ee86889197 0xb9247fc1dd11fd 0x77400942e583ba 0x1c160ee87048027))) (q (q (w 0x42365c1dd0d95 0x774004401183ba 0x27fe0ee89fe8013 0x89a4fec1dd13f9) (w 0x7742da422783ba 0x22e60ee88b88b6b 0x260a50bc1dd142d 0x774174498383ba)) (q (w 0x24d60ee893485d3 0x11ea531c1dd14c9 0x774242447b83ba 0x4a60ee8128890b) (w 0x75a1b5c1dd06d5 0x77454241d783ba 0x23060ee88c094cb 0x29ea539c1dd1569)))) (q (q (q (w 0x7745594a7b83ba 0x13ce0ee84f2950b 0x52025c1dd0095 0x7741b7401583ba) (w 0x8060ee820086df 0x2602006c1dd0019 0xaf442f41dd8772 0x63c250886a90bf)) (q (w 0x21ae00886de831f 0x15162a287e50eb9 0x1f962fd82c71145 0x1e2a543c5d3105d) (w 0x20423c5c7850ba6 0x174c4104a89950e 0x174c4034a979012 0x174c3b54aa7902e))) (q (q (w 0x174c4064ab38ee2 0x174c3e94ab59056 0x174c3a947d38fb2 0xaf44504ac18e9a) (w 0x1dfc564c53f158f 0x1e9c3eb831f0962 0x1e1a565c5ad0fbe 0x2b2a563c81d158e)) (q (w 0x5dc1228acb90ba 0x27b2566c5b10fae 0x91432e868b0b2e 0x165e2d685b102ee) (w 0x174c3d949ed8092 0x280c2584acf8f5a 0x1a2c4e5885b085e 0x2b44b781770bf6)))))) (q (q (q (q (q (w 0x16c43e887d70fbe 0x185a501c5af0b5a 0x4c42178751058e 0x1fec2fd89b71396) (w 0x5dc2a288270206 0x40e06c85af0b62 0x124081879f0cb9 0x23bc4e541039406)) (q (w 0x2b42fd85710ea3 0x16bc2d887fd105e 0x17ec3ca87508ae3 0x174c3fb8811015a) (w 0x16bc2d8878b0ae2 0x16c44414571895a 0x1e5616388b28ea3 0x1e7e3c385fb1571))) (q (q (w 0x12c429f88e31511 0x220e2d68a9702ee 0x23be3e98a57152d 0x2ae62008411154d) (w 0x2b463fe85d30fed 0x2b4e0b782170cb9 0x2b5610883990b51 0x243256bc53f11c5)) (q (w 0x247c3a04ad98b9a 0x1d0630382e30ef6 0x1d0256dc5d31025 0x1d0614582910536) (w 0x204c2e989d11061 0x1c360da870c95bb 0x20c256fc22d0dfd 0xb244884ae195b6)))) (q (q (q (w 0x2b9631f883695c7 0xb8c12e84cd0c45 0x143c5728ae78c0e 0x2b92574c5cd0be6) (w 0x2ad2575c5cd1152 0x22cc3bf4aed8c7e 0x22cc3c64aef8fbe 0x26f42fd828b051a)) (q (w 0x83c3ed8049106a 0x1ab431f87730ffe 0x22a428f8aeb15da 0x99c2e685f30b62) (w 0x83e574813708fe 0x1ab4200817f1009 0x20c441485d31026 0x5fe2e685f50ef2))) (q (q (w 0x216c1e3842f1105 0x924346868b10d2 0x2a5c056863702ee 0x10042068ad11566) (w 0x17cc26f85af0b62 0x5fc13385cd0bea 0x28f2441cae9041e 0x181c45188110ba6)) (q (w 0x28f6175828b0522 0x1e2c3f286371511 0x1b6c5608a3d15a6 0x1f4c54b804902ee) (w 0x17cc26f83f91566 0x5fc13385cd0bea 0x1f964418ae9041e 0x15644be84210c41))))) (q (q (q (q (w 0x164c30a86170b32 0x200c4a0877692fb 0xa44146860712fa 0x2b5a51ec5cd0516) (w 0x2b44e581ad085e 0x1f443eb87d90fbe 0x1d962d785b10eca 0x1d2c2fd82c712f9)) (q (w 0x1d4456988030f06 0x16c42e68049137a 0x1d4609b826709be 0x1d443b789c10ed1) (w 0x99c2d785b10eca 0x1f9451e86370a56 0x83c0bf88830a56 0x2ba423f85cd0be6))) (q (q (w 0x1d464308ae4841f 0x173448685cd041e 0x1584222806e841f 0xb1c30a8ac50c2e) (w 0x29c0bd874b0f06 0x25bc12382450ff6 0x20723b2c5fb0b62 0x1bee4f386fb1146)) (q (w 0x1f9640f84510eb5 0x220e2e68ae70be5 0x220c55c8aef0a55 0x185c3f2897d0bea) (w 0xa2c146820f051e 0x17342f982911226 0x1f5422887469107 0x17342f988830a52)))) (q (q (q (w 0x244c30b828f041e 0x1d2a3a3c28b0522 0x21aa3a5c7f908a2 0x158455f84450012) (w 0x136e2a284db001a 0x28043c58a370f0d 0x205a2a2c89d1166 0x1e62435c81512e6)) (q (w 0x21ac42284510ba6 0x216c2a284db148e 0x1d2c1d9896b0d6e 0x14fc21787e50e8e) (w 0x16bc30a8ac30c2e 0x244c37d82670bea 0xa2c148828d051e 0x2a2226dc5cd041e))) (q (q (w 0x20f43fa83e115ce 0x17cc2f5829109b6 0x136e10785cd0bea 0x1f543f089e71405) (w 0x137c44e851504fe 0x83c13385cd0be6 0x28dc3f0454589b6 0x280455c87d30faa)) (q (w 0x17342fa85450df7 0x5dc32e4545841e 0x20a4024821d0e8f 0x1d2e1338779106e) (w 0x2fc40a80490e8d 0x1da205fc2670eda 0x1dba3a3c2670206 0x21a43a3858f0206)))))))) (q (q (q (q (q (q (q (w 0x2fc4f387650d1a 0x145c287889d0e96 0x17342f984df0b5e 0xd1426d820f04ce) (w 0x2b6a3a3c60d0a8a 0x1dbe40f883107fa 0x17341fc89e7154d 0x10bc569879e8f33)) (q (w 0x1db405689cb0092 0x99c2d785b10ff2 0x2acc0248ad28f3f 0x137c3cf83fd0ae2) (w 0x151426d82670be6 0x1d1c3cc876f0c1a 0x15c62e685f5041e 0x1e7e3fc858f1029))) (q (q (w 0xff456888ef1565 0x1d9434688690f3e 0x136c13385af0ae2 0x1dbc3068545068a) (w 0x17d410787470f32 0x163c54b45718b9a 0x21a43cf83fd15a2 0x15c429087650d1a)) (q (w 0x15143a3876f0f32 0x17342fa85af0c1a 0x151626d820f04ce 0x143c3ef86350fb5) (w 0x40c3bb45718a2a 0x18d43cd410384ce 0x1d2c05f89e70206 0x143c44e85150ae2)))) (q (q (q (w 0x83c26d85450a2e 0x40e2e685f309be 0x40c1c0c3810ee5 0x14542b880bf13ce) (w 0x137c28b850f113a 0x136c10785cd0be6 0x2a1c3fa40bf8a8a 0xbac55888188207)) (q (w 0xff431a8ab48ae3 0x2fc08188a90ae2 0x17342fa820f0a8a 0x24ac3cf41038bd6) (w 0x15162d785b10ff2 0xff456889c1152d 0x1e6437d81030a8a 0x99c10784db017e))) (q (q (w 0x17342fa85af0b62 0x181c03c86fe817f 0x1f7c14d86890efe 0x23ac0468157014a) (w 0x36416c8a2105ee 0x1f8405f87a70516 0x25d4565824880f3 0x5dc03c87d1015a)) (q (w 0x9fc3f087db0fae 0x137c12185b10f2e 0x22742878517017e 0x2362e685f30a2a) (w 0x271414c85610f25 0x23f43d841038eb6 0x29dc3a141578b9a 0x9240e480a70422))))) (q (q (q (q (w 0x12c436788850cfe 0x16b42d8804902ee 0xa642b0875c841f 0x83a26dc73f0726) (w 0x40c0ab84db04d6 0x185c052853f0882 0xa2c30086151586 0x4260248108814b)) (q (w 0x20f43bc88371052 0x145c05f84df0f76 0x22742e685f30a1e 0x83e33887b882af) (w 0x83c26dc6710e81 0x11fc04680a502ae 0x137c05f8517113a 0x1dda107c5cd0be6))) (q (q (w 0x83c135877909b6 0x145c05f84df014a 0x23444e85cd0be6 0x295c402420f88fe) (w 0x1b3a26dc7791052 0x1fec0bb84b10276 0x288209dc5ad0f56 0x1aec329895d0256)) (q (w 0x295c1d985458f62 0x1243cd813b015a 0x143c05f84df0b5e 0x23410784db0a2a) (w 0x17cc28b889d08fe 0x10bc30a853f0b9a 0x15c614586010c2e 0x16b424f89630ed1)))) (q (q (q (w 0x1bee28b84df0b5e 0x14fc37d826b0ae1 0x17342f986010c2a 0x83c23f808d0516) (w 0x200c2a3813a8ae3 0x15144d0413b8ff6 0x4ec05689011282 0x11fc2d780490f36)) (q (w 0x15c41c0826b0516 0x137c046820f09b6 0x143c28b847f017e 0x17342f98515113a) (w 0x1f6c3198acc811b 0x90c3cb827f0fc2 0x143c28b80bf09be 0x17342f98515113a))) (q (q (w 0x22b43c9420f811a 0x20a442f804902ee 0x18043dd8779106e 0x2354266825a8a8b) (w 0x1bee3d8857185b2 0x115c4f68a4b0ea9 0x216c258853f11c6 0x914346868b0cda)) (q (w 0x1cfe2d685b102ee 0x1bec39f85710ec1 0x151630084df0a8a 0x9ac39385710ef1) (w 0x151606c86010a8a 0x1cfe2e6845f0f61 0x165e02485971069 0x29c17b82bb0ea9)))))) (q (q (q (q (q (w 0x1fa43c6808505b2 0x165c2a38a290f6a 0x714258803503ee 0x844336864f10b6) (w 0x91432e868d0d16 0x16b42d8804902ee 0x1ddc3198772806b 0x55c39f80350b2f)) (q (w 0x234107854509be 0x2fc28b850f113a 0x165a01ac5cd0be6 0x2fc2a2803504d6) (w 0x17342f9850f0a2e 0xd6107808d113a 0xd3401b86a30ba9 0x163c3b440378f36))) (q (q (w 0x19844348037093e 0x17ac2d787650d1a 0x136c046850f098a 0xf8428b889d041e) (w 0x11fc06c80350832 0x17342fa85f30a2a 0xdc2b88726806f 0xd426d80d90c02)) (q (w 0x17cc28b889d041e 0x10cc4a040378b9a 0x1e6c09d80ad1396 0xdc1c0826b0092) (w 0x1454046820f006a 0x16c428b850f113a 0x17342f984df0b5e 0x1e201ac47f017e)))) (q (q (q (w 0xde2e685f5081a 0x181400982e30e61 0x147c2ae87a70fc2 0x18542e685f31152) (w 0xa2c30086171586 0xf1c0bb88cc811b 0x2b4454b8ab3015a 0x235209dc5af0b62)) (q (w 0x1e9c29581578b32 0x17cc0bf813b0802 0x185405f85cd0bea 0x4ee3008617085e) (w 0x181422e87091181 0x218429487a70fc2 0x17cc01b808d0276 0xd423f80bf0b9a))) (q (q (w 0xa2c30086171586 0xfe447e8ace806f 0x23605f85cd0bea 0x1e4c09dc16f12d5) (w 0x14da107c779100a 0x4ec1c5434d8b9a 0x83c302806f0726 0x148445488b30aba)) (q (w 0x10bc56186150b9a 0x5fa1c5c6010c2e 0x17342f9852b02ae 0xe2c1a286010c2a) (w 0x25cc468858e82af 0x5fe4188829100a 0x235454285330685 0x21840bf860508ba))))) (q (q (q (q (w 0x16bc01b838b02ae 0x185c561847f0b9a 0x180414586150a7e 0x2fc01a834d011a) (w 0x1f842948778806f 0x5fa1a6ca9d02af 0x16bc2e687790a42 0x9ac1a68a9d02ff)) (q (w 0x185429f808d006e 0xd42e685f30c02 0xdac4c140378516 0x282414e875b011b) (w 0xa2c39187bb107a 0x188c103816286d7 0x181c171870f04ba 0x1ee20b1c28b0b9a))) (q (q (w 0x218433887b50c66 0xdc1b581630b9a 0x74a01bc035017e 0x9ac02489bd0256) (w 0x58e40285b10ef2 0x14fc2a589550c29 0x14840bf88371052 0x1f840b181bf10c2)) (q (w 0x174c40986ad0802 0x17342fa87bb1062 0x180401b8035017e 0x10341fc87d282c7) (w 0x81e2d8839683a7 0xd820b1ca9d02c5 0x2a241b5c0ad0866 0xdac3e8438b95a2)))) (q (q (q (w 0x74c1c584010fbe 0x1e2c1b2847a83a7 0xbdc108865d02de 0x22a454b438b85b2) (w 0x216c10d8a29156a 0x21dc0b7868b0cba 0x2b041c582bb0f16 0x16b42d88049040e)) (q (w 0xdc0e985f309be 0x2fc56785cd0bea 0xd457081631512 0x21843198ab483a7) (w 0x58c54481d31566 0x20120e9c5cd006a 0x1eaa15dc83d06d6 0xaec33887b906d6))) (q (q (w 0xdc05f81d30d5a 0x2a74570403782c6 0x1de4292817e83a7 0x17cc1a68163107a) (w 0x9ac0e986ad0b9a 0xd654e8035006e 0x207c3f089e709b5 0x279c0528078806f)) (q (w 0x227428b80bf09be 0x1e62e685f30a2a 0x9f42c286710f51 0x185c03c8419087a) (w 0xdc2fa828b1586 0x180401a85170a2a 0x17342f980bf113a 0x15c43d7407981b2))))))) (q (q (q (q (q (q (w 0x9fa052c5cd13ce 0x1e430684df1406 0x145401b8601014a 0x2fc01a8517113a) (w 0xbda0b1c5cd0be6 0x1e0c16c8211057a 0x1ffc18f80491376 0x58c2c787690f56)) (q (w 0x1a2c434864f10b6 0x1e405287650d1a 0x2fc2d786010df6 0x227428a80370a1e) (w 0x173401a85f30a2e 0x1f54084881c80f3 0x1ebc3b68819102a 0x143c05f84df13ce))) (q (q (w 0x17cc28b889d0a2a 0x1ec2052c5cd006a 0x4263dc87ab13ae 0x58e4138a571005) (w 0xe043cd86710211 0x143c05f8079014a 0x145c44e8515006e 0x1e62e680350be6)) (q (w 0xdc06c86710e4d 0x17cc28b889d0a2a 0x1fe201bc5cd006a 0x1db440a87d514ae) (w 0xdc03c89910d5a 0x17cc28b889d0a2a 0x2b3a01bc0350b9a 0xdc3b780bf0ce2)))) (q (q (q (w 0x1e62e685f5006a 0x1dbc03c899107e5 0x17d405f8035006e 0x136c3f040358b9a) (w 0x1ddc0b187de806f 0x11e42c1807c80f3 0x29617286250c46 0x117a01ec03d07dd)) (q (w 0xefc4e240bf8b9a 0x4263f384a1075a 0xd40b1c9b31075 0x5dc27d88d282ff) (w 0xfec224883f1052 0x74e2e888130772 0x1f9c43c831b1389 0x26aa13ec3fb067a))) (q (q (w 0xd441d87bb03a6 0xd431d883a83a7 0x20a427d88fa84ff 0x20dc43c8109061e) (w 0xcf42e6860104fe 0x174440983fb12b2 0x20144d580351076 0x1eec01a883b03a6)) (q (w 0x245c250898e83a7 0x227c04d86010b96 0x204c1dc89590b9a 0x26ac01a883b0ba2) (w 0xd441d85050f76 0x5fc0e987e10092 0x20dc2838a648577 0x16bc2d8860104fe))))) (q (q (q (q (w 0x2b401a883b12b2 0xaec40280371356 0x1eec3bc817f03a6 0x1f0a0e9c0351076) (w 0x260422984410e5a 0x29ea13fc5cd0772 0xf6c22984570f02 0xee419089810a16)) (q (w 0x250a15dc33d07ee 0xee42e5434d87ee 0xe0625085ca86d7 0x181c2e5438b8b9a) (w 0xefe25083b9072f 0xdca0e9cad903a5 0x29fc548846d04f6 0x1734224884b0c2e))) (q (q (w 0xb8c48d427b8bf6 0x11c41fa83e886e7 0xce42e9880f1476 0xfbe40085cd105a) (w 0x20321f9c471116d 0xfe619f880b13ba 0x11c41dc83f5116d 0x28e4541861488af)) (q (w 0x16bc2d885fb0ac6 0xb761fd82dc88bf 0x1f0a236c5fb06e5 0x11e630b8ac30882) (w 0x249401484e914fd 0xd4c2858321033e 0x209452489a70942 0x1a2c327885b063e)))) (q (q (q (w 0x1e3c0b7821b10ee 0x161423c828b057a 0x17ec53788d51066 0x174c41682430b62) (w 0xd441d81d305b2 0x11ee3198838833f 0x181c46a449f806a 0x127c41984db8afe)) (q (w 0x203c2e9882d1036 0xca2274c0351076 0x8ec3e186c508aa 0x1e3c025848d0cb2) (w 0xa2c14e829b0eae 0x203c0cf84e88653 0x1e3a0cfc03503a6 0x13dc18f84b11592))) (q (q (w 0x15f43e144e98b5a 0x2354229844109ef 0xba441684e711a6 0x1a2c42d84e91066) (w 0x2454412879d0492 0x90c2d885fb04fe 0xfdc01e80351076 0x14e213fc5cd0772)) (q (w 0x1f0a174c23d074e 0x2942e28603075a 0x260416c86b305d2 0xee41fb803d0a36) (w 0x14442ef42e98b9a 0x1c42290c33d0afe 0x3f400c80630cae 0x11543ab80a70266)))))) (q (q (q (q (q (w 0x216c03484b30712 0x1a2c18d878f0ca2 0x14fc2a785510d1a 0x6b412284770f86) (w 0x18942be807f074e 0x16c446a80a50652 0x1e7441c83450b5a 0xba441284e70486)) (q (w 0xf413f849f1066 0x20041dc83f70b9a 0x181c01a883b05b2 0x127c4198521105a) (w 0x200441d81d304fe 0x81c3ab4063806a 0x1a601a828b057e 0x158410382990f1d))) (q (q (w 0x228c45084790eae 0xd441d85fb00d2 0x1f0c2af887a80d3 0xbc22a844300be) (w 0x3240cd806b083a 0x12c11d86c50656 0xa6c3ab878f05a6 0xe02017c28b053a)) (q (w 0x1a423d405f8772 0x67c03187dd0092 0xd440d81d31002 0x1b1425285ca814b) (w 0x11541ee80c90172 0x11dc3e18565064e 0xb6446a86250afa 0x173401782070eae)))) (q (q (q (w 0x1a441c83b901b2 0xd441d81d31036 0x1f74024883b0c0e 0x206c400819f00c6) (w 0xbe01a80a51066 0x28b436280031269 0xb4c02580b98476 0x12e145829b0f1e)) (q (w 0x193c0e281a50fe1 0xb6c02582450d16 0x1a441c85b10b9a 0x181c01a883b1066) (w 0x13f409a80a70eae 0x29401788250f3a 0x1f7402480691072 0x90c400819f00c6))) (q (q (w 0x1fb441d81d305d6 0xbe01a881b0e36 0x1e3c22282990ead 0x185c45088b314fe) (w 0xafc3ab404b8516 0xd8421784350c2e 0xd8c05c40638096 0x1d5c41982d314be)) (q (w 0xa6c3c7829d0c66 0x20e421989cb0516 0x16bc2d885cd00c6 0x18e05680351076) (w 0x20e43ab842f10ad 0x21a44d089e50766 0x18c3ce82490d1a 0x74c12185af0b62))))) (q (q (w 0xbc30380ad006a 0xbe01a883b1036 0x18e1dc86a50b95 0x2b0c30a84410205) (w 0x1a614588a30c2e 0x1a410389030eb5 0x173403187e10092 0x1744409881f12b2)) (w 0xc7 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,15089733908562725355524),(4,128657491853445),(6,11611168925),(8,128657491853459),(9,128657491853475),(10,95118695833724),(16,8560190076241323565208),(18,8154023897059201384501),(19,108312365498509),(23,554647916912028714415977472025),(24,193140408490553001469529890820),(26,136897184047129),(27,76775202215699647589425177),(30,1108004270019068039),(32,84626873593025476553809925),(37,631425893818123620958352154677),(43,41211057938851813074581564830101209208),(44,1139548160450666684),(45,65289373713512167852081284),(46,900812294652502148),(47,9224480049372071649493),(49,2832539047511631784150692029164425626696097817),(55,1053962173800874068),(57,14942214005766452543494),(60,623990696393869991957739511833),(62,95668115996806),(65,12101532526851584983057),(66,3122256787255938992028291056265648411024359430),(68,127005204226211),(69,941344691298836612),(70,869298093786636422),(80,1531274456545304595),(81,93089501971846011145134099),(87,65969186436410596046580471919796264966),(95,17114341495),(101,8855464075062946955301),(107,212949262507803467967247810566),(123,986377389238960260),(130,139654890193136),(131,1581222),(132,628949106897582672756432625865),(133,1085498366040080493),(138,5030594713060457515773889431969845),(142,84627131914996503032307732),(146,1144036915530088609),(147,13909390023763541131300),(148,9372053998112584949958),(156,1947304459941199242945950717706246),(157,294657537779970365146844700697),(158,1013405584475791494),(170,1693439229918904348),(171,1144051210186719272),(173,89464347826477860678557704),(175,52594619603403980974112900),(176,16711491747),(177,139654621561024),(180,119988322805682997972582406),(181,13134568226422339739683),(184,732891937394506636878170759173),(186,1121531563320451273),(188,126034354072502717410082821),(191,9371954901322085867545),(192,1144013822497169554),(193,1062976521021759651),(195,139654084427901),(197,103366241132713),(199,8892375605650516189353),(202,8707908163813707686021),(209,1139548159779242141),(213,1324083581899038754),(215,139654083878977),(222,1035923583082487970),(233,7084306394466566447129),(235,8892371085555798450310),(238,1031445275377049801),(240,131403183644834),(242,742796666966704734627153920041),(246,507612242114560930430376452229),(252,108203214755541699262816303),(256,596749063320563530166000779398),(257,8560320698775009304709),(258,1892515),(259,294659048014907679746761629704),(263,5152256977894190174335916927524889),(271,122105640140007374858846224),(273,16711868569),(274,127008962560169),(275,1085464828318040198),(282,986392784616530067),(285,1126004373065015443),(300,135255970668710),(317,631425893744251074077812260983),(318,628946386261014152887699939529),(323,8486529193584326156325),(341,12147990681),(349,42374274387271434518193540393386541208),(357,2877975827565995229190),(359,869298093920960666),(360,106115691053190),(366,74357461315493724436447433),(370,140200551514246),(377,631422266376505427030502285446),(384,207996898847158477818741964804),(385,179226167279687),(386,262469585527588075253608267780),(387,887298196832829572),(388,109412279795844),(389,950348591616016516),(390,1022406185653944452),(393,12544200348022356475909),(395,11953868503918762827780),(396,9924798713404750077956),(399,13134617770966043172905),(402,8707908164913420902533),(406,954875284611965060),(407,16510132387),(408,1026937276964839556),(411,179227241021511),(412,15436677319),(413,58160661691857385122652836343566245911),(415,14362935495),(416,15436792007),(417,128657491853447),(421,534836342184368728903346888740),(422,127008023158985),(424,1135030266232471708),(425,1040457422299799716),(428,1139548159443738805),(432,35968937717283737938862100),(434,1556615),(436,76472380379406792505098386),(437,1126035161941205205),(438,986377388634980484),(439,869292046204256390),(441,140204511600855),(445,1572928),(449,762647537465166942979297148948),(451,8154384221869138354346),(453,1126026915805282423),(454,2150175607069896720337866078683142),(456,1080978823225868432),(457,1053962173263708200),(458,93089501971846010809688084),(459,140204243173586),(469,17114710238),(470,1085493419445952713),(472,1531277205727518740),(473,12544200348022960726041),(474,76171550863537540275667068),(475,13134563722822712401961),(479,9408947490109167165653),(484,2393581855892634958362446972370964),(487,846776246755074181),(488,8449568168490229342342),(499,10367601642015057035286),(501,8781690636508180324518),(503,631424381922875740989154058324),(504,9224480011433349791876),(505,1148541614534877394),(508,77077470573098647799251030),(534,139648849559684),(536,136904567349449),(539,1139548160852983981),(543,299612924972964776347271864349),(555,140202833797333),(557,129205368488109),(559,5172640919437284137067903445278740),(561,12618104419007823659030),(563,2292122757084611827494454378659865),(564,1648379043718709294),(566,140204712927447),(572,76473782579683514820034680),(574,1144036915530088606),(577,6247281772059056059858950535061524),(578,77077913380538559080308870),(582,14698422429),(590,8892344072205713907872),(599,881516070650823149021578207252),(612,16980345020),(615,128106528039079),(617,5152348606011197913644875537514694),(618,9076883580983483097254),(619,1071984270166769830),(621,140203907670209),(624,279805582444985181619504783385),(628,484604464769845722483750966681921724424228),(629,34155954888303855178162196),(633,797232802361991302),(635,77078171670992086292332664),(639,12953493668),(656,9408924972110090674369),(663,13134581738870691110980),(664,8560329700476840386726),(669,140204243214505),(670,103367511472574634396368969),(672,119687825596956837415600194),(678,14610172612439680614406),(682,140203706269886),(700,13134626775416653520932),(708,12064467880474358890500),(709,1080995317913796782),(710,628947897750370604595241828550),(711,102762421292397422382063641),(712,1144045712696983726),(717,1607851595344445496),(730,127006546198662),(737,13872496543862459277368),(752,1761473),(760,1121531563320549577),(787,299617156655915653387992219684),(788,8560284664479895593158),(800,7221166768913402132783986587222069),(801,14499438098204019703812),(802,14647012050793696116740),(803,2629913),(804,3481929),(805,299612925304997153128940077076),(806,765084727195193116863389728804),(807,3481897),(809,3547417),(810,1013405584475758726),(812,129205368365213),(813,1481734860644696132),(814,2413864252498673707819766292709384),(815,120409275465885),(816,3514697),(817,139654487400488),(818,8892389116999154548900),(820,250093207523047756379608817689),(821,1139540463466602721),(822,3514649),(823,13171538285659498971196),(824,2089153),(825,3547421),(826,869299193499721888),(828,7647042893974249803509592557527065),(829,3449129),(830,9371959387881564774453),(831,3547433),(832,2531629),(833,3481901),(834,1085498367583789219),(835,139654083879033),(836,104465282875536),(839,113944653082427319707410452),(840,869299193029795985),(841,9335119983066211024996),(842,2629941),(844,1035916984536039526),(845,484613270235919058516339010521662338015268),(846,3252549),(851,74659729681894429093560452),(852,963859390498111574),(853,815240603533221972),(855,12953452704),(858,309521886043754412736338427924),(860,12953551008),(862,3383639),(863,2810197),(865,864780198695960640),(866,1116981777828708472),(868,693275741587213894793495289881),(869,869292046472691846),(872,3383655),(874,729666712316706840),(875,96768634388544),(876,13540261456164526620678),(877,2398315440155648008200),(878,36573991008492344140259364),(879,1008895386771816544),(882,93091752492637402220044329),(883,139104060145757),(886,13872496543860580089897),(887,76774722591347080636080247),(888,3416445),(889,12953428128),(891,108203214751036999385817126),(892,93090424327065744601022489),(894,841892317396752661897848201236),(895,1125995025135698054),(896,626473226154834541713504747720),(898,7121240444705097097350),(899,12544321949061391753241),(901,62870636635070970534658181),(902,15503532151),(905,9371698170855431282807),(906,1067470223769706644),(907,1531274456680013844),(908,14647012061241271173124),(921,954846687443263509),(930,8707655931444088512657),(932,1130524467246309524),(936,9372067521002939883585),(943,16118370203458476042831168129342840852),(945,138665304511909039176671199240),(947,1139541005369638956),(958,8412724196295184293984),(964,1139541013222342768),(968,8744788083430233243692),(970,1139548160047554717),(973,594280135451020834569070125081),(974,9150611980239077974053),(978,1139543212379906244),(980,1053962173263904832),(990,732891031327367254858969456648),(991,1144036915731415198),(992,13135149190774271000612),(993,1117021365079736440),(994,9335169514963517939832),(995,136905708413159),(996,136904701575369),(997,1139543211641372845),(999,103366241001619),(1009,1135035763589218428),(1010,1144053408404865052),(1011,1085496718316462281),(1013,84626873593023827017891857),(1015,1761446),(1055,8449599696438547857609),(1056,3416373),(1057,3088693),(1059,93091900048575593386975268),(1060,3449141),(1061,1139548160517742805),(1062,2150158270771006118228631549427716),(1063,71334187369106840803901597),(1064,3416405),(1065,137451907023002),(1066,2089182),(1068,17114800360),(1069,3481957),(1070,2924853),(1071,42208120934829159533909086973987299369),(1072,136905708413097),(1073,1026915284316102803),(1074,8892344075504718184593),(1075,136905708183705),(1076,3514709),(1078,1085497268139327537),(1079,1085494519158710445),(1080,1391678813230661688),(1081,1013416030708703366),(1082,93091900251239226087456813),(1084,72846304040972138493558980),(1085,8707732492637753811089),(1086,990910679572750483),(1087,2793781),(1088,2793753),(1090,3547445),(1091,130868433834803172854702105),(1092,139100838273117),(1093,299617156655933672185353617444),(1094,1108007568621101269),(1095,255),(1096,139101174407316),(1097,1139527816666587289),(1098,16980025492),(1099,16980025508),(1100,117110606307475),(1101,16712007896),(1102,16711999717),(1104,140204713017532),(1106,117110606307481),(1107,2040024),(1108,136905708413157),(1109,8892402629997260972201),(1111,36573843380488864300204052),(1112,1697903794266341396),(1113,1139548160047677613),(1114,103366240968851),(1116,1139543212447015100),(1117,1531271707766587412),(1118,103366241099939),(1119,3416421),(1121,136904768561305),(1122,16712081639),(1123,16510361766),(1124,12953444518),(1125,16510099600),(1127,12953444521),(1128,2924885),(1129,36558151411985504997561551335901798436),(1130,140204511707329),(1131,13134626772667739963428),(1132,13909097262296548540436),(1133,135802438254746),(1134,12752224410),(1135,1040450275608510665),(1136,1148555359436677295),(1137,140204713017564),(1138,1040457422434017446),(1139,139100369035428),(1140,139104999809221),(1141,2089119),(1142,9335137996364538290345),(1144,139104999022685),(1145,9335137994716478775460),(1146,139100369035427),(1147,1062977070912282820),(1148,1135012670756855861),(1150,2015425),(1151,1148524020670529670),(1153,1139548158973976733),(1154,1139539909952176268),(1155,139654620749921),(1156,8302025743848334500000),(1157,136902687924377),(1159,139104999932061),(1160,2039998),(1161,2056316),(1164,9408924972660920205502),(1165,1148555359034204350),(1166,7221300422609028972433430093930532),(1167,137451571372205),(1168,1040453574143393993),(1169,1761470),(1170,8707908163813708046537),(1171,103366241132707),(1172,1112518865702125732),(1174,2109620692288900978905250561146916),(1175,126033652947595385855451161),(1176,136905372655817),(1177,9261278953679904940192),(1178,869290396399935622),(1179,1085473624947933318),(1180,139104999932097),(1181,7708197100478522779962659396091940),(1182,135252682285219),(1183,9408924972108949733542),(1184,41875306811272071043486182354094202905),(1186,107598567364772951415431204),(1187,1085496718383685828),(1188,9076811514592278274258),(1189,1144039653234810917),(1190,1581175),(1191,13872496543862593495096),(1192,9335137999664885596368),(1193,1693419987257598008),(1195,12544168821175362166809),(1196,139653412757623),(1197,136905708282009),(1198,84627500849882925092773908),(1199,1121531562515169481),(1200,841870561897736548828257624084),(1202,136905708200089),(1203,267425577257171164430682325012),(1204,12544240881519320178708),(1206,102762421346442267177754644),(1207,93090424327065744601137177),(1208,1121531562716373145),(1209,13134568225872584286281),(1210,309520979533897658953334333460),(1211,139654083846209),(1212,14610298737421724516418),(1213,1085497268072390820),(1215,136905708085401),(1216,8449599695888792043721),(1217,869298093786660998),(1218,1062976521022054601),(1219,11400340056725499576328),(1220,1144019870548434969),(1221,990910679573217413),(1222,732894658104826098746225098777),(1223,1144039653234778149),(1224,16711950551),(1225,9408852908468806017184),(1226,1032535083446701222033088610324),(1227,140200685994144),(1228,93089686457301145810575380),(1229,2015271),(1230,1531291499445788692),(1231,136905372737737),(1233,16980287645),(1234,1892521),(1236,84629271867924987473240072),(1237,139654889152577),(1238,139650862620785),(1239,139653010137209),(1240,139650862620769),(1241,139653010686073),(1242,139654956818476),(1243,148569731631300307184785719304),(1244,16711950537),(1247,139650862653561),(1249,1144052856702607413),(1250,139653681987788),(1251,139653010104385),(1252,1139543211641413805),(1253,227806659927713056307292815380),(1254,2040040),(1255,9408924972660920434886),(1256,16510673065),(1257,17114775790),(1258,1135012669683114037),(1260,881451091072486303441405517865),(1261,108203214751036998446268454),(1263,107598235323386772274618404),(1264,1112518865903722660),(1265,1121522762328105122),(1266,12544222866021097381913),(1268,130875296239773024055009288),(1269,107598382910851810972770345),(1271,12581147888163075162148),(1272,13134568225872584024105),(1273,11400524733451105181721),(1274,1144052847911280685),(1275,2039974),(1276,1139548159443640477),(1277,17114194089),(1278,1085473625686147206),(1279,1139516820207960198),(1282,846776247359012997),(1283,846776247359086725),(1284,1144052855360430133),(1285,1139548160853319900),(1286,1062975421308764229),(1287,17114341542),(1288,9372085530456936251565),(1289,1148555359034204353),(1290,1062976521022021796),(1291,9408708771837367287942),(1292,76775681867052365992607816),(1293,628946385854892995957553365064),(1294,628946386297925659275610218568),(1295,139104060399829),(1297,1040450275608436883),(1298,84627943648315082530856985),(1299,106115020071060),(1300,107599010100150317097525289),(1301,1085473625216491680),(1302,8892199942721302167709),(1303,71335183677956398759051412),(1304,108207937185075513782976582),(1305,2040001),(1306,76776124665504871040262301),(1308,139104396026076),(1309,1117008714118381652),(1311,89765140462371964467937312),(1312,103064062338886435292348441),(1313,765081099126245985893602328601),(1314,1607835650211070020),(1315,16711999657),(1316,15503704227),(1317,693275741144415474181533311001),(1318,96721112518173455911616544),(1319,9335038908376978964628),(1320,990910679707459780),(1321,1085498367650930864),(1322,1121531561441304745),(1323,3726625148993387438105),(1324,16711983273),(1325,16712081577),(1326,16711852185),(1328,140204444491929),(1329,5172611207969905655086658834776198),(1331,107598382910851808959569961),(1332,11363649242107258019859),(1333,982954919004746136508650536964),(1334,7221300421399992323735570958688292),(1335,1148557009375518910),(1336,15503704233),(1337,118210453176454),(1338,240186664894157130813128720413),(1340,113945095673674101466365960),(1341,70730204146705234585125013),(1342,125906699329699),(1344,139653010104433),(1346,1139516819939500166),(1349,12544348967910376710164),(1350,1026937276964839561),(1351,118757994471557),(1352,1148553160010981566),(1353,136903694819497),(1354,16711753897),(1356,13134590743870720876589),(1357,12953551024),(1359,1144017671593205917),(1360,9371905359531323236517),(1361,17114775718),(1362,12147916837),(1364,2015367),(1365,68916741670855888258367620),(1366,93091900251237576618647572),(1367,2454463748535957987331103617556521),(1368,123158188236913),(1371,76774906892133191512203412),(1373,1139548160450330797),(1374,9371792765691073110148),(1375,139103321948317),(1377,139104999809212),(1378,140204712763580),(1379,77077728872547828521238572),(1383,1035945574925262912),(1386,1085497268138287153),(1388,2089079),(1390,1144049559645003895),(1391,9224169269107918872710),(1392,139653413519479),(1393,2039871),(1394,139654083649601)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2039369,get4 s2039369 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2039369 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x20f2034c5ad13b1 0x74c03180a58c5e 0x292031c02f103e 0x207c40280630c02) (w 0x17c4084063805e 0x173c2e68903105e 0x110415d40b98ba2 0x205c40383b91302)) (q (w 0xee422089808193 0x1e94492880d0f12 0x3f619084a10a16 0x287c2298a7b145d) (w 0x282c28d83f70afa 0x20ac40588d50ac6 0xc84064863901fa 0x17442e780d90486))) (q (q (w 0x3f62c288d48193 0x2282081c56f11c5 0x1242b182070516 0xe2c3ec882b0ea6) (w 0x173c31c83f90772 0x17c40341358ba2 0x32409a405f902e 0x173c0e985cd00be)) (q (w 0x204202fc02f0ba2 0x2e402f882f077e 0x17442e781d30b9a 0x203202fc063005e) (w 0x174416c8a6f0c72 0x3260e9834d0173 0x4400980090d31 0x114c31c882b0afa)))) (q (q (q (w 0xfdc31288d308ee 0xb6446a84fb0772 0x32441082871016 0x17442e782430b9a) (w 0xb6453740c983a6 0x32c3af41358eaa 0x29c12185b10fb6 0x67e2bf88d48337)) (q (w 0x66e0e981350336 0x12405381330ec5 0x66c3ec82870ea6 0x90c2d880c90c72) (w 0x3260e989030b9e 0xc7c258853f158d 0x92440c868b10b6 0xb64053817714de))) (q (q (w 0x205c3a788150efa 0x16b42d889030192 0x32601785cf03a6 0x67c0d6c6391069) (w 0x32440e882f040f 0xbc2e781d300be 0xbc317805f80c6 0x4400983068193)) (q (w 0xc9c15dc34304ff 0x67c40642d38656 0x18b440c42db8ba2 0x324174c817033e) (w 0x18c01785cf03a6 0x18e43ff405f80be 0x17c3fc87fd033e 0x18c01785cf03a6))))) (q (q (q (q (w 0x13040b381c480bf 0x7140fb80848193 0x17a0fbc65d010b 0x83a02fc0630c0e) (w 0xf0c30b88b3085e 0xeca031c05f0c02 0x21a442d86410dce 0x2a04346868b106e)) (q (w 0x20a40bb84fb0492 0x16c441e82bf00c6 0x2b40e985af0b5a 0x20aa107c02f00be) (w 0x173c417845f0c72 0x18e43494327815a 0x228430b855d088a 0xc9c10384ad057e))) (q (q (w 0x83c017805f03a6 0x1e1c217813a8653 0x207415f88b30c2e 0x181c02f81d30652) (w 0x2224258413b841e 0x1a2c434885b0766 0x32c194c2490d1a 0x17b416d85211046)) (q (w 0x16b42d882bf0c72 0x2b40e982430b5e 0x4ec107802f00be 0x83c01781d3040e) (w 0xafc2f683288657 0x16c44178821050e 0x173c12185af0b5a 0x5dc1944343815a)))) (q (q (q (w 0x207440a877d057e 0x74c2d785ad0b62 0x4ec017805f015a 0x18e40cf879a8653) (w 0x4ec1a183c30656 0x74c017805f041e 0x14840d6432b8652 0xcac2fd89411022)) (q (w 0x83c09d83430652 0xbc02f85d103a6 0x173c31782e88277 0x4ec4d78607135e) (w 0x92209dc1d3005e 0xa2c4428063131e 0x10d44f289cb0d76 0x16c440f883d0eb6))) (q (q (w 0x4ec02f80ad0b5e 0x18e43c88a1480c7 0xa64442824902ce 0x10d44f289cb0d76) (w 0x1284285867902aa 0x17c05685af0b62 0xc9c256813b005e 0x556017805f00c6)) (q (w 0x1f6c4f288810d91 0x2b42d7845f026a 0x6b40cf8834835b 0x55430383270c72) (w 0x4ec017805f03a6 0x4c36f415580c6 0xd820d6c0110012 0x15bc14588e3085e)))))) (q (q (q (q (q (w 0x161423b81ad1586 0xb642fd88d50c4a 0x55440b8807103a 0x17442e781d30b9a) (w 0x18c017805f015a 0x83e4f9824882ab 0x148431c80cb026a 0x90c2d785b10172)) (q (w 0x17c056802f03a6 0x81c0aa80630276 0x2e6031802f03a6 0x16c4143820f0ea5) (w 0x32e05682430b5e 0x2e403c86390335 0x55406580630786 0xbc2e7805f0276))) (q (q (w 0x186a05cc0630c0e 0x1e1c065c53f057a 0xecc18f84b1085e 0x1a34345886910b6) (w 0x5dc53782491032 0x207440a877d05b2 0x18c0aa80b9102e 0x74c2d785ad0b62)) (q (w 0xbc02f80ad0b9e 0x10e414e89ca80c7 0x18c317874f0173 0xbc02f80ad0276) (w 0x2afa017c5af0b62 0x10bc49c405f857e 0x20ec2fd804b06c2 0x203a025c0ad006a)))) (q (q (q (w 0x12c40040639426 0xd441d883904f6 0x1c4c2ae83248097 0x239419e8a230b1a) (w 0x17341fd81090a16 0x256425085d11026 0x22cc3c941098c02 0x4d6300828b0532)) (q (w 0x197451c821b106d 0xd843c9842f02de 0x1414024813510be 0x17c3ad81090fc2) (w 0x18041b58805015a 0x2564409883d0942 0x17e02585d10b9a 0x2400880130d51))) (q (q (w 0x42650988108023 0x42081c44d0205 0xb6446a8a910b0a 0x17442e785cd1016) (w 0x4240818a13026b 0x12c02f86070ba2 0xee41fa88d28097 0x32c3c9405f8892)) (q (w 0xecc18f84b1085e 0x21e4434885b106e 0x924187868d0d16 0x2b4325833d07f6) (w 0x204c02f8805006e 0x20a42e8817709f6 0x16c441d8959107a 0x12c01a85af0b5a))))) (q (q (q (q (w 0x1b3a084c1d3005e 0x13a43ab828b110e 0x16142d8890308f2 0x17ec0cf883311aa) (w 0x4ee01a85d3105a 0xc7c3c782bd0f89 0x2b4124868b10b6 0x1f0c226813b1002)) (q (w 0x67c54885851066 0x174c41682d911aa 0x17ec01a85b10b9a 0x20943ce85fb00c6) (w 0x12c01a82431072 0x12c442e824680c7 0x1d3429f828b014e 0x16c4481884b0c2e))) (q (q (w 0x1e1209dc5fb0b5a 0x216c18f84b10196 0x1fdc05682490d16 0x5dc27d844d0276) (w 0x202c404813505b6 0x17442e785ad0b62 0x32e2fd8a130bf6 0x1e209ac3f51265)) (q (w 0x1f8c439813505ba 0x15542e386030b0e 0xb64238891b1522 0x32c41788110e3e) (w 0x42403185cf0ba2 0xbc0e985cd0096 0x183432c8a088097 0x1e624689c480c7)))) (q (q (q (w 0x2e62d785b10171 0x1744065c5e11025 0x4260e980351076 0x4ee22384071211) (w 0x111c24b83a10d11 0x19c152811082ab 0x172c1e6836500fa 0x446223814b02aa)) (q (w 0x12840d284cd0191 0x1f74024850304c6 0x174c41685cd0276 0xd9443940c99002) (w 0x91c345864f0192 0x4443ab80a7053a 0x20cc23a87c305a6 0x67c47086250b0a))) (q (q (w 0x128440085b111aa 0xb6454885d3105a 0x32630385cd006a 0x203c51d83f507e5) (w 0x32601a88010192 0x79c00c831900c1 0x1a2c434868312ae 0x5bc423821b0d1a)) (q (w 0x14fc2b9878f0536 0x106c1a2831d0712 0x19c1d08375092e 0x20cc3e1844f00fe) (w 0x16143ab887300fa 0x20b405c88e10afe 0x188c40784750ba6 0x173448d8a910c4a))))))) (q (q (q (q (q (q (w 0x12b406c85af0b62 0x1c7406480ad0786 0xce200cc2d9006a 0x1861f4848f073a) (w 0x42402586070031 0xb6a00cc1d3005e 0x173c48d880b0c5a 0x42400c82d90ba2)) (q (w 0x181c02581d3005e 0x18c49640198212 0x29c1ef875b061e 0x18e2d685b10136) (w 0x28a402480850391 0x19b4327885b0fc2 0x20dc346868b0fce 0x16c403189750492))) (q (q (w 0x25643f987210b5a 0x174440984fb02ee 0x1f82031c0351076 0x9f4336812b12ba) (w 0x92441b868d093a 0x5dc4ac85b112ea 0x20ec2e8881307ea 0x52c24b4067806a)) (q (w 0x29c1ef875b06f2 0xfd44e280670136 0xd441d85d11026 0xee41fa80631292) (w 0x174440982eb0b9a 0x21e2031c0351076 0x25d43258837061e 0xdc05683fb067a)))) (q (q (q (w 0x2564025802f100a 0x6441484fb02ee 0xd441d85d11026 0x18e166806280cf) (w 0x15443f0804903ed 0x193413e866d0c9e 0x92441b868d0d16 0x1d6c053829d12ea)) (q (w 0x18c225843b085e 0x5dc27d881300ce 0x20ec4ac88290ba2 0xd42d887210fe6) (w 0x12c01781d305d6 0x137c3e040638032 0x24dc1cf8a530b4a 0x155430184750f86))) (q (q (w 0x1a2c2bf819f10b6 0x16c44ba82491066 0x1c742e68a910b5a 0x3f2033c5d3105a) (w 0x84408a407f8c06 0x21d412281c90f1e 0x2162d888850cfe 0x28a44198a2d0f1d)) (q (w 0x13f404286cf00d2 0x52c01a85ad0092 0x1f7409d880080d3 0x1fc3e18069015a) (w 0x19c05387570296 0x2a4401a85d3105a 0x161c43940678b9a 0x11c41fa813500c2))))) (q (q (q (q (w 0x15c03040698b8e 0x25d43ee883307f6 0x1a440080ad14ae 0x15542e386030f86) (w 0x19c40784711236 0x90c412879d0e3a 0x64025803501b2 0x18c0e985cd1522)) (q (w 0x12140854057805e 0x216c1b282f30962 0x2034345857f073e 0x16b42d889750492) (w 0x1fc00884fb02ee 0x173454885cf1016 0x6ec53140618ba2 0x24fc1b28715090a))) (q (q (w 0x20342e3857f1232 0x4ec19f862d05b6 0x26c053874d0296 0x202403f801100c2) (w 0x173c2e68a911016 0x1a453d40118ba2 0x264c01e87490296 0xee41fa85550c06)) (q (w 0x90c00884711236 0xf62e68a9101b2 0x20243fb80ad00c1 0x181c48d40618ba2) (w 0x15c01e806100d3 0xbc03180190096 0x74c03182d903a6 0x19c034880e807b)))) (q (q (q (w 0x20943ce82d9006a 0x1fda02bc0350486 0x9403485d10022 0xf416c82eb00ae) (w 0xbc025801900c6 0xa9c561401183a6 0x189423b83930bf6 0x17343bb85fb00fe)) (q (w 0x17443b585cf0ee2 0x1dd43bc81d305b2 0x1dca00cc0350022 0x1dc400c862d09b6) (w 0x74c01a87750b9e 0x172a008c0110ef2 0x11044e240198782 0x5fa01ec453005f))) (q (q (w 0x20ec4ac81b5118e 0x12e00880350b9a 0x202a02bc2d30981 0x6b2030c5cd0a76) (w 0x173c030406388a6 0x217425a40618ba2 0x1a60da88c680cf 0x1fe00881b5141d)) (q (w 0x21640785d31059 0x2142e785d11015 0x1f0c2ba8744810b 0x8b436280f3031a) (w 0x5437f823b050a 0x1d5c3c782e308b6 0x1c74145828f051a 0x2b6402540159072)))))) (q (q (q (q (q (w 0x2c00186988097 0x24141d089c48007 0x3c4216818d0e16 0x8b4032810f01e6) (w 0x244c04486ff0292 0xa343ad87e50f26 0x11fc39187bb051e 0x1eda005c60d0516)) (q (w 0xdcc0304015802a 0x18340058607002a 0x2e0258011006a 0x563db82910029) (w 0x3cc04983a10fc5 0xa14035804d045a 0x275414583b50dfe 0x2b7c36b404d91f2))) (q (q (w 0x161c09e804d0522 0x23e4238862b0b0a 0x184171836513aa 0x2c4e18607002a) (w 0x12c00880350b9a 0x564ac883a8017 0x214025860706e5 0x2e01a800b002a)) (q (w 0x1882026c70d0021 0x10f451c40618bf6 0x1c1a044c58b0f86 0x2242ae88e3085e) (w 0xb9c4b7868d10d2 0x40c030891b1002 0x16c42e685fb08ae 0x5404284710016)))) (q (q (q (w 0x22601a804d0096 0x5404284710755 0x32601a804d0096 0x111c21d84f71065) (w 0xee41f7883f0c6a 0x3f604283c307ea 0x1edc04486351071 0x2a443e14103806a)) (q (w 0x219424982e5073e 0x2e42178757027a 0x20cc2be85830e0e 0x25bc34688690206) (w 0x32407e8801015a 0x16c42e680891072 0x5404284710016 0x1343db871d0096))) (q (q (w 0x11b40424089806a 0xd4026804b002a 0x17341fa888c8193 0x12c00a808508e2) (w 0x1e3a07ec035009a 0x14fc2a885a9045e 0xe8c247842f0c22 0x1f7441983fb0a4e)) (q (w 0x21a437a858f0c6a 0x20044b7868d1092 0x2094064883901fa 0x16ac2d887b70112) (w 0x11c400580110b5e 0xd40268015010a 0x157430940898096 0xd8422f842f0b16))))) (q (q (q (q (w 0x246c3fe82e7015a 0x17342fd845700c2 0x5404284710016 0x2242e7804b006a) (w 0x18c44174061809a 0x2242e787b300c2 0x18ec4154061809a 0xfec238848f0746)) (q (w 0x10bc434858f0fb2 0x2b44b783610d1a 0x18441080fd0ffa 0x5404485cf0f66) (w 0x16c4005804d010a 0x2e02580350b5e 0x2c01a807f1075 0x21cc11b899680c3))) (q (q (w 0x21403fc9fb14e6 0xd441d871d00c2 0x186005804b0022 0x442e6806912b1) (w 0x1fa034c0610016 0x21416c893d0006 0x1842e78069009a 0x1734008804b0016)) (q (w 0x2fc41d4003806a 0xc13782670f6e 0x2e39e8003806a 0x1e4a008c3111259) (w 0x2b0c30a875b146a 0x1804147828d0c2e 0x4201ac28b0f76 0x20143f0826502ee)))) (q (q (q (w 0x16b42d887791052 0x227420b8a5d09be 0x17d4005840515c2 0x1eec01a85cd0be6) (w 0xd631b883c8023 0x4600887bb103e 0x2c20a85cd0be9 0x17fc16940118022)) (q (w 0x11241b58a510bfa 0x13610885a28097 0x2b72008c0111075 0x14a419c40618b9a) (w 0x1014094889b0a2e 0x1862e680610016 0x1734030895b0015 0x2712005c0111076))) (q (q (w 0x2b640054011888a 0x186028807c8017 0x1a655482e504bd 0x1fe2d685b11259) (w 0x1682042c1b909b1 0x1852044c59f0122 0x253400540bf8562 0x3261cc834e8017)) (q (w 0x3f60a6813f00f9 0x40e3ad87950f25 0x10b2084c9ad0015 0x18044bd802d0032) (w 0x6625085630f4a 0xcb2085c9b10015 0x180400c88e9000e 0x1e250804b0f4a)))))))) (q (q (q (q (q (q (q (w 0x207c50e83451356 0x204c2e685070216 0x42441b87bb0ba2 0x42c40f40198016) (w 0x10f400487128097 0x288c3f38531089a 0x204c3f08a1b0a22 0x2ada085c47f0ba2)) (q (w 0x1d6c3f28793040a 0x192c147828d0136 0x2014085831100fe 0x9a42e8881300be) (w 0x20dc025847f0f76 0x20a40bb84fb0212 0x1eec4d5800b0032 0xffc4e340198016))) (q (q (w 0x27443bc801900bf 0xc39e85cd0f76 0x6600585d11026 0x173405a871304c1) (w 0x664a68018816b 0x2d2061c0c30169 0xfb424383d91316 0x174440985cd0772)) (q (w 0x18ec0038836816b 0x201405880b9107a 0x204c2e688e5016a 0x6ec3dd826d0ba2) (w 0x5143ad87230caa 0xc39e80190096 0x30c1ef40078016 0x17341dc83ed090e)))) (q (q (q (w 0x137205ac5d11026 0x1bbc19e85c904b2 0x2d440283110fc2 0x13ec0bb807f061e) (w 0x19f40dd80071052 0x1c8c2e6804b0caa 0xc39e85d11026 0x1e005826d0032)) (q (w 0x12e07e81bb1191 0x12c3dd805f000d 0x1c8c2e888130032 0x198c00580030e7a) (w 0x22ca001cad90b9a 0xac2604007857a 0xc56c89588033 0x2e3d080038016))) (q (q (w 0x12e05d80cd07e1 0x2aaa02fc4a90109 0x10b203fc2570322 0x85c3c98185032e) (w 0x932042c1670392 0x21fc12640b5851e 0x30e28484d28173 0x1eec2f387c715c9)) (q (w 0x207a084c83b103e 0xb44bd410b95ca 0xb63d28563065a 0xb2084c63d0211) (w 0x2bc122411186fe 0x42440f40af82d2 0x3041f841098f76 0xab430082550166))))) (q (q (q (q (w 0xe403041159552 0x18614681e48073 0x1bf209ac4591389 0x2fa09dc84110a2) (w 0x156400840bf8c02 0x185430b8ac3106e 0x4630082b30c7e 0x4ec2dd86d31461)) (q (w 0xa3c21a80b114ea 0x13c419a80110eb6 0x1f8440287791062 0x177420b840f1026) (w 0x26cc084883b080a 0x4413287788023 0x1eec40f87a1006a 0x9840ae81148023))) (q (q (w 0x12ca084c2ad04a6 0x45624d8311148a 0x42209ec63d1075 0x58c01ac0350bba) (w 0x46008881f0f76 0x1e4a084c0c104ad 0x1d420a4c8371532 0x58c3dd81558bba)) (q (w 0x172a008c011103e 0xddc18041698c02 0x3a404388ca82ff 0x3a62f4808781d6) (w 0x636190851b06a9 0x66e24d84e71451 0x28e05782410145 0x2252057c3a706b9)))) (q (q (q (w 0x149c057419f818a 0x6b605980ea815f 0x596252827902c9 0x58a0e9c17b0499) (w 0x49a008c011114e 0x1852093c9530622 0x59c25941638972 0x10bc5228a6683cb)) (q (w 0x79e30a86170a7e 0x94a0fbc589066d 0x61436142078332 0x18e2208062841f) (w 0x1854222855900dd 0x2812037c6171586 0xb1c3e5422d8182 0xc4432d8348846f))) (q (q (w 0x304107423b89ea 0x96600686c2841f 0x1fe12b819300fd 0xcb2131c3bb149d) (w 0x2cc12b4195832a 0x2cc060842c84cb 0x9ee2ac89c484f3 0xc841a983d107b5)) (q (w 0x6041e7842c84fb 0x2652143c8bd116a 0x15d430c42919082 0xbbc34a89988537) (w 0xb1e133821702de 0x44650581110f49 0x1be30082b300dd 0x243a16dc03f03a9)))))) (q (q (q (q (q (w 0x15d43d442dd8c02 0xb9e10b87bc85cb 0xba602485050391 0x27aa019c03301ad) (w 0xf2206bc49b09ce 0x19ac47942f389ca 0xebc29e43198ac6 0x1b444cd89da863b)) (q (w 0x158c33584bc863f 0x113430943258a3a 0xca622882dc864f 0xcae44b82ad02c5) (w 0xcb622685750c35 0x2a4a195c6010655 0xcd418f43378822 0xce64b486b1063f))) (q (q (w 0x26c36381e504ad 0x177424d8339063e 0x10443e441e58622 0x91e12082468673) (w 0x2a8a02fc5e700bd 0x175c2fa43438bc6 0x18e224806286c3 0x63a1b1c5e3072d)) (q (w 0x174c37b418f8a0e 0x81e154820686cb 0xc72029c053015d 0x174c17940af8ba6) (w 0x1be4d1806e85e7 0x4a218ec0031115 0x3455b41298bd2 0xdde2738aae86e7)))) (q (q (q (w 0x1a2163c28d058d 0x173c1bb40698bc6 0x456272811486ef 0x26004801307e1) (w 0x4e08d80970065 0x25e060819d04ad 0x4208dc2c3086d 0x1992005c4150016)) (q (w 0x264457043798946 0x182c169437f918a 0xe2e4c3824c8703 0x28fc3de4393814e) (w 0x17f40314397842e 0xe760bb89988733 0x262c1eb831b0575 0xb1c10a80308577))) (q (q (w 0x37417780d50102 0x16ec25a40318716 0x2d605880b48103 0x19ac192851d0329) (w 0x13ec24140d58ac6 0x8da0cac53f0ece 0x223c3ad421588a2 0x345038abc846f)) (q (w 0xe8644787f2864b 0x20a426f81e51025 0x1f8441889cd1322 0x267c1bf88c51152) (w 0xdfe28789ce83cb 0xe9e4b486bf015d 0x1be208bc1170239 0x99c0b780610d02))))) (q (q (q (q (w 0x45e08b82ca80c3 0x476157865f1389 0x223c3188ae31075 0xb2e0d282f284cf) (w 0x2afa1d5c2c91245 0x1b7418e43b5858a 0x23a42b788f6877f 0x223c1d588128783)) (q (w 0x11433681168757 0x1be436d81fb0d1a 0x1fcc390816f00c2 0xda022c0ad111e) (w 0x18652d89310ac6 0x20da08bca711061 0x10f413d41fb842a 0x18ec40f8837042b))) (q (q (w 0x185430b8ac30c7a 0x99c447883d0c02 0xab4447883b04f7 0xf264478267107a) (w 0x20f43ad82b304f5 0x9ee447883b04ce 0x59c3c989e11295 0x221437c80bf04be)) (q (w 0x10fc1d984df0d76 0x18041648613085e 0x9d41d78267107a 0xeac1e487a104f6) (w 0x45a1d5c88f1076 0x1a2c3bc885b0af2 0x20a40bd86f9008a 0x14fc2b585630f26)))) (q (q (q (w 0x9ec31d88370756 0x20ec13a83c90f42 0x99c447883d0592 0x45e1628a9e808b) (w 0x1161768ae30089 0x2162133c4a51419 0x23c41e5427b8a1e 0xb2627c8311095e)) (q (w 0xbb617786471449 0xc2177c569064d 0x8741764031862a 0x2a2a10ec131008a) (w 0x17740f242ed8152 0xc56214847c83cb 0x296c2f888a9006d 0x7943d085dd0786))) (q (q (w 0x55440f41e5911e 0xc9e447883b03ca 0x1d6c3c982c10649 0x20a40248669072e) (w 0x11449888a90fc2 0x79440f81370bba 0x18405f42c1911e 0x18dc163883d0f26)) (q (w 0x1de416087a1015a 0x4dc02283c3064e 0x223c41d81e5103e 0x229c291841880c3) (w 0x7941e180d9139a 0x186447883b00c2 0xcb42b0843d1389 0x264441d41e58c2e))))))) (q (q (q (q (q (q (w 0x223c0d742c1911e 0x8740b78102864f 0xf0c3f0803708ce 0xde300888f0ef2) (w 0x40e4478061035d 0x20a43f084e11061 0x296419b8a470eb6 0x20ec081883d076a)) (q (w 0xb044098061106e 0x26e43f0432d911e 0x20f41da875b043a 0x20ec19687790206) (w 0x40e4478061106e 0x1f842758a591051 0x20ec52383371062 0x1e840568061106e))) (q (q (w 0x223c16088130206 0xecc47889f0843b 0x1a34345886910b6 0xce44148831073a) (w 0x180401b841112be 0x8743bc8327107a 0xebc08187a1015a 0x20ec2ee82c11026)) (q (w 0xde4478061106e 0x27dc0ae802907e1 0xb143e7825304aa 0xdc31f881e8207) (w 0xde4478061106e 0xd7402f8023060d 0xfec19e8a2310f2 0xda011c5110746)))) (q (q (q (w 0x22fc164405f8c62 0x13e42f786e310a2 0x185410a861680c3 0x20dc156821585de) (w 0x87631e863b103e 0x158c335851b12c1 0x87401b42c19416 0x223c02f883d0c02)) (q (w 0x17c194883c843b 0x223c01b863d103e 0x59c52082c0858b 0x2b41e1831901aa) (w 0xc445d40d585de 0x138c41880231026 0x21a434b86e30bde 0x1a3442488410cda))) (q (q (w 0x23b43c9817b0df2 0x1843f083a30a4e 0x1fcc02280d51052 0x17c41e86010e46) (w 0xc31e881f015a 0x18ec41b821d0f42 0xb143ad8131006e 0xb1c4da4023911e)) (q (w 0x1d6c09880230ef2 0x18ec41b8215058a 0x1e84056863d103e 0x17c41e8601043a) (w 0x8e01b888f008a 0xc442f7892f0dc5 0x6ba018c00309f2 0x20ec138877914b6))))) (q (q (q (q (w 0x20f4447802304ea 0x264440f4037911e 0x20a4275863f1026 0x2694054883114b2) (w 0x1f8401b81170eb6 0x20ec52d8a95106e 0x9c413a89890ef2 0x8e175888f0046)) (q (w 0x20f414a83250f25 0xde44780230516 0x177401b86010205 0xde44787231076) (w 0xed441e40458c62 0xdc4e3888f008a 0x79405f4037911e 0xa4c3c989130516))) (q (q (w 0xdc3ad8297107a 0x2b92022c88f0046 0xa5c489883d0236 0x207c01182930f26) (w 0x223c01b875b008a 0x68c21b810a806f 0xbac4e186010516 0xa343c9828f0eb6)) (q (w 0x223c01180370f42 0xde0be8a6a8047 0x18f431d81fb103d 0x17e2b285a8808b) (w 0x1861c786d908d1 0x3560a780fd0021 0xc22081c51d03b1 0x42e1a98189033a)))) (q (q (q (w 0x1ec43bd81730ec1 0x13e4137831c822f 0x68e27e8a288237 0x15da0d7c8d112d1) (w 0x9320ecc36706e2 0xd843dd41e59086 0x856207836083f7 0x87640280230e79)) (q (w 0x45c1888a451289 0x291c44e87b50f62 0x14aa08bc77b118a 0x9d61a288590656) (w 0x982147c8a90f69 0x4a214ac5dd13c6 0x27dc1b085f7099e 0x17744ad8431080a))) (q (q (w 0x440618ae08253 0x296413a4011867e 0xf0c3d38011113a 0x256c14785930252) (w 0x147c4b840118bba 0xe2a008c5dd0022 0x76c16740c38092 0xdaa094c2af126a)) (q (w 0x22d410742758bca 0x83e154825504a6 0x25cc18883af1489 0x1eb421987b10f66) (w 0x1eac454850f0f4e 0x219c3da8523080a 0x1ebc55885f30bea 0xa3e3dd85dd14c2)))))) (q (q (q (q (q (w 0x1dea160ca610f75 0x83e1478551041e 0x131c04181fd0719 0xcd41d385430aa6) (w 0x2b3c24d82f312e6 0x1eb41d781170f66 0x21641b084df080a 0xc4438187a30f76)) (q (w 0x83c3dc88f50ef6 0x1adc368864910b6 0x1ebc4b684350d62 0x3043a186c30582) (w 0x1ec404d80bd0166 0xebc5528114822f 0x25943d6420f8866 0x9ec3da420f841e))) (q (q (w 0x83c3d9828f0a8e 0x1eec2eb88950f72 0x45c16087a70f5e 0x7ea08bc7b10f4e) (w 0x1ed208bc117082e 0x45c4e685191562 0x443dc41fb8582 0x1eea008c11703f6)) (q (w 0x4600887ab042a 0x30a08bc6090701 0x27bc4b440c382de 0x2ae055831283f7) (w 0xb92107c51b1171 0xc6c13f42158ac2 0x2ec03f427b8646 0x9fe2fd861680ff)))) (q (q (q (w 0x68e0d185510cdd 0x16a147c5231185 0x534168405b951e 0x91a0a6c2ff05ee) (w 0x1bc449d409f813e 0x4cc1c94247917e 0xf8c06981f68583 0x223c41841f787ca)) (q (w 0xabc094810e858b 0xbe416b836e855f 0x2640af42c785fe 0x13fc12a818b0322) (w 0x8a417b40998542 0x176c20085f482bf 0x6460d789448317 0x27320d7c4fb0bdd))) (q (q (w 0x4040f842298a32 0x7c649a812903b6 0x9bc27c86dd0235 0x24d4168815e8237) (w 0x51e15289fd028e 0x3b207fc0ff0251 0xa9c264415f8806 0xb3e46780fc8593)) (q (w 0x2aea172c42710a5 0xb3414142ef857a 0x177420685f4860f 0xa7421c813a8613) (w 0x83610685908277 0xee01d83430e45 0x14b2189c5570b3d 0x143c1624319898a))))) (q (q (q (q (w 0xc7628382c48637 0xd02192c4c50b21 0x12841624327898a 0xcae25382c48653) (w 0xb12196c4d10589 0x135c162433789b2 0xd0626e82c48673 0xb120dec4c50379)) (q (w 0x142c16243438a22 0xd9e28a82c486c3 0xb121b5c5e70589 0x144c162436f8a1a) (w 0xe362ec82c48703 0xb121c7c5e50589 0x12a416241b5836a 0xe5e2bd82c48727))) (q (q (w 0xb121cec5810589 0x6e4162433d867a 0x6ce0d982c48373 0xb120ddc1bb0589) (w 0xd4c16243a791be 0x60e0c182c486a7 0xb121d5c6850589 0x16d416243b5930a)) (q (w 0xf3626a82c48793 0xb121e7c7e70589 0x23dc16243d19492 0xf7643782c487b3) (w 0xb121f1c9a50589 0x248416241d783ae 0x56262801487db 0xb120c7c18f0589)))) (q (q (q (w 0xd341624205840a 0xb601682c4869b 0xb12088c1110589 0x894162427d84fa) (w 0xdfe1bf82c4844b 0xb121f5c3eb0589 0x42c16243c18782 0xa5626282948217)) (q (w 0x83213ac2750589 0x16f435a420d898a 0x267430842c58b6e 0x212443486f507df) (w 0xa74162824b0d1a 0x10b2125c4390162 0xec185830d06c6 0xfa61fb83e886c7))) (q (q (w 0x1f21cac2990729 0xec168407d8076 0xfc601d893685a3 0x1c121f9c03b11fd) (w 0xec18543f98076 0xdb601d836c8617 0x1b2a186c03b0619 0xec07b44018076)) (q (w 0x100e01d89fe81ef 0x89a206c03b13f9 0xec1e442278076 0x103e01d8a168793) (w 0x24d220cc03b1305 0xec0eb441b8076 0x107601d8a7283af 0x802218c03b09e5))))))))) (q (q (q (q (q (q (q (q (w 0xec02542018076 0x3f601d80fc8097 0x2213ec03b04f9 0xec0a640098076) (w 0x9ee01d827a829b 0x352094c03b0251 0xec15740d58076 0x26601d8098855f)) (q (w 0x51a0f8c03b03e1 0xec04641478076 0x3fe01d80fe811b 0x2a12167c03b059d) (w 0xec16344338076 0xb1e44788368077 0x207a21fc0d301bd 0xa640e94441911e))) (q (q (w 0x110e16882fc83a7 0x103417b82d501f9 0x2a6c0ff843088a7 0xb3414188530076) (w 0xa120ffc601054e 0xdac130428385a2 0x1b8c1c18290850b 0x274a148c6eb110a)) (q (w 0xe6430a43838bc6 0xe6615e856b1392 0x231a218c36b0b95 0xaea22ac1b506d6) (w 0xfdc1d3406380c6 0xe9e45885ee8577 0x4fe229813f07e1 0x2244014832f0341)))) (q (q (q (w 0x9f20d0c2b904a6 0xaba085c10b0176 0xfe420081eb01de 0x536150814c83d7) (w 0x214414f843907dd 0x157c0f9432f8de2 0x48446e41f383be 0x236151808c87df)) (q (w 0xc1a0f4c1e907f1 0xba1fcc1df0c12 0x2fc56186170ac2 0x10462088440805f) (w 0xcde1c7833d066d 0x171c2fe85ff00c5 0x114e1cb895080c7 0x1102203c4070881))) (q (q (w 0x1024220414b8296 0xff61fe84408813 0x110220ac4150881 0x102c22044498892) (w 0x114622884408817 0x11020a2c1450881 0x1134220444b8896 0x113e2278440889b)) (q (w 0x1102223c4470881 0x11bc220439f873e 0x1166239844088af 0x11021d1c3a30881) (w 0xea422043a5874a 0x117e24484408753 0x1102209c4130881 0xffc22043fb87f6))))) (q (q (q (q (w 0xfd61fa844087ff 0x11020a8c1510881 0x10ec22044678916 0x10f621e84408877) (w 0x1102234c46b0881 0x50422041438286 0x54e0a984408283 0x11020a7c14f0881)) (q (w 0x123c220446b892e 0x11be248844088db 0x1102238c4930881 0x11fc1a84441892a) (w 0x117623f845c86a3 0x18a03bc07701a9 0x48c1f74063880e 0x48e1358a4a81ab))) (q (q (w 0x169a18fc5d3063d 0xfbe03e83f1073a 0x18c239c4490c2d 0x11d61d185a880c7) (w 0x11b223bc44d0c35 0x22a047c46f011e 0xd540c9819d018a 0xc841a9827d06b6)) (q (w 0x229a045c4070216 0xd84045410b8812 0x64e13b895c8117 0xcf41e7827b06a9) (w 0x9f61d1840708d2 0xd4e19e83fb06a9 0xcbc1e5853f04cd 0x1dea133c43910a2)))) (q (q (q (w 0x1b521adc7290046 0x2dc0638023001a 0xd6c12c80bd06b6 0x2de05b80c7017a) (w 0xe52063c13f0819 0x9ac10d816f1486 0x96615c8252827f 0x17ba0dec15d0379)) (q (w 0x15321adc0ad11b2 0xe844bc446f8742 0x1ce1d0807288f3 0xc1209cc3a10271) (w 0xe8401943058742 0x4e1d080128067 0x150223dc3a11099 0x10542fa43a18742))) (q (q (w 0x59c05c83ca88ff 0x2e625e84bf061e 0x11e2241c64508dd 0x271223cc3170d3a) (w 0x111c492843b0aae 0xc4e1cb8312890b 0xd4243c5dd08fd 0x4fe053813e806b)) (q (w 0xca4217828b0171 0x20a42b18a0b041e 0x180426f84ef09f6 0x158c4f58828841f) (w 0xa442dd88bf0a7e 0x9dc2f7835b0dc6 0xa46056816f0006 0xa44282820f0fc1)))))) (q (q (q (q (q (w 0x204a107c277015a 0x2a43f088af07da 0x111421e875b0cd2 0x13ec1bb84230842) (w 0x158c2ac8829138a 0x1854561842f0a7e 0x83c3d082b906b2 0x8c3dd860104ee)) (q (w 0x1e4c15e8436841f 0x8c30087bb041e 0x2fc3c9420f906e 0x29c13b8395032a) (w 0xc842b183d8817f 0x137c27784fb1052 0x1b8c37685ef0fc2 0x9dc41b80bf1082))) (q (q (w 0x2fe001820f100a 0x20dc05f806f0eb5 0xae43d0406f841e 0x18042b1806f0c2a) (w 0x107205fc7bb106e 0x20a42ab831d0112 0x1a1c0d183971026 0x1bb42d685cf0ba2)) (q (w 0x13bc00a85ee8113 0x174440941958bd6 0x13ec34385ef079e 0x1f840ca808b1052) (w 0x9f2044c2770112 0xe3c19e83e90686 0x10ec4e2408b8772 0x7744a381a3888e)))) (q (q (q (w 0x10ec41f41dd8642 0xde402b427d8776 0x108c212843080af 0x50c1f742918652) (w 0xeb44e2435b82a6 0x11042358421071f 0xa441c743ad8746 0xca41c742918652)) (q (w 0x10c21c7c3610626 0x11c41c784290856 0xe8c189835b0522 0xca440280230f76) (w 0xa4613b819506c2 0x1aec29f886d13d1 0x10e405483c70d6a 0x103414582b70eb6))) (q (q (w 0xd8601187bb06b6 0x107212ec1bb04b9 0x204c1b0838f8752 0x16bc00185d10f42) (w 0x141437685cd0b56 0x1eec14887e10092 0x1a1c18e88050046 0xa463178277032a)) (q (w 0x11ac1ae86291519 0xfec19e835b06a6 0x103219ec3a30686 0x28aa1b0c2b70296) (w 0x194c3c9895d0256 0xf1432586bb02e6 0xd843ad84390152 0x204c19e87e10622))))) (q (q (q (q (w 0xc2e8862f0f42 0x20a427d85ef0b5e 0x201401187bb0522 0xa463438277032a) (w 0x9762e682d104b9 0x1f8419ec3a306b5 0x6542f786ed09be 0x54c0a1807d04ba)) (q (w 0x1214235425d832a 0x20a420383a30652 0x1bb426f84fb0fc2 0x27121e2c1950bde) (w 0x11a421784470112 0xfd42d5844108d6 0x103414585d11026 0xc3d08a2b0f26))) (q (q (w 0x18c43dd825d078a 0xe3c13b86870522 0x9741e285d11026 0x1a1c13b86310f76) (w 0x1c4a044c62f0522 0x1fbc0748a8f0166 0xca418983ac84bb 0x1072148c3a30686)) (q (w 0x1460a880ed00a2 0x9721c7c14f1195 0x17443d0881307fe 0xa843d0425d8006) (w 0x17bc343826d018e 0x18c43dd815104ba 0x1cf441484fb075b 0x16a1e2c62f0112)))) (q (q (q (w 0xeb439e405b80ea 0x9721d6c62f0112 0xa4212ec5cd071e 0xa4620987bb02a2) (w 0x141441b87e10c62 0xf141d684ef0a02 0xe3e044873d0c5e 0xcfa088c6010221)) (q (w 0xb421d6c41107fa 0xa8c20c82f702a6 0xf3e2938474878b 0xbee152814b05f5) (w 0x97a1f4c3a90881 0x20141c1861f0c3a 0x50c0a9807c8707 0xe0e1c1885487db))) (q (q (w 0x106417b80d50801 0x20121f7c2cd0552 0x126421843838706 0x228220ec4b10af2) (w 0xfcc17b44238586 0xfce0a181530802 0x109616881530075 0x10a629484110bf1)) (q (w 0x1102215c6710f55 0xfc2218c14308b2 0xa842068a9b01aa 0x289c53e86aa81ab) (w 0x10ac40242b7856e 0x27141d18452881b 0xf04224843d005a 0xb63008a39063a))))))) (q (q (q (q (q (q (w 0x201418ec4490c25 0x13ec01688288783 0x1b8c2f7442b89de 0x22229c42b0006) (w 0x21f41dd85690ab2 0x26224869b0c26 0x1e4c29f828d077d 0x1f9415980450c36)) (q (w 0x20f431e82690eb6 0x102c00440458c62 0x22fc02280b5100a 0x20a40bb84531082) (w 0x1804134802d06d6 0x10ac2c9806f0e7a 0x2631e8631107a 0x11429f80b50781))) (q (q (w 0x20f4300863d0af2 0x221437188bf0c62 0xc13485ef0dd6 0x1f9405a8804805b) (w 0xb44148a390892 0x17bc37588850012 0x20f4215800304d2 0x1a3a004c63d0c62)) (q (w 0x1f9414588050162 0x28e4459842f0892 0x5dc0b788290f26 0x9a400185ef0012) (w 0x18c441e842b0c02 0xcb40b440098c7a 0x1f425a80530932 0x169c345839d10b6)))) (q (q (q (w 0x26c1878227049a 0x11b413183d708ae 0x13e43f083a3080e 0xeec1df84df09c6) (w 0x15643c989c502f6 0xa2c29f85690ad6 0x180422486170c26 0xe74271864a805b)) (q (w 0x1f43ad85a70162 0x50403b8145044e 0xac07340458006 0x114235844d0662) (w 0xd7c3c9830f02f6 0xe8c293805511da 0xf2a015c805095a 0x11621787e50162))) (q (q (w 0x14e0bd828d14d9 0x1e4c2b582b10c35 0x214445f804500a6 0x17bc37586e3110a) (w 0x201400184f90622 0x20f40048779005a 0x116134863d0c62 0x1143f084130055)) (q (w 0xb440280230e7a 0x18c441e863d04d2 0x2e2015c0090ef2 0x201405889c50946) (w 0x11243f2843d0516 0x147430a842f089a 0xac4148a390ac6 0x20f430080090ef2))))) (q (q (q (q (w 0x26134863d0c62 0x7600e801b0499 0x17d44308ae50829 0xa843dd402b8bba) (w 0xf32015c2870056 0xa1a016c381036a 0x20ec318883d055a 0xae414340458056)) (q (w 0x1a1c11c814c80a7 0x1143dd8053107a 0x232a015c02b1076 0x182022c15f00ee) (w 0x47c0fe852f0b2a 0x131c4b980830692 0x1984057846306ca 0x1ba435e86d1117e))) (q (q (w 0x126c18886e10dc6 0x55c2f94053866a 0xab4550889680c3 0x1de225875a80df) (w 0xc1c12d81b10131 0x20e16682a110a6 0x1eec04185bf11f9 0x20ea04cc6310107)) (q (w 0x2ec1b1809902c2 0x8c4028257019a 0x2d6041802b0e7a 0x102205cc6311075) (w 0x177452a807f02aa 0x201405a8181077a 0x20ec015873d0046 0x20f203fc0830132)))) (q (q (q (w 0x8c402807f00de 0xae015873d0106 0x54a004c00912ed 0x68c235406f8c5e) (w 0x1a3c2f7407f880e 0x29c14e80030872 0x26615387ba8107 0xb7405ac4450269)) (q (w 0x1804159861481cf 0x17d2073c0e70ab2 0x4d63dd821d0016 0x22d411689270859) (w 0xbe300802e828b 0x158456182e51389 0x180430b814d8c2a 0x17740304157907a))) (q (q (w 0x26c12a87a080c3 0x1b3443487170766 0x204c41483af01ae 0x17cc0c5851f06ce) (w 0x55c3c98309100a 0x185430b853f085e 0x18041a280610bba 0x18641e82a7107a)) (q (w 0x77c21682351389 0x213c0fa81ef00d6 0x7c417a406b801a 0x35e16682a303d2) (w 0x8cc41b8633089d 0xa8c43d82d100d6 0x35c43d82d1023a 0x1e2035c0b5107a)))))) (q (q (q (q (q (w 0x20f2035c06b070a 0x15d441b80798c66 0x3cc0ed89c50402 0x4840f8841b0202) (w 0xa8c1b981290296 0x1f206bc06b03d6 0x7d40ed837d0126 0x10b401481ed003e)) (q (w 0x1b408780f101de 0x194141400d801a 0x271430580f3055e 0x7ac06b80ff001a) (w 0xa8c1fc82a300d6 0x19603087e0801b 0xe1c140842708c1 0x1004168807d03b6))) (q (q (w 0xa8c1a8814302a6 0x1ae00683c30de6 0x1ac30682a302ad 0xa8c300814c80d7) (w 0x130c118802681af 0x157c25181f303de 0x20da013c1df0546 0x28cc48340f18c66)) (q (w 0x68c06b883d01e7 0x201415182cd08b6 0x1bc17a406b80d6 0x2714200829b107a) (w 0x20ec07b80f500fa 0x16fc2ee88db123e 0xa8c166845b11fa 0x16007800500d6)))) (q (q (q (w 0x2712007c7e50c2d 0xfac19f406b88d2 0x1f41ce81b30672 0x54c1ad81430746) (w 0x343ad406f86de 0x35e306829d1412 0x3d60bd85510235 0x11b41dd83b90249)) (q (w 0x1024224870108d6 0xae4054800e81ff 0x295c3dd81910f42 0xff439e821d1026) (w 0x5cc40288a7082a 0xc54047400f8c02 0xdf41dc839100ea 0x112407f86130e02))) (q (q (w 0x12b4300800f0812 0x3e41e8837068a 0x1d61d783350475 0xdf43c983bb1421) (w 0x3fc00787010c26 0x18042248345095a 0x1674309400f907a 0x12b407f800f1136)) (q (w 0x20f43008449068a 0x109417b400f8812 0x54417e408f8472 0x86409c80e081ff) (w 0x40617480490426 0x101c087c3a308d5 0x53c1d284408237 0x4861de830a823b))))) (q (q (q (q (w 0x744167804f0885 0x4a631c883a824b 0x643534139906e 0x1a416c86908033) (w 0x1d6a094c12900d3 0x1d441e84350866 0x1f84414839b0c66 0x219c52c890b100a)) (q (w 0x1a422a81290bba 0x494178825a80eb 0x20da01dc2cf0076 0x1d416682fd0472) (w 0x3b203ac2cf00d2 0x110a02ac0550826 0xec167804f039a 0x662e08018809f))) (q (q (w 0x20a440282f30fc1 0xbf412f81cf0032 0x102c166809b034a 0x394076807500aa) (w 0xb3c22a80690076 0x1a40654019809e 0x13944ef40198032 0xfa4168403b8936)) (q (w 0xbf2027c15101fe 0x640d880fd0396 0x1e8200cc107059a 0xea423540558292) (w 0x1a623e842105a2 0x6d203ac88f0011 0x53c07640cb864e 0x496447883a820f)))) (q (q (q (w 0x1e8203ac0750f41 0x158c18c4129911e 0x3b426089290826 0x71c0b9803f1052) (w 0x239c3c982170386 0x10e421a883d0282 0xe9c457875b061e 0x95c33f809b017a)) (q (w 0x13bc0ca81bd0dd6 0x17042e6836b075e 0x96c12f8813034a 0x17ac03d82e11246) (w 0x3b6475877904e6 0x96c12f81bd06d5 0x2014062825705c2 0x1ee475807b01da))) (q (q (w 0x23ac03d80351075 0x984165820480f7 0x42412b842d0136 0x53c07240c584ca) (w 0x6ec0e2807d007e 0x19fc1b58261034a 0x4f412e86ed0dd6 0x9cc325809b024e)) (q (w 0x20ec188816709f6 0x14fc30c883c81cb 0x22bc1bb842f0872 0x9843c988130b7e) (w 0x5740c282050fde 0x2f413c824f0eb6 0x218a076c4fb0136 0x1bac33f80850552)))))))) (q (q (q (q (q (q (q (w 0xdac01f8255032a 0x9cc076808701d6 0xd441d84fb095a 0x18f420940858ef2) (w 0x3943f0808501d7 0xd441d877900f6 0x39607587e0810b 0x204c029836b0189)) (q (w 0x4f412e83ff0bde 0x13ec139872101ca 0x26c12b40539076 0x20f2062c8511176) (w 0x1d6c072c8970872 0x3a404d80bd0796 0x1b8c42880c51026 0x31613983110dda))) (q (q (w 0x1fbc02282090071 0x41a022c5e91246 0x95a01cc07d0072 0xb7c12d81b704f2) (w 0x97406287e10072 0xd404280531076 0x20ec31e807b0ef2 0xd409e4039806a)) (q (w 0x1f61ff80e880a7 0xdac2778a790329 0x2160d68087007e 0x11c231811f0905) (w 0x2bc0d481a70086 0x19fc14281c9066a 0x1b8437581a50d7a 0x1f8428286ed0c4e)))) (q (q (q (w 0x1f440980850826 0x9e42168217012a 0x59c0cc81890f26 0x25c13987cd0e42) (w 0x394457404384ba 0x95c04d827309de 0x6e40b283d0808f 0x99c3c9407d84a6)) (q (w 0x225c10386e3107a 0x204c02287e10dda 0x2f43ad807d008e 0x99412b842d0136) (w 0x25c029825d0086 0x9cc03d80391052 0xe63bc80351076 0xe4402819f1355))) (q (q (w 0xd0201cc0351076 0x14cc1064043867e 0xbf2022c5a70b52 0x223c3c9404787da) (w 0x1ee20485f480a7 0x180415c816304b1 0xe4c1a1833680fb 0x740bf40858372)) (q (w 0x29b448e823f0482 0x7f40d5401d848a 0x19dc18184c70996 0x2942043c6430d42) (w 0x112c08d409587ea 0x1efc23540978296 0xb5c1688091023a 0x14417c82ff05b2))))) (q (q (q (q (w 0x235a028c1510826 0x27e2048c4e30b36 0x5c07140bd88a2 0x9f200bc3170036) (w 0xcf408d401b880e 0x17f402c40c58892 0x3964d1840c80b3 0x6e41b583ab0085)) (q (w 0xab423940438726 0x15602a882881d3 0xd4a075c2bd00a5 0x14a076c3a30686) (w 0x8cc02941078546 0x47620180528213 0x1cda08fc3930619 0x8cc33a41278046))) (q (q (w 0x50e22486188283 0x14a0a4c56700a5 0x223c39e414d91ea 0x54e0cc8052829f) (w 0x55e1d1834306b5 0x11720aec2c300a5 0x87a0afc3591586 0x9e4128407380e6)) (q (w 0x5962b1831c82c3 0x5a61d1851b0b51 0x8520bfca2b00a5 0xb0c2118617087a) (w 0x183406b89c28303 0x6160ed805281af 0xfb2003c601000d 0xaa4029418b8376)))) (q (q (q (w 0x67e15a80528333 0x14a0d3c22f00a5 0x15ac0294197832e 0x6b62b680528357) (w 0x14a0d8c55b00a5 0x1b402941b383de 0x6d6115805280db 0x14a038c1e300e1)) (q (w 0x116c02941b78442 0x6ee0f181e08373 0x14a0dec6f300a5 0x106402941c3881e) (w 0x63e0c78052838b 0x218a0e5c43700a5 0xf7402941cd83c6 0x7461778052839f))) (q (q (w 0x14a0edc92700a5 0x78c0d041df8732 0x23604680528343 0x14a0f0c3ef00a5) (w 0x14029402f805e 0x5160a28052800b 0x14a013c02700a5 0x3402941e9878a)) (q (w 0x7ae1f98052801b 0x76202ac1e300a9 0x50402941d983c6 0x6060c080528283) (w 0x872003c00700a5 0x177403d85f5082a 0xa540c5826080a7 0x1eec0cf81db038a)))))) (q (q (q (q (q (w 0x62e029802b0bba 0x7420e2c31103f5 0x14c3dd41d18bfa 0x67c0f581c283c7) (w 0x49c3d841c38316 0xdfc2a382c6824f 0x12642d9849b0d6a 0xa5c1d781c50872)) (q (w 0x1cac39a872f0e4a 0x53c0118180838b 0x1ec1c181c30c02 0x62c2eb85f5082a) (w 0x606011837a829f 0x1f3c12a809b0389 0x53c0c086d50e76 0x59c0a98197024e))) (q (q (w 0xeb420a84df04a6 0x76c1c183fd0822 0x175c03d85f50be6 0x382093c1c30316) (w 0x66409340e187ce 0x22640cb8362824f 0x53e0cc825303b6 0x1eea0c0c19904a9)) (q (w 0x18fc093418b9466 0x9fc1b6845c8333 0x49c0ae814d158a 0x60405980c1029e) (w 0x1ac2059c15d028a 0x1f7c413896d063e 0x26c09387591022 0x17740a783830302)))) (q (q (q (w 0xb1c18d88a90c6e 0x17d420b80b30be6 0x2ce2ee81270446 0x2cc09386370e75) (w 0x8c0c080b70332 0x72a060c14f0706 0x1ce4060815d0c02 0x2dc01181990166)) (q (w 0xdec0a783830302 0x18cc16340b383c2 0x3061e180e4816f 0xbf2093c51d06f1) (w 0x120408a4045808a 0xebc05784150692 0x1af418883350696 0xec36686610d8e))) (q (q (w 0xea057c1730077 0xa340e5403b82ee 0x2bc41441158516 0x223c409888f0166) (w 0x17cc1c184df0fc2 0x17d44338417080a 0xec41440af911e 0x88c409403b89e2)) (q (w 0x2974402414f911e 0xec3f04181911e 0x223c147814f0302 0xec05781288077) (w 0x5543bc403b8bba 0xec4478a3306f6 0xd400585f68077 0xc6c1c68a3306f6))))) (q (q (q (q (w 0x2e243888f0076 0xfc407f8069009d 0x2a01dc15100b6 0x454160400b8452) (w 0x2c39e827102ee 0x13e44780e70eb6 0x244410b82931499 0x1d6c02781290166)) (q (w 0x3c30080e7026e 0x1cf40248271107a 0x5d43f082291052 0x223c2ee800b043a) (w 0x16e4478052801f 0x223c2ee88610ef1 0x4a417380b280d3 0x180434b804f0cf6))) (q (q (w 0x12431b883d001e 0x20a402d806904e2 0x1cf40ba87e10452 0x2c447821d0bba) (w 0x2c47e837a8017 0x204556400b8bba 0x1aec35b888510b6 0x2ab2007c17b0aa2)) (q (w 0x163c2de85b900ce 0xc44056817b001e 0x39c41e400f8aa2 0x9bc0e981e8809f) (w 0x15941da405b9052 0x7744a389c5064e 0x146c190818d0036 0x1b200dc4070746)))) (q (q (q (w 0x7c067838b02f6 0xf7c1c483bd0136 0x3640d189c507ae 0x167a00fc03f0486) (w 0x20ec137801f072e 0xd7c00d88290016 0xf7a00fc4070746 0x19e04d80a700ee)) (q (w 0x5ec0d681b11389 0xfc00f80670716 0x2c41d826f06be 0x6c41484070746) (w 0x189c29a804c803f 0x6942e584fb02ee 0xb41e681210ef2 0x20ec001836b0086))) (q (q (w 0x9ec1cb832b0016 0x20ec137801f0646 0x6c41483a30016 0x6c40d383ce803f) (w 0x2440bb817b0ef2 0xc9c1aa830f04f6 0x2c41d826f0006 0x6c41484070746)) (q (w 0x1b0419d401f803e 0x199c01b80e10d7a 0x38c1c585bd0482 0x19c199803f136e) (w 0x1f34390835506be 0x1fa016c4070006 0x17bc3dd84e302ae 0xe8c005883b0c62))))))) (q (q (w 0x75201bc01b1052 0x1de40d3835d0196 0x59c0bb817b007e 0x20ec137824d01c6) (w 0x10e32988850016 0x29c3ad8097137d 0xc01b86eb0086 0xe8c005883b04de)) (w 0xdc400d8829080e 0x37803e 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,15089733908562725355524),(1,974901),(2,139650929942572),(3,139103590424620),(4,139646097432629),(5,2040049),(6,139650930024492),(7,37782658488106155097038873),(8,1121501872479477824),(9,387334858533429264),(10,139654620700775),(11,6572193983395387471616379527102489),(12,12953395353),(13,9372031482863025725536),(14,484613267882874779290760421761296852353030),(15,2832522710967134896612690822171464229477154841),(16,8560190076241323565208),(17,5704785945),(18,8154023897059201384501),(19,8671001145072036315180),(21,17047134377),(22,1557189091988791892152199908569494275596497411516888514585),(23,1144053407868747820),(24,299612018020282584204778577945),(25,3173047162755119988752),(26,1144051206697721921),(27,2832522710967053764494766555555064799297798169),(28,1144013822429962305),(29,5152328791716350207454665948471392),(30,1144053409278304469),(32,84626873593025476553809925),(34,628946386297831066094940717159),(35,869299193499730016),(37,9224480039473245339797),(39,139654151250044),(40,905329640591269984),(41,139654687621185),(42,107603769972680707975995437),(43,72846340952480183121256612),(44,139103993372860),(45,419270083660329645750787833160411323244564),(46,900812294652502148),(47,8892375604549595537584),(48,9372067496265539092505),(49,1139527817203515488),(50,9372067491862861643801),(53,9371999954367233491040),(55,72846230109854814371102816),(56,918820095353978925),(57,277317913421027124641863434246),(58,139650057314369),(59,1144035815681949724),(60,139654889087073),(61,136905708183648),(62,1139538814198882485),(65,309521583664694015347111731225),(66,1085485721186492518),(67,32702415020820246539018018939753082423493110317060),(68,13873095526462532165657),(69,8892299034559366611040),(70,12953296940),(71,1085473625686220896),(72,36574359938870219509268516),(74,990910129817288800),(76,139654956818496),(79,11363464596172608577555),(80,1531274456545304595),(81,8052879203663402837717342092500998),(82,139654889152609),(85,12544200348022356516869),(89,16711589932),(90,1144053409278304413),(91,16107151457),(92,139654620749889),(94,1139548156826198112),(95,628950012964217587834888200217),(96,139102516387904),(97,1480764470798203218742284264874004),(98,626470506219282827942466207840),(99,132504104698009),(100,12102005421855090442248),(106,16174817461),(107,139646365835317),(114,139098757693504),(115,139654957244573),(116,1139548158973878368),(117,139101174472748),(118,8892299027961961300064),(120,139654083879009),(121,139650929762401),(122,309521583553959509908349362201),(123,120407396147332),(126,106114550341785),(128,1814684252313616833996205450036420000768057991640366891014),(129,8892362064611037708424),(130,139654890193136),(131,12953559084),(132,132504104607788),(133,16711852128),(135,8892321554206771380320),(136,9335137994715539505254),(139,138004078960837),(141,8892321552557503938656),(142,139101174235180),(143,124804368728166),(144,117112149655684),(145,84628386370166254490329113),(146,2031736),(147,1085496718181867684),(154,9372067521005826343092),(156,139654621692001),(157,126035128763680277060100116),(158,139654620520513),(159,34154847867463557793947673),(160,1085473625820364844),(161,9335178530960543547488),(162,1144017671593074732),(163,16174817437),(164,132507057823788),(165,106113677893728),(166,139100368953388),(168,106113677860960),(169,125906229436460),(171,8892235973166782791776),(173,89464347826477860678557704),(174,139100905971756),(175,5132068665637794765178741332344929),(176,9371792765691207368857),(177,9335178529312349847717),(178,9335178533710396563552),(180,8892393618947635019872),(181,13134568226422339739683),(184,732891937394506636878170759173),(188,126034354072502717410082821),(191,1085473625216385068),(193,1062975417483550822),(194,11745452076),(195,139654084427901),(197,17047691328),(199,1085493415619903532),(200,279804977465557526442846486548),(201,84629271813875194875027476),(202,13873095524262301073449),(203,99516876365868),(205,13134644787066249257001),(207,106115557138476),(208,76473634915636390460194861),(209,1144042963045359712),(213,139104396091436),(215,13872496543862459138089),(217,8707709976289287110700),(218,106114751733804),(219,106114751782956),(220,129205368487980),(221,131403116462125),(222,12953321516),(229,1139548160852983852),(230,1026913085091373101),(231,1085493416425209900),(232,139103993077804),(235,1085478024068276326),(236,1080994217999425581),(239,9335137985918170562604),(241,139654688407648),(242,13909115278344526790676),(243,42041906434595767967427002756996964393),(244,106114684026924),(251,3813588059175486948344135645567639285800157188),(252,108203214755541699262816303),(255,16980123817),(257,8560320698775009304709),(262,1144045712696664167),(263,76776124143027382894534681),(270,139652205051969),(273,16711868569),(274,125907370319974),(283,1277980),(291,1032479775680835256241600561188),(293,4612172453919945162781),(300,139101174407332),(314,1126024166086713446),(316,1144013822027309205),(328,628946386187119054460092678208),(341,12147990681),(347,1031430429687914580),(349,968391031967522918),(354,37782916774054981961932820),(355,1966192),(356,16980345025),(360,12953575568),(361,1053968221517553861),(365,8560081976655523119113),(371,732891031327407791653662302216),(372,732897075956465328004574511129),(374,12544348967910376710169),(381,869299193499590752),(384,207996898847158477818741964804),(386,32039744327097051387052036),(393,8892389116999154401382),(402,1144045712696524903),(404,15369789542),(407,126035128867279010871353364),(415,14362935495),(422,118211795820646),(428,1139548159443738805),(432,1085473625216360544),(435,136904835670118),(436,76472380379406792505098386),(437,2023526),(443,36573991003988744512839721),(449,1736788),(455,1693493106257633321),(458,93089354384378223936118804),(459,132507192090726),(463,132505178579040),(464,14610330273066020192322),(465,132505178546272),(468,132505178087520),(472,1531277205727518740),(475,13134563722822712401961),(479,299614134341569285396363649060),(484,12953190502),(487,8892393603552794452064),(492,1062977070777794662),(497,1384550),(502,106114550341728),(504,132504104607902),(506,119311441764448),(509,119311441666144),(515,119311307448416),(517,119311307055200),(520,136903761928288),(526,881488873583094175945127141412),(532,136902687924320),(534,139648849559684),(536,7969961828124573556832),(541,121510733455456),(542,139103053766752),(543,84628017358708192061841416),(547,121510330736736),(548,139103053717600),(549,121510330343520),(554,12953395302),(559,121510599204960),(563,121510598811744),(565,990910679237263456),(567,1783450743219552262),(568,999920077515260000),(569,1139548158973935712),(571,1139540461855670368),(572,262470492258837264976979705860),(573,262470491963644302907209203716),(575,136905707692128),(579,16711360608),(582,14698422429),(612,16980345020),(700,13134626775416653520932),(737,13872496543862459277368),(752,1761473),(802,14647012050793696116740),(807,3481897),(809,3547417),(816,3514697),(820,250093207523047756379608817689),(822,3514649),(825,3547421),(831,3547433),(835,139654083879033),(855,12953452704),(860,12953551008),(862,3383639),(872,3383655),(882,93091752492637402220044329),(892,93090424327065744601022489),(908,14647012061241271173124),(921,954846687443263509),(1010,1144053408404865052),(1013,84626873593023827017891857),(1056,3416373),(1057,3088693),(1064,3416405),(1069,3481957),(1076,3514709),(1080,1391678813230661688),(1090,3547445),(1096,139101174407316),(1097,1139527816666587289),(1099,16980025508),(1106,117110606307481),(1109,8892402629997260972201),(1119,3416421),(1150,2015425),(1155,139654620749921),(1161,2056316),(1166,7221300422609028972433430093930532),(1187,1085496718383685828),(1191,13872496543862593495096),(1193,1693419987257598008),(1198,84627500849882925092773908),(1199,1121531562515169481),(1203,267425577257171164430682325012),(1211,139654083846209),(1215,136905708085401),(1222,732894658104826098746225098777),(1236,84629271867924987473240072),(1238,139650862620785),(1240,139650862620769),(1243,148569731631300307184785719304),(1247,139650862653561),(1250,139653681987788),(1268,130875296239773024055009288),(1269,107598382910851810972770345),(1274,1144052847911280685),(1292,76775681867052365992607816),(1295,139104060399829),(1305,2040001),(1323,3726625148993387438105),(1324,16711983273),(1326,16711852185),(1332,11363649242107258019859),(1342,125906699329699),(1349,12544348967910376710164),(1377,139104999809212),(1386,1085497268138287153),(1394,139654083649601)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2039369 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x314021c0090f75 0x287c0d5817b0122 0xb41878037107a 0x9bc001801f083e) (w 0x20a41d1800b1076 0x7200fc8130036 0x1b8c0bb8885117e 0x149c2f787790dd6)) (q (w 0x20ec001872109be 0x21a016c3450016 0x740bb816d02fa 0x1b4444288bf013e) (w 0x17bc37086eb0dc6 0xf8404584e30936 0x6c414802d003e 0xc3e68721068a))) (q (q (w 0xf0c005883b04de 0x1d6c152808e803b 0x7e005883b00b6 0xb600580091075) (w 0x244c153853f0285 0x5ec07a83bf107a 0x16a01bc4f904de 0x343ad404d814e)) (q (w 0xdc084804d00b7 0x1bac442802d0f76 0x9bc00184ad0b86 0x743f0800b1076) (w 0x253c0c78778809b 0x210433686e30326 0x20ec13780030d1a 0x6140d940678016)))) (q (q (q (w 0xb340a083ed020e 0x29c033824d02ce 0x9bc084800d0eb6 0x743f0800b1076) (w 0x10c02688290292 0x1d6a021c00b1076 0x40a033c0a7091a 0x64c0718779007e)) (q (w 0x1152034c00b1076 0x19b43bc86e9129e 0x9340b3806902de 0x2c41d826f0006) (w 0x1474010804680d3 0x30c3bc40218472 0x271403382cd0042 0x9bc06c85650aae))) (q (q (w 0x743f0800b1076 0x1eec021804d1052 0x3dc1444047805a 0x80c0dd811705a6) (w 0xca40c183d9072e 0xea437182d1129e 0x22ac03485a91082 0x30c3bc82390a3a)) (q (w 0x2c41d826f0006 0x134414801d0fc2 0x11c01687bb0086 0xb341f882fa803b) (w 0x52c152810d01de 0x26c053875b0896 0x7601687bb003a 0x892021c39f00bd))))) (q (q (q (q (w 0x1ac2384047867e 0x1eea026c3a90626 0x74402802303ae 0xb6c4db405f8fc2) (w 0x10e412582c502ce 0xc9417d820b0eb6 0x155c41e805f041a 0xf3c2d3853f0ac6)) (q (w 0x20ec13787e10746 0x1eec11c80ad0016 0x147400e88050046 0xbec02682d080bf) (w 0x20f421784390eb6 0x44403780470796 0x26a42f78953068e 0x210433688690dc6))) (q (q (w 0x20ec13780030d1a 0x147402180ad0016 0x201401187bb0472 0x10e02f8345003a) (w 0x10c0348107011d 0x1eec11c80ad00be 0x10e00e88050046 0x1eec11c80ad003d)) (q (w 0x138c0eb401f8046 0x7c42086e30bde 0x10c41480310fc2 0x2c41d826f0006) (w 0x7440280230f76 0xc60b7800c803f 0x221409d86f90eb6 0x20f404486eb0dc6)))) (q (q (q (w 0x1eec00f8779041e 0x744028023015a 0x2c41d826f0b26 0x7e018824c803b) (w 0x6ba018c00b0279 0x2fc414817703ca 0x39c3ad80a70062 0xc2c9862f107a)) (q (w 0x74005883b04de 0x10e0ff87788063 0x2c41d89b10062 0x20ec00e80a5003a) (w 0xa640e5401d8016 0x39c3ad86010516 0x7600e80d7107a 0x4c2bc860f01f5))) (q (q (w 0x20a426581a90382 0xd5c277851b0666 0xfec1d180ed06be 0xfc2d785b9061e) (w 0xf1c1e588130fc2 0x25743f580e301ba 0x9dc05484391516 0x19cc32986e10da2)) (q (w 0x1b8c45f88510dd6 0x164c107883d0112 0xac3bc800b1076 0x1d6a009c01d0f42) (w 0x1eec009803186c2 0x743d088050046 0xfe00580b88027 0x1e84009860101d1)))))) (q (q (q (q (q (w 0x3543dd4013803a 0x4c023c83d0c62 0x743d0800b1076 0x13644887ba8027) (w 0x1240c982e70136 0x17e015877904ee 0x18f430a82b90f75 0xdd44e285590bfa)) (q (w 0x204c0fb846508f2 0x4c3e68721069a 0x2c41d820f100a 0x743d0802b0ef2) (w 0x1072033c7e10b26 0x17c03383bb0bfe 0x1af4329867f0082 0x16e42f786e10dd6))) (q (q (w 0x27ac25b816b0b5a 0xddc0b984fb076e 0x2014073875b04ee 0x4c483883d041e) (w 0xac3bc800b1076 0x19e2c9801d0f42 0x18043dd804b1121 0x18f43f08813010a)) (q (w 0x6bc02f85cd0ba2 0x22fc329867f0dc6 0x83c40280670d9e 0x164c1bb8907107a) (w 0xac3bc801304ee 0x2c41d801d0f42 0x13631e804c8097 0x17e069809d01b9)))) (q (q (q (w 0x24423286bd03ed 0x17bc180847b0dc2 0x17e2e8805f060a 0xf5c2e584ab0079) (w 0x54048830f0bd2 0x204c1dc83f70576 0x2ec216815900be 0x1f8402680cd0c02)) (q (w 0x5cc27d87cd0e42 0x83c40285430aa6 0x1d6c00980410b26 0x12c2a8883d01ce) (w 0x1e84015877904ee 0x56005883b003a 0x540c9809b0099 0x743d0802b0ef2))) (q (q (w 0x20f4005883b0026 0x9d200ac04b0aa2 0x180405d8813023e 0x65402685d1019a) (w 0x5433686e9035e 0x154441e820f100a 0x1de413b85930096 0x4c00e87a10056)) (q (w 0x2fa00ac00b1076 0xac3bc85930c7a 0x20a4005883b0026 0x5600e87a1002a) (w 0x5441e862f0025 0x201200ac00b1076 0x164c0ae820f005e 0x743d0802b0ef2))))) (q (q (q (q (w 0x29400a800b1076 0x4e005883b0026 0x1f8414580370f41 0x46c23983591052) (w 0x20ec22481df02ca 0x18043dd812b0016 0x39c3ad81330262 0x4c404c40158026)) (q (w 0x23c00980e70eb6 0x1d6c09887bb0266 0x83c3bc801301ce 0x20ec2c98015100a) (w 0xe543bc40158016 0x9340b38027024e 0x35c005883b04de 0x1d6c0538015107a))) (q (q (w 0x137c1cb88aa803b 0xe3c2f7894f0ef2 0x155c00e88410dc6 0x6c22581a30fc2) (w 0x20f41758025100a 0x20ec1378003002a 0x1dc402401d8016 0xd3a012c0230262)) (q (w 0x59c18782e915aa 0x155c13b8057128e 0x9e28280490946 0xbf422f809305a1) (w 0x10b409080bb07b6 0x62425d807100ba 0xac06c8153033a 0x95a01bc4470896)))) (q (q (q (w 0xdc01ec4c307aa 0x9c25185570256 0x10ec0d1801b0fc2 0x1bac33f86e90cc2) (w 0x1de400a883d0112 0x1eec00e87a10056 0x2c41d8013004a 0x7240b3803c804f)) (q (w 0x12428280270422 0x68c3f085570946 0x1bac33f82770036 0x1e8401587790112) (w 0x4c01287bb003a 0x5441e800b1076 0x6a41b589e8804f 0x56c32281c708de))) (q (q (w 0x1f3433f802b0ef2 0x4bc01840378e42 0x2ac0248505006e 0x214405086eb04ee) (w 0xac3bc80890dc6 0x20f4217801d0f42 0x20ec0138805002a 0xfc408982110016)) (q (w 0xf600980250f76 0xbb440983fb0861 0x1f841d183610eb6 0x1b8c42883f1007a) (w 0x1e8401587790112 0x4c01287bb003a 0x5441e800b1076 0xcba01ec027100a))))))) (q (q (q (q (q (q (w 0x1d6c29f81490152 0x1b8c3f0836102d2 0x1e8401587790112 0x4c01287bb003a) (w 0x9c4028015107a 0xf601e800b1076 0x12406f82130065 0x7e403940338ca6)) (q (w 0x16bc2dc8033039e 0xbb40548037078e 0x1c842c9812d025e 0x1b4437582770026) (w 0x214405580a10dc2 0x5441e80890dc6 0xac3bc85050092 0xc4019c00b1076))) (q (q (w 0x1e840138805007a 0x10bc01287bb003a 0xd843dd401d8026 0xb3401040258046) (w 0x35c00f80218ef2 0xc61f18778804f 0x2104371838f129e 0xc13780ad004e)) (q (w 0x3641a280250f42 0x2c41d8015107a 0x963ad80230f76 0xf611c804503ad) (w 0x1de40448843003d 0x9bc06b80ad007a 0xd841d1851b0f42 0x20ec3ad80250fc2)))) (q (q (q (w 0x20f4009812b0016 0x9601187bb002a 0x1b8c1c7803d0ef1 0xe8c28d82ed10a2) (w 0x2c41d87e11432 0x5441e80130256 0x9401187bb003a 0x14142768030807b)) (q (w 0xcc3d0826f0106 0x8c0128439007a 0x2c41d8015107a 0x11ac18780c88047) (w 0x20f2012c3f5012a 0xf92018c015007e 0x36c2de81010232 0x3401386e502de))) (q (q (w 0x3e415b87a101ae 0x1b8435e82770e42 0x1bac33f8653110a 0x198401288130ba2) (w 0x5441e80890dd2 0xc43dd80490a0a 0x201400d87e101b2 0x4c095801d0046)) (q (w 0x1e82013c00b1076 0x84c23780a301aa 0xa7c3dd87cd0e42 0xf604e843e8067) (w 0x5fc0198171006d 0x4bc096867f110a 0x204c013875b007a 0x14143748661004a))))) (q (q (q (q (w 0x4ac00e80310f76 0x22437586530026 0x1f840248015107a 0x8c402801b04ee) (w 0x50200ec00b1076 0x1e840538395059a 0x2214013875b003a 0x20ec13b80890dd6)) (q (w 0x20f4009812b0016 0x8401887bb002a 0x201400d80310f76 0x1aba00ec0d90046) (w 0x26fc11c80130256 0x5441e800b1076 0x20ec00a80468027 0x29c02d40218016))) (q (q (w 0x5dc48e824d0aa2 0x1eec01087a101ae 0x1b8c44288bf0c62 0x9dc27d80890dd6) (w 0x7441480130ef2 0x2c41d8015107a 0x20ec00a80a48027 0x7a2009c0130016)) (q (w 0x6dc17b4015836a 0x3ac08e80fd05aa 0x1440e68368803b 0x5440de402184b2) (w 0x963008ac28047 0x9e01c88930f75 0xc653e827904a9 0xce41e80d50d0d)))) (q (q (q (w 0x3c201bc19b1051 0x12e40b0403d8016 0x18540af81d914fa 0xae42f988a50c02) (w 0x1774005803d107a 0x8da01fc0f90166 0x177423f803f0556 0x10bc4b387e0807f)) (q (w 0x26c30684c900c2 0x1041e983828083 0xf441e82b90992 0x1de40b9854b0bea) (w 0x20dc05985dd0056 0x17ca020c83b0016 0x20dc03c85dd00fa 0x20ec02088290016))) (q (q (w 0x18040b182508083 0xf441e82b90be6 0x68441e40458bba 0x17740208045007a) (w 0xf641d80b30056 0x1eec41d800b15c9 0x42c10e403d807a 0x20ec06c803d0316)) (q (w 0xfc01a8010807b 0x4641d803d0e7a 0x25da01ac02b0071 0x4401a873d0026) (w 0xf60198010806b 0x10b201fc19f0289 0x225c0a68197000a 0x2f2002c7bb007a)))))) (q (q (q (q (q (w 0xcc30080e70272 0xd43dd80110bd6 0x34406381388083 0x22440108029039a) (w 0x17ac01982b904b2 0x143dd80110056 0x861e18041006a 0xa601088a51009)) (q (w 0xa439e80130271 0x442f582b900c6 0x8440280350f76 0x101c0ab810e8053) (w 0x1a1c317819b085e 0xa7c37188bf048e 0xa441e8551071e 0x10411b8021100a))) (q (q (w 0xd43dd800502e6 0xac3bc882909f6 0xf44df40058022 0xa60088021907a) (w 0x4c09c860108e5 0x1eec15c80110bd6 0x1cf2019c029006a 0xac4028033004e)) (q (w 0x26c44840278052 0x12dc36688690796 0x185c30a842f0a7e 0xd43dd82b909f6) (w 0x143f080110622 0x5cc01480270c02 0xce01587791052 0x271411b86690879)))) (q (q (q (w 0x74430b8ac3016a 0xcc01f873d04ee 0x1eec15c80270c02 0x143f08029006a) (w 0x4401587791052 0x271409c843c800b 0xae41ac802500b2 0x4c00286010bd6)) (q (w 0x4c41b89ad0022 0xc2012c0110e7a 0x1601280050572 0xac00280390f75) (w 0x160088021004a 0x5a008c0b10761 0x11dc00881230266 0x152434f841f138a))) (q (q (w 0x12cc000853f0742 0x16ec11f87190962 0x1c840bb8a690492 0x29c280826d0f9a) (w 0x1f82000c0050f42 0x25fc00e88130322 0x2c41b85dd0446 0x1cf452b80648023)) (q (w 0x1e840bb860d0022 0x17740028135000a 0x1f82008c8051076 0x143d08061027e) (w 0x14a00bc00b106e 0x20ec00588370c7e 0x8600287a10012 0x5c41d85010bdd))))) (q (q (q (q (w 0x4c41b80030c1a 0x29c1ca88410dc6 0x5e00287a104d6 0x257c2fc805506cd) (w 0x2dc2ee80258822 0x216c00b883d020a 0xe5409f868b0fc2 0x9ac00980a7106e)) (q (w 0x843dd80050f42 0x41405b8486802f 0xb22013c593107a 0x21c41ca40298892) (w 0x1e8413680030162 0xa4402402b800a 0x121c41d85010056 0xc451981388063))) (q (q (w 0x5c39e8593004e 0x20f2013c0210f76 0x1eec063862f054e 0x20ec00b873d0042) (w 0xc601388370016 0x8f400d80370791 0x1b8c17e803b117e 0x20f41c782cd0bc2)) (q (w 0x20ec0df840b0052 0x20a200dc1510016 0x13bc27d87e10522 0x6c402802b0a0a) (w 0x20dc005883b0062 0x1eec00b873d004e 0x121c08240178042 0x1eec00b8237028e)))) (q (q (q (w 0x1f94264401b8042 0x1eec00d8237057e 0x41200dc0170042 0x1f82013c0c10216) (w 0x193c42d898d004a 0x41400f85dd0d16 0x1e84135816f13ea 0x4c41b821b000a)) (q (w 0x7c15f86b8803f 0x201405687bb0296 0x5c11b8013004e 0x1e8400d873d0042) (w 0x1574414401b800a 0x2b430b8011016a 0x39430080c10c2a 0x18cc31c883d057e))) (q (q (w 0x143d08013106e 0x5c11b80210f76 0xc440f3401f8036 0x2d41d7855d1052) (w 0x185c26f87e11026 0x17cc30a897f0446 0x201441e82bf0c02 0x2c2ee8a5d016e)) (q (w 0x5c11b80050f42 0x1cf401087bb0036 0x18bc027401f803e 0x6c00f883b0272) (w 0x1cf200bc017046e 0x4c3dd883d003a 0x20ec09c80090c5e 0x20a200dc0050f42)))))))) (q (q (q (q (w 0x8dc01787330022 0x234075801d000e 0x20dc41e863f0f76 0x6c2f5800b016e) (w 0x4600b80050f42 0x17d408e84670c2d 0x5c30081e301d6 0x61a00dc5dd0022)) (q (w 0x177400d883d11fa 0x5e4000401b8016 0x22143298851117e 0x20a440286eb0dc6) (w 0x244c00384730bde 0x20dc34381050a02 0x1cf40dc8013014e 0x8c1668107046e))) (q (q (w 0x4400b8003001a 0x20ec00487bb04da 0x600287a10036 0x20a4402800f0fc1) (w 0x296400a807b0852 0x1cf400981050bba 0x1de400287a10032 0x61a001c83d0002)) (q (w 0x20f400187bb005a 0x492001c0050f42 0x7fc3dd800900a6 0x1de400287a10006) (w 0x7fc3dd40038002 0x260008042800f 0x243dd800500e9 0xc31f8006800b)))) (q (w 0x4943bc800b058e 0xa000c001000a 0x16000883d01e6 0x20f400286370f75) (w 0x178c000c0030002 0x97c17180008007 0x6 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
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
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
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
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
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
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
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
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2637 := (m.upC 50 1 [54, 58, 34] (by decide))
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
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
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
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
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
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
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
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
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
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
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
  intro h44 h58 h63 h64 h75 h89 h91 h92 h93 h122
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u27 := (R u91 Z1341 91)
  have u29 := (R u93 Z1447 93)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2039369 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4137,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u71 Z1163 71),Z2257,(R u121 (R u93 Z3138 93) 121)⟩,⟨(R u7 Z340 7),(R u93 (R Z1494 u89 89) 93),Z2437,Z3530⟩,⟨Z680,(R u37 (R u1 Z1666 1) 37),Z2665,Z3902⟩,⟨Z892,(R u101 Z1937 101),Z2839,Z4007⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4153,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1210,(R u101 Z2304 101),(R Z3258 u128 128)⟩,⟨Z444,(R u93 Z1527 93),(R u121 Z2516 121),Z3644⟩,⟨(R u71 Z733 71),Z1752,Z2688,(R Z3937 u63 63)⟩,⟨Z913,Z2052,(R Z2907 u128 128),(R Z4033 u63 63)⟩⟩,⟨⟨Z155,(R u57 Z1245 57),Z2361,Z3317⟩,⟨Z480,Z1543,(R Z2591 u122 122),Z3753⟩,⟨Z791,Z1814,Z2754,Z3961⟩,⟨Z973,(R u121 Z2106 121),(R u121 Z2936 121),Z4090⟩⟩,⟨⟨(R Z269 u5 5),(R (R u91 (R (R Z1391 u75 75) u89 89) 91) u92 92),Z2380,Z3388⟩,⟨(R Z571 u44 44),(R u93 (R u91 Z1591 91) 93),Z2648,Z3858⟩,⟨(R u65 Z847 65),(R u37 (R Z1888 u5 5) 37),Z2788,Z3984⟩,⟨(R Z1072 u69 69),Z2170,(R u121 Z3037 121),(R Z4113 u63 63)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4141,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u71 Z1172 71),Z2261,(R u121 (R u93 Z3149 93) 121)⟩,⟨(R u71 Z366 71),(R u93 (R Z1499 u89 89) 93),Z2472,Z3566⟩,⟨Z691,(R u101 (R u65 Z1698 65) 101),Z2675,Z3916⟩,⟨Z899,Z1957,Z2853,Z4011⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4157 u63 63),(R u65 Z69 65),(R u65 Z69 65)⟩,Z1217,(R u101 Z2313 101),(R Z3262 u128 128)⟩,⟨Z453,(R u93 Z1531 93),(R u121 Z2529 121),Z3656⟩,⟨(R u71 Z751 71),Z1756,Z2693,Z3941⟩,⟨Z924,Z2057,(R Z2911 u128 128),Z4069⟩⟩,⟨⟨Z161,(R Z1312 u58 58),Z2367,Z3327⟩,⟨Z484,Z1553,Z2616,Z3776⟩,⟨Z799,(R Z1839 u44 44),Z2765,Z3970⟩,⟨Z996,(R (R Z2141 u44 44) u58 58),(R u121 Z2942 121),Z4098⟩⟩,⟨⟨Z289,Z1407,(R Z2406 u63 63),Z3433⟩,⟨(R (R Z595 u75 75) u92 92),(R u91 Z1598 91),Z2652,Z3863⟩,⟨Z866,(R u101 Z1892 101),Z2793,Z3990⟩,⟨Z1103,Z2217,(R u121 (R u91 Z3041 91) 121),Z4124⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4145,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1182,Z2266,(R Z3183 u58 58)⟩,⟨(R u71 Z370 71),Z1513,(R Z2484 u128 128),Z3610⟩,⟨Z704,Z1726,Z2679,Z3926⟩,⟨Z904,(R u101 (R u71 Z1988 71) 101),Z2858,Z4015⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4161 u63 63),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1222,Z2330,(R u64 Z3277 64)⟩,⟨Z459,(R u93 Z1535 93),(R Z2563 u58 58),Z3707⟩,⟨Z770,Z1763,(R u37 Z2712 37),Z3950⟩,⟨(R u91 Z948 91),(R u57 Z2070 57),(R u57 Z2922 57),Z4073⟩⟩,⟨⟨Z185,(R (R Z1335 u89 89) u92 92),Z2371,Z3337⟩,⟨Z488,(R u93 Z1582 93),Z2637,Z3784⟩,⟨Z803,Z1846,Z2771,Z3974⟩,⟨(R Z1017 u92 92),Z2152,(R u57 Z3002 57),Z4105⟩⟩,⟨⟨(R Z298 u69 69),Z1411,Z2414,Z3456⟩,⟨(R u93 Z631 93),Z1634,Z2657,Z3874⟩,⟨Z876,(R u101 Z1901 101),Z2797,Z3994⟩,⟨Z1126,(R Z2221 u75 75),(R (R Z3099 u122 122) u128 128),Z4129⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z4149,(R u1 Z42 1),(R u1 Z42 1)⟩,Z1194,Z2271,(R Z3209 u122 122)⟩,⟨(R u65 Z418 65),Z1517,Z2488,Z3620⟩,⟨(R u7 Z714 7),Z1735,Z2684,Z3932⟩,⟨Z908,Z2011,Z2886,Z4029⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4165,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1226,Z2348,(R u64 Z3281 64)⟩,⟨Z473,Z1539,Z2580,Z3713⟩,⟨Z782,Z1788,(R u101 Z2740 101),Z3956⟩,⟨(R u91 Z958 91),(R u121 Z2093 121),(R u57 Z2926 57),Z4077⟩⟩,⟨⟨Z189,(R (R Z1339 u89 89) u122 122),Z2375,Z3382⟩,⟨Z546,(R u91 Z1586 91),Z2644,Z3824⟩,⟨Z811,Z1867,Z2781,Z3978⟩,⟨(R Z1022 u92 92),(R Z2166 u122 122),(R u121 Z3027 121),Z4109⟩⟩,⟨⟨(R u71 Z328 71),(R u93 Z1475 93),Z2427,Z3509⟩,⟨Z652,(R (R Z1655 u92 92) u128 128),Z2661,Z3881⟩,⟨Z880,(R u101 Z1932 101),(R Z2830 u63 63),(R Z3998 u63 63)⟩,⟨(R u7 Z1139 7),Z2252,(R (R (R Z3104 u92 92) u122 122) u128 128),Z4133⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4138,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u71 Z1165 71),Z2258,(R u121 Z3142 121)⟩,⟨(R u7 Z341 7),(R u93 (R Z1495 u89 89) 93),Z2462,Z3531⟩,⟨Z682,(R u37 (R u1 Z1672 1) 37),Z2666,Z3909⟩,⟨Z894,(R u101 Z1938 101),Z2841,Z4008⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4154,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1212,(R u101 Z2307 101),(R Z3259 u128 128)⟩,⟨Z446,(R u93 Z1528 93),(R u121 Z2519 121),Z3647⟩,⟨(R u71 Z739 71),Z1753,Z2690,(R Z3938 u63 63)⟩,⟨Z914,Z2054,Z2908,Z4065⟩⟩,⟨⟨Z157,Z1288,Z2362,Z3319⟩,⟨Z481,Z1544,(R Z2592 u122 122),Z3756⟩,⟨Z794,Z1817,Z2760,Z3965⟩,⟨Z992,Z2117,(R u121 Z2937 121),Z4092⟩⟩,⟨⟨(R Z270 u5 5),(R u91 (R (R Z1393 u75 75) u89 89) 91),Z2381,Z3425⟩,⟨(R Z572 u44 44),(R u93 (R u91 Z1592 91) 93),Z2649,Z3859⟩,⟨(R u65 Z849 65),(R u101 Z1889 101),Z2790,Z3986⟩,⟨Z1076,(R Z2191 u44 44),(R u121 (R u91 Z3038 91) 121),Z4115⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4142,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u71 Z1174 71),Z2262,(R u121 (R u93 Z3150 93) 121)⟩,⟨(R u71 Z367 71),Z1500,Z2474,Z3568⟩,⟨Z699,(R u101 (R u65 Z1703 65) 101),Z2676,Z3920⟩,⟨Z901,(R u37 (R u7 Z1971 7) 37),Z2855,Z4012⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4158,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1219,(R u101 Z2316 101),Z3263⟩,⟨Z455,(R u93 Z1532 93),(R u121 Z2532 121),Z3658⟩,⟨Z758,Z1758,Z2696,Z3945⟩,⟨(R Z938 u27 27),Z2060,(R u57 Z2919 57),Z4070⟩⟩,⟨⟨Z164,(R Z1313 u58 58),Z2368,Z3331⟩,⟨Z485,(R (R (R Z1579 u27 27) u29 29) u63 63),Z2618,Z3780⟩,⟨Z800,(R Z1842 u44 44),Z2766,Z3971⟩,⟨Z997,(R (R Z2143 u44 44) u58 58),(R (R u121 (R Z2945 u89 89) 121) u122 122),Z4100⟩⟩,⟨⟨Z290,Z1408,Z2409,Z3434⟩,⟨(R (R Z596 u75 75) u92 92),Z1606,Z2653,Z3864⟩,⟨Z868,(R u101 Z1895 101),Z2794,Z3991⟩,⟨Z1105,(R Z2218 u75 75),Z3052,Z4125⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z4146 u63 63),(R u65 Z33 65),(R u65 Z33 65)⟩,Z1183,Z2267,(R (R Z3205 u122 122) u128 128)⟩,⟨Z386,Z1514,(R Z2485 u128 128),Z3613⟩,⟨Z705,Z1727,Z2680,Z3928⟩,⟨Z905,(R u101 (R u71 Z1997 71) 101),Z2859,(R Z4016 u63 63)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4162,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1223,Z2341,(R u64 Z3278 64)⟩,⟨Z469,(R u93 Z1536 93),(R Z2565 u58 58),Z3708⟩,⟨Z771,Z1765,(R u101 Z2729 101),Z3951⟩,⟨Z950,(R u57 Z2074 57),(R u57 Z2923 57),Z4074⟩⟩,⟨⟨Z186,(R (R (R Z1336 u89 89) u92 92) u122 122),Z2372,Z3339⟩,⟨Z497,(R u93 Z1583 93),Z2641,Z3786⟩,⟨Z804,Z1849,Z2772,Z3975⟩,⟨(R Z1018 u92 92),Z2156,(R u57 Z3013 57),Z4106⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z1412,Z2415,Z3458⟩,⟨(R u93 Z635 93),Z1635,Z2658,Z3875⟩,⟨Z877,(R u101 (R Z1904 u69 69) 101),Z2798,Z3995⟩,⟨Z1127,(R Z2222 u75 75),(R (R (R Z3100 u92 92) u122 122) u128 128),(R Z4130 u63 63)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z4150,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1195,Z2273,(R (R Z3210 u122 122) u128 128)⟩,⟨Z440,Z1518,(R u57 Z2490 57),Z3632⟩,⟨(R u7 Z716 7),Z1749,Z2685,Z3933⟩,⟨Z909,Z2028,Z2892,Z4030⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4166 u63 63),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1227,Z2356,(R u64 Z3282 64)⟩,⟨Z476,Z1540,Z2583,Z3715⟩,⟨Z787,Z1791,(R u101 Z2742 101),Z3958⟩,⟨(R u91 Z961 91),(R u121 Z2096 121),(R u57 Z2927 57),(R Z4078 u63 63)⟩⟩,⟨⟨Z190,(R (R u91 (R (R Z1388 u75 75) u89 89) 91) u92 92),Z2376,Z3384⟩,⟨Z547,Z1588,Z2645,Z3830⟩,⟨(R u1 Z814 1),Z1868,Z2783,(R Z3979 u63 63)⟩,⟨(R u93 Z1051 93),(R Z2167 u122 122),(R u121 Z3028 121),Z4110⟩⟩,⟨⟨(R u71 Z330 71),(R u93 Z1476 93),Z2432,Z3510⟩,⟨Z675,(R Z1656 u128 128),Z2662,Z3896⟩,⟨Z882,(R u101 Z1933 101),Z2833,Z4002⟩,⟨(R u7 Z1143 7),Z2254,(R u121 Z3132 121),Z4134⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R Z4139 u63 63),(R u65 Z21 65),(R u65 Z21 65)⟩,(R u71 Z1169 71),Z2259,(R u121 Z3143 121)⟩,⟨(R u7 Z342 7),(R u93 (R Z1496 u89 89) 93),Z2463,Z3550⟩,⟨Z685,(R u37 (R u1 Z1677 1) 37),Z2667,Z3910⟩,⟨Z895,(R u101 Z1939 101),Z2843,Z4009⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4155,(R u65 Z66 65),(R u65 Z66 65)⟩,Z1213,(R u101 Z2310 101),(R Z3260 u128 128)⟩,⟨Z451,(R u93 Z1529 93),(R u121 Z2523 121),Z3651⟩,⟨(R u71 Z740 71),Z1754,Z2691,Z3939⟩,⟨Z917,Z2055,(R Z2909 u128 128),Z4066⟩⟩,⟨⟨Z158,(R Z1310 u58 58),Z2365,Z3321⟩,⟨Z482,Z1545,Z2594,Z3763⟩,⟨Z797,Z1818,Z2762,Z3967⟩,⟨Z994,(R (R Z2138 u44 44) u58 58),(R u121 Z2939 121),Z4094⟩⟩,⟨⟨Z287,Z1405,Z2383,Z3427⟩,⟨(R (R Z593 u75 75) u92 92),(R u93 Z1594 93),Z2650,Z3861⟩,⟨(R Z859 u89 89),(R u101 Z1890 101),Z2791,Z3987⟩,⟨Z1098,(R Z2193 u44 44),(R u121 Z3039 121),Z4117⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4143,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u71 Z1175 71),Z2263,Z3158⟩,⟨(R u71 Z368 71),Z1511,Z2476,Z3569⟩,⟨Z701,(R u101 (R u65 Z1704 65) 101),Z2677,Z3922⟩,⟨Z902,(R u37 (R u7 Z1973 7) 37),Z2856,Z4013⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4159,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1220,Z2325,(R u64 Z3275 64)⟩,⟨Z456,(R u93 Z1533 93),Z2541,Z3663⟩,⟨Z759,Z1760,Z2698,Z3947⟩,⟨(R u91 Z945 91),Z2064,(R u57 Z2920 57),Z4071⟩⟩,⟨⟨Z179,(R Z1314 u58 58),Z2369,Z3333⟩,⟨Z486,(R u93 (R u91 Z1580 91) 93),Z2627,Z3782⟩,⟨Z801,(R Z1843 u44 44),Z2768,Z3972⟩,⟨Z1002,Z2147,Z2999,(R Z4101 u63 63)⟩⟩,⟨⟨Z293,Z1409,Z2411,Z3437⟩,⟨(R (R Z597 u75 75) u92 92),(R u64 Z1610 64),Z2655,Z3866⟩,⟨Z873,(R u101 Z1898 101),Z2795,Z3992⟩,⟨Z1123,(R Z2219 u75 75),(R u64 Z3057 64),Z4126⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4147,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1184,Z2268,(R (R Z3206 u122 122) u128 128)⟩,⟨Z387,Z1515,(R Z2486 u128 128),Z3615⟩,⟨(R u7 Z710 7),Z1732,Z2681,Z3930⟩,⟨Z906,(R u101 (R u71 Z1999 71) 101),Z2862,Z4019⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4163,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1224,Z2342,(R u64 Z3279 64)⟩,⟨Z470,Z1537,(R Z2566 u58 58),Z3710⟩,⟨Z776,Z1773,(R u101 Z2734 101),Z3952⟩,⟨(R u91 Z952 91),(R u57 Z2076 57),(R u57 Z2924 57),Z4075⟩⟩,⟨⟨Z187,(R (R (R Z1337 u89 89) u92 92) u122 122),Z2373,Z3351⟩,⟨Z500,(R u91 Z1584 91),Z2642,Z3789⟩,⟨Z805,Z1865,Z2773,Z3976⟩,⟨Z1019,Z2161,(R (R Z3024 u27 27) u63 63),Z4107⟩⟩,⟨⟨(R u71 Z320 71),Z1413,Z2418,Z3469⟩,⟨(R u93 Z637 93),(R Z1653 u92 92),Z2659,Z3876⟩,⟨Z878,Z1905,Z2799,Z3996⟩,⟨Z1128,Z2250,(R (R (R Z3101 u92 92) u122 122) u128 128),(R Z4131 u63 63)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4151,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1200,Z2274,Z3254⟩,⟨Z441,Z1519,(R u57 Z2493 57),Z3635⟩,⟨(R u7 Z722 7),Z1750,Z2686,Z3934⟩,⟨Z910,Z2048,Z2897,Z4031⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4167 u63 63),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1228,Z2358,(R u64 Z3283 64)⟩,⟨Z478,Z1541,(R Z2588 u122 122),Z3716⟩,⟨Z788,Z1799,Z2748,(R Z3959 u63 63)⟩,⟨Z966,(R u121 Z2100 121),(R u57 Z2928 57),Z4086⟩⟩,⟨⟨Z191,(R (R u91 (R Z1389 u89 89) 91) u92 92),Z2377,Z3385⟩,⟨(R Z569 u44 44),Z1589,Z2646,Z3854⟩,⟨(R u65 Z840 65),Z1869,Z2784,Z3980⟩,⟨(R u93 Z1054 93),(R Z2168 u122 122),(R u121 (R u91 Z3029 91) 121),Z4111⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R u93 Z1489 93),Z2434,Z3512⟩,⟨Z678,(R (R Z1657 u92 92) u128 128),Z2663,Z3898⟩,⟨Z884,(R u101 Z1934 101),Z2834,Z4004⟩,⟨(R u7 Z1148 7),Z2255,(R u121 Z3136 121),Z4135⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z4140,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u71 Z1171 71),Z2260,(R u121 (R u93 Z3144 93) 121)⟩,⟨(R u71 Z365 71),(R u93 (R Z1498 u89 89) 93),Z2465,Z3564⟩,⟨Z687,(R u101 (R u65 Z1692 65) 101),Z2674,Z3914⟩,⟨Z897,(R u101 Z1940 101),Z2850,Z4010⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4156,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1215,(R u101 Z2311 101),(R Z3261 u128 128)⟩,⟨Z452,(R u93 Z1530 93),(R u121 Z2525 121),Z3653⟩,⟨(R u71 Z745 71),Z1755,Z2692,Z3940⟩,⟨Z921,Z2056,(R Z2910 u128 128),Z4067⟩⟩,⟨⟨Z160,(R Z1311 u58 58),Z2366,Z3322⟩,⟨Z483,Z1546,Z2615,Z3775⟩,⟨Z798,Z1834,Z2764,Z3968⟩,⟨Z995,(R (R Z2140 u44 44) u58 58),(R u121 Z2940 121),Z4096⟩⟩,⟨⟨Z288,Z1406,Z2389,Z3432⟩,⟨(R Z594 u75 75),(R u91 Z1597 91),Z2651,Z3862⟩,⟨Z864,(R u101 Z1891 101),Z2792,Z3989⟩,⟨Z1102,(R Z2194 u44 44),(R u121 (R u91 Z3040 91) 121),Z4121⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4144,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1177,Z2265,(R u64 Z3173 64)⟩,⟨(R u71 Z369 71),Z1512,(R Z2482 u128 128),Z3570⟩,⟨Z702,Z1712,Z2678,Z3924⟩,⟨Z903,(R u37 (R u7 Z1974 7) 37),Z2857,Z4014⟩⟩,⟨⟨⟨Z87,Z4160,Z87,Z87⟩,Z1221,Z2329,(R u64 Z3276 64)⟩,⟨Z457,(R u93 Z1534 93),(R Z2562 u58 58),Z3665⟩,⟨Z769,Z1761,(R u37 Z2703 37),Z3948⟩,⟨Z947,(R u57 Z2067 57),(R u57 Z2921 57),Z4072⟩⟩,⟨⟨Z184,Z1331,Z2370,Z3335⟩,⟨Z487,(R u93 Z1581 93),Z2630,Z3783⟩,⟨Z802,(R Z1844 u44 44),Z2770,Z3973⟩,⟨Z1003,Z2148,(R u57 Z3001 57),(R Z4102 u63 63)⟩⟩,⟨⟨(R Z295 u69 69),Z1410,Z2412,Z3439⟩,⟨(R u93 Z628 93),Z1627,Z2656,Z3868⟩,⟨Z875,(R u101 Z1899 101),Z2796,Z3993⟩,⟨Z1124,(R Z2220 u75 75),(R (R Z3076 u44 44) u58 58),Z4127⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4148,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1193,Z2269,(R (R Z3207 u122 122) u128 128)⟩,⟨(R u1 Z398 1),Z1516,(R Z2487 u128 128),Z3616⟩,⟨(R u7 Z713 7),Z1734,Z2682,Z3931⟩,⟨Z907,(R u101 (R u71 Z2000 71) 101),(R u64 Z2874 64),Z4022⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4164 u63 63),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1225,Z2345,(R u64 Z3280 64)⟩,⟨Z472,Z1538,(R Z2567 u58 58),Z3712⟩,⟨Z777,Z1787,(R u101 Z2736 101),Z3954⟩,⟨(R u91 Z954 91),(R u57 Z2080 57),(R u57 Z2925 57),Z4076⟩⟩,⟨⟨Z188,(R (R (R Z1338 u89 89) u92 92) u122 122),Z2374,Z3375⟩,⟨(R Z519 u27 27),(R u91 Z1585 91),Z2643,Z3823⟩,⟨Z806,Z1866,Z2780,Z3977⟩,⟨(R Z1021 u92 92),(R Z2164 u122 122),(R u121 Z3026 121),Z4108⟩⟩,⟨⟨(R u71 Z321 71),Z1414,Z2420,Z3500⟩,⟨(R u93 Z644 93),(R (R Z1654 u92 92) u128 128),Z2660,Z3877⟩,⟨Z879,(R u37 Z1911 37),Z2802,Z3997⟩,⟨(R u7 Z1135 7),Z2251,(R (R Z3102 u92 92) u122 122),Z4132⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),(R Z4152 u63 63),(R u65 Z63 65),(R u65 Z63 65)⟩,Z1206,Z2276,Z3257⟩,⟨Z443,Z1520,(R u57 Z2497 57),Z3641⟩,⟨(R u7 Z723 7),Z1751,Z2687,Z3936⟩,⟨Z911,Z2051,(R Z2906 u128 128),Z4032⟩⟩,⟨⟨Z141,(R u57 Z1244 57),Z2359,(R u64 Z3284 64)⟩,⟨Z479,Z1542,(R Z2589 u122 122),Z3718⟩,⟨Z790,Z1813,Z2753,Z3960⟩,⟨Z970,(R u121 Z2102 121),(R u121 Z2935 121),Z4088⟩⟩,⟨⟨Z192,(R (R u91 (R (R Z1390 u75 75) u89 89) 91) u92 92),Z2378,Z3386⟩,⟨(R Z570 u44 44),(R u93 (R u91 Z1590 91) 93),Z2647,Z3855⟩,⟨(R u65 Z843 65),Z1870,Z2786,Z3981⟩,⟨(R u93 Z1058 93),(R Z2169 u122 122),(R u121 Z3036 121),Z4112⟩⟩,⟨⟨Z334,(R u93 Z1493 93),Z2435,Z3515⟩,⟨Z679,(R (R Z1658 u92 92) u128 128),Z2664,Z3900⟩,⟨Z891,(R u101 Z1936 101),Z2837,Z4005⟩,⟨(R u71 Z1158 71),Z2256,(R u121 Z3137 121),Z4136⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
