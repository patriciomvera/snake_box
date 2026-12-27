import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1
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
private def s311015 : Store4 := (node (node (node (node (node (lf 141839281831940) (lf 8560118009301034123400) (lf 1540279456575832086) (lf 3375413)) (node (lf 1220629) (lf 434227) (lf 106390194929469984315408416) (lf 3375473)) (node (lf 32437673631771) (lf 68723839311925) (lf 68726792429613) (lf 109964048269376)) (node (lf 11476967587) (lf 125908377182341) (lf 8255135803) (lf 11476967587))) (node (node (lf 11074183301) (lf 90673421238059478307602444) (lf 15101272265) (lf 3408193)) (node (lf 83418980732527781374738436) (lf 846777897163456660) (lf 130307497435301) (lf 3441021)) (node (lf 121506572230805) (lf 106115557138605) (lf 8855504637150434525356) (lf 121506572230805)) (node (lf 88255274414894044026257412) (lf 1044953874296242312) (lf 70926889394241) (lf 88255274414894044026257412))) (node (node (lf 92919001391241) (lf 11745452199) (lf 68725987057741) (lf 3424597)) (node (lf 6641530511650192507012) (lf 4362543129) (lf 7047258153) (lf 94568469331996)) (node (lf 1318945) (lf 4228341791) (lf 111225898279994892218925104) (lf 1318945)) (node (lf 8412526040113757855906) (lf 1712209) (lf 3227913) (lf 8412526040113757855906))) (node (node (lf 11678236816) (lf 62126769446953) (lf 9298167940976811278492) (lf 3490145)) (node (lf 84628054252196339615170568) (lf 104466222637226) (lf 7315742763) (lf 105564659515436)) (node (lf 123705863954589) (lf 869299194036617376) (lf 679987) (lf 123705863954589)) (node (lf 26940786647049) (lf 102762974726248130400632900) (lf 3473693) (lf 26940786647049)))) (node (node (node (lf 10872832132) (lf 10994736881380318601250) (lf 5973385289) (lf 3506485)) (node (lf 46731190509587) (lf 417827) (lf 1013430876934635680) (lf 3506545)) (node (lf 102815008792731) (lf 33538661785629) (lf 139104396091627) (lf 131954281152576)) (node (lf 24741763391523) (lf 598087) (lf 114852675792889672658419772) (lf 24741763391523))) (node (node (lf 22541666164741) (lf 6936768500368374268044) (lf 1794139) (lf 3178821)) (node (lf 99516339626131) (lf 103366241058964) (lf 129757741613220) (lf 3383707)) (node (lf 8117414157133615890572) (lf 139101174472877) (lf 7584211051) (lf 8117414157133615890572)) (node (lf 99517413499043) (lf 1925339) (lf 3195139) (lf 99517413499043))) (node (node (lf 900803498022609028) (lf 16040452263) (lf 123709890978005) (lf 3359063)) (node (lf 2080579607) (lf 12953526453) (lf 62129453998121) (lf 116558702215196)) (node (lf 53330676293663) (lf 105565935485086) (lf 8892402629997261095088) (lf 53330676293663)) (node (lf 8412526040113757855876) (lf 62127843385361) (lf 3260687) (lf 8412526040113757855876))) (node (node (lf 2214731785) (lf 91882494649641645491191824) (lf 6376087583) (lf 3424613)) (node (lf 88520954912905) (lf 1548349) (lf 16040943787) (lf 1409068)) (node (lf 106113677893785) (lf 55530505183301) (lf 8389566517) (lf 106113677893785)) (node (lf 89464347790445215167578120) (lf 102762974726248130400518164) (lf 3375401) (lf 89464347790445215167578120)))) (node (node (node (lf 2483101701) (lf 129204227498147) (lf 5973286937) (lf 3473719)) (node (lf 46731190542357) (lf 93089501971846011145191444) (lf 1876069) (lf 3539315)) (node (lf 120409073868947) (lf 106115557187765) (lf 139104127639725) (lf 138552693194836)) (node (lf 29140078370853) (lf 99135754527523827993837576) (lf 114852675792886373586534460) (lf 29140078370853))) (node (node (lf 40133852274697) (lf 7449485359) (lf 122060556427418) (lf 3457353)) (node (lf 117108525703317) (lf 1396149973103820822) (lf 1612349146718289990) (lf 94568200896536)) (node (lf 6375596055) (lf 139100905971869) (lf 16040935598) (lf 6375596055)) (node (lf 95119098552453) (lf 7315496973) (lf 3350935) (lf 95119098552453))) (node (node (lf 42334217805837) (lf 35737416622121) (lf 123709890928845) (lf 3490135)) (node (lf 253975) (lf 12953526425) (lf 15638241449) (lf 98967321215016)) (node (lf 53328528777233) (lf 70922862583857) (lf 958563) (lf 53328528777233)) (node (lf 335911) (lf 1008921229187940496) (lf 3375385) (lf 335911))) (node (node (lf 11879456905) (lf 132503030849705) (lf 1843297) (lf 3359079)) (node (lf 119307817394313) (lf 68723839311931) (lf 68726792478821) (lf 125356405981236)) (node (lf 123705863905425) (lf 55531042086981) (lf 1908953) (lf 123705863905425)) (node (lf 101716705222821) (lf 120960776315076) (lf 3522857) (lf 101716705222821)))) (node (node (node (lf 10000343173) (lf 1053944579064430763) (lf 15101272277) (lf 3522875)) (node (lf 29139004465157) (lf 93091568025196665124454420) (lf 107598678058756990325784612) (lf 3219847)) (node (lf 85837127663781805736280084) (lf 139100906021045) (lf 139104127590605) (lf 1867876)) (node (lf 55528894308389) (lf 128106595131529) (lf 16980345020) (lf 55528894308389))) (node (node (lf 9740205143287027277828) (lf 11879702699) (lf 68725718605853) (lf 3244363)) (node (lf 99516339626117) (lf 4362543157) (lf 1612349146315407398) (lf 116558433779736)) (node (lf 12819095707) (lf 4362592315) (lf 70926084202545) (lf 12819095707)) (node (lf 125905424130181) (lf 15906480325) (lf 3547567) (lf 125905424130181))) (node (node (lf 148437157003280) (lf 26941055115281) (lf 121510330736797) (lf 3342687)) (node (lf 1253401) (lf 94902964506261946789871642) (lf 15638012073) (lf 138549740404776)) (node (lf 53330676293657) (lf 96718788228421268019740704) (lf 1007699) (lf 53330676293657)) (node (lf 11678310562) (lf 6107603027) (lf 3490073) (lf 11678310562))) (node (node (lf 1204243) (lf 106114751766673) (lf 70925010329681) (lf 3539303)) (node (lf 7969822186296669536392) (lf 33539064438813) (lf 62129722662957) (lf 109963645616186)) (node (lf 8265006124671490523280) (lf 125908377215173) (lf 8389615723) (lf 8265006124671490523280)) (node (lf 6789194545579406164104) (lf 5973270551) (lf 3457325) (lf 6789194545579406164104))))) (node (node (node (node (lf 1204357) (lf 8560118009301034107016) (lf 1540282755513368598) (lf 3391797)) (node (lf 15944596496403) (lf 3959857203) (lf 123709622460577) (lf 3408241)) (node (lf 32437539397651) (lf 35738221912093) (lf 59930162339885) (lf 116561118134336)) (node (lf 11476983971) (lf 954875284611965060) (lf 2072701) (lf 11476983971))) (node (node (lf 13221666949) (lf 103915728511147) (lf 123709622395033) (lf 3440961)) (node (lf 86321931657363) (lf 103366442524836) (lf 129757943210180) (lf 3473789)) (node (lf 121508719730829) (lf 106115557138589) (lf 9298240007368015970476) (lf 121508719730829)) (node (lf 95119098552483) (lf 1044953874766045320) (lf 70926084087873) (lf 95119098552483))) (node (node (lf 110512261177481) (lf 12819226795) (lf 68725987057693) (lf 3473749)) (node (lf 7822122132367603810436) (lf 3825541145) (lf 7584161865) (lf 98966515908636)) (node (lf 18144022470681) (lf 11732417495893935505438) (lf 132507192107217) (lf 18144022470681)) (node (lf 8412490009117514285188) (lf 62127843418185) (lf 3162383) (lf 8412490009117514285188))) (node (node (lf 1187857) (lf 62125695639569) (lf 1826911) (lf 3514795)) (node (lf 84628054252200188107210760) (lf 104466222637210) (lf 8255299691) (lf 116559775957036)) (node (lf 106113677910169) (lf 869298094524989600) (lf 13651140117477859147826) (lf 106113677910169)) (node (lf 57727112224777) (lf 102762089264516544363790356) (lf 3490077) (lf 57727112224777)))) (node (node (node (lf 1089541) (lf 96218878664867) (lf 5973385241) (lf 3522869)) (node (lf 46732801122323) (lf 417811) (lf 827491) (lf 3539313)) (node (lf 102814874558611) (lf 68723570810925) (lf 132507057873069) (lf 1572928)) (node (lf 29139809902627) (lf 1646665) (lf 114852675792889672658288700) (lf 29139809902627))) (node (node (lf 40133852209157) (lf 8707709976289488486564) (lf 6376104027) (lf 3375433)) (node (lf 117108525670547) (lf 4228325415) (lf 7449944163) (lf 3342721)) (node (lf 1302559) (lf 139101174472861) (lf 7584210991) (lf 1302559)) (node (lf 125905692565667) (lf 15705260236) (lf 3227907) (lf 125905692565667))) (node (node (lf 900812294115631236) (lf 16040583343) (lf 139103053766869) (lf 3408215)) (node (lf 204823) (lf 12416622761) (lf 16175145189) (lf 123155772080156)) (node (lf 18143888220177) (lf 105015844126878) (lf 1085498367650955440) (lf 18143888220177)) (node (lf 1368103) (lf 132506252353737) (lf 3326223) (lf 1368103))) (node (node (lf 3288473609) (lf 97318524526761) (lf 1576312652513886238) (lf 3457381)) (node (lf 101715631349909) (lf 35738222026805) (lf 130857723322538) (lf 102266661453876)) (node (lf 123705863938201) (lf 55531042054213) (lf 7852564565) (lf 123705863938201)) (node (lf 89464347826474012186542088) (lf 121510599237829) (lf 3408169) (lf 89464347826474012186542088)))) (node (node (node (lf 4630585349) (lf 129205167038635) (lf 53332287332425) (lf 3506487)) (node (lf 29138736029701) (lf 93091568025198314593337380) (lf 59930162274341) (lf 3252619)) (node (lf 981871590655615122) (lf 106115557187757) (lf 139104396091621) (lf 1736788)) (node (lf 24741763391493) (lf 99135754527527676485877768) (lf 139104127525053) (lf 24741763391493))) (node (node (lf 40134926016521) (lf 4228243499) (lf 1810525) (lf 3490121)) (node (lf 99516071190661) (lf 1396146674166186006) (lf 1612349146718289958) (lf 98966247473176)) (node (lf 6375858207) (lf 139100905906333) (lf 1974385) (lf 6375858207)) (node (lf 125905692598437) (lf 14027432133) (lf 3449251) (lf 125905692598437))) (node (node (lf 95118293082253) (lf 62125695688745) (lf 139103322218709) (lf 3539287)) (node (lf 87421443301523) (lf 12416524441) (lf 16175145161) (lf 102265856147496)) (node (lf 53330676293661) (lf 96716463925156082222497824) (lf 958547) (lf 53330676293661)) (node (lf 319523) (lf 1080978823225868432) (lf 3408153) (lf 319523))) (node (node (lf 14026940553) (lf 106114751766697) (lf 53332690051153) (lf 3408231)) (node (lf 6789122479188201341064) (lf 33539064504365) (lf 59930565189677) (lf 131953475846196)) (node (lf 123708011454617) (lf 11953868503918762827780) (lf 1908921) (lf 123708011454617)) (node (lf 97318121808009) (lf 120960776315028) (lf 3195179) (lf 97318121808009)))) (node (node (node (lf 11074084997) (lf 59926672416781) (lf 14564368585) (lf 3277119)) (node (lf 46731190509573) (lf 93091568025198314593222676) (lf 107598678076771388835266596) (lf 3375485)) (node (lf 85837127663781805736280076) (lf 103916399599773) (lf 139104127590573) (lf 1966192)) (node (lf 55528088969221) (lf 119311039013001) (lf 139104060407996) (lf 55528088969221))) (node (node (lf 9740205152083120300036) (lf 11879702695) (lf 53332555767885) (lf 3342667)) (node (lf 117108525670533) (lf 3825639465) (lf 1908841) (lf 138548666662936)) (node (lf 12819095703) (lf 4362592303) (lf 62129856716849) (lf 12819095703)) (node (lf 125906229502117) (lf 13758931085) (lf 3383707) (lf 125906229502117))) (node (node (lf 1302673) (lf 62125695672361) (lf 139103053717661) (lf 3375457)) (node (lf 18143619751945) (lf 94905178124558541550665770) (lf 1925227) (lf 1376296)) (node (lf 53330676293649) (lf 96718788228420168508112928) (lf 1007667) (lf 53330676293649)) (node (lf 1384489) (lf 745555) (lf 3522841) (lf 1384489))) (node (node (lf 1543675923) (lf 106114751733905) (lf 106390194929471084095537232) (lf 3211631)) (node (lf 7969822190145161576584) (lf 68723570860061) (lf 68727060930637) (lf 116560715481146)) (node (lf 1335331) (lf 117111478853765) (lf 8389615707) (lf 1335331)) (node (lf 8560118009301034123428) (lf 6375923735) (lf 3522861) (lf 8560118009301034123428))))) (node (node (node (node (lf 1335429) (lf 1400875) (lf 1777753) (lf 3424565)) (node (lf 29138736029715) (lf 3557187603) (lf 1013431976714764448) (lf 3457393)) (node (lf 10404369013426501148690) (lf 68723839311917) (lf 68726792233005) (lf 123158187999296)) (node (lf 93469629776035) (lf 1026932878649892996) (lf 68727731888189) (lf 93469629776035))) (node (node (lf 13221798021) (lf 130304007577771) (lf 15101272217) (lf 3522881)) (node (lf 99516071190675) (lf 103366442524820) (lf 129757943210148) (lf 3506557)) (node (lf 8117288054694580748428) (lf 139101174472885) (lf 9298240007367613317292) (lf 8117288054694580748428)) (node (lf 99517145063587) (lf 181426532859980) (lf 1729453182927241280) (lf 99517145063587))) (node (node (lf 110512261243017) (lf 16040452267) (lf 68725718556701) (lf 3490133)) (node (lf 1237015) (lf 106115288703145) (lf 7584161833) (lf 102265050841116)) (node (lf 35736342749209) (lf 106115691405487) (lf 1085498367919587536) (lf 35736342749209)) (node (lf 8412526037914533249156) (lf 62128917192777) (lf 3211535) (lf 8412526037914533249156))) (node (node (lf 1140957193) (lf 62126769446929) (lf 6510338139) (lf 3375461)) (node (lf 84628054252200188107194376) (lf 103366643761306) (lf 16040960235) (lf 123156845821996)) (node (lf 123705863954585) (lf 1613893) (lf 8389566565) (lf 123705863954585)) (node (lf 89462576903014139050622984) (lf 102762974726248130400632852) (lf 3359011) (lf 89462576903014139050622984)))) (node (node (node (lf 872488965) (lf 102816082665643) (lf 6510288969) (lf 3359031)) (node (lf 15944596496389) (lf 1482805) (lf 876643) (lf 3359091)) (node (lf 120409073885339) (lf 68723570810909) (lf 139104127639781) (lf 1638472)) (node (lf 55528088969251) (lf 99135754527527676485877828) (lf 114852675792889672121417788) (lf 55528088969251))) (node (node (lf 40134925950981) (lf 8707655931444491223180) (lf 14967087323) (lf 3408201)) (node (lf 117110136283283) (lf 3825524759) (lf 7047241799) (lf 85772107743256)) (node (lf 4228128799) (lf 103915996946589) (lf 1648379043718709294) (lf 4228128799)) (node (lf 125906229436579) (lf 6241755205) (lf 3252619) (lf 125906229436579))) (node (node (lf 24740957921293) (lf 1450033) (lf 121510733455517) (lf 3424599)) (node (lf 2080563219) (lf 12416622745) (lf 132506789388457) (lf 138548935098396)) (node (lf 35736342732825) (lf 1581121) (lf 1085497268139327664) (lf 35736342732825)) (node (lf 2751782947) (lf 132505178546321) (lf 3178773) (lf 2751782947))) (node (node (lf 5435957257) (lf 106114751783085) (lf 123710025195679) (lf 3506533)) (node (lf 101715094446217) (lf 35738222026797) (lf 1941613) (lf 109963242962996)) (node (lf 106113677893777) (lf 46734143692805) (lf 7852564533) (lf 106113677893777)) (node (lf 89464347826477860678582280) (lf 119311307415701) (lf 3424553) (lf 89464347826477860678582280)))) (node (node (node (lf 2483200005) (lf 129205167022243) (lf 53332287332377) (lf 3522871)) (node (lf 46730922074117) (lf 93091568025198314593337364) (lf 107598678076773038304280644) (lf 3449251)) (node (lf 1286173) (lf 103916399665325) (lf 132507057823917) (lf 1835104)) (node (lf 55528357437477) (lf 128107132035269) (lf 16980476124) (lf 55528357437477))) (node (node (lf 40134926082057) (lf 7449468967) (lf 53332555817045) (lf 3539273)) (node (lf 117108257235077) (lf 1396149973103722518) (lf 1612345847780524070) (lf 102264782405656)) (node (lf 10805829783) (lf 9298023808194401697948) (lf 70926084202605) (lf 10805829783)) (node (lf 99517145063557) (lf 15906513101) (lf 3482023) (lf 99517145063557))) (node (node (lf 918820095555379332) (lf 62126769446959) (lf 123709890928797) (lf 3211615)) (node (lf 10604445847) (lf 864792845361676440) (lf 16175145129) (lf 105564391079976)) (node (lf 35736342700049) (lf 96718788228421268288241712) (lf 958515) (lf 35736342700049)) (node (lf 385063) (lf 1080987069898653840) (lf 3424537) (lf 385063))) (node (node (lf 11879587985) (lf 97318390276241) (lf 70925010329693) (lf 3457383)) (node (lf 7969714099905612644488) (lf 33539064504349) (lf 68726792478765) (lf 1474612)) (node (lf 8264866511433774596240) (lf 117111747322053) (lf 1777849) (lf 8264866511433774596240)) (node (lf 101716168319113) (lf 118761551593620) (lf 3244331) (lf 101716168319113)))) (node (node (node (lf 13221568645) (lf 90671650296583557193433100) (lf 119311307448473) (lf 3350935)) (node (lf 46732801187861) (lf 103916265447589) (lf 130307766132933) (lf 3391869)) (node (lf 85837127663781805736230924) (lf 139100906021037) (lf 130307497500845) (lf 2064508)) (node (lf 55528894341157) (lf 1044953874766045380) (lf 70926889525345) (lf 55528894341157))) (node (node (lf 92919001325701) (lf 12819243183) (lf 68725987057749) (lf 3375445)) (node (lf 117110136348821) (lf 3825639449) (lf 7584161893) (lf 1245208)) (node (lf 14966579351) (lf 4362592287) (lf 70926084186161) (lf 14966579351)) (node (lf 125906229436549) (lf 15906611405) (lf 3178761) (lf 125906229436549))) (node (node (lf 1433745) (lf 62126769446957) (lf 9298167940976811344076) (lf 3408225)) (node (lf 84626873552489231146975240) (lf 94905178124558541550665754) (lf 7449976939) (lf 98967589650476)) (node (lf 88521357631641) (lf 869299194305118384) (lf 811091) (lf 88521357631641)) (node (lf 22542605918217) (lf 679955) (lf 3277083) (lf 22542605918217))) (node (node (lf 10403094675) (lf 132504104607913) (lf 106389051217826615441096736) (lf 3285391)) (node (lf 7969822190145161560200) (lf 35738221977645) (lf 68727060930605) (lf 138550948364346)) (node (lf 87650737709102135901454371) (lf 125907571875973) (lf 8389615675) (lf 87650737709102135901454371)) (node (lf 8560081976655523119240) (lf 1540282755513466950) (lf 3178801) (lf 8560081976655523119240))))) (node (node (node (node (lf 1335443) (lf 32438613270563) (lf 6510288981) (lf 3473717)) (node (lf 29139004465171) (lf 483379) (lf 1013431976446263456) (lf 3482023)) (node (lf 87421711769747) (lf 68723839311901) (lf 132507057873125) (lf 125357211287616)) (node (lf 1351717) (lf 1026937276964839556) (lf 114852675792889672658419804) (lf 1351717))) (node (node (lf 1122313) (lf 130304812916909) (lf 14564270233) (lf 3547567)) (node (lf 117108257235091) (lf 101167217803412) (lf 127558718357668) (lf 3539325)) (node (lf 8117414157133615939732) (lf 106115557073053) (lf 1957999) (lf 8117414157133615939732)) (node (lf 125905424130211) (lf 1925325) (lf 3162371) (lf 125905424130211))) (node (node (lf 756688309946753156) (lf 12819226791) (lf 68725718491165) (lf 3539285)) (node (lf 1677910035) (lf 106115288703129) (lf 7047028777) (lf 105563585773596)) (node (lf 53328528793625) (lf 106115691405471) (lf 1085498367919587504) (lf 53328528793625)) (node (lf 8412526040113556504708) (lf 53331750363153) (lf 3244303) (lf 8412526040113556504708))) (node (node (lf 3288473613) (lf 91882494582086001678942224) (lf 6510338079) (lf 3391845)) (node (lf 119307280507017) (lf 104466155389082) (lf 15906726059) (lf 138550008840236)) (node (lf 88521223381137) (lf 46734412161093) (lf 8389566549) (lf 88521223381137)) (node (lf 89464347826477860678582308) (lf 102762974708232082422267924) (lf 3178789) (lf 89464347826477860678582308)))) (node (node (node (lf 1409359877) (lf 102815948431523) (lf 6510288921) (lf 3408183)) (node (lf 29139004497941) (lf 31339638464533) (lf 811043) (lf 3391859)) (node (lf 120409073901723) (lf 68723570745373) (lf 130307900350637) (lf 125358553464916)) (node (lf 55528894275619) (lf 99135754491495030974873608) (lf 114852565098911132447113276) (lf 55528894275619))) (node (node (lf 22541666230281) (lf 4228259887) (lf 14832853147) (lf 3424585)) (node (lf 99516339658901) (lf 1396149973103820838) (lf 7047012391) (lf 92369177608216)) (node (lf 4228112407) (lf 139100905971885) (lf 16108085422) (lf 4228112407)) (node (lf 99517413531813) (lf 7315497029) (lf 3326211) (lf 99517413531813))) (node (node (lf 24740957888517) (lf 26941189365801) (lf 139103053766813) (lf 3473751)) (node (lf 188435) (lf 12953526441) (lf 15638241481) (lf 1277980)) (node (lf 53328528777241) (lf 35738356260913) (lf 1007733) (lf 53328528777241)) (node (lf 3154452519) (lf 132506252353681) (lf 3326229) (lf 3154452519))) (node (node (lf 10805715081) (lf 106114751783081) (lf 14967062686) (lf 3539301)) (node (lf 119307280490633) (lf 35738222026781) (lf 68727060930667) (lf 116560312827956)) (node (lf 106113677861009) (lf 55530236715013) (lf 7852433461) (lf 106113677861009)) (node (lf 97318121824421) (lf 121510330671253) (lf 3457321) (lf 97318121824421)))) (node (node (node (lf 4630814725) (lf 1053937981860438178) (lf 48933972287513) (lf 3359035)) (node (lf 46732801155093) (lf 93091568007182266614972436) (lf 107598678076773038304280612) (lf 3187075)) (node (lf 51129505521677) (lf 103916399665309) (lf 139104396091565) (lf 131956697071716)) (node (lf 29139809902597) (lf 114912455598217) (lf 16980476092) (lf 29139809902597))) (node (node (lf 9740061028098951421956) (lf 7449600047) (lf 68725987057755) (lf 3195211)) (node (lf 117110136316053) (lf 1515577) (lf 1612349146718060582) (lf 105563317338136)) (node (lf 12819112095) (lf 1564735) (lf 70926084202577) (lf 12819112095)) (node (lf 125906229469349) (lf 14832738501) (lf 3514795) (lf 125906229469349))) (node (node (lf 918828891648401540) (lf 35737416605737) (lf 139103053717709) (lf 3244383)) (node (lf 10604437650) (lf 67624193466427) (lf 132506789159081) (lf 116559507521576)) (node (lf 53328528744465) (lf 96718788228421268288241696) (lf 1007715) (lf 53328528744465)) (node (lf 96218610196643) (lf 696403) (lf 3473689) (lf 96218610196643))) (node (node (lf 14027071633) (lf 132503030833321) (lf 53332690051105) (lf 3506535)) (node (lf 7969822190145161576596) (lf 68723570860085) (lf 68727060930661) (lf 105565599039546)) (node (lf 8265006124671624773784) (lf 125907840344261) (lf 15571026104) (lf 8265006124671624773784)) (node (lf 128104984289417) (lf 120960574849172) (lf 3375405) (lf 128104984289417)))) (node (node (node (lf 11074117765) (lf 90673421238059478307651620) (lf 14564368537) (lf 3375425)) (node (lf 46732801122309) (lf 103916265447573) (lf 128108474179749) (lf 3416479)) (node (lf 103914386186389) (lf 139100906021021) (lf 139104127393965) (lf 103914386186389)) (node (lf 55528894275589) (lf 972891882211803272) (lf 70926889525313) (lf 55528894275589))) (node (node (lf 110512261111941) (lf 16040468655) (lf 53332555767837) (lf 3391829)) (node (lf 117110136283269) (lf 4362543145) (lf 7047258185) (lf 92369446043676)) (node (lf 14966841503) (lf 4228341807) (lf 111225344864161882050265136) (lf 14966841503)) (node (lf 6641602578041397330052) (lf 15906480269) (lf 3211529) (lf 6641602578041397330052))) (node (node (lf 1433759) (lf 35737416572945) (lf 8265136760400524181660) (lf 3440993)) (node (lf 84628054252200188107210772) (lf 855787295844155546) (lf 8255283307) (lf 102266124582956)) (node (lf 106113677910173) (lf 869299194305118368) (lf 811059) (lf 106113677910173)) (node (lf 26940786663433) (lf 1744981) (lf 3391773) (lf 26940786663433))) (node (node (lf 84672462880915) (lf 132503030800529) (lf 106390194929471083827036192) (lf 3342703)) (node (lf 1269787) (lf 35738221977629) (lf 68726792429645) (lf 1523770)) (node (lf 11208532131) (lf 125908377247941) (lf 8255266875) (lf 11208532131)) (node (lf 8560118005452542083208) (lf 1540282755513466902) (lf 3326257) (lf 8560118005452542083208))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xcf41ff85610561 0x12ca38fc0d108ce 0xfa2390c1d50a56 0x10021f1c3e30aa6) (w 0x180a1f4c0cb081e 0x183415847238d3e 0xf3c13f854a8e4b 0x18162d986048e4f)) (q (w 0x18e2394c4530b29 0x41d285ab0d26 0x1cb634f863e8e57 0x19aa312c5b90c49) (w 0x1cc6303872f8d0e 0x16ae00085ad0b55 0x1642d486990b89 0x40c08085ad8002))) (q (q (w 0x40608e8119009e 0x1832081c6950c45 0x1cd630f87338d52 0x95c0e88353055e) (w 0x1aa43384737857e 0x12cc39dc6650e73 0x122c0ca81d1092e 0x1cfe34f869c8e7b)) (q (w 0x109424347418c42 0x16dc322474382e2 0x1d1e0cc82928e8b 0x12923a4c5150949) (w 0x1d223a5c5150376 0x60c0ec47498996 0xc2c0ce82928307 0x1d3e0c882928e9b)))) (q (q (q (w 0x16c602c85b10b95 0xaa22e5c2870565 0x1a5c2de4751817a 0xee02c803b0b86) (w 0x1822dec68d0ac5 0x11142c5417182e2 0x1d4e3a286088d1b 0x180c3aac69f0ba5)) (q (w 0x182a3abc0e10c07 0x5341ad460b8b72 0x18562dc86148eb3 0x1a0a3adc0ad0549) (w 0x1a7c32e46838e7e 0x198c330469d8d3a 0x1d763a0835a8cc3 0x1fa3afc45307e5))) (q (q (w 0x165a3b0c0ff018a 0x116c2cc47638a26 0x1d7e20c875e8ecb 0x10643b3c45507e5) (w 0x1dae1b283f48ed3 0x18da3b6c62506b5 0x1641d285c50d32 0x183435485d08edf)) (q (w 0x1a023b9c0df0ee3 0x1ccc2f447758d52 0x1de619c87368eef 0xb2c3bdc4d10aed) (w 0x108c0b980fa8efb 0x19a634a86688847 0x10c23bfc3210545 0x1a642f9443188da))))) (q (q (q (q (w 0x107405380f88be7 0x1e063918620883b 0x146c2cb47838522 0x1e1e05282a48f0b) (w 0x17862fc86870bc1 0x197a3c4c3d707cd 0xecc1c3465f8b66 0x165a1c3c3a30742)) (q (w 0x694151478b8a2e 0x199e34f86668f1b 0x15da2fcc6870bf1 0x16d4303478f884e) (w 0x8f409b80608f23 0x1a9633186a4847b 0x1e4e33586870c85 0x1523cac34700c1))) (q (q (w 0xefe114822b077e 0x3ea3cbc7310931 0xf523ccc173084a 0x1e6e1d183a106ea) (w 0x129a02ac3bb00a9 0x1a1c35143bb86f2 0x1e6e3cd83868f3b 0x162a39dc73b0931)) (q (w 0x15bc387479f8afa 0xddc1ea470f8ada 0x15da1eac3a10746 0xcbc15147a1884a) (w 0xee41db85948f47 0x1e9e28984a48f4b 0x1e061ad87810535 0x12922efc69f0bbd)))) (q (q (q (w 0xaa23d4c1bb0a36 0x1823d5c32f0352 0x15ac37847ad8486 0xb8a387c70f0dde) (w 0x15a438847af866e 0x2c407c47b18ade 0x1ed63a983e68f67 0x19c23d9c41f0f65)) (q (w 0x5fc10146718eea 0x1384104417f8402 0x1e3a10ec21d0442 0xb9a270c2d309b2) (w 0x1eb208fc2e1023e 0x4de17182e5026e 0x7e21a2c3450f29 0x6dc15347758346))) (q (q (w 0xd6c2aa87828f2b 0x16dc2f147818f02 0x178e31b83a48b6f 0x162a31bc3790945) (w 0xae43c047838ab6 0x9cc3ba47ad85fe 0x190634a86408eeb 0x8fc10047b78d42)) (q (w 0x1cc414947b98492 0x1b41c647318932 0xf5c1ff47bb8722 0x5dc02d81788f7b) (w 0x5e6245849682ef 0x1efe14182eb0525 0x1f0603a823f00c1 0x1a6a3e1c27100c1)))))) (q (q (q (q (q (w 0xe0425347c58e66 0xc942cc47c78372 0x169c34b85cc8f93 0x7fa2e6c0010142) (w 0x186a3e5c4d10372 0xa8a30dc5c90cfa 0x10bc08947cd8622 0xc2c149411380fa)) (q (w 0x140e4442f8ad2 0x1aa432441c18382 0x5643ae85888393 0x131c0f546498b42) (w 0x7440f347cf83a2 0x1d041aa47d18982 0x1d062be83390b12 0x1d023e9c48b0929))) (q (q (w 0x1f5612e84fd0b3e 0xe4a3ebc1d1055d 0x5c2264c4c9078a 0x40c2ea416582ca) (w 0x176633185d882e3 0xaba3ecc4a50e31 0xd523edc1cf067e 0x25c1f347dd85da)) (q (w 0x1c5421284888fbf 0x5040a681530d7a 0x104c1b583e28fc3 0x12ec24584988fc7) (w 0x1f8a3f2c6e9033a 0x56406f47e3887e 0x11dc06f47e7882a 0xf8423983fc88ef)))) (q (q (q (w 0x199c2f54473871a 0x18fe3aa863e8fd3 0x1d562f786870bad 0xe923f5c14d06ad) (w 0xbbc3f546398c72 0x40e08185ec8fd7 0x7443eb877703d9 0xa8a3bbc2870672)) (q (w 0x17b23f6c1b7058a 0x8e410c47ef8d2a 0x16cc2f687d08473 0x16d62da85ee8b67) (w 0x16ee2dd80cb0e49 0x176a2e2c5c500b1 0x1a542ea45b98b72 0x176e3ce866a8bab))) (q (q (w 0x9b613c826d00c1 0x9e626383890969 0x1c6216fc10905bd 0x32c15845ed89ee) (w 0x1a0e34185408cd7 0x17b438d47258b12 0x1c622f6c4d509a2 0x6a43bf479d8332)) (q (w 0x1ede3db83e48fe3 0x17ba3f9c5670b1e 0xdac3e945ef8f22 0x1f4e21e87148f23) (w 0x1fd60cc8281052d 0x16b23a0c2f10e81 0x10ba3fbc0c9018e 0x15641f247f98502))))) (q (q (q (q (w 0x1ff621085768ff7 0x1cd433547ff89a6 0xce414383531003 0x10f41f243538582) (w 0x123c39548038ace 0x14a43954805891a 0x201425a84b103a6 0xe82403c4c306da)) (q (w 0x202621384d9008a 0x1252405c3170545 0x10241b583e70f26 0x176c24b480d87ae) (w 0x15942ad855f0b1e 0x1e7e17b879e8ab7 0x1f7a407c2cf0aed 0xbac14a47df8ade))) (q (q (w 0x183415942838506 0x1fa424b460d8d52 0x1fa624584c10fa2 0x2046071817106b5) (w 0xaa2409c3150551 0x1cd41ab4815865a 0xa5430180dc902f 0x180e2aa878281bb)) (q (w 0x1c2a1d2c63b0749 0xbfc385463b8602 0xdac38c47838d9e 0x206e26a85769033) (w 0xa9a40ec75307c9 0x3a4024481f8596 0xa82410c06f0032 0x197c32642a18596)))) (q (q (q (w 0x197e0e4862a8c9b 0x22e0c6930b81 0xff22d3c6970b4e 0x802349c3db08ca) (w 0x85a411c27f0086 0x13f438b482589d2 0x1a942c847178a02 0x15f416d46458c8a)) (q (w 0x1a961b2839c85b7 0x15341de84e50755 0xf5c1f248278a96 0xa5c2f781e69053) (w 0x172633e85c89057 0xd0e1a1861b00b1 0x3d2129c25304c6 0x16c1a540f5804e))) (q (q (w 0x9cc1b1434b80ba 0x19f610982e08c37 0x16f2416c7b70b15 0x1d411e45bd8d52) (w 0x8f6354861680eb 0x230bc6270c31 0x172402c45a98b52 0xf5c06583fe8b93)) (q (w 0x44e090811287ff 0x60a090c2451049 0xb443cc41838482 0x9162b4879e8483) (w 0x1d3226bc4d71045 0x102c1ff46198aca 0x1cf6260873c87ff 0x1f523a6c2ed0ef1))))))) (q (q (q (q (q (q (w 0xafc3bb4779860a 0x1e662b5880c8eef 0x94a3cfc56d0fc9 0xbe4080425384c2) (w 0x1f561b388068203 0x162000c5af0001 0x170c02c45af8b8e 0x5f62f2817c80b3)) (q (w 0x158a2e1c68f0ac5 0x1aa40be45638d22 0x171e343863082fb 0x1a122f2c6870ce9) (w 0x198c31946318d0e 0x194633186508c67 0x18ba2e1c69f0b85 0x189c2fd462f8d2a))) (q (q (w 0x17c631385f08bf7 0x16a202cc69700b1 0x1a642f145a98d32 0x173e30e85ce8bc7) (w 0x22ffc61d0bfd 0xa1c3a640018c3a 0x189e26985768c3b 0x221eac3d50f35)) (q (w 0xa0415746638222 0x1a1614082b08ceb 0x10c216fc2df00c1 0xb8a218c10f0892) (w 0xee41fb46638cc6 0x1c8c3074687877a 0xa0434282950d1f 0x1a5608582e28d23)))) (q (q (q (w 0x1a5e12a84ef0edd 0x1a660fe80ed03f5 0x1a7e19282c90549 0x73e14381cf055d) (w 0xa1c19c814d0e6d 0x1f2438146a985f2 0x1b2436b86b90d52 0x1bec37787110dc6)) (q (w 0x1b5e39987d68d53 0x1cde1aa86ef8c3e 0x1e6e143874d8672 0x1f9635886b504ae) (w 0xa1c3fb81cd055d 0xd401786f9039e 0x175406f80e50052 0xd5c30f86230e66))) (q (q (w 0x73e0b880e4839b 0x1be412b803506b6 0x5340e683390dbe 0x20043f541cd8122) (w 0xa1c403c3390df3 0x208e36986af101b 0x209617783030dbd 0x1294417c3b90705)) (q (w 0xbb43a64831894e 0x37a3a6c257050e 0x188c2ea88338196 0x53412b883586b6) (w 0x203436f48378122 0x203641187e5106e 0xa1c19c880106a9 0x1ab435f82571003))))) (q (q (q (q (w 0x203640686c10d8a 0x209436082ed0d89 0xafc16086ae85db 0x102c3cd86b49047) (w 0x102c358479b84ae 0x102c357479b8f36 0x208c40688230f36 0x1bca406c6a905da)) (q (w 0xaca379c7090592 0x32c143873303a2 0x1c043e486ec904b 0x20942e880e1006a) (w 0x100201ac0910196 0x1c72376c6130ca2 0x1f243754035806a 0x1b3237bc6f70dfa))) (q (q (w 0x1c0636186c70f92 0x1fa201ac6f7006a 0x1c1e38381950ad6 0x45c2a081e30441) (w 0xf0437983e304b6 0xe841d1851306ca 0x9c2768573070e 0x1c2412d870683c7)) (q (w 0x1c3c0ca817887c7 0x133c1f183250de2 0x78c2bb84bb09a6 0x199434080e101be) (w 0x13b42e885f70c7a 0x16542cc80cb104a 0x1bdc380871d0122 0x16643664035806a)))) (q (q (q (w 0x78e17486f705f2 0x1acc1f1c7c90d6d 0x78c01a45f78d76 0x78e3e486e0806b) (w 0x1b62378c6e70dba 0x1bce36886d50f92 0x1bcc161840b0069 0x1aa440685f70de2)) (q (w 0x73440086c4806b 0x95c17682c3080a 0x2440a688348bef 0xd4a378c2570586) (w 0x1bc436286cb02b2 0xbb420285f70842 0xc9437a45f784ae 0x1c74378c70b0b32))) (q (q (w 0x1cda2fbc6a90bee 0xce414382f904ae 0x1acc35683e31046 0xd42fb86bb0d6a) (w 0x175406587e687c7 0x1fac21086230dca 0x10141768339039a 0xb0c36080910dbe)) (q (w 0x1b9c36e86b103c6 0xd601a86a907c6 0x7361438823100d 0x1f2436a41e38d5e) (w 0x1b4c35f86d903c6 0x166201ac0350da2 0x1b0c36681e3865e 0x78c37541cd839a)))))) (q (q (q (q (q (w 0x1aca0e6c1cd0dfa 0x7360e686bb03c6 0x1f720f1c3310b31 0x1d3437543e384ae) (w 0xd441181e30dba 0x17de37783e2806b 0xa1c3a686f90d81 0xbb441187e50672)) (q (w 0x1ad43cd88368d53 0x1aa436286df0df6 0x1d32176c82305da 0x7c15446a99046) (w 0x7e19880b90252 0x1baa094c6a90dba 0xd41768129003e 0xa9201ac1cd003f))) (q (q (w 0xccc2cc41298152 0x7e00f8035039b 0x100201ac5c70bad 0xbb61eb80cb0712) (w 0x180200fc01f0e39 0x27414a86a98dae 0x1ae42b781cd0d5a 0x1ab619c82eb0502)) (q (w 0xce4357c5bb0c01 0x15bc04b82948d67 0x1b2437787ea8d6b 0x1ab40e686b30d6a) (w 0xce417582811046 0x1884391874e839b 0x1ac435c83e30ade 0x17dc37143e385d6)))) (q (q (q (w 0x7341f186b30d6a 0xa0441182eb0672 0x1abc14141cd8dfe 0x1aec37e80970672) (w 0xa040e687110f62 0x18d200fc823003e 0x13411041cd8be2 0x45c06f43e384b2)) (q (w 0x102c1eb80cb07ca 0x17de19586ce822f 0x5f6103848f02f9 0xacc07081df0441) (w 0xb0c20580cb022e 0xca437481910bee 0x17643a285f90e16 0x180430486070e66))) (q (q (w 0xa1c2b780970d6a 0x13b42cc82e90586 0x1af437887130b2a 0x1a3c14b401f803e) (w 0x7e00f86fe822f 0x77e1ff847707c9 0x77a23bc48b0969 0x18240e485d90e8a)) (q (w 0x32c1eb84150c02 0x7e00f871c83bf 0x16522fbc6610901 0x10ec1d2468f8a26) (w 0x10fc1f24435886a 0x1a2221dc4150122 0x1cb421d46898cc2 0x5640a686ca8d5b))))) (q (q (q (q (w 0x1ace0ca84968d63 0x165235cc6670c59 0xd9425346bb8a36 0x7c36d46bf87ce) (w 0xf6421583e4803f 0x51409880de87b3 0xf941d683e68263 0xc9419886c6828b)) (q (w 0x79c00881ec875b 0xbc0aa80e48857 0x2a405c80088d83 0x96c13086e08d87) (w 0x1b2628f83aa8d8f 0xe92365c52709d5 0x15642bf8581028a 0x15fe191835e828b))) (q (q (w 0x3260a380c901c5 0x16a20a3c32d0d9d 0x6ec3bf46cd8316 0x1b4e2ae84b48da3) (w 0x1a3236ac2870fb5 0x79a17dc57d05f6 0x16ba118c2350462 0x20a21a0c341067e)) (q (w 0x9843ac468d8816 0x1b7620587888db3 0xaca370c1290011 0xf5c1c480cb0dda) (w 0x133c3fe4417882e 0xf2c21084888dc7 0xf9c31f80e08dcb 0x1ace28086b28dcf)))) (q (q (q (w 0x64430385b50f9d 0xd9425146ed8e9e 0xa940d486c28ddf 0x1bac36f86c50546) (w 0xba41808305060e 0xcf419d85c4860b 0xff432f83928d87 0x121424484630782)) (q (w 0x1b163ae85908cbf 0x1b7e144828b0b51 0x65412d84f90fd1 0x16ac06687bc8de3) (w 0x3363b7863908ce 0x11a631c84690b5d 0x11a231cc2150309 0x100420183dd0b56))) (q (q (w 0xf6c1ee872a88d3 0xa404680e48de7 0x3960118384811b 0xfca37bc5e50c21) (w 0x20ca37cc4550162 0x1a3437dc6470b72 0x1b7c19e85c48dfb 0xbc3fb82b3056a)) (q (w 0x1ce42da872103da 0x7442e885d70e66 0x1ed414b470184c2 0x6bc18a82a28e0f) (w 0x1c3e01585ac8e13 0x1c1a388c27f0f85 0x73a009c0110026 0x24c3c0835b0022)))))))) (q (q (q (q (q (q (q (w 0x1c1e1658708839f 0x24422287b705f5 0xbc418242fb8ace 0xc0417886ea860b) (w 0xcf40a483568dd7 0x52439a86748293 0x1e9a384c2b9067a 0x1ce425a44cd899a)) (q (w 0x1cde165881a8e57 0xb2c3a6c4d90aed 0x120434485408eb3 0x1f44081835a8d13) (w 0x1d7616587948207 0xd663eb873506b1 0x1fb239ac14f01bd 0x6b41dd477f864a))) (q (q (w 0x1e5622985988f13 0x104c2d181530d11 0x37a209c43f078a 0x1a260a683e50c7e) (w 0x184a3c9c79307c1 0xe54072479b8e8a 0xfc43af83b5093a 0xb4424485770b2a)) (q (w 0x396229841902e6 0xf941fe872d0c95 0x1dc407047a787ae 0x61c15347b18566) (w 0x1d1e14087468f6f 0xa0404b81df0d69 0x1e9401283828f7b 0x14c23d2c4a3094a)))) (q (q (q (w 0x8fe2a68545047e 0x1f0e26584a30766 0x3e23edc32f0b2d 0x1f7605a83f5003a) (w 0x7e23f2c55d0961 0x1fde0c38027049a 0x1e8a400c0c501f5 0x1dcc3424807835e)) (q (w 0x11fe1e2847e8ee7 0x15142a681610f81 0x1f061b2849482c3 0x16f2406c4cb094d) (w 0x6ec153482389c6 0x19341fe4825816e 0x130c1c483928c9b 0x20ce330866c9053))) (q (q (w 0x20d626881b303f5 0x20de1eb80971005 0x1dbc41cc5790b11 0x20e241dc2550d2e) (w 0x8d4066483989de 0x13fc278819f031e 0x1a4c3dd84b1096a 0x122c1c487910932)) (q (w 0x1642066c36b097e 0x6640bc42358d06 0x10cc1f9417989ee 0x98420946838102) (w 0x20f62f286428827 0x20fe23384650edd 0x15da31ac76d0c69 0xd9c402476d8996))))) (q (q (q (q (w 0xf84067836d06cf 0x19042008693096a 0x1a6c35081c90e72 0x21061eb840d0712) (w 0x52419d815b0edd 0x15e4312835506b6 0x1c9434584370882 0x5262cf8541046a)) (q (w 0x3140a0808101e9 0xacc1ad829503da 0x1ccc312860b0be2 0x3d6140869b0d4e) (w 0x3320adc57b0b15 0x72439c85c70e5e 0x125435c838c819b 0x121c216882686ab))) (q (q (w 0x11c03780710dca 0xf2c1ce83a3003a 0x1b7c2e246258842 0xacc2af84b48d73) (w 0x194c32786150bca 0xacc37b84b4904f 0x209c20085610aba 0x158606584110712)) (q (w 0x162a37bc79b0565 0xe12421c2950d06 0x77407048458766 0x1dc63b8866a83bb) (w 0x1a5a423c72f0bad 0x11043b7469789f6 0x16242c888390af6 0x212602e80489073)))) (q (q (q (w 0x1ad2425c6030565 0x32c14080970eae 0xb2c37547578816 0x6c0244305860a) (w 0x5642d0835a8dd7 0x1dbc2828266909b 0x16442bc857b0d2e 0x141602c85fd0b16)) (q (w 0x99c2bc84f50b11 0x10dc220883b074a 0x16c402c85fd0a0a 0x99e2d0833b067a) (w 0x13d61c183a70f85 0x182282c6ef0719 0xb140fd415f82be 0x5b40af42c584fa))) (q (q (w 0xd943cb829a82bf 0x5b61f983f10102 0x4d407c457b88a6 0x18a41b9413581fa) (w 0x56a1b9c3af0b4e 0xcdc342415b8872 0xa1404282968c53 0xcb43a842858332)) (q (w 0x1bbe3fd85868d2f 0x31c14581dd0565 0x7761638786818f 0x3cc083816700c1) (w 0x7fa051c0a300fe 0x162a038c1fb00e2 0xa1c17887d70f8a 0xa2e2b38778820f)))))) (q (q (q (q (q (w 0x10e26c80430405 0xb1e26c80450405 0x203c381840b0d6d 0x12f425942f1880a) (w 0x203c38546b78916 0x91c0ba83608e07 0x30c00381d900be 0x30e15182a70646)) (q (w 0x152c12484e50a61 0xbec37f47518a9a 0xbee19183110d9e 0x1de6100817f03b1) (w 0x1e1e24584bd092d 0x1bd23cbc56509ee 0x90c10b47c3857a 0x1fee160870a8f8b))) (q (q (w 0x20ee1f980ad0011 0x19a43a286a10ddd 0x1bbe27b87970cda 0x20b2036c06d0075) (w 0xfc061482d8ace 0x106c16280430406 0x9f426c85770842 0xd7419181748087)) (q (w 0x17c12380c386c2 0x5d63a881d9079a 0x14c402f824b0185 0xe6c2a5854d09ca) (w 0x6940ba820109ae 0x1c2c38d827d0086 0x10e26c85770842 0xb0435e405f856e)))) (q (q (q (w 0x6d4150405f80be 0x5d61b286dc8187 0x244222864507c9 0xeb42cc424b8ace) (w 0x117a150c433087e 0xb1629081290752 0x30a1cdc421101d 0x13641cd40c38172)) (q (w 0x136420d85768737 0x1bbc38c43ad856e 0xa943f681870102 0x10f417d85670546) (w 0xe6c389871507ae 0x13641d682f10e16 0xbc6160805f056e 0xea4004812908bd))) (q (q (w 0xa8c29081a5036a 0xef43f6841b100e 0x1f2419285770b2e 0xbc4385839b0e3a) (w 0x17c29984d9056e 0xb1400442f18582 0xa8c01083bd034a 0x201c34f877f0b2e)) (q (w 0x167438e87c9064a 0x14cc15b87150ff6 0xbc42bb841b0842 0x17e02f82b709b2) (w 0xb1635e87c30d7a 0x1632178c57d0fe5 0x18aa17dc5910a9e 0x9c41443ad8e56))))) (q (q (q (q (w 0x93435082030c5e 0x117e26187250b12 0x135e2c485590801 0x148624c80810f6d) (w 0x110c240869d05f5 0xedc1c2454f829e 0xbea2c6c3f507e6 0xd9421984950bb6)) (q (w 0x1fda2c8c3f507e6 0xe4c3cb85410396 0x18bc3348631096a 0x1a6c35086a30e72) (w 0x11fa317c4f70916 0x11fe41f86f30c9a 0x153e1e2859d0a9d 0x1c12318c6510cd9))) (q (q (w 0x1622322c59d0b3e 0x1a84201858f08ea 0x11d633286690392 0x764002804902fd) (w 0x120c1e78361048e 0x15320bfc27d0ea2 0x1c9c1e7853109ca 0x80400d804900ba)) (q (w 0x6e13e817f03f6 0x5fe3dc86eb03f5 0x150c298875100ba 0x1cc3bc43cf89ca) (w 0x14c41d383d10907 0x174124817e89cb 0x5fe1e7854d09ca 0xed41e8805d0905)))) (q (q (q (w 0x1760bf85470a96 0xadc13e85770036 0x12620bfc4d5058a 0xdac2b582ed0c62) (w 0x11da1dac48b097e 0x1fec35e43cf897e 0x8c253417f82fe 0x12941f6882e88ef)) (q (w 0x6dc3ae8477094e 0x57a23bc4d10efa 0x57e1ae835f04de 0x15b40ce84f90f0d) (w 0x1c402481fe8907 0x14c62ae86be89cb 0x72439c87e50801 0x152e26183890a87))) (q (q (w 0xea433187c505c9 0x44608880070006 0xa4614885550535 0xa6e24584bf092d) (w 0x4a43c680c30011 0x12f424c40c38596 0x18c616287bc8abb 0xb7a326c56f01b2)) (q (w 0x1c42cd826b044a 0x1a340e5843303f6 0x61c399872d0566 0xa5c19b85d10ba6) (w 0x32c0ef87730fce 0x1c7436786ff0dd2 0xc0417f82eb05fa 0x1c2c0ac864d05d2))))))) (q (q (q (q (q (q (w 0x15bc06c82c509b2 0x7ee1408415012e 0xb142cc84330df9 0x1bec41b42df81b2) (w 0xb7c38e8415012e 0x25c2b780d9058a 0x1ba216fc2e9082a 0xba40fd830b0c36)) (q (w 0x19aa20ac2df0282 0x10cc19b868d0f36 0x105438e859902be 0xba416f814f0d9e) (w 0x25c2b780d9058a 0xb143de81fb0502 0x1a420fdc56f01b2 0x99c1fb80d10102))) (q (q (w 0x9941b284331072 0x5241aa82fb04aa 0x167427b848b0c5e 0x10341c484c3078a) (w 0xae4180856903b6 0x97441a86e884ab 0xc423f42df849a 0x52440884ef09f6)) (q (w 0x7540e982df039e 0x32c0ac85610396 0x13442bb841f0d7a 0xc0415c82550e32) (w 0xe2426183c50b3a 0x1ba20a4c569081a 0x13b427e84a50366 0x32c00a80a0839f)))) (q (q (q (w 0xa5414985cf00f6 0x1ccc30583a50566 0x110c21b84410af2 0x1c94340868b087a) (w 0x15a41408541046a 0x155c1d640158b3a 0xe24206845f071e 0x18c435e40a18b3a)) (q (w 0x8d61bc82c70e26 0x1c341e284c30141 0x80c0138365046a 0xb82050c56909a2) (w 0x1bfc3678053068a 0xba417b830d0452 0xe6c20c838280a7 0x14c0508715101e))) (q (q (w 0x1bd40e58183003a 0x9cc36888350406 0x129c25283b9039e 0x22050c4d10366) (w 0xfcc03080a703ae 0xefc19a84490862 0x106435e80410df2 0x1c341c184c30ac2)) (q (w 0x1af2114c01d0306 0xde416387130eae 0x80c01383ab0452 0x143c25383b9051a) (w 0x6cc25285150e36 0x8a638582b909a2 0x1bfc1d5810f05c9 0x89c3a0810f80c2))))) (q (q (q (q (w 0x8a4126823b04ea 0x13b42b485830306 0x167c28784a70772 0x1c6c050870b0572) (w 0x13440d984a50a2a 0x894113810e8453 0x20d4038874104d6 0x129c1dc84ed05be)) (q (w 0x284385859f0a1e 0x6cc25285150e36 0x72c114407189a2 0x28438582b900e2) (w 0x129428a871b0ad2 0x1c4a038c4d10366 0x1ad414a82fb0d06 0x43e2b487230e7e))) (q (q (w 0x100c2d8865908d5 0xe2420884290f76 0xeec38683ab0986 0x143c25383b906ca) (w 0x6cc25285150e36 0x1b72112c0cb09a2 0x1c4c04b86b50ea6 0x19ac19d833d044a)) (q (w 0x43c307864b0c5a 0x1c2c35e859f0602 0xadc16782d30aea 0x1c6c27684a706ca) (w 0x13440d984a50a2a 0x1c2087c5690502 0x11c408780a10c76 0x6cc25285150e36)))) (q (q (q (w 0x102c35e407189a2 0xf5c22282c70fe6 0x1582087c7130706 0x1c3435e87fb0986) (w 0x72c08783bb104a 0x8c2be86cf106a 0xba419682270102 0x1b4415182a70dfe)) (q (w 0x1c437a82cb0e0e 0x13b41dc85150e36 0x13440d984a7094a 0x15840e584e480e3) (w 0xeec38684c3021f 0x89606c84d10f8e 0x15da113c0ab0ecd 0x8d626882298832))) (q (q (w 0x1c8c20085530529 0x37c2e885d30392 0xe8212ac3890822 0x1c341bc83bb03ea) (w 0x32c047814d04aa 0x1bd435e828105fe 0x8d415b82cb05a6 0x1b3c268880f0e16)) (q (w 0x131c2b041f58832 0xfd41bc870d04d7 0x74406c82d5015a 0x9d636d82bf069a) (w 0x16dc15987610231 0xa5430086090e66 0x19fc29642d58502 0x123c2c580010b3e)))))) (q (q (q (q (q (w 0x12dc25a833b0aae 0x1ccc39c86a1055e 0x1292157c6010c0a 0xa4c37481870a1e) (w 0xb43e742df8e9e 0x181c15785b5032e 0xe2426384db05be 0x1c7438683ab0ad2)) (q (w 0xde41bf84330892 0xfd41f9875f0502 0x1af416680a70dea 0x1e420c857304ea) (w 0x9d636d82bf03a2 0x3e403783790095 0x1af405380f707ea 0x162a19ac0c50196))) (q (q (w 0x132c2ab871b0b3e 0xe2426382df096a 0x1c7438683ab0ad2 0xde41bf84330892) (w 0x10641fa83f30ebe 0xd3614082bf03a2 0x1c7437484530d75 0xa5414885690322)) (q (w 0x17941a68081075b 0x183c30887230e7e 0xafc0e882810566 0xefe24f8576869b) (w 0x1bd405683f5054e 0x9d419a834d082b 0x9d636d80090832 0x34c039846f0e85)))) (q (q (q (w 0x5cc07e80f70096 0x131c2b086bd05a2 0xfcc1bc84490e1a 0x1b6c0e8841907ea) (w 0x183c39183ac869b 0x1af414080cb0566 0x20405680a70dea 0xeb636d81d1069a)) (q (w 0xeb415b82bb0829 0x2420c82750e16 0x1d6c37a42758db6 0x1c721d6c2b70576) (w 0x1bd418684158f2a 0xeb41a680ad0863 0xaa21a6c6db05d2 0x1ba437a81bb015a))) (q (q (w 0xd34385830305fe 0x1b3c0fa827505d2 0xc1c38541f58012 0x1d6c22982c90e3a) (w 0xba400484191076 0xe7a13ac2e90862 0x1c6c1b2870d0796 0x1e5c24c8389004e)) (q (w 0x16d439784b503d6 0x1c7430086070e72 0x6642b6857b0526 0x122c20c82810576) (w 0x10721a6c1d10982 0x31406586bd059a 0x16942ff86aa873f 0xd4429e850104d2))))) (q (q (q (q (w 0xacc15a86030ab6 0x8c4013806b073e 0x1a8425987d103d6 0x19a439987390be2) (w 0x122c24c86650cde 0x8c62b281d10982 0x53438d826106a5 0x1c2c35e86250dfe)) (q (w 0x15cc16482cd1026 0x61c0ca82a70dd2 0xc840e1439f8db6 0xafc1d682a70e16) (w 0xd941cf8231056e 0x114c1fa858d0e3a 0x1bd441d80ad0866 0x106423886db069a))) (q (q (w 0x8c613a87190012 0xb2c056874d0b19 0xea1cfc0090832 0x16dc08e800d00ca) (w 0x1a4430481d5067a 0x23c06e829505aa 0xb4c35e80cb029a 0x10641f984330452)) (q (w 0xe2c2b6828103b6 0xe6c38582b909b2 0x61c11181fc801b 0x12f424184990dd2) (w 0xb9c1e583650e36 0x1bfc1d183a105c6 0xcdc19c80270396 0x1cbc34880dd0566)))) (q (q (q (w 0x181c065814d0e66 0x29c14a86bd0c02 0xae4006808100fa 0x106426c839b0e16) (w 0x362b682810916 0x17642d5802b01c1 0x52c0a186090b5e 0x104414a81d503a6)) (q (w 0x32c3e1856104aa 0x12fc04080a70d7a 0x15b4006870d0b1a 0x8c41cf86f50502) (w 0x1e40fa871904ea 0x3620c86cf0012 0xdc1b780110931 0x35c09585af0b82))) (q (q (w 0x364013806901f6 0x67c24c402b8282 0x1ba201bc56d06de 0xeac27585010422) (w 0x112422884ed0e3a 0x15b40b684970af6 0x112422883aa80fb 0xecc0b2848881bb)) (q (w 0x84406e83f1070a 0x6740c286e90416 0x72c293807d030e 0x1ce439783cf0962) (w 0xa0414a86010c0e 0x12fc1c4856d0916 0x163404087190e1a 0x2114244407d8832))))))))) (q (q (q (q (q (q (q (q (w 0x35c07d412b87e2 0xd820a1c05b0082 0x4f409f824103ee 0x50c1e9848708de) (w 0x1354095844908a2 0xae4385880f02e6 0xd3436d82d300fa 0x1f638c80070832)) (q (w 0xc3438580e50e39 0x1634060807d05fe 0x3400384190d9e 0xc341a6407d851a) (w 0xe6c07286db0e3a 0xd3427086da81cb 0x396072870b05fe 0x1bfc07f821505cd))) (q (q (w 0x1c2c0a683390232 0xcdc304839b0b6e 0xd3434882950db6 0x10cc06e871d061a) (w 0x1f0c04783f30ebe 0x39435e80c10196 0x1b3c38c856d00fa 0xa3400680070832)) (q (w 0x3b4371407d8502 0x133c1fa83a10182 0x20aa072c41906f2 0x74426386e904ae) (w 0x1b6c38581870356 0x15cc16982d1094e 0x162a076c281056e 0x155c2c7812b8a6a)))) (q (q (q (w 0x1ce435084b7096a 0xaec14a86010c0a 0x134438d86db03a2 0x15a414084bb0996) (w 0xc340768577027b 0x114c1f7871d0ad2 0x2041c484190866 0x2014131842a81db)) (q (w 0x33c29585290ede 0xacc25b84b5025e 0x1ccc39c85b50fae 0x10e422386010c0e) (w 0x15a4186813d052a 0x1ca40e882bb0e3a 0x134424e871b0db6 0x10642bb84bb0996))) (q (q (w 0x16b209ec3890502 0xcec0678033005a 0x1f5c159838f025e 0x180430487330c66) (w 0x4be26381d10712 0x1294374851b0e39 0xa540c381910ad2 0xbfc1e0812f0522)) (q (w 0x3ac36d870b0912 0xadc2b982d305a2 0x3b41f88365027a 0xa040bd84190102) (w 0x162c1a8842a81d7 0x12d40678557055e 0x16d435087d70566 0x181c30287330e72))))) (q (q (q (q (w 0x74426382df0c02 0xb4c16886db0e16 0xe2414082b70ae6 0x3da076c56909b6) (w 0xabc062870b02e6 0x74415d84c70566 0x180439985690502 0x4bc3bd86da825f)) (q (w 0x924297412f8712 0x1ba410884eb030a 0x1d3c265849f093a 0x1dec36d82bb05be) (w 0x4f404c8087025e 0x136c2b4830d01da 0x1d7c21980dd0e3a 0x1b3c07583f507e6))) (q (q (w 0x1b6a075c2810832 0xb3c159812f83a2 0x534300870b0e66 0x15a41868255052a) (w 0xfd43af813d0e3a 0x30406587c3011e 0x39438680eb0d7a 0x1b3c146828100fa)) (q (w 0x1e00680070832 0xfc203ec1d104d5 0x188421986670f82 0x167c27b86d90d8a) (w 0x306130814d0aca 0x1c7422983190b31 0x1e2438c848b0182 0x131413083530dfe)))) (q (q (q (w 0x1f438686250e36 0x1c2c36d86bd029a 0x15cc16482cb059a 0x1872072c419056e) (w 0xe5438586ff0fc2 0x1f241f883190dd2 0x114c2cc832f0aee 0x1fc437440eb8832)) (q (w 0x159406086f10e16 0x1ffc38d80eb0e3a 0x1064161807d0e1a 0x4f6260848b01ca) (w 0x1ba429286cb0e79 0x60438d856509ee 0x3743ff871d0352 0x16343af82a706ea))) (q (q (w 0x1af405b83f507e6 0x1c640728419027a 0x4fe20c874c827b 0x100429b85590b11) (w 0x19a40e485430d42 0x122c24a83550cca 0x13dc25f83890aca 0x72c31c86fe8287)) (q (w 0x17942c783cf0afa 0x1004325864f0e7e 0x10cc06e84db0de6 0xd941b4836f07e2) (w 0x5ec20c84f70286 0x1c3420883890aca 0x2dc35e80cb027e 0x206c38d81a5054e)))))) (q (q (q (q (q (w 0xe1206ec41901ca 0x15dc1f883b909b2 0x37438e84530b2a 0x106438c813d0db6) (w 0x133c3c440dd81ca 0x1b6c161807d0e1a 0xa9c05b86bd046a 0x37607280dd035a)) (q (w 0xc3c38680eb0e39 0x1af437482c300fa 0xa9415180b70352 0xc1c20a40e585d2) (w 0x3ae17482c90e16 0x3ac3c680e50db5 0x1c37a80dd05d2 0x44a003c6cf001a))) (q (q (w 0x166417282e1068e 0xbe438e870b0dfe 0x604374830f0606 0xba415282a30352) (w 0x1eac09c8112801b 0x166410782e505c2 0xc0c38e86ff0dd2 0xb24385830705de)) (q (w 0xeaa006c2e9001a 0x165c288844b08ae 0xc2438e86e90b32 0xeaa06ec2e9061a) (w 0x1ba42cb844b0a22 0xedc18383030e3a 0x15d41fa83f30e16 0x243ad80ad0592)))) (q (q (q (w 0xba406e86f5001a 0xb2c0e182a881bb 0x396004875b015a 0x1b6c31181950b65) (w 0x3ae15b82cb06b6 0x1b6c0c382bf0205 0x168c075878d0546 0x1f42081c15304ba)) (q (w 0x53c16180df0eaa 0x1af412d80cb081e 0x20405b86db030e 0xb2434f878d0546) (w 0x1c6c07281030e16 0x144428487190dd2 0xef422583ab0a1a 0x1c38a85990b2e))) (q (q (w 0x125a072c6cf01ba 0x140426080df108e 0x53c161848b0aca 0x1c6436d80cb081e) (w 0x61c0d681a50d7a 0xa8c0048081016e 0x1c54367875b054a 0x40e072871d000e)) (q (w 0xeec31b84a10741 0x3ac38680270e32 0x32c207807d1022 0x1af42d0815304ae) (w 0x15d4166870b0db6 0xadc2b982c90596 0x37400387150206 0x3ae072871d0d9e))))) (q (q (q (q (w 0x212a081c1bb0775 0x17442e987330e7e 0x126441984808227 0xe8c1b281870782) (w 0x20401383f50552 0x130408980df01c6 0x40c38c848b0aca 0x32c207807d0e1a)) (q (w 0x1af42d0815303a2 0x15d4166870b0db6 0xadc2b982c90596 0x6a400441038886) (w 0x1ba4081875b0546 0x1c54072871d01d6 0x39636780dd000e 0x1b6c2b282bf020d))) (q (q (w 0x15f40dd81af0e32 0x5c406f40eb8672 0x32c20782c10fd6 0xa9c04080b70d7a) (w 0x16840a9833901d6 0xc8418a870b0dfe 0x86c17d40eb8886 0xac2081c5a1109a)) (q (w 0x1bfc1438101067e 0x134081870b0622 0x177c39f8623023a 0x17442e985d50e66) (w 0x4060a7844301be 0x1c6c38684fd0a9d 0xb0c36d817f00be 0x5ec065840f0202)))) (q (q (q (w 0x2b405b80090d7a 0x153c38640ad8102 0x5fc02f87170e36 0x103c16186db036e) (w 0x13842c6410381b2 0x163a09cc41f036e 0x122c2b2849b0bb6 0x4fe1df8718827b)) (q (w 0xc4437f857d027a 0x4e436d82bf0e16 0xfd41b281870886 0xa9c08186bd083e) (w 0x39407586e9015a 0x1b3c003871501ba 0x4e4280813e8273 0x40c35e841f07ea))) (q (q (w 0x3ac37480ad054e 0x1c38a80dd01ca 0x168438541038d9e 0x1a8437f82fb0622) (w 0x126c09e86690afa 0xfa209cc5650916 0x199423a81c90ab2 0x1af41c4829b0196)) (q (w 0x101420d841f0e1a 0x159409c836507ea 0x1c3403e86bc8273 0x4fe20d841f027b) (w 0x1b6c09f83bf07e9 0x110c09c8719036e 0x1ba405682a7030e 0x1c5406e80e501d6))))))) (q (q (q (q (q (q (w 0x50e08186cf000e 0x132c36d813f0aed 0x13f438c871b036e 0xa9c08181430a02) (w 0x1c5407586e9015a 0x39436780dd000e 0x3ae3ac858c815b 0x93412e805d0e35)) (q (w 0x106c20f86bd06a6 0x40e30e86db0ae2 0x2dc15381b701d5 0x1c6c12e83530d7a) (w 0x187436d81030e6e 0x1ba438586ff02a6 0x1c7419783250632 0x3740038715015a))) (q (q (w 0x1bfa056c0e50d9e 0xcbc18c86e90c3a 0x196c19c86d6816f 0x424086ff0512) (w 0x1ba41d283c1062a 0x13fc278823f0106 0x37c04684ed0a02 0x10a408985910e36)) (q (w 0x16842b280c10752 0x130405b871d08c2 0x1c341dd87190916 0x103c03e8433076e) (w 0xfcc0a981d10196 0x1c2c36d86bd07ea 0x15d4166829f053a 0xadc2b982c90596)))) (q (q (q (w 0x1c38a80e5015a 0x41a041c6cf01ba 0x19d2046c57d0672 0x97c2d640ad902e) (w 0xd6c04c80870316 0x1c8c30f82950526 0x1b32043c60f0e66 0x2de14a82930132)) (q (w 0x4141d283b10235 0xbec2c5815b09be 0x182430285b70d42 0x16c42e285dd016e) (w 0x1c6a05bc5690b92 0x41d284cb09f6 0x61c0c584df094a 0x210c0ad87190132))) (q (q (w 0x1cfc3a382950526 0x1b1431084ed0e46 0x33c05b825f06b6 0x2b419d80870566) (w 0x54c2d08709011a 0xaec09f81d10502 0x18aa043c4430ad2 0x3e43dd80c50c1a)) (q (w 0x12c1c4840d098e 0xd941bc82d10e1a 0x20404783f50d7a 0xa043a382950e32) (w 0x15a415d813f03a2 0x1bd436d80870e16 0x1c38a80dd0106 0x1e3a056c0630d9e))))) (q (q (q (q (w 0xfd407c804b0732 0xb440628063027e 0x1ccc15980cb0d7a 0xa040e880ad0c02) (w 0x1b6c043870b0576 0x1c5406e80830dea 0x15da031c6cf000e 0x19c03281ed0976)) (q (w 0xb440318081023a 0x16d415980cb0d7a 0x182430387330b6e 0xa040a880ad0c02) (w 0x110c15d813f03a2 0x1bd436d80870e16 0x1c38a80dd0106 0x1e740f340638d9e))) (q (q (w 0x1c6c13484bb0996 0x914168859d0aee 0x1641a186bd0bfa 0x19d415980d10196) (w 0x181439985b50d42 0xaec14086010c0e 0x179436940598e16 0xacc41386110802)) (q (w 0x3e40b7804a80cf 0x131c03380c501ee 0xb443868389081a 0x23c1fa86bd06f2) (w 0x1d1c14a87190102 0xaec09f81d10502 0x1b6c043870b0ad2 0x1c5406e80830dea)))) (q (q (q (w 0x1632056c6cf000e 0xcd41d583f506ea 0x84c0048663014e 0xb4418982e1041e) (w 0x1bfa05bc0cb0d7a 0x1ba405b80590daa 0x21c3858443027e 0x1b3c003871501ba)) (q (w 0xcdc14082b300c6 0x2b430087330cea 0x1bd436d82bb03a2 0x18dc38640598106) (w 0x12ec263871909da 0x8cc0f387d1043e 0x1c6205bc1d1049e 0x3062bb871b0996))) (q (q (w 0x9142c7859d0a02 0x64405b83430afa 0x1af416880d100b2 0x1a8433a82b30196) (w 0x181439985b50bf2 0x18c05686010c0e 0x15a422180870e16 0x1b3c06e80070e2a)) (q (w 0xaec09f81d10502 0x16604186f50db6 0x134c25a83890e19 0x1bc4300871b0e72) (w 0x744245856d0e8e 0xa4a031c4bb0576 0x1ce439184b50aa2 0xe240f385e90bd6)))))) (q (q (q (q (q (w 0x133c38d870d04b6 0x64403187190996 0x12ec15d81d10502 0xd7c0b1826c80c7) (w 0x18c374832906ba 0xcdc38582d10aee 0xacc06586bd0cea 0x21e15d828103a2)) (q (w 0xeac053845707e5 0x83c10980090cc6 0x165a056c31d05c2 0xfcc1db83ab09ce) (w 0x2433180a707ea 0x1bd436d82bb027e 0x112c1d540b785c2 0x3961fa83f3076e))) (q (q (w 0x16642db84330231 0x39404082910c12 0xb8407f80b7042a 0x1c38a815305c6) (w 0x1bfc05686e90322 0x32c35e80870672 0x19d419b82810566 0x4fc02c871d03a2)) (q (w 0x20c37a86db0576 0x18da05bc6cf01ba 0x131c38c870d0a26 0x1c6c2da81e70fa2) (w 0x1e0414885a30c0e 0x46a075c2bb03a2 0x13407f821d0bc2 0x8542e285f505ce)))) (q (q (q (w 0x1360bd85a90b56 0x15b43a385ef0fa1 0x1340df84a50e32 0xfcc07284330b26) (w 0x2dc07580810132 0x1ba40c8825700c6 0xcec19c86ff015a 0x32c35e808702a6)) (q (w 0xacc19b80d1019e 0x37400387150cea 0x4fc0e882810d9e 0x20c37a86db0576) (w 0x1c32026c0590e3a 0x15b438c837904f2 0xf141c640638aa2 0x1c3438d8389081a))) (q (q (w 0x12941bc84bb0996 0x1ba40c387190a22 0x18c3a782930e8e 0x1c541fa80e506ca) (w 0xa0436780dd000e 0x1b6c15d813f03a2 0x16438e80830dea 0x17942e3860f0e46)) (q (w 0x12a2043c04d0c22 0x18c38c86e90a36 0xa540c381990322 0x179404380810522) (w 0x13430786110e46 0x74415d80590e3a 0xa0436780dd0db6 0x18d2026c0830dea))))) (q (q (q (q (w 0xe340a9825d0b46 0xe2420684c30e16 0x1c341e286e9101e 0x1c6c28d836507da) (w 0x133425284a70776 0x15b438e871909a2 0x130c1c640598ad2 0x16843814063878a)) (q (w 0x133438e844305f6 0xe2420680630e36 0x13b41b283ed0e1a 0x134425284a70776) (w 0x181435086090c66 0x135413b8548810f 0x18c258871b0a4e 0x103425f83b90766))) (q (q (w 0x122c38683850712 0x8b204cc3650e32 0xf340fe80550306 0x13642a68277072e) (w 0x1af202ac71b04ee 0x15641f480b789c2 0x145c38e84430b1e 0x1b3c38d805509da)) (q (w 0x181435086010392 0x1c72072c281052a 0x125427684f70b2a 0x1cbc07280eb897a) (w 0x122c14082950c0e 0x122c07540e586ca 0xacc06580b681d7 0x1542768495095e)))) (q (q (q (w 0xfbc04c80e501d6 0x180439c873306ca 0x181c39786090c66 0xa5404387190916) (w 0x20c37a828100b2 0x1c5406e804d0102 0x17202ac6cf000e 0x13542bb841b083e)) (q (w 0x32c207873480bb 0xe2425f84b48133 0xb1c34c870d0396 0xb4c24584d504ee) (w 0x11f4032883e816f 0xac1b48529023a 0x1c84414838d0962 0x12f41e28389081a))) (q (q (w 0x2dc404871b0e1a 0x29c16983f10866 0x15404c86bd083e 0x1c64245819d0dd2) (w 0x18cc330872f010e 0x181c39c85d90b6e 0x16414a86010c12 0x1b3c06e80070e2a)) (q (w 0x76c04186f50502 0x1560c38081009a 0xca411e82db0e39 0xe4c1b186ff0c56) (w 0x9c0748205041e 0x72c15581f9030a 0x9cc163870d0712 0x167417d4065856e)))))))) (q (q (q (q (q (q (w 0xeac2888596810f 0x1c7422584570652 0x124c1f88433010e 0x1cfc319806306ca) (w 0x122c25a86730cee 0x10341c486cf01ba 0x21e26180070e2a 0x1c6405bc4d1101d)) (q (w 0x130c032808701cb 0xb1c386840d078a 0x374003871504e6 0x61c02682810d9e) (w 0x1bd415c870b056e 0x1af40538009083e 0x19604180550f86 0x194374819d01c9))) (q (q (w 0x1bd415c870b009a 0x1543e186bd083e 0x9f402e40658106 0x1c2c03280878e36) (w 0x1c02a82b70572 0x15602680830dea 0x19635e841f0aed 0xa4430485d90132)) (q (w 0x1c54043870b0572 0x262072c71b09aa 0xa4435e86090bb2 0x1c72074c2b705a6) (w 0x68c056805904ce 0xcdc19c86e90dfe 0x1eb41ab825d04ca 0x3940ed81530b46)))) (q (q (q (w 0x1a84311804d01d2 0x29c004841f0c0a 0x18242ec80990d7a 0x1bd406e80550522) (w 0x1c38a80810106 0xac24040598d9e 0xe4c39084330a6a 0x15b40b687870962)) (q (w 0xe2420683c50916 0x1364268870d0e32 0x164385880f0976 0x26435e841f014e) (w 0x176431986610e5e 0x180430486070e72 0x3a407281db0522 0x13404080550e2a))) (q (q (w 0x1c06e80830dea 0x1dd4374402b8d9e 0xe4c24181cb004e 0x1ce4319872f079e) (w 0xa6430086090c0e 0xe2420683c50ada 0x1364268870d0e32 0x29c004880f0976)) (q (w 0x1f0c38586bd083e 0x3a4072802b0572 0x1c38a808100aa 0x1bd414086cf01ba) (w 0x2da015c04d0106 0x1c2c35e8719083e 0xa6415c87c30ada 0x15637a82810522))))) (q (q (q (q (w 0x157202cc7c30131 0x1dec38c848b0ada 0x1af420f83f506ca 0x181c2ec872f00b2) (w 0x1bd407480550c12 0xf5403b83a280ab 0xb4c26c804501fa 0x1143bd858c808b)) (q (w 0x134003841f05a6 0x1c6203bc5330056 0x13641dd82950ada 0x174c38681870e46) (w 0x23c02c825500aa 0x1af406587c3029e 0x374003871500ee 0x20c37a82810d9e))) (q (q (w 0x1c6202ac02b009a 0xa541fa856d06f2 0x174c38687230836 0x53c047805904aa) (w 0xa0435e817f0196 0xb4c2bb40778dea 0x1c6c26a8077083e 0x20c026802b00aa)) (q (w 0x1b3c003871501ba 0x16841e085f6800f 0x1c2c2a6860902b2 0xb3c0f8842f0d7a) (w 0xa042bb82b705a6 0x6dc0d986f50dd2 0x103428384a5030e 0x1134386871d0756)))) (q (q (q (w 0xedc1bc843308b6 0x134400383f507e6 0xf442a2402b8e36 0x48410b83a70a0e) (w 0x2403f813b05ce 0xb9c03a8124809b 0xfac1bf818300ae 0x1340d3880d03fe)) (q (w 0xbf41a986ff0212 0x1c440ac80490dd2 0x93413f827704e2 0x17435e86f50e16) (w 0x106c20f8477010e 0x1c38a802b0aea 0x1c3b4871b09a2 0xf74018870e8057))) (q (q (w 0xacc20080e103aa 0x4b439981c90bb2 0x1a4412a86010c12 0x1ba42b4830b052a) (w 0x145438e83890822 0xeec25284cd0e1a 0xa04065817b034e 0x1bd435e817f0012)) (q (w 0x20405e80b10156 0x1344003871b0056 0x86442481fc8057 0x148c2cc831f0472) (w 0xce4348404d89ce 0x1bfc182856900ab 0x13428d820f0e3a 0x1c2c03381cb030a)))))) (q (q (q (q (w 0xfbc1c484110986 0x129c38682cf0772 0x69c1dd8225094a 0x2414080cb0f86) (w 0x2c405586f50d7a 0x13440038081017a 0x1c2a026c02b0a66 0xfcc2ba80a10292)) (q (w 0x1bd4038844d0e2a 0x143c34b871d0756 0x1a1c01580070a36 0x15e02684d1094a) (w 0x19402ec7c30449 0x1b12038c4d1054e 0x10cc38a815904ba 0x1c2c32285690616))) (q (q (w 0x1bd435e83f30ece 0xb2c1698575059e 0x12942768071056e 0x17435e407189a2) (w 0xfcc2ba841f054e 0x1ba4038871d08b6 0x134015800700ae 0xfdc250859480af)) (q (w 0x167426b405d88b6 0x181438a81c90d42 0x104421782350c02 0xa041c480cb0f86) (w 0xc2c2b484d1039e 0x19626880650dea 0xd9438a863300c5 0xfd43b386090822)))) (q (q (q (w 0xb4c2ba842f0d7a 0x17438e8065056e 0x6cc37a86e90502 0xe2402b8187036e) (w 0xae026802b000e 0x1c3420d837907e9 0x19f2015c04d0056 0x1a1437f86e9066e)) (q (w 0x161c37a857d0616 0x1ccc35080cb0186 0x19a435e82c505d2 0x1e5c02285910cca) (w 0x14cc25e84f70b3a 0x1d9c38a84330916 0xfd41db844d0756 0xfcc22d871d0aca))) (q (w 0xac38c80070836 0x1361678086808b 0x120419d809300d9 0x1a1438f80df01c6) (w 0x1ccc0e485d90cc2 0x56414986010c12 0x1af40bf80cb081e 0x2bc28103b6)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,224852409729028),(3,14295466116),(6,99516741558301),(9,19275591001400993228193310887964123141),(10,170159960996667451710346709827411262177318),(13,4888635186668365129695762471788696),(15,544757697216952384430357348476),(21,125908376952964),(26,2695449),(27,107598235323386771469148165),(29,21762362033678585266511876),(33,60755311652698692632051776),(34,64382716246786344538218532),(38,1008923427472744560),(41,477898054283558981403249451061),(42,287221736372651993513729376276),(43,2687469852560906998530433251934433838239227940),(44,10330987382538535903252),(46,9335083942720763568276),(47,7416406362082727370777),(49,99136086609457797950652484),(51,31435318252220095020711958),(62,40135932846105),(70,316950433268979299540307214377),(76,10330613561229475782676),(81,55617007876359857164673160),(96,118759604748388),(97,103366241099933),(99,6288240250152451895903616086736915),(100,84628386437721897497206792),(102,70623614220760036284692933700422803509),(118,4766933289314599677657198159691829),(122,34804416427697645603588454429205214622154985119782),(128,17266006478569059877594074758294107873012240007188),(129,4543797081577112619068584263786528),(135,315815270934907357367587056342932233060377),(136,986391685037916307),(139,93998262371893238496002068),(143,855786744947384469),(148,846777897163399315),(149,7707625171273973758007758818082876),(151,1376295),(152,693275137234948523123475161108),(154,7969822189595405746312),(155,846779545088639120),(156,289951983299522595803790151863466088431652),(158,109961363783721),(159,119311306260521),(162,1010261835289959055871076425748),(163,103915996946460),(175,7121298999747529744541),(176,72846488539943021252452509),(182,299484376366752519679056059524125177585700),(186,12544673243026465955860),(187,1008911880453062808),(188,881451091183207301929777930281),(190,124823767816215882946084899),(191,132502493790265),(224,1026919682631073957),(228,3383639),(230,2695465),(238,869298094323474579),(239,93393799646751101219446804),(241,139102986346653),(253,60755311598615910188228633),(275,1013428677709635731),(286,3383611),(293,2596457946921479298736985873817625),(297,4169247919324008882206),(298,1480764470798203241255334129614868),(321,93091568047717962198982676),(322,762606126775057607192198979603),(325,37783101209959526482509869),(333,13134604257418382221348),(336,9334867706162142945344),(354,110512261234745),(374,1540279456777183257),(376,2535568623313485306077280851157012),(381,14020102025498287898684),(410,567041827846105085979781005335),(416,217707530641424),(417,2361467000100271407120),(418,106115691405456),(421,12819316881),(426,19275996696640531701773554442528407620),(428,316932297389274582308394180640),(435,29924234832241444924833796),(441,32946327961800136819097604),(451,70126110225840184923062404),(461,123708548587689),(466,224307486343244),(474,3726638666390681452569),(477,1044961021927170212),(487,1612344196835360806),(492,102762974739760578751537172),(497,742796666782169733297973993489),(511,188022797279257),(521,2292179711696774761222180664844317),(523,3136275286093103153177),(529,68009493813736415738118280),(538,1837526928593756245),(541,102762974748764479068282905),(564,56826646973123559731253651167556796420),(569,3813890267468449877729340266408804337521836100),(570,59319334915194759706470612261201739798),(571,125907504636073),(577,1603343596529295405),(612,812122821504678280811744927752),(624,13490266265),(626,574464631308560197744541761668),(634,72846488526425075008184452),(642,6653214727822437213401447043506246),(656,7220993435542625141483348267925525),(664,6896593738636850588055304122572820),(673,15237506058023611187222),(677,15237519572121028206614),(688,468414497179353113),(689,15938536382617843548210),(703,7121298997548305088669),(710,8412688192242478907524),(712,294039358717192177591187998806798530003004),(723,213857293451268),(724,216056316706820),(725,218255339962372),(726,1697253593662491852804),(727,217706389553168),(728,224853215133712),(730,3481897),(732,3547417),(733,1860020734722981913),(734,15237560107816880586802),(737,15385134060406556999730),(738,215507366297616),(739,3481929),(741,1396148323836280854),(742,25388696716618210033680388),(748,3514649),(753,216061149134924),(754,3481959),(758,128104447058029),(760,3547433),(761,3219755),(765,3547437),(770,3449141),(773,3547445),(778,3547447),(779,3547451),(780,93091900251239226087456813),(782,292766414392336416),(786,8892375602350102216856),(787,132505648308408),(788,1396220891603836950),(793,3514697),(797,105561505374261),(799,2793753),(800,3449173),(804,20771662175345689708212642910390583321),(808,3514711),(815,37389000046402020134300835072749125640),(817,8080529691580627697796),(819,3416421),(821,1396149973103820825),(824,3023207),(826,1396149973103845414),(834,1396149973103845398),(836,157906306158329493292947354630628690804756),(838,12544308438262509412372),(839,139104396026076),(841,1540284404982284358),(842,855787295844049043),(843,959366238043406493),(847,139101174407316),(850,1044953874766045253),(852,1391646373476450345),(854,126034796776346090681376793),(855,1391646373476450329),(856,1008892082800304153),(857,881451091183166767883662762025),(859,1612350796388409382),(860,229708871776731140),(864,693273020766173429488393814033),(865,215508641636368),(867,864785694038827049),(868,1139541013557887149),(872,1031430429889437869),(879,26374201348),(880,6936804533562902814852),(882,1085491220020011168),(883,19275591001400993670928665712114434056),(886,2352940271405283002971980573253640),(888,4280153587387604508713),(889,477427195334377476),(891,1535758262614671382),(892,1013428677709635737),(896,46691425521751531926772738329185296388),(912,1612350795985731631),(913,3416373),(918,3416405),(919,3481957),(920,19275915559573569058084107624626143268),(921,3383607),(924,3383655),(925,108505372423467962206814244),(926,4280140080440032993321),(928,316950433269051357134345142320),(930,3514709),(931,93091568209848098540134441),(932,132506520494244),(933,1085495068914524333),(938,2433305),(939,3136216739298148556808),(943,139103322153108),(945,139104396026044),(946,139102516641949),(947,1013428677709635732),(949,118761551200325),(950,132506520846520),(951,3911115109377417396240),(952,1265545583910076441),(953,217896187330704999764038172692),(954,58337459977440638203617416),(955,3837215533746180399112),(958,125908578377897),(961,105563585749045),(962,139103590383789),(963,13134604260167631282212),(965,139104395690157),(968,107598678076773038304174153),(969,107900909459610304393134148),(971,1603350194404761636),(972,32644834507279763442835476),(974,125347882672165),(975,13135131213759156617269),(976,127558449823897),(977,1139511872942612644),(978,9335115478367811043528),(979,35062317171089653396717588),(980,1139538264442970285),(983,103366643630143),(984,217894373720547091092858896392),(985,7859141724053636825224),(986,93393799606218706318295060),(989,99135754527523827993837585),(991,93091568047717962198982692),(993,12080062489),(997,8449437541010284544133),(998,869297544769216676),(999,10920801285197929938952),(1000,10920927385987966115876),(1001,123153691680853),(1002,886399223603533169474876776466),(1003,1396149973103820841),(1004,129757942677604),(1005,139104060088493),(1006,7969952807728494854277),(1007,102761941677051505598177305),(1009,102762421346442267177754644),(1011,693275741587177865995402526740),(1012,35062833720438519241187364),(1014,1031430430157873321),(1015,3449129),(1017,2535603290470436162648534027829268),(1018,93091568209845899315453972),(1020,11363757330148387823652),(1021,12885368857),(1022,127558449963192),(1023,132506252288184),(1024,7969822190145161461783),(1025,102763306790159455309414420),(1029,842274297536086173),(1031,127557845917865),(1034,815246651317002388),(1036,125350030417989),(1037,132505648169129),(1038,93393799624234754296659988),(1039,99517145055380),(1040,109961968525449),(1041,124825871019793951991939122),(1045,19275915448145364442792380209073258516),(1046,2596457951152867254853227287904276),(1048,8560320691077555454084),(1053,8117540287061851127940),(1054,2941269),(1056,943345372621588260797880541222)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s311015,get4 s311015 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s311015 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc0402b82d30c4d 0x15e2d0870d0836 0x1ba4032c5010271 0x1bd406181af05d2) (w 0x1c6c026870b00ae 0x1c542198187008a 0x116c38e85650ece 0x1c386841b07e6)) (q (w 0x8b2036c02b0e32 0x151c274822b0246 0x67437482770a16 0x1c6c026870b00ae) (w 0x1c54219870d09b2 0x15e22d871d0aca 0x1c2c109827300a5 0xbdc18086e90dfe))) (q (q (w 0x16740228591033a 0x1bd402b84bd09ee 0xeac2b2806d103e 0x116c22687150e3a) (w 0xfd41f98767076e 0xac38c848b000e 0x203a022c70d0836 0x1ba2029c4d90836)) (q (w 0x72c0ce8185041e 0x1ccc39182b3052e 0xce42e885d30dfe 0x1c2c0ac877301be) (w 0x20438a840f00a6 0x2ac004870d058a 0x2f437a856d0502 0x1af4065802b0e32)))) (q (q (q (w 0x14e00380450162 0xd2202ac2eb00a9 0x614170810903ae 0x15e107831b05ca) (w 0xf2c37284ed02c1 0x12f4397871b0936 0xbf414b816d0c0e 0x1bfc02b86e9033a)) (q (w 0xfc4385836500aa 0x122c0298455101e 0xb1404084d90836 0xa0405580090e1a) (w 0x1c6405e86f50ada 0x2c435e80cb0056 0x132029c007008a 0x1bfc19c870b0736))) (q (q (w 0x1a142418337023e 0x180430387330e5e 0x6040d182970dd2 0x15b40658053030e) (w 0x1af416280090502 0x2f405880ab0dea 0x1c38680450102 0x11a2022c02b0e32)) (q (w 0xc4029c4f30a06 0x1cbc070829b006e 0x1f0c20881c90bb2 0x180430486070196) (w 0x20405882990d7a 0x15b425f83890916 0x15f423a40578dea 0x32c24184f90e3a))))) (q (q (q (q (w 0x1af438a804d0656 0x101420f841902be 0x1c2c16780570b1a 0xe2c0038339067e) (w 0x15b414380450712 0x1bd4179802b0e32 0x1f0c3578292809b 0x2c42c6406d8dea)) (q (w 0xcdc0264071883e 0x1ba42b682f300da 0x5ec0d281a30dea 0xe2c03886bd0e32) (w 0xa1c003802b008a 0xc8c0e3404d830e 0xce4385815f064e 0x1d9438e4075866e))) (q (q (w 0x1b417482f700ef 0x1b614386f50ada 0x1ba438581590205 0x30c0d782e90646) (w 0x106438a807500da 0x24055858d0aea 0x1af438c8187009a 0xac022838b00e2)) (q (w 0x1f0c087404d800e 0x163440f85710aea 0x1c435e8719097e 0x1c01580450716) (w 0x1241a5836080db 0x15a024c1f71042 0x1dd4374819d05e6 0x75416784e50092)))) (q (q (q (w 0x15840bd870b0396 0x1f0c004856d00aa 0x20405e80ab0dea 0x1bfc143804d00da) (w 0x1af40658719097e 0xac022838b00e2 0xc2c03b4049800e 0x1ba40ce805705d2)) (q (w 0x72c0ea8185041e 0x24140856102f6 0x2f405586f50f86 0x1af438c84bf00da) (w 0xac022838b00e2 0x18a2026c049000e 0x604300811f0e66 0x24140856d052e))) (q (q (w 0x2f405586f50f86 0x1af406587190102 0xac022838b00e2 0x1340c38049000e) (w 0xdc0ab805280ab 0x176439780df0536 0x180430486070392 0x12fc1c4848b052e)) (q (w 0x14b201bc56d0822 0x1cbc14d848309e6 0xe2430086070a86 0x1da029c56d097e) (w 0x14c149861905d2 0x21404985a90cf6 0xa0420880cb006e 0x74c0ea86f50ada)))))) (q (q (q (q (q (w 0x14e25f87c30ac2 0x1a5403f813b01a9 0x68c18d80090216 0x14c18b80c280af) (w 0x106438a80570dd2 0x1340c380550b1a 0xe2c03886bd0092 0x1c0158719008a)) (q (w 0x1c2c16485768057 0x1fa438d825709a6 0x1c742b285010de2 0x4fc38683f308b6) (w 0xac36d82c300fa 0x1c72022c007017a 0xba4198843300ca 0x1be415283f30e2a))) (q (q (w 0x11435e82cd083e 0x1c38c81c1017a 0x12637481870056 0x1c2c14382bf00cd) (w 0xa9418b83230dfe 0x6b41668009066a 0x1b6c263838903a2 0xde4386840d0056)) (q (w 0x1be438a80b107ea 0x1eca026c41f000e 0x1bb407680c5004e 0xaec2b4830b00ce) (w 0x103402686f50502 0x1c341d58389098e 0xde4219844d0e3a 0xfcc02e8715076e)))) (q (q (q (w 0x107c05886f907ea 0xac36d81d1000e 0x11a026c0490dd2 0xde41ce83a100e6) (w 0x1f409f870d099e 0x12402686bd0586 0x3b2024c02b0db6 0x19c19a82d10c76)) (q (w 0x1f4263840d0d7a 0x113438683ab0712 0x1c541db83790866 0x1c7411383f507e6) (w 0xa0415d805d027e 0x6ec00486f50156 0x1b6c0e880070356 0x1732026c0490056))) (q (q (w 0x5ec159807b001e 0x1bd40e282810fea 0x1b8202ac7190db6 0x15e0d4832d059a) (w 0x1bd415d805503d5 0x1ccc30585f100ae 0x159424c86650cde 0xfcc1b2845b0e3a)) (q (w 0x36420f80b107ea 0x744003811507be 0x13042458049030e 0xac36d804d0e32) (w 0x125c049837280ab 0x199c3fa82850932 0x5ec159860f0e46 0x1bd40e282810ada))))) (q (q (q (q (w 0x1b6c1618719030e 0x42c10982e480af 0x15942d0808d0dfe 0xb2438e83ab0e16) (w 0x116c22684590e2a 0x1d9c00481290866 0x2f40d4832d1076 0xb0c03e813f00ae)) (q (w 0x130402a86bd0196 0x12402687190916 0x1b6c0e8800707be 0x65402240498056) (w 0x1b6c00386970dd2 0x1daa022c0490056 0x199c3fa84990102 0x664159860f0e46))) (q (q (w 0x11437a82810ada 0x74406582c3027e 0xac36d84c10916 0xbdc0358342808b) (w 0x7ac0688237069e 0x19d4259829303ce 0x1ce430585f10566 0x1264332866f0e66)) (q (w 0x74414082bb0332 0x1362b284c10916 0x13437a82cd054d 0xfcc1b2845b0e3a) (w 0x1af420f80b107ea 0xac36d8007008a 0x1f438640458092 0xb341dd813c809b)))) (q (q (q (w 0x2f415382b70ae6 0x12401586db000e 0xeea02ac0450e32 0x96c00a4057899e) (w 0x1ba438d830b078a 0xaec276850f0a0e 0x3dc037804a802b 0x5425285730f66)) (q (w 0x1c741d58067018a 0xedc22d844d081a 0x1be41fa83f30e2a 0x1f426386bd0162) (w 0x4fc02b870d0712 0x15437a82810576 0x74402480450e32 0x1e003802b0db6))) (q (q (w 0x1bd435e82bb00f9 0x1b6c1fa80bf016a 0x129c38684d10ae2 0x56003838100ae) (w 0x1bd41fa82bb027d 0x6e40de80210db6 0x560038381002a 0x14c01b808f0d9d)) (q (w 0x7540e981b10dd2 0xa0409f85610db6 0x1c540c386f50f86 0x106c38684bf0832) (w 0x1af406580150e32 0x9401083f5083e 0xb0c09f402b800e 0x1af401581b50db6))))))) (q (q (q (q (q (q (w 0x9401083f5083e 0xdec0264025800e 0xb3436d83f50d7a 0xa9c40f82b70aea) (w 0xae0128007017e 0x1c8c1fa80810fe9 0xacc386860f06f6 0xa0400380cb00fa)) (q (w 0x74400a87190ada 0xac37a82bb027e 0xe2439c83ce806f 0xdec24c870d0cca) (w 0x1af405a83f506ca 0xaec0cc813f006e 0x122c00381d10982 0x1c6401586f50ada))) (q (q (w 0x4d406b4037802a 0x2d401e82d30fba 0xf0c37940038006 0x18cc2008529071a) (w 0x199433681c90a96 0x23c12a40458712 0x165c36786b105d2 0x12638e845b0ebe)) (q (w 0x9cc27684f70e16 0x1c6c022879f092a 0x2c0ff81f909aa 0xa04012848b000e) (w 0x1b6c01586f50ada 0x72c20880cb006e 0x1c6425f856103a6 0x13dc024404d802a)))) (q (q (q (w 0x13b437482770e36 0x122c24c8495033a 0xac37a856d0502 0x12fc06580370db6) (w 0x16b2024c0150e32 0x1eec19e805387ba 0x72431986850802 0x124332866d0e66)) (q (w 0x15cc16781fd0e16 0x72c0ea81d3009a 0xe2425f84110ac2 0xd941bd801d0e1a) (w 0x1c6400583f507e6 0xac37a8025002a 0x1b6c00186bd0196 0x1c7200ec007006e))) (q (q (w 0xa5438a830d08a6 0xa042e8860100b2 0xd41c940498dea 0x11ac1e3803100b2) (w 0xf742d486550b8a 0x100c200813307b6 0x10442b081d503a6 0xc60658389097e)) (q (w 0xc438684d90741 0x12439981c90d0a 0x8c00c86cf07e2 0x32c00e80810176) (w 0x1c00580030d7a 0x1c6401586f50ada 0x7601b86db002a 0x55c1c9803501c5))))) (q (q (q (q (w 0x4cc0294023878e 0x72434284030802 0x2142d640318e66 0xc42e880e10192) (w 0x74c0ff80270046 0x158406581cb03aa 0x1af438a8389097e 0x106c20f84190e1a)) (q (w 0x7420285710aea 0x5438c80070016 0x1b6c01586f5004a 0x107c001400b806e) (w 0x1b6c00587c30d7a 0xe003802b006e 0xf3a003c81b0e35 0x72439c8401055a))) (q (q (w 0xa3c24c400b8712 0x2c31e866507ce 0x1c64245801586d6 0x1024261857709a2) (w 0x15bc00384e10e1a 0xadc001871307ae 0x199429083e6803b 0x122c1b5800b0c7a)) (q (w 0x12ec26887190ad6 0x1c4c20482b707ae 0x199424c40238006 0x122c25f80258016) (w 0xae0c381b70e32 0x18f400588310e31 0xa9c04080b307ce 0xe2c15b83d70056)))) (q (q (q (w 0x8c00187130812 0xadc01185768057 0x1c3200ec01d0dea 0x7600e802389c2) (w 0x15f4018c5bd0cc9 0x1c7437f8797050e 0xf5c152869f0622 0x122c00187130ad6)) (q (w 0x8242c085bc806b 0x16fc2f986df0bc6 0x7a402780510072 0x17c41f18221043e) (w 0x19bc29585290bf6 0x13e43c3873d0cca 0x5ec0d486e904b6 0x2943678009001a))) (q (q (w 0x61c01a8021015e 0x15ac0e886bd07ae 0x130424580030e26 0x15f401886b2801b) (w 0x1bfc38e86e9050e 0xa8c3e683250642 0x15dc269871b001a 0xf5c2b5848b0982)) (q (w 0x1c3438580030e26 0x1c642678576801b 0x1712006c70d001a 0x16a41f180d10a56) (w 0x5f42fd8401096e 0x1a6c35381c90e72 0x13f43f9858f0136 0x159c22281d107ae)))))) (q (q (q (q (q (w 0x1c6a018c57d050e 0x1c7437f80310eda 0xc8c19283110d9e 0x2403c81dd05d2) (w 0x1b440d681bd0dd2 0x61c38580030e26 0x122c1b58024806b 0x61c01a87190ad6)) (q (w 0x1bd415f82b707ae 0x1c4c20483890576 0x7436d84c70006 0x140427e80c0804b) (w 0x1ba42be84450fe6 0xc8437f86cf0e3a 0x20405782e9064a 0x9415382a30f9a))) (q (q (w 0x1bd4385800d0812 0x7436d82bb057e 0x1af4001871307ae 0x14043ec401d856e) (w 0x15f422287f309da 0x1b3c38e86e9004b 0xba419283210dfe 0xa8c3e68081015e)) (q (w 0xafc37a870b054e 0xc38983d70576 0xdac0154037856e 0x1c4c23b87190ad6) (w 0x52015c70d0006 0x15bc1eb848b097e 0x80c11d81d8802b 0xe0c002803d0f96)))) (q (q (q (w 0x1625384a50772 0xac37a80150e32 0xc38980370db6 0xa6201bc70d056e) (w 0x27401cc43f103a 0xd740b482e90d9e 0x7bc0ec824706c2 0xe201ec56f030e)) (q (w 0x3cc36780810612 0x1840b180d30146 0xf5c100826f04f6 0xc389856f0502) (w 0x81c1b680008073 0xb7416c83e7028a 0x1804304823d0e8a 0xd9a024c56f0532))) (q (q (w 0x194c2b183e10d26 0x15f416e86170c8e 0x1b3c195871d087a 0x1bfc024809d013e) (w 0x3fc1748337068a 0x39c03f836306c2 0x10407781f301e2 0x1ba403c803d0072)) (q (w 0x6e40d381b30012 0x5438586db0e32 0xa042b782b90576 0xadc001871307ae) (w 0x1c341c484250e2a 0x15c42138037030e 0x13d42514015880a 0x13b42808719037a))))) (q (q (q (q (w 0xc4420871b0b1e 0x1ba421e857d0112 0xc8438e86cf0dfe 0x1a7c17483230622) (w 0xc3898081054a 0x131c0e881870712 0x141438c40318e1a 0x11e400585c709da)) (q (w 0x18f4321882d0fe6 0x10fc401857d0f4e 0xc44367871d0dfe 0x1c4c1eb8323064a) (w 0x18f201cc3890006 0x10fc38c83e50016 0x2bc00486cf035a 0xf5c15281dd0042))) (q (q (w 0x2e15b80030e26 0xc400582e90071 0x1c342638037056e 0xac36d82bf0e16) (w 0x1a7c05280088017 0x1c6438e81ad037a 0x1c2c005856b0ace 0x1bd401586db057e)) (q (w 0x109438a8037002a 0x742028571084e 0x2e35e80030e26 0x96c33c85f103cd) (w 0x744263871b096a 0x1e9436d86e90a26 0x1c6438e81b70376 0x1c4c2a8856b0ace)))) (q (q (q (w 0x61c38683890006 0x1b3c209871a802b 0xcc427685130e16 0xc38987a50d3e) (w 0x1c2a00ec70d098e 0x15f42d086ff0622 0xae174858f05f6 0x13f425184f50e35)) (q (w 0x10f4420802b09da 0x294152801d0e3a 0x6f40dd80090dd2 0xb340018713035a) (w 0x74421287150ae2 0x76213870d098e 0x122c1b5873b079d 0x744263801d0e32))) (q (q (w 0x1c341c480030e26 0x11ca00ec187084e 0x19b40e486330e8a 0x12fc1b584990cca) (w 0x1b6c0db87190916 0xf5c0c38015003a 0x101400580030e26 0xe2421287150ae2)) (q (w 0x5635e84270e1a 0x7fc38c81cb079d 0xf3a00ec70d08ee 0x18f439c801d025e) (w 0x1b3c41887190fc6 0x20405780b301de 0x1c541c48015054e 0x15c421384250e1a)))))))) (q (q (q (q (q (q (q (w 0x1af416680030e26 0x9c04080f8802b 0x10041c883e7018a 0x19b40e486330e8a) (w 0x12fc1b584990cca 0xe241eb856b0916 0x50407b401d8812 0x188c159835b018a)) (q (w 0x79c25a87ef0abe 0xae39c873303a2 0x5435e82cd0aed 0x1ba43d1871c8063) (w 0x122c3cc84f909ee 0x135438c870d0e36 0xde25d877d09b2 0xdac25a883d07cd))) (q (q (w 0x15ac1eb83890812 0x167c3a040398916 0xc5438e86ff09ee 0x1bc413086e90f46) (w 0x1c3400684d30e36 0x12ec005856b0072 0xdc36d81d10546 0x5401882a70102)) (q (w 0xc38986bd059a 0x155c09587f28073 0x1ce435084b5096e 0x11141f2863d0c82) (w 0x19c0138800807b 0x187414387770282 0x1ba4363870b0dfe 0x74419783250632)))) (q (q (q (w 0x1c742b3803c8083 0x1c6c1c484090082 0x1c6426784cb0e1a 0xdc36d81d10072) (w 0x20405782e90d9e 0x1c4c1eb82a70546 0x1af4166800b0006 0xe601884bb002a)) (q (w 0x104015859f0e39 0x79c15285e905d2 0x2438d8261014a 0x6b40de84cb006a) (w 0xe24204801d0e32 0xb3400580030e26 0xc425d80150d7a 0xae0e88039030e))) (q (q (w 0x13b427b87db0e39 0x1bc413086e90fd2 0x134c38c871b0ad6 0xac386800d099e) (w 0xb3400580030e26 0x61c01880150d7a 0x74386400d8072 0x1df426c802b8e32)) (q (w 0xe40c3800d0db6 0x1c4c16680150062 0x1e42006c6bd0006 0x166427684330f26) (w 0xa0a00ac36b0b2e 0x1b3c37f809d0f6a 0xca4199831d0e16 0x15bc00583d7002a))))) (q (q (q (q (w 0xdac204800d0dea 0x16ba018c0030e26 0x1ce406885ab0e42 0x1994022808b0792) (w 0x17b43c8879906aa 0x63c37480310e3a 0x741b5819d033e 0x1c6c1c484090916)) (q (w 0x134426a870d0e32 0x15bc25d857109b2 0xc389800d0dea 0x190a00ec6bd05a6) (w 0x10f41f0863d019a 0xdac204856f07ae 0x1ba40ce8730806b 0x1c7400a803105d2))) (q (q (w 0x15dc2128715006a 0x15bc140800b07ae 0x1af4169800d0dea 0x12fc2458409003a) (w 0x56001871306d6 0x27407b816b0d9d 0xb4c00240318102 0x7416987a0800b)) (q (w 0x1f4c1f040358d7a 0x10242b783d7006a 0x1fe430487450e26 0x1bd400581b30dd2) (w 0x1c640028187001a 0x1af400e838b002a 0x42c37f40358006 0x2742be807f0d9e)))) (q (q (q (w 0x10f4401858f0102 0xc389856f07ae 0xe43d087148073 0xd41b284a309da) (w 0x7243508401018a 0x180430486050e8a 0x2c1eb830b0ff2 0xe24169800d0dea)) (q (w 0x240c387130812 0x6cc37481b9034e 0x1af400e838b000a 0xd600a87190006) (w 0x1a4c01cc7d500c5 0x18240e487390c66 0x18cc01c403d8c02 0xe630086090e72))) (q (q (w 0xba417981110dfd 0xeac21480390526 0x1464289850d0e36 0x1c743d087150f4a) (w 0x1e40d986e9006a 0x61c0dc81a70012 0x102400a8719000a 0xa04005838b0712)) (q (w 0x1c4c00686f50ade 0x7435e82d30006 0x1c72002c6bd0046 0x5e417484ed0b2e) (w 0x1c8c3338747092e 0xc389856f0016 0x1bd40cc848b098a 0x5600286db001a)))))) (q (q (q (q (q (w 0x98401384230e15 0xacc0f381eb018a 0x66400a860f0bd6 0x1af42bb84cf0e32) (w 0x3437a82810016 0x1436d84c503a2 0x11ec2d88434803b 0xfec29c82630a76)) (q (w 0x1c840f380d10a52 0x197415986b7096a 0x5430786730bd6 0x133c38c848b0332) (w 0x1bd4140800b0aee 0x1b6c26281d1001a 0x7438a8407000a 0x7638d80030e26))) (q (q (w 0x8e3e781cd0725 0x3e4040803d052d 0x15bc1e28023004e 0xe2403380cf018a) (w 0x102426281d10502 0xb42d58340806b 0x7ac129848f04c6 0x16d43eb84b503ce)) (q (w 0x180430387330e72 0xa5a016c4c503a2 0xd438a802d0062 0x33c06880c50ade) (w 0x744140838900ce 0x1b3a01ac409098a 0x5ac3c1403985fe 0x10b4237403d82e6)))) (q (q (q (w 0x16c039865f090e 0x3ec01380190096 0xc414a803d01ee 0x3142b786bd07ae) (w 0x1bd4140838900ce 0x1436d81d1001a 0x1c4c38684090016 0x19c425b40198006)) (q (w 0x16bc276852b0a7e 0xd9401981e10952 0x61c26280630992 0x10d41f04033878a) (w 0x1a4c25b87d50a52 0x18b40e487390e5a 0x7441eb80330c56 0xce2048389098a))) (q (q (w 0x1d141fe83d908d5 0x6430086090392 0xf5c01987150062 0x406880c50ade) (w 0x33c0c585ab0cae 0x744140838900ce 0xd40cb8409098a 0x1c4c35e800b0e1a)) (q (w 0x1b6c00686f50006 0x1c3401a879d000a 0x1af40018713003a 0x1b6c00686f50016) (w 0xca00cc71b000a 0x65c38c85ab0002 0x1c4c2b781990316 0x34421287150006))))) (q (q (q (q (w 0x1c341c48067019e 0x1bd414086bd084e 0x131400581d1001a 0x620280050db6) (w 0x1ba419b820d05c1 0xbac17e83590dfe 0x1c2c03082610b46 0x5040b4816702ba)) (q (w 0x20404e80f30d9e 0xa4c14b802705d2 0x33c000802d0046 0xf1403380c501a2) (w 0x109438687150712 0x1af400c8405084e 0x1bd42b782810016 0x7440018713001a))) (q (q (w 0x1436d871b098a 0x11b412183488003 0x43424282e305ca 0x1c54367816b0636) (w 0x1bfc219843d088a 0x167c07a874105f6 0x143c38e83ab0602 0x1294276851d0a36)) (q (w 0x6640c887190dd2 0x1bd42b7800b030e 0x7440018713001a 0x9842ba8573098a) (w 0x1af400082d10e16 0x6638d80050db6 0xbf438e87850dd1 0xa4c38c82e90602)))) (q (q (q (w 0x79c2f58723002a 0xb4438582610032 0x1af438d84c50002 0x1bd42b782810016) (w 0x7440018713001a 0x1b22000c0050db6 0x1ba42cb8509021a 0xbf437f871d0f5e)) (q (w 0xba400087bf0602 0x1c4c2b7800b0526 0x3437a82810006 0xb440b4835e802b) (w 0xcdc17480150e16 0x1ccc39187d70526 0x2742f485eb0d9e 0x2c35e882b03ce))) (q (q (w 0x3437a856f0502 0x1b6c0e880030e26 0xbd437f4019800a 0x5a40b786cf068a) (w 0x1c2c168835d06c6 0x1e2c374401d85d2 0x8e18082fd0e3a 0x1bd435e82e9003a)) (q (w 0xaa00ec001001a 0x15c42b984cb09a6 0x435e80030e26 0x12cc271852c8057) (w 0x4a016c7390b7a 0x14b400784b707f2 0xb4247848d0b56 0x1ac2d785b10cfe))))))) (q (q (q (q (q (q (w 0x7ac11780d1019e 0x1ce42da87d70566 0xa4c30086070e66 0xf5c00c824d003a) (w 0x1bd42b782810016 0x7440018713001a 0x429980050db6 0xd442c4871c801f)) (q (w 0x153438584ed0a26 0x9343ff83cb05a2 0x163c289871c8033 0xf841b283af0946) (w 0x101c3498435074a 0x155c25680190e2a 0xac00086bd07ae 0x130438c84c70e1a))) (q (q (w 0x18243a281c9001e 0x1ccc3eb86050d42 0x93400e82930c02 0xa0400187130ade) (w 0x1436d800d0dea 0x9641a140198016 0x1c74374857d04ae 0xb611785130a2a)) (q (w 0x1c54367816b0dc9 0xf9c2198435013a 0xb4251836507c2 0x642de84b907f2) (w 0xac00086bd07ae 0x130438c84c70e1a 0x18243a28739001e 0x1ccc15980d10fae)))) (q (q (q (w 0x93400e82930c02 0x74400187130ade 0x1bd414080050db6 0xf8200cc00b001a) (w 0x128c1b2868f0866 0x15e401683f90e3a 0x6424685bd0972 0x1c64015800107ae)) (q (w 0x1d1439c800f0982 0xacc06887d70c12 0x7414986010e66 0xc389856f049a) (w 0xa0400286db03a2 0x66005800d0dea 0x6425588230a59 0x429983d70cfe))) (q (q (w 0x1ccc3eb822f001e 0x93400e82930c02 0xa0400187130ade 0x1436d800d0dea) (w 0xb442bb40198016 0xcf4354402d8e16 0x97c00e85b10526 0x2c126801904a2)) (q (w 0x3437a856f0502 0x109c01680030e26 0x1b6c00784c70e1a 0x6635e802b000a) (w 0x1c8c14980150071 0x8a00ac1e50bd6 0x183c391829305d2 0x1bd42b782810016))))) (q (q (q (q (w 0xb40018713001a 0x3c263870d084e 0x401580050db6 0x1d8c38e401d8d7a) (w 0x3437a82e90602 0x109c01684c10e32 0x1b6c00784c70e1a 0x1af4000802b000a)) (q (w 0x10f4347871c8047 0x18243a283e10866 0x1c5420380230526 0xe841d183650796) (w 0x1c4c2b783d7004e 0x109c26087190006 0xac00784c70e1a 0x1bd414086bd0002))) (q (q (w 0x2c00286db001a 0x6400e87d7002a 0x131c3868427005a 0x2c35e802b001e) (w 0x3437a856f0502 0x1b6c0e880030e26 0x1d24374400b800a 0x61c0cc81910e32)) (q (w 0x1436d80010016 0x5d2000c00d0dea 0x1c6430784a70e5a 0x32c0e881990566) (w 0xaf42b78281030e 0x40018713012e 0x4cc034803a800b 0xbb406f81d50017)))) (q (q (q (w 0x16e433582b307fe 0x18f432387330392 0xf5c37387df0022 0x15bc140840b0196) (w 0x382006c097057a 0x16e41ff80df0016 0x32c31e86470392 0x2e04b82bd0816)) (q (w 0x3e1d0857503fd 0x83c28f86630755 0x1c74170859b0a22 0x10cc16b85850dfe) (w 0x15bc19b800b0d1a 0x40018713012e 0x17442de85bb05d2 0x9c01f80e10eae))) (q (q (w 0xf5c0e581d5001e 0x15bc140840b0196 0xc3898097057a 0x1c6424586db0002) (w 0x1c52005c70d094e 0xe842ba842103f6 0x1c3400587b1004e 0x1c640ce836b0dd2)) (q (w 0x341b28017094e 0x102c06580050db6 0x25c15e8281030e 0x1600080030e26) (w 0x136426888190e19 0x1c62005c6db001a 0x1f40cc870d099e 0x1c4c15e80050016)))))) (q (q (q (q (q (w 0x92a002c0010006 0x1b3c38584f70b3e 0x1e8c19683210e3a 0x1c6c38c81950dd2) (w 0x158438684d3099e 0xdc36d81d10586 0xa9c151808105d2 0xf5c25d85710ae6)) (q (w 0xc38980010816 0x2e00286f5030e 0x1114344400d8aee 0x1b9c03986a4801f) (w 0x3641c38027008e 0x2052008c56b0922 0x145c38d40158172 0x1c74380832f0b2e))) (q (q (w 0x1b3c0a6800f01be 0xb243858011002a 0x102c06583d7001a 0x2c00286f5030e) (w 0xb0c03e870d03b6 0xc389856b0002 0x66c0c684c10916 0x1c2a006c1950dd2)) (q (w 0xc8438e86cf001e 0x15d415187a3065a 0x102c06583d7001a 0xb0c00286f5030e) (w 0xc389856b0002 0xaa2006c1950dd2 0x340408091028e 0xc38981950dd2)))) (q (q (q (w 0x1437a81870002 0x1c6c3128714801b 0xa2c2be86490023 0x1ba437f856704ae) (w 0xcb418b870b0e3a 0x1b3c16482e90662 0x20404882a70552 0x1bd406c80030e26)) (q (w 0x1f438681db000a 0x129427680010586 0x61c005800d0e32 0xa1c37b83e6802b) (w 0xc5c38e86ff0ace 0x16a436140178662 0x1ccc2dc80c7056a 0xf9c017863d0c8e))) (q (q (w 0x6240c982c30dce 0x78c22783aa8033 0x31c2d3401d8a1a 0x68439985b90bce) (w 0x64014863d0c8e 0x1c742b386e707ce 0x24385801d02f6 0xaa415180a90592)) (q (w 0x102c06583d7002e 0x1437a80030e26 0xddc1b284a503a2 0x61c00584a706fa) (w 0x1f4386800d0e32 0x5e00a80010586 0x1f3439985cb0dfd 0xf9c385863d0592))))) (q (q (q (q (w 0x32c1eb8567001e 0x1bd400187130816 0x416181d1000a 0x3438c84a706ca) (w 0x1b3c00a81870016 0x168c385401d802e 0xc6438a8177003e 0xa8c3fe8593064a)) (q (w 0x1437a80d90006 0xb0c03e870d03b6 0x144c38d80170002 0x1c64252801d0e3a) (w 0x7e0c3800b001a 0x6406f85510e01 0x7c164870b029a 0x1c6c0c98189098a))) (q (q (w 0x1c743d485130dd2 0x5400b86cf003a 0x1c6425284a706ca 0xf5c0e882c3001a) (w 0x1c4c000840b0196 0x1437a81870006 0x1dc406f400d8016 0x1bfc0a682870672)) (q (w 0xc64367870b0ff6 0x560658331064a 0x170c24585310e31 0x19ac30780178e5a) (w 0x1bfc14383390afa 0xf5c00786cf1016 0x1c742b3800b0196 0xa8c40f8081002a)))) (q (q (q (w 0x3436d81870596 0x420580050dea 0x1b3a00cc0030e26 0xc8c37f86e9004a) (w 0x2c1eb87cd0642 0x20400a871d05d2 0x61c16582a3103e 0x1437a800d0db6)) (q (w 0x400187130816 0x1c2c3fd8018800b 0x5a002c001000a 0x19ac38d860f09aa) (w 0xa1c19c828b0afa 0x202c19686ff0dd2 0x1c742b3800f0d9e 0x207c1518081002a))) (q (q (w 0x1c4c20580cb07ae 0xb2c00082c10006 0x19ac30a85628017 0x1bfc14383390afa) (w 0x30c19883170e3a 0x1ab438a400d8582 0x53406f87fd0ba6 0x136400686cf0122)) (q (w 0x15ac24583b50e1a 0xb2c00581b70e32 0x1c4c20580cb07ae 0x416080050006) (w 0x1a4009803a8017 0x37c070813103aa 0x176415983ff05da 0x180430487330392))))))))) (q (q (q (q (q (q (w 0xa042b78097052e 0xf5c36d800b0dea 0xc389840b0196 0x2e00082c1000a) (w 0x15bc04b81170565 0x1084242400d8502 0x10cc0a0871508c6 0x1a3406f87e707fe)) (q (w 0x184c39685d90ca2 0x1c4c20580cb0c1e 0x2c03e870d0006 0x1ae2007c0010582) (w 0x38436080138052 0xbc00940178582 0x1c643a586e88027 0x131426082570e36))) (q (q (w 0x4c0f581e50976 0xcf400b85d70b6a 0x3c15982b50676 0x74400686f50816) (w 0x32c00282c10016 0x3e00187130002 0x554071875503c9 0xcf42e2801304be)) (q (w 0xacc15a86df0676 0x131400840138582 0x38c0f581590976 0x18442da81db01b2) (w 0x49a008c6130bb2 0xddc1e6845d026e 0xe8c3b181110216 0x6f42ba80090742)))) (q (q (q (w 0xc5c15482a5035a 0x1d2c374861d0dfe 0x1b3c040800d0dea 0x4406d80270122) (w 0x140e880950026 0x32c00187130816 0xb0403e870d0c4a 0x2c0ed800101b2)) (q (w 0xdc426e876e802f 0x126424b84b304a2 0x1c6424584c10fa2 0x1c542338465002e) (w 0x199c0ed80d90c4a 0x18442f285b50c1e 0xbc309865107fe 0x3c04a80130022))) (q (q (w 0xb040e8807d0e1a 0xc389840b000a 0x4600580010196 0x66262826103cd) (w 0x6438d84d30021 0x25400986110b6a 0x1c4c20580cb001e 0x1c340e880050006)) (q (w 0x4160800b00fa 0x18943f38714801f 0x176400c871b002e 0x184430984cf0b6a) (w 0x15542b582b30e32 0x74403e870d001e 0x1c4c160800b03b6 0x406580d90006))))) (q (q (q (q (w 0xc943b1400b800a 0x15ac2b387190e3a 0x1b3c0a0857e801f 0xad404c80df066e) (w 0x18f432387330b72 0xa8438e40118196 0xf5c00888030d1a 0x189438a82c90816)) (q (w 0x134c00781db01b2 0x1bd438d807d0e1a 0x1416181d1001a 0x2c38580010196) (w 0x1b3a007c0030e26 0x20404882a50646 0xb2400080030e26 0xbc2009c00b0e16))) (q (q (w 0x1b3c37f84fd088a 0xc8c188871d0dd2 0x5e17483250642 0x79c143813304a5) (w 0x17c415982b507fe 0x18f432387330392 0x1c5200cc2c30196 0x133c3fe85d90132)) (q (w 0x15ac15987190c26 0x1c7200ec0cb0aaa 0x1a3421984450b32 0xb2403e870d003a) (w 0x102c005870b002e 0x3c262801907ae 0xb0c00686f50026 0x400281d10196)))) (q (q (q (w 0x1bc200cc0030e26 0x6a438c86e90ad6 0x1b3c0948009035a 0xa8c15280210032) (w 0xb24009800f002e 0x744161800d0dea 0x420580cb07ae 0x1c2c00280030e26)) (q (w 0xc8c06140098016 0x10c20b870c801f 0xc4400b86ff050e 0xb3c20580d907ae) (w 0x7421d40198e16 0x1c341cd87150022 0x643f68719076a 0x3437a800f0d9e))) (q (q (w 0x420580cb07ae 0xb3c00280030e26 0x2c38580090db6 0x26431f843a801b) (w 0xed4386839b0e2a 0x1fb436787190ad6 0x4620583d7001e 0x1c54176839b0e19)) (q (w 0xa5c30081df0392 0x6620582810ade 0x1354021801b0e29 0x1ba438d80070202) (w 0x5419080170e3a 0x3c00886cf05d2 0x340e980190dea 0x102c06580d907ae)))))) (q (q (w 0x1400187130002 0x1c2c00486db059e 0x1fb438c40078016 0x1c3438d83b5002e) (w 0x1c3e1805f02fe 0x420580d907ae 0x1c2c00280030e26 0x1600486db0016)) (q (w 0x1404b80130de9 0x187130002 0x0 0x0) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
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
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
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
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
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
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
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
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1451 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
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
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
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
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h63 h89 h105 h113 h123 h124 h125 h128
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u113 := negOk (f:=f) (i:=113) (fun eq => h113 ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u123 (R u121 Z2930 121) 123)
  have u59 := (R u123 Z2999 123)
  have u127 := (R u124 (R u123 (R u121 Z3026 121) 123) 124)
  have u115 := (R u124 (R u123 (R u121 Z3027 121) 123) 124)
  have u107 := (R u124 (R u123 (R u121 Z3028 121) 123) 124)
  have u91 := (R u124 (R u123 (R u121 Z3029 121) 123) 124)
  have u60 := (R u124 Z3052 124)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3937 u63 63) u127 127)
  have u67 := (R (R Z3938 u63 63) u127 127)
  have u27 := (R (R (R Z4049 u63 63) u91 91) u127 127)
  have u33 := (R (R Z4101 u63 63) u127 127)
  have u97 := (R (R Z4102 u63 63) u127 127)
  have u39 := (R (R Z4130 u63 63) u127 127)
  have u103 := (R (R Z4131 u63 63) u127 127)
  have u43 := (R (R (R Z4146 u63 63) u107 107) u127 127)
  have u51 := (R (R (R Z4161 u63 63) u115 115) u127 127)
  have u99 := (R (R (R (R (R Z1817 u67 67) u97 97) u103 103) u107 107) u115 115)
  have good : Claims4 f s311015 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z1021,(R (R u43 Z2194 43) u59 59),Z3563⟩,⟨Z440,(R u57 (R u27 Z1239 27) 57),Z2461,Z3826⟩,⟨Z602,Z1513,Z2771,Z4067⟩,⟨(R u65 Z843 65),Z1758,(R u57 Z3124 57),(R u65 Z843 65)⟩⟩,⟨⟨(R u65 Z69 65),Z1102,(R u124 Z2266 124),Z3615⟩,⟨Z462,(R Z1335 u89 89),Z2586,Z3876⟩,⟨Z685,Z1537,Z2802,Z685⟩,⟨Z889,(R Z1868 u99 99),Z3280,Z889⟩⟩,⟨⟨Z184,(R u71 Z1167 71),Z2343,Z3710⟩,⟨Z487,(R u27 Z1400 27),(R u51 Z2651 51),Z3961⟩,⟨Z758,(R u27 Z1565 27),Z2885,Z758⟩,⟨Z912,Z2011,Z3353,Z912⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z1200,Z2379,Z3762⟩,⟨Z570,(R (R Z1495 u89 89) u125 125),(R u37 Z2710 37),Z4002⟩,⟨Z788,(R Z1657 u128 128),(R u57 Z2928 57),Z788⟩,⟨Z982,Z2138,Z3455,Z982⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R Z1049 u5 5),(R u43 Z2225 43),Z3569⟩,⟨Z447,(R u57 (R u27 Z1250 27) 57),(R Z2487 u128 128),Z3831⟩,⟨Z628,Z1517,Z2781,Z4075⟩,⟨Z865,(R u51 (R u43 Z1773 43) 51),Z3180,Z865⟩⟩,⟨⟨Z155,Z1123,Z2276,Z3632⟩,⟨Z472,(R (R Z1339 u89 89) u122 122),(R (R Z2592 u113 113) u122 122),Z3881⟩,⟨Z704,Z1541,(R u51 Z2807 51),Z704⟩,⟨Z895,(R u101 Z1901 101),Z3319,Z895⟩⟩,⟨⟨(R Z189 u67 67),(R u71 Z1174 71),Z2356,Z3716⟩,⟨(R u27 Z499 27),(R u124 Z1433 124),Z2666,Z3971⟩,⟨Z768,(R (R Z1604 u91 91) u127 127),Z2908,Z768⟩,⟨Z916,Z2030,Z3386,Z916⟩⟩,⟨⟨(R u7 Z339 7),Z1206,(R u43 Z2395 43),Z3778⟩,⟨Z583,Z1500,(R u101 Z2742 101),(R (R Z4016 u63 63) u127 127)⟩,⟨Z796,Z1724,(R u57 Z2953 57),Z796⟩,⟨Z993,Z2143,Z3508,Z993⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1056,(R u43 Z2232 43),Z3577⟩,⟨Z453,Z1309,Z2541,Z3841⟩,⟨Z644,Z1527,Z2788,Z4138⟩,⟨Z875,Z1842,Z3184,Z875⟩⟩,⟨⟨Z159,(R u7 Z1139 7),(R (R Z2325 u105 105) u125 125),Z3656⟩,⟨Z479,(R (R u27 Z1364 27) u59 59),(R (R u51 Z2615 51) u59 59),Z3941⟩,⟨(R u7 Z723 7),Z1545,(R (R (R Z2858 u103 103) u115 115) u127 127),(R u7 Z723 7)⟩,⟨Z902,(R u37 Z1915 37),Z3328,Z902⟩⟩,⟨⟨Z267,Z1187,Z2366,Z3722⟩,⟨(R u43 (R u27 Z512 27) 43),(R u124 Z1439 124),(R u124 Z2688 124),Z3981⟩,⟨Z773,Z1615,(R u57 Z2916 57),Z773⟩,⟨(R u51 (R u27 Z926 27) 51),(R Z2059 u103 103),Z3432,(R u51 (R u27 Z926 27) 51)⟩⟩,⟨⟨(R u71 Z366 71),Z1215,Z2435,Z3784⟩,⟨Z590,Z1504,Z2758,Z4028⟩,⟨Z802,Z1729,(R u124 (R u123 Z3086 123) 124),Z802⟩,⟨Z1007,(R (R Z2164 u105 105) u122 122),Z3515,Z1007⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z1073 u69 69),(R u124 Z2261 124),Z3596⟩,⟨Z457,Z1313,Z2565,Z3868⟩,⟨Z675,Z1533,Z2796,(R (R Z4157 u63 63) u127 127)⟩,⟨Z879,Z1860,(R (R (R Z3207 u122 122) u125 125) u128 128),Z879⟩⟩,⟨⟨(R Z163 u3 3),(R u71 Z1158 71),Z2339,Z3665⟩,⟨Z483,(R u27 Z1395 27),(R (R u51 Z2620 51) u59 59),Z3951⟩,⟨(R u71 Z745 71),(R u27 Z1554 27),Z2868,(R u71 Z745 71)⟩,⟨Z906,(R u101 Z1937 101),Z3339,Z906⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z1194,Z2373,Z3757⟩,⟨Z546,Z1468,(R u124 Z2693 124),Z3997⟩,⟨Z777,Z1631,(R u57 Z2924 57),Z777⟩,⟨(R (R (R Z969 u67 67) u91 91) u115 115),(R u57 Z2070 57),Z3437,(R (R (R Z969 u67 67) u91 91) u115 115)⟩⟩,⟨⟨Z387,Z1222,Z2443,Z3792⟩,⟨Z596,Z1508,Z2766,Z4053⟩,⟨Z810,Z1752,(R u57 Z3110 57),Z810⟩,⟨Z1017,(R u43 Z2179 43),Z3531,Z1017⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1022,(R (R u43 Z2195 43) u59 59),Z3564⟩,⟨Z441,(R u57 Z1242 57),Z2479,Z3827⟩,⟨Z605,Z1514,Z2772,Z4070⟩,⟨(R u65 Z849 65),(R Z1760 u97 97),Z3158,(R u65 Z849 65)⟩⟩,⟨⟨(R u65 Z70 65),Z1104,Z2267,Z3616⟩,⟨Z467,(R (R Z1336 u89 89) u122 122),(R (R Z2588 u113 113) u122 122),Z3877⟩,⟨Z698,Z1538,Z2803,Z698⟩,⟨Z891,(R Z1869 u99 99),Z3284,Z891⟩⟩,⟨⟨Z186,(R u71 Z1169 71),Z2345,Z3712⟩,⟨Z488,(R u27 Z1402 27),(R u51 Z2653 51),Z3962⟩,⟨Z759,(R Z1577 u63 63),Z2888,Z759⟩,⟨Z913,Z2023,Z3382,Z913⟩⟩,⟨⟨Z334,Z1201,Z2382,Z3763⟩,⟨Z571,(R (R Z1496 u89 89) u125 125),(R u37 Z2714 37),Z4008⟩,⟨Z790,(R Z1658 u128 128),(R (R u57 Z2929 57) u59 59),Z790⟩,⟨Z986,Z2139,Z3456,Z986⟩⟩⟩,⟨⟨⟨Z35,Z1050,(R u43 Z2227 43),Z3570⟩,⟨Z450,(R u57 (R u27 Z1251 27) 57),(R u57 (R u51 Z2490 51) 57),Z3832⟩,⟨Z631,Z1518,Z2783,(R (R Z4078 u63 63) u127 127)⟩,⟨Z866,Z1818,Z3181,Z866⟩⟩,⟨⟨Z156,Z1124,(R u37 Z2278 37),Z3652⟩,⟨Z473,(R u27 Z1346 27),(R u51 Z2595 51),Z3892⟩,⟨Z705,Z1542,(R u51 Z2813 51),Z705⟩,⟨Z897,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),Z3321,Z897⟩⟩,⟨⟨(R Z190 u67 67),(R u71 Z1175 71),Z2361,Z3718⟩,⟨(R u43 (R u27 Z503 27) 43),(R u124 Z1435 124),(R u124 Z2684 124),Z3973⟩,⟨Z769,(R (R Z1605 u91 91) u127 127),(R Z2910 u128 128),Z769⟩,⟨Z917,Z2054,Z3390,Z917⟩⟩,⟨⟨(R u7 Z340 7),Z1209,(R (R Z2406 u39 39) u63 63),Z3780⟩,⟨Z584,Z1501,(R (R Z2748 u113 113) u125 125),Z4018⟩,⟨Z797,Z1726,(R u57 Z2954 57),Z797⟩,⟨Z994,Z2154,Z3509,Z994⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1058,Z2234,Z3578⟩,⟨Z454,Z1310,Z2560,Z3854⟩,⟨(R Z647 u69 69),Z1528,Z2790,(R (R Z4139 u63 63) u127 127)⟩,⟨Z876,Z1843,Z3204,Z876⟩⟩,⟨⟨Z160,(R u7 Z1143 7),Z2329,Z3658⟩,⟨Z480,(R (R u27 Z1365 27) u59 59),(R (R u51 Z2616 51) u59 59),Z3942⟩,⟨(R u7 Z725 7),Z1546,Z2859,(R u7 Z725 7)⟩,⟨Z903,(R u101 Z1932 101),Z3333,Z903⟩⟩,⟨⟨Z287,Z1189,Z2367,Z3724⟩,⟨Z520,(R u124 Z1440 124),(R u124 Z2690 124),Z3983⟩,⟨Z774,Z1627,(R u57 Z2917 57),Z774⟩,⟨(R u51 (R u27 Z932 27) 51),(R Z2060 u103 103),Z3433,(R u51 (R u27 Z932 27) 51)⟩⟩,⟨⟨(R u71 Z367 71),Z1219,Z2437,Z3786⟩,⟨Z593,Z1505,Z2760,Z4030⟩,⟨Z803,(R Z1734 u33 33),(R u124 (R u123 Z3087 123) 124),Z803⟩,⟨Z1008,(R (R Z2166 u105 105) u122 122),Z3519,Z1008⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1092,(R u124 Z2263 124),Z3610⟩,⟨Z458,Z1314,Z2566,Z3873⟩,⟨Z676,Z1534,Z2797,(R (R Z4164 u63 63) u127 127)⟩,⟨Z880,Z1862,(R (R Z3209 u122 122) u125 125),Z880⟩⟩,⟨⟨(R Z164 u3 3),(R u71 Z1161 71),Z2340,Z3670⟩,⟨Z484,(R u27 Z1396 27),Z2647,Z3958⟩,⟨(R u71 Z748 71),(R u27 Z1558 27),Z2869,(R u71 Z748 71)⟩,⟨Z908,(R u101 Z1938 101),Z3341,Z908⟩⟩,⟨⟨(R u71 Z320 71),Z1195,Z2374,Z3758⟩,⟨Z557,Z1469,Z2700,(R (R Z3998 u63 63) u127 127)⟩,⟨Z778,Z1632,(R u57 Z2925 57),Z778⟩,⟨Z970,(R u57 (R u43 Z2076 43) 57),Z3439,Z970⟩⟩,⟨⟨(R u1 Z389 1),Z1225,Z2456,Z3820⟩,⟨Z597,Z1510,Z2767,Z4056⟩,⟨Z811,Z1753,(R u57 Z3111 57),Z811⟩,⟨Z1018,(R u43 Z2188 43),Z3534,Z1018⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z1023,Z2223,Z3566⟩,⟨Z443,(R u57 Z1245 57),(R Z2484 u128 128),Z3829⟩,⟨(R Z625 u5 5),Z1515,Z2773,Z4072⟩,⟨(R (R Z859 u89 89) u113 113),(R Z1761 u97 97),Z3168,(R (R Z859 u89 89) u113 113)⟩⟩,⟨⟨(R u65 Z71 65),Z1106,(R u124 Z2268 124),Z3619⟩,⟨Z469,(R (R Z1337 u89 89) u122 122),(R (R Z2589 u113 113) u122 122),Z3878⟩,⟨Z700,Z1539,Z2805,Z700⟩,⟨Z892,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),(R (R Z3289 u60 60) u63 63),Z892⟩⟩,⟨⟨Z187,(R u71 Z1171 71),Z2348,Z3713⟩,⟨Z493,Z1431,(R u51 Z2654 51),Z3964⟩,⟨Z764,Z1581,(R Z2906 u128 128),Z764⟩,⟨Z914,Z2028,Z3384,Z914⟩⟩,⟨⟨(R u7 Z335 7),Z1202,(R u43 Z2383 43),Z3775⟩,⟨Z572,(R (R Z1498 u89 89) u125 125),(R u101 Z2729 101),Z4010⟩,⟨Z791,Z1712,(R u57 Z2951 57),Z791⟩,⟨Z991,Z2140,Z3477,Z991⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z1051,(R u43 Z2228 43),Z3572⟩,⟨Z451,Z1288,(R u57 (R u51 Z2499 51) 57),Z3833⟩,⟨Z635,Z1519,Z2784,(R (R Z4113 u63 63) u127 127)⟩,⟨Z868,Z1839,Z3182,Z868⟩⟩,⟨⟨Z157,Z1125,(R u101 Z2304 101),Z3653⟩,⟨Z476,(R u27 Z1349 27),(R u51 Z2597 51),Z3939⟩,⟨(R u7 Z713 7),Z1543,(R (R Z2830 u39 39) u63 63),(R u7 Z713 7)⟩,⟨Z899,(R u37 Z1910 37),Z3322,Z899⟩⟩,⟨⟨Z261,Z1182,Z2362,Z3719⟩,⟨(R u43 Z506 43),(R u124 Z1436 124),Z2686,Z3978⟩,⟨Z770,Z1606,(R Z2911 u128 128),Z770⟩,⟨(R u27 Z919 27),Z2056,Z3412,(R u27 Z919 27)⟩⟩,⟨⟨(R u7 Z341 7),Z1210,Z2412,Z3782⟩,⟨Z586,Z1502,Z2753,Z4022⟩,⟨Z798,Z1727,(R u57 Z2955 57),Z798⟩,⟨Z995,Z2158,Z3510,Z995⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1067,Z2236,Z3579⟩,⟨Z455,Z1311,Z2562,Z3861⟩,⟨Z652,Z1531,Z2792,(R (R Z4152 u63 63) u127 127)⟩,⟨Z877,Z1856,(R (R (R Z3205 u122 122) u125 125) u128 128),Z877⟩⟩,⟨⟨Z161,(R u7 Z1148 7),Z2330,Z3660⟩,⟨Z481,(R (R u27 Z1366 27) u59 59),(R (R u51 Z2618 51) u59 59),Z3944⟩,⟨(R u71 Z736 71),Z1549,Z2861,(R u71 Z736 71)⟩,⟨Z904,(R u101 Z1934 101),Z3335,Z904⟩⟩,⟨⟨(R Z295 u69 69),Z1191,Z2368,Z3752⟩,⟨(R (R (R Z544 u67 67) u91 91) u107 107),(R Z1441 u91 91),(R u124 Z2691 124),Z3984⟩,⟨Z775,Z1628,(R u57 Z2918 57),Z775⟩,⟨(R u51 (R u27 Z935 27) 51),(R Z2061 u103 103),Z3434,(R u51 (R u27 Z935 27) 51)⟩⟩,⟨⟨(R u71 Z368 71),Z1220,Z2438,Z3789⟩,⟨Z594,Z1506,Z2762,(R (R Z4033 u63 63) u127 127)⟩,⟨Z806,Z1749,(R u124 (R u123 Z3088 123) 124),Z806⟩,⟨Z1010,(R (R Z2167 u105 105) u122 122),Z3521,Z1010⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z1097,Z2264,Z3613⟩,⟨Z459,Z1325,Z2579,Z3874⟩,⟨Z678,Z1535,Z2798,(R (R Z4167 u63 63) u127 127)⟩,⟨Z882,(R Z1865 u99 99),Z3278,Z882⟩⟩,⟨⟨Z181,(R u71 Z1163 71),Z2341,Z3707⟩,⟨Z485,(R u27 Z1397 27),(R u51 Z2648 51),(R (R Z3959 u63 63) u127 127)⟩,⟨(R u71 Z749 71),(R u27 Z1559 27),Z2874,(R u71 Z749 71)⟩,⟨Z910,(R u101 Z1939 101),Z3351,Z910⟩⟩,⟨⟨(R u71 Z321 71),Z1197,Z2376,Z3759⟩,⟨Z567,Z1470,(R u37 Z2703 37),Z3999⟩,⟨Z785,(R Z1654 u128 128),(R u57 Z2926 57),Z785⟩,⟨Z973,(R u57 (R u43 Z2080 43) 57),Z3446,Z973⟩⟩,⟨⟨(R u65 Z418 65),Z1226,Z2457,Z3823⟩,⟨Z598,Z1511,Z2768,Z4063⟩,⟨Z833,Z1754,(R u57 Z3112 57),Z833⟩,⟨Z1019,(R (R u43 Z2191 43) u59 59),Z3545,Z1019⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z1028,(R u43 Z2224 43),Z3568⟩,⟨Z446,(R u57 (R u27 Z1248 27) 57),(R Z2486 u128 128),Z3830⟩,⟨Z626,Z1516,Z2780,Z4073⟩,⟨Z864,(R Z1763 u97 97),Z3179,Z864⟩⟩,⟨⟨Z141,Z1117,(R u124 Z2269 124),Z3620⟩,⟨Z470,(R (R Z1338 u89 89) u122 122),(R (R Z2591 u113 113) u122 122),Z3879⟩,⟨Z701,Z1540,Z2806,Z701⟩,⟨Z894,(R u101 Z1892 101),Z3317,Z894⟩⟩,⟨⟨(R Z188 u67 67),(R u71 Z1172 71),Z2349,Z3715⟩,⟨(R u27 Z496 27),Z1432,(R u51 Z2657 51),Z3965⟩,⟨Z765,Z1582,(R Z2907 u128 128),Z765⟩,⟨Z915,Z2029,Z3385,Z915⟩⟩,⟨⟨(R u7 Z337 7),Z1205,(R u43 Z2389 43),Z3776⟩,⟨Z581,(R (R Z1499 u89 89) u125 125),(R u101 Z2736 101),Z4015⟩,⟨Z795,Z1723,(R u57 Z2952 57),Z795⟩,⟨Z992,Z2141,Z3488,Z992⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1054,(R u43 Z2230 43),Z3574⟩,⟨Z452,Z1302,(R u57 (R u51 Z2503 51) 57),Z3835⟩,⟨Z641,Z1520,Z2786,Z4134⟩,⟨Z873,Z1841,Z3183,Z873⟩⟩,⟨⟨Z158,(R u7 Z1137 7),(R u101 Z2311 101),Z3654⟩,⟨Z478,(R (R u27 Z1363 27) u59 59),(R u51 Z2604 51),Z3940⟩,⟨(R u7 Z722 7),Z1544,(R (R (R Z2857 u103 103) u115 115) u127 127),(R u7 Z722 7)⟩,⟨Z901,(R u37 Z1911 37),Z3327,Z901⟩⟩,⟨⟨Z264,Z1183,Z2365,Z3721⟩,⟨(R u43 (R u27 Z509 27) 43),(R u124 Z1438 124),(R u124 Z2687 124),(R (R Z3979 u63 63) u127 127)⟩,⟨Z771,Z1608,(R u57 Z2915 57),Z771⟩,⟨(R u27 Z922 27),Z2057,Z3420,(R u27 Z922 27)⟩⟩,⟨⟨(R u71 Z365 71),Z1213,(R (R (R Z2434 u103 103) u107 107) u127 127),Z3783⟩,⟨Z587,Z1503,Z2755,Z4025⟩,⟨Z801,Z1728,(R u57 Z2956 57),Z801⟩,⟨Z997,Z2161,Z3512,Z997⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z1072 u69 69),Z2238,Z3589⟩,⟨Z456,Z1312,Z2563,Z3866⟩,⟨Z667,Z1532,Z2794,Z4154⟩,⟨Z878,Z1857,(R (R (R Z3206 u122 122) u125 125) u128 128),Z878⟩⟩,⟨⟨(R Z162 u3 3),(R u7 Z1149 7),Z2332,Z3663⟩,⟨Z482,Z1394,(R (R u51 Z2619 51) u59 59),Z3945⟩,⟨(R u71 Z739 71),Z1553,Z2867,(R u71 Z739 71)⟩,⟨Z905,(R u101 Z1936 101),Z3337,Z905⟩⟩,⟨⟨(R Z296 u69 69),Z1193,Z2372,Z3753⟩,⟨(R (R (R Z545 u67 67) u91 91) u107 107),Z1451,Z2692,Z3990⟩,⟨Z776,Z1629,(R u57 Z2923 57),Z776⟩,⟨Z944,(R u57 (R u43 Z2067 43) 57),Z3436,Z944⟩⟩,⟨⟨(R u71 Z369 71),Z1221,Z2439,Z3791⟩,⟨Z595,Z1507,Z2764,Z4050⟩,⟨Z807,Z1750,(R (R u124 (R Z3104 u122 122) 124) u128 128),Z807⟩,⟨Z1015,(R (R Z2168 u105 105) u122 122),Z3527,Z1015⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z1098,(R u124 Z2265 124),Z3614⟩,⟨Z460,Z1326,Z2583,Z3875⟩,⟨Z684,Z1536,Z2799,Z684⟩,⟨Z884,(R Z1866 u99 99),Z3279,Z884⟩⟩,⟨⟨Z183,(R u71 Z1165 71),Z2342,Z3708⟩,⟨Z486,(R u27 Z1399 27),(R u51 Z2650 51),Z3960⟩,⟨(R u71 Z751 71),(R u27 Z1564 27),Z2882,(R u71 Z751 71)⟩,⟨Z911,(R u101 Z1941 101),Z3352,Z911⟩⟩,⟨⟨(R u71 Z330 71),Z1199,Z2377,Z3760⟩,⟨Z569,(R Z1494 u89 89),(R u37 Z2708 37),Z4001⟩,⟨Z787,(R Z1655 u128 128),(R u57 Z2927 57),Z787⟩,⟨Z976,Z2117,Z3452,Z976⟩⟩,⟨⟨(R (R Z436 u89 89) u105 105),Z1227,Z2460,Z3825⟩,⟨Z599,Z1512,Z2770,(R (R Z4064 u63 63) u127 127)⟩,⟨(R u65 Z840 65),Z1755,(R u57 Z3123 57),(R u65 Z840 65)⟩,⟨Z1020,(R (R u43 Z2193 43) u59 59),Z3551,Z1020⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
