import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1
import Mathlib
namespace Q7.Orbit003356
def adjacent (p x : Nat) : Bool := [1,2,4,8,16,32].contains (p ^^^ x)

def odd6 (x : Nat) : Bool :=
  ((List.range 6).countP x.testBit % 2 == 1)


-- Only the disjoint successive pairs of the projected walk are needed.
def paired : List Nat → Prop
  | [] => True
  | [_] => False
  | x :: y :: xs => adjacent x y = true ∧ paired xs


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem flip (x y : Nat) (hx : x < 64) (a : adjacent x y) :
    odd6 x != odd6 y := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => odd6 i.val != odd6 (i.val ^^^ k)) = true := by decide
  have t := List.all_eq_true.mp (all ⟨x,hx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at t
  exact t

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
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

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
-- true indexes odd holes (the two even ports).
def fstPort (b : Bool) : Nat := if b then 0 else 28
def sndPort (b : Bool) : Nat := if b then 48 else 44
def common (b : Bool) : List Nat := if b then [16,32] else [12,60]
def exclL (b : Bool) : List Nat := if b then [1,2,4,8] else [20,24,29,30]
def exclR (b : Bool) : List Nat := if b then [49,50,52,56] else [36,40,45,46]
def region (b : Bool) := common b ++ exclL b ++ exclR b
def columns (b : Bool) := (List.range 64).filter (fun x => odd6 x == b)
def outside (b : Bool) := (columns b).filter (fun x => !(region b).contains x)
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

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem missing_append (w a b : List Nat) :
    missing w (a++b) = missing w a + missing w b := by simp [missing,List.filter_append]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem demand (w ns : List Nat) (x : Nat) (nsOk : ns.Nodup ∧ ns.length = 6 ∧ ∀ y ∈ ns, adjacent x y)
    (degree : w.countP (adjacent x) ≤ 2) : 4 ≤ missing w ns := by
  have part := partition ns w (adjacent x)
  have all (l : List Nat) (h : ∀ y ∈ l, adjacent x y) : l.countP (adjacent x) = l.length := by
    induction l with
    | nil => rfl
    | cons y ys ih =>
      simp [h y (by simp),ih (fun z hz => h z (by simp [hz]))]
  have sub := subsetCount ns w (adjacent x) nsOk.1
  rw [all ns nsOk.2.2,all _ (fun y hy => nsOk.2.2 y (List.mem_filter.mp hy).1),
    all _ (fun y hy => nsOk.2.2 y (List.mem_filter.mp hy).1)] at part
  rw [all _ (fun y hy => nsOk.2.2 y (List.mem_filter.mp hy).1)] at sub
  unfold missing; omega

structure PoolCut (w : List Nat) (b : Bool) : Prop where
  eight : missing w (columns b) = 8
  left : 4 - missing w (common b) ≤ missing w (exclL b)
  right : 4 - missing w (common b) ≤ missing w (exclR b)
  outer : missing w (outside b) ≤ missing w (common b)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem geometry (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w)
    (degree : ∀ p ∈ [0,28,44,48], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
  have eight := balanceBoth w bounds nd size pairs b
  have dl := demand w (common b ++ exclL b) (fstPort b) (by cases b <;> decide)
    (degree _ (by cases b <;> decide))
  have dr := demand w (common b ++ exclR b) (sndPort b) (by cases b <;> decide)
    (degree _ (by cases b <;> decide))
  have sub : region b ++ outside b ⊆ columns b := by cases b <;> decide
  have nod : (region b ++ outside b).Nodup := by cases b <;> decide
  have bound : missing w (region b ++ outside b) ≤ missing w (columns b) := by
    apply List.Nodup.length_le_of_subset (nod.sublist List.filter_sublist)
    intro x hx
    obtain ⟨m,u⟩ := List.mem_filter.mp hx
    exact List.mem_filter.mpr ⟨sub m,u⟩
  simp only [region,missing_append] at dl dr bound
  exact ⟨eight,by omega,by omega,by omega⟩
end Q7.Orbit003356
namespace Q7.Orbit003356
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

end Q7.Orbit003356
namespace Cert003356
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
end Cert003356
namespace Cert003356
open Q7.Orbit003356
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,28,44,48]
def pin (x : Nat) := ports.contains x
def goodNs (x : Nat) (ns : List Nat) : Prop :=
  ns.Nodup ∧ ∀ y ∈ ns, adjacent x y = true
instance (x ns) : Decidable (goodNs x ns) := by unfold goodNs; infer_instance

def present (f : Assignment) (x : Nat) := f (slot x 0) = true ∨ f (slot x 1) = true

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
  limit : ∀ b xs cs, xs.Nodup → cs.Nodup → xs ⊆ outside b → cs ⊆ common b →
    xs.length + cs.length = 3 → (∀ y ∈ cs, present f y) → ∃ x ∈ xs, present f x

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
def regionList (b : Bool) : List Nat :=
  if b then [7,11,13,14,19,21,22,25,26,31,35,37,38,41,42,47,55,59,61,62]
  else [3,5,6,9,10,15,17,18,23,27,33,34,39,43,51,53,54,57,58,63]
def which (s t x : Nat) := if x < 32 then s else t
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem poolC (b : Bool) (xs cs : List Nat) (s t : Nat)
    (h : xs.Nodup ∧ cs.Nodup ∧ xs ⊆ regionList b ∧ cs ⊆ common b ∧
      xs.length + cs.length = 3 ∧ s<2 ∧ t<2) :
    Valid f (lits both xs ||| lits (fun y => neg (slot y (which s t y))) cs) := by
  obtain ⟨nx,nc,xo,cc,len,hs,ht⟩ := h
  have sub : regionList b ⊆ outside b := by cases b <;> decide
  by_cases a : ∀ y ∈ cs, f (slot y (which s t y)) = true
  · have pc : ∀ y ∈ cs, present f y := by
      intro y hy
      have e := a y hy
      have dy : which s t y < 2 := by unfold which; split <;> assumption
      rcases (show which s t y = 0 ∨ which s t y = 1 by omega) with g|g
      · rw [g] at e; exact Or.inl e
      · rw [g] at e; exact Or.inr e
    obtain ⟨x,hx,p⟩ := m.limit b xs cs nx nc (fun _ h => sub (xo h)) cc len pc
    apply left
    apply anyOk hx
    exact p.elim (fun u => left (posOk u)) (fun u => right (posOk u))
  · apply right
    apply Classical.byContradiction
    intro no
    apply a
    intro y hy
    exact Classical.byContradiction (fun ne =>
      no (anyOk (g:=fun z => neg (slot z (which s t z))) hy (negOk ne)))
end Model
end Cert003356
namespace Q7.Orbit003356
open Cert003356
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
end Q7.Orbit003356
namespace Q7.Orbit003356
open Cert003356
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
end Q7.Orbit003356
namespace Q7.Orbit003356
open Cert003356
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 28 44 48 = [0,0,3,3,5,6] := by decide

-- A pair of ports has a two-column intersection. If k of these are occupied,
-- at most 2-k columns can be missing outside the two neighborhoods.
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.limit (h : Physical t p) (cut : ∀ b, PoolCut (walk t p) b)
    (b : Bool) (xs cs : List Nat) (nx : xs.Nodup) (nc : cs.Nodup)
    (xo : xs ⊆ outside b) (cc : cs ⊆ common b)
    (len : xs.length + cs.length = 3) (pc : ∀ y ∈ cs, present (assign p) y) :
    ∃ x ∈ xs, present (assign p) x := by
  apply Classical.byContradiction
  intro no
  let w := walk t p
  have xm : xs.length ≤ missing w (outside b) := by
    apply nx.length_le_of_subset
    intro x hx
    have o := xo hx
    have bx := List.mem_range.mp (List.mem_filter.mp (List.mem_filter.mp o).1).1
    have nw : x ∉ w := fun yes => no ⟨x,hx,(h.present_iff bx).mpr yes⟩
    exact List.mem_filter.mpr ⟨o,by simp [nw]⟩
  let vacant := (common b).filter (fun x => !w.contains x)
  have nd : (common b).Nodup := by cases b <;> decide
  have both : (cs ++ vacant).Nodup := by
    refine List.nodup_append.mpr ⟨nc,nd.sublist List.filter_sublist,?_⟩
    intro x hx y hy e
    subst y
    have bx : x<64 := List.mem_range.mp ((show common b ⊆ List.range 64 by cases b <;> decide) (cc hx))
    have mem : x ∈ w := (h.present_iff bx).mp (pc x hx)
    have miss := (List.mem_filter.mp hy).2
    simp [mem] at miss
  have sub : cs ++ vacant ⊆ common b := by
    intro x hx
    exact (List.mem_append.mp hx).elim (fun u => cc u) (fun u => (List.mem_filter.mp u).1)
  have sum := both.length_le_of_subset sub
  rw [List.length_append,show (common b).length = 2 by cases b <;> decide] at sum
  change cs.length + missing w (common b) ≤ 2 at sum
  have bound : missing w (outside b) ≤ missing w (common b) := (cut b).outer
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.model (h : Physical t p) (cut : ∀ b, PoolCut (walk t p) b) :
    Model (assign p) := by
  refine ⟨?_,?_,h.upper,h.lower,fun _ _ => bits,h.conflict,h.limit cut⟩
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
end Q7.Orbit003356
namespace Q7.Orbit003356
open Cert003356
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,28,44,48]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit003356
open Q7.Orbit003356 Cert003356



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
private def s26866 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 963886879429279828) (lf 57349) (lf 57349)) (node (lf 65424767508503) (lf 9150539919346505515054) (lf 65424767508503) (lf 65424767508503)) (node (lf 6510321741) (lf 1130538761970434152) (lf 6510321741) (lf 6510321741)) (node (lf 3162371) (lf 140753998102566) (lf 3162371) (lf 3162371))) (node (node (lf 94567463469188) (lf 1008906378532012048) (lf 94567463469188) (lf 94567463469188)) (node (lf 1135012671898681516) (lf 7896161332227578953792) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 7852564517) (lf 7305793436785970806798) (lf 7852564517) (lf 7852564517)) (node (lf 3277113) (lf 140751448604740) (lf 3277113) (lf 3277113))) (node (node (lf 1400995) (lf 8264961087021922041886) (lf 1400995) (lf 1400995)) (node (lf 1646665) (lf 90170355646484) (lf 1646665) (lf 1646665)) (node (lf 139104127393965) (lf 1108015258624950292) (lf 139104127393965) (lf 139104127393965)) (lf 3195253)) (node (node (lf 103915728511117) (lf 9298167911833444024360) (lf 103915728511117) (lf 103915728511117)) (node (lf 7852433477) (lf 16845766712) (lf 7852433477) (lf 7852433477)) (node (lf 66528440148023) (lf 114361021792292) (lf 66528440148023) (lf 66528440148023)) (lf 954870334661230632))) (node (node (node (lf 1597587) (lf 16644595832) (lf 1597587) (lf 1597587)) (node (lf 35737953542185) (lf 7379562419573154644020) (lf 35737953542185) (lf 35737953542185)) (node (lf 1826911) (lf 96766418796556) (lf 1826911) (lf 1826911)) (node (lf 3375377) (lf 140750777352262) (lf 3375377) (lf 3375377))) (node (node (lf 783713206178758790) (lf 1117004865827602448) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 1441187619047702584) (lf 116561655005256) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 7449927719) (lf 13958823956) (lf 7449927719) (lf 7449927719)) (node (lf 3260741) (lf 9076843028238220197958) (lf 3260741) (lf 3260741))) (node (node (lf 125906229502117) (lf 9150539910550412492830) (lf 125906229502117) (lf 125906229502117)) (node (lf 15772262603) (lf 10402185238) (lf 15772262603) (lf 15772262603)) (node (lf 24696963180) (lf 107756703236118) (lf 24696963180) (lf 24696963180)) (lf 3383707)) (node (node (lf 11142328850567594852366) (lf 98967589650476) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 7986667543) (lf 138005219508342) (lf 7986667543) (lf 7986667543)) (node (lf 1112522164304265398) (lf 936857585150640164) (lf 1112522164304265398) (lf 1112522164304265398)) (lf 1116987276527599660))) (node (node (node (lf 1543626759) (lf 918826688060915728) (lf 1543626759) (lf 1543626759)) (node (lf 1548467) (lf 117659824472116) (lf 1548467) (lf 1548467)) (node (lf 1153045214564942032) (lf 8560181039900245147660) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3359007) (lf 1071964470836232248) (lf 3359007) (lf 3359007))) (node (node (lf 5704425491) (lf 6641584558137745408030) (lf 5704425491) (lf 5704425491)) (node (lf 1614019) (lf 9150548947436481200212) (lf 1614019) (lf 1614019)) (node (lf 108807751456828358694338600) (lf 130849265991700) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3293523) (lf 140753998839926) (lf 3293523) (lf 3293523))) (node (node (lf 57728185999399) (lf 9150368779262130241576) (lf 57728185999399) (lf 57728185999399)) (node (lf 130306155323533) (lf 138000521789476) (lf 130306155323533) (lf 130306155323533)) (node (lf 68727329415253) (lf 135247849521174) (lf 68727329415253) (lf 68727329415253)) (lf 136352529055760)) (node (node (lf 105564995961000) (lf 9150539918246993887276) (lf 105564995961000) (lf 105564995961000)) (node (lf 6510256201) (lf 17181925432) (lf 6510256201) (lf 6510256201)) (node (lf 140754200477940) (lf 11811618854) (lf 140754200477940) (lf 140754200477940)) (lf 1008913530995081268))) (node (node (node (lf 2885787659) (lf 900815587817930768) (lf 2885787659) (lf 2885787659)) (node (lf 4362575925) (lf 112162400469046) (lf 4362575925) (lf 4362575925)) (node (lf 1990891) (lf 114358738927630) (lf 1990891) (lf 1990891)) (node (lf 3162411) (lf 1108013059601662008) (lf 3162411) (lf 3162411))) (node (node (lf 1288081172555022350) (lf 9297933719155262193694) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 7822338331541218279556) (lf 138002669076492) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15906726059) (lf 134148203675668) (lf 15906726059) (lf 15906726059)) (lf 3514795)) (node (node (lf 15772016811) (lf 7822284270745919422504) (lf 15772016811) (lf 15772016811)) (node (lf 15034097868) (lf 10402332710) (lf 15034097868) (lf 15034097868)) (node (lf 139104933028069) (lf 1099005860212703254) (lf 139104933028069) (lf 139104933028069)) (lf 954852741804097566)) (node (node (lf 64325255864357) (lf 9297978763947629002798) (lf 64325255864357) (lf 64325255864357)) (node (lf 1810643) (lf 1062958374113345606) (lf 1810643) (lf 1810643)) (node (lf 141304224653501) (lf 1098986069003108390) (lf 141304224653501) (lf 141304224653501)) (lf 12886237248)))) (node (node (node (node (lf 1106053) (lf 1117009268907638868) (lf 1106053) (lf 1106053)) (node (lf 12752183474) (lf 9298122879135705120814) (lf 12752183474) (lf 12752183474)) (node (lf 8389369941) (lf 140754334613612) (lf 8389369941) (lf 8389369941)) (node (lf 3260675) (lf 127555160834104) (lf 3260675) (lf 3260675))) (node (node (lf 1171471) (lf 900825483422728208) (lf 1171471) (lf 1171471)) (node (lf 4362592287) (lf 116561118134336) (lf 4362592287) (lf 4362592287)) (node (lf 15638241477) (lf 8560181040999756775438) (lf 15638241477) (lf 15638241477)) (node (lf 3473723) (lf 9076861041537218084932) (lf 3473723) (lf 3473723))) (node (node (lf 29140078338053) (lf 7527136360068471586846) (lf 29140078338053) (lf 29140078338053)) (node (lf 7047028805) (lf 11812429844) (lf 7047028805) (lf 7047028805)) (node (lf 9298226494919463764140) (lf 140753863868436) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 3309943)) (node (node (lf 130303739076749) (lf 6641611587432091074604) (lf 130303739076749) (lf 130303739076749)) (node (lf 134704470319301) (lf 138001998282822) (lf 134704470319301) (lf 134704470319301)) (node (lf 13798705064517816729654) (lf 1107982276363206692) (lf 13798705064517816729654) (lf 13798705064517816729654)) (lf 11275624488))) (node (node (node (lf 2483134469) (lf 783713199668314128) (lf 2483134469) (lf 2483134469)) (node (lf 94300641436780481776877608) (lf 9150449850652492824628) (lf 94300641436780481776877608) (lf 94300641436780481776877608)) (node (lf 6376054815) (lf 96766418944012) (lf 6376054815) (lf 6376054815)) (node (lf 3195157) (lf 135253890302070) (lf 3195157) (lf 3195157))) (node (node (lf 95668115988614) (lf 1135023662652096528) (lf 95668115988614) (lf 95668115988614)) (node (lf 175926223011896) (lf 136352864600136) (lf 175926223011896) (lf 175926223011896)) (node (lf 16040927463) (lf 882795691481792532) (lf 16040927463) (lf 16040927463)) (node (lf 3211591) (lf 1153052359779008582) (lf 3211591) (lf 3211591))) (node (node (lf 8412526037914533249156) (lf 117658348077086) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1679437) (lf 10402332694) (lf 1679437) (lf 1679437)) (node (lf 7852679251) (lf 17180180502) (lf 7852679251) (lf 7852679251)) (lf 94568939094032)) (node (node (lf 855780697969082510) (lf 9150404810258172526636) (lf 855780697969082510) (lf 855780697969082510)) (node (lf 1108007568553951430) (lf 108862053597240) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 66528440295481) (lf 1153030367264423972) (lf 66528440295481) (lf 66528440295481)) (lf 13087637548))) (node (node (node (lf 4765048839) (lf 11274616848) (lf 4765048839) (lf 4765048839)) (node (lf 1564851) (lf 136351522422836) (lf 1564851) (lf 1564851)) (node (lf 827427) (lf 1153049057351761932) (lf 827427) (lf 827427)) (node (lf 3490079) (lf 114362497417272) (lf 3490079) (lf 3490079))) (node (node (lf 30238650327047) (lf 7527028273677414498334) (lf 30238650327047) (lf 30238650327047)) (node (lf 1613893) (lf 136353669906516) (lf 1613893) (lf 1613893)) (node (lf 136904835899561) (lf 11811618836) (lf 136904835899561) (lf 136904835899561)) (node (lf 3277145) (lf 1153055660595642472) (lf 3277145) (lf 3277145))) (node (node (lf 11879653541) (lf 7527082322370501181480) (lf 11879653541) (lf 11879653541)) (node (lf 8117504253868195217548) (lf 1130511269615927332) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 66528306044981) (lf 1044942872669356054) (lf 66528306044981) (lf 66528306044981)) (lf 1335312)) (node (node (lf 12282405043) (lf 9298167914032467279916) (lf 12282405043) (lf 12282405043)) (node (lf 1549291054145634376) (lf 138002669535300) (lf 1549291054145634376) (lf 1549291054145634376)) (node (lf 1024123) (lf 135251742343206) (lf 1024123) (lf 1024123)) (lf 864791194952532022))) (node (node (node (lf 11476787339) (lf 1135002771930857488) (lf 11476787339) (lf 11476787339)) (node (lf 4094074925) (lf 117659958689846) (lf 4094074925) (lf 4094074925)) (node (lf 1990819) (lf 1153011674090078222) (lf 1990819) (lf 1990819)) (node (lf 3359023) (lf 1108016358136594488) (lf 3359023) (lf 3359023))) (node (node (lf 14966579343) (lf 7895990176750040891422) (lf 14966579343) (lf 14966579343)) (node (lf 1630279) (lf 738675560569667598) (lf 1630279) (lf 1630279)) (node (lf 8389501035) (lf 114362363183124) (lf 8389501035) (lf 8389501035)) (lf 3309923)) (node (node (lf 11068316684945203691532) (lf 8265042157312772997160) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 102158438002440724053245970) (lf 108862053597222) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 136905641205941) (lf 140753863868438) (lf 136905641205941) (lf 136905641205941)) (lf 10940039198)) (node (node (lf 93091568025198314593337380) (lf 8265006131814288850990) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1827027) (lf 140750777180230) (lf 1827027) (lf 1827027)) (node (lf 9445872513900345000124) (lf 1107994367903711270) (lf 9445872513900345000124) (lf 9445872513900345000124)) (lf 954873085252239432)))) (node (node (node (node (lf 1597573) (lf 1135024766928781398) (lf 1597573) (lf 1597573)) (node (lf 16510337207) (lf 9298276001523035996206) (lf 16510337207) (lf 16510337207)) (node (lf 1024093) (lf 639588116658765836) (lf 1024093) (lf 1024093)) (node (lf 3326211) (lf 17181311032) (lf 3326211) (lf 3326211))) (node (node (lf 25840603766799) (lf 1135012667535654928) (lf 25840603766799) (lf 25840603766799)) (node (lf 12953575607) (lf 123158187999296) (lf 12953575607) (lf 12953575607)) (node (lf 15906676901) (lf 1098992667818098702) (lf 15906676901) (lf 15906676901)) (node (lf 3408193) (lf 1044949476047650886) (lf 3408193) (lf 3408193))) (node (node (lf 88255274378863047984037892) (lf 9298023791147809767454) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 14027399367) (lf 16846028820) (lf 14027399367) (lf 14027399367)) (node (lf 7449927727) (lf 882795691481792534) (lf 7449927727) (lf 7449927727)) (lf 3219847)) (node (node (lf 8707709976289488486540) (lf 9150368781461153497132) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 134155184283858) (lf 138004279984232) (lf 134155184283858) (lf 134155184283858)) (node (lf 136905775440055) (lf 114360215601188) (lf 136905775440055) (lf 136905775440055)) (lf 819749701120606252))) (node (node (node (lf 4630814725) (lf 963857187447488528) (lf 4630814725) (lf 4630814725)) (node (lf 11511308769138242388008) (lf 7896107282434980642868) (lf 11511308769138242388008) (lf 11511308769138242388008)) (node (lf 14967038111) (lf 882782497342423052) (lf 14967038111) (lf 14967038111)) (node (lf 3293463) (lf 1108015262517346412) (lf 3293463) (lf 3293463))) (node (node (lf 18253750286) (lf 1135024762163740688) (lf 18253750286) (lf 18253750286)) (node (lf 17248559293) (lf 9298113888429124780108) (lf 17248559293) (lf 17248559293)) (node (lf 16040911047) (lf 1098968476816801812) (lf 16040911047) (lf 16040911047)) (node (lf 3375437) (lf 1071984268622545000) (lf 3375437) (lf 3375437))) (node (node (lf 56628003266567) (lf 9298275992726942973982) (lf 56628003266567) (lf 56628003266567)) (node (lf 12249052438445024641036) (lf 16846028822) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 16443662515) (lf 13960085526) (lf 16443662515) (lf 16443662515)) (lf 105564055535632)) (node (node (lf 1071961176731410574) (lf 8265006130714777223212) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 135254830145734) (lf 127553751547960) (lf 135254830145734) (lf 135254830145734)) (node (lf 8121131065) (lf 8707908128071660404772) (lf 8121131065) (lf 8121131065)) (lf 11678277678))) (node (node (node (lf 1384583) (lf 900814488306286608) (lf 1384583) (lf 1384583)) (node (lf 1466539) (lf 9150449851752004452406) (lf 1466539) (lf 1466539)) (node (lf 1925349) (lf 78067875872782) (lf 1925349) (lf 1925349)) (node (lf 3309861) (lf 140750776483896) (lf 3309861) (lf 3309861))) (node (node (lf 1302683) (lf 6420241643651337650206) (lf 1302683) (lf 1302683)) (node (lf 97926681079912863791333380) (lf 138552827412566) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1117020816129425576) (lf 129754184122388) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3391835) (lf 1153056760509939822) (lf 3391835) (lf 3391835))) (node (node (lf 127555161366692) (lf 9297969753449839362088) (lf 127555161366692) (lf 127555161366692)) (node (lf 8707854109071898083468) (lf 1062939682415673380) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 112434676557187077582258228) (lf 1044943972181000214) (lf 112434676557187077582258228) (lf 112434676557187077582258228)) (lf 878294296917508126)) (node (node (lf 16308953267) (lf 7379508373079091216430) (lf 16308953267) (lf 16308953267)) (node (lf 1549304248956256328) (lf 1130537660042870852) (lf 1549304248956256328) (lf 1549304248956256328)) (node (lf 2072701) (lf 13959102502) (lf 2072701) (lf 2072701)) (lf 1008913531129298998))) (node (node (node (lf 1140957195) (lf 918833285130780688) (lf 1140957195) (lf 1140957195)) (node (lf 8389107757) (lf 138550679928886) (lf 8389107757) (lf 8389107757)) (node (lf 7315726437) (lf 1044913185855160334) (lf 7315726437) (lf 7315726437)) (node (lf 3522863) (lf 936857587298123844) (lf 3522863) (lf 3522863))) (node (node (lf 15101075615) (lf 95668115193886) (lf 15101075615) (lf 15101075615)) (node (lf 127008023060679) (lf 138000521609230) (lf 127008023060679) (lf 127008023060679)) (node (lf 7315497005) (lf 114362497417236) (lf 7315497005) (lf 7315497005)) (lf 3260777)) (node (node (lf 11068532865973856010252) (lf 8265060171711282511912) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 16309215443) (lf 138004279394342) (lf 16309215443) (lf 16309215443)) (node (lf 139104664330421) (lf 891802890870767652) (lf 139104664330421) (lf 139104664330421)) (lf 783718705078321192)) (node (node (lf 1098981675319574692) (lf 9150485876150976970798) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 1728715) (lf 138004548681836) (lf 1728715) (lf 1728715)) (node (lf 141304224751809) (lf 17181573158) (lf 141304224751809) (lf 141304224751809)) (lf 954875284275494988)))) (node (node (node (node (lf 1597575) (lf 15033172035) (lf 1597575) (lf 1597575)) (node (lf 66524279136309) (lf 7822239241346715402292) (lf 66524279136309) (lf 66524279136309)) (node (lf 14832804045) (lf 114358604709900) (lf 14832804045) (lf 14832804045)) (node (lf 3514795) (lf 140750643134532) (lf 3514795) (lf 3514795))) (node (node (lf 25840603750407) (lf 1117002666804314128) (lf 25840603750407) (lf 25840603750407)) (node (lf 12819292319) (lf 7822338331533634011208) (lf 12819292319) (lf 12819292319)) (node (lf 1892455) (lf 2550317076) (lf 1892455) (lf 1892455)) (node (lf 3522881) (lf 1107999870830952518) (lf 3522881) (lf 3522881))) (node (node (lf 95119098552453) (lf 7896125284738862252062) (lf 95119098552453) (lf 95119098552453)) (node (lf 15638012101) (lf 138005219033108) (lf 15638012101) (lf 15638012101)) (node (lf 131407344877742) (lf 1107975676205760534) (lf 131407344877742) (lf 131407344877742)) (lf 3441021)) (node (node (lf 61026049810471) (lf 7379508371979579588652) (lf 61026049810471) (lf 61026049810471)) (node (lf 1761367) (lf 138004682637422) (lf 1761367) (lf 1761367)) (node (lf 1117028513516142806) (lf 936856485638996004) (lf 1117028513516142806) (lf 1117028513516142806)) (lf 918828892922937388))) (node (node (node (lf 11074117765) (lf 10603446288) (lf 11074117765) (lf 11074117765)) (node (lf 516139) (lf 112162266251316) (lf 516139) (lf 516139)) (node (lf 17248821471) (lf 936856484028383244) (lf 17248821471) (lf 17248821471)) (node (lf 3440925) (lf 140753998577782) (lf 3440925) (lf 3440925))) (node (node (lf 5570207763) (lf 15033171984) (lf 5570207763) (lf 5570207763)) (node (lf 565315) (lf 123158993305676) (lf 565315) (lf 565315)) (node (lf 8121032807) (lf 107756703236116) (lf 8121032807) (lf 8121032807)) (node (lf 3539277) (lf 1108015264664830060) (lf 3539277) (lf 3539277))) (node (node (lf 88859811120685952352403462) (lf 9150359772062875484200) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 112713566560397) (lf 17181925398) (lf 112713566560397) (lf 112713566560397)) (node (lf 9224480056519836713138) (lf 107756703383574) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 116561319460880)) (node (node (lf 106114751783081) (lf 7822338316140471222316) (lf 106114751783081) (lf 106114751783081)) (node (lf 8120885333) (lf 138004682096696) (lf 8120885333) (lf 8120885333)) (node (lf 136905775554793) (lf 1153051257985663012) (lf 136905775554793) (lf 136905775554793)) (lf 900818892459933748))) (node (node (node (lf 1646761) (lf 1116987273641295888) (lf 1646761) (lf 1646761)) (node (lf 2056363) (lf 109963377180726) (lf 2056363) (lf 2056363)) (node (lf 1925351) (lf 1044913185855012878) (lf 1925351) (lf 1925351)) (node (lf 3260711) (lf 134154378182712) (lf 3260711) (lf 3260711))) (node (node (lf 156136825323532) (lf 7822194193255813709854) (lf 156136825323532) (lf 156136825323532)) (node (lf 125907840344261) (lf 698136016963354636) (lf 125907840344261) (lf 125907840344261)) (node (lf 1117020815994978472) (lf 107756703383572) (lf 1117020815994978472) (lf 1117020815994978472)) (lf 3375457)) (node (node (lf 11745468587) (lf 7822239234749645635624) (lf 11745468587) (lf 11745468587)) (node (lf 1504262754990080014) (lf 140748495478820) (lf 1504262754990080014) (lf 1504262754990080014)) (node (lf 136905641320661) (lf 127557308317718) (lf 136905641320661) (lf 136905641320661)) (lf 819744752982736926)) (node (node (lf 31339638579221) (lf 7527091332868290822190) (lf 31339638579221) (lf 31339638579221)) (node (lf 778315) (lf 114362498113606) (lf 778315) (lf 778315)) (node (lf 114852565098911132447113276) (lf 135247849521190) (lf 114852565098911132447113276) (lf 114852565098911132447113276)) (lf 954868685058244672))) (node (node (node (lf 5167751181) (lf 12080021520) (lf 5167751181) (lf 5167751181)) (node (lf 16980123837) (lf 7896125303430559924288) (lf 16980123837) (lf 16980123837)) (node (lf 7852630117) (lf 882783596854050830) (lf 7852630117) (lf 7852630117)) (node (lf 3359031) (lf 1062963874422947908) (lf 3359031) (lf 3359031))) (node (node (lf 319523) (lf 9297969747952281223198) (lf 319523) (lf 319523)) (node (lf 963880284776317062) (lf 1062934733740933134) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 130307900154029) (lf 134154378182676) (lf 130307900154029) (lf 130307900154029)) (lf 3408241)) (node (node (lf 130303739125925) (lf 9150539916047970631720) (lf 130303739125925) (lf 130303739125925)) (node (lf 1744981) (lf 138005219033126) (lf 1744981) (lf 1744981)) (node (lf 9150688575524852891828) (lf 140748494520356) (lf 9150688575524852891828) (lf 9150688575524852891828)) (lf 864783498371137576)) (node (node (lf 134153036538020) (lf 9150503890549486485550) (lf 134153036538020) (lf 134153036538020)) (node (lf 1663131) (lf 17181925584) (lf 1663131) (lf 1663131)) (node (lf 1157563659344150720) (lf 140753326932006) (lf 1157563659344150720) (lf 1157563659344150720)) (lf 1117004870861127756))))) (node (node (node (node (node (lf 155655) (lf 963886881576763476) (lf 155655) (lf 155655)) (node (lf 65424633159703) (lf 9298113871936450363438) (lf 65424633159703) (lf 65424633159703)) (node (lf 8389402717) (lf 140753058881640) (lf 8389402717) (lf 8389402717)) (node (lf 3187075) (lf 107763951239224) (lf 3187075) (lf 3187075))) (node (node (lf 112159649513604) (lf 1116992771199516688) (lf 112159649513604) (lf 112159649513604)) (node (lf 1564735) (lf 8265096213702441074752) (lf 1564735) (lf 1564735)) (node (lf 6778560549) (lf 8560172033800502018062) (lf 6778560549) (lf 6778560549)) (node (lf 3309881) (lf 9003056050843736145988) (lf 3309881) (lf 3309881))) (node (node (lf 1466531) (lf 9150404802561591132190) (lf 1466531) (lf 1466531)) (node (lf 4899528773) (lf 137999715434516) (lf 4899528773) (lf 4899528773)) (node (lf 1135037413930598604) (lf 140753326931988) (lf 1135037413930598604) (lf 1135037413930598604)) (lf 3277173)) (node (node (lf 130304812916909) (lf 123156577386536) (lf 130304812916909) (lf 130304812916909)) (node (lf 5704818709) (lf 107763951951940) (lf 5704818709) (lf 5704818709)) (node (lf 13798705064518622167126) (lf 1044931881579905060) (lf 13798705064518622167126) (lf 13798705064518622167126)) (lf 963862690173468712))) (node (node (node (lf 7158066364012550996100) (lf 16912769148) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 66524816023605) (lf 7822284277342989189172) (lf 66524816023605) (lf 66524816023605)) (node (lf 6510338135) (lf 882782497342275596) (lf 6510338135) (lf 6510338135)) (node (lf 3408145) (lf 127557308907624) (lf 3408145) (lf 3408145))) (node (node (lf 86871016292486) (lf 1135019264605519888) (lf 86871016292486) (lf 86871016292486)) (node (lf 1441187619047702584) (lf 9150548940839411433544) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 7986798663) (lf 127550328324116) (lf 7986798663) (lf 7986798663)) (node (lf 3293509) (lf 1153049061244076102) (lf 3293509) (lf 3293509))) (node (node (lf 6641602578041397330052) (lf 9298113863140357341214) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 13758980235) (lf 16844636182) (lf 13758980235) (lf 13758980235)) (node (lf 24696963176) (lf 108856349081622) (lf 24696963176) (lf 24696963176)) (lf 116561319460899)) (node (node (lf 11142328850567594819598) (lf 7527091331768779194412) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 65426780905495) (lf 17181925552) (lf 65426780905495) (lf 65426780905495)) (node (lf 2039929) (lf 8560181053094384680996) (lf 2039929) (lf 2039929)) (lf 1116999921515298860))) (node (node (node (lf 2617368583) (lf 954855485616750608) (lf 2617368583) (lf 2617368583)) (node (lf 1548459) (lf 9150593965840568942644) (lf 1548459) (lf 1548459)) (node (lf 843877) (lf 1044949472155336716) (lf 843877) (lf 843877)) (node (lf 3408159) (lf 1098986069003108408) (lf 3408159) (lf 3408159))) (node (node (lf 3556941829) (lf 6715371534432717832222) (lf 3556941829) (lf 3556941829)) (node (lf 1630403) (lf 9298122900026426048596) (lf 1630403) (lf 1630403)) (node (lf 136904835915977) (lf 134148203528212) (lf 136904835915977) (lf 136904835915977)) (node (lf 3342675) (lf 9076861061328427384936) (lf 3342675) (lf 3342675))) (node (node (lf 57728185999397) (lf 95668786282536) (lf 57728185999397) (lf 57728185999397)) (node (lf 121509793800333) (lf 90170355810340) (lf 121509793800333) (lf 121509793800333)) (node (lf 68727329415221) (lf 17180327958) (lf 68727329415221) (lf 68727329415221)) (lf 138549404860432)) (node (node (lf 105564995944616) (lf 116559775957036) (lf 105564995944616) (lf 105564995944616)) (node (lf 8120967253) (lf 891820488761327684) (lf 8120967253) (lf 8120967253)) (node (lf 136905708437736) (lf 108863462883366) (lf 136905708437736) (lf 136905708437736)) (lf 1116991674574110772))) (node (node (node (lf 9597722763) (lf 918829986595848208) (lf 9597722763) (lf 9597722763)) (node (lf 4362575917) (lf 8265096208204882935862) (lf 4362575917) (lf 4362575917)) (node (lf 1925315) (lf 1107963581577740302) (lf 1925315) (lf 1925315)) (node (lf 3375405) (lf 140753058463800) (lf 3375405) (lf 3375405))) (node (node (lf 1288081174635470870) (lf 94568603549726) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 8412634141899923931268) (lf 1062934733606715404) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16040943819) (lf 135247849521172) (lf 16040943819) (lf 16040943819)) (lf 3539297)) (node (node (lf 15771984011) (lf 8265006128515753967656) (lf 15771984011) (lf 15771984011)) (node (lf 15034097864) (lf 16844783654) (lf 15034097864) (lf 15034097864)) (node (lf 139104933028053) (lf 1108013059601661974) (lf 139104933028053) (lf 139104933028053)) (lf 963859941058854942)) (node (node (lf 64325255864341) (lf 100067235512366) (lf 64325255864341) (lf 64325255864341)) (node (lf 1810635) (lf 1130533262130511942) (lf 1810635) (lf 1810635)) (node (lf 139104664527069) (lf 140750642249766) (lf 139104664527069) (lf 139104664527069)) (lf 12885450816)))) (node (node (node (node (lf 1138821) (lf 1135023665269669972) (lf 1138821) (lf 1138821)) (node (lf 135252682399922) (lf 117659421818926) (lf 135252682399922) (lf 135252682399922)) (node (lf 761941) (lf 140754334629998) (lf 761941) (lf 761941)) (node (lf 3285391) (lf 129754184122424) (lf 3285391) (lf 3285391))) (node (node (lf 17043571204107) (lf 918839882200645648) (lf 17043571204107) (lf 17043571204107)) (node (lf 4228309039) (lf 117660629778496) (lf 4228309039) (lf 4228309039)) (node (lf 15638241445) (lf 9076689875064563744782) (lf 15638241445) (lf 15638241445)) (node (lf 3522875) (lf 1153051260133146692) (lf 3522875) (lf 3522875))) (node (node (lf 55528894341157) (lf 7822284265248361283614) (lf 55528894341157) (lf 55528894341157)) (node (lf 128106595147973) (lf 10402332692) (lf 128106595147973) (lf 128106595147973)) (node (lf 1957999) (lf 90162503909398) (lf 1957999) (lf 1957999)) (lf 3424633)) (node (node (lf 6936768500368374268044) (lf 6715398563727063498796) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 134705007206597) (lf 13960085659) (lf 134705007206597) (lf 134705007206597)) (node (lf 136905775538391) (lf 140749300858916) (lf 136905775538391) (lf 136905775538391)) (lf 783720896249823267))) (node (node (node (lf 4630618117) (lf 900806791724777488) (lf 4630618117) (lf 4630618117)) (node (lf 11511308769138242404404) (lf 9298023803242437673012) (lf 11511308769138242404404) (lf 11511308769138242404404)) (node (lf 778271) (lf 114361021595660) (lf 778271) (lf 778271)) (node (lf 3277077) (lf 17181573296) (lf 3277077) (lf 3277077))) (node (node (lf 783713206178758790) (lf 14227767312) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 12953575601) (lf 138551887888456) (lf 12953575601) (lf 12953575601)) (node (lf 16577798375) (lf 891802890870751252) (lf 16577798375) (lf 16577798375)) (node (lf 3260743) (lf 1153055658313941062) (lf 3260743) (lf 3260743))) (node (node (lf 8412526040113556504708) (lf 9150593953745941037086) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 59928551710733) (lf 16844783638) (lf 59928551710733) (lf 59928551710733)) (node (lf 7852679219) (lf 11811618838) (lf 7852679219) (lf 7852679219)) (lf 95668450738192)) (node (node (lf 1071961176731410602) (lf 9297978762848117375020) (lf 1071961176731410602) (lf 1071961176731410602)) (node (lf 122060220809414) (lf 138001997414456) (lf 122060220809414) (lf 122060220809414)) (node (lf 8121147449) (lf 1044949473765949476) (lf 8121147449) (lf 8121147449)) (lf 864786796906020910))) (node (node (node (lf 1171591) (lf 783720896249823248) (lf 1171591) (lf 1171591)) (node (lf 1564843) (lf 138550545711156) (lf 1564843) (lf 1564843)) (node (lf 942183) (lf 9076861010750892507148) (lf 942183) (lf 942183)) (node (lf 3178789) (lf 1044943972181000248) (lf 3178789) (lf 3178789))) (node (node (lf 47832447049751) (lf 8264898036627138740254) (lf 47832447049751) (lf 47832447049751)) (node (lf 46734412161093) (lf 138552693194836) (lf 46734412161093) (lf 46734412161093)) (node (lf 128108474212521) (lf 108863462883348) (lf 128108474212521) (lf 128108474212521)) (node (lf 3293529) (lf 1153056760107286632) (lf 3293529) (lf 3293529))) (node (node (lf 128104984289445) (lf 7822230227550390878248) (lf 128104984289445) (lf 128104984289445)) (node (lf 8707800064226900869260) (lf 891802896575283236) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 66528305913909) (lf 1107993268392067094) (lf 66528305913909) (lf 66528305913909)) (lf 548880)) (node (node (lf 12148170899) (lf 123156845821996) (lf 12148170899) (lf 12148170899)) (node (lf 1549304248956272724) (lf 1044942876092203076) (lf 1549304248956272724) (lf 1549304248956272724)) (node (lf 2072827) (lf 17181311014) (lf 2072827) (lf 2072827)) (lf 954870335600754742))) (node (node (node (lf 13624270987) (lf 11677319184) (lf 13624270987) (lf 13624270987)) (node (lf 499765) (lf 9298167919530025418806) (lf 499765) (lf 499765)) (node (lf 1597603) (lf 96766553014286) (lf 1597603) (lf 1597603)) (node (lf 3408175) (lf 1108019656671526968) (lf 3408175) (lf 3408175))) (node (node (lf 999903581552459918) (lf 8264925058224903012382) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 5839069255) (lf 85221680922638) (lf 5839069255) (lf 5839069255)) (node (lf 68726792478797) (lf 1044942872669356052) (lf 68726792478797) (lf 68726792478797)) (lf 3342691)) (node (node (lf 11068532865973856059428) (lf 9298059825442386935848) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 14430150867) (lf 138001997414438) (lf 14430150867) (lf 14430150867)) (node (lf 136905641074869) (lf 140753998102550) (lf 136905641074869) (lf 136905641074869)) (lf 10603749406)) (node (node (lf 93091568025198314593337364) (lf 105564793733166) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1827019) (lf 140754334302278) (lf 1827019) (lf 1827019)) (node (lf 9445872513899808129212) (lf 140750776483878) (lf 9445872513899808129212) (lf 9445872513899808129212)) (lf 963880284506996808)))) (node (node (node (node (lf 1138823) (lf 14362894422) (lf 1138823) (lf 1138823)) (node (lf 135252682399922) (lf 136351119769646) (lf 135252682399922) (lf 135252682399922)) (node (lf 15101305045) (lf 96766418649100) (lf 15101305045) (lf 15101305045)) (node (lf 3350935) (lf 891820490170613828) (lf 3350935) (lf 3350935))) (node (node (lf 2080514063) (lf 12885426192) (lf 2080514063) (lf 2080514063)) (node (lf 12953575599) (lf 9298276011418640646208) (lf 12953575599) (lf 12953575599)) (node (lf 16443547845) (lf 140751448162318) (lf 16443547845) (lf 16443547845)) (node (lf 3440961) (lf 1062963874557165638) (lf 3440961) (lf 3440961))) (node (node (lf 88255274414891845003001860) (lf 105563719991326) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 15638012103) (lf 138004279394324) (lf 15638012103) (lf 15638012103)) (node (lf 909359) (lf 891802890870751254) (lf 909359) (lf 909359)) (lf 3375485)) (node (node (lf 8707709974640019669132) (lf 9297942734051098345516) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 134154714497220) (lf 129754184507500) (lf 134154714497220) (lf 134154714497220)) (node (lf 136905775308983) (lf 1098968476816965668) (lf 136905775308983) (lf 136905775308983)) (lf 864785697394393132))) (node (node (node (lf 1155205) (lf 1008893184392282128) (lf 1155205) (lf 1155205)) (node (lf 516157) (lf 109963242962996) (lf 516157) (lf 516157)) (node (lf 1843297) (lf 114358604988428) (lf 1843297) (lf 1843297)) (node (lf 3326231) (lf 140753327489132) (lf 3326231) (lf 3326231))) (node (node (lf 18253750284) (lf 14362001424) (lf 18253750284) (lf 18253750284)) (node (lf 17248559281) (lf 116561923440716) (lf 17248559281) (lf 17248559281)) (node (lf 16577781959) (lf 1107975676205760532) (lf 16577781959) (lf 16577781959)) (node (lf 3391821) (lf 1099005866386817128) (lf 3391821) (lf 3391821))) (node (node (lf 88858040197222780681601030) (lf 136350046027806) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 12249124504285601153036) (lf 138004279394326) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 16577880275) (lf 127555160834070) (lf 16577880275) (lf 16577880275)) (lf 109962102112272)) (node (node (lf 1071961176664260750) (lf 105564659515436) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1108007568553951430) (lf 138004279394360) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 8121032761) (lf 9003056033251550101540) (lf 8121032761) (lf 8121032761)) (lf 13087653934))) (node (node (node (lf 1646727) (lf 918828887084204048) (lf 1646727) (lf 1646727)) (node (lf 1466523) (lf 105565330604086) (lf 1466523) (lf 1466523)) (node (lf 1990885) (lf 78069083832334) (lf 1990885) (lf 1990885)) (node (lf 3326245) (lf 127557308317752) (lf 3326245) (lf 3326245))) (node (node (lf 1269907) (lf 6641602572536254922782) (lf 1269907) (lf 1269907)) (node (lf 97926681115941660810297348) (lf 136354475212896) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1049465172316979368) (lf 134152230699028) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3473755) (lf 1153056760912593012) (lf 3473755) (lf 3473755))) (node (node (lf 1400875) (lf 7084369471799921393704) (lf 1400875) (lf 1400875)) (node (lf 7449665551) (lf 1071946881670430756) (lf 7449665551) (lf 7449665551)) (node (lf 112434528969722038816768052) (lf 1062958370958917654) (lf 112434528969722038816768052) (lf 112434528969722038816768052)) (lf 774708756708950046)) (node (node (lf 16308920467) (lf 8264952088618760306734) (lf 16308920467) (lf 16308920467)) (node (lf 778333) (lf 1130538759554515012) (lf 778333) (lf 778333)) (node (lf 14020088513050675347548) (lf 127550328602662) (lf 14020088513050675347548) (lf 14020088513050675347548)) (lf 12215148598))) (node (node (node (lf 5167489035) (lf 954862082686615568) (lf 5167489035) (lf 5167489035)) (node (lf 1024061) (lf 7822320312737077985344) (lf 1024061) (lf 1024061)) (node (lf 7852597349) (lf 96766553161742) (lf 7852597349) (lf 7852597349)) (node (lf 3375413) (lf 8560181070686570725444) (lf 3375413) (lf 3375413))) (node (node (lf 1843393) (lf 7822230222052832739358) (lf 1843393) (lf 1843393)) (node (lf 118210990497927) (lf 882790748645785614) (lf 118210990497927) (lf 118210990497927)) (node (lf 68726792233005) (lf 1044943972181000212) (lf 68726792233005) (lf 68726792233005)) (lf 3309929)) (node (node (lf 97318390292645) (lf 9150503887250951602216) (lf 97318390292645) (lf 97318390292645)) (node (lf 14430134419) (lf 129752774836262) (lf 14430134419) (lf 14430134419)) (node (lf 9298276040563618513108) (lf 114360215453732) (lf 9298276040563618513108) (lf 9298276040563618513108)) (lf 878297596123529256)) (node (node (lf 134153036538034) (lf 9298059828740921819182) (lf 134153036538034) (lf 134153036538034)) (node (lf 2056403) (lf 138004682899566) (lf 2056403) (lf 2056403)) (node (lf 141304224555201) (lf 1099005860212703270) (lf 141304224555201) (lf 141304224555201)) (lf 963882483530252364)))) (node (node (node (node (lf 1204363) (lf 15033983072) (lf 1204363) (lf 1204363)) (node (lf 35737953558569) (lf 7896026217641687826484) (lf 35737953558569) (lf 35737953558569)) (node (lf 16980353237) (lf 792723703766220812) (lf 16980353237) (lf 16980353237)) (node (lf 3547567) (lf 114362498285638) (lf 3547567) (lf 3547567))) (node (node (lf 3154370575) (lf 1135017065582231568) (lf 3154370575) (lf 3154370575)) (node (lf 12819226783) (lf 112163608428616) (lf 12819226783) (lf 12819226783)) (node (lf 7449944167) (lf 11811340308) (lf 7449944167) (lf 7449944167)) (node (lf 3547567) (lf 140751448621126) (lf 3547567) (lf 3547567))) (node (node (lf 125905692598437) (lf 8265060166213724373022) (lf 125905692598437) (lf 125905692598437)) (node (lf 15638077641) (lf 17181925396) (lf 15638077641) (lf 15638077641)) (node (lf 16040935598) (lf 140748494503958) (lf 16040935598) (lf 16040935598)) (lf 3473789)) (node (node (lf 61026049777679) (lf 7527082324569524437036) (lf 61026049777679) (lf 61026049777679)) (node (lf 5839151175) (lf 134152231018612) (lf 5839151175) (lf 5839151175)) (node (lf 1117028513516142774) (lf 8560172045895129923620) (lf 1117028513516142774) (lf 1117028513516142774)) (lf 918841537910636588))) (node (node (node (lf 13221601413) (lf 810740295393411088) (lf 13221601413) (lf 13221601413)) (node (lf 1007679) (lf 9150539922645040398388) (lf 1007679) (lf 1007679)) (node (lf 15101305041) (lf 8560172032700990390284) (lf 15101305041) (lf 15101305041)) (node (lf 3473693) (lf 891820483057057848) (lf 3473693) (lf 3473693))) (node (node (lf 14161436819) (lf 1135043453861691408) (lf 14161436819) (lf 14161436819)) (node (lf 581699) (lf 136353133035596) (lf 581699) (lf 581699)) (node (lf 8121032777) (lf 108856349081620) (lf 8121032777) (lf 8121032777)) (node (lf 3359055) (lf 140753461969006) (lf 3359055) (lf 3359055))) (node (node (lf 1384489) (lf 94569274638376) (lf 1384489) (lf 1384489)) (node (lf 130306155323589) (lf 90170355662884) (lf 130306155323589) (lf 130306155323589)) (node (lf 2007157) (lf 108856349229078) (lf 2007157) (lf 2007157)) (lf 123156241842192)) (node (node (lf 106114751766697) (lf 8265060173910305767468) (lf 106114751766697) (lf 106114751766697)) (node (lf 6510272585) (lf 138005084799032) (lf 6510272585) (lf 6510272585)) (node (lf 141303956300009) (lf 9076897052742051069988) (lf 141303956300009) (lf 141303956300009)) (lf 918833290969448500))) (node (node (node (lf 109962438164612) (lf 1135001672419213328) (lf 109962438164612) (lf 109962438164612)) (node (lf 2056347) (lf 7822338321638029361206) (lf 2056347) (lf 2056347)) (node (lf 1990887) (lf 1107963581577723918) (lf 1990887) (lf 1990887)) (node (lf 3309863) (lf 135253889826872) (lf 3309863) (lf 3309863))) (node (node (lf 156136825651220) (lf 7895981169550786134046) (lf 156136825651220) (lf 156136825651220)) (node (lf 125908377247941) (lf 85221546704908) (lf 125908377247941) (lf 125908377247941)) (node (lf 1925227) (lf 108856349229076) (lf 1925227) (lf 1925227)) (lf 3408225)) (node (node (lf 11611234443) (lf 8264961092519480180776) (lf 11611234443) (lf 11611234443)) (node (lf 123709085556937) (lf 140754334023716) (lf 123709085556937) (lf 123709085556937)) (node (lf 136905641320629) (lf 135253889826838) (lf 136905641320629) (lf 136905641320629)) (lf 864780749256523806)) (node (node (lf 29140480991253) (lf 7896026214343152943150) (lf 29140480991253) (lf 29140480991253)) (node (lf 1007711) (lf 138002669551686) (lf 1007711) (lf 1007711)) (node (lf 141304224719085) (lf 17180327974) (lf 141304224719085) (lf 141304224719085)) (lf 954870336271843392))) (node (node (node (lf 81000834017446539126980612) (lf 918834384642424848) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12685058221) (lf 8265060184905422045248) (lf 12685058221) (lf 12685058221)) (node (lf 7315693637) (lf 114358739206158) (lf 7315693637) (lf 7315693637)) (node (lf 3424567) (lf 1071971073677705284) (lf 3424567) (lf 3424567))) (node (node (lf 352291) (lf 98966650126366) (lf 352291) (lf 352291)) (node (lf 1035937878814244998) (lf 140747891392526) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 139104127590605) (lf 17181573140) (lf 139104127590605) (lf 139104127590605)) (lf 3457393)) (node (node (lf 103915728511141) (lf 9298113868637915480104) (lf 103915728511141) (lf 103915728511141)) (node (lf 46734814781461) (lf 17181138982) (lf 46734814781461) (lf 46734814781461)) (node (lf 9298262528114529304756) (lf 96768029556772) (lf 9298262528114529304756) (lf 9298262528114529304756)) (lf 900812295390167080)) (node (node (lf 1499191) (lf 9298077843139431333934) (lf 1499191) (lf 1499191)) (node (lf 9224371956932425629850) (lf 1062977065811017832) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 141304157438144) (lf 1108016358136594470) (lf 141304157438144) (lf 141304157438144)) (lf 1135019269370642508))))) (node (node (node (node (node (lf 548871) (lf 1008922877850550356) (lf 548871) (lf 548871)) (node (lf 93696104730989123407855654) (lf 116559910174766) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 794717) (lf 140754334580840) (lf 794717) (lf 794717)) (node (lf 3195139) (lf 108863462883384) (lf 3195139) (lf 3195139))) (node (node (lf 112161729912970) (lf 1135007169977434128) (lf 112161729912970) (lf 112161729912970)) (node (lf 4362592311) (lf 9150539929242110165056) (lf 4362592311) (lf 4362592311)) (node (lf 15906709733) (lf 8781532962685419290638) (lf 15906709733) (lf 15906709733)) (node (lf 3359035) (lf 9076843027138708570180) (lf 3359035) (lf 3359035))) (node (node (lf 1351717) (lf 100066161770526) (lf 1351717) (lf 1351717)) (node (lf 57729259987013) (lf 10402185236) (lf 57729259987013) (lf 57729259987013)) (node (lf 1135037413930598572) (lf 1108016358136594452) (lf 1135037413930598572) (lf 1135037413930598572)) (lf 3309941)) (node (node (lf 130304007577741) (lf 136350717116456) (lf 130304007577741) (lf 130304007577741)) (node (lf 7852433429) (lf 138001864065092) (lf 7852433429) (lf 7852433429)) (node (lf 13798705064518622036022) (lf 1062946280089419812) (lf 13798705064518622036022) (lf 13798705064518622036022)) (lf 1008898686447255592))) (node (node (node (lf 1089541) (lf 16913031292) (lf 1089541) (lf 1089541)) (node (lf 66524279119913) (lf 7896071253637961613364) (lf 66524279119913) (lf 66524279119913)) (node (lf 794719) (lf 114358604840972) (lf 794719) (lf 794719)) (node (lf 3457297) (lf 129756332163180) (lf 3457297) (lf 3457297))) (node (node (lf 95667109314694) (lf 13690830864) (lf 95667109314694) (lf 95667109314694)) (node (lf 175926223028284) (lf 9298122893429356281928) (lf 175926223028284) (lf 175926223028284)) (node (lf 7986798631) (lf 17180049428) (lf 7986798631) (lf 7986798631)) (node (lf 3342661) (lf 9076861042636729712710) (lf 3342661) (lf 3342661))) (node (node (lf 8412526040113757855906) (lf 116558836432926) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 15772246155) (lf 11812429846) (lf 15772246155) (lf 15772246155)) (node (lf 24696946792) (lf 13958955030) (lf 24696946792) (lf 24696946792)) (lf 92369915805712)) (node (node (lf 131404458762415) (lf 7822239236948668891180) (lf 131404458762415) (lf 131404458762415)) (node (lf 135804116164807) (lf 107762541953080) (lf 135804116164807) (lf 135804116164807)) (node (lf 8121147509) (lf 9002902910864219226148) (lf 8121147509) (lf 8121147509)) (lf 1135001675037114412))) (node (node (node (lf 2617434119) (lf 1008898681950502928) (lf 2617434119) (lf 2617434119)) (node (lf 1548443) (lf 9298167918430513791028) (lf 1548443) (lf 1548443)) (node (lf 942181) (lf 1098992667683880972) (lf 942181) (lf 942181)) (node (lf 3440927) (lf 1107993268392067128) (lf 3440927) (lf 3440927))) (node (node (lf 5704687637) (lf 7084306415907579953182) (lf 5704687637) (lf 5704687637)) (node (lf 1663171) (lf 117661971955796) (lf 1663171) (lf 1663171)) (node (lf 136904835915945) (lf 135247849373716) (lf 136904835915945) (lf 136904835915945)) (node (lf 3178841) (lf 1153051262549065832) (lf 3178841) (lf 3178841))) (node (node (lf 1333096278779019300) (lf 6715425583125804515368) (lf 1333096278779019300) (lf 1333096278779019300)) (node (lf 130305886822541) (lf 137999715598372) (lf 130305886822541) (lf 130305886822541)) (node (lf 68727597867093) (lf 891820483057057814) (lf 68727597867093) (lf 68727597867093)) (lf 138551552344080)) (node (node (lf 1466419) (lf 117659287601196) (lf 1466419) (lf 1466419)) (node (lf 8120868937) (lf 1130512371275055172) (lf 8120868937) (lf 8120868937)) (node (lf 140754200477928) (lf 127555160834086) (lf 140754200477928) (lf 140754200477928)) (lf 1135006073083625524))) (node (node (node (lf 11476770955) (lf 954858784151683088) (lf 11476770955) (lf 11476770955)) (node (lf 532541) (lf 9150539923744552026166) (lf 532541) (lf 532541)) (node (lf 1925283) (lf 7231862345302922264590) (lf 1925283) (lf 1925283)) (node (lf 3391789) (lf 1108015258624950328) (lf 3391789) (lf 3391789))) (node (node (lf 1288081174635470862) (lf 7379481342685233922078) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 8412670170696942895236) (lf 140747891376140) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 9224444023324234301610) (lf 17180327956) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3162467)) (node (node (lf 1417261) (lf 9298023796645367906344) (lf 1417261) (lf 1417261)) (node (lf 123159329734856) (lf 107762541953062) (lf 123159329734856) (lf 123159329734856)) (node (lf 139104933028021) (lf 140753058463766) (lf 139104933028021) (lf 139104933028021)) (lf 1116982328389730334)) (node (node (lf 64324987297813) (lf 7527136368864564609070) (lf 64324987297813) (lf 64324987297813)) (node (lf 2056413) (lf 1130534361642156102) (lf 2056413) (lf 2056413)) (node (lf 9445872513900345131228) (lf 1044943972181000230) (lf 9445872513900345131228) (lf 9445872513900345131228)) (lf 13087801408)))) (node (node (node (node (lf 1204357) (lf 14228414548) (lf 1204357) (lf 1204357)) (node (lf 135252682399922) (lf 9298167915131978907694) (lf 135252682399922) (lf 135252682399922)) (node (lf 8389369933) (lf 1130538762775740532) (lf 8389369933) (lf 8389369933)) (node (lf 3293443) (lf 134152230699064) (lf 3293443) (lf 3293443))) (node (node (lf 17043571204103) (lf 954868679756480528) (lf 17043571204103) (lf 17043571204103)) (node (lf 4228309023) (lf 9150593972437638709312) (lf 4228309023) (lf 4228309023)) (node (lf 16443613413) (lf 1044949472289554446) (lf 16443613413) (lf 16443613413)) (node (lf 3350935) (lf 1153055658179723332) (lf 3350935) (lf 3350935))) (node (node (lf 88253503491431971867082756) (lf 7896071241543333707806) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 13490512069) (lf 16844783636) (lf 13490512069) (lf 13490512069)) (node (lf 909419) (lf 96768029392918) (lf 909419) (lf 909419)) (lf 3449251)) (node (node (lf 8707709976289488486564) (lf 7822203208151649861676) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1098999269653364932) (lf 16846028976) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 136905775538359) (lf 882795691481956388) (lf 136905775538359) (lf 136905775538359)) (lf 783720904101576748))) (node (node (node (lf 2483200005) (lf 918821190502694928) (lf 2483200005) (lf 2483200005)) (node (lf 11511308765289750364200) (lf 105565196386356) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 15101321431) (lf 1098975075497836556) (lf 15101321431) (lf 15101321431)) (node (lf 3211543) (lf 140753059053672) (lf 3211543) (lf 3211543))) (node (node (lf 149534722342924) (lf 1008923970718318608) (lf 149534722342924) (lf 149534722342924)) (node (lf 17248559295) (lf 8265096220299510841420) (lf 17248559295) (lf 17248559295)) (node (lf 15638257863) (lf 114360215437332) (lf 15638257863) (lf 15638257863)) (node (lf 3293511) (lf 1153056757825585222) (lf 3293511) (lf 3293511))) (node (node (lf 30239724216359) (lf 9298167906335885885470) (lf 30239724216359) (lf 30239724216359)) (node (lf 59928551661581) (lf 138001863180310) (lf 59928551661581) (lf 59928551661581)) (node (lf 16577896691) (lf 107763951239190) (lf 16577896691) (lf 16577896691)) (lf 98966985670672)) (node (node (lf 1071953480082866318) (lf 100067101294636) (lf 1071953480082866318) (lf 1071953480082866318)) (node (lf 135254830145746) (lf 13959913528) (lf 135254830145746) (lf 135254830145746)) (node (lf 8121131113) (lf 1071971071530221604) (lf 8121131113) (lf 8121131113)) (lf 954870335063883822))) (node (node (node (lf 1630343) (lf 810742494416699408) (lf 1630343) (lf 1630343)) (node (lf 1564827) (lf 7822284278442500816950) (lf 1564827) (lf 1564827)) (node (lf 106994141370981130044981282) (lf 1153051256375050252) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3195173) (lf 1098987168514752568) (lf 3195173) (lf 3195173))) (node (node (lf 10256777031044682629126) (lf 9150341752166807830558) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 42336097181701) (lf 123159664394326) (lf 42336097181701) (lf 42336097181701)) (node (lf 136904835670185) (lf 13960085524) (lf 136904835670185) (lf 136904835670185)) (node (lf 3342681) (lf 9076870070726705397868) (lf 3342681) (lf 3342681))) (node (node (lf 15637749925) (lf 8264952085320225423400) (lf 15637749925) (lf 15637749925)) (node (lf 8707854109071898132620) (lf 1130512369127571492) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 68727329300533) (lf 140750642249750) (lf 68727329300533) (lf 68727329300533)) (lf 1597456)) (node (node (lf 16308936883) (lf 136350985551916) (lf 16308936883) (lf 16308936883)) (node (lf 1549304248285167688) (lf 1130531062973005892) (lf 1549304248285167688) (lf 1549304248285167688)) (node (lf 2056435) (lf 107756703383590) (lf 2056435) (lf 2056435)) (lf 963870386754863158))) (node (node (node (lf 7453250302387237781643) (lf 864790088797028368) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 8389107765) (lf 123157516910646) (lf 8389107765) (lf 8389107765)) (node (lf 8929278100447367282850) (lf 78069083979790) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3457327) (lf 140753863868472) (lf 3457327) (lf 3457327))) (node (node (lf 1581215) (lf 9150368773764572102686) (lf 1581215) (lf 1581215)) (node (lf 6912794631) (lf 137998239055886) (lf 6912794631) (lf 6912794631)) (node (lf 8389501005) (lf 1107993268392067092) (lf 8389501005) (lf 8389501005)) (lf 3178857)) (node (node (lf 11068532857727317475340) (lf 109962437656616) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 16309199059) (lf 16846028838) (lf 16309199059) (lf 16309199059)) (node (lf 139104664461525) (lf 96768029409316) (lf 139104664461525) (lf 139104664461525)) (lf 13087522846)) (node (node (lf 134702322573477) (lf 7527172397661583638574) (lf 134702322573477) (lf 134702322573477)) (node (lf 2056415) (lf 138004280246376) (lf 2056415) (lf 2056415)) (node (lf 9335178535360133824700) (lf 127557308317734) (lf 9335178535360133824700) (lf 9335178535360133824700)) (lf 1008916280780783688)))) (node (node (node (node (lf 1204359) (lf 15033172003) (lf 1204359) (lf 1204359)) (node (lf 35737953558581) (lf 138550143057966) (lf 35737953558581) (lf 35737953558581)) (node (lf 15101305037) (lf 114358604693516) (lf 15101305037) (lf 15101305037)) (node (lf 3449251) (lf 114362364067908) (lf 3449251) (lf 3449251))) (node (node (lf 3154255887) (lf 954873077803057168) (lf 3154255887) (lf 3154255887)) (node (lf 12953575583) (lf 136352327729216) (lf 12953575583) (lf 12953575583)) (node (lf 16443547813) (lf 9076861011850404134926) (lf 16443547813) (lf 16443547813)) (node (lf 3473729) (lf 1071971073811923014) (lf 3473729) (lf 3473729))) (node (node (lf 88255274414894044026257412) (lf 109961766567966) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 128107132035269) (lf 129752774836244) (lf 128107132035269) (lf 128107132035269)) (node (lf 16040935654) (lf 114360215437334) (lf 16040935654) (lf 16040935654)) (lf 3391869)) (node (node (lf 8707709976289488437388) (lf 95669054717996) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1098999269653364932) (lf 138004548419692) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 135805995245751) (lf 140748494667812) (lf 135805995245751) (lf 135805995245751)) (lf 900814494413422636))) (node (node (node (lf 1351813) (lf 1116979577059786768) (lf 1351813) (lf 1351813)) (node (lf 499755) (lf 8265060178308352278580) (lf 499755) (lf 499755)) (node (lf 193520556818524) (lf 140746884055052) (lf 193520556818524) (lf 193520556818524)) (node (lf 3375389) (lf 1108019660563857524) (lf 3375389) (lf 3375389))) (node (node (lf 1204243) (lf 1117015860944044048) (lf 1204243) (lf 1204243)) (node (lf 1153027620231151792) (lf 8265105227498765598796) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 1108016365787996358) (lf 140748494503956) (lf 1108016365787996358) (lf 1108016365787996358)) (node (lf 3457357) (lf 1108013065641574504) (lf 3457357) (lf 3457357))) (node (node (lf 88859811084653856798556166) (lf 138549069316126) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 114912724082885) (lf 129752774836246) (lf 114912724082885) (lf 114912724082885)) (node (lf 16577880243) (lf 135251742343190) (lf 16577880243) (lf 16577880243)) (lf 109964249595920)) (node (node (lf 97318524526761) (lf 7822320301741961707564) (lf 97318524526761) (lf 97318524526761)) (node (lf 6510272597) (lf 129752774836280) (lf 6510272597) (lf 6510272597)) (node (lf 13872496543863466164280) (lf 1153049058962374692) (lf 13872496543863466164280) (lf 13872496543863466164280)) (lf 819754099167117364))) (node (node (node (lf 1384581) (lf 954857684640038928) (lf 1384581) (lf 1384581)) (node (lf 2056371) (lf 7822320307239519846454) (lf 2056371) (lf 2056371)) (node (lf 1876163) (lf 891790796242714638) (lf 1876163) (lf 1876163)) (node (lf 3162407) (lf 129756331606072) (lf 3162407) (lf 3162407))) (node (node (lf 1269899) (lf 7084324430306089467934) (lf 1269899) (lf 1269899)) (node (lf 97926681115943859833552900) (lf 138553498501216) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 9150634525732254580904) (lf 135251742343188) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3539291)) (node (node (lf 3154485291) (lf 7379517376979811090472) (lf 3154485291) (lf 3154485291)) (node (lf 1504253957554880526) (lf 1130537657895387172) (lf 1504253957554880526) (lf 1504253957554880526)) (node (lf 112434676557187076642734132) (lf 1098987168514752534) (lf 112434676557187076642734132) (lf 112434676557187076642734132)) (lf 783715955963707422)) (node (node (lf 8929043885775664726162) (lf 9297969756748374245422) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 761931) (lf 140750642962500) (lf 761931) (lf 761931)) (node (lf 14020088513050675216444) (lf 130849266139174) (lf 14020088513050675216444) (lf 14020088513050675216444)) (lf 900825489529700416))) (node (node (node (lf 3020038157) (lf 1116991671687872528) (lf 3020038157) (lf 3020038157)) (node (lf 12953559221) (lf 109964048269376) (lf 12953559221) (lf 12953559221)) (node (lf 7047258181) (lf 114361021612046) (lf 7047258181) (lf 7047258181)) (node (lf 3391797) (lf 1153030369411907652) (lf 3391797) (lf 3391797))) (node (node (lf 15033958558) (lf 8264952079822667284510) (lf 15033958558) (lf 15033958558)) (node (lf 127008023044231) (lf 1130512367651176462) (lf 127008023044231) (lf 127008023044231)) (node (lf 139104127639757) (lf 140750776483860) (lf 139104127639757) (lf 139104127639757)) (lf 3342697)) (node (node (lf 97318390292621) (lf 112161460944936) (lf 97318390292621) (lf 97318390292621)) (node (lf 16309182611) (lf 130852286480422) (lf 16309182611) (lf 16309182611)) (node (lf 9298276040563618513076) (lf 1044925280483065892) (lf 9298276040563618513076) (lf 9298276040563618513076)) (lf 810740302842593320)) (node (node (lf 134152566751396) (lf 109962840309806) (lf 134152566751396) (lf 134152566751396)) (node (lf 1728667) (lf 138005085552756) (lf 1728667) (lf 1728667)) (node (lf 141304157634784) (lf 140753058463782) (lf 141304157634784) (lf 141304157634784)) (lf 1008918477656555596)))) (node (node (node (node (lf 1335435) (lf 1135043456478969976) (lf 1335435) (lf 1335435)) (node (lf 66524816023607) (lf 8264961099116549947444) (lf 66524816023607) (lf 66524816023607)) (node (lf 16980353229) (lf 7231862344203410636812) (lf 16980353229) (lf 16980353229)) (node (lf 3383707) (lf 1044943977013116998) (lf 3383707) (lf 3383707))) (node (node (lf 96217938911371) (lf 13422362640) (lf 96217938911371) (lf 96217938911371)) (node (lf 1581121) (lf 7896161336625625464904) (lf 1581121) (lf 1581121)) (node (lf 7047274567) (lf 107756703105044) (lf 7047274567) (lf 7047274567)) (node (lf 3178821) (lf 8707908146763358076998) (lf 3178821) (lf 3178821))) (node (node (lf 99517145063557) (lf 112160789856286) (lf 99517145063557) (lf 99517145063557)) (node (lf 1044949476249747652) (lf 90170355646486) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 16040902830) (lf 11811471382) (lf 16040902830) (lf 16040902830)) (lf 3506557)) (node (node (lf 11142112669538808283150) (lf 8264952087519248678956) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 7986667591) (lf 138005085290612) (lf 7986667591) (lf 7986667591)) (node (lf 1117028513516011702) (lf 8781532974780047196196) (lf 1117028513516011702) (lf 1117028513516011702)) (lf 954870334929666092))) (node (node (node (lf 13221798021) (lf 819747494782369808) (lf 13221798021) (lf 13221798021)) (node (lf 11585104751533025017898) (lf 116560312827956) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 17248821469) (lf 1153029266142167052) (lf 17248821469) (lf 17248821469)) (node (lf 3490077) (lf 114362363183160) (lf 3490077) (lf 3490077))) (node (node (lf 115460667555987) (lf 16643981328) (lf 115460667555987) (lf 115460667555987)) (node (lf 614467) (lf 138552156323916) (lf 614467) (lf 614467)) (node (lf 8121032745) (lf 13958955028) (lf 8121032745) (lf 8121032745)) (node (lf 3457359) (lf 1108019662711341172) (lf 3457359) (lf 3457359))) (node (node (lf 31338833174565) (lf 7379481348182792060968) (lf 31338833174565) (lf 31338833174565)) (node (lf 114912724033677) (lf 137999715450916) (lf 114912724033677) (lf 114912724033677)) (node (lf 68727597867123) (lf 13959102486) (lf 68727597867123) (lf 68727597867123)) (lf 123158389325840)) (node (node (lf 864788446912544936) (lf 9150503889449974857772) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 8120967255) (lf 135250333057080) (lf 8120967255) (lf 8120967255)) (node (lf 141303956283625) (lf 1153055656032239652) (lf 141303956283625) (lf 141303956283625)) (lf 954862087988478004))) (node (node (node (lf 1138699) (lf 11543085072) (lf 1138699) (lf 1138699)) (node (lf 9224227824150015983770) (lf 8265060179407863906358) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1892547) (lf 96766552883214) (lf 1892547) (lf 1892547)) (node (lf 3326247) (lf 17181573176) (lf 3326247) (lf 3326247))) (node (node (lf 156136825651212) (lf 8264916051025648255006) (lf 156136825651212) (lf 156136825651212)) (node (lf 117111747289221) (lf 96767426265100) (lf 117111747289221) (lf 117111747289221)) (node (lf 16040960235) (lf 13959102484) (lf 16040960235) (lf 16040960235)) (lf 3473761)) (node (node (lf 15772000427) (lf 9150404808059149271080) (lf 15772000427) (lf 15772000427)) (node (lf 123159329734856) (lf 11812429862) (lf 123159329734856) (lf 123159329734856)) (node (lf 139104664576181) (lf 17181573142) (lf 139104664576181) (lf 139104664576181)) (lf 900809546275553310)) (node (node (lf 64324987412501) (lf 8264961095818015064110) (lf 64324987412501) (lf 64324987412501)) (node (lf 12765696389844770111562) (lf 1044943975603830854) (lf 12765696389844770111562) (lf 12765696389844770111562)) (node (lf 141304224719037) (lf 114362363183142) (lf 141304224719037) (lf 141304224719037)) (lf 1116998271643877440))) (node (node (node (lf 112711552835723) (lf 954863182198259728) (lf 112711552835723) (lf 112711552835723)) (node (lf 16980091061) (lf 9150503900445091135552) (lf 16980091061) (lf 16980091061)) (node (lf 7315693605) (lf 1107963581578018830) (lf 7315693605) (lf 7315693605)) (node (lf 3178809) (lf 1098992671441977412) (lf 3178809) (lf 3178809))) (node (node (lf 417827) (lf 7084369466302363254814) (lf 417827) (lf 417827)) (node (lf 8486466154191170060422) (lf 140754333843470) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 139104127590573) (lf 1099005860212703252) (lf 139104127590573) (lf 139104127590573)) (lf 3482023)) (node (node (lf 97318390243469) (lf 116559507521576) (lf 97318390243469) (lf 97318390243469)) (node (lf 64327135158293) (lf 17181925414) (lf 64327135158293) (lf 64327135158293)) (node (lf 9298276040562678857908) (lf 882802294994272292) (lf 9298276040562678857908) (lf 9298276040562678857908)) (lf 918826693899681832)) (node (node (lf 31339772698647) (lf 112161863598126) (lf 31339772698647) (lf 31339772698647)) (node (lf 1810525) (lf 1130534363923857512) (lf 1810525) (lf 1810525)) (node (lf 141303889002688) (lf 1108019656671526950) (lf 141303889002688) (lf 141303889002688)) (lf 13691543628))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 1117009266760155220) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 93696104730989123407855638) (lf 8265105211006091182126) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 6241820749) (lf 1071986464089030764) (lf 6241820749) (lf 6241820749)) (node (lf 3219847) (lf 13960085560) (lf 3219847) (lf 3219847))) (node (node (lf 112161729912964) (lf 12214255632) (lf 112161729912964) (lf 112161729912964)) (node (lf 4362592303) (lf 9298113881832055013440) (lf 4362592303) (lf 4362592303)) (node (lf 16443580645) (lf 936857583674245134) (lf 16443580645) (lf 16443580645)) (node (lf 3391803) (lf 1153049061109858372) (lf 3391803) (lf 3391803))) (node (node (lf 29140078370853) (lf 7379562407478526738462) (lf 29140078370853) (lf 29140078370853)) (node (lf 7047028807) (lf 16844636180) (lf 7047028807) (lf 7047028807)) (node (lf 1067481769849749676) (lf 1108019656671526932) (lf 1067481769849749676) (lf 1067481769849749676)) (lf 3277175)) (node (node (lf 130304812884133) (lf 138549740404776) (lf 130304812884133) (lf 130304812884133)) (node (lf 64327135043605) (lf 108863463579718) (lf 64327135043605) (lf 64327135043605)) (node (lf 113038991888536552793096246) (lf 1071953479344177188) (lf 113038991888536552793096246) (lf 113038991888536552793096246)) (lf 1134999476013858856))) (node (node (node (lf 1409392645) (lf 774706000279355408) (lf 1409392645) (lf 1409392645)) (node (lf 66524816023593) (lf 8265006135112823734324) (lf 66524816023593) (lf 66524816023593)) (node (lf 6510338079) (lf 140746883907596) (lf 6510338079) (lf 6510338079)) (node (lf 3522833) (lf 130855843790958) (lf 3522833) (lf 3522833))) (node (node (lf 95668115988618) (lf 1117009263874179088) (lf 95668115988618) (lf 95668115988618)) (node (lf 175926223028280) (lf 123158724870216) (lf 175926223028280) (lf 175926223028280)) (node (lf 6912794663) (lf 96768029392916) (lf 6912794663) (lf 6912794663)) (node (lf 3162439) (lf 1153051260267364422) (lf 3162439) (lf 3162439))) (node (node (lf 8412490009117514285188) (lf 9150548917749667250206) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1053954476615417994) (lf 16845766678) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 7986913395) (lf 127550328455190) (lf 7986913395) (lf 7986913395)) (lf 107213658325008)) (node (node (lf 131403519221903) (lf 8264961094718503436332) (lf 131403519221903) (lf 131403519221903)) (node (lf 135804653068487) (lf 138001863180344) (lf 135804653068487) (lf 135804653068487)) (node (lf 8121147497) (lf 9076689887159191650340) (lf 8121147497) (lf 8121147497)) (lf 11544059948))) (node (node (node (lf 4764917767) (lf 1116985074618007568) (lf 4764917767) (lf 4764917767)) (node (lf 2056381) (lf 123157382692916) (lf 2056381) (lf 2056381)) (node (lf 827459) (lf 140751448145932) (lf 827459) (lf 827459)) (node (lf 3473695) (lf 140750642249784) (lf 3473695) (lf 3473695))) (node (node (lf 10182981059645083369476) (lf 7379454321087469649950) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 1728707) (lf 123159530176596) (lf 1728707) (lf 1728707)) (node (lf 136904835899593) (lf 17180180500) (lf 136904835899593) (lf 136904835899593)) (node (lf 3211609) (lf 9076897090125446414440) (lf 3211609) (lf 3211609))) (node (node (lf 1333122668064743460) (lf 7084360464600666636328) (lf 1333122668064743460) (lf 1333122668064743460)) (node (lf 8707854109071898132676) (lf 882795697320525860) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 68727597867061) (lf 114362363183126) (lf 68727597867061) (lf 68727597867061)) (lf 286736)) (node (node (lf 3691421747) (lf 9150593961442522431532) (lf 3691421747) (lf 3691421747)) (node (lf 8120967241) (lf 114362363895876) (lf 8120967241) (lf 8120967241)) (node (lf 140754200461544) (lf 134152230699046) (lf 140754200461544) (lf 140754200461544)) (lf 12080930868))) (node (node (node (lf 13624254603) (lf 1116988373152940048) (lf 13624254603) (lf 13624254603)) (node (lf 8389140541) (lf 116560447045686) (lf 8389140541) (lf 8389140541)) (node (lf 1990851) (lf 936838891976294414) (lf 1990851) (lf 1990851)) (node (lf 3457325) (lf 140753326932024) (lf 3457325) (lf 3457325))) (node (node (lf 10551960982613777367054) (lf 7822203200455068467230) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 8412670172895966150788) (lf 140754333827084) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1941613) (lf 891820483057057812) (lf 1941613) (lf 1941613)) (lf 3195235)) (node (node (lf 59926403915789) (lf 105564391079976) (lf 59926403915789) (lf 59926403915789)) (node (lf 5839167571) (lf 138001863180326) (lf 5839167571) (lf 5839167571)) (node (lf 136905641205973) (lf 1108015258624950294) (lf 136905641205973) (lf 136905641205973)) (lf 1134996726899245086)) (node (node (lf 93089501971846011145191444) (lf 7822284274044454305838) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 1810587) (lf 1130538759688732742) (lf 1810587) (lf 1810587)) (node (lf 9445872513900345131196) (lf 1098987168514752550) (lf 9445872513900345131196) (lf 9445872513900345131196)) (lf 918844288233209928)))) (node (node (node (node (lf 1335429) (lf 14228676692) (lf 1335429) (lf 1335429)) (node (lf 16510279858) (lf 123156980039726) (lf 16510279858) (lf 16510279858)) (node (lf 761933) (lf 140754334695542) (lf 761933) (lf 761933)) (node (lf 3318163) (lf 135251742343224) (lf 3318163) (lf 3318163))) (node (node (lf 1140973575) (lf 1116998268757737488) (lf 1140973575) (lf 1140973575)) (node (lf 4228243487) (lf 9298167925027583557696) (lf 4228243487) (lf 4228243487)) (node (lf 15906676933) (lf 1071971070053826574) (lf 15906676933) (lf 15906676933)) (node (lf 3375425) (lf 1153056757691367492) (lf 3375425) (lf 3375425))) (node (node (lf 88255274414894044227608610) (lf 9150449838557864919070) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 128107132035271) (lf 138001997414420) (lf 128107132035271) (lf 128107132035271)) (node (lf 909415) (lf 90163711868950) (lf 909415) (lf 909415)) (lf 3187075)) (node (node (lf 8707655931444491223180) (lf 8264925065921484406828) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 120960574963908) (lf 127555161251944) (lf 120960574963908) (lf 120960574963908)) (node (lf 136905775440087) (lf 891802890870915108) (lf 136905775440087) (lf 136905775440087)) (lf 810742501865848876))) (node (node (node (lf 4630683653) (lf 954849988058529808) (lf 4630683653) (lf 4630683653)) (node (lf 11511308769138242404392) (lf 7822320306140008218676) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 15101321375) (lf 140749300662284) (lf 15101321375) (lf 15101321375)) (node (lf 3277079) (lf 1099008063262589036) (lf 3277079) (lf 3277079))) (node (node (lf 149534722342924) (lf 1117010363385823248) (lf 149534722342924) (lf 149534722342924)) (node (lf 12953559217) (lf 9150539935839179931724) (lf 12953559217) (lf 12953559217)) (node (lf 16577847527) (lf 1044925280483049492) (lf 16577847527) (lf 16577847527)) (node (lf 3342663) (lf 1062977069367787624) (lf 3342663) (lf 3342663))) (node (node (lf 56628540153895) (lf 123155906297886) (lf 56628540153895) (lf 56628540153895)) (node (lf 12249124504285601153092) (lf 138001997414422) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 16443662547) (lf 108863462883350) (lf 16443662547) (lf 16443662547)) (lf 100066497314832)) (node (node (lf 8781505959783715651726) (lf 7896071249239915102252) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 135254360342726) (lf 16846028856) (lf 135254360342726) (lf 135254360342726)) (node (lf 66528306077753) (lf 1107999868549251108) (lf 66528306077753) (lf 66528306077753)) (lf 1116999921649516590))) (node (node (node (lf 13355835527) (lf 864785690750451728) (lf 13355835527) (lf 13355835527)) (node (lf 2056383) (lf 8265006136212335362102) (lf 2056383) (lf 2056383)) (node (lf 1892581) (lf 1153056753933271052) (lf 1892581) (lf 1892581)) (node (lf 3260709) (lf 1107994367903711288) (lf 3260709) (lf 3260709))) (node (node (lf 10256777044238822162438) (lf 92369580261406) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 97926681115943860034904130) (lf 136353804124246) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1117020816129425608) (lf 127555160834068) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3359067) (lf 9076897092324469669996) (lf 3359067) (lf 3359067))) (node (node (lf 15637815465) (lf 9150395800859894513704) (lf 15637815465) (lf 15637815465)) (node (lf 8707854107422429315212) (lf 1044925283906158628) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 68727329169461) (lf 114362497417238) (lf 68727329169461) (lf 68727329169461)) (lf 756694358199435294)) (node (node (lf 12282388627) (lf 138550008840236) (lf 12282388627) (lf 12282388627)) (node (lf 1549304248956272712) (lf 1062957274601717828) (lf 1549304248956272712) (lf 1549304248956272712)) (node (lf 2056427) (lf 108856349229094) (lf 2056427) (lf 2056427)) (lf 963877534855512118))) (node (node (node (lf 1155085) (lf 900818886352863248) (lf 1155085) (lf 1155085)) (node (lf 499757) (lf 136351656640566) (lf 499757) (lf 499757)) (node (lf 1876069) (lf 114358739058702) (lf 1876069) (lf 1876069)) (node (lf 3506479) (lf 140753998102584) (lf 3506479) (lf 3506479))) (node (node (lf 1843359) (lf 9297942726354516951070) (lf 1843359) (lf 1843359)) (node (lf 98531217821732469624815622) (lf 96767426281486) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 8389500973) (lf 140750642249748) (lf 8389500973) (lf 8389500973)) (lf 3211625)) (node (node (lf 11068532865973856059404) (lf 7822338313941447966760) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 14295916691) (lf 127553751547942) (lf 14295916691) (lf 14295916691)) (node (lf 139104664461493) (lf 882795691481808932) (lf 139104664461493) (lf 139104664461493)) (lf 774711505823563816)) (node (node (lf 103366241173668) (lf 7822320302841473335342) (lf 103366241173668) (lf 103366241173668)) (node (lf 1826971) (lf 129756331991148) (lf 1826971) (lf 1826971)) (node (lf 141304224751841) (lf 129756331606054) (lf 141304224751841) (lf 141304224751841)) (lf 13423370312)))) (node (node (node (node (lf 1335431) (lf 15033720928) (lf 1335431) (lf 1335431)) (node (lf 31339772813353) (lf 7527091336166825705524) (lf 31339772813353) (lf 31339772813353)) (node (lf 16980386013) (lf 882782497342144524) (lf 16980386013) (lf 16980386013)) (node (lf 3482023) (lf 1044942877501489220) (lf 3482023) (lf 3482023))) (node (node (lf 2080497675) (lf 963880277192015888) (lf 2080497675) (lf 2080497675)) (node (lf 12819292335) (lf 138551351017536) (lf 12819292335) (lf 12819292335)) (node (lf 15369543845) (lf 1153056754067488782) (lf 15369543845) (lf 15369543845)) (node (lf 3506497) (lf 1098992671576195142) (lf 3506497) (lf 3506497))) (node (node (lf 99517413531813) (lf 7822338308443889827870) (lf 99517413531813) (lf 99517413531813)) (node (lf 14027399365) (lf 138005084798996) (lf 14027399365) (lf 14027399365)) (node (lf 131407344877742) (lf 1044925280483049494) (lf 131407344877742) (lf 131407344877742)) (lf 3416479)) (node (node (lf 1433647) (lf 7084360466799689891884) (lf 1433647) (lf 1433647)) (node (lf 134155184283844) (lf 130853696135278) (lf 134155184283844) (lf 134155184283844)) (node (lf 135805189939383) (lf 7305793448880598712356) (lf 135805189939383) (lf 135805189939383)) (lf 900827139401121836))) (node (node (node (lf 1613957) (lf 1134993975837704208) (lf 1613957) (lf 1613957)) (node (lf 1007677) (lf 9150503893848021368884) (lf 1007677) (lf 1007677)) (node (lf 15101321425) (lf 7305793435686459179020) (lf 15101321425) (lf 15101321425)) (node (lf 3391773) (lf 140753864360052) (lf 3391773) (lf 3391773))) (node (node (lf 1543675923) (lf 1135030259721961488) (lf 1543675923) (lf 1543675923)) (node (lf 1597507) (lf 117661435084876) (lf 1597507) (lf 1597507)) (node (lf 1908841) (lf 11811471380) (lf 1908841) (lf 1908841)) (node (lf 3490125) (lf 140753059315816) (lf 3490125) (lf 3490125))) (node (node (lf 88859811120682653817520134) (lf 8264916056523206393896) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 130306155323595) (lf 138005219033110) (lf 130306155323595) (lf 130306155323595)) (node (lf 16309182643) (lf 17181310998) (lf 16309182643) (lf 16309182643)) (lf 112163272884240)) (node (node (lf 106114751783085) (lf 109962706092076) (lf 106114751783085) (lf 106114751783085)) (node (lf 5839167561) (lf 138004547862584) (lf 5839167561) (lf 5839167561)) (node (lf 141303956300021) (lf 9076861023945032040484) (lf 141303956300021) (lf 141303956300021)) (lf 864790095440904244))) (node (node (node (lf 1646725) (lf 1008900880973791248) (lf 1646725) (lf 1646725)) (node (lf 1400987) (lf 9150485880549023481910) (lf 1400987) (lf 1400987)) (node (lf 1876131) (lf 114358738911246) (lf 1876131) (lf 1876131)) (node (lf 3211559) (lf 130855843250232) (lf 3211559) (lf 3211559))) (node (node (lf 156134677839884) (lf 7527046288075924013086) (lf 156134677839884) (lf 156134677839884)) (node (lf 117111747322053) (lf 138555109113976) (lf 117111747322053) (lf 117111747322053)) (node (lf 1117020816129196200) (lf 17181310996) (lf 1117020816129196200) (lf 1117020816129196200)) (lf 3318163)) (node (node (lf 90068884478223274941366282) (lf 7527091329569755938856) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1504262754990112782) (lf 1130538757407031332) (lf 1504262754990112782) (lf 1504262754990112782)) (node (lf 139104933028083) (lf 140750776483862) (lf 139104933028083) (lf 139104933028083)) (lf 810737553727979550)) (node (node (lf 1482805) (lf 98967723868206) (lf 1482805) (lf 1482805)) (node (lf 1007709) (lf 140754334285892) (lf 1007709) (lf 1007709)) (node (lf 14020088513050138345532) (lf 134148203675686) (lf 14020088513050138345532) (lf 14020088513050138345532)) (lf 918839888039215168))) (node (node (node (lf 5167521805) (lf 1135006070465789968) (lf 5167521805) (lf 5167521805)) (node (lf 12953559213) (lf 7822338327135587500096) (lf 12953559213) (lf 12953559213)) (node (lf 7047258149) (lf 1071953477867782158) (lf 7047258149) (lf 7047258149)) (node (lf 3424565) (lf 1044949475913433156) (lf 3424565) (lf 3424565))) (node (node (lf 303139) (lf 9150395795362336374814) (lf 303139) (lf 303139)) (node (lf 1035945575462789314) (lf 1130531059349127182) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 139104127639725) (lf 127557308317716) (lf 139104127639725) (lf 139104127639725)) (lf 3285391)) (node (node (lf 95119232770189) (lf 8265096200508301541416) (lf 95119232770189) (lf 95119232770189)) (node (lf 8929188018558074372242) (lf 138005084799014) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 9298276040563618382004) (lf 1098968476816818212) (lf 9298276040563618382004) (lf 9298276040563618382004)) (lf 819747502097350696)) (node (node (lf 1098981675319574692) (lf 7822338317239982850094) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 2056395) (lf 138005219770486) (lf 2056395) (lf 2056395)) (node (lf 141304157634752) (lf 1108015258624950310) (lf 141304157634752) (lf 141304157634752)) (lf 1008918479804039244)))) (node (node (node (node (lf 1597579) (lf 16644333688) (lf 1597579) (lf 1597579)) (node (lf 66524279136297) (lf 100067638165556) (lf 66524279136297) (lf 66524279136297)) (node (lf 1135030266232471756) (lf 1153011673955860492) (lf 1135030266232471756) (lf 1135030266232471756)) (node (lf 3178765) (lf 1107994371796418630) (lf 3178765) (lf 3178765))) (node (node (lf 96217938911367) (lf 1008918473160097808) (lf 96217938911367) (lf 96217938911367)) (node (lf 1441187619047702584) (lf 9298113886230101524552) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 7047274535) (lf 108856348950548) (lf 7047274535) (lf 7047274535)) (node (lf 3195205) (lf 9003056051943247773766) (lf 3195205) (lf 3195205))) (node (node (lf 99517413499013) (lf 7896161313535881281566) (lf 99517413499013) (lf 99517413499013)) (node (lf 630859) (lf 137999715434518) (lf 630859) (lf 630859)) (node (lf 7449976937) (lf 3758407702) (lf 7449976937) (lf 7449976937)) (lf 3539325)) (node (node (lf 11142328842320922066958) (lf 9297969755648862617644) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 5839052823) (lf 135251742646390) (lf 5839052823) (lf 5839052823)) (node (lf 1117028512710705334) (lf 1153029267752779812) (lf 1117028512710705334) (lf 1117028512710705334)) (lf 1008900885470511148))) (node (node (node (lf 1105927) (lf 864783491727163408) (lf 1105927) (lf 1105927)) (node (lf 1564861) (lf 8265105214304626065460) (lf 1564861) (lf 1564861)) (node (lf 17248821457) (lf 936857583540027404) (lf 17248821457) (lf 17248821457)) (node (lf 3522845) (lf 1044942872669356088) (lf 3522845) (lf 3522845))) (node (node (lf 3556941843) (lf 16912449552) (lf 3556941843) (lf 3556941843)) (node (lf 680003) (lf 8265105231896812109908) (lf 680003) (lf 680003)) (node (lf 7047028777) (lf 127550328455188) (lf 7047028777) (lf 7047028777)) (node (lf 3539279) (lf 140753864622196) (lf 3539279) (lf 3539279))) (node (node (lf 57727112241189) (lf 8264925063722461151272) (lf 57727112241189) (lf 57727112241189)) (node (lf 121510062301325) (lf 96768030367780) (lf 121510062301325) (lf 121510062301325)) (node (lf 66528306159669) (lf 127550328602646) (lf 66528306159669) (lf 66528306159669)) (lf 136350381572112)) (node (node (lf 105564995961004) (lf 112161729380396) (lf 105564995961004) (lf 105564995961004)) (node (lf 8120885321) (lf 138005219033144) (lf 8120885321) (lf 8120885321)) (node (lf 1153058410315284712) (lf 1153056755543883812) (lf 1153058410315284712) (lf 1153058410315284712)) (lf 954870335466537012))) (node (node (node (lf 1006739467) (lf 810743593928343568) (lf 1006739467) (lf 1006739467)) (node (lf 1548349) (lf 9150503894947532996662) (lf 1548349) (lf 1548349)) (node (lf 1892515) (lf 891790796242731022) (lf 1892515) (lf 1892515)) (node (lf 3457321) (lf 1099005860212703288) (lf 3457321) (lf 3457321))) (node (node (lf 1302559) (lf 9150359766565317345310) (lf 1302559) (lf 1302559)) (node (lf 8412670172896167502018) (lf 138000521592844) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15906726091) (lf 130849266139156) (lf 15906726091) (lf 15906726091)) (lf 3490145)) (node (node (lf 11745452171) (lf 100066832859176) (lf 11745452171) (lf 11745452171)) (node (lf 14027423944) (lf 16845766694) (lf 14027423944) (lf 14027423944)) (node (lf 134706483601589) (lf 1062977062656868374) (lf 134706483601589) (lf 134706483601589)) (lf 918841536971112478)) (node (node (lf 31339638464533) (lf 9150404811357684154414) (lf 31339638464533) (lf 31339638464533)) (node (lf 1827037) (lf 1130531063107223622) (lf 1827037) (lf 1827037)) (node (lf 141304224653533) (lf 1044942872669356070) (lf 141304224653533) (lf 141304224653533)) (lf 1135012670153392192))) (node (node (node (lf 112711552835717) (lf 963870381587218448) (lf 112711552835717) (lf 112711552835717)) (node (lf 16980091053) (lf 112163071557696) (lf 16980091053) (lf 16980091053)) (node (lf 7852564549) (lf 140747018272782) (lf 7852564549) (lf 7852564549)) (node (lf 3211577) (lf 1107999870696734788) (lf 3211577) (lf 3211577))) (node (node (lf 1351843) (lf 7896026205547059920926) (lf 1351843) (lf 1351843)) (node (lf 1035945575395639430) (lf 16844505108) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 130307497500845) (lf 140753058463764) (lf 130307497500845) (lf 130307497500845)) (lf 3506545)) (node (node (lf 130304007577765) (lf 9150593959243499175976) (lf 130304007577765) (lf 130304007577765)) (node (lf 6241820693) (lf 11812429880) (lf 6241820693) (lf 6241820693)) (node (lf 2023543) (lf 891809494249029668) (lf 2023543) (lf 2023543)) (lf 954855490918711336)) (node (node (lf 65424767508519) (lf 8265096203806836424750) (lf 65424767508519) (lf 65424767508519)) (node (lf 6510321749) (lf 1130537662458789992) (lf 6510321749) (lf 6510321749)) (node (lf 1157563659344150720) (lf 140753863868454) (lf 1157563659344150720) (lf 1157563659344150720)) (lf 13691805772))))))
set_option maxRecDepth 524288 in
private def p26866 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xbbc35586f70c5e033c05b8caca02b164c1d742e585820b92809c2510351135624384d4a0230e7c17744498892110c356c1fd026d0d0e160803b06851a8e35686a30b0d3f1607c8fc4a01f1a7c1c187110d8e0f42806c0b7019d402e22e845f00453ffe7ff86ac86870d14171433986860ce41fd5009874a0fea803c5db0bed1b9e38886e708991a8e36b87088c1f183c3514fc5894a3f12802c4dd0a313ece7d98502a00714b42ed8572a00318dc321458982c209722c2c589089616127f9c0f9094e04da251c2bb09460e7417745af83fa16bc0f18fa59f4a3fca0c0c49f03fa16cc7f98fb91ff505d60c0817504b93ffe36b865a9ffb0fac1a34ffb88e213026d6c3531b593ece230857287630b0c1868fb2875f0ebc1f483b09ff30dac1d64ff78a5a124c2364ff587060b4a779c2c11de5033615d82ef019a3fa435542118966013417e420f841e09241084fa981ee3ea27f9c0f91fe3127c022813685ef0b0c17b4fef81f202dc0fe81371fdb033c7f5c6591fd31bdc31741f9809e0bea0fac1f9048207d27f3c4310759267e4cf8a2b04e2265a4cfc26704c2098c4cf457d81fe00e409145778afa114c2bb4fe586b610541a846678dfa199a543c5470a962a1a7f1c49d09813f8603180809fbf14b424985749fbb0a5c1044fdb9fb63f747ed8e529fbb16c47594e579ca6395c28f8e54991f02542898c8e822303dc014816702213f6e2d985ad1cb13f6603180a09faf172c2fc459f87da09722cec59d08b6167a713ce251c4e147c71141af852606ba7eac0a502b6018c0c94fd38582104c20a82e68d1708f434d868a8cf71c3433d4fd1831a06540ad80829f9f018c0414fcd81aa020a7e5c36d0a711c0638887009f93018c0514fc78202056c0114fc583fe04da7e1c01708d93f062d685b31cd51c0e32786f70e053efe0e4825c9f7b012c0344fbb9f7621dc2a288729f77151c2a588a89f73146c3764f8f802a3e3a7dbc15903513ed65dd81df162d3bb62e48eec9f6700dc1724fb188da173429983fa9f5f12a4268470b81ee3d0c08a46158c2a1c2a2e9c4030ba50b4615c82d08d4f1c3c3534fad87ce0fe41a4495583fe25527d5c0f7022114be2e6852f07f53ea60ef8477005a044a7d3c475061213027d2c22d0cab1954387867c80d3056403480a09f4715c42f44fa1863e10041984087886203aa042c0850016021a7cfc41905ae0d227cec28f013603927c3c2871f0d3e6e133840308463e6621a8f97854a3dce36f86e10d2d06be0ac81b7035d181e2e5841b0ac617b2302c38501b517ae20e85ea800b001c3038604800300140008f729f2b0acc0e0438b87120e2c1fd4f93886603d27c8c29d037d3e3e00d80a29f1b074412e4f8b88320d32070c61d01c13e260e4820a9f0f099c1524f859f0a394c2d38e5a9f0b16cc2d58eb48d93193433f460b8c161b241e64f83853a03d2340c6f70d013e0616080ff007a008a7bcc36b07f51c1600180011ef118a638886288c1f183c3824f7f8c9a1bba7bec497007a0b8a7bdc6d70d453de60638f3907993dde363864d8e2219327bac30f0ca712b47b646138c26194a036c0d500d93dce1e68f3b05a51bc63788f718dee1b227b7c06b014528ee0f18a3a85f30b0c17c4f6d85860bea7b5c11900453d9625885148c833d943204f6986aa185c323461d8c3a19022e9c5c90ba53d9e26e85149ecb1c8436c4f6388c215d27b0c419071d3d7e25982ff85860bfa7aecf4908693d6e07688ca9eb310541ad83488a43142c29046bb8e421aea315c6f70c553d5e29685729eab10541a44f539e760f2279ccf390c513d4620b8f4f84fa3d362e585ea9e971c4434f46bd8c6e1b6a30bc6170d79199638b86648c3b187436c84349e931c5436d4f478dba0aa27a2c1b905693d0e35186d70ca13d0613b8f189e7f139c2924f3d879a3cee34f8f398e221b1a79bc6770e1a18e279ac69f0e221bba799c0d101aa028a798c54704da175238cc6770e1a1c62797c15903553cb625584ce9e57056427f8f298236063226cc44f0b35135e26b844f09b13c9e22d84610a293c9622784510a293c8e30c871c9e4301bc2738f189e3f12bc2cd46fb8c2e1bea781c26f1e053c3e1358f0e9e3b09440d94f1b8202040c12e4f1982b2064278bc32307f53c562e5827f0a0217b2789c4bd0a453bd62e48ef49e23012c02d800b01453c3e2e484110a8e1752330c6910c6f1c5c31b46039df20a820abc6030cc2055a786c11704f6062a33ac6910e2e19d2785c2c5058e0fea399c7350e66008a784c07f023e064a775ceeb0a493c1e29d83909e0b13bc0b74f03882213bc2eb4f0183923bf277fc09308563b9a77ec15904f6097277dc41101b53be638a86909def064408b81c09deb10442ea4ef389260b9228ec64b0a371c3c32a40a98a36116428e40a7814e004c05446998542186e30d86988ce3186c33846e58c061b94226466d8dfa19b2778c2930bed19a639086689ddf0dac1c84eed8a42175c775c6f90e2b1c5c38a4ee98096028a773c289054a3b960728ee38d1e3b8639086408c931b843244edf84f6063276ec2870c7b099415280750d2e037430cc6190c793b6e03a80dd1db302bc4dec6370e2e188a450c8a1137a01dc42c48a180ea01e445042a9884a10d2153c2a904660a9a76bc40504ca036a76ac321068d) (q (ReplayFast.packedGroup 6 0x4d40cd902b1d993b3e1808351192a010c07c8d01029e416474483031d4a0134256805b09a600d401984871b6e312c76781e500be359c82dc02f057202dc390901aa0b3053c1808351192a12247f186f7009a3b341a98ea4a0af01343294eb9809a0c4c02d43519cca0d4475c8ec3028237da75cd05706363ae282bc3510276012c02d80351b6e399409e8df686a334041a88e65029e3b0c6fb85b3029236dc0ef8f7d0c9e1a0411681fd1acd3f2e315864e86a3012c6808fcb1d863f8c744802f06a200d46db84831cca077c089864f0c56406c6b343518096016c18083509fc700dc18c805a9f9739947f18d010b663454744804b006e016c1868ea51f9637da1a8c04b06a23b0c0a78df700b60c4c7528fcb894e39946b38fcb1a013f8e24f8df686a33ae41a88ea500960c447f1805a86a312741a84fe3829236dc7328d011efa19447bd86d286a30d4435390111acd0d4623a86ed06a23f8a82ac43f06c5414e0a48e651b6e16cc23b84c0a0a313041a8c5b31cc90d2e1a583e306a122be45788b5076a229a7f5c39f1fd5413e1ba85350179413615980f4a023011c808504b8aae11b22c3c5ab0b0d343e1cf8d0ea09307240f7416182c211b2823c56b0ad20b9a822c4590a053ea67d48d12a08716ec6c55041895240fe24284d09a170e7c68540cd894e0aec02180f9016e00bc002808b019940f61cf900ca077121c25585b909a140e67b886aaa06b128c1ce9034a06f3c9c2d050358d563dc41e7503389620bfa356c0450d59403e80786d2a063080c1d086f4a05f104c1c750279e760b3a801c415068d3fde23a85b3026d3fd623f82d29b130e846c44ff1806e3fb624482e29fd70e7468c4fcb873e36026b6cd6d1af53f1620c8fb9871e0fc41a44fa9873e0e846d34fa385c60b842498390888f03e40fe86ad028204dc32b844700093cc602682f894af2a8c0658a5685fb013417e4f2b8952134a782c32300d92d365a58b4d07f5001e7f480069e0712142694edb8b8e14b42e24d99891e0b8a6b6cd83028235b2390c62b000d0bf625682fc8e2f101430240cd808e0332388c26f1db51c3e24f8fc48e1b01247f6418182820602383c2711e091bf61608d988def12a480f4449808a1122375c2c11fed1ba602487108dc3172c7d145d98b921762087c0f7021d045607b8114821b03dc086411381ee044a167c2b9059d0b5615c82d4827303e409c413381f204ca177c2bb05dd04d607c81348dbf06d479546d78b923c0a36ac5c91e6117562e485d48baf17242eb46d386123fd234dc5b7200518fe34d863e8c4f1a6c31346b78dc21b7a346c6e10d6d184634686108d0f1b5c343460d8dae1832365c6d70d9518c636b86308d6b1bf435a465f8dfa197a312c6fd0c4919de38686768d131c5c34446098e2e1822359c7170d651b0639086c08cf31c8433c46d18dee1c1a300c70f0c011136375844c8d9f1ba422643dd8daa0f72361c6d307b91b0636783dc8d131b441ee43698d860da2343c6c106d108f6344823c8c131a1c11e40078c12001a300c601000d183630680068c2318440034211858608420fcc2c303f111f62e68fca822311f4088408781a2021a2f5c5cb0bd53e762158f9c9efb050c7d440bd81a602f229cc5cd0a710c9e1628326825703fc095412981fe04a2092c0ff0249049e07f812685c30b0417042e785820b9a272c5cf09c917a62e585e88bcf172c2f345e58b96179217ec2c305f9075608181d486ef0b1c1bb412381fe048a075c0d101d517b62e585ec9deb09cc77a42e385820b8a16fc2c105bd3c561608f7c9b5f107478a4d99867a0b8a6c8c2510496082a6b9c36b075134561849026995b17f42b185fa832b14b42d04137893e03e47dc8136831f063c12181948e130c347b646f5808a03e48068feb1fe119762598f6c8c5f34546b98045195a18bc24f8d910cba05041808709058636ba32ecd15195a0b0c3178d910b6635cc07c849f028207f47f8865d0d1a1b3437a8fa709823664237830d07620de41e68daf87320e841088dae9feb00bc7fa502d809a40ae2588f6c8687123c1a1502983823bf40e14f01852e3c027f7c68d0cb91ab60a086ac9b430c8c1a64cad995a18bc6d0849d1b2235cc0a08d15073e3fba813c02f1f4e3cd47fa45af828216ba7e2c1410b523f147dccfb9098118ce31980ce9feb0ae423a8ff481bf037c07a50258cc20a7a808c2bb2021408e0c281c2a04303e40cd813485a70ae4169501d81f204da356c0f9093e1ab2804c27d04b940162579004a00712348014dad809e0bfa6d5c3a7201136060228fee98cf10641c8462f98ce36ac256862f06020bee161804d05f5319e6d0901d0096319c6d58d81095236b26c0cda10c5e0c046d583031b323604244901f829e134a80ecda10c5e0c046d583031b3200dc6c0814f00b53fce23f83870aa53fb610183a31fda3fca384cfef19591a163908685047918be384804d0c5e1c2280dc0b7202f0e0c01780c68c5f36846b984a71b2234540fe82bb007e18ba388c1fd1fe51c266d5869f0e11161e15c8586894b01142528fee8e13368468a90171ae51a7e16184ad06260bea1cbc593041d0e4e1c983e1072d161e1c1802f079a1b1c36587110dae1a7c38482d3088a161a80cc277031518ce319868d0d99405e6c881fd094e011c15d862f873e) (ReplayFast.packedGroup 6 0x2f0c1838bca97bb0c0c5ee4797891e00dc18b879695b3024c56c4fad8b2608327b1c0d301aa0b0401b8022961303fc01a802295bb3d8c28241358a3a04d23cdc4a90a291dee2578f66815702ac5c78b7f0b662b7439b8257048a1e6c58480ff03162cfc5ae8151005211dc0a1849f0ef613043b786ef0dda01e47a5900b05a22e1c1868b82961302ac5c78b7f0e6e1e6c7d685b301a6035401182c105862e0c5c3847516122c941cf8f3c9f5b00dc01a8b83167e2c240a18e648f370c243cd830106122e0c5c58b9b891e1e5e19d82e281572e2c56e80d501a602ac5cd802305822e0c1618b87128a1cdc2428257048a0c0c7d6818b01a6035418d879700ea1cca7d6c31b173f05342694b9b95ba03fc59f8029048a095c0c584650156251439b84851736141c1948b8b060203fc59f8315061e2e0c5c3848320161a741684b9b96ba03fc59f824504ae062c2328485049a0f9c1298fad0a0e1414267833b173617a42dc856516fe082c5cf81ff1612077c3da4b9b970603fc59f824507ce094c1fa906317360e345bf81f1070207843de4fad96ba03fc59f824504ae062c2328485049a0f9c12985070a0a133c7d682e50ac62e6c2f485bb16fe082c0f88b9f03c207fc3da505d8602134a805cb5d094e1a9c8088b24928b034c06a900a81571cdc4a2813b1716121405584d3061e2e1c7998f6715de0d4c5cb40ab84ae093425484ad172e06ac5c380ab168d251601b8b83004a1cdc2428257048a251426e803503162cfc584850709060e0c19482d50d4a184c7bf8b7e968f0d4c5774945806e2e0c56e8257048a0f9c1fa803503162c241c78383172e095c1268b5d035602ac577819b131a01d4432479983fe251239bc7370f321e6e01b8b828f332b745c987370f32059c01a8b3e8f330f9c1fc82c9069e2b745c9832d048a095c0c88b0905920f9c1fa838f070626e23a9c037006a2d1a055c0d501a202aa39bc24504ae06441fc80d307ce03540688b9315ba1cdc59f81670f320d341a782c10046117c3a98b5d0f3604ec3848111170e192c25380490a3604d40cb80ab01362bba3cdcb5d08be115c3b7813f20ba2e3a3cccb3f02ce034c06a8799065a2e2c5c182c10046115c18b82e28e6f2b745c9824504ae06441fc80d307ce035407f8f8100460d3c5c1832d0f3601d439b50e985120a8a3ccc0d301aa1e643cd80228dc3106c13e86e08c170e7430584a2a1cf01e406e489987820f0c44c50e5858e0b0c1d550e38862164c1d644e38b9e138c1fd50e18ad60e4a86fc36b071d437616082c5068d436e20090b88adf15742b7846ca1b3108c54550d788b6113c2bc50d5880a4322869c42521a31014867d0c9219b1af421a50cb8c4e1b8a0b8c3f107d60eb20b6c171046a05b2864c26f00ea0372863c427122506c624a812a835b06c412581aca18b0dcc05e50c384f23d32860c3e1075919de33b81e8a17f12440934671834219c41ab466f881a175a324c6490341049624881248c93192433750bd8cd2068285dc15502dd19ee2a7867aa1730c7c19950b78bde42d62b285e8a16714ec77a50b184da153c2ea50af839207ca852c563214942b625e8e08a157123c17242a1854242a677c85d6a14f0fc41a650a584fe17bc840c4170bd11c66840832e8cf709b438c85d481cf0a3421480cb0b02039c10386458cf61912851c36f017942860c5909f892204a27a4c4bd0a49174e7a485d2a13b139c2eb509b8bb6063284cc36b0755425e29d81f2a12b0c7c1ab5037895e40da849c4e703211c6638c81eaa12309440c6508f84960632846c4090a8a1752845c3d9066542262a28ef48663421419850879e4a3caa338c6710d7d421635a863aa10712cc17d50818d1a1c7283fc495024941f635a8332a0f7118428146178c2e0d5283cc48b024941de0578e318c4a191a1e8c38307a23dc401786a11c613cf61c1802f1e7a0b4a83ac48b20e700d409342fd86260bf2364d05f03c21b22838c4a7026940262bc857303924022837c66d047941b6027902a9feb0e1c7fa4fa7893e16cc7d3410d83be0432832c49720c941ae29881d4a0d3125c01e82e6a0cf11842288578a0cb00f41724fcb9f96044a0bbc17704b91bf6244831500761bf282fc1e120bd418e24385bd099d418624182d0a0a712b4829505f8902044a82ec31509a5416619084e48d931b241164fcb9f96031a6dbc3011b6d414e18781f8a0a312b4269501d8c02187c03d4f7f805e077c0894ecf808a07f480e4ecd892a04a2761c3df07593a9613d8f189d13122c0934e658062120c71881df0d4a184c0894e3187060b4a6fbc1df1efa1b24118435186a238c26dbc4831f563d0c1694d67892e04a21a8c3511bed340601b831700b5325624b8126800f02dc00380ce888f05f40934351888e3b0c6b383511d4a1a7e026869e86a334047668351192a010c2539011073e1aac7f4900d03fa3992223c44702823992625d011073e182e30586aa888f127c7678ecd06a232540218d011efe36dc01a8e650b6634547448497024e05f4625805f004e359c05b84469eff11dc7bf8f7d1cc93dfe24f864d0dde4142767cecd1a0204ec0a781491d8639946db849f1efa3dfc8294123806a048a766c30106a232540218d011d9e3b0c183849f06123a94744804d006e016c09d81491cca36dc7be864b0a36))) (q (q (ReplayFast.packedGroup 6 0x9440c9412f97b22a4418085c7099a130c2638983040a04bc120823f048a091c13d8bbc840b2a441438bce825f17042bf85a304ce206c40c8815102e0a9434786910cf22d840e281cd039211b453685a1043608141cc812f079e136c7778e671cda1b1c56384790a821b9a5ecca9104ce2ea438f861b1f0e0a945e7ca0f050a29b45e1c1c91fb92ef681489cb09de38ca5dac18f032605640e04ba98a7615ac5d485d4976304140b64bad8b1a16442364ba988122b1a571c4a715c52e96184900e95df0c245774b9b82823e9a086c02d02191a1e15f868686d30afc1b4415781f6055a5cbc26f16d12cee13e8b3a964309cc5904b05809a2c125c9c04920e12e3e20490b0970f00bc7fa4b838b4e3f02095c49102552dfe01e8c9496eb053483a4b7386323fc25b7c40108692da620790e696cb103c151866121cd2d8638a90971de92d7613e857103e52d4e131829e96a3102c8644b0b881e2c2a5a7c21b054d2d360728e3101611c8602f80270e41101e14b81a887bb0c7c20383dc96970f7c1f48b478ad60e425a1c29904112cee2b285e6966b0944120811703192ca613d909103e12c96133908c9643104406e4b1d881e01dc05786210c463b84359908b01c92c5628085ea961701dc06e4b099fae2fe2395c03502921caa095c039031204aa582c31121ed2c060fe8c6a95f300c424182d295df05047fb4ae3a0223ffc76747cf81a603543e74a9989ba3d924edc48d1f65225e21985fa826f07f409b478d8ac617a23b9cbd906062f1a003caef000e1dcc180878d01563f34571834515311e360298773800e0fbc1fa878d0156402c02683ab0ee62e1c59289db073e225a4edcbc30f2e2e2a3b9c78d0156001c4ed804d0ee529562418a548f1b001c577878d17152bbe004803301552b8e06a8189010129560188a5495332cfc5c1803115312b6e01884831f551dce5c38b9700962d1a3b8c0d301aa1dc43b98022953b00647e14a998ea6001c06a808301020ca40b28189167e120c52ac2d11e863eaa4edc4a91ecd251618a8b9a90e3140c03f85049003120c7bf47cf81fe00e401147cd9eba175a399c0390e651e5601e872a8ea70fe40034737830a0d04042460f8c1e3fca399c4910312049a1fcc7950e6604ec3a9894506320c4c1f783f5075604ec1268253041221c440081fd027a0fe41cf80530f990fe61fc83ef07ce0fd45c3873716991f3606980d50f9a1f3c011480187ea0f9c1c780d301aa2c145b4880116c9251609d87330ea6121402d804b009a25145758b6916ba1bdc1a98b74928b21c41f783f50756094c12682090276095c0fe813d128a06a45c38aef073e276c43f4945890a1cdc37b8b4b15d20d4c5a9487182762c8409e8b250e6e2c723a9c75316162ca406983ef07ce0fd406a831906260e3c5d283ab175220061c1839f1006200402980228ea72ca41f783f500b601341d58ba9073e1d4c3cb8bac8ea72c2c1f383f5071e2e941c1830315391cce09d80370ea62ca45858ba516c201141c180570e663c0c26b8ba90956168c181860b17791d4e1fa83e7006e0e3c019824504a600d40f7813b07f20fbc126820910e22c745808b3b0ea60e0c0fe80570e6629541818b4c90e30fd41f3838f01a203dc09e8b21160a2d9456d81df0706286443988f3019201c482d479582761e545d88b8f0e6e2d3c09e8b6e8f2b1e545ae814116fd1e5609d87370f2a050c09f8b608f2b2d0c0a08b3a8f1b0d047e64737806a1caa399c48520a11cae0bf90be826b16ac3054007826a2fec003831b17dd04d60038bef06222f8424e8135179e2ed42d98b151a2a05045b9413597de0c5c003c135000e012c57c40cd890207947e54007966a001c0668bcf17de43ec57180271629001e09a804d17c20aec5b980f9019a2f3c01f8bef21f62b8c02f8bb5162a0e7c0fe8006819b1cac09a83ef07ea012c0268af916e62f8459a83ab094e0e7c80888970d52033458a472b826a01341818be0826b43d45fd8733179e0c243958733179e0f9c1fc8135069e2b8c12b824507ea00d41c78b1503260e0c54c807913691cae7998733179e04d457190f517f6095c069824501aa1cdc1828be1058640ac0118b0903261caa39bc733179e04d439b805b027605245da8b511cca2c52399c13515c643d45fd825701a6091406a82c11f02064c01b80231e661cac8158be1060e1ccc03a87948e572be45b98257049a301c0d9819b0e5601d43c6449b909a01e44384135806643d45fd8bef17262f848158c0709360b0c87d8bcf08ea034c06a89450102008c0fc816516e603fc57c8b510086066c018813f02692e4e87a8bfb17de43ec5e7847501aa2e4c87e9101065200cc040816502fa2d4401890610d4a184c7d5813b21ed440606a90ff8066020a87ecbef060a2f3c87dc033067a3f3287cc257048a035404180850072063287acbef07f20f9c87a90f71fc60d3c1af50f78066016a87ac257048a03540a6814f015606340198080826b04d47d550f381aa03447744b0981a6035458450f1882209cc2eb50ef8822175a150c411054143b606880f48e431c8406350eb894e3602805c0ab04ae0fbc12683f500962bbc0268b2503522e1c1d5839f13b52f7604a88e893b72d74592824d04a603445bf820903fa23fe47f809113b52f2e1d68f3097872f0c1848bdc9787) (ReplayFast.packedGroup 6 0x283c53691811a52376c1008e0116f62df413d917b02e609740e681ed0b4212ac2e34aeb95da2bac12e5183a2ee260a8c0c12d14d93f0e076917e92e309cc7e18f2312e145fe8bb81c0a2fb1864590517b9bb635e40fa81430b7237d28bcc4b71e7d45de0dd9175a2c22a428b9c033031545c6011807d0a0545be18084c0a2c30a740a25155a272136a885cf0d04a207ba84ec09501612d760e4913716b9424620c8eee969b024c2158b4c977b099c2ea4bb184ca442a5aec1c91e020a5c2e784da955b15ac88143fd8ad607d2102c27b040a07ba0a2cb5d22c2051413e856507fa42bc53643fd8aca272c1fe869104c642421fec07504fa18dc3328aad176105165ae83fd22c205148aa909d177a29b284ec5651b5e2ae4132909d16150ff65ae814507fa072456a8ff78aca3b7613e81f287fb3fdc5ae91610aca09f4507916f1396055403a8265054a3b7434883fd0cca17b4273816ea2df09942b28daf22c62ae28b6c2a522da098c4e3516d854e0a9410e8263134d45a67bf809320ed45761f883aaa2a7029c6394b5d828a45548ae81c922a60a5c56a827d16ba17f45de89cb158e099403a8b5121da18ec12e866702a605bc27384f10bd62ae28a9d15d039245845ae916922a545ae3219110a2d345842fe827d162a283c55c916784ca0a1c8b1d107161540068008b0a9dcf10a4773515da2c645728b2d0011efd45760a2915d0bfa2b543708a6d13962b1c1428265053e19845a8411d823a07d28b1ca6d043a2b4a8b0c14515a9457e0378192955b107420d8aac976317b40fa84e7176145760a2827b15aa29b456985fd162a08741328c079572301c153515b80ee3b628acc089015d455e1258192a2ab172c56a5153941e272c563840b1db92ab61328aad16162d444dd515184ca2c2a8a7c40b01b945361448f7e91bb205446e514b84ce3bfa0a2c815028a272a8a4c2f3075d451e34791459dc23dfa8a1c3e107e20d3a8a0c29b010d44fe0e590a2a25704140fa509d850a441a7d3c10320c125c63378970828b05142e881d7025e2a9c2fd815904f6099c208909d14da0a141528691225606d44c184bf1f4d42768768f0106c62fe27d3c267169e086c34886951f4e1c5484e513d865a38f289dc06f225f175c7918b20a2571c5431b84111642175c03784e71d492ef68768f00828b051487d8f870d2218dc5de8145941e3e1c34887150c6e09ec133912b08222d8459085d704a201bc273912f028944e62e7815d04b944de13d81210ad207c2895c28704f6072489541459f0e1a5432f86910e2a051477a8105226b14ec0fa51338096016a0a2ca6d1306086c0968144a26313bc0aa816aa257099c89582a4a25f045c0c9512d824215a40fa512b96c21a42894c4e70bb1449e33c898ea24b19e44d35123819610a4890c29f1dc6038a88fc11702a144760378f8aa2370a3c07251018392440288cc0d303963bf288bc41104e6443c06d50b1813e42c288ac11f03e9444e6f88d5d03fa3972279c093085613ca888c091051e3992887cf231de94436333863aa2172c2c52e50f58c6e09ec87a51098ae607ca807c9010856240480780e4a20f198415251058d220a9a881c1f516fe0e4a880c27b16c143f67708f9ca1f720544c750f5a1ea09445b050f59d8a0642873c1c916c13bde77b81f482c30944121825702c142fe05181b2a16302740115097899a171a5c3c1cd0a71183e3078b86a1230a14152508b8bae41d6373871ea0e33be45a750618396008a82dc27b1dfa3c6c0e6846ca0b3106416b8be1071919267ce828f0c9113ce33c828d09e618d2828c6b5217113ce77080e4881b09c420684f30bae1c7430c8b6882c33c6c0b0825ca0530a240498b4ca01f024c4804e8980723a227fbc2871fed3ffe33082a69fef0a144ee4ff5953a11b400f80a49fe7073412e4aad96162ab27f8c20503ed232e49f8f9d11953f5e12e8f1b02ba11b27e5c095012623aa7e1cb0b12e13f060258fd49f6714cc2364fab863a013417f4fa78c4a197c059814700de04140c94f8186c238aa7bfc093085603927b2c56b0a813d0e0ae90589dd73bd429d83929d8b01bc5904e6588520392718c28901c932561518c078d2218dc585460581263b9a097ca470c0a04ba373c61b054918165488ad517520ff41f383e504ce1b9c15286910c6e1c542ea866f157210643028ac697b3057427246e7850e0a145078f0114d904be56a8a91025e17e45698bd90dce1a4460346e789ce2a4413386e6888f00e42234c0784ce0a9c152821d051229b44978bfb83922d0a5f7c0cb0852038a5ecca9115a6099c5fd853b0a8a2b1c5f784b7180e2f625f7c39305ae2fbc2768ab897f72a441338411102a3bd44e5871d0e3e09ec5fd4c0789da3bac3374bfb8c32186c06e82a71f0e01bc1138a0f130606d478c4bef9cce16cc7624be187e20d1a337c4ed0cdd2f662a08ab8979f0e5c5664bbd939619e620890c88a830b5c1c9412f95aa2a442fd812f0a8219e45d4c9cb102b1b5c2088f23219119e654884e704ce171c2e08485099a260c3a9867914da2d3c34886e78e2a43ba33cc27b1036205c0e48bad16c2173c3488f011f0e283a2a0c2671036205c2b5856917522b1c38e871f0c32186c7c382a5141e0a0c1448285125e29b406881c909b6173c7808b511395136e5d6820a840b)) (q (ReplayFast.packedGroup 6 0x25fc06387d11c2125fe4a6896312b6085470847d18fa228741108a4e8fa3085c10d8a26825f04bc0f5c293036e0ad2097c0ed025d067679b81ea825f04bc4c1815315aa29b4507914f025a24bc2e480912366067413681c720dd04be097853b018e46b44bf819309ce2bac4a6898104da10442ec87d10e252bae2738753018e29b45758a0f025a46bc04891b3042e2d8c636825d0142006c83551b3818e291a575ca6d018e0054835825d2366012c57551b393a6085c5e051b18ace11b24bfc06f0a7625fc56a4aeb94da031c00a906b15d546b606391ac95d704b48d7809115d546be47a82171bb504be29d80c704960aac8ba84e715aa46b40c5806f082209cc0978b20a35b00d476651758322063401c8ecc8aab007400780828aa30b1c160838c888b1554222855082d7098c0b540c7818e45d20a2d17d125d031e0a28bc3018d46ae00f8011010146960e4919c818f031c07691a4a35309f42b891a7883617b28d2c92f14da44ec8be51a386c2311a8d0c2dd1ec1467e20c834f07e20e528ced18b006a07ba8cdc66116a54666142829ea32f122c24381f491bb45f449644f391ba13cc4e5519586d6464e16b8f60a32317ec708518f891a14128c6ce0b1af6059c614518b83de27a4093518980963f228c3cee114da45844975185892214122c4c5cf0b11460e2778b94a3030dac20c82d7071945f6049907722c145c67709161851a3dfa7f9c5cd1fe5449e01c81f4a1f724dc88789809ef310647bc4c7384c60a923fbc2991f591fd63fa87f700452a0e7e580a7056631ca4f4c1ef092a07ca145c1550c9105164f4827d028a283c8b8826f00ea055454181f3038a0724145868507ae432431d86672176139c27885ed083a2ae20b7d10d02dd4146828863a950709bc331912b02d127fe03a815502d100ee01d8fe093d3031c8b090fb141905164ff9127230205144f485711506102c8be5181818e05144d8517f9df23bd28bec0950e2145ee259859a93ff03b44ff428b851629b24ffc9ff224d19262898648a2ef139c2f549ffa2e227fc2b8892f01222b1c205871093ff45c42b889ff00ea2d4431d86251f9602ba8b8c0c71395449e063853b224e45860638ad50e0f272c0aa80750cf218ec3338706a21f443c33c4dc582863712893ca0d131e449c208827309de04be31f812e91bb23744964aed80ea2bb28a7c28f125d451603a89c8a27701d44e5512f87be0e3a885c3f307ca0e3a859ca0d131e449c856c0750c76199c0b6508f82b206d40c65041812a02ba7e1c9bd0165300e132914e966b149c3074b1d820a07ba4bbcb4301e925a602581a8818f031c8ba491ba16206a2106c25103da0632063c0c7041a09ec0dd891b056a045c4b485db03e925a608b827b166a07ba48dc11704f609240f74901a11e0ad2465c45d08c61452106c983018e08340db82930b9624044658f009203031c10681b704f60a4c15a85f102b23cbc480891b215a2b4a495c27b023e45ca48dc27b1f5e4104090818c92032b4c10f8a6c9197056487981a8841b03b410647d19dc2232a106cfc30566260c7e189690556031c13d8b150b961f44106892b1202246c03b84bd0392300c4bb84d10956082a106c0c704f62c544b48fc30556283c1478091102e29b440d8ab9039201dc58e80af09ce18842f390c31dc20f9c8889139159a15bc2cb820c8fa3442c08181c90fa242ca601cc49180605d24b4cfc30566260c7e18a0f018e206c40b81fb216625a2885c27b0aca2cec0bf81f0a16709ec2b28b3b09fa13dc0bf81f1039a171c23684ab0b813f0e7e1827b21660ab40cc8a6ca1670ad41488a6c9f87260c8598a0f1f862b4a859c0c704f615942f882b5049207ca06cc07701b131761398b0a970f09cc77d40c7a2c2031c548455b86e2162c2ad8b86818f031c1488a6d18ba0ab47088dcb211307f469b4c5d8556031e8b080c715212fee04980b0818f031c0768ad5036e06644978a6d051a451462e4a8d80de45f24eec273082244ba4bfd10f164104be38f85d8818f45844bf80c7149e2fec07a40c7818e04bc08b8ad504f642240f7412fa2c225fc4b189e9025a031c6e5916112c604b46e0821f151a34741008dc9025e012c04a8b00825f075c2db9115025e016a4bbc27b12ed25fe13d80c7056a277408b897f02a14226208827304a22cd478684e7227525fe4bf811704f6014402c81ef03ea040c12881cb166a16f42438f0d099e117422c917093bb06644ee4c6b9f96454a62ec41104e609ec31a8713164242cc2eb806f03e6139c128819080d301a47ec819093bb031c0768c6b13ba029c7e58b0198e62c0462e4c6b818e03b479c8c6a9f8704b410f8dc098d7260c8c08c6b012224ba79cc0ed014d25fe08b827b0066442a4bbc121090e07c2063c0c70333072410440c78332031c79c8a6d12d2283a4b8c4ab0b3525a68c08ddb043e2b4a49fc04b00b6002c050419995aa45dc7e180c712b624fc145827b1e72232c4bf897104e6172432186470e2a2d8437d8ef52112071429d89770c12150426b8969097637d40cc85229e730acc8bf4cc786ee0fea063d17f0566031c8c14aed9db22c82063caed0732031c5074c27870a1c82063ca6d230234a46ed82011c022dec5be85a304f6075c663917b016e05f40b98c2704ba009c0f68dff070a031c79c83ca95db) (ReplayFast.packedGroup 6 0x9bc0a28c2d054905161428a6c8213051407a81450212253403a826f0d6a2b7455c46b5883a17f440d88171686083c12085b70bda13d427d8bac83b7051454841099306051408481db14f61ad4142826f018e297451a910716d1297635a828504de08545b28ab88d6b01d45d88a5d0c7613c435a8f4494f701d41378a7b15bb2b745b441db8212076c03a814514da2a44142916d185b1a5431280b296a70c041b141db828a253408481db00ea031c5368a47152208541428b5318661a441b18637212e2d442b18ac691eb007400780808a9310742a441db828a253420e8109018e29b45238a91042a0a145a986910c6e2d44563856307260d142f241098212021403a91a2826723d40a8412b9522088c569410b8ac61702084c14501ea076c14b8075028a065c4a680c71522291c0858ad304460422085c81b102e30b2084c0d1083a0ca40fd85cb186a376c5a18d43048209440e880450bd617a409984fb02560d1432b90091b2a391c7a583790216042416a4c2d9686083c120853f8b2214fa0a2c983028a076a609c95b148d05160638145148d256e536821915a5051607680c700ea256c0a28a6c92b706e44ad8c291826077c0f18c1b185a01540d8495b92b6101c02a8fe09f97167425a4f5b8a5a166a7a2ca5d18ff103c85c4ba989ce430a56ec40f09e24142527c2931e89076e0ed89ca948b3b64585454989f615842f2453f883a17ac2f484f509f6412a0edc0c7148e076c507444d8a7e152422649ff895a11b20edc9ff1f96453c0ed49ff93fe272a50ec5630bc9076e0aa807503b6188c05741db80ea18dc0ed83d72191029600480a493ff031c52380ed13fd283614c808693ff283c03a826902aa274c50690c907ae076c4ff4a0d93a618dc4ffc691054a2a424e9c2871521263e85d910d16d1260629690d70b35076e13786370cca182406b816983b605a24bfc53b1ddd258e0d5895b84a23f724a6cba915a919de1398676925b073c7ee48f5806a06c2383c0bf0186184237cc48d15b904be4c180ed025d19167928128825f04bc56a4639891604a223ec1d10ab211f22bec07f00fa008c290c1cf214504be0978ba8850301bc0d1c093015d04be0d1828105660ac4097829111ba1be42be85211e5d15f646e862302b2139c78c806f22b206a2140c1a3018e0a04522892d04d615f40db89c9228a041c04980af0c42188c77086651efe08e40b4457d818e29140978291056a09dc4e49145020e0f6e617857d1b150a060d18281036e2ea2140c12f05220ad413b8ba8847b0a0452341a381da08f456a419f834608e40cf423d847a0acc1ed8a0f125e02440538c7e87b704bc8d98a0f11ea18e211ec0ed025e0a44063894d0e0e291450689c9125a09ac322815501220a3c331866704123b840e280e507b608f2383c707131e13bc4bf494d95aa04bc1488277056a46cc50785f511ea31aa49bc19102a6182247ad14f125e09cc04889371df613cc0f18ef50e263b8488888f501c924de04886350c7e3b8438f911101ca2e3c47acacd08422b1c2c98ff88fa3139c1a54645820e27fa31cd1b305030894569412f818e04bc140894d1302256c31c8963042a23d4140863912b6258c063894d042a464231cc281130204bc13b89370cf218d4770895b22c23d6a140cad5025e031c31c82810fa2097c4e98a1d149e19140bd82a70d2218dc38a8efb1dea07942fd8d9493a704bc31c80c70fa219148d988f58bf623d24d3c3630c5d23d6063828102f6097c6ca89d31df6079477a871f0c36466454846458c8a18e609780c704ee0abc31c812f04ee097c47a90b3134e449408380750c6a18ec770866702d208e4076900ea16704bc13b82b1055e23d410b8e1091eb031c4ce86790c6a3b840638a1d01da458447a429f853e3be478750ad9df63654535c1e51de918e65228a6b042e18e2838c8dd0c864582097c12f130513ce135840b018a036a097c4f30bf604ba33dc411018a19ea790c6912331237613984110c6e1c5446e44f389e62b5231cca45139245140838c290afa35ea279ca6d025e0acc31c80ed09e6461c5414e6f9572359e62e8f230cdd2fbe1468bee950709cc20886350e2623765908f210bad18e631c81c10c8b031c3e891908c7303b40978a830c7229b2097c98315aa031c32287d1025e031c5238e6d0a9e274c62e88dc93a718dc34882a7152123765638ab91cba15041b146458c8a0a4c15a81b713a6451407688dd14d52a3e25585a093a7191414982b5036e03b427980c7143a269c89284ef020e42b24bfc0c712fe274a4d8c03d1acd25fe4c78107216519163228a6c8cef18dc38a8efb03c63bd2322c6390ced081e0658429040e19140714677941e04b46ed4639842e46ca097c53b025e43ec097853b0c72269c8878a6a8c73031c097907f0a7625fc3e88639148a272454781c7020e09a4142829f0cea07a231cc0c70fa214ec33b826d038e18e44d890711de925fe29d8677042e39bc4bf89c89cdf03b4279497f820e365231cc1070c7219e233bc0c7148a443c4ce46398cee18e2097c53b018e04bc07a897f1cde25344b1898112b609b410a828515d539be06387d1053605640688bc104ba14c4835800d1a863b346ca8ddb14da080c09f8e6f1cc616e4837c4870ae925fe09781c112fd3cde1338aeba2fe0a7a4bfc12f018e)))) (q (q (ReplayFast.packedGroup 6 0xef452b5129892241ca892c1cb0179443614482a4a21307d40f9827b024d3f5e13d8fd69cab44f472a50fb8c6e2e5a481c48f05bd23f647e8903119a087446150ef809a00d402d50bb8c82038a772c2891dc942ce01a9132a147124c2b94b298242121c59450619e36418412e50939df20a9a44cc899114e0f1c44a508f88b6113c2b9507f92620f0c491507584ce41d45de4603964a099c301504b886a243e32080e49207089c10d890291fb2314487821f11f9403e2508d80a00307cc29689e922112ea62ac91b08cc32e5c3308c72943b106c50e498f80f213c44c7475387ce2ea43a9415384e618dc38a8b2121de01bc0a9419d8a96067254ec373047912e625c8a9d08d93f860198fce814b002c0524fb3801600240514e6f803600540504cd39e163ecc1fd4c07827a18ba54eca9d003e02825acc1d504b9298e27e85610bcd16262c481508cbf07840ef8cd287b701d41449168847b14d40ea4207851a081a0a3c41b071904be246857a824b15ac0f9409d818e39bc5238983028e24bc04e8a9104c20a241108118813b051c49780c7148e09ac097809d15062ae458580770c7618940d1409d825e09e47378983018e291c4e58125020e365404e823c825f39bc0974147818e291c737898301da2a44110826107b6051c5418c06828f031c5238a910442098456a82a716ca04243488695158e2ae431b87150cbe15f477a853b0a822a9c25f814687b7031c5238e6f1306272c083913b01da070c1ed453f80ee3f0c585409d9cde02740638107025e09e43c681250a7e365410b8a63018a32d229fc09d020e031c13c812500ea14fa092d07f024a179a29fc2790522172c5ac8c1f1e3602148d582790a7e083a7d8c1c703393bee13c878c9cdf04ec04e4d678b160dc41d44c9589663ec25e7c28d14d909a60aa82690c11176613685d8962b12440a84add84ca3bfa541c27f162929ae8008f7e948b09fc2ab85e892b73b8c8cc491b84fe097233ac4e70a7619ce63383f103b115f65358efa83b310641a781d9069914c62488502833b09ac0ce84f28973007400b80a083cf12e429141d985ae0d8a0a9c4e7031d04ae2988574821309cc6b3409d8212031c0a98983148e09ac0ec8a910afa09fc339812b013a29b40a281c712362c2c55c850103ce19d48cc409d83b2031c523810902a6260c339812b0afa2a4413588171036027449786df851204668a382a2813b06d40ac8407052e09fc2e580d104ba073c8588119031617f404e46738afa2a440638a4712b618d4770867314da051410a891a8ce72a440da88171036056420386df011224bc144867292b709fc0638a4704d613cc5858ac71fc22ae248dc0c7148e09ac81246df81a209fc2e58159053609740da8407192a073c0c58119216115f62be80f48ce703942148bce8afb031c5238ad5152215f45368215038e19ec563829b036a09ac40b881b02b219cc12091990d2218dc38a8b2116163bd4877806f157214ec273919f21460b7448d4673818e291c548821515aa06d4135919911ba1a422bec1b5018e291c2be812b0bf238422bec817103615f41208fdc8afb06d40ac870d15ba062c78c811b148907660a981091306031c523826b01da07642be8ab91616461c31a41e98a6e0dcc0ea41e784d6423c08281e703d2031429d91a7158d15f60da829304ee15f40ec8a6d129a031c523895b038e09ac2808daf211e14ec08281e9230e19ca0ecc57d04ee06d40638a4704d60564203808903b206d40ac84070a0246240c8457d84ee06d456a80ed125e2a0c2be917114d915f613b8a4f15aa17d40da8159080e09dc0638a4716ca2b1c135804b1cde06d4386881710361b7c2be8f19148b1374522500984fe14048ba8dae9fc314043034f4583a2082a386c1b5052e3cba1bac3750a7106562e281950b8d162602c84ce816b0d8c715409d80660a6c0da8f2f11960564203809f013a1c3401180b50b111c3614d81b502b2101c0e7870d1e5d3256068829b0b963c6c0ac825d036a101c0e78f2f00661c3646590b08b130a6c068858904ba14545be84af0962303c5f5870d16712b760da8159080e027c04e829b1e5e03440198fcf0dbe232c56e845f08ca145256ec023039e4552522cbad041d0a7e1b6839082a7260c14f80f5141e0a7c4978091018e291c135815303b32ae403b8a4482a7042414f81d904fe283c8a7850103762b74323866d0c4a24bc04885130342054c0c8806f015d31ae13282a495bb283c8a78f7f125d076614f8f83053e04245488ad5141e24bc8a791650376031c52385c904ee283c8a7892f1efe190c0ec8c6a93a7054c84941d98e2a09ac2088efb03b2078c894429f95ba03b42fe8a0f02120a7c13f8b1515ba03b406389d3148e2a440958ab904d6325261ac26522c50a7e56e80ed141e031c4e98a4715a62a440958ad504ca0a7a5d8c5631b5d25fe4bf8ef496d318dc2794b6589e63c8c5c74add81da04240638add141e291c54889d316d22d9455c4b6984ca09fc2808607158e0a9433084f296cb459c5484add81da2b545078a911f0e1a54312909c8d3319dc34c4a7b84d60a9249bc0ff02a10766136863716423bec03781d9126d297633b86908f1b106c3c64a358a26283a4a6c5f105690676062819c8d6b088c15141098212272a0edc4311ff1042608481db00ea) (q (ReplayFast.packedGroup 6 0x3fee0a6814917223fec0a491c8a39b2eac0248b62a3972db40248bdaa3932d7c28d8b810d5a2c9a7fdc149029a04ec3768b9116be2e0424f8b9b0b662e147fd8b950f2e2e328e3c5cf0b9a03fc160849708d9470e24e849f16d5470623a847317a14666832835b20d142de28e8adaa113124c8df505f89da1f3282ec49f0981414e0f1860e83430a1c15282350341410e0488e36a04f0a242138f988517026c1454e6784e213bc3e64e37884e100c8254c69884e1f32613c27711b90f3626b83cd0956134a38bc27d082e42da385c6910c6e1c5438b8ef48e0308748cc444b89061c2a014c4450b7216ec2d183011cce04ec014844b029a37c46f18dff1af211fc1c08c690062417c17e864f0ca20e647b88f7b07960b54219832906c9112e2dd8e670052112c0a78e188897399c380814d08951c062dd85b906063aac6138ebe8897168c2dd84451cce00a4181813b0702112c8e18d570cfb0784224444b860212ac17d40298b7600a46f885bb0b7200a475f870106023574733813b088a168c317906506f211240f18cfa889307f4116867d0896146c2244701888a16ec01483011aba07f4733813b021e168c0f084811c6e0b941bc822d089719fc33e87010a36112a7bac253049a082271bc0250d9100a637e8e670b76053c6178e67029e16ec6e58e67029a053c2dd8e370052362a71bce67029e16ec2dc844502763dd471b85a321121b227bace67029a053c8214d0983be07846844ecf83c23a9e1c2894a9ccf043c255905c9cb30c841a647758eee1de410a87749a3704f46e54b9399260d4c75d414b8296154a582c17d16fd154e0be8e88888b16ec08784ab1c223974115c31b203d043e2dd8489079a39640878e510606391a087ce59160a154c68d83cd04561324244848b08de16e42dd85a3238607040e1819702ca043c181803115b61114755410f9cea3a340f0810f0c96146c5c98de2996b3a041818e9a960b0f3424484850b7632d45824553879a122424285bb1cb2154c582ce8b06063a9a2a9ce591a360f34244848b08de16e42dd85a32386386418180311ca23aac82f8445888a0e0432884ed1609112e2a9844b1d9d396625584c705f51116018838103c2111482f4df98c5e39646cfc1e519b9346e2dd83cd196a122424591c3204e31a4181813d1c8d32d62639056822b00c408a4c27809a3dd2480c16503850f362dd85b9098e122c264822b03ea29d4519896d044239b41e68d94916f441c76b48b18c6e215e36d82a88e0735340fe8de2845708ac2dd84c701e62402115cc270b7616e4263848b090a1c0c1158857238222c407988b691630f041dd88a911620ff42c98877042e2212613c0f3184d31a66f583031bc5309e2dd84c70916121411585b90e06215c04e890123820f041dd8acb15a20ff42c98a4b042e29c2480c3631cb9215e8e08aaa8d430fc41f1838c8c2710b484c42cf87d2110215cd1ab21ed08ae2dd848b090a1c0c6dc8df90b7616e423784c70916121424484c90e0613bc42b89011b3e0ae40db832903ea184c6138d791b7a0e0411582cf05aa470c0128eb884570a742d186a10d0208ac0f18cb48457217c096822a984f00c409e91c71bfe307e3288381160b3dec16a46139b2a39b4018838105aa1a943098c26879b079467242b98b7637e42dc846f09161224264870309de03cc194809d079a0f046cf8e6705720c0c8139053160a3ae401282d50d4a184c60f8d951cda309e67281e50229307e8e38d1b18d235e460f8dbd196a011407c81e3016e309a8e3c115027a07846ff5027a38637ac09e8e50879b16ec26385b908de12246fc83290b46471c6cf83cd07020e0c68443cda04e0f326cfc7030912122c2dd8d9f1c8e04f46f151c7813a0ed41c98aa090af13bc07989b709de215c1e083931385215e04e8856a34710641c64df98912122c263846f0b7216ec6fc84ef09da03cc1b28e678c5e3a0475f8e6700620e04385c70b05a9399e3178ebf03c239726fcc5bb091612143818db99cce36e409e8df88e0703cc381490184ee2402381c5bb0b72131c24484c90e060e4c8d14703813a2112222c7030889471620a8ffd0881470e6d483031b3d470613c85e6a37f104c7774ff184f6045c7f847d18db618dc38a8b2121e201bc3e850a984ce13bc8548c72a37b15948c34efb8be23bea35ac2610d6946ee04d8648a373186c15340d9881e0362531c27f14c50dd60e9837484af095c00384e7048a06423e6c4030f9940961329024a36f0a1c14289e2958709c42ea4aa584de037254fcac3154a0ed454f4ac387760f0456151b5a36a1fac1da87e8a36b0eec1e08802a04b409406e51b3884e108c49451b189260b9a8d7c4271071446e048911aa35b1b6c21a51ab8026002404050bba17610d2486c90d076a242a8d3c16309c9468e4b683c112f946461f883e30721461e13e85ec9ee73dcc153516381fe458a8bfcf150725449e8938fcea2eb10143885171a0ca05f41a5516d84ca03728b1c101031914262488508a2b3139c003512586e644928aac48905c93b8e7718c72924f29fc03b8892923f249c1de83c3123d249e49083b5124d083613d820ca29f453c1de83c31589453e56783b51591451613e856f0bd944f620e8346998f072c12a81cd198d44ee13290e8904f209c5cb882c81c3109c0704a578776) (ReplayFast.packedGroup 6 0x14ec1ca4ae186f2100c47f91b50db610d421090e495830b1416090dd0692139c558c06f13b92a8e1c08383222d27fe1608bd517ae10dc78548ff8e2a18dc1608ef5170e14ec1c283930fd1239618d84d690c3113c22c85068e1f0dac89790988b5315c4857453184e213bc20185d68a1306dc613402b88f600aa23ace230286381a12dc31909121bda109c03105a5066e25986ea807f00fc0cd821306f211d2109c19b175e00fc8e3821304b62fb44ff84ab0a11096e0cd8baf007e471c109825b17e612c4257850997b6472c09a8bf684b7066c5c6819b179600fc3ca851f17e1066e5e5803f1362125c2e685cb0a1223fc0cd85a30ae614c42d4825b11c914c62e5803f092e14242e6819b0b4615cc8e3831505ae2184387853090c300fc18a819b0b4623fc2d48860908b031c422497d8b1e0ea20cdc8ff179600fc4d8821307da0f941f98317033641945a390990b522a8c5f5839f167123fe5e5803f1362142410991990ad623fc18b8f148a632edc5d985310b4d23fe1ad843f04b62aa4472cbc110c316cc60245a98b9617d22a9c31720c914c625791848a132f2c01f89b1048e09540f94475a0d245ec5c642a184e60a821fbcb5f02822e021d9c30d1e61096e1d984d683372f2c01f830d21dd06061d5859c807f00fc12d818103360fdc5ef419b9796122c4ff831b1e56066c5f2418184b60fdc23a803f04262dac5d58181165d066e01a850b04262f2c12c83ed049e44cc5b58af50366066c43080eb0126239223ac03f07ee2f8c7fd8b8887ef2f2c168c31121dd096e47f8531175e00fc5ed89ff17da096c5fa85ad05a22f2423a821315622e340be8ae116da3cd4015425b807e2f6c4ff8bed05862f242e783f70b9a096c1f683e501fe125464a846d162212645fb8b6d175e05042d48d1485a323fc1688ae10a122fc42a9897d17e92ac60a08b6c8a13173c2e585088aa72f2419685530a762f241f285cb07e60e341c08ab08aa72f24196853b07ca0fcc1c6838109de26e2168c8ff010900fe01f82d10aa62fb45b68141175d25f624a8bcb20e5154e01f88ff09162bc42458553007e0ba41098bcb0b9e173407f8bf112fa11b42558bf723962b045708e8902fa2e32560c47b00561a7435384a292fb00fc5f88553091623fc5e58ac1088e2b8419687fe8aa700fc5e442d1807e2f244be8553007e23fc5e583e50b960fcc5718495072a2fd41c382d095c725f401f88ff17962b042238ae1065a25d2560c03f171925f601f88ff0a63173c2e5853117e10b464bd84ed12dd00ae01582d08e1f173c2e585308aa72c4401fc213158200fc24e897d0aa6168c57184751a2a2c343878b190b6e2c6a387c70f160d2b8e5608213174e2cb45718b6692fb00fc24e8ac1042647044be8bd109821bb43539011165925f64be838107062c5a4bec3f307ca0e345608bcb12f900fe560803f17960f941f98bcd15ee0e345ff838117662ffc1238255162607cc0f1894a95ef00fc1098af70aa712542a94ac1807e084c56084950aa62bdc5cc8b33161a05045834b99842600fc56084950aa62bdc5d3814116cd2cce109803f158212542a98af70da61a743538b33173216dc5e04b9985d22efc8e684a29667084c5e5803f006a2b0424a85531d9a075c57b85a30706049c1fb83e50e0a2e942198b3317423fec0be834f06c12cce0a085b716f92bde2d18bcd16260e0c599839f1896110c79e4705873a1c1409a4ac1807e084c5608bcd17fe2ccc5d985b108fe0e7c79e8b1295832b045dd814116ed2b065608af7042612741f982e907da0eac2d685cd049e095410485a1095e2e640a08bb923922e025cccb670702312a57bcb2302822caa560d1c104262b041c08b9917a52b0601f83ed05d20fcc1d485ad07ca0e342e18af7158205041ce8b7880030e74000860a95ef0fb417483f307522efc5d3839d15ed2e665b38ba70e1f01243874b71856617ea57bc3811581154e2e685cb221615ca01fcbcb006a0c6c02d803f1796084c26b83cd0b460d7c1b18553086640d45d04af18b9e172c281455397960fdc1f28ffb0aa60d3a47fcbcb07ee0f941a48733068d0ece1f283f3168d084e8e8830104260ecc8e9917b1e290ece5c68213a3a2084c1d98bdf17322e221d9d1d523a22cbc5b5804b15ea2f2c1f6824f04aa0ecc075814103fa082428bc83d0126230a109c30704250ece8e88be684274754025803f23a22bc45cc8b711666084c0cb8bb3094e07f409c86591fd240f4589421396662dc457b824f07da03ac2e7825507e62ff428b84af042630041d98bb3074607fc47f887e97fb2bdc1a98bfc97334754025830117960964127848b0dee06cc1b180f303812bc68ea804b23ae2e442548b9906a62bc28ebd1d50032173c2e680ff238e11b42458303179947565e580350602016a8e9cbc906062f6a8e8c301179643ba8bdcbcb07ee0f943ca8b05069927fe07f848b13fd414e2939052a0bb17348bd4bd18b5a2f4279acf3520b9473e2fa80f30bed27fe2e785cd058627fa8e4c51f1ff62eda8c2c51f17710b4619682d09ff7173c2e5817f23092f2e0a48ffb060247245e59083060e2e225f3c30717552f2e8e48ffb02762f2c8e1830717562dac5978be7074236045874bcb9ff60c041f683f31795169e2d385b3177d2f161838309178947260a4814d1721))) (q (q (ReplayFast.packedGroup 6 0x20940a388208ebf00643a8c265080a3e623a6c0ef0586206c40983b5101d006600c87e48e8317f454141af8be22a0a00cc0ed01e6206c04784050031007e14981b71e5d006621a86d91dc21d044658019003e028c0d787b31f3a1db23a2c5f116751d06079881b01da1d3420287a90eda109c86747199ada1c6409e8dc48e7b101421a473982ce389239ac07718551c9e5c98e9a8e4700fc5a4838116a91a1e12c86868e33370409f8e088d9f004440d468b812645d2343c03f0319195613e90b48c1f43345cb460984de263a2ffc03f04b2091c0db818c8ae710141544331836e0cc22a8c28918d514f610a826112b62fba294c4050a5114ae8bc85c68a5309948134519a1f61b6a275c287054911e613f8f4c88d708741534463812a45d2163c6430c6e4352161c2c3058e1fa222ec223054d115677c90e8889709d485743f98bfa0272103c1c70432160410342ed85220822162c11703e90b0611082a6811f109c3b6402b829a04a2008c01105da0c6c23c4011858a023c20b82c107f20d2400f80110056140404043f988ba023c2e582ed08aa0fe42f784d1029e200c00c80111f9a02aa1fcc08f082e1104079842f084211aa15bc1b71e81023e15b808f10490bb616082c308f20c7421d843f06b60adc23184550032007c87f84eb0b960bb4068824521e602ac7a685070e560fe40b280590e4e1d4456c80d1058201dc2258af314aa2ba2275c2c1058611e418e835b003e43fc01087fb0e8a01dc21f8ae515ce0bb223cc2b70fdd11ae3f2874d20521db2233c57b0b8d112e049875e86fb10b41d5433185263eda15bc2b70662112c160830108ce385215bc30108ba1154161830306120cc41be82b686630cc45a9446788ba115480f444b85860b0473883071ced0f6621684408453195411441478ac6051a1cdc0310895051e16082c7028d0bb616282c705d90e56213828d217500ae20a90dc80430084015833193fe0b0c160839506621dcc21f830317d10e564ff82c30582474c21f830317d50cc616182c505820b1c4018cb505db10ec21b83fa805700ac176833100420df616182c11ce20c24748814f1c350cc601082c106060c1c73b814f1c290bb601083010032004402d42b789a63a420f3c0fb01fa182205cc28f208500ae5a9802180560084047880516ca1f02047c0b915461cd456080210fe2042439c40218fce023c01584190041023e16082c7071d00ae20882a906621ffc05c82b7058a0b0436c86db0dba1b8c35d86370e2a2b8c31286fb170e2c8477a90f100de00ac29d847f09ce1a74352919f069e1c8c1f283e70e7220542748071084a079c04785430a561efc84e879d04e617243d681570a123c0434587db050a1f2a047c47f0c1e1b94383850f011e0bb41ac41e78e460adc29e86e50a1e079a198c0b906561b6c31b871516420cb4878432b88220aa2010c0210032004400f88ff0fe902e64ff82730822008400c80110582007c05c832b0fd61b6c15487f50e7a0c7c585807706610cae05c837d13fe0cac40240b986fa27fc39a8411058e02e477a871d0d6e464c1548804817302e41ca845d08aa0b0429d839b1c3208ac2e3439b93fe0df429d8467100a09cc39a84250f9a139c20882a90db618dc590806f0dc6186c39c88150f3a0f641cd87be88cf10642a843d983ae1154008805902520b041ec846703c232a2233c2c119b10f660f181e51b190e6e7f8827b21ea2d843c082b303921f6c5a787ca86fb27fc2088b650f82109421a86db06d318dc38a8b87070a3bd2195c3d90fe102e64ff881b0582104419580b9084a1f4421a432b88220b0457840b985860b047388bc7179227fc20885d10b920adc20f8f0b084210d436c86db0c6e1c545c38b211dea43c4013847908ce01cc275832b0d8202e4294839b06fa1a1c1b487230d9e0bb430844679dea2e1c1c287f0872b0e544ff8ae1082222c4590439593fe2b84139841105820e543a08425086a1b6c38a8ef5211a14ec1c9873887b309cc208905f0cde13b41ec8718872b01bc4ff8ae108ce01dc03a839488cf104427390f10e3a1adc1544395872a27fc57084110ba211ac231845d08aa119c16087ed0fe610642b985ff0ff21e8c15486db0a123fd43d78519012a144c64247f988220aa413984110db61b7438a86fb211a1b543ce87bf0a123fc43d687810a263c4a3f9c9ff15c21fb41ef87f905860b1c1de83ab0fe51fb616282c1069e1fe416082c707860e3c3f8439593fe2b841398411058a0b045ea8bd70fda3c2c21084350db618dc38a8395164243c403784e7069e2bd4846873916161fc23f6c9ff15c210442e8845508ce0b043f68af5083215cc4048e8d070a0aa435e8b8695eb1d0400882c1003e020c3fc807718791fb616089ff15c210443f68af18fd6215a3f6c3c307be43943f649ff95e210fc21d89fe95e30b047408bc9178e200a570c5d108aa119c160873d0f82031c5b2857507262012560c35b082a2b0247fc1090e791f0639e80c70f81200e21c843d1e151fb640183bd10111fae38a8eea8fd310c41d547358e6a1fb420882c311fe10d4570842108461fa484c87ea91ff23fc36d4ae38c6e1c545c383871de91f9e16082c7205d1cd616082c70e6a1f9c20a8ac1087e2b8c7b087e895c710545608aa313fd1cd60848734872b0b0416387151dea) (ReplayFast.packedGroup 6 0x8843e447ef820608223f5c7bb0bde08fc3c6828301e61fbc39891650fd51fbe3dd82610bde08fc3c68283220e1fba3f8cf7f0e911fbe279880c8fd713cc3ec47bb8bde1fac3de80f301de1edc3ab872d051245943968b5122a21eea3f5c00f0fd51fb62b18eee8f771e3c54187ba8fd717bc20b8a1d0ac60e4c2e38391128a0b3a3f3c4ef0f891f967b683ae8fb717f47a6457f8f1e151c3d245099dca0a9a260c23f041111ce03a876e862b0f8c2724255842a3ec2106c5711ddd039e1b08363062a0d3a070c0e104ae0a4c0ac827504a607bc4b4847281c309541498efd1e02039c2bf820d01c236bc076840505521b6c260850914e1130636c86db1dc2142449a9161117d03860ac80e1052615fc76f8039098115fe1498275056a03840ac82550352007c031818903ea12342ed815909ba21c4025857e89833f3c0d440e781e6031c45c40e184aa0a4c0ac82751fe63c6c752818b0922039c26080e08f9f14042fa44c189220a4c00f84dd09521302073c6cf003d038614982551dfa09d40ac818b03da3a9407385c3075e0382073c77b003d0386149827502b2062c786811f04aa3bf478081a901e63c6c88c84db011207143e787db01c2211445a888101ce22b2070c40501c1039e10f80e681c31f941de8883019603823f2c42710fe0aa4146890e8fb720d441883bd10651f3e14981590352022407980c7084a1f3a3e8c0b1219610d23e7c0b10c4a1b7439e425584ea095401f81ee8f97054438c876e8027004c00480828f83438478a83fc8f7f326c1cf8cca8f670dcc1d647af884e446a3d6c07502de43523ccc26721151e0638a897e830f1c5478385d482f305e40c3825c8ee708040fe8dc88ebf34d40ff8d1c8e9b027439d472380ae014c011472183ea2dfc8cf47099ffe4322376c27f148a298c7a684f70719084e241838304251b3e26e84b107191a06133910c8cbb2e1c3908b208cb310b46b9401180223f5a32bc0112289169e0088fa68aff0044830456f80222ea226dc01121611306008905a82c300440b0447780222d72239c0110f9d11b600884da87ef00445d643e5802215ba1e6c0111f8d0e36008846c8047004401143438bea0272168c04d0e1108be0a482d0805700d40154181806e0b8209bc38d079a04dc1178037049e0954104803f096e05441fb83ed07e60d0c0c083e50756013402d43e584aa00dc12782090b9a0f941f985a1089e1c8a1a1c4b7007e091c12a85a7068607c42e187a3129d0d0e01b83430b9e172c8c786cf12761dcc19e8b8c845f0e3409b803f096e05441fb896d06122e120c0c3ed07e616dc82e8180826f0e341e6813708e508b62db85771fbe0e3a09bc4c10e9a04dc5b18b230b662c1c2e58f7d03be37dc327829d0d0217dc11685b70ebd04de12a84c10e9a00fc2e682470b96127c09b8b2b03de2c3411784930aea16dc8188bbe845f2c3401f8255048e07bc1f285cb07e62e9c1c7857f1a2904de09b8aff0b66172c7be81df1bee193c14e86810bee08b42db81ff166d04de2d9847707da172c1f981fd008a1ab409b86570cb20c1c32686811efa08bc14e85f70b6e0eb47988b0e898300fc123825503de00fc59e8b45163e127c0a0803f0b9a172c0fe804515de2d242498b030aea36042db83a116ad11ce1c684730f0200fc5a28b3d028216cc58f81fd1f4911ce1c683cd098211ca28bc1b500b5130625b804d0b960acc2fb865d0b8511ce127825504120e343a68473096e0f342e683ed07ca172c1f983ab05661bbc2fb85a30b86168422784c10f322f12260d1c309821bb428d86a70f5a145c5d586ad165d1eb628b8b6a8e9b050c09f8b628a2f4044598438d879a1d3428b814f09ae16f43c0874d0a2e0f340a784d70b7a0f941f9838d09121e6601b872387220b921c6c2550e9a0f3428b814f09ae16ec2de803f048e07c41f283f3071a28f412a824f041600fc12381f10e461eb41c08bbb16ee1e6460647ad84aa093c1058ba716ce2f4c3ccc13d0f311e761f983ed075a1e723d1c03f17022d040f08b9c8a2f1d341e6803f0b9a091c12785cb04aa07bc10485170f461e043d4c5bd20dd1e8e1f983ed075a00fc12a824703de1e765c0824f04aa08245938ba104020e8450d4781807e1e045a28b5503c62c0a3c0cfb503c207945864773807e2d0456f816717291db65558a3316ca2a823afc20116f1145e2dd85168e9b2e441e685cb17da1bbe21f8b7088e700fc23b847316a91b3e1f283f31f450d0e01f8259048e062c1a186868ca3144c4fa457f8b4615da1e6c3cd1745145e2e68970879b2fe41e68517029e30142bf830706122fac5eb902b0f2e302c28f8c088aff014428bcb7d0e9a2f041f6824f04aa15fc0258afd1672082407581fd0a2d15fe3a68bf9178200fc5ad82470b96095487b805b15ce34040128bd7163607bc241880103be19444a8883b00ee3dec55182d4879b2f0401f8b5b0d9e2df45e086ef180a053c2bf83cd181d1bbe5e0803f16b611dc24f85b309821bbc3268f7d163515fe12782550afe082c4aa474d807e2d6c5e086cf827a2df2161d10701b9051e0088191031a018c7b5408f84a2090c0f740218a5a3d1200cc227054d004600c80210eda0a24008881b011e1d7a010c6cf0e9a034401081470586172c20d8f0b0862204a161c2c31021051e1de874d0042)) (q (ReplayFast.packedGroup 6 0x276a405c1cf2189033605b80cc900f012c0a78fe2900b16347a247fd87d2464a3fac5c10052171a23ac4750c5d1fb614b90128e731ce46154179807e05e23bac75b0ee90f6620983d88fcf106c3f647b388621eca3ecc27703d516a613e85a88d0f053c4724115890604520b0c24b02c100ae245802a848f091c34347d589f23d0a3e4c31120591eae01f8b4088db0a5c23646e78732295a2bec26b0af9094e1298cc68d7f05fc8b84671890a2c5229cc271226109662428b2882c309640b041d183a214e21e9c28707a60f541ab86710d7e08d43734771a1fa1b623aac5cb12351d4e13287f48aab103c8124283900a02aa12fc09501261d5208cc25f0b96003c00b87d504fe046478d80d121da201415987ab037606dc54187530ee21df43a780770fcd046614182ab055a0464403428385061f5413f810101fe15540c985010fc230d43fe47b784ca22da2aac7b705360a0c3ec87d504fe01bc40585550a02200c30381c100b202cc312869518d61f22405c25f0bfa04623fcc2611f311f7614287d28fab1f543ecc25f102d1f5e86987928fab434c3d347c98fb20f043ea47b784be03d23dac6370db62dba3d5c25f05661d323b1c26b16151d6e3e487b704361ed2313c0ff1836308409e8c288667040c4bb425f81e61d8c40781190666311c407876301e60ccc08c825f185d0cce03a80770f262a0c3eb425f8ec603cc4078809082e119422f8457103a1d6c267835b0fae0c7c03b840f04be3d342738507066606d435c87ab0c4e410212fc40f00ee097c13f8b0b0f2618ec278907c8eb71d8c40480f30fba203c08c84170eb63d3413f879300ea313427887d706b620443ea475b903a1d8c40480f30fba203c08c881f04fe2a0c0da87f910161eac068828f0eb5207e232845f08ae005c283879306b60cec03a87d51eda12ec620830318751fe63b180f3101e172c78d828310162a0c3c981bf00ea0a6c3fc480b90161f5a40ec763101203cc3ee880f0232117c22b84d10ef2070c25e8a830fae01dc624481b850e1ec2409d15b22a11d8e0778762902312ec624480f8be61fc607787e10ec71d8c13282a50d1e3b843f8480b986a1f82404c7170145201e08080ff04f2062c05547ff81a2172c3ff47e78f5e024483b47cb88061e62324cf9d01363b8434782a5046a19223e2c265081e036a3dec27705660aac5be8b7b1e351eee13d81ee8ecf108c21a476582062d0a384c265050a44d457546df8a7646fa2bad0c1088107de38481f70daa1b7c40e87650ae91b7e38486d503ee03bc36f87630ae91b7e13287c50ece1d0c11186de8aeb104422b84690aea41d48df87bc8f73104489a90748c7b102c31e4765851203bc3b247a184f615fa3c7c28921511dce84986d683ef07dc384c0a30dab208c07787630b331044854857f04f61e9a105c8230fa61e9c3a48285233619e20fbc1f708d2117c2cc8823103e1b5440f810301fe088c10587730f8d1b56208810101fe1c243d387a10c6e1c5459090f10daa01bc273878f0f8d1e86132869121d21eea384c4110e121d220fbc265020603fc41187d3103e1e84142846b15d61a4429d85470c6e1f1c0fb827b0f4e19e43a447a18fa6087440f478f84f6064a3b9c23f03dd1156133822308aa1b52397cb430e5d1d7e2018bbc8b13100c83a42b188be115c07f82b10b1112963478c72856324dc25285bb041e0ac43e944a5926e133409d875f0b72384469b8dcb1c72335c1d084a48ebf03fc0fa875f0b811da60f28cc88ebf03fc22280290f7234246c542b185621da43af8d2a8ed3080c3b98dc08563383c3b98d34852b03fc6c58d1b1c2102ae05582950ed202ac1498291052a005c00e87d30f6202843a48091160102ae3d080ab048e172c2328457056a14143c782b1126e1f2c8c187868f1f119422b85cb0a0a11a43d4878f0b961e8c3f38b948f1f1e8c3c747a18156091c2bfc10301fe07ba158c0ff17222d0409f8b5e8157040408182b104f202aa158c80710121e9420882750f1e03fc158857f0f42028c3cf87eb10ad15fe13a845708d2168c2bf857510151f2e07f87ca901709d43c780ff056239b46848dbc9013201c158880911ea30bc07f81671b15201e0808103015702ac12e47bd8f7a20743e2854b10151ef640387bd0a8a1f0a406c5bb0415201e2a3854f100d20260038f1b08ca115c28282b11c6502ae0078017003a020405548058202040c13b916322b2097239fc73f0e86151c39648038a0209fc8b147ff852a09e478d47fb85c60e3a3fcd1690eb51fc63f887688fdf330c1c08cb88eaf085415340a381e61d5c05187ef0fbe1d0c07787670512451c53d47f5842a054c79047ef8eae03bc3b487e1051209b4152868f1dc21fc23f5c7150c6e09b433b90ac8f7703bc3b4475781461cb43e280f301de1edc8a5875685db040c176476385121da233dc1c70cf51d8620984408eb30d6c22040a381de1da405187488233003c00e808115061552051c0ef0f761d64051828904c20462051c0f301de17bc398800f002e007405180930ec22a0c04187d700ee30423b0c731001e0074040879300ea30423aecfeb1f511d663dd85ef0fd61fbc11f878d0ec203cc3ad821504421d643a783970ec60edc02c875c8fdf03cc3ad82150fde1d623f5c7eb0f7603cc3f787f38fc208543e947c9842e) (ReplayFast.packedGroup 6 0x33041a98c508297052c682835318b5052e024839d0a4e07fc240413599be0d4c629400181e213bc07385bd07ca12ac24c85a307260004024813519c60e74293846d094504d6255813d026a0e046548ced00562dd40ff817b215e0e3209ac13d009212ac0b9802b026a32ca000c7ef198a000465c40f189de039c2de83e5098612642d183851896052c1e8813d0972078c22b8393145e07d41598a7301e2086c1c6417383ea130c26284a916ea00d40b9817b226642bc0f9838d049204b40d989ee88af13bc25584571a310f46073814b0b460e1426184ab0ade0f422bfcdaf0bf515be2d184a90956039c27784778092201c30584771cd1117e0af806c87a301241c2860b1c8a11fc1e8843306c6396a0a5c38509de039c25585a30296376422f80011b99117e2548dd506a6201c636414b81ce168c1c284ef07ca12ac25484b903c637ec28985bd0986131425584a902960a7410d838d1b2203c40fa8a2f13a20e4c14b81bd900e06ca078c4c3098a03c40bd90af13620e4c51740f1898a1164227907901e206f20a5c14b07260acc539414b88be2dfc83281650295117e0fa82b31441052e8c8856f03ea052c78a8b7f0f2a36bc20c845e8adf2744510801f133113be07385bd0956168c2778dc91b8e370425c8cb689df039c2de84ab0932168c2778cd51c6a0e146258d3489df039c2de85a309de01246648e0d070a182a277c0e70b46136e0ff8049073a128c35586d10b0912e61c281e30e09120635184a2800311fc000447786a631f2236c6ab0da2160a22fc6ef0699115e0a585bd0986131478a90650f2a10648c8834d087e0762078c1c901e10fde0ac81b283cb092478e40e78b7a0f9426184c5095612a4256844f0b460fdc22b846d005607945b9803705ca117c20c91910f2e0cf421f80e688db07d4234cb7502e609ec0f98249216606cc7ca445f980e39220f2c1e5027a369c6d28cab20a6365a0f2ce4d1c9e336c6c781e51c75115e25684ab1bd2373c691820f04020e321fbc4ab095a38146e18e1f03fe083c1c643e5898613144b6438d89862962176c2890c910ac669d839d1a810a56255822b021e1a1a0f2c1e516690a0e25585bb099d003e007872283ef003c36741f1801e1bb20a3c00f028d066e007819a8373003c32b4119801e334a081c00f0add040600784da81ff003c23b40f1801e11b2055c00f07ed028e0078f628107003c1f24023801e1baa00ec00f0719005e011800f83ee03c408080ff0e3204ec007801708d202ac08c801d0f52020c6bd8dc11c1a3ae47f1805b0372380c18084a707022be434e86a7202234aa041c0a3047e020c14e80f1020203fc38c81f70206089c110875b101a1f0a00ec0ab0232028c041829d020203c4007810301fe007413d86d50102189c07a807516861e943c8821b0e1102ae041829d020602ac3a181f10daa166407a82850e5d07c6055874303ee020c078810101fe1c6409d800f002e11a439687a9044235ec7068eb91fc6016c24085470e7e153c0dc8e03060216ec0008e0e8157028c0fb8083020203c400780ff003a178413e827f0e5a020439482212319028e0fb808301e2040407f87190afe028c2de80ab02321cb41108d7b0ed23832055c1f70106028c176829d0bf5028e07f80f102021c6422f813b08ae1342041c0f1001e007405580a30e6212e413b806f0106458c40184e713ba1d0a051c1f7015603c408080ff0e3204ec22f84570206028c13b84d10b7616f40f882ad05061e8c3ce40a381561e840fb8119014502ae08080f1001e0074055879301021cc403a862683ef040407882948373040407880ff1afe370c09e8e0482a70e7471040cd870a00b4066410181e20ac408087790d2e13bc3c381030372054c1428b430eed06e608087790d2e07dc3c281b90edd040607f80f1015609dc080818d09ce13bc3ff8787156212e2277c4ef0d2f046439244ef8e9e13bc3bc82890f0e07dc3c2841102a61dbc206877d04ce41d41528f9b0a761c2c3c190910efd13be3c380f1020203fc05584b904ee01bc0c684e713b9054e13380f101fe0a940a98690897303c408080ff203202aa239c27d0af11196200839486670a9434b86b70ae50bb640481f6814717dc05185fa855704f46fa420b9cc6376c09f8d948373434c39240f19042208c3a4820b0fc2082c0dc882101e2119422b800f01fe007415981b70a0a02042398db909de1e9a0dcc0f103721f8212fc4251ccd082e12f829d0866208408180f505562d0c07f820b0f8e1f743dc420b853a1fcc10542ab9042097c219829d01ea03c407f81b50bf61d943d087c70eea1fac882425f90420aac15985fb05560acc410825f056620842fb87a101450aae3a6882101e60aaa12fc1f70f261cc440a87de81e303c417681bb04be1ef43d88789025a1f4a176c8210fe217ec3a687e11046206c157c267054a1a5c35b832a855707dc3f0425f85da0ccc077846508be11a422b84b9104207dc3f082b305560abc39d825f0e9103c63a480f108d2115c232845f097206fc15982ab055e097c39dcafb15fa3c6a078c7d7037e0344007801d05660aac15780f11e36020439d879f00ea2b9a3ebcf91104a03b43eb482581da1cc2239c76f08e613bc626482182321d2240fc29b0ea920765858abc902f10742f64811816e0104300480f8bb6))))) (q (q (q (ReplayFast.packedGroup 6 0x19ee10a867a8f6329d44fa916715351ebe5598a8922ce28123d4c27f098616f43d3c7070bd91d0e3a1807d002d1e9683290ab03251e8e13080f08d6b0a2435a47858f0a3eec5de47a1884e412a360c6c112411e7e04988ee8f3b046c00e47938f2628a4549854f15091e4e5438a2b0a8a288a3c8c53b0bf617023c7c88d11222e3c4364789917a0f0c455478787c23b0a3c2c875171e229a3c1c8bb0a9e21d23bfc4e500391df641783c310691de627f84f900391d0e3a180168e47427c391477782b206d40c547758aca36ba3b7c09513d51dae1739069091e3f02328c0a90ca23aea0f9c5b703e51da61e6806c8ecb130c263801c8eb7284c5028b2514290f9614d83e48eb30dc41d6474fa19602ca39fc2f3063a16ec1d7460783b61cfc303474d8b161c1a3a5ca7f046a27f2271c4e30fa91d261b5810309020b6c8d14743879a3c1239fc4fd09ee120239dc59304791cc627e85788e5f073c3aa472d84924312394c3ff0802245a385c36b08322d1a360c54f0a8a23da1bdc43301c202e454180d906f606dc7c045f384d629aa1bdc2c30866038405c8a8306c20dea161c0ed01b1038605c80d90be62b3407080d9116603b48d990d11389038605c80d90be622cc15982c301da2b3407082792366101436085011e3201bc21a84050db618dc06e826b14811b0620291b3086a1b0455b42c381b202e42f988b301da2b348d98405125210d436c8ee105851b0636d86370ec629021c3c08f213607d21bdc8b30e16029c64942c38f5e282a157cc4518720e1c60a40ff943a042c27a80aa81b32a2c45980d904ca03fa06cc0ef01b109a613282c2846f18dc8a840d981b22b320b4c66504c20a1c0aa816904d1036605c88b301b208dc86989c4846f09fc157841d150614042fe8607237a290420288b1046d0abe20282af156d08de2798ac481b302e445990d9080a434421a89af0db609fc31b80d914f22a0c2808daf0bfa181c2b28a8109e6289206cc8b30172101415486d90db618dc3598425080a01dc585876301b2436c7d0831f046e289427386c123520dec540470789fa13dc00e4705880a1872377c425012a144c84a46d184d6037205cc0b915a10abe4589150817302e407982ae8cf3004c7e4467389ce450a2c1cf2716b10abe05c8a8b04ce22cc07780ff8dde0a943478ee10e0d02e607f829d017103fe5668a8b21da19cc45980ff102a271207fc40301fe0abc1548705159e1b6c2c19101148103fe20182af05521c1436d86e301fe186c5208677054d19ce33c84111166031c51f80b9140e0a1c0848f8720ea2d943cc8ab50d2214ec55f84e70c6e2c8403786728cf302e420182670da102e605c8a8b159a22cc39480ed080646cc21a86db0c6e19e44e24729880609dc0db80ed23661c9646e91ac8e131c2421a4641855219048b040b9951603b405c88b28e4726c41a7470b81262f72384c6db0c6e317230ec4270c3a1eba05ccacd017224a2383cf7f12511c161428a688dff17347c646ef851224a2376c27b1ded1bae00682e484330864408465d84321972226c21908991b9610c87068c23086430846018432180236fc2190dc9183610c860c800b086400245d987d2319a204c4090a9e176236ac31d09663eaa368ca0b084a03c211ac51304691b3e36d86e30cee46e2361c06f03b10dde136905e81732b4405c8a0a801b00341bb46a984f6045c82446a382b21c34203850b01124252350ca83195a36ba34ecb690db5146631b87150a3119be147809b1c6d195e208878e8a3308641398411170e037433780b7004e40721a9c51916dd0aee0db80e08433086421282bb0fc60994202835304763e621a9c219080a10941a942bb8576195a1a9c35323590f462b283d08577086420282bb0e9512062c7858b003908662408818838f0994891419d838e08640ce469789fa17b2346c055125a136e028801688d3140478c42bf8bf6027215ec091015d0aee15f82bb057a136c049842b047611a2344c3210039195e076876a8c931c5436f8ef48c4f10b47fc4617802e0b741c7460b8ae236ba2ccc5ef1505161e25981f88b0b1a3437f45839e1e088c8494481890203bc3b5456f8c6e3b12293c1c90fed06ce16b81b30a76416435084e715623e7a277c21d0c05120624082890e96136e21582bb057a024c7b48f7e897313b43cc44a3882a1d62240c0f30fc511de072846d9dc21a3c2a844698c2e1b0a22bc43121310f4e13a8fbe85a312cc1684235812a0a1c21283d31f320aa411a90bd0db10f9608080ea87a3072476e438d8d7a1d8a1a9c2bd057e1a22109c2730f9906ce20c8ef50e3a2a347dc417b89ea00720b9c1b5080d052e19d8902826b109c49240f1850e3e62073c3a1073a34ea000c4ef01ce16f41f284c3095612a422785a3000204d40788dd71cd6012425186a91e96052c6c982131c8600dc172837908ed052e024860b06f20e0c8328e4281e3000427785bd07ca130c26284ab095203c46fe813d1b7611a401540f187ca16f42778001026a039c26184ab095a168c1ce84db01e207d46bb81df075e28c2078c39d026a130c2d180f1042e1c141bc838320ca3782078c4c509320e342c38de1136203c45bf4135895633846618d07027a07fc658838d00562dd4078c17b215d000627780e7095612a424c85a301e2000440381350296) (q (ReplayFast.packedGroup 6 0x29437681218aca195409083e107be163c4be85bf05e20bd432946ed823e1d2c0848a968d6710c41f240a5886617f401485fb0aca172c0528f9308620a6c88c911507c9181e3128f468aff2a241e18a9486b31dc415440df88360832052c11f112610cc2fe80290866449407a843104f6156c2fd87750aca15fc06f858f0e0e0d640439127014915fe01484330bf61dd407a82d10f5d15ce13d8f0888bb0f845f0432f864a36aa0d3c15d003904863838b3a823f10cc07a8121053600a40ac827b224a10c41f2811f034e01fc8768ff303261de427f84f90a021174197857309021e222b9c029224a10c41f2800908660ebc2fd82f10ca6171444c4121865e069c09084330052117405487d50f120bce2bf84810ad2043c2e341218866117407a8029224a09ec2198fe7075e0dc40fc80a90faa226417891490ef2007409082d91faa1e3c8a141f99fce0dc41d787750bf617042e28569095a007405487d4834f10cc07a8029224a10c40d3836b1ff20eac25982f305360f94043800b001e07e2179c1a7086603d401482d1065e17f41b080a90c0d069e0d3832f0f110296052918707c20eac17983cd0dd90d6612481f2834f10cc01480f5224a10c41cc835902b20a6c1f2808706c2047c88a862f0aca24ac2fd81a71cba357467d8ebb1be204f4807435988660d8419780a90ae60d64303cebb0afb144c4354359886600a407a855b224a09ec2fd8565222a0d6404391270ed61cfc1e680df0b1e1c1c37640df8f0e037a2b9c8ab078222721acc4330bf609247fb432f865e0d64271c43308bb03d420c836b01a210c4271836b1fce3d84633819b08ad0d662198359065e117407a80290866149e14d836116124464218836b010e0f9402b858688bb10cc07a8359065e0dac21985fd06c23f9c22b83b18f7a01648414359886603d4197802905a30dac8708fe705a2115a197c433065e03d21aac28512090cbe20282a90dba18940dc832f04ca101415486e30c3613ac36d863722a21c5421985fd13fa2a0c3ad432f880a0aa4371861b04ca00a429391b705490c7e25683ae83730a6c04380890161037e3d485c2813f10740dc40298052027c20280df10da0d5444682a90db61acc38a919511160c7c1d8888f1e1e224413f841b21be0b2419784e706b23d321d8c88b10da2234212826b0fce417c4484355916213ca06fc43301ea037c1d8836b013e101401482a90db21b8c35d861b0eae1f0c04487e905d21174212831f06a911768ca88a48763027c06f87df0ae5037e43c809f8052037c04f840505521b6c31b91950fc10d6621985fc81bf027c2028425086a1b6c31b876c813f037c014840505521b6c37186370c36454404f91951472117455d409f880a0aa436d863722a2037c219835909e6027c3a08ab2813f18dc2798715013e3c3c565409f8c6e027a1acc0df14920f0c51e40df886603d406f8029080a15f4303842505521b6436d86e30d7618dc30d835922a245b4279875714b601bc1d8457d880a0aa436d86e30c6e186c8a887570afa0dac8ca90e314c115f620282a90db618dc371861b0eae13cc38a843314ce1cc42c9879117790d662c98299141a438c80a808902e21e1c1b882e905e23eb42b083590e0e0074128850b09c9037e21980f5080a0aa436d863722a245b403780df14720ec63f38501083a2a0c6d785610b6e3f9c1d783b12285037e20282a90db618dc8a8802901be0dac8c98a3881bf101415486db0c6e1cc420286371dae1c545de8385147900a62198029080a037c4368425086a1b6c3f5863709e6223438a826b0fce22442be85d50f0214ec20c839306ba3c5431740df8866037c01487b10f0a20ac1e388348f0b1ecc01487b1086610c43c2827f11320dac20d84571ff2161c2598a0d1eb617f42f447df8db618dc27988aa8f0b101421284350db61b8c3c2861b06d61d5c2c387c3941a221a3d9c0290f6221d41e3886e8f6300a443c84050866109421a86db0dc6186c07a87570c6e13cc3d8836b21c6221a3d8c39710f900a6219802901e91e3e03f874283b7076c3a4c58f0e911db654484f314591cc652584f315951946524809f89e62b22014c02903b6420c22b4029886600a404f85fd150619443ef829b0b0e021a328c27f07c20dc42f487311e99161e2188fe70b0e0eaa04fc7c30ed900a62198363013e0dac3c78fe708ae163c01481f92282194204fc09f0f662a0c3d887ae8fdf056440f47b3813e10cc1b187b10f5e36bc280841d0afe05c489e834d00fe3bca3d8c43101a2056414d80870eaa1ec41d79015153a0eaa3d8c39703f2116c2c787b303a91ebe3d787b0813f10cc1b185fb013e10c43f783af1ace0eac2c7877907c20fc41b98347069a01fc1f28ef30fea19423f7c4330bf601343f8409f88660d8c21885fb0fde0a6c043809f0fe20eac1b983e50eda00dc65a47f19eda194c22d844f0b1e15ec2df47ef886617ec32887af87821eba3f5c88f078e22223f1c0391f9d1f8653f876314591f7e3e187b08f073eec3c147dd951228b45b28a968fa71f4c45547d7806e3662014c0291d6e0c241688e808f1f17ec303c27f0c0d1e0e3c188a68f0b18dc38a878f0f0a22a427988768fa721e45b288be8f8f095444347c3878e0f04564457f8b6e15fa2b0c27f0ac21a5a3dec1c11c551ee6501810913ed) (ReplayFast.packedGroup 6 0x6e02c81cf00360dac01481bb002209dc219805500a21d0c7b08c67224a431416d825102560d8c28080a9031a00ac71341cf8036069c20d836b039e01641c783910ada0b8a0e7c037071d069e00884330be9006e02c801b032310cc1b1415186e2074208fc117070d046e841820e8037016401480110866006c08f803300a21d0c89290c5039e046c1d785f5130236ba08fc27702360154028874306e643141d5825107be0fac3d28348823706ec219804d1eda194c22d844f223e15e46d785f4803700a40dd801104ee10cc0a8801b023600cc7e682ad037609dc87f815b00ce1bfc1d785970bea02a43838fd109ca1e7208dc433075e16542cb85f50e0e063c0c8811b034d006e0288151026e00a415681bb002209dc08f803321fe3f3400d815b04ba0ebc11e8117070e447c12c8f5703e9047e01481bb0732047c0768d31093204ec12683b0823f00a40dd900b00220ab413b805505c203b4202811f101e19c426781eb9fb607aa08fc18f0322045c08d8251079a047c05e4151805206ec0089083009a3db4329844f02a23e1416f811721ae03b420281eb92660e0430e8a0083a316540e8415d845a0e42008c02904ee00440f5815c83130adc3f1818c82bb00a40c48011061e09dc15a824b01520574127858f063d093e53181f107c613142ab85e30efd0936049809511e10626008802904ee0c3c15a80ed049202a40c48125074a0164050824d09860c54157424d8b8e1c6402b8ecc831300a4187801104ee03b405380a9056a093c1268249074a0bcc050832f0faa06241688718865f10cc1b0841f00ae014c8628017065e0c4c393432f8b8a11d41b2832f05a10e962198363061e0044715436586ca171a179c4cd223e171c179849502a10c3e008802904ee0c3c054815d074a130c0f88467098b179c3a685c088cf0f8c2ab85e317b21d921d2c0a902ba298c0dd8491063e134a1b2c2ab06390abe5b9870f06260aba187c029002205dc0dd80a101520d943ea83a5061e1d242e0831f02050d96202836485a3171416885c6855f1244157430f880a00a405481770376004421980a106ca1f541d2846706c60c3c3b2858b075d119e00880a90faa0e9423381898eca162c0c444678d7e37c46038e5c874b17142e38481092a082a1b2c029037605dc05380a9002210cc1b08467192610d41b286dd012a0e5c37d83a5096e1494276911313b10e062628381070633e2262ce7d070a33a2248c58f021e134a155c0372361082e10582ab0282050c6bc43a78c5e0e9c0a1813d1bd90e9e729813f1ba10e9672e8df10142050475b4315a3021f5408142ab855636d20aeca630b8a3b6c2c784810e0e07c40ae8314802b1de42b94011805209dc00a801102b20aec0db829302ee0cc402c8fb3064e06ac7e48f25009e04a41d7877b03190c9e0db815904ee428415b4011802207b6053817781da00a2008c177002a00a40fc80a900221f54076805300ae1d0c1b9912503da16f42dd83750ec907b60508719213e10140f6831107560f7c1f584210e4610d4037874e83db02a4713401183f205dc00a8029086603b405080110b76062618983ae80230d8402b80a90be209dc38c8b8b055a07b400881891c4d07b618e89b120d22d2c84c4011807e0bc418681ed074e170c76684950ab600420f6c03f03da16dc1d28393083e0fec193815d09be0642193c3270902056c0f441ed807e170c3c381711d9a1254297801183da0042233c427123a0bd6084893482ef016400a4069889e411200ac02900d2005413b81b7052605da0e9c45308b6134a0bbc15912d2016c01a9172802b00a479c843306c60bd401482ad0be201a407681f903a60e5c09b827701521f540508475171600d4877805b075e00542c7858b09021de424b912d069608f40bb41d383a60bd62dd82afa0ae0eba0e9c0a108ea00d478a90ef00b6004c1d780a9191e16dc38782ae81431014467861d128501a609b802900d20cc407680a103a601fc03e8f8f09b5074e13b80ed052605640dd900b04ba3e3c15d8397003f0754793801e814317c405080551f9d02860ac81bb04ee0adc0f4850309ba007a034c029037604dc13b82f503a6012c0768e6f1f7a01a40508fd903d23c340c584f901aa053424083970b8641ac156825c83a701440e985bb098a1f920e9c1d3005206ec2198151031202a41b18e2683a7015417a80510e860dcc01480ed037604ec2f88277073210cc05e825103a606440f484e709f21de424084990b860eb405483630a76108469883b1080a10d42e98364876331ec62b8d8118dd0d96647879e85eb0bd426285bb00a21f9217ac0291e7200a40dd805505ea0d942db917f02a10d961b585c30f0e159c3fd42f580520ab401481bb223e00a42198365037609dc02a82e100a204dc2f883b11f9a43fc00d815b04ba1cec2e182f5091a3ca21d8c3b1023605421d8c2f50b6e12040ae8191200a323c157c7b907820abc03b89ec85eb170c1d7857b08b63db2179cedb08cd0b4624a848083f30acc01441e9832212440c541b98dfe1de208fc37103d244e400e40a5890208f489c4029823e138c21980f5014a00a408f836b086610c41b082d10a4e0eb41d89098823f047c2bf811f112607e4219840501ea181c0dc41f9886600a417a80a90faa03d417981f885eb047c44980290ab6))) (q (q (ReplayFast.packedGroup 6 0x46a40bf81f489ff1c5431b82731642175c03784e70e41114e13a90e687af087450b415b84f6138a078c41d0a020f5a052c15b1e09007e26f89d709be21ac26f801f01e202940f483bd014a07a420282a90db618dc8a889f91b5e15c41da8a0085e743348a840f189be007c50980f102d70ef40f440f189fe0cac36d86e30c361c543af85b1054d007e00f81e901e2275c21182f3236e1d42078c0f103d1007e00f850d10d621e4202856504fa0a1c13282a50d2207d431b8665020a45b442e82d102aa2294229816a8a1b08d4052d0d3132900a60aa80a4803f00a400f81e901e2275a00fc0290a1a213443b885f0a623be400f450d805208d44ea8815131100a6014850d04ce100c0f48423053a1f3421a84e70db61c5487a875f03820b1629d82c48a1b00a40f482f3084603c44f082850ea103c621180f089ff434c4c944df850e0cce132833281e3099420280f080530a740df8029142a265440a886a80530994219829d0bf60a1c15286910c6e13f420190a9005216244df87b7070a3e6c71589c309be036227ec9cf21aa22fa23ec58d08f9138e2b58125215e171c2e081cd151d137e8ca836289bb107432a44d999a2077c0f18d85036238ba262c4190c2d1306273911c83cf09842e482a50d22079c3478ee10ee610ac07180e5012f025c020851889332974152449186963e2c16d86888413092c128820888af16747ad84b308ad119e12084c088a7139c40b444d8b22083a1ebc27d237a1f6a0b4c34b069a0b74191801681ff152407f40d78c6e2a9406b83d702d1107e77180e287a710ac071409f89f6027a134c40f04d1023604684d683ef0ebc3c381f71e9903f625e80fd0a46143c286844c8763104485441218ab604821d4c53b01f90e9610e81c681fb0e842da40fb81f603f4342439b88260e420c3c273030d0e1e20784f100f241445cb4381887e394a1bdc27f09fa121c2f6436582b20a5c3974355816e1972192c27b06490cc643d807513450cbe1198b0a85e7072414c80d104f644e41794325822e1dda18ac1b50d450c3e5cb884e85e744dc0558f8884c7098c45242e78be21952131d0d3137d05be278816e84733dcc154416f84c6198411c816e85bf1844352416f972e01e40b742d180ee01e442e42b5884a2dba156c24d0559071e14681c684b3124426b423d85220f4a0f5c28906a907a6003837a82e705640b9418985124482052c26f0f59013e143828911e100e6143886a805313b43e5401f850e31ca00dc325234d0046135899e800f00a413b8259036e0a4c15a802904b20a4c0db815904ee10cc07682bb0022001c1cb83311f1e17d43e7900912d2051a003c259005200440e781b705760a4c0ac82770866001c37f83970bea1c1c15b8189031a06ac0b980390c89004612c8011005210cc00d804f057603b414981b702b209dc2fa87cf0662172c7c781ab003e3c9c1f7823c809f0aec2f883310fa60dac05283ef1e66013c1d540a581da0cc47c782bb052606dc0ac8277003e13fc05281ab1e4e2a640ea859f0751007e14981b702b209dc2ff85830355006e0148259057603b414981b702b210cc00d85f506623e3c33c8257003e1d5200dc2bb01da0a4c0db815904ee17c419881891f1e19e412b81e90036062a003c00703d6095a156c86b013620e20bbc17710d5096601480ed00220286202886b1072026c05041f984e6417a0e8d125001d028641c80a1051e21aa0bcc03705cd05de7ce883881431e8441c401b83f205e2008c02900361f6401480ed014e09640e880290036004413b805700a61d0c39682b48023074401482ad00360964541801102ee029c02b80530e8644940508373232a202c20282a90aee1b7431280b300de0b4418886870756082c1ef83eb0e450b4667d8e5d22263afc157c1e3070a28620e8c02908660d8c00882ad09ae006c12c8a831d6e03b40538c9303a212f425f809513e10ab602c80290376006c21980b484b300a400d80ed014e10cc1b08258825704ac1d74259849a324a116c32d0735023611684d081170234045860c849f07846cf423d82b23c7c0ea83ad07ea097200dc4330052004400d823d066203b43e79189056d08f6014801b052606dc0ac801104ee10cc0f6824f0dfe073c11e81890e0e17d2127c029003608f40db81ed057603b41498159002210cc2fa87551f1e007a11ec01b066200a20fcd07b03a906260db815904ee06220f6c007201607ae27390f88323152c491401b83d6064400d8011005210cc07680a705660d84029805703f107ae0f681ea845b0bc425583ae841b0f7c7fe41eb8322014c02b80290566006c008843303d607e63a19125218a094480485f483d700a40c8805703f20ab4159801b002209dc21981eb21fe3f340ad80a90bea08b43aa83af0a6a08341f083df0755083610684ab20761e9a0f5c057055a0acc13b900b03d602a42fa822d075e0eac1ef820d095640ec34b84d0841b11d418e89b1041a41a2116c2f1062611d4713909f02f2073438341eb80a6015c1f8837303d507e600d8029014303b405041eb8ed2003a0d3c45309b106460c88029003603b40fc80110142069c26b80a908ea389c01a8501213e177c2ed8d99080a08340f541d1880a074425d893d118e19bc4b541d192821874466401b80523ce400d41cf8b2e083a095c3710b35) (ReplayFast.packedGroup 6 0x3418784050e8a139c1ca8075219218ec333912b02d90e5641691af06a5027e19f809f12160f0448340b5861e003405a430f8a520c3a198c5650e8a17c4295430f861e109c86888aa813f156c2b2827d013e205c27a84810eca170a187c2f9061e109c1a990d1066100062ad856504fa137404f881709ea007424080008663229419f8892861f109c86883c311790be617c885d05f2097c45f40878b6a021a17cc2f9080a434c4e78427086a1b6c31b8715170e3bd41c289c285f3003486988e283ef07ac1524087810e003420281f705f20c3c05c8331084e0e5445d83c71136465430788a2872b07dc043830f0172440c29d800d05f20cc421384051eba2b0a198c837106a10341e3882d232a20aa187c087080a094400683bd106a223c198888301960e5217cc1f7010e101442d885904e60ef41e391030172214429d91950baa214c29a871c83ef021c2b6825f0b11021e869830f03ee021c198840505f219044d542f9823a0aa414682f90db507de187800d080a23840fb8856861f0c3c043833121a61014320835c86c30ed41de89c086bb26941e189a8866309d48d2430f801a41fc12f855685f31c5431b8b211dea0be419841f78c6e1c545908ef503ee0be629d84fe84a30a7404341f780ee01d446b417984ca062208ec0930f4102d6212855721a21df2043c43301ea00365e180b5001a021c076843300b2015408e825103ee03b40068087016a016402a811d04a2014417c80d908660d7429d85690ad605e444b8cb5076a0c3a128c0d908660d742fc859d02a502d6076808704a210cc1b081c31c55021e05a800d01da10cc04381f783ea2dd42fd85c6810f02d400680ed0a7615ac04381f701b20eec1da8059061d021e00680b50ad6101429d80ed0866021c06c83b505521b6c38a8ef515950c3e54f8895221e26d2128c43301da00342fd40878536021c08e80570b0e0ae401b83e107e208061b18348823b449435940b5816a00342128201080a01542f18251023a10d2128d13f09b504762cf806f080a0472100c0b503ee453a08ec6db0c6e16fc2de40b581da02d408e913f01b20ef41dd8aa923260fa402b83e4823b44fc22986b2816b453c076800d086617e489286b3038610cc02b80b4801b2f0c187800d0aca080408e84b101da094406c855d876a22aa187c00d0aca080408e830f096344fc5a583e4861f03b412880d9076a108c86889c2840303b4006856505363fdc0e181cb202608040804251886244941f28201806a07d20fbc431224a01541f24083861e222a006c0ed086617f404180d9001a10cc100859d03ed080602c836282a73574074c3a11d81003607681c3086617f47c080ed086617f413e841d0bd215742f5808301b2167437080d102a603a4006833703ef39746ae8ec1040217fa006c27d0b96094c1fd800d2315054e07684330bfa070c04180d9053612c42ce8152810710c489283e500aa03b40e184330bfa3e040e184330bfa09f420e809f0bd617a427a855d0106094414d81ab095e07da128c25123390cc603b83308c0f221486889aa8bff0ef44d490d31105179e41c90c911c5027e2278451013d178e89f81008bbf35742ebc39f1d3506a61f090a682c306b40d484a902c1054e0a98e38896312c40d645d38c6e10142de45bf8db618dc20290c91642273a2decb21154a216a095c12b075516d613a8a4e896306a47938f25096205822cfc15f1e09114e1b591a08053007c0b5846308a600a4202861d1165166e1378155051e172436b87130e361a1433381c5163a14e2014c275116602e407081e911b6182401491771231162645483c31175114e229801f000e16222c7c839102a238a2c4c8e30b07434c41c457f830e1b6a2b7ce07056639722b6c855078621622abc8df0786236229bc6471dc219b434781a088a705ac0cfc40506b105ae4eb812182d6007c2318121033e23c4213840303d210d436c84531dc22fbc4f14121833e28542f88efb024228141da8a0a833f14dc0cf88f08a97109c733419f8ba2109c0cf453791e2109c29b842721a2265229bc86910960cfc1a988628a3309941448f96800300042e1416b88c6146400f816b11da09d42a5899103d2109c20185370869152e34588668a6f1b6436d8ee116c22fbc0e489de82d705ac00f851908c614dc21382750806152c1bc825f0f1609cc21a86d90db63b8431b8b610392262c146839506aa03922a5ce670786263229bc829102a05ac46845358d6e0ad21aac04106aa036a28cc01f0a3214d45088427077a0f1c1e18a0913e6280c8ca89fb06a607a44c945359426109c1de853501be03843704535877a0f0c0f4886521a2263228cc8ed11de0ef41e188e901be239a231c01f1f25114e22986da833f26547338a14803f067c00f80ed13d50cfe20e82e6833f0cfc00f851908c607a42118534826304c40cf4535880a149e04a87d088c70cfc00f84630a3303b44364463867e007c076846283ab14dc0ea450d80ee01d44cd446388c6265a08fc6e104f6143408f450f8806084c21a84e70db615bc8a144f1964243c40378672867f007c28780ed112610cc2fe8a9502d606fc4d98e2b00ea205401484f1185e2a5c2738a7f067e3d3a287c0ed003e224c28789b3000e4364202876f0fa1143e40a80290c122a5c2738a7f04fa159440b450d8ae2)) (q (ReplayFast.packedGroup 6 0x3bec2ae433f914a109c20087a310f10cae19883bd1165097e12f832a851709ac202828b001a07a42118433067e10643e6835d08690cfe00681e908460ddc1a9852713c90a2e00681e908460cfc293828a86bb1b6c2738637030e1b441aac3f10d850d4e448837711150cfe1da888c8663001c006430f88060be6367843484af1b3c19541b982b206dc13b82b704ae06e2173c1e900190b768b0914d14a50b461da8a88858f02ac2e242b59db21b42147ca950b02294a145c16b16ca279a138ca9703f229fa12fc26b0db61a643714235851a0a24528411d823a13120b4c41902d10756144827082db034c1b240d181a21fba014c1d70051048605d81d4814b01f4052408383ae0482006c08302da0034213823481070034041816d0002234c46b826b056a1b6c31b8b0b104d080616b825e801b0804145800d02da26dc16b84050552106436d86370e2a0b744e7425f886a143c2bf4201851600340b68201136e46544e2420182da003412f8efb04010a2e0b6828b078e2732145c00d04be3bec202841902da0eec05c8425086a1b6c3c089ce82db0a2c1478405084e434421a86db0c6e05b4552428b85160b1c00682d7051e101416884270002434421a86db0ba601bc11c86f90a810a2e173828f084e434412f8279058e003416b840505160aa443586db0dba18dc37d8aa500de150411c84e70bb63d24527884885cf0a3c21390d105a222f216ec4f1030d0b46147800d04be3bec2a590d3117d0b1e16390d311390b1e163854b051d0b1e163828f078e109c86888bc858f003412f8efb051e101421384350db618dc27e42c38e7218ba147c0830b0509d628988f084e30a3c4f5426f9d5e39dc1968c4284c71ed43b1425f81063e4a08ec0d50239094626c8e0a847b0e846984239a2863d820edc41907220e4c1b7813585ba0f9208ec41907f60c8c26240838106047486984250469020e076800d010603641b58135141a464c2c34135801a020c06c84311ff20dac09a845718cd04d6161841901a210c41b583ab1ff2076c2e783211b55047642e811d084a04d208ec00d010622cc0768893000221e411c88bd0446047211cc36b047108d6202800110ba26fc4d0838d086904d686884050c1e2292043c2dd00663f12041c1350846020c20284350db618dc043876304c5020e07681350846101421a86db0c6e020c8b6816d85a2229209ac13502da108c8688201877a27320b6c3bd117904d6211816d01da04d400685210866080411e8405001a148404390d1086a09ac4d986db0dc608d431b861b132a0374153810100de08842cf868d127508f6076823d1126137c435423d88660034211816d026a148410083e507d208e642e825f117e158c63342018832002c00482dd098a0fc40198057040107162598dac826b04d44d6416d81da108c043816d080a434421a86e30c361d5c4d9416d810e101421184350dc6186c3ab889282ab34c41cf8e1a824b356c1cf8e98823b101411c40b5850a3e62006c00d016a003445540b5a1a6270a006c3ff000222c40064087800221e486989a0801b13cc43c8b51134100060eb80010052007c04380b5023a0eec00684330bf604142b58aad212e2452082c3b5124902d60eb8001010e007c05a858f1269021e20281d70002118c0eb800100520ed413a816d023a0034090823d07fa049408281c502aa0a3c04385c904e21a143318538810f021c45f423d84ea166c565416d83ae0004090861d10b904760eb800108c602d60eb800d000200a41cc82e707ce0cfc2f887450aca172c2e085c7021e2184283846109c208f42d0400d83ae000400f800d00520e540eb800d000200a400f82f8801b10140eb800100520ef405a8121001a04740eb800100520ef40b68120823b0a3c1bc8423010e09bc45d811d0dad05b630e8858816b075c00685a90ae20004090828f0052108c881833101c63b8436c840503ae00043b38028810f0b1c888400d83ae00040148399003e247c1b0839908660ef434588ae800310cc0068001016a05b455683530172108c2028087061d02d612880b5010e00341aa80b906ba0e5621183bd21a220d21aec0b506aa02e4043800d05f10d5620280b5010e000400686e101c2108c187c73d0db618dc2f342f9877a237a05ac00101be021c006843305f202d208ec7130e3a3b8430c811c813f1a3c3488637013d0476071809f9dc2172407280fb06a9021e213873d001a10cc7c186db0e2a0004043856b023a0c3c225809f13650c3e08e8001010e2ab41a980b90db23b845f786db084e0c3c4d643538e1601643e0433180b21b9a187c7150dae181a043c11d001a10cc2fa808701e90be62fa808682db3bec07a411d884e1cf408e800101be1b8407085a9084e1b647708bef026b4344443411d8002037c37080e1084e047436c873c823b00042d48ee117de26b205ac8d504be244204fc531152d0006000800d013e238a000c09f0002270c1da89c48003101417c80b5084e027c08e89b30a32270c1e0800116de26fa08ec427086a1b7437d8330816b2f0c202809f06ba0a3408e856c813f0034187840505f209bc05a83d1013e07ac09a816d23660f440f5826f1f3105b6000816f123904d61e081351f31027e05a800d061e0be40b6833f013e24320b6c30f001a05b48638353121105b617c80b50aca) (ReplayFast.packedGroup 6 0x276000809c854300045e741458002051214dc00117490a2e00088ea850f000444f428580020f2213cc001079509c600083ce84db0004536426380022b1a12fc00115990976000899c84af000451342378002290a109c001148d080600089c883f300044dd41dd8002271a0ecc001130506e60008a90836f0004497419f80022ae20c8c00115a906260008ad282db000445c416b8002272a0abc001154d0486301842b013d047e08f8121027e34fc1cf8e4a826b050c0a08d76826337cc6d9813d1cbd04866e7839f1a3d047e6878d8e820b170c2fb4101865e3dfa07dc4170bde1102071c5cd0b9e0072006c4170019030e055820e817f000460940998002283a03dc48b173d018620882670b9244ec8128f3705421a3c34885430a9a13a4276866901f618dc5c380bf01860774342806100f6187c30081570dbe02642888130812f025c07140f185ee084425685c4813f0a2420882652276027c0c440d1844e1a4489d40c7818e23cc2a288f8818f151c0c840b5816a2e0c72f85ab1d8d02d629d85a5170616c473040839c12380c18480011c12380c66486d307063d4a014c6c11261007e14b90131fb900362f781f0800f031c000c2e70846020c20180d104ce02d40418433001a000400f82bb0ba217ec0688403000e00a414d819905ce108c13d84350db61b8c46e861b036a0a9c4af822714de138c08f40d18106100c2e8800d0002007c0ac802905360b9c21182bb04f610cc1388213086a139c36d85730c6e2c840378193007e44641f283eb076a0764544408381060344142833281a3020c202800d0002007c014829b03320b9c21182bb086629c444380f105e62982041c405001a000400f82e708460aec2198a97112603c4493874f086900a60068001003e0aec7c9400d85ce108c014801f001a06dc13b80d108061c92014c2e70846034420180830052007c2198879145a1c2410985290ea228e421a84e711f60a1436d8a1f0c6e1c542908b211dea01bc29d81d9233e0fac09a40d1805203440418a4b05ce00a477d83bd149103461738423001a10140418029219a21e45258a2d22a2041451c4083805228f41da82e6805310141738423001a007c014816d0052020c20282e707760344080816b14e9040620c840505ce108c10040d180520b9c1da8423061e2a22014c08304d6101417383bb076a108c00f800d02b203440148acb15560b5c21a86db0dc618dc30d86d100de15048c982392216159c2ac83f509f21d94080829304ee09740dc8120820310cc2fd82c7046d020e135840505ce108c0068029003e040412b808302db06dc13b872482d70b9c21182f8820322fc866881c81a30344014801f001a06dc13b82e7077a1014211800d003e1c9456b40d185ce0ef4211802903f22a52014c02904f2007c149800d036e253417383bd084600a400f800d036e09e400f88bd080a09ac21a86db0c6e1b44585806f08d22aea014c2e7077a0ed401483b5077a108c0808405003e00340cf816b01a204840b6841b03d3158c1c8416d8846047c0b68a88833f10145378a9502db0a143fc40298846101412f800d00522ec42948082805300a4544410185ce098c21183b50776067c202801f001a09fc0ac816b086a1b6436d86e30d7618dc30d86d100de040420e81050a021584550819300ae01640944101880a1b44037801f001a05b40ac826b03d22c2c5598a9b0ac6015c0079191020201b20b5c839124a2ec421a86bd02d5067e1de8399229e22f4006819f020a01dc55d4263884e003417383b50a52020c0828a8884bf14a454a4237952e1d5c53841b9803e0adc14b87d9086622fc40e81b9089a1f3a0fcc30f15ad07a617384230106003400f88a5062a0b04424411f876a299a050c09310f900a614484230ff1007e173802901da047c01484230142007c4f5886b061e003450a84050552041436d823713f9047e05083b51409041621986a0814300a40768029003e0284082828704bd04160508029003e174414540a1814200a400f800d020a0a1c0f48423080a1fe2082c029020a03b408f419f880a22c4368411f801a10cc3508a96820b041400682d103d10286014801f080a00340f484230f460282082c0ed0051028600681e9084600a400f80ed0107249c20290cd0da100a617384230142020c014810511f600043058935080a10d436d87151dea14ec2a083bb1229041601484230142020c2198405086a1b6c31b87150da201bc08289351dea19d487841058052020c050800d17620ef449940a185ce00a4082408381060cc48d980a1005224740cf8b6f0dba1b8c37d861b05ea00342d4811f2352241446784e7169e3d244898efb1265067e47d82631239020e01480a10e520cc48d984350db21b6c31b819f01061aec377891c833f23ec0b5c763123900a60b580830e0a067c014842704da22fc0fc83bd077622f47b2889c83f307e4452426d800216a43058887114a032c232419f91560ffc1ac808282d70b9c0cf832b06a6281419f8a1502d6100c213843504da1b6c31b8c6909ce10642198b2106aa061a19fc405033e0d4c502833f1df60ef4509435382d6109c1ff869d0869067e382819f10d50cae195870502d6109c13189fc867f05ac21381d50ff227aa195c427065622941bb8878865721ac1958331116622fc45e833f1126)))) (q (q (q (ReplayFast.packedGroup 6 0x3bc41c419b869a06a41a581710642066c1be41db9e9214944248059056903b670a83031c45030e07680c3055205b2061c0ed018503ae2ec81da818703ac0b68207057632b40dc80eb08fa106c061816b02de067c1078b430b2209040bd85ec81af035c10940c38ac209fc2f684f7018503ae14c833301d610841038a0d01c205b407680c7055220142fd82570372083c2c885b704c6084c1b384f30c6e18fc34882a504760f745a1819f048205ec40b4333840e02240b680ed055217ec0dc820f102616dc131819f081636bc388816a84bf0ccc6c9425d84be09720d5c14f0355100e20a8da087ff0af46d441f982da012c04281f91855059e1968167137d0bee1ff84cb089e0bec24484cb0803053c70a82bd1c350ffe1ff84cb089e0bec26486870912388415e8e18869f3f247b7834e87ff132c82a43f98d2244321f3c2b504dd0f960d98a7e87a342e42c28524879f17bc50e43cb9d5e0b3c74942939caa30ca0b0c361018d020e0418cd71c320b0471641338b261e1a010c293004204cc243918902c10c9e2ed845c86130c9c1818308879334dc1cf8e20878f0e2c85143c5a10a0982092c12507420e746a743c187820e841ce8c5e8787077c67c43c199160e7c63143bf873e39221decc87073e31821ddcc8d059e321a1dbc3b719020c0c64443b7857a0b3c64143b5876a310415e8c3a876b0b3c1818c36876330e41818c4287470e142d88a3a872b3fbc36643918a3a010a1c6c63304e10c16317830506360c5c6c18d7d1af60b046534305934e0e346bf82cf1b060af46be8b730542106431783350f2e1eac59f8391060a09b21c8c42d1ef10c161828d0c871f00dc1c7438d85f618bc3e48d87095a360c1818d7d0f2e0e321c7c2e3089e0bea182c39906090e3628f8d8486f7085c1be42b18b661274138903905dd039e158839f01cd0dde079816c815b230441d80ad12910d9601b812c86c30f843c3908306f902b603b8093015a18843118ee10c6e04021aecca1073e33c21accc3f073e30621a9ce97057a39f219fcda3057a366a011c42d00464262193ce17057a3872184c2cf1c250c1e75682bd1d1d0c161cf8d89042235fa180cdff1ad2080c769428586020a12138c30104e10b4e18082d285df0c041774157897e055a181c30902ad0bae1e28156859b0b340ab42e1877e055a168c3b702ad0b3e183815685970c140ab42bd8606055a15ac4bb02ad080619f82008087010c1a942a189120b42148c717018d09460eb8250830f10440c3411981c6046205cc0d91df602e2011c413085a189c1b591bf09660e3c7b6800900450a067a684730bc909b607080d9218602e2135c58b0eb1097e1cf839d1a69097669783a11c3d089620a818f23320d32100cd5107423a820f0cd5907423ad2062c961018a251a0eec03f1e2a419419a8f78812f025c340412188aa0a2410e812083b30bac0ab41078596055a003c007020e012c12e825f03b1041e0ec81d7020e08940ef81e1009607742f891170401097e083821281bb106420882730c6e1c540c380dd21e20fc4260415784be055c53a426180ee31fa0abc0f302ad025e14483b10d1e1a44770809684bf097c48a8add1139025e2158289012e38c212fc0ef02ad085e1f082ce835f10b42ba418b8a1a126a0a3c07700ea26e2096c2e321120b82011cef30926008c1c5832105c502fe14b89628097081c076904d017e0674076804b0276031c0b6820704ee04b40ac82a1036e40241ac412d817e09b404c804b018e04b46e08217042502fe14880ed009604ec063816d040e413405f81590426051c0c8900903da067c3aa82b501121fb20a3c0ed036e02fc103904d02da09dc46e86230502081c06380bf01da41340ac804b027609dc1938035031502fe07681b7040e03b4826826122a602640638213009605b41038225031217c41cb819101c219dc8b5404b83b2012c07680c702da084c0db8099017e067c03b87630c76189415e40bf818e084c135804b013203b40db81bb02da081c13b8147017e09b40c485f104be06420a3c04b013203b40db80c70426029c0528f9d0c8618dc27982630a42014402a8016809706ec13b8159035e101c496870d041e1dec0258146835f081c0b680ed017e0a841ae81af03110d76076816d037606dc13b835984da41c40c842a1831217c40cf81090321097e208917d0a2646ec03789d31dd9081e04e816c833b168c0b682a901da02fe0db826d06b205b40038213033a098c103825f04d6168c05f82a1085603945358ee1033e1a3c8ca846b03720d8c2b74359812605b2145c2c517790a1e2798f230811095e135826504ad035e04c80d702d502560498095051507e603b828703f109860b680910131035e130807501ad0d56702839f1a550a1e03a8079050d0d4e2509020868728dc10a8a5e857f0e0c15f417b89f605ea04dc2750136250a073c0e71c9d0cfe1ce839f1ac50cce6eb813f02610cc611f9156865f105c1bd432ba1560b847798816861f17bc3c642f986b603ea11bc5ab1d9507760ee8107046d0bd6173816c818f001c0b64029818e00a2179cdeb1a520e8c70040d381a6035400742e78566027215ac077081e0ad2168c319006e0b92160c5b3053508b60b3822c857f0c243698f3b050900060008a348577000415f42b780020d0a154c00107f1) (ReplayFast.packedGroup 6 0x4c05a82e706ae0fc42d882b723563f2445e8093077502d61bd8287033a03440a2818906c6178401d8007042e09cc079908302e202d415b806f046a45a445e437b81a20d8c27d8501050e09cc079805700b2070c09387191fb626121b8c7931dfe1e0a1b1c0d101e606740a2818904e617da06ac14501aa3c5a143c19d01a205140c4827301e6401a068c0d101e629fc07980d11126085c130c4e70203098435886b91dc218fc08040d181a22b7410b40d184e622f40688273033a051c0c485db1fb60d8c02c831e81a309cc06888bc842f03bc41c821701de03cc2738913123a0f148a84217842e0a1c0ce869f07550a1e0ce8145031209cc07780f3050d0d9e0ce908307590a1e2fb85db06f5085e13980ef01e6139c0ce83f107e60fd41b58371124a0d9c10b8007050e14041cb4287924a0a1c1758930850f24944ee828700de0adc83283c703ea0bac47b436781de0dac492827309ce06741b38839123a0dec2058077096e0f4210bc37d05e203cc10b827306e20e021cbc8391226238c0f5863c870305ec2fb437d86d6085c13980ef00b20ebc1b1869b06f73f6c4994367901e276c0a3818884e703bc0ce80fb06ce24d41b38273033a03ec0798add152d0d9e1b3827309ce43c438d862517f50d9e07780f309ce244c2088799072e07aa139c19d01f603bc07984e7117e09cc878871f0c36224c886883886cb0dac15d4363890a02321b0c26711490c7e0258021063d0d6e04280651dbd0d5e71e82bd1c910cce75882cf1d29087e259908f016901ae54289611502087c0038a4c800301ac0004131826200020cdc19b00010cbe201800086570cbc000430f879e000217cc36500010bd6309800085cf0df400042bba05e0002011c023000108961128000856f3d5400042b5a0060002154c39b00010a8e84080008533128c0004217842e0002096c12d0001098e3b0800084bf0c3c0004257a14a0002125c599000108fe17c800081f703ec000400d801a0002109c3810001083632480008413189c000420787b200020fcc659000106e68df8000836f471400041b19fa600020d7cfe50001067e7ac8000833b10b40004199885e0002079c0f3000103be077800083270d6c00041918bde00020c4c441000105b621f800082d710f40004169887600020b0c4390001054621b8000828f105c0004145882a0002075ca7d05d629da06bc44f05c9031e47188151269030e378916e815f0134819409d806236da04cc11f028604f469340919a860e7c7284001800205b2025c4d705f6133a000c09d018606dc00080c70856027406b804b012605ac03a8711015e0f5431086bb06ae142c05f40018132035c04e80c3032e0244053800081af0b9c063409d81ae031c04e85f1033a062206bc0c70096035a000c0a9000231da06bc191102a05aa063c1b9013a0a742fd80c7053a095c7c180c3013a17f40a282a5186a1a4431b819f042613cc1318cad176203ac06b406b80d6018c7ac41359f862c82098c37306f9048e2bb81228237097c09a813080273acc1818e7c800f001c1b18013087e001a009c013000e0a641b1401380260e5c11f811b075e0084091c11d028e16b41678e51024633d20a3ce63074633fa08eceab059e3b22043ceab057a3a32003c007010e06bc841837a800f046c1d78013072e001c09d80870c2608fc0108fdb01ea04747248cf102470e1451d411d857a0b3c73b8d5919ee4194066862e81eb3a5c1678eb2812b392c1508e3a810f046c1d78013072e00847ed8188800f021c04a82f5009605b40638e070246001c18240958332021e08d83af0b2e004c0a8839706c2184c0798467010e135c2fb85ed0e0e070c1844087807617da010c4d705f63cb2009c021085a004c31390832131004e107908302c2008404a859720c616542ee85db087e03bc1cb837d07e200ec125913d20ce15e428a8495010e0214009867900660eec02d870d0559021e04382090325021e04383b11142051c1f388a4812b058401080f3072e17da043c08505d622841d8403b806e0caa010c0c301ea081c06382a306d614840b680c302c204dc1cb804b06c60adc2b781f90bb6021c0d8862f000e014408e8169041a00ec010809518e90a8e1038161072e15dc83390d70bb60d8c83185151c4d081e0b082b30333030c07a4161840e058408d83af0b2e16541b0819902f6119c7a64199885a0d841af844082c3046c30983970aee046c1d7859502c2073c2168441072e0d7c0cc817b1ea106661d7861303920664800423fa15e066611f81988497072414c81cf085a42bc4f48199041e3f7412585950d360074054811b22ba139214cc42d02364262133c38710b90906144841e8477355c1d08eac824321040838842813f39d41818ea309ae0bec7288f2d0b560c1a030c26500c2027c24c8878813f09940b680ef1072027c42e827b21ce0fe204fc16d01de195c41c406184ce05b41518f3700c21a442a7887921ce03bc13d88390cae2172030c16d1156099c15186910c9222cc090816501de20e42148061013d04863b9885c81a305b411d88bf0482221c068812084830a24133816d0e0213bc348864911550346208845510f209ec0e486a916c203444244121917e05b442e80ef1072048444384111072115443c81c9051212947708fdd02ed048620881208477)) (q (ReplayFast.packedGroup 6 0x16c012895f0b46077c07b838506fe021441f80c5118a08c414880c10cfe1a0c4b2864d01162bb4086408580f20644381407983d641d44c34067993a32a465c813d03fa254c461883d12b2099420580db0c6a3b8416e405580060134008804300b600cc877830300aa01e4033816d19fe010c001801121de001c026805b0066015403c806702da0d940798399070601ac84185c480d701ac042822704362992042c959043a25e2033c303000e0d94009834b0c5e019c67b40798d3e000a033c38303be019c612822d1bdd019e09e812112de256403b81fd18310156001869f00860c0c1cc821300f1010e001801107320c4c02b831100260154033804319b9019e02a8003062238f202ac0030622034c02b831305e200441cc805519d202145e68d49016e377c07c81fd008a40341c6862d0b4616c42d58e871d063a140b58dab011a0014013802d1876366c03381d11d99023602e800f10163d6a042c3990b6609c4362851b0622351c3568ddc80ab000c188801300ae0c4c0088399008601541cc85b304e21b2c3798b9b197901561cc80110626015c188801319ee010e1c182bf005e0a143638f4b0c520b4c237848308f6357c0518db0800700441cc804300ae015418e816d010a023404f8383057e00bc14286c71e9618a4169846f0906000c6a88da30147028c80d4003805e0e0c14286c71e960b4c241846f08861b143538629057e0bbc0018047202e345c051c1d70251027e67f83990b6609c436286cb0d4e1bcc5cd8cf5093a0bbc0238c98811b010c02a831d02da3a1c042804300aa0c740b683990b6609c436286a71cea0e6424e82ef008e3532042c04300aa0c740b6839900f1020e132853e80f3398c67282bf1c8d0156021805705ce0fc41f083af002203cc0ce831b002606241a385bb01a2023481d86390bee0cac0e18085060a015432f82511c06059c6144055810a062c6154043875e004412c802302da00a60b882171ced008e03282bd06063a8a008c05900860ca4011812d02da0044014403180620af41818cf2806333ac1678ce680530ebc09d80290b4601540a685b9088a021c083847f07fe34240188c1f0225015603282bd19ea0a6c7514029863e019415e8cf51d46027c14d401180a2015402c8023025a03ac00b804302da0d940a2800701de03cc1cc869f21063db42e2845b089e00441408a83068200a403c80b2805322f404181bf0b3e022405886210c463b8431b82dd124a2d4446f40119eda1164227869f002214143a180a7036a020a008c69f210617147b6908f043e05141a78743002208bc041401183ea004401481f70d2218dc32840298f260c04528402380b2014402a802321063db410480d68047014402a8059004603ac021833d033a028c0ee879702da0cd40a280ef01e60bd41508ef30bca00a43a182250a2e029a014c5c703ea004408e83710051008e028804300b2001c02a80ef01e60674009802305ea0ebc173813105420b948328ef30352005c0fa806f00fa069c79280fb0666004409a81f715120f2c07a851f070a33da09acc2d0fa5008e02c813700a2028c02a8f6d0046035a096c013008601640ce845d06ce0eaa095c925012621ca08bc2cf1c75041e2d1844519de35346f1838501db078c22440eb86e60d9c09840b39c8e16cc7434079860608dc73140659cea0b3c7434043808601641af404380b201540968365000e03cc009807900ca010c083812b01d602cc1758a5b043a063471e40b381d62abc20580b3029203b2059c117016626f48b6411780de0814450410786ca03ac0838e3d063e0632083c34304460f5a032c07900b2015409688a506ca016400380f300ca38f46a38107110607f46ee410785d621f410e888c80f3067407d805900aa04b41b28079157a016402a812d06ca01e4009800700a2229407780f314c22acc48e8a7f0cf6195c51c89bf026a449408b827b079a457a03cc07900b2004c19484ed0302019473c4079833a03ec02188be80cb010c02c83290302001c09d8399020e21f4032814f02920634317807902ca06ec56d888d0c9e08747b8827880f30ca4042885500f20ec2032c04300b2041c1948181002601940428855058601e45ba83b080cb0164003887d002606e40c7806521fd06e60a6811710e6063410a8377111906361818e5280cb0194009835b031a21cc13b827f111a1d4c454404380b20ca40c0813b0026010c0a7814d03da18bc07b8e15059a041c0dc8165048e063c56d90ff1fc20194033835b0c96193c02e818d1ee209fc0e78c7b19ba086469e41cf873209e42d185ab0b6215dc75f8ebd06a605ac6d541b98652010c0a780850e69010e02c805100860ca40c081b9205605c20dcc0590652060402180511cee0af48158e908087016419481810026010c7f080770761010e02c8329030204ec0dc862f0086073a10bc2bd1d21010e194830304de3ac46f68c8d010a010c0b290b6839f39ec73c851f1ced06e60a48e2682e30b3c1818e7082570344256804a81a303440ce83af095604aa068c007039e465c02c84d0816b0dac15d80b5061a0b9a05ac36b05760be41b5819d232a3fe484182e680270a1c0dc80b5002603441b184fb04e6016404640b5802609cc18f403b885609044494013833a03440a2818906c617842808287042e09cc077837b0076) (ReplayFast.packedGroup 6 0x140aa80d880f3011c079800501b201e47988083010b38741cf8d328107001479882cf02da388203cc0f3000a03640238e23059e386c108823d1c51011e079807901060e6417e825d008e0a0c1e4408387320bf418d81548103384c1cf8d2c80f3001406c40759c2a388c70382c1199901c60798a9480cf019c04188c880cf0a24033406b9092019e61a897480bb0c6c255804709a501464ba8077109100ce4d9838714fd00b624981b11d9a1e54223834d208d009e6a883031a89006e4a4895704aa25ba009c0f3008a001406c806b006e049400d844f095612bc17280ef004e44cc1de805b024a01740ab81550bbe212439585b70c5e0ff400980931181009e0a280ef08b2113c0138ee90066029c6d081550bbe06d40c88504804f01440928037089e0b9422c8027068a00b41b78071055100b600b87431e0a1414121825e804f049425784ab00b9006e06c8125004e00b403a801a805b00dc150806705c9006e03580d9024a16840fd802706ba03bc01b82db0922148400e918900361f543a180a900a2007c84384470c5e0e9c016401b81b246240fd812501020ae40b1801b027602a420386f7029218bc016c02d00e316dc2ef402d805a168c042402780d603bc06c8125006e42ac1a2848f1ece01c403a817b0b420074013852109c20ef4782801700a244a426981c308ea0ccc0d6809a804f07ec1ae806b068a0d6401380372156051407785a31dd2029c788815f02760a5c7ee80bf03560724395862f00f20e24042c0f5019a1b2469e4079824a05742ef407586da14b41544071828a1f543bc8103053d01ae01b81810fae3fb417180f3089e02d417b80d900cf3c9402ec3cb0666147c02dce91073e3562009c0131bf1015635681fd0451012e0e183f70381012602080b705be0b52023c44f021e012a012c1471e9900460128010808b0014798403381de4622005c00b036e00cc25584011e0500ce0798033029e408a019c1450312067412e80d88017000c070800b029e135c2dd81248017038400584d70b760972005c2fb05060972004c047008a04ec019816d0dfa12ac26b80ef01e607040e1800903f2056c12b89b100160cec034400b838607040ac84a9066206f2004c1590dfa12a40a5915520ca002c0048331217d011e01984ab008d011601984ab008a011e0b68306808b00cc0b6803306be00cc37e84ab06760d4402284a9095638047688c4f100e04441c88c96808b36fc34382a100562dd4002815a808703cc06c403389563a6415e8e7f029e0a8426b81f9024a02e2012c025057a38fa012c2e90596045a008c0111c95004e12783c280230c0c71d40058022000c00a82f500860c5c098800f002601140198025000a0a841cc8de5197635c42d98f7d1eee09c2022cb7f20d201f419740438066009400280030022005417a82a1006e41947798d711bce348c6f28cbb02860332019c025000a000c008801505ea0a8401b80ef073200cc021913320ca3bcc0fa82cf18e235d46f981df070a04aa021c3990006004400a82f50542001401283171bda16cc24e82710d8a1a9c17780471a4900ce64c8cbf008e0ac416740258006009400283171ba1009600280030022005417a82a11b9e0b3c6e940058022000c00a82f5054200140128033059e084c7314033804a00140088003002a0bd409880f3062e003c0098399094e012417786ab1ee209c418b82a100660aac7ed4033865e01f40e18e06804b001425380490022000c00a82e707c20bd4150813101e60e640128317001e0bbc00986ab0d5e3fa47b88fef04e216c42d9803303fa1ba4806813d199e33f465782ab160a066a019c317002a0b9c1f082f505423584155819b00fa070c6994025800a000c008801505ea0a8401b80ef0732001c167913320ca3bcc0fa80251946345c6b081df027a3a9a012c1f503fa009409e811b055e32ba012c1fd21d620f4461809318b100160018011002a0bd4150803701de0e640128005000e44cc8328ef303ea00cc0218cf31b463a7c09e80cc808707f40a086f5107a230c0498c548067327c6a88d131aaa05047674005804a000c008801505ea0a840988399062e003c00980051aa2354c2d9849f028211c40618270800b017418b80f905ce0f8417a82a1073201140fe803319e602dc806838d0c5a16c40028e9f005a0aac0cd8da300fa2dfa019c5b30d5a0e5413840258022000c00a82f5006e0b2466d8d3b012a009418b8e48804b41947798d8f1c9a04fc0664015806e0134186805a8007004407783990006010c02a801519b234e46e680250406420c7224025808a43bc6c680f7016e013402d803318620094806862d0c62001432d805f18f224fc836819700d6390200ac05500060134008804300b600cc012800721de0d9407780f30732019c00a8d6f1a22307407c8045016e07f4067862d0c62001432d805f18ca24fc83681971b3a01ae2508138802b03cc077801106ca010c003800321de013402d803300aa019c012839903be01e447e806b05d60e14042894f108e257406081f5011e01c40fe81ff182e352c03a8077096614b449c801512e501c607b8d211846032403880750c02192c0864085828604f46ef8de1095a135203cc36521de019c03c8143027a1a7c6ef407983be43bc042894b12c207d4148853b12f6104403c4085809a))) (q (q (ReplayFast.packedGroup 6 0x15f429b886a80430034010819903aa108415684768043066405480a70061003600682891126024c01089b300661c44205803d1511008600682891126024c1468a5307de0fb47808a2d00422a540b08151005a2a5c0848b650046000a016c89307be092c23c826114fd00860b081511926008476085ab1cb900860ce80d9038a177a006c19d01b200340108071005a2f0c147859d02c20544760402d833a224c7bf86430c6e0364516876d0be629fc3fe82e080430034010819d11263dfc321863701b20f7c1f48a2d0eda17cc0c38a7f152e1ff40c881d9005a054474d402191263dfc3218b4b05222a241b48a96801b067406c8045004200d4452840f009222f4006888717de14f40e3821b0c8600ec43c400d833a03641ef8061117e06442b08257001a22ac22c82c709860b42024c045006a2294010819d01b210841f483a5110e2f0c43c83b90d6a088c455868f0d2605e42aa86bb0c2a0c5402884bd07520aa201ac021008a00f40ce80d907de0fb4455840b006a3c0444383b917de071c10d88bd0c8600ee42482910e2a0a2c45f403591561f4c1dc824b1179008602282650332067406c83eb07be217401d8c7302de195c77380cb0d22229445f8089110e18dc01a87fd0326008460184f300de21e422f834904fa41243468b7e808b09942108604807f0e7c754403d8ffa00d60b08002806327ac0a88c8e805f00442ef402d833a03c2011ca9707ca2a22010c92507b622aa008c0050086000c188830d0626000c36a81528007004400180450045000e34f8011005e000c0218031004216e4043805d029a04ec016403180220c1c1ce823a805f0044013802f0052000c021821101d100be34f80110006177c0214011804e004400280431e62175a008c037002204ec017820b16e6074c004402f8276154c78a8497136200240e6855f221100463cb8169000a09b40a8835f066a3cc4017855306f204dc01382e1073e02445f48cf51bd600440768eaa805f00141af8f31066a1e5c0b4826d02a204dc013839f005a2fa40088eaa805b009c16882e1073e02446f5867d1b51009e0168d65004e1a7c6ab402785d200b46b28d5d01e6009c14a8d36805b3574016819306060b3c6a68d57000a0eca016cca5005a35946ae802f062e35341608d42805f00b46b28303059e35341c78d56805b3574015c31b06bd009e6ab8d6b075e0e7406c401d815e0c72008c52f09260fec1c586ea801700440058031061203cc06c82d1003a0af41cf8d48803f0dbc15d401d9ce6007419f81df003e193c315901b004d007e0ef8801022a04ec480401d9ce600bc39581491bca3a740e190b301f211ec0be83b7076a017c013832d0091002e014830302da0192004c04d0276002c004819301de007418e808d09162dd43b280010096022c7d781ac803b00240c9800b009a04ec24b803d13622dfc13d801d014a00ac047801f000a014c06985a72212012c01a8bc3095e16740f981ad005a0fac14c403582762dfc4d8804b007e3bf402381a5096900ae005813b092e111c023401f8632002200ec1450012064c077800b0276014c8c48f6f069a1e540234009801604ec859800b009a04ec004801d0052012c84384d716ea00ac0d690e10d7d0076004800b009a04ec4d8906516fe182c00e80f3002617da00ed065027626c40a280ef01e606241038b4b01b2135c1dd81250b3a2f0c1564009801600fc026813b0012125c01e89b120ca2dfc19a827b02da054400e8083003e3dd41c590ae803f001427184d71f950076079813b210e02a45e1800501b240dc07382f302820802004c00b009a04ec025801d003e03bc079800501b206b40b6872b038605f411c802300f6017400480e707820b441ce83a1124a02840ff8d22803f013409d908702da008a00ec04d0096002c079813b003a421c01a801f178605b40e18ecd1506171c1c98122809703cc09d81c1008d007614b804b0359002e005804680030004774400b80fa013409d800b02760174079800501b21d74073816d027a0bca005c099001612ac079800500fd002e07780f3038602540e0801d0ef2122419581b706964624005804b0eca3bc204cc0f303861e6c04ac45108b20c843ea84f90456096c15a407f824a036203ec0f3009a001406c807580ea047c0a181411a1635c203ac00501e6036408f80f3000a036403a8099027a0e7c6f240759b460e7c68b404d8276005409d8045009a01f403a8193033e06bc1f5832300fe12cc14c87190566020428081831f8a17dc2e1812f03de072c007407f808a013409d807d032601fa040c2b3038501fe0028faa80fb12b4185819f035e0c843b2903e809b1a7c03a804d01e604ec0e18718809b01140c981450102013425687791daa1d9400e832b0326473c0db404d810201f403f8075008a064c09d804d002e03cc00280ef015e462438c804b030a092422e80bc811f051400e87791cb101d609d8045011e01d2046c1450119023e0c98145095a0c2c245801d011b0c8476a8733056d01d60228193027601341868035000a0bfc227812700ea022e0bf817d035d020e00e87d5024d020609d801480f3038c16c8136808f01e4023808300ea0c44079800501b20d5403c8047010601d418880f3000a036404087be810b20f408088c2810302041608084810701e40798317061a) (ReplayFast.packedGroup 6 0x2e5e188fa8013064c03182d723260c9c1c940038046000c00682e10001000e000800701e6002400180350016001402183b91512020c80383928017000c01a80f305ae2a24005800d800a010a005c3b900010026001803d0069000e01d805f00aa188c1198002800f168c00040038c6e0112000c0ef000e008c4998003000216ec00d8007053a001417e807e8003000c00d8007053a0004002801301b2002c108801d06060782000c0070036000c002805100020164023829d01b2005400481c101a6015c029805b024a16dc008801900f20b6400685a10ef2023c14b801700ba02ec0ba400d8a660134006800e8033019c0128143178626c43174011877e34f2004c06b08b6113c22c8125095e02ac0f580190012140c00840198032233a000c01b000e0a7402c800300a2059400280d900ae01ac000837921c20e4c766862f003a0e9c04e401d9c7a351c73b8ce91bba0e842d78e7f0b6e39f2000c00700a200140148059053a011c0e080531ebe0bfc00e801f0092116c2278001011615ec0f287ba803f00a47af82ff003a083c0348011804a395a001c01b003e000c00880288007001c14e801b000600e41f184b7099a38ac0e1802f01b204cc032802d0ec9007e0018039003e131c01b81b0803f00e40a28061006e46c42e3401b82da00f41af831706be05b4003829d005600c400280d90066011c037805900ae009c039801f007e006c038808902fe01041058621119e3b841448e64803f0a740e085c701b240dc0338bc31d9a01d200dc16d0056001c14e800501b201bc0138073008e00fc0388737000e0a740b6835f00560014019804700de0364013803f00e601c40c1817f0a3e01640e081590b8e14ec0b4807707e201b4007801f125a012c00d4077800e0a740b6802b000a011c1af803300de0364013803f00e601c40bf851f00b207042e3853b057607947ee819500d20a4400dc20b003602b4467853d010901ce1cf8ea280e3147c681829b1d1501be188835e80332d3400c406780ce0062006c00d01a901ae00680fa80cb00341354063801a0a62030c00d04c5017e0d1801880bb003419c4055a2d20062022cb0b003101060588018807701dc00c4039801a0622019c04700b2070a018c16d0b8900b613281f70d2a1bec29185250a16139c5ec402583d601ac10d802114c1008e56e8018800f03cc038800d000e244c0118191000608fc0194023849600d40c8803109ce040400c400792262a5c00c8109006a20540118071003226cc01287dd008a0834003864305b9009600c855b0012259c35482dd0c861c541628ef4804700640848035004a008c00c82dd0c8603741b48a88804700640848035102a009406c802300e226cc0498125077a16342c887791dd246241974023801a00640848035028a00940c480710126083c0e282110b6e16ec2c68c7b18de32446308023191a00242a78054804b05b401e4021986a006602e80251156008400c82570081006600c88bc804b006445e800d005a00840c880fb05220d7c01c80250546123429d8041007613dc26182c70f8e21e2020c02d06c100e6010802d114a09fc133402181de00b414e88a5081e019441b84ed00421e6200cc0ef0072006410e822300be221a00cc29d005a229441c8061004205bc42e80630072010443c8bc3064a221c42481c701b2037c00c4041853a00b445288390aa21a4431b87c50d26185434a86fb0d1e3b84010826900e605bc42e80390e8e13cc455842b07a6142402080890dca02d445983a5110e05cc07e884880c700b4452840f097222fa01cc26500710186016806f114a09a414e80ef0041006600c86950df612f4113827f053a00b44528f3f004a2ed4834816d0525014602c8081008d005e00b874300c60cba016c0ef00ba0a7403d8879107200840308051005a017445e86b50d2a1bec030807d010622f405a82e11165020e0c982d708ba0aea03ec4e703b500f60068299000500b6006814504be0c3c2b1802d032203ec12284f50b8e0cdc01e84ab0231014645f81e7042a0144443407b90720174032805d10720a7403082ed10d60a4445e8bc3110e0e9406f80d880c300140304065917e1d1c04b4061801a01840c9805d01de22cc41c88ab05da21ac2368bef110e2f0c3e983b901f622f2030c8ab05a222ca02fcbc310f10176079889280a3018445f403980720a943478ee102ed013682783748097003412981ee809303cc0824045832606ca01ec191021500a618e80288077051c0f8403581e629fa018c14708f100b60c88548804320e41448892801b03cc0068199107200b40cc800d004224cc018891d22ce204c61a816f22a223c404481eb11c618dc0b986910032233a018c02103320034499819d01b20fa417083b923262492016c199001a244a010c00d033220e40068199122600840068199005a23ec1488935018e09ec5e190e704ea23c4126866b0d220682016c199001a09940168691054e13ac11088f1119e00c406381b5008d00c60cc800d033a0364018892500b20b42018c3df07d207a2016c02104ca00340cc83df07d218dc58584f3123a24940c38935032203fa010c265001a06640f581f7186a1a4431b891d004223ec279803d12490086006819904ca07dc3488b4b052224941b48934801b066400681d508420ab407280211126)) (q (ReplayFast.packedGroup 1 0x400181eb009e0a9c111800a800b000c3488637000e08cc0228004800f000c0108005923a0014494800701e6000c00082e100c617dc00483b91249) (ReplayFast.packedGroup 0 0xef000603cc489800518d6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26866 : (runProg 6 (evenMask 217) (s26866,get4 s26866 0) p26866).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1498 := (m.upC 28 1 [12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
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
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4045 := (m.poolC true [7, 62] [16] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4705 := (m.poolC true [47, 62] [16] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 63] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h14 h24 h39 h40 h44 h56 h63 h64 h68 h72 h76 h80 h83 h92 h103 h108 h120 h127
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u12 := (R u76 Z565 76)
  have u75 := (R u80 (R u76 (R u68 Z596 68) 76) 80)
  have u74 := (R u80 (R u76 (R u68 Z602 68) 76) 80)
  have u78 := (R u14 Z671 14)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s26866 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4650,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1370,Z5569,Z1370,Z1370⟩,⟨(R u45 Z2331 45),Z6668,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3317,(R (R Z7632 u64 64) u83 83),Z3317,Z3317⟩⟩,⟨⟨(R (R Z294 u72 72) u78 78),(R Z4844 u72 72),(R (R Z294 u72 72) u78 78),(R (R Z294 u72 72) u78 78)⟩,⟨(R Z1552 u78 78),Z5732,(R Z1552 u78 78),(R Z1552 u78 78)⟩,⟨(R u49 Z2531 49),Z7128,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3585,(R (R Z7747 u40 40) u64 64),Z3585,Z3585⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5253,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1818,(R Z6178 u74 74),Z1818,Z1818⟩,⟨Z2780,(R Z7285 u74 74),Z2780,Z2780⟩,Z3843⟩,⟨⟨Z1135,Z5410,Z1135,Z1135⟩,⟨(R u44 Z2150 44),(R (R Z6452 u24 24) u92 92),(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨Z3009,(R (R Z7504 u24 24) u40 40),Z3009,Z3009⟩,Z4288⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4728 u63 63) u127 127),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1424,Z5598,Z1424,Z1424⟩,⟨Z2382,(R (R Z6959 u24 24) u83 83),Z2382,Z2382⟩,⟨Z3392,(R (R Z7659 u24 24) u64 64),Z3392,Z3392⟩⟩,⟨⟨(R Z347 u72 72),(R Z4873 u72 72),(R Z347 u72 72),(R Z347 u72 72)⟩,⟨(R (R Z1628 u24 24) u64 64),(R (R Z5773 u63 63) u127 127),(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u49 Z2588 49),(R (R (R Z7180 u40 40) u74 74) u75 75),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3637,Z7785,Z3637,Z3637⟩⟩,⟨⟨Z927,Z5295,Z927,Z927⟩,⟨(R u109 Z1905 109),(R (R Z6242 u75 75) u83 83),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R (R u56 (R (R Z2864 u24 24) u40 40) 56) u64 64),(R (R Z7322 u75 75) u83 83),(R (R u56 (R (R Z2864 u24 24) u40 40) 56) u64 64),(R (R u56 (R (R Z2864 u24 24) u40 40) 56) u64 64)⟩,Z3881⟩,⟨⟨(R Z1172 u24 24),(R (R Z5442 u63 63) u127 127),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R u44 Z2199 44),(R Z6488 u24 24),(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨(R Z3051 u127 127),(R Z7531 u40 40),(R Z3051 u127 127),(R Z3051 u127 127)⟩,Z4358⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z4790 u72 72),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u93 Z1485 93),(R (R Z5642 u63 63) u127 127),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R Z2482 u108 108),Z7003,(R Z2482 u108 108),(R Z2482 u108 108)⟩,⟨Z3460,(R Z7693 u92 92),Z3460,Z3460⟩⟩,⟨⟨(R u14 Z466 14),Z5195,(R u14 Z466 14),(R u14 Z466 14)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5840,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2652,(R (R Z7223 u74 74) u83 83),Z2652,Z2652⟩,⟨Z3704,(R (R Z7817 u40 40) u64 64),Z3704,Z3704⟩⟩,⟨⟨Z998,Z5337,Z998,Z998⟩,⟨Z1966,(R Z6356 u24 24),Z1966,Z1966⟩,⟨Z2952,(R (R Z7351 u75 75) u92 92),Z2952,Z2952⟩,(R Z4040 u72 72)⟩,⟨⟨(R (R Z1252 u72 72) u120 120),Z5491,(R (R Z1252 u72 72) u120 120),(R (R Z1252 u72 72) u120 120)⟩,⟨(R u44 Z2253 44),(R (R Z6532 u64 64) u92 92),(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨(R (R Z3101 u92 92) u108 108),(R (R (R Z7567 u24 24) u83 83) u92 92),(R (R Z3101 u92 92) u108 108),(R (R Z3101 u92 92) u108 108)⟩,Z4452⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z4816 u72 72),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u29 Z1501 29),(R (R Z5679 u63 63) u127 127),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u113 Z2515 113),(R (R Z7060 u40 40) u75 75),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3517,(R Z7721 u92 92),Z3517,Z3517⟩⟩,⟨⟨(R (R Z746 u13 13) u16 16),Z5220,(R (R Z746 u13 13) u16 16),(R (R Z746 u13 13) u16 16)⟩,⟨Z1760,(R Z6072 u40 40),Z1760,Z1760⟩,⟨(R u113 Z2714 113),(R (R Z7245 u74 74) u92 92),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3763⟩,⟨⟨(R u93 Z1083 93),Z5366,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R (R (R Z2080 u72 72) u103 103) u120 120),(R (R Z6406 u83 83) u92 92),(R (R (R Z2080 u72 72) u103 103) u120 120),(R (R (R Z2080 u72 72) u103 103) u120 120)⟩,⟨Z2983,(R Z7385 u75 75),Z2983,Z2983⟩,Z4226⟩,⟨⟨Z1322,Z5530,Z1322,Z1322⟩,⟨(R u109 Z2314 109),Z6582,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3199,(R Z7594 u83 83),Z3199,Z3199⟩,(R (R Z4550 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4664,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R (R Z1407 u75 75) u83 83) u92 92),Z5575,(R (R (R Z1407 u75 75) u83 83) u92 92),(R (R (R Z1407 u75 75) u83 83) u92 92)⟩,⟨(R u45 Z2335 45),(R Z6688 u64 64),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3323,(R (R Z7637 u24 24) u92 92),Z3323,Z3323⟩⟩,⟨⟨Z300,(R Z4849 u72 72),Z300,Z300⟩,⟨(R u29 Z1556 29),(R (R Z5737 u63 63) u127 127),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2551 113),Z7139,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3594,Z7761,Z3594,Z3594⟩⟩,⟨⟨Z900,Z5259,Z900,Z900⟩,⟨(R u44 Z1832 44),(R (R Z6186 u24 24) u74 74),(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨Z2785,(R (R Z7291 u64 64) u74 74),Z2785,Z2785⟩,Z3856⟩,⟨⟨Z1140,Z5418,Z1140,Z1140⟩,⟨Z2170,(R Z6460 u24 24),Z2170,Z2170⟩,⟨(R Z3024 u63 63),(R Z7510 u24 24),(R Z3024 u63 63),(R Z3024 u63 63)⟩,(R (R Z4310 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4770 u72 72),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1435,Z5605,Z1435,Z1435⟩,⟨(R u45 Z2395 45),(R (R Z6971 u24 24) u92 92),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3413,(R (R Z7665 u24 24) u40 40),Z3413,Z3413⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),(R Z4887 u72 72),(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R Z5787 u63 63) u127 127),(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2602 113),(R Z7205 u74 74),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3644,(R Z7793 u64 64),Z3644,Z3644⟩⟩,⟨⟨Z933,(R (R Z5302 u63 63) u127 127),Z933,Z933⟩,⟨Z1924,(R (R Z6250 u75 75) u92 92),Z1924,Z1924⟩,⟨(R u49 Z2901 49),(R (R (R Z7331 u64 64) u75 75) u83 83),(R u49 Z2901 49),(R u49 Z2901 49)⟩,(R Z3990 u72 72)⟩,⟨⟨(R Z1195 u83 83),Z5451,(R Z1195 u83 83),(R Z1195 u83 83)⟩,⟨(R Z2236 u108 108),(R Z6498 u92 92),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3061,(R Z7538 u64 64),Z3061,Z3061⟩,(R (R Z4368 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R (R Z4798 u63 63) u72 72) u127 127),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u93 Z1489 93),(R (R Z5651 u63 63) u127 127),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u49 Z2494 49),(R Z7026 u64 64),(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3465,(R (R Z7697 u40 40) u92 92),Z3465,Z3465⟩⟩,⟨⟨Z529,Z5199,Z529,Z529⟩,⟨Z1712,(R (R Z5851 u63 63) u127 127),Z1712,Z1712⟩,⟨Z2669,(R (R (R Z7227 u24 24) u74 74) u92 92),Z2669,Z2669⟩,⟨Z3729,(R Z7841 u64 64),Z3729,Z3729⟩⟩,⟨⟨(R u68 Z1027 68),Z5343,(R u68 Z1027 68),(R u68 Z1027 68)⟩,⟨Z1972,Z6364,Z1972,Z1972⟩,⟨Z2961,(R Z7356 u75 75),Z2961,Z2961⟩,(R (R (R Z4046 u63 63) u72 72) u127 127)⟩,⟨⟨(R u93 Z1281 93),Z5501,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u44 (R Z2264 u12 12) 44),(R Z6540 u40 40),(R u44 (R Z2264 u12 12) 44),(R u44 (R Z2264 u12 12) 44)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R (R Z7576 u24 24) u83 83),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩,Z4470⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z4824 u72 72),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u29 Z1505 29),(R (R Z5697 u63 63) u127 127),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2519 113),(R Z7094 u64 64),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3536,(R Z7728 u92 92),Z3536,Z3536⟩⟩,⟨⟨(R u80 Z759 80),Z5229,(R u80 Z759 80),(R u80 Z759 80)⟩,⟨Z1765,Z6114,Z1765,Z1765⟩,⟨(R u56 Z2736 56),(R (R Z7249 u40 40) u74 74),(R u56 Z2736 56),(R u56 Z2736 56)⟩,Z3773⟩,⟨⟨(R Z1116 u24 24),Z5377,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z2107,(R Z6414 u83 83),Z2107,Z2107⟩,⟨Z2987,(R (R Z7396 u64 64) u75 75),Z2987,Z2987⟩,(R (R Z4250 u63 63) u127 127)⟩,⟨⟨Z1329,Z5537,Z1329,Z1329⟩,⟨(R u109 Z2318 109),(R Z6598 u64 64),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3207,(R Z7603 u83 83),Z3207,Z3207⟩,Z4564⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4688,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R (R Z1411 u75 75) u83 83) u92 92),Z5584,(R (R (R Z1411 u75 75) u83 83) u92 92),(R (R (R Z1411 u75 75) u83 83) u92 92)⟩,⟨(R u45 (R u14 Z2339 14) 45),(R Z6890 u92 92),(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,⟨Z3327,(R (R (R Z7642 u24 24) u64 64) u92 92),Z3327,Z3327⟩⟩,⟨⟨Z308,(R Z4857 u72 72),Z308,Z308⟩,⟨(R u93 Z1580 93),(R (R Z5746 u63 63) u127 127),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2555 113),(R Z7149 u40 40),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3615,(R Z7770 u40 40),Z3615,Z3615⟩⟩,⟨⟨Z906,Z5266,Z906,Z906⟩,⟨(R u68 Z1851 68),(R (R Z6204 u40 40) u74 74),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u56 Z2794 56),(R Z7310 u75 75),(R u56 Z2794 56),(R u56 Z2794 56)⟩,Z3868⟩,⟨⟨Z1145,Z5428,Z1145,Z1145⟩,⟨(R (R Z2185 u74 74) u108 108),(R Z6472 u24 24),(R (R Z2185 u74 74) u108 108),(R (R Z2185 u74 74) u108 108)⟩,⟨Z3034,(R (R Z7514 u40 40) u92 92),Z3034,Z3034⟩,Z4322⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4778 u72 72),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1439 u12 12),Z5611,(R Z1439 u12 12),(R Z1439 u12 12)⟩,⟨(R u109 Z2421 109),(R Z6982 u92 92),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3428,(R Z7680 u24 24),Z3428,Z3428⟩⟩,⟨⟨(R (R (R (R Z378 u4 4) u16 16) u24 24) u40 40),(R Z4892 u72 72),(R (R (R (R Z378 u4 4) u16 16) u24 24) u40 40),(R (R (R (R Z378 u4 4) u16 16) u24 24) u40 40)⟩,⟨(R u80 Z1648 80),Z5800,(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨(R u113 Z2613 113),(R Z7212 u74 74),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3671,(R Z7804 u40 40),Z3671,Z3671⟩⟩,⟨⟨Z955,Z5310,Z955,Z955⟩,⟨(R Z1946 u40 40),(R (R Z6264 u40 40) u75 75),(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨(R u113 Z2928 113),(R (R (R Z7335 u24 24) u40 40) u75 75),(R u113 Z2928 113),(R u113 Z2928 113)⟩,(R Z4006 u72 72)⟩,⟨⟨(R Z1199 u83 83),Z5459,(R Z1199 u83 83),(R Z1199 u83 83)⟩,⟨(R (R Z2240 u75 75) u108 108),(R Z6510 u92 92),(R (R Z2240 u75 75) u108 108),(R (R Z2240 u75 75) u108 108)⟩,⟨(R u44 Z3068 44),Z7552,(R u44 Z3068 44),(R u44 Z3068 44)⟩,(R (R Z4418 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u76 (R u68 Z175 68) 76),(R Z4803 u72 72),(R u76 (R u68 Z175 68) 76),(R u76 (R u68 Z175 68) 76)⟩,⟨(R u93 Z1493 93),Z5660,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 Z2507 113),(R (R Z7040 u74 74) u83 83),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3495,(R (R Z7704 u64 64) u92 92),Z3495,Z3495⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z5208,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1735,(R (R Z5862 u63 63) u127 127),Z1735,Z1735⟩,⟨(R Z2676 u120 120),(R (R Z7233 u24 24) u74 74),(R Z2676 u120 120),(R Z2676 u120 120)⟩,⟨Z3735,(R Z7851 u64 64),Z3735,Z3735⟩⟩,⟨⟨(R (R Z1037 u83 83) u92 92),Z5350,(R (R Z1037 u83 83) u92 92),(R (R Z1037 u83 83) u92 92)⟩,⟨Z1976,Z6382,Z1976,Z1976⟩,⟨Z2969,(R Z7364 u75 75),Z2969,Z2969⟩,Z4192⟩,⟨⟨(R u93 Z1293 93),Z5511,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u44 (R Z2268 u12 12) 44),Z6560,(R u44 (R Z2268 u12 12) 44),(R u44 (R Z2268 u12 12) 44)⟩,⟨Z3158,(R (R (R Z7580 u40 40) u83 83) u92 92),Z3158,Z3158⟩,Z4496⟩⟩,⟨⟨⟨(R u14 Z249 14),(R Z4829 u72 72),(R u14 Z249 14),(R u14 Z249 14)⟩,⟨(R u29 Z1509 29),(R (R Z5707 u63 63) u127 127),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u49 Z2523 49),(R Z7101 u83 83),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3543,(R Z7733 u40 40),Z3543,Z3543⟩⟩,⟨⟨(R u80 Z813 80),(R (R Z5234 u63 63) u127 127),(R u80 Z813 80),(R u80 Z813 80)⟩,⟨Z1799,(R Z6124 u24 24),Z1799,Z1799⟩,⟨(R u56 Z2750 56),(R (R Z7257 u40 40) u74 74),(R u56 Z2750 56),(R u56 Z2750 56)⟩,Z3797⟩,⟨⟨(R Z1121 u24 24),Z5385,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨(R u109 Z2121 109),(R Z6428 u83 83),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2991,(R Z7492 u83 83),Z2991,Z2991⟩,Z4258⟩,⟨⟨(R Z1355 u92 92),Z5548,(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u109 Z2322 109),(R Z6612 u40 40),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3303,(R (R (R Z7611 u40 40) u64 64) u83 83),Z3303,Z3303⟩,Z4596⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4707 u63 63) u127 127),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1417,Z5591,Z1417,Z1417⟩,⟨(R u109 Z2360 109),(R (R Z6924 u40 40) u75 75),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3337,(R (R Z7651 u24 24) u64 64),Z3337,Z3337⟩⟩,⟨⟨Z317,(R Z4865 u72 72),Z317,Z317⟩,⟨(R u93 Z1591 93),Z5754,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨Z2575,(R (R (R Z7175 u74 74) u75 75) u83 83),Z2575,Z2575⟩,⟨Z3619,(R Z7774 u40 40),Z3619,Z3619⟩⟩,⟨⟨Z921,Z5279,Z921,Z921⟩,⟨(R u68 Z1860 68),(R Z6228 u74 74),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R (R Z2836 u103 103) u120 120),(R Z7318 u75 75),(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩,Z3876⟩,⟨⟨Z1161,Z5433,Z1161,Z1161⟩,⟨Z2189,(R Z6480 u24 24),Z2189,Z2189⟩,⟨(R Z3046 u127 127),(R Z7523 u40 40),(R Z3046 u127 127),(R Z3046 u127 127)⟩,Z4334⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z4783 u63 63) u72 72) u127 127),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u29 Z1474 29),(R (R Z5624 u63 63) u127 127),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u80 Z2471 80),(R Z6993 u40 40),(R u80 Z2471 80),(R u80 Z2471 80)⟩,⟨Z3454,(R (R Z7687 u24 24) u64 64),Z3454,Z3454⟩⟩,⟨⟨(R u1 Z415 1),(R (R (R Z4897 u63 63) u72 72) u127 127),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5810 u63 63) u127 127),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u56 Z2633 56),(R (R Z7217 u74 74) u83 83),(R u56 Z2633 56),(R u56 Z2633 56)⟩,⟨Z3679,(R Z7810 u40 40),Z3679,Z3679⟩⟩,⟨⟨Z962,Z5324,Z962,Z962⟩,⟨Z1957,(R (R Z6292 u64 64) u75 75),Z1957,Z1957⟩,⟨Z2942,(R (R Z7343 u75 75) u92 92),Z2942,Z2942⟩,(R Z4024 u72 72)⟩,⟨⟨Z1232,Z5474,Z1232,Z1232⟩,⟨(R u44 Z2245 44),(R Z6520 u92 92),(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨Z3080,(R Z7560 u64 64),Z3080,Z3080⟩,Z4430⟩⟩,⟨⟨⟨(R u76 (R u68 Z187 68) 76),(R Z4810 u72 72),(R u76 (R u68 Z187 68) 76),(R u76 (R u68 Z187 68) 76)⟩,⟨(R u93 Z1497 93),(R (R Z5671 u63 63) u127 127),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u113 Z2511 113),(R Z7047 u74 74),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3503,(R (R Z7709 u40 40) u92 92),Z3503,Z3503⟩⟩,⟨⟨(R (R u14 (R Z693 u13 13) 14) u16 16),Z5215,(R (R u14 (R Z693 u13 13) 14) u16 16),(R (R u14 (R Z693 u13 13) 14) u16 16)⟩,⟨Z1750,Z6030,Z1750,Z1750⟩,⟨(R Z2680 u120 120),(R (R Z7238 u74 74) u92 92),(R Z2680 u120 120),(R Z2680 u120 120)⟩,Z3758⟩,⟨⟨(R u93 Z1070 93),Z5356,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R (R u39 Z2002 39) u40 40),(R Z6398 u64 64),(R (R u39 Z2002 39) u40 40),(R (R u39 Z2002 39) u40 40)⟩,⟨Z2975,(R (R Z7371 u40 40) u75 75),Z2975,Z2975⟩,Z4206⟩,⟨⟨Z1310,Z5523,Z1310,Z1310⟩,⟨(R u45 Z2303 45),(R Z6570 u40 40),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3183,(R (R Z7586 u83 83) u92 92),Z3183,Z3183⟩,Z4526⟩⟩,⟨⟨⟨(R u14 Z267 14),(R (R (R Z4837 u63 63) u72 72) u127 127),(R u14 Z267 14),(R u14 Z267 14)⟩,⟨(R u93 Z1530 93),Z5719,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u49 Z2527 49),(R Z7118 u92 92),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3572,(R Z7743 u40 40),Z3572,Z3572⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5245,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1813 u103 103),Z6150,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2770,(R (R Z7269 u40 40) u74 74),Z2770,Z2770⟩,Z3827⟩,⟨⟨Z1128,Z5400,Z1128,Z1128⟩,⟨Z2136,(R Z6444 u83 83),Z2136,Z2136⟩,⟨Z2996,(R (R Z7500 u64 64) u83 83),Z2996,Z2996⟩,Z4270⟩,⟨⟨(R (R Z1359 u74 74) u92 92),Z5556,(R (R Z1359 u74 74) u92 92),(R (R Z1359 u74 74) u92 92)⟩,⟨(R u109 Z2326 109),(R (R Z6628 u40 40) u64 64),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R Z3313 u127 127),(R (R Z7626 u64 64) u83 83),(R Z3313 u127 127),(R Z3313 u127 127)⟩,Z4612⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4652,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1380,Z5570,Z1380,Z1380⟩,⟨(R u45 Z2332 45),(R Z6670 u64 64),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3318,(R (R Z7633 u24 24) u92 92),Z3318,Z3318⟩⟩,⟨⟨(R (R Z295 u72 72) u78 78),(R Z4846 u72 72),(R (R Z295 u72 72) u78 78),(R (R Z295 u72 72) u78 78)⟩,⟨Z1553,Z5733,Z1553,Z1553⟩,⟨(R u49 Z2532 49),Z7131,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3586,Z7756,Z3586,Z3586⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5255,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u44 Z1820 44),(R Z6180 u74 74),(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R Z2781 u120 120),(R (R Z7286 u64 64) u74 74),(R Z2781 u120 120),(R Z2781 u120 120)⟩,Z3847⟩,⟨⟨Z1136,(R (R Z5411 u63 63) u127 127),Z1136,Z1136⟩,⟨(R u44 Z2151 44),(R Z6454 u24 24),(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R Z3020 u63 63),(R Z7506 u24 24),(R Z3020 u63 63),(R Z3020 u63 63)⟩,Z4290⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4730 u63 63) u127 127),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1426,Z5601,Z1426,Z1426⟩,⟨(R u45 Z2383 45),(R Z6961 u83 83),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3393,(R (R Z7661 u24 24) u40 40),Z3393,Z3393⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),(R Z4874 u72 72),(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨(R (R Z1629 u16 16) u64 64),Z5776,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u49 Z2589 49),(R (R Z7182 u74 74) u75 75),(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3639,(R Z7786 u64 64),Z3639,Z3639⟩⟩,⟨⟨Z930,Z5296,Z930,Z930⟩,⟨(R u109 Z1906 109),(R (R Z6244 u75 75) u83 83),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R (R u56 (R (R Z2865 u24 24) u40 40) 56) u64 64),(R (R Z7323 u75 75) u83 83),(R (R u56 (R (R Z2865 u24 24) u40 40) 56) u64 64),(R (R u56 (R (R Z2865 u24 24) u40 40) 56) u64 64)⟩,Z3946⟩,⟨⟨(R Z1173 u24 24),Z5445,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z2209,(R (R Z6492 u24 24) u64 64),Z2209,Z2209⟩,⟨Z3052,Z7533,Z3052,Z3052⟩,Z4360⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4792 u72 72),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u93 Z1486 93),Z5644,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u49 Z2490 49),(R Z7010 u40 40),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3462,(R Z7694 u92 92),Z3462,Z3462⟩⟩,⟨⟨(R u14 Z476 14),Z5196,(R u14 Z476 14),(R u14 Z476 14)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5841,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2662,(R (R Z7224 u74 74) u83 83),Z2662,Z2662⟩,⟨Z3706,Z7835,Z3706,Z3706⟩⟩,⟨⟨Z1004,(R (R Z5339 u63 63) u127 127),Z1004,Z1004⟩,⟨Z1968,(R Z6358 u92 92),Z1968,Z1968⟩,⟨Z2953,(R (R (R Z7352 u64 64) u75 75) u92 92),Z2953,Z2953⟩,(R Z4042 u72 72)⟩,⟨⟨(R (R Z1253 u72 72) u120 120),(R (R Z5493 u63 63) u127 127),(R (R Z1253 u72 72) u120 120),(R (R Z1253 u72 72) u120 120)⟩,⟨(R u44 Z2254 44),Z6534,(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨(R (R Z3102 u92 92) u108 108),(R (R Z7569 u24 24) u83 83),(R (R Z3102 u92 92) u108 108),(R (R Z3102 u92 92) u108 108)⟩,Z4458⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z4817 u72 72),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u29 Z1502 29),Z5688,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u113 Z2516 113),(R Z7066 u75 75),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3527,(R (R Z7722 u64 64) u92 92),Z3527,Z3527⟩⟩,⟨⟨(R (R Z747 u13 13) u16 16),(R (R Z5221 u63 63) u127 127),(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,⟨Z1761,Z6082,Z1761,Z1761⟩,⟨(R u113 Z2719 113),(R (R Z7246 u74 74) u92 92),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3764⟩,⟨⟨(R u93 Z1088 93),Z5368,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R (R (R Z2081 u72 72) u103 103) u120 120),(R (R Z6408 u83 83) u92 92),(R (R (R Z2081 u72 72) u103 103) u120 120),(R (R (R Z2081 u72 72) u103 103) u120 120)⟩,⟨Z2984,(R Z7386 u75 75),Z2984,Z2984⟩,Z4230⟩,⟨⟨Z1323,(R (R Z5531 u63 63) u127 127),Z1323,Z1323⟩,⟨(R u109 Z2315 109),Z6584,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3201,(R (R Z7596 u64 64) u83 83),Z3201,Z3201⟩,(R (R Z4551 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4666,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z1408 u83 83) u92 92),(R (R Z5576 u63 63) u127 127),(R (R Z1408 u83 83) u92 92),(R (R Z1408 u83 83) u92 92)⟩,⟨(R u45 (R u14 Z2336 14) 45),(R Z6700 u64 64),(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,⟨Z3324,(R (R Z7638 u24 24) u92 92),Z3324,Z3324⟩⟩,⟨⟨Z302,(R Z4850 u72 72),Z302,Z302⟩,⟨(R u29 Z1564 29),(R (R Z5742 u63 63) u127 127),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2552 113),Z7143,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3596,(R Z7762 u64 64),Z3596,Z3596⟩⟩,⟨⟨Z901,Z5261,Z901,Z901⟩,⟨Z1847,(R (R Z6190 u74 74) u92 92),Z1847,Z1847⟩,⟨Z2787,(R (R Z7307 u75 75) u83 83),Z2787,Z2787⟩,Z3860⟩,⟨⟨Z1142,Z5419,Z1142,Z1142⟩,⟨Z2179,(R (R Z6462 u24 24) u40 40),Z2179,Z2179⟩,⟨Z3028,(R (R Z7511 u24 24) u64 64),Z3028,Z3028⟩,Z4313⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4774 u72 72),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1436 u12 12),Z5606,(R Z1436 u12 12),(R Z1436 u12 12)⟩,⟨(R u45 (R u39 Z2397 39) 45),(R (R Z6974 u24 24) u40 40),(R u45 (R u39 Z2397 39) 45),(R u45 (R u39 Z2397 39) 45)⟩,⟨Z3417,(R (R (R Z7666 u24 24) u40 40) u64 64),Z3417,Z3417⟩⟩,⟨⟨(R Z352 u103 103),(R (R (R Z4888 u63 63) u72 72) u127 127),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R u80 Z1640 80),(R (R Z5788 u63 63) u127 127),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u113 Z2603 113),(R Z7206 u74 74),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3647,(R Z7795 u64 64),Z3647,Z3647⟩⟩,⟨⟨Z934,Z5304,Z934,Z934⟩,⟨Z1934,(R (R Z6252 u75 75) u92 92),Z1934,Z1934⟩,⟨(R u49 Z2902 49),(R (R (R Z7332 u24 24) u75 75) u92 92),(R u49 Z2902 49),(R u49 Z2902 49)⟩,(R Z3994 u72 72)⟩,⟨⟨(R Z1196 u83 83),Z5452,(R Z1196 u83 83),(R Z1196 u83 83)⟩,⟨(R (R Z2237 u75 75) u108 108),(R Z6500 u92 92),(R (R Z2237 u75 75) u108 108),(R (R Z2237 u75 75) u108 108)⟩,⟨(R u44 Z3062 44),(R Z7540 u40 40),(R u44 Z3062 44),(R u44 Z3062 44)⟩,Z4378⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z4799 u72 72),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u93 Z1490 93),(R (R Z5652 u63 63) u127 127),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u49 Z2496 49),Z7029,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3488,(R Z7699 u92 92),Z3488,Z3488⟩⟩,⟨⟨Z531,Z5203,Z531,Z531⟩,⟨Z1723,(R (R Z5852 u63 63) u127 127),Z1723,Z1723⟩,⟨Z2670,(R (R Z7229 u24 24) u74 74),Z2670,Z2670⟩,⟨Z3730,(R Z7842 u64 64),Z3730,Z3730⟩⟩,⟨⟨Z1028,Z5345,Z1028,Z1028⟩,⟨Z1973,Z6366,Z1973,Z1973⟩,⟨Z2962,(R Z7360 u75 75),Z2962,Z2962⟩,(R (R (R Z4047 u63 63) u72 72) u127 127)⟩,⟨⟨(R u93 Z1286 93),(R (R Z5502 u63 63) u127 127),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u44 (R Z2265 u12 12) 44),Z6546,(R u44 (R Z2265 u12 12) 44),(R u44 (R Z2265 u12 12) 44)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R (R (R Z7577 u24 24) u64 64) u83 83),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩,Z4488⟩⟩,⟨⟨⟨(R u65 Z233 65),(R (R (R Z4825 u63 63) u72 72) u127 127),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u29 (R u14 Z1506 14) 29),Z5700,(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨(R u113 Z2520 113),(R (R Z7095 u24 24) u83 83),(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3538,(R Z7730 u92 92),Z3538,Z3538⟩⟩,⟨⟨(R Z776 u75 75),Z5230,(R Z776 u75 75),(R Z776 u75 75)⟩,⟨(R u39 Z1770 39),(R Z6118 u83 83),(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨Z2742,(R Z7251 u74 74),Z2742,Z2742⟩,Z3774⟩,⟨⟨(R Z1117 u24 24),Z5380,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨(R u109 Z2110 109),(R Z6416 u83 83),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2988,(R (R Z7397 u64 64) u75 75),Z2988,Z2988⟩,(R (R Z4251 u63 63) u127 127)⟩,⟨⟨Z1330,(R (R Z5541 u63 63) u127 127),Z1330,Z1330⟩,⟨(R u109 Z2319 109),(R Z6600 u64 64),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3208,(R (R Z7604 u64 64) u83 83),Z3208,Z3208⟩,Z4568⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4692 u63 63) u127 127),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R Z1412 u75 75) u83 83),(R (R Z5585 u63 63) u127 127),(R (R Z1412 u75 75) u83 83),(R (R Z1412 u75 75) u83 83)⟩,⟨(R u109 Z2356 109),(R (R Z6905 u24 24) u74 74),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3328,(R Z7643 u24 24),Z3328,Z3328⟩⟩,⟨⟨(R u39 Z309 39),(R (R (R Z4858 u63 63) u72 72) u127 127),(R u39 Z309 39),(R u39 Z309 39)⟩,⟨(R u93 Z1581 93),Z5750,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2556 113),(R (R Z7151 u40 40) u64 64),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3616,(R Z7771 u40 40),Z3616,Z3616⟩⟩,⟨⟨Z907,(R (R Z5267 u63 63) u127 127),Z907,Z907⟩,⟨(R u68 Z1854 68),(R Z6212 u74 74),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u56 (R u39 Z2797 39) 56),(R Z7311 u75 75),(R u56 (R u39 Z2797 39) 56),(R u56 (R u39 Z2797 39) 56)⟩,Z3873⟩,⟨⟨Z1146,Z5429,Z1146,Z1146⟩,⟨(R (R Z2186 u74 74) u108 108),(R Z6474 u24 24),(R (R Z2186 u74 74) u108 108),(R (R Z2186 u74 74) u108 108)⟩,⟨Z3035,(R Z7519 u92 92),Z3035,Z3035⟩,Z4326⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z4779 u72 72),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u29 Z1468 29),(R (R Z5616 u63 63) u127 127),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2435,(R (R Z6984 u40 40) u92 92),Z2435,Z2435⟩,⟨Z3430,(R (R Z7681 u24 24) u64 64),Z3430,Z3430⟩⟩,⟨⟨(R (R (R (R Z379 u4 4) u16 16) u24 24) u40 40),(R (R (R Z4893 u63 63) u72 72) u127 127),(R (R (R (R Z379 u4 4) u16 16) u24 24) u40 40),(R (R (R (R Z379 u4 4) u16 16) u24 24) u40 40)⟩,⟨(R u80 Z1652 80),(R (R Z5801 u63 63) u127 127),(R u80 Z1652 80),(R u80 Z1652 80)⟩,⟨(R u113 Z2615 113),(R Z7213 u74 74),(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3672,(R Z7805 u40 40),Z3672,Z3672⟩⟩,⟨⟨Z957,(R (R Z5311 u63 63) u127 127),Z957,Z957⟩,⟨(R Z1948 u40 40),(R Z6272 u75 75),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u113 Z2933 113),(R (R Z7337 u24 24) u75 75),(R u113 Z2933 113),(R u113 Z2933 113)⟩,(R Z4010 u72 72)⟩,⟨⟨(R Z1200 u83 83),(R (R Z5463 u63 63) u127 127),(R Z1200 u83 83),(R Z1200 u83 83)⟩,⟨(R Z2241 u75 75),(R Z6512 u92 92),(R Z2241 u75 75),(R Z2241 u75 75)⟩,⟨(R u44 Z3072 44),Z7554,(R u44 Z3072 44),(R u44 Z3072 44)⟩,(R (R Z4420 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u76 (R u68 Z176 68) 76),(R Z4804 u72 72),(R u76 (R u68 Z176 68) 76),(R u76 (R u68 Z176 68) 76)⟩,⟨(R u93 Z1494 93),(R (R Z5662 u63 63) u127 127),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u113 Z2508 113),(R (R Z7042 u74 74) u92 92),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3496,(R (R Z7706 u40 40) u92 92),Z3496,Z3496⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z5209,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1736,(R (R Z5867 u63 63) u127 127),Z1736,Z1736⟩,⟨(R Z2677 u120 120),(R (R Z7235 u24 24) u74 74),(R Z2677 u120 120),(R Z2677 u120 120)⟩,⟨Z3738,(R Z7852 u64 64),Z3738,Z3738⟩⟩,⟨⟨Z1042,Z5352,Z1042,Z1042⟩,⟨(R u39 Z1996 39),Z6386,(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨Z2970,(R Z7365 u75 75),Z2970,Z2970⟩,Z4194⟩,⟨⟨(R u93 Z1299 93),Z5516,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u45 Z2297 45),Z6564,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R Z3179 u64 64),(R (R Z7582 u83 83) u92 92),(R Z3179 u64 64),(R Z3179 u64 64)⟩,(R (R Z4510 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u14 Z256 14),(R Z4831 u72 72),(R u14 Z256 14),(R u14 Z256 14)⟩,⟨(R u29 (R u14 Z1510 14) 29),Z5710,(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨(R u49 Z2524 49),(R (R Z7107 u24 24) u92 92),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3563,Z7735,Z3563,Z3563⟩⟩,⟨⟨(R u80 (R u76 Z822 76) 80),Z5240,(R u80 (R u76 Z822 76) 80),(R u80 (R u76 Z822 76) 80)⟩,⟨Z1800,Z6130,Z1800,Z1800⟩,⟨Z2754,(R Z7259 u74 74),Z2754,Z2754⟩,Z3799⟩,⟨⟨Z1122,Z5387,Z1122,Z1122⟩,⟨(R u109 Z2122 109),(R Z6430 u83 83),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2993,(R (R Z7493 u40 40) u83 83),Z2993,Z2993⟩,Z4260⟩,⟨⟨(R (R Z1356 u74 74) u92 92),Z5549,(R (R Z1356 u74 74) u92 92),(R (R Z1356 u74 74) u92 92)⟩,⟨(R u109 Z2323 109),(R Z6616 u40 40),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3306,(R Z7620 u83 83),Z3306,Z3306⟩,Z4600⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4708 u63 63) u127 127),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1418,Z5592,Z1418,Z1418⟩,⟨(R u109 Z2361 109),(R Z6947 u24 24),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3339,(R (R Z7652 u24 24) u40 40),Z3339,Z3339⟩⟩,⟨⟨(R u39 Z320 39),(R Z4866 u72 72),(R u39 Z320 39),(R u39 Z320 39)⟩,⟨(R u93 Z1593 93),(R (R Z5760 u63 63) u127 127),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2576 49),(R (R (R Z7176 u24 24) u74 74) u75 75),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3620,(R (R Z7775 u40 40) u64 64),Z3620,Z3620⟩⟩,⟨⟨Z922,Z5280,Z922,Z922⟩,⟨(R u68 Z1863 68),(R (R Z6232 u64 64) u74 74),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R (R (R Z2837 u103 103) u120 120) u127 127),(R (R Z7319 u64 64) u75 75),(R (R (R Z2837 u103 103) u120 120) u127 127),(R (R (R Z2837 u103 103) u120 120) u127 127)⟩,Z3877⟩,⟨⟨Z1167,Z5434,Z1167,Z1167⟩,⟨(R u44 Z2191 44),(R Z6482 u24 24),(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R Z3047 u127 127),Z7525,(R Z3047 u127 127),(R Z3047 u127 127)⟩,Z4336⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4786 u72 72),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u29 Z1476 29),Z5635,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u80 Z2476 80),Z6995,(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨Z3455,(R Z7688 u92 92),Z3455,Z3455⟩⟩,⟨⟨(R u65 Z452 65),(R Z4901 u72 72),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5815 u63 63) u127 127),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u56 Z2645 56),(R (R Z7218 u74 74) u83 83),(R u56 Z2645 56),(R u56 Z2645 56)⟩,⟨Z3680,(R (R Z7814 u40 40) u64 64),Z3680,Z3680⟩⟩,⟨⟨Z989,(R (R Z5326 u63 63) u127 127),Z989,Z989⟩,⟨Z1962,(R Z6350 u83 83),Z1962,Z1962⟩,⟨Z2946,(R (R Z7344 u75 75) u92 92),Z2946,Z2946⟩,(R Z4030 u72 72)⟩,⟨⟨Z1238,Z5476,Z1238,Z1238⟩,⟨(R u44 Z2247 44),(R Z6524 u92 92),(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨Z3083,Z7564,Z3083,Z3083⟩,Z4434⟩⟩,⟨⟨⟨(R (R u68 Z190 68) u72 72),(R Z4811 u72 72),(R (R u68 Z190 68) u72 72),(R (R u68 Z190 68) u72 72)⟩,⟨(R u93 Z1498 93),Z5673,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u113 Z2512 113),(R Z7051 u74 74),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3505,(R (R Z7710 u40 40) u92 92),Z3505,Z3505⟩⟩,⟨⟨(R (R u14 (R Z694 u13 13) 14) u16 16),Z5216,(R (R u14 (R Z694 u13 13) 14) u16 16),(R (R u14 (R Z694 u13 13) 14) u16 16)⟩,⟨Z1755,(R Z6050 u83 83),Z1755,Z1755⟩,⟨Z2681,(R (R Z7239 u74 74) u92 92),Z2681,Z2681⟩,Z3759⟩,⟨⟨(R u93 Z1076 93),Z5358,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z2067,(R Z6400 u64 64),Z2067,Z2067⟩,⟨Z2976,(R (R Z7375 u40 40) u75 75),Z2976,Z2976⟩,Z4210⟩,⟨⟨Z1315,Z5526,Z1315,Z1315⟩,⟨(R u45 Z2304 45),(R Z6572 u40 40),(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨Z3195,(R (R (R Z7587 u64 64) u83 83) u92 92),Z3195,Z3195⟩,Z4528⟩⟩,⟨⟨⟨Z270,(R Z4840 u72 72),Z270,Z270⟩,⟨(R u93 Z1531 93),Z5720,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2528 49),(R (R Z7120 u40 40) u92 92),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3575,(R Z7744 u40 40),Z3575,Z3575⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z5246 u63 63) u127 127),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R Z1814 u103 103),(R Z6166 u64 64),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2777,(R (R (R Z7271 u40 40) u64 64) u74 74),Z2777,Z2777⟩,Z3829⟩,⟨⟨Z1132,Z5401,Z1132,Z1132⟩,⟨Z2145,(R (R Z6446 u64 64) u83 83),Z2145,Z2145⟩,⟨Z2997,(R (R Z7501 u24 24) u92 92),Z2997,Z2997⟩,Z4274⟩,⟨⟨Z1360,Z5557,Z1360,Z1360⟩,⟨(R u109 Z2328 109),Z6654,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R (R Z3314 u120 120) u127 127),(R Z7628 u83 83),(R (R Z3314 u120 120) u127 127),(R (R Z3314 u120 120) u127 127)⟩,Z4616⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4656,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1382,(R (R Z5571 u63 63) u127 127),Z1382,Z1382⟩,⟨(R u45 (R u14 Z2333 14) 45),(R Z6672 u64 64),(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,⟨Z3319,(R (R Z7634 u24 24) u92 92),Z3319,Z3319⟩⟩,⟨⟨(R (R Z297 u72 72) u78 78),(R Z4847 u72 72),(R (R Z297 u72 72) u78 78),(R (R Z297 u72 72) u78 78)⟩,⟨(R u29 Z1554 29),Z5735,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2549 113),Z7133,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3589,Z7757,Z3589,Z3589⟩⟩,⟨⟨Z883,(R (R Z5257 u63 63) u127 127),Z883,Z883⟩,⟨Z1821,(R (R Z6182 u74 74) u83 83),Z1821,Z1821⟩,⟨(R Z2782 u120 120),(R Z7288 u74 74),(R Z2782 u120 120),(R Z2782 u120 120)⟩,Z3848⟩,⟨⟨Z1137,(R (R Z5416 u63 63) u127 127),Z1137,Z1137⟩,⟨(R u44 Z2152 44),(R Z6456 u24 24),(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨(R Z3022 u63 63),(R Z7507 u24 24),(R Z3022 u63 63),(R Z3022 u63 63)⟩,Z4294⟩⟩,⟨⟨⟨Z35,(R (R Z4732 u63 63) u127 127),Z35,Z35⟩,⟨Z1428,Z5602,Z1428,Z1428⟩,⟨(R u45 (R u39 Z2384 39) 45),(R (R Z6963 u40 40) u83 83),(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩,⟨Z3395,(R (R Z7662 u24 24) u40 40),Z3395,Z3395⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R (R (R Z4875 u63 63) u72 72) u127 127),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),Z5777,(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u49 Z2590 49),(R (R (R Z7187 u64 64) u74 74) u75 75),(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3641,Z7789,Z3641,Z3641⟩⟩,⟨⟨Z931,(R (R Z5297 u63 63) u127 127),Z931,Z931⟩,⟨(R u109 Z1917 109),(R (R Z6246 u24 24) u75 75),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R (R u56 (R (R Z2866 u24 24) u40 40) 56) u64 64),(R (R (R Z7324 u40 40) u75 75) u83 83),(R (R u56 (R (R Z2866 u24 24) u40 40) 56) u64 64),(R (R u56 (R (R Z2866 u24 24) u40 40) 56) u64 64)⟩,(R Z3986 u72 72)⟩,⟨⟨Z1183,Z5447,Z1183,Z1183⟩,⟨Z2229,(R Z6494 u92 92),Z2229,Z2229⟩,⟨(R u44 Z3055 44),Z7536,(R u44 Z3055 44),(R u44 Z3055 44)⟩,Z4362⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4794 u72 72),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u93 Z1487 93),Z5645,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u49 Z2492 49),(R Z7013 u40 40),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3463,(R Z7695 u92 92),Z3463,Z3463⟩⟩,⟨⟨(R u14 Z478 14),Z5197,(R u14 Z478 14),(R u14 Z478 14)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5842 u63 63) u127 127),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2663,(R (R Z7225 u74 74) u83 83),Z2663,Z2663⟩,⟨Z3725,(R Z7836 u64 64),Z3725,Z3725⟩⟩,⟨⟨(R (R Z1010 u4 4) u24 24),Z5340,(R (R Z1010 u4 4) u24 24),(R (R Z1010 u4 4) u24 24)⟩,⟨Z1969,(R Z6360 u92 92),Z1969,Z1969⟩,⟨Z2958,(R Z7353 u75 75),Z2958,Z2958⟩,(R Z4044 u72 72)⟩,⟨⟨Z1254,(R (R Z5498 u63 63) u127 127),Z1254,Z1254⟩,⟨(R u44 Z2256 44),Z6536,(R u44 Z2256 44),(R u44 Z2256 44)⟩,⟨(R (R Z3103 u92 92) u108 108),(R (R Z7572 u24 24) u83 83),(R (R Z3103 u92 92) u108 108),(R (R Z3103 u92 92) u108 108)⟩,Z4462⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z4819 u72 72),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u29 (R u14 Z1503 14) 29),Z5690,(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨(R u113 Z2517 113),Z7085,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3528,(R Z7725 u92 92),Z3528,Z3528⟩⟩,⟨⟨(R (R Z748 u13 13) u16 16),Z5225,(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,⟨Z1762,(R Z6098 u64 64),Z1762,Z1762⟩,⟨Z2731,(R (R (R Z7247 u64 64) u74 74) u92 92),Z2731,Z2731⟩,Z3765⟩,⟨⟨Z1095,Z5371,Z1095,Z1095⟩,⟨(R (R Z2082 u72 72) u120 120),(R Z6410 u83 83),(R (R Z2082 u72 72) u120 120),(R (R Z2082 u72 72) u120 120)⟩,⟨Z2985,(R (R Z7387 u64 64) u75 75),Z2985,Z2985⟩,Z4242⟩,⟨⟨Z1327,Z5533,Z1327,Z1327⟩,⟨(R u109 Z2316 109),Z6588,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3205,(R Z7599 u83 83),Z3205,Z3205⟩,(R (R Z4552 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4670 u63 63) u127 127),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z1409 u75 75) u92 92),Z5579,(R (R Z1409 u75 75) u92 92),(R (R Z1409 u75 75) u92 92)⟩,⟨(R u45 Z2337 45),Z6704,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3325,(R (R Z7640 u24 24) u92 92),Z3325,Z3325⟩⟩,⟨⟨Z305,(R Z4852 u72 72),Z305,Z305⟩,⟨(R u29 Z1565 29),Z5744,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2553 113),(R Z7146 u40 40),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3613,(R Z7767 u64 64),Z3613,Z3613⟩⟩,⟨⟨Z904,Z5262,Z904,Z904⟩,⟨(R u68 Z1848 68),(R (R Z6192 u74 74) u92 92),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u56 (R u39 Z2790 39) 56),(R (R Z7308 u24 24) u75 75),(R u56 (R u39 Z2790 39) 56),(R u56 (R u39 Z2790 39) 56)⟩,Z3861⟩,⟨⟨Z1143,Z5424,Z1143,Z1143⟩,⟨(R Z2183 u108 108),(R (R Z6464 u24 24) u40 40),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3029,(R Z7512 u92 92),Z3029,Z3029⟩,Z4314⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4775 u72 72),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1437 u12 12),(R (R Z5607 u63 63) u127 127),(R Z1437 u12 12),(R Z1437 u12 12)⟩,⟨(R u109 Z2409 109),(R Z6979 u24 24),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3424,(R (R Z7677 u24 24) u64 64),Z3424,Z3424⟩⟩,⟨⟨(R (R (R Z375 u4 4) u16 16) u40 40),(R Z4889 u72 72),(R (R (R Z375 u4 4) u16 16) u40 40),(R (R (R Z375 u4 4) u16 16) u40 40)⟩,⟨(R u80 Z1642 80),Z5797,(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u113 Z2604 113),(R (R Z7207 u40 40) u74 74),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3649,(R Z7796 u64 64),Z3649,Z3649⟩⟩,⟨⟨Z941,Z5305,Z941,Z941⟩,⟨Z1943,(R Z6256 u75 75),Z1943,Z1943⟩,⟨(R u113 Z2921 113),(R (R Z7333 u24 24) u75 75),(R u113 Z2921 113),(R u113 Z2921 113)⟩,(R Z3998 u72 72)⟩,⟨⟨(R Z1197 u83 83),(R (R Z5453 u63 63) u127 127),(R Z1197 u83 83),(R Z1197 u83 83)⟩,⟨(R (R Z2238 u75 75) u108 108),(R (R Z6502 u40 40) u92 92),(R (R Z2238 u75 75) u108 108),(R (R Z2238 u75 75) u108 108)⟩,⟨(R u44 Z3066 44),(R Z7542 u40 40),(R u44 Z3066 44),(R u44 Z3066 44)⟩,Z4396⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z4800 u72 72),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u93 Z1491 93),Z5656,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u49 Z2505 49),(R Z7030 u64 64),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3489,(R Z7702 u92 92),Z3489,Z3489⟩⟩,⟨⟨(R Z534 u12 12),Z5205,(R Z534 u12 12),(R Z534 u12 12)⟩,⟨Z1725,(R (R Z5856 u63 63) u127 127),Z1725,Z1725⟩,⟨Z2674,(R (R (R Z7230 u24 24) u40 40) u74 74),Z2674,Z2674⟩,⟨Z3732,Z7844,Z3732,Z3732⟩⟩,⟨⟨(R u68 Z1031 68),Z5347,(R u68 Z1031 68),(R u68 Z1031 68)⟩,⟨Z1974,Z6368,Z1974,Z1974⟩,⟨Z2964,(R (R Z7361 u64 64) u75 75),Z2964,Z2964⟩,(R (R (R Z4048 u63 63) u72 72) u127 127)⟩,⟨⟨(R u93 Z1287 93),(R (R Z5507 u63 63) u127 127),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u44 (R Z2266 u12 12) 44),Z6548,(R u44 (R Z2266 u12 12) 44),(R u44 (R Z2266 u12 12) 44)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z7578 u83 83) u92 92),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩,Z4490⟩⟩,⟨⟨⟨Z244,(R Z4827 u72 72),Z244,Z244⟩,⟨(R u29 Z1507 29),(R (R Z5701 u63 63) u127 127),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u113 Z2521 113),(R (R Z7096 u83 83) u92 92),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3540,(R (R Z7731 u64 64) u92 92),Z3540,Z3540⟩⟩,⟨⟨(R u80 (R u76 Z809 76) 80),Z5232,(R u80 (R u76 Z809 76) 80),(R u80 (R u76 Z809 76) 80)⟩,⟨(R u39 Z1784 39),(R Z6120 u83 83),(R u39 Z1784 39),(R u39 Z1784 39)⟩,⟨(R u56 Z2748 56),(R Z7255 u74 74),(R u56 Z2748 56),(R u56 Z2748 56)⟩,Z3793⟩,⟨⟨(R Z1118 u24 24),(R (R Z5381 u63 63) u127 127),(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨(R u109 Z2115 109),(R (R Z6420 u40 40) u83 83),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2989,(R (R Z7489 u24 24) u83 83),Z2989,Z2989⟩,(R (R Z4252 u63 63) u127 127)⟩,⟨⟨Z1342,Z5542,Z1342,Z1342⟩,⟨(R u109 Z2320 109),(R Z6608 u40 40),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3209,(R (R Z7606 u40 40) u83 83),Z3209,Z3209⟩,Z4572⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4705 u63 63) u127 127),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1414,(R (R Z5586 u63 63) u127 127),Z1414,Z1414⟩,⟨(R u109 Z2357 109),(R (R Z6909 u40 40) u74 74),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3333,(R (R Z7644 u24 24) u40 40),Z3333,Z3333⟩⟩,⟨⟨(R u39 Z310 39),(R Z4861 u72 72),(R u39 Z310 39),(R u39 Z310 39)⟩,⟨(R u93 Z1582 93),(R (R Z5751 u63 63) u127 127),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2557 113),Z7165,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3617,(R Z7772 u40 40),Z3617,Z3617⟩⟩,⟨⟨Z908,(R (R Z5276 u63 63) u127 127),Z908,Z908⟩,⟨Z1856,(R Z6214 u74 74),Z1856,Z1856⟩,⟨(R (R (R Z2834 u103 103) u120 120) u127 127),(R (R Z7312 u40 40) u75 75),(R (R (R Z2834 u103 103) u120 120) u127 127),(R (R (R Z2834 u103 103) u120 120) u127 127)⟩,Z3874⟩,⟨⟨Z1147,(R (R Z5430 u63 63) u127 127),Z1147,Z1147⟩,⟨(R Z2187 u74 74),(R Z6476 u24 24),(R Z2187 u74 74),(R Z2187 u74 74)⟩,⟨Z3041,(R (R Z7521 u64 64) u92 92),Z3041,Z3041⟩,Z4330⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z4781 u72 72),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u29 Z1470 29),Z5620,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R (R (R Z2459 u16 16) u40 40) u64 64),(R (R Z6991 u64 64) u92 92),(R (R (R Z2459 u16 16) u40 40) u64 64),(R (R (R Z2459 u16 16) u40 40) u64 64)⟩,⟨Z3451,(R Z7685 u24 24),Z3451,Z3451⟩⟩,⟨⟨Z406,(R Z4895 u72 72),Z406,Z406⟩,⟨(R Z1654 u92 92),Z5802,(R Z1654 u92 92),(R Z1654 u92 92)⟩,⟨(R Z2626 u83 83),(R (R Z7214 u64 64) u74 74),(R Z2626 u83 83),(R Z2626 u83 83)⟩,⟨Z3675,(R Z7806 u40 40),Z3675,Z3675⟩⟩,⟨⟨Z959,(R (R Z5312 u63 63) u127 127),Z959,Z959⟩,⟨Z1951,(R Z6274 u75 75),Z1951,Z1951⟩,⟨(R u113 Z2934 113),(R (R Z7341 u24 24) u75 75),(R u113 Z2934 113),(R u113 Z2934 113)⟩,(R Z4012 u72 72)⟩,⟨⟨Z1228,Z5466,Z1228,Z1228⟩,⟨(R u44 Z2243 44),(R Z6514 u92 92),(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨(R Z3074 u64 64),(R Z7556 u64 64),(R Z3074 u64 64),(R Z3074 u64 64)⟩,Z4422⟩⟩,⟨⟨⟨(R u76 (R u68 Z181 68) 76),(R Z4806 u72 72),(R u76 (R u68 Z181 68) 76),(R u76 (R u68 Z181 68) 76)⟩,⟨(R u93 Z1495 93),Z5665,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u113 Z2509 113),(R Z7044 u74 74),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3498,(R (R Z7707 u40 40) u92 92),Z3498,Z3498⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z5211,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1737,(R (R Z5868 u63 63) u127 127),Z1737,Z1737⟩,⟨Z2678,(R (R Z7236 u24 24) u74 74),Z2678,Z2678⟩,Z3741⟩,⟨⟨(R u29 Z1044 29),Z5353,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R (R u39 Z1999 39) u40 40),Z6392,(R (R u39 Z1999 39) u40 40),(R (R u39 Z1999 39) u40 40)⟩,⟨Z2972,(R Z7367 u75 75),Z2972,Z2972⟩,Z4198⟩,⟨⟨Z1304,Z5519,Z1304,Z1304⟩,⟨(R u45 Z2299 45),(R Z6566 u64 64),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R Z3181 u64 64),(R (R Z7584 u83 83) u92 92),(R Z3181 u64 64),(R Z3181 u64 64)⟩,Z4514⟩⟩,⟨⟨⟨(R u14 Z261 14),(R Z4835 u72 72),(R u14 Z261 14),(R u14 Z261 14)⟩,⟨(R u93 Z1527 93),(R (R Z5716 u63 63) u127 127),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u49 Z2525 49),(R (R Z7110 u24 24) u40 40),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3564,(R Z7740 u64 64),Z3564,Z3564⟩⟩,⟨⟨(R u80 (R (R Z827 u72 72) u78 78) 80),Z5242,(R u80 (R (R Z827 u72 72) u78 78) 80),(R u80 (R (R Z827 u72 72) u78 78) 80)⟩,⟨Z1811,Z6136,Z1811,Z1811⟩,⟨Z2768,(R (R Z7264 u64 64) u74 74),Z2768,Z2768⟩,Z3800⟩,⟨⟨Z1124,(R (R Z5389 u63 63) u127 127),Z1124,Z1124⟩,⟨(R u109 Z2128 109),(R Z6434 u83 83),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2994,(R Z7495 u83 83),Z2994,Z2994⟩,Z4262⟩,⟨⟨(R (R Z1357 u74 74) u92 92),(R (R Z5550 u63 63) u127 127),(R (R Z1357 u74 74) u92 92),(R (R Z1357 u74 74) u92 92)⟩,⟨(R u109 Z2324 109),(R Z6620 u40 40),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R (R Z3311 u120 120) u127 127),(R (R Z7622 u64 64) u83 83),(R (R Z3311 u120 120) u127 127),(R (R Z3311 u120 120) u127 127)⟩,Z4602⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4722,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1420,Z5593,Z1420,Z1420⟩,⟨(R u109 Z2363 109),Z6949,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3341,(R Z7654 u24 24),Z3341,Z3341⟩⟩,⟨⟨Z340,(R (R (R Z4867 u63 63) u72 72) u127 127),Z340,Z340⟩,⟨Z1606,Z5768,Z1606,Z1606⟩,⟨(R u49 Z2578 49),(R (R Z7178 u74 74) u75 75),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3632,Z7782,Z3632,Z3632⟩⟩,⟨⟨Z923,(R (R Z5284 u63 63) u127 127),Z923,Z923⟩,⟨(R Z1865 u108 108),(R Z6238 u75 75),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R (R (R Z2838 u103 103) u120 120) u127 127),(R (R (R Z7320 u24 24) u75 75) u83 83),(R (R (R Z2838 u103 103) u120 120) u127 127),(R (R (R Z2838 u103 103) u120 120) u127 127)⟩,Z3878⟩,⟨⟨(R Z1169 u24 24),Z5438,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R u44 Z2197 44),(R Z6484 u24 24),(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨(R Z3048 u127 127),Z7527,(R Z3048 u127 127),(R Z3048 u127 127)⟩,Z4344⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4787 u72 72),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u29 (R Z1483 u13 13) 29),(R (R Z5637 u63 63) u127 127),(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R u80 Z2477 80),(R Z7000 u64 64),(R u80 Z2477 80),(R u80 Z2477 80)⟩,⟨Z3456,(R (R Z7689 u40 40) u92 92),Z3456,Z3456⟩⟩,⟨⟨(R (R Z455 u74 74) u75 75),(R (R (R Z4902 u63 63) u72 72) u127 127),(R (R Z455 u74 74) u75 75),(R (R Z455 u74 74) u75 75)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5816 u63 63) u127 127),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u56 Z2646 56),(R (R (R Z7219 u40 40) u74 74) u83 83),(R u56 Z2646 56),(R u56 Z2646 56)⟩,⟨Z3684,(R Z7815 u40 40),Z3684,Z3684⟩⟩,⟨⟨Z991,Z5330,Z991,Z991⟩,⟨Z1963,(R Z6352 u83 83),Z1963,Z1963⟩,⟨Z2947,(R (R (R Z7345 u40 40) u75 75) u92 92),Z2947,Z2947⟩,(R Z4032 u72 72)⟩,⟨⟨(R Z1249 u120 120),Z5478,(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨(R u44 Z2248 44),(R Z6526 u92 92),(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨Z3089,(R Z7565 u64 64),Z3089,Z3089⟩,Z4442⟩⟩,⟨⟨⟨Z194,(R (R (R Z4812 u63 63) u72 72) u127 127),Z194,Z194⟩,⟨(R u93 Z1499 93),Z5675,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u113 Z2513 113),(R (R Z7056 u24 24) u75 75),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3506,(R (R (R Z7711 u40 40) u64 64) u92 92),Z3506,Z3506⟩⟩,⟨⟨(R (R u14 (R Z695 u13 13) 14) u16 16),Z5217,(R (R u14 (R Z695 u13 13) 14) u16 16),(R (R u14 (R Z695 u13 13) 14) u16 16)⟩,⟨Z1756,(R Z6054 u24 24),Z1756,Z1756⟩,⟨(R u113 Z2708 113),(R (R (R Z7240 u40 40) u74 74) u92 92),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3761⟩,⟨⟨(R u93 Z1077 93),Z5360,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R (R Z2078 u72 72) u103 103),(R (R Z6402 u24 24) u83 83),(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨Z2979,(R (R (R Z7376 u40 40) u64 64) u75 75),Z2979,Z2979⟩,Z4214⟩,⟨⟨Z1317,Z5527,Z1317,Z1317⟩,⟨(R u45 (R Z2312 u13 13) 45),Z6578,(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩,⟨Z3197,(R (R Z7589 u40 40) u83 83),Z3197,Z3197⟩,Z4542⟩⟩,⟨⟨⟨Z283,(R Z4842 u72 72),Z283,Z283⟩,⟨(R u93 Z1533 93),Z5722,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u49 Z2529 49),(R Z7126 u92 92),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3581,(R Z7745 u40 40),Z3581,Z3581⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5247,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1815,(R Z6168 u64 64),Z1815,Z1815⟩,⟨Z2778,(R Z7280 u74 74),Z2778,Z2778⟩,Z3830⟩,⟨⟨Z1133,(R (R Z5402 u63 63) u127 127),Z1133,Z1133⟩,⟨Z2146,(R (R Z6448 u64 64) u83 83),Z2146,Z2146⟩,⟨Z2998,(R Z7502 u24 24),Z2998,Z2998⟩,Z4278⟩,⟨⟨Z1368,(R (R Z5558 u63 63) u127 127),Z1368,Z1368⟩,⟨Z2329,Z6660,Z2329,Z2329⟩,⟨(R (R Z3315 u120 120) u127 127),(R Z7630 u83 83),(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩,(R (R Z4618 u63 63) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z4662,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1383,Z5572,Z1383,Z1383⟩,⟨(R u45 Z2334 45),Z6674,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3320,(R (R (R Z7635 u24 24) u40 40) u92 92),Z3320,Z3320⟩⟩,⟨⟨(R (R Z299 u72 72) u78 78),(R (R (R Z4848 u63 63) u72 72) u127 127),(R (R Z299 u72 72) u78 78),(R (R Z299 u72 72) u78 78)⟩,⟨(R u29 Z1555 29),Z5736,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2550 113),(R Z7137 u40 40),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3591,(R Z7758 u64 64),Z3591,Z3591⟩⟩,⟨⟨Z894,Z5258,Z894,Z894⟩,⟨(R u44 Z1826 44),(R (R Z6184 u74 74) u83 83),(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨(R Z2783 u120 120),(R Z7290 u74 74),(R Z2783 u120 120),(R Z2783 u120 120)⟩,Z3855⟩,⟨⟨Z1139,(R (R Z5417 u63 63) u127 127),Z1139,Z1139⟩,⟨Z2156,(R Z6458 u24 24),Z2156,Z2156⟩,⟨Z3023,(R Z7508 u24 24),Z3023,Z3023⟩,Z4306⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4769 u72 72),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1431,Z5603,Z1431,Z1431⟩,⟨(R u45 Z2386 45),(R (R Z6970 u64 64) u83 83),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3399,(R (R Z7663 u24 24) u40 40),Z3399,Z3399⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),(R Z4886 u72 72),(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R Z5782 u63 63) u127 127),(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨(R u49 Z2591 49),(R (R Z7203 u24 24) u74 74),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3642,(R Z7790 u64 64),Z3642,Z3642⟩⟩,⟨⟨Z932,Z5300,Z932,Z932⟩,⟨(R Z1920 u103 103),(R (R Z6248 u24 24) u75 75),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u49 Z2895 49),(R (R Z7326 u75 75) u83 83),(R u49 Z2895 49),(R u49 Z2895 49)⟩,(R Z3988 u72 72)⟩,⟨⟨Z1184,Z5449,Z1184,Z1184⟩,⟨Z2232,(R Z6496 u92 92),Z2232,Z2232⟩,⟨(R u44 Z3060 44),Z7537,(R u44 Z3060 44),(R u44 Z3060 44)⟩,(R (R Z4366 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4796 u72 72),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u93 Z1488 93),(R (R Z5646 u63 63) u127 127),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u49 Z2493 49),(R (R Z7015 u40 40) u64 64),(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3464,(R (R Z7696 u64 64) u92 92),Z3464,Z3464⟩⟩,⟨⟨(R Z483 u12 12),Z5198,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5846 u63 63) u127 127),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2668,(R (R (R Z7226 u64 64) u74 74) u83 83),Z2668,Z2668⟩,⟨Z3726,Z7840,Z3726,Z3726⟩⟩,⟨⟨(R (R Z1015 u4 4) u24 24),Z5341,(R (R Z1015 u4 4) u24 24),(R (R Z1015 u4 4) u24 24)⟩,⟨Z1971,Z6362,Z1971,Z1971⟩,⟨Z2959,(R (R Z7354 u40 40) u75 75),Z2959,Z2959⟩,(R (R (R Z4045 u63 63) u72 72) u127 127)⟩,⟨⟨(R u29 Z1255 29),Z5500,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u44 Z2259 44),(R Z6538 u40 40),(R u44 Z2259 44),(R u44 Z2259 44)⟩,⟨(R (R Z3104 u92 92) u108 108),(R (R Z7575 u24 24) u83 83),(R (R Z3104 u92 92) u108 108),(R (R Z3104 u92 92) u108 108)⟩,(R (R Z4466 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z4823 u72 72),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u29 Z1504 29),(R (R Z5692 u63 63) u127 127),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u113 Z2518 113),(R Z7087 u40 40),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3531,(R (R Z7726 u64 64) u92 92),Z3531,Z3531⟩⟩,⟨⟨(R Z750 u13 13),Z5228,(R Z750 u13 13),(R Z750 u13 13)⟩,⟨Z1763,(R Z6100 u64 64),Z1763,Z1763⟩,⟨Z2734,(R Z7248 u74 74),Z2734,Z2734⟩,Z3767⟩,⟨⟨Z1114,(R (R Z5372 u63 63) u127 127),Z1114,Z1114⟩,⟨(R u45 Z2084 45),(R Z6412 u83 83),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2986,(R Z7390 u75 75),Z2986,Z2986⟩,Z4246⟩,⟨⟨Z1328,Z5535,Z1328,Z1328⟩,⟨(R u109 Z2317 109),Z6596,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3206,(R Z7602 u83 83),Z3206,Z3206⟩,Z4556⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4672 u63 63) u127 127),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R (R Z1410 u75 75) u83 83) u92 92),(R (R Z5580 u63 63) u127 127),(R (R (R Z1410 u75 75) u83 83) u92 92),(R (R (R Z1410 u75 75) u83 83) u92 92)⟩,⟨(R u45 (R u14 Z2338 14) 45),(R Z6712 u64 64),(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,⟨Z3326,(R (R Z7641 u24 24) u92 92),Z3326,Z3326⟩⟩,⟨⟨(R u39 Z307 39),(R Z4856 u72 72),(R u39 Z307 39),(R u39 Z307 39)⟩,⟨(R u29 Z1567 29),Z5745,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2554 113),(R Z7148 u40 40),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3614,(R Z7768 u64 64),Z3614,Z3614⟩⟩,⟨⟨Z905,Z5265,Z905,Z905⟩,⟨Z1850,(R Z6200 u74 74),Z1850,Z1850⟩,⟨(R u56 (R u39 Z2793 39) 56),(R (R Z7309 u75 75) u92 92),(R u56 (R u39 Z2793 39) 56),(R u56 (R u39 Z2793 39) 56)⟩,Z3866⟩,⟨⟨Z1144,Z5426,Z1144,Z1144⟩,⟨(R (R Z2184 u74 74) u108 108),(R Z6470 u24 24),(R (R Z2184 u74 74) u108 108),(R (R Z2184 u74 74) u108 108)⟩,⟨Z3033,(R Z7513 u92 92),Z3033,Z3033⟩,Z4318⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4777 u72 72),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1438 u12 12),Z5610,(R Z1438 u12 12),(R Z1438 u12 12)⟩,⟨(R u109 Z2412 109),(R (R Z6981 u24 24) u64 64),(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3427,(R Z7679 u24 24),Z3427,Z3427⟩⟩,⟨⟨(R (R (R Z377 u16 16) u24 24) u40 40),(R Z4891 u72 72),(R (R (R Z377 u16 16) u24 24) u40 40),(R (R (R Z377 u16 16) u24 24) u40 40)⟩,⟨(R u80 Z1646 80),Z5799,(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R u113 Z2612 113),(R Z7209 u74 74),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3651,(R Z7803 u40 40),Z3651,Z3651⟩⟩,⟨⟨Z945,(R (R Z5306 u63 63) u127 127),Z945,Z945⟩,⟨(R Z1945 u40 40),(R Z6260 u75 75),(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R u113 Z2927 113),(R (R Z7334 u24 24) u75 75),(R u113 Z2927 113),(R u113 Z2927 113)⟩,(R Z4002 u72 72)⟩,⟨⟨Z1198,Z5458,Z1198,Z1198⟩,⟨(R (R Z2239 u75 75) u108 108),(R (R Z6504 u40 40) u92 92),(R (R Z2239 u75 75) u108 108),(R (R Z2239 u75 75) u108 108)⟩,⟨Z3067,(R Z7544 u40 40),Z3067,Z3067⟩,Z4412⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4802 u72 72),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u93 Z1492 93),Z5658,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u113 Z2506 113),(R Z7036 u64 64),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3493,(R Z7703 u92 92),Z3493,Z3493⟩⟩,⟨⟨(R Z536 u12 12),(R (R Z5207 u63 63) u127 127),(R Z536 u12 12),(R Z536 u12 12)⟩,⟨Z1733,(R (R Z5861 u63 63) u127 127),Z1733,Z1733⟩,⟨(R Z2675 u120 120),(R (R Z7232 u24 24) u74 74),(R Z2675 u120 120),(R Z2675 u120 120)⟩,⟨Z3733,Z7846,Z3733,Z3733⟩⟩,⟨⟨(R u68 Z1034 68),Z5349,(R u68 Z1034 68),(R u68 Z1034 68)⟩,⟨Z1975,Z6378,Z1975,Z1975⟩,⟨Z2965,(R (R Z7362 u40 40) u75 75),Z2965,Z2965⟩,Z4190⟩,⟨⟨(R u93 Z1292 93),(R (R Z5508 u63 63) u127 127),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u44 (R Z2267 u12 12) 44),Z6550,(R u44 (R Z2267 u12 12) 44),(R u44 (R Z2267 u12 12) 44)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z7579 u83 83) u92 92),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩,Z4492⟩⟩,⟨⟨⟨Z247,(R Z4828 u72 72),Z247,Z247⟩,⟨(R u29 (R u14 Z1508 14) 29),(R (R Z5706 u63 63) u127 127),(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨Z2522,(R (R Z7099 u40 40) u83 83),Z2522,Z2522⟩,⟨Z3542,(R (R Z7732 u64 64) u92 92),Z3542,Z3542⟩⟩,⟨⟨(R u80 (R u76 Z810 76) 80),Z5233,(R u80 (R u76 Z810 76) 80),(R u80 (R u76 Z810 76) 80)⟩,⟨Z1789,(R Z6122 u24 24),Z1789,Z1789⟩,⟨(R u56 Z2749 56),(R (R Z7256 u64 64) u74 74),(R u56 Z2749 56),(R u56 Z2749 56)⟩,Z3794⟩,⟨⟨(R Z1119 u24 24),Z5383,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R u109 Z2116 109),(R Z6426 u83 83),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2990,(R Z7491 u83 83),Z2990,Z2990⟩,Z4254⟩,⟨⟨(R (R Z1354 u74 74) u92 92),Z5544,(R (R Z1354 u74 74) u92 92),(R (R Z1354 u74 74) u92 92)⟩,⟨(R u109 Z2321 109),(R Z6610 u40 40),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3302,(R (R Z7607 u40 40) u83 83),Z3302,Z3302⟩,(R (R Z4588 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4706 u63 63) u127 127),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1415,Z5589,Z1415,Z1415⟩,⟨(R u109 Z2358 109),(R Z6922 u75 75),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3335,(R Z7646 u24 24),Z3335,Z3335⟩⟩,⟨⟨(R u39 Z315 39),(R Z4862 u72 72),(R u39 Z315 39),(R u39 Z315 39)⟩,⟨(R u93 Z1590 93),(R (R Z5752 u63 63) u127 127),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2558 113),(R Z7172 u64 64),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3618,(R Z7773 u40 40),Z3618,Z3618⟩⟩,⟨⟨Z920,Z5278,Z920,Z920⟩,⟨(R u68 Z1857 68),(R Z6224 u74 74),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R (R Z2835 u120 120) u127 127),(R Z7314 u75 75),(R (R Z2835 u120 120) u127 127),(R (R Z2835 u120 120) u127 127)⟩,Z3875⟩,⟨⟨Z1148,Z5432,Z1148,Z1148⟩,⟨(R (R Z2188 u74 74) u108 108),(R Z6478 u24 24),(R (R Z2188 u74 74) u108 108),(R (R Z2188 u74 74) u108 108)⟩,⟨Z3045,Z7522,Z3045,Z3045⟩,Z4332⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z4782 u72 72),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u29 Z1472 29),Z5622,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u80 Z2470 80),Z6992,(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨Z3452,(R (R Z7686 u24 24) u64 64),Z3452,Z3452⟩⟩,⟨⟨(R u1 Z408 1),(R Z4896 u72 72),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1659,(R (R Z5806 u63 63) u127 127),Z1659,Z1659⟩,⟨Z2628,(R (R (R Z7215 u24 24) u74 74) u83 83),Z2628,Z2628⟩,⟨Z3677,(R (R Z7807 u40 40) u64 64),Z3677,Z3677⟩⟩,⟨⟨Z960,Z5322,Z960,Z960⟩,⟨Z1953,(R Z6288 u75 75),Z1953,Z1953⟩,⟨(R u113 Z2939 113),(R (R (R Z7342 u24 24) u64 64) u75 75),(R u113 Z2939 113),(R u113 Z2939 113)⟩,(R Z4016 u72 72)⟩,⟨⟨Z1229,(R (R Z5472 u63 63) u127 127),Z1229,Z1229⟩,⟨(R u44 Z2244 44),(R Z6516 u92 92),(R u44 Z2244 44),(R u44 Z2244 44)⟩,⟨Z3079,Z7559,Z3079,Z3079⟩,Z4426⟩⟩,⟨⟨⟨(R u76 (R u68 Z182 68) 76),(R Z4808 u72 72),(R u76 (R u68 Z182 68) 76),(R u76 (R u68 Z182 68) 76)⟩,⟨(R u93 Z1496 93),Z5669,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u113 Z2510 113),(R (R Z7045 u40 40) u74 74),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3500,(R (R Z7708 u40 40) u92 92),Z3500,Z3500⟩⟩,⟨⟨(R (R u14 (R Z692 u13 13) 14) u16 16),Z5213,(R (R u14 (R Z692 u13 13) 14) u16 16),(R (R u14 (R Z692 u13 13) 14) u16 16)⟩,⟨Z1749,(R (R Z5872 u63 63) u127 127),Z1749,Z1749⟩,⟨(R Z2679 u120 120),(R (R (R Z7237 u24 24) u64 64) u74 74),(R Z2679 u120 120),(R Z2679 u120 120)⟩,Z3756⟩,⟨⟨Z1065,Z5354,Z1065,Z1065⟩,⟨(R (R u39 Z2001 39) u40 40),Z6396,(R (R u39 Z2001 39) u40 40),(R (R u39 Z2001 39) u40 40)⟩,⟨Z2973,(R (R Z7369 u64 64) u75 75),Z2973,Z2973⟩,Z4202⟩,⟨⟨Z1307,(R (R Z5520 u63 63) u127 127),Z1307,Z1307⟩,⟨(R u45 Z2300 45),(R Z6568 u64 64),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R Z3182 u64 64),(R (R Z7585 u83 83) u92 92),(R Z3182 u64 64),(R Z3182 u64 64)⟩,Z4518⟩⟩,⟨⟨⟨(R u14 Z262 14),(R Z4836 u72 72),(R u14 Z262 14),(R u14 Z262 14)⟩,⟨(R u93 Z1528 93),Z5718,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u49 Z2526 49),(R Z7114 u24 24),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3566,(R Z7742 u40 40),Z3566,Z3566⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5244,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1812 u103 103),Z6148,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨Z2769,(R (R Z7266 u40 40) u74 74),Z2769,Z2769⟩,Z3823⟩,⟨⟨Z1127,Z5398,Z1127,Z1127⟩,⟨Z2133,(R Z6440 u83 83),Z2133,Z2133⟩,⟨Z2995,(R Z7498 u83 83),Z2995,Z2995⟩,Z4266⟩,⟨⟨(R Z1358 u74 74),Z5552,(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨(R u109 Z2325 109),(R Z6624 u40 40),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R (R Z3312 u120 120) u127 127),(R Z7625 u83 83),(R (R Z3312 u120 120) u127 127),(R (R Z3312 u120 120) u127 127)⟩,Z4604⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z4726 u63 63) u127 127),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1422,(R (R Z5597 u63 63) u127 127),Z1422,Z1422⟩,⟨(R Z2381 u78 78),(R Z6958 u64 64),(R Z2381 u78 78),(R Z2381 u78 78)⟩,⟨Z3372,(R Z7658 u24 24),Z3372,Z3372⟩⟩,⟨⟨Z343,(R Z4871 u72 72),Z343,Z343⟩,⟨(R (R Z1627 u16 16) u24 24),Z5772,(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u49 Z2579 49),(R (R Z7179 u74 74) u75 75),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3633,Z7784,Z3633,Z3633⟩⟩,⟨⟨Z926,Z5292,Z926,Z926⟩,⟨(R u45 (R u39 Z1873 39) 45),(R Z6240 u75 75),(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨(R u56 Z2841 56),(R (R (R Z7321 u75 75) u83 83) u92 92),(R u56 Z2841 56),(R u56 Z2841 56)⟩,Z3879⟩,⟨⟨(R Z1171 u24 24),Z5441,(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨(R u44 Z2198 44),(R Z6486 u24 24),(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨(R Z3050 u127 127),(R Z7530 u64 64),(R Z3050 u127 127),(R Z3050 u127 127)⟩,Z4350⟩⟩,⟨⟨⟨Z88,(R Z4788 u72 72),Z88,Z88⟩,⟨(R u93 Z1484 93),Z5638,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u80 Z2481 80),(R Z7001 u40 40),(R u80 Z2481 80),(R u80 Z2481 80)⟩,⟨Z3458,(R Z7691 u92 92),Z3458,Z3458⟩⟩,⟨⟨(R u14 Z465 14),(R (R (R Z4903 u63 63) u72 72) u127 127),(R u14 Z465 14),(R u14 Z465 14)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5838,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u56 Z2647 56),(R (R Z7221 u74 74) u83 83),(R u56 Z2647 56),(R u56 Z2647 56)⟩,⟨Z3688,(R (R Z7816 u40 40) u64 64),Z3688,Z3688⟩⟩,⟨⟨Z993,Z5335,Z993,Z993⟩,⟨Z1965,(R Z6354 u24 24),Z1965,Z1965⟩,⟨Z2950,(R (R Z7347 u75 75) u92 92),Z2950,Z2950⟩,(R Z4038 u72 72)⟩,⟨⟨(R (R Z1251 u72 72) u120 120),(R (R Z5480 u63 63) u127 127),(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,⟨(R u44 Z2250 44),(R Z6528 u92 92),(R u44 Z2250 44),(R u44 Z2250 44)⟩,⟨(R Z3099 u108 108),(R Z7566 u64 64),(R Z3099 u108 108),(R Z3099 u108 108)⟩,Z4444⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z4813 u72 72),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1500,Z5677,Z1500,Z1500⟩,⟨(R u113 Z2514 113),(R Z7059 u75 75),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3512,(R Z7720 u92 92),Z3512,Z3512⟩⟩,⟨⟨Z724,Z5219,Z724,Z724⟩,⟨Z1759,(R Z6056 u24 24),Z1759,Z1759⟩,⟨(R u113 Z2713 113),(R (R Z7244 u74 74) u92 92),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3762⟩,⟨⟨(R u93 Z1082 93),(R (R Z5362 u63 63) u127 127),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R (R (R Z2079 u72 72) u103 103) u120 120),(R (R Z6404 u24 24) u83 83),(R (R (R Z2079 u72 72) u103 103) u120 120),(R (R (R Z2079 u72 72) u103 103) u120 120)⟩,⟨Z2982,(R Z7383 u75 75),Z2982,Z2982⟩,Z4220⟩,⟨⟨Z1321,Z5529,Z1321,Z1321⟩,⟨(R u109 Z2313 109),Z6580,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3198,(R Z7591 u83 83),Z3198,Z3198⟩,Z4546⟩⟩,⟨⟨⟨Z292,(R Z4843 u72 72),Z292,Z292⟩,⟨(R u93 Z1535 93),(R (R Z5724 u63 63) u127 127),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u49 Z2530 49),(R (R Z7127 u64 64) u92 92),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3582,(R Z7746 u40 40),Z3582,Z3582⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5252,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1817 u103 103),(R (R Z6172 u74 74) u75 75),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2779,(R (R Z7282 u64 64) u74 74),Z2779,Z2779⟩,Z3831⟩,⟨⟨Z1134,Z5409,Z1134,Z1134⟩,⟨(R u44 Z2149 44),(R (R Z6450 u24 24) u92 92),(R u44 Z2149 44),(R u44 Z2149 44)⟩,⟨Z2999,(R Z7503 u24 24),Z2999,Z2999⟩,Z4286⟩,⟨⟨Z1369,Z5567,Z1369,Z1369⟩,⟨(R u45 Z2330 45),Z6664,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R Z3316 u120 120),(R (R Z7631 u64 64) u83 83),(R Z3316 u120 120),(R Z3316 u120 120)⟩,(R (R Z4620 u63 63) u127 127)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26866 ok26866)
