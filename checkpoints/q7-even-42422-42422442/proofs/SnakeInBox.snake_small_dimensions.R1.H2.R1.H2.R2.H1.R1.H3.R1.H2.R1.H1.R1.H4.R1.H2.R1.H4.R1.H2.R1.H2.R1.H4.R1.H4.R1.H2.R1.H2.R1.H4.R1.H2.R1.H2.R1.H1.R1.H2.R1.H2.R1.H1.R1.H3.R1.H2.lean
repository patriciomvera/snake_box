import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1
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
private def s34401 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3277175) (lf 57349) (lf 57349)) (node (lf 1044928033423917192) (lf 9371720695450234617886) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 7583965201) (lf 1130481580922486792) (lf 7583965201) (lf 7583965201)) (node (lf 66528305913909) (lf 792714907807285262) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 11342520455) (lf 92366493253667) (lf 11342520455) (lf 11342520455)) (node (lf 8781505959783715651726) (lf 9371756729744811786280) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1558312547588390986) (lf 1130538756333289492) (lf 1558312547588390986) (lf 1558312547588390986)) (node (lf 8121147497) (lf 936845489583292438) (lf 8121147497) (lf 8121147497))) (node (node (lf 7748434236364146507923) (lf 1008922875703066708) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 8120606761) (lf 9298167914032467279916) (lf 8120606761) (lf 8120606761)) (node (lf 1876069) (lf 1062957274601717828) (lf 1876069) (lf 1876069)) (node (lf 3195139) (lf 1153035864956862502) (lf 3195139) (lf 3195139))) (node (node (lf 417827) (lf 95665028186128) (lf 417827) (lf 417827)) (node (lf 1892553) (lf 1135006070466281524) (lf 1892553) (lf 1892553)) (node (lf 7449976939) (lf 936845488643768328) (lf 7449976939) (lf 7449976939)) (node (lf 3359035) (lf 9076897092324469669996) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1089541) (lf 98966985793588) (lf 1089541) (lf 1089541)) (node (lf 59926403915789) (lf 7379517371482252951582) (lf 59926403915789) (lf 59926403915789)) (node (lf 1089988771796639890) (lf 1062934733338279944) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 136905641205973) (lf 7674728318260832927758) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 106507) (lf 1144008874291871788) (lf 106507) (lf 106507)) (node (lf 16308953267) (lf 9150539916047970631720) (lf 16308953267) (lf 16308953267)) (node (lf 15101305045) (lf 1130494776941264932) (lf 15101305045) (lf 15101305045)) (node (lf 1024123) (lf 8560036937906308562980) (lf 1024123) (lf 1024123))) (node (node (lf 47830836371475) (lf 136350381572208) (lf 47830836371475) (lf 47830836371475)) (node (lf 2056383) (lf 9150404811357684154414) (lf 2056383) (lf 2056383)) (node (lf 15906676933) (lf 1130533264412213352) (lf 15906676933) (lf 15906676933)) (node (lf 3162383) (lf 140751448440912) (lf 3162383) (lf 3162383))) (node (node (lf 125906229469349) (lf 100063074762768) (lf 125906229469349) (lf 125906229469349)) (node (lf 7047028745) (lf 9150593966940080570422) (lf 7047028745) (lf 7047028745)) (node (lf 8389501029) (lf 8707908112678497615880) (lf 8389501029) (lf 8389501029)) (lf 3391821))) (node (node (node (lf 11074117765) (lf 10939662352) (lf 11074117765) (lf 11074117765)) (node (lf 6936768500368374268044) (lf 963857189192777758) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1098999269653250196) (lf 1130517865075179532) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 66528440148023) (lf 8781388850795878055956) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 25840603766799) (lf 963869287243235380) (lf 25840603766799) (lf 25840603766799)) (node (lf 1098981675319574692) (lf 7822203208151649861676) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 14967038111) (lf 140754334023716) (lf 14967038111) (lf 14967038111)) (node (lf 139104664527037) (lf 9002893903664964468772) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 100615985488019) (lf 86868935032848) (lf 100615985488019) (lf 100615985488019)) (node (lf 1040447) (lf 1116988373153480750) (lf 1040447) (lf 1040447)) (node (lf 15638257831) (lf 1130538762373087342) (lf 15638257831) (lf 15638257831)) (node (lf 3375389) (lf 9076734940747651481668) (lf 3375389) (lf 3375389))) (node (node (lf 100616656707719) (lf 1144030862041055248) (lf 100616656707719) (lf 100616656707719)) (node (lf 15772246155) (lf 9298276015816687157320) (lf 15772246155) (lf 15772246155)) (node (lf 69826438291503) (lf 8559955859918876213260) (lf 69826438291503) (lf 69826438291503)) (lf 3318163))) (node (node (node (lf 10134610055) (lf 954852741804097566) (lf 10134610055) (lf 10134610055)) (node (lf 97318524510375) (lf 8264916056523206393896) (lf 97318524510375) (lf 97318524510375)) (node (lf 8120885333) (lf 1130533258372415502) (lf 8120885333) (lf 8120885333)) (node (lf 140204310421719) (lf 8707908119275567382548) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 9346855575561) (lf 100066497790006) (lf 9346855575561) (lf 9346855575561)) (node (lf 105015642742935) (lf 7822320301741961707564) (lf 105015642742935) (lf 105015642742935)) (node (lf 827459) (lf 138002669371472) (lf 827459) (lf 827459)) (node (lf 9445881521099734106334) (lf 9076870031144286797860) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 19059081228) (lf 810742494416699408) (lf 19059081228) (lf 19059081228)) (node (lf 614467) (lf 900818889037381684) (lf 614467) (lf 614467)) (node (lf 108807456308923179341512744) (lf 1153002877594271752) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3211559) (lf 1153051260938453072) (lf 3211559) (lf 3211559))) (node (node (lf 7046766629) (lf 6641584558137745408030) (lf 7046766629) (lf 7046766629)) (node (lf 1958097) (lf 1117010363386036310) (lf 1958097) (lf 1958097)) (node (lf 13577312605488510992464) (lf 936845488912203788) (lf 13577312605488510992464) (lf 13577312605488510992464)) (lf 3342697)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3219847) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 3154485291) (lf 8264925058224903012382) (lf 3154485291) (lf 3154485291)) (node (lf 62128917192721) (lf 738675560167014408) (lf 62128917192721) (lf 62128917192721)) (node (lf 112434676557187077582258228) (lf 6125057700878335901710) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 13490266249) (lf 1116985077504344104) (lf 13490266249) (lf 13490266249)) (node (lf 97318457409704) (lf 8264961092519480180776) (lf 97318457409704) (lf 97318457409704)) (node (lf 2056413) (lf 96767426347030) (lf 2056413) (lf 2056413)) (node (lf 8121131113) (lf 7674728322658879438870) (lf 8121131113) (lf 8121131113))) (node (node (lf 3556941829) (lf 1135023662652096579) (lf 3556941829) (lf 3556941829)) (node (lf 516139) (lf 6715425586424339398702) (lf 516139) (lf 516139)) (node (lf 7047258149) (lf 1130538759554515012) (lf 7047258149) (lf 7047258149)) (node (lf 3293443) (lf 1153051258119880742) (lf 3293443) (lf 3293443))) (node (node (lf 1466531) (lf 819754091852234768) (lf 1466531) (lf 1466531)) (node (lf 1761415) (lf 900819988549009462) (lf 1761415) (lf 1761415)) (node (lf 15906726059) (lf 1098975075229401096) (lf 15906726059) (lf 15906726059)) (node (lf 3350935) (lf 1153056760912593012) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4630585349) (lf 95668450738192) (lf 4630585349) (lf 4630585349)) (node (lf 130304007577771) (lf 9297978755151535980574) (lf 130304007577771) (lf 130304007577771)) (node (lf 7852433429) (lf 1130538755527983112) (lf 7852433429) (lf 7852433429)) (node (lf 139104664461493) (lf 1153035863346249742) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 106501) (lf 819750794189783086) (lf 106501) (lf 106501)) (node (lf 3557187621) (lf 1008898683024703528) (lf 3557187621) (lf 3557187621)) (node (lf 1826911) (lf 882795697320525860) (lf 1826911) (lf 1826911)) (node (lf 2072827) (lf 1153012775078117412) (lf 2072827) (lf 2072827))) (node (node (lf 10256777031044682629126) (lf 139646433361987) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 1400987) (lf 8265042160611307880494) (lf 1400987) (lf 1400987)) (node (lf 15369543845) (lf 140753058881640) (lf 15369543845) (lf 15369543845)) (node (lf 3408145) (lf 1108013063494090856) (lf 3408145) (lf 3408145))) (node (node (lf 8412526040113757855906) (lf 954873077803057168) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 15638077641) (lf 1135007169977909302) (lf 15638077641) (lf 15638077641)) (node (lf 139104127590573) (lf 1153051256106614792) (lf 139104127590573) (lf 139104127590573)) (lf 3178833))) (node (node (node (lf 13221798021) (lf 138549404860432) (lf 13221798021) (lf 13221798021)) (node (lf 8707709974640019669132) (lf 9150593953745941037086) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 6376054807) (lf 1130533258238197772) (lf 6376054807) (lf 6376054807)) (node (lf 113039213253971786519461942) (lf 1153012774004375572) (lf 113039213253971786519461942) (lf 113039213253971786519461942))) (node (node (lf 9961376916589078724614) (lf 98966986162228) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 1098981675319459988) (lf 9297942734051098345516) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 1843297) (lf 1130517866820010022) (lf 1843297) (lf 1843297)) (node (lf 9445872513899808129212) (lf 8707800041680603316260) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 7896026205551422750854) (lf 774711497837576208) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 4228243487) (lf 9372062977818008420398) (lf 4228243487) (lf 4228243487)) (node (lf 2023655) (lf 140754334695542) (lf 2023655) (lf 2023655)) (node (lf 3522845) (lf 9003074065242245660740) (lf 3522845) (lf 3522845))) (node (node (lf 8486322024707362447522) (lf 1135024762163740688) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 7315480589) (lf 9150593983432754987092) (lf 7315480589) (lf 7315480589)) (node (lf 140203773485231) (lf 7674521151578461880332) (lf 140203773485231) (lf 140203773485231)) (lf 3490145))) (node (node (node (lf 1237127) (lf 1116982328389730334) (lf 1237127) (lf 1237127)) (node (lf 97318524477583) (lf 6715398561528040243240) (lf 97318524477583) (lf 97318524477583)) (node (lf 6510256201) (lf 1130485979774369812) (lf 6510256201) (lf 6510256201)) (node (lf 140204310323383) (lf 6125057705276382412822) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 1224988445433233416) (lf 1135007172595253302) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 855784546461073558) (lf 9371846803936382615596) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 106994141370981130044981282) (lf 138004548419692) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 9408965512754617893054) (lf 1044931881714122790) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 1288063580368977934) (lf 963864884028997648) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 4899512325) (lf 8265096207105371308084) (lf 4899512325) (lf 4899512325)) (node (lf 136904835915977) (lf 6125057697579801018376) (lf 136904835915977) (lf 136904835915977)) (node (lf 3326247) (lf 1153055658985029712) (lf 3326247) (lf 3326247))) (node (node (lf 92919941079177) (lf 8264898036627138740254) (lf 92919941079177) (lf 92919941079177)) (node (lf 1663119) (lf 9372081014206750490710) (lf 1663119) (lf 1663119)) (node (lf 7986913395) (lf 140749300662284) (lf 7986913395) (lf 7986913395)) (lf 3285391)))) (node (node (node (node (lf 1335429) (lf 3473789) (lf 1335429) (lf 1335429)) (node (lf 11611234443) (lf 6715425577628246376478) (lf 11611234443) (lf 11611234443)) (node (lf 1728595) (lf 96767426232328) (lf 1728595) (lf 1728595)) (node (lf 136905641320661) (lf 8560027918612425900046) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 9597722763) (lf 810742501865848876) (lf 9597722763) (lf 9597722763)) (node (lf 1466419) (lf 9371765736944066543656) (lf 1466419) (lf 1466419)) (node (lf 2056415) (lf 1130531059885998102) (lf 2056415) (lf 2056415)) (node (lf 136905775554793) (lf 8707908120375079010326) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 14295408787) (lf 1135024764781297750) (lf 14295408787) (lf 14295408787)) (node (lf 1564861) (lf 9150395804158429397038) (lf 1564861) (lf 1564861)) (node (lf 7852564549) (lf 1044949473161969744) (lf 7852564549) (lf 7852564549)) (node (lf 3514795) (lf 1062957276011003972) (lf 3514795) (lf 3514795))) (node (node (lf 88255274414894044227608610) (lf 1008905279020367888) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 57729796874309) (lf 954863184077553718) (lf 57729796874309) (lf 57729796874309)) (node (lf 9224444023324234301610) (lf 8707745983091911983112) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3506497))) (node (node (node (lf 2483200005) (lf 109962102112272) (lf 2483200005) (lf 2483200005)) (node (lf 130304007577765) (lf 9150485867354883948574) (lf 130304007577765) (lf 130304007577765)) (node (lf 134705007206597) (lf 698139315498287116) (lf 134705007206597) (lf 134705007206597)) (node (lf 9298276040563618513076) (lf 6051207677487115059220) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 94567463469188) (lf 963865983540813870) (lf 94567463469188) (lf 94567463469188)) (node (lf 7852171285) (lf 1116985074618597416) (lf 7852171285) (lf 7852171285)) (node (lf 8523604055) (lf 1130517866685792292) (lf 8523604055) (lf 8523604055)) (node (lf 2072701) (lf 1062946280089419812) (lf 2072701) (lf 2072701))) (node (node (lf 10671546515) (lf 756691601501437968) (lf 10671546515) (lf 10671546515)) (node (lf 12685058221) (lf 9371900848231422787630) (lf 12685058221) (lf 12685058221)) (node (lf 7986815079) (lf 1130534364192292972) (lf 7986815079) (lf 7986815079)) (node (lf 3277077) (lf 1108015262517346412) (lf 3277077) (lf 3277077))) (node (node (lf 1368103) (lf 1117002666804314128) (lf 1368103) (lf 1368103)) (node (lf 114912455598217) (lf 963880278936961096) (lf 114912455598217) (lf 114912455598217)) (node (lf 138554371817644) (lf 6051171644292049518604) (lf 138554371817644) (lf 138554371817644)) (lf 3178841))) (node (node (node (lf 1543577607) (lf 139646432993296) (lf 1543577607) (lf 1543577607)) (node (lf 61026049810447) (lf 1134993975838375966) (lf 61026049810447) (lf 61026049810447)) (node (lf 14430134423) (lf 1130493675953225742) (lf 14430134423) (lf 14430134423)) (node (lf 136905775538391) (lf 1062946279015677972) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 96217938911371) (lf 1144013272338382900) (lf 96217938911371) (lf 96217938911371)) (node (lf 7986405415) (lf 8264952087519248678956) (lf 7986405415) (lf 7986405415)) (node (lf 141302345474257) (lf 1130533259983028262) (lf 141302345474257) (lf 141302345474257)) (node (lf 14093884496544902398014) (lf 1153035864822644772) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 1220745) (lf 900812289282998288) (lf 1220745) (lf 1220745)) (node (lf 12819292319) (lf 7896026217641687826484) (lf 12819292319) (lf 12819292319)) (node (lf 66528037642343) (lf 9076428662987640897544) (lf 66528037642343) (lf 66528037642343)) (node (lf 3490079) (lf 1153055658179723332) (lf 3490079) (lf 3490079))) (node (node (lf 1384489) (lf 1135030259721961488) (lf 1384489) (lf 1384489)) (node (lf 7315431437) (lf 1144030862041284692) (lf 7315431437) (lf 7315431437)) (node (lf 16040911023) (lf 7231862344203410636812) (lf 16040911023) (lf 16040911023)) (lf 3228003))) (node (node (node (lf 40133315338245) (lf 783718705078321192) (lf 40133315338245) (lf 40133315338245)) (node (lf 96218744414351) (lf 9371729708147047514152) (lf 96218744414351) (lf 96218744414351)) (node (lf 12691900407449786155080) (lf 96767426330644) (lf 12691900407449786155080) (lf 12691900407449786155080)) (node (lf 9372063017957968363702) (lf 8560027923010472411158) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 1204243) (lf 109958679560259) (lf 1204243) (lf 1204243)) (node (lf 1107989974220062870) (lf 9150539918246993887276) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1876131) (lf 138005085290612) (lf 1876131) (lf 1876131)) (node (lf 141304224751841) (lf 7674728331454972461094) (lf 141304224751841) (lf 141304224751841))) (node (node (lf 14966579351) (lf 1135001672419213328) (lf 14966579351) (lf 14966579351)) (node (lf 125907571875973) (lf 8265105214304626065460) (lf 125907571875973) (lf 125907571875973)) (node (lf 128108474212521) (lf 8707601867903835865096) (lf 128108474212521) (lf 128108474212521)) (node (lf 3457325) (lf 9076861061328427384936) (lf 3457325) (lf 3457325))) (node (node (lf 128104447402121) (lf 9371702681051725103134) (lf 128104447402121) (lf 128104447402121)) (node (lf 1958031) (lf 9372063005305799114848) (lf 1958031) (lf 1958031)) (node (lf 16577880275) (lf 8707800028486463782924) (lf 16577880275) (lf 16577880275)) (lf 3482023)))) (node (node (node (node (lf 1204363) (lf 3383707) (lf 1204363) (lf 1204363)) (node (lf 15771984011) (lf 810734801861902366) (lf 15771984011) (lf 15771984011)) (node (lf 14295916691) (lf 936833943771676680) (lf 14295916691) (lf 14295916691)) (node (lf 134706483601589) (lf 936845489046421518) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 13624500363) (lf 963864884029186092) (lf 13624500363) (lf 13624500363)) (node (lf 12282405043) (lf 9150485872852442087464) (lf 12282405043) (lf 12282405043)) (node (lf 1728667) (lf 1130538756467507222) (lf 1728667) (lf 1728667)) (node (lf 140754200477940) (lf 1153052356557783062) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 14295670933) (lf 123152819290179) (lf 14295670933) (lf 14295670933)) (node (lf 2056381) (lf 7822239238048180518958) (lf 2056381) (lf 2056381)) (node (lf 16443580645) (lf 1130537660848177232) (lf 16443580645) (lf 16443580645)) (node (lf 3227913) (lf 1062963873080770640) (lf 3227913) (lf 3227913))) (node (node (lf 99517413531813) (lf 1144013269854748688) (lf 99517413531813) (lf 99517413531813)) (node (lf 57729259970569) (lf 963870383332311094) (lf 57729259970569) (lf 57729259970569)) (node (lf 7584194661) (lf 8781587002582412951560) (lf 7584194661) (lf 7584194661)) (lf 3195205))) (node (node (node (lf 10000343173) (lf 117653516083216) (lf 10000343173) (lf 10000343173)) (node (lf 103915460010125) (lf 954849989938020382) (lf 103915460010125) (lf 103915460010125)) (node (lf 990909030104334484) (lf 96767426265100) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 9298276040562678857908) (lf 792723704303091732) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 1171471) (lf 819754099167117364) (lf 1171471) (lf 1171471)) (node (lf 103915996881045) (lf 9372062974519473537064) (lf 103915996881045) (lf 103915996881045)) (node (lf 1843423) (lf 1130533259848810532) (lf 1843423) (lf 1843423)) (node (lf 141304224719085) (lf 140749300858916) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 12282224791) (lf 819741997224149008) (lf 12282224791) (lf 12282224791)) (node (lf 1564735) (lf 1008901981559586862) (lf 1564735) (lf 1564735)) (node (lf 7986798631) (lf 1108015258960576620) (lf 7986798631) (lf 7986798631)) (node (lf 3211543) (lf 140753998577782) (lf 3211543) (lf 3211543))) (node (node (lf 88859811120682653817520134) (lf 1008922871206674448) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1663051) (lf 9371954905720602493000) (lf 1663051) (lf 1663051)) (node (lf 62129856929839) (lf 6051198665889813790732) (lf 62129856929839) (lf 62129856929839)) (lf 3342681))) (node (node (node (lf 2617434119) (lf 810737553727979550) (lf 2617434119) (lf 2617434119)) (node (lf 11142328850567594852390) (lf 9372080983420424912926) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 16577650839) (lf 936833944174329870) (lf 16577650839) (lf 16577650839)) (node (lf 140204444672183) (lf 8560226080294565445652) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 10671480967) (lf 954863182198366262) (lf 10671480967) (lf 10671480967)) (node (lf 65424633159703) (lf 7822239236948668891180) (lf 65424633159703) (lf 65424633159703)) (node (lf 1153045214564942032) (lf 140754334040102) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 141304358953183) (lf 9076843009546522525732) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 1269899) (lf 1116985074618007568) (lf 1269899) (lf 1269899)) (node (lf 17114325151) (lf 9297978767246163886132) (lf 17114325151) (lf 17114325151)) (node (lf 62129453998121) (lf 9076437670186895654920) (lf 62129453998121) (lf 62129453998121)) (node (lf 3260709) (lf 9076843033735778336848) (lf 3260709) (lf 3260709))) (node (node (lf 2751782921) (lf 139646433361936) (lf 2751782921) (lf 2751782921)) (node (lf 1712331) (lf 1008923971792142422) (lf 1712331) (lf 1712331)) (node (lf 62129856946257) (lf 792724803277864972) (lf 62129856946257) (lf 62129856946257)) (lf 3211625))) (node (node (node (lf 79791760605864921497911300) (lf 900812295390167080) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 131403384938639) (lf 8264952085320225423400) (lf 131403384938639) (lf 131403384938639)) (node (lf 1549304248956272712) (lf 1130531059751780372) (lf 1549304248956272712) (lf 1549304248956272712)) (node (lf 9372058511608756486326) (lf 792724803948953622) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 14161191059) (lf 1135017065582231619) (lf 14161191059) (lf 14161191059)) (node (lf 450601) (lf 9150548925446248644652) (lf 450601) (lf 450601)) (node (lf 1990891) (lf 17181925552) (lf 1990891) (lf 1990891)) (node (lf 141304291885280) (lf 8560226090190170095654) (lf 141304291885280) (lf 141304291885280))) (node (node (lf 1335331) (lf 900815587817930768) (lf 1335331) (lf 1335331)) (node (lf 125357748953220) (lf 9150593965840568942644) (lf 125357748953220) (lf 125357748953220)) (node (lf 1049465172316979368) (lf 8560036922513145774088) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3178809) (lf 1153055660595642472) (lf 3178809) (lf 3178809))) (node (node (lf 128104984289417) (lf 8264916051025648255006) (lf 128104984289417) (lf 128104984289417)) (node (lf 7583965257) (lf 129752774959212) (lf 7583965257) (lf 7583965257)) (node (lf 2007157) (lf 8707908114877520871436) (lf 2007157) (lf 2007157)) (lf 3342709))))) (node (node (node (node (node (lf 90117) (lf 3309943) (lf 90117) (lf 90117)) (node (lf 1044931881915957384) (lf 6715398556030482104350) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 62128917192777) (lf 698139315229851656) (lf 62128917192777) (lf 62128917192777)) (node (lf 68727329169461) (lf 6051207674188580175886) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 13490004103) (lf 92369916395560) (lf 13490004103) (lf 13490004103)) (node (lf 8781505959783715618958) (lf 7379517376979811090472) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1827037) (lf 140754333892628) (lf 1827037) (lf 1827037)) (node (lf 8121147497) (lf 1044931880640380950) (lf 8121147497) (lf 8121147497))) (node (node (lf 1220629) (lf 116555749425219) (lf 1220629) (lf 1220629)) (node (lf 991273) (lf 9371954890327439704108) (lf 991273) (lf 991273)) (node (lf 7315726437) (lf 1130533261996294212) (lf 7315726437) (lf 7315726437)) (node (lf 3219847) (lf 8707908129171172032550) (lf 3219847) (lf 3219847))) (node (node (lf 1351843) (lf 1116988373152940048) (lf 1351843) (lf 1351843)) (node (lf 1646727) (lf 1144013269855240244) (lf 1646727) (lf 1646727)) (node (lf 109412288176133265261412394) (lf 1044931879700856840) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (node (lf 3391803) (lf 1153055660864077932) (lf 3391803) (lf 3391803)))) (node (node (node (lf 872488965) (lf 89620801110032) (lf 872488965) (lf 872488965)) (node (lf 1351104630041640972) (lf 8264961087021922041886) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 1744981) (lf 1130533257969762312) (lf 1744981) (lf 1744981)) (node (lf 136905641205941) (lf 1153029266276384782) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 3020038157) (lf 810743601377476654) (lf 3020038157) (lf 3020038157)) (node (lf 16308920467) (lf 9298113868637915480104) (lf 16308920467) (lf 16308920467)) (node (lf 16980386013) (lf 96768030367780) (lf 16980386013) (lf 16980386013)) (node (lf 1040507) (lf 8707610890496253411364) (lf 1040507) (lf 1040507))) (node (node (lf 30238650327047) (lf 136347495825475) (lf 30238650327047) (lf 30238650327047)) (node (lf 1466539) (lf 9297978763947629002798) (lf 1466539) (lf 1466539)) (node (lf 15906676901) (lf 1130534363923857512) (lf 15906676901) (lf 15906676901)) (node (lf 3211535) (lf 1062977067220303976) (lf 3211535) (lf 3211535))) (node (node (lf 99517413499013) (lf 1116992771199516688) (lf 99517413499013) (lf 99517413499013)) (node (lf 14027399365) (lf 9298167919530025418806) (lf 14027399365) (lf 14027399365)) (node (lf 7315693613) (lf 1153049057083326472) (lf 7315693613) (lf 7315693613)) (lf 3457357))) (node (node (node (lf 13221601413) (lf 7516741648) (lf 13221601413) (lf 13221601413)) (node (lf 8707709976289488486564) (lf 9298122870339612098590) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1761367) (lf 1044920335097200652) (lf 1761367) (lf 1761367)) (node (lf 69826975260759) (lf 9076536755975767752724) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 25840603750411) (lf 963869282075697204) (lf 25840603750411) (lf 25840603750411)) (node (lf 1098981675319574676) (lf 8264925065921484406828) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 2089183) (lf 96768164585510) (lf 2089183) (lf 2089183)) (node (lf 9445872513900345131228) (lf 9076680879959936892964) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 118209782145171) (lf 1116979577059786768) (lf 118209782145171) (lf 118209782145171)) (node (lf 4228309039) (lf 1135002771931398190) (lf 4228309039) (lf 4228309039)) (node (lf 16577847527) (lf 140754334629998) (lf 16577847527) (lf 16577847527)) (node (lf 3391773) (lf 1153035866970128452) (lf 3391773) (lf 3391773))) (node (node (lf 127005875314855) (lf 1008923970718318608) (lf 127005875314855) (lf 127005875314855)) (node (lf 5436432453) (lf 9372062992111659581512) (lf 5436432453) (lf 5436432453)) (node (lf 13503521126143666995246) (lf 8707529812508821061644) (lf 13503521126143666995246) (lf 13503521126143666995246)) (lf 3375457))) (node (node (node (lf 11208351879) (lf 963859941058854942) (lf 11208351879) (lf 11208351879)) (node (lf 97318524510351) (lf 774711502401011752) (lf 97318524510351) (lf 97318524510351)) (node (lf 6510272585) (lf 1130537656418992142) (lf 6510272585) (lf 6510272585)) (node (lf 140204310421687) (lf 1153049057888632852) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 44531361898509) (lf 100063074869302) (lf 44531361898509) (lf 44531361898509)) (node (lf 135802505322663) (lf 900814490990870572) (lf 135802505322663) (lf 135802505322663)) (node (lf 827427) (lf 127555161251944) (lf 827427) (lf 827427)) (node (lf 9445881521099734106302) (lf 1153055656032239652) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 1302559) (lf 819749693805658128) (lf 1302559) (lf 1302559)) (node (lf 680003) (lf 9150485879449511854132) (lf 680003) (lf 680003)) (node (lf 108807751456828358694338600) (lf 7674521149379438624776) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3227943) (lf 9003083079038570184784) (lf 3227943) (lf 3227943))) (node (node (lf 57727112224777) (lf 6715371534432717832222) (lf 57727112224777) (lf 57727112224777)) (node (lf 1712271) (lf 1135024762163953750) (lf 1712271) (lf 1712271)) (node (lf 1657386792662171728) (lf 1044931879969292300) (lf 1657386792662171728) (lf 1657386792662171728)) (lf 3359083)))) (node (node (node (node (lf 1106053) (lf 3375485) (lf 1106053) (lf 1106053)) (node (lf 7181033515) (lf 783713204097630238) (lf 7181033515) (lf 7181033515)) (node (lf 12396716473473078722576) (lf 1130493675550572552) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 112434528969722038816768052) (lf 792723703900438542) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 900812293645844612) (lf 1134999476013858856) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 11879694508) (lf 819747498674798632) (lf 11879694508) (lf 11879694508)) (node (lf 1810587) (lf 138000521674774) (lf 1810587) (lf 1810587)) (node (lf 991349) (lf 1153029266813255702) (lf 991349) (lf 991349))) (node (node (lf 5704687637) (lf 1144030864524427348) (lf 5704687637) (lf 5704687637)) (node (lf 417835) (lf 7379508373079091216430) (lf 417835) (lf 417835)) (node (lf 7852630117) (lf 140750642962500) (lf 7852630117) (lf 7852630117)) (node (lf 3318163) (lf 1153055656166457382) (lf 3318163) (lf 3318163))) (node (node (lf 1351717) (lf 900818886352863248) (lf 1351717) (lf 1351717)) (node (lf 126458200129670) (lf 9150485880549023481910) (lf 126458200129670) (lf 126458200129670)) (node (lf 16040943819) (lf 140749300629512) (lf 16040943819) (lf 16040943819)) (lf 3375425))) (node (node (node (lf 1409392645) (lf 98966985670672) (lf 1409392645) (lf 1409392645)) (node (lf 95119232770189) (lf 9371765731446508404766) (lf 95119232770189) (lf 95119232770189)) (node (lf 64327135043605) (lf 140747891343368) (lf 64327135043605) (lf 64327135043605)) (node (lf 139104664330421) (lf 8707908115977032499214) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 368653) (lf 900815593925050414) (lf 368653) (lf 368653)) (node (lf 3557187605) (lf 9150593959243499175976) (lf 3557187605) (lf 3557187605)) (node (lf 6510338135) (lf 1130511269615927332) (lf 6510338135) (lf 6510338135)) (node (lf 2089211) (lf 882802294994272292) (lf 2089211) (lf 2089211))) (node (node (lf 10256777044239291965458) (lf 1135043456478969976) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 2056363) (lf 9371846805035894243374) (lf 2056363) (lf 2056363)) (node (lf 9003074085041038983332) (lf 140753058619496) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3457297) (lf 140753059053672) (lf 3457297) (lf 3457297))) (node (node (lf 8412490009117514285188) (lf 963880277192015888) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 14027399305) (lf 1144014369366868022) (lf 14027399305) (lf 14027399305)) (node (lf 138554371817700) (lf 1153052355618258952) (lf 138554371817700) (lf 138554371817700)) (lf 3244369))) (node (node (node (lf 7231862348606289805445) (lf 138546787147792) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 8707709976289488437388) (lf 9298167906335885885470) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 7986667543) (lf 1130537656284774412) (lf 7986667543) (lf 7986667543)) (node (lf 113038991888536552793096246) (lf 882802293920530452) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 9961448974183116652550) (lf 1116991674574110772) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 1499191) (lf 9371729710346070769708) (lf 1499191) (lf 1499191)) (node (lf 193520556818512) (lf 1044926383417786406) (lf 193520556818512) (lf 193520556818512)) (node (lf 9335178535360133824700) (lf 8781587017975575740452) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 1237141) (lf 783718697226534928) (lf 1237141) (lf 1237141)) (node (lf 8523341871) (lf 9372080992216517935150) (lf 8523341871) (lf 8523341871)) (node (lf 16577781927) (lf 792710509358055432) (lf 16577781927) (lf 16577781927)) (node (lf 3359007) (lf 9076861041537218084932) (lf 3359007) (lf 3359007))) (node (node (lf 8486285992611741450374) (lf 1144031961552699408) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 7315529797) (lf 9298167936022699835476) (lf 7315529797) (lf 7315529797)) (node (lf 16040943791) (lf 1153003977374351372) (lf 16040943791) (lf 16040943791)) (lf 3514795))) (node (node (node (lf 1368199) (lf 1134996726899245086) (lf 1368199) (lf 1368199)) (node (lf 131403519221927) (lf 7379481348182792060968) (lf 131403519221927) (lf 131403519221927)) (node (lf 8120967253) (lf 738675560972320788) (lf 8120967253) (lf 8120967253)) (node (lf 140204310192311) (lf 792723704437309462) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 1225023080250851340) (lf 1144014371850010678) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 1107989974220161190) (lf 7896161321232462676012) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1892581) (lf 130853696135278) (lf 1892581) (lf 1892581)) (node (lf 141304359002361) (lf 1062946280223637542) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 1288081174635470870) (lf 1008900880973791248) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 97926681115941660810297348) (lf 954862084565925940) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 136904835915945) (lf 792723703497785352) (lf 136904835915945) (lf 136904835915945)) (node (lf 3309867) (lf 1153056758496673872) (lf 3309867) (lf 3309867))) (node (node (lf 128104447402149) (lf 756691606333358110) (lf 128104447402149) (lf 128104447402149)) (node (lf 16040681615) (lf 1117015860944175200) (lf 16040681615) (lf 16040681615)) (node (lf 16577896691) (lf 7674728317161321299980) (lf 16577896691) (lf 16577896691)) (lf 3342703)))) (node (node (node (node (lf 1138823) (lf 3506557) (lf 1138823) (lf 1138823)) (node (lf 15772000427) (lf 7379508364282998194206) (lf 15772000427) (lf 15772000427)) (node (lf 5839167571) (lf 138000521560072) (lf 5839167571) (lf 5839167571)) (node (lf 136905641320629) (lf 9002749776382260445198) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 11476770955) (lf 819749701120606252) (lf 11476770955) (lf 11476770955)) (node (lf 3691421747) (lf 7822320299542938452008) (lf 3691421747) (lf 3691421747)) (node (lf 1826971) (lf 1062934734277804054) (lf 1826971) (lf 1826971)) (node (lf 141303956300009) (lf 1153049058022850582) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 117110136283283) (lf 1135024762163740739) (lf 117110136283283) (lf 117110136283283)) (node (lf 1548467) (lf 9297969756748374245422) (lf 1548467) (lf 1548467)) (node (lf 7852564517) (lf 1130531063778312272) (lf 7852564517) (lf 7852564517)) (node (lf 3547567) (lf 1098986073030033476) (lf 3547567) (lf 3547567))) (node (node (lf 88255274378863047984037892) (lf 98963563118608) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 44535120437257) (lf 9150539923744552026166) (lf 44535120437257) (lf 44535120437257)) (node (lf 1941613) (lf 1153029265873731592) (lf 1941613) (lf 1941613)) (lf 3522881))) (node (node (node (lf 4630683653) (lf 109955995164688) (lf 4630683653) (lf 4630683653)) (node (lf 103915728511117) (lf 9298059819944828796958) (lf 103915728511117) (lf 103915728511117)) (node (lf 121510330671253) (lf 1130484879725854732) (lf 121510330671253) (lf 121510330671253)) (node (lf 9298276040563618382004) (lf 792716007721582612) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 11543879818) (lf 1135002774548742190) (lf 11543879818) (lf 11543879818)) (node (lf 64324987297813) (lf 1134999473396514856) (lf 64324987297813) (lf 64324987297813)) (node (lf 6376054815) (lf 1044925283906158628) (lf 6376054815) (lf 6376054815)) (node (lf 1711436586065756268) (lf 1071953479344177188) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 12282159251) (lf 774706000279355408) (lf 12282159251) (lf 12282159251)) (node (lf 16980091061) (lf 963865985285799982) (lf 16980091061) (lf 16980091061)) (node (lf 7047274535) (lf 1099008061853302892) (lf 7047274535) (lf 7047274535)) (node (lf 3293461) (lf 140753327489132) (lf 3293461) (lf 3293461))) (node (node (lf 88858040197222780681601030) (lf 1135017065582231568) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 128106595131529) (lf 9150548940839411433544) (lf 128106595131529) (lf 128106595131529)) (node (lf 1135037413930598572) (lf 792711609138135052) (lf 1135037413930598572) (lf 1135037413930598572)) (lf 3211609))) (node (node (node (lf 2617319431) (lf 756694358199435294) (lf 2617319431) (lf 2617319431)) (node (lf 34637770711055) (lf 1144001175227334686) (lf 34637770711055) (lf 34637770711055)) (node (lf 135804116164759) (lf 1130494775464869902) (lf 135804116164759) (lf 135804116164759)) (node (lf 136905775538359) (lf 1098975076034707476) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 10671480971) (lf 900819991971561526) (lf 10671480971) (lf 10671480971)) (node (lf 7986405399) (lf 810742498443296812) (lf 7986405399) (lf 7986405399)) (node (lf 15101305041) (lf 1130534359494672422) (lf 15101305041) (lf 15101305041)) (node (lf 14093884496544365527102) (lf 8707908128071660404772) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 10067542152) (lf 954855485616750608) (lf 10067542152) (lf 10067542152)) (node (lf 17114325175) (lf 8264961099116549947444) (lf 17114325175) (lf 17114325175)) (node (lf 66528037642341) (lf 1152998479547695112) (lf 66528037642341) (lf 66528037642341)) (node (lf 3522847) (lf 1153056757691367492) (lf 3522847) (lf 3522847))) (node (node (lf 2751782949) (lf 1144037459110920208) (lf 2751782949) (lf 2751782949)) (node (lf 1495254455284219972) (lf 9298276022413756923988) (lf 1495254455284219972) (lf 1495254455284219972)) (node (lf 17114718383) (lf 7674584201973245181964) (lf 17114718383) (lf 17114718383)) (lf 3309923))) (node (node (node (lf 40134926016521) (lf 810740295393411107) (lf 40134926016521) (lf 40134926016521)) (node (lf 131403384971431) (lf 6715425583125804515368) (lf 131403384971431) (lf 131403384971431)) (node (lf 1549291054145634376) (lf 138000521658388) (lf 1549291054145634376) (lf 1549291054145634376)) (node (lf 9372063017957968232630) (lf 8781388851895389683734) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 1543675923) (lf 1117002669690388552) (lf 1543675923) (lf 1543675923)) (node (lf 9076653868811560468630) (lf 9298113870836938735660) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1925351) (lf 135251742646390) (lf 1925351) (lf 1925351)) (node (lf 1157564759124410592) (lf 8560172046994641551398) (lf 1157564759124410592) (lf 1157564759124410592))) (node (node (lf 8191210140077751713934) (lf 1144008871808172048) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 125908377182341) (lf 963869283820683316) (lf 125908377182341) (lf 125908377182341)) (node (lf 136904835670185) (lf 1153011673687425032) (lf 136904835670185) (lf 136904835670185)) (node (lf 3522861) (lf 1153051262549065832) (lf 3522861) (lf 3522861))) (node (node (lf 97318121808009) (lf 7379472335485979164702) (lf 97318121808009) (lf 97318121808009)) (node (lf 1071978771065159822) (lf 9372081019704308629600) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 16577880243) (lf 9002947933666353479692) (lf 16577880243) (lf 16577880243)) (lf 3539313)))) (node (node (node (node (lf 1335435) (lf 3408255) (lf 1335435) (lf 1335435)) (node (lf 8633859947400709554314) (lf 9150395795362336374814) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 16309215443) (lf 1130517864806744072) (lf 16309215443) (lf 16309215443)) (node (lf 139104933028069) (lf 1044931880103510030) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 7453250302387237781643) (lf 1008900885470511148) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 12148170899) (lf 9298059825442386935848) (lf 12148170899) (lf 12148170899)) (node (lf 2056395) (lf 140747891458070) (lf 2056395) (lf 2056395)) (node (lf 136905708437736) (lf 792724804888477732) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 954862087049461892) (lf 1117015863829921888) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1564851) (lf 7896026214343152943150) (lf 1564851) (lf 1564851)) (node (lf 15638241477) (lf 140751448268880) (lf 15638241477) (lf 15638241477)) (node (lf 3260681) (lf 1071971072335528016) (lf 3260681) (lf 3260681))) (node (node (lf 95119098552453) (lf 900819985864507408) (lf 95119098552453) (lf 95119098552453)) (node (lf 7047094345) (lf 9298122883533751631926) (lf 7047094345) (lf 7047094345)) (node (lf 8389533805) (lf 9002947931467330224136) (lf 8389533805) (lf 8389533805)) (lf 3260741))) (node (node (node (lf 11074084997) (lf 123156241842192) (lf 11074084997) (lf 11074084997)) (node (lf 130304812884133) (lf 9150539910550412492830) (lf 130304812884133) (lf 130304812884133)) (node (lf 1098999269653364884) (lf 138000521592844) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 2023543) (lf 7231862348601457147924) (lf 2023543) (lf 2023543))) (node (node (lf 17043571204107) (lf 900818892459933748) (lf 17043571204107) (lf 17043571204107)) (node (lf 134702859460773) (lf 9372080988917983051816) (lf 134702859460773) (lf 134702859460773)) (node (lf 17114603743) (lf 1130534359360454692) (lf 17114603743) (lf 17114603743)) (node (lf 141304224653501) (lf 7674728330355460833316) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 14429708439) (lf 900806791724777488) (lf 14429708439) (lf 14429708439)) (node (lf 516151) (lf 9150593962542034059310) (lf 516151) (lf 516151)) (node (lf 16040927463) (lf 1130538762238869612) (lf 16040927463) (lf 16040927463)) (node (lf 3277079) (lf 8560226106682844512324) (lf 3277079) (lf 3277079))) (node (node (lf 88859811120685952352403462) (lf 116555749425168) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 876619) (lf 1117002666804641864) (lf 876619) (lf 876619)) (node (lf 62129856897071) (lf 792714907673067532) (lf 62129856897071) (lf 62129856897071)) (lf 3359067))) (node (node (node (lf 9597689991) (lf 819744752982736926) (lf 9597689991) (lf 9597689991)) (node (lf 11142328842320922066958) (lf 6641602578033813061672) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 1108007568553951382) (lf 1044920335231418382) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 136905775440087) (lf 8707800032884510294036) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 11745222791) (lf 963870386754863158) (lf 11745222791) (lf 11745222791)) (node (lf 100617327796375) (lf 7896026213243641315372) (lf 100617327796375) (lf 100617327796375)) (node (lf 843877) (lf 107763951951940) (lf 843877) (lf 843877)) (node (lf 141304358953151) (lf 1153049058962374692) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 19059081228) (lf 1134999473395925008) (lf 19059081228) (lf 19059081228)) (node (lf 1144019320927797406) (lf 9371765743541136310324) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 66527500509225) (lf 1152999579059339272) (lf 66527500509225) (lf 66527500509225)) (node (lf 3309861) (lf 1153049061915164752) (lf 3309861) (lf 3309861))) (node (node (lf 7046766631) (lf 1135043453861691408) (lf 7046766631) (lf 7046766631)) (node (lf 16040730827) (lf 9150593984532266614870) (lf 16040730827) (lf 16040730827)) (node (lf 62129856913489) (lf 7231871351402665394188) (lf 62129856913489) (lf 62129856913489)) (lf 3228009))) (node (node (node (lf 9740205152082650513412) (lf 954855490918711336) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 7010555477762724118670) (lf 810740299420041256) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1549304248956256328) (lf 1062934734143586324) (lf 1549304248956256328) (lf 1549304248956256328)) (node (lf 2039929) (lf 7231871356900223533078) (lf 2039929) (lf 2039929))) (node (node (lf 12013723795) (lf 1144024264971190339) (lf 12013723795) (lf 12013723795)) (node (lf 991287) (lf 9298122878036193493036) (lf 991287) (lf 991287)) (node (lf 1925283) (lf 1130517868833275972) (lf 1925283) (lf 1925283)) (node (lf 141304291852512) (lf 8707800042780114944038) (lf 141304291852512) (lf 141304291852512))) (node (node (lf 303139) (lf 954858784151683088) (lf 303139) (lf 303139)) (node (lf 1026937276696404100) (lf 9298167918430513791028) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 9150634525732254580904) (lf 8707610875103090622472) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3211577) (lf 1153056760107286632) (lf 3211577) (lf 3211577))) (node (node (lf 792726454291169416) (lf 774706004842872862) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 5436416017) (lf 698134917183275016) (lf 5436416017) (lf 5436416017)) (node (lf 68727329415253) (lf 1153049057351761932) (lf 68727329415253) (lf 68727329415253)) (lf 3162487))))) (node (node (node (node (node (lf 155653) (lf 3342711) (lf 155653) (lf 155653)) (node (lf 1044931881915941000) (lf 7379481342685233922078) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 53331750363153) (lf 1130484879457419272) (lf 53331750363153) (lf 53331750363153)) (node (lf 112434676557187077582389332) (lf 7674521152677973508110) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 11342520453) (lf 92366493474856) (lf 11342520453) (lf 11342520453)) (node (lf 8781505959233624260750) (lf 7822239234749645635624) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1810643) (lf 1130493676490096662) (lf 1810643) (lf 1810643)) (node (lf 991351) (lf 1107982275423682582) (lf 991351) (lf 991351))) (node (node (lf 3556941843) (lf 1117009266760155220) (lf 3556941843) (lf 3556941843)) (node (lf 1405189058061565992) (lf 1144008871808729132) (lf 1405189058061565992) (lf 1405189058061565992)) (node (lf 7852597349) (lf 1130534361507938372) (lf 7852597349) (lf 7852597349)) (node (lf 3227907) (lf 1153049059096592422) (lf 3227907) (lf 3227907))) (node (node (lf 1368227) (lf 1135002771930857488) (lf 1368227) (lf 1368227)) (node (lf 14430052487) (lf 7896107283534492270646) (lf 14430052487) (lf 14430052487)) (node (lf 16040960235) (lf 1062946278210371592) (lf 16040960235) (lf 16040960235)) (node (lf 3473723) (lf 1153056760375722092) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1409359877) (lf 86865915133968) (lf 1409359877) (lf 1409359877)) (node (lf 1351139264859291660) (lf 819742001116659742) (lf 1351139264859291660) (lf 1351139264859291660)) (node (lf 7852433477) (lf 1130534357481406472) (lf 7852433477) (lf 7852433477)) (node (lf 136905641074869) (lf 8560226076996030562318) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 139277) (lf 810743594935025710) (lf 139277) (lf 139277)) (node (lf 8929043885775664726162) (lf 963862686750916648) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 16980353237) (lf 96768030105636) (lf 16980353237) (lf 16980353237)) (node (lf 1007731) (lf 9002758795676143108132) (lf 1007731) (lf 1007731))) (node (node (lf 47832447049751) (lf 138549404860528) (lf 47832447049751) (lf 47832447049751)) (node (lf 1466523) (lf 9371765740242601426990) (lf 1466523) (lf 1466523)) (node (lf 16443547845) (lf 1130537662458789992) (lf 16443547845) (lf 16443547845)) (node (lf 3244303) (lf 1071984266475061352) (lf 3244303) (lf 3244303))) (node (node (lf 125906229502117) (lf 1135007169977434128) (lf 125906229502117) (lf 125906229502117)) (node (lf 15638012101) (lf 9371954895824997842998) (lf 15638012101) (lf 15638012101)) (node (lf 8389500973) (lf 9003074032256896827400) (lf 8389500973) (lf 8389500973)) (lf 3490125))) (node (node (node (lf 11074183301) (lf 136350381572112) (lf 11074183301) (lf 11074183301)) (node (lf 8707655931444491223180) (lf 9371909846634584522782) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 7986667603) (lf 1130531059214909452) (lf 7986667603) (lf 7986667603)) (node (lf 69826975031351) (lf 792724803814735892) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 25840603750407) (lf 1008905283517022260) (lf 25840603750407) (lf 25840603750407)) (node (lf 1098977826827436180) (lf 783720900679024684) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1826975) (lf 138000521805862) (lf 1826975) (lf 1826975)) (node (lf 9445872513900345131196) (lf 1153029267752779812) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 100615985488007) (lf 1134993975837704208) (lf 100615985488007) (lf 100615985488007)) (node (lf 4228309023) (lf 1144009971320356910) (lf 4228309023) (lf 4228309023)) (node (lf 1958119) (lf 1130538762775740532) (lf 1958119) (lf 1958119)) (node (lf 3473693) (lf 9003056050843736145988) (lf 3473693) (lf 3473693))) (node (node (lf 100617059360903) (lf 117655261069328) (lf 100617059360903) (lf 100617059360903)) (node (lf 7315529803) (lf 9372081006510169096264) (lf 7315529803) (lf 7315529803)) (node (lf 13503584177088541540398) (lf 792716007184711692) (lf 13503584177088541540398) (lf 13503584177088541540398)) (lf 3408225))) (node (node (node (lf 1171591) (lf 89620801781790) (lf 1171591) (lf 1171591)) (node (lf 131403519221931) (lf 9150359772062875484200) (lf 131403519221931) (lf 131403519221931)) (node (lf 8120967255) (lf 1130538755930636302) (lf 8120967255) (lf 8120967255)) (node (lf 135805995245751) (lf 9076861015148939018260) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 44531361898505) (lf 1116992774085738550) (lf 44531361898505) (lf 44531361898505)) (node (lf 135802505322647) (lf 9150485875051465343020) (lf 135802505322647) (lf 135802505322647)) (node (lf 942183) (lf 138004279984232) (lf 942183) (lf 942183)) (node (lf 9445881521099733975230) (lf 882802295128490022) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 34636696838159) (lf 900814488306286608) (lf 34636696838159) (lf 34636696838159)) (node (lf 1613893) (lf 9298059832039456702516) (lf 1613893) (lf 1613893)) (node (lf 108807751488355205487591464) (lf 8707538817509052563464) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3260711) (lf 1153052360450097232) (lf 3260711) (lf 3260711))) (node (node (lf 7046766601) (lf 7379454321087469649950) (lf 7046766601) (lf 7046766601)) (node (lf 16040730767) (lf 1144031961552912470) (lf 16040730767) (lf 16040730767)) (node (lf 1657386792662138960) (lf 1062946278478807052) (lf 1657386792662138960) (lf 1657386792662138960)) (lf 3162479)))) (node (node (node (node (lf 1138821) (lf 3391869) (lf 1138821) (lf 1138821)) (node (lf 90068884478223274941366282) (lf 9297942726354516951070) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 15101206729) (lf 747682759421771784) (lf 15101206729) (lf 15101206729)) (node (lf 112434676557187076642734132) (lf 7231862345302922264590) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 1138699) (lf 1144006675268616232) (lf 1138699) (lf 1138699)) (node (lf 11879694504) (lf 9150404808059149271080) (lf 11879694504) (lf 11879694504)) (node (lf 1827027) (lf 1130511268676403222) (lf 1827027) (lf 1827027)) (node (lf 991337) (lf 8560226081394077073430) (lf 991337) (lf 991337))) (node (node (lf 10182981059645083369476) (lf 117655261069379) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 1007659) (lf 8264952088618760306734) (lf 1007659) (lf 1007659)) (node (lf 7315693637) (lf 140750642700356) (lf 7315693637) (lf 7315693637)) (node (lf 3350935) (lf 936856486444400708) (lf 3350935) (lf 3350935))) (node (node (lf 29140078338053) (lf 954862082686615568) (lf 29140078338053) (lf 29140078338053)) (node (lf 1646665) (lf 9298059833138968330294) (lf 1646665) (lf 1646665)) (node (lf 16040943787) (lf 7674728314962298044424) (lf 16040943787) (lf 16040943787)) (lf 3408193))) (node (node (node (lf 2483134469) (lf 100066497314832) (lf 2483134469) (lf 2483134469)) (node (lf 130303739125925) (lf 8265042151815214858270) (lf 130303739125925) (lf 130303739125925)) (node (lf 134704470319301) (lf 140754333794312) (lf 134704470319301) (lf 134704470319301)) (node (lf 134705544077493) (lf 9076861011850404134926) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 94567463469188) (lf 954858789453594670) (lf 94567463469188) (lf 94567463469188)) (node (lf 3557072917) (lf 9298167911833444024360) (lf 3557072917) (lf 3557072917)) (node (lf 8523620447) (lf 936838892849070116) (lf 8523620447) (lf 8523620447)) (node (lf 2056435) (lf 936845490522816548) (lf 2056435) (lf 2056435))) (node (node (lf 10256777044238822162438) (lf 1144050655733727352) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 2056347) (lf 954858786031042606) (lf 2056347) (lf 2056347)) (node (lf 1892455) (lf 140754334580840) (lf 1892455) (lf 1892455)) (node (lf 3522833) (lf 1071986465498316908) (lf 3522833) (lf 3522833))) (node (node (lf 8412526037914533249156) (lf 1008916274136809488) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 15638012041) (lf 9372062982216054931510) (lf 15638012041) (lf 15638012041)) (node (lf 1135037413930598572) (lf 1153055654153191432) (lf 1135037413930598572) (lf 1135037413930598572)) (lf 3359063))) (node (node (node (lf 1105927) (lf 139646432731152) (lf 1105927) (lf 1105927)) (node (lf 1433647) (lf 9371954882630858309662) (lf 1433647) (lf 1433647)) (node (lf 12618104422856248672278) (lf 1130538755796418572) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 113039213253971785714155574) (lf 936845489449074708) (lf 113039213253971785714155574) (lf 113039213253971785714155574))) (node (node (lf 9961448981879765196806) (lf 1116991671687995444) (lf 9961448981879765196806) (lf 9961448981879765196806)) (node (lf 3691405351) (lf 7379508371979579588652) (lf 3691405351) (lf 3691405351)) (node (lf 141302345490641) (lf 1130531060959739942) (lf 141302345490641) (lf 141302345490641)) (node (lf 2089087) (lf 9002947946860493013028) (lf 2089087) (lf 2089087))) (node (node (lf 10134659209) (lf 810740295393411088) (lf 10134659209) (lf 10134659209)) (node (lf 8523341855) (lf 7379517383576880857140) (lf 8523341855) (lf 8523341855)) (node (lf 1892519) (lf 7674476113383164837896) (lf 1892519) (lf 1892519)) (node (lf 3408159) (lf 1153051260133146692) (lf 3408159) (lf 3408159))) (node (node (lf 8486322021408760414342) (lf 123152819290128) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 5436383245) (lf 1117009263874408532) (lf 5436383245) (lf 5436383245)) (node (lf 17114718439) (lf 6125057699778824273932) (lf 17114718439) (lf 17114718439)) (lf 3539297))) (node (node (node (lf 1122313) (lf 1144003926154002462) (lf 1122313) (lf 1122313)) (node (lf 131404458762415) (lf 8264925063722461151272) (lf 131404458762415) (lf 131404458762415)) (node (lf 8120868937) (lf 1130493676355878932) (lf 8120868937) (lf 8120868937)) (node (lf 135805189939383) (lf 7231862349700968775702) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 1225023080250851336) (lf 954873083104755784) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 1107989974220161174) (lf 8265096202707324796972) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1925349) (lf 138004682637422) (lf 1925349) (lf 1925349)) (node (lf 141304359002337) (lf 1107982276497424422) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 1288081174635470862) (lf 94565516541968) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 125908377215173) (lf 9150539922645040398388) (lf 125908377215173) (lf 125908377215173)) (node (lf 136904835899593) (lf 7674584199774221926408) (lf 136904835899593) (lf 136904835899593)) (node (lf 3375405) (lf 8781713156148537688168) (lf 3375405) (lf 3375405))) (node (node (lf 97318121824393) (lf 9150341752166807830558) (lf 97318121824393) (lf 97318121824393)) (node (lf 1958111) (lf 1144037459111051360) (lf 1958111) (lf 1958111)) (node (lf 16443662547) (lf 1153029266142167052) (lf 16443662547) (lf 16443662547)) (lf 3408241)))) (node (node (node (node (lf 1204359) (lf 3539325) (lf 1204359) (lf 1204359)) (node (lf 11745452171) (lf 7822230222052832739358) (lf 11745452171) (lf 11745452171)) (node (lf 14430150867) (lf 882790748243132424) (lf 14430150867) (lf 14430150867)) (node (lf 139104664576213) (lf 9076536752677232869390) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 13624254603) (lf 954857689941966892) (lf 13624254603) (lf 13624254603)) (node (lf 3557187603) (lf 7896107275837910876200) (lf 3557187603) (lf 3557187603)) (node (lf 1728715) (lf 1130534358420930582) (lf 1728715) (lf 1728715)) (node (lf 141303956283625) (lf 9076861016248450646038) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 12147925125) (lf 1144031964036055126) (lf 12147925125) (lf 12147925125)) (node (lf 1548459) (lf 9371756733043346669614) (lf 1548459) (lf 1548459)) (node (lf 6778560549) (lf 1062963871671484496) (lf 6778560549) (lf 6778560549)) (node (lf 3178761) (lf 140750643134532) (lf 3178761) (lf 3178761))) (node (node (lf 88255274414891845003001860) (lf 1116991671687872528) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 7047028805) (lf 9298113876334496874550) (lf 7047028805) (lf 7047028805)) (node (lf 7584194667) (lf 8560226073697495678984) (lf 7584194667) (lf 7584194667)) (lf 3547567))) (node (node (node (lf 4630814725) (lf 116559171977232) (lf 4630814725) (lf 4630814725)) (node (lf 130304812916909) (lf 9371846796239801221150) (lf 130304812916909) (lf 130304812916909)) (node (lf 134704470204565) (lf 738675560435449868) (lf 134704470204565) (lf 134704470204565)) (node (lf 9150688575524852891828) (lf 7231799298206673846292) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 94567463469188) (lf 1135002771931029550) (lf 94567463469188) (lf 94567463469188)) (node (lf 99517816152213) (lf 1144006672785473576) (lf 99517816152213) (lf 99517816152213)) (node (lf 8523603999) (lf 1130531060825522212) (lf 8523603999) (lf 8523603999)) (node (lf 208915598884980) (lf 1098975077108449316) (lf 208915598884980) (lf 208915598884980))) (node (node (lf 14429642899) (lf 783713199668314128) (lf 14429642899) (lf 14429642899)) (node (lf 16980091053) (lf 9298122879135705120814) (lf 16980091053) (lf 16980091053)) (node (lf 7986864231) (lf 1130537662727225452) (lf 7986864231) (lf 7986864231)) (node (lf 3326229) (lf 140753461706862) (lf 3326229) (lf 3326229))) (node (node (lf 88859811120685952419553314) (lf 1144024264971190288) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 128107132035209) (lf 9298122893429356281928) (lf 128107132035209) (lf 128107132035209)) (node (lf 138554371768492) (lf 9076437672385918910476) (lf 138554371768492) (lf 138554371768492)) (lf 3277145))) (node (node (node (lf 1543626759) (lf 774708756708950046) (lf 1543626759) (lf 1543626759)) (node (lf 61026049777679) (lf 9298275992726942973982) (lf 61026049777679) (lf 61026049777679)) (node (lf 16577716439) (lf 96767426281486) (lf 16577716439) (lf 16577716439)) (node (lf 140204444672231) (lf 140749300727828) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 11745222795) (lf 900819985864613942) (lf 11745222795) (lf 11745222795)) (node (lf 65424633258023) (lf 9297969755648862617644) (lf 65424633258023) (lf 65424633258023)) (node (lf 17248821469) (lf 1130537658029604902) (lf 17248821469) (lf 17248821469)) (node (lf 115457101795695841518534718) (lf 8781695104366632828964) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 1302683) (lf 1008898681950502928) (lf 1302683) (lf 1302683)) (node (lf 12819226783) (lf 819754095744565300) (lf 12819226783) (lf 12819226783)) (node (lf 66528037642313) (lf 792711608869699592) (lf 66528037642313) (lf 66528037642313)) (node (lf 3178789) (lf 8707908152260916215888) (lf 3178789) (lf 3178789))) (node (node (lf 22542605918217) (lf 136347495825424) (lf 22542605918217) (lf 22542605918217)) (node (lf 1495239061718728716) (lf 9372062998708729348180) (lf 1495239061718728716) (lf 1495239061718728716)) (node (lf 1144045712696983726) (lf 8560027917512914272268) (lf 1144045712696983726) (lf 1144045712696983726)) (lf 3342691))) (node (node (node (lf 9740061023700435124228) (lf 810740302842593320) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 105015105872015) (lf 7379508369780556333096) (lf 105015105872015) (lf 105015105872015)) (node (lf 1549304248956272724) (lf 1130511268542185492) (lf 1549304248956272724) (lf 1549304248956272724)) (node (lf 9150697582724241866934) (lf 9076536757075279380502) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 5570207763) (lf 1117002666804314179) (lf 5570207763) (lf 5570207763)) (node (lf 450613) (lf 9371900847131911159852) (lf 450613) (lf 450613)) (node (lf 1990887) (lf 138005219508342) (lf 1990887) (lf 1990887)) (node (lf 141304291885304) (lf 9002893904764476096550) (lf 141304291885304) (lf 141304291885304))) (node (node (lf 1843359) (lf 810743593928343568) (lf 1843359) (lf 1843359)) (node (lf 125358554284229) (lf 9298122882434240004148) (lf 125358554284229) (lf 125358554284229)) (node (lf 1117020816129425608) (lf 792724803009429512) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3359023) (lf 1153052362060709992) (lf 3359023) (lf 3359023))) (node (node (lf 128104984289445) (lf 7822194193255813709854) (lf 128104984289445) (lf 128104984289445)) (node (lf 1712209) (lf 1135043453861691504) (lf 1712209) (lf 1712209)) (node (lf 16309182643) (lf 9076734909961325903884) (lf 16309182643) (lf 16309182643)) (lf 3195253)))) (node (node (node (node (lf 1335443) (lf 3506559) (lf 1335443) (lf 1335443)) (node (lf 1417261) (lf 9297969747952281223198) (lf 1417261) (lf 1417261)) (node (lf 14430134419) (lf 1044920334828765192) (lf 14430134419) (lf 14430134419)) (node (lf 139104933028053) (lf 1062946278613024782) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 1155085) (lf 1116987276527599660) (lf 1155085) (lf 1155085)) (node (lf 16308936883) (lf 9371846801737359360040) (lf 16308936883) (lf 16308936883)) (node (lf 1663131) (lf 140754333909014) (lf 1663131) (lf 1663131)) (node (lf 140754200477928) (lf 7231871364596804927524) (lf 140754200477928) (lf 140754200477928))) (node (node (lf 1237015) (lf 1135030262339436640) (lf 1237015) (lf 1237015)) (node (lf 1564843) (lf 8264961095818015064110) (lf 1564843) (lf 1564843)) (node (lf 15638241445) (lf 140754334384208) (lf 15638241445) (lf 15638241445)) (node (lf 3293449) (lf 1098992670099800144) (lf 3293449) (lf 3293449))) (node (node (lf 125905692598437) (lf 954863182198259728) (lf 125905692598437) (lf 125905692598437)) (node (lf 5436416009) (lf 9371909859828724056118) (lf 5436416009) (lf 5436416009)) (node (lf 68727060930605) (lf 9076734907762302648328) (lf 68727060930605) (lf 68727060930605)) (lf 3293509))) (node (node (node (lf 13221568645) (lf 123151745310736) (lf 13221568645) (lf 13221568645)) (node (lf 130303739076749) (lf 9298113863140357341214) (lf 130303739076749) (lf 130303739076749)) (node (lf 1098995421161226388) (lf 1130511268005314572) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 69827109511255) (lf 7674584206371291693076) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 25839664226315) (lf 954862087988478004) (lf 25839664226315) (lf 25839664226315)) (node (lf 134702322458773) (lf 6641611587432091074604) (lf 134702322458773) (lf 134702322458773)) (node (lf 1827031) (lf 1130537657895387172) (lf 1827031) (lf 1827031)) (node (lf 141304224522429) (lf 8560172045895129923620) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 12282159239) (lf 954849988058529808) (lf 12282159239) (lf 12282159239)) (node (lf 516143) (lf 9298167915131978907694) (lf 516143) (lf 516143)) (node (lf 16577798375) (lf 140754334613612) (lf 16577798375) (lf 16577798375)) (node (lf 3293463) (lf 8707800059272789360708) (lf 3293463) (lf 3293463))) (node (node (lf 100617059377319) (lf 1117009263874179088) (lf 100617059377319) (lf 100617059377319)) (node (lf 1925323) (lf 1135017065582559304) (lf 1925323) (lf 1925323)) (node (lf 69826572574767) (lf 7231790286609372577804) (lf 69826572574767) (lf 69826572574767)) (lf 3391835))) (node (node (node (lf 11208302727) (lf 900809546275553310) (lf 11208302727) (lf 11208302727)) (node (lf 11142328850567594852366) (lf 6715389554328785485864) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 6510272597) (lf 1130531059349127182) (lf 6510272597) (lf 6510272597)) (node (lf 136905775440055) (lf 9002947938064399990804) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 11745353871) (lf 963870381587324982) (lf 11745353871) (lf 11745353871)) (node (lf 135801968418983) (lf 8264961094718503436332) (lf 135801968418983) (lf 135801968418983)) (node (lf 876645) (lf 138001864065092) (lf 876645) (lf 876645)) (node (lf 141304358887615) (lf 9076861023945032040484) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 2326548) (lf 1144006672784883728) (lf 2326548) (lf 2326548)) (node (lf 2621502) (lf 7822320306140008218676) (lf 2621502) (lf 2621502)) (node (lf 108807751488355205487820872) (lf 792714907404632072) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3326245) (lf 9003074071839315427408) (lf 3326245) (lf 3326245))) (node (node (lf 57727112241161) (lf 1144050653250650128) (lf 57727112241161) (lf 57727112241161)) (node (lf 14027415695) (lf 9298167937122211463254) (lf 14027415695) (lf 14027415695)) (node (lf 62129722695761) (lf 7674593209172499939340) (lf 62129722695761) (lf 62129722695761)) (lf 3260777))) (node (node (node (lf 9740205152083120300038) (lf 954855485616971816) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 8781505959783715651750) (lf 9150395800859894513704) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 778315) (lf 1130533258775068692) (lf 778315) (lf 778315)) (node (lf 8121147509) (lf 7674593214670058078230) (lf 8121147509) (lf 8121147509))) (node (node (lf 14161207443) (lf 963886879429279828) (lf 14161207443) (lf 14161207443)) (node (lf 434217) (lf 1008900882047959084) (lf 434217) (lf 434217)) (node (lf 1990819) (lf 1044942876092203076) (lf 1990819) (lf 1990819)) (node (lf 141304157634784) (lf 9002947947960004640806) (lf 141304157634784) (lf 141304157634784))) (node (node (lf 319523) (lf 963865983540641808) (lf 319523) (lf 319523)) (node (lf 125358554259588) (lf 9371954894725486215220) (lf 125358554259588) (lf 125358554259588)) (node (lf 1117020816129196200) (lf 1153012773199069192) (lf 1117020816129196200) (lf 1117020816129196200)) (node (lf 3277113) (lf 9076870070726705397868) (lf 3277113) (lf 3277113))) (node (node (lf 1044931881915957412) (lf 9150359766565317345310) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 7584096337) (lf 1130480481410842632) (lf 7584096337) (lf 7584096337)) (node (lf 68727597867093) (lf 9076861010750892507148) (lf 68727597867093) (lf 68727597867093)) (lf 3211639))))) (node (node (node (node (node (lf 155655) (lf 3187075) (lf 155655) (lf 155655)) (node (lf 1400875) (lf 7895990176750040891422) (lf 1400875) (lf 1400875)) (node (lf 62127843385361) (lf 1130485978969063432) (lf 62127843385361) (lf 62127843385361)) (node (lf 112434676557187077582389300) (lf 1153003977508569102) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 13490004101) (lf 1116985074618007587) (lf 13490004101) (lf 13490004101)) (node (lf 97318524526761) (lf 7896026211044618059816) (lf 97318524526761) (lf 97318524526761)) (node (lf 1810635) (lf 1130494776001740822) (lf 1810635) (lf 1810635)) (node (lf 8121131113) (lf 140749300744214) (lf 8121131113) (lf 8121131113))) (node (node (lf 5704425491) (lf 1135023665269669972) (lf 5704425491) (lf 5704425491)) (node (lf 516147) (lf 9372080991117006307372) (lf 516147) (lf 516147)) (node (lf 7047258181) (lf 1130537660042870852) (lf 7047258181) (lf 7047258181)) (node (lf 3260675) (lf 9076861025044543668262) (lf 3260675) (lf 3260675))) (node (node (lf 1400995) (lf 1144009971319816208) (lf 1400995) (lf 1400995)) (node (lf 1892567) (lf 8265042165009354391606) (lf 1892567) (lf 1892567)) (node (lf 15906726091) (lf 1071953477465128968) (lf 15906726091) (lf 15906726091)) (node (lf 3522875) (lf 1153056760509939822) (lf 3522875) (lf 3522875)))) (node (node (node (lf 2483101701) (lf 92369915805712) (lf 2483101701) (lf 2483101701)) (node (lf 97318390292621) (lf 9150404802561591132190) (lf 97318390292621) (lf 97318390292621)) (node (lf 5704818709) (lf 1130537656016338952) (lf 5704818709) (lf 5704818709)) (node (lf 139104664461525) (lf 9076734911060837531662) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 3020038157) (lf 819750800632234030) (lf 3020038157) (lf 3020038157)) (node (lf 1482805) (lf 9150548923247225389096) (lf 1482805) (lf 1482805)) (node (lf 138553499295956) (lf 138000521789476) (lf 138553499295956) (lf 138553499295956)) (node (lf 1007723) (lf 9076545771971115532324) (lf 1007723) (lf 1007723))) (node (node (lf 10256632915856606773254) (lf 139648916504688) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 2056371) (lf 7896107279136445759534) (lf 2056371) (lf 2056371)) (node (lf 16443547813) (lf 1130538761970434152) (lf 16443547813) (lf 16443547813)) (node (lf 3260687) (lf 1099005864239333480) (lf 3260687) (lf 3260687))) (node (node (lf 6641602578041397330052) (lf 1144014369366392848) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 13490495625) (lf 1116992771199991862) (lf 13490495625) (lf 13490495625)) (node (lf 139104127639725) (lf 9076861008551869251592) (lf 139104127639725) (lf 139104127639725)) (lf 3539277))) (node (node (node (lf 13221666949) (lf 136347495456784) (lf 13221666949) (lf 13221666949)) (node (lf 8707709976289488486540) (lf 1008893185466564638) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 5839151127) (lf 1062934733606715404) (lf 5839151127) (lf 5839151127)) (node (lf 113039213253971786519593014) (lf 7231871355800711905300) (lf 113039213253971786519593014) (lf 113039213253971786519593014))) (node (node (lf 81604190059559036492267526) (lf 98963563118627) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 9002857884217955877012) (lf 9150368781461153497132) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 17114587295) (lf 1130511269750145062) (lf 17114587295) (lf 17114587295)) (node (lf 9445872513900345000124) (lf 8560226089090658467876) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 118209782210711) (lf 1144001175226662928) (lf 118209782210711) (lf 118209782210711)) (node (lf 8523341879) (lf 9298276001523035996206) (lf 8523341879) (lf 8523341879)) (node (lf 16040911015) (lf 140754334679156) (lf 16040911015) (lf 16040911015)) (node (lf 3490077) (lf 1153049061109858372) (lf 3490077) (lf 3490077))) (node (node (lf 127005875364007) (lf 1117010363385823248) (lf 127005875364007) (lf 127005875364007)) (node (lf 5436432397) (lf 9371909876321398472788) (lf 5436432397) (lf 5436432397)) (node (lf 17114718443) (lf 7231799293808627335180) (lf 17114718443) (lf 17114718443)) (lf 3473761))) (node (node (node (lf 11208417415) (lf 86868935335966) (lf 11208417415) (lf 11208417415)) (node (lf 105015240155303) (lf 9297933724652820332584) (lf 105015240155303) (lf 105015240155303)) (node (lf 8120885321) (lf 140754333843470) (lf 8120885321) (lf 8120885321)) (node (lf 140204310323415) (lf 1153055654958497812) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 44531361882121) (lf 1116992771199623222) (lf 44531361882121) (lf 44531361882121)) (node (lf 135801968320663) (lf 9298059827641410191404) (lf 135801968320663) (lf 135801968320663)) (node (lf 843843) (lf 129754184507500) (lf 843843) (lf 843843)) (node (lf 9445881521099197104318) (lf 936845490657034278) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 52228882882575) (lf 954857684640038928) (lf 52228882882575) (lf 52228882882575)) (node (lf 5704851525) (lf 9371846808334429126708) (lf 5704851525) (lf 5704851525)) (node (lf 108807751488355205353373736) (lf 1153003977105915912) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3309863) (lf 9076897076931306881104) (lf 3309863) (lf 3309863))) (node (node (lf 97318121824421) (lf 7822176178857304195102) (lf 97318121824421) (lf 97318121824421)) (node (lf 1958091) (lf 9372062999808240975958) (lf 1958091) (lf 1958091)) (node (lf 1657386792527921232) (lf 1071953477733564428) (lf 1657386792527921232) (lf 1657386792527921232)) (lf 3244399)))) (node (node (node (node (lf 1204357) (lf 3416479) (lf 1204357) (lf 1204357)) (node (lf 11745468587) (lf 9371729702649489375262) (lf 11745468587) (lf 11745468587)) (node (lf 15034097864) (lf 1130494775062216712) (lf 15034097864) (lf 15034097864)) (node (lf 139104933028083) (lf 7674584203072756809742) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 1006739467) (lf 783720904101576748) (lf 1006739467) (lf 1006739467)) (node (lf 11879678120) (lf 9297978760649094119464) (lf 11879678120) (lf 11879678120)) (node (lf 1827019) (lf 1044920335768289302) (lf 1827019) (lf 1827019)) (node (lf 141303956300021) (lf 1153035863883120662) (lf 141303956300021) (lf 141303956300021))) (node (node (lf 12147925139) (lf 1117010366271782998) (lf 12147925139) (lf 12147925139)) (node (lf 1414197357364789290) (lf 810743597954924590) (lf 1414197357364789290) (lf 1414197357364789290)) (node (lf 7315693605) (lf 140754334285892) (lf 7315693605) (lf 7315693605)) (node (lf 3482023) (lf 1044942877501489220) (lf 3482023) (lf 3482023))) (node (node (lf 88253503491431971867082756) (lf 963869282075574288) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 5436416069) (lf 9371846809433940754486) (lf 5436416069) (lf 5436416069)) (node (lf 15772246187) (lf 8560172030501967134728) (lf 15772246187) (lf 15772246187)) (lf 3473729))) (node (node (node (lf 4630618117) (lf 109955994902544) (lf 4630618117) (lf 4630618117)) (node (lf 97318390243469) (lf 900806794409476126) (lf 97318390243469) (lf 97318390243469)) (node (lf 117112149942421) (lf 698136016963354636) (lf 117112149942421) (lf 117112149942421)) (node (lf 9298276040563618513108) (lf 1153056754067488782) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 9463480452) (lf 954858784151855150) (lf 9463480452) (lf 9463480452)) (node (lf 7852171301) (lf 9371954888128416448552) (lf 7852171301) (lf 7852171301)) (node (lf 6510338079) (lf 936838890701586468) (lf 6510338079) (lf 6510338079)) (node (lf 2056427) (lf 1044931881579905060) (lf 2056427) (lf 2056427))) (node (node (lf 10256777044239291965446) (lf 1144052854756982908) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 9224227824150015983770) (lf 9150539919346505515054) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 7449944167) (lf 1071986464089030764) (lf 7449944167) (lf 7449944167)) (node (lf 3195157) (lf 1099008063262589036) (lf 3195157) (lf 3195157))) (node (node (lf 8412526040113556504708) (lf 109958679560208) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 128107132035269) (lf 9371900862525073948744) (lf 128107132035269) (lf 128107132035269)) (node (lf 130307833233580) (lf 1153056753664835592) (lf 130307833233580) (lf 130307833233580)) (lf 3408215))) (node (node (node (lf 1006706695) (lf 139648916504592) (lf 1006706695) (lf 1006706695)) (node (lf 25841409253391) (lf 1116979577060458526) (lf 25841409253391) (lf 25841409253391)) (node (lf 16577650899) (lf 140754333827084) (lf 16577650899) (lf 16577650899)) (node (lf 140204444672243) (lf 1044931880506163220) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 9961448981879698046982) (lf 1135006073083625524) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 3691307031) (lf 7822230229749414133804) (lf 3691307031) (lf 3691307031)) (node (lf 17248821471) (lf 1062940781927301158) (lf 17248821471) (lf 17248821471)) (node (lf 14093884496544902529086) (lf 9076734923155465437220) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 1237129) (lf 819747494782369808) (lf 1237129) (lf 1237129)) (node (lf 12819292335) (lf 7822239241346715402292) (lf 12819292335) (lf 12819292335)) (node (lf 1908841) (lf 8707493781512778776584) (lf 1908841) (lf 1908841)) (node (lf 3473695) (lf 1153052359644790852) (lf 3473695) (lf 3473695))) (node (node (lf 8486322024707295297670) (lf 1117015860944044048) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 7315529741) (lf 1135023662652325972) (lf 7315529741) (lf 7315529741)) (node (lf 140203773452463) (lf 792723703766220812) (lf 140203773452463) (lf 140203773452463)) (lf 3195235))) (node (node (node (lf 22541129293829) (lf 774711505823563816) (lf 22541129293829) (lf 22541129293829)) (node (lf 131403519221903) (lf 783718701655769128) (lf 131403519221903) (lf 131403519221903)) (node (lf 8120967241) (lf 1130494775867523092) (lf 8120967241) (lf 8120967241)) (node (lf 9372063017957968363734) (lf 7674584207470803320854) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 1225023080250834952) (lf 954873077803057219) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 1107986125593821334) (lf 954857686519414828) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1990885) (lf 134152231018612) (lf 1990885) (lf 1990885)) (node (lf 141304358969569) (lf 140749300875302) (lf 141304358969569) (lf 141304358969569))) (node (node (lf 10671546511) (lf 1116987273641295888) (lf 10671546511) (lf 10671546511)) (node (lf 117111478853765) (lf 9298113875234985246772) (lf 117111478853765) (lf 117111478853765)) (node (lf 136904835899561) (lf 8560027915313891016712) (lf 136904835899561) (lf 136904835899561)) (node (lf 3391789) (lf 9003074085033454960744) (lf 3391789) (lf 3391789))) (node (node (lf 128104984289447) (lf 9297915704756752678942) (lf 128104984289447) (lf 128104984289447)) (node (lf 1826959) (lf 9298276029010826690656) (lf 1826959) (lf 1826959)) (node (lf 16443662515) (lf 8560226075896518934540) (lf 16443662515) (lf 16443662515)) (lf 3457393)))) (node (node (node (node (lf 1335431) (lf 3359103) (lf 1335431) (lf 1335431)) (node (lf 15772016811) (lf 8264952079822667284510) (lf 15772016811) (lf 15772016811)) (node (lf 16309199059) (lf 1130511267736879112) (lf 16309199059) (lf 16309199059)) (node (lf 139104664576181) (lf 792724803412082702) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 11476787339) (lf 963864889196724268) (lf 11476787339) (lf 11476787339)) (node (lf 7717953587) (lf 900812291967615016) (lf 7717953587) (lf 7717953587)) (node (lf 2056403) (lf 1130537656955863062) (lf 2056403) (lf 2056403)) (node (lf 1153058410315284712) (lf 1153051257046138902) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 14295408773) (lf 123156241973344) (lf 14295408773) (lf 14295408773)) (node (lf 1548443) (lf 7379517380278345973806) (lf 1548443) (lf 1548443)) (node (lf 15906709733) (lf 1130533262801600592) (lf 15906709733) (lf 15906709733)) (node (lf 3211529) (lf 1044949474571255888) (lf 3211529) (lf 3211529))) (node (node (lf 88255274414894044026257412) (lf 1135006070465789968) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 4899512329) (lf 9371900852629469298742) (lf 4899512329) (lf 4899512329)) (node (lf 8389501035) (lf 8707800026287440527368) (lf 8389501035) (lf 8389501035)) (lf 3178821))) (node (node (node (lf 9463472261) (lf 117653515821072) (lf 9463472261) (lf 9463472261)) (node (lf 130304007577741) (lf 8265096195010743402526) (lf 130304007577741) (lf 130304007577741)) (node (lf 1098999269653364932) (lf 1130494775330652172) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 9298262528114529304756) (lf 6125057704176870785044) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 11543879812) (lf 1144009973803499566) (lf 11543879812) (lf 11543879812)) (node (lf 134702322573477) (lf 9298275998224501112872) (lf 134702322573477) (lf 134702322573477)) (node (lf 15101321431) (lf 1062939682415673380) (lf 15101321431) (lf 15101321431)) (node (lf 208915598884972) (lf 1107982276363206692) (lf 208915598884972) (lf 208915598884972))) (node (node (lf 10671546503) (lf 810734797835190288) (lf 10671546503) (lf 10671546503)) (node (lf 138551150149804) (lf 9371909855430677545006) (lf 138551150149804) (lf 138551150149804)) (node (lf 7449927719) (lf 1108015261108060268) (lf 7449927719) (lf 7449927719)) (node (lf 3162391) (lf 140753864360052) (lf 3162391) (lf 3162391))) (node (node (lf 88859811084653856798556166) (lf 963886874261880848) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1044949476249731208) (lf 9150593976835685220424) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 1957999) (lf 1152999579327774732) (lf 1957999) (lf 1957999)) (lf 3293529))) (node (node (node (lf 2617368583) (lf 783715955963707422) (lf 2617368583) (lf 2617368583)) (node (lf 11142112669538808283150) (lf 9372062969021915398174) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 14967038103) (lf 1130511268139532302) (lf 14967038103) (lf 14967038103)) (node (lf 140204444672215) (lf 7674728321559367811092) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 96217938911367) (lf 954863187500105782) (lf 96217938911367) (lf 96217938911367)) (node (lf 65424633258007) (lf 9371756731943835041836) (lf 65424633258007) (lf 65424633258007)) (node (lf 17248821457) (lf 1130538757541249062) (lf 17248821457) (lf 17248821457)) (node (lf 141304358953199) (lf 9003056033251550101540) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 1269907) (lf 92366493253648) (lf 1269907) (lf 1269907)) (node (lf 17114325167) (lf 9150404814656219037748) (lf 17114325167) (lf 17114325167)) (node (lf 66528037642281) (lf 7674485120582419595272) (lf 66528037642281) (lf 66528037642281)) (node (lf 3195173) (lf 9003056057440805912656) (lf 3195173) (lf 3195173))) (node (node (lf 57727112241189) (lf 138546787516432) (lf 57727112241189) (lf 57727112241189)) (node (lf 1495254455284219916) (lf 9372081013107238862932) (lf 1495254455284219916) (lf 1495254455284219916)) (node (lf 62129856946281) (lf 9076536751577721241612) (lf 62129856946281) (lf 62129856946281)) (lf 3178857))) (node (node (node (lf 9740205138888510980100) (lf 819747502097350696) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 131404458746023) (lf 7822230227550390878248) (lf 131404458746023) (lf 131404458746023)) (node (lf 1549304248285167688) (lf 1044920335634071572) (lf 1549304248285167688) (lf 1549304248285167688)) (node (lf 9372063017957162926262) (lf 1153011674626949142) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 10134659219) (lf 1135017068199903304) (lf 10134659219) (lf 10134659219)) (node (lf 3691421737) (lf 963864885774172204) (lf 3691421737) (lf 3691421737)) (node (lf 1892515) (lf 17181311131) (lf 1892515) (lf 1892515)) (node (lf 1157564759124410592) (lf 1153029267886997542) (lf 1157564759124410592) (lf 1157564759124410592))) (node (node (lf 1835166) (lf 819750793317302288) (lf 1835166) (lf 1835166)) (node (lf 116561655931012) (lf 1008905280094470196) (lf 116561655931012) (lf 116561655931012)) (node (lf 1117020816129425576) (lf 7674593206973476683784) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3457327) (lf 9076897090125446414440) (lf 3457327) (lf 3457327))) (node (node (lf 128104447385737) (lf 7895981169550786134046) (lf 128104447385737) (lf 128104447385737)) (node (lf 6510223433) (lf 1144050653250650224) (lf 6510223433) (lf 6510223433)) (node (lf 9224480056519836713138) (lf 1153035863212032012) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 3277173)))) (node (node (node (node (lf 729663413244969092) (lf 3539327) (lf 729663413244969092) (lf 729663413244969092)) (node (lf 59926403964941) (lf 9371756724247253647390) (lf 59926403964941) (lf 59926403964941)) (node (lf 16309182611) (lf 1130531058946473992) (lf 16309182611) (lf 16309182611)) (node (lf 139104933028021) (lf 140749300678670) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 1140957195) (lf 1135001675037114412) (lf 1140957195) (lf 1140957195)) (node (lf 12282388627) (lf 954855487496159272) (lf 12282388627) (lf 12282388627)) (node (lf 9224371956932425629850) (lf 747687708499165220) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 140754200461544) (lf 7674593222366639472676) (lf 140754200461544) (lf 140754200461544))) (node (node (lf 30238650327059) (lf 1144037461594194016) (lf 30238650327059) (lf 30238650327059)) (node (lf 1564827) (lf 819750797209681966) (lf 1564827) (lf 1564827)) (node (lf 16443613413) (lf 1062977065811017832) (lf 16443613413) (lf 16443613413)) (node (lf 3326217) (lf 1107999869354557520) (lf 3326217) (lf 3326217))) (node (node (lf 99517145063557) (lf 1008906378532012048) (lf 99517145063557) (lf 99517145063557)) (node (lf 57729796874249) (lf 1008906379606097974) (lf 57729796874249) (lf 57729796874249)) (node (lf 7584194605) (lf 1153035862943596552) (lf 7584194605) (lf 7584194605)) (lf 3342661))) (node (node (node (lf 10000375941) (lf 7516479504) (lf 10000375941) (lf 10000375941)) (node (lf 130304812884109) (lf 9371900839435329765406) (lf 130304812884109) (lf 130304812884109)) (node (lf 9003002017000365523092) (lf 936833944040112140) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 69827109511223) (lf 8560027921910960783380) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 17043571204103) (lf 954862082686738484) (lf 17043571204103) (lf 17043571204103)) (node (lf 846776247694688404) (lf 6715398563727063498796) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 17114587351) (lf 1130538757407031332) (lf 17114587351) (lf 17114587351)) (node (lf 139104664527069) (lf 8781532974780047196196) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 14429905047) (lf 963857187447488528) (lf 14429905047) (lf 14429905047)) (node (lf 516127) (lf 9371954891426951331886) (lf 516127) (lf 516127)) (node (lf 1908967) (lf 1130537662861443182) (lf 1908967) (lf 1908967)) (node (lf 3326231) (lf 9002947964452679057476) (lf 3326231) (lf 3326231))) (node (node (lf 127005338443943) (lf 1135023662652096528) (lf 127005338443943) (lf 127005338443943)) (node (lf 1663115) (lf 1144024264971518024) (lf 1663115) (lf 1663115)) (node (lf 69826438324271) (lf 7674512144379207122956) (lf 69826438324271) (lf 69826438324271)) (lf 3539291))) (node (node (node (lf 1122439) (lf 900806791725080606) (lf 1122439) (lf 1122439)) (node (lf 11142328850567594819598) (lf 7379472340983537303592) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 5839167561) (lf 1062934733740933134) (lf 5839167561) (lf 5839167561)) (node (lf 136905775308983) (lf 1153035863748902932) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 783713206178758790) (lf 1008906383028650038) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 135801968418967) (lf 9297978762848117375020) (lf 135801968418967) (lf 135801968418967)) (node (lf 942181) (lf 114361021718608) (lf 942181) (lf 942181)) (node (lf 140204310388927) (lf 1153051257985663012) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 2326540) (lf 783720896249823248) (lf 2326540) (lf 2326540)) (node (lf 565315) (lf 7896107282434980642868) (lf 565315) (lf 565315)) (node (lf 108807751488355205487820840) (lf 8707529810309797806088) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3162407) (lf 9076861048134287851600) (lf 3162407) (lf 3162407))) (node (node (lf 2751766537) (lf 1144052852273938448) (lf 2751766537) (lf 2751766537)) (node (lf 1827025) (lf 9371954913417183887446) (lf 1827025) (lf 1827025)) (node (lf 1657386792662171752) (lf 882802293383659532) (lf 1657386792662171752) (lf 1657386792662171752)) (lf 3309929))) (node (node (node (lf 9740205152083120300036) (lf 1008898686447255592) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 8781442908838841073806) (lf 9297969753449839362088) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1007711) (lf 1130537656821645332) (lf 1007711) (lf 1007711)) (node (lf 8121147509) (lf 882802294054748182) (lf 8121147509) (lf 8121147509))) (node (node (lf 14161436819) (lf 963886874261880899) (lf 14161436819) (lf 14161436819)) (node (lf 991285) (lf 9150593961442522431532) (lf 991285) (lf 991285)) (node (lf 1089999768121016482) (lf 1130531062973005892) (lf 1089999768121016482) (lf 1089999768121016482)) (node (lf 3162371) (lf 9076734924254977064998) (lf 3162371) (lf 3162371))) (node (node (lf 352291) (lf 1008901980485435408) (lf 352291) (lf 352291)) (node (lf 1761481) (lf 1116991671688364084) (lf 1761481) (lf 1761481)) (node (lf 1117020815994978472) (lf 882802293115224072) (lf 1117020815994978472) (lf 1117020815994978472)) (node (lf 3309881) (lf 1153052362329145452) (lf 3309881) (lf 3309881))) (node (node (lf 8560081976655523119240) (lf 9297933719155262193694) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 6510223377) (lf 698136016694919176) (lf 6510223377) (lf 6510223377)) (node (lf 68727597867061) (lf 6051198666989325418510) (lf 68727597867061) (lf 68727597867061)) (lf 3252619))))))
set_option maxRecDepth 524288 in
private def p34401 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xa9c88f91271d9e112c23c812f095e0cfc326ccaf1da1192632684e50c9132be65786951d9a17a432586490a6a4102893c53f0cbe4496348838b1d9a0e9475d9123805243d288fc05100da448475d835f00520dac88e8423084e0f447678e3d1ba6112c01f911f0259448608e853f074a0e2c221815308ee04b40238423223f03c408d511d80520dac87a84231d9a146433b511b8cf61a2c7668519222a3ab288cc3a51d75445e28c8634a22b1504889c1ef0aed44462a08185221d41ee0be82cf20f601f2887d0f1039944363498ed0a21709ac8195109854e0c12883c52506f1436686c8768a20b0b3c34482b12207416c86651018a660b3c34690cd20e243f2113c233044e0cba87fc4f90ba943f62818562a1f700940a58e3ca1f316b487bc4f90c5d43d61af851121e710941b550f183de3ab2877c6d71da143b625c8176a0df0e9c83750e980d615341d3838b029e43a2875c41508b543a625e803d08b610541bb50e78bd6149427f50e582a238f2871c42706d54386028812d000a01ea86fc02900f5437601f9094a1b70b6486650d98f121f842af50d7804e008c6e950d58fbe01ec869c7c10e3943462a482f180be0e2a177c2ef06360bc2867c0372141417e0bd905ea19b05f486150cb82fa0b440ed81b920e21592864c7630e4b1ffc39250c782fa07640db90c5a0f201ea861c53300b206e2860c17d01e60b3c0dc812d0e771d94164c7e90e750b161648313058942fe3a8816a9fbb01ac7ee50bd8276130422d4fe986ae3fa285dc3af0a3615d231cc48909060d4c3724633830601040d345b58c7213bc31945b18b6a13b42d848118d42029c82785a5044a20443b8c7f10ee11dce3ca8772a173082412e50b78a5206ba85ac42f093d42ce2f58630a16317ac2928630a15f0d441aa81cea15b0d3c17450a98d1a42a2855c4eb09da1752854c68b1ead429e3c487e0a14b14847e6419382f600b41108192a147024406f50a1812202c284fc6ab0d521bda33bc5eb0c6919ce33984f50ced3c6e78c8f1b0bae3c5a84ec1852137152c0e7509989420df284bc81f0f0f0c3c3ca8786a12b0244057509382b202ba848c4170bed423e40487f49e531a34794508d830e084400f508b8dae1752844c2d10371421e00b84fea10b011c21d508384de0a32840c7590fef1fa43fb507f85320cba83ec1850a8e13fa83dc1b920f31e4c38a5077a0ee265c2fe898ca0ef17fc30089bea0eb01e43abc75720e7202438b50718f261f5a63fc2ad18fd1fb635087eca0df00f41bd506d89fe1ab42f8849ea0d7011c1bd50698a7615da833c02d006a36f2832c2d11505418e0bd81928d671a8435950618d5a17b424f505f855a14240188194a0bb141c1ca8562a0b70c143af88070ef1416631586c6a0af04ec2608172816f131c1ac86e6816702cc00680b6a0ab1aac25f866b0dc9414e19e835ca0a3189c30a84fea09f169435b504d8956412e265835d0f921f2c3c850498d52129430e86caa08f10a40ae5045877a1abc26185c70dce0c742c846c98d521b1c36485eb0a3e13fa381c04706ed1c0600487030e01410e355864f0dca12342fb504189961b4c81fc8170f851d7622c875c9e531a14794503d86ae1ba281dc51d03d615e2399c50903251c2e3858732a0730ea42be5037885a10c424f5035899205da819c1850a8207bc0e5475d85ce1d72818c09704e2037a817c64b09be158a816c5190aed40ae312869aa0530ea4813c53f0715409614c82eaa04740243bd502186660cd40d7501b800e000480d83048dd31aac374501f8fd21df280ec1830092007a80dc10d0e5e1dea80cc51b06e9405e2908374a02b14841be472f90121cba3f2c8070fc9404e1ec83df08a2127a808d0090fb1403e294804906f140363e0879ca0171ecc804c8090ead401e22184768ebb17ac33a470d8e1a1d7204dc159013540161338261065d400e2068176a0031fa43da4fff85622db27fec1851fb93fee0cd801e9fef0f8c7fb4ff98b6e0a027fbc3e105013fd635581cf0a8e152c3744ff3830a073a7f8c20f050e0a027f7c5d301ba0a027f6c111022e007a7f5c3e319bd3f667ec84ca9fd31aac26185d30dcd3f9e0c2854d039d3f963cd87318fd21cc27f1c5eb0c5d3f8635486c89fbf20243cc4fdd8a9a07323d6c8190f593f6e3a187c48edf203c3b74fd9901a1f127ebc79d0f821d6a7eac573076d3f4e23b8fd18f3220243d946e38d561b8a7e7c79910121f627e6c5850b593f2e107827c9f9314f42ba457f8a3218c427a85748afb15f4275857e9f8f1c4440947ef813a164c7df45e39f6e167440885e30e1f1c3c3f74fc5902e202a7e1c32305093f060c38189065d3efe10782469f7b155c2f246b58d421ad27ddc78d0e87203c3a148319062007a7dcc1030bf210ea7dbc59d0d6d3ed614c8fb3841e0cc41974fb183320a327d7c52506f53eb63aa8793900e1d7a389c7130f251dde3f887768eeb20643ba4fab81ee007a7d4c41508753e9e0cf82008fdb178c35b87ed101b203c4064fa5867e0d740b68fa38f161d2e40c874a8ea320743e58750902f206440b4fa18662090a7cfc35d1f3b205c40c878a9f370cf47ccc35d01461d1e3c8815f0e231c443a34f978146057c7cac0eb1f271d0c40787289f2302ac052896e9f1f12bc7c6c33f02d53e2e2c88329093d) (ReplayFast.packedGroup 6 0x2ca037c1651d5a076474f910b1d9608cc8b48dd303a201bc8b38ecf0a6a15040c281cd059619ec737844b227617a432587fd0ff6202440387990f62401a0b2cead02ca014c02791651d3d05968ad823300f61c743e0876721e63b3c8448e9f22d2374c119915b00f643cc7678715100e1cdc38f8789100a1ee429f91331d5a32c46568185039a40cc8b182cb069e383c0b28e6f05b6059e113828e82cb19ec225812f02ca059c3268478a1e71c7c3c487b90e2e20243cc915b0cf61a447669007a00e43d487951339d5a08cc33d856f0ae615ac0f78e9f02fa014c1c5911f22b601ec38b871f0e3a20243c487c10f321ee43b381b90a723b3c34890071d99447e16882cf22663b3a802c799084e20243d9847a846740141198dd322d2447a119d0050466447a88bce3d0f3b03cc0964233a00a01bc0e88cb1195a06142a081cb039a0d3c756910b04c23b2c89f8ebb22ce1e7416d8233065d1e7676785351cde3b3c22582cb05da1a1414c82a122e21e743cc87c11012200c3d9864b08ee17a488b517186be43d41b591179d9a108c88b51678a8206140e881cb04c207346588cad224208ce119828ea00b4014816c053009e459c74f5005a05a3a7c8028ecf22b64314844c53902fa42228b7d0c5037140b68ad902ca2db458c756515d8a3645728b5c419093d45a607091679d5a45968b18e0ea05b3ab403d81ef227e3aec29f871710121e6487a902d1d99458e1349032a2c313dc00f515f8a2e45760219134a23b014403d5005a00a3a7c88e915b8042455e0148ebb226f146c89ac3a506f14476029807b0e2e1c7440487c10f321d9c3bf9137226a014c0be853d03720c1427382a7223a450e75d91258a364492895c44f093d445625e849ea00b14f46588cad030a43c40e581cd227e0b741738ebb1cde0d7c014805100f61c5c4048799223a43d41b58ecd08463ab428c85eb0c5e0ccc80248e7807e02ba131c8090f3243d203ecec711ce445403e81d922863a7a114c2630452025c10d511580fa447c88a807d89c6136c8ab8ecf00fa44ac2a0850121e215e41d291599da23aec34a85111d99455e886912aa2ab193c27f512b89c6136c8958ecf222601f674f805300fa1c743e087672111454e16581cea257136c27191131d3e014c03e87170e3a20243e087990ece06e4165912b08b241ec73751138a7e14048898eaca2430b74171832e91cf3b1c89088e6a2a30e942bc514f8f1220128a6c8090f9e13a28a5c18503994486890911ea293201c3fd5121a242450e29f818503a2072c75682691c1e013c8a18ebb228f0e948a2c51b2281450e01480770e2e20243cc90f52275450629f8578a24314fc0e8913f1d7600a488a8e9f00a615dc28c91211d99445629f9114a27f14fc1d2913d8a3615ea88ac18503a2072c75682691c1e013c88a851b0a323aec7668029224343d48398076a23f076474f510f8006032a879c51b1d7541ae002812c91cf3b1c473910f0cf6145c03f87170e3e1c7440487890f821e643dc8767223e3a7c0be8053200e3b3434891211d9d401e29f9007074a3aec1af802921e5401e1c5906b200d44ee76691398d2a3b42835c42320d5447e887807f0e2e20243cc853f0a2e43c42bc83a51d7600a4768835f06d6109434a8ecca21f447c767807f0e3a1f043b3910f1d3e44b60be8053224314e4844510f80fe447c76786850a7e06148879120a24f16142d7407f80fa000403f51218a7e145c38b871d10121f043cc877f060a0a9c2ba9121074a0d7c75d51218a7e145c2ba83a51d7600a487a836b1d9a108c76886b90b69447e8908e9f00a601f438b871d10121f043cc87670efe44d488f805302fa14fc28b830503720a9c273911d1d7644961d28574a2434484000805100fe39bc38b845905ce20243cc912aa24314fc28b807d0e2e1c7c40487890f321ee488f91212256110c23b84230aea0e9475d802921ea3b348888ed0a24301f438a88070e6e1c743e0877f0e3e1e243dc871710121e6403682cb05ce39bc18282a722423aec1af911ca23f14fc28b868b1da23b34888857508460e9475d911986be00a41b5510f8596443a87bd0f70b5544462f586b90c5d239e7638ec922223a7c029853f00fa1c5c38e88090f821e643b388e722320b3c1688e6f1d9e1164892511982fa06e4657c539221a3b3a473ccaf00a601f438b88090f321c743e08767226e1dfc88c8e6f11ce0b4476784592255239e029817d0372239c1828b8b0a720a9c1d28ecf223a3aea88cc05300fa1c5c40487990e3a1f043b391370e2a201c39b877f0e3e1e243dc82cf060a0a9c88f4caf80a601f438b88090f321c743e08767226e1dfc0be853f059632bc0dc83051cde139c29c82a71d9e449c896911d223144de029867b0d0a1a2c7688ecf1d9a17ac28c9131226b0b2c167912b22671164737513182fa14fc0dc85371d961b5c2ba837f0cdd44468888ec8a0d710942148ebb20d638f288dc7430e99444688d9110a25f085c197512b8a7e0e2c33a83a50bd63aec8918ecca23714fc165911b195e39bc8958ebb074a44b2895c029225601fc839d0730f3144b609f838aa2570d7c014836b084e01fc21183d11c7a1c746e980f70f8200fc3bf830522530a9c08d4caf8596014403e87170e3e1c7438a88090f121f0440387990f7220143bf8737060a)) (q (ReplayFast.packedGroup 6 0x191c81e91528ebf1ae42118431085a11ec2d584c90b0e1be4261849e8e7f01bc067854d1ada1a34756912b22da09a47658e0f0a5e013c3bf90fa819f35b40378ead0a9e39bc02887211d9e033c74f82010b1244043af8ec9100e1c5403d90d7046e0a3a390c44b0e7d033e037854f00d615341c583b7030a35b473780510d1a3ab46588cad216a445c03d8e3d21ae033c8c7852f1d9609ac84d82e305ba089c14540cf8fba1fa43da877d0fae201c3908d6d216a39bc028807b21ae000c01091171c7a01bc2a7806b0a9a0e2c1db81850d1a3ab46588cad232e44248c991752136093413482871c1e02b4067809502c643b41f9519780d6061413583ed07ce426c2199192a32b02b404a83f2a3270b2c17182dd060a089c15380ad2323006408d51098846044423d801f212a132404a83f3098a05da877c0f9093d1dfe38e87c10efe1c7c3c487e100de158c87e85010a0a3b2476685eb1da21a3c35c8675221218c285ac71f0f121f84037854f00d615341c583b70d1a3ab46588cad02a6011c8c7852f1d9609ac1f683e7086643bc2ea84ed06f910ce21990b4a31f011c03785630a021414766918b886a0df239fc68305a61cfc817c531205d46160be8255036d0dae1af836aa3030f9c24f464d82fa06e22c4c17d0a661932114c589045145b6135912aa29f1b5c337513981c201e2895c067030a0b9c84d510985964422888c51f222140be3f08805205d1cfe3c4871f0e7e438288bc02500f5443e06a801ea1f743ec03d510d830a0b9c7ee50f38b0e127a874c51f0b0a1ae42d550a78e3e429c2b05085a14e1c7a7ffc5d320793b1e839807a8feb115489547cf87de127a220c06908b20e2a0e6d10f00e901be763853f00de0e340e68e9f02fa421402f838b0886447c220867b21d2140428d85190a2e3aec7668ec906be10947ff8ecf0bd214e432587fd10121f3c3fa84e90c0b165c30250e99d8e14fc037838d210a462475650c180b243027ffd185088343a4766868b1d8e4214220851b1ffd1106763853f00de0e342209084a1d33b1c29f806f071a421428c8441888215ea842c1cd1d3e01bc1c68ec71ada014c0ec90e9001601a473782cf210a3b3c29c844b072e1cd48608ebb1d9a38f428d843506f54216763910d210943a66b681cd1d3e3b1c29f806f071a0e2c221911f21d23b3439a8ecf08b20e5c75d851b02a643c60238378a1d33b1c89c90859ada3b1c0378397224a3aea39ac1d900a614e433f914e839b3b1c29f806f071a0614035838b21e619ec84281f1039a197c76790f11d9a17a40a88e3d056243a471e8ecd1d7646043fc813f0f1239bc39a917ca1e344e476350859d8e01ac842910b1d5941062569040a10b3b1c879867b1ada462c8c79085059643c48ba50859d9e3b2c29a8ecd0bd23b1c03783971d76146c035853f071a0e2c221864b100a1e2439f9085082a11441bd8e6f008e014488b50859d8e14fc037838d00d60e2c1cb8ebb0a3612f48428ec700d645b28c7cec7221a43ca8c5cec7227243ce037838d1d8e14fc8c590f303e215ec28c8ecd0d163ffe0a88ffea317462c6b6518d8866054a842c3f3090e0de48429018a3173b1c03783971d7643c489f518983f215e28c3c2b10cfe45fa8c2d10d1d8d460e28d803d06f14606288842b0c1545fe0ec905b85a2416c8445143819644c640387208fcf1ffc3f34cafa18243923f5c7690f121faa3c0c8190f020c3a037cec700de01ac74f805f1ada01a4737804d001644c46579142a2af15bc27f5143859e07640be81b90ebe201c38a915700f544c674f81d91cde0b3c8a185391d9e449475d802900f61c5c38e88090f821e643b390f51d9a3b4428c85eb2261449629f9124a2870764167817d0a7e06e43af88070e2a01ec0149142a2fb03cc8bdc42700660432132c265065d45e62148476a2e712e426c51718bd619ba893c517224d45a61658126825300142648129200f058c0bb48d586660afa037cec700de35b446a83ad0882022c01b9006a277016429c90c09fff3aec71e84271d9a0b1421e8ffea26738f476682c50d1644ca46ac06f1ada3b1c29f83ad071645cc22c8ecf22e244ec33d8443029a04fc71e91751d3e447c29c88d522d23aec8bbc51b0af145d60c28fdca2e745c489d853f075a05441c591731d3e45bc88f899aa2e70e2c71e84bd030a3f7432f845b082a022c4d4803d084e3aea8b8d13b0a7e0eb41c581f11d3e447c0a781f122de266a8a7d0890bd2192c8a78768a2df197c177513b875a44ec220c1f91d5910f621e8485088145a6213803308ee1ecc3db88090f821e64401836b09be192a8b3d0e522cb03cc213812d08ee456e39f87890f71456628c913d8a7a15da89dc951060626c2899c2b116c5444e28c857aa1e715040f883b3227940b6019842701e60dac096879700fb201c39b406f9d8e01f40379007814a374a271c03f023501be271806f22ba4562271c06f09c6076480344e3a05a01bc8798e6f09c63b3c8ad807b0e3a1f043b39089200d138e8ad853f09c6136c22c838b074a3aec2888ecd0bd619d416582e71d3e014c8b750f380de456c028807b0e3a1f043b387fb200f444c74f47fb89c6136c326c2cf037108ce021837882cb09342e1406f82ca07446588cad03b23a7c75681850a8245a481981cd1ba6099c03782db044e) (ReplayFast.packedGroup 6 0x419e0a8843aa0bf146c1bc5059898e05ca82bc2c90011415616782d11ce9413e37f8796a0770e6c1c78ebca063408428380330fb23f7c1b5502f877e0fca810c5070ac13ffe2a2838a9feb43240d94fe78d3e17ac34e4fdd8a420de27dbc6850d1a3b6240cc05710313ed61a782ea9f170efc00f4ed184aa3b3e06590c9036d3b3675781db1d353b2e1358ec98a8e072a444c731001120662ed8804901f15341c54807874e2222402c5332195200602990c68fff076483d45e38d42178a1c2c53307091fee029917e8fe3076c88047e9830a3fd23f1c6af1f151f5629d91888e6b0b4439a47d380a6461a3e8c0590ff51cce0bd87328f971a8482747c98d5241620c8c17b0321065e0bd8196831f05ec0c7419582f606520ddc17d037506ce0be81b2836f05f40db41b582fa06d2367c6a30d9d1b5635186d48da31a8c36847c18d423eda35bc6a10d6d1b4e35186d28f7f0e5440247958d1e44423a9c7950ea51d263ca87488e5b1e5439647a58f961f223c4c7cb0f491c7e3c4871e8e131f0438447b78f821eda39ec7c10e791e8e3f887a28e571fc4395476b901e1daa383c80f0e0d1e8640787a08b0720642c1478390321e0a3dec7e910011eae3ff87aa8dff201c37f45838fc6160a274c7d509d11eee3e984e88f0b1f4427444818f7e12023c1c7bb09011dae3de8480861f1e1418747078f060c3a106c76b0419002638380088e0b1c1400446ff8dfe0022384c70900113aee28f90f89d5b06148574e9f830642da287c6ad2121064e28781929cdf00c48334e3d82aa415a707c1e120bd374e0c190209adb150481d4cb180c640c2080c157020117de35685f68437061c10d46e18d561b82372c6ab0dc91b9e35586e6839706140e541c9830a07220d7c183035d06b60c181ac8353060c0d441ab830606aa2c8c6af0b211b1e35486c68d8b1aa436246c38d521b0a152c1890549069e0c181a682e705540b946cb8d521b2a657c4c31ffd11062a48440995b018c8b148f586a6415205bc6ab016d1da60358fe68c8f04c400f40cf872a191a037c0cf029e01ba114c5eb0cf106e6299817d045206e2037c0cf0ed239bc03780551c1e1534756824b80ba06140f682690395091612283150495222601e910684c30174045406f80de1da4067805d04c20e341ca8ebb007a022c0f68eac901343d47e8847a8fc3175c2ae473b80b205f43ce873b218503de1ca80f68f330d7c283839520591da60678e6f1d3e0164037853304c2076c1c68caf0f32033a130ce6f019e01bc34682611d3e05f429981db059e430c3b487890f721f8482e85631d7614041d3906f084611dc3ccc4430896434476742619cde01bc34680cf00be06142a68ead03da3f740e582cb04d609a4130838b088612f41f98495077a116c32f866511ea13fc28081511c7a44cc81685251d7509860378ead030a033c0f68fdd059639bc34683a71d7620240378507030a1534067805f03da072c1358ecb0a5e09847ee868d196232b489088890aba1e643ec488980de175c7648235051d2026767844b22cd1e66404879921ca201601980f68f6b14c411490da8eff16142d5477d8a4208ca3afc28d1f660a3a39fc34f1f691cde0b780de8b13076c2c447218a86453a38ed0710ac11af62c284fe8c8f00cc82e8fcf01ed11560ed9104870b076c3419089045341c42b140cf80de35b40f280ce839f456c0964129849a032a067cd6d00de0e8406740f786be141c87140cf819e110c7568d6d00de1a3407b804d00a601440278e9f1cde383c0c2854d08b209a476781cf0596051c81787890e3e01fc05290a31ba503de07b814b00de1a340678d6d0a9e39bc3908ecf02520e140358e9f0402447c54c865f150504a6067806f0d1a35b473787211d9e191c2a4844f08aa03dc7568cb1195a04a4114852f0a663b2c74f826b039e197c33585d50b1a162c890849f1da21af437a422980de08a48c78eba825301bc6b68e6f0d1a033c22187d70fba1f7c40387e90f821cdc3da871d08f204a403d464780de153c0c28e9f0402447c444865f10ed03de6b6806f0d1a033c2218ead1c7a445c38f871d0f121f043dc87e1100a1d9c8bc84791d9a13240a9845908ae01a47678531211240bc2b190fd1d3e0b2c26f8ec9030a15340e78647207a3b4435c86f8819f033c0a580f6845300a486a905c81ef35b407b8e9f00a601bc299868d1c7a445c38e87c10ece422476785490efd03de06780691ada01bc3468ead0a9e06142a6838b076e1cfc76785310ebe013c7078269039e0b8416d877d1c7a03dc023801f045202443ef8dd320371f04052871d00fd1df6067854d00d206147568d6d0ebe013c7078269039e0b6c17082cb07d20fbc037873f1d9e14c42a7838b076e1a3480d82290fba1f7c3f487c10efa1c74182807f056202947668dd30a4a426e021837c845301bc6588cad0ac643f42828ec91da23b3411486b9065e08d42d8501b996232b4211901b056240dc766475f819e35b487d806f0e7e3b3c298854f019e01a42a6838b076e1a34756871f0f121f84402856321fa137c764875f0c8f06141358585039e175416586cd0c8d1d7e0378ecf0a621f842b185051d9a43f4764850109be20143dc8cb1195a3b4435c875f21361be425c84d521ae0ef42d550d7a0c2127c85ac0fd0841426e0c286cd0986))) (q (q (ReplayFast.packedGroup 6 0x44248ba82cb10320e9c0b387271d5d2a1e10b84fe8e4f1a340a88819071a01bc0a787268f5312343ccc49507e51c9e7558e6b1c72141c02a87bf0f321e6c7ef844b205a1cc43ec8eb922fa0ac475a90fb21da15742978eb284cf3ab43ed416782ce02f402e81ed02a23b2c33d80bd00ba061440c8fb70a9a45d488682dd0d1a1a2c76b8edb0bd619bc36c83f3092a0efc0808087003d059e0b3814f00de038c05e805d03da3b2c2a6917503960d3c3ed82671baa00dc3934267817a01742a681ed22ea072c1a787db1032099c283805d03da0544765838d00de021c3d4852f0bb615743ec8fdf150e1c9e81d81768e47112c32541678e46015439380bd00ba07b40a88ecb10320e34037814f1cea39c4739854b074e45d4133852f02ce072a391c14f0e4e02f402e81ed1d9620643918ed9074e45d475e82e30fb601bc04383cd02ee40ec6ea4723829e1c9c3914e318c4a188c1be416785ba059a391c0bd00ba15340f6917503960d3c3ed826710320e9c765838d00de054439182dd0f5214bc0b347a99c821e7681a8e4282cf0d3c28381ed0bb615743ec8fdf0f7e1ea46358c6d02cd1c8e05e805d03da3b2c770852f0e451c9e05e805d03da3b2c40c838d00de1c9c02a814f1ce239cc29882670bb6141c2ae87d91fbe1efc0a88e308e4f053c05e81ed22ea18ec02e854d03960d3c176829f049a0b2c0c28819010e054400f808d01961c9c1648e691ce238fc83d879c9cd318ec298872382a2206404380bd00ba07b47658185071a01bc2a6917504ce072c283824d069e0bb414f801f011a032c39191311fbe1f5c3df855d0bb639023d4ca870f51385627985aa84cf02f402e854d10320e9c1c6806f1d5607b476581cb04ce1ea40718dd1006e053c81d8e148f5301740f68ecb1d7e09342ed87a904ce053c20584c91c2b1f6c0bb4e1385fa26523edc4c502e51ea629787a90f561f943ed85c309ba157258bcfcf0ab91cee346855c817b02f4705881900de02f40a78151075a3a6c766873b0fd71a34757473b80ae0e341d3873b1d823aba2e2c53b0a2e15da05ed109017a171433d868d0d161a147088e1322b238522e2c819075a02f440c806f0b8a1a3475045c59f6e015c0a7867b0d1a39c41d385490d160b3c75e8ed71db60f342f590ed1baa19d43378ed5162e1b3429b82550b8a1fac0dd40bd90320eb405e4e378a3214f434885769c130d4c1974e0389461b0a3cbd00108f102f605e8ea110320e9c74e8e09071a1e5c0a88e368f2f1efc2138e430f2e1e6c264807d0e6240040a78ea908ee39a4225805501e645f475382b10a923a940bb868f0bd6058c8b48674817b20641d380bd1c22383429981db20ba033c3eb8dff0f2605347018db980b21622543c7bf150d02f640c83a7017a36e4037838d029e40140a88e71059e015c71f80f30066109c8b2907b21c611ec1ff9054a1c70d7c02b817d0f661ec47ef870100fa1e4c1b5812709b6030c0dd5055806603cc26490550f2e01f48038126a0ab3b6c87a8ed707fa1a3c4ea500583b602f2761c7830e81390e80287be9b73076c75e473b8e763af476c8e7120f638fc16c91648e7714cc39d8507019e06e471882d91c851cee7368ec31c760b64225873a950f0f346dc47b58a0e1ed205ec81900ae05f41d39109071a01bc543814f20aa3b0475e8e7106be0b3c0a88e3f01e600cc21390e303661f4405e904f06d5438e3b087650e020b2405d8126a0ab015c4ac8ec102a23af471f842712a610f43478eda9d8314cc76087d70f26054429985891cda033c7184a8780ae0e9c1c68a871db23b0c29990e5019e41540a68e42950f0e9c1c6814f21c60bbc16c844b150d44260448818a20b17c43905101894210e287dc5db1d663adc75a90ed1d712c5e76a85d91da608dc58b828aa1f304843804ec18ac6159428285070bb63b0475f8ec521db17ac3478720a1cb141c34681b8a197044c08050c78a0a1a242b1507b88963b62816c44b1d6d3fd6262835102e51c1638280ca819b3fd40664db1806643d258bc34f21c9206602f838b09d614b47ff880f204e43448168db1006e053c8658151011640ec40c8b17098a2e1281dc4b9170b0fcc593c095015d2c5e49d806f145a1024517481980de20640fe81d105de0de459380c1162e32bc143903b170a12e48ca503b8d3640ea5c2cb8520773edc83d4b858cf61a7437c86b9218e2e1474e80cf1c6d2e1616787f1170a112c76e4b27933604944d54b17962e049459348199ce239a473a8e731f6e2062818c427206140b6037902d20754396848828484c307c413050d58a7a1a448b8509186460ba2816cdb1006e017c8484dcd853e0402382c7250e0936c6857806f1b9a36c41e68e0c9b9b41bc6e64dd783da01747654dcd80de42bc81d814f00be4344407815105de438c02a90c7205a038c6e88dd721aa3732863ced91d420b64863502da1ca3a7471b8ea706be141c169844b20594396167899aa1c739c47368e751cd2141c02b8384a1ab141c1c2503b80be409c81d47538ea61202865ce0300be43444078e151c120b6422582ef1709431e2258b84a18707c42bc456786f20ddc292843a8acb159c26d8564a16f05f4167858903b606e43b084e10e013ebe21a8faea15f017c01e9091871613ac1bc507b976604945c548058d062012837c05f204d) (ReplayFast.packedGroup 6 0x1cc408650339efa07bc7838537005a369c02981f51dba073488a87250e6f06dc12a914e8e4b00b46d380270ece434c03d838d072e3d2c021905e839b00b46d38f5f073a3df40e681ef1e0e14dc0168da700a607d476e80271ebe44548998e2d01221c9403d87150f26442474a80610e6d1c9601691771b4d07367af9115005a369c0e68f070a8232b4716804f01ca459c03f87170e2a3f7c898806b2066093406580030e4a3e0487a8f4b0ec7146c8a847258a3215dc34a8f84839b44547be802d1b4e014c29b915d1c5a039412a81b70ec61d9c39290d3039945767be8537005a369c02991150122459c8ae8065074a3d2c014807b10021c54126879301be44240b78e94a2bb45b40b78091005a369c032915d1e9600a406f9177849a20028b6c1b11d2a0bbc8b4c2cf1505459e016839d1b4d45660168da70042009c0d58edca287146c7a551338a6e014c072911f84aa01e483c81b6a22b00b46d3911522663dc48ac91431bfa010488f51659e9600b41cb8da6a2873cc48998f710042002c8a191639e0e00b40ec8da6a29f0f8c7165143805a369c65690331c5a0934027808f01c201dc8a18714a26700b40f28da6a22b00b46d391151bfa44cc8a79159a2b23b7428e81d122b70e348a05159805a077c6d35133805a369c01191331c5a013c07080770e2a44c48a7802d1b4e0384047804f22b23b740ea8f071e6201ac0949032a2b314fc0e8851d226a3d2c1e68f5f075215e2899c02d1b4e45648998f70a2b301940e8802d1b4e07747838f3104d2454e2a681caa29f07947b851339e6232b40ec8f06a22b00b46d39115223f077c76e511583a200b46d381e51e623dc4841c22f2105444601982ad0329442602c82cf0c9943ee29381aca1c70a641a782eca19f120c22d4fbf86623efa85bc1191f51425e09a8100a10714740d5507b882a445282bc0350a2a40ec15690558f3e1c340ca503b884e0daa016c02d1e61401629d85749dc3150428e8ed9a296072c0d6873f03551e6629481ac8767425c367402d805a38b40a88e6507663c1c02e81ed0f320e3476c8ed501163d2c01d80371dba37f40bd808f22ea203c09f8e9500aa0ab47534ed99ebe1e641c683b31e0e07b41cd838f1ee23d2c2a091769dab00f41d8808a9d8314a40d5479987663c1c6eb8f7d03da01740a88e650f3237f401b808b074e0eb41d58f4b1ee23d7c29785db0a0e1efc7ef873b8fb21cea3ccc3b31e0e07b48ba82cb00ba0544732802d1c5a023c01587990756203c0458443007a00ec09f8f4b1dba3a541af817b00aa03cc82b812c8f330ecc7838dd7005a3d7c3cc83a71d4b0f347a5479980ba203c25e814f0f32116a739c22f03550ece0a78ec11ee23a9473981511cca017c29f83ad07660e2c0458f4b097a00ec213845b1dba10540e98a929d83076c2998ea51ce600b4716805702a239947608edd00761a340678f4b0a5206ac1178dfd011e00ac0a78e9501e642da760c5091c1e14cc80487d91d7b1a342b14ea59ce6054473281d103f207cc7b88edd0a66383c8088ea49ceb065476e4e739ce63d7c1c6802d1c5a015c0a88e651cea3dc429983951e96017c01e808b03a207cc76e8e0f0eaa1e4c0db825507c23df273ac38d005a38b402b817d02a239940fc8e751e96017c29f808b0af200ec01b85191dba37f47c082b3011e3af4753c03306be03cc444917c9ceb0e348c14e73871a0e6c1c78f7123063d2a738c05f1da900b602d802d03a239c476c8f4a9ce300b40e88e731dba39c47b881db1e0e09a41464e71805a074401d8e75076a14747af81ab045e39c273ac02d03a2016c045803b1dba39ce0f081d31ee232b4783402d9dc207e47b8802d1e9639cc1c88fb69ce700b47a58ea71ce63eda016c3a7007a3b840f98edd03f23dc473a8dfd005a14240f68f071d8239947d7814d1f023a541578059032a3eb42c44ec19dc207e47b881f31dba3b0470790090fb23a941cd8fb787c63d7a398c7310eb13b8602d81511cca3b847b883b31e9600cc7db803b1dba145415681950eb21cc48be8ebc9f6f016c045838d1d4d0ece01e83b301153b8676081511cca1a340678f4b00b63b6601e8ed7874e022a753c05b1d4e3dc40fc8ed5875a022a760c52d0a66092c7834ea79cea3a9c7388f5e9d4f016c1d5808b03da07cc76e8f071d4e3994707875b201a1efa753c14d1d2a016416790e49ceb00dc1f18f5f1d4e3b5473a81ed03e63c1c76e85331dae3d2c1c88ec09daf0e6c28485330ac21f643ee9009203e383c73283a71f5e3e04346814d055e0c141678e949ceb00dc02d808b1cea0e9c7a54e759dae3b7402d803701160e3476a83e31ebe3a9c73a8ec11e0e14b41254ed7806e3b260488ec89dab024401b81e11dba3b2611780b09d8300d428485610fb24024831821d219d3af60a78e949d4f176c1f88f7c9d4b07cc76e868d0a12158a73ac5331d4a39d48104ea58fb21f5c7ef87930f7e39940a68db91d2939d62ed8f7d21063cc2739c0371ce30f346fe4e118a6607740db4dff80a6077488b4819938e273c22e89bc8f3b09e42a38ff284cf09e47644167803e050406f40bd817a01742a6816710320e9c70683ad1c220e340a8814f1bfe099c346879c82cf059c1d688189cd31dc41874e418bb63aca71fc299057d37562a581ca8e4f0a842874167817a)) (q (ReplayFast.packedGroup 6 0x369c716804f09c23d2c0148d3b00f21c543c987172012073478380c91d2a0b3c2c487d103663dc412691511e6103260a580c89bfb13e431a4d3b9c5a00b46d380e51ebe34ec26b8f849a7700b46d38e2d01ca3d7c064876d09c23d2c01481cd1e0e013c03d87150f26052c74a85891ee20ea4207476da2ca138669c84e084a714240138533009e1c5c38a90090f261ccc0ca8e110c9a0a4c12782530f021db41124d39839a458a270ce651bfa38b40168da709c23dc47708f5f01ca459c69c44e189c239946fe802d1b4e38b402783a11e6202cc1178f7c9a7334ec270c1cd1e0e00b46d38e2d009e1c543c984e11ee214cc69c4e658192011c0e68f071c5a00b46d384e11ee207742998e651f5e3e0428283a10d0e44e484285629ccb0734783802d1b4e13847b885331c5a07741c691390e2a1e4c0278d398c9a073478380c9059e052c74a47878a3643c2270c51b01920f1e023913481eb00941cb903a819339940168da7039a3c1c0ec80251c5a013c73a84db09c2453c7af80e500ea1c5c38a90090f2606dc3268f31049a093c12982cd0516087406491591db903260168da71cca00940e68f0703b238b402780e500ea1c6c800871522621c5c0be8d39045e37f40478701079a0f1c07a81071e961e1c8078481071a032425984af08e54566156818e9ceb39d47af914f87c2000a73acf31005a369c1ce81cd1e0e00b46d381d91cca0094716804f01ca01d438a87930e2e40248a78f7122a209340d980030a763f7c81d8f4b0a360e942bc81f505ea39d28a8c28d051607d410e90631db9453e0168da71cca00940e68f0703b238b402780e500ea434c3ef87150f2614cc1cf864d05f6158a819c5292065445629480491db1429e86980749f6f011429382bd03593af60218376839b07347984d3b805a01fc6d345ef8a5201241be41cd8bde000c135854703a207322f7c0030bde3dc4035910a8bdf000c716802d1b4e17bc69d802d1b4e013c89c8dfd1d7a3df676e802700f53af60168da703ce08bc02081ab0a52437c7a545ef800609ac2a385ef1dba079c0e645ef800600b46d385ef1a770e7c1f08f5e8bdf000c135802d1b4e151c013871720123a947c08e0f1cca1da403590d30fbe153c1f08d3b0baa0d4c34685651d7a3ffc1db852520fa17bc0a582ec9a7713b400183e707da0f8486987df0a9e00b469d8d370d1a159475e8fff076e011c8a24ebd80060f847af871b2002110c1fe84788e6313e42768634839b01ac0e5400380063af47164003839a3dc47be91150e62429c76e85090a5e000c7db856080071cc40018dfd222a00b46d3901b0fbd3af60e68f71214e3b742848731000637f47be852f222a00b46d38ebd22710a261348288a273008c02791389f6f176c7db50a7a29e434c3ef8731039a3dc488a8f7d0d1a15942ed90a71ebd453e39880031bfa44540168da7223f029403f50a7a14e3d2c864c3a3201d429e86987df1efa07347b8852f222a40e6346905ca06701241bd5011804614bc07385db214e01e2398c02d1b4e07341d08f70800707347b8802d1b4e0e8400141678e620652001cf31005a369c001804f1c5a02440298f07030a014474a804d039a3dc48198edd0a123df4297911504d21da40b383e3008600fc7af8f4b1cca176c81090112221000e0e68f7120663b7428480031efa14bc88a802d1b4e01ec75ed0d30fbe3af2819c003222a00b46d390331c5a013c03d90331c5a40e47985033808240ca81cc02d1b4e013c02081cd1ee23df438a90d30f261f7c81c8f07019709547084003839a3dc47be802d1b4e34ec69b80010042000c0138029004a3b747a58e650a52420c7af911f229e38b4798822f22b2079c783825501964324708514f8a520fa41f7914588660df288fc02d1b4e03948198e2ca1070e8c11950399efa07347b8852f222a08bc0f381ab0a02149c2b186891f0140ce850822f1e6107360e68f309dc3146c1d782329da3011c7d747cf83d63b823d5c3e90f9d1c663d587189d4b0abc8ad44578a321a542ba41cda22a3df40168da722a207346fe8ea503de3c1c29b8457206638b404780e11da140ce0168da707c60e747af44579efa3a940f78f07005a369c0e68dfd22a2445422b8f5f229e1ffe29b802301c2447a22bcf7d1d4a07bc783853703ea3b740168da7039a37f40119151222a34ec69b80e7210644cc03c87ff1c5a1c5c74a80652012409c1e6845708a20fa47a5849f0a3643c473282ad032a144c7c0843120313a960e6903320724514752515b8a2606528a1c2ad14e93a967af8ea51bf940ce0168da72286456c7a5851b0a7e40ca8adc02d1b4e07346fe802322a244547639039005a369c0e68dfd004643d47c08519228140e681c9083839a37f41e683a51e9540e61d48f5ea0670ebc2bc473782320b0a392c29905d907360168da720660734010802721063b720e6c1cd2066454488a8f7d005a369c81c8f070a6e1cdc38a807b071a14fc1f185791c5a147412a8edd0e4a06da39bcf7d0a6e07348a891150f261cda81cc1cd2066454488a802d1b4e15048ad807b0e36407c1d4903922ea35b42bc867b05963b7428c8305055e3e028adc541071a15f46b685790cf63b74280851922ea3e0416582af032a408e8118304a2a300b46d38053009e3c1c6568e2ca287456c1cb91428e63) (q (ReplayFast.packedGroup 6 0x7641ce913920f2023c071804f199e3b3c6979213192605f401191390e2e40246738545059e193486684e71a3e1c040798c7b078e32dc0fa8763242d0f1e1e68ea51a0234ec1e35213999e013c909839d22721c5490c87930c9a0b2c90a52198a6614e468f8d3708820e9490bc3cd1a014856027815702aa01a40a484592112000a767c2550a6e3b3a909c1d9199d48461c68076818f05f48988793036e06cc06384e7023e1bfa62cc4b502d930fe66781dd1a3d30be28181dd0ac12ffe035915297f72ffc5fd80e101c630625fdcbfb01ca30fa5ffcbff185e039c62c507d82aa05da444c889021917162c2831f064a145c2e2907d0ca60bb2907c5170af148361da8c3900ca3154070805f1821482e278801e8763148401e83b106f1482609f865f05d9481e0ab8159007a007a4b2c0ab12c948160c1803b003d480e09f8152a4033eb40db51e1804e008c61a5161808a4782801c2bd02351af62c2907c876b32a461c83b519c64584608802303ca0e8488f871721a63f7c80487df0d1a400c66d850721ea032482e868119de330c296852f19e6147c2f581850d7a33aa801c15702b240748018ca3003e14240c285630a66330a8b0c3b519c630e4194831722c2060c0c28241194607f40f080ab10dd45861da8ce319524584900815702b2007a900c03d007600e466d8ca318e2078482b5161872a45841c683951fba336a8b0c03d19b51a0629886810ac5400e02480471946383c63843b582ae05641da9003003d430e0ef807aa14f076403d50039952060c18b8329048213ec28b85ae9003055c0ac9160876b32a41da81d1240a14fc28b8155200615e21dac3b5214e0f8490143b5a14e336c61c9201214e336c1da8c11072e32a461c8329062e20040228241223e1c5c7ef912319de16c435c8cf69003429c66d83b518220e5c67580211872122c24c8c71009610e4213911f0e2e3f7c07a84db218607ac661880104aa0f8c62a50c3814a254a1dad0a719b632a428b8c3906520c5c2458499007600e41208c710872109c90283b5240e1504861520799d60ca418f8cc304fa47e462a82551582028c4bd5205a14e480e66d8c3924030f3466f44e98e1a13a2853cca918720ca418b8049007a09046518c1103be429a8fac2d114e5429e1d2853f007a304402380491946122c24c90a7217640642d8861d0875429e0108cdf01ce0e7403f8717201233dc22b8ea519dd32a68fa8ce71872480466d803d18220124651802106520c7c654839d0742337c67183e30a7e3fdc62a804f01c2429c0e881d50396330a654c03d1822012465181df1952064a900cc3907a2339a8ffc3e318bd47f61c6807ea14f064c80dd0a70eb532a680d875a982b3054024803d1811305660a803b195147ee1f1806ea3f305640aa80dea3ef15040e551f5862e0ca41238ce7187247d4651822102ae05641e783d119be336c00f818509e2330c1bc83b1075e30440ff81d510dd47d661c8ce702ae056480e83d119b547ce0ab81590306007a3e4c4a506661f2288ac54d00d644528f8c0ab02bd47be08c8152a3db11a423589b0a3d7148428f8436a3d3130432f814708b5479e35791e58b16127a8f1c4ad0d461daa8f0c2bd23a1477e10a8280a3bb185c31484fe9fa70d1c7e951dba3aa47667ed84ca8e5b1cb43e651d780e603ba247c495091e116a8eac0a302bd3a8e6b88ed303ba3a8a8e9c4f90c6d474629381aea39f0d5c141c657097e1b9213fc283063a09fa09ac4bd026a116a8e6c1bd05dd46f633591bca397472c5b182fb1699472e17f82f51715472625d86ef238f0d5c37351c59f3a1b428e1c41d02014706242845aa37f16f48dd51bd827e0bb28ddc34d096a1b4a8dcc5571e5546de1548780a36b0efc04d514f8a4606aa87fc103229d3f5e7eb86030e9220548d64dfd9fc2147c6fe85ae89eb13d487f4ff981723fe28d9c61f058146c632c86e49fa712b47e951af841208928d6c5a50d6546ae378861f0d8d46a62db86d2a34f071485651678962459a8d2c5f90d69468e1a086d0a343161428f85aaa33f180c35a519d89460cd425d86ed06a63f8437286e70b4e45e28cdc1cd05dd46660cc82bea32f16f4369519585320b0a8c9c61d2311463e31d811d05dd462619a86f1230f128c36347898f120f4a8bfc119087545e62a186c8a2ef1064080516d83aa3ba28b3c63d0da145962c986b6a2c706648ad915d8d72090a8adc199058145461c384fea29f17e41614f4b80c6007a5f0c4ef1e9518fe31f864517c144d61918242a1e3105421b50738bfa1ad2837cfc50d6940e632286d09fa718fc36843d59fa60f527ebc0ab021605827e9c7a30e891e263c488129f5f149c0d44f8586ca0f4a7c0c2130b553df621d84371ee3011c7ee4f5f8a3e18c47a5c4f90b553d2608e863b05d93cc60de827a9e0f14740d44edd8e561d3a763c42708f64004019879b20753a5621380331fa60daa73ac51d1ccb00ec0d54e2d875a41ba6d3cea5055e408a69dc5190a363d223cec0351d4a3f5c87a402d80c23eaa001c02d07e2000a3bbc0630f390c3e28480270e2e1c5480487930e66065470882090a66014c708864d05260d0c12e8777061d34e634a85768edb12ec37245898052138676390f484cf009488b907301ed07360318266805b34e401640c98a6640e2016c76d005a) (ReplayFast.packedGroup 6 0x327c273c18500ba007a271cdd7093a124c8a9880f04d20eac1f944358076031a187c5172281094e0ab81592415059e0ab815909f6007a063c231229d00be01782531a2a0c3c0638d0102ce32dc01a802f071a094c68a83a91a3e078c21a807b09ce31ec0b38cb704a6345401783a91a3e078c0638d010a2a00d41c681570e2e3f7c804836b032a1ccc21182a709c602ac623443584a610d468a44e782ce32dc1298d15005e0ea468f81e3018e34041c68267086b013c8ff4167818e3404017838d04a634540b3800b0042010401d80451952308463d83a91a3e1efc21a879f0e3e37fc03b807f199e013c0e8915304d2317a21ac167007630840208c4701c222ac62f4167805e094c68a81670752347a0b3c02f04a634540b3830f875630820b3c0c71a02141c2a78183005e0e340ab8159005241d400f8c3f009a099c63d807b0e2e3f7c1b591230846400c69940c784a634541d1802f805e031c41840f78a260acc0b340c7805e139c1878d01005e002c06380f71842009c65b852906f1031e1878d01005e031c21a8c4701c220a2063ca6b005e02041298d15061e340421a8c47011e29ac0e88801199e00bc0268c2117f21c5441780c697f300bc026807494d700bc414830f1a0229ac0708435188d29ae400830f1a0229ac8a38c3e94d7200405c8ccf04a63454194831f14d6252c1f0828494d7094c68a882f84aa20ba418c06518bd20be1f08d2e861f339c017830f1053017c610430f861e333c400c06b005d0c3e017830f09cf01a4649430f823a0c3c27381b1005e013418f832505d207641678a8321ca07d468f44e7861e00bc65b81d50a2a00a4026800b02ae01ec38b8fdf20120dac81d8195084644a463d430f81ee0e5c61041058a3a07d42bc40f780be00be1878d1f100234041ca80f7188e0c3c68f88011a02139c4558c5f011e141c017835f06520c5c4148c2101c225944178249008a068c63d898b021604141b5804f209d20a627388011a02122c07b8c4706520c5c24c8039007610e463d8249084e02ac57044e784a634541f188011a0203dc623830f1a3e094c68a832902ae0c5c0ac8c5f10620e6461083e1003e139c12488289063200468080f71952311c0ab815910620384610808b03a207cc0a88cb720ae31ea400c0f7188e094c68a832902ae0c5c0ac901d0492200400f88ab07c220a662f8185199e0ca418f8d2f050a095441480a3111d22ae12983e31a29200601e8c21065203dc18b815902ae40741248c47061e347c1298d1507c6317c07083a112c91d8e055896081ef0c3c68f84351a0220040108037008200fc6108cb718f6078c07b84351a021e7c386876290030c3c68f82531a2a0f84697852f086a3404283815702b202b483a801f07c60874667818318be32dc02b8255006a075c40047d59f5a418a21ac043212510ae194831702b202bc059804104850c3e21a842b18420c3c1e3442b886a1f542158ccf1156094c68a8ee11a020ca418f83e307c2317c697828504aa0e5c53548ab83aa32dc21fc04123e510ae3ea82531a2a10d47708d01062e122c19284990a8241d4020803f0af232dc63d85191a660b1c21f82b308562d744c6807314ed1f5621a8ce703a2094c68a8ee11a0200a40fa8cb70a2a1d8c3ad900d01ea31ec01f90928ec714540ac90632222087463d803f015910d61298d15188e32a41f183e118be34bc047843518420384027876303a207bc7678cce8ec7094c68a83e318be311c21a8c2101c214fc19483170ec615e4680851d04920e5c4b2443599520ca418b830f09ce092414743c7806e022a187c329062e05640fb81f9076a090c01b80ac84a70c3c62383c706520c5c12982430165094e4558d3b061e311c0218253074e05640ab805f003e13c41fa8435092612741f987d50736347a455c15902ae0c3c6238d3b0086094c02f801f074e10d462f83c706520c5c0aa885d016620c4045824301820a1c4554253861e311c69d8043086a317c1e38cb717f2308401380e5009e404483a8ccf240a01e438b871504a640243c98d1f1d4a42248928d330d2234da83ac15702b20614035801ea023074421a83c7196e0fd424e849303aa339c667806b202134ee1fa849d1a0210d462f83c7196e0c3c6238329062e124c0599093043a090c0058037184203941c9804f1a7607440ea8ccf20233b2c1f94d3b8a2a00d483a9062886b0f1c65b830f188e05640aa8ce701660874032843501be3404126826f04d200d428a90931a5e333c01b8537184207540298801a402418a21ac30f188e010c67380b3078e32dc0ab815902aa019406f801f100209bc13482871a5e333c3b18d1f03ae176c44143c7861e311c1e3822f19cd0f1e020815901690c3e18783c718be055c0ac8065203a485a187c4351842008c07383c717f232dc69d8d1f073e078c2849213199e014c808830f00f1484e1e38c5f013a05640aa80631952481e13480de9a770f3468092070652027418b82491a75481e21a9205873a308269dc4351842039c1d2896489cf055c0ac9204878f0f1c6108435a42e017c01e9207074e13c41bc43c7813a0f1c21a806b076910d605c83f5093a124c1f983c70046055c1ce84e703a2079c0f79139196e347c38b8509201206541e68ea51c1e0a9c6808d3318f6011c21a811a89cf09ac5ff43c7999e))))) (q (q (q (ReplayFast.packedGroup 6 0x429c0e382eaa1ff0c8c12450f9a2222fb434f85730ada2abc87f912906260c4418b8319066243e287fc339067a0cfc19d90ff167d44a61ae878d1dba0a64891c2f9174917ee2fd914ca223188c8d288150e26414c1ae8b3f06720cfc19d90ff949a2e940aa813905322fb448f8ecf05da429c357873f21f31d7c581859d1e6543de081815ca1cb0914124820f0519429e329865d09fd422e0538224a0b30a44161504f8eea1e2a820c771044940fe0448199040940ee25e83f2a073012405640cd80ae0332818c6a320812c5e1d08b16985f14cc617502180a6429a721c3951c8530861ca8c20a03b0d2c8cb47e18a5e1f82606c513181940461a991bc826b107409a40c983b60322801c33122b537fe1d08dfe9feb00c48ac4b27807e2c9a065c05301951a9e019903a8b071a9c2c1420d82fe08327ecc2871fb13b8625a8ee09d8f0d1c7634ce38666338a661c4c31985311e02f8c46886b150c21a482983de20a27f5c397224534ee2628d3a98bf148c62f4c438a4a310a760c0491d8139d60fb8e74901f01ac4074e9f80923a7a7f2c34d0e96205c25a8ee102d618ec08e845a9fb30d5c2e781bf1f953d2e1fe84ca9e63135c2074f07902a1c4c8294ee1869a1b4276ec743101a057487f86b49d9f06f48564ec7896240e274ac4bb06a61b92708c4b50e96205c0b582d30da134ee1aa80dd02e534de312843a9a671bf47f44d2f828e3fd268fc29906621cfc7d882be85ab205c36782d50f01345626383590dd204e48cd8c709a0305b476e80ec99fb0fcc24384d89113023c015888899ef40fc3684cf3869e3cc2677c4c706b21b92675c62522fd339e09c835105d1338e30f86c499bf0c8c18981990485336e13e828101223d2a667c331226a0b02665c331033244d48ad4cc38b9a19543704cb7814a32ce0af8ca98e92205435b4c9f8cae1a62649cc7b07e5323e2e384fe991302940af4c7b80ca428a63bc65522a931c61ac905898d701740f6808a98bf010411e81ae98b7147c35e4c5580a6384258bc50722461a1c58b4c4787560f1a621c04723151f8628187e0987f0eb48c14c39806a14541b54c2183b6439260ac51f21ed303615981948e3b1c740db4c09859e06e2601c61d0d8d138e0308148816b02d42718c1090630e5481844e389c6017c1da44e389c6424a3ffc14f08b5138e005803707690ebe01a851520c507261d78fdc816b1ffc01780b5073a0e5c66f8a6b19b502d605a806518aa1ffc83a80691912330c029817d018e05540e4920d187201fc011808f0e2e0e241c189ab127620cc87c41c9816a0c7c3ff90750652019413d80171986014c0e4853f005e145c06384931062457c03d8cdb0e2e1c547ef879321ea138c6778ceb0b0a175427f83830bd6115c37240b58ffe41d466180530392031c017815702b20ed400f883122be060c66d8ca30a2a0e5c03d8717201202d483147ff80160ed40218cdb072e002c1da803f18e20104651804319b6031c82b42678a2a44420e4c02f0392099c1c6877d0ffd099e67181c91806099c0178cdb19be14848414267981207240638cc300a6424c01f826718e130260e48c0318120f8466f4c09a0ea01040368329063e3fac140820517fd300e0e48c09181a010c01f80c719b631c46018c55009e099a601c0c707e233ac29785db20421f648048c030165303684981c898130724418802e9807031c017821d047a1ccc651483182b220c205ac21d016920c60108027194608f405a44358b0a422a0e4c1c9076a01ac21a80650016031c01783e114d620c46614a6b87463f72418cceb23c20ed4026920d09c61d9c86980790fff338c1cc8cda89c714dc0db825518a910d61da806500d6013406381c907c243246758cdb198631546718c3907321ffa0e4c31f076a0194194806b04f601a4063802f198631546718c391912337c011839f226644e467587150b0a15143c990db19e6175436b8cf682533f6435b40c7805e031c21a81d1025206a460883b500d6076466141a98082138a094c4351822077c65140c7805e04a40e480c7086a29aa063c1c903a2031c02288310a2e08c40d485c589e616ba0d4c517046206a42bb861f0b6107260e8849d092620044148bf90a823b2c13580670b8a07225fcc3a907e520c621a81d1062e0c9453582c304623c1a094c129005d20be7f2917c9003018c4004129886a04a4144c82f10623072094c435115607440aa818b018e08c40228041004201241448129182a300c60e85070d1a0e5481a8ec6825310d445581d117f2013c0f28c4319fa0e5c04780e100ee1c54898812917fd22ae4558c1d03b630325fcc1e518b529ae5358c0903a63032535c1df03b2327a417c1e5105d22ae0f281d9199520c60f081e5181120be60e81df196520a62a0920e900305640aa920689c7148c11e81aa886b053c0a88435075a074427184e780be022a271c1d1010e0c3a21ac4350076138c2738cb303a6332a273c1e103b6327a271c037007600f401084e7001600dc1da803b00da07440f08c6b182a141c34683951d2a110c27144e7862e0c9415f8c8f18ee32cc62180f3055a33f428a8c770916126421c917b084e1c2c4c6875b0146065a21ac1d102ae05644008ce3086a32cc0e984e719952006400882903b6330a414c05d21260ed2400c1d1086a07840ab815903b6) (ReplayFast.packedGroup 6 0x40c92eca4702b90976910835d0f161e343ba8743101a097410391e0a4870d6426386b1241e02dc3f486fd0d261a3c92e922106ba1e34406914f2485478619891a5058a0664146916523c149760cc820124b70544162504f867a097c8279052a4b3069431182c4a4af130c3735255a37a2044561466986620d4c14c86ab02aa483c09c8fc10cd231c45118199057e494e087811517b149468ea8ac297b303645ec524f9f4605aa8f9d1f31a65443e1a4816c81b7036c8874fb382ae0a6c7d9524d857e17e40819249a41a057291fc0d7247d48c60d18115058948be78082cf1d1d48a60cc8200a43703041a491969447339c09c8a23039548367e386b4a4031dc43a251ff817231c2544d1ff15122aaa8ffc30305f22e8281fc74302b9086e069821a9f770d743c6874323aa347a76ec2990fc5347e8de8ac295ff18bc1614a8985f62a22576c91f02ed291e7dd835c923f04e469d46d99f460d72249c2c51d8210f2215c0b5241a164c21541c1a3fe247c24986d90dfa070405b89f909860d74373878d06360c4476e4a09811204740a949f9867a0cfc50441c183821b7a48bc58504851b7e91086dda2fa0d720e0c9170dbe1bf435582990cc61b740e0828b13f220543899053158616742d88f3293f316c4799859d15862bfc19e9053060641cc3c58a6115da1d2c04491ef023a04e44fc80c102d1070614c907d06623f041978213148e0a3468f914f102a1c4c829835d067e2824673810f022a07048464a478a86291c8a788150e26414c59d84ff060614649188a6c948f0cc416081a509fd1b7659c90530f1a1d0c36e8a46922f1bf467781768fc70d743c686dd86623b7236cc49323fe247c36e9229122e1b6c36c868f0d261f8a5ecc0d3003d1fa689587e91447018c63847e3922e1964910835d0f1a203432b914f24420d743c687430f161d2c3f18a23148f475457e4a2394460a34044819904020b143f48063245d288e81f9242922f483c0bb47e39672291c5cf8bd90182486a36ec49323fe247c3f186d70dba15b4311869a8dbb247c8ff84930fc61b7436b85b714464924910835d0f1e1c3c48b92010a9e15cc2ef859d15ba0be453047778eee1fa40338172922f48841ae878d101a245a925c5730d3549262db829905da0bac0d8854700ce072c2b98c5b0d36469440a871320a6491e3e08ac298b72bf459c833d0412414c827825894471b7436b85b70d560cc45118c5b24420d743c6878f0e861c3c900854f0ae6177c1468593248b478491cc3231db947868f08246a40348841ae878d101a469434d4c5b86620a6417682eb0a8e019c0e5819920060afc3098547030a316c27f8213065e092401f816694470cc459c90530f1a203444d8917a34a1a6c2b9924291370a6476e47e3913613c427687e2913748047e6817705160d646778a230a86245c799859d0b8e226a48bc5c7122d4806198923902ee1aac0aa835919de3f0434885c72401490e5cf82f9155148e634f86130d3a1b7c83e9238a47b130c37252398a860cc43558fc1191d124e48f84931a65410e5f587c115fd124e91c891f23fe32bc0bb8fe90d1e124c1ab904301ba34ec91e828f0342052c162524186460c54160523f81a2007a918c1a101120812821c493208648c463b8217077a16c42c8523d85020c8c18a814b058548ee14e85f6a473174c48f523786760d7244dc89b09fd48c63e0889a922f245c27f504390222bf2511c29d0c26410a249c5d309263fa437e8593093a32bc32c8a23240f1adc81ed183102912761ab920f041e037469d8ff1221a0a12249c5d3041e0cc424e81a50492027424986fd0c460b041628299020648c4511835d0f1a1d0c0ad449389da13ac27884ef06ae1aac8e386e3092612fc39f86750fc7188c900449d8ba60cc47f486fd240e1264192848b092612743f1903d0d1e0b040c18c76a40f1aac1ab83311f82481c1079235877a1642917c4c7245d48ce1988fb31f820a7427f5231807e0d5c2639095245f052c0b9522d817203a2915c5a50d6e204c38891f0a45302dc0bb52058cd24812913c2150509489602183b6950f3f04543832e94470cfc19d8a22a4430cf4910522380c6452a910c33b1639487e14e832ea43b03040b6521b824a05a290cc4ef09d619d290bc32f1f82084c27f52158be213fa909c4c30dc1483e26383590dd1482e2e784fea40b198c27f51ff923e2dec8ff86fd16ee3fa490251ffa3fe2dea903cc77195d47fe5bb91ff240b2c348aad15520a547fe8ff8b76a4031a7c34c856d18ed47fe8a788150e260d7419d8b5323e7196465751e1813a057a8ded17d20a5466e1b6852aa32f12cc0b6518b867e05b248fc91f16f920463e58811102a0c248c1c71306b945fe1a8832e923f247c5f8917d22fd39ce0208e72a2ff414c1ae830305f62cfc19f8aaf174a06f4526829919cd45f63c6915f8e8632228adc12522b312cc0b551558f1a454e406914f8b361ada89cc119087944d64098711191144c619d8f98a24745bc5ef50f9853204e4176491f97e61be45f690f92262247c58187c18f823f1c8ea491f8b261a7c34c85170ae62abc06391230662247c14c90a71dba1abc3c6873f20a62cfa898c91f0c46184c8d28813102a1c44389905306ba2cfc19c833f067629345d2815505324444357873f22534754581511189fe)) (q (ReplayFast.packedGroup 6 0x19d2968c51f0b594b3e10a91b484fb061c0c2827c868f036c1a352cd877a41ea897c5230b59444614c86230c2644422e8c6af225d05162e585d109fd05060a28141003d4b2e06e8d3b0a8e019c13d52c9853249b21a3c27f23be071400f42d7868e12d477082d702d5487e356921e8a8f0a0413d854722954a4e1ac84c70dd211646384d55a526355407080e51bc14b1e20e849ea58b06c4174515187e60ef48a8527386a249ca7cecf9d1d8d3d2625a834d0e96205c7a451b186a646c286bc2bf0a4e0b0a0b8c17121ad45fe14c917e9fe707f4102805d1fe54b0e40b8ee0a583475495fd20104494af62918fcc85ab0d2c3ba82d49513045454452bb86820d72089c11305854ae632c82eca26b44d48a752b786823e62938c29924e14ad62aa85e6a567152433852b185324042906d20d23a94abe0d881faa55b48041115261a4c22b72955c14b057d3ba60f08ee88d671d243594d7981462c026b4cd6903c235e229dc497091210e2166c53b05994a96107828704853e4e7c980eea2db4a94757916d1b054a9695281dd03c63a6a8d3c13d234d45e66779179016d4aa60a881faa54f362c77781d51d714a966b581d71ae94a8e2a385d4a543130c37386e50b8e4812923c63b023a491a91dc41b0ca2184c91d529fa46a13fa94ec5d305094a6e35686af09fd49e61a69278a5330a6417446b3902a1aca8ebd1d71b154a5e0a781fa9b672f643ed4d559aaa36cc0738e18a52b304c0f28ce4a52735546a580e31b014a4631782c0859b14f4374424f859a093a935d26b1af94a3e69681e119814a3688681cd18e141a62bb90690a7a1b8a945c53d0ce1016e02d808b001a037a944c421093d4a1e2148888a43b130c6618c8f0dcd42fe259834d1d8e049485f43b399123f1c90e42b5856a0cba127c34305a2093c1d952858206054a7c5c4c517b205cc1f981371f154a0e6be81df1d514a0614c865905d549fe2b98200a4f3083c13d8fcb017216dc93c8c589bab01746ea527d80ba452a93dc38d0ac549e63a891baa4ef1964677527589624072939c65f24e3051c176526f879e1ada935cd7303ae368a934d0810c151dde26383590eed49461a0925ca45b052c69d51d79bd2038470f5163897a203a87bc06d2459124e31284929fb3189436fc119058918e619890ff057d081e03681528383469410386390dbe07047ec8b030666187c051915f0f1a498c5d2829905860b0487b818b0e8a1dc411189f986120d720e0c2070c721b7c7ec81c124de498c4fc8ba4a253449c34f4fd98dd63fa236fc639040e07045f983570dbe0a6432c82ed027205da36fc1c124c62e8a31cc20703821b7c14c8fd90c3e0ccc16181030c722cfc845c33d24b918e637586590c721b1a7eccbf3167a0d4c8088659067a2f74176813914961b6490d4afd8f160d72511c62303420b1210bc21724691fa61fd91d684370ef42e38590840f070493787e90532086c1a78fd9066627e45118b0317da028c8ea907d0e8a0cbc3b882070b3e0892511c299066605dc1a781550272339c197827118e1086e3f481c124de422c57e912914460a64199817706a6055409c80b7065e31c42c6821a95fb070493787e921162bf48de8b3e95fb288c0bb835306660a640aa813919ce02dc6778fc1065e31c42a5858d22c60732561c4b31f49288e51186fb02ee0d4c14c833302aa04e4673832f18e206c410380b915fa49441ae833d158610047cb52518f161e343ba874324a20cf412b4afd96723e6c57e4a238df605dc1a983330532055409c8ce71f820cbc176854b0426288c8b1d1dd2005422e3f48299038249bc5f98b3d06a6404419e8bdd20fa49ac1ae83310f160cbc3a58775040e49a27eccd3317e51fa63f4927119121d143a187710f1a0d74184833b15ba337e2cf908a9513067c16247e98dbe1fa47f48ba505f62fc23f4c6fd0df6083c19887e915123f648b18cdf03120a742d385a909fd1fa61438a888eef1fa43bb920e9f2b02947ca5271973e0bec5f5526f8d561aa45f9526d837a339a935cbf3167a2c04808833d04122f741ae878b0e961dd4934d21b149604e46738c71036202e412b4fbb822a0afa0e0cfbb15da0702933c7c117d949967df8176a26315cc34f4fbb9f7649948989260a4cb2b74931c33b0db949863e08b9ea4ab04741745247a17e3b827a4cee11e9205aa921cce702ed48f619f8a46a453053c6388176a43b453c55446cd86821b327fcd1bb1ff231627dfc13b1a753eee8d281c11f762bb45d2833b06ba1e347df828705f22aba7dfc80d0e86057c35b809d0b263efa7ddc177038212762e9849c93f341f439f41c1838227e489483411f7544a659f90530f1a1d0c89449f9838227e48f0cb3f234b0d0436e49f993f21b7a76ec6af04260cba62dc331034a188c16049f9867a3b723f1c4b524390b5616a82588d9b38444054647826e191a0e0c1c124a919a632c923c84bb316c82792468383070412e829913f21f8a12ec35305320cc4355815519ce04e43348fc1065e151c6388211144603640cc82bf021e045400f41c182ee131c1ac81c1017205cc0a5922106620d743c68743101a46948f08323058507061ac84c724861ddc2db92210d620a9c36681c104ba2ce4594840706ba1e3c395870f01da179403680730a9e48a4536425da48616dc910825d24bf) (q (ReplayFast.packedGroup 6 0x4baa8a9c3f9256941061f9849f082e05127e6c4a5098641143618fe120a20c442e686e697e712945f94a4d86820cfc5264df78156167c5f54bf1894a41443634bcb8e8620340af86b7013a2fc24f4d01d22a6206a149c51f23a616aa0e2c29313d104f609e81c505dd2da628b8fcc955f2abc5e58b7a955f17fc5b444e3880e3d0c1cb8d9e87cb03846fb4015802a138a1d9c3e51e4109962ee8f2081f70b7c07d40e982ee03a40e88265155e33bc05b835920824a341d95069806e42521d9ceef03a2074c0ed8eb907663caa820caaf01d2070493b92ec8767147483440158032005406f426fa42a127a132c17701d207448208aaf051a09bc07481d103820ecc19a8264a66316a430d86c4a65f07f40fd80890ae94cae15782ad1ca503ee07d932aa65b067c04281faa65717cc15253218a3e18da581c2ad1d710aae0998b028553189439b416185520aac0b04b7d823a42b2557c1c1234a2df499082fd155d4ca60ee8eee9f2702947c98c88a64f075c6ca4d01818234023f1c34b0fc5410699081c1264e29e456881c102ee028c8208b0d123e4bb212fc34f04bd4c9e17e80e896d317f45b4532183a24c82923c2551ddd41b620e8101064e127a7f7c54920d927a6104870684470d3c0de834d096a3b3c92382ea81d33fbc07489e9025f0cfc36e40e9825e088c24e80e89fdf05dc074812f0446083c1438feea64b0cd430786c6a6470cd41975321825e3fa4111531fa5e21d3298ec0fd093d4b169788728844705dc09781c1258a088c8de8b3d226a2ce298dc5230b5516ee1a984c3174a171c37445518b7615442f252c5a37a2c32111d1bd0445448e2d385a924090c2e1ac86ab02aa3f048918fe084af0c2c14892c504ad4c6632b90eaa62f1964374504f8362413a8bcc13905dd097612e82eea247169c8bc4bcb8c022f2a5f8c59304892e9626184ff240a1734374425b836216dc12d4ba18cd643aa097c0e9038204bc8d28aaf16fa2fc40e08b7d19121d043a58ba105ea2e925d0c287041e06f4679891f0172293419f816d02d212cc08e912296a717d420e82a496032d4c5808ba0a62b0a841755279850e06f41a792789f970a1c0de834f1f95107e20f85f6a627362c6f480e71e4108a634e82290d3d4c463c692ba963b006400780ae825f2c740bb412b825e001c0954bed8d52129420a87aa963b07045f691bd161a0bd458e4fc7a5f23f1c8cf4beda34a2fb41a880a5191210043a2872b01d602e4987c1390fb5097605c825ca61b060c0c281fca61702946f452d78cbe1a72601c4a51805498601b80ae95bb0a7c176425d8362096a074c25d01d205dc0e08ad1123e2b72580c2f52619097693092d704ba070498586eb16022d4e5a9930d85f62de2580c0a322fa0d7418482ff16012e8617f8ba0a61749847cc930986760d045d253078112054a8ffc13923fd4b5e074926125ae0cec982ca4723e14b5e64487430f1a4aec96b52f3882e19e27cecf9d06b92fc617f8bf0a55f187434c526182ee247c074426f816e09bc900c13918e147862f58670a36f071c14240e981d205da87bc61b0d85347e29f84fe81d303a468f5041867a1d1e3a3835c9cd3187434f4bf38c3a1b0a074cbf3051609740e08e6914f22ddc0e08b0d118a0d648208b530eee0bec5bc86eb19de193c07480b918e2053c90e856f0405410609c8c71017203a607491d49cd32fcc12e8f9b04470bfc17a8b3b163a062e375927681d3082405187410e8a1dd4395877101d603a411182250bb201b40c592af04b535e601b803f02a52fce7cd91e085570ab41558e6904452fae8d7920123e12c065f58c890e8a167c820425d84ba05da530c573040519a61a9866884bb097458081c116f635e45308bf321ee0bfc5f750f783822dec87b82f5174543de32c90f706ba0cf459e8139239943de3c6878f0e861cac0ad81030272054c87b8c7097e74adc5f9504384120cf412b870703620a446734add85ea2b72581c29f1d9d097653092f304ba0bfc821425da5e6097417a926084bb0d4409c8b03098e196463886e9239a0bbc05c85b703620972581d2f31606345695d8aada5e21e32154c7410e8a1e043b8830b0552088a536c6591a2929860bb83b3155a29848ea87450ee21d0405186a1038229e448f8a6d067a08248db82229ff3148c7fc5303838a09ea980c6110a1d3fe601d81ac84bf1d2c40b8f4906463fe212dc25f0612096a97fc13f17fe45ba310c6210c22482a97ec5190c6d131626290eaa5f7188434f43b3a5f60ecc55652fb83824bb297cc10b02b91fbe3a1880d0fdd3fe61a68ff8a2b73f1c8a74345868a456a3f7c15f0fde1ada97bc013001602ba132c35504ca02dc677826f0be631c409882a4a5970d5496552f58a7a19e2979c1c115a21f045bb479980921e62978c743101a057415886b4a5df146431852ed85f20bf45a952eb8c4213fa359c6b302bd4ba600d8011015d1836020803f057d182630684df0c113fbe1aa8feea417172490552e7808e0afa972c2c3008a0b026e2cdd9059e37127ddc19f1f7538467088740a5c712d41a6816aa5c30ccc31584a50d954b7e1a68e10a5bb00dc6354c59869a316296dd1750509489e2a19227003d4b660ed8d7c84cb05543558265016d4b5e7f48ba4a4cf147428c82c49607499c58152d5a2ea09fa969c4f909e6) (ReplayFast.packedGroup 6 0x364c303c3971d8a3d4433d8027055e06546d387550eb20b2c3c987f70c0e139422091751dee44247454af3a102065256fc59b1b520e5c7a64ad194be15bc28d851d0ada14f43498ad127160e5c9cf8d730cbe074c941806b22952b465688aa50b3615bc28b851d0a7a1a4c784805d2296197c7164ad195a2297c28e8b4d16be0bf417c8ad515be3f6432f8af308be2bea5afc51716be1a4428e8ccf169a2b4452f851b0a021a4c33d82fd05f22d6432f8b751d723cdc78a81df084a2ed42318d8b17121d625afcb4d15a2297c2b7851b0a3a140434886930cf60a3c5df8bc516be0bf417c8b7b27323b8c5b78ba917292d7e2348b5e96f72dec5d48ba2978b2b4428d86911f8a05445e24fc582a22b4417e82f922b52efe34986910a3a146c2b7828f1f8a2efc771515b94be499c5ac865f08be2dd27e2c6930d22147428d8a5f169a140433d8b5f1dd715bc1478bbf977e0a325e2d267087a0bf45b74bbf841e15bc28b851d188e0f849bf8248976b00d40cb4b89a00211d42218e2c96bf4e2c1cb8d731b5a00d417e86092102065a5a6c56f0a3a1a4c10e8b4d051e2a942b785170a3a167c9c781d31b0a3bac9c28e2c969b0a3c75c4ad194be2a942b785170d221a4c6718bf326621b0c2518ad10b3e0a3c7994ad195a20bf45674ad185fa11a45684a5f96be2a942b7851b0a2e15b43488693169a2a6c5f9933115262ed452f4b4d8d261a442b6851d0a2e146c5528b5f0ade0bf45df8ce315360be45a6863b0cbe19645c44bbf96ca2fcc9988b5d159a2ed62cf93829713338c1628bb5178a040c7e24b4d971a338c5a64b5f954a15bc28e856d0d222e245af8bbf14ea0be45a64bbf96be15b42b782fd15070bd45414b5f954a1a442b6851d0ade2e2431d865f0cb22d7c5df82fd15392efe31d86910ada14742b78aa51712197c32c8b5f177e0bf454a4bbf8c762aa25afcb6715522d7a5d8c10324a12e26162810317112ea614c8c5a9713456c0ae4aa9868212c48e292ba954b15bc28e856d0d2218ec55482c502062a9454b82f91712197c32c8bb11f8a2efa552c6930d22147428d856f0ada2aa45d4925b27164e94552845f27214e9632f8a8b088245d49c6ce8b059e3bda5d4cba90d22147455482c50d260e5c212938c97532aa42b7851d17524e467ec8a9e9753147455482f917523f645c84ba98d2215b428e8aa90cbe0a649d182c095531a4428d856f155229ec5d4843d020618ec17c8b550cbe19645b98b831f8b12c48d1903f10352ea65548b6b0ada2aa45b0856f14f60be45aa865f08be2dca554c56d0ade2aa417e8a96903b12b440e91a295530bf42b78aa917520bd45454ba98d26197c157851b0a3a3b141cb8e2d1ae52aa62b786910d2615b428b8aa9175218ec17a8a8b0cbe19645528ab509621ad47e291a29553338c5f986c309462aa454b82fd16c12aa69c88aa9153d4e4617e939116ed4e8e18883130882203c1744ba98ade14742b68ab317522f3c7ec82fd17012ea65de845f17c6197c17c8ba8a743103c0374ee3a71610946d681df1dc54e2e9c58d92a73f4e7c0e98d72a73f203c941539d892a121c21b539b8b4a2bba9ccc4a1086e4e5e24684d8a72b3d742128f3ca7270ffc1fb89aea7074e0c7c1539188d22daa9c7c1df1d614e360a88dac99ef12b467b538b83be3b129c4c06f055e3da2784cedf03a63c229c3c80f270b197c8ba4809884a20229c1c4251e992aa62348aa894cf167c5335381a10218229bfc315062215bc2b683e325b60a1432f880ea6fb12847d450f3a3d616ac35790f28e6f0a6439b537b8b3a481a371c3570dc54de61a69166a6630cd49984c0d8062303206ac0d5259d107e151841e842f172c10b4329865202d42c98317048d4dde013806e99b709f466d537586de0a6c00f537386820cf419d8b2489270464249537186220bb29b7c1a3057d425e0879096a6db12b425784ab14894dae292837ca4731d0c0af809d066248e4123510f8182443a2bdd3150af54da6248849b07e54d9e034838aa6cb153427f529f83120c8c14e929ea6c7078c0ea8ef8a6c308642c8535f895a412a9aec4eb071549de24a84870875207693b881c99ef33dc265535b895a468a987c351261d4d665f38a8ea6af0c6c18882c0a6ab12b49a9c34120954d3e0c1934ea6a30d04818429b88320a6a287c29d0a1d45fe0aa917ea69f061c1215097883a425a9a6c13f25314d2e1cb879ca6930fdc1ff8950a68f403c1ba87030a4a0b129a2c5190a3a0b029a1c3f713612f9e1a0903c978f2f9c232846b178d2f9e5f3845d17a94c560c19314a683067c02550cb85320d4c174429b8536432a84bc29b212d4cfe21687aaa67b0cfc1ae533ba21a09fa287c6190a1d4ce6006800b01bd4cde16282c3066206aa089c6190225485e1989216a62b06140fd509b8e8647c2513c5212135278e51389ed05f6278a331c3530cc64c5299ad26111cf239c0a95333867a4c12976c05f0076022a704c6ab05323822750d2191fc535be02c8c089ad335bc0f281db1ad135be6b781d303be35a26b7cea103b235ba975c16f02a54ad60d28519199d4a46030806325314a361ec907aa4ef1e9426551eda3da26f423789a8a42b12bc26551d3830606248e9503da07a1ad28e9c4fd09e24a42513c30305f2289a57fc2c30bd6435c57f46118c22)))) (q (q (ReplayFast.packedGroup 6 0x40e21c9c68321b244b21c2c7b51dd614a4357849b065a124424481831fde15141c28d410bae000a1c2ceeb0a8a0e4c6988cd30a06014c1d08384872714a41b285d70bb63e0c68b912d21061d9c62490d300460e8481043919e1607d40e88c8107221ef46668053225a1d843b390d321b633fc1af802900f601d41c98d1322b60a9c8d590c90a7205f48e881af1a4a140429185e91a4245342c083e11a4546ae0208c4501c20f8c62e515b8d521aac3fd867b21c31bd469650db83a207d4666912d0ece434c8648e9f054e1a143fd50c983ea333402981d1045e3114011807501c2039c62e83e31a251ef67858c81072207443de87b52192334428185d707424382864c7b50d0614c41c881d100a644b43b3879321a61f5c83587fb054e432486f8d02a1931ed40e88e9f045e3124011911f00ea0e7c0708d1707c631827c1ccc92192331a3decc811e160e440e890db0f6a3e0c28187bd19a13e0e34185310abe1f5c3c990e1073e44b47c18cd2a1c314c4341855f21c2452e0298384a1c31f7c86987d700fa321c169844b21c1436e34185310f6a1ef46688c8719a6140c2ee80511f06158c3ef90d321be137a7c1c39909bd1ed635786a90f691ef602990890f261f5c3b390d30d0614c43fd82a707420e1403d911f21fa140401081af046208bc62444df8a8a3bac7c1439183ea31cc60f8c0f180e1a0c1c884df226e151461244df83a2436c3c987d70eca1ef416886830a66157c26f8722a26f1abc35485d718461ed6118912e8723074486d87930fae14cc63986af0d5a060c7758c170a0e1ed42af8391183613fc2918c230bae42ce1f08c2499033c2c0fa832706420ba463981d10d5a1aac6408c1f181e301c61485331b7215243c98eeb0ce21f5c60b867b20b93206357849b065a12442448183190233346438cd700a215247f78eeb0a4e331c66a914b21bd320602990b30a5a15246938c991b721d9c3c990d30fae0e8464050df8732437a859c0530d5e1ab435581831dd613fc28085272166456c8d591370cf146ae64c8d450d12302289bc53300a61ab424886ab092e116c338867b1812158c6468c97226e1f628add0b319fe1624692514b8e2e44de7ef8feaa1670e841cb8cfe9903447c03d90c7189a00946a2822f22c23202835c5030bae157a785cc73040614fc0c18c730406147494d4c7383e631cc785906b0a923bac1ca8cdca0d707a40a78f0b18e607cc01d81d1030641ac1cd8ce0a1030e541cd8cfaa0d70e3402f8491092e116c1c584eb0a5a0cac24d832707c60544080801f013608cc1ca8d09191a331c63a844b21813e0e1f08cfa9e1707cc0fb8ce498e707dc0f98ce51e1607cc0f481d118e533162a484590cf131ce3c98cc50a6636e46458f8319ea1a0c01d8c7319ba14a47e2c3a706f131ce067814d18e53e0e3c98db919161abc24d832d092212240c1854908823fbc77583ab0a46337467083cb19d13c2e0f981e903ee07440c187d719ca33147858cf50a66431c67886af01921a3466e856521fa439c6748543076233b42ed8ce09e1714cc34185650ac643f42838ce919ba3bac1d88ce10bb63c262a28cec9dd71abc35681830a5213fa771c05d007607a40454edf8a4a4df24d4c10b1351399e1fe859b0251182e2cf85a513ad144621285110c15333e2998562988f1a44859471d8a661c725dfd28d101d2dd62de903096bf0cfc257904a95bf16740944a5f8afa297c29e85788fa30ccc25191aa8ef31e343a1880d208e1ad20cbc0310a26065a272c6910d2619ec1c68b7503a22efc3bc84e50fa207dc0f88f011dee3c2c7548425006a3a94716875908862b7a3e8cb750d261a441c68bbf09ca2d7c3e881d10cf60e5c6be8c471b5a203c6b98425088600d4752875915bf400423a84c9081d1f4677b81ef1e29139633d86930d222dd45df81d1071a14f42728f511e2a07e40828d931d8a009c2208da7059e3a2a272c38d08821a4c5ba839715be13940fb87d095bf1a4c3488b75072e36b40fc8f3689cb19ec3498b75084a0e5c0e88adf055e13946b381f91d0d2b7e3498b751ae607e475c477983a20e341fa8b5f03ee07c471684410886333c1c78f511d8a2b7c7458779059e016403e906b1b4d333e1c78ef6977f0e342208bbe988f07dc0f58d7c8fa307d46c544e5859e0c143bc84e50f261f42272c77b0ef2423c3c984e4978b0c9418f82e8977f44dc5d4c047172b00f40a9401582de00525c4c2ad055e399a5bdc42914ed2dd60c9853d071a15e25afcb5f1b260e3c6cf4b5f873a0e5c7a14ad190ee0bd443a4aa583a63bba0c9c60715a2297c552856f0a3614742b686910a7a1a4c33d84411c5a064c32f927d16be0e3c0378035245e369c7b44b5f87f23d0a0c9c1931dd6181a0c9cad10a36145c28e86910d262d7c3bd900903263b7c7a687f71f05064e2b786070d261a44280851d0a36297c5688b5f0ef6402478a838f03252b7e7a88ec51d162b7c77b41939d7200d40c981951bd2311c9c44b5f8a7a15bc3038e2d0cbe49f42b6844115a2147434886930cf63bbc7438eb91e6e2b7e16782af0609139630584e522111fde01a8ea48c0f2b4452f8aa50ade146c28b851d0ada140434886930cf62b7c30387f71b5a35cc5a6c035084a0abc9c08ea48fef1a4c34885010ada147428d856f154a297c568851715be) (ReplayFast.packedGroup 6 0x8bc62b80411d9108be2e1824d04aa2ffc66341ab807601dc00081ab0ac208bc325456180ee3b2426fc3cb00ed0e1603b80cf879633fa03bcc41070a01dc0dc8c7d183d01de1c281b919fe137c06781d9199a06e40008bff04d2317402781830f7a149c692802904c63fac3cf871f00ee03846398c44819f137c1c281b919fe310406780290a1a06e413180010ac2333402990210b121c5c6928fdf0a4e3edc1e886a71ce637022b0c1b904c600040c18bff0f7a09a42938c5d1a4a013c2c444df837233941c2c3850ac2137c6824561870a31042b08c7d216517ee0ee80530e3915861c28c41019e0f8413180290d1a060c35686af0a06158427f85271a7e202426486a90d561be46a145618a9a1524669914b1a810e1662080cf0a06153c13185d70a5e31f41c28cdd18264a5401486330ac23f7c3ef90d3162e1efc810873b19e10e166208c7d0a5e033c2eb86090c663f7c2fd80cf0a06098c0c181e50ac21f5c3ef879321a6221468385270f7a0e146008cc6910b0f44131802903ca1efc81090df009e1cec625804118c51cee00081830a4e3edc61b45fb9882033c2eb852f18fa182431985810002140c35481e5156617e424b8489086e22142fd46338a5e175c28182630fb207942b04609819e140c131873b182e033c0008489092e423c1e88bfd045e39cc3198527054e309c34684250c1210dc9cd4c7d800240e261bc7bd18dd033e0dc8c1b07c200047c187b51a0634c42979039184600a461b8d0304c600041c88d351f6e14ec63e867b019d0e4687a8fcf072130de3da8001186e40e61d592ec9f0733146744f0b86560c847fb8bfe988331047c18d16988340e467d83d11e16310281cccfb0166310481c86af0d5244ba81cc3d11a2d3e0e3da8ce09e1708bc6704ec9879e30f268fc0011a6a06a46254cc58d5e1aa498d4c8180020f2c1e68c3398fa06a4619453b8a4e14ea440cdd719b917ee44085fb153d31ce11780b298cb2a6c549860314e9314e666863b06420c9c17581d905a22a2a626c6af0d5609ac95145b38b66308a61bc1e51845306e69087b519c930060ec912c8a77000435686a91f6e14ec31745b38f6a304a131c38d0002098c97685b284c7098c0dc838d0742403c67f48e39a061f4e3da8cdc8c870b4454645b384c60e348078c1684c70e540dc838d00020e5c9768c1e800331cc00081eb04c6153477585b3072a0e5c60f45b3982e0e8467f42638b661f4c321800103ce07ac0e881830f7a148c2938262900b014486f426399ca098c674880519c1098e0148cf10d12159413187d8900b175c1f08cec8b6716cc000818310091f4e00081e70fa61534775864a900b14a43de47d38002079c3e9852319d11f4e00081830f7b1abc35693648c970f2c66e46438002079c6398c128b6700040f38cdc8a5b1ab4355854b0cdd0e7e35686ab25650e4e1cd8c1a87231a1c82e40c98d0e341a000cc730722000406481b9040633341c9867b073e349c32180490c9616cc2968c788c970744693912d0ece434c1178c450046403c1c690208c870e7c67f802903a2349c896876721a6014c1cb807a8b67458434d452d8fa61fec69282a723a10e7e248839f03061224357849b065a3fba1cfc4eb0a5233fc02981d10d5e1ab4355844108b20e3433c82cb073e19340d98537049a1754691439f805243121c9c00103721aa435590e08373060c28e801482cb1aac37a40c9800231cc60f81f51825005635786ad1a3d00061c88c7303a20c84193854f040605940dc8c0f182e14cc28380c90002015c600839305d630a434182d1002a157c89b83f1184900566398c290a0e14cc0e886ad0d521f643eb8fdf0f2645240da824d002a110c32585e9072a033c613836b180a149c3de404180823b221c9cc730d5e126c19684910912060c7f783e30a46306c1e58c22819331cc29981d10d5a1aac06487d70f2642243268c29059633120dcc68d02ca31cc2a78203072207440c18393198e014c29981b9225a1e4c3eb85b3073e33ec1f08d0520d614b22d9c53321fa14b63da8d0283731ab43558d09070a11642a484410a0219e41c682cb03710e4e3468c730a9e080c0e8850707320e4c7ef87d90aca158c667852f0f6a334c66883e10bba33221c9c1d10d1a14b41cc85070726434c3ef8ccf0b650e4e0e8868d0a5a0e4c2d9cfeb19a914b61cc85070052074435786ad0d52149c29685310ac61f643eb87df1fbe1e4c8699119225a108c31b819f033216cc66883d100f630dc02790a118a514b629383990a0e1abc24d86ad065a1244244818309fe3fbc29685630fbe434c32147bd88460af431b464399ae0e4e02990de870b1abc24d832d092212247f78d0882cb3bac296852918e6153c10181d10d5e126c196849106421224355832703060594607817d1fde15141758c29184a1a0c16891370f6a2eac4718c230a06160483587d9229a190c1c38b9882cb05940e88c730a9e080c1c285290d5e126c19684910912060c7f787b519a2000c02983a1100905960e88c730a9e080c1c283911dd61514248852903061224357849b065a3fbc03485030a5a1ef434183930abe334c3eb87df0b020e843f290d3223e01fc61b908319920394629816f02ca428a3dec5031dd614b466b8d4100a60e8434690fd0e3a1f7c12a90d318ca447c626822f0122)) (q (ReplayFast.packedGroup 6 0x142429d839f088232741d08051099a30248698cd90fbe42749c38563040a14bc1358d428a770e646a4869d073234b40dc8041036230b4000853b0c8606143de91750ed2147c102826b074234f46a185d71775190e0208001198230b40ef8cd90402190a29dc3991a5a06e40208001198206c46168319064e351c16082af07422d8a1ccc1b90082000466081b1185a077c18c83270732352443c8d4705821a6415785e911961fec29d8cd91a1e146c3de48798a3200541cc8d49036230b40dc8041000233040c28cd905a21fec46982ad072e320c7688d0e873306e40008cc10d5e1ab418c83270a7a0f1c0c9869109ca13fc6a382c1055e22ea020c67b00820f1c3428d488373280c02081b1185a280c6968879030a1ef40008cc1004e077c16581b91a8e14946878399101e0c8435486ab064e04fc176865f17862f9c5e04a0390f206143de8001198206c461681df004e146428d8d471a1e3a943ad900d1fd521e6190832705d61104174407586420c9c03a806b00d20ba203ac06b009a005c357849b065a12442448cd900ea3524034839f1fde32740c9869f0a4a0b3c6968c211a1d01d60348001198206c461681df004e336402690890ece434c16880750712327466c804d00023304013817b06561244190806518ce05cc0728d1d07c2350c14282551152280c58d812101761c220d8c1b119f10f1e35686ab251506c60008cc110f206c452f8ed519b20f1c0fc8d2d0a661a341ca8d0f07c20ec46a18d3d1f1241aa1e3c05f14be00046608319064e0f1c627808a9dab297c0008cc106320c9c96e81ed18d6313e627803919060afc15680a51299297e43c800114be33020d8c879000233040d88a5f83a24a3c0e98cd925ba01744148ed51dd106c60008cc106320c9c0d88cd903da31ac01c8c83057e450a0d8c1b11f1a34b40fc8f8314be352243cc0011dd621e49478d2d1db235242988f089db3347435786ad1f1a33640c292dd0a9613fc6278ed90a420f346874f8d8002330428485330d1a158c7c4c7d90fae40243c98e0f1b72320c0a68c9c9e13000466085090d1a158c3ec90091c1e054464148799dd6000466086af0d5a0c6424486a9064e125c0fc8f0919b2074c43c8f831a9214f427f8519268a146c6a3843718c93e0e19083270c760bac8324f09a5ba20a476c4eeb9a3a3bac1c78d0e9dd7347461f839b1a593ba66878d3d07a2313a76ccd3d1a3a0f3c6274ecda0a63e8c3f1460d8812412a21fc247048602447fd4061841e33cc1a7832f1d9e02d40308593087e090a194c34f041e0a6439f8fb302b20ca4306801f25224c0a765c323062a0afa303c57d0a7a181c2bc443f887e0ed2764c663241539ce25d86e09b8312b480e4db18812347e1a58b749a03387c9238f3499a712b44714cc5a71e3612654d26b03aa078c7824c819d9a31f60e98ee898e7088478c4c63814a3782630c0011956109465e468986563182341c6830d1219fc7bd46839f121a0c7bc4c618002090a62ec3fd16bd1f1e1fe93928f471e8c3e34c57a1361f12625c3351fc131161ac828298834a5c1744c3d8692340261bc0011db130ce1a890f8985f0a641a992b898371bec0744b7b83320b1258bc19901152bce1a9928091c70ffc2654885823a3e3a440c6252271202625184bb0dda13623f8c6370d3d1f4e25b84d88f7f1a3c05b47b59f5a3a923cfcca902b91e2614c833123311cee2598f8c87ab0f54644471d8f121ada1eac0a507a91a9e3a1880d0c9749bc0af4633879a0f2c65946098b26027465945fb806e48922e2c5eb22560b9c33a86790d1e3fa22d9c4eb0b8914ee289803515e6144226fc0e100e913360288027218510c67fe834f23ed0e16315873684c710e4883843a83731a246d341ab8a3e0dd4218842d0d7243cc266840e819f00d41b540cb8a92439a064c049000241d488a40798382255203bc4230bdd01063468d2c800300047758381201e0006000807707ea01045ff806b070a01e2020c04100f306ac66e404180f206e403b80cf00f2032403b826300021abc35585dd0a0606ac6638c2f0bf61f5c1268793079e30f4739804109d6315c06585d51a0906ae26f80798372032403b82630d5e1ab40c181ab1a06348401483cd189214ec698854509fe149c69a85b319a214cc0ee805319d2010463080e500f2434c3ef90c68b6706ac29d8d31000201ac7658ce88a7706ac67481ab00ee14ec668800117fe16dc1fa822e8a7706ac03b8d03079a31240dc8d21019200a413181dd226631840208ce8835701dc00081a90f6a1f4c1e68c3a819306e406481ab0b6614ec3198ce90a7618cc3048c731891182629d8609079a01da319c6af0d5a060c29187b51e1213fa304c6af0d5a060c6818d050a4615862a284fe8a77238c29780770bb6098c00085070a7615743ec8fdf079a1efc2b08d1f1f6e30ca2b0c2630a5e01dc2ed85070a7615743ec8fdf1b620544640453b8cf614ec3438cc51a6906ae60d80c980ee03240d580cf09be34140c186ad0d5e151427f85271a0e098c0008489092e10dc4408cc703b61fc4646814d06320c9c63a90d705622dea1c2cecb045f09a49b441ab80ee0f2c60b40c980ee032460b8c1303560f345fe41ab80ee16dc1fa804126d103261c2852f00ee17642c08263000206ac293864b09be03243f087d70fca) (q (ReplayFast.packedGroup 6 0x76c650414d82ca01040d8814f029906e634785b5216210e20a6c14d03c206e4643868d0732054463743998d521aac70782ad0eb2407c37a83050d1e1fe20dcc14d03c206e41cc815118d10e6634686a90d56383c1568759203e1bd4182868f05a232620dcc68d0a1201646048399007a3b440dc43998d521aac29d9080829b000418c832719421a340ed8399057e3b440a68cab190a141c1ca8d6e873300046508399029e32121ccc53303b6000435686a9059e01646108cab1da21494636863121821a3c2258cbe8363059400083990362328434681db0a660f1c501814d190a0b3c02c8db9184230243c98cab07361f5c037855f07c20ec465d85d719710f1e0008ca103b61a341e38c85059e440a1e3c0010d1a32f419383190582153c2448497029a10ec636842916da110434d41b182ca01043468567092206c40f0839900020c9c18c82c10a9e1abc24d832d09121aa435586f50df21a6c26490d108860f1c66a8cc9055e1e7445d8b61198e3fbc2ee852119a10f1e66787970fb906c635486ab0a76420401e81510371059602084e902ca06c40fc857d0d2a0f1c0a88a02878f13a40b28041036207e42be86950912125c1e3851b007a419c1bd43c7864e13a40208165036207e42be869306421a541e382eb00020c641608489092e10dc22b8a7705f22d3a22bc32706420bac0008319058231842c4842519aa115c6a24589864e0c841758cc708ae34221e3c001064e0c6416081f906560c8424486a9092e150496e927d105215e412482ed0a36053421b8a03061e340c62483c7084a34d21e3c0ab159d0c3e18785a50b362b4a187cad50b3e2e020d8c4e900820594000831909121aa41938497061e302c1e3857d0c0e1a5461482c1184e0abc2bd8541105215e4611851b086e305c21281b116dd15ee614800118160c841938c0f05d6115e0e991f4878f07bc1e38c270a7e115a1e3cc0f0002302c35786ad06320c8419385f90d160abc160857b078e30a22bdc63b05a20bac45c870d16ad0c3e274816500820c3c0f781d1000215ec3ab87350b1232f23abc00119420cac1908327073a0e5c0378cab07c60f8428d83c7002a31441428cbb05d632fc12a82d1114d16260008ca100a61624655851b000232841908327078e00541758cbf05a2234a2bdc4e902ca010418781ef03a2009c2bd8735078e23343fd875719ad1fee01383c7119a0004193831905821a1444a82af0ff5233666a8d45204241e460043c786420c9c22082e9078d225666a82af0f3a22ec663851b00291d5e752875720411cd627480410d521aac34a86f48af713a40b280410d521aac37a853f08ae0c3c0f786af0d5a124424484970d2615bc00a90870022409c221845b0af60dec0a5843a8af70e5c6838d090e6a331a187c57d0d2a15ec44a839d00020c9c18c82c10912125c8a3830f086e077c3548a97153631942cd8d34912b00048a3830f19560f2c65c457b80021aa4355857b0a7601ba2bdd14703be15f434a86a90d5614ec68c934b19f5059627488950d521ab4020857b14be122424b8165151e146c21b8cf1119a304c66e8425072e2d72547c6ad0d5e2a3c00a84f70af12a3e98a870c82cb1aa40b280408af7000435786ad06320c9c16093450d2a15ec27f854103f615f22bdc4f70af523360008ca7055e33c244ac4e900820004356831906421aa4193814f02a20afc44a803704c20ba41e388cd1406297e34a92ee919b125c248845b00020c9c18c82bf06420c9c1748c8b19ea0b4c2258b50912b00041938319057e1abc19584890d52125c12088cd10f230fc21c88950a32280c5668acf06ce341c2148c749407000450148958d521abc46688949407280c65e82b118d9225635486ad00020c9c18c82bf092e122421c8637112a31845018acd15aa2b4c1b3859b1a05280e1578c7e912b225400a48cd8a2e16b243cc001194e30ec1108ce88ff30b4c66b470d8ad6455a1e3c693078d13a66728001196a0104357832b0d5a0c8435583270e1a307c0ef802709d2080466680530ff221e469382eb05a2422443b8a910ec240247528d25119a13fc2a28d23073a344c62985bd14d20f8c14248cd8d522a3c0008cb5004e140428f90631a4216745454879999a000465a802703be1ab419086ab064e11042a48c9105d20b3c338867b0d1e369c69247f980821c342748ccd0002080465a8c1f03be0c841938f831a4e110464882e922d113a60008cb5183e009c0ef86a90d5606142748c910ff2133438b90090a763a946898d250f7a149428f8cff079634823fccc1f0ace0e7468944e9830a000465a8c1f004e077c0bd8319064e11043de8d270a021a143fc839719fe14942908c4d0582349434d8d211a460abc75285e9119a14d42c084e88ff3349c3428001196a0c6419387f919fe14941608d250d360abc5b147f9800232d40ef9057029631e2386c001196a010418c83270ace05440a782bf18f200c4156870d045f07b46eb822e8e1b32440008cb506421aa4355832705d233340e982cf16b62d641a0903d0c871a2c6d345678d521aac29dc4d70df1144600081dd03c632821ccc0010a12141465e439387420e4a117c22f17fd06e624484970acd06c62f485130cfa14443fc870d16d616745da40758a4a1ef2020c001198206c461681df00ea06e402083991a5a) (ReplayFast.packedGroup 6 0x60c10086910b5e1b0a485c1850312213c17a833f096a20b4174811d115b1b640b5483594ea1bc41888c0306721b6441a87430f1a0ce41ae4835951e0e4c1a792f9121620d43f188ac951f0bd497c88d68bc304fc8b741698a9e178417a816894eb05d442c923d14e92a0e3c6933c94eb32244154a6b896606140c4834502d6495445c41c98de2128c5f9861d087a1a7c21d81c9272d297e43583551165296e25f931880c30a1c03048f789ee061427e818905d20bbc1a9866e91e723cc45d85ff11ed279615690231c1d228e42c80c11145233618882e8912b028c43746818cce1a02444c62b216d21e60de90249053182c4b6859b12e11af614086bd04f51cb6076872d0995204e0f28d6a900b07f4640886e8ff704649be4589867e1b64887416982d22e643778a2513421fe490d85888ff3457c3a641698cae1bbc6778a2505060d5c58f83390d0226840608797023a322488d81688fc30cfc7cf47d587fe2d7a3d1c0c1023a05a23cec5191fc51e6e333866109fd1e5e25c845b07c2121426c4757895e443a39ac0a325811c4632b860f09d21a02386c103207d1bce3d183d28d0312fc37045899fd22c7a2bdc40d22e5159e25184b709b22fcc30e937d21e2011c53545638e8620340ae8fb90d69158620688088abf1bb419986c68a7712ec25186e507621b9a274c5cd191d137e01381d500a61f54326422d845a08ec19744cd8a7a17cc27f449b85a60b3c77644919d0a0b4473c447781d220ea238c0870106007a22bc6c70906122c3728fc118ed00b6048803f005901fe1cb807e878f0cd499293311fc2169c27f43b18a863f842c286c88727196474a43918b0a1582190d061206e18da187c04f0046137a17bc80b10261d2c388816d045f0574444815e83630c9c354831900020afc31b41ab8bd61a3c33a41658cea3824337414d8a4a1b2a067c03d1f8901d60f3911480cf07cc81c4041807a0dda00cc1650d1a033c0e88041029a05942a7801900ce4e1c34d4067830a01d200cc04100021ab418c86a9064e00642928ed1057e18c200cc04103560004193831905822d8c5018047029a061400c81b100ce3eaa0d8c1ab00020c9c18c82c116c6033c19081b105da0bdc5c541b183561244000832706320b045b18a0302061aac5e180cf03a2053424b852d17fe34ec1178a30803301040d58001064e0c641608b631406011c08186ab178605340c284910642125c00c814b1b6628c40d8852d045f3f943a0815c83630c840d584910d562f0c193849708b60bb45d990bf1715033e020814d030a1ef429281ab02ca1a34000832706320b042a780cf0d362d8c5018497101e12440a5845a819f0594020814d030a1ef4292868d00020c9c18c82c10a42203c0d584910d521aac24b8441019e29d45b28b6316ce197c3b48d3b254a284c5668fe510161f2a067c441101e06143de85250a42033c0d887df21a608bc1578c96845f280c11782af02a2309a117c027223906c60c287bd0a02158c29782af1a7e313467840cf8002110c3548cb9197a033c23b87b70fbe1f8465d8c4d194d033e3018bc10cbe0bd45c64041835605340b280410002033c6558ca700021a344078443030a1ef40d88c0b03ca00a411785650fba1f7c80090d308f2437c03f804f07fe47ec628422f8002313465d852f0bae0e4465c851f1979033e0a681850f7a06ac0b280410d521aac11781b1019e31341878d050bb614ec67d430f83c21a34280830f075e1d6c80490d30fb24174340852f184a3504402844119290c3e354821d0b620c3c1f1859f1a62176c68b430f8936124435486ab0a760fca067c1850f7a06c40f0868d0a021aa42b287d90fbe3f7c80490d31c1e2ef41878035019e0ebc7eb8194861f305c63a84cd02963232117c14d101e15340d5818502ca153c00086af09220c8435486ab092e1a340f0822f040a45d45ff8a9b153a2a648f4865f13ca1a6c7f291110c22202c53a919f152508be0b281e10d1a05340c287bd101e06ac020800106560c641178cdd19e2147c18782430c462b940598878861f00d434684430a021aa4355830f0b6a108c1b5879b200211c426486f2861f1a3c24b84910ffd08be000831909120c9c24b85f9055e1e74160843716ba10a40a88c74835705340b2804103560e841ca8c17036233720d5c04102ca05341cd83a103560c3c1c9822f19c10c3e1f08c25036233b20d5c1850f7a14841d081ab184606c467441ab8a5e0e6c1d081ab0bf21a34000832706320b0428286a90762302c0f082af20d61f648048191043a0c3a1d8c1b1076233820d5c39b074206ac0c287bd0762346429290808763000419581b1101e15342a783211e163fdc7f983210d521aac19384d724121bca0d8c6a90d5614ec11741ab830a309c1ca8075182d05360b2854f00820004195832d06320c9c0d8814d04020ec41c98457078e0e846058c27072a305c2928ed1035608cc15f8c0518462ff412482ad0442296a22bc3a1181d0f1e0008327063217e4160854f040206c419083a118160abc2bd844105d2301c1678a72876305942a78001029a080435581b1153a1aa454d804106320c9c37a83b114ea0b042fc8be6876305942a78001029a08040d88a8302ca153c000814d04021aac0d88a9d06420c9c175865f0c762aa454a43998d561be20d8c00103c2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x215c45c833b10aa4972432c35910c3195c71e885b87e2483a42ac77910b2215c45c833b085240f23bcc33f0ef20d7200ec01d0022046c42a4857830a062467348559f8e06140c482fd10f64bc417a874d11ae178467388fd10c2118c7c78a0911d9210605e891d118a3f1c48048358bf22dba3a8d1c109b113ee49588cb1f8e241205ec225017a1cec41a892b09f61d4241ac2250e7602f40c4817510821d4441a901110b5210617f88ce8ea313c427e863106ba40f43c68a930e862e2a39dc225017a06145ae8311269a1cec49582fb11d11cee0c280bd044a2d74188934d02ea216c386c18305070d74386903c844b05d40c280bd02b6178442d82830e760cc411242838dde0a0a112c225113e3e644244283896e06240c1865705061b8418892ab0f2d1cee42d818903060afc5ac8103125e21ac4748e1102b908960c1892d11b5037e3778282817b02f411280df0ea116b619f833d02ea215a27dc33f02ea21a206fc0df121e248427d889d0c16232c97882f50e9a23940ba88f710d2047439d44fb8f82211206fc2fb06060bfc06f84fb043a16b44388883100b0cf49bd45ad89ee13c40c2818305164cba27dc0df030a13ec44788971122224c19e9053219605d43c5811d10aa1d2c8ac44fb8c162304415817511462b0c42c40df81be13ec2d688750c170cc45ac45ad89ee13c40c28183050e4cba27dc185112e2244449886f21964b2408e885507b70cfc25988ac81bf037c1ed88c911c221049648f99067e21921edd37b0f820cfc54740df91061f0441340bd8ea21bbc25d822502ea2344373815b002e46c442d86ab030a00440c1801b16b20c5c19880ad1fd2037c145849b07b613ec05e8e7118fa20147cc882689f713ec27885ad030621b46aa860b198a209a468c15b06222d621edc3db02b6007427e818309a63f64944486d830a060c5664225844a056c46782ff12551dc66448848844b24443a88185044a0cc45b6886b067e12cc3b887410e960d140b588e9023a2bcc5d9477189f613c40c3818302be027453a4225913e47c405593050e8a0c243b88b4f04491c362fc878d0e1a0b123a8c751030a06244688b5b122a213c5de8175106a21b42598c890e821d2c90d816b16fa22da5dec15b11d60cec46dc92726f6236c5ac4b5b8ea223440ad8183125b2f9c2fc8bb1058923460ad81850312244449784b1068205d443588d1125a2d6c188833105d2227c08e816b0e9a1d0c8ea884896b7056c0c48183057e040c0ae92c30e8124b64978911217e23a246dc3311141234625881850312060c31d864511d20bbc175811d062205ac15f870d0e991d4627b84fd0cde236c46883410ea2243c258892b030a062417782eb023a0c441a88b5d10d2232c98f816a8ea323441a084fd09ee19bc0c2818905fe0bbc175811d06220d445ae88591182459c3a892e291a313f427b866f125a06140c4818305fe0bac5ad88d091b72ef446d890f11ca191455448db85f6236c5e0c63d15512ef647582fb12592eee0eb8c0e976706140c4818325322d6e1888b5a971b339c4164b6d82aa2db242dc33f0676216a5c5c15d16df040c9be42d58d4608242de82d496db1aac1ac8fc08937061427b84f10936060c997449ba61a126c34a8693262a06140c18151029e0b14177849116da056c45c882d11be2dbc37588eb17130d04256860c96df224c27d84f1030616b45728f2f055e3ac224dd30d0ae64c540e88151029e126a5b6c18505de124447048bb8cf606140c18e871dde3ae472a8059059e0ab4018905b1b4e3ce43488f368937061424d86911d0e3bbc79c8e55089644ea24dc183058a1a640c184e511762e2475c449189361242552c18503062a9475c4b658d0a3ada5b1c46b11792d760c4818316b70afc08c91d296b306240c18b57a49a0b025a8c6d30bb2132a402c185030620125a7c5a50b3e2492572c8e90b3a2382566d2a710dd2ab60c281831bb2352c0ea8dce95272a4c49588cf0c02241a549ca93117a17f44654a9b8d260baa549c5ff0c062412469c8d3080a237a48dc91b118a17fc48e4a758b560922359ca9711a1056e0ba86b30206056c54e882282b705d40ad8a930d66040c0ba8a7515362a7468a886d07260bd442d4a9d867e497254dc6ef153320d436e46b382b61acc4248175152704bc4354a8f82ea208a359ca7502b605d454788230d662192547c33f12172ab41ae46b389f613c4008801b0b36029405785ab1b860ac4359486386760cf4453485d9dc2234241ac33f068221b23a7c18503120d440a3865f05e505a625084d882b705d453a86f1030a060c0ad81690622300c43082f505fa216c42985e110c6117c42e81c9811249fa0b4c2f505fa216c4298189030a0bac174814f030a060c1008a930d2246220adca750de220d40ad84bb07260a0c37385b702d20bd441688db24363fa4453416990120fd437883930e9a1d3c3a1870f151e2fcc734859302d1056e41a8a750d52004400e81830036242c0ad9189066a18740578fc1023602940e44a95823a4b8a0e4cc31055a30d20adc90b152a0bd444980a3247a0044547815b0206072254bc2f511d52a56008890b0de206140c482e905d6052c0a781c91526004400d80ad030a060c1478a951ad2225443d810b1b752a5625184f709e215ec2bc4a938de2128c27d84f1030a) (ReplayFast.packedGroup 6 0x2f4411849b030e06249a78593016a20ec7e08729073120ee05e882309364d3c19c8593104602f427b84f1030a060c0fe81fb029e4cbc34982ef092220b400b883a90a702f40c18b031ca920ee90388e882b7208c05e84f709e206140c1932f017a208c24d81850306056c95482f6904f195c9074823904e214c4458185031220ec411833b19ce21da41dc8271076222a429c853104f005c413485390a60cfc4458823107748ac4374823817a060c1ae8bcb0f19075e75181d71e0607546d041d783c6075c6bd482181562faa3bcc0f300561c12359c1d31e09182e6a982211b510f16654926b1d52077476d40bd817a208c1e2860b109209343ea886b14be1de449780dd0d651de60c28187095a0d041ae878b01ba205c8d482848d6706140c383572539182e1e284c9017a208c0c4818302ee182c147926d0d662db419b828306120cec416889315ca1cd2359c1830ef20074141892d0d651de668a8a968c170f142648177017a0a1c48f860b11391dc62648477893a05da1e2c0bd104613dc27884fd03120f1446d86f920fa20ec0e086ab06ae2a1c0bb849d066d0f1646d8476817b1dc44108823078a23ac45388e120a602f43c588df102e37021e2c8230ee2236c37c84770ef2218c42488b3125e0f1449248638ef2481c81e835d0bf21e2c40b8863095a4d6c7e993550da618ec2ec86991241218e3bc835d0f1a20348a789268ee3208c05e828b02ee2db44118331003a2084431835d0f1a1d0c485877091cb4b1407648219042236e41180bc844b208c112464b8c96132a46bc5ff2079213e40b874b096a23940b5484588122b7a420c3311c11208e00b80c79082031c422882306a2235a411c01710820ce40c2882311b620b41a9884f06ba1e2c3a5881725c623968c78ee091b7005c06382fb1089031e00b80c7119d210600b81850312233c42080c70296211417488d785f620b2467c185031220ac17a82ff105a211467388ce91ab0d5439448d1833a4a92022cec1008a10f2129c43306e6094a467c15b02ed017602e803b0a4e30da464c2e105b60cba382c055011e1c12462c2a718bd230635c8c14917b0a7c8e147cf80d61f3a07bc0f301ed22e632982a105d922de0c992fa89c300a41cb84e0845708e41159120915b03cc169812c9147166c6594897897e225a450c6cd0d69227e6398de084fb0d3c13e41b18d5a06c2116c001045901d600080748b8b152c2e2489d90aa2b4244bc13f17411f3e00087ce818f0ccc06347d389421f4a44ac4a10af513360c484cc91231284878438586660e12447c5151769223628c8c46832f0acc0cb43938dde0e4a344c3190d111ef60c287bc910b00046054883800232d2183c001194d093e12a824e84af0c1c12b43478a96489a13ec27d068d21fe1a7911090f712f48a8487586a62e923f4c0a70fd1044e14e811290e3145c95a430b866a0c2a436c353254121a625f879b0dc9217615085f690b31bac60146698cd22ac23a7c29f026642b229dc6ed0a751ca63549322818f06240c191b2802f031c3548017066a1d3c83e8fc0802f004400d80ad002d1ace19d88ea802f217435980a506b2216400b8185030e1ca41ff80eb01724a74145485d818e05da359c15510ba216400b86a9030e06243598333065e0d5414546b3831221a4936835507fe4d544508185030e3e5c05c82850b6e4d4435948698ef21b7242ec28f002d216606381c1118a06140c4817705ea339c46f4729a2be1ca242ac2fd05f222e200bc49b002e05444208855014a215e0c281831b9e074c6ec4855830621bc43a80a71b9e0ab46dd48418312060c46a40178936005c1da80c70d52060c42080a502ee36ec6e78aad10fe0ffc42a8333055a21d242acfc116da0ce442b48419082215242bc87f26be223242ac49b030a052c42a887710de029c6e24855814a2ab2420c0c7104306140c492428ef30d0419e88b68b5b030427dc4011f2a3222063c17509f60cd49748187030609040638779050e16b436e4779825e214a063c4fb066a061c0c192e90492164c3548189018e0cbc3a7c3390db913ee3a792e909f613dc278818503061de4145849b1bd215dc64088948ef305d43a78fe915311d3e3768175153113ee3e8815a878b10245ba42f78312060c0bcc331057d007600e8423017a231446784fb10820bdc3e187c50e961d0c406815d0d6a040c2fc874f118212ac410817910ae216419f816d1f1e0154090822e85ef21042118779078a17e417b86b48ef30614081815d10ae1d042f088590e96205c460833f1f1e29ac225835310b90f1642086a10ef2057c3a087490e9620543a786b7118212ac265885710b23e3c1e284470f051d3e3a784151f52197c42c8483110a116a3bcc84108460bdc3bc86b685ef20840c2817910161d2c42b85e110b2230419f84af02da3e3c02a812105ed210645c833b207a0d74903925d0bf21e343c881030e8620343d2815f0ef31de446084ab24de132a3bcc77910b20f3c90a477989e204ec0a980cf087913ee00e8423017a231446788cb0d1620840bc92490d6a202c3a5846505f6230445c84fb10b20cfc257816d1f1e015407982f689f706140c48351028e0ba200ec0bd003a13ec4628b63119513ee00e82ff09f500760c28841003a241c467845d12220bd42f088e8803b007445e877910b2)) (q (ReplayFast.packedGroup 6 0x474983887c8c971eb4246848107a60d8c1b08cef241e1bac32586a110861e0c3a0880b0d6a411c91b88d8908720f425585d311d51eb6246848107a620f4165818b0cb2483c32587ad095623fc2e98fc720a621aa3d6c48107a6062c32c920f0c961a84246836306c21e0c3a0880b027229b435a91cd208e414c457464b8ba6414c45a448d87a623e4325883d091a12ac48688df107112363d687c50e86123442547ad907a132c7a583ff1085192e41e836306c21a843d688db09561e0c3a087c31016192a3d6c8f907a512063c687430f161eb41e9883d06c6120448788610dd602dc677863b113212ac226811d07e231c244cc3d30dd6311405b83590d5623fc97c815d1186040c30f8ce306660b142c28457034a2262430c3d306b220f4484845d10c2244a487c4810f1a20343a1878b07a60d6441e836306c21a8435a815d0f0612ac430842911fd12063c687430f160f4c41e836306c223e4246890f0d421e0c25584811219243e3c6874310973224425490786a619ac47643d5907a0ffc1ea46e7819e054a008c4bf06220c5c37391e700211b0e25f8415094a1aa43618fe10c4e0c4418b801123ca1b9a482c52506e9123630e84a50dd621645f9831102ba040c21e843b0a42123437286e70b0a06121e9c3d302ed240641e836306c212b48f187c51e96334c421465b8cb6194400e48a986c60d84454483d87a624641e988df107923f62c38fe091f716a436548f98276296a476c4c311d923de04282ab0102006a479c65710b7216c638425f86ba097c3c546f38f8e132a1afc35f06c20ff43798f4a91e30d64335927091db1bf4372448187fa1202475d0531161213e1ac8e3c84bf097c42781bd051d23a68b5822491771bb47f448a99d86057241ac80d0e86057441a86b4914b12dc875486b915222c495888a490bf112c77043d387a6217a433c3791121217e43388f110860fec1ea482586ee0dd4005935c8e3b0dd480b85250d8512061af83610e390f4e240816307a5120646f817510490f4e42f848111da0f4c19f86dd10a21a8c25a88ba87a70cfc1af836110121bb41fa870d0b260f4c8c187a68dc30c7c18b853a8903219c24088eb096612d425488670dc223ec1fc83d510a11b86251886700320d7c40486ed07ea21ac1ea8d0b10720f641f087f50dc11206474833f10ce0d7c1b1836111da1bb44358d0d090123b643388eb91f20fe41ea884a91d30cfc36e88bb0d46214245dc33f1175217e433885f1197166c19f920690bf0d7c1b0885f07f21c72433c8cb02ea209446583d50802219a472c92311bf10041ea48d3853249ca465c8cb0ac2234a1eac35f06c20f52469c8e51196128c2bd837f11961bc446984b50d460d8c1b0876b1036211c9bc883891a71a8c25a836306c21e0c3a08c88913347c444c48cb91a6237c46548e5825e2142470c5fd2079237e259837f11b7243489a883891a704bc42548cf8dba20e2465c33f0d4222ee1b183610903460c240471d8b361c72459c4bb0dde1362453c3530a75227614c90d703061c920b9c1fd02e50a6e14d83989127368c0ec8f049117334c43fcfdb191121ee032902690ef128c3654875955e2de45e4860317dd21be0e9908890db0a1c679486b8946405c33b90f706e919de25190171fc21b0c18883330a4a19dc3b64017806a005a434c6850d1641bc9ad421f8612087c3a347a586363f0a3c8c7910f4a1e2c40b8341095a2d4490348638dde39ca42bc3fd209521562cd920690a710248ed419585660652391c5e90cfa1c8a0cad2690329212628f8587003900460088868805b00440164471802211c2274c01109d11e6e008879a872300441c843b180220ec21e3c011078d1c4600887108a77004429d432980220ca221fc011087d20ee0088ec881970044065401580220052416c01126e909be008826e90570044929482380222fc239dc01120811c360088fcc8c23004430846c980223fba323c0112245050600881408c6300443234621802221d22ddc0110b750d1e00883468aef004443f41458022051227fc011241513f6008862089ef00447c544f1802221ea24dc01124390e660088db285ef004443640db8022036a112c01117b107f6008923e83130044902418780221b220c2c01118ed060e00890a682b700447f640c78022477205ec0112339007e0089050803b004427f401b8022007a00bcc390a2a4152008c011030e0c4405e8185003a060c640815b03120c0c17e88551536232a008c0c7002e061c00e80bd030a00440c4801b06621cec056885702ee028c67382f91125031e0c28189018e2124467873b0e1a05dc19d8b8c830f00740c381fd002e0bf441541fd82b607f411286f916da05da0fec183017a061400e8c8109ee07442788576830f02f40c2801d030632040ad81d109ee13c40c48d390581056e00e80bd154903de214803101ed007600e80bd1046126c0c2818303f6054417b815b002e214c415415b830a060c41180bd03f605440a7801d03fa22ec05e8823093606140c181fb02a20bdc044801d02b613c427e86311e6e214c48d88f308de232a00ec15b017a208c24d8187066a007437e41fd904602f4986401d817a208c24d8187066a0cc400e831102b606140c481830df207f40fd8c41245215cc349806d029e02e4248882d11a62394474418782b6) (ReplayFast.packedGroup 6 0x4d6264813502ee3efc09d838705e6197c8f492d725fe224c20d86990ade0f1c31b42f38f8e1324207813502ee311468d8901094e132420787c702ee04ec7478fbf02c6346c00c84430ed23c041798f6b11de113c3fa8e5f0f562c9c0a883e485e7016429c82d902561cf43b3864d03a20bca09ac4c9081e05dc7df813b11e61be419a89031a5e197c8f4835124124bfc1f880d3026a106c1c384f7064616640cd808511ce0922481c4c902ee41f409d88f30df2240609d88f31f7e1f1c481863b1202242640e91bd1655240e19a813b11e63efc3e3848f112642f409a838708360a942cc86cb0c36007410985911dba16dc19c903111fe11a45c782f516cd23be477890188d2207447fd1bd166123be40e8b6702162eba164c8ef05922532477c2fd05f22622475cdf51b3a038471348e58ed2080414648df9b2a36642eb8d9690fb21f451d42f3851a3c820e6c1cd05e5224e24290ce85e70a641794241841e0a1c12047858f0a224a15ac0010569196e04d848f0782196a46ec5690ada00720b9c35502e5236e20d845a898b131446d904887cb367c1f28e2891b716a42d3865a91b30a7c17448c3827e438a45ac5a90c69226614f872890fb180c2fe8a1a90730ff44ea47a78482091428b8f8085930bd44a7410981e604b408482c888ef3b2c8ae82c486170cd460140eb87a61eb4075830b08ee3fa446144778dda230a185c3d30f5a03ac41c91a507a61e9c3d680eb09460f4c43e830b08ed21f614588b490731bb441c4847877a007a41ed33103091c162358aea88fb3f6c6694477a37a2cda075c0eb07a61eb40748477234a2f7a23bc1c116e21bac17f8bda81d703ac1e988390dba20f438240eb87a6211c0758477093a2bdc7cc833b01ba4c3c5cc44778faa2902075c3d308ee03ac053847c81d71024052815f0e8a1d0c395878d01d60d7405c833b18e204e40538ada88ef11dc423c3d310fa0f4c0bb86dd09f647fc42347a791321b723bcc0b9261d1b8e3759331078e4c9427f86550dc50b2616480088ee71bac3bc447d8faa27da1ebc64f09fd029e20480a70b3e236c7a5847d07ae1e9c389877311b1236e3e287cd0ede1c4c46cc9f919bd17c62f890b48b3316a42d3801c8aa7154c2cc85e68a97152c33c48cf97ca18fc5cc48118fc23b823d6c3d31022236440888cf07a62f745f1840915f61eb47cb8a431f3202e419d930f1735233e40888cf07a6236636e833f02ea290a3abc7570e961f0c25788e2919f20441e98bdd17c6233c3ea8a42919f10248de8b3526aa12745f4486b893e17d4210481190d62042461c1750e0a1b72435c3d302ea04bc435483990721b722fdc5fb212921f68de8b32902305dc43e83d310221b7441ec91f107920461e988c3014a228c40848c3893a21f245fc13914da19648e64839868220e2423c33d108d21f61e991bd10f922d61e980b3261522c638487ba841b1c24106489d8e8649123f3c33102aa0a6409c8351261e3b74415889c8f0b079496c45a1827230ba2cbc4b5067e2154903903d06ba16842cb878b102e468c8dd85350bd2170c3f38784907b0d0419d8b9c8e0b0d0419f8a4486f720f41bd435f86be1c12117c35f045d22be1af928680130d7c00446ff86be1bfa3c2c35f0f091eee1af87ba91530d7c8a6470986be1c22380c35f0e0120464088af691330cfc19e8a0690fb44d4599486ba26a2902430c5d310a31ea420c80da816317ec05890a1205d212e3778fe8908f0cec58d4839867a2cda419d21f02c91eb62578be310a62bea3d0c0ab235d12a62c9882089370cd429d444d8986126a1e9c3d3127e05d41e9893f0f5a0d6422684a9138620cc4e2883912d212744be833d24ba0d74081878d0f420ff442189c708d626dc42382ff131d211e23e862b25c210f42c98f8490871bac998849a907b003c2104839938a20de982859f015647c418492be90671eb41e9893f139248ac4b4849d12fa45544e2449b8dca193c24d47ad889a0f4c49f89cb095a1eb240fc33103320a645ab47af86823e7c80e47ad82ea270a226c44d13860f4c0ba893e8c970cf4825444d8c9627141e9893f089a25a424e897d0f230cf442b464b93962714246c3fd26a50f4e32583d3091a1bb44e18c5d1389123619f848d0c960cd41e9900709463f844e2859306ba1e3c3878779138e454c2bd89aa8ef3330c1e3464b9392232c4e2448d867e4c144b443d393960f4c4be89c5090346fc40f8713069a0d7216bc34d0d461d2c40b82d70f01088e14c822288c71e4495d43d387a6272a226c9c507ab315c7a543d386be09341a6883706ba1e2c3c6874b0e864b8c62c815f0ef205721b1c3111e910d7e41e835f08ca0d8c1e983d5261e0bec46e43d586c620f41af846510720f4c06e91bd11610d8e41e835f08de0dfc1ea883286bf0d7c42388e506bf0d7c480892912020d7c46f885086bf0f4c432835e86c30b2c3bb849086bf12343d6835f107a236422e88dc86bf123441e82f5089a11744818361091a20f417a844d08ba24242268363091a1bac41e835f0b26117467188be889b0d8c1b0883d1226230c3758ce30b260d7c48643638f5a20f425588dd0676233a1b0c64b0c761eb42468481107a0d84255923711b90d86350883d06c60d8445487830ed6040c3a0880b0f5e1ad482388ff11b2118c22682f911de))) (q (q (ReplayFast.packedGroup 6 0x31614f811122ed030e104892104ba31642d1818d018a030c4584161841205820e2c1c510350606362818116f10bde3638fe10a3e0bda365c74b152a3b3a254c4a919c5002680f80088b3f167c3d046159ada4d5a2fbc6eb0bed07a637581e88437129436586150427084c10d46e386a64c5a362c2fd05fe2aaa307c70d10b239a4188912724ad043e0878115003517de1ab86e30906471c37285c9107916e620a893e8b2b3eec00d45578aae27ea0f4d331066a330c0f4877306361654822860f0d89165624285a70b321afc41e85f68b07148421e420b877616e42ca820b0b0506061818a7882ff05fc0c087809413006420693688347068c00d453b866614ea503c87b07e5097605592ad23e105860558160828f34bc0a3825c93f7177c1e78fbc93f30f643fa48478d52211c81b49f7866a16a428c86ca93cb0f9c39d49cb9e760e5c6ca49c9866a16a446849c787c609fa44cc20f069e22624e2cf151bd20f3479049c3868a0f4a117c0f3045d1e5e37786570f2e218a4dbc6ef239d218e32b8862914b4b8c4878c5890830474452472586621c92313c8fd0db9144e1438cca832b144c0ca46158c2a189c31042118532055410888410426316c3098620935f085400d49ab9fd22c3a22bca51093a2d0a108c1551082062492041cda7362f3a0d2c3310d561bac30f8ce32662169c22b418983321aac198917f04220d4c14c81551dba06940d181890282483c0e68c708c8f16a435c85a70c8e1c9c310498f842a249a4bed05316491b3614c835102aa1ca410883311dba1b324b4c323062a0b0a392c19904811b3630f8c5b25ca060c0a08724843f0d0457e86cd05ae087c35b493f894a47ac361492f8ba60374949492d870e1842495c217003924a60de8200924f0d3c83f49258682295a491c3fd07fe2602490d1f101564afa0e2c34b0d460712190c3210d351f2e52887cb13f524765a587cb1595183e307801c923747c44b6490d87fe23fa45ac0a5015625ca421c415116920e60ab906c89eb0ffc41c422b800208aa15cc4f512190ad615c82b4907b1bac41e41e98986210a02ec1e900b9245e34689168acf1bc42b348fd867e23f248cc0ed01d521b6107886c8f3b1a443ce47cfa0ea1f3a43cc34f10f10c86292832088af1bac22b424f8d46093a48bc1e113c9245625c8cfc86530cc419449138d162d3230dc6eb0c35244619e8341067e283a388c33d0682261a30dc61b0e21243e079835e858f0b1c2c990fe87830f049b0490da1560e4244ec80d22ca2272484c6af259923fe1fe89d891cf084c48b48bd8c0228f2444c6a9094a41ea440d135147910e62cc866d05dd00e601e8039087114ae20d888088ef066423b419d833a14aa0a1c14311792206332885c837306e421d482b9e1a0e5c6c047f18fe2109421381511cb91fc679f81510852395a359c6b303b6078475446b38d663b6a373c4eb1c29199e24c86668d033f9c3f8418fa012063a338d06125f9199e24b8b53065d19261d083951b1913e62e6868082e7130409d817288d3129444443eb87fa347a095c33b067a25da076c4c902ee3efc076812b099205dc37384f9099204ac0bb86e70d56199c1f586fc87ef0fdc4cd40ed86fe11a407691ec88d313240bb8fbf01da1324324837f08d11926432817681db132493284c902ee03b40958881099223fc27cc6fb0f9220ac48484c90df6105485e837f0c76152420786490ce211bc27c88e691ff03b435583eb0992220437e8666910313240bb80ed02561b9e08c88810276496437340ed899203b40bb48fd86820cec515482b9a5e20ac198829906a2051c8e1936f073103b67df88fd01da45f41ae8341067a23fc2358b4881db04ac95888fd01da0d7419d833d163211ac59040ed8f1a1d0c0ae81030f1e1cac42780b902de03b4484c37f0f8d03b610380ec91fb04ac469886526e61b720c3c8fd030d240e33582ee920340cc12248b5866a121420d86c7116a3f8246ac20f11a923ce3758c448cc305545f644c59e42387c0728d8a87934be44de434387921daa095c12b098a19841bf8415097a132400c907d070e0e241a184a509ca127a1a1c4c902ee199c1c48387082a42f431d8fbf081e1f1c324846f11ce13e41a180d307e2056c7b288f31eb60e541d085d71e86367c7b088fb807a3f72479d1250afe10f227cc4ef09f213d42ba85ab1eca23be7ad85d71ec1239e4ea88b7a37a2d02333c0b707e2213a330c4c90df61bf484f83eb02ed139625283bd077e007c0ad843a87d70cd42528415097a0554427849f077a0fac90786610cce166400f86ca898b04ac262837f099205dc20a84c9188a1f1c20790bd1f7e18ec27286498f8e242432444e589ca3d6c1ca83a11e86367c45b80ce898b1324095903511f204ec37c8335098904ae1bf812a90b741dc401c9bd132a3f1c4ed464d85fe26f2095c64d025647b2326c37f099205dc09d8fbf025623cc234c7c70c9211a44e089bb1a3e25ea324c979136a347c4d744f7810a43921a1c84f1a5e19c2179c157258d04ae1bf812a826b0cd430d88fa8257110c26487c7081e04d41a1817702c63efc09d8e8f05e60b2c47a812b0e7a200c27b890908de11a44458bd489ef1a149aa8648868704d426486fb05e604fc335885b02ed0bce264813502ee3efc8e5846f08d22e4c59783430db9) (ReplayFast.packedGroup 6 0x205c2e891d50d7d1dbe07584c9178e119422e834110323e6457846bf94ba0bec53241bf86661aa41aa84c90df61f247df876f0166037469d80d50c622a247dd86290c2e0c8c0a28285037e4a7c42486bf02e11e46747844b1ed51dce743844b1e711dbe147833306aa037469d922d259604c409b83230daa435c30b814525a91cde1a0937a8e6b0a64493800105811916311864509fe02da372cd8b26523caa2a5c54b0d39191631186130d1e191236fc1a109fd1b562a386d506464b9236ac9af0a8d1b363168619028905c60aa81708ba3253c763895c85870d540aa85d1018e0b0a353d33b241d191627f920e8beb06fc7d345c1899234ca2dfc4ef09d619e22d0c57304091676117816a8953024400d4115822a054a23bc3ff053508be02a822f02b9118e00b9034880704fc1ccc66d0a9a0bba1b0d1d5158d0a962fa82a4861302147ea40a78f92046419880a708ed0a0e2048f96846319044d3418986fe03aa053c62b25c208c436f40638c7a19144d14017814e018c00b8b11031204a455e4189814e005c4ba8f9906762c24587930f081202e47cb4017814e018c0c4801713060d24234846b12f5005e05380630312260c00b80ed08ca1eb200bc189014e018c4c1898510d2261c4af89851306132437e8981051602dc2ce8f330b6e171c5b492bd25a242943f691b91d723cdc78a84030bfa005a0c4c0a700c60624141891908ca0a0c48c84ab16820aa6204829ba3b23222141c28305520a6c184834988ca03aa184c46908d62b0214dc28b06b23e6419d830308ca03ac84b813b25620a6a154c2a911162b2a154d2b707fe118a141cac7256e3e645a4830906761cd4590859311e24b84075845d165d06260538063031204a41458283159244d4562428385060d642648f9906760c0c23280eb212e04ec483829b87321ddc9968a68850704a414185bf1f324adc906833926e60c0c2fc85fd027229c4544829b16610a0e564886915950626053806302aa13245a3828306b223b437e8b41016e10242db85cd0fda167456380ed0662246441984ab209a132c19d87c5164220340c486b50bf24902141c063014e222c5a440a7a37a018c053828308ca24641b04283a37a2652053d1bd014e018c141833d0552119423580eb08d24c144b342a9867a3e443a34283867a246423289190956069627a904a814f018c8de80a7067a069448c84ab042317041ae41a5814e0cf41a440a793b6029c094c4651231029e19e930512e1018e03180a7123204a410889750d9a06940958977130e248c141421180c6029c0948211123212ac4c987af03d22662108c61f0d9a069448c84ab0422192c3d788fe842324644d0845d13760be408c8b7b12ad04a6053891900c646f409484ab161e1024306935506762c540c58b08825312ac36681a507fe4dcc3069373163e0a0c5a240a780c608440538129106e257a094c33d02524c144b041298c3e0ccc19e925d06ba040c3c5878d058a0b0c40b8743053a37040af88b50dd602dc6778ce30caa1614291801c814f084403181290552029c55e42a988120aa49aa84628553187c154446395963e647cb877926e504a619e81291b6218347cc84ab15ae23cc07542a98dd602dc8948ce28253187c199833d0c1a4974255810301d60b14161909702760c6c094421184222604108806305520d8699989608553187c199833d12da082415486eb09510aa64ec835d24ba1a8c3c5810320b21e02141c64519ed084603191bd161e08440758ac523aa1d0c3e284ab11c5084647988d3158a4dcc7cc412982a600ec1cc406384220a0c15489190956018c733899680c712ac20483611626118c826812909962c5419c833b0b261f1458487430cb204e453686c505da31c417783130646057c031809d087e079c12442a984220a0c1548961132e20144ba42a984220a0c1548b130f822af2154c409067a414c3c588171b820aa4826937b01d6219456b42a9a0a61e343a191d515a90a0e15487e70b421a9c095835d0f1a0cc41418fb111391a9e48c84ab081204a426585930f8a1d0c406923902ba1ad414681030bf22dea2d0c2a9123212ac2d085e38f2226122d0c7e709560d84591859f867618321b0c4ab0d4d0aa6154859f0daa16841b0895f02564dea1b0c2a90b420a2c2cf86d508120d843d684ab209a211419d8abe86c34ac409d8657104e0d842db85e3157d1b564c28ac908121b548ed459f867a215419e835d0f1a1dbc372859f12e11b9615486a70dab219425587ac8d4f102432542a9855216fc2318acb0f82261a2dfc98515924adc5a542a9867a0d743c5878d102e1d0c6e08855160e47544ef421184222c3c4c082a90fce498c58f42a993022b147cc834106762d142d08b1e842308448de8992842316fc19e91bd13ae0aa410889a10d4e1b1e0cc82828d4f0be44ab42a9866203b448c84c90df20aa422e89ba8553189415487370d3e1a6414e92f48b831e34353904a8b7f46f419e89d7069320a4903429793823b1c4ce41a586b2069214ace51055a0ac475891d11e5d030e25a86a3069208248f887410e96205c3c092e305220a5c14a811d05da18ec36a85c10b7e030a362c3530cb219260998adc84af02e412b45a3801e002c0a445438a8619244e54543871e0e6c1ce8d8e853f150c00e425d863a42420c6c3131199)) (q (ReplayFast.packedGroup 6 0x37ba062c1330189012e0259034830b02ac4b1413d85721ea209bc74b102e217c971412b8236055c8774115827a0d3c324801a81f702944b2404b822a132402281c501f60a2c059804b025616c437e81319e6637a40528828825704c408a812b009613d43308348826304ac02584f5038a213c1a4404b8166045409587c7099201140e280fb07ea0a2c00b835902620364069815b026e16c4025829507fe20a2025c36f010e0c2402541378dd618743868583089904c605980fb05164c3c9148c711aaa1ddc0a58a61009618c48da831510b216c44148294825713240228115038a03ec1458131025604dc37e83b3016d04de26386ab02aa1324252866101d606141ee813711d106160598296826f0364069815b081e021c975412b826213240228115038a03ec00b930f109e03ac255812b0412132a098c1c5022a04c409c86c514da4c3c1128085022e054a098c115038a132402280fb051623e407584ab016604ac0988185059904c62648045022a071407d88f901d612ac145813102561ddc2d880b3081e04dc0c2c0b901b2034c0b7872d02b6081a09bd22918e2475c0a58a61009618c40d391b50646086409b868f0522061209bd20f2602173427488dd0c22466a025c36f087a3ebc02541318dd6183a07dc92f195e3fa4916891f1a7602cc07d81370262035400d828325a61bf4220836186de10f41c0801e85070d6435581550dd60a0c3278655066e10f41b98a86868f112c74042cda452355214bcde108ca3e42148c36d08790a0e14184fd241d0a0e27e87be825704ac82541c58506071408a80eb098204ec875829107fe18ec40e4291822a07140758155098204ec875854907120a447df801706fe0a0c14b82cd0cbe4d0c434846f13650b3617a83f6852f04540e280eb098204ec875863b103a0a0e14181c501d63efc14b91bd15950a5e0aa8115038a03ac260813b21d615241c482911f7e0a0c8ea8749102a46f448e4291882a13944444283808a25cc4cc9333130e247c17a89a6838b12ac0e2888b05522c1448691da838b12ac02281c50506264c4b682f52666268448f8980850712ac02283d507d625844af82f5123e258a0e2c9d907aa25ca0b8c3fd26a9045608a828302e2071414891bd15810a4600b8f9b05fe2cba0e2c64d002d05c60e28865022a0a0c07584ab02e2259c560833d0c1a2bba0b8c4ab02e2214c7cd8b2c82e34ccc4bd41159f7e0a0c07584ab052204540b88f990676119448f8b9285230a0c0e288bf03ce0a4456c859f15dd0a467cc885306762e420f3c1e712cd0a0e1a381c5109e02e414b801710ca4be43a1878d08d60a448298ac705062d02148d0531305095e17f896e84131f143e687430e26414c17f8360838b0b341b181c51116095a0e2c363002e0714166897b12ce27041a5905304120bd4351878d0e0e2674148835106fe48248f641c5859a03ac2558363002e071412b8341256e0bd45608ad920a604e41a8878b24ba412c3ed881702061014069935b02a62b8431d864908e1095e57a8f9b166107161b18017059a25ec38889671382414c10481c50d461e2c3c0813906a24c3c3ba825686c70b34022836309264adc56782f5123e2b62249caf51f320cec48f8b9686c70b34022898d05ea247c4ce434788ba03aa166c297002e042c928801725f21d0c22e80eb0f1a0bd4085897d1a5e02e4166905315960ffc7cb42cd8e22497214bc45d1f7e03aa0e2c9c1133a071414b42c386c6226a13dc4f509950116153804508c507d619d8a2882e70a64767417182e21c140b941eb91ba1a6a0cfc34f033d079e41b89ba838f270c4d241bf91fa0d720d8c65f1185067e0de934c82e72be40b8c45d08ca2bc208ac4c901d6119440c40d78532469c08780d182b2263a022c4c902ee034402280dd01ae22fc1aa8c71026e052c1628969022a288c0b881e703ea0a141eb869a82e30a0413d85c903d6061434d4115851e151a06bc6130c89034602280d10992037491440d1808a035c1998171022a03446388131026e052c0b9819f241e173c2e480c705860b1414e86de833f31c40a5833324324b4c0cf81b1151217d406341b1826e04c41aa81550c620d1c10a8832833f0ccc2638355059a1334161417398e20ccc1aa828f0daa18a430b84ff0d4d035e2e0804481a3034406b810f25d505c614c8139234e31c497580d1021d011648f81bf099202cc0228d3b1f7e48b406a814f0c622a240cf934102e2184c312854b0ae64d1a0b8c0451a7602cc06a8631151248b40a79341033e3b2c7df80dd06aa1dbc2e8836f101e0a1208ac13b022a05ca022d22d008a25a414792ca808b06fc69d81c7026e48b47df84c9008a124c25386230c2606c40b883bd003a18642b490268c33152434e41c789921be2022c0b31a763efc91680d5029e18c40e382c5008a1dba0e3cfbf245a03741aa876f0d9a071c76592da838f3efc3b786190c5a03ac2558d3b026e06fc26486f706aa055400082bb056e2a1c1c09175204e1e149a481c68d7f16fc34d454b84021be42a545d19f7e1b343b74173a12e05ca0e3c5d1099506fe3548333037e0a6409c91a722fe42b410a81c7021e0b0a0dfc1bf0c3e1afc5448d3b0c6202cc06a47a1811215cc7ea869b0b7e0df235fc1bf0c3e0ccc1aa80dd1a7604c409b828f0da917463e287430f86) (q (ReplayFast.packedGroup 6 0xff606090b887d709ec7d443d7869a12d441a881b0e9a3b840b5863b1081094e00b8b7704a62dfc37886ef17022e0c1b9c9931d9a231c2cb4363802e05d45bb4253802e2ddc1298b830dda2e044c9833f1f322b4c1818a7b0612066c587804b11c22dcc44b8b6a84a719ec11cc34d096a2dfc4c983090b123e645878ad324f20c0c53d41ff8d361bd20cdc19b10da0aac06d419b9f9608e414381bd033609143bf8517010a07fa11cc86d04a608e414381bd20d207ea129c2871f9621b40de820f01224bdc58e909524c210fc0cd877f0a2e07fa009c013077e094a1acc5170efd0d2e25186f109b10d2635686af00390bde17b856d0dde1034226833910120d241c982f9134a21544d042f7881a20241a4857312ae0bdc4ad43498ada0b342b9828d0dde10341a483ad09890d262b682cd0ae60a34377844d06b231ec1d6931285ef15b41668573229e2054389905312950b3637782cd05ed04de251813685ef0d5c3b642cd87ae472215cc017133e0bd44c842a9830645e214dc01716ed0a5e30e8f7d17e50a169159333168d09ee484892c84bf0d5c2e980db23bd097612e8a150bfa287212ec5ff117908c6345868d0d0a3dda112c13f1205084629788308413005c4c882ff139d07ae0f58aa30bfe29da0f5c5fd0c0229fa0e0c87d14a90696329885c83470d3c0de91cd04ba198c390828482e30d048b341638682097a09bc6f1078d04a600b81c081db0e3403d406380c608c2025c4b30b1101162308a9e802f04a41a083fd1f3a04a40b18b890096011400b820f01da40d41aa813708fa068a0b1c12906820ff47ce81290682012c1fe8045002e083c076903506aa04dc2558857134104a61fe84ab0252058c486829a82c704a40b1833b07fa12ac47f904a82c7012c0228017041e03b481a8355026e0ff42558129134e0aa45d5413786621f9c8bf8139186614b494c40ff8d520b34068404b826e05c41fe84ab00960ffc26587c3102e058c76380fe82e304dc1fe84ab009612344c9413787fa12ac025812913322e0c104813682c70ff425580170faa247c0258362826f04a4644899881ff26245c48b548097012c445804b002e1324576813680970ff4255847700960ff425582f7025211dc4ef404b809603fc445813785ea05c44d0404b81fe012c19a813702c61294824861d026a169c0c1872703d61f1c9aa416387fa11740b8888b137504de1fe846501fe0d0425681a481ff0ff409b845d08ca12ac1128017009609ec0b182b901fe0844252861d245a10ea108c4ab0252103c108859f17a109ee09482f5175908961fe81370956005c48f81638252251c1548a52826f058c3ea81368437007c3934211825211745cb41378252251c47f8b5e802f04dc00b892326a904de00b8129168a04a400b804b1232261c25582a8802f005c445821a802f005c10d834b095a084200bc21b0096246423284ad026e005c13d83490f5e0bd44d0930f01b2034c22e89bb0c3a03140ad92eb044a00f421e421b80962464255821b123212ac1b9421b87fe192a09bc297026e04a4529888b04350a5e094821b080a4db4154421b826e04a44a3894107d624d209bc297026e1d5c44584af02520aa45a24137895e04dc10d8e671301086e10d813685ef04a473389d8843710141e9846506921ac4257812909921be41b982f70f5e2d7c78387c70d6a17e417e913112ad04de20283d3095e04a410d898713023d2c09b87c28437086c13d84090691103e094845d138110260258335080a0f4c257837307d642fc4c9845d16be26ec3e390490c3a169c17e89a10b52060c925895686e704a447f864a869304a44ee83eb13a909ee09489df07d6275a10dc40508ca0f4a0d1cc89134104a6094821b0ee20112068c33101a2035c14c8e3f234e068a094c04b043604a413d89930faa127450c427b809609ec48c84ab04360d2409484c9093a47cc49b859f14210d2648c84ab025209ec10d84c9067e1b64306834523e6262213dc40501d612ac10d8129009617dc13d8349093a0d8e43f8372869304a402585f7132a0c0c17d894d0812262213dc129080a03ac3ea827a85ef264c8aa899684f711944ca421b88c604a681a804b123212ac10d827b069211dc0258129123212ac1b186f305ee0f2617a89a0869309ec025891908ba12ac23b89ba84f7086c02589190956399a10dc04b025207a40b1821b13ae46f422b421b80962464255812903d2127410d833d0552261210dc60d0bc504a61e4804b080a03ac13d87c50e86322409482f50692086a1e4c40501d60d2413d87c50e8632241e4421b8436268a1a4c405069110264e48408880b03b402541f5867e07d20e2c33f038904a602580ed01d612ac23b804b025203b407584ab1cce1012094c04b081e04a44ed91bd093a2d1a207c12913b61f5452a427b8956119413d44099f9606f441d440588ca27521fec91900950fde2a082ee846308c44ee43dd83061a721eac6570d390ece1899370816f131c05b86e30df90bde26182f686e73d2c50c4363a5e21f12184c2fb16a90bde32c86e30b8e1734308872703d5086e19a84a505ee191c19a821a859b055c44c42b982aa2352152c463161903fe07f82a4852f0a9c2314187890e061a148c6ed0ced065601881948507227c0374209881247620e2c33d1419069e7aa8f3b07a2) (ReplayFast.packedGroup 6 0x117222bcaed089b13d419d84f507fa12740bb844d08ba4aec3c5810b102e3b1c1e9444da6f611dc3758df71fd213920e0c583025e070221fc583087e07060ba81c0887f0cfc1ae878d0e86057c052899486e700241b98bf50c062f32208c4b10821026604c832e8823042c1e943fd81860ff4232812905ea00221fec177123e030c8de846e8283050446c801a87bb042c0bb43c99c9e1774728434597ee18fc5d341eb83d60d1455b43b19c823aba1b9c5ff0c022f3a1b1cf230bb23c921a2c6b103d62a843018a7c86870d0c2cd8a668687298c2d28ab28627007c16a430985aa219a16bc53723090b56448804726f905361ba901702990b06250907a8413082447785d90bb63dca12ed13517a5070e1a0833d08ad04ee0e18599087d042e0ba801702ea3efc08582c1021621940ba813b1f7e0d44697865f25fe0dfc06980d907c609745d4808505aa469420742d58bc2150c65683fb10550b0627f86dc84370e2404541478e062e541bb410b82ea21947df84e508ba1c4409d84c1018616f41ae878b0f1a205c3ba87430d9e057c0ae863b013a040c875814702a613143b484f502160b5424884a5093a0a340f98b7b0582187c23b4137843604da163c4b906950b0e2ef83cf0bc90b06198903d240e17e41634137896a1a8c09b429d86620a7430982c0854b01bc9b193271aed0996377844c84a3128c4fb421b896a27a2106d03325ce0dda104cf7f1eea17747b241618436007209ac6f11805030e061894102ea132a061c251054a132c10689d70de209441e4820d13ae09944ec8251107e04d44dd8c0306160c4c188896d12360bf4061874112ae1b2c4c04135899608344eb84a304ca276412892f90e821d2c9718c59023a02e409a896d058605844c091cd037a0824767416184ca2764351833f02c20942161c25105fa255a09ac3c7026a13cc32e83f707b909961288265054b0bfc4ea4265899609441c983c884a309944ea82510606255a128c2a512da002412889d904ca275417d89a117621e22152c25113b20d34982425184a2132c004826513aa0ccc45382fb13410a6e251855e84cb002426587d104a308344eb422f8c4a4df2112d23b10c6195c34e86990a3213a2106c83f067e0d7481e92070f161e34285874b102e1d0c0af815d005608344ec84b50da246ec9718c590a6a17a42c0805501e6023c458420d867e08941ae878d0e861e2c3a5820d099620fc12883d309660d14561816b134208bc1c988e113a909461ae878d207a17e426588351376238464f89d4844b0cfc10684cb1f8e235c4dd89d504ca276425d91b107910836265820d13b21bbc4ea82ff067e20fc470835d13761e2c3c688350e961d0c1e9821fa32e12cc2ce420d907e0d3413289bb1f8e00241ae92070f161e34112874b102e1d0c4d092e318b246ec0af815d023e048c16b821f011e16040158251041909961a684b509961284350835d240e1e343a1856302be10441a1425d82822b7400d42539e660994795424ba02e240209bc59b026d08e60ba8932844b0a643c582c30f19082618983b10f49068e3428f7a81af035c71f419788023e4a0c0ca4f0b3629520b6c68d08f5031e12e81c080f30c9c00082be802f031c0c080790412005c8de816d037a089448f819680f3031c0c086ab053204a423e84cb060620dc03c849d066206640308e3f09ca040c845419781d606040638209002e065c074833f096616240b6835d0f161d2c8cb816b017204740d1419789560bfc25341818a5a060411c852c818f031c2968197047304a423e4197818e14b40c0c2fb025213d2063c0c70a9608220b6c46b05fe0a92063c12908fa0c0c249845d053241f40bb835119ce4b240e184e502da1274198819920063b7471f85f9018e040c924847682db1a8c829878b0f1a1dd43bc9042826f453c3cf8cb3101600ac3a5817f02d6243c0b640ef8a9a092a05dc68d09f901c62148197201611d2004c00906c62862004c2530011004620a84a30d5212dc37086c30b72127c2c380110f36208c2a28e72801301c45bf800916e608e45c188f5061101c64c987f9053600245b9807115a602ec5c18387026e0dcc5c040bb932600245b9833f053626dc3cb87a3161d01c64c9829b00122dcc64487410eea0cfc0388b83136e218c58785b707f901c68d289928013264c19f829b118e12cc0c08b830b3e1f8c8cb834502d62c3c05c80bb017e2d5408e812109720d3c64480a50e821d1440b872b22ce2dfc45c85a715a648ac5c084a3069615ec1fa8b6101de1fa403880090609169e587834f0536231c107859717024cc409b8145236d167e3fc8992830312cc4c987f91326443c4d54017802e06022c1c01710e901e600b80788a97005c60d40e9802e03a22a3c0171499150600b93088a5b005c58044ff802e488227ec0171c8513d600b899e89cb005c4bf44cd802e2cf2265c017139911ce00b847288eb005c23a4479802e11e2205c017081511ee00b847a8993005c5c344c7802e2e8a262c017137112be00b8a36895b005c51644ab802e285a253c0171491129600b8990893b005c4b54493802e2552246c017155511f600b89ce88ef005c4e8446f802e2ce2235c0171675119600b8b9e88c7005c525445d802e274a22bc017167d103e00b8bb88813005c5db4405802e26b21ffc0171651))))) (q (q (q (ReplayFast.packedGroup 6 0xe4c04d84bf029e0f5423e82f70a32134c06e8375207a138c13b40b18dd603a204dc18b0dde089203bc65111b501d60588769022201dc0249075201e0e8c03a854d00d61f3c29480b70972026c1be823b07e612542c3801d05420efc00d80c922560b8c416822d035d0326150852900920df442e850f188606bc6e682e10459026e03b80b7097214a40249099000241d480783a309b202c43b481110192153403587cf06fa033c089858d0b16479c81b84190036026c04e822b02c2374c43b422b845602ca0b0c0c3249608c445189da8227007420b9180819f16141c8843502c2105c87940b1822201dc000804920ea403c1d1852906fa02c405b909909722792058c049201e0e8c03b80cf0f9e02dc25c8113047a02c2089c111259e01dc05b84b90a52012484c800120ea403c03a8111019e0df406481bd0a9a01ac00d8419093e161c00e837f05460f4c139831106723ab41ab8113035e056c080843b023a211c308828522b21d343f78277934a0bd44cb42739fe20a0474f83150225033e000852900921f3c83a8075201e01dc13c80cf04e609dc84c84b9056a054c1b183e702550d8e83a80cf02a612e41f38432856b000429480490f9e41d403a900f019201dc0de827904ee42640ba806b06c509de03b80b684e70004294804920ea033c064900f00ee1f3c03a81bd04f209dc13982b502a641d403580b7213205d41b1c37f07da0f9c98e8148850b250c49b894511fa235a13cc3a30477030c094cf1b081e0d8a088c5ef0002012483a8111081214a40678153000214a402490750a9a403c0888077074601ac3e7816f0f5632c420b8415085a106400e83f1029248d442882e7119208ec34d82311ba60a144b7411180ee128405b40778002012483a900f074614a4067807500ee35541be8111089a46343d54111825201ac024852906fa000483a854d019e403c1d1807500ee35540888769018a423420b842f003a0fc40a9923504762322088d07504f2214422681530222036a226c16f0f5612840bb41298a5201241be800120ea033c80783a300ea01dc6aa87cf1d3e47bc0949099097213642268279267e0464428843a889b09d43b4912b070a40ac1f886e90de909d613a82e10ed110466c08d830bb6361a03dce8d08963d6203bc049212a01ec03b8001009241d429480cf0bde054c99a8095086501ee024907500ea14a4067900f07461f3c086807700f612e41fe83ed081f3c6c2ed85dd1e59043670d8d8301ca3c5a03dcc5f23de289a03bc0c9009241d403a8529019e403c1d1838d03a21f3c03b8d811b061a341be842308f61edc3ef85650bb617746c38d850b0a08f42d740778192012483a8075201e0e8c1c681d10f9e01ec78b8e19009e052c72691170e36400403b816c80f70324024907500ea14a4807838d03a21f3c0728e1b02961a34700802506fa108c23d87b30f721edc397871f0fbe01ec2b280070bba04344628e1c881310bc3d54405a06e24121ffc1fb227a0bba1fcc543076e03721b3c0dd0afa150a1aac3f901b90cf6251818a8617017c1ec82c1071506c60d892fe820b0ea4082406380c60f4a0b1c36701b903ee2c98cb681bb03ec23b8163067a03741ae878d0e86113206ec163237a101418580dd07fe0d541a9853b05fe262a1ffc3ff080b0374376841082c7058c20284091409087e1ae878b0d4205fc17f878d0e861d2c10f4163894a03ec0b180dd02ea28d20b1c40f02c628bc49d84930f8228ca249c8bb01b9103e20280fb01ba103c574849311762b9a249c49315c5103e06e849d06ae126c2078405094a28bc89a8a32894b04bc207449d81f611da207c0fb136a037445d8405081e1e3499e893a881f103c4d94493919627ca207c80d229e030a0b1cd3b088232ba07dd1a50186058c1a080dd234a21544d980fb06060c2a0b1c34102c61b744a8401fa6fa0e1c00f416382c60d0442a83410dba26ca0b1c0dd01f6058c1a084050dba24ea202c17501b9058e25a83ff06aa058c3d7840882c749e40b143ff85f60c2a06ec4050dba0cec1a0833d067e0d5420783ff01ba12b223ec6990ce21a72204c12f12f10c2e4d8830b025e28c2185c175081103467d980d081f70d04378867b0d6203ec1858a4706821b740ae89a908f903ee1a080fb0e8d11f64d9898b0fa226c223bc40f02ea28d409789b488df12149cb446b896e1d42232c0a50ec511761e883cf1cad115e7668596889b32244d98855018510463e8839306aa10447f482f51615104622687d108220022226c1750fa210444c585ad142510461c982f506ab13241aa817514410d5619f86dd13350ae61bc8edf06ed07f61fe9135016d07a689a84c6831704a405b415581d202da06ec0dd240102de00b80b709ea11340bb818b02aa0bd4252415585f2124c198846b09ca055423b8199254a1824120415582aa0d54198820f243e1aa430f8fb3246207f40f482f9092507a6107833103320a1c4e486bd2549062e0f4847709ea0cec15c82f90d8e124a05bc177016e247c1fe818b08ba104423240b782ee02dc22e841108ae0ff2232c7af09c9115e3d7891f09c902de0bb88bf0cb2480405b84e522f202e42db904e889b113422b84e4889b05dc226846508ee062c235c45d08221ebc1fe4465893a1194272880507f9119624e83fd089a05dc06e92010e6e) (ReplayFast.packedGroup 6 0xccc86a91e108b21fd41ff858f224100b60038eaf000a0744345846c800f1a34002c27f000e39ac0168205000a0b2c16791751d350016035827f1ad600b475781e504f208140038e6b00a2001407687150f2636e474d917517fe34ec03e840d040e02dc32c85470db901f60038e6b005a3abc38a87931b723a6c13f8d6b04f21c6c800820517fe45d40b6842303ca434c3ef835700d601bc1fc85dd07623ac41f885cb0a42289c0c18d5512b1001613f8d6b005a3abc0f28279000e39ac0288005004600a46e78eab01e20e8c03780f502da108c5138eb10bba0d5c3eb87df00fa434c09391fd01ca2b0a07ac05104f203c422481e50f621ee403e871f024e47f40728fa481e3073c1c7406b84fe35ac0168eaf03ca09e40038e6b00a23adc81682d3071e1ec43dc807d0e3e04b400280ec805b09fc6b580071cd601440168eb7205a0b4c07a838f074a0ea43d887b91d5601bc3c9807d0e3e00a460088ad025a484474d8e3901e2039c072806b1b9e382c01f84a881eb09fc6b58007005a037475580f503f6451a07ad163101e43ac80c402d84fe35ac01681d103b23a6c07a80dd1d564e1c89f40f584fe35ac01681d1074a3aac229846c805b001c735802d01ea09fc6b58051074a0ea4755802908a603b475a871b0a321a448008467091903d613f8606805b09fc6b5802d1c72103c13f85a10ae20ea413f8d6b000e39ac02883a51d5600a422980ed1d6a1c6c800836308ce108c21d402d84fe4a14003c27f1ad60c3c75580dd07763abc1d4806f000e0f346e7400781ea074413f8d6b061e3aac06e83bb1d5e0ea4037806900520fbc22e83630f661ec47ef872f0fca3fac1b48eb509ba136c2868eb1000e03942008e0b02de428c1f8824d0b863aca003c53f00d209fc6b5802901ba0c1c6519211000e013c0298e0b1d3609d4016922323ee38e416d827122f60cbc15386c1047e0cda1f7c27f1ad60c3c75583ef01b903d613f8d6b061e3aac06e80f507df1c6c800845d06c503d613f8d6b061e3aac06e806907763abc1d4806f079a373c8fe80e51c1605bc1f8802d21463acc71c824d084e0d8c3d987b11fbe1f9407a84dd09b610042e1430f87763abc13f8d6b0a3610d41f7829500de08cc1f180691b9e382c8148443061e406438d8423088b400423a443587763abc0e8914687df0eec1d28eae877709fc2a783bb1d560fe41f7843520ba1f7c869827f1ad6437c02783e31c1510d613f881287df153c13f83f90a5e10d21ddc27f1ad609e42a783bb188638e41d1806f088a3a6c8b68dff07de434c28187df1d620d5c22f83b0888b09fc6b5827907760e8c03785250a9e08140f2910d1d6e14c4222927b06ae140c1d88eb108bf43a475c444584fe35ac0f28279074601bc3ee87df2002434c0b691fd0846039c1be80431b9d0eee13f8d6b04f2153c08e8ca51d6a141410281e507de3a6c8ba8bff05ce04fc09c8eb70d3627b429885e9154e221c65784b324f6111455c87d9069a22a40b583bb0ea50fbe13f8d6b04f214cc22f927a84ff09fc1d383ee88bb109c22e43ef9d5609fc1d68eaf02a202ec71c41138cf6044a13fc30719460fbc03783e11d6611cc1f18e0b06163aac1708eaf1c5a14fc221827f0aea15e433d81d103e23a6c11e87652002058c23a427f87de01bc6518473060e0c2c75582e11d5e145c758827f006e0f446e7427f99460c1c1f7806f08e60c2c75582e11d5e146475a842507b238b416083e31c160f84759805f011609842b78e9b04fe09543458b2e861700f4185447387de4e82185c379008213ac18543ef819209dc7558c3f1d5d044e3f58017050a110c5b283ad075235ac089868b1d6a4354404879d02322232103cd6b1d5e08140f2848c8227081c22083a51d560ea429f806d194611cc02780531c163a6c1f783e9221a0b9c8958fd50ae24b4c3398fe90226135400b447388e644342e281d109c23ad2239c06d1d3607ec0ec84e108db38dc75a44678bd61a441c783630886108c86a88090c5d117e3ef90d31bfe11760a58e38887717ac21d4453884a3fac226cfd106c510ee0c58634886b0f84759440f84f2037475787871d55102e320834488133dec7b585db1f0d0fb62058a3d095e28e42048a3f106e0fb44fa83390935102e49e8c890e9220548a78a3880e728e449e819713ce102451f8a39127a01cc4408561095d10261a083ec81a30d3c068440786aa09bc2f343fba13222ca14fc5eb053d0fb636e893c87ab05640ab847087430cd42cc90e4873b00f415c42638942098a1cdc0c91e890e5e57684cc871b0e342ae4395871a11ca1c7c38d08f10dae1c6840a86d30e341b54363871a11ea1abc38d0ac903761cb80dc86a3156406e42e1872a0372039c07301b90b5e1fd80dc856b11b406e42a3880e037214dc36901b90a561ce80dc850b119c06e428188be037213cc3a101b909de1cd80dc84e7156c06e426f8aaa03720a0c3510281092e75e824a80231bb4008416d874205b212fc00d04bd041629f8104847b015c16b422d88a617c203cc31900f108ae14d818a844b1f440c541af854e0a520b0c349242d044e1a4826e82230d2491940df9cb611746df40c9871e037204dc0c90c360f7406f83390136033e36e80c281930f743778c9e813717e41ee80df063e1aac32b886307ce0b0437787970672)) (q (ReplayFast.packedGroup 6 0x49c0a1815103ca09c2154cf5705c23cfa138c4bd09b20ddc251825d8b6a097442d82d71cbe3d0c05d8f5a84bb3de413b8f6883cb12f409f845b0cbe08ba0a1c1e507f103161ee84bd027e116c32f83890072135400c87f506ee0efc00d814302a208bc10d403987ba03141c480190072006c0ac83bf058100e61ee84a1027e105408b803902a5095e1ec87f520ea2f12128c1eb06a20dca11cc57d005a08e207ac0f504f203747a34239845e0fdc2ba41c18382216a117c57d005a3f22111d10707f1087e10f8d1104f2306210fc29504ee30720c3c1870fe907f614c8019080604fc9018e3f21ae3b8c94c82ef063e199400e8127077a1fd20fdc9c1137e072e1a681368387128411792f31a6d06460b18952830306044858998830302dc0ba8947245625cc198889b1505055605b896f02aa0f4c0e5818112ce06444b986ed12e23f1c4b092b1038506064b7815507a607ec234818083f725bc0aa83d3016e07ec4b9897107ae08e20fdc8970385072e0aa83d312de06444b988f503870bec4b14191816e05d449984b505fe0bec4b0896301861ebc4af8303044625220c0c2ff12c105564b7815512e20604499833f08c2087a0aac25712c225bc05b833302aa258c4538bc112e506060ba80b682ab0bec4b7414182c63d4209cc5090321036606c80c905c23c5a06ccf0d04ee3c3a069c32107f102c61fe80b7261e036406980b10a96055409c818122f205043498ba9038601b40cb41c387c60fe20c0c0b10302247c0e1930f01b2042c09c81cb0716022492f8152830302dc058854b09d613cc2a682a880ff0df41fc40518afa4014016c051005a147428d85190ae206041f183e100fe07c40dacf1501ba362a03fc1d11a023c5477781fb1e6a14dc11e807f036a11041688e2e83f71d8480480070fee3cda0c0c051005a147428d85190ae207440fc81ef0302364c7a88ef71d8a009c75287550f2630047a983e307c2110403f8f4e8303146428e851b07c60f8406e8d5b006a35f203fc537047a44247034051805a09c479081f90a3600b42b881d8805b0cdc26b802c809b404c9b3402d84a20cdc28c851705b209c428e851b0ae215bc28081d100de0134016805103fa0b6c752875b21a620a479e807f1b2d014616c81f910523c62016c5010ade15c428c85170a3614741388251066e013416c802d00a207e4438885b1e3901462b885190a3609c416d821d0a3a01bc28081d103fa418c3ad90d3005a15bc28b8251066e013416c885b058a332c0f781811b1a052c02883068303030c03781d100fe244c2cd8d96805b087428085710a32145c28d851d04e2094419b806f09d622449ce81fb26ce130c1f986d7101e38b40168ef11e82363429c82d109bd00b64078e2d02f603740c086851b2e366c6bb802d1ac507ee2b8887a8303130c1f98e2d0dae3672026c1fb043a0b640e8833d009a0c3c075810b03020ad409783ec830309749ca812f03010c3e142828104b9013603784c311224e7421e814b02a207f4831880f204e21ec3aa804d25ee0fcc3c986d7061e21bc475433d85b20cf444884a1087a03ac21b8285022e218445b433d867a058c15a8f3f116e144c1b9433d979a46f4596819b05f62e420fdc2d903f60cf405980a51be237cc6f5842503990cf603781d1016602946f8859b067907ee2618891273a10f40a8880f10f607ec1f985d305150cde2b7801684a30944138851d0a36145c28c856f0df61bd435884d703a201bc79e89131eb9094619b84d70ade1bd428d83370a3a09c403785190ade0744358825101660cf47c883d10d163cfa19ecdf3122637aa19bc56f0df50cbe0598c6285b70b6c79f430f9dfa39f477f867f05a6369a183c02720363a9201acdab1b5a364c6b9823d006a1ed2028c05300a239f216dc0dd1b350b663768e0284e309c42b8827585ae030a138c57106a908ae315822a84b72ffc13589148437135c1fc417194b205c452a42158de22fca108c1590035081e2f783a5040106fe92781be8133026424f41fd80de4ddc01a8d8c80d701ac46741e583ca40640ec41e589420f720ecc1d91e860a546c941d9819203746cf418b9d0609dc7404127890a04fc241818b08b6197c2508147067a0a64269812707f21e740ec83671d9e400c14541d98316128409f84d3028e049c01441cf995a40ea093c18b09a6135419e84a1027e1214241845b0cbe051c14c815115fe0c4418a8331269a02cc77182c50f3a3aec84b848b0912049c042875f1caa3c5405d8f2a824f017c00d821b18d646d40e883f10252049a0c1c65f112502c600b80b10cb2026c05b80eb03fa0e5c829804b0f16118c3ba9201241e45e405c825a816302c405b416f82061e220b6c07507f1049e7958e551e6a084478a40eda10a03b2089cd4d04f237ba07acda305c2364a078cdeb05c237ba056c4b91ffe2e1203ec215041e02b2035c345081618f45d5402d884a0b6429c85e90e461ff48478605115100a60148295019235fa014cd8101ba3c32003c27f1ad6001433d800704f20a5406e8eaf00de3aac29f90ba800f001c13f8d6b00a63a6c2a680511cd6001433d868b0d0a3ad43ae8eb6800f00145b2802d000e3abc29e8005022619ec13f8d6b060e328c1d283a91d5600a427080ed1d6a1c6c28c85eb200200741ca84230f3a10ec31a88090946) (q (ReplayFast.packedGroup 6 0x3ee05280f080ff03ec7d3807e81f70684016820081970b1c15483070296046444690ea803f0b1c00f8151022e0dfc00c839d04460fe418483890027004c0ad401f86fe10541c982d9065a0b1c1438029007200641ce839704c6403c10f8043206e1eac48483e7003e032c37a8caf11ca04f2063c79900ea07ba014c0fb07760f5c01480c306fe405c1aa839d21520fe43f889bc805304bc1bf83a107120eec1eb80fb202e00a40a783f9070e061a014d01702ea0fb401480fb02a60e7410280c705b60ad452b40c78b62031c9188b1705890e861dd83d701f605441bf901707410f5e143841506fe3df21ddc0fb058e147c1dd8287082a0cb41c486b90b623d7c2d590f3066204640b3832526dd0eee4608c1504760982014c175234a03ec4a1802905f624e2014c37f005103ee0ba82c70696026c1dd80fb07ae469452c43d7867e1b741dd40fb81f60eee163834b02ea164c1dd402b805622921ddc09b076a25144ef933d01621e2c96f89a4876b1adc40a871325764cf44a3439b929a278453f845715010aa620a8392840b0aa413b839a8407080c03a82048763389413c8d5687430fe41cec53f030d0e6665b8bd2828702cc0498fa0802f050c00b41c38386005a12dc25b002d085610a8016872f0e7400b439587f6005a185c30b002d098e13180168727440400b40ad815a005a00fc01f002d0e3e237801686270c4c00b42d585aa005a15cc2b9002d0c26184801685830b0400b416982d2005a09ac135002d0dce8c9801686d7159c00b40118022005a132c265002d0bde17b801686970d2c00b42cd859a005a1b3ca09002d0d3624d8016868b22ec00b433d9096005a19bc6e1002d0a461488016865b1f4c00b4321912a005a18ac7fb002d0c3e1c98016860f224400b42db9012005a16cd37d002d02f605e801685a3426400b42c7896e005a157c4b9002d0a1e250801684ff1bb400b417582ea005a13ac6f1002d09ce377801684c3136400b425d89ae005a12bc4d5002d094626980168497134400b4247899e005a11dc4a3002d07ae0f58016847309e41708d7e843728043e08a588427103400b420d87c2271a0fec8d1125507be143820283d7135c07a41e9a0e249ea0e7c57b002d06c64428bbb183d064e2ed8f34830f15f40168574830715e40bbc1930a321a6205ac5bb0c42084c16f8593016a3b72074d0270016417a05bc36b0e3247f200bc017016d02c61bf80c4802f005c0bb80b107fa498c0f4401781d2060c3758016830705dc05885410db9051e290877e82631abc195832d063215dc39a40d386fe00e609f83dd00720e640148f3109a6031400c823901a6060c0988187051a051c07a81ed010a095c177418784963cac1708f1482633cc405985b1051604c20c1c4d31e6212f438e813b02870cd48c38fe10b3217ac46d413b803202cc145838907b20ed43fa8f291f22378c1708dde81a704fc1ee80290032134c798839901a604ec0a1828f239a06f45e2818d030d050e01483dd027602cc26980391e62034c1a780c500320e241ec8ff7076a1fd418a88c31bfa461a09dc0d307ba00a4062801909a63cc409f8399097a034419a88431fc2116c332859881a704fc01480c504723cc401c80d3016616c406a813b051e37a47998f911e5609cc1a1413b91ee051c07a40d387ba00a406280191e6200e4068819b0b6a034c128827905c236b47a881510739034e01483dd00723cc4062813f04720f642da801909a634a47bc87f503d61a0c17e843e818b00a4798813f073200e42f0865f25ae051c34c85190af207c4048c1ef036900a609f80911af204ec1ee84bd027e031432f845b0932125c1d9848f01222ea40c182c700ee17840058399007200a40698d6d0f4e442c0e740d38d360fe402e80d2827704fc062865f07660244005800d021e07f2069c69b01a64c8427b4029827e02440628ba90bc204ec1fc802903de0a3a09dc13f07ba03141638091175216c432f846b007202140a8803b03620a3c1068695024e01bc14187f101be0ab4567412786aa09d2062c091027e0e6401c80c5010a00f401d8037024e04ec0a186f5041a0cd487283a1118214aa106c28f01b1050e09f866b120632bc5ff41278122031401e83dd02a200e425e813f09b2128c093823904b90316048813f0276031209ecd55047504ee09f8238818b2ea41fc409187120f74062846f007204fc04882990276178432f9209076607f4106815104361a5430a413ba5620f74237813f04721bd409d833302a207f209dc29907ba11bc01c813f0436113c1d9820c81230f74062846f0072050c378809101160ddc1b3409784f209dc6c04091827e0f74062846f02861bc411c84850072125c24a84bd0256107400d841b02a604f4048809706ee098419a827f048e04ec21c427f866a31ac0f982ef049219b42cc426181b60a2c06c413d87ba11bc37686f1092a00e425e813f07e6113c8e682ef076604f4951873110ed050e06284850072125c24a84bd025604fc0a185e10cbe054c63582610d36201c06c4143827e08e40a1427184fe3c9c48b8e52828700e42da80c506ee050c22782311005050e1fc80390b6a04fc0a1866b12060b5c1188ee300de0aa4157843e82870f7437a846e818b0e240a180c503cb05640ab801a82870f7425e813f08b6197c01c84d906ee) (ReplayFast.packedGroup 6 0x35c41ec8081101e20940eb843301ee357a06fc5e90d0e09dc6cb8c230a9e00bc8078d7101be108c1438bbf03ae06546af80f1855e0f6421940dfa01e35c43438ebd0e06353c6af8429032a0d4405280c2817f0b0480c40a3855e098204fc2391e1e03746c1408f83f6030a046c0a3013e023c35c808d048e095c12e821f07f2405c21690f281470974014409f811e1ae402f86e70715023e046825d011e13ac29083f900be00841c5408f811a091c12e808f07f2403c80b8f711fba1df418492770016203c1c58fff0dce16cc1f9812704ea1aec05c82a502ea4ce412090a912b213ec558408f824e023c01690d0811f23ec046825d2152017c12381750042053c0a8880f071603ac177843d0dce1ac416d88fd05021b74078408d848e097429f8517030e09d42d583590b0e00a4503405780ae416a016c02d0042022e01e805f1dad021612e869e810309444fc405b82c6267202cc57d02ee4502010c08500be00b41bf808b006e008401c917525da05440a78175088602340408e9d1cda37440be805901e60b3c09687390e7a1c043b3808f1c1a016c1f8824d1d7e14dc0dd408182ea05440a7802d05520dfc01c92ed22ea017c0458037010a0234010808113c6037c15a8429017e25645468107013e0b3c0528dc6813f05ec73d8ddb0246027c05186ff0eaa3fd205fc1e103a63bcc77a853f2225020615492ed22ea017c0458037011a026c05f81e103a63bcc29f8081024e3bc205fc2ad00be022c01b802125da02fc0848a7712a60b1411285f901f5042602f808b004202fc214917500be022c084811712b624c4450895c822f45d4084803701f5042613a938c81f723f407d903d157503ee8ba8be713de12d407d82cf014a376a07dc9ef11fa06fa05fc67b055a29cc6d38a91044a4d62046ce351c76391c6de81d3059e02944a7408580be00b41bf808b006e00e48ba92ed029e0544170808d010a0974731837f02a2053c01692ed007245d402f808b006e023404282a9005a00e412e80be81bf037c18182f91725037e54282fb154102fe213917525da1acc0368191032e2a7a042c2e1019200e4154802900de021472c408d86fe032402f802d011600dc01c917525da0544154814f0a7e0204014806f01be02160648427010a37741e88efa810b074c0c88a85014a0b3c6e4408184ba060c2be4077816611940048de51bc217646f3402d8112023405f825d005a1a7400c8116805b053c16380bf00ee026c33d808d04a202240428151057200e404081d102ea00b40fc81f703e215ac1a4801d077a059c179849f003608641f183e1022e083432d859106b602cc11f821d0cce0a9c248800701830c143bd9009075e3fd472540bf81120e74044808d017e094412e808502a20ae4040814f058e04241c380c1003502fe07d808d04ba0544044808505720aa42da80bf0b26047c0e0880302820e6208fc1510112021415c82a901f616d4046803904620e7c08bc2510102021408483d904221fd205fc1510112021415c82a901f616d40468251011202140a882b901020b1c1f08109003605641e083d9070e006405f849f0836067400e410984a2053c0a882c707b220e207dc08d04ba05440448085057200e4040814f02ea425c00d8109073a047c07d868d1e8d03ee0ac807904a2097408b83d101f602543fa82e10345047e15c82a904ba0e7400d815900f20a9c12881d1017e0efc0cc8331211a18e412192a5057e41a40f6831b07c2495c3fa93730216047c0b18e8b1ea6388c77b805520b5047e09789bc822f3dcc1708f4c82171b744a141098102021484b801b02b2054403c808d04a2022415c82a9058e0e741df849f083602fc0cc82c50a3e18bc1c38598817f094405f40fb8d1a37ea060c017017f02cc06a813a811b0544044808505720aa404680fb02a2022404282b9024e054415480890072053c05f8e890212268c1678ef1073a0302084c2b505f6267207dc0fb01860544044808505720aa404640fb82a2022404282b90552049c08480bf01f5007e1638287082a0cb40a887ff003e34dc0dc4109811200a41aa859b008202fc79e40fb81360b1c1a5808d0112010401c8081010a00a44d282f5132e425c09380c31e7a0bd44cb89df06aa20a40cc8331211a4a941248243130a41a40f68e21049e3bc2078c9bd069626fa05fc08d0112010401c81d10886058c4ce80bf03f207cc03780f1043a0ebc3ac82fb088903c60598967015603c205fc08d0112058c0208029017e02cc4b38283015639d407840bf811200e44ce8029017e091407d9260817f066405f40fb8052050c05fc2f513190236044804103a200a416b808d03f207dc215806f1e1a058c05f821d0d1209141d79261012602540a187590486400419a844308ea19ec342868b0b6a3da47b382570fe902fe04482d7011a07e4197408d8112010416b808d017e03ec0f68f0c81f7022416b81d108863bc42998151029e395c8608e88817f0224170408d8052022402082d701f60fc40d38f3b1c4a2c7493080b30536058c046810b07da02fc77c80c183da036205fc0c1017e3cec10e81d1088605f4084806f075e1d543c986ff036606dc08f85391d1a11647ac410982fa3cec0428199023639640a78e8d1d4e0b3c08440fb81120104163811701120b5c93080fa822f0b5c1df83f320d2)))) (q (q (ReplayFast.packedGroup 6 0x27ac55a84571565014e0618009008a19ec0ee835719121f5c3a187930f1a414c62a40319dce03940738e170bf63762004c045000a153c01880090a9e0e8c6c084110bba362c6c28275028d00c600280450cf6153c061804b07f20abc1c0834b00a601746ae80310f32012476085290bde38c41988395205646540e140318a9e001c8b6803106ae2acc64487d90e92402440a8c0d235a1cca02ecd750a66153c62180471b1214141c687d90fba40248008363084617bc1be800722da14845598d850b4a180c09c4053809600142a783f922ea01d41658175000e245c0f08a9d13d5012e1098045800a153c04b8279000a304404f8c1301f6021201dc53300a603b493d400984260fe2002c00901120012004c04b07ea00cc01680eb0012007c14290d1101e053c24882ef027900261fa80d8800b05d4025808b000a021c093400580960fd401984e7000a00cc02583f507020abc04183d5005a05440368009007610f402e804522ea02d403b867305b6064a03bc34b0d3e09cc0cb88fd02290176061812f13d5011601d804b07ea00cc03680451e521a6c0cb8958808b0abc016806d008a2ffc61b84ef0a4604a42e9866f0696065c498833f02290116000802d029e05440c691951ff206b409484ef09da0f9c12982570dae127c2ea874f084100ee016814f00da43ec29382b70576017473280b50c7617ac0b0831d06720594112868f0076432c08f8197022900ee016814f00960fd40198679007613a40a140098066012c1fa8381005a053c05d804500ee00242f581ab0cf219d401d82db028646841294009800e054403682c526560b240cb800880ef011405d8007055e053c02583f500660544165818d00ee498483480b3077e024c1f9821d11ce090c03e932b04e21a2c060407d8a3e0a7a03bc151029e01140c68e3f059602ec31d80070066012c1fa8381055e00b4737864304e201dc187868f06960c8408f829304a501de02583f502a245c416d85b51ebe0e4c1908245220a01dc1a181ae808b02ec31d80070066012c1fa83d5005a03ac0a7815122ea2ffc17182cb05ba01f473780d508e245dc080838f0c8609c434790ed0f2a048c094804480fb001c0bd804b006605449308b1d016601f466d825f02f21ca41cd811f055a4cac8d083c88177001c01983810106053c0a88f29016a45d45ff82cb07660d3c176864906460a8400d827d01aa02cc10e82430b3203048d0932a816b053c03682ef0922253c0cb8a8a809700cc0a880bb0096084c05a40bb874e02d60198151005a02d4857804a816b00b407590d1029e09743b94033805a38b2002c1d107f20f54041808702a2012c0198e4b1c9e1a340ed81e1000a39142a68c370a460f2c728403383a20fe40418151009600b404383d501763c3c0198427030619ec794868b060215247938f2b0bd645c436d81ab030e017487d85270576432c05a8e64830f109c0198007190214541738369105e3a0a0c1c36307960f343d98f231bc63f7c0d483690a2a001a05dc1d102a21a3405d81db03c233747728eab22ea2ffc2a68c3700ba148c21e8f131e2210a415885dd00122f3411283290399012e7868f170176393201dc1910c7600b4075817500da1a7c01d83f503063204293804b0a9208a2025c02d01d605d406182cd05f228940258b1e8307030c4f584b3187a29bc19e811e80771a7c0c8863b005a03ac0ba815100762a2c4f582f5024a00240c58e331d06188c04380bb023e0e5473f403b990200ec34f90fb0c4a05d40e88183030e053c0a89175190200ec2f780d90322152415781cf090e08ec0c9869f1fce08a429382cd09d2324c4e241938cea3a8490c85f3266e06b20c8c69d1e5212445d34187a2ea1b920c1c02d065a45d41fc85ef1901050e79081931e5505060348175029104f64d182a3174d04ee109880e826f08ec38e412d88661c0a091c9ed025e256208fc9eb10222ad208ac95b126204dc4ae406b97fe45d408a90e32321018e035806280270abc1bb801306f101ae0cb806a80a308bc0289212822f2f5c89a8bd08213270423089dc820f0abc24f40e38682166c52c40df87ca038c0728d52815b0cfc492404f8606384a01bd2f70716409c275823307f241a401b80ac8083241434f403d86060be44d1402f91d6038c0738d58803f00f402088fb06f20854275801f05e100761de801c802b0a2c04f4003802a000c12e8da88007037400140158006032406e8d968007037c0018d211a06146c00a4003820e037c017810907b20f8c08b80fb023e0e1c160804f1d7a1c0c80c8081009a37e47308e2b1ede000c12580e1085219f434b89bc823f00bc07d900f07c60f84407882501d2075c078811e809f00bc07d900f07c60f641608ebd0e0640646fc8e611da638ac7b78e9101e605ec02782b3115d045e084825d1e9904260838109052a3cf2084c10701be00bc08481230582406408b4109820e037c084812381d2045a08fced31c563db47818f6f1cc208f47d68c0c82130ef41f383e9090e041c06f8387005e042408bc2951ea9042628d905f20321e1c278831305aa0fac2f5850f0afd041e06f802f1b22368428d837506f21e1c143800b204e0fac89240df805e09e46c88c2304ee365c06f8da501f7241415783d9206d037e13b8d971846153c01780df00060f7c2208d65201e) (ReplayFast.packedGroup 6 0x12cc17d8ac322b2269c05c811d07e61ea46e683b9077e0ef41c187830036104c1b089c08057205c3a580c30d4605fc015409980c60164061835d0f1e1c3c3c588170e8e24d44a385bd24ea0b0c075837f04dd018e04c827f0cf6030c41b815500c6164c16d834d06720d743c7870f0426101a04cc099128a027404f80eb25620bec4d2409f867e19ec061883702aa1aac17d89a505320d4c068835d0f161e343a5874322b2057408e810305d20bb40a987891ba9027604c82ff132d026633d80c3106e05543558091229e2054389830305f6414c04c809d05fe26240cd894c813b030c8a788150e26414c17f89748133025c068881f1295025e4a7872512ed024604e809701221d1a04bc33f013a1d1a049c2ff02ea24da048c0b3013a030c19c8091069a228c0ba8944812305d402c408f926e262493c894c811749e44a94089861e06044ef4087855e0c9c435402ba37e00aa03ac08b00e902160638e9e81070e9c1034081874603ea03ec45301b901de11d814c80e709d4957407184760f1a033c27f0e19018e11d8c4a80bf0a1c80a405b84760a5a02cc33f0682251a02bc749191101461d4839c802f056404c4015855e0d2a008c2af04761aa413f83370022026c1a284f900a200b414880152026005a029c13101a1012e02580df07ca039c6ad404b81be36da020d0190081011e02385210b560b441be8167085e43ca01ac0071e2d008e1398cc326ce000a010ca25061e294a002c02d00060224011805300ee03ac225800307560e3c1d383ad02a200841c981750d3e0abc1a5804b000a3d0c01a89eb023e04943348a8a806b17742ed8f4d23423d3a002c003075a0e9c0298023075605441c7839302ea012c010869d0a92021c03b850709fa00d4724927d17fe373406d825b0009012e7a38e63084e01cc09789528047014c03b80eb0892111c00183ab071e0e9c1d681d102a20e4c0ba804b039e3fa411d80231eb634ac7a38e63084e01cc1e1808f0ed64c4408b402383a2015c27e81db000a008c77b405783a2076c00280231c91014e03b80eb0896000c029868d0cf60eb47bd854900963fa434591711ef1014e075846100060eac1d383ad0d1a3d6c7a381cf064208ec0448633154500d629982cf03d24332011c0ef04b500860ba8122800700d402b8023000601dc0108f2b1e8e019c0a88edb1cc603cc156917b0e161d6c0294021806a015c011800300da0f84010813b21a20bbc34e921300c60b847a940578046000c03b803500be00840a8838f072603ac8688fff0d3a0a04142844b08122f3201ac023000600847164023800600b48574003800600360ec800d00463d6c14a8da2804709e413b8d9e801b03a419690188007003403b8003004e03d400c8081004603ec807880f01e20f1401a82791ae636b407b8d60806b3de476d80f71cc5009e61582791a51008e04088248007003407a8077004e112c07582c721d617bc80b8ebd00062414013844b01ea1a0c3818022804f36bc13c8f7a8047008c13c8dad1ae63584305807080473de476d8dfb1cc60884038400d8046002c1ec9029058e0e7429f83e3001a006403b80c504a2009c01a8ba91a16388c16087f51ea6015c0a9933505a6043c6f68185002e11f202bc00d01c24cd46f64035803230ac05f8d92804f008c0059029073a0944062800d00ee0d9406e803518561a4413d93351b5e0b4c6a980a500b5008e82f802301ba009c163844307c6356c1ce853f003201dc01a85190d2215e4875848f1126074402b80911af9015e6d7867b00ae14e415390c10256358201ac0dd004e0e7400c8c2b07b209443fa8698804f0f8c6ad839d00ee203c6be83e101d6112c6d786070d22074401a81051b15008e03b8d9307c6388c1f08f4f004e203c81380eb1dee4bdc225817d04aa37b47a9802301c2181c1af81d1059e0484066402787b20abc685801905820e2412882f30036009c05980d5051606d2013c0191a161fd46c9839d043a054c7a9867b003201dc09580590d320a9c15e82d303a20c14762877b004e063a03bc0771d1e084c03e8e9300ee3a3c64d8c9d05c209e4745830b1acd01f601980771d1e084c6b38c9b193a0374745901901d20a1c946407780fa3a2c03b8e9300fa3a2c04183a71ace0c840e785ef047639dc0f180851d2e289c2908dcb0efe039c74c85db016d0216041807d1d160e9c7498d6707ea177406183cf01ca372c2fd8e068107020c13b8e92810701f403b8e8a80fb0f2c74b83cd1b9602cc11b8e8680ef0fd41578261050e0e9413b80c91d264064745404d8a7e013202ed0610a4a127c81b837a80a70ab4133888f03a208741474045915607446b480450e7e1e62025c1d1051a0012017c8eb005e36d40728d50808b06c4288888303aa333201dc521072100c61a38f1e80130abc0b440078cf6153c00280450012012c1fc805300ea001c8b68509004e017401d803080bb47f438b90d320121f7c02e40758f32012476085290bde38c419882d102320c546758419232a05040a9405d8a12009c93d87330a66087405580b31bb1014e02980050a9e012c1fc800922ea0abc03a82cb02ea0c3c1a5800703c6009c02e85dd08020ed44ad405d8cf6369c48b8f1d18863932029c0050a9e012c1fc8009008a030c029803122ea0abc03a8175061e0d2c003817b03c6)) (q (ReplayFast.packedGroup 6 0x840008257029e052c007837f00d20edc139801500362c7405985fb212602bc04a8149003a041c014842d0d360b9416f82270406001c04c401d86321ab43578079070201041a4803b0baa14940fe86890056280c02288730735006e12b814f001e0dfc07583b7023a09cc00d814102ae03f400e837d26d61afa00dc257029e003c03482730266006c06a89110079007600a80810049003e1bf8069076e04741398015001e168c1b7804300920dc4014838101d60d24011801c805308b421085ed03fd00761a48029003a041a011c325063e0c5c04880630512008c8fc880100c20bac31d8059155227c2014c01517c200961ed804d007a01540718df080470a3c494828a8003008402681890016008c1db8ba902a6000c13982570042110c01282030706000401a81bd04d209ac83a83670052310c3d04035876e072404291ef00fd00ae134826b008100061c183b70406074400a828b000207244729075059600ac01a831906561ef4626852100ce092201ac029020e025c07c829d084100ae03783e71886011c46f93771b4e3d5c7ae85d71ec500a60ad83bf00b500061c183b7000214a40b6808302b605641df804e804b0edc5d4815304e6095c1c18035051a0a3c22183b7002a01d462180470d36085c31d8025163a2c9c849807306da16fc029811a804b01bc10780d50492043c0ad8319012e2aa41f388df03be01644f84023804201b404e400d85de002647e803c800b3a2479d8e571de2112c22a8f410d1e3cfa001c00b001a000c0048023000a0eda011c021001600340048003009a3d0c0c480050f22367c348807d1ed1002600180a3001215b45d482d0801300245d4936b0d3d00360058021029e052c0118025001217bc00a800d04a61a7c7f382090a4a4dac31b8145008618e4145400d814600242f7800d002a15cc17b856d009a0b447908d9f1cbe01bc021828f02f6077c15686390735009605180090bde003424480150052148402f85b1144e168c049804b046a4ce406b83a50d01008e005814f001a052c01083b70a9e013401185930bce00ac3f94023801a367c72f8f431ec20094213844d004500ae02b802a802f0abc00b404b809600aa023c2af008d0286157812c813f0abc202405d855e017204ec1970055026e10d802a813304340154097855e04aa017c02f0055024e989802a812310ac015408f89f600aa045d1bd00550226644802a81030abc8794077855e1cea039c2af0d9101c61578bf880cf0abc649406397f600aa02dc2af08650156052802a809b10040154041855e0fca013c0e10055008e2868368801709741098003029e052c011800b008207ac0349028801709741098003003209440058027009a07aa013c25d0426002c00180190882020434c400b8932098c013800b2051008e01580230162189a010c02100a9008e109809b004500860108059867e00f2010c02b0dba0d0419d802080ab293c19f80ce80a344d4015404f855e451201ec6dd005700f4015822500a2013c4c6805513820c3c17a899c80ab00ac028804f007a08944c6817507da030c25a81e70f5e0bd417e897b01162672027c02b007a08541b985b306d604d4188861d04ea0c8402d869f00e6105c0bb8265274619e201ec17500b201544ee80c3128612d441b87af02aa260c01e8995009e0bd44ac9279134500f602a805913ba030c4a184b50f5e260c41b815500561aa40688055018620dc0aa8051137a00ac01e80a712b1016602a802b00a226f4115899500ce0d142c989831042055405e82f513450146015823b00aa014402c89dd04fe073c02a8059005601444ee82db00220a041e94059855e00ac11d8275039e058c211813706961aa40e7805900050146157842300561aa411d805104ea0d2c0e78003026e058c02ccd0b0502404c075405180a20d04982815480a300ac21180c3066a0164028805506821aa40ba825d021612d43d7898300c60dfc1e990bf1346034493c804f0245018e0618059096a00ac211833500a20d040938077011a058c3f08f3d0da6175c1ce8f3a80a30abc11d81cf04c201dc001814f00a207aa02cc02b047609d403881cf05020e1c075402b82ea030c01589450b360ed402a802b00b20cec0618855128900ae19f805501864cf43c5878d0e961d0c406815d02be453c01589db13be022404d81c680b324e4187894280ab05d402c8055012219ec0618303012624c4392883702a9016602c8055049a0244061867b05f6072c41b830305fe05540478725012e03fc4ad405980aa018c02c867b018620dc0aa809905f60bfc4d380ff1331026604e80c280ab018c02c80c300aa026404ec85513bd0266031805500b2030c42a80990902261202ac06300b2030c33d874706ba02a4050878b0f1a1e3c3a587750e861c3c0ae8103013200ac426898704160274186847f0d4a05ac8c5811d00aa03cc05c87010e121d8404f83f506aa0bec4d380ab0b6e155c16190cd04b102ae157837f07a60fcc3d483bf077a37341c1801b06c2042204fc0c30aa615443dd409d80c601641ae878b0e8e1e343a1815d013200ac04e828501d600e417d89a6813b018c02c80c306ba1e2c3a587470f1a1d0c0ae80990056040c3c7870f06fe0f4c8ac809d023a16dc2ab930712b9027615782130e8e0d743c5878d0e86057401581030e96) (q (ReplayFast.packedGroup 4 0x402c82fb05fe0c0c5158a1f033e27c2003c78d0e860222002c67b000305d40004003847609fc16d81cf0021000602c8001004200f441b8051067202b44fe834d14a90006010804d0042002c0018001000a001c0a586930d2a0eb42b98257074a10f4004813f0266003424a8499010e003c146802b1f69003e7868f1d00fa3602006c56d0ad20d242b981a511ba0ef40838325063e0244175802b05190026010800b00060004002800700d21a4c34a856d0ad20d2412b837f0b4605240f280fd083e041c1de88dc800f1a4c1398257009a0eb40068007001100361d283ad02a615b42b483490ae62c74059933521ba00fc8498095001a03ac0188071051a01dc2e5826d0222046a006c153007e0054065806b0019001e1c1837f02a615cc177843117fe22e4176864901aa2374192815b077a021a002c0010066000c010835500021a4c005800702960014075803710f600bc2258d631c0a009c6e44005800609cc00240078a7e09cc0a99367000b00e400440018006095c0058021000200641aa808d000a087c1fc80070d3611040a98ba90026028403292f7001d001e1fc821f06aa1494003809f04661eac007c3e702260ec401388de800b0d54016814f02a2007c075880f21a20014170807a800f1254768805d08a2054a000c0030016) (ReplayFast.packedGroup 3 0x5d4002800301d6001c000805100110006000823b04fe073c14240098002016441b808f007a27fc05c81c503ea21b418189ee800f000402c800501121d2440a8009144a022c1818a0b13d6174c1a28fcb0f95000e02c8001000a000c069800b000e002619d803c800f01640288a28800b001c1ae800100b200141818339068223f448889f105560bfc0048a1f148a0a6443c8173234e003c1f6822d001a1d043a48817102a41cc0b8823b0d520ccc00b8594801f01645298119070a1e2404d400d80b247c40ae816f140100261a080091221002e17d8a248013)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34401 : (runProg 6 (evenMask 217) (s34401,get4 s34401 0) p34401).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1.H2 := by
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
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1481 := (m.upC 28 0 [20, 60] (by decide))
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
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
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
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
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
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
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
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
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
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3923 := (m.poolC true [25] [16, 32] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4045 := (m.poolC true [7, 62] [16] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4261 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4287 := (m.poolC true [19, 41] [32] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4297 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4301 := (m.poolC true [19, 59] [16] 0 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4371 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4453 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6355 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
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
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6671 := (m.poolC false [51, 63] [60] 0 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 54, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h14 h24 h28 h32 h38 h44 h64 h72 h76 h80 h92 h96 h99 h102 h103 h108 h120
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u78 := (R u14 Z671 14)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u30 := (R u32 (R u29 (R u14 Z1503 14) 29) 32)
  have u35 := (R u99 Z1765 99)
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u46 := (R u45 (R u38 (R u14 Z2338 14) 38) 45)
  have u49 := Z2488
  have u113 := Z2489
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have u97 := (R u113 (R u99 (R u65 Z1701 65) 99) 113)
  have good : Claims4 f s34401 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3855,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z1039 u92 92),Z5221,(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨(R u38 Z2046 38),Z5960,(R u38 Z2046 38),(R u38 Z2046 38)⟩,⟨Z2962,(R Z7041 u24 24),Z2962,Z2962⟩⟩,⟨⟨(R u76 Z175 76),(R Z4297 u120 120),(R u76 Z175 76),(R u76 Z175 76)⟩,⟨Z1198,Z5351,Z1198,Z1198⟩,⟨(R (R u45 (R Z2312 u13 13) 45) u46 46),Z6228,(R (R u45 (R Z2312 u13 13) 45) u46 46),(R (R u45 (R Z2312 u13 13) 45) u46 46)⟩,⟨(R u44 Z3060 44),(R Z7335 u24 24),(R u44 Z3060 44),(R u44 Z3060 44)⟩⟩,⟨⟨Z455,Z4654,Z455,Z455⟩,⟨(R u28 Z1428 28),Z5501,(R u28 Z1428 28),(R u28 Z1428 28)⟩,⟨Z2522,Z6550,Z2522,Z2522⟩,⟨Z3319,(R Z7611 u64 64),Z3319,Z3319⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z4822 u72 72) u120 120),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u103 (R u99 Z1797 99) 103),(R Z5648 u120 120),(R u103 (R u99 Z1797 99) 103),(R u103 (R u99 Z1797 99) 103)⟩,⟨(R u49 Z2682 49),(R Z6821 u24 24),(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3589,Z7846,Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z35,Z3923,Z35,Z35⟩,⟨Z1114,Z5248,Z1114,Z1114⟩,⟨(R Z2133 u97 97),Z6010,(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨Z2986,Z7129,Z2986,Z2986⟩⟩,⟨⟨(R u38 (R u14 Z256 14) 38),Z4366,(R u38 (R u14 Z256 14) 38),(R u38 (R u14 Z256 14) 38)⟩,⟨(R u93 Z1293 93),Z5400,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u109 Z2356 109),Z6352,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z7495,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z525,(R Z4710 u120 120),Z525,Z525⟩,⟨(R u93 Z1492 93),Z5529,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u113 Z2554 113),Z6656,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3382,(R (R Z7666 u24 24) u64 64),Z3382,Z3382⟩⟩,⟨⟨Z924,(R (R Z4845 u72 72) u120 120),Z924,Z924⟩,⟨(R u44 Z1838 44),Z5699,(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨(R u38 Z2751 38),Z6869,(R u38 Z2751 38),(R u38 Z2751 38)⟩,Z3672⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4034 u72 72) u120 120),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1142,(R Z5299 u120 120),Z1142,Z1142⟩,⟨(R Z2188 u108 108),Z6072,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3009,Z7211,Z3009,Z3009⟩⟩,⟨⟨Z308,Z4446,Z308,Z308⟩,⟨(R Z1355 u92 92),Z5424,(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u109 Z2421 109),(R Z6400 u64 64),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3202,Z7528,Z3202,Z3202⟩⟩,⟨⟨Z550,(R (R Z4780 u72 72) u120 120),Z550,Z550⟩,⟨(R u32 (R u29 Z1557 29) 32),(R Z5581 u120 120),(R u32 (R u29 Z1557 29) 32),(R u32 (R u29 Z1557 29) 32)⟩,⟨(R u113 Z2605 113),Z6696,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3451,Z7746,Z3451,Z3451⟩⟩,⟨⟨Z970,(R Z4888 u72 72),Z970,Z970⟩,⟨(R u109 Z1917 109),Z5786,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2805,Z6911,Z2805,Z2805⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4226,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1175,Z5322,Z1175,Z1175⟩,⟨(R u44 Z2245 44),Z6152,(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨Z3037,Z7278,Z3037,Z3037⟩⟩,⟨⟨Z354,(R Z4498 u120 120),Z354,Z354⟩,⟨Z1403,Z5466,Z1403,Z1403⟩,⟨(R u49 Z2493 49),(R Z6464 u24 24),(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3258,Z7562,Z3258,Z3258⟩⟩,⟨⟨(R (R (R u14 (R Z696 u13 13) 14) u30 30) u46 46),(R Z4800 u72 72),(R (R (R u14 (R Z696 u13 13) 14) u30 30) u46 46),(R (R (R u14 (R Z696 u13 13) 14) u30 30) u46 46)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5613 u120 120),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2651,(R Z6763 u64 64),Z2651,Z2651⟩,⟨Z3500,(R Z7811 u64 64),Z3500,Z3500⟩⟩,⟨⟨(R u28 Z1004 28),Z5195,(R u28 Z1004 28),(R u28 Z1004 28)⟩,⟨(R u103 (R u99 Z2009 99) 103),(R Z5857 u120 120),(R u103 (R u99 Z2009 99) 103),(R u103 (R u99 Z2009 99) 103)⟩,⟨(R Z2863 u24 24),(R Z6974 u24 24),(R Z2863 u24 24),(R Z2863 u24 24)⟩,Z3800⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3868,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u29 Z1044 29),Z5230,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z2050,Z5974,Z2050,Z2050⟩,⟨Z2969,Z7082,Z2969,Z2969⟩⟩,⟨⟨(R u76 Z187 76),Z4302,(R u76 Z187 76),(R u76 Z187 76)⟩,⟨(R (R Z1250 u72 72) u120 120),Z5358,(R (R Z1250 u72 72) u120 120),(R (R Z1250 u72 72) u120 120)⟩,⟨(R u109 Z2316 109),(R Z6246 u24 24),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u28 Z3067 28),Z7354,(R u28 Z3067 28),(R u28 Z3067 28)⟩⟩,⟨⟨(R u14 Z476 14),Z4667,(R u14 Z476 14),(R u14 Z476 14)⟩,⟨(R u29 Z1474 29),Z5509,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u49 Z2526 49),Z6564,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3325,(R Z7626 u64 64),Z3325,Z3325⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4826 u72 72),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u103 (R u99 Z1809 99) 103),(R Z5668 u120 120),(R u103 (R u99 Z1809 99) 103),(R u103 (R u99 Z1809 99) 103)⟩,⟨(R u113 Z2714 113),(R Z6826 u24 24),(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3613,(R Z7852 u64 64),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z3994 u72 72),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1125,Z5256,Z1125,Z1125⟩,⟨(R u44 Z2152 44),Z6024,(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨Z2990,(R Z7151 u64 64),Z2990,Z2990⟩⟩,⟨⟨(R u38 (R u14 Z265 14) 38),Z4375,(R u38 (R u14 Z265 14) 38),(R u38 (R u14 Z265 14) 38)⟩,⟨(R u28 Z1309 28),(R Z5408 u120 120),(R u28 Z1309 28),(R u28 Z1309 28)⟩,⟨Z2382,Z6362,Z2382,Z2382⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z7500 u64 64),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R Z534 u12 12),(R Z4719 u120 120),(R Z534 u12 12),(R Z534 u12 12)⟩,⟨(R u93 Z1496 93),Z5546,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u113 Z2558 113),(R Z6670 u64 64),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3393,(R Z7676 u24 24),Z3393,Z3393⟩⟩,⟨⟨Z931,(R Z4861 u72 72),Z931,Z931⟩,⟨(R u99 Z1850 99),(R Z5703 u120 120),(R u99 Z1850 99),(R u99 Z1850 99)⟩,⟨Z2778,(R Z6877 u64 64),Z2778,Z2778⟩,Z3689⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4042 u72 72),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1146,Z5304,Z1146,Z1146⟩,⟨(R u44 Z2196 44),Z6084,(R u44 Z2196 44),(R u44 Z2196 44)⟩,⟨Z3022,(R Z7226 u64 64),Z3022,Z3022⟩⟩,⟨⟨(R Z322 u39 39),(R Z4454 u120 120),(R Z322 u39 39),(R Z322 u39 39)⟩,⟨(R Z1359 u92 92),Z5429,(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨Z2435,Z6420,Z2435,Z2435⟩,⟨Z3208,Z7541,Z3208,Z3208⟩⟩,⟨⟨Z564,(R Z4784 u72 72),Z564,Z564⟩,⟨(R u29 Z1567 29),Z5585,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 (R u99 Z2615 99) 113),(R Z6712 u64 64),(R u113 (R u99 Z2615 99) 113),(R u113 (R u99 Z2615 99) 113)⟩,⟨Z3458,Z7760,Z3458,Z3458⟩⟩,⟨⟨Z984,(R Z4892 u72 72),Z984,Z984⟩,⟨(R u38 Z1934 38),Z5844,(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨Z2828,Z6924,Z2828,Z2828⟩,Z3762⟩⟩,⟨⟨⟨(R u99 (R u65 Z129 65) 99),Z4242,(R u99 (R u65 Z129 65) 99),(R u99 (R u65 Z129 65) 99)⟩,⟨Z1180,Z5328,Z1180,Z1180⟩,⟨(R u44 Z2253 44),Z6172,(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨Z3043,Z7307,Z3043,Z3043⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z4506,(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨(R Z1407 u92 92),Z5472,(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u49 Z2505 49),(R Z6476 u24 24),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3263,(R Z7572 u24 24),Z3263,Z3263⟩⟩,⟨⟨(R (R Z745 u13 13) u16 16),(R Z4807 u72 72),(R (R Z745 u13 13) u16 16),(R (R Z745 u13 13) u16 16)⟩,⟨(R u38 Z1725 38),Z5633,(R u38 Z1725 38),(R u38 Z1725 38)⟩,⟨Z2662,Z6793,Z2662,Z2662⟩,⟨Z3506,(R Z7816 u64 64),Z3506,Z3506⟩⟩,⟨⟨Z1018,Z5203,Z1018,Z1018⟩,⟨(R u103 (R u99 Z2016 99) 103),Z5862,(R u103 (R u99 Z2016 99) 103),(R u103 (R u99 Z2016 99) 103)⟩,⟨(R u49 Z2895 49),(R (R Z6981 u24 24) u64 64),(R u49 Z2895 49),(R u49 Z2895 49)⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3877,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u93 Z1076 93),Z5235,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z2083,(R Z5982 u24 24),Z2083,Z2083⟩,⟨Z2975,Z7089,Z2975,Z2975⟩⟩,⟨⟨(R u65 Z221 65),Z4318,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1254,Z5362,Z1254,Z1254⟩,⟨(R u109 Z2320 109),Z6272,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3080,Z7383,Z3080,Z3080⟩⟩,⟨⟨(R u76 Z489 76),Z4686,(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R u93 Z1484 93),Z5518,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u49 Z2530 49),Z6606,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3337,(R Z7647 u24 24),Z3337,Z3337⟩⟩,⟨⟨Z905,(R Z4833 u72 72),Z905,Z905⟩,⟨Z1830,(R Z5689 u120 120),Z1830,Z1830⟩,⟨Z2731,Z6843,Z2731,Z2731⟩,Z3618⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4010 u72 72),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1134,Z5274,Z1134,Z1134⟩,⟨Z2179,Z6034,Z2179,Z2179⟩,⟨Z2994,Z7174,Z2994,Z2994⟩⟩,⟨⟨(R (R Z296 u72 72) u102 102),Z4399,(R (R Z296 u72 72) u102 102),(R (R Z296 u72 72) u102 102)⟩,⟨(R u28 Z1323 28),(R Z5412 u120 120),(R u28 Z1323 28),(R u28 Z1323 28)⟩,⟨(R u45 Z2394 45),Z6372,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3158,(R Z7507 u24 24),Z3158,Z3158⟩⟩,⟨⟨(R u76 Z539 76),(R Z4768 u72 72),(R u76 Z539 76),(R u76 Z539 76)⟩,⟨(R u93 Z1531 93),Z5571,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2577 49),Z6676,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3417,(R Z7680 u24 24),Z3417,Z3417⟩⟩,⟨⟨Z936,(R Z4865 u72 72),Z936,Z936⟩,⟨Z1857,(R Z5775 u120 120),Z1857,Z1857⟩,⟨(R (R Z2784 u102 102) u120 120),Z6887,(R (R Z2784 u102 102) u120 120),(R (R Z2784 u102 102) u120 120)⟩,Z3725⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4047 u72 72),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1164,(R Z5308 u120 120),Z1164,Z1164⟩,⟨(R u99 Z2230 99),Z6116,(R u99 Z2230 99),(R u99 Z2230 99)⟩,⟨Z3028,(R Z7233 u24 24),Z3028,Z3028⟩⟩,⟨⟨Z340,Z4466,Z340,Z340⟩,⟨(R u28 Z1369 28),Z5438,(R u28 Z1369 28),(R u28 Z1369 28)⟩,⟨Z2475,Z6432,Z2475,Z2475⟩,⟨(R Z3234 u64 64),(R Z7545 u64 64),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u80 (R u76 Z602 76) 80),(R Z4789 u72 72),(R u80 (R u76 Z602 76) 80),(R u80 (R u76 Z602 76) 80)⟩,⟨(R u93 Z1591 93),Z5592,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨Z2633,Z6729,Z2633,Z2633⟩,⟨Z3465,(R Z7767 u64 64),Z3465,Z3465⟩⟩,⟨⟨Z989,(R Z4896 u72 72),Z989,Z989⟩,⟨(R u38 Z1943 38),(R Z5849 u120 120),(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨(R u103 Z2832 103),Z6949,(R u103 Z2832 103),(R u103 Z2832 103)⟩,Z3769⟩⟩,⟨⟨⟨Z154,Z4258,Z154,Z154⟩,⟨Z1186,Z5339,Z1186,Z1186⟩,⟨(R u44 Z2263 44),(R Z6186 u24 24),(R u44 Z2263 44),(R u44 Z2263 44)⟩,⟨Z3047,Z7314,Z3047,Z3047⟩⟩,⟨⟨Z406,(R Z4575 u120 120),Z406,Z406⟩,⟨(R Z1411 u92 92),Z5491,(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u113 Z2510 113),(R Z6484 u24 24),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3302,Z7589,Z3302,Z3302⟩⟩,⟨⟨(R u80 Z757 80),(R Z4811 u72 72),(R u80 Z757 80),(R u80 Z757 80)⟩,⟨Z1754,Z5638,Z1754,Z1754⟩,⟨Z2670,Z6801,Z2670,Z2670⟩,⟨Z3531,Z7835,Z3531,Z3531⟩⟩,⟨⟨Z1025,Z5207,Z1025,Z1025⟩,⟨(R u103 (R u99 Z2022 99) 103),Z5867,(R u103 (R u99 Z2022 99) 103),(R u103 (R u99 Z2022 99) 103)⟩,⟨(R u113 Z2933 113),Z7011,(R u113 Z2933 113),(R u113 Z2933 113)⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3881,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u93 Z1088 93),(R Z5243 u120 120),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R u109 Z2116 109),Z5998,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2982,(R Z7110 u24 24),Z2982,Z2982⟩⟩,⟨⟨(R u65 Z239 65),Z4347,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u93 Z1281 93),Z5379,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u109 Z2324 109),Z6288,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R (R Z3101 u92 92) u108 108),(R Z7394 u64 64),(R (R Z3101 u92 92) u108 108),(R (R Z3101 u92 92) u108 108)⟩⟩,⟨⟨(R u76 Z501 76),(R Z4695 u120 120),(R u76 Z501 76),(R u76 Z501 76)⟩,⟨(R u93 Z1488 93),Z5525,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u113 Z2550 113),Z6620,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3353,(R Z7662 u24 24),Z3353,Z3353⟩⟩,⟨⟨Z920,(R Z4837 u72 72),Z920,Z920⟩,⟨Z1834,(R Z5694 u120 120),Z1834,Z1834⟩,⟨(R u38 Z2746 38),Z6859,(R u38 Z2746 38),(R u38 Z2746 38)⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4027 u72 72),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1138,(R Z5294 u120 120),Z1138,Z1138⟩,⟨(R Z2184 u108 108),(R Z6054 u24 24),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z2998,(R Z7203 u24 24),Z2998,Z2998⟩⟩,⟨⟨Z300,Z4422,Z300,Z300⟩,⟨Z1350,Z5416,Z1350,Z1350⟩,⟨(R u109 (R u103 Z2410 103) 109),Z6384,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3195,(R (R Z7511 u24 24) u64 64),Z3195,Z3195⟩⟩,⟨⟨(R u76 Z544 76),(R Z4772 u72 72),(R u76 Z544 76),(R u76 Z544 76)⟩,⟨Z1553,(R Z5577 u120 120),Z1553,Z1553⟩,⟨(R u49 Z2590 49),Z6683,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3424,(R (R Z7687 u24 24) u64 64),Z3424,Z3424⟩⟩,⟨⟨Z960,(R Z4884 u72 72),Z960,Z960⟩,⟨Z1871,Z5782,Z1871,Z1871⟩,⟨Z2791,Z6903,Z2791,Z2791⟩,Z3732⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4202,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R Z1170 u24 24),Z5312,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨(R u99 Z2235 99),Z6138,(R u99 Z2235 99),(R u99 Z2235 99)⟩,⟨Z3032,Z7266,Z3032,Z3032⟩⟩,⟨⟨(R u103 Z344 103),Z4487,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1380,Z5447,Z1380,Z1380⟩,⟨(R Z2482 u108 108),(R Z6448 u64 64),(R Z2482 u108 108),(R Z2482 u108 108)⟩,⟨Z3243,Z7555,Z3243,Z3243⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4796 u72 72),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1595 93),Z5596,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨Z2647,Z6746,Z2647,Z2647⟩,⟨Z3493,Z7806,Z3493,Z3493⟩⟩,⟨⟨(R u28 Z997 28),(R (R Z4900 u72 72) u120 120),(R u28 Z997 28),(R u28 Z997 28)⟩,⟨(R u103 (R u99 Z2004 99) 103),(R Z5853 u120 120),(R u103 (R u99 Z2004 99) 103),(R u103 (R u99 Z2004 99) 103)⟩,⟨Z2843,(R Z6959 u24 24),Z2843,Z2843⟩,Z3794⟩⟩,⟨⟨⟨Z164,Z4274,Z164,Z164⟩,⟨Z1193,Z5347,Z1193,Z1193⟩,⟨(R u44 (R Z2267 u12 12) 44),Z6212,(R u44 (R Z2267 u12 12) 44),(R u44 (R Z2267 u12 12) 44)⟩,⟨Z3051,(R Z7320 u24 24),Z3051,Z3051⟩⟩,⟨⟨(R u65 Z441 65),Z4583,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u32 (R u28 Z1418 28) 32),Z5496,(R u32 (R u28 Z1418 28) 32),(R u32 (R u28 Z1418 28) 32)⟩,⟨(R u113 Z2515 113),(R (R Z6492 u24 24) u64 64),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨(R (R Z3314 u96 96) u120 120),Z7606,(R (R Z3314 u96 96) u120 120),(R (R Z3314 u96 96) u120 120)⟩⟩,⟨⟨Z830,(R Z4816 u72 72),Z830,Z830⟩,⟨(R (R Z1761 u97 97) u102 102),Z5644,(R (R Z1761 u97 97) u102 102),(R (R Z1761 u97 97) u102 102)⟩,⟨(R Z2677 u120 120),Z6812,(R Z2677 u120 120),(R Z2677 u120 120)⟩,⟨Z3581,(R Z7841 u64 64),Z3581,Z3581⟩⟩,⟨⟨Z1034,Z5217,Z1034,Z1034⟩,⟨(R u38 Z2042 38),Z5935,(R u38 Z2042 38),(R u38 Z2042 38)⟩,⟨Z2946,Z7022,Z2946,Z2946⟩,Z3849⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3856,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z1040 u92 92),Z5223,(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨Z2047,Z5962,Z2047,Z2047⟩,⟨Z2965,Z7054,Z2965,Z2965⟩⟩,⟨⟨(R u76 Z176 76),(R Z4298 u120 120),(R u76 Z176 76),(R u76 Z176 76)⟩,⟨Z1199,Z5353,Z1199,Z1199⟩,⟨(R u109 Z2313 109),(R Z6232 u64 64),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u28 Z3061 28),(R Z7337 u24 24),(R u28 Z3061 28),(R u28 Z3061 28)⟩⟩,⟨⟨Z459,(R Z4659 u120 120),Z459,Z459⟩,⟨(R u32 (R u28 Z1431 28) 32),Z5502,(R u32 (R u28 Z1431 28) 32),(R u32 (R u28 Z1431 28) 32)⟩,⟨(R u49 Z2523 49),Z6552,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3320,Z7618,Z3320,Z3320⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4823 u72 72),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u103 (R u99 Z1798 99) 103),(R Z5649 u120 120),(R u103 (R u99 Z1798 99) 103),(R u103 (R u99 Z1798 99) 103)⟩,⟨Z2705,(R Z6823 u24 24),Z2705,Z2705⟩,⟨Z3591,(R Z7847 u64 64),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z3982 u72 72),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z1116 u24 24) u30 30),Z5253,(R (R Z1116 u24 24) u30 30),(R (R Z1116 u24 24) u30 30)⟩,⟨Z2136,Z6012,Z2136,Z2136⟩,⟨Z2987,(R Z7136 u64 64),Z2987,Z2987⟩⟩,⟨⟨(R u14 Z261 14),Z4370,(R u14 Z261 14),(R u14 Z261 14)⟩,⟨(R u93 Z1299 93),Z5401,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u109 Z2358 109),(R Z6354 u24 24),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z7496,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z529,(R Z4711 u120 120),Z529,Z529⟩,⟨(R u93 Z1493 93),Z5530,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 Z2555 113),Z6660,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3384,(R Z7673 u24 24),Z3384,Z3384⟩⟩,⟨⟨Z926,(R Z4846 u72 72),Z926,Z926⟩,⟨(R u99 Z1845 99),Z5700,(R u99 Z1845 99),(R u99 Z1845 99)⟩,⟨(R u38 Z2753 38),(R Z6873 u64 64),(R u38 Z2753 38),(R u38 Z2753 38)⟩,Z3675⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4035 u72 72) u120 120),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1143,Z5301,Z1143,Z1143⟩,⟨Z2189,Z6078,Z2189,Z2189⟩,⟨Z3011,Z7213,Z3011,Z3011⟩⟩,⟨⟨Z314,Z4447,Z314,Z314⟩,⟨(R Z1356 u92 92),Z5426,(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R u109 (R u103 Z2422 103) 109),(R Z6402 u24 24),(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨Z3205,Z7529,Z3205,Z3205⟩⟩,⟨⟨Z554,(R Z4781 u72 72),Z554,Z554⟩,⟨(R u29 Z1564 29),(R Z5582 u120 120),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2612 113),(R Z6700 u64 64),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3452,(R Z7747 u64 64),Z3452,Z3452⟩⟩,⟨⟨Z971,(R Z4889 u72 72),Z971,Z971⟩,⟨(R u38 Z1925 38),Z5787,(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨(R Z2810 u39 39),Z6912,(R Z2810 u39 39),(R Z2810 u39 39)⟩,Z3758⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4230,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1177,(R Z5323 u120 120),Z1177,Z1177⟩,⟨(R u44 Z2247 44),Z6160,(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨Z3038,(R Z7282 u64 64),Z3038,Z3038⟩⟩,⟨⟨Z357,(R Z4499 u120 120),Z357,Z357⟩,⟨Z1404,(R Z5469 u120 120),Z1404,Z1404⟩,⟨(R u49 Z2494 49),(R Z6470 u24 24),(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3259,(R Z7565 u64 64),Z3259,Z3259⟩⟩,⟨⟨Z724,(R Z4801 u72 72),Z724,Z724⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5614,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2652,Z6771,Z2652,Z2652⟩,⟨Z3501,Z7812,Z3501,Z3501⟩⟩,⟨⟨Z1005,Z5196,Z1005,Z1005⟩,⟨(R u103 (R u99 Z2010 99) 103),(R Z5858 u120 120),(R u103 (R u99 Z2010 99) 103),(R u103 (R u99 Z2010 99) 103)⟩,⟨(R (R Z2864 u24 24) u64 64),(R Z6976 u24 24),(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩,Z3801⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3873,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u29 Z1057 29),(R Z5231 u120 120),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R Z2055 u39 39),Z5976,(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨Z2970,(R Z7083 u24 24),Z2970,Z2970⟩⟩,⟨⟨(R Z190 u72 72),Z4306,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R (R (R Z1251 u72 72) u96 96) u120 120),(R Z5359 u120 120),(R (R (R Z1251 u72 72) u96 96) u120 120),(R (R (R Z1251 u72 72) u96 96) u120 120)⟩,⟨(R u109 Z2317 109),(R Z6248 u24 24),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u44 (R u28 Z3068 28) 44),(R Z7361 u64 64),(R u44 (R u28 Z3068 28) 44),(R u44 (R u28 Z3068 28) 44)⟩⟩,⟨⟨(R u14 Z478 14),Z4670,(R u14 Z478 14),(R u14 Z478 14)⟩,⟨(R u29 Z1477 29),Z5511,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u49 Z2527 49),(R Z6566 u64 64),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3326,(R Z7631 u64 64),Z3326,Z3326⟩⟩,⟨⟨Z883,(R Z4828 u72 72),Z883,Z883⟩,⟨(R u99 (R Z1815 u97 97) 99),Z5669,(R u99 (R Z1815 u97 97) 99),(R u99 (R Z1815 u97 97) 99)⟩,⟨(R u113 Z2719 113),(R (R Z6828 u24 24) u64 64),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3614⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z3998 u72 72),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1127,Z5257,Z1127,Z1127⟩,⟨Z2156,(R Z6026 u64 64),Z2156,Z2156⟩,⟨Z2991,Z7158,Z2991,Z2991⟩⟩,⟨⟨(R u38 (R u14 Z267 14) 38),Z4382,(R u38 (R u14 Z267 14) 38),(R u38 (R u14 Z267 14) 38)⟩,⟨(R u28 Z1310 28),Z5409,(R u28 Z1310 28),(R u28 Z1310 28)⟩,⟨(R u45 Z2383 45),Z6364,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z7502 u24 24),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R Z535 u12 12),Z4722,(R Z535 u12 12),(R Z535 u12 12)⟩,⟨(R u93 Z1497 93),Z5550,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨Z2574,(R Z6671 u64 64),Z2574,Z2574⟩,⟨Z3395,(R (R Z7677 u24 24) u64 64),Z3395,Z3395⟩⟩,⟨⟨Z932,(R Z4862 u72 72),Z932,Z932⟩,⟨(R u99 Z1851 99),(R Z5704 u120 120),(R u99 Z1851 99),(R u99 Z1851 99)⟩,⟨(R (R Z2781 u102 102) u120 120),(R Z6880 u64 64),(R (R Z2781 u102 102) u120 120),(R (R Z2781 u102 102) u120 120)⟩,Z3691⟩⟩,⟨⟨⟨Z87,(R Z4043 u72 72),Z87,Z87⟩,⟨Z1147,Z5305,Z1147,Z1147⟩,⟨(R u44 Z2199 44),Z6092,(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨Z3023,(R Z7228 u24 24),Z3023,Z3023⟩⟩,⟨⟨(R Z323 u39 39),Z4458,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1360,Z5430,Z1360,Z1360⟩,⟨(R (R (R Z2459 u16 16) u46 46) u64 64),Z6426,(R (R (R Z2459 u16 16) u46 46) u64 64),(R (R (R Z2459 u16 16) u46 46) u64 64)⟩,⟨Z3209,Z7542,Z3209,Z3209⟩⟩,⟨⟨(R u80 (R u76 Z592 76) 80),(R Z4785 u72 72),(R u80 (R u76 Z592 76) 80),(R u80 (R u76 Z592 76) 80)⟩,⟨(R u29 Z1568 29),Z5586,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2616 113),(R Z6719 u24 24),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3460,Z7761,Z3460,Z3460⟩⟩,⟨⟨Z985,(R Z4893 u72 72),Z985,Z985⟩,⟨(R u38 Z1936 38),Z5845,(R u38 Z1936 38),(R u38 Z1936 38)⟩,⟨(R u103 Z2829 103),(R Z6931 u64 64),(R u103 Z2829 103),(R u103 Z2829 103)⟩,Z3763⟩⟩,⟨⟨⟨(R u99 (R u65 Z130 65) 99),Z4246,(R u99 (R u65 Z130 65) 99),(R u99 (R u65 Z130 65) 99)⟩,⟨Z1181,Z5330,Z1181,Z1181⟩,⟨(R u44 Z2254 44),Z6178,(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨Z3044,(R Z7308 u24 24),Z3044,Z3044⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z4510,(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨(R Z1408 u92 92),Z5488,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u113 Z2506 113),(R Z6478 u24 24),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3291,(R Z7573 u24 24),Z3291,Z3291⟩⟩,⟨⟨(R (R Z747 u13 13) u16 16),(R Z4808 u72 72),(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,⟨Z1736,(R Z5634 u120 120),Z1736,Z1736⟩,⟨Z2663,(R Z6794 u24 24),Z2663,Z2663⟩,⟨Z3524,(R Z7817 u64 64),Z3524,Z3524⟩⟩,⟨⟨Z1019,(R Z5204 u120 120),Z1019,Z1019⟩,⟨(R u103 Z2019 103),(R Z5863 u120 120),(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨(R u113 Z2921 113),Z6993,(R u113 Z2921 113),(R u113 Z2921 113)⟩,Z3825⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3878,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u93 Z1077 93),Z5237,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u45 Z2084 45),(R Z5984 u24 24),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2976,Z7092,Z2976,Z2976⟩⟩,⟨⟨(R u65 Z226 65),Z4322,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u29 Z1255 29),Z5375,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u109 Z2321 109),Z6274,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3083,(R Z7387 u64 64),Z3083,Z3083⟩⟩,⟨⟨Z495,Z4687,Z495,Z495⟩,⟨(R u93 Z1485 93),Z5519,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u49 Z2531 49),Z6608,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3339,(R Z7649 u24 24),Z3339,Z3339⟩⟩,⟨⟨Z906,(R (R Z4834 u72 72) u120 120),Z906,Z906⟩,⟨Z1831,Z5690,Z1831,Z1831⟩,⟨Z2734,(R Z6847 u64 64),Z2734,Z2734⟩,Z3619⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4011 u72 72),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1135,Z5275,Z1135,Z1135⟩,⟨Z2180,Z6036,Z2180,Z2180⟩,⟨Z2995,(R Z7176 u24 24),Z2995,Z2995⟩⟩,⟨⟨(R (R (R Z297 u72 72) u78 78) u102 102),Z4414,(R (R (R Z297 u72 72) u78 78) u102 102),(R (R (R Z297 u72 72) u78 78) u102 102)⟩,⟨Z1327,(R Z5413 u120 120),Z1327,Z1327⟩,⟨(R u45 Z2395 45),Z6378,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨(R (R Z3179 u46 46) u64 64),(R Z7508 u24 24),(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨(R u76 Z541 76),(R Z4769 u72 72),(R u76 Z541 76),(R u76 Z541 76)⟩,⟨(R u93 Z1533 93),(R Z5573 u120 120),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u49 Z2579 49),Z6678,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3418,(R (R Z7681 u24 24) u64 64),Z3418,Z3418⟩⟩,⟨⟨Z957,(R Z4866 u72 72),Z957,Z957⟩,⟨Z1860,Z5776,Z1860,Z1860⟩,⟨(R Z2785 u102 102),(R Z6889 u24 24),(R Z2785 u102 102),(R Z2785 u102 102)⟩,Z3726⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4190,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1165,(R Z5309 u120 120),Z1165,Z1165⟩,⟨Z2231,Z6120,Z2231,Z2231⟩,⟨Z3029,(R Z7235 u24 24),Z3029,Z3029⟩⟩,⟨⟨(R u103 Z341 103),Z4474,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨(R u28 Z1370 28),(R Z5439 u120 120),(R u28 Z1370 28),(R u28 Z1370 28)⟩,⟨(R u80 Z2476 80),Z6436,(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨(R Z3235 u64 64),Z7552,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R (R (R u76 Z615 76) u92 92) u108 108),(R Z4792 u72 72),(R (R (R u76 Z615 76) u92 92) u108 108),(R (R (R u76 Z615 76) u92 92) u108 108)⟩,⟨(R u93 Z1592 93),Z5593,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨Z2639,(R Z6730 u64 64),Z2639,Z2639⟩,⟨Z3467,(R Z7768 u64 64),Z3467,Z3467⟩⟩,⟨⟨(R u28 Z991 28),(R Z4897 u72 72),(R u28 Z991 28),(R u28 Z991 28)⟩,⟨(R (R u38 Z1945 38) u46 46),Z5850,(R (R u38 Z1945 38) u46 46),(R (R u38 Z1945 38) u46 46)⟩,⟨(R u103 Z2833 103),Z6951,(R u103 Z2833 103),(R u103 Z2833 103)⟩,Z3773⟩⟩,⟨⟨⟨Z160,Z4261,Z160,Z160⟩,⟨Z1187,Z5340,Z1187,Z1187⟩,⟨(R u44 (R Z2264 u12 12) 44),(R Z6188 u24 24),(R u44 (R Z2264 u12 12) 44),(R u44 (R Z2264 u12 12) 44)⟩,⟨Z3048,Z7316,Z3048,Z3048⟩⟩,⟨⟨(R u1 Z408 1),Z4578,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1412,Z5492,Z1412,Z1412⟩,⟨(R u113 Z2511 113),(R Z6486 u24 24),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨(R Z3311 u120 120),Z7591,(R Z3311 u120 120),(R Z3311 u120 120)⟩⟩,⟨⟨Z776,(R Z4812 u72 72),Z776,Z776⟩,⟨Z1758,(R Z5639 u120 120),Z1758,Z1758⟩,⟨Z2674,(R Z6805 u64 64),Z2674,Z2674⟩,⟨Z3534,(R Z7836 u64 64),Z3534,Z3534⟩⟩,⟨⟨Z1027,Z5212,Z1027,Z1027⟩,⟨(R u103 Z2027 103),Z5868,(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨(R u113 Z2934 113),Z7013,(R u113 Z2934 113),(R u113 Z2934 113)⟩,Z3832⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3882,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1091,Z5244,Z1091,Z1091⟩,⟨(R u109 Z2121 109),Z6000,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2983,(R Z7112 u24 24),Z2983,Z2983⟩⟩,⟨⟨Z244,Z4350,Z244,Z244⟩,⟨(R u93 Z1286 93),Z5380,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u109 Z2325 109),(R Z6290 u64 64),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R (R Z3102 u92 92) u108 108),(R Z7489 u24 24),(R (R Z3102 u92 92) u108 108),(R (R Z3102 u92 92) u108 108)⟩⟩,⟨⟨(R Z510 u78 78),Z4698,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u93 Z1489 93),Z5526,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u113 Z2551 113),(R Z6626 u64 64),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3355,(R Z7663 u24 24),Z3355,Z3355⟩⟩,⟨⟨Z921,(R Z4839 u72 72),Z921,Z921⟩,⟨(R u44 Z1835 44),Z5696,(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨(R u38 Z2748 38),Z6860,(R u38 Z2748 38),(R u38 Z2748 38)⟩,Z3637⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4030 u72 72),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1139,Z5295,Z1139,Z1139⟩,⟨(R Z2185 u108 108),(R Z6056 u24 24),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z2999,Z7205,Z2999,Z2999⟩⟩,⟨⟨Z302,Z4430,Z302,Z302⟩,⟨Z1351,Z5417,Z1351,Z1351⟩,⟨(R u109 Z2411 109),Z6388,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3199,Z7523,Z3199,Z3199⟩⟩,⟨⟨(R u76 Z545 76),(R Z4774 u72 72),(R u76 Z545 76),(R u76 Z545 76)⟩,⟨(R u32 (R u29 Z1554 29) 32),Z5578,(R u32 (R u29 Z1554 29) 32),(R u32 (R u29 Z1554 29) 32)⟩,⟨(R u113 Z2602 113),Z6684,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3427,Z7742,Z3427,Z3427⟩⟩,⟨⟨Z962,(R (R Z4885 u72 72) u120 120),Z962,Z962⟩,⟨(R u45 (R u38 Z1879 38) 45),(R Z5783 u120 120),(R u45 (R u38 Z1879 38) 45),(R u45 (R u38 Z1879 38) 45)⟩,⟨Z2794,(R Z6905 u24 24),Z2794,Z2794⟩,Z3733⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4206,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1171 u24 24),Z5314,(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨(R Z2238 u108 108),Z6146,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3033,Z7267,Z3033,Z3033⟩⟩,⟨⟨(R u103 Z345 103),Z4490,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1400,Z5448,Z1400,Z1400⟩,⟨(R u49 Z2490 49),(R Z6454 u24 24),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3244,(R Z7556 u64 64),Z3244,Z3244⟩⟩,⟨⟨(R (R (R u14 (R Z692 u13 13) 14) u16 16) u30 30),(R Z4797 u72 72),(R (R (R u14 (R Z692 u13 13) 14) u16 16) u30 30),(R (R (R u14 (R Z692 u13 13) 14) u16 16) u30 30)⟩,⟨(R Z1604 u96 96),Z5597,(R Z1604 u96 96),(R Z1604 u96 96)⟩,⟨Z2648,(R Z6747 u64 64),Z2648,Z2648⟩,⟨Z3495,(R Z7807 u64 64),Z3495,Z3495⟩⟩,⟨⟨(R u28 Z998 28),(R Z4901 u72 72),(R u28 Z998 28),(R u28 Z998 28)⟩,⟨(R u103 Z2006 103),Z5854,(R u103 Z2006 103),(R u103 Z2006 103)⟩,⟨Z2846,Z6961,Z2846,Z2846⟩,Z3795⟩⟩,⟨⟨⟨(R Z165 u12 12),Z4286,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z1195,(R Z5348 u120 120),Z1195,Z1195⟩,⟨(R u44 (R Z2268 u12 12) 44),Z6214,(R u44 (R Z2268 u12 12) 44),(R u44 (R Z2268 u12 12) 44)⟩,⟨Z3052,Z7322,Z3052,Z3052⟩⟩,⟨⟨(R u65 Z446 65),Z4587,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u32 (R u28 Z1420 28) 32),Z5497,(R u32 (R u28 Z1420 28) 32),(R u32 (R u28 Z1420 28) 32)⟩,⟨(R u113 Z2517 113),Z6540,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨(R (R Z3315 u96 96) u120 120),Z7607,(R (R Z3315 u96 96) u120 120),(R (R Z3315 u96 96) u120 120)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4819 u72 72),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1762 u97 97),Z5645,(R Z1762 u97 97),(R Z1762 u97 97)⟩,⟨Z2678,Z6813,Z2678,Z2678⟩,⟨Z3582,(R Z7842 u64 64),Z3582,Z3582⟩⟩,⟨⟨(R Z1036 u92 92),(R Z5218 u120 120),(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨(R u38 Z2043 38),Z5954,(R u38 Z2043 38),(R u38 Z2043 38)⟩,⟨Z2952,(R Z7026 u64 64),Z2952,Z2952⟩,Z3850⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3857,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z1041 u92 92),Z5225,(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨Z2048,Z5964,Z2048,Z2048⟩,⟨Z2967,Z7060,Z2967,Z2967⟩⟩,⟨⟨(R u76 Z181 76),(R Z4299 u120 120),(R u76 Z181 76),(R u76 Z181 76)⟩,⟨Z1200,Z5356,Z1200,Z1200⟩,⟨(R u109 Z2314 109),Z6240,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u44 (R u28 Z3062 28) 44),(R Z7341 u24 24),(R u44 (R u28 Z3062 28) 44),(R u44 (R u28 Z3062 28) 44)⟩⟩,⟨⟨(R u14 Z465 14),Z4662,(R u14 Z465 14),(R u14 Z465 14)⟩,⟨(R u28 (R Z1437 u12 12) 28),(R Z5505 u120 120),(R u28 (R Z1437 u12 12) 28),(R u28 (R Z1437 u12 12) 28)⟩,⟨(R u49 Z2524 49),Z6556,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3321,(R Z7622 u64 64),Z3321,Z3321⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4824 u72 72),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u99 Z1800 99),Z5666,(R u99 Z1800 99),(R u99 Z1800 99)⟩,⟨(R u113 Z2708 113),(R Z6824 u24 24),(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3594,(R Z7848 u64 64),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z3983 u72 72),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z1119 u24 24) u30 30),(R Z5254 u120 120),(R (R Z1119 u24 24) u30 30),(R (R Z1119 u24 24) u30 30)⟩,⟨(R u44 Z2150 44),Z6016,(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨Z2988,Z7146,Z2988,Z2988⟩⟩,⟨⟨(R u38 (R u14 Z262 14) 38),Z4371,(R u38 (R u14 Z262 14) 38),(R u38 (R u14 Z262 14) 38)⟩,⟨Z1304,(R Z5404 u120 120),Z1304,Z1304⟩,⟨(R u109 Z2361 109),(R Z6355 u24 24),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R u45 (R u29 Z3124 29) 45),Z7498,(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨Z531,(R Z4714 u120 120),Z531,Z531⟩,⟨(R u93 Z1494 93),Z5531,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u113 Z2556 113),Z6664,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3385,(R Z7674 u24 24),Z3385,Z3385⟩⟩,⟨⟨Z927,(R Z4847 u72 72),Z927,Z927⟩,⟨(R u99 Z1847 99),Z5701,(R u99 Z1847 99),(R u99 Z1847 99)⟩,⟨(R u38 Z2754 38),Z6875,(R u38 Z2754 38),(R u38 Z2754 38)⟩,Z3677⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4038 u72 72),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1144,Z5302,Z1144,Z1144⟩,⟨(R u44 Z2192 44),Z6080,(R u44 Z2192 44),(R u44 Z2192 44)⟩,⟨Z3018,(R Z7215 u24 24),Z3018,Z3018⟩⟩,⟨⟨Z317,Z4450,Z317,Z317⟩,⟨(R Z1357 u92 92),(R Z5427 u120 120),(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R u109 (R u103 Z2423 103) 109),(R Z6404 u24 24),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨Z3206,(R Z7530 u64 64),Z3206,Z3206⟩⟩,⟨⟨Z555,(R Z4782 u72 72),Z555,Z555⟩,⟨(R u29 Z1565 29),(R Z5583 u120 120),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 (R u99 Z2613 99) 113),Z6704,(R u113 (R u99 Z2613 99) 113),(R u113 (R u99 Z2613 99) 113)⟩,⟨Z3455,Z7756,Z3455,Z3455⟩⟩,⟨⟨Z979,(R (R Z4890 u72 72) u120 120),Z979,Z979⟩,⟨(R u38 Z1927 38),Z5788,(R u38 Z1927 38),(R u38 Z1927 38)⟩,⟨(R Z2812 u39 39),(R Z6920 u24 24),(R Z2812 u39 39),(R Z2812 u39 39)⟩,Z3759⟩⟩,⟨⟨⟨(R u99 (R u65 Z127 65) 99),(R Z4238 u120 120),(R u99 (R u65 Z127 65) 99),(R u99 (R u65 Z127 65) 99)⟩,⟨Z1178,Z5324,Z1178,Z1178⟩,⟨(R u44 Z2248 44),Z6164,(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨Z3041,Z7285,Z3041,Z3041⟩⟩,⟨⟨Z360,Z4502,Z360,Z360⟩,⟨Z1405,Z5470,Z1405,Z1405⟩,⟨(R u49 Z2496 49),(R Z6472 u24 24),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3260,(R Z7568 u24 24),Z3260,Z3260⟩⟩,⟨⟨Z741,(R Z4803 u72 72),Z741,Z741⟩,⟨Z1712,Z5615,Z1712,Z1712⟩,⟨Z2653,Z6774,Z2653,Z2653⟩,⟨Z3503,(R Z7814 u64 64),Z3503,Z3503⟩⟩,⟨⟨(R u28 Z1009 28),Z5198,(R u28 Z1009 28),(R u28 Z1009 28)⟩,⟨(R u103 Z2013 103),(R Z5859 u120 120),(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R (R Z2865 u24 24) u64 64),(R Z6977 u24 24),(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩,Z3818⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3874,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1065,Z5233,Z1065,Z1065⟩,⟨(R u103 Z2061 103),Z5978,(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨Z2972,Z7085,Z2972,Z2972⟩⟩,⟨⟨Z194,Z4310,Z194,Z194⟩,⟨(R (R (R Z1252 u72 72) u96 96) u120 120),Z5360,(R (R (R Z1252 u72 72) u96 96) u120 120),(R (R (R Z1252 u72 72) u96 96) u120 120)⟩,⟨(R u109 Z2318 109),Z6256,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u44 (R u28 Z3072 28) 44),Z7371,(R u44 (R u28 Z3072 28) 44),(R u44 (R u28 Z3072 28) 44)⟩⟩,⟨⟨(R Z483 u12 12),(R Z4679 u120 120),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u29 Z1481 29),Z5516,(R u29 Z1481 29),(R u29 Z1481 29)⟩,⟨(R u49 Z2528 49),(R Z6567 u64 64),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3328,(R Z7644 u24 24),Z3328,Z3328⟩⟩,⟨⟨Z900,(R Z4831 u72 72),Z900,Z900⟩,⟨Z1818,Z5670,Z1818,Z1818⟩,⟨(R u113 Z2720 113),Z6840,(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3615⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4002 u72 72),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1128,Z5272,Z1128,Z1128⟩,⟨Z2170,(R Z6028 u64 64),Z2170,Z2170⟩,⟨Z2992,Z7165,Z2992,Z2992⟩⟩,⟨⟨(R (R Z294 u72 72) u78 78),Z4394,(R (R Z294 u72 72) u78 78),(R (R Z294 u72 72) u78 78)⟩,⟨(R u28 Z1321 28),Z5410,(R u28 Z1321 28),(R u28 Z1321 28)⟩,⟨(R u45 Z2385 45),Z6370,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7504 u24 24),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R Z536 u12 12),Z4726,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u93 Z1498 93),(R Z5568 u120 120),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨Z2575,(R Z6672 u64 64),Z2575,Z2575⟩,⟨Z3399,(R Z7678 u24 24),Z3399,Z3399⟩⟩,⟨⟨Z933,(R Z4863 u72 72),Z933,Z933⟩,⟨(R u99 Z1854 99),Z5706,(R u99 Z1854 99),(R u99 Z1854 99)⟩,⟨(R Z2782 u120 120),(R Z6882 u64 64),(R Z2782 u120 120),(R Z2782 u120 120)⟩,Z3716⟩⟩,⟨⟨⟨Z88,(R Z4045 u72 72),Z88,Z88⟩,⟨Z1148,Z5306,Z1148,Z1148⟩,⟨(R Z2215 u35 35),Z6096,(R Z2215 u35 35),(R Z2215 u35 35)⟩,⟨Z3024,(R Z7230 u24 24),Z3024,Z3024⟩⟩,⟨⟨(R Z325 u39 39),Z4459,(R Z325 u39 39),(R Z325 u39 39)⟩,⟨(R u28 Z1362 28),Z5433,(R u28 Z1362 28),(R u28 Z1362 28)⟩,⟨Z2469,Z6428,Z2469,Z2469⟩,⟨Z3211,Z7543,Z3211,Z3211⟩⟩,⟨⟨(R u76 Z593 76),(R Z4786 u72 72),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u29 Z1569 29),Z5588,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 (R u99 Z2617 99) 113),Z6723,(R u113 (R u99 Z2617 99) 113),(R u113 (R u99 Z2617 99) 113)⟩,⟨Z3462,(R Z7762 u64 64),Z3462,Z3462⟩⟩,⟨⟨Z986,(R (R Z4894 u72 72) u120 120),Z986,Z986⟩,⟨(R u38 Z1937 38),(R Z5847 u120 120),(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨(R u103 Z2830 103),Z6946,(R u103 Z2830 103),(R u103 Z2830 103)⟩,Z3764⟩⟩,⟨⟨⟨Z141,Z4250,Z141,Z141⟩,⟨Z1183,Z5335,Z1183,Z1183⟩,⟨(R u44 Z2256 44),Z6180,(R u44 Z2256 44),(R u44 Z2256 44)⟩,⟨Z3045,Z7310,Z3045,Z3045⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z4562,(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨(R Z1409 u92 92),Z5489,(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u113 Z2507 113),(R Z6480 u24 24),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3293,(R Z7576 u24 24),Z3293,Z3293⟩⟩,⟨⟨(R (R Z748 u13 13) u16 16),(R (R Z4809 u72 72) u120 120),(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,⟨Z1752,Z5635,Z1752,Z1752⟩,⟨Z2668,Z6798,Z2668,Z2668⟩,⟨Z3527,Z7833,Z3527,Z3527⟩⟩,⟨⟨Z1021,Z5205,Z1021,Z1021⟩,⟨(R u103 (R u99 Z2020 99) 103),(R Z5865 u120 120),(R u103 (R u99 Z2020 99) 103),(R u103 (R u99 Z2020 99) 103)⟩,⟨(R u113 Z2927 113),(R Z7000 u64 64),(R u113 Z2927 113),(R u113 Z2927 113)⟩,Z3827⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3879,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u93 Z1082 93),Z5240,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u109 Z2110 109),Z5990,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2978,Z7093,Z2978,Z2978⟩⟩,⟨⟨(R u65 Z227 65),Z4342,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u29 Z1260 29),Z5376,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R u109 Z2322 109),Z6280,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3089,Z7390,Z3089,Z3089⟩⟩,⟨⟨(R u76 Z499 76),Z4690,(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R u93 Z1486 93),Z5520,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u49 Z2532 49),Z6610,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3351,(R (R Z7651 u24 24) u64 64),Z3351,Z3351⟩⟩,⟨⟨Z907,(R Z4835 u72 72),Z907,Z907⟩,⟨(R u44 Z1832 44),Z5691,(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R u38 Z2737 38),Z6857,(R u38 Z2737 38),(R u38 Z2737 38)⟩,Z3620⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4022 u72 72),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1136,Z5276,Z1136,Z1136⟩,⟨Z2182,Z6046,Z2182,Z2182⟩,⟨Z2996,Z7178,Z2996,Z2996⟩⟩,⟨⟨(R (R Z298 u78 78) u102 102),Z4415,(R (R Z298 u78 78) u102 102),(R (R Z298 u78 78) u102 102)⟩,⟨Z1341,(R Z5414 u120 120),Z1341,Z1341⟩,⟨(R u45 Z2398 45),Z6380,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨(R (R (R Z3181 u30 30) u46 46) u64 64),(R Z7509 u24 24),(R (R (R Z3181 u30 30) u46 46) u64 64),(R (R (R Z3181 u30 30) u46 46) u64 64)⟩⟩,⟨⟨(R u76 Z542 76),(R Z4770 u72 72),(R u76 Z542 76),(R u76 Z542 76)⟩,⟨(R u93 Z1535 93),Z5575,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u49 Z2586 49),Z6680,(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3420,(R (R Z7684 u24 24) u64 64),Z3420,Z3420⟩⟩,⟨⟨Z958,(R Z4867 u72 72),Z958,Z958⟩,⟨Z1863,Z5777,Z1863,Z1863⟩,⟨(R (R Z2786 u102 102) u120 120),Z6899,(R (R Z2786 u102 102) u120 120),(R (R Z2786 u102 102) u120 120)⟩,Z3729⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4194,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1167,Z5310,Z1167,Z1167⟩,⟨(R u99 Z2232 99),(R Z6122 u24 24),(R u99 Z2232 99),(R u99 Z2232 99)⟩,⟨Z3030,(R (R Z7237 u24 24) u64 64),Z3030,Z3030⟩⟩,⟨⟨(R u103 Z342 103),Z4475,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1375,Z5441,Z1375,Z1375⟩,⟨(R u80 Z2477 80),Z6440,(R u80 Z2477 80),(R u80 Z2477 80)⟩,⟨Z3237,Z7553,Z3237,Z3237⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z4794 u72 72),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1593 93),(R Z5594 u120 120),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨Z2645,(R Z6736 u24 24),Z2645,Z2645⟩,⟨Z3488,Z7803,Z3488,Z3488⟩⟩,⟨⟨Z992,(R (R Z4898 u72 72) u120 120),Z992,Z992⟩,⟨(R (R u38 Z1946 38) u46 46),Z5851,(R (R u38 Z1946 38) u46 46),(R (R u38 Z1946 38) u46 46)⟩,⟨(R Z2835 u120 120),Z6953,(R Z2835 u120 120),(R Z2835 u120 120)⟩,Z3774⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4262,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1191,Z5342,Z1191,Z1191⟩,⟨(R u44 (R Z2265 u12 12) 44),Z6196,(R u44 (R Z2265 u12 12) 44),(R u44 (R Z2265 u12 12) 44)⟩,⟨Z3049,Z7318,Z3049,Z3049⟩⟩,⟨⟨(R u1 Z415 1),Z4579,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u32 (R u28 Z1414 28) 32),Z5493,(R u32 (R u28 Z1414 28) 32),(R u32 (R u28 Z1414 28) 32)⟩,⟨(R u113 Z2512 113),(R Z6488 u24 24),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨(R (R Z3312 u96 96) u120 120),Z7594,(R (R Z3312 u96 96) u120 120),(R (R Z3312 u96 96) u120 120)⟩⟩,⟨⟨(R u80 (R u76 Z810 76) 80),(R Z4813 u72 72),(R u80 (R u76 Z810 76) 80),(R u80 (R u76 Z810 76) 80)⟩,⟨(R (R Z1759 u97 97) u102 102),Z5641,(R (R Z1759 u97 97) u102 102),(R (R Z1759 u97 97) u102 102)⟩,⟨(R Z2675 u120 120),(R Z6806 u24 24),(R Z2675 u120 120),(R Z2675 u120 120)⟩,⟨Z3536,(R Z7839 u64 64),Z3536,Z3536⟩⟩,⟨⟨Z1028,Z5215,Z1028,Z1028⟩,⟨Z2030,(R Z5869 u120 120),Z2030,Z2030⟩,⟨(R u113 Z2939 113),Z7014,(R u113 Z2939 113),(R u113 Z2939 113)⟩,Z3843⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3885,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1095,Z5245,Z1095,Z1095⟩,⟨(R u109 Z2122 109),Z6006,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2984,(R Z7113 u24 24),Z2984,Z2984⟩⟩,⟨⟨Z247,Z4358,Z247,Z247⟩,⟨(R u93 Z1287 93),Z5381,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u109 Z2326 109),(R Z6292 u64 64),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R (R Z3103 u92 92) u108 108),Z7491,(R (R Z3103 u92 92) u108 108),(R (R Z3103 u92 92) u108 108)⟩⟩,⟨⟨Z512,Z4702,Z512,Z512⟩,⟨(R u93 Z1490 93),Z5527,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u113 Z2552 113),(R Z6628 u64 64),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3357,(R Z7664 u24 24),Z3357,Z3357⟩⟩,⟨⟨Z922,(R Z4842 u72 72),Z922,Z922⟩,⟨(R u44 Z1836 44),Z5697,(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨Z2749,Z6861,Z2749,Z2749⟩,Z3639⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4031 u72 72),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1140,Z5296,Z1140,Z1140⟩,⟨(R Z2186 u108 108),Z6064,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3005,Z7207,Z3005,Z3005⟩⟩,⟨⟨Z303,Z4442,Z303,Z303⟩,⟨Z1353,Z5418,Z1353,Z1353⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6392,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3200,Z7525,Z3200,Z3200⟩⟩,⟨⟨(R u76 Z546 76),(R Z4777 u72 72),(R u76 Z546 76),(R u76 Z546 76)⟩,⟨(R u32 (R u29 Z1555 29) 32),Z5579,(R u32 (R u29 Z1555 29) 32),(R u32 (R u29 Z1555 29) 32)⟩,⟨(R u113 Z2603 113),(R Z6688 u64 64),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3428,Z7743,Z3428,Z3428⟩⟩,⟨⟨Z967,(R Z4886 u72 72),Z967,Z967⟩,⟨(R u109 (R u103 Z1911 103) 109),(R Z5784 u120 120),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2796,Z6907,Z2796,Z2796⟩,Z3735⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4214,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1172 u24 24),Z5315,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R u44 Z2243 44),Z6148,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨Z3034,Z7269,Z3034,Z3034⟩⟩,⟨⟨(R u103 Z346 103),Z4491,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1401,Z5449,Z1401,Z1401⟩,⟨(R u49 Z2491 49),(R Z6456 u24 24),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3246,Z7559,Z3246,Z3246⟩⟩,⟨⟨(R (R (R (R u14 (R Z694 u13 13) 14) u16 16) u30 30) u46 46),(R Z4798 u72 72),(R (R (R (R u14 (R Z694 u13 13) 14) u16 16) u30 30) u46 46),(R (R (R (R u14 (R Z694 u13 13) 14) u16 16) u30 30) u46 46)⟩,⟨(R (R u32 (R (R (R Z1630 u16 16) u24 24) u30 30) 32) u64 64),Z5610,(R (R u32 (R (R (R Z1630 u16 16) u24 24) u30 30) 32) u64 64),(R (R u32 (R (R (R Z1630 u16 16) u24 24) u30 30) 32) u64 64)⟩,⟨Z2649,(R Z6752 u24 24),Z2649,Z2649⟩,⟨Z3496,Z7809,Z3496,Z3496⟩⟩,⟨⟨Z999,(R Z4902 u72 72),Z999,Z999⟩,⟨(R u103 Z2007 103),Z5855,(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨Z2852,Z6963,Z2852,Z2852⟩,Z3797⟩⟩,⟨⟨⟨(R Z166 u12 12),Z4287,(R Z166 u12 12),(R Z166 u12 12)⟩,⟨Z1196,Z5349,Z1196,Z1196⟩,⟨(R u45 Z2303 45),Z6216,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R u44 Z3055 44),Z7324,(R u44 Z3055 44),(R u44 Z3055 44)⟩⟩,⟨⟨(R u65 Z447 65),Z4650,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u32 (R u28 Z1424 28) 32),(R Z5499 u120 120),(R u32 (R u28 Z1424 28) 32),(R u32 (R u28 Z1424 28) 32)⟩,⟨(R u113 Z2519 113),Z6546,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨(R (R Z3316 u96 96) u120 120),Z7609,(R (R Z3316 u96 96) u120 120),(R (R Z3316 u96 96) u120 120)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4820 u72 72),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R Z1763 u97 97) u102 102),Z5646,(R (R Z1763 u97 97) u102 102),(R (R Z1763 u97 97) u102 102)⟩,⟨(R Z2679 u120 120),(R Z6817 u64 64),(R Z2679 u120 120),(R Z2679 u120 120)⟩,⟨Z3585,Z7844,Z3585,Z3585⟩⟩,⟨⟨(R Z1037 u92 92),Z5219,(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨(R u38 Z2044 38),Z5956,(R u38 Z2044 38),(R u38 Z2044 38)⟩,⟨Z2958,Z7029,Z2958,Z2958⟩,Z3852⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3866,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1042,Z5229,Z1042,Z1042⟩,⟨Z2049,Z5968,Z2049,Z2049⟩,⟨Z2968,(R Z7067 u64 64),Z2968,Z2968⟩⟩,⟨⟨(R u76 Z182 76),Z4301,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨Z1228,Z5357,Z1228,Z1228⟩,⟨(R u109 Z2315 109),Z6244,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u44 Z3066 44),(R (R Z7342 u24 24) u64 64),(R u44 Z3066 44),(R u44 Z3066 44)⟩⟩,⟨⟨(R u14 Z466 14),Z4666,(R u14 Z466 14),(R u14 Z466 14)⟩,⟨(R u29 Z1473 29),Z5508,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u49 Z2525 49),Z6560,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3323,Z7625,Z3323,Z3323⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4825 u72 72),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u103 (R u99 Z1808 99) 103),Z5667,(R u103 (R u99 Z1808 99) 103),(R u103 (R u99 Z1808 99) 103)⟩,⟨(R u113 Z2713 113),(R Z6825 u24 24),(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3596,(R Z7851 u64 64),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z3986 u72 72),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1124,Z5255,Z1124,Z1124⟩,⟨(R u44 Z2151 44),Z6020,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨Z2989,Z7150,Z2989,Z2989⟩⟩,⟨⟨(R u38 Z263 38),Z4374,(R u38 Z263 38),(R u38 Z263 38)⟩,⟨Z1307,Z5405,Z1307,Z1307⟩,⟨(R (R Z2381 u78 78) u102 102),(R Z6356 u24 24),(R (R Z2381 u78 78) u102 102),(R (R Z2381 u78 78) u102 102)⟩,⟨(R u45 (R u29 Z3125 29) 45),Z7499,(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨(R Z533 u12 12),(R Z4718 u120 120),(R Z533 u12 12),(R Z533 u12 12)⟩,⟨(R u93 Z1495 93),Z5545,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u113 Z2557 113),Z6668,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3386,(R Z7675 u24 24),Z3386,Z3386⟩⟩,⟨⟨Z930,(R Z4848 u72 72),Z930,Z930⟩,⟨(R u99 Z1848 99),(R Z5702 u120 120),(R u99 Z1848 99),(R u99 Z1848 99)⟩,⟨Z2769,Z6876,Z2769,Z2769⟩,Z3679⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4039 u72 72),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1145,(R Z5303 u120 120),Z1145,Z1145⟩,⟨(R u44 Z2193 44),Z6082,(R u44 Z2193 44),(R u44 Z2193 44)⟩,⟨Z3021,Z7217,Z3021,Z3021⟩⟩,⟨⟨Z321,(R Z4453 u120 120),Z321,Z321⟩,⟨Z1358,Z5428,Z1358,Z1358⟩,⟨(R u109 Z2424 109),Z6412,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3207,Z7540,Z3207,Z3207⟩⟩,⟨⟨Z557,(R Z4783 u72 72),Z557,Z557⟩,⟨(R u29 Z1566 29),Z5584,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2614 113),(R Z6708 u64 64),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3456,(R Z7758 u64 64),Z3456,Z3456⟩⟩,⟨⟨Z980,(R Z4891 u72 72),Z980,Z980⟩,⟨(R u38 Z1928 38),Z5842,(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨(R u103 Z2827 103),Z6922,(R u103 Z2827 103),(R u103 Z2827 103)⟩,Z3761⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4239 u120 120),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1179,Z5325,Z1179,Z1179⟩,⟨(R u44 Z2250 44),(R Z6168 u64 64),(R u44 Z2250 44),(R u44 Z2250 44)⟩,⟨Z3042,(R Z7291 u64 64),Z3042,Z3042⟩⟩,⟨⟨Z366,Z4503,Z366,Z366⟩,⟨Z1406,Z5471,Z1406,Z1406⟩,⟨(R u49 Z2497 49),(R Z6474 u24 24),(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3261,(R Z7570 u24 24),Z3261,Z3261⟩⟩,⟨⟨Z742,(R Z4806 u72 72),Z742,Z742⟩,⟨(R u38 Z1723 38),Z5616,(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨Z2654,(R Z6778 u64 64),Z2654,Z2654⟩,⟨Z3505,Z7815,Z3505,Z3505⟩⟩,⟨⟨Z1016,Z5201,Z1016,Z1016⟩,⟨(R u103 (R u99 Z2015 99) 103),Z5861,(R u103 (R u99 Z2015 99) 103),(R u103 (R u99 Z2015 99) 103)⟩,⟨(R (R Z2866 u24 24) u64 64),(R Z6978 u24 24),(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩,Z3821⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3875,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u93 Z1070 93),Z5234,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R (R (R Z2082 u72 72) u102 102) u120 120),Z5980,(R (R (R Z2082 u72 72) u102 102) u120 120),(R (R (R Z2082 u72 72) u102 102) u120 120)⟩,⟨Z2973,Z7087,Z2973,Z2973⟩⟩,⟨⟨(R u1 Z195 1),Z4314,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R (R (R Z1253 u72 72) u96 96) u120 120),Z5361,(R (R (R Z1253 u72 72) u96 96) u120 120),(R (R (R Z1253 u72 72) u96 96) u120 120)⟩,⟨(R u109 Z2319 109),Z6270,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3079,(R Z7376 u64 64),Z3079,Z3079⟩⟩,⟨⟨(R u76 Z488 76),Z4682,(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u30 30),(R Z5517 u120 120),(R (R u29 (R Z1483 u13 13) 29) u30 30),(R (R u29 (R Z1483 u13 13) 29) u30 30)⟩,⟨(R u49 Z2529 49),(R Z6568 u64 64),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3335,(R Z7646 u24 24),Z3335,Z3335⟩⟩,⟨⟨Z904,(R Z4832 u72 72),Z904,Z904⟩,⟨(R u44 Z1829 44),Z5671,(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨(R u113 Z2726 113),Z6842,(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z3617⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4009 u72 72),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1133,(R Z5273 u120 120),Z1133,Z1133⟩,⟨Z2171,Z6030,Z2171,Z2171⟩,⟨Z2993,(R Z7172 u64 64),Z2993,Z2993⟩⟩,⟨⟨(R (R (R Z295 u72 72) u78 78) u102 102),Z4395,(R (R (R Z295 u72 72) u78 78) u102 102),(R (R (R Z295 u72 72) u78 78) u102 102)⟩,⟨(R u28 Z1322 28),Z5411,(R u28 Z1322 28),(R u28 Z1322 28)⟩,⟨(R u45 Z2386 45),Z6371,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7506 u24 24),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R Z537 u12 12),Z4730,(R Z537 u12 12),(R Z537 u12 12)⟩,⟨(R u93 Z1499 93),Z5569,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u49 Z2576 49),Z6674,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3413,(R Z7679 u24 24),Z3413,Z3413⟩⟩,⟨⟨Z934,(R (R Z4864 u72 72) u120 120),Z934,Z934⟩,⟨Z1856,Z5773,Z1856,Z1856⟩,⟨(R (R Z2783 u102 102) u120 120),(R Z6883 u64 64),(R (R Z2783 u102 102) u120 120),(R (R Z2783 u102 102) u120 120)⟩,Z3718⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4046 u72 72),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1160,(R Z5307 u120 120),Z1160,Z1160⟩,⟨(R u99 Z2229 99),(R Z6100 u64 64),(R u99 Z2229 99),(R u99 Z2229 99)⟩,⟨Z3026,(R Z7232 u24 24),Z3026,Z3026⟩⟩,⟨⟨(R Z326 u39 39),Z4462,(R Z326 u39 39),(R Z326 u39 39)⟩,⟨(R u28 Z1368 28),Z5436,(R u28 Z1368 28),(R u28 Z1368 28)⟩,⟨(R u80 Z2471 80),Z6430,(R u80 Z2471 80),(R u80 Z2471 80)⟩,⟨(R Z3233 u64 64),Z7544,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u80 (R u76 Z596 76) 80),(R Z4787 u72 72),(R u80 (R u76 Z596 76) 80),(R u80 (R u76 Z596 76) 80)⟩,⟨(R u93 Z1590 93),Z5591,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2628,Z6726,Z2628,Z2628⟩,⟨Z3464,(R Z7765 u64 64),Z3464,Z3464⟩⟩,⟨⟨Z988,(R Z4895 u72 72),Z988,Z988⟩,⟨(R u38 Z1940 38),(R Z5848 u120 120),(R u38 Z1940 38),(R u38 Z1940 38)⟩,⟨Z2831,(R Z6947 u24 24),Z2831,Z2831⟩,Z3767⟩⟩,⟨⟨⟨Z153,Z4254,Z153,Z153⟩,⟨Z1184,(R Z5336 u120 120),Z1184,Z1184⟩,⟨(R u44 Z2259 44),Z6184,(R u44 Z2259 44),(R u44 Z2259 44)⟩,⟨Z3046,Z7312,Z3046,Z3046⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z4563,(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨(R Z1410 u92 92),(R Z5490 u120 120),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u113 Z2508 113),(R Z6482 u24 24),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3296,(R (R Z7577 u24 24) u64 64),Z3296,Z3296⟩⟩,⟨⟨(R u80 Z755 80),(R Z4810 u72 72),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨Z1753,Z5636,Z1753,Z1753⟩,⟨Z2669,Z6800,Z2669,Z2669⟩,⟨Z3528,Z7834,Z3528,Z3528⟩⟩,⟨⟨Z1022,Z5206,Z1022,Z1022⟩,⟨(R u103 (R u99 Z2021 99) 103),Z5866,(R u103 (R u99 Z2021 99) 103),(R u103 (R u99 Z2021 99) 103)⟩,⟨(R u113 Z2928 113),Z7010,(R u113 Z2928 113),(R u113 Z2928 113)⟩,Z3829⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3880,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u93 Z1083 93),Z5242,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u109 Z2115 109),Z5992,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2979,(R Z7095 u24 24),Z2979,Z2979⟩⟩,⟨⟨(R u65 Z232 65),Z4346,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u29 Z1261 29),(R Z5378 u120 120),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R u109 Z2323 109),Z6284,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R Z3099 u108 108),(R Z7391 u64 64),(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨(R u76 Z500 76),(R Z4694 u120 120),(R u76 Z500 76),(R u76 Z500 76)⟩,⟨(R u93 Z1487 93),Z5522,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u113 Z2549 113),Z6612,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3352,(R Z7661 u24 24),Z3352,Z3352⟩⟩,⟨⟨Z908,(R Z4836 u72 72),Z908,Z908⟩,⟨(R u44 Z1833 44),Z5692,(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R u38 Z2742 38),Z6858,(R u38 Z2742 38),(R u38 Z2742 38)⟩,Z3632⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4025 u72 72),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1137,Z5293,Z1137,Z1137⟩,⟨(R Z2183 u108 108),Z6052,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z2997,Z7202,Z2997,Z2997⟩⟩,⟨⟨(R (R (R Z299 u72 72) u78 78) u102 102),Z4418,(R (R (R Z299 u72 72) u78 78) u102 102),(R (R (R Z299 u72 72) u78 78) u102 102)⟩,⟨Z1342,Z5415,Z1342,Z1342⟩,⟨(R u109 Z2409 109),Z6382,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨(R (R (R Z3182 u30 30) u46 46) u64 64),(R Z7510 u24 24),(R (R (R Z3182 u30 30) u46 46) u64 64),(R (R (R Z3182 u30 30) u46 46) u64 64)⟩⟩,⟨⟨(R u76 Z543 76),(R Z4771 u72 72),(R u76 Z543 76),(R u76 Z543 76)⟩,⟨(R (R Z1552 u78 78) u96 96),Z5576,(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨(R u49 Z2588 49),Z6682,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3422,(R (R Z7686 u24 24) u64 64),Z3422,Z3422⟩⟩,⟨⟨Z959,(R Z4883 u72 72),Z959,Z959⟩,⟨(R Z1870 u108 108),Z5780,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨Z2787,(R Z6900 u64 64),Z2787,Z2787⟩,Z3730⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4198,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z1169 u24 24),Z5311,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R u99 Z2233 99),Z6132,(R u99 Z2233 99),(R u99 Z2233 99)⟩,⟨Z3031,Z7249,Z3031,Z3031⟩⟩,⟨⟨Z343,Z4486,Z343,Z343⟩,⟨Z1376,Z5442,Z1376,Z1376⟩,⟨(R u80 Z2481 80),Z6444,(R u80 Z2481 80),(R u80 Z2481 80)⟩,⟨Z3242,Z7554,Z3242,Z3242⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4795 u72 72) u120 120),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1594 93),Z5595,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨Z2646,Z6740,Z2646,Z2646⟩,⟨Z3489,Z7805,Z3489,Z3489⟩⟩,⟨⟨Z993,(R (R Z4899 u72 72) u120 120),Z993,Z993⟩,⟨(R (R u38 Z1948 38) u46 46),Z5852,(R (R u38 Z1948 38) u46 46),(R (R u38 Z1948 38) u46 46)⟩,⟨Z2841,Z6957,Z2841,Z2841⟩,Z3793⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4266,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1192,Z5345,Z1192,Z1192⟩,⟨(R u44 (R Z2266 u12 12) 44),Z6210,(R u44 (R Z2266 u12 12) 44),(R u44 (R Z2266 u12 12) 44)⟩,⟨Z3050,(R Z7319 u64 64),Z3050,Z3050⟩⟩,⟨⟨(R u65 Z434 65),Z4582,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u28 Z1415 28),(R Z5495 u120 120),(R u28 Z1415 28),(R u28 Z1415 28)⟩,⟨(R u113 Z2514 113),(R (R Z6490 u24 24) u64 64),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨(R Z3313 u96 96),(R Z7596 u64 64),(R Z3313 u96 96),(R Z3313 u96 96)⟩⟩,⟨⟨(R (R u80 (R (R Z827 u72 72) u78 78) 80) u96 96),(R Z4814 u72 72),(R (R u80 (R (R Z827 u72 72) u78 78) 80) u96 96),(R (R u80 (R (R Z827 u72 72) u78 78) 80) u96 96)⟩,⟨(R (R Z1760 u97 97) u102 102),(R Z5643 u120 120),(R (R Z1760 u97 97) u102 102),(R (R Z1760 u97 97) u102 102)⟩,⟨(R Z2676 u120 120),Z6810,(R Z2676 u120 120),(R Z2676 u120 120)⟩,⟨Z3540,Z7840,Z3540,Z3540⟩⟩,⟨⟨Z1031,Z5216,Z1031,Z1031⟩,⟨(R u38 Z2041 38),(R Z5870 u120 120),(R u38 Z2041 38),(R u38 Z2041 38)⟩,⟨Z2942,(R Z7015 u64 64),Z2942,Z2942⟩,Z3847⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u97 97),Z3886,(R (R u65 Z34 65) u97 97),(R (R u65 Z34 65) u97 97)⟩,⟨Z1105,Z5246,Z1105,Z1105⟩,⟨(R u109 Z2128 109),Z6008,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2985,(R (R Z7117 u24 24) u64 64),Z2985,Z2985⟩⟩,⟨⟨(R u14 Z249 14),Z4362,(R u14 Z249 14),(R u14 Z249 14)⟩,⟨(R u93 Z1292 93),(R Z5399 u120 120),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u109 Z2328 109),Z6350,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R (R Z3104 u92 92) u108 108),Z7493,(R (R Z3104 u92 92) u108 108),(R (R Z3104 u92 92) u108 108)⟩⟩,⟨⟨Z524,Z4706,Z524,Z524⟩,⟨(R u93 Z1491 93),(R Z5528 u120 120),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u113 Z2553 113),Z6654,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3359,(R Z7665 u24 24),Z3359,Z3359⟩⟩,⟨⟨Z923,(R Z4844 u72 72),Z923,Z923⟩,⟨Z1837,(R Z5698 u120 120),Z1837,Z1837⟩,⟨(R u38 Z2750 38),(R Z6862 u64 64),(R u38 Z2750 38),(R u38 Z2750 38)⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4033 u72 72) u120 120),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1141,Z5297,Z1141,Z1141⟩,⟨Z2187,Z6070,Z2187,Z2187⟩,⟨Z3006,Z7209,Z3006,Z3006⟩⟩,⟨⟨Z305,Z4443,Z305,Z305⟩,⟨(R Z1354 u92 92),Z5419,(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u109 Z2420 109),Z6396,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3201,Z7527,Z3201,Z3201⟩⟩,⟨⟨(R u76 Z548 76),(R Z4778 u72 72),(R u76 Z548 76),(R u76 Z548 76)⟩,⟨(R u32 (R u29 Z1556 29) 32),Z5580,(R u32 (R u29 Z1556 29) 32),(R u32 (R u29 Z1556 29) 32)⟩,⟨(R u113 (R u99 Z2604 99) 113),Z6692,(R u113 (R u99 Z2604 99) 113),(R u113 (R u99 Z2604 99) 113)⟩,⟨Z3430,Z7745,Z3430,Z3430⟩⟩,⟨⟨Z969,(R Z4887 u72 72),Z969,Z969⟩,⟨(R u109 (R u103 Z1912 103) 109),(R Z5785 u120 120),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2802,Z6909,Z2802,Z2802⟩,Z3741⟩⟩,⟨⟨⟨(R u99 (R u65 Z118 65) 99),Z4215,(R u99 (R u65 Z118 65) 99),(R u99 (R u65 Z118 65) 99)⟩,⟨(R Z1173 u24 24),Z5317,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R u44 Z2244 44),Z6150,(R u44 Z2244 44),(R u44 Z2244 44)⟩,⟨Z3035,(R Z7271 u64 64),Z3035,Z3035⟩⟩,⟨⟨(R Z347 u72 72),Z4494,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1402,Z5452,Z1402,Z1402⟩,⟨(R u49 Z2492 49),(R Z6462 u24 24),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3255,(R Z7560 u64 64),Z3255,Z3255⟩⟩,⟨⟨(R (R (R (R u14 (R Z695 u13 13) 14) u16 16) u30 30) u46 46),(R Z4799 u72 72),(R (R (R (R u14 (R Z695 u13 13) 14) u16 16) u30 30) u46 46),(R (R (R (R u14 (R Z695 u13 13) 14) u16 16) u30 30) u46 46)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5611,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2650,Z6759,Z2650,Z2650⟩,⟨Z3498,Z7810,Z3498,Z3498⟩⟩,⟨⟨(R u28 Z1003 28),(R Z4903 u72 72),(R u28 Z1003 28),(R u28 Z1003 28)⟩,⟨(R u103 (R u99 Z2008 99) 103),Z5856,(R u103 (R u99 Z2008 99) 103),(R u103 (R u99 Z2008 99) 103)⟩,⟨(R (R Z2862 u24 24) u64 64),(R Z6972 u24 24),(R (R Z2862 u24 24) u64 64),(R (R Z2862 u24 24) u64 64)⟩,Z3799⟩⟩,⟨⟨⟨(R Z167 u12 12),Z4294,(R Z167 u12 12),(R Z167 u12 12)⟩,⟨Z1197,Z5350,Z1197,Z1197⟩,⟨(R u45 Z2304 45),Z6224,(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨(R u28 Z3056 28),(R Z7333 u24 24),(R u28 Z3056 28),(R u28 Z3056 28)⟩⟩,⟨⟨(R u65 Z452 65),Z4651,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u32 (R u28 Z1426 28) 32),Z5500,(R u32 (R u28 Z1426 28) 32),(R u32 (R u28 Z1426 28) 32)⟩,⟨(R u113 (R Z2521 u97 97) 113),Z6548,(R u113 (R Z2521 u97 97) 113),(R u113 (R Z2521 u97 97) 113)⟩,⟨Z3317,Z7610,Z3317,Z3317⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4821 u72 72),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u103 (R u99 Z1796 99) 103),(R Z5647 u120 120),(R u103 (R u99 Z1796 99) 103),(R u103 (R u99 Z1796 99) 103)⟩,⟨(R Z2680 u120 120),(R Z6819 u24 24),(R Z2680 u120 120),(R Z2680 u120 120)⟩,⟨Z3586,(R Z7845 u64 64),Z3586,Z3586⟩⟩,⟨⟨Z1038,Z5220,Z1038,Z1038⟩,⟨(R u38 Z2045 38),Z5958,(R u38 Z2045 38),(R u38 Z2045 38)⟩,⟨Z2959,Z7039,Z2959,Z2959⟩,Z3854⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34401 ok34401)
