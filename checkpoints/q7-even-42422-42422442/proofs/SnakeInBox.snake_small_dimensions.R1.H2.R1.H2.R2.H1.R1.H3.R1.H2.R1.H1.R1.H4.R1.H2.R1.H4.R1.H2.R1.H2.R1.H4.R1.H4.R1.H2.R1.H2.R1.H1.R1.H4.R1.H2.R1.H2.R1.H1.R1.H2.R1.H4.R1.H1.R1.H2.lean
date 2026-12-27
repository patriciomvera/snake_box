import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1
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
private def s12523 : Store4 := (node (node (node (node (node (lf 57349) (lf 499765) (lf 3391797) (lf 7822284278442500816950)) (node (lf 10182981059645553156100) (lf 114362699792580) (lf 900827138327379996) (lf 1108015258624950280)) (node (lf 8486322021408760414342) (lf 106994141370981130044981282) (lf 819749700382408748) (lf 1153030369411907652)) (node (lf 1482805) (lf 7449944145) (lf 864776896805077020) (lf 1482805))) (node (node (lf 2483134469) (lf 11806208975238779568160) (lf 3391821) (lf 900825487046672448)) (node (lf 7822230218758660702340) (lf 1062963875027648652) (lf 900827139937992756) (lf 140748628738080)) (node (lf 128104984289445) (lf 7047258149) (lf 918834389742878774) (lf 9076870070726705397868)) (node (lf 9002857885867424645268) (lf 135805928259766) (lf 819747497601056808) (lf 9002857885867424645268))) (node (node (lf 1188989884648439812) (lf 117111747289221) (lf 3408241) (lf 112156629188684)) (node (lf 103364630315148) (lf 5704933445) (lf 109964249710664) (lf 1153022670682914852)) (node (lf 11068532857727317475340) (lf 16040927463) (lf 112160387366988) (lf 11068532857727317475340)) (node (lf 106115288719541) (lf 208914994659388) (lf 7822239236948668891180) (lf 106115288719541))) (node (node (lf 11611119757) (lf 5436416071) (lf 3408255) (lf 140748628738056)) (node (lf 88255274414894044026257412) (lf 189122443116616) (lf 819740904289386524) (lf 140750777352262)) (node (lf 15973351594) (lf 1049465172316979368) (lf 7084360458003596869660) (lf 15973351594)) (node (lf 7084382990303170461848) (lf 3195149) (lf 819754094670823476) (lf 7084382990303170461848)))) (node (node (node (lf 1597573) (lf 12953559221) (lf 3359035) (lf 7822338321638029361206)) (node (lf 99516339626131) (lf 1679437) (lf 107212853477404) (lf 1153022669072302092)) (node (lf 57727112241189) (lf 1876163) (lf 954857689203769388) (lf 1153051260133146692)) (node (lf 93091568025198314593337364) (lf 202317388120144) (lf 900805693824106524) (lf 93091568025198314593337364))) (node (node (lf 13221601413) (lf 106115490054320) (lf 3359067) (lf 918839885556187200)) (node (lf 1499289) (lf 7449747471) (lf 954870335600754742) (lf 140749836845088)) (node (lf 8560118009301034123428) (lf 15906709733) (lf 918839887301017664) (lf 1153055660998295662)) (node (lf 11437512784544503578662) (lf 16577798329) (lf 7527172394363048755240) (lf 11437512784544503578662))) (node (node (lf 1188989886728839172) (lf 8412670170696942895236) (lf 3449251) (lf 140746883694600)) (node (lf 103364630315148) (lf 64327135043605) (lf 112163272966220) (lf 9076861023945032040484)) (node (lf 97318390243469) (lf 16577847527) (lf 10201579616) (lf 97318390243469)) (node (lf 12953526455) (lf 210015244697662) (lf 7822284272944942678060) (lf 12953526455))) (node (node (lf 112711552966797) (lf 5436416069) (lf 3539327) (lf 17181310984)) (node (lf 6641602578041397330052) (lf 6510321741) (lf 954848893110747164) (lf 1108015262517346412)) (node (lf 12953460909) (lf 893005) (lf 810733700605444124) (lf 12953460909)) (node (lf 417835) (lf 3391773) (lf 7822284277342989189172) (lf 417835)))) (node (node (node (lf 1204363) (lf 12685058205) (lf 3408193) (lf 954863182332723254)) (node (lf 117108525703317) (lf 100344237589254090412032012) (lf 107213658783784) (lf 140749836845070)) (node (lf 31338833158153) (lf 1990891) (lf 864790094702706740) (lf 9076861042636729712710)) (node (lf 101716973625493) (lf 16443662549) (lf 918820094346887196) (lf 101716973625493))) (node (node (lf 1006706695) (lf 565315) (lf 3473761) (lf 105561572769856)) (node (lf 12349284500) (lf 663629) (lf 900825483422752832) (lf 140751447654432)) (node (lf 1417387) (lf 15906676901) (lf 105563317846080) (lf 1417387)) (node (lf 16577388711) (lf 17248886969) (lf 918826689403387944) (lf 16577388711))) (node (node (lf 42334217805837) (lf 126457260597442) (lf 3391869) (lf 108856349032456)) (node (lf 1351843) (lf 16376307860) (lf 116561319559252) (lf 1153022670817132582)) (node (lf 8707709976289488486564) (lf 16577781927) (lf 756690507761254428) (lf 8707709976289488486564)) (node (lf 106115288703129) (lf 3187075) (lf 900814489917128748) (lf 106115288703129))) (node (node (lf 1704076) (lf 57729259970569) (lf 109964250251336) (lf 1044942872669356040)) (node (lf 8412526040113556504708) (lf 761941) (lf 819747501359153192) (lf 1153030368606601272)) (node (lf 1581233) (lf 130307833233580) (lf 7379517370382741323804) (lf 1581233)) (node (lf 1466539) (lf 3195173) (lf 900818889976905780) (lf 1466539)))) (node (node (node (lf 1089541) (lf 8523341879) (lf 3178821) (lf 7527172407557188288576)) (node (lf 99516339626117) (lf 130306155323589) (lf 954870334929666092) (lf 9076861015148939018260)) (node (lf 128104447402149) (lf 8929278100447367282850) (lf 98966247833652) (lf 1153051260938453072)) (node (lf 6936804533563976614036) (lf 16443416757) (lf 85770363387932) (lf 6936804533563976614036))) (node (node (lf 1368199) (lf 97926681079912863791333380) (lf 3162467) (lf 109957605933128)) (node (lf 85837127663781805736280084) (lf 6510223433) (lf 107215269396544) (lf 1153012775078117412)) (node (lf 1417261) (lf 7449944167) (lf 109961364111432) (lf 1417261)) (node (lf 31339772813353) (lf 135256306679992) (lf 7527082324569524437036) (lf 31339772813353))) (node (node (lf 13758472331) (lf 1646665) (lf 3506557) (lf 891802890870751240)) (node (lf 1351717) (lf 6510272597) (lf 13087260768) (lf 140749837828152)) (node (lf 8707709976289488437388) (lf 15638257833) (lf 7822194192156302082076) (lf 8707709976289488437388)) (node (lf 106115288604825) (lf 3178761) (lf 954857687458938924) (lf 106115288604825))) (node (node (lf 1466515) (lf 128106595147973) (lf 878294296783290396) (lf 1044943972181000200)) (node (lf 12282306727) (lf 761885) (lf 92369177985064) (lf 1153051259327840312)) (node (lf 3691421747) (lf 8523735143) (lf 819740900531290140) (lf 3691421747)) (node (lf 4362575901) (lf 3162407) (lf 954862082821095476) (lf 4362575901))))) (node (node (node (node (lf 155653) (lf 4094009373) (lf 3424565) (lf 864791190456238134)) (node (lf 86321931657363) (lf 127556839325892) (lf 918841536836894748) (lf 140753326931976)) (node (lf 1384489) (lf 1892581) (lf 864785696656195628) (lf 1153035866970128452)) (node (lf 64325255864357) (lf 202317522370664) (lf 864776898818342940) (lf 64325255864357))) (node (node (lf 4630814725) (lf 1441187619047702560) (lf 3457357) (lf 7822338327135587500096)) (node (lf 7822230220957683957892) (lf 129756131000460) (lf 918841538447507508) (lf 129754184122400)) (node (lf 128105521160357) (lf 7852564549) (lf 954863186761908278) (lf 9076897092324469669996)) (node (lf 1499191) (lf 17249001717) (lf 7527136365566029725736) (lf 1499191))) (node (node (lf 9740205152082650513412) (lf 8412670172896167502018) (lf 3457393) (lf 112158642454604)) (node (lf 10537304204) (lf 7852433477) (lf 109964249792584) (lf 1153029267752779812)) (node (lf 11068532865973856010252) (lf 16577798375) (lf 112160387612748) (lf 11068532865973856010252)) (node (lf 101717107974313) (lf 208914457788476) (lf 819749696624312364) (lf 101717107974313))) (node (node (lf 13758603405) (lf 7047028807) (lf 3441023) (lf 107763951239176)) (node (lf 99517413531813) (lf 761931) (lf 864776900563173404) (lf 140751448440912)) (node (lf 15973351590) (lf 16040960235) (lf 7379508363183486566428) (lf 15973351590)) (node (lf 516157) (lf 3244301) (lf 819754096684089396) (lf 516157)))) (node (node (node (lf 1138823) (lf 12953559213) (lf 3522875) (lf 918834385313693750)) (node (lf 117108525670547) (lf 44535388872717) (lf 107212853723164) (lf 1153030365653811212)) (node (lf 31338833174537) (lf 1990887) (lf 94568201240620) (lf 8781587036667273412678)) (node (lf 101716973740197) (lf 2007157) (lf 7822338307344378200092) (lf 101716973740197))) (node (node (lf 11074183301) (lf 140750441906360) (lf 3318163) (lf 954868679890862144)) (node (lf 1499283) (lf 7449665551) (lf 107214598225974) (lf 891820483057057824)) (node (lf 1044931881915957412) (lf 16443580645) (lf 954868684320047168) (lf 1044931881915957412)) (node (lf 101717107957927) (lf 17248985321) (lf 7822320299542938452008) (lf 101717107957927))) (node (node (lf 1006739467) (lf 8412670172895966150788) (lf 3187075) (lf 17179983880)) (node (lf 53330676293661) (lf 134704470204565) (lf 112161125564492) (lf 1153051257985663012)) (node (lf 103915460010125) (lf 16040911047) (lf 7084306414808068325404) (lf 103915460010125)) (node (lf 12416639145) (lf 210015244632126) (lf 864785692227010604) (lf 12416639145))) (node (node (lf 7527046286980775231620) (lf 44535120437257) (lf 107212853936156) (lf 882806686598234120)) (node (lf 8412526040113757855906) (lf 794717) (lf 85772108218396) (lf 140753327489132)) (node (lf 1450157) (lf 892973) (lf 810733701276532764) (lf 1450157)) (node (lf 11584834534455200006170) (lf 3473693) (lf 864790090273521716) (lf 11584834534455200006170)))) (node (node (node (lf 1597579) (lf 12684992669) (lf 3506497) (lf 954863185017077814)) (node (lf 99516071190661) (lf 100344827885064449117683724) (lf 878300894926897196) (lf 1108015258624950286)) (node (lf 57727112224777) (lf 1925315) (lf 918833290231250996) (lf 1153052359779008582)) (node (lf 134702591025301) (lf 16443662517) (lf 954848888681562140) (lf 134702591025301))) (node (node (lf 2617319431) (lf 1614019) (lf 3490145) (lf 918844281589432392)) (node (lf 237595) (lf 663625) (lf 900827140743299136) (lf 140753326932000)) (node (lf 15772000427) (lf 16443547845) (lf 918844285347528776) (lf 15772000427)) (node (lf 1107986675685277862) (lf 140753999134952) (lf 954855485751328808) (lf 1107986675685277862))) (node (node (lf 9887797121270128132100) (lf 109964519030918) (lf 3416479) (lf 17180131336)) (node (lf 1368227) (lf 134154714382484) (lf 116561319805012) (lf 1153030367398641702)) (node (lf 8707655931444491223180) (lf 15503777959) (lf 6641602571436743295004) (lf 8707655931444491223180)) (node (lf 12953526453) (lf 3482023) (lf 7822338316140471222316) (lf 12953526453))) (node (node (lf 13960085644) (lf 5436416009) (lf 112163273506892) (lf 1098986069003108360)) (node (lf 1368103) (lf 6241820701) (lf 864783497632940072) (lf 1153035866164822072)) (node (lf 12953460909) (lf 130307833036972) (lf 7527091322972686172188) (lf 12953460909)) (node (lf 12617924778) (lf 3227941) (lf 7822338320538517733428) (lf 12617924778)))) (node (node (node (lf 872488965) (lf 1581121) (lf 3195205) (lf 7822320312737077985344)) (node (lf 117108525670533) (lf 114912724033677) (lf 107213927219244) (lf 828752495148040224)) (node (lf 101716705222823) (lf 1876069) (lf 98966248079412) (lf 9076870055333542608976)) (node (lf 9002857885867424759972) (lf 1103514964915290292) (lf 85770363469852) (lf 9002857885867424759972))) (node (node (lf 1630343) (lf 97926681115941660810297348) (lf 3309929) (lf 109959619280968)) (node (lf 85837127663781805736280076) (lf 14027432137) (lf 107215269642304) (lf 1044931881579905060)) (node (lf 24741897609229) (lf 7047274535) (lf 109961364357192) (lf 24741897609229)) (node (lf 35737953558569) (lf 140753999036600) (lf 810742496698466348) (lf 35737953558569))) (node (node (lf 10537246853) (lf 4899528773) (lf 3539325) (lf 140748494503944)) (node (lf 29140078370853) (lf 5839167561) (lf 756690509506084892) (lf 891820490170613828)) (node (lf 11879669927) (lf 15638241481) (lf 774704903586414620) (lf 11879669927)) (node (lf 12953526441) (lf 3211529) (lf 94564443144236) (lf 12953526441))) (node (node (lf 1220629) (lf 128107132035271) (lf 878300893853155356) (lf 140750776483848)) (node (lf 11342766215) (lf 6510223393) (lf 92369178066984) (lf 1153052358839484472)) (node (lf 12282405043) (lf 1040495) (lf 819740902544556060) (lf 12282405043)) (node (lf 532541) (lf 3309863) (lf 954862085505450036) (lf 532541))))) (node (node (node (node (lf 1106053) (lf 499757) (lf 3424567) (lf 864791192469504054)) (node (lf 99516071190675) (lf 127557309112518) (lf 954870333855924252) (lf 140753461166088)) (node (lf 31338833174565) (lf 1925349) (lf 900814493675225132) (lf 1153049061109858372)) (node (lf 64325255864341) (lf 202317522370640) (lf 7822320292945868685340) (lf 64325255864341))) (node (node (lf 10000375941) (lf 1441187619047669792) (lf 3490125) (lf 918839882871832640)) (node (lf 1253523) (lf 7449747527) (lf 107214464090164) (lf 134152230699040)) (node (lf 128105521225897) (lf 7852564517) (lf 100065759461430) (lf 1153055660864077932)) (node (lf 65424767508519) (lf 16577896681) (lf 7822284270745919422504) (lf 65424767508519))) (node (node (lf 9740205152082650513412) (lf 7822338331541218279556) (lf 3482023) (lf 112158642536524)) (node (lf 12617752724) (lf 5704818709) (lf 109964250038344) (lf 1153030367264423972)) (node (lf 130303739125925) (lf 15638257863) (lf 116558434123860) (lf 130303739125925)) (node (lf 12416639157) (lf 1711431637323710524) (lf 819749698637578284) (lf 12416639157))) (node (node (lf 13758734477) (lf 4899528713) (lf 3473791) (lf 108863462883336)) (node (lf 99517145063557) (lf 1558296054108602394) (lf 900805697582202908) (lf 140753059053672)) (node (lf 15973302438) (lf 1941613) (lf 7527082315773431414812) (lf 15973302438)) (node (lf 499755) (lf 3277077) (lf 7379562419573154644020) (lf 499755)))) (node (node (node (lf 1204359) (lf 12953559197) (lf 3350935) (lf 918834385984782390)) (node (lf 86321931657349) (lf 59928551661581) (lf 900827139132686376) (lf 9076861010750892507148)) (node (lf 57728185999399) (lf 1892547) (lf 94568201322540) (lf 1153035867104346182)) (node (lf 134702322573461) (lf 7852679221) (lf 918820091662532636) (lf 134702322573461))) (node (node (lf 13221666949) (lf 140750441906352) (lf 3375457) (lf 954868682575216704)) (node (lf 1499271) (lf 1712209) (lf 107214598307894) (lf 936856480001851424)) (node (lf 1044936280432255142) (lf 15638241477) (lf 105563317518400) (lf 1044936280432255142)) (node (lf 12416639155) (lf 17248985273) (lf 900812290222784552) (lf 12416639155))) (node (node (lf 11409653899) (lf 1630279) (lf 3219847) (lf 140747420631048)) (node (lf 303139) (lf 16376307908) (lf 112163273048140) (lf 1153052357497307172)) (node (lf 130304812884133) (lf 16040911015) (lf 7822176177757792567324) (lf 130304812884133)) (node (lf 12416639129) (lf 1720444884563640382) (lf 864785692898099244) (lf 12416639129))) (node (node (lf 14027202701) (lf 7047028805) (lf 107213927677996) (lf 140749836845064)) (node (lf 8412490009117514285188) (lf 6510321693) (lf 85772108300316) (lf 140753461706862)) (node (lf 12953460905) (lf 7315497005) (lf 810733703289798684) (lf 12953460905)) (node (lf 1548467) (lf 3490077) (lf 864790090944610356) (lf 1548467)))) (node (node (node (lf 1597587) (lf 4362592311) (lf 3522881) (lf 100064014549046)) (node (lf 117108257235077) (lf 100344827939109294114947084) (lf 900827139401121836) (lf 792723704303091732)) (node (lf 57728185999369) (lf 1925283) (lf 954862087250280500) (lf 1153055658313941062)) (node (lf 134702859460757) (lf 16443547861) (lf 954848891365916700) (lf 134702859460757))) (node (node (lf 4764803079) (lf 1630403) (lf 3514795) (lf 954873078608461896)) (node (lf 1286173) (lf 794705) (lf 954870336271843392) (lf 140753461166112)) (node (lf 1400971) (lf 16443547813) (lf 954873082366558280) (lf 1400971)) (node (lf 1515577) (lf 1153056760913526968) (lf 92367433236520) (lf 1515577))) (node (node (lf 10537246859) (lf 1035937878814244998) (lf 3441021) (lf 96768029392904)) (node (lf 1400995) (lf 7986667603) (lf 13087014998) (lf 1153049059096592422)) (node (lf 8707709976289488486540) (lf 1908841) (lf 6715389547731715719196) (lf 8707709976289488486540)) (node (lf 12416622761) (lf 3514795) (lf 918828888426643500) (lf 12416622761))) (node (node (lf 1704112) (lf 7047028745) (lf 13087473760) (lf 1107993268392067080)) (node (lf 10847144904496058220550) (lf 761933) (lf 900812294651969576) (lf 1153049060304551992)) (node (lf 12953460905) (lf 130307430383788) (lf 7822239228152575868956) (lf 12953460905)) (node (lf 4362575925) (lf 3260709) (lf 918833285802065972) (lf 4362575925)))) (node (node (node (lf 1409359877) (lf 11806208975238779568160) (lf 3293509) (lf 900825484362317888)) (node (lf 117110136348821) (lf 129756332400836) (lf 107213927465004) (lf 1098968476816801824)) (node (lf 128104984289447) (lf 7852597349) (lf 864791194214334518) (lf 1153052360450097232)) (node (lf 9002857885867424759956) (lf 2023543) (lf 774711501327269928) (lf 9002857885867424759956))) (node (node (lf 13356032135) (lf 97926681115943859833552900) (lf 3285391) (lf 954875276960628812)) (node (lf 85837127663780156267462668) (lf 14027423944) (lf 918844288233209928) (lf 1062946280089419812)) (node (lf 59926403915789) (lf 7449927719) (lf 954875281389813836) (lf 59926403915789)) (node (lf 35737953542185) (lf 140753864818872) (lf 810742497369554988) (lf 35737953542185))) (node (node (lf 11610988677) (lf 57729259987013) (lf 3359103) (lf 96768163627016)) (node (lf 88255274378863047984037892) (lf 6510272585) (lf 774704908015599644) (lf 1044942877501489220)) (node (lf 16040468647) (lf 15638241449) (lf 774704904257503260) (lf 16040468647)) (node (lf 12953526425) (lf 3293449) (lf 94566456492076) (lf 12953526425))) (node (node (lf 46732801187861) (lf 128107132035269) (lf 878301993364799516) (lf 140751447654408)) (node (lf 15503532199) (lf 1585320401323032608) (lf 92369178312744) (lf 1153055657374416952)) (node (lf 12148170899) (lf 16040935654) (lf 7822284264148849655836) (lf 12148170899)) (node (lf 4094074925) (lf 3391789) (lf 98964503003188) (lf 4094074925))))) (node (node (node (node (lf 1204357) (lf 499741) (lf 3178809) (lf 900819987475267638)) (node (lf 117108257235091) (lf 630859) (lf 107212853395484) (lf 140753863868424)) (node (lf 22542605918217) (lf 1990885) (lf 918828892184739884) (lf 9076861041537218084932)) (node (lf 93089501971846011145191444) (lf 202317522337872) (lf 900805693153017884) (lf 93089501971846011145191444))) (node (node (lf 11074117765) (lf 1441187618913452064) (lf 3342681) (lf 918839883542921280)) (node (lf 1253511) (lf 5436399631) (lf 878307492667850806) (lf 17181311008)) (node (lf 828759099802173604) (lf 6778560549) (lf 900825488791502912) (lf 1153056760375722092)) (node (lf 11437512784544570728498) (lf 17249001705) (lf 864783493874843688) (lf 11437512784544570728498))) (node (node (lf 1188989886728839174) (lf 8412634141899923931268) (lf 3252619) (lf 116556689047636)) (node (lf 12617752716) (lf 7852433429) (lf 954875284275494988) (lf 1153049058962374692)) (node (lf 103915728511141) (lf 15638257831) (lf 10201579606) (lf 103915728511141)) (node (lf 106115288719529) (lf 210015244697710) (lf 7379562415175108132908) (lf 106115288719529))) (node (node (lf 112710479093893) (lf 57729259986953) (lf 3506559) (lf 127555160834056)) (node (lf 125906229502117) (lf 6510321749) (lf 918820096091717660) (lf 1071986465498316908)) (node (lf 11879686313) (lf 893035) (lf 7822230220953321111580) (lf 11879686313)) (node (lf 516139) (lf 3375389) (lf 7527136372163099492404) (lf 516139)))) (node (node (node (lf 1597575) (lf 12685058221) (lf 3375425) (lf 918834387998048310)) (node (lf 99516339658901) (lf 100344827939109294114947140) (lf 954870334661230632) (lf 17180131342)) (node (lf 57727112241161) (lf 1892515) (lf 94568201568300) (lf 1153049061244076102)) (node (lf 103916265447589) (lf 7852433461) (lf 918820092333621276) (lf 103916265447589))) (node (node (lf 13221798021) (lf 140750441873584) (lf 3408225) (lf 105559559422016)) (node (lf 100065759871110) (lf 6510223437) (lf 900825483422728227) (lf 140750776483872)) (node (lf 1400875) (lf 15638241445) (lf 105563317600320) (lf 1400875)) (node (lf 12416639143) (lf 16443580601) (lf 900812292907139112) (lf 12416639143))) (node (node (lf 1155085) (lf 5839069255) (lf 3375485) (lf 107756703186952)) (node (lf 319523) (lf 14295793812) (lf 116561319477332) (lf 1044931881714122790)) (node (lf 6936768500368374268044) (lf 16577781959) (lf 756690505747988508) (lf 6936768500368374268044)) (node (lf 106115288703145) (lf 2105536) (lf 864785694911365164) (lf 106115288703145))) (node (node (lf 1441932) (lf 4899512329) (lf 107215269855296) (lf 891820483057057800)) (node (lf 8412526037914533249156) (lf 6241820749) (lf 85772108546076) (lf 1153029269094957112)) (node (lf 1450153) (lf 7315497005) (lf 7084369465202851627036) (lf 1450153)) (node (lf 1548459) (lf 3522845) (lf 900818887963639860) (lf 1548459)))) (node (node (node (lf 7158066364012550996100) (lf 8523358271) (lf 3547567) (lf 100064014630966)) (node (lf 117110136316053) (lf 100344827939109294114897932) (lf 918841537910636588) (lf 1153022669609173012)) (node (lf 101716168335525) (lf 1990851) (lf 98966247751732) (lf 9076861048134287851600)) (node (lf 134702322458773) (lf 16443547829) (lf 85768350122012) (lf 134702322458773))) (node (node (lf 4765048839) (lf 1613893) (lf 3539297) (lf 954873080621727816)) (node (lf 18143888187405) (lf 6510223437) (lf 107215269314624) (lf 792724804888477732)) (node (lf 1925291) (lf 15369543845) (lf 109961364029512) (lf 1925291)) (node (lf 35737953558581) (lf 140753999134904) (lf 7084360466799689891884) (lf 35737953558581))) (node (node (lf 11610988683) (lf 126457193447558) (lf 3473789) (lf 882795691481792520)) (node (lf 1466531) (lf 7986667591) (lf 13087260758) (lf 9076861025044543668262)) (node (lf 8707709974640019669132) (lf 13282128667113555558440) (lf 7379472334386467536924) (lf 8707709974640019669132)) (node (lf 12416622745) (lf 3547567) (lf 954857684774584364) (lf 12416622745))) (node (node (lf 1220755) (lf 114912455614661) (lf 13087473790) (lf 140750642249736)) (node (lf 88859811120682653817520134) (lf 6241755165) (lf 918826693161484328) (lf 9076861034940148318264)) (node (lf 1466419) (lf 1957999) (lf 819740899860201500) (lf 1466419)) (node (lf 4362575917) (lf 3309861) (lf 918833286473154612) (lf 4362575917)))) (node (node (node (lf 4630585349) (lf 1441187619047702584) (lf 3342661) (lf 900825485033406528)) (node (lf 6641530511650192507012) (lf 114362968211596) (lf 878307492533633076) (lf 140748494503968)) (node (lf 128105521160359) (lf 7047258181) (lf 900819991233364022) (lf 9076861061328427384936)) (node (lf 9002839869819446395028) (lf 69826975031351) (lf 810740298346299432) (lf 9002839869819446395028))) (node (node (lf 1188972292462395396) (lf 117111747322053) (lf 3375473) (lf 954875279644983372)) (node (lf 103914386137229) (lf 1744981) (lf 954873085252239432) (lf 8707691955289546227748)) (node (lf 11068532865973856059428) (lf 6912794663) (lf 112160387285068) (lf 11068532865973856059428)) (node (lf 1405154423445291048) (lf 208914994790460) (lf 7084369473998944649260) (lf 1405154423445291048))) (node (node (lf 13758472325) (lf 40136939708425) (lf 3383707) (lf 882796790993436680)) (node (lf 88255274414891845003001860) (lf 6510256201) (lf 810733705034629148) (lf 1044943977013116998)) (node (lf 11812552870) (lf 15638012073) (lf 774704906270769180) (lf 11812552870)) (node (lf 12416524441) (lf 3326217) (lf 7822239241346715402292) (lf 12416524441))) (node (node (lf 10182981059645553156114) (lf 1044949476249747652) (lf 878307490923020316) (lf 140753058463752)) (node (lf 15503646887) (lf 843877) (lf 810742501127651372) (lf 8560181070686570725444)) (node (lf 16308936883) (lf 7449976913) (lf 864776896133988380) (lf 16308936883)) (node (lf 4094074909) (lf 3457325) (lf 7527136373262611120182) (lf 4094074909))))))
set_option maxRecDepth 524288 in
private def p12523 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xf600c8101007a1c5c0a4815b065a1c84152825484d70c94066415b8e2e1a343408707054209ac2d4403d8d0200f40ad8707065a0aa418f415b8d020404346801b028e006420d81490d020404346801b08721c8c19582a906c105260a486c902b6096434081010d1a006c0a380190e42010c1ed876d05160d14383428b864e0a420a4c2a9065e0d840a4815b8e2e09ec388815b0e4105261a9870702921a04080868d0036051c00c828b00860f6c3b6823906460f8639383ab0e450d4e197872105520c7c38b8361068b09e41528710863f09f41b042a98e420d143d14149865e1dda0a3c68100621a4a01ec77704de00f2080c06d0e2e1e74390403d865a1c1a00cc721007a006438f80050d260aac154871080330064002868102261b24017802b0e0e1a643d1831f0d0209c408986c90dd2045437b810f0dae040c1a98693020200c40a3818f008203ac1ed83350eda1e64391403d82061c8434081490d1a0f8401e86c90f4e1c7c087811504ce1b5c37b86e90f4a1c423d3c03d0d920cbc081877784b21a0413282558e220d141b0403d8d02096408981070e3e1b5c3bb8711007a09523bbc2650d010f86340801b0206056c3888693006201041ed83e10eee1c7c087811502261b5c37b86e90d921e9601e83530202051c0c780e88eef1a0402587a50d92041c36b803d05530aa43bb47a5868a1a0400d8103065e03b409c805305121e94383828b0e2e09ec1b047a584f2091a0a5c3b10e4d052634081490d92041c36b81130e3e044408f86f68293040c34087a50dee052c36b810f02911e960818681022a0526374871f02921e820a5c10302961ba23d1c71102b70aac349414b82960524013818b02b5052e0c7814a8b530a2c2d447a1865e03b23bbc7770e2d08ee162823a8297052c074479f866e03ba3cec2a90d251ce619b80ec88bf1c44153871688a70844062444d8676043c06740458066043c0224449826e0c62222c2cb049510d61cc82cc88670c2c1d0442983de031a20bc20d01890f7616583dc85230a2c11c411b80aa005a080c11b020108f6119879c81bf0abc14840b9816602e2066c0cd01bd02ee05980ba817b02cc05e4231846208f207ac1b70e71033e06780f487df105c1f74425886a10ca206c43508490f7e20683de8847111421144038892100a210c45308410b9622f82e487c311341f042e588520b9207bc03701ed1e3e068878e848708cc121477b80721dea08cc347023103c606880f081df034407740eb81a203aa076c0d101d909161198244849708cc12540e981a203a239bc2070e6d091e1198246835700e40d5434f869e068208fc039023d1e7614d82468ee307c40d9418d814a005a0acc18d03e5054e0a981ef02b106ae06981b10ee1040606981010356056a3cdc74b043910f601e843c8f330b2411dc2310475011600e80448837106c022440986820d820f5c45f081207aa124c2330491112e10680c0835b06b40f9404981a60402023c01100d5000602380010091106e225841a8f2f02fc0514795803e10e207bc0cf067e03da08fc347023d1dce21d8356887308c419182c3047510ae01e877287bb08cc21c425188560f720d0c23504a1067e0d081ed033d1e4e04882d0804f034401380e88f2306e40de851c86eb01dc04f437386ea0c141b943ff888a0ffa3c7c33701e11e361b58732814301dc050408b81160312205c46903d6105c205478b834e1e262318405889210123c3c0d3069a0c62225c44d07b5101e098815e81c303341fb80e0877f07ec1df4239846208e206ec0cd01b90fe618f826d06ad06fe0df83f90896101a148c28705d20a423c2c23f053d1e0e102836f07850b8e17e8223086610d42094297826205a40b0429385260b8c14b478185ea0da4399471d856a0dec38e42578076095a3bfc2fd07961df6398842c8eab05a43aa4257846a0d3c12b4243865a090a08cc32f02320d8208fc0d3035e047c080477b81a6046c0d781008ef309e412a43f1889a0fc23bbc27b04ab0d1412a415b82b607ca129c23504a5095611a82548ee708d43b9477586c60df23b9c35304a91dc61a88100812b026c0458016810f021c04a80168edf08d412b44478ed20bf221ec23506a6095a1f1c44707c50f9621e83e48edb113420d476b87d210ba1fec45307f91da6228842e883b083406343f7883a10ac1fb476784161d323b2c75f0ec70d8c1b8475382da1d4a22ec45d07091d86201844908a90c461a4837c86170c2c188837c8ebf0c0c182837c8ebb0f5422c475786f61d5c3adc38708bb117422f843e88871d141b58457070a0f4e1e984428e8b080c3a247598e62113a3abc37b078d1d5610582288ea70764114475183a21cba3a7c0d501ae07ca3a6c13102a91cb61bd872c8e73085439c474b88220fa622983e88e931cf410f440188a610023a3c07b07160b423a2c2f906d60f0a3a1c17b0e8304c410781f28e7f02cc17c80b88e7b1144208473b8422023c062473982f2069a39bc2f907811cd604b80b088730ccc124441588960fe21ebc469043e0f461eb841486030f4421c83008e670e141e1844108a3114c228473188be11720e7c1cf0e5f0824114472d842e0f2c111845d08be103a1f6c0690426031a1eac3d507d9089e15a82fc844b024406241e3844e078c112472b81660bb40fc80cb0171) (ReplayFast.packedGroup 6 0x6dc2d347a981e200ac05847a783ee0cf23d2c38b0779019e046806687af0f5c0ad406780ce030a3d1c40f0e621e5a3b0c66704c619921e6c3690ec10c5610c83cd03510c3e187831506f91d76179875d00b91e7e10a82170c2d1e761af812c8f1706dc30b4185840e061239fc219073e1e2c0ad402f805e054a0c2c3e908a21cfc0c2873685e707fc179807d01710bbe17c807d05dd00be017879e8bc31e742f081bd0c051e760dc81bb0bd90b2e17c8207059602fa3ccc23305991e5e10b82908e7307dc09f46618526051c1a24349861a0d2439c8016821b0434330421d842a08723cac23f059d0cd601c81628333066419a80ec8f1f02b405580168d771adc01c815e8d6f05840af834d00911a9e0fb82228997132c2668016866b066419a819c8cbb1c1c151465583360cc43b643ef842e088a1e2c3cf0d4d0b2e1f783c482a304c40b381508213042435d82cb0ccd0426084810f02261ada084c655021219723c4c2070e7d062e0c5837c8f0f0dec35a418b86c6062a1e2c45b07891e0e227873102b505f60be86608efb1b4433081110d711de616186ee82fb196c084867e812f07ec1e040818732025c0cf407f86920e82001c081000601fa06bc0d702f9039e10780e7072e066a0c6c0a703191dde17c820701721d7439b40898112026400b4133826607ca224c1f103de11223b9c1f103de066a3b6c19b033a00ac076476186d617520bec17d002d1d3e11f82cc8e7304d40b244498e9e11240f9417f82fe07ca0c5c20f03151c9e00880ae8e4708fc14e418b82a203260c581f2813b0274064472183f6102a38fc73700f60e2c16941fd842207f2205c36908151c5e04b82d28d1b0dac3754143855e050a18fc32d063d0646101868c82b708640c840bf840e02fa01bc02302b5007601b801c88bf05bc22f405d85e20172388c26f0f2911161a5876e819f084c0674225841a0892199c33308891c1e01787388def00bc3c746e985d20adc17e468d85ee1a3236bc2f704421d2c346440d80c21032154c77d0791038e0f881ed01c6054205fc2f90175011e01280bf008e0aa2222c02d08890c9e0b7804881bb008c19380dc888f111c1e146cf865e04841b046c985f2081c1e14699805a0dd2349c3630f0d08e611982350505038607082388d1b014405d41e5826a05820a1c2e9052905060a181e502811a060b780748b53023c0cf445f83de03ec0af445d8122030a206c2110819113604882ce88770db4129443986da0ac4129443380c6030a115c16f02c1074610481d10455106e0b88228881b023c060440b85ea0f0a204c05105290f363c483cc87f7074c11540eb866203aa1fcc745089e1cc41f0c21905210f76031841c87030ba41b682b705290d5e0b8875086a70dac129434585ea1e0a14ac28705290cfe158838884a7085c129433d843e103c39882908677085c1e4405d84020e3c1e0405780ba015a19cc1bd043d015e02b8016866f087c191c73d0785094e1bd825286430da414383c3063b051c14742ff8f120f22177c38f031308040c483c08597041c367429186f60f2a145c1dd045109de19880ee845b082c0b4822c84ab0774117425388ba0f2a128c349086508ee0e4822883430e7c0bc81a083131d840c441fd813a03120e0c40d08cd068620583cc832f05c41164191873e0f220a5c1fd05de014403e80bc82931d7c2044147881a1162091c33501d5033e03080c681470704397403d81f2057a018c03b04a5007619f80ce803300cc02140018d020a2c36b801d0002041c00c802b0d91000614586d700021c1c01e86810d2600c400f804304a210ec051871f07b61db421c83e081470cec1fc4045804a0aa4051874f023500f6340800104de1c1a000c01d005a000400cc01d05161b5c34081070216043c36486f702461c7a000c03d0d1a006438f823d0e2e051c00040198d0209d4000c0010d02094421d80190e3e09d40a44019807a1a343498019068208f438b82a70e2209e40d0403d803a00b414586d70d261a04022871f021e0cec01e83dd0e460c7413a8276807b0a2c36b8681008a1c7c349810f04b200f4128843b02930a2c36b833b0d02043c00e802d06ae01dc18d8321063a1b243918197059603c414883ed0145011634983230d020114388826505161b5c19f832d00320d04349803106c2040c0a4803c808b09e400c83410341007614586d70d021a4c0188699003a011437b810b007e0f6c3b6814b05fe0cfc19d87110e3e00ec0c8801d04de08ea0a5c6930d0200c414586d70d32007402286f702160952022c6810d32052c38f828b0dae09d4022869300620f6420a844c854b0cdc152428b85161ba2191c27904fa117a154c0250f2d06be01c81af00910a4619b802f04950a2e0ae801884ef0a2c01ec01b0062010a00cc68104ee1b5c019801907b2105401e844d0e3d09de00c803d0e3e1c8401c83810e2e09dc3d1401985220064000c0010d0109de154870704ee094a154c25108761c8401e871f067200641fc42a5805e0922148c681007a09d438f428b84a21dca01ec03d0dd108f6196827d047909ae01683dc847b00a411e41918ef21c1a0a3c2730d01048e091832f032203ba080c18304d500f600c87210d02051c080868d003600f408e86d7067a095606783fb04a200fa0adc327047105261ec8415019d)) (q (ReplayFast.packedGroup 6 0x96c131867080a703340298233046a096c13680bf0cf103de1b484cc819b1e6426784d505b6134205fc3ab0031014e1198663046608d418682590cde098c33886cf0cae0c241b0811d0cbe049433581030032000c1d586750cb2069407b404384da19e201bc037046a010c029826f0ca1014e12d8043846a08cc35582650c9d00fe17c831d0d9100de0888037007e010c268403f8466014a01bc10505f20bf4066803f006e08cc21783e908a202fc364804f06ca0aec15040cd8222033421783e908a202fc14686c8819b041417c82fc807f041417c82fd022208cc21780cd007e131a088c111020a00dc17c8233027a00fc21782fd024104f60cf8157027a13420cfc037057604420c1c23504660d7c1414157820a0be40ab82fd085e0fa42288789058e1cda09ec13d098d055e0888105024200da09ec2070041048610382f9002a003c004801305760c842654111820a08cc356410581ce00da080c2170441039e15680dd846608d4140404b855e11ca01fc3e908a21c7c3c4403789860be402584bf006e10bc17e82ad007e0abc25e405380a60b32066c3e908a21e2416487368097012c2614053859e0e2c03d877680970afc332404385860b143bb403f84660b3414e829f07160d9402782ca806f11441f482330e6e1e241c5807b058e0b4c25f40358b5a0caa019c20506d60bac1e1402d8a660dbc2824021856e0da4223401f840a0dac223401b806e039a00cc01f006a19ea001c3a70006096400c801f01b900661d3825904de096c1a7867a8007000c1d380e104b20d3a001c259069e000c1d3823d005a04140cf8021074e0e940888105003200cc00d8103007e006c08183db07e20404021812102ad00b6132868a804309943694003874e0e9408880230032041411e810304b20d0c32486690d9e010c0c18325004203341f983f507c60f940258243048e0afc016864d000602dc329404b80420a2414c8683027a192c025805281ef06fc07b419f823a19a40abc2650dc1044634382650e29041612c802301cf0d0c1b040e181c20994139870c81c319f4130867a8087196c13286c480831df408581050cb5007600e870d04d21c0201ac26f0e01007e12d82650ced0076126826101cd006600c825907520e9c3368265069e1bc200cc3a9074e19b400c83a9074e00743788279069d007600c83a9074a0e9c37e8023003a0afc1638697005a092413e8042803b0e9c1d480350032007421383df003e1a2411e8042803b0e9c1d48041003a1b42020c3a9074e06ac08e86d8803b00641d483a700820f6420a8019074e0ea41a1801d02060c7c021c6f3054e1a42020c0350d520b8417d86f3047a1a2400fc01b008100661d483a70db20e9c1d480190dde0e9437e866d0e22107c1ef80e10046007c12b8280803f0d0c1a786f106c200d400f8103008500661d383a90dde0e9437e866d0e22107c1ef801f01c2008c1a1811106c2040c08e80190da104461d383a90dde0e9437e80e104f61bc433680350e22107c1ef866d003e0102073c70304b61c32011c0e7006e0cb4194832f06b60c6c1d283a700461a0c13787088047008c132826f01bb0d3c380402386d60da432d86870cee0b0c06e80230461039e01b832d065e0d6c1d483a7022209bc39240e187520e9c33986ee8103041c3364037874e0d0c1d283a906b60cbc194832d06ba0fdc1aa8081006e0e7407080e70b5e06f439382cd0c6d039e1d38343074a0ea41ad832f06520cb41ae83f706aa020401b8217073a03840fd833b08c211a422883d100ba0ce416685aa81c317c42f782b50ead00de2f28305063600dc310875f06f61b340c18728806f188425884af0dde1bf437c86c1071a0da41b3803708320c041bc837d0df5020607087730a4e020430d86c306d20dac30c85c7041e01940ab40e183020c6c1ce819f01c2155c28f817b0a76039c0cd82170a0a08441e4836b09ca118422886c88aaf06ec27a40e18dde1be4360836906d6008c070419f833e01ec18385a90102155c0d183a08aaf18d42c2836b0e56155c2b8817b01cd1cae175872b01960fa421782268b0b0bac0fd83c30d8611642c283d50e5518d6303863502f61b0c073836b0ba11c9e3bc86fc8ce709bc33646598ce6060c33546578cae096c32c4111822219da392c7250cb6041433647258efa19dc215825b0cf51b0e393872482231b0c08886ee87ef0ea41d38171045d08c61fb82308e4f0b0c38446db83f60dac19186a6867b085c19e45ad8b5a09c413386da8dbb0f440f14445807611120d0c2190341111e17584468c3b07e430e46d78a760b742a34667840a0f02332c4cf09820b6425f408183ae0202267c2dd05be133a30ec79b017516ce16c861c8b5b1b7412f86de87df0fbc2d582d90b590fbe16f82dd0b650b8e0fc82e28657199c331825d0cc90aa615482fc85ff085c17140c5842e1dfa04ec2110139022604480c4848b07e405d420383f60fba0d4c32b065e066a014c0290489067610c82ff0351035e29582d90a59030617682e905ce162a04cc2030dad00a6108809900520302068c21101ae06740cd80d10111064602f8016831f0fa40c840c9831e032213bc063018d002e005872682ab055401582768f570dcc365469581b61a523b8c0870161178619487628b43072c07c87710079167e2f085a10b3e) (ReplayFast.packedGroup 6 0x2ba047c1b7011d02fe13280be801b001c00641af86a20d22004c211001100a60fe8028801f084c00741ab85da07e417f4099836e02620d2c3e9085e1ba204bc2eb012d067e102802083330f2c1bf82fc832f06dc0bc873e832307ec10b87a3067104760ef80b081a30584094815e811302fc3374049823a02241a0827e8023076c024400d8022003406840dd83f60c8c11140378262057c3a68037029d023e0fc808f01b9063e1688699059905361f484510f121d1c1e04145828a05340f9418d85621e020c4c209083502261b1834b02390026004808881a30024068418380121dc20b6c0090f1d0506004818c827b0024224412980121a4a043c009010d02560048094808b002402240578012015a08ec0090631005e004801682370f44089c1b7043903be1b583690b7100fe143803e813f036c0a04091801201640c840538012016c08d404b81ae14ba01bc00906621a4a009c1f50671002600480370095002600980530122027c07784d709920abc004823504661994141837b0f2e0d543ad40ef80a6024400480ef05b21e5c26940ef80a6024423283d301de08d41198283056a0d5416c84d306f60e1a077c05301221992029c0ef0012004c0658053090103be004801301960024245823504661e5c230845105020aec08e4009801212ec02580ef001208d411984b705020a0c15683550eae0e7c05484a6820304c40b040ef8012014c25940918122012a02ec13102d60582025c053009611dc004813d079e1e1a025c01308e20174067800900ba03bc025846e81df0aec077404b88da11dc025835281bb07e4080405d801201742374009801205cc105822903b60622007c061029d0026007800908d6002406e846d00260bb4156874506d6115c211805308e20aec2048472809305b4094400f87ba05c406e82bd041a08ec11a8233050604f4186800f06be01240b1410782fa041c08986d480d301a434f40ed8d6a1abc155868e801300240ba813d0ea607bc0b0400982e20022066c20907f5002606e80090576033411c831306120dc406e82ad002604f41aa818301da12720c1c3890882114401940ed86f61b9a004c31306120dc400480ed00a61254246836b0d7a036c3a884a081bb03740c14189827a0c340b0816303de06bc114418380a6004c09e8235098a0dec38e82b50e16130433282d70f320e8c38d417b8cee05ec33d40ef846603ba0bdc25d0cfd04f6189830d06f904ee0b4840682530834114411d8e42120a07bc18f085d0176065846a8027004c25c805d091211d4106817a802b08340cb4013846a08cc00982830279004e009813d057604a2009c0f700120054009800f09960d5417a81fb0786115c1e9833e8123024408e4129846a08cc0298281098503be031829e816b0ac414a409f86260c2411980630546033c1b8409d80c6027202ec4d901de05c40ab84a5016a01741848015001208b4117849b01e207740ed809f0d2a1242077c3090012055c09480ef09221294189813b03921d5424d837101b60dac0b886bc82770c240048157025203bc24884ad02ae12940dc8179016a017400a800904660be4177818909a20e2c09d81dd013e0b4a09dc30906261d5424d837101b60dac35f412982ae12940ff80b300ba0c4c184800902da04a425681790432076c3aa8371093603c417c874506d6113c22c81eb07aa02f409d86bc825305b41848009038e03e4114875503da03c40d983a70251055e10481d3083504f602984c2823b08cc167405d80ba11d2073c40b06d2115c211829281730774058405d80f608cc02e82d300a6130c11a823301620ebc141405d89a201ec05881b503ae07340ee84a5095a12e410a82010e920172047c74b017101a632981070d4100de03480e709720bac0478233006e11fc22684b500ba116421282270971039e04781810612002418b8233023a060c07780e7092200dc244844d09a20e6c1c7869d01b61a940b4849a81cf0bac08e808f040204f401b80e705fa10bc228805d078212141c58798827b023c0ee83090012060408e818301de08cc2268201027a0e3c0ab848f0d36036c010849907da131a09ec08f05d608041e0813d08b1055e1c7848f037202a4254411d80a6130c08e82250cc90476029811c811f01a401b8157006e023c0bdc1dd0835055e24f873b08fd023e106820908f501a604781fb0466055c25282eb006e11ec226817b085e11441e1836500420dac251849300d20a8a0abc19f0332067c0c181fb006e055c23c81bd0442085c245419f80a608cc261803709021134332419983f6023c0ab819905d608cc0c1844d033e123c02e876902f5067e0de81e28333014c26184a5030612440de8221042e13620abc08f04661044228815703321294226805d09a106660ab8413084a104422882eb012e0e2c3c9817b8cca08d411982fd055a0a020abc413084a00dc24482eb044d023e01b82330e76122424382eb011e1044228809707160b6438b8484811f1cec01b80530902060c23c81fb011e06ec10e408f83ae055c1018053098a060c01b848b02f60024108808f0e8606620abc037046612b423e84ab089a0b64254413d884a089a092c3cf076d04860b48766823b00dc240411185620da412940cd86d20dac24b4053846608d4029810500320eac066410584ca09d413786fe817f))) (q (q (ReplayFast.packedGroup 6 0x1e4099400d801a027404b803d024e084408d81f2812f003404b809d02c20ad41bb82eb05fa10bc218845107a608bc283874509cd025e09486ba801b027404b80fd03aa062415a8127079e003435880fb0f3a0af207ec1d5031200f41cb8393027a03f41ac8163079e09441dd4097812e074c1e24097813a025c0f781f103521db40c48127079e04a410183b4812f0e2c04b819308a6049a04bc189056a0bac17e842f08a2049c04b801e81bb04542a140cd81fa0d64096403d82de00f204ec13b019a00dc025809d01ba151a086c16302be0d040e0409d8096043416c8217013906a60f881ef03521db209dc13b03120f3a09dc1d3079d042e29582530a8903e60dd853081cb04ec35b404182161e84020403d81f200f405681c3015604d40728016828b10f411a8162824f051417582b505fa10bc228840b0246141a072c0e5024d046e0f8811a846b057c185875f069604f201bc16b0262083c080806502fe00da101c30706060e8204ec2030a11007e281801f056e14a404e804a82a701940a941f5854a1dca0f6c2b9003d076611a85fe8377056c28e41998ad20b742b1413781960b8a069c1f901a5043e2c580d90ae9043616c854482070bac16c82dd09d207b427240eb85aa0b92061c2b7073e0aa2012c375004a01ba05bc68102a2029404882bd06be04341dc409f83b2043c093835d0f51019e054828b03de1aea030c17102d60184318837b00ce05bc2d3406780c217b42e680c3079e0dac08180db00ce03ac05b406786d6013c0318067013d02de36686cb02ba178408340678b020ffc05b406182d6018406185bd026e1d142b580670a3104de22787310f2e17f2030c16b018605bc03081370b3d01860fa81bb06d60664121843300f60184123821e80c3103c208873107fa100403087970b6906660cc8247842e1e7c054854884870cf42cd41bb867a1772061c171018501ce05681bb00e5009e013806e83d707ac05e41bd857601d20ddc0ab012103ae37b80eb0545061e15d8070826f02a428c81bd09f605bc07c803d0b42058c09b83108223024403840c3801e030c105862703f60dcc1e680a90c8a0f3c320860d0dd6090c0b781bb0b61030e007818701860444205844f0e6202a4317815b0c0504461008207040a17b42c0840d0b99030e0888186811b02340614243842e0f5a0c3c631001e061c105c13102d602a405280a70d76015c0a84187801e0dcc1e683cf03f60bd4375816f0b6a02a430b879f03760cda0bbc1d70e6905460b7806e810b02140498016829f1e2c2fe4145840e081426e40d98f060d12064c79709dd02de22b8744801f0544121820b0a82061c0b981310eaa003c0da84ed05ee0da410381df08aa115c2018423016a013c05b81210192053c28c80d902ee0512121c5490a8214341b682b106f60bd41028732847b02d421184570d9107a6270839f09d50536103814c807b05bc01e4089820a02220c3c1510a820da40c3837302e21a8a0c3c187001e05420c3c1510416150427681df089e05cc398854904760f8429241518a9214bc0888540815f0814057413b826a005a006c211001a014c0634129815a02ac0e3800880c307d406d873903d2061a008c1710471003e0308011001d045e0b8820b02621d5414b813b0d760c2c3af8129022e054211cc0ad0156014c0374225856a0d4a09fc0db027d02ee05d86e8839f036c35e417782ee061a0e5c1cb02de03e43ce400f82e2003a0e0c13706f9003e098800e8117083420e808b00a5018603080c8828707040a14175868a05561b780510449003e1068061001e0554225416982ea073a0b3c13102cd03263aa813102d2082c064404986c6012211ac3450b7d031617580c4821f076409640c98192053a086c0b106660a0a085c10b021a19b408786d080470a141408023049508ce2b783e10b0508c6140828506b6092a117c3690709076e1258282821b0434085417b83b605ea089c1f50225046e03c815e817710dc0fa811a803707fc05d4003876e000c00d83bc822b0bac17e87690689043608a810c845b085c10a8614835b082c09881ad0ea906162178437030a1b7206ac20501a908a6100802083db07b41e041998e8a1cf40cc4225828e050a057c36b06f60ad4399407980f200e40574223856a03161bd80c484070bac36d412386d6081415a8446805703a4091802a81bb037410140f781ee1ba2110c169043b074c397421385761e12041c45d00b601540a040678866019c04180a7038e05020fbc0ad0156014c0e38095812a030a043c087002e090416741c9847e07240f6c38b0e9d07ae03d80b083c706d405841df86d21b22085c6f50cfe042c36a41db83b61c1412f870e83b709c41338700839b081c22341c98eee01ec16741c780a610a4026416782ce00f20ccc1f7043d03762098425081e1cc410b82eb03320372040c43f0e620f2a024c0810091014e0408052812302040484009810200220c1c081030505b6040816c828302040a041af810206ba043c081010d0256040809480af020402b40178102005a0dfc1f505fd05f6108827681ab0dac15a82eb0e65034e065872c81030c3c06980d502c9010602086d101021b02083c10702fa1ae408786c683671084220838481bb0bac06e402b8e0e00ac169400786de1982001c3b700060ef2002c007000a) (ReplayFast.packedGroup 6 0x6e009801580fa012c16c80cb09d1002e0178007802600a400080cf03fa1074045801b002a013c02d833500721d7c08680f1075a0b3411b8007001613fa003c12b0212001c27b400b810e141a000c013008a0004002800b00d601ba000c013008a019c1b98029047607bc0b0815f06ee06c4034808900d2141c26e83690166077c143800101d6113a022c1ad022d00be0098029005e033c0fe81f7007e13fc28d83530a2100fe1b983cf0d1a011a017c013005e00b403c8008805f004c014807b030200940c782cf072a0e4411b802f013a0da401f84e2805f0604009813100ba057c068837701e600e402280ab02ce015c01740878402039a041c5030196137203ec52d019613aa03dc4e7019614a2033c4eb0a1605d429f40538a3e056c29d40478a1e142c28181970a01011602380cb0a6214b428e839f0089011e27784e103d201160bc8314805b137c06585108027082c0094029856a003a00dc20d0835005e175800e8027004c05480170036011401480d303b216fc0aa85fe805318142e2860f0196067a009c0a9002e006c00980830af6155402980450add005e00b81a305d6006c0098083008a0f3c064802d0052011c2e5402d86e60bac004802c802f005c03381a305d6006c0098029810601142c185cf0066051c01440678026086c175801b0106002400b8373079e019c016c0cb029a1acc208802d01dd019e10a81fb0ada157c2c8836d036e0cda029c0830152031c2b940478346006c022862507c201441b68142802f011c0bc815b08c6101423083e9073e08640d180130036005c05380f5034e06740da81b901e60114058818300f604d4026815f009e05bc2d1854b05d207fc05e404782b611a41e88467084a118421082190346006c0048017008a011c2a985b70b72032c3744047808e014c2f380510701014e06586a6808f15940638560808b029c0b881dd0516019c0a281ef016e0944115402d8196044a014c62900a20db405a401b8026007c05380a5010d004e0098017814e029402981c7011a005a009c0130052002405480a7014a00b41768045012e05c403e807500de0ab402782fd0ed6006a022c2ed0012011c03e80450c2218f42eb862b045a0262022c2ed008a18b40768622808b0bb4004808f042e027c17e82ad00e2013c02281e30c39027e216842f0e620fa40ad82450b820144304408f8bb2184c31f8215013101f62ef85fb0bf217cc10c80c2808f0bb40488071055a0bf421684370e620f4403e81f905fe011c2fd407d8c5a0f843004047822606fc309402d8ace16542ba859302f20e7c39f819d036e06e4079857d0a9a05c404f401381ba004c05280a701520b9c0148009005a035c02382d900fa0694179407d801203dc2dd404785ce0b6432185f50c1601f4047402d85ce0024048818700e20ab417e802d085e04dc1f48217042a0bcc2f14013801202e405280a701520b9c01480090026031416c857f0aee02ec2c64013801202440388151055a004c17e40298012033406f80cb005202e4315402981be032c06680290182002402380e5017203b600485e90b9201440ff80a90c0205e40ad873f08c206d41f481ea81cb174c05487450f061822023c0090c5a077405881710836011c03740df819a00a42ac85950b2602a408740cd8052030406680cb01ae037600480b881af0b6400485eb016618942e5805102960a1c1f383eb05ca108c16080de819b002406680b982e2029c052806f008a02e2066c02905b203262cc857f0b1a156c063c2af0875031616c8568805300a404bc171014e029401dc09100dd00a600480a9003e029c05281410122017c0a88029019600b42f485a50c5a18ac300817903721cfa016c2df0b6500a6004802903320fbc2be81910b29004e21680130e6208ca014c2df05b2161a009c42d086e1cc41e887970aa215ec2b68215002500261758008803b032c0644009812e03140ab8003056a0024094809d09c614a4298850300a20dec1b681b30169002604b80c5056a055c004852d0a52140c07c828706da118416c84210a560a3c11b84348013000c04b80c50016001415a8157013a08440fe8009018e00ec1e7801d005201b41184029807600e419a810d0ebe076a00ec37300520af400e802d0e31017e02f8186818b000c04b815702fa027406b8435017e08fc29340bf85ba14b204ec0cb09ba0894277409783ae029405380a902ae0f3c0588093010a04d404b83b704a206bc0f2832702c90166216842f0e6211440ad8058811308143c640238eb2199a001c00d0152029c0eb800302de03343b780b1010a079412880b6800700340bb81d7014e029405480890162024c04280e5026a007c026809700da0f3c00183b704ae008a04bc19502b102261ab800c80ff14fc0cf850a80b314841a28500803f04d402c804c801b003400f816b00f304c4080815f069a062c3a1820f026205fc03f82210732049200fc00d003e07f4093406985da0ba4273401f801a0e6403c81c5000a007c0b7874f01120ec43d0809700d20d1c3bd409789ea0b7427c408980f200341cc81c50e9e055c1e783b3069e09440764079801a0e6400f816f02ae1d3c1e780028087022408280bf0085007e0ab83c4801b003404e816b02e20ad4093801f018a00f606e850e801b0034098820f02021d0c0af834d06fa)) (q (ReplayFast.packedGroup 6 0x1cc43cb8005007a002405380a50026001e04881868007001c006800b001a001c1b58139000a01540b8821d003a072c0de805b004e000a006c007000a01540b8800d004a015c03c80d9037a0082006c171000e00143a2844f0e62002400683e1037a004a006c1bd00e5002617c80510011001e02a8171043a00340228011006e00a402e804706f6001c0bc80b3040e06840ce812f01e6057a006c1ad015201ea005c00b02e2028a005c0610e8a115c1ff844f0e6200141b5820700160a441bd81e7015200340de818d0081003609f81cb0059002e030823b03de00141b58139007e072c0af8161004e006c07f8775039d00261b4823c800b00340308019057a001405680ab007500160028031001a0184004801706ee05840b181ef0836047c005401780120014159804500aa005c1aa8387087e1104398845100460094221801080470f2c1e38219000e1d1403c401980c201d200bc009001a01840188075006a01bc14d82bc800b0f3c006806100321d7c18580050262057c068842b0012005c0a982bd05661b8a00bc119002d00160068019000a1d7c3b183cf00c21a3403d4019801a001403083cf00321bb2006c005001a00661bd803c801b055c00683cf001200c438982650d09005e33486e104ce1b92006c30b0ebe00340b581310e821d0c06880e30d75003622283cf001200340b7807500de0af414d8018801b11141e78009029205ec38380e1055a0af414d817d00de05740838017088600aa002c009000a00c40068023014e1d440b98169041207740588085007201c402682bd03e2010c0cd86550cb9010e1d5826b008500e60368082804700140548061051607bc011811d00ee029c0a8868101220af2011c0610d7500360e8806104a9001600283cf0012075c00680b10e6a01dc04980a7006205040488019009a09ac0fa400d879e002415e803101c1002e3b0826504ea1b7a004c00b0012082c01c400b801601ac054803880170dac01180490072003402c80a5014e094c06c82ad0222002a011c05500460fe4006405b802e015620e805500b6050403f408382e201d203fc3dd001d0006000814e80c30004030400f8002003a03ec0010f3d01ee000850c80f300042bc407380021832035c0010c0d01a6000860280cf0004323405d8002176a02cc0010c71015e000859680a70004317404f800214ba025c0010c4d0126000861e808f00042de4041800217da01fc0010bf900f600085488073000429c40378002170a019c0010ba900be00085cc805b000427d402b80021672014c0010ab90096000859a804700042c440218002163a00ec0010ad5006e00085b4802f00042a74015800218c2009c0010c89004600085dc801b000431d400b800218ca004c0010ba1001e00085c3073e176a002c3cf00020184000820b014a029c0378091079a0dcc375400386e6073a000c003000a032c009800709d600041f68011000e004c00282250a15001600280130012001c2a382ed008a02bc28540098026002c00384ea800b004c003852c8007000c0068045000a001c004400d802e001c00682ed000a005200bc013000a146a00ac2230bd5003600a8005002e1584022800c802f005400282eb044615b2002c0050002006c0e4800100261b5c00e82dd057207b40e681ab0a160d9400b80be803b004c0038536803700143ae80130a8a0bb400082b50246088c0e685090a560d9400bc065024100160098015000a13aa00ac2eb0016088c008400b800e002c009852c8023004c0038546801b048c2a940098012048c2dd400b87ba0002003c00100260014003800b07ba0fb428884ff044a146a005c013000a001c00585110a360dec02280d509fd002e0098005000e137c06582ed044e10bc0a682d90a29001e0008037001100160008013000a0f7416c800b000e14aa005c00500020b641f68013000e15141128508800f004c002800107ba10cc00f8277079e0fb4031818103ee0254109809b08be00e416e81e1008213d2002c0050302004c16c800b02e20114012800700220bac00080130a8a0b74006401185d6000400982dd001a14242918783006500360c78795071614140118052800f0004009800700220aec16e85348017000400983cf056a14ac005800d0ebe0c2c222870d049e149c11f80490e4500460228171003e02b411d80ab02da07bc048824102c21d94151400d802614c41e7800b0e39001610082eb0026001400682eb030a089a006c22309dd001600980cb003a0014230400b8026000415d82dd0a4d001e0b88072800b11440008013020500060028171000e004400040058016033c00980050052005c03f803d05fa01640fb801a8017004c002800d0016144426f851303f20082005c0130016004c03480150052061417e40158452139a005c2290a5100160058171001605ac00480150026001400dc01b005200ac16c852d0a8e10e4285402b8a120db4085400582de05ac0fb81e1000a03a401585110a3613fc21c85128057011c015879101b60f3c360402b89f213f4279819709e1006e017853e802b004c00a801300f6002c0b5816f0012020c00d802d06da036c01583cf0f55006e26d80cb09e5002e005801b007e00460098011022e001420b8009014100fe000801b8016004c00d8239019e002401f851505b2145a017c2d90a79) (q (ReplayFast.packedGroup 2 0x1ba001c003000200bc105804e8003000c0028001002a014c02780a9014e029403480d9000e012a000c00506d60814004800b004a00341e1845b07a200f4054873b00fa000410f400d85e20bd4033801300c6084a005c003079e085c1b5879706f61e9c2308081070606d422883550f4a0efa004c745089e) (ReplayFast.packedGroup 1 0x60004002800700221e5c23084510e4200cc03d801f00be0502003c20b000e0194007400782d6)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok12523 : (runProg 5 (evenMask 217) (s12523,get4 s12523 0) p12523).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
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
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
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
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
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
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h12 h24 h39 h44 h56 h62 h64 h68 h72 h79 h80 h87 h103 h108 h120 h124 h126
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u71 := (R u87 (R u79 (R u72 Z334 72) 79) 87)
  have u8 := (R u72 Z353 72)
  have u23 := (R u87 Z1148 87)
  have u29 := Z1466
  have u93 := Z1467
  have u95 := (R u93 (R u87 (R u79 Z1593 79) 87) 93)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u77 := (R u109 (R u93 (R u79 Z660 79) 93) 109)
  have u75 := (R (R (R u79 (R (R Z771 u71 71) u77 77) 79) u80 80) u95 95)
  have u111 := (R (R (R u79 (R (R Z774 u71 71) u77 77) 79) u80 80) u95 95)
  have u110 := (R u111 (R u109 Z2313 109) 111)
  have u105 := (R u111 (R u109 Z2318 109) 111)
  have u101 := (R u111 (R u109 Z2319 109) 111)
  have u125 := (R u111 (R u109 Z2320 109) 111)
  have u47 := (R u111 Z2382 111)
  have u112 := (R u111 (R u109 (R u79 Z2412 79) 109) 111)
  have u107 := (R u111 (R u109 (R u79 Z2421 79) 109) 111)
  have u127 := (R u111 (R u109 (R u79 Z2424 79) 109) 111)
  have u11 := (R u75 Z512 75)
  have good : Claims4 f s12523 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u62 (R u29 Z1507 29) 62),Z3564,Z5656⟩,⟨(R Z485 u12 12),(R (R Z1866 u68 68) u108 108),Z4152,(R Z6876 u68 68)⟩,⟨Z986,(R u49 Z2505 49),(R Z4954 u12 12),(R Z7740 u64 64)⟩,⟨Z1307,(R u56 Z2846 56),(R Z5143 u112 112),Z1307⟩⟩,⟨⟨(R u1 Z41 1),(R Z1629 u64 64),Z3672,(R Z5716 u127 127)⟩,⟨Z509,(R Z1973 u101 101),Z4432,(R (R Z7422 u64 64) u80 80)⟩,⟨Z1028,(R u49 Z2526 49),(R Z4993 u12 12),Z7844⟩,⟨Z1359,(R (R Z3051 u107 107) u127 127),(R Z5358 u112 112),Z1359⟩⟩,⟨⟨(R (R Z163 u8 8) u12 12),Z1756,Z3827,(R (R Z5802 u107 107) u112 112)⟩,⟨(R (R Z718 u77 77) u80 80),(R u44 Z2138 44),(R Z4568 u107 107),(R Z7521 u64 64)⟩,⟨(R Z1118 u24 24),(R u113 Z2602 113),(R (R Z5024 u12 12) u112 112),(R Z1118 u24 24)⟩,⟨Z1440,(R (R u62 (R Z3181 u61 61) 62) u64 64),Z5447,Z1440⟩⟩,⟨⟨(R u72 Z287 72),(R u44 Z1823 44),Z3882,(R (R Z6817 u64 64) u68 68)⟩,⟨Z908,(R (R u44 (R Z2268 u12 12) 44) u60 60),(R Z4909 u12 12),(R (R Z7659 u24 24) u64 64)⟩,⟨(R (R u87 (R Z1198 u71 71) 87) u95 95),(R Z2677 u120 120),Z5116,(R (R u87 (R Z1198 u71 71) 87) u95 95)⟩,⟨Z1460,Z3373,(R Z5593 u112 112),Z1460⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u93 Z1527 93),Z3589,Z5673⟩,⟨Z491,Z1924,(R Z4172 u112 112),(R Z6991 u64 64)⟩,⟨Z993,(R u113 Z2509 113),(R Z4959 u12 12),(R Z7762 u64 64)⟩,⟨Z1330,(R (R u56 (R Z2866 u24 24) 56) u64 64),(R Z5152 u112 112),Z1330⟩⟩,⟨⟨(R u65 Z68 65),(R (R Z1653 u80 80) u95 95),Z3733,(R Z5724 u127 127)⟩,⟨(R u79 (R u75 Z544 75) 79),(R u39 Z1987 39),Z4488,(R (R Z7443 u64 64) u80 80)⟩,⟨Z1037,(R u113 Z2549 113),(R Z5003 u12 12),(R Z7850 u64 64)⟩,⟨(R Z1386 u11 11),(R u124 Z3087 124),Z5373,(R Z1386 u11 11)⟩⟩,⟨⟨(R (R Z167 u8 8) u12 12),Z1762,Z3861,(R (R Z6730 u64 64) u68 68)⟩,⟨(R (R Z722 u77 77) u110 110),Z2156,(R Z4600 u107 107),Z7559⟩,⟨Z1133,(R u113 Z2612 113),(R (R (R Z5050 u12 12) u112 112) u127 127),Z1133⟩,⟨(R u124 Z1446 124),(R (R (R Z3234 u47 47) u61 61) u64 64),Z5457,(R u124 Z1446 124)⟩⟩,⟨⟨Z293,(R u44 Z1829 44),Z3886,(R (R (R Z6828 u24 24) u64 64) u68 68)⟩,⟨Z930,(R u45 Z2331 45),(R Z4914 u12 12),(R Z7680 u24 24)⟩,⟨(R u87 Z1229 87),(R u62 (R u56 Z2748 56) 62),(R Z5121 u107 107),(R u87 Z1229 87)⟩,⟨(R u29 Z1477 29),Z3452,Z5601,(R u29 Z1477 29)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u93 Z1532 93),Z3615,(R Z5687 u107 107)⟩,⟨Z498,Z1946,(R Z4296 u112 112),(R (R Z7127 u64 64) u71 71)⟩,⟨Z1003,(R u113 Z2515 113),(R Z4980 u12 12),Z7789⟩,⟨Z1347,(R u124 Z2975 124),(R Z5164 u127 127),Z1347⟩⟩,⟨⟨(R u1 Z89 1),(R u49 (R u1 Z1669 1) 49),Z3761,(R (R Z5746 u112 112) u127 127)⟩,⟨(R (R (R Z617 u68 68) u80 80) u108 108),(R u56 (R u39 Z2033 39) 56),Z4515,(R (R Z7467 u64 64) u80 80)⟩,⟨(R u93 (R u87 Z1070 87) 93),(R u113 Z2555 113),(R (R Z5011 u12 12) u127 127),(R u93 (R u87 Z1070 87) 93)⟩,⟨(R u75 Z1406 75),(R u124 Z3096 124),(R Z5385 u112 112),(R u75 Z1406 75)⟩⟩,⟨⟨Z267,(R (R Z1812 u103 103) u107 107),Z3874,(R (R Z6784 u68 68) u80 80)⟩,⟨(R u113 (R u65 Z866 65) 113),(R (R (R Z2185 u105 105) u108 108) u110 110),(R Z4656 u112 112),(R Z7587 u64 64)⟩,⟨Z1143,(R u113 Z2616 113),(R Z5087 u127 127),Z1143⟩,⟨Z1451,Z3318,(R Z5468 u112 112),Z1451⟩⟩,⟨⟨(R (R u72 (R (R Z401 u68 68) u71 71) 72) u80 80),Z1834,(R Z4084 u12 12),(R Z6842 u68 68)⟩,⟨Z934,(R u62 (R u45 Z2335 45) 62),(R Z4940 u12 12),(R Z7704 u64 64)⟩,⟨(R u87 (R u72 Z1235 72) 87),(R (R Z2782 u120 120) u126 126),Z5128,(R u87 (R u72 Z1235 72) 87)⟩,⟨(R u93 Z1493 93),Z3489,(R Z5616 u127 127),(R u93 Z1493 93)⟩⟩⟩,⟨⟨⟨Z35,(R u29 Z1566 29),Z3632,Z5708⟩,⟨Z502,Z1962,Z4344,Z7285⟩,⟨Z1019,(R u113 Z2521 113),(R (R Z4986 u12 12) u112 112),(R Z7811 u64 64)⟩,⟨Z1354,(R u124 Z2988 124),(R (R Z5182 u107 107) u127 127),Z1354⟩⟩,⟨⟨(R u75 (R u65 Z128 65) 75),Z1735,Z3765,(R (R Z5774 u107 107) u112 112)⟩,⟨Z694,(R u56 Z2047 56),(R Z4536 u112 112),(R Z7500 u64 64)⟩,⟨Z1095,(R u49 Z2576 49),(R (R Z5016 u12 12) u112 112),Z1095⟩,⟨Z1415,(R u124 (R Z3102 u108 108) 124),Z5434,Z1415⟩⟩,⟨⟨(R u72 Z277 72),Z1818,Z3878,(R Z6797 u68 68)⟩,⟨Z883,(R u44 Z2243 44),(R (R Z4708 u112 112) u127 127),(R (R Z7642 u24 24) u64 64)⟩,⟨Z1147,(R u124 Z2663 124),Z5095,Z1147⟩,⟨Z1456,Z3351,(R Z5493 u127 127),Z1456⟩⟩,⟨⟨(R u75 (R u65 Z446 65) 75),Z1847,Z4128,(R Z6850 u68 68)⟩,⟨(R u87 Z967 87),(R u62 (R u45 Z2339 45) 62),(R (R Z4946 u12 12) u107 107),(R Z7726 u64 64)⟩,⟨(R u29 Z1255 29),(R u56 Z2792 56),(R Z5133 u112 112),(R u29 Z1255 29)⟩,⟨(R u29 Z1503 29),Z3498,(R Z5632 u107 107),(R u29 Z1503 29)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R u29 Z1508 29),Z3566,(R Z5658 u112 112)⟩,⟨Z486,(R (R Z1868 u68 68) u108 108),Z4156,(R (R Z6877 u64 64) u68 68)⟩,⟨Z989,(R u113 Z2506 113),(R Z4955 u12 12),(R Z7747 u64 64)⟩,⟨Z1322,(R (R u56 (R Z2862 u24 24) 56) u64 64),(R Z5147 u127 127),Z1322⟩⟩,⟨⟨(R u1 Z45 1),(R (R Z1630 u24 24) u64 64),Z3675,Z5718⟩,⟨Z510,(R (R Z1975 u101 101) u110 110),Z4436,(R (R Z7429 u24 24) u80 80)⟩,⟨Z1030,(R u49 Z2530 49),(R Z4995 u12 12),Z7846⟩,⟨Z1360,(R u124 Z3079 124),Z5364,Z1360⟩⟩,⟨⟨(R Z164 u8 8),Z1759,Z3829,(R (R Z5806 u107 107) u127 127)⟩,⟨(R (R (R Z719 u77 77) u80 80) u110 110),(R u44 Z2150 44),(R Z4572 u112 112),(R Z7530 u64 64)⟩,⟨(R Z1121 u24 24),(R u113 Z2603 113),(R (R Z5028 u12 12) u127 127),(R Z1121 u24 24)⟩,⟨Z1441,(R (R u62 (R Z3182 u61 61) 62) u64 64),(R Z5449 u112 112),Z1441⟩⟩,⟨⟨(R u72 Z288 72),(R u44 Z1826 44),Z3883,(R (R Z6819 u24 24) u68 68)⟩,⟨Z920,(R u45 Z2299 45),(R Z4910 u12 12),(R (R Z7666 u24 24) u64 64)⟩,⟨(R (R u87 (R Z1199 u71 71) 87) u95 95),(R u113 Z2708 113),Z5117,(R (R u87 (R Z1199 u71 71) 87) u95 95)⟩,⟨(R u29 Z1468 29),Z3375,(R Z5597 u127 127),(R u29 Z1468 29)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R u93 Z1528 93),Z3596,(R Z5674 u107 107)⟩,⟨Z492,Z1937,(R Z4188 u127 127),(R Z7008 u64 64)⟩,⟨Z997,(R u113 Z2512 113),(R (R Z4960 u12 12) u107 107),Z7772⟩,⟨Z1335,Z2946,Z5158,Z1335⟩⟩,⟨⟨(R u65 Z69 65),(R (R Z1655 u80 80) u95 95),Z3756,(R Z5732 u107 107)⟩,⟨(R u79 (R u75 Z550 75) 79),(R u39 Z1996 39),(R Z4492 u107 107),(R Z7444 u80 80)⟩,⟨(R Z1038 u68 68),(R u113 Z2550 113),(R Z5005 u12 12),(R Z1038 u68 68)⟩,⟨Z1388,(R u124 Z3089 124),Z5375,Z1388⟩⟩,⟨⟨(R u1 Z195 1),Z1763,Z3866,(R (R (R Z6747 u64 64) u68 68) u71 71)⟩,⟨Z793,Z2182,(R Z4602 u112 112),(R Z7560 u64 64)⟩,⟨Z1138,(R u113 Z2613 113),Z5077,Z1138⟩,⟨(R u124 Z1448 124),(R (R (R Z3235 u47 47) u61 61) u64 64),(R Z5458 u107 107),(R u124 Z1448 124)⟩⟩,⟨⟨Z298,Z1831,(R Z4052 u12 12),(R Z6829 u68 68)⟩,⟨Z931,(R u62 (R u45 Z2332 45) 62),(R (R Z4915 u12 12) u107 107),(R (R Z7681 u24 24) u64 64)⟩,⟨(R u87 (R u72 Z1230 72) 87),(R u62 (R u56 Z2749 56) 62),(R Z5122 u112 112),(R u87 (R u72 Z1230 72) 87)⟩,⟨(R (R u29 Z1483 29) u61 61),Z3455,(R Z5602 u107 107),(R (R u29 Z1483 29) u61 61)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u93 Z1534 93),Z3618,(R Z5692 u127 127)⟩,⟨Z499,Z1947,Z4320,(R Z7165 u71 71)⟩,⟨Z1005,(R u113 Z2516 113),(R Z4982 u12 12),(R Z7793 u64 64)⟩,⟨Z1349,(R u124 Z2976 124),(R Z5172 u107 107),Z1349⟩⟩,⟨⟨(R u1 Z91 1),(R u113 (R u65 Z1695 65) 113),Z3762,(R Z5756 u112 112)⟩,⟨(R u45 (R u29 Z628 29) 45),(R u56 (R u39 Z2036 39) 56),Z4516,(R (R Z7482 u64 64) u80 80)⟩,⟨(R u93 Z1077 93),(R u113 Z2556 113),(R Z5012 u12 12),(R u93 Z1077 93)⟩,⟨(R Z1408 u95 95),(R u124 (R Z3099 u108 108) 124),(R Z5397 u107 107),(R Z1408 u95 95)⟩⟩,⟨⟨(R Z270 u8 8),(R (R Z1813 u103 103) u107 107),Z3875,(R (R (R Z6792 u64 64) u68 68) u80 80)⟩,⟨(R u113 (R u65 Z872 65) 113),(R (R Z2186 u105 105) u108 108),(R Z4672 u127 127),(R Z7604 u64 64)⟩,⟨Z1144,(R u113 Z2617 113),Z5089,Z1144⟩,⟨(R u124 Z1452 124),Z3335,Z5474,(R u124 Z1452 124)⟩⟩,⟨⟨(R (R u72 (R Z403 u71 71) 72) u80 80),(R u44 Z1836 44),(R Z4088 u12 12),(R Z6845 u68 68)⟩,⟨Z936,(R u45 Z2336 45),(R Z4941 u12 12),(R Z7711 u64 64)⟩,⟨(R u72 Z1241 72),(R (R Z2784 u120 120) u126 126),Z5129,(R u72 Z1241 72)⟩,⟨(R (R (R u93 (R Z1499 u77 77) 93) u95 95) u125 125),Z3491,Z5618,(R (R (R u93 (R Z1499 u77 77) 93) u95 95) u125 125)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z1606,Z3633,Z5710⟩,⟨Z503,Z1963,(R Z4352 u112 112),(R Z7400 u80 80)⟩,⟨Z1020,Z2522,(R (R Z4990 u12 12) u127 127),Z7813⟩,⟨Z1355,(R Z2997 u126 126),(R (R Z5186 u112 112) u127 127),Z1355⟩⟩,⟨⟨(R u75 (R u65 Z129 65) 75),Z1736,Z3799,(R (R Z5782 u112 112) u127 127)⟩,⟨Z695,(R u72 Z2069 72),(R Z4552 u127 127),(R Z7506 u24 24)⟩,⟨Z1101,(R u49 Z2579 49),(R (R Z5020 u12 12) u127 127),Z1101⟩,⟨Z1418,(R u124 (R Z3103 u108 108) 124),(R Z5437 u107 107),Z1418⟩⟩,⟨⟨(R u72 Z284 72),(R u44 Z1820 44),Z3879,(R (R Z6805 u64 64) u68 68)⟩,⟨Z894,(R u44 Z2244 44),(R Z4905 u12 12),(R Z7643 u24 24)⟩,⟨(R u87 Z1175 87),(R u124 Z2668 124),(R Z5096 u107 107),(R u87 Z1175 87)⟩,⟨(R u124 Z1457 124),Z3352,(R (R Z5494 u107 107) u112 112),(R u124 Z1457 124)⟩⟩,⟨⟨Z459,Z1850,Z4140,(R (R Z6855 u64 64) u68 68)⟩,⟨(R u87 Z968 87),(R u44 Z2453 44),(R (R Z4947 u12 12) u112 112),(R Z7729 u64 64)⟩,⟨(R u93 Z1281 93),(R u56 (R u39 Z2795 39) 56),(R Z5137 u127 127),(R u93 Z1281 93)⟩,⟨(R u62 (R u29 Z1504 29) 62),Z3505,(R Z5637 u127 127),(R u62 (R u29 Z1504 29) 62)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u62 (R u29 Z1509 29) 62),Z3575,(R Z5662 u127 127)⟩,⟨Z488,(R (R Z1869 u68 68) u108 108),Z4164,(R (R Z6880 u64 64) u68 68)⟩,⟨Z991,(R u113 Z2507 113),(R Z4956 u12 12),(R Z7758 u64 64)⟩,⟨Z1323,(R (R u56 (R Z2864 u24 24) 56) u64 64),Z5150,Z1323⟩⟩,⟨⟨(R u65 Z66 65),(R (R Z1631 u24 24) u64 64),Z3677,(R Z5719 u107 107)⟩,⟨(R u79 (R u75 Z539 75) 79),(R u39 Z1983 39),(R Z4452 u112 112),(R (R Z7431 u24 24) u80 80)⟩,⟨Z1033,(R u49 Z2531 49),(R (R Z4997 u12 12) u112 112),(R Z7847 u64 64)⟩,⟨Z1369,(R u124 Z3080 124),Z5366,Z1369⟩⟩,⟨⟨(R Z165 u12 12),Z1760,Z3830,(R (R Z5810 u112 112) u127 127)⟩,⟨(R (R (R Z720 u77 77) u80 80) u110 110),(R u44 Z2151 44),(R Z4588 u127 127),(R Z7538 u64 64)⟩,⟨Z1128,(R u113 Z2604 113),(R (R Z5041 u12 12) u127 127),Z1128⟩,⟨(R u124 Z1443 124),(R u62 (R Z3183 u61 61) 62),(R Z5453 u127 127),(R u124 Z1443 124)⟩⟩,⟨⟨(R u72 Z289 72),(R u44 Z1827 44),Z3884,(R (R Z6820 u24 24) u68 68)⟩,⟨Z923,(R (R (R u45 Z2312 45) u47 47) u61 61),(R Z4911 u12 12),(R (R Z7677 u24 24) u64 64)⟩,⟨(R (R u87 (R Z1200 u71 71) 87) u95 95),Z2734,Z5118,(R (R u87 (R Z1200 u71 71) 87) u95 95)⟩,⟨(R u29 Z1470 29),Z3417,Z5598,(R u29 Z1470 29)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u93 Z1529 93),Z3613,(R Z5675 u112 112)⟩,⟨Z496,Z1943,Z4276,Z7029⟩,⟨Z998,(R u113 Z2513 113),(R (R Z4961 u12 12) u112 112),(R Z7775 u64 64)⟩,⟨Z1343,(R u62 Z2953 62),(R Z5159 u107 107),Z1343⟩⟩,⟨⟨(R u65 Z70 65),(R (R Z1656 u80 80) u95 95),Z3758,(R Z5737 u127 127)⟩,⟨(R u79 (R u75 Z555 75) 79),Z2030,(R Z4496 u112 112),(R Z7445 u80 80)⟩,⟨(R Z1040 u68 68),(R u113 Z2551 113),(R (R Z5006 u12 12) u107 107),(R Z1040 u68 68)⟩,⟨(R u75 Z1389 75),(R u124 Z3091 124),(R Z5376 u107 107),(R u75 Z1389 75)⟩⟩,⟨⟨(R (R (R Z244 u71 71) u77 77) u101 101),Z1765,Z3868,(R (R Z6763 u64 64) u68 68)⟩,⟨(R u49 (R u1 Z840 1) 49),(R (R (R Z2183 u105 105) u108 108) u110 110),(R Z4604 u112 112),(R Z7563 u64 64)⟩,⟨Z1139,(R u113 Z2614 113),Z5081,Z1139⟩,⟨(R u124 Z1449 124),(R (R Z3237 u47 47) u61 61),(R Z5459 u112 112),(R u124 Z1449 124)⟩⟩,⟨⟨(R u72 Z395 72),(R u44 Z1832 44),(R Z4064 u12 12),(R (R Z6838 u64 64) u68 68)⟩,⟨Z932,(R u45 Z2333 45),(R (R Z4916 u12 12) u112 112),(R (R Z7684 u24 24) u64 64)⟩,⟨(R u87 Z1232 87),(R u56 Z2750 56),(R Z5126 u127 127),(R u87 Z1232 87)⟩,⟨(R u93 Z1485 93),Z3456,(R Z5603 u112 112),(R u93 Z1485 93)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u29 Z1554 29),Z3619,(R (R Z5697 u107 107) u127 127)⟩,⟨Z500,Z1948,Z4332,(R Z7203 u24 24)⟩,⟨Z1009,(R u113 Z2517 113),(R Z4984 u12 12),(R Z7795 u64 64)⟩,⟨Z1352,(R u124 Z2986 124),(R Z5177 u127 127),Z1352⟩⟩,⟨⟨(R u1 Z92 1),(R u113 (R u65 Z1701 65) 113),Z3763,(R Z5769 u112 112)⟩,⟨Z671,(R u56 (R u39 Z2038 39) 56),Z4528,(R (R Z7485 u64 64) u80 80)⟩,⟨(R u93 (R u87 Z1082 87) 93),(R u113 Z2557 113),(R Z5014 u12 12),(R u93 (R u87 Z1082 87) 93)⟩,⟨Z1413,(R u124 Z3100 124),(R (R Z5411 u112 112) u127 127),Z1413⟩⟩,⟨⟨(R u72 Z275 72),(R Z1814 u103 103),Z3876,(R (R Z6794 u24 24) u68 68)⟩,⟨(R u113 (R u65 Z875 65) 113),(R u44 Z2192 44),(R (R Z4676 u107 107) u112 112),(R Z7622 u64 64)⟩,⟨Z1145,Z2628,Z5090,Z1145⟩,⟨(R u124 Z1454 124),Z3337,(R Z5476 u112 112),(R u124 Z1454 124)⟩⟩,⟨⟨(R (R u72 (R (R Z404 u68 68) u71 71) 72) u80 80),(R u44 Z1838 44),(R (R Z4104 u12 12) u112 112),(R Z6846 u68 68)⟩,⟨(R Z959 u23 23),(R u62 (R u45 Z2337 45) 62),(R Z4942 u12 12),(R Z7722 u64 64)⟩,⟨(R u72 Z1244 72),(R (R Z2786 u120 120) u126 126),Z5131,(R u72 Z1244 72)⟩,⟨(R u29 Z1501 29),Z3493,(R Z5619 u107 107),(R u29 Z1501 29)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z1627 u24 24),Z3639,(R Z5711 u107 107)⟩,⟨Z504,(R (R Z1971 u101 101) u110 110),(R Z4368 u127 127),(R Z7408 u80 80)⟩,⟨Z1022,(R u49 Z2524 49),(R Z4991 u12 12),(R Z7814 u64 64)⟩,⟨Z1356,Z2999,(R Z5322 u112 112),Z1356⟩⟩,⟨⟨(R u65 Z130 65),Z1737,Z3823,(R Z5796 u107 107)⟩,⟨Z696,(R (R (R Z2077 u103 103) u112 112) u120 120),Z4556,(R Z7507 u24 24)⟩,⟨Z1114,(R u49 Z2588 49),(R Z5022 u12 12),Z1114⟩,⟨Z1424,(R u124 (R Z3104 u108 108) 124),(R Z5438 u112 112),Z1424⟩⟩,⟨⟨(R u72 Z285 72),Z1821,Z3880,(R (R Z6806 u24 24) u68 68)⟩,⟨Z906,(R u44 Z2247 44),(R Z4906 u12 12),(R Z7646 u24 24)⟩,⟨(R u87 Z1181 87),(R u124 Z2669 124),(R Z5097 u112 112),(R u87 Z1181 87)⟩,⟨(R u124 Z1458 124),Z3357,(R (R Z5502 u112 112) u127 127),(R u124 Z1458 124)⟩⟩,⟨⟨Z478,Z1856,Z4144,(R (R Z6862 u64 64) u68 68)⟩,⟨(R u87 Z969 87),(R (R Z2459 u47 47) u64 64),(R (R Z4951 u12 12) u127 127),(R Z7731 u64 64)⟩,⟨(R u93 Z1286 93),(R (R (R Z2834 u103 103) u120 120) u127 127),Z5141,(R u93 Z1286 93)⟩,⟨(R u29 Z1505 29),Z3528,(R (R Z5646 u112 112) u127 127),(R u29 Z1505 29)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u62 (R u29 Z1510 29) 62),Z3581,(R Z5667 u112 112)⟩,⟨Z489,(R u45 (R u39 Z1873 39) 45),(R Z4168 u107 107),(R (R Z6882 u64 64) u68 68)⟩,⟨Z992,(R u113 Z2508 113),(R Z4957 u12 12),Z7761⟩,⟨Z1328,(R (R u56 (R Z2865 u24 24) 56) u64 64),(R Z5151 u107 107),Z1328⟩⟩,⟨⟨(R u65 Z67 65),(R (R Z1632 u24 24) u64 64),Z3732,(R Z5720 u112 112)⟩,⟨(R u79 (R u75 Z543 75) 79),(R u39 Z1984 39),Z4472,(R (R (R Z7433 u24 24) u64 64) u80 80)⟩,⟨(R Z1036 u68 68),(R u49 Z2532 49),(R Z5002 u12 12),(R Z7848 u64 64)⟩,⟨(R Z1383 u11 11),(R u124 Z3083 124),(R Z5368 u112 112),(R Z1383 u11 11)⟩⟩,⟨⟨(R (R Z166 u8 8) u12 12),Z1761,Z3854,(R (R Z5846 u112 112) u127 127)⟩,⟨(R (R (R Z721 u77 77) u80 80) u110 110),(R u44 Z2152 44),Z4596,(R Z7556 u64 64)⟩,⟨Z1132,(R u113 Z2605 113),(R (R (R Z5046 u12 12) u107 107) u127 127),Z1132⟩,⟨Z1444,(R (R (R Z3232 u47 47) u61 61) u64 64),Z5454,Z1444⟩⟩,⟨⟨Z291,Z1828,Z3885,(R (R Z6823 u24 24) u68 68)⟩,⟨Z927,(R u45 Z2330 45),(R Z4912 u12 12),(R Z7678 u24 24)⟩,⟨(R u87 Z1228 87),(R u62 (R u56 Z2736 56) 62),Z5120,(R u87 Z1228 87)⟩,⟨(R u29 Z1474 29),Z3451,Z5599,(R u29 Z1474 29)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u93 Z1531 93),Z3614,(R Z5679 u127 127)⟩,⟨Z497,Z1945,Z4288,(R (R (R Z7081 u64 64) u71 71) u80 80)⟩,⟨Z999,(R u113 Z2514 113),(R (R Z4965 u12 12) u127 127),(R Z7786 u64 64)⟩,⟨Z1344,(R u62 Z2965 62),(R Z5160 u112 112),Z1344⟩⟩,⟨⟨(R u65 Z71 65),(R (R Z1657 u80 80) u95 95),Z3759,(R (R Z5738 u107 107) u112 112)⟩,⟨(R (R u75 Z562 75) u107 107),(R u39 Z2032 39),Z4513,(R (R Z7460 u64 64) u80 80)⟩,⟨Z1042,(R u113 Z2552 113),(R (R Z5007 u12 12) u112 112),Z1042⟩,⟨(R u75 Z1394 75),(R u124 Z3093 124),(R Z5381 u127 127),(R u75 Z1394 75)⟩⟩,⟨⟨Z247,(R u39 Z1770 39),Z3873,(R (R Z6783 u68 68) u80 80)⟩,⟨(R u49 (R u1 Z846 1) 49),(R (R (R Z2184 u105 105) u108 108) u110 110),(R Z4652 u107 107),(R Z7572 u24 24)⟩,⟨Z1142,(R u113 Z2615 113),(R Z5083 u112 112),Z1142⟩,⟨Z1450,(R (R (R (R Z3314 u112 112) u120 120) u126 126) u127 127),(R Z5463 u127 127),Z1450⟩⟩,⟨⟨(R (R u72 (R (R Z400 u68 68) u71 71) 72) u80 80),(R u44 Z1833 44),(R Z4080 u12 12),(R Z6839 u68 68)⟩,⟨Z933,(R u45 Z2334 45),(R (R Z4920 u12 12) u127 127),(R Z7696 u64 64)⟩,⟨(R u87 (R u72 Z1233 72) 87),(R u62 Z2754 62),Z5127,(R u87 (R u72 Z1233 72) 87)⟩,⟨(R u93 Z1486 93),Z3458,(R Z5612 u112 112),(R u93 Z1486 93)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u29 Z1557 29),Z3620,(R (R Z5701 u112 112) u127 127)⟩,⟨Z501,Z1950,Z4336,(R Z7247 u64 64)⟩,⟨Z1017,(R u113 Z2518 113),(R (R Z4985 u12 12) u107 107),Z7810⟩,⟨Z1353,(R u124 Z2987 124),(R (R Z5178 u107 107) u112 112),Z1353⟩⟩,⟨⟨(R u1 Z104 1),Z1712,Z3764,(R Z5773 u127 127)⟩,⟨Z682,(R u56 Z2044 56),(R Z4532 u107 107),(R Z7489 u24 24)⟩,⟨(R u93 (R u87 Z1083 87) 93),(R u113 Z2558 113),(R (R Z5015 u12 12) u107 107),(R u93 (R u87 Z1083 87) 93)⟩,⟨Z1414,(R u124 (R Z3101 u108 108) 124),Z5432,Z1414⟩⟩,⟨⟨(R u72 Z276 72),(R (R Z1817 u103 103) u107 107),Z3877,(R Z6796 u68 68)⟩,⟨(R u113 (R u65 Z876 65) 113),(R u44 Z2197 44),(R (R Z4692 u107 107) u127 127),Z7625⟩,⟨Z1146,(R Z2652 u60 60),Z5092,Z1146⟩,⟨(R u124 Z1455 124),Z3339,(R Z5488 u107 107),(R u124 Z1455 124)⟩⟩,⟨⟨(R u75 (R u65 Z434 65) 75),Z1845,(R (R Z4120 u12 12) u127 127),(R (R Z6847 u64 64) u68 68)⟩,⟨Z960,(R u45 Z2338 45),(R Z4943 u12 12),Z7725⟩,⟨Z1254,Z2787,(R Z5132 u107 107),Z1254⟩,⟨(R u29 Z1502 29),Z3495,(R Z5620 u112 112),(R u29 Z1502 29)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z1628 u24 24) u64 64),Z3641,(R Z5712 u112 112)⟩,⟨Z506,(R (R Z1972 u101 101) u110 110),Z4428,(R (R Z7410 u64 64) u80 80)⟩,⟨Z1024,(R u49 Z2525 49),(R Z4992 u12 12),Z7835⟩,⟨Z1357,Z3018,(R Z5347 u112 112),Z1357⟩⟩,⟨⟨(R (R Z162 u8 8) u12 12),Z1749,Z3826,(R Z5801 u127 127)⟩,⟨Z714,Z2136,Z4564,Z7517⟩,⟨(R Z1117 u24 24),(R u49 Z2591 49),(R (R Z5023 u12 12) u107 107),(R Z1117 u24 24)⟩,⟨(R (R Z1437 u12 12) u60 60),(R (R u62 (R Z3180 u61 61) 62) u64 64),Z5443,(R (R Z1437 u12 12) u60 60)⟩⟩,⟨⟨(R u72 Z286 72),Z1822,Z3881,(R Z6808 u68 68)⟩,⟨Z907,(R u44 Z2253 44),(R Z4908 u12 12),(R Z7654 u24 24)⟩,⟨(R (R u87 (R Z1195 u71 71) 87) u95 95),(R u124 Z2674 124),(R Z5101 u127 127),(R (R u87 (R Z1195 u71 71) 87) u95 95)⟩,⟨(R u124 Z1459 124),Z3359,Z5591,(R u124 Z1459 124)⟩⟩,⟨⟨(R Z482 u12 12),(R Z1865 u108 108),Z4148,(R (R Z6873 u64 64) u68 68)⟩,⟨(R u87 Z980 87),(R u49 Z2490 49),(R Z4953 u12 12),Z7735⟩,⟨(R u93 Z1287 93),(R u56 Z2843 56),(R Z5142 u107 107),(R u93 Z1287 93)⟩,⟨(R u29 Z1506 29),Z3531,Z5654,(R u29 Z1506 29)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p12523 ok12523)
