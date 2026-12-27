import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1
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
private def s36950 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3162411) (lf 127557308317776) (lf 57349)) (node (lf 253979) (lf 963880284506996808) (lf 253979) (lf 253979)) (node (lf 46734412161093) (lf 900815587817979950) (lf 46734412161093) (lf 46734412161093)) (node (lf 6510338127) (lf 972855593964519432) (lf 6510338127) (lf 6510338127))) (node (node (lf 40133852274697) (lf 3424599) (lf 936849882931986480) (lf 40133852274697)) (node (lf 15637880999) (lf 819734300642934800) (lf 15637880999) (lf 15637880999)) (node (lf 8560262142083443769540) (lf 7896071254737473241142) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 15638241445) (lf 1153030365385375752) (lf 15638241445) (lf 15638241445))) (node (node (lf 96216999387271) (lf 954842291477438480) (lf 972886384317087812) (lf 96216999387271)) (node (lf 16308953267) (lf 819738698689445912) (lf 16308953267) (lf 16308953267)) (node (lf 123159329702032) (lf 891797947766325260) (lf 123159329702032) (lf 123159329702032)) (node (lf 7315529777) (lf 1153049057485979662) (lf 7315529777) (lf 7315529777))) (node (node (lf 954848893111279762) (lf 819744752982736926) (lf 140753462034542) (lf 954848893111279762)) (node (lf 11584834534455200006170) (lf 864776895462899740) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 119311441649815) (lf 891802896575283236) (lf 119311441649815) (lf 119311441649815)) (node (lf 17248936127) (lf 9002947939163911618582) (lf 17248936127) (lf 17248936127)))) (node (node (node (lf 7158066364012550996100) (lf 3506487) (lf 17181769832) (lf 7158066364012550996100)) (node (lf 1302559) (lf 123158389325902) (lf 1302559) (lf 1302559)) (node (lf 47834058006599) (lf 7822284274044454305838) (lf 47834058006599) (lf 47834058006599)) (node (lf 193520556818512) (lf 9127198728) (lf 193520556818512) (lf 193520556818512))) (node (node (lf 10268778629) (lf 3162467) (lf 118761215098928) (lf 10268778629)) (node (lf 1433771) (lf 864770298393133072) (lf 1433771) (lf 1433771)) (node (lf 59928820162629) (lf 105558351380544) (lf 59928820162629) (lf 59928820162629)) (node (lf 6912794663) (lf 8781713103371979554824) (lf 6912794663) (lf 6912794663))) (node (node (lf 44533509398543) (lf 107212584681496) (lf 1108004268743245892) (lf 44533509398543)) (node (lf 65424767508519) (lf 7896071238244798824472) (lf 65424767508519) (lf 65424767508519)) (node (lf 51132995510293) (lf 936833944174329870) (lf 51132995510293) (lf 51132995510293)) (node (lf 16309182643) (lf 134150351650836) (lf 16309182643) (lf 16309182643))) (node (node (lf 100615582834835) (lf 954858784151855150) (lf 100615582834835) (lf 100615582834835)) (node (lf 4094074909) (lf 7896161312436369653788) (lf 4094074909) (lf 4094074909)) (node (lf 123709622509721) (lf 14496784432) (lf 123709622509721) (lf 123709622509721)) (node (lf 3416479) (lf 107763280150566) (lf 3416479) (lf 3416479)))) (node (node (node (lf 10000375941) (lf 3260741) (lf 1153029267752779812) (lf 10000375941)) (node (lf 417827) (lf 7895891089861657165840) (lf 417827) (lf 417827)) (node (lf 44535120453701) (lf 8265096203806836424750) (lf 44535120453701) (lf 44535120453701)) (node (lf 827427) (lf 8781388844198808289288) (lf 827427) (lf 827427))) (node (node (lf 7453250302387237781643) (lf 3408249) (lf 140753461166128) (lf 7453250302387237781643)) (node (lf 1433647) (lf 1008885487811280912) (lf 1433647) (lf 1433647)) (node (lf 61029271330887) (lf 8265105225299742343240) (lf 61029271330887) (lf 61029271330887)) (node (lf 15638241481) (lf 828739301008605196) (lf 15638241481) (lf 15638241481))) (node (node (lf 114358941221000) (lf 734173611149213724) (lf 1098997069622706246) (lf 114358941221000)) (node (lf 135801968418967) (lf 6715326497336932417564) (lf 135801968418967) (lf 135801968418967)) (node (lf 121510599237781) (lf 10403102742) (lf 121510599237781) (lf 121510599237781)) (node (lf 134706416615636) (lf 1108004265522020372) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 7895918115861830975622) (lf 116561319460916) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1581247) (lf 86866653511710) (lf 1581247) (lf 1581247)) (node (lf 778323) (lf 1107993270875504708) (lf 778323) (lf 778323)) (node (lf 3457297) (lf 15972810800) (lf 3457297) (lf 3457297)))) (node (node (node (lf 4764917767) (lf 3490125) (lf 8560172046994641551398) (lf 4764917767)) (node (lf 56628003266567) (lf 7084261372214724771856) (lf 56628003266567) (lf 56628003266567)) (node (lf 119311039013063) (lf 954873077803057204) (lf 119311039013063) (lf 119311039013063)) (node (lf 1990819) (lf 7674674271766769500168) (lf 1990819) (lf 1990819))) (node (node (lf 1171471) (lf 878285499884830736) (lf 8781587028970692018232) (lf 1171471)) (node (lf 855780147877691534) (lf 6715326495137909162008) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 44535523123217) (lf 85221278351368) (lf 44535523123217) (lf 44535523123217)) (node (lf 15906717924) (lf 130851414065166) (lf 15906717924) (lf 15906717924))) (node (node (lf 29139004497941) (lf 85767007789084) (lf 8781695128555888640080) (lf 29139004497941)) (node (lf 4362543157) (lf 8264925057125391384604) (lf 4362543157) (lf 4362543157)) (node (lf 47834326425623) (lf 13288824902) (lf 47834326425623) (lf 47834326425623)) (node (lf 7986913337) (lf 17181098006) (lf 7986913337) (lf 7986913337))) (node (node (lf 101715094462613) (lf 900825483422752832) (lf 101715094462613) (lf 101715094462613)) (node (lf 106115624304824) (lf 900806791993557022) (lf 106115624304824) (lf 106115624304824)) (node (lf 6510321749) (lf 135254427000950) (lf 6510321749) (lf 6510321749)) (node (lf 3408159) (lf 14497120324) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 1204357) (lf 3522863) (lf 135253889826896) (lf 1204357)) (node (lf 1269907) (lf 5235114051) (lf 1269907) (lf 1269907)) (node (lf 97926681079912863791333380) (lf 963865983540690990) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 6375989279) (lf 7231790284410349322248) (lf 6375989279) (lf 6375989279))) (node (node (lf 9740205143286557491204) (lf 3440987) (lf 891820483057057840) (lf 9740205143286557491204)) (node (lf 15637717129) (lf 79170072117264) (lf 15637717129) (lf 15637717129)) (node (lf 8560262142083443769480) (lf 8265042165009354391606) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16443547845) (lf 8781587002582412951560) (lf 16443547845) (lf 16443547845))) (node (node (lf 6420178585566483398790) (lf 1008885487811190800) (lf 1153030369411907652) (lf 6420178585566483398790)) (node (lf 31339638464533) (lf 83568118628376) (lf 31339638464533) (lf 31339638464533)) (node (lf 5839151123) (lf 1071941932861472780) (lf 5839151123) (lf 5839151123)) (node (lf 1657385142991847472) (lf 82473304375316) (lf 1657385142991847472) (lf 1657385142991847472))) (node (node (lf 1237015) (lf 107212987547678) (lf 8781713156148537688168) (lf 1237015)) (node (lf 1548443) (lf 8265006121918684200988) (lf 1548443) (lf 1548443)) (node (lf 135804653068487) (lf 882796796832153638) (lf 135804653068487) (lf 135804653068487)) (node (lf 140753462083774) (lf 11006246948) (lf 140753462083774) (lf 140753462083774)))) (node (node (node (lf 2483101701) (lf 3522875) (lf 17181802604) (lf 2483101701)) (node (lf 10551960982613777399822) (lf 1008923970718318659) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 98531217785703672605851654) (lf 900815588220796974) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 141302345490641) (lf 114358336749576) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 110511187435657) (lf 3285391) (lf 1098992666072973360) (lf 110511187435657)) (node (lf 11476967565) (lf 8265006115321614434320) (lf 11476967565) (lf 11476967565)) (node (lf 59928551661581) (lf 954868679756595264) (lf 59928551661581) (lf 59928551661581)) (node (lf 15638257831) (lf 1153052355618258952) (lf 15638257831) (lf 15638257831))) (node (node (lf 44533509398537) (lf 864774695835664408) (lf 1153051260133146692) (lf 44533509398537)) (node (lf 93696104730989123407855638) (lf 8265042148516679974936) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 12544308438262509879316) (lf 1107970730014720014) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 7852679253) (lf 7674593213570546450452) (lf 7852679253) (lf 7852679253))) (node (node (lf 118208171548823) (lf 105557411659811) (lf 118208171548823) (lf 118208171548823)) (node (lf 12953559197) (lf 6715398556030482104350) (lf 12953559197) (lf 12953559197)) (node (lf 119311307448473) (lf 17181138992) (lf 119311307448473) (lf 119311307448473)) (node (lf 3547567) (lf 127554489745446) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13221666949) (lf 3211591) (lf 1062968270321975332) (lf 13221666949)) (node (lf 1466531) (lf 702640710196887568) (lf 1466531) (lf 1466531)) (node (lf 44535120453641) (lf 100060658843700) (lf 44535120453641) (lf 44535120453641)) (node (lf 1925349) (lf 972868788104249352) (lf 1925349) (lf 1925349))) (node (node (lf 15944059559941) (lf 3187075) (lf 972885284000137272) (lf 15944059559941)) (node (lf 61026184060943) (lf 5829873772398985314328) (lf 61026184060943) (lf 61026184060943)) (node (lf 100948774286038799349235726) (lf 963886874261880908) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 15906726091) (lf 8560181039900245147660) (lf 15906726091) (lf 15906726091))) (node (node (lf 3422740499) (lf 878297595318222876) (lf 9003056051943247773766) (lf 3422740499)) (node (lf 9076653869361651925142) (lf 711654508266242076) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 134705007206597) (lf 882790749182656534) (lf 134705007206597) (lf 134705007206597)) (node (lf 7986896951) (lf 1153055654958497812) (lf 7986896951) (lf 7986896951))) (node (node (lf 7896026205551422750854) (lf 123156241842228) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12819226783) (lf 7084369466302363254814) (lf 12819226783) (lf 12819226783)) (node (lf 1827037) (lf 1044943975603830854) (lf 1827037) (lf 1827037)) (node (lf 3326229) (lf 107764488110136) (lf 3326229) (lf 3326229)))) (node (node (node (lf 11208302727) (lf 3440975) (lf 972891879862042662) (lf 11208302727)) (node (lf 10847144912192639614982) (lf 7822131135164449013776) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 119310502125705) (lf 116553870311476) (lf 119310502125705) (lf 119310502125705)) (node (lf 7315726437) (lf 7305793433487435923464) (lf 7315726437) (lf 7315726437))) (node (node (lf 43432789811215) (lf 878288798419763216) (lf 1044953873154637880) (lf 43432789811215)) (node (lf 1071961176664227982) (lf 711652309242986520) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 5436448841) (lf 118757658787848) (lf 5436448841) (lf 5436448841)) (node (lf 7449731119) (lf 8781388847497343172622) (lf 7449731119) (lf 7449731119))) (node (node (lf 46732801187861) (lf 107212853329948) (lf 8781713142954398154832) (lf 46732801187861)) (node (lf 106115288719513) (lf 85767007666204) (lf 106115288719513) (lf 106115288719513)) (node (lf 12618104422856248672326) (lf 1769627) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 206716105818168) (lf 828744798566744086) (lf 206716105818168) (lf 206716105818168))) (node (node (lf 101715094446217) (lf 954868679756505152) (lf 101715094446217) (lf 101715094446217)) (node (lf 140750441922744) (lf 8265042151815214858270) (lf 140750441922744) (lf 140750441922744)) (node (lf 6241820749) (lf 1099009161364930670) (lf 6241820749) (lf 6241820749)) (node (lf 3522847) (lf 134153572876356) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 1204359) (lf 3277107) (lf 15973679214) (lf 1204359)) (node (lf 10478164998020038606860) (lf 117653516156995) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 117111478853765) (lf 819750794793762862) (lf 117111478853765) (lf 117111478853765)) (node (lf 1827031) (lf 8781316786604770230280) (lf 1827031) (lf 1827031))) (node (node (lf 9731907719) (lf 3318163) (lf 1071964470836232240) (lf 9731907719)) (node (lf 127554490237064) (lf 7084369458605781860368) (lf 127554490237064) (lf 127554490237064)) (node (lf 7181279307) (lf 963870381587415094) (lf 7181279307) (lf 7181279307)) (node (lf 7449944167) (lf 1044953869933412360) (lf 7449944167) (lf 7449944167))) (node (node (lf 783713206245908614) (lf 878287699444989976) (lf 8781587035567761784900) (lf 783713206245908614)) (node (lf 93089501971846011145191444) (lf 7084369463003828371480) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 14295916691) (lf 698140415144149006) (lf 14295916691) (lf 14295916691)) (node (lf 7986896979) (lf 101165002326036) (lf 7986896979) (lf 7986896979))) (node (node (lf 30238650327059) (lf 1008913529518686238) (lf 1153052362329145452) (lf 30238650327059)) (node (lf 1466539) (lf 7896107269240841109532) (lf 1466539) (lf 1466539)) (node (lf 9076798002144061571222) (lf 1044926383417786406) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3162371) (lf 114360215797796) (lf 3162371) (lf 3162371)))) (node (node (node (lf 4630618117) (lf 3440961) (lf 135256305746036) (lf 4630618117)) (node (lf 999886538786652302) (lf 6420151563962208682000) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 118210990497927) (lf 95662746730542) (lf 118210990497927) (lf 118210990497927)) (node (lf 141302345441489) (lf 130851011411976) (lf 141302345441489) (lf 141302345441489))) (node (node (lf 1006739467) (lf 3482023) (lf 130856380121136) (lf 1006739467)) (node (lf 15906349221) (lf 7896107262643771342864) (lf 15906349221) (lf 15906349221)) (node (lf 100344827939109294114947084) (lf 8265096213702441074752) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16577781959) (lf 107761535320076) (lf 16577781959) (lf 16577781959))) (node (node (lf 79724190736521) (lf 83568118751256) (lf 8707800060372300988486) (lf 79724190736521)) (node (lf 101717107957911) (lf 1008889885857775640) (lf 101717107957911) (lf 101717107957911)) (node (lf 119311307530437) (lf 738675560972320788) (lf 119311307530437) (lf 119311307530437)) (node (lf 958517) (lf 9002893894868871446548) (lf 958517) (lf 958517))) (node (node (lf 100615985488019) (lf 10939367476) (lf 100615985488019) (lf 100615985488019)) (node (lf 4362592303) (lf 783713201815928862) (lf 4362592303) (lf 4362592303)) (node (lf 1008925627905638552) (lf 1071957876786708536) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 3326217) (lf 17181229094) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1006706695) (lf 3375433) (lf 118758396264486) (lf 1006706695)) (node (lf 1315106069256880132) (lf 702640711807500304) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 57729259970569) (lf 1008906378532012084) (lf 57729259970569) (lf 57729259970569)) (node (lf 1925351) (lf 882780298319101960) (lf 1925351) (lf 1925351))) (node (node (lf 86321394720907) (lf 3416479) (lf 7674737348549831868472) (lf 86321394720907)) (node (lf 91277957943850287122169894) (lf 7084252369413516525592) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 100949364644899552838074382) (lf 1008923970718318670) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 1941613) (lf 91268994875406) (lf 1941613) (lf 1941613))) (node (node (lf 12013723795) (lf 819744752848519196) (lf 1153052359779008582) (lf 12013723795)) (node (lf 1515577) (lf 783712100559470620) (lf 1515577) (lf 1515577)) (node (lf 9003002018649834406084) (lf 1044920335768289302) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 13798700558169410289718) (lf 108861718052886) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 31337759301641) (lf 864791188510081078) (lf 31337759301641) (lf 31337759301641)) (node (lf 11806208975238779568176) (lf 7896026205547059920926) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1827027) (lf 118761215713360) (lf 1827027) (lf 1827027)) (node (lf 3424537) (lf 127555697705016) (lf 3424537) (lf 3424537)))) (node (node (node (lf 13355835527) (lf 3342675) (lf 9002947947960004640806) (lf 13355835527)) (node (lf 15503581351) (lf 6715398548333900709904) (lf 15503581351) (lf 15503581351)) (node (lf 114912455598217) (lf 117653516173364) (lf 114912455598217) (lf 114912455598217)) (node (lf 7315693637) (lf 9002893888271801679880) (lf 7315693637) (lf 7315693637))) (node (node (lf 43433863536651) (lf 819744752043212816) (lf 1108004267937939512) (lf 43433863536651)) (node (lf 4362477585) (lf 783709901536215064) (lf 4362477585) (lf 4362477585)) (node (lf 5436448785) (lf 698136016963354636) (lf 5436448785) (lf 5436448785)) (node (lf 7449976937) (lf 1098956382188994574) (lf 7449976937) (lf 7449976937))) (node (node (lf 117108257235091) (lf 963859940924637212) (lf 1153052360450097232) (lf 117108257235091)) (node (lf 516157) (lf 1008892084880834588) (lf 516157) (lf 516157)) (node (lf 12618104422856248573974) (lf 16375832692) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 208914994790460) (lf 9002839852772854530070) (lf 208914994790460) (lf 208914994790460))) (node (node (lf 828746454143238280) (lf 1008913531800387648) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 581699) (lf 1008893184392658974) (lf 581699) (lf 581699)) (node (lf 6241755165) (lf 140753864188020) (lf 6241755165) (lf 6241755165)) (node (lf 3260709) (lf 14497136710) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 1335435) (lf 3522869) (lf 129757942218856) (lf 1335435)) (node (lf 990878240020267148) (lf 116553870327875) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1026930679425286276) (lf 8264961095818015064110) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1585320401457348688) (lf 7674521149379438624776) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 13490004103) (lf 3473761) (lf 1044943972181000240) (lf 13490004103)) (node (lf 1400875) (lf 7822239221555506102288) (lf 1400875) (lf 1400875)) (node (lf 99740291179273090748661770) (lf 900825483825446976) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7449927751) (lf 8707908112678497615880) (lf 7449927751) (lf 7449927751))) (node (node (lf 26939175854093) (lf 783715955561054232) (lf 1044953873959944260) (lf 26939175854093)) (node (lf 1499191) (lf 7379562404179991855128) (lf 1499191) (lf 1499191)) (node (lf 8929188018558074372242) (lf 85221681004558) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16443662547) (lf 14496727060) (lf 16443662547) (lf 16443662547))) (node (node (lf 47830836371463) (lf 900815593925050414) (lf 47830836371463) (lf 47830836371463)) (node (lf 1548349) (lf 963856087936237596) (lf 1548349) (lf 1548349)) (node (lf 123709622509781) (lf 101165472088112) (lf 123709622509781) (lf 123709622509781)) (node (lf 3227907) (lf 135250937036836) (lf 3227907) (lf 3227907)))) (node (node (node (lf 9463472261) (lf 3547567) (lf 1153012775078117412) (lf 9463472261)) (node (lf 1335331) (lf 7379382255796850196496) (lf 1335331) (lf 1335331)) (node (lf 1035937878814244998) (lf 954858784151945262) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1153045214564942032) (lf 6125057697579801018376) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 13624254603) (lf 3211639) (lf 140753058463792) (lf 13624254603)) (node (lf 129754989936804) (lf 963849490866470928) (lf 129754989936804) (lf 129754989936804)) (node (lf 44535523106831) (lf 963880277192048712) (lf 44535523106831) (lf 44535523106831)) (node (lf 860263) (lf 127552744914956) (lf 860263) (lf 860263))) (node (node (lf 79724123619464) (lf 963853888912908312) (lf 1153035867104346182) (lf 79724123619464)) (node (lf 101717107859607) (lf 8265096191712208519192) (lf 101717107859607) (lf 101717107859607)) (node (lf 117112149942421) (lf 936833944576983060) (lf 117112149942421) (lf 117112149942421)) (node (lf 134706416615636) (lf 972891878654083092) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 118208171532423) (lf 5235040308) (lf 118208171532423) (lf 118208171532423)) (node (lf 4228243487) (lf 819741997224329246) (lf 4228243487) (lf 4228243487)) (node (lf 778333) (lf 936856485035114564) (lf 778333) (lf 778333)) (node (lf 3162383) (lf 13959299120) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1543626759) (lf 3375437) (lf 1153022670817132582) (lf 1543626759)) (node (lf 1876133) (lf 8264843985735028801552) (lf 1876133) (lf 1876133)) (node (lf 114912455614661) (lf 954868679756480564) (lf 114912455614661) (lf 114912455614661)) (node (lf 1990891) (lf 1044909887320358920) (lf 1990891) (lf 1990891))) (node (node (lf 9731940485) (lf 3539325) (lf 1153030368606601272) (lf 9731940485)) (node (lf 91277957943849737030778894) (lf 7895909108658213191704) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 5436465229) (lf 698140414741495816) (lf 5436465229) (lf 5436465229)) (node (lf 893029) (lf 114358739402766) (lf 893029) (lf 893029))) (node (node (lf 15944596496403) (lf 878307490923020316) (lf 1098997070293794896) (lf 15944596496403)) (node (lf 35737953558553) (lf 783712102170083356) (lf 35737953558553) (lf 35737953558553)) (node (lf 9003002017000365523092) (lf 1269808) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16577781943) (lf 129752439291926) (lf 16577781943) (lf 16577781943))) (node (node (lf 10330428896601853558792) (lf 954863182198366262) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1441187619047669808) (lf 864777995108745246) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1728667) (lf 1107999867945271376) (lf 1728667) (lf 1728667)) (node (lf 3473693) (lf 135252279214136) (lf 3473693) (lf 3473693)))) (node (node (node (lf 7305658333200028598407) (lf 3473749) (lf 1071975469710950438) (lf 7305658333200028598407)) (node (lf 12416508069) (lf 783705505234534416) (lf 12416508069) (lf 12416508069)) (node (lf 128107668971721) (lf 1008923970718318644) (lf 128107668971721) (lf 128107668971721)) (node (lf 6778560549) (lf 972886380290555912) (lf 6778560549) (lf 6778560549))) (node (node (lf 81605370723237347941498886) (lf 79169938022416) (lf 8781713129760258621496) (lf 81605370723237347941498886)) (node (lf 7717953587) (lf 783709903146827800) (lf 7717953587) (lf 7717953587)) (node (lf 123709085524113) (lf 747682759690207244) (lf 123709085524113) (lf 123709085524113)) (node (lf 7449944113) (lf 8707800029585975410702) (lf 7449944113) (lf 7449944113))) (node (node (lf 117108257235077) (lf 1008892084880957468) (lf 1108013066178445416) (lf 117108257235077)) (node (lf 516147) (lf 819740899323330588) (lf 516147) (lf 516147)) (node (lf 119311441748119) (lf 747687708499165220) (lf 119311441748119) (lf 119311441748119)) (node (lf 17249001711) (lf 7674737329858134196246) (lf 17249001711) (lf 17249001711))) (node (node (lf 972878684850667656) (lf 109956397858883) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 1630403) (lf 8265096195010743402526) (lf 1630403) (lf 1630403)) (node (lf 14832803997) (lf 78074452492296) (lf 14832803997) (lf 14832803997)) (node (lf 3211559) (lf 134153707094086) (lf 3211559) (lf 3211559)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3309867) (lf 129756331606096) (lf 77978150488493595035746308)) (node (lf 221195) (lf 1008916274136809507) (lf 221195) (lf 221195)) (node (lf 55531042086981) (lf 95662612316206) (lf 55531042086981) (lf 55531042086981)) (node (lf 6510338079) (lf 9002650693891923230728) (lf 6510338079) (lf 6510338079))) (node (node (lf 9739988966106397196292) (lf 3473751) (lf 1071957873766367280) (lf 9739988966106397196292)) (node (lf 15637733513) (lf 864770297587728400) (lf 15637733513) (lf 15637733513)) (node (lf 7969930299079227113608) (lf 8265006136212335362102) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16443613413) (lf 972891877848776712) (lf 16443613413) (lf 16443613413))) (node (node (lf 96217938927759) (lf 954870333050617872) (lf 8560181070686570725444) (lf 96217938927759)) (node (lf 16308920467) (lf 864774695634239512) (lf 16308920467) (lf 16308920467)) (node (lf 123159329702032) (lf 936833944040112140) (lf 123159329702032) (lf 123159329702032)) (node (lf 7047094321) (lf 1153051256509267982) (lf 7047094321) (lf 7047094321))) (node (node (lf 954846693886673028) (lf 864777994370547742) (lf 1108019663248212084) (lf 954846693886673028)) (node (lf 1564861) (lf 864776895597117468) (lf 1564861) (lf 1564861)) (node (lf 135804250415255) (lf 118758262923300) (lf 135804250415255) (lf 135804250415255)) (node (lf 140753999085790) (lf 1062968269382451222) (lf 140753999085790) (lf 140753999085790)))) (node (node (node (lf 1089541) (lf 3522871) (lf 130857722298476) (lf 1089541)) (node (lf 10551816850382935736334) (lf 963886874261880899) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 56630687948871) (lf 7896071250339426730030) (lf 56630687948871) (lf 56630687948871)) (node (lf 193520556802128) (lf 101164197019656) (lf 193520556802128) (lf 193520556802128))) (node (node (lf 110511187370117) (lf 3195235) (lf 1044949469739221040) (lf 110511187370117)) (node (lf 1400971) (lf 864770298527350800) (lf 1400971) (lf 1400971)) (node (lf 44535388872717) (lf 954868679756578880) (lf 44535388872717) (lf 44535388872717)) (node (lf 16040927463) (lf 9003074032256896827400) (lf 16040927463) (lf 16040927463))) (node (node (lf 26939175837705) (lf 819744752580083736) (lf 140751985475652) (lf 26939175837705)) (node (lf 65424633159703) (lf 8265006119719660945432) (lf 65424633159703) (lf 65424633159703)) (node (lf 64327135043605) (lf 118757658837006) (lf 64327135043605) (lf 64327135043605)) (node (lf 1108019665060905138) (lf 135249863294996) (lf 1108019665060905138) (lf 1108019665060905138))) (node (node (lf 118207768879251) (lf 1008913530592428078) (lf 118207768879251) (lf 118207768879251)) (node (lf 499765) (lf 8265096193911231774748) (lf 499765) (lf 499765)) (node (lf 119311441666201) (lf 127553751547952) (lf 119311441666201) (lf 119311441666201)) (node (lf 3449251) (lf 108862791794726) (lf 3449251) (lf 3449251)))) (node (node (node (lf 11074117765) (lf 3293509) (lf 972886382169604132) (lf 11074117765)) (node (lf 1351843) (lf 8264825971336519286800) (lf 1351843) (lf 1351843)) (node (lf 57729259987013) (lf 8265105211006091182126) (lf 57729259987013) (lf 57729259987013)) (node (lf 843843) (lf 9002749773083725561864) (lf 843843) (lf 843843))) (node (node (lf 1155085) (lf 3424633) (lf 140753863868464) (lf 1155085)) (node (lf 26941189349391) (lf 7896161305839299887120) (lf 26941189349391) (lf 26941189349391)) (node (lf 52232104501263) (lf 116553870327884) (lf 52232104501263) (lf 52232104501263)) (node (lf 128108541542600) (lf 7231952416195958210572) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 1204243) (lf 711654507528044572) (lf 1108004268877463622) (lf 1204243)) (node (lf 135801968320663) (lf 7084261378811794538524) (lf 135801968320663) (lf 135801968320663)) (node (lf 134704738771141) (lf 738675561106538518) (lf 134704738771141) (lf 134704738771141)) (node (lf 16443539668) (lf 9003056024455457079316) (lf 16443539668) (lf 16443539668))) (node (node (lf 7896026205551489900690) (lf 117658683621428) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 12819292335) (lf 954849988058710046) (lf 12819292335) (lf 12819292335)) (node (lf 778315) (lf 140750642962500) (lf 778315) (lf 778315)) (node (lf 3490065) (lf 16375513136) (lf 3490065) (lf 3490065)))) (node (node (node (lf 4765048839) (lf 3539277) (lf 1153029267886997542) (lf 4765048839)) (node (lf 10846928735012479320070) (lf 7379409277394614468624) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 128107132035271) (lf 963880277192015924) (lf 128107132035271) (lf 128107132035271)) (node (lf 1597603) (lf 972878683709046792) (lf 1597603) (lf 1597603))) (node (node (lf 17043571204107) (lf 734172510832263184) (lf 9002947957855609290808) (lf 17043571204107)) (node (lf 1071961176664260774) (lf 7084261376612771282968) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 6510223439) (lf 882790748243132424) (lf 6510223439) (lf 6510223439)) (node (lf 1957999) (lf 134149948997646) (lf 1957999) (lf 1957999))) (node (node (lf 46731190542357) (lf 107212853313564) (lf 9003056057440805912656) (lf 46731190542357)) (node (lf 3825639449) (lf 819740897712701468) (lf 3825639449) (lf 3825639449)) (node (lf 52232641372183) (lf 13959299099) (lf 52232641372183) (lf 52232641372183)) (node (lf 7986815033) (lf 6789140491931134230550) (lf 7986815033) (lf 7986815033))) (node (node (lf 101715094462601) (lf 900827140743299136) (lf 101715094462601) (lf 101715094462601)) (node (lf 1153027620231151800) (lf 900806792127774750) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 6510321741) (lf 1071984265065775208) (lf 6510321741) (lf 6510321741)) (node (lf 3440927) (lf 127556503011396) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 1335429) (lf 3211569) (lf 17181573200) (lf 1335429)) (node (lf 1269899) (lf 13086867532) (lf 1269899) (lf 1269899)) (node (lf 97926681115941660810297348) (lf 1008901980485484590) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15101321431) (lf 7305577260705321746440) (lf 15101321431) (lf 15101321431))) (node (node (lf 9740205143287027277830) (lf 3473755) (lf 936856480001851440) (lf 9740205143287027277830)) (node (lf 15637880969) (lf 954842291477315600) (lf 15637880969) (lf 15637880969)) (node (lf 8560262142083443753096) (lf 100060793241654) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16443547813) (lf 9002947931467330224136) (lf 16443547813) (lf 16443547813))) (node (node (lf 711647915559436422) (lf 1008913528579162128) (lf 972891881875308612) (lf 711647915559436422)) (node (lf 64325255864357) (lf 954846689523826712) (lf 64325255864357) (lf 64325255864357)) (node (lf 102158438002440724053245970) (lf 1107970729880502284) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 1657384043480219696) (lf 7674521155976508391444) (lf 1657384043480219696) (lf 1657384043480219696))) (node (node (lf 30238650343447) (lf 954849988058832926) (lf 1153051262549065832) (lf 30238650343447)) (node (lf 1564851) (lf 900805692481929244) (lf 1564851) (lf 1564851)) (node (lf 135804116066455) (lf 891803996086911014) (lf 135804116066455) (lf 135804116066455)) (node (lf 135255903944894) (lf 101166076067876) (lf 135255903944894) (lf 135255903944894)))) (node (node (node (lf 4630585349) (lf 3350935) (lf 134156391448686) (lf 4630585349)) (node (lf 86441664369572064459407374) (lf 1008923977362178134) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 98531217821732469624815622) (lf 7822320302841473335342) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 123709890961617) (lf 14496628744) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 13490069641) (lf 3375473) (lf 1107999865461932080) (lf 13490069641)) (node (lf 15906201765) (lf 900799095412162576) (lf 15906201765) (lf 15906201765)) (node (lf 100344827939109294114947140) (lf 963875879145553984) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16577847527) (lf 78074720927756) (lf 16577847527) (lf 16577847527))) (node (node (lf 10035389090457605750796) (lf 900827138058944536) (lf 1153052359644790852) (lf 10035389090457605750796)) (node (lf 93696104703966975552176150) (lf 83568118824984) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 12544308434414017740820) (lf 140747891392526) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 7852679221) (lf 9002758786880050085908) (lf 7852679221) (lf 7852679221))) (node (node (lf 100615582834823) (lf 105564055535668) (lf 100615582834823) (lf 100615582834823)) (node (lf 1548445) (lf 7084333437505344225310) (lf 1548445) (lf 1548445)) (node (lf 123709622395033) (lf 882806692436803640) (lf 123709622395033) (lf 123709622395033)) (node (lf 3178761) (lf 129753513033766) (lf 3178761) (lf 3178761)))) (node (node (node (lf 13221798021) (lf 3227975) (lf 140751985213476) (lf 13221798021)) (node (lf 1351717) (lf 6715317483540607893520) (lf 1351717) (lf 1351717)) (node (lf 57729259986953) (lf 100060793061428) (lf 57729259986953) (lf 57729259986953)) (node (lf 1990885) (lf 9002758780282980319240) (lf 1990885) (lf 1990885))) (node (node (lf 42333143965709) (lf 3219847) (lf 8560172056890246201400) (lf 42333143965709)) (node (lf 25841409253391) (lf 6420169582758764707864) (lf 25841409253391) (lf 25841409253391)) (node (lf 100949364581849158054887438) (lf 1008922871206674508) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 15906726059) (lf 1153049057351761932) (lf 15906726059) (lf 15906726059))) (node (node (lf 10134659219) (lf 89620667072540) (lf 9076843028238220197958) (lf 10134659219)) (node (lf 9076626847213796245654) (lf 7822131141761518780444) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 121510330671253) (lf 891797948437413910) (lf 121510330671253) (lf 121510330671253)) (node (lf 7986798679) (lf 10066722838) (lf 7986798679) (lf 7986798679))) (node (node (lf 1253401) (lf 123151745310772) (lf 1253401) (lf 1253401)) (node (lf 1564847) (lf 7379517371482252951582) (lf 1564847) (lf 1564847)) (node (lf 1810643) (lf 1071965573368102982) (lf 1810643) (lf 1810643)) (node (lf 3162391) (lf 108863999754296) (lf 3162391) (lf 3162391)))) (node (node (node (lf 13355786375) (lf 3457359) (lf 8560226090190170095654) (lf 13355786375)) (node (lf 88859811120685952352403462) (lf 7895918111459421437968) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 128106595147913) (lf 117653516156980) (lf 128106595147913) (lf 128106595147913)) (node (lf 7047258181) (lf 7674728314962298044424) (lf 7047258181) (lf 7047258181))) (node (node (lf 43433863553039) (lf 878297594512916496) (lf 1062968271664152632) (lf 43433863553039)) (node (lf 35737416622097) (lf 7822131139562495524888) (lf 35737416622097) (lf 35737416622097)) (node (lf 44535388905489) (lf 1071941932593037320) (lf 44535388905489) (lf 44535388905489)) (node (lf 16040943791) (lf 972868788506902542) (lf 16040943791) (lf 16040943791))) (node (node (lf 83418980840614172431630340) (lf 954852741669879836) (lf 9003074071839315427408) (lf 83418980840614172431630340)) (node (lf 12416639129) (lf 85767141883932) (lf 12416639129) (lf 12416639129)) (node (lf 12617996332616565440534) (lf 15570526312) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 206716105719864) (lf 936831191234248726) (lf 206716105719864) (lf 206716105719864))) (node (node (lf 119307280490633) (lf 963875879145439267) (lf 119307280490633) (lf 119307280490633)) (node (lf 140750441906360) (lf 86866653708318) (lf 140750441906360) (lf 140750441906360)) (node (lf 761941) (lf 1108016360619688046) (lf 761941) (lf 761941)) (node (lf 3178789) (lf 135253084520516) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 1335431) (lf 3375413) (lf 16376332404) (lf 1335431)) (node (lf 103914386137229) (lf 123156241842252) (lf 103914386137229) (lf 103914386137229)) (node (lf 125907571875973) (lf 819750794927980590) (lf 125907571875973) (lf 125907571875973)) (node (lf 14967038111) (lf 9002677715489687502856) (lf 14967038111) (lf 14967038111))) (node (node (lf 110510650499207) (lf 3375457) (lf 140750642249776) (lf 110510650499207)) (node (lf 1044936279761125512) (lf 7379517363785671557136) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 5167996939) (lf 1008906378532208694) (lf 5167996939) (lf 5167996939)) (node (lf 7047274567) (lf 1062968268442927112) (lf 7047274567) (lf 7047274567))) (node (node (lf 783713206178758790) (lf 734173610880778264) (lf 9002947964452679057476) (lf 783713206178758790)) (node (lf 93091568025198314593337380) (lf 819738700165857304) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 16309215443) (lf 10403037198) (lf 16309215443) (lf 16309215443)) (node (lf 7718199347) (lf 107762072190996) (lf 7718199347) (lf 7718199347))) (node (node (lf 47830836371475) (lf 95661001654307) (lf 1153055660998295662) (lf 47830836371475)) (node (lf 1466523) (lf 8265042150715703230492) (lf 1466523) (lf 1466523)) (node (lf 9076770979996205891734) (lf 1071947981182058534) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3187075) (lf 14496858148) (lf 3187075) (lf 3187075)))) (node (node (node (lf 2483200005) (lf 3473729) (lf 17181868148) (lf 2483200005)) (node (lf 999903581552459926) (lf 684626311687372816) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 127008023044231) (lf 954858784151928878) (lf 127008023044231) (lf 127008023044231)) (node (lf 9445746397716005191888) (lf 134149546344456) (lf 9445746397716005191888) (lf 9445746397716005191888))) (node (node (lf 2885787659) (lf 3506545) (lf 17181638704) (lf 2885787659)) (node (lf 15906152589) (lf 8265042144118633463824) (lf 15906152589) (lf 15906152589)) (node (lf 100344827939109294114897932) (lf 8265105220901695832128) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16577781927) (lf 108861046964236) (lf 16577781927) (lf 16577781927))) (node (node (lf 114908697059469) (lf 107212584894488) (lf 8781587036667273412678) (lf 114908697059469)) (node (lf 135802102669491) (lf 954846689524039704) (lf 135802102669491) (lf 135802102669491)) (node (lf 134704738771155) (lf 85222083657748) (lf 134704738771155) (lf 134704738771155)) (node (lf 7852433461) (lf 7674737328758622568468) (lf 7852433461) (lf 7852433461))) (node (node (lf 118208171532435) (lf 5100822580) (lf 118208171532435) (lf 118208171532435)) (node (lf 4362592287) (lf 7822203200455068467230) (lf 4362592287) (lf 4362592287)) (node (lf 977398781112287384) (lf 1107986673805738040) (lf 977398781112287384) (lf 977398781112287384)) (node (lf 3522827) (lf 12348489776) (lf 3522827) (lf 3522827)))) (node (node (node (lf 1543577607) (lf 3457353) (lf 140748628820006) (lf 1543577607)) (node (lf 10773348927598900822020) (lf 702640711941718032) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 57729796874249) (lf 900825483422728244) (lf 57729796874249) (lf 57729796874249)) (node (lf 1990887) (lf 891787497708060680) (lf 1990887) (lf 1990887))) (node (node (lf 9731940491) (lf 3441021) (lf 972886383511781432) (lf 9731940491)) (node (lf 91277957880799342247591950) (lf 7379400274593406222360) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 1712209) (lf 8265105231896812109908) (lf 1712209) (lf 1712209)) (node (lf 893035) (lf 9529851918) (lf 893035) (lf 893035))) (node (node (lf 14161207443) (lf 878301993364799516) (lf 1044953874765250640) (lf 14161207443)) (node (lf 35737953558581) (lf 6715398554930970476572) (lf 35737953558581) (lf 35737953558581)) (node (lf 8117540287063797563540) (lf 1071941933532561430) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 16577880279) (lf 114359276273686) (lf 16577880279) (lf 16577880279))) (node (node (lf 31337759285257) (lf 100060658950198) (lf 31337759285257) (lf 31337759285257)) (node (lf 11806208975238779568176) (lf 8264961087021922041886) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1827019) (lf 1044949473161969744) (lf 1827019) (lf 1827019)) (node (lf 3375389) (lf 129754720993336) (lf 3375389) (lf 3375389)))) (node (node (node (lf 11208417415) (lf 3375445) (lf 9076734924254977064998) (lf 11208417415)) (node (lf 12282290311) (lf 7084333429808762830864) (lf 12282290311) (lf 12282290311)) (node (lf 128107668906181) (lf 123151745400884) (lf 128107668906181) (lf 128107668906181)) (node (lf 7315693605) (lf 9076680864566774104072) (lf 7315693605) (lf 7315693605))) (node (node (lf 25840603750407) (lf 864770297789153296) (lf 140751985377336) (lf 25840603750407)) (node (lf 1369129474381430800) (lf 6715398552731947221016) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 6510223433) (lf 698139315498287116) (lf 6510223433) (lf 6510223433)) (node (lf 7449976913) (lf 140747018207246) (lf 7449976913) (lf 7449976913))) (node (node (lf 117108525670547) (lf 963856087936163868) (lf 1153055658985029712) (lf 117108525670547)) (node (lf 499763) (lf 7084369465202851627036) (lf 499763) (lf 499763)) (node (lf 103367511432038389123694614) (lf 16509747227) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 208914994659388) (lf 1153022669743390742) (lf 208914994659388) (lf 208914994659388))) (node (node (lf 972861642219094152) (lf 109956263641155) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 614467) (lf 954849988058923038) (lf 614467) (lf 614467)) (node (lf 761885) (lf 76974940848136) (lf 761885) (lf 761885)) (node (lf 3309861) (lf 127556637229126) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 1597579) (lf 3359031) (lf 130857453863016) (lf 1597579)) (node (lf 990895282651873428) (lf 117653516173379) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 8412670170696942895236) (lf 7379562416274619760686) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1585320401457348688) (lf 8707538817509052563464) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 84122371432581) (lf 3490145) (lf 1071965570347876400) (lf 84122371432581)) (node (lf 3154468875) (lf 7896026197850478526480) (lf 3154468875) (lf 3154468875)) (node (lf 128656485138570) (lf 7822320312737077985344) (lf 128656485138570) (lf 128656485138570)) (node (lf 7449927719) (lf 9003056017858387312648) (lf 7449927719) (lf 7449927719))) (node (node (lf 44531361898509) (lf 83566373658648) (lf 1062968272469459012) (lf 44531361898509)) (node (lf 31339772796967) (lf 864774696439644184) (lf 31339772796967) (lf 31339772796967)) (node (lf 1744981) (lf 828747553117241358) (lf 1744981) (lf 1744981)) (node (lf 16443662515) (lf 127553281785876) (lf 16443662515) (lf 16443662515))) (node (node (lf 47832447049751) (lf 900827139535339566) (lf 47832447049751) (lf 47832447049751)) (node (lf 4362575925) (lf 1008892084881031196) (lf 4362575925) (lf 4362575925)) (node (lf 119311441764553) (lf 107762541953072) (lf 119311441764553) (lf 119311441764553)) (node (lf 3260675) (lf 17181212708) (lf 3260675) (lf 3260675)))) (node (node (node (lf 10000343173) (lf 3178821) (lf 7305793448880598712356) (lf 10000343173)) (node (lf 303139) (lf 684626313297985552) (lf 303139) (lf 303139)) (node (lf 8486466154191170060422) (lf 963865983540903982) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1153045214564909264) (lf 7305649318299359805448) (lf 1153045214564909264) (lf 1153045214564909264))) (node (node (lf 11476787339) (lf 3252619) (lf 1071986461069115440) (lf 11476787339)) (node (lf 129753781928076) (lf 1008885487811264528) (lf 129753781928076) (lf 129753781928076)) (node (lf 61028331806735) (lf 1008916274136842312) (lf 61028331806735) (lf 61028331806735)) (node (lf 860261) (lf 129751768203276) (lf 860261) (lf 860261))) (node (node (lf 936828446616682632) (lf 1008889885857439768) (lf 1044953874094161990) (lf 936828446616682632)) (node (lf 135802102669479) (lf 8265105198911463276568) (lf 135802102669479) (lf 135802102669479)) (node (lf 134704470319253) (lf 118757658886164) (lf 134704470319253) (lf 134704470319253)) (node (lf 16443654372) (lf 8707800032884510294036) (lf 16443654372) (lf 16443654372))) (node (node (lf 118209782210711) (lf 116553870114851) (lf 118209782210711) (lf 118209782210711)) (node (lf 12953575607) (lf 864777994169122846) (lf 12953575607) (lf 12953575607)) (node (lf 761939) (lf 118760410406980) (lf 761939) (lf 761939)) (node (lf 3244303) (lf 1769520) (lf 3244303) (lf 3244303)))) (node (node (node (lf 2617368583) (lf 3391821) (lf 7305793449980110340134) (lf 2617368583)) (node (lf 1368103) (lf 6420178585559972954128) (lf 1368103) (lf 1368103)) (node (lf 119310502125765) (lf 963875879145439284) (lf 119310502125765) (lf 119310502125765)) (node (lf 1925315) (lf 140746615554056) (lf 1925315) (lf 1925315))) (node (node (lf 10537279629) (lf 3383707) (lf 972891881070002232) (lf 10537279629)) (node (lf 96218744414351) (lf 8264843990133075312664) (lf 96218744414351) (lf 96218744414351)) (node (lf 44535523155985) (lf 10402988040) (lf 44535523155985) (lf 44535523155985)) (node (lf 7315693645) (lf 14496677902) (lf 7315693645) (lf 7315693645))) (node (node (lf 29138736029715) (lf 900805692213452828) (lf 1108004269548552272) (lf 29138736029715)) (node (lf 4362543159) (lf 783712102304301084) (lf 4362543159) (lf 4362543159)) (node (lf 9003002018649834291348) (lf 13153894427) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 16577650871) (lf 130851950936086) (lf 16577650871) (lf 16577650871))) (node (node (lf 1261038683667218440) (lf 1008906378532118582) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 1441187618913452080) (lf 7822284265248361283614) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 1663131) (lf 140751448268880) (lf 1663131) (lf 1663131)) (node (lf 3490077) (lf 17181376568) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1122313) (lf 3539285) (lf 8781713119864653971494) (lf 1122313)) (node (lf 11208532105) (lf 7822203192758487072784) (lf 11208532105) (lf 11208532105)) (node (lf 119311039013001) (lf 7379562420672666271798) (lf 119311039013001) (lf 119311039013001)) (node (lf 15906709733) (lf 8560181037701221892104) (lf 15906709733) (lf 15906709733))) (node (node (lf 87420906365067) (lf 107212048007184) (lf 1153052358839484472) (lf 87420906365067)) (node (lf 7717937171) (lf 783709903281045528) (lf 7717937171) (lf 7717937171)) (node (lf 15034097864) (lf 85221546786828) (lf 15034097864) (lf 15034097864)) (node (lf 7449747505) (lf 8781587005880947834894) (lf 7449747505) (lf 7449747505))) (node (node (lf 117108525670533) (lf 1008913529384468508) (lf 140753059381352) (lf 117108525670533)) (node (lf 516139) (lf 7896026204447548293148) (lf 516139) (lf 516139)) (node (lf 122610110881991) (lf 90170355744804) (lf 122610110881991) (lf 122610110881991)) (node (lf 17249001695) (lf 972891878788300822) (lf 17249001695) (lf 17249001695))) (node (node (lf 972878684850651272) (lf 109964249645128) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 1663171) (lf 8265105202209998159902) (lf 1663171) (lf 1663171)) (node (lf 123160135106716) (lf 6051171642093026263048) (lf 123160135106716) (lf 123160135106716)) (node (lf 3260711) (lf 135253218738246) (lf 3260711) (lf 3260711)))))) (node (node (node (node (node (lf 1106053) (lf 3359023) (lf 130855843250256) (lf 1106053)) (node (lf 1286299) (lf 1008916280780783688) (lf 1286299) (lf 1286299)) (node (lf 97926681115943860034904130) (lf 95662746533934) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 6376054863) (lf 6051198663690790535176) (lf 6376054863) (lf 6376054863))) (node (node (lf 79791760533807327459983364) (lf 3359067) (lf 1098979471933243440) (lf 79791760533807327459983364)) (node (lf 12416491657) (lf 900799095143563280) (lf 12416491657) (lf 12416491657)) (node (lf 8560226109437932765320) (lf 900819986133090358) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 15906676933) (lf 8560226073697495678984) (lf 15906676933) (lf 15906676933))) (node (node (lf 96217938911371) (lf 963849490866397200) (lf 9002902928456405270596) (lf 96217938911371)) (node (lf 1089971177395601554) (lf 900803493190074392) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 1728595) (lf 118757658820620) (lf 1728595) (lf 1728595)) (node (lf 1657385143260479568) (lf 9076870019049658892302) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 954848892909928580) (lf 86866519416862) (lf 140753864687732) (lf 954848892909928580)) (node (lf 1548467) (lf 7822284264148849655836) (lf 1548467) (lf 1548467)) (node (lf 135804116164807) (lf 1071946881670430756) (lf 135804116164807) (lf 135804116164807)) (node (lf 140753999085758) (lf 1098997066401480726) (lf 140753999085758) (lf 140753999085758)))) (node (node (node (lf 872488965) (lf 3359035) (lf 134156257230956) (lf 872488965)) (node (lf 10551960965571011592206) (lf 1008922871206674499) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 47834057990151) (lf 8265006131814288850990) (lf 47834057990151) (lf 47834057990151)) (node (lf 123710025179345) (lf 107761266884616) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 13490004101) (lf 3309923) (lf 1062963868517138480) (lf 13490004101)) (node (lf 1925291) (lf 7822284257551779889168) (lf 1925291) (lf 1925291)) (node (lf 59928820162573) (lf 963875879145537600) (lf 59928820162573) (lf 59928820162573)) (node (lf 16577798375) (lf 1153051256106614792) (lf 16577798375) (lf 16577798375))) (node (node (lf 44531361882121) (lf 819738699561877528) (lf 8707908145663846449220) (lf 44531361882121)) (node (lf 93694038668630720082395158) (lf 900803493592891416) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 12544308438262509879364) (lf 1044920335231418382) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 2007157) (lf 8707601874500905631764) (lf 2007157) (lf 2007157))) (node (node (lf 87421443301511) (lf 100066497314868) (lf 87421443301511) (lf 87421443301511)) (node (lf 499741) (lf 8265105201110486532124) (lf 499741) (lf 499741)) (node (lf 123709622493385) (lf 130852286480432) (lf 123709622493385) (lf 123709622493385)) (node (lf 3482023) (lf 114360350015526) (lf 3482023) (lf 3482023)))) (node (node (node (lf 13221601413) (lf 3342661) (lf 8560181053094384680996) (lf 13221601413)) (node (lf 1368227) (lf 5829873768000938803216) (lf 1368227) (lf 1368227)) (node (lf 40136939708425) (lf 864791188308672564) (lf 40136939708425) (lf 40136939708425)) (node (lf 106994141370981130044981282) (lf 1153011673687425032) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 15944059559947) (lf 3449251) (lf 7305793459875714990136) (lf 15944059559947)) (node (lf 26941189316623) (lf 8265096187314162008080) (lf 26941189316623) (lf 26941189316623)) (node (lf 61028197523471) (lf 117653516173388) (lf 61028197523471) (lf 61028197523471)) (node (lf 7449976939) (lf 7674674273965792755724) (lf 7449976939) (lf 7449976939))) (node (node (lf 1543675923) (lf 878288799225069596) (lf 140751985492038) (lf 1543675923)) (node (lf 7010591510958326464662) (lf 7379409283991684235292) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 119311307415701) (lf 747682760361295894) (lf 119311307415701) (lf 119311307415701)) (node (lf 2023543) (lf 9003074038853966594068) (lf 2023543) (lf 2023543))) (node (node (lf 7896026202252887867526) (lf 117653516083252) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 12819292319) (lf 963857187447668766) (lf 12819292319) (lf 12819292319)) (node (lf 680011) (lf 936857584546742342) (lf 680011) (lf 680011)) (node (lf 3522833) (lf 16509747248) (lf 3522833) (lf 3522833)))) (node (node (node (lf 9597689991) (lf 3359055) (lf 7674737338654227218470) (lf 9597689991)) (node (lf 10847144912193109418018) (lf 711647911062257680) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 114912455614601) (lf 1008916274136809524) (lf 114912455614601) (lf 114912455614601)) (node (lf 8929278100447367282850) (lf 8560117987306438590472) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 17043571204103) (lf 878287698908119056) (lf 9076734934150581715000) (lf 17043571204103)) (node (lf 1071952929991475342) (lf 7379409281792660979736) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 53331750412305) (lf 891797947497889800) (lf 53331750412305) (lf 53331750412305)) (node (lf 7449960495) (lf 135249460641806) (lf 7449960495) (lf 7449960495))) (node (node (lf 46732801155093) (lf 89620667285532) (lf 9076843033735778336848) (lf 46732801155093)) (node (lf 4362543129) (lf 864776894657495068) (lf 4362543129) (lf 4362543129)) (node (lf 65427317907479) (lf 13959913552) (lf 65427317907479) (lf 65427317907479)) (node (lf 7852597305) (lf 7305649325995941199894) (lf 7852597305) (lf 7852597305))) (node (node (lf 119307280507017) (lf 105558217089088) (lf 119307280507017) (lf 119307280507017)) (node (lf 1153027620231151800) (lf 7822320294045380313118) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 794717) (lf 1108013062084804712) (lf 794717) (lf 794717)) (node (lf 3473695) (lf 129755526299716) (lf 3473695) (lf 3473695))))) (node (node (node (node (lf 1597573) (lf 3244337) (lf 15571026024) (lf 1597573)) (node (lf 1286173) (lf 116553870311491) (lf 1286173) (lf 1286173)) (node (lf 97926681115943859833552900) (lf 7084369475098456277038) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1843423) (lf 7674512142180183867400) (lf 1843423) (lf 1843423))) (node (node (lf 9740205143287027277828) (lf 3490139) (lf 118760409694256) (lf 9740205143287027277828)) (node (lf 101166211170440) (lf 963849490866274320) (lf 101166211170440) (lf 101166211170440)) (node (lf 1663051) (lf 963870381587398710) (lf 1663051) (lf 1663051)) (node (lf 15369543845) (lf 9076734907762302648328) (lf 15369543845) (lf 15369543845))) (node (node (lf 783705509597364358) (lf 734172511369134104) (lf 8560226106682844512324) (lf 783705509597364358)) (node (lf 64325255864341) (lf 963853888912785432) (lf 64325255864341) (lf 64325255864341)) (node (lf 14430150867) (lf 140747891376140) (lf 14430150867) (lf 14430150867)) (node (lf 1990771) (lf 8707538824106122330132) (lf 1990771) (lf 1990771))) (node (node (lf 47830836387863) (lf 963857187447791646) (lf 1153052362060709992) (lf 47830836387863)) (node (lf 1564843) (lf 900805692616146972) (lf 1564843) (lf 1564843)) (node (lf 9076798002144061571270) (lf 936839992360697894) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 17248821441) (lf 107763145932836) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 1409392645) (lf 3375425) (lf 135255903092846) (lf 1409392645)) (node (lf 105014031999119) (lf 5756068777307456864272) (lf 105014031999119) (lf 105014031999119)) (node (lf 98531217821735768159698950) (lf 7896107279136445759534) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 141302345474265) (lf 127552476479496) (lf 141302345474265) (lf 141302345474265))) (node (node (lf 13490135177) (lf 3408241) (lf 140751447654448) (lf 13490135177)) (node (lf 15906201741) (lf 900799095546380304) (lf 15906201741) (lf 15906201741)) (node (lf 100344237589254090412032012) (lf 1008911876090347584) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16040911047) (lf 6789041407241773760524) (lf 16040911047) (lf 16040911047))) (node (node (lf 10035389090457605750792) (lf 83567984533528) (lf 972891882009526342) (lf 10035389090457605750792)) (node (lf 93696104730989123407757334) (lf 954846689524023320) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 102762974726246480931749908) (lf 9932333076) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 958565) (lf 7305793440084505690132) (lf 958565) (lf 958565))) (node (node (lf 118207768879239) (lf 105557613084724) (lf 118207768879239) (lf 118207768879239)) (node (lf 1564735) (lf 7379481342685233922078) (lf 1564735) (lf 1564735)) (node (lf 1008925627905638600) (lf 891813891691561016) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 3211529) (lf 130853024677926) (lf 3211529) (lf 3211529)))) (node (node (node (lf 7231862348606289805445) (lf 3293511) (lf 1153052357497307172) (lf 7231862348606289805445)) (node (lf 1315079680977813508) (lf 7084252365015470014480) (lf 1315079680977813508) (lf 1315079680977813508)) (node (lf 57729796874309) (lf 954863182198259764) (lf 57729796874309) (lf 57729796874309)) (node (lf 1876163) (lf 1153012773199069192) (lf 1876163) (lf 1876163))) (node (node (lf 42333143932933) (lf 3375485) (lf 8707746009480191049784) (lf 42333143932933)) (node (lf 61026049777679) (lf 702645108243398680) (lf 61026049777679) (lf 61026049777679)) (node (lf 100949364644900102929465358) (lf 1008923970718318668) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16040943819) (lf 7674521152677973508110) (lf 16040943819) (lf 16040943819))) (node (node (lf 12013707411) (lf 85766403686428) (lf 1153049061244076102) (lf 12013707411)) (node (lf 9076653869361651826838) (lf 7895918118056491204636) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 134705007206549) (lf 936833944711200790) (lf 134705007206549) (lf 134705007206549)) (node (lf 7986798647) (lf 101165136543766) (lf 7986798647) (lf 7986798647))) (node (node (lf 13745439023113) (lf 123158389325876) (lf 13745439023113) (lf 13745439023113)) (node (lf 1564831) (lf 819741998834958366) (lf 1564831) (lf 1564831)) (node (lf 1810635) (lf 1098987168514752539) (lf 1810635) (lf 1810635)) (node (lf 3211543) (lf 114361557975096) (lf 3211543) (lf 3211543)))) (node (node (node (lf 10134610055) (lf 3490127) (lf 8707800042780114944038) (lf 10134610055)) (node (lf 12282355879) (lf 8264852992934283558928) (lf 12282355879) (lf 12282355879)) (node (lf 119311039013061) (lf 123151745384500) (lf 119311039013061) (lf 119311039013061)) (node (lf 7047258149) (lf 972885280778911752) (lf 7047258149) (lf 7047258149))) (node (node (lf 25840603750411) (lf 79168327147536) (lf 1071975470918910008) (lf 25840603750411)) (node (lf 4362477615) (lf 7895918115857467949080) (lf 4362477615) (lf 4362477615)) (node (lf 6510223437) (lf 1107970729612066824) (lf 6510223437) (lf 6510223437)) (node (lf 16040911023) (lf 1153012773601722382) (lf 16040911023) (lf 16040911023))) (node (node (lf 83418980840616371454885892) (lf 954848888547205148) (lf 1153051260938453072) (lf 83418980840616371454885892)) (node (lf 12953526425) (lf 954848888547082268) (lf 12953526425) (lf 12953526425)) (node (lf 12618104422856248672278) (lf 15838961772) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 206715971502136) (lf 7674674279463350894614) (lf 206715971502136) (lf 206715971502136))) (node (node (lf 119309428007061) (lf 963875879145463872) (lf 119309428007061) (lf 119309428007061)) (node (lf 1597507) (lf 954849988058906654) (lf 1597507) (lf 1597507)) (node (lf 6241820701) (lf 140753461534830) (lf 6241820701) (lf 6241820701)) (node (lf 3195173) (lf 17181474884) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 1597575) (lf 3391797) (lf 16510550134) (lf 1597575)) (node (lf 121506572181645) (lf 123151745384515) (lf 121506572181645) (lf 121506572181645)) (node (lf 1026937276696404162) (lf 7822239238048180518958) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 1826975) (lf 82472499068936) (lf 1826975) (lf 1826975))) (node (node (lf 10268778631) (lf 3408225) (lf 936857579513495600) (lf 10268778631)) (node (lf 127555698213000) (lf 819734302119346192) (lf 127555698213000) (lf 127555698213000)) (node (lf 7181295691) (lf 8265105215404137693238) (lf 7181295691) (lf 7181295691)) (node (lf 7047274535) (lf 1071975467697684488) (lf 7047274535) (lf 7047274535))) (node (node (lf 1187857) (lf 711652308504789016) (lf 9076734940747651481668) (lf 1187857)) (node (lf 93091568025198314593337364) (lf 819738700300075032) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14430134419) (lf 738675560569667598) (lf 14430134419) (lf 14430134419)) (node (lf 13651122103080490516530) (lf 108861583835156) (lf 13651122103080490516530) (lf 13651122103080490516530))) (node (node (lf 47832446984211) (lf 95668450787374) (lf 47832446984211) (lf 47832446984211)) (node (lf 1400987) (lf 85767142080540) (lf 1400987) (lf 1400987)) (node (lf 9076798002144061472918) (lf 1107976778201088038) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3195139) (lf 127554355527716) (lf 3195139) (lf 3195139)))) (node (node (node (lf 4630683653) (lf 3506497) (lf 17181884534) (lf 4630683653)) (node (lf 999903581552459918) (lf 6715299469142098378768) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 1035945575462789314) (lf 963865983540887598) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 1013431976714764496) (lf 135249057988616) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 80396297311661228071944203) (lf 3359091) (lf 1062977062656868400) (lf 80396297311661228071944203)) (node (lf 15906349197) (lf 79170072313872) (lf 15906349197) (lf 15906349197)) (node (lf 52232238784583) (lf 109956397891656) (lf 52232238784583) (lf 52232238784583)) (node (lf 15503777959) (lf 114358605185036) (lf 15503777959) (lf 15503777959))) (node (node (lf 114908697059465) (lf 954852741401444376) (lf 9002947965552190685254) (lf 114908697059465)) (node (lf 105015777091735) (lf 963853888912998424) (lf 105015777091735) (lf 105015777091735)) (node (lf 119311307530389) (lf 882790749048438804) (lf 119311307530389) (lf 119311307530389)) (node (lf 7852564533) (lf 972886381095862292) (lf 7852564533) (lf 7852564533))) (node (node (lf 118209782145171) (lf 13086851124) (lf 118209782145171) (lf 118209782145171)) (node (lf 4228309039) (lf 7895990176750040891422) (lf 4228309039) (lf 4228309039)) (node (lf 1008925627905540248) (lf 140749837656120) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 3178765) (lf 13153894448) (lf 3178765) (lf 3178765)))) (node (node (node (lf 2617319431) (lf 3244363) (lf 7674674288259443916838) (lf 2617319431)) (node (lf 10773348927598900822020) (lf 7822122127965194256400) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 12101532530700077023300) (lf 105558217064500) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 1892547) (lf 936823494652854280) (lf 1892547) (lf 1892547))) (node (node (lf 10537246859) (lf 3473789) (lf 8560181064089500958776) (lf 10537246859)) (node (lf 91277957943850287122169870) (lf 702645109854011416) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 44535523156041) (lf 698134917183275016) (lf 44535523156041) (lf 44535523156041)) (node (lf 7315742797) (lf 107761669537806) (lf 7315742797) (lf 7315742797))) (node (node (lf 7748434236364146507923) (lf 864780749122306076) (lf 1062968273274765392) (lf 7748434236364146507923)) (node (lf 31339772813337) (lf 7084333436405832597532) (lf 31339772813337) (lf 31339772813337)) (node (lf 9003002018649834406036) (lf 11007123492) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16577880247) (lf 14496743446) (lf 16577880247) (lf 16577880247))) (node (node (lf 1261021641035644936) (lf 100060793061411) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 1441187619047702584) (lf 7379562407478526738462) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1826971) (lf 1062963868517138459) (lf 1826971) (lf 1826971)) (node (lf 3391773) (lf 130854232637496) (lf 3391773) (lf 3391773)))) (node (node (node (lf 13355901063) (lf 3391829) (lf 1153035864956862502) (lf 13355901063)) (node (lf 100617059360903) (lf 7379481334988652527632) (lf 100617059360903) (lf 100617059360903)) (node (lf 119310502109321) (lf 963886874261880884) (lf 119310502109321) (lf 119310502109321)) (node (lf 7852564549) (lf 1153029265873731592) (lf 7852564549) (lf 7852564549))) (node (node (lf 43433863667727) (lf 878307490117713936) (lf 8707908139066776682552) (lf 43433863667727)) (node (lf 1466419) (lf 7084333434206809341976) (lf 1466419) (lf 1466419)) (node (lf 5436416017) (lf 698140415009931276) (lf 5436416017) (lf 5436416017)) (node (lf 7449976881) (lf 7674674275065304383502) (lf 7449976881) (lf 7449976881))) (node (node (lf 86321931657349) (lf 963877533110681628) (lf 1062977069904658536) (lf 86321931657349)) (node (lf 499755) (lf 7379517370382741323804) (lf 499755) (lf 499755)) (node (lf 119311441748167) (lf 16510050422) (lf 119311441748167) (lf 119311441748167)) (node (lf 208914457788476) (lf 7305793441184017317910) (lf 208914457788476) (lf 208914457788476))) (node (node (lf 972878684850667668) (lf 109964249628744) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 680003) (lf 963857187447881758) (lf 680003) (lf 680003)) (node (lf 15101305045) (lf 6789032397843495747592) (lf 15101305045) (lf 15101305045)) (node (lf 3326245) (lf 129755660517446) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 1335443) (lf 3408183) (lf 134155988795496) (lf 1335443)) (node (lf 990895282651873420) (lf 117660831105102) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 1026937276495052932) (lf 864786791067549742) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 193520556818524) (lf 90169080578056) (lf 193520556818524) (lf 193520556818524))) (node (node (lf 9731907717) (lf 3514795) (lf 1098987168514752560) (lf 9731907717)) (node (lf 7181033515) (lf 8264961079325340647440) (lf 7181033515) (lf 7181033515)) (node (lf 59928551710789) (lf 7896107289032050409536) (lf 59928551710789) (lf 59928551710789)) (node (lf 7986798663) (lf 9076842994153359736840) (lf 7986798663) (lf 7986798663))) (node (node (lf 26939175854089) (lf 89620398637080) (lf 1071975471724216388) (lf 26939175854089)) (node (lf 31339772796951) (lf 864774696573861912) (lf 31339772796951) (lf 31339772796951)) (node (lf 64327135158341) (lf 882790748645785614) (lf 64327135158341) (lf 64327135158341)) (node (lf 16577880275) (lf 129752305074196) (lf 16577880275) (lf 16577880275))) (node (node (lf 84023517546404981246148614) (lf 95662612439086) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 4362575901) (lf 963856087936253980) (lf 4362575901) (lf 4362575901)) (node (lf 119311441764505) (lf 108862053597232) (lf 119311441764505) (lf 119311441764505)) (node (lf 3293443) (lf 11140464678) (lf 3293443) (lf 3293443)))) (node (node (node (lf 11074084997) (lf 3195205) (lf 972885282657959972) (lf 11074084997)) (node (lf 319523) (lf 684626313432203280) (lf 319523) (lf 319523)) (node (lf 1035945575395639430) (lf 1008901980485697582) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1153045214430691536) (lf 972867688592605192) (lf 1153045214430691536) (lf 1153045214430691536))) (node (node (lf 13624270987) (lf 3277175) (lf 140753326932016) (lf 13624270987)) (node (lf 129754989936780) (lf 954842291477528592) (lf 129754989936780) (lf 129754989936780)) (node (lf 61028197556295) (lf 1008916274136858696) (lf 61028197556295) (lf 61028197556295)) (node (lf 860233) (lf 134149814779916) (lf 860233) (lf 860233))) (node (node (lf 114358941237388) (lf 1008889885857701912) (lf 1062968272603676742) (lf 114358941237388)) (node (lf 135802102669463) (lf 6420178592157042720796) (lf 135802102669463) (lf 135802102669463)) (node (lf 121510599237829) (lf 1044920335634071572) (lf 121510599237829) (lf 121510599237829)) (node (lf 16443654356) (lf 9076734914359372414996) (lf 16443654356) (lf 16443654356))) (node (node (lf 118209782145159) (lf 116559171977268) (lf 118209782145159) (lf 118209782145159)) (node (lf 12953575599) (lf 900806791724957726) (lf 12953575599) (lf 12953575599)) (node (lf 761931) (lf 1044942876092203076) (lf 761931) (lf 761931)) (node (lf 3375377) (lf 15570108464) (lf 3375377) (lf 3375377)))) (node (node (node (lf 4764852231) (lf 3440973) (lf 7674728331454972461094) (lf 4764852231)) (node (lf 30239724199943) (lf 711647909451644944) (lf 30239724199943) (lf 30239724199943)) (node (lf 128106595147973) (lf 1008911876090232884) (lf 128106595147973) (lf 128106595147973)) (node (lf 1925283) (lf 7231952413996934955016) (lf 1925283) (lf 1925283))) (node (node (lf 10537246853) (lf 89620667195420) (lf 8560226100085774745656) (lf 10537246853)) (node (lf 131403384971431) (lf 6420178589958019465240) (lf 131403384971431) (lf 131403384971431)) (node (lf 53331750412361) (lf 738675560167014408) (lf 53331750412361) (lf 53331750412361)) (node (lf 893005) (lf 127552879132686) (lf 893005) (lf 893005))) (node (node (lf 29139004465171) (lf 900827138327379996) (lf 140751985573968) (lf 29139004465171)) (node (lf 3825655833) (lf 7822203199355556839452) (lf 3825655833) (lf 3825655833)) (node (lf 1761367) (lf 13154607172) (lf 1761367) (lf 1761367)) (node (lf 1112522164304265398) (lf 134150485868566) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 1261038683667202056) (lf 1008913531129298998) (lf 1261038683667202056) (lf 1261038683667202056)) (node (lf 141300197744825) (lf 7896071241543333707806) (lf 141300197744825) (lf 141300197744825)) (node (lf 999920077649821850) (lf 127557845606504) (lf 999920077649821850) (lf 999920077649821850)) (node (lf 3522845) (lf 108864805060676) (lf 3522845) (lf 3522845)))) (node (node (node (lf 13745036271623) (lf 3359063) (lf 1153051258119880742) (lf 13745036271623)) (node (lf 15637733541) (lf 7895990169053459496976) (lf 15637733541) (lf 15637733541)) (node (lf 128107132035209) (lf 864791189114060854) (lf 128107132035209) (lf 128107132035209)) (node (lf 16443580645) (lf 9002902895471056437256) (lf 16443580645) (lf 16443580645))) (node (node (lf 96216999387275) (lf 79170072240144) (lf 1153055657374416952) (lf 96216999387275)) (node (lf 92487031301390908245950482) (lf 7895990173451506008088) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 14027391120) (lf 828747552983023628) (lf 14027391120) (lf 14027391120)) (node (lf 7315726417) (lf 1071975468100337678) (lf 7315726417) (lf 7315726417))) (node (node (lf 702645114753925252) (lf 89620801290270) (lf 1099008065946943596) (lf 702645114753925252)) (node (lf 516123) (lf 8264961085922410414108) (lf 516123) (lf 516123)) (node (lf 122610110881943) (lf 828752501791981604) (lf 122610110881943) (lf 122610110881943)) (node (lf 17249001663) (lf 8560226081394077073430) (lf 17249001663) (lf 17249001663))) (node (node (lf 1269787) (lf 954873085252239432) (lf 1269787) (lf 1269787)) (node (lf 1728707) (lf 819750793317351470) (lf 1728707) (lf 1728707)) (node (lf 1826911) (lf 6124958618387998687240) (lf 1826911) (lf 1826911)) (node (lf 3309863) (lf 17181491270) (lf 3309863) (lf 3309863)))))) (node (node (node (node (node (lf 1138821) (lf 3457327) (lf 134154378182736) (lf 1138821)) (node (lf 1302683) (lf 5235114019) (lf 1302683) (lf 1302683)) (node (lf 97926090784102505085681668) (lf 954858784151732270) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 6376054815) (lf 6124985639985762959368) (lf 6376054815) (lf 6376054815))) (node (node (lf 9740205138888510980100) (lf 3391835) (lf 140749836845104) (lf 9740205138888510980100)) (node (lf 15637880997) (lf 79169937899536) (lf 15637880997) (lf 15637880997)) (node (lf 8560262138234951729288) (lf 900819986267308086) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 15906676901) (lf 8707800026287440527368) (lf 15906676901) (lf 15906676901))) (node (node (lf 96217938911367) (lf 963877532305375248) (lf 9076689904751377694788) (lf 96217938911367)) (node (lf 64324987412501) (lf 83567984410648) (lf 64324987412501) (lf 64324987412501)) (node (lf 5839167571) (lf 1044920335097200652) (lf 5839167571) (lf 5839167571)) (node (lf 1657385143260282928) (lf 1153052356020912142) (lf 1657385143260282928) (lf 1657385143260282928))) (node (node (lf 954848893111279748) (lf 86866653634590) (lf 140753998905462) (lf 954848893111279748)) (node (lf 1548459) (lf 7896071240443822080028) (lf 1548459) (lf 1548459)) (node (lf 118211661586583) (lf 91269867372582) (lf 118211661586583) (lf 118211661586583)) (node (lf 140753998954686) (lf 1153051257046138902) (lf 140753998954686) (lf 140753998954686)))) (node (node (node (lf 1409359877) (lf 3391803) (lf 135255768875116) (lf 1409359877)) (node (lf 10551960982613777399830) (lf 1008922877850550356) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 98530627489893313900199942) (lf 900815588086579246) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 141302345490649) (lf 108860778528776) (lf 141302345490649) (lf 141302345490649))) (node (node (lf 10268844169) (lf 3342691) (lf 1071971067906097200) (lf 10268844169)) (node (lf 15772016811) (lf 7896071233846752313360) (lf 15772016811) (lf 15772016811)) (node (lf 51132458639373) (lf 1008911876090331200) (lf 51132458639373) (lf 51132458639373)) (node (lf 15638257863) (lf 9003083039456151584776) (lf 15638257863) (lf 15638257863))) (node (node (lf 44533509398541) (lf 864780748853870616) (lf 1153049061109858372) (lf 44533509398541)) (node (lf 93696104730989123407855654) (lf 7822320290746845429784) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 12544200348022960848916) (lf 1071941932995690510) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 958579) (lf 9002749779680795328532) (lf 958579) (lf 958579))) (node (node (lf 100615985504407) (lf 100060054863924) (lf 100615985504407) (lf 100615985504407)) (node (lf 1581245) (lf 783713200071098398) (lf 1581245) (lf 1581245)) (node (lf 123709622493337) (lf 135250333057072) (lf 123709622493337) (lf 123709622493337)) (node (lf 3514795) (lf 14496874534) (lf 3514795) (lf 3514795)))) (node (node (node (lf 11074183301) (lf 3162439) (lf 9002902910864219226148) (lf 11074183301)) (node (lf 1400995) (lf 6420169578360718196752) (lf 1400995) (lf 1400995)) (node (lf 57729796874311) (lf 900819985864507444) (lf 57729796874311) (lf 57729796874311)) (node (lf 1892581) (lf 7674593206973476683784) (lf 1892581) (lf 1892581))) (node (node (lf 42333143932939) (lf 3539321) (lf 7674728341350577111096) (lf 42333143932939)) (node (lf 61026184060967) (lf 8265105194513416765456) (lf 61026184060967) (lf 61026184060967)) (node (lf 100949364644900102929465414) (lf 123151745400908) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16040960235) (lf 8707691942095406694412) (lf 16040960235) (lf 16040960235))) (node (node (lf 5570207763) (lf 783715955829489692) (lf 8707908146763358076998) (lf 5570207763)) (node (lf 9076653869361651925158) (lf 711654508132024348) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 134704738771093) (lf 85222217875478) (lf 134704738771093) (lf 134704738771093)) (node (lf 7986896983) (lf 9076897043945958047764) (lf 7986896983) (lf 7986896983))) (node (node (lf 7896026205551489900678) (lf 123151745187875) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 1564855) (lf 1008893184392462366) (lf 1564855) (lf 1564855)) (node (lf 12765570287955020955674) (lf 118760544624710) (lf 12765570287955020955674) (lf 12765570287955020955674)) (node (lf 3277077) (lf 2097200) (lf 3277077) (lf 3277077)))) (node (node (node (lf 10134560903) (lf 3408207) (lf 972886382303821862) (lf 10134560903)) (node (lf 10847144907794593103878) (lf 711647911196475408) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 128107668906183) (lf 5235114036) (lf 128107668906183) (lf 128107668906183)) (node (lf 1876069) (lf 1153022668803866632) (lf 1876069) (lf 1876069))) (node (node (lf 25840603766799) (lf 711647910458277904) (lf 1153035866164822072) (lf 25840603766799)) (node (lf 1071961176664260750) (lf 711652309108768792) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 5436465169) (lf 936833943771676680) (lf 5436465169) (lf 5436465169)) (node (lf 7449927727) (lf 17181032462) (lf 7449927727) (lf 7449927727))) (node (node (lf 29139004465157) (lf 85767142006812) (lf 1153049061915164752) (lf 29139004465157)) (node (lf 12953526455) (lf 900805692213329948) (lf 12953526455) (lf 12953526455)) (node (lf 65426780905495) (lf 1769499) (lf 65426780905495) (lf 65426780905495)) (node (lf 1693418338862825528) (lf 7674593214670058078230) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 119309428007063) (lf 105558351306816) (lf 119309428007063) (lf 119309428007063)) (node (lf 140750441922748) (lf 7896107270340352737310) (lf 140750441922748) (lf 140750441922748)) (node (lf 6510321693) (lf 140753058881640) (lf 6510321693) (lf 6510321693)) (node (lf 3490079) (lf 130855037943876) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 1138823) (lf 3195187) (lf 15839461484) (lf 1138823)) (node (lf 10478164998020038606868) (lf 116561319460940) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 125908377215173) (lf 7379517380278345973806) (lf 125908377215173) (lf 125908377215173)) (node (lf 15101321375) (lf 8707529810309797806088) (lf 15101321375) (lf 15101321375))) (node (node (lf 84122371432583) (lf 3539291) (lf 1044942872669356080) (lf 84122371432583)) (node (lf 127555698213028) (lf 1008885487811067920) (lf 127555698213028) (lf 127555698213028)) (node (lf 5302231115) (lf 1008906378532192310) (lf 5302231115) (lf 5302231115)) (node (lf 1892455) (lf 1153035862943596552) (lf 1892455) (lf 1892455))) (node (node (lf 783713206245908618) (lf 702645109250031640) (lf 8707800059272789360708) (lf 783713206245908618)) (node (lf 64324987297813) (lf 1008889885857579032) (lf 64324987297813) (lf 64324987297813)) (node (lf 16309199059) (lf 698139315632504846) (lf 16309199059) (lf 16309199059)) (node (lf 7986913395) (lf 9932505108) (lf 7986913395) (lf 7986913395))) (node (node (lf 47832447000599) (lf 1008893184392585246) (lf 1153055660595642472) (lf 47832447000599)) (node (lf 1564827) (lf 7822320292945868685340) (lf 1564827) (lf 1564827)) (node (lf 8191327264458147414166) (lf 118758397141030) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 17248813248) (lf 108862657576996) (lf 17248813248) (lf 17248813248)))) (node (node (node (lf 2483134469) (lf 3408193) (lf 17181818990) (lf 2483134469)) (node (lf 855771350710796430) (lf 5829855753602429288464) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 127008023060679) (lf 8265042160611307880494) (lf 127008023060679) (lf 127008023060679)) (node (lf 141302345474257) (lf 129751499767816) (lf 141302345474257) (lf 141302345474257))) (node (node (lf 7379382255801213173892) (lf 3457393) (lf 127557845188656) (lf 7379382255801213173892)) (node (lf 12684927117) (lf 7822320286348798918672) (lf 12684927117) (lf 12684927117)) (node (lf 100344827885064449117683724) (lf 7896161332227578953792) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 16040911015) (lf 9395634188) (lf 16040911015) (lf 16040911015))) (node (node (lf 10035389090457605734408) (lf 107212584878104) (lf 8560226107782356140102) (lf 10035389090457605734408)) (node (lf 101717107957927) (lf 963853888912982040) (lf 101717107957927) (lf 101717107957927)) (node (lf 12544308438262509764628) (lf 10403086356) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 958549) (lf 7674728321559367811092) (lf 958549) (lf 958549))) (node (node (lf 118209782161559) (lf 5100699683) (lf 118209782161559) (lf 118209782161559)) (node (lf 4362592311) (lf 783713201681711134) (lf 4362592311) (lf 4362592311)) (node (lf 8265118743802991411352) (lf 118759605100600) (lf 8265118743802991411352) (lf 8265118743802991411352)) (node (lf 3293449) (lf 135251071254566) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1105927) (lf 3342663) (lf 936839987327270950) (lf 1105927)) (node (lf 1315106070263537698) (lf 7379400270195359711248) (lf 1315106070263537698) (lf 1315106070263537698)) (node (lf 44535120437257) (lf 963870381587218484) (lf 44535120437257) (lf 44535120437257)) (node (lf 1876131) (lf 828737101985349640) (lf 1876131) (lf 1876131))) (node (node (lf 9887797105876965343236) (lf 3391869) (lf 1153029269094957112) (lf 9887797105876965343236)) (node (lf 91276186993368266130636814) (lf 6715317487938654404632) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 100949364644900102929432590) (lf 963886874261880910) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 15772246187) (lf 8781325797102559870990) (lf 15772246187) (lf 15772246187))) (node (node (lf 14161191059) (lf 107212853116956) (lf 1153051260267364422) (lf 14161191059)) (node (lf 9076653868811560468630) (lf 8264852999531353325596) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 134704470204565) (lf 118757658902550) (lf 134704470204565) (lf 134704470204565)) (node (lf 7986667575) (lf 107762206408726) (lf 7986667575) (lf 7986667575))) (node (node (lf 31337759301653) (lf 864791194952532022) (lf 31337759301653) (lf 31337759301653)) (node (lf 1581121) (lf 7822239229252087496734) (lf 1581121) (lf 1581121)) (node (lf 1810587) (lf 1107994370387132486) (lf 1810587) (lf 1810587)) (node (lf 3408153) (lf 14497022008) (lf 3408153) (lf 3408153)))) (node (node (node (lf 11208351879) (lf 3539279) (lf 8781587019075087368230) (lf 11208351879)) (node (lf 11745419399) (lf 783705503489703952) (lf 11745419399) (lf 11745419399)) (node (lf 128107132035269) (lf 116553870327860) (lf 128107132035269) (lf 128107132035269)) (node (lf 7852630117) (lf 8560172030501967134728) (lf 7852630117) (lf 7852630117))) (node (node (lf 43432789794827) (lf 89619861766160) (lf 1098997068683182136) (lf 43432789794827)) (node (lf 3288719377) (lf 8264852997332330070040) (lf 3288719377) (lf 3288719377)) (node (lf 53331750395921) (lf 140747891343368) (lf 53331750395921) (lf 53331750395921)) (node (lf 131407344877742) (lf 118756785651726) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 86321931657363) (lf 954870333855924252) (lf 9076870055333542608976) (lf 86321931657363)) (node (lf 105565532897432) (lf 963856087936040988) (lf 105565532897432) (lf 105565532897432)) (node (lf 12618104419007622332438) (lf 15973179502) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 208914994790492) (lf 972878684648570902) (lf 208914994790492) (lf 208914994790492))) (node (node (lf 119309428007049) (lf 1008911876090257472) (lf 119309428007049) (lf 119309428007049)) (node (lf 565315) (lf 963857187447865374) (lf 565315) (lf 565315)) (node (lf 761933) (lf 1108019659154571380) (lf 761933) (lf 761933)) (node (lf 3227941) (lf 114362497499206) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 1204363) (lf 3424565) (lf 2097368) (lf 1204363)) (node (lf 846763051944411276) (lf 123158389325900) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 954873085387358340) (lf 7896026214343152943150) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 1843297) (lf 6789077433839769534472) (lf 1843297) (lf 1843297))) (node (node (lf 110511187370119) (lf 3440993) (lf 118760543928368) (lf 110511187370119)) (node (lf 127555698196616) (lf 819734302253563920) (lf 127555698196616) (lf 127555698196616)) (node (lf 5302214667) (lf 900825483691229248) (lf 5302214667) (lf 5302214667)) (node (lf 7986864231) (lf 140751984984072) (lf 7986864231) (lf 7986864231))) (node (node (lf 9346855575561) (lf 878288798956634136) (lf 1153035866970128452) (lf 9346855575561)) (node (lf 93091568025198314593222676) (lf 8264961083723387158552) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 16309182611) (lf 747682759824424974) (lf 16309182611) (lf 16309182611)) (node (lf 16577896691) (lf 114359142055956) (lf 16577896691) (lf 16577896691))) (node (node (lf 30238650327047) (lf 819750800632234030) (lf 30238650327047) (lf 30238650327047)) (node (lf 855787295240175770) (lf 954848888547278876) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 9076798001593970114710) (lf 140748629696550) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3219847) (lf 129753378816036) (lf 3219847) (lf 3219847)))) (node (node (node (lf 4630814725) (lf 3522881) (lf 7305658340891777351716) (lf 4630814725)) (node (lf 8191210140077751713934) (lf 7084234350616960499728) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 963880284776317062) (lf 1008901980485681198) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1153045214564942040) (lf 17180983304) (lf 1153045214564942040) (lf 1153045214564942040))) (node (node (lf 9597722763) (lf 3506547) (lf 1071984262045827120) (lf 9597722763)) (node (lf 103365502861452) (lf 954842291477512208) (lf 103365502861452) (lf 103365502861452)) (node (lf 61028331806791) (lf 954873077803089992) (lf 61028331806791) (lf 61028331806791)) (node (lf 1908841) (lf 14496661516) (lf 1908841) (lf 1908841))) (node (node (lf 114908697043081) (lf 954846689523949592) (lf 9076734941847163109446) (lf 114908697043081)) (node (lf 135802505339063) (lf 1008889885857792024) (lf 135802505339063) (lf 135802505339063)) (node (lf 134704470319301) (lf 891797948303196180) (lf 134704470319301) (lf 134704470319301)) (node (lf 7852433461) (lf 8560181044298291658772) (lf 7852433461) (lf 7852433461))) (node (node (lf 100615985488007) (lf 10939383860) (lf 100615985488007) (lf 100615985488007)) (node (lf 4228309023) (lf 8264925058224903012382) (lf 4228309023) (lf 4228309023)) (node (lf 1008925627771322520) (lf 891820488761327684) (lf 1008925627771322520) (lf 1008925627771322520)) (node (lf 3244301) (lf 13288128560) (lf 3244301) (lf 3244301)))) (node (node (node (lf 4764803079) (lf 3293515) (lf 972878685722312742) (lf 4764803079)) (node (lf 1351813) (lf 7895909104260166680592) (lf 1351813) (lf 1351813)) (node (lf 12101532530700077023240) (lf 105558351282228) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 1892515) (lf 118756382998536) (lf 1892515) (lf 1892515))) (node (node (lf 86321394720901) (lf 3506557) (lf 9002902921859335503928) (lf 86321394720901)) (node (lf 91277957943850287122137102) (lf 702645109988229144) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 53331750412365) (lf 698136016694919176) (lf 53331750412365) (lf 53331750412365)) (node (lf 7315742797) (lf 108861181181966) (lf 7315742797) (lf 7315742797))) (node (node (lf 1220629) (lf 864776894858919964) (lf 1071975472529522768) (lf 1220629)) (node (lf 3825655861) (lf 7379481341585722294300) (lf 3825655861) (lf 3825655861)) (node (lf 9002984002601856041108) (lf 11141341222) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 16577781975) (lf 127553416003606) (lf 16577781975) (lf 16577781975))) (node (node (lf 1261038683667218452) (lf 100060793167926) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 1441187619047702576) (lf 864777994974527518) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1728715) (lf 1071971070926241872) (lf 1728715) (lf 1728715)) (node (lf 3440925) (lf 134152767569976) (lf 3440925) (lf 3440925)))) (node (node (node (lf 13356032135) (lf 3424597) (lf 1044953871946678310) (lf 13356032135)) (node (lf 8486322024707295297670) (lf 783705505100316688) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 128106595131529) (lf 1008922871206674484) (lf 128106595131529) (lf 128106595131529)) (node (lf 7852564517) (lf 7674737322161552801800) (lf 7852564517) (lf 7852564517))) (node (node (lf 81604190059559036492267526) (lf 79169937760272) (lf 8781695115361749106744) (lf 81604190059559036492267526)) (node (lf 3691421747) (lf 7379481339386699038744) (lf 3691421747) (lf 3691421747)) (node (lf 6510223377) (lf 10403020812) (lf 6510223377) (lf 6510223377)) (node (lf 7449944145) (lf 972891878251429902) (lf 7449944145) (lf 7449944145))) (node (node (lf 117108525703317) (lf 1008895937198424092) (lf 1099005866923688040) (lf 117108525703317)) (node (lf 499739) (lf 819740899189112860) (lf 499739) (lf 499739)) (node (lf 135804250415315) (lf 2097307) (lf 135804250415315) (lf 135804250415315)) (node (lf 1711431637323710524) (lf 7674728322658879438870) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 7969822186296669536392) (lf 109962102161480) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 1614019) (lf 1008893184392675358) (lf 1614019) (lf 1614019)) (node (lf 15101304989) (lf 5460875831733246869512) (lf 15101304989) (lf 15101304989)) (node (lf 3162407) (lf 130855172161606) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 1597587) (lf 3424567) (lf 135255500439656) (lf 1597587)) (node (lf 8117414155484147122316) (lf 123151745400899) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1630279) (lf 864786791201767470) (lf 1630279) (lf 1630279)) (node (lf 1585320401457348688) (lf 91268592222216) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 110510650499205) (lf 3539297) (lf 140750776483888) (lf 110510650499205)) (node (lf 10994736874783047434250) (lf 7379562399781945344016) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 42336231399437) (lf 8265042170506912530496) (lf 42336231399437) (lf 42336231399437)) (node (lf 7986798631) (lf 1153049057083326472) (lf 7986798631) (lf 7986798631))) (node (node (lf 44531361898505) (lf 83567380430872) (lf 1098997069488488516) (lf 44531361898505)) (node (lf 31339772698647) (lf 7822284261949826400280) (lf 31339772698647) (lf 31339772698647)) (node (lf 46734814781461) (lf 891797947900542990) (lf 46734814781461) (lf 46734814781461)) (node (lf 16577880243) (lf 130851816718356) (lf 16577880243) (lf 16577880243))) (node (node (lf 87421443301523) (lf 107214061289518) (lf 87421443301523) (lf 87421443301523)) (node (lf 532541) (lf 1008892084881047580) (lf 532541) (lf 532541)) (node (lf 123709622509769) (lf 114359611818032) (lf 123709622509769) (lf 123709622509769)) (node (lf 3350935) (lf 101166210285606) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13221568645) (lf 3227973) (lf 8560172045895129923620) (lf 13221568645)) (node (lf 352291) (lf 7822104113566684741648) (lf 352291) (lf 352291)) (node (lf 1646665) (lf 7896161322331974303790) (lf 1646665) (lf 1646665)) (node (lf 843877) (lf 8707601867903835865096) (lf 843877) (lf 843877))) (node (node (lf 13624500363) (lf 3375481) (lf 1099009158747635760) (lf 13624500363)) (node (lf 129754989887628) (lf 963849490866487312) (lf 129754989887628) (lf 129754989887628)) (node (lf 43435743043599) (lf 8265096218100487585864) (lf 43435743043599) (lf 43435743043599)) (node (lf 15638257865) (lf 135249326424076) (lf 15638257865) (lf 15638257865))) (node (node (lf 114358941237384) (lf 1008913529116033048) (lf 1071975471858434118) (lf 114358941237384)) (node (lf 100617327796375) (lf 711654506521411612) (lf 100617327796375) (lf 100617327796375)) (node (lf 134705007239381) (lf 1071941933398343700) (lf 134705007239381) (lf 134705007239381)) (node (lf 134706416615636) (lf 1098997066267262996) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 6715326495144419672198) (lf 116553870237748) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 12953575583) (lf 86866519293982) (lf 12953575583) (lf 12953575583)) (node (lf 761883) (lf 1071964473856475204) (lf 761883) (lf 761883)) (node (lf 3408145) (lf 15838576688) (lf 3408145) (lf 3408145)))) (node (node (node (lf 2617434119) (lf 3457357) (lf 972885282792177702) (lf 2617434119)) (node (lf 56628540203047) (lf 6715326490739862650896) (lf 56628540203047) (lf 56628540203047)) (node (lf 110514274869385) (lf 109956263641140) (lf 110514274869385) (lf 110514274869385)) (node (lf 1990851) (lf 7305739390291907379208) (lf 1990851) (lf 1990851))) (node (node (lf 702640716170477700) (lf 734170311808974864) (lf 8707800052675719594040) (lf 702640716170477700)) (node (lf 131403384938639) (lf 711652307498156056) (lf 131403384938639) (lf 131403384938639)) (node (lf 5436465225) (lf 747682759421771784) (lf 5436465225) (lf 5436465225)) (node (lf 7315693645) (lf 129751902421006) (lf 7315693645) (lf 7315693645))) (node (node (lf 15944596496389) (lf 89620667269148) (lf 8707908152260916215888) (lf 15944596496389)) (node (lf 35737953542169) (lf 7895990175650529263644) (lf 35737953542169) (lf 35737953542169)) (node (lf 65426781003847) (lf 13288128539) (lf 65426781003847) (lf 65426781003847)) (node (lf 7986913385) (lf 135249997512726) (lf 7986913385) (lf 7986913385))) (node (node (lf 84122774184073) (lf 900825483422728227) (lf 84122774184073) (lf 84122774184073)) (node (lf 141300197728441) (lf 8265006123018195828766) (lf 141300197728441) (lf 141300197728441)) (node (lf 1810525) (lf 130856380489838) (lf 1810525) (lf 1810525)) (node (lf 3359007) (lf 114362363281476) (lf 3359007) (lf 3359007)))) (node (node (node (lf 40133852209159) (lf 3408215) (lf 1153052357631524902) (lf 40133852209159)) (node (lf 12416508041) (lf 8264925050528321617936) (lf 12416508041) (lf 12416508041)) (node (lf 128107668906121) (lf 864791189248278582) (lf 128107668906121) (lf 128107668906121)) (node (lf 15638241477) (lf 9076689871766028861448) (lf 15638241477) (lf 15638241477))) (node (node (lf 87420906365063) (lf 107212048023568) (lf 7674737355146901635140) (lf 87420906365063)) (node (lf 12282388627) (lf 8264925054926368129048) (lf 12282388627) (lf 12282388627)) (node (lf 15034097808) (lf 882790748511567884) (lf 15034097808) (lf 15034097808)) (node (lf 7315726385) (lf 140751985033230) (lf 7315726385) (lf 7315726385))) (node (node (lf 7822122132367603810436) (lf 86865915314206) (lf 140753327816812) (lf 7822122132367603810436)) (node (lf 417835) (lf 7379562406379015110684) (lf 417835) (lf 417835)) (node (lf 135804250415303) (lf 882795697320525860) (lf 135804250415303) (lf 135804250415303)) (node (lf 17248936159) (lf 8707800033984021921814) (lf 17248936159) (lf 17248936159))) (node (node (lf 237595) (lf 963880277192015939) (lf 237595) (lf 237595)) (node (lf 1613893) (lf 864786790262145070) (lf 1613893) (lf 1613893)) (node (lf 6510338135) (lf 6789041405042750504968) (lf 6510338135) (lf 6510338135)) (node (lf 3326247) (lf 14497218640) (lf 3326247) (lf 3326247)))))))
set_option maxRecDepth 524288 in
private def p36950 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x71c00881c2a64b0ecc3019296a647052c0be47438bea169431a473d8e86192c39e532186860cf414745398a72177298fc7170e750cde981931a86670cdc199839684ef0f141e48276a63b17dc98dc60d0c694c665718adf06a62b8298bc3c306894c563308020a627052c0e05311a1ba438437890dea61f216c4688866a61b139c27b84f1198d094611d802f04a108ce10383bf0466429e0a58182a14b02dc08450a3a14a429c37890a2a3df081c8f785dca61705cc9805309848a1ace3598276a60f1e3431d5305877a492a981c3f70bea107291fc3a707820f9a31ed23f046518ee31e85c90c7520a61c088391051207e462881ea60317e41ed421d840a087297fc60f0c694bf605b80dea5f7082c10280dea5f302dc08552f7848e0a8c01052cf80ae4b3a97ac32104d14bce16086eea5e31a8497652ef8d5e1bba976c3f108514bae8c1876521e14ba61f8806308554b9e02a80631cf943a63b090e8a5cb0e241ca82b6a5c709143578664a5c309a496fc7f70f554b760a985790a314b6e14282b6a5b31cc43978a8aa5af021c3f6c7ed25ab232c3d6480d91762032969c5310bb94b460938ebca59f0fc421492cd810e211e42388c90f554b2e008801702154b2615082e0a58f1494962c8d310ef231443b52c387ee11d401f841aa5831a0c37052bf88e61b0a12ac23b2442095295ec3b107a9230e46987690f471e8c46152bb8bca1dba95cc3ef08114ade4648846a56b08ec12852b380ce02ba958c2e10ddd4abe5208a35033628ba956c26f0ddd4aae1d18770a5531a8c36152a78e063f12952c6ef05420e5a38cc7190bb94a8e15080bb02113aae755812702323b62755ceab02423ad2950c615079a1e228e1c3c523854a5e94b861ca53f18443ad8786a53b08041db818b044d4a6e10083b901ea08a28dfc3b1237d4a6630f929787ae4a5644d889d10694a4e10382328967183494944af895e16f425951af8bde1b748d752938f1a4a461e0878887d7181c100818d044a061e2b692250fc506060c08009030d0fa61f5838307d14a3e02484168f2f1eb43cac0030f2e1e52946c6cd093510f603a843c8fa323143e8443d87f2162c358843ca5170f2c3c552898cfe105293ec057024649f47db52878cda094293ec123024a3ee40918055009e49f2934c3f924d149f67ce86b524f915261e387848a6f14dc2a485dca50b0c041cb52838092060a940c017038149fe0a581c4a4fb498c2308fbaa4f70fdc121804b004149e628685dca4ef117493552758d0a1072939cd270bb949c6346804b0831210e4488842a4df232c3f6526d88c649ae3539262a4d31604230843aa4cf05341cb5265808e060a3fac57f0eb91e7e3cf87f48f931e7c3e440c184160302913c0bd02151f7e91387de886f0fe421b526387f210e2930c6ad24bf1ad4171525387f2494a92ec25700411ea63f4861f0f52227a922d2450fbd496e16d8396a4b31e943f25257a462233292ac2770d5e1acc3c552538d6a10e2928c24504ed4216398873b2109493e0a881bea49b052c0df51a18bee4682925c2a105cd49261d5821aa48f14142a9486590ca491646d8892a48705ec0b98020a48305c40bc8020843717e410d523f82a20e5a91ec3f9087948ee915861ea4730db4901523787f21ad421e5235848a1ad413b523387520f9a3dbc8bb0f6d488e1029222a463236c432484182d621043e3c8a90f8d48be38b873890331ea440c522d919620f243ec8db10f921ae3ea88948f4b1e94435522ba3562252914c87d244f236c46652258f462202911c3a90439488642188910fe5487e1d391fca43b06a40fc521b840e082c085521985e20bb453a52178e620e8c3b95215902e23144695213a032406e37a901aa4230a84171520f8d4a1b0a906c67d0e76194c361520ba01a1d947e752098fb6235a903c0c30da247f2457c7a5115d48168d591faa4070e9c1f051fb874247ea900c36d07c147fe1238249072d47f615082bca3af1d7c80648cf875e475a3d0c361073a0bc41ec882f0f42233c8fdc5f30e621dca8fcc3af239147de8e883d4a3eb1e943e0812aa3e720bc3eac8d10fa947c63ba8801a3a20f4a3e1c83502561e9e3d387c28f271e4c400829e846b041c11a51ef82a608ca8f6c82f102b234440a51eb87f60ff42ee51e98a0e14a28f3c5070ad947968d6870aa3c70bc41eb51e18ee6055c3928554a3bf0f548eed1d10ee9476e1d991d98e62475e1ea91d10ee547560ff85f3041d474e1b0873107a61dc48e8d1ab105d473e1b283611609473655680f514c5472e1d883af181d472617b8328a38f0dac0fc51c58be61dca8e1c207034e08ca8e0c67d0d8546fe1cf83d6a37b1a2420d51bb8fd61fde46487f6a37303a430491b7873e46a2088c2ef1da5043e087800f022120de3d4883690131ea440448a18f26228432248079162201a455c2d51156201646d8804a36b052c01051b3840e08d28d8c50d0aa946be3838775235b22b48d5c8d1119d46a610082f107660f5c11491a7905a469646d87de8fcf22743f351a387c20e141a351a1875608723edc7a70fb5467e271919d8c02187a10dc20502ee086a8cdc6590ca2081c11981a9034e1d721edc20504350f661ed837107b1466610086030766089a8cbc0ad03f5188e17686e90e11188631185b90c4146561ac83af07b1) (ReplayFast.packedGroup 6 0x4f9e32886e0a7cb0efc1f353e38d464da29f0c38704390cc619881c4a7bf1ab491e53dd8bea154a464c05b11914f6e1e693d98c2a46ca9ebc31903894f5633a93a4a7a7063c21553d187060d3a9e7c03f26e94f361d483daa79719fc95453c99876066c60953c795120d845515351a6a210aa9e2c61504614f0e2e98634a783051401691bd81621e522a7c54f23794efe0358436a73f1e743fe503b89464ae246dc8db208a113481d53758cfe10629acc82d07a94b0605c928ca50f469411352558d264bb2905c05b273d47e634a8266a1d31ab421d457d8afa4d8281fc67b0d85236e2238441207d22d645a92f091a31a1420c48cb81a20082464d3bd0d420b1445a48c5878a22f630791b291771e341f448b78bee086245ac84f0816099a458c7c7000522a635a843a914f1a649ac48a58d8e4b0244ec24524a9226e9059012912301449cf488f80aa4d6a320c05f0c81223603193748d3b0fc434e484b80c6212a445c14d02f922263af90e8910f08ec943420f83fe083a111c201044508a61008228849f08ec127424d84760932129c23b04a508460ff8210880b0fbc202440787de101a206c3ef081920e61a991f88457080411542278402089a112c201044909ae11e826a84c708f4131442b87e210aa133c23d04cd099611e8264846b0f2411a442787e2109a216c3f1085902d641c80b4904720e441147e990721fa23eec8390fb91f1641c87c4901f2274407486d913a226a430c89d10d920ae44e88608f6320ac3d847b391221eca3cec8910f392136448884c90bf22c442f48539162214a3e0c8b10f81205e462881690072344401438191a20e0242dc8d110b521c646d88709023236c408481b91b6206a3cdc8a90f35221645488bc893322ec24c42fd91960bf23c8c8c90f211c5645b871490e322d438a4645914e191242bc8a50c89171e44785c690ab22242e348279116171a408c8850b8d203e44685c69007221c2e3450b90e2142a24cc85509311ece42b84988703209c1c042fd901e0bf23cdc81105f90a7e401829e816b1ecc05a40038f36000a3ccc79900051e463c880028f3b1e7400153bd8d42018c25c92eca70708149c153bb8d5a10d29c4c05d27114ee62fb92fea66f166499b536180c64d821a6c3f906994ce61fc933884ef091413b52dd87fa4b72978c06325e14a361fd928ca537182494d528f87ee4a3a9dbc3bd240549d61fb9274a5130fdc944526980ea49a28d0c20523410556104815489370fec24d4217840a085a10cc2050431087e102821e882f0fdc20b441d87ee107221dc3f908750c1612483048a330ff428c4231840e08c211bc207046d08be103822ea38b0e948e2441987ee106220ac3f708294e563589394a53f0f1c94f523580ee48d2938c3f724e14ed61c8838d068d4ece286858ca763067c01053af81f6008215fc5f903050aee15d8387057d4eb622f9262907b0ad41cb47ff80d61486356926288531a149be440b90561ffa204c03507e21fe43ff88cb105620f44278409081610ac21485210a3e1814440c48f0b8e22042b653ab800e0432997c6b1265d21d64688874a75347cc1e8523780ee48da2a5c14f0bb914e62a58538a74f08f41668266a74b0fbc2054269847a09a29acc23d27120b349ac53a3822e021a359c073048a0d0c359522f8d0648ba9a6c23d26994e862e3888191022314444539f8d2a4d6a9cec07124794e6e36485dca7331b1c3704589a5be020a2c2c5890b094e5e353843f24c54d0603a93408a6b14d42ee539587f201d42c5843aa7271a9c21cc3f900d610e23dcc8c90f714e4600b8112a6bb19fc9ae538f887e1b0a9c6c60d0c714d762a2935ca7171aa4361482591b620941c052bf8cfe4afa9b6c6a726d94d6e11e935aa7131a6426292eca70f1964377484b863e4d823ddc1eb007602ba2adc3f90d4e11ac21c45578aae172c2ad441b87ee106a07cc0f90f76212a9c2c3cb05c54e0e2fc8218a7031924377537f870e0b823e5c8c90f951906320863f063e09a29bec3f7008a1062046c23d01194dee0a2819ca6831a9c1fc846726814de632a865700414dde160810ca6eb0fc4191869d26c215f62be884ca6e70fe433d804508ba10629b6c67f26d916162c285dca6e3160c0e2536f835e07e2451c8cb1146191297ac23d00aa023634f92f481170f2c1cb400181160004046536d88ba1b0a9b5c3ef0056102a9b4c6c70ddd49fe0f0927ea6bb0fdc9ae45958b2a1b829b3c7d50fc14b5696a883ca6cb08f434f832304d14d8e35383f908ce10e29aec04926b94d8611e86a104d14d7e1e686150f0d4d76239841aa5c308f40e8831f25c2022a9adc2c504cd4d66426857d04cd4d5e1e693558c2a4a4a9a9c54502fd4d469168848a69f1d7435584b28afb22443fe45798afa15e42ee534d858e099a2cac6590e71164e2c985d10b294d2e03b9252a69316749a3c50d0b214d163448543258546f61fb91bca6870c8c99d469d8d3a159c21547af81120e2e44887ae869b1ac4035843a86970d2c1c5834ca67708f499d47bb91761eea9a0c58108754cfe0048005037d4cf600281c0a6771a5402f8268886b0fe421a533980e210e299bc5f5266b182c31a53338352184c2c8533182ee17e42aa532f8afe10d2996c46f265719fc36153298b924c9e1e38786838f3f3c0e98f188387)) (q (ReplayFast.packedGroup 6 0xb146c955af8bb617542e785d91a2e0b1c93955ad8416081c08955ab8416081c089921b05820454a0e55a9a5be021aad3c39d2b4b0ecc1ea55a3826a486aad0c45f08ba0a42acfc135021156760c68224ab3709b41b58294ab331a143418550a3bf17948ef5597875e0c941ea9595903e20c2ac9c6cd0bb95646123824505c1563e2fc80bd0bb956362f394c0ab1706cc0dc8020ab13164c2cb850d0b6d561e286859b0aa51d262f195348e531d243948768ab0b0f1430981bb2525560e32986470e7d560624584830d4e48f2abfc613035208c2abec4c92af71e9444155798c2606a49495577878a06dc117557581d21394ab9c229248a18823e2c7c5113d55c62eb85d30b2155be114956da48a1872886d10d1d0a1114897556b8882113c72f42e98d92126a172c2e9071a0b92ab4c1772705559e2838810aacb09b41a55513aa261dd2aa7c75b2a9d558e1b0835b188d55860bb8552aabf06b40fc555d906e171aaadc3cb0f11556630585a10c69555e0618216aaab179490b5553a75e04fa0aac51502a955461d494fb877a48021f2c5f707520f6c1e0878d0c1a53ec1f2552faa5e234aaa7c1af069152962d394a4aa9b183431b480985aa2024266554b8bde1dd2aa4c14f0e3b1c7428c55478e3e51baaa2c8c32389550e37184b2a71b1e349c6553f818654faaa0c4fb22d9485690a8312a94317d4a50530187524c02a9fc157042d54f61c38383070a09b41718779068d54ee17b8357062554e639892aaaa6f178430c5535891e12c2a99c72f0ed154c6306878aaa5f21dc294552d8f3a215aa95c6dd0ee94fc61dd93f0aa532364a5b55278e6253e2a92c36707c1548e17b835729bd54861d3951f87820f82a8dc0d92a35547615083cb05cd546e0698020aa331e94266551785da0f4aa8ac6850835544e40788d6aa231d3c41c550f90021dca40cc81910f5543617b950b8e6e537aa4fc5eb0ed2527c3b955098dba123ca83c7752a0b20ac2555503891e12aaa7ec5f729f9540636e84aaa9ff06240f954fda3420f6c02080d502de0082a7dc1ed0c6d53e617b94dea9ef096c19354df8746537a115c3b70c0e066c3a7822b065253d640f87e2a9e71a2420c54a58c1a5292a78c5f707b553be1e582e0a9db136431154e187565382a75c7310bde1dcaa74c51102a9539e3ee887aa9cb20dc46354e3a3561dcaa70c5f72929537e18a881711a61dcaa6ec3a707824802a58c3a72961536e286858ea9b3055c1ed54d78c16168431b54d5891e1332a69c64b2911534627891aea99f1cbc3988c60a99b019408954cb90da1862a64c5eb242d531e397876ea98b183c8e154a9879252a2a61c6b108690f9e1d383e6a983058410754bf8cf61b8432886c2a97b46ac90b46cf8d9e126a1f3c3c10f1a0f9aa5dc5eb0e5e1dcaa5cc5c3096152de39791c4a70f0ffc0ab8552a69f4d3c3559386a96b0f041f254b390ee1492a58c3bd07cd14ce29985dca95f17dc9e654ad831e0ca2a55c2f71049528630594a0a953040c45e54a78b4e52962fa8636a9471e341e09232a943166431b4809901221baa4fc7a311a552763588438905720ac46b549b91a61e8c3b6549989361772a4bc8d510be12c2a4ac0db0439524e3ea87cea9230adca47c2a50dc1523602488d0a9171a0c39d94898cb21b82a43c26d05c152163d284c8a90717dc91154818bee0872a3fc075086d51f633c8250a8f728f451880f5145d51e6028811d010551de0e994110fda000210ac041030a081410a85dca8eb1a0495451b580da46d2a39c6a104cd51c6128812325ad51be0a68304a75f01bc9d752658a8e49929c8c06d27220722a36c02902464b5ca23546b811249f400054698c1a1e1aa33c0710a414f5629193d4a8cb48b402a823d005619ac3ca93a52572125ca31c5e9099a51863d28826a8bf06443ca545d80521eb49378886a5e74bcc133545b8ca64e1aa2cc4b9259d515e184824ca8871a34a2154558ffa10fc1c58086a8a719dc18780830fda094a9ffc67927fd514630991b2a89f1c6c182544d8c6213faa25c87f0ad151260228416a88f19b412854458d1a012c20e53a3804a01449d154438096106aa20c57b0aea1772a00d40104a550fe22c937ca87b19aca1a543b8a8a4a3aa1cc679256950de33f846f26f9153e024854ea86b4e9495c85e90a0e50ce258885f104d50c633b8250a85f19fca0c534d8d364d32a16c07724ed50ae34d888ea84b0c2ca12542980ea49aaa13c6792571506e353941aa83f1a6c0128117283d509633b8252a07719e481d54238d4e4ce2a00d40102d5508634d8055023e507e166941d810e4b7c133541b88c64ce2a0cc45d083102160289389108e0212a0bc7910f6a033a959c1e52565505622088c8a827019409880b726ed504601a940f8612094aa06c05f063e09a2a05c5c90b2117462e88634a813018c350934ca80f10fca02c679256a48849d24ab1956228e40c68a62a80701ac2ad54018f8e1fc29ffc037274a4ff628d8182a7f71eb49fcd26f25694fde3c783dd0f154f5e3fb937726c2005c9eb48b58d42018c16384b711694dde35080630fee4ddc13353af85be1abc928531382964ebc98953f5804206c408453f38a2e1c7c0aa45358a8214d29f8c36907c14fbe30e93ed9006225207cc05d27120b2407c53eb854e19929f4c2c914f1) (q (ReplayFast.packedGroup 6 0x35b4b1e8453289a35346818d8d2a2a374401280b1058a151407b8d390f56571ab1ecd071aa23644af880252c7702c407b8ddd0f563354ae38d3cac4b01c403a8077009e58ec6838d511a4a3644af89624ac77013c03b807500e21c0cb11cd211a9a340c6c69421004a02c41629622a8434e8c67b4da991d601c403b80751b0e34646d18cfb1a8e367c012845328424e8c6d287ab0fee4d0c6d387791b5158e691d8774ac6f36341628d20ac6b57b46c356338eb60d3ab18d21b2c5f04c447553c9859a13149e48bb0ac5b0824105865b0cba0082b15c6ab0ddd58a621f8086ac4f0b04b1354018cee0c3ca0056278fee099ab12c025274602c4b11c0f70f55588616281d1063e51e496f8262ac3f46ec95a561d872a0e24102820b01be010c15c561b8412082c122807700414b5e33c80370f734b5c95a464380aa021a07bc23d0f721fdc133826301ee190c0c88790ac3316ac2d08434ac2f4de4931561589723582b09c2c514ed584608a810eab7f1124adf560f800a044ab06c06f0225582e6cf8dd7269a3632b04c5f3074a1dd2b03cd9f096e3672b02d29b2c07469c1ea56019b46112c6ce55ff88a236ea25dd5b1097612e46e555fd8be61dd2ad8c5db0baa173c2ec8d2124e612dc68f4d4f831a353a9a9c209040a4d4a458c8b102d5266e356936891f723ac6ac8cf70232048c689806519b523ae47d88eb133611ec6b45221806e19e4910947c933723ac4cd88fb013a13f2ad1cdbb1bba110c6e3499b91d60e541c4899b2b3f0a2415b499b84160824afe802107f24de4ad888eb11f657ec6ac839507120e3c15b827b2b46266c6db8d892bfe0b8c6df959f058e580468e55a3872a0e3cad183f91b9236441ca838f05c6378cacf82c71a4a5806262899e93370fe41ca838f2c020b8cacf95af1336110caf05601a6f257fe1ca838f2b47568c1709368abfb0e541c48243056d57ee342803f08e21062ae1d5c31ab957e625180310cf24ad42209221a4424ae2afbc447089a36daafac6f91a1123ee1c4839511f60adaaf8cd25058a36426bccd79058a345293dc395071e57c247dcd650416082412188eb007a0084afa8d5919ee082c1048243007a008493d8d5d024e128c22088fb015627d2afac3f91ac1515eae59456abbf0e541c4827d056d56b635092ce99db19ec9cc4407a5aa101a66ccdbb089e374266bc08725be4d322c4c0550b124d32475ccd911d635aa66ac209040a011c0f6817c91d7577c6ac95b1072a0e241c7867b056e23ac66a8ceb2bea33b4672827d05c64e3c07c95ad19ad57d612b9378abe71a943c555ed99f2364c6c580f91a2d497e94a919e99db090c104820b24bd23ae1c48395056e577c6ac95ed04fa56bc676838f05ce090c104820b04ae008409c88eaabe30b8cad655ef804a00ac67f55ed87120e5415b95df04160e541c78207022609f417155eb9aba11146b055e98d324b3aae6cdc7088a36eaae0c67b2551518e21f84450a42372292fc3f924b9379e3bc8de69a57576415b4cd9872a08241c4820b19b2497ca318d2b087e1484ae6845108965702ae6cce50886338aa31ccd9072a08241c4820b1a565136a26845108a636e2a26cce7089a338a966d5c71a71497eaf48d589be31be46df4ded872a0e3c10582070226497c99c4cd99ab208241058cd92b9a4b9493d92cd004a048caef8df12bc21a4c02b92cf010e1eb43d5922d256e37bcaf294630df204e4a268deca8c7181426981fd01c21be46df866b274a4ae4283849f28c557a637c8d6e9be3577c66c8d592b9a57941ca838f0416081c2308df124c61ad417181130271579e6938d3f1aa622440a281cd1b26067418c9250abcb1be46ef55e380a2014c69192691a21578637c8dcaabbf4b94ad895d98d0e4e62ae0cdbb2b9236da966c20b041249ec6ac95b10da2341467f802b19ba3424ae495d92b8234043498057259a37baae0c02b09a65724aec8d0100ae1a4c0fe92cf010e18143d695c1245a33c425f943ca4a7494c14855dd88da576e2a18414abb3045490d8cecab9b35643818d649be3486c2308d59072a0e241c7839305ce33b453a95af0d6a494445492690afe0d24677c279056d33b608e812319e1337637c8d5899b3356466c86f919d503e60588119098a03e266cd5b119de33a466a8d591be21b1c35b820b040e572467286930ef233b466e95d902264da466b86af00ba1a742158cd90aba5732aecd5d900c6017466f82df19ad576610482070d3a10ac66c855d0382566c0e44cdd909249bca238cdd0d0e1b826f8c70319cd34ae93d82b69a5334ac3bc8d289bdf015c2154db58ef236d26f4d5d91bd237bc3bc8df0abb31a0c91793991bd54b8e36392e2abaf0824103858103815756335866d1b36012c6bd53158412082c32f9314aba71a142368418a6f308241059378aba31e7c32255cf8cf611e436155cd84120e3c1c98207038207240f38346ab971fb404155c988c21482ae3c053039a020aae2c0b10232033aae1cd61088635aaae0c0570416081c08982df19f21a84ad555bf887e114ca338dc8ab7b18c427d55bb8e5e1032adccdc708923742adbc6a3265956d695c92d5010d35f6105820705be044a405d26f1015350e10482070396074c0e68d7d1a860ce40df55b38c0655baacfc20b040e567aad8c389072a0af2ad7d5af0592) (ReplayFast.packedGroup 6 0x594129469185660a4225ec2b31afd03e6000807b1ada03e425e8691004600ac0148027111a134c1598d7f1a621a14214841d0a8a1222446cd6d05663e446bf95d31b051a46102820b111a1a4408a80de8d231c0c4468cd700ae021c3d6926f245a35b436380c30566221c3488d7f0d0a1b8266bcd6d1b8a4bec0998d1f056601440ca8d80911b010c020800501b2223493788871aa922364468209040e1eb44248087011204740e58d610d2610ac2ae921b0382343c0e68d10911b082c103805700aa01446c58d1f05be0422348c1fd00ae1a4c04392cf0f564adc67d842a897b35b46ce8057097a335c04387ad24de35b415988871af512f602b82050416045425e802301bd12f608a82050416037c34980c303fa011402195d51b3635ec44387eb0fe64adc42192ed08564ae4247860509b650f207cc00101f204543488d9d1b4a015c97d80230d26030c0fe80450086366c6bd86f7110e1fac3f992b710864bb421584c1097a50f2348c1150bb617542e785d9023a1be493992fb000a486a07cc00101f22234af08d6d00ae021c3d6926f0df2221c3484cfb8c0a19ac38192b9091e50d266ac2b31f2122366b680290df21a461598d8481f303e40008d6d1b3a3694349888d19ae1a42446cd9d048a01bc44692cf2c0e229e099921a911b08241058023005600841fb8d9a81f300046b68395071e0b8c07c80550d2a22346ce8da5114e346466a92cf19af00a41598d7a99ab081cb038133021d223607c80010df201546b682b31b0a00a40cad45d010d03e6a8a8d86800323ac07c806f00020654aff8d86832b23ac07c806f000235b466a888d19ae065401295f519f5065634a88eb009e23ec04387ab0fee47e40ca82c71b3a1ba4967419591d6013c34a88fb010e1eac3fb8269256e1eb41ca838f00de0b8c03680e1000a01ec6b681fd040e372c6a98ddf07e24b3c21586050ac20654087814109a6574ca328dbe99af23ac02788fb1b46341c6c88de3004a335a446c8eb000a4b94446963b1b9122362258cfe8003335447580051ada000444692e52c4a33fc6e4488d81f235b436388eb00da01bc66a804f11f622346858d011b16352c01280870f561fdc8fc9343058258ac6e74d0b91f623ac0278cd501f201bc0368d6d0d8e000444680051b2a342c3bc8d0c9b2b1a4c0708025010e4b3c3d687ab0fee4adc6a08693085618141f884d31ada1b1c37181fd0d3a158469491f926c20b040ca962b1bc25194ae98dc09a5336543bc8d96911b37246838d911aa20094350888d010e37943d596272c5500066b686c711d603e4036806f19aa34a46cc80011b9236446a8888d2c563792000ccd501f234a4475804f000a23ec6d387fd0716021c00095ef004a009c0e58cf326a634126d3ccd501f234a46cc8d6d0d8e23ac036806f2c56369c6c58d4b2686373a6d3c8eb01f201b4037804f11f6342c01280870f564adc6d387031b1a35344468dd89b4f351c34e8da69b3323ac037804f058236646e48d8b1b6647e26ccc8eb009e23ec6cc8d071b220094350941c9b3323ac02788fb1b3236cc8fc87031b0d36ce475804f11f61ff41c58087004a33da6cccd031b1a0094ad491f89a5356fc6e9844b1b89342e6838cf519f2342c225888c81f3335497280f91b92347c6ce8d011ada33fc9d187ab0fee482c6c588eb1b66578267fc43f08a249c46db40f99ada4b943438cd511d6013c00288fb01f2112c3498d2919fe009404392cf0f5a1eac91692b71b6a34646cc86f91a4d36660398d111a321b8c3818d989b6b23ac0398d6d097213146cc8d531b671b1c35792ac9b33013c6b686870d3a36646da8db32732377a6dacdd71bb21de46ed4db3800a35b4ae98dbf1b821de46e14d998cd64e9428d8db304f236626d9cd6d0eca37a26cccdb11b6a36ca67fc693089635b40fe8cf128421eb43d5922d256e4bb421584bf098612e46828d032ba657bca1e8cfe9a53112c47580051ada34a4af7802519f633c467c88c91a06574c6824d2980f623ac03c86930896013c47d85db0baa173c2ec8207010e1eac3fb92b7085615746cc8d191a2e4d349b092730632070c69480870f561fdc0468d2303ce346a6ccc44b0d2623ac02788fb010e1eac95b842b0aba1fdc1c7839505c201ec03c8d6d040e4e24af68da51b0e1b1c9b083192c56070c6d3808d1b42079c6cc55ed889635b490593992bd958f633592b881f323ac027800511f635b46d18d071a4a0094b1d80870f561fdc07c8d5100e636446f3c6a1111d03e66b68da31a4a341c47580052c7603e46f188fb009e009404387ab256e1a746f38de4ac7758942248dd2ac4b112c2228ddd2ba636f2b00cd1527123612348d6011b3a34646d18da50d2250ae26292ce99ab23ac03d807719aa0a42a0fc45911a136a66d184511b3534d634d934d04ce0b3468c4cd5871e23ac038839500ee0b8403a804f11f601ec6b682951b52266c69a8cd51b4a366c6c38d191b4633ec228941e99ab3354a158d270df23492a15d4210f561fdcaff88912856378aaffcd912a2b1be46c94d3588b249c266ac43f24e257bca8a962508a257fc6c48d4919aa224469a87fd0716571ab12d5152bde341c6a88d912be258eaa8acd2508a234726d4c07b11d601dc14a807100ea013c00288fb1b525894a8a8d2508a63482a8ac43f00f6)))) (q (q (ReplayFast.packedGroup 6 0x33f21c9c393071e0d1410384b71b12351468b83ef094602c447b8a6528be2a5225bc699096e35242608d108d3336ac68d84c18946584a25bc38f07260d4418f9621068a34742518a94884f013c00a8dc52c3601d4038962283fb00040fe8025004e109caf78cf326ba3412213c1fd005235541598d6c83fb015c07c80011ada342468381fd19f64bec09981150566021c3d592b72c024b5c68e93891b7d07f66838d0900ae107c6ac80f90002337413e81fd1a16021c3d592b7084e56c425d93891bad109e02b8d33010d07f613e82450186015c104820b040e01bc98a92f90042044c08a83f7010e1eac95b81fd096e4b3c21386990aba1a720fec057010e1eac95b87ad245a07f46eb8db91f221a64a138679259e10ac24784c1286912de25b8d6e8d3b08241038cff1bd61a746a9826d039133fe354826d0eb9337602b8395071e081c1718cdd021e045404387ab0fee33fa66ecd3b083e342c96795b1097633746c64d0b8252342a690d2d71aa934264758d6d00023424687806d00de1a8c363805711f6021c3d592b70fee1bbc16094731a8a1a746944d0f8d461b1c1ca838f2bbe4ac2684cd2500ae23ec04387ab256e1fdc6ac80011a1e34c4690863f0d323424a38827d2c0134862ed85d50b9e17649678d2124e612e46eb84791bbd348625b84c51a4211e46914d0f80ae23ec04387ab0fee23ac0378d0f1a7a12dc9a68d8d08f2363a69ec8eb00de081c1ca838f05c6043c03d8ddf08f2050269dc6990d42364a692cd6d0002570402b88fb010e1eac3fb8d590cf634949c58d31883e58d4ad794729a4b015c47d80870f561fdc475806f19fd343ead692cf0d32364a67fcd6f269a355a67dc46f11a1336633d938e81f3356400288eb008601040228023000235b407c8cd91a0e349469882811a76015c67d8cff03a6343c04487af0f564adcb004d0f9b7e347408e808499ff00144758041004634fc67f8d0f0d3250aa67dcdb11a361a6467d47af99aa074c3d787f29a7736dc69b8d811a3e36b433c811d28ed34ce3d687ab24de4adc976863f0d324ad46c24d31800a23ac06c921a9a4f12dcaf44d258d52001447580452b9a573c4474d07800233b46b64cd999b203e46b680010cf64e6400288eb008a36246c584450046364c93d86991a2e33ee08e942a99b303e400288eb008a00046b6825b00aa3364ae68ced24f656bc67d87ab0fee4d3413386a11b9533ee0118087023a348a66cc0f91ada000433d8cd911224e6412d8023000a49ec66e8d1f1a4222d46934cdd80aa096c08e80870f561fdc95b934d2c164ef46e54891800a23ac23c889099b300144758045087e223c448c0d909f9223e4478445089e3712447cdb7089236e207cc00511d600046b680f9111e4d8c02288911b75229e09492d69123011466c80550086374409492d71b0503e6000800524da000444880f90252374207cc001000a23ac02180f91aae224402288a7050236ec6c18daf19af19e4a3b4cd58cf25042454c8a91466058c52448a982d2059451648a78002001447580411a7622460029362911f1a9c33d84bd88c61b0a07cc005272e000603d8d6d000203e421f84291b5212f42258451289a36dc44780050086494a447c3f91ada586c97d8d8902660acc34a8d1d1afe223c3e5c0292376221a25ec0f9000235b421f84291b5201ec6de84451b920fe425e961b0d2112f66ee844f1ba611146e4802b087e0e541c78005008212f4a318d3d1bc637b469282e700a2224404185890f5636443e586b5115248d4934855d06324dec6a8489183960734aeb8d50911b090c0218020897b045408e921b1a4903e66b580011ada03e466b888d005600a425e8d0719a9223666b80f9000235b4446889119ba229c44883f92c3635f402280431a3a366c6bf819580a204740ca4cdd800203e444683f919ba586c0228df11b35337600080f919ae22344488d6d19ba341c6eb86f91b3d33766cd8d8919f601546cd8d1d023a33740434d078d0a50fa66ecd9b2b5e341a448cd6d000a013c03b807125f622441598115283e06546bf488d81f200046b68395071e223466e8005009e01c4170899b25f60454159808725ae35ec6bc8d069123367c4488d8c99bb223466b80f9000235b466e88a7914e363402a8d30914f0e541c7899b114e0b82698c6951a612246690811d2b522242698cd6d072a0e3c4cd95ab05c133764468cd701f20fe4000807b19ba361c02a8d3100860a42698c20904164bec010811504864b5c6bd4cdd99f656bc66e80511a0e343608e80869a0f1eac3fb91f92bfd33ee0708cdd8df233ea446ccd701f200044468d591a0e01dc08e8cdc9a0f01dc6be8d071b3e342e08e8d209a0f5724691811d1b4133fe699811d1a1d223600080f907f2586c021804100ee22346998d310df234fc6be8d0f00a24b5a446c0f907f2586c00080430cd601dc66b8d070f5a1eac916926f0fee1f2c9d2888d19fe221c7c84cffab92221c6c1488d80ee0fe4b0d80430cd62234020807b072a08141c78d0b05ce48d414b836b067233fc6bd8d9f1b42094c230816915a533fe35a8cff00ee1be4af28dd72bce11842ae88a89a17038467d86f9114e367a683c6b500ee021c0288cff1afa337666e8cfa99ff0144af18d2099f7176c2ea85cf0bb249cc4538dd699af1c0c6ac488d9a86) (ReplayFast.packedGroup 6 0xbc47e34d6fa6be58ac9504d6b89fe4c348054d598c2a0f343c546ed8dda19926abc7550cc933f62fc8cfc9aab136ca9a4d53a38a055c39285569aa316a4ab04d4f8c0e08a26a6c3b30451352e0c582229a9320dc1eb4d478336181c1134d458dba13c48f28d438dba552a69fc0c3043934f601994529a770154b104d39840a563a69bc39f23bd34d630095749a6717842944d3180aa4b82216c677085934a61e3954e8e93135c3a44d258c0e5672691c3a129813486012946a9a3f00bc81d4d1d806e5012198c1510661142e02d935a84070fd428540b5840602d23cdc2410f350bf612082fc853f08fc14f4793847e1e4a24cc3f309311ece1f987b294fb0e9453e4d1b806e509a68cc06328e5345e1d594949a2b0fe49974d13877e22f2688c39f23a5343e975875f0ec643ba11ac2070469342e1d4821a9a1311dc9e74d07877e55e2138c3cb0dda09c49084d058bc613b430f4d038c1e169c31b4d018bce0e8430e886b2b1933fe9388429056d33f61ed821d016e490a139c27300ca0a420bdc17b043d33e62f58163074a083a67ac26d262d33ce3069326865b17c41964cf1875653f2675c78f2541339e2ff8ce58bce1872671c36507b1061e0c3822699c30e3466fc383057122c6058802d11613376303818d044d33661e1948695630e7ca5d4a7d8be608424fbc731062526660379308865b032c108431b86fe0ebc1e8831b059d0cae1968379065509de13b929291ef1814283888faafa15aa446c05523f11a6691693fe8bb711dc9c94595806e19e49d244c180ce052c0ef81c484170824105888c89771a0c2ca442d861e094a1c7c6852bb907f6002926281f301b408940018002336c0fe80f900ca58ba07cc1fd01f235b41c78091087e1a644759379085a10a49318dc71b7611046e8438f83fa1a64104820b012223ac21680ab1a2635941c7802107f258544fb438f9ab2344c1c782452b2226641628d5683fb1a640fe92fb11d507f604c80f91b4203e426088eb11f60e3c034839500ca0b842ed81fd00d617542ec80670b1e35b410395f10976223c04a8ab0911f35141628d108977568cafd84bb088e371a2edc06b0baa1764033858f040e29f452d80951a9e28c20fec1fd09831a6497d44278cf200dc26040f9884e03e403584690d32585a25bc0af03de0a3a07cc00119b6223c2ed8d6d0d3203e425b88eb085223dc6b08d6513ee12e4b188d1293ef082410589f713f6008247bd5f71b8a110c6dc44b781f2223c2ed84b711ee1c0c6e248f780ca344c2ed888f01f212dc1c78069072a01941708067009e1a64102820b040e336447b809101be23ea66cc3f11ada110c2238db91b1a353434292c3085208f490585451a061fe49e08d3891ef0244448d1cd14e912de1c78069072a019417082071b3a367c68c8447097230a45f1809101ce2ab207cc6990bb603e46b68395071e57ec21684b711d601a403282e111ee22446ac48f780ca344a448c0692b86355c162809114e9223e07c8d6a8bb7109c34c85da8d3b02ac47f4699800a00e447545db8bb6026447545db81564bea260d3d5061e095225dd6371b3d03e625d80f8897b1a8403187f725e512ee000847f19b503e66b6867b271635b433d92a9084e03e40fec3950712567a07ccd6d01f20014000867b03fa013c213842d0852019404884bd1ada0acc25d44bd8bb617542e785d91b2636fc6eb8dcb282a49ca25dd5af072a0e3c17184bb097a13041c987eb0fee4d34b0581211a2d13066dc81211a3912f67c881211a2910b609b92fa884f000466d4393806e50e207cc0011ada19ec0fe88eb08520e4c01c889101f10e4e6b6867b072507f61ca838f05c633846ce8d871a7607f4475803907274de436141fd9b3a018c6d2820700ca019c68c8d351a8e131416687fd1762213404a842d031a2bea07ccce519ce33ac6718cdf088222d2000cd6d03fa000407c86a919b103e66b6800103fa10fcae08d6d01f207f41c9800109821a646ac8427058e12f234ccd8b088a11246c495d31b191306ae68cfb2b7112f66b680f903fa0e4c2138395071e0b8c21f8d59000201ec25e888f08524d7447588fb009e12ec09d806d0d321ff41c584c1004a009c6794699a69a582c2248d8a898313042248d372b8e352a260d2cd1a9912ee103810f14f212ecad884c51b8912f66b680f903fa0e4c0008cfb2bd512de08a92fb11f5109e6e58445089236fc6eb95d31bbd0e4e0fe843f1ada0004353903e83fb35b4000867b072607f435384bc87270e4c0fec1fd1ac10e4e1c980f9000235b41fc961b26e612dc213921b022a13046ae83f90416082401082431a41130602a8d56884f0fe407c961b084e01540288d16884f0e3c1fc80f92c360e541708d590416082425b8021048658b41c980011ada4dcc35386ef084d12de1c980011ada4dcc1fc80f92c3635641ca838f009e01c417084b70566109a25bc6a726d1109e68584270df636e4b05802b2b51109e6c292d71b7d0e4e213839325c9109e07c8d5903fa23ac47d8427009e35b4000867b00f6340401280870f561fdc25b806f1b164d349cc8dca896f23ec1ca838f1a3e04ec6878dcb09760b9c9f4439381f235640fe88eb11f6109c02780151ada000433d807b072a0e3cb0d807500e25064170813b2bde021c3d68287072633e467a8cf12c42)) (q (ReplayFast.packedGroup 6 0x4c5612b9314acb30374b2bc175042d59561b78fdaaca70cf41b756478682591aa29c00728a559460f19292ac9f001c002810aac9b005c0088108aa8b1cc4aa2564b9b4e58aab24c28f051a02b4361555b8c22556ab23c1512c8b1c7c18254f5876e53d2b21c1ff04022d3ab20c1ad00ca07e26dac6131b6956be0c595ae82f717e41d580dd02f558fe039924e974705845d1563b8e5e31da829c2cd20a558de1cd8314ac6b062441c5631873e1dd2ae8d5d1256958be1d493e4a6130bdc1aa93088eef0e8c3bb562d800e005c0c15627a356350a8b9d16d291645cab12c35f1b2a348aacad58f2b2a0caa193c2f7075e563caca8326ac471b8caf655a9874256a2b10d205105e58761b083d8ac373efc7e086f11f7927de12589f6ac2f4c3427f8ed8ac2b1b9c35c8708ac271d3c3b4560b802e004408655d38782574ab03c82b1aa9468e1d383672bda0f8c3bc91a2ac03192439d55ff849657de36882baa9570ed4a55471b8e361ceaacfd59f14f957d63ad9348abe70e94aba47218e421454182542babe650ac62e55f386c20d5c64155f186020d1aaf7c2f7062557b613695eb8786484228bc5170e45565e17b9596abd30bc4a68559786a6565aaf3c0170012037aaf2c01701bd578e39b85eb02ca537a188c355062154961dd95249b7f0e746df4ba382ca2e8aaf0c3a31a85577eace9209299157761af91f31a45575e24784db0999575601c80dea4030efc90055d3874e5492aa5c5f32a954e7e1f8939eab9f06340eb47c38f860f62ae6c0e91a49571e1de9524ab7f17c46aa52e1878e4b821f1c3bb06ce0f8aadcc1690e660c52ad8c6e9099950ae1ad8c50a7d70f149f542dd84da3364172839105b94e7e031939f1a313706a158cd899eb08940c4956519ea1de46e055af876e206c8d283250446096c07082e0a8570e4467a47d7a8561f5aad5c69f04cd56a6902882f29ef0d841ea51d5874a47528d1c26d077e468a6e1d2a126be466cb15437b8e8a53da16bcdc311a90b4e16b837b05a5568e34082baab3f1f7446c91faaa97552c8fd51d58faa46ac8ea830d238956761d085ed02d2083aa85c5f302d2542aac8c82f2b1f0ebc1ea5207874a17cc3ea91ab240d55f601d817caaeb4e5c9048d429a8f0edc6a355618c8e1cea903ca7d240e1dd2a7ac19b0c0e0ca4a7a8226aa9f0ef41f1554b91ae1f6c691552d8be6537aa94c11f1c4154567628e61022e3bd2376c6eb0dd953f628785dca9830b9c171806f25f1346e21f8d1aa95b1cbca4d549f8b7615b2a4ac42f0911524e0c7818b17f5521e32c86510eb9208e41188c685bb1de416e54778c221e2aa39c06525f10b7616e8346a8d706dc0d88020a8cb0edc6bd54638a1a0712a2fc75f1f7951761e68dcea8a70014086544d8c2a36126e9c1891ba550fe6be80aea87b1d3ca5654398a2a1772a1ac7e328571f440eb4a139426285c0105427919a52eaa10c3c5068d507e3af832884bf100429285c50955097612f825d2a59506603681bea82b1814918887d099a17142b65411a3a20f5aa02d1d123894ffe1df91b2a6b7058c9ad53eb8c2606ec11b47978f2e02229f4c1251bfd4f6630a91eaa7ab1a8caf953cf81d604aa9e0c2f107b147ce8f983d4830f181c0c353bd85420ae20eed49303b94e8e2f693a2a76317b41ce93a382c6083a034c06500d20b829cbc3a506594e4e1d291d49b5703a46d5538f888639da6bec0671af94e2627884b0a39b0e942f991cca7034a4c03691b2a6f73e7476982cd1f814dce163902ca6c7019c0df535b874a47543ee9528a6a714642ee454d8e7219942a691eaa687403c80886f120194cc63b28708a65f055c0fb532780ce071247dc00111f64c5e368961c9af30f3c6bc531581ba0ada984c18b06514bee2f784a50ee94bce1d7835907a94bae3c78fda9b6718541e68db2a5cb0e7c3b952e18eb61e2a1e8c37507a14b360d481f49bd7139c6f552b189e233326f5cd7b01d237aa956c6bd0ed936fe6df832c853b0a7437282d4a4f7139c095527381ce46a2929c39d065947fe032806d03e547e60f39292a3eb0ecc6bd51e5835a477e2188592a3a712a486351cd8eea482453e503f854a0e5a3d3c7a7025940ee0d293b09b2f0e7c6cb83d69d5736fc8ea4df1879a03849ec4dbb8c0e36ea6f5d1f50fc937a60cf94e89bcb167428693309bc70ee41144de18be60e946eb820e9b4f041c6d34ddf8f1e4d7a6edc72f293d353e07383b91a9d376641188d89baf48248e24dd381c24f126e7d1b3016e36126e5c8611069372630a91c29b8f46cc05d8d849b8b469c1114dc38196217c6aa4dc187220b8a6dfd1f307ad36f61d983652c0633726ddc3d71b73469c1144db787620ecc5db4db5ab164a4a6d9c89d00de4f626d8c647270136b60c781d69b370e441c383951b3536ae273812c9b532cec0cd8aee9b4f04140104da5a52647bc0e24da3962e32540c68bd29b3f17bc2f98b9a9aaf1d646ab47a78f4e20d26cec0450915366e8ff93eb072d36661d983af17a5363e1d88d8e9b2f20bc8d58ab09b2b47cc1ec4d938c2236226c8ceab1d5e3ee408d8ed29b1f0ebc60c4d8d824a3aba6c5c64b0c8e1d726c4c0731139361eb01929c9b0b4a4c8d9806d0219360e022841c9b03005c0e24d7f89fe402a6bec065278935e63c78d789af703a430482289af3) (q (ReplayFast.packedGroup 6 0x59b61d285f32d92350c36e85c32a09596e32d965aaa131f5444a8620a5f759b446b492f925e5bdc1fb86290c5e35748f549338d3a24ca50ec0ab090524ce51083a50be6007c00a800d00365424509492f87ee3f7a34ec4b51266287497d892f0d394bee5058a1d142d354e316862723d528764fd88d70fb629f4252865b0c9a0fdc3708fe493f70e946a14933896a27ec499869d1416285a34ec69d0b4a283a499c9fb096a5ab444a892f0d3a17cc9ad8a1d0b4624fc30e860112652876aef85f3139a287430e492f8d3a16ac9ad892e93fb577c4e6469d8d3a134c1fb83f909060834326801f001a197c05680ab13fa273439d817d2bbe155c51349fd841a196c326800d003627d437080df13fa283caef89b493fb27ec1fb89fd19cb12947f249fd87ee3ac234ec3f70d3a339444a91ab13fa354c8e292098e5e283a34ec3f90c02134c1fb848309ee1a7250ec6010bfe28726a9c3a50faa46ac97d8a7c9417138c2768a0a93fb1f548d58d53272527ee25184a1239924ae9049608896b24ac1fc83f71fc23fc425a88950faa46ac53e96992c1112d64fe8a050be6188430e84b513f55ab63ea91ab2726148c8e249fd925627d44fe872f125627d4326865f0e72404a4fac3f707fa17d44fa85530e4a055c6f049f587ee0ff4b56492b93ea24ac1d2865b0c9a1b8436e96c91ada2814500862d2051280630691ea92575bfc500892b2df95bfe30289fa925716842cc892b26b627f2b7cc6311aee5be2b7eca052df718044fd56f98c4a18ac8f556f787ee3fb2b7ac5230819367601c8d9cadcb19ac22896e526d51b2e36386cb05cd0c8619082c704c942260299088a7a71fdc95b93d304d11ee602b80290f71422601481d1011139468448e50ade70ea467e56f189464882b77c7b7107e1032b76d00d1ffe111c7f854f38aa653cc2aa56eb89da138c65a56e98ce64ad2b73c5f50c6934c63508449025234c28fbc3a523ee5822b72d2d50c85507609180552839495602e84b924a9130618c855d09815b8e02b802703a602229cfc23d273d1c3e11e870f06461914205826aadc3011c85356df85660502b6ec66b08a24daa2bec57d25d15b6e0128125010d5b662d093beadaf1604a3f56d58d42142cb69d1bb07255b46007849aad9f1f749cb56cd8c565102b65c689236109de19c8276ad9313b436e9050ad8f0ea410b56c58d461abc14856c382c61f5c9d156c187620bb41eb837505a95afe27b80e72ae55af61d98603253155ce3019572ad770e9c90356b986b6563ab5bc60f077e4a4aa1ac18b253a0d54a1a56b5805619c49d242558cf20952b59c029010d15ce9d08572a5d31a8497456b18616444ab57d4a90ddd5ab62fa8550ad570ea4b30425584aa1032b54c4f309ee2aaa6dac3bf1b695a9e0c583b72ad95a962fb821ea36317d42cc91b0ab3317cc30c922b23894e6eacc939b0dc14d9e9c99367044d5a8e691936719b954de46192e4893b1cbc2f785070bfe54dc449889510ea46ac29287730ede0ddc24e8810ad230f2430a93db2526067c6d3568f87aa4a54310563986a60f4a3c2c3cb0f0956363538434a9ef0e6ca7b552f8bfe1872a94d4c90e6e54ba847c3a1041d42268478451089642226a8c5f91aa137b6a338dec9bd305c46f44d9f8bca367a681c5f51a0510b6019842ca7cb0e9c9f2451787425632181c3030a2d544e1ca80010da20e2415e53f580523e429ebc06d27ad03de02c80f6a6270e7ca8950b180da4c4a83cc06d27e941462f296389dfb0e74a94443b8b0210ea777ce6d089a3a42775d0511dd63bf41638eeea0a341e48589050aa5347cc108496f8e5e25ba769c3b319b9378e0738de2887701d421d4df9aa52187a29fced30a7e37e40948ed8a13339742218e5ea11f423c22290989cb3432c22290d49ca75a3c73696911d21394672c8e510886394ab50c5d70b9a1552b4fc621252a0f62b4ec4a91d695a6e0a7817ead27090cb4940bb81760e5ab4cc4a913e95a5e28881c8ad2b1144885568fad1e4464222913aad27091c15c5691888639e2b47c44b08a244026f9c67f0835049e6fa8e4f024e39826c6cdf31b195a360c4956c8f53180c3d48224868b0f1c1a2568b87660f5a29fced3023a04847144109800e001408445338a7e14cab44cd59079a4e5494951d3a3a6437ab43cab118655a16896915308963a0ab41c3c70f155a0634284149b071a146c155f1878e1d54af8567f8c0648eaa94d245044d3b4e76995291f7155b6301956d044d36e61d98db8acfb1a2439c4df39be63ad40918e289be7049c0948df29b1b3ee46c68e20acf706a42d1858eacf301ac09f567785920b147d65675a3a20f6283cc2c9058a41e2858c2cd216150461cf941125c959ce558839f23ed59c630183b32cdf187c9228228aadf180c1d9956eacdb21b431047a78f4e0f62b35c5ff0ad136060078d80acd317e468b5667802200140c242cb87720804165549fa93e485a11bc2072c9a08daafec0730b1d57de1d287d5235629f4afe80c32bed54b6398952c8597469440d882504460b2c19250c38e7a58ec861432f872e0cbc1704da9aa8e0e5a6b5c1151ad5368e6d48da2accb1a2c39d563b8e6258ea3d7c02b0f5d598e9fd8088acc317e410e565f86ce0c12b2ec06d03815936b238396a9275934a0c4da9a92636a2b2dc64d0dc1) (ReplayFast.packedGroup 6 0x52b45584f418dde35626a8c01f002a0cf49b84a2b8caa197c3ae8a17879a55e2502c6150bb912be6a186dd11aa217c257483fa132112c22890c48e7f111471644b5896a193432f883f03de27341b58d51140a28ac2ce8a270e7e1ccc50b4a2b93ba19541fc865f07ee28ac3ae874f1c6a3fac2228ffa942f0fe41fb8e33142e3fe26a8c9dd0caa193432f85a30b5228ac3ae8a270e7e1d3c3999030907f273441f89f106c2193432f873b0e623f5a50bc4451fd1270617b83570e9e53d241fc83f12b301744bd483f82ae25bc32d864d0dc2285cb638d0b144e0fdc41f8a05080213a488780db0a0520fe0ab83a907b6342c41f44b582ae270450284b5015a0db40fd44b593e23d044c889c1140a0ff41fb84b51aa2289c1cf8ab111b220dcad2836112b112d64e084b512f5460e1cf950ea2430e8c40094c89e83055c326865f07ee44847a089f10e76155c8c18a269e830d440ab864d0cbe0fdc7a0966d144d3d061fc83fd138228149798a2b0c9a197c28d872f15621ce446987a31e8254cc0d391410ace3e12979c6132cf5460e1b48d071e8144864e08a0502ae465a7a0c9dd0caa197c1fb8a2b0eba1d3c8c18f410a464482904d62711293ea61cf92f29f1f0fe47fe9505088640824bac91112ea06344a24ed7abae48c43e9495984a22732459c05d12b1175610285d490c321844594eb389f212026b8c2f72a153586305858e9abb18442c74d53877e5142405c80b28f927f61de92c8938354141fb965b13fa4034221911b0dfe270267bc2df0219283e2e483da94031a6ca06480b90160bca4fec3f90d7a541489d42dd878e0b724e0d0af088642324dac6110bb9095601b825492df1b7450b495d9fc23fc42228e2a9243180c1db8df8908301744b4483f8ef6196c326865f0e7220fc3708a0f0dba409439889c0907f197c32687390bbe196c41f86e10e5e094400f8015001a006c81286dd142654bc44a91ab299226d241fc65f0c9a1ce432d864d07f20fdc370883f0e5e3fa47fc90251082401c3808fc2908310fc23d84791c66407401580570d264d44b1e483f8dba1cbc812477b8cb619343bd86e10bf220fc2fc864d0cbe1ce241fd00f20261ede36e92088ef7017432d864d0dc2258c36e900e87f70f248d9425180ba196c32683fb04a217dc37089630dba400c1f6c4d912d1094602e825107da28021fdc05d04a20fb41fd85d512c50fee02e825107da196c32686e10dba0fea2eac5f714010fee3bd902887db196c326800d07ee006c1028d5d12ba0fb427c80df12c61b8467b84a91ad90fb610285d50c9a197c3a1896f0e7235c2128c3f904a101761fc84b500ba094612883ed1ad235842208a1c87db0fb41fd83fd0ef61edc31387bb8c5a17723dbc3f92a0a5bb23bdc3fb07fa18a4335c62f0bb90fb6b4c8a1d202d09461fb8fed1aba354c7f0405d896a10fc1fc83f72d7e54141288fdd1fbe3f8c2258e251fc219ac3bd8621112a1f548d59393238a01740f787651f91017601683f707f23f741f68015001a02bc09a8fb51daa017405887bb0f6e1e740ae815912411ede11e823b0f6d1dee3bd89cc8f771ff43f9920b288e1ede7d0827b1f191dee12883f707f23f7425a95051fc63f842258e25041a1edc78981610ef624fc0f78fc88f6f007c00681eb02f91dee326865f07ee0c3439d8fe88cd709441fb83f91fba12d4b5f95051fc63f842258e251fbe10fc00a800d14fa3ac43ea87dd026e225446c87bb015e18848e28f1303de27341868fc884a312d4b5f9505087e00541288445088640048068e2d0cd63f443bd80c3026e29f43dd87d50fba3c6c44a88d90c42471418689cc8ef712d412884432d7e541421f9001201a1114716866b1fa2007c00a800d00363ae4018877b0f6e1eec95980af1e363d5c0e58145107e22543108a12907f5ab48ea88411d651ede25a825108865afca8284451c5a400409a8edd1f7a3ae43bd80312b8a1edc41f8eb3112a22b43108a21098a1c1433889fd08193ace8d596ad238a19d4206477b8cb6193425486e1203119ae00a800d03de02bc09a828504fe3ef476e8f952daa3ea2128c4b52d7e541421f83f9002a00347f78ff308a219ac7138ff10ef63f2c0f780af026e04d4142827f1f6e3acc76b8f8f1f46482c8dd82508ef712d41fc95051fe63ff47f883f72b8619341fd865f2df21ce429987630ef63feab7cc4b507f254147f987651ff15afe25a96bf07f20fdcb7c8fdd088e3f8ab7cc441089a3fcab5fd50509695a661fc83f71fda11047fe5505887e195432686c2a71f11449c7492b92564e4a4fac23f04820e02499c3b92d7d24be17691be8d3b17cca8296088bfb22bc38244b5926612d44fa8a27125e0e942f9820d03fe196c326801f002a003400d8a130bf62884370848f1a861b7446688d71ada1f6c8f593930bfa147c40844b58d3a12d450ed6f91aca354c80544b5896a5a641fc83f709f22872b4cd6fd13ea5a6450756fd8cbe27d432687390e5e404ab4cd5f3120527d625a96990b4a27d2b4cc933096a5a642d4893f2a962732b7bc01f002a003400d8d4314255a66006801f003600544998a13074a193432f83f71a86235c3ed939302ae59b639d855692675a644978933112a1f548d58a7d09525822499c69d0c4124be34e892f126659b4b4cc69d0c4222548d591fb1369))))) (q (q (q (ReplayFast.packedGroup 6 0x211e3508def108e190a051c0a3012e008267bc06f19ed562e015844f00aa56d2a94c0b700820032a8dc3830439337e1508cdf242134360288d0caa1f01c421b431d8e3214dc3a042fda0123b9408f8e348293052418e82fd0f9a0672a7ad57306e241422f0c5e10c3922c69c988b114f947be1e691eea9cf47447d453b38a0e17fc2b54df98c164eca34bc6031bf10c8634b8320a8d71b248dac0b90935003600691b4a8b30034b7953ad801a5a426dac00d1b694e86006964aa67b0034a35503b801a40ea376c00d0dd9369e0068da69b3700346cd4d57801a355a67ec00d19f933c60068cf0a5ef0034ac55241801a4902921c00d24854b8e006951aa16300348585079801a41e294bc00d25ed1996006866480430034010525d80a607440415245a4c6194424d4ff99fe63fe43b28fcaa3d740643799000a33b01ac9d65053823e51627c7c5071aff17aca944d51807e105a68fc14b03be00ec34c4a27919a4aaa510c8d70fb6145a509d49d0b1d278e68f92d52db525d602a96b28f7311243dc49498e66094a4a2c14f23de0e0c1ed491789ca4672483c35f2a65240e28685990aa123d617884f72531236e00682bd057202dc92e48cb878251da39cc8db1f2112d600680d71195101e006868725c5082e006820b11d50fde0158407010d0fb6004933c84a313ccb75405d801a57c4376400d80ba09440068a1284a3094425a83f70e72179cab780e111ea00341f6951d29cd23d61fb8251096a22ce2f383b30c060e7417692968e73094425a83f70e721794ab74739801a01741f680e12a3a25144a4465f87660e7c1ea46558ace3fc2326c39d2d710176513805c87fb21dc42e43f787ee00361fe8251001a1e3c39c43fd80ba193432f873b07f9017602e865487ef0034459405d801a01741fb88f511d313dc30b88e58f1e35fa470c3650f5313dc4f1405d80ba185c1fb87a92a1e188444f883711c2245c178950491c30d949e0405d80ba0fdc47088e5040a240c51091eb11d2543c308862112ea241a481c3650c2e00341f685c90bf2240c1cf8ddb0e8a1e3c3c149e385e25a7a4cfc4f70c4125d69228ed292a70e6c1af83d49223184c1fd48ff8c1a1e0a1fbc3f70cab094425a43f78c2e0fdc006878f1f1d0fde1fb96fb001a278c30b86550c9a1b0c1f6878f205e40841cf86f70de241423dbc6f520050fde05583f68f530fb43db43f784a21ea41fb901687f30f1c3c443f7887e04541f683f907ee40bc7f68ffd1c6e00ac693900b08f2408437c8fc690831844a6d47b7a5421ea6006878e803f0a1c15d401581c24e82006c01529ba003200ac99f0bca12d2006c99f096a005400f8603001a284a00fc015001a284c3db899f096a187c44991a5078200541f689112d4e1ea4070801f0c221e2c3ad805d12a51ea61f6930529e9007e3d4805d12e9006e2b38fb6802b0efc00a83a707c20fb4ae18d590c2a289c9498d510036289c006401b87da2104a7386e920210036006801591fe0e9c00a801b27b6043400f93b691ff0fb400d801502164c144cf84b52a1e0fe427f8ed9200a23fc7f74ef39de6414c8605677877a4842acccfaf205a0b347724969874e53ea4a2c94501ea25a29d0d67726f54bce06d82b69d77062c4904a2787da356430a8a269cd31cc4acc4a1d87524fc23dbc7b7133f0fb42594989888e114c73448ff898a26244cf80e711fd282e2f5850702ca54a24b1d3a123cd007e1df8207003e197c1508a1c929f0384ad943fd87ee0ff40bb92f28cb7542428b43fb82060fea2eac4a309423aea1f6c3ed096a282c32d43ed8cb6175402e83ed12c51ede50584b48ef70db4b2d465b8ef6253c1d583c10cb61954377820505420e5c00f865f2cbe4eda39cc65b0c9a1b8432f873920521edc819494f8ef65a742ea865b0caa1bbc1e583ab040a196c32684ff0dc2253ab4ec77b0baa1e3c8054a1dacbe0e5a4a7c2a1072e007c32f82bd02660b8413683048ef701744b4877b143a17943008619112a46ac90b894e943b287425a56999fbe5a74801567b93fa09fc9db566d86e2350ab2dc3a907c11dee6b490170efe1dec8f555c5815213ea8f1c3b3073a478aae1c10327b554d61cf8d42aa673b4c8d395a492230174488550f89c613dc47f55058bca0e7cb5e4f8f87ee3e3c7f654f590824a6ca73c05d129152b627696a8a92f112c73553eda7da186a0eed3a302c60772a28d415112618629ecc85f11314dc628e8810a5930d8439887452a6d0dee908837b2515219643286189cb34a541ea4a2b89ae187a513d1c31455288610393d8942701744a249f18c322776a5e8894939b0f1c30a929326be0cf41f449a387725a8a4c8c3c1072d25ee26c848f292d25be2f6873323d1242e35b876c907f5674a7385288cc720fc72c8e64801b007c00683ab01b659a40c18216896b12d41d189cc896b196c326801f002a003400d890b14261b844b78d4311aa217c2f7805d12f612d42e492231442030c2a6c4d92a6912d625a8f1d040a198c32d86550c9a197c8f5854d0bf240943978a26921727344f88361121620bc8d596f692b313fc803493f879e1e3a485d2bd2d720f54ad283d9134627741d6899105e2242c081826d259112d64ac84b5127e4dc4513816513994dc60ab83fd07ee17e42ac864d0cbe1cea9a8c3cb24214bce2fc8558a133) (ReplayFast.packedGroup 6 0x485a118c231045e1724a8d49b7801200140e249b1a9922d2a4d5c20925c6544a4d2c4010d39265e1508cd8932b4a14b5f499186c2091a4b5c61112d526061cf87e1234a46ac41688932c620f5c380861e864f0e6c193497d8c2a47ba483c39b120d25be0b4896e92ef00d4b7a4971889a4e3a4b5c1af2be925962fa972a92bf01549a649558b3237e24a8c3a72a9d240e2fa890292970784b704947888e49524a0c67d263d24d61c68d9a8fff01c46f6446588ca1ffa12ec23d04b9249e9c08da4865f0f0c197431b86e60c6a193c353064d248e1cd9596923b0d74a1e491986ba36b2489c02f28e1243630a968891e30edc98448ef8c225bac3c348098f1e4a7a006d355001a4f6a2decdcf2ad109261d885b90b7a1334404886f06ea3522123ce590c39090e9d188928033029c0a040138032004a00eceed1e0e0b1483f4019874e5a4c3688001048e09244c8401384860074b4982bb0756030c00988ef0026030cacf801891df567c4aa46618bde58c232ec3ab25e5195e37f90288c9f13e42d592fe802b00549bd8ee1058e3b42203c35305ee58da1a2c4e5279d0c062d092cc8473039c6dc401d8cba193c3704013935600641ce82430026101cac889a48027006400989c9003a090cb1989c319ce57dc44a401d8032004c4e4801d0bce5c9c1d9823906a25a341a242398026272400c801d2e4e0ecc32b401d8bce0e74b9888d711b221b441b952f2d72270c4d296332e4625f2009c30100260064327800b003a198411c48df8e4a539211cc73b02fa46c411c4657873a195a46ed5f7105d101e1b0835b1349004e009830180320c041ce84070caf50148fb86dd1361101e20389810cae193c122824306d65922203c3b1075e193c33094c527b6265c081873b2e5223c41788fc286030d44b9a40138602004c1b0891c80270c0400c80132e2a0e748e2940511b20ec441b891907b252a417888de8603006400983cd0cba195c33083652a960c0447794a92e7e5abc9aa89b7132a1d7419e86e91fa90c06aa5971a8027007400981c1079e0c041a8834512450c062f9839d060223643b997272e2a0ecca9995dd13850c061ce88370fba56949c9891302c225f211cc301126a378200cc23912e22374b198951075e081c4b2860d080e24341b2865d003225ac2fa850d2931238e3a2892691bb08e44b889650c1a101c4868365073e25041d9896b0b321434ba195a5105a46941d99603253a06244a8875b0b2108e6203890d073e08e46de8940847308e4203890d129647441cf8d4312bd08e6203890d12ca0d941cf88dd04720de41d889472952238c17883d9105e20548d5894b0e620c4c79696370ee200cc33987470e961b4cae8496592ee17944b289712a5e22548d59217129525962038977121a0d941cf8245049225944a89633078e1d6c4a0834f076606249644965880e24344bb85e51f5220d4436861d0c022592ba1c60912c95d062f5872f2a6d5cfe32e865729523d02964c6032c05101e20385ef12bd101e2038951073e252c90b88d9106e5ae2203c36b2592101c4b8573b8bca476e1cf836123b54b2612282492e762504a6281a7078a25dc1a7894b0bca4b22b9dc36b2e755cf6915952eae770d140c4860707660e7c4a583612c055ce62cf863aae6f1834b7357358486195c32782452c915c7eb8f83792bc55cce17b95e2ae6317949725405a80a0f52b19c3c5048a09240dd9632ae5f180c2f383d51dfa20b441a80c3234a21b4114861f01c2134c09d572da35655524c0c3b3075e2602b95c60b0b3218cab91c6032e43179430e54e582ae46c24b5d67312d53cb63b494e507b126f6241828b090124d64de9723126926f679697211379273e0738ef0924f0f54a72876a9247249c4d289cf06be248a776c6e31de60b241638eecae531cc44d257278e6225f24d8c73113615c9627c874286031cc41805723923a05a4486572182c225aaa10c2450026007412481c128420712ac8d5f72b2149ee074927aae3f53248e8d1d112a53cb60b1816512953826704971f1e66113c796571f888a11247974e099c1638242208e0cae3b0804304848f28655c6eaf989b0ae330e84aee4927ae320d541a98926ae3324741ac89aaa50f16e494357178bca54bab8ac731123936e66dc83d8880f09246944345848a09241a243018e5e26f2173c3c305420b9c10283ab072e0bfc180840701aa0374010571389b25352b88c0a104ae0a32b87cda727b55c36353939cae17138c2768b2aae13136434e40df801e001406f57078fae4e4a8e4c19b06ae1d3c1db91c8ac07580c11347c5801e00143e257058842450ab81c5eb10055c061e488bc9daf3b5c19656ff8842133ab7ec18d2ad95bee1e48103045d097e2f4825eadf302bc71147c58c1e40ec07f8230825b1f14096400d81f60032b6dc3a90bee5204b6d83daadef46cc9c08cfcade71ccc29456eb8eae1d4c33256dbad6e54a468951dd873e47741eb44078542101ab5fc2a12496101e17091fd080e0adab5ec3652d855ace306878d07821e1ab56c60f04695aa69ec84aaad4718443c1569d873617ccaee569186ca0e7ca9951e18faa46ac8f09392a747469494d51f3873a0d948f993a2ac971cc41b09536aa9b17dcaa6483f8bda20fab0fc4f90c7520fe0b4883eabe300a402a961f04d156d615582b1072d)) (q (ReplayFast.packedGroup 6 0x3f1412284a71ff6015c4898ebf021a1eb493784b8821b012c7f5802b1a1a422408644b980963fac13e83931f31129e0258feb04fa3e6425384b79a921eb2253c3091e46012c7f582831c6a00ac1408fd91f8a09f47cc82451a1a42247728f5f283654a480496f11d7d0c260258feb050638d401582811fb23f1413e8f9903a633543f9838b28f23b942358ffb28364024184844f19ad11ae22296e28613402471a81291f8902ee14480f68097012c05d901f26ba405205dc0bb032a11b480a4195a54e402207bc0f71f3104367af95291dc902ee80a943b0097012c7e24085821a08b405d404b8612407c0258f990df240b4235868d2731012e0258ee50612021413d90271c6a00bc7d7901f032a3fec225870300ae4024a3686f91d7e40b405b813319ed06560178faf203e129c35a82df26d1021680f846b2bf6153a025c309203e02140258e3508e2153a025c085087e012c7cc8309203e3c8c019819484f71bfc80f408580963e64184901f04f638d402886ff204e10a475f946d010a1be42258005205a14847fd427b807e021637f88d1204d012e184901f1e461a34025802d004e3afc71a827b1f5e482c3fe884d010a3fec4a3900908e24df2235c6ff204d012e0258e3504f6012c71a8309203e3ebc90587fd109a02147fd8947201211c493840858612407c8ce86ad094d012e346804b0612407c791811d010a074c7ec82791f5e482c3fe838b0c8610fc20c4085a4e202147fd845b20290216938843f023a1a3437f80850ab50c2679183091dca3f142358ffb0bb638d4013942d1f5e00bc7cc927700ea3d7c69d838e88d73f14791846b201250dc2378ebf096e3ebc93884c11f3112de237802f24e23e62235cfc508d60a0c7d7802f05123e62235cf231f8a0c247728121097238d401384492b5a3ebc1408fd92dc611ac3d6863f24de0a0413e8fd9281e3e62235c44920a50e3e1438fd8861319fc79183091f3209f47d7901508e63f1414482871c6a3f64013846b071e40240948589096d0e3e23594371d7e048c2c4838e86133c8c07b8faf1f8a0c24804943728363afc7fd84c180660a0c71a812300ae0a047ec846b28ad0c2607b8faf1f8a19fc260901508e60a0c71a812905023f6423595db1e463f641848e35206234f4519805703e24d047fd44c1898240522add02d2732409a260c11509a611cc1418e35028210a4a1690271ff619cc3dc449f828a5002235c1d3202a4d7479140f79f8a00be0178ffb01ee38d42358feb0bb6407c2a780f71c6a00bc7fd846b1fd6176c260446b88d6156c804446b893e3b9407b8e35005e3fec37d902d28ce11ac443455b893e3b9407b8e35005e3feca0d84c188ca407c253c6f92059127e07b8e35005e3fec035849f20121c0c2ad901e893f03dc71a805b005e3fec232902d2da64d3207bc02f1ff600a42608feb094e407c3538595089e4054804926928363d7c772849f023a03dc75f4595894e407c2608feb0cf200a402a802f1ff6244c75f849f1dca506c4539008894f00bc7fd86ff094e1be481382c1133640b2260c055005e3fec260901f0f964d34905902d1dca519c22c854f8e064022260c02f26da3fea24fc02f1ff6127c1c944a78f96223224fc2c500aa35d43f587f30fee0e2c9a682671a1a40b4347843f089e405480492c1086a5b3427d40f7806e0b14a3e80b101ee1faa1c7d5b7205900be031849f094e00bc71a8449088a40247f59015286e3afcadb902d269a1bd43fc902724de0e3ca189030805f129c21f849f0d42018c2608feb0882402480a802f05163f64b6982670a1650341608ee51ebe01949d592b28983342424f44b7a55240b2253c49f0496129c71a854f201212dc7f595fb286e0aea25bc49f094e38d42a7900908fa107c6cd84c105163f62253c49f0d42018c01484b72012129c75f8913024650743398ce70582409c9f1902c896f00a424f86a100c622d4094902d12ea1a8c3d687ab24de1fdcb748267204e0b049b444a78052127ca1b8feb0cf2369435080630fee099c28582c11dca04cc05b810f26ee01b49ab449f80c6407c33684b7093e38d438189131192402224fd01f096e1be46b9854f201236b4a2387eb0fe61bfc3fb92b71086409c90592f125d257ec3028feb24421654253849f2e26141ca3044b7a03e1a84125825b087e112c22384431c6a40247f59015005e36b401f84b7288e01943f58ee50fee142a6d6d01f0496096c75f88c9087e112c2218e351fd640540178039096e037ca2485f9075615141ed48c99d7e19b43508063119238d40148dad0fee379c4468ee5058204cc05b810d00da3d7c9e996629b5b00a43368da58fd64ad2464c8c90fd61bfc81395fb07263faa464c7f72826482c772454f8a9e221e381901e8a9f232477288871d7e504c3f583931fd611dc2149027051619ccb748fd90066093c791830b0a9e40c2443c8b5205a5bc47f58477110d347e8e09030910f1c0c80f86a32de24cac7f5402f8d4204dc09a8ebf1dca00bc28596d50ff23fac9378d09110e407a260c4c11e4633543f587f3202a4adc42192e90b2a157428d81e50b65130635080631a3e1fe4424826909824ba26cdcffb05163d7c7ec96d310953526937839299cf25d496f895e93c7278c3d78ebf2a523c8a4e4c5ef091e171a4e1c005086d230e2f287311186) (q (ReplayFast.packedGroup 6 0x37b61f883f32a86131a6d6c5f5271a4cdc4f64da58c12286c4f3878d2941366e1008d9b1b4a36b426984f91b7233c43048dc58f1a279a6dcc20107ea0fc41f98a0d143224042f786091b6b03a4a4288269b5b36b43c689e89b5b0fbc1fa872f0bd6149443b88d3238a00f42fb8da78f1a255a6d2c78d13d9366e67b863b19ee0fbc1f8912308b245126a4cd1f040224e46a494a1126e33c430489309aeb1b7434e4d499a3e24e467b878d125235246b9c3ef07ea1cbc2f592c71561352649b8d3b87de0fc47f88fe108b24cda68fcd1f0c0e08041fa83f107e634ec401887f0ad615a40c4874504020fcc1fa880f11ae171c3ee8803105e33c46a4839f07664b943b083d49a9333dc6a496b313d2355e92489569a930fbc1f88ff11fc24e4c22f815703e534ee2ef8cf707de0fc430686351fe211647f04d1f9a3e17bc4964d1f8402181c1fa83f107e6200c407887f11ae15a43a296b312520e7c6a1892c99ef08042cf85a50b5633dc49c89371a1b181c678c5eb19e133de2cf85a519ee21d468686071a3e34ec2f78a0c9a7708041fa83f32e05347e3038201160934361f783f5144633f639785eb0a4933de2d2859f10fe33dc2dc8ce70bd6288a67bc5a50b3e33dc3048607143533de43f820119ce288c678c3ef07ea0fcc3978855a9662152673c3f507e206342b5452b8a5616ec2974ce5864657c266bcad516d22e5c5c08c6186c25c7a4d8c9b1167d2c9e19c833b2ae12c161f983f51005283e1d2905093c753246bf88d70b8221b42f049ab86b60d741ab8b02919f0e7c46744a7896a4f84060438f871e129a4cdc60f0f5e4a4a4bac7310e7a3f5a4a2c205128a17724b1d50919f1251e010817d03060354b304913875608722fec5fd11a923be477891315a605a4593491382c205945c748ef96ce2c140b18c6091b70b1402d82628027004c4d548c9802623ba006c013001922d600995288f8b004c3e240a38026028a453c0132dd50b9e00982e6911b004cb87488780265bda440c0132db5213e00988da896b004c25a405d80260172426c01328b11f2e00993ac8f73004c6da47b180264e823d7c01326791e06009903a8ddb004c37647658026369a38dc0131aad1ad60098cfc8d1b004c97b466580264902320c013248518fe00992e28bb7004c67845d5802642c22cac01320f1162600986648043004c010455b80be4d922a7c5c92525127e019849e8a3b179430084dd13e1130e2fb955889831a7c00544bf8bea16ca124c4e30dd203d4124967089734a748d39194896f178c49044a78baa3ac215fc2bf042d11ae36e91f6871f5a642ea8ce4863f46540c58dc48613179448b42fd81d246da13dc5e524765322122d2dd0bb906561b0918282ab17948ee410d8a1a16642c8404b84b24ef201ec59f266900be14a803d051d002e005901f00963fac01784511c6a113480484431ff6119481686f91f8900be0178fc48177283c949402f805e3ebc005901f0df240b43578155204e1b1c05d82df0ddd02ee005901f202a02ec381900908c23fec34990350c6205540258feb021a38d40158d731dca343408e87ad0f564b3c91692b7098612fcb6e963d1bde17a428384ff2866030c09c4155801609ea017c0bb0016407c3819009005e3fec2309014805f00bc7cc810d1c6a002c80f86ff204e055409184a682ab002c80f8d75021a38d40258feb00561c0c804802f1f321be481680bb083e121c37f9027206a055481887651fb218c4b7288470a36148c2ae8f2303da16c20aac6870f021c6cada410d9f8a02ec005901f0e06402423d901481ef4d2c14a40bb8016407c0ca90152b7a40d2043c2ff02a9002e0058e35021a02ec7d7400b821a3ebc07b838f021a3ebc02a804b1fd600ac6b9800b1f32091404387f90ffa48b41c5884d011240540e581d303a23c8c7af814b268249947fd903125d24bc433a860525724dac24785e90a3a258a122c04b1fd600ac0868faf088a113c7fd901520124d04a0d846b1ebd021e0868faf00aa012c7f5802b048a20ec42292b70f62022404390150396074408a83091ebe4d047fd92e90aba4f5a122c00b1f3204347d7805500963fac01582fd1ff60c7c7af807524da402425b863f0ce2099c1229026896f012c7f592b90942128c81384a785663afa18fc2fd1ff604347d7805500963fac015831f281a1904131869b25720b0481693e3204e1284804941b08d73f1469d8ee485fb002c7cc810d1f5e01540258feb0056212c7af82fd109e1ec42358089202a3c8c0e5804702964994818867527fa4daa184cee5023a3f12042c06d010a524a17ec10d1f5e4d8418c8d190582212c7af92e925e2157417e902727c656646ac939085fb18140258feb005635cc33896b52572141c2f48880848b0b040868faf27c64dcc7e2400b80963fac25b810d1f5e01540258feb048a1ebc7918351005601ec8448089010e40547af81cb022a052c9a08ffb0612402417e89e30016508434c855d10924ba2184c47909f909160258feb005610fc222844f1ff6405480486a726823d7c8e09031284a1fcc1c5903524ba18c408a8500821b012c7f586a9050609f41408e351f323f147ec802b021a10fc222844f1ff64054804934128363d7c77281d128f21eb493794251a3d04361848f2300963fac13e8f990cf20a0c71a82811fb2) (ReplayFast.packedGroup 6 0x4144265923110a124369ed9467121941e69ea92be93e7118429289f2a0a718144fc48dfa3561f549c988df238941461f783f10d7a137c22a410d8c16043281dd4670b2540d621a84370c8e001420c50318832240a816c58f0d624ce280fc3ef07ea532439b92c6960b2c14a255015840a0f6c10e9009a58214d2678cfe1201a4db47f8452599e237121fec4ab07fa14926e2c3ef07e637127f5c6bd08a93f661e688869f33136426349c39386105a678c46109d233c267bc3ef07e635d2678c4d913f128661ce835f2752348a4d0c6e32a39209e1788dbe901f118441386dd073e27cc50483b304020fd41f883f30c12137c4078803106a219c1eb86f5098d209e10083f507e64c4c30489f914120fbc1f984e90d39171e176839f09b23faa230c60d104e13e423085c70e8633dc41384f90c1a1d0c1fd8fd91f3216ac413846129c20fd41f9839f19e235cc0ff85f314322684511893707620bb430283652aba0f4a7ccc82709f21d0c7cc4ffb85da3fae37491ae9fb3209c30684f90e86167c7ccd3b908c235cc1f783f312da283450c86dd2e113c8e7d79292904f209c269846107de0fcc79188f91b8b0e7c2f78dc49e4711841788f231f322584b1089b29f333e647e2d3db1f5e4d5a791cf2308c13ebe2fb83ab234222d41ed4f9988c2171c47389851e470e7c2f78f98907f1ccc41f487b86e62472413c87b104e16942d584611ae611841cf893706ca0bc41ec882f2356350c7914f9987de0fcc2788dc58dba541a6d3c2df069d209e43d8dc51b4e171c41389849b4f18346d34dc58c1e37146d3c7431b4d3716230887b1b8a3c8c92987dd11b22ac48fd89be9e4735cc5064dc58c1e1d0a6d3c4610b8e33c49dc8cf79ae6262a678cd7312d9255e1ad967290f7171c473860f08c21d0c6b9890088c3118443d895707de0fcc67884d31aea23e2678ccf108c221ec30789570e8633e448048f3960a21fc2b5487b90f6255c27c85f319e2183c47987432d6e06240ff83f507e228643c696b32e721d14511856f0c0a33da43dc72f12ae17b41f783f510f533c64ab81ff11e611842e388e709f218343c687432e72262c4c68cf10c0a261a4abc5c708c2255c47394e11285255e47988811b4e4f92479c46111e63714a7089569b8b118447984f90b8e260c307874319f227a243dd2c7296d1186230887b1b8a255c41389e49b8b171c230887b130617dc9dc803d0b4a16ac4f689e91252282c4d6487b8c1a171c1f783f507e21e34b59874510f64e343a1863b0bbe17dc4b6859f128625ccb5b81890ade21f439788730a4921eeb5987450f1a18342e387430c76167c791818926ae262c4c28dc52d9e21ea791c3f507e23c8c6e28a0d144615bc43f8f5f8faa4e5a791c3f507e221cc43d887d0fba15bc9cb8a109b8b17cc1f783f50e5e14926dac8750a4d33e62f983ef07ea52dc39792c699ef2c1443f482787de0fcc2788d7488db169431b446189a6171c1f783f3104e118450489870dba220434e896688c312cc371878d09a6171c1f883f308c226144408d1312c203840ff85f30996219c3ea8b050c0a284468394a1125a33e4506446189a60fbc1f984610be2032c256885f11aa0e94a95446189661b8c3c684d30b8e33dc4a1954d07de0fc42368461221133de1f783f107e6344c07085ef0dba132c98784aa904f0fbc1f989e50bde1b74255885f11aa485c4d645c79b8a13e426985c719ee36d450488f90c1203a48db89e52a9a209a6dacdc509f2134c2e38cf707de0fcc2f78db50c1223f436e84ab10c61f749cb8eedaa9a259a6e2c5c719ee18ea6d6c60704020fd41f997031b89366e1b2865e8b8f171c10083f507e6366c2f983a51b5a0ecc776881110061f4c41687e1272656940e782269ddb0ecc304860726b628641b283a5280a0f548fb8725105e1f549c9815723623b9636e8a109cb308041fa83f30c0e200c6e2c87f19cd36b63c683a50be608041fa83f313ce182440888cd1a8627926cdc60d19ee366c2dc86091b8a36b427c89671bdf17dc31a4dad91fa0ecc1cf82f107ae477441786dd2356485c4d94da586ca59ca6cdc78d0b8e33dc6f78da51b364c746d34d9b8c1a08041cf8d9b0e8636b26d2c20107ea0fcc26984f911f2369472c4def8f1a37bc2698e59076638d40748a091dc30bc475fc5ef1d631b748ee4e599b6a27926f7cdef0c1a33dc1cf83b31c6a03a41b28dbd2ce6580c0c4818b1432286c4eb875b268d38d61d9839f045246941b293589bf31b4490f4def99ee18ec100860d0f1a18d43a189e90bee366c1d28da69b7336e426c84e711f136e650484f111f936d610083ef07ea0fcc2f7881110b254026d6c3f507e628346d2c5ef0dba4c4a6cdc3f507e617ac6a4c811284d34ee05481f29a3f1d6c2c945c79a92347c67b8d9b1ae634ec5118da512da28642f983b3073e08041fa83f30c12171c3f488370fba089c6bd95a527260624480835102ae02a40fb4da58bee00f426984f91b7134ee68f8d491b4a182467b8d3b143536966cd8da50bea33dc98d4da5840213e46d285ef11f20bf45044da5873e0fd41f9880f11ae485c6a189b29b3708041fa83f107e6366c6d28dad09a613e46f789e713ca23cc2f78db49bdf342c413c8270be637b62f78960904f08041fa83f30b8e209c3ee87a51bda282447e939712cd)))) (q (q (ReplayFast.packedGroup 6 0x6ac25a422f9bd2256c3c0822e8a4f073c4b985270b7216fc2f288548a4f261c0b7817502ae0fbc1fa899d0a4e21cc43e80db07ca24c448ac915139524c60b7817502ae0fc49d98189126208c64ad8230933b262c4ad93da930f036c1d582169307217443b88f288b7116c20b49738c0e0804496885587ca289442a89ca92b703fc07d802092630fd44c58d7f12fd24b610083f307ea17949f7492587921d9411749158bd6407a42ac3ef07ea0fcc2f5873710a913463c09356839f073c1f2893d0bca13422e9c3610f5113461f2893d07e20fd426887452cd6489444b85ff0c32138c49844d18aba245449285d30312070c1e684d08ba70f9449e85ff07ea0fc4496856b0336174a48ac3e5127a17fc1e384d108c216bc48a492d87ea0fcc43f88030402174e9ab891489a30f9449e85ff07ea0fc41f9856b0a56220c10087a5122a18546ac91b30dc603842688930894f21841e285f9045e46cc0d885d3096a129c447486181fe55da2d7c3f507e608049f741cf925a06340e78461128514962f2837d873e0df20e7c92d031a21842ff85250aba256c4b983ef07ea0fcc2f2839f27de0df42d78d5b1ace073c2a28d2c92e706249ab898292db1794b9e921686fb0fd41f9824706fa4fba4b0c80f1315256e0c685ff07de0fcc230898b130a17e42f19223018617b449cc61d27b212b218dc31b065124b643083f107ea17fc2b59225112e5c82430c52507ca25e45128929131e0804303818d07ca218450a49298c2a0f34487c3ab110d223e320938290a30ea41df888688bf214422d845f08ba3a42428c8511cf211cc73d485188ea11dc89d45af87ca0fbc1f88d671abe16bc6ad480f877e153c9e645ed87ca263c26b89868a4b36b41f285ed0a4a263a2d7c45b0b5d17b62f5851b0aba0f941fa83f30b6217b46b385ff27dd17b61f283f107e64d5c9ed8a1f0312285407084d911ed14962ff85250bc115a61f28d7313dd14964ce889488c306249ab445582ca14921f2c455111e146c42884610bda15a44b983e5125115a64078455111e146c428846109665acc37187450ad2243c49683e587ca16ca496c45509661b8c40796b30e8a15a42f68966921f17b44878eec925317b448788512a9a25ca2f6c9291272223c2f683ef07ea36d44964939911e21440b489c4925b24b4494885108aa12cc371880f10ce286c1f883f30996182407093db131924b6494885108aa12cc37181ff101e223c1fa83f107e65c0c43384c7143524a64948607111e17b40ff892d08a924a640784551252115468980e1111e0fc440783f32d6e062447b85ed07de0fd4b5987450ade21fc43a852702d226e2494c4b32d661b8c3a28569130d243e3c68454901f1154269880f0bbe4e32407c85108c2203c4ff84d308aa5acc9c687450bee256c0ff905313a5203e2698455271a17dc4078455121e24a4302892dad661d144e9492989d22822487c8511422135450d480f83fe258426a880e88ab115444784610a360fc44878201130624344d687370e7a3732487c88f0bd6115442889ed1252260c9ab8189121e14aa494c88f10a2115468689ec921f18144f3488f88aa243c4f38455121e21444f6846113c20fd41f883f30c0a137c49689291272260c9ab93db03120384447492d921e1154496493990a2115448789ed0c0e11844f08ce71106214c82889e6921f27444b685f510a20fd41f883f30c1a12ccb59878d0dc61d1431c863709a6169c4d98201121e27a43048569098e25cc43385f31005243e1008939121e181c2f989d293d31e342fa860d0c7226cc4288a1b12ce17cc72c49b389661b8c4288461136627fc4c68d1301c2422450d49b389a65acc3a284b30dc626cc2b4c3f507e20fcc30284c72af615a24d9d6b30e8a261c23083f507e25adc0c4856f1106214c4fc84d31365274e1fa83f1160925b6b59874513a225b42f983c103fe274c4df885114460fd41f8873d0e6227a44c58607160927a6230860d07e22434a62914113b247e41ab90d693a727444b6878d08c221442d9863b09a633dc50649d190a211844e8878d07ca16ccaa649d18f1a55342fb938d10f318942fb93cd2906081480484b290c317bc295485190c221444e888610b3221e44c588610b32168449b885107e25acc3c6929f0b0615fc4ec818b1ea121e667c887893a35adc2c196b290f3118443c89d112b6137c4b3487990c2166423089d112da256c479887910a626ca4e8d4a310a126ce1f783f11fd5267643a88f387de0fd467e485190a2115423089e109be279a428c45513ce1154428898310c211844f083cd121a4d5c2c1935f0d7a41e2428c45510c21684494846113c2182c30483f107e6414442891a524624a7426389d10dc64b82430c8f308aa11844f086bd10c124b64f489e519ee355a479c78d202d21861f783f119e1203e0ff89668a570fd41f888f28a4b1ccc295445588aa149440782f129c223e2407c80f13e614941ec88310f4626cc39892ac901f14941b089b288ab14944b0880f11f20bc422a91e30c9a0f644c289d306ca531449644558a4a203c47c89f309ea1af41f783f11066214c22a480f93e61494407898527b652a40708a09133a0fc41f986bd09be1ba431188610995203e29289610be6203a858d3d50d8541e630683ef07e218c487f9079225d42261f883f309be) (q (ReplayFast.packedGroup 6 0x5c8c44a94bd189d24f62f289dd2e4524e690b8c08925b1cc43978254832b1cc40ca4879a95e520c2fb82050c1a12ccb59878d271a553496088792a92177248fc0ad2b3524561e497012526067c3b244ab8bee52041ed8041078a266c05b88bc87770eec1b3965a87e7182437480f525364964b89417587e629ac48a8aa702ea2904255891f14ad12ae49684aa926f0594b7949318b62405a48ac3e7095712ac5638601157d242e392890a89570fcc53584ab158e24547e28a56925b0fcc7e28a6a922b0fcc5358915154e05d4520891faa962a3248ac4ab07ce2b1a484c2a12bda336437180e12e2523f61b2969e91cf0d9412344ab91ce2afc1f98a6b0c2a179447e861710a22b0c8cf84e31126225442d91ab157213fc24786dd1ac612ac9b892ba920b52ec91585e092030bb41d8929891fb2a3452b85e5157e23e68cf88f3a40a2252124c2ed04910fd617683d887e70fcc56383f507ce2a9a473caa7073e239a1f9c5e52e460fcc44a48e7ad922ae2439c05901da1f363ea91ab0f9921761dc84e301ea55ca42ac8932e411f360dc83a50be64e4c1088d43028a00b4a0b43f5951a0e7c1b095a5105e46ac1fa9216833b06e439880592a9647ec6f088d7028a059c3ed819d14fa46f43e646238d7a137c311417587ea18548e18a9b27b605d49ab43f58bde2ae20bac17507ea5ae41cd8a8c87eb20bc1f9d1ab242e2a320bac35b02ea233c3988c7082eb01b40cf895b02060fcc8cf837d105e1f541ad839f235605d410781571562233c8fd872518ea31e42fa85a70aae193c93895f682eb2ac40ba8d43173105d625a8175116e55a466943f386b6227c41b864d2d720f641cc83f3096a595a1f9c2ed16bd073e35888548373073c0dc85e707ea0fcc0ff93ef039e180450481cf037213b467b4855a47a10f42b9c071278914ae4ad91b28a4f0e74ac74461873a066c303960287e30f1c3aa878a87cb0bdc1ab950a839f0f941f881cf14290fbe6ac850d0c2a4f141f7859087e306e42f983e50a4e28a41f8893d1cb2263c50f860508c214aa1f8c3e50a4e28a42b983f113b515ce1f28527145237244c78607037217cc0ff83f507e6204446681b90be60f9442e452b837217cc0ff852a87e31d3c2b9898f0c0e066c1f8457387ca4d5c50f81890c0a0fc60dc85f303fe0fd41f883f30ae5149e1f28855127a341c4c781b90be607fc293485da42e272a42ac3e510aa1cc44e548558372375c1f281b90be6348c4e5480f8f1e35aa0e7c3e513de073c6e2421f8756036c10f45eda3da101a2e9c39b2d7116be1d583da8ad31cc4467400d879a0032296d2c50a5908be10d9569070a0e0c06b80d1045d14961a988ce88b702dc0f991ff007200820e7c4d9143d06e622d81cf037112b617a836b1a510fbe2cb859b28cd06e61f281b914520fbc4f684ad131a18544288a2311e61cbc43b88d31dca4aea1f7cd7314460fbcb34890487df0f9451485d3138906e62b484ad0ad214942d7935727b606e405b837781ba1a320dcc3ef03720ddc9c1890087df18441e6938127b606e41bb89010a1a34e43204377a7b603840dc88f310e648c447e8db906ed06e650b9357037606e40d993db096a03ec4ad888f0bca0fbcb63836f0bda24dc4df836312e917b66b9901f13590fbe1f783f102ae012439e85ed0e5e447c2c091048bdb24dc4ec89bf06c6549a2d7c5e511ce0fbc1f989850bda1b74255885d10ee59a4479898a8a4b15a429285af09ee25fc2f292fb242d16be2f285af242e16fe46b886d133d16be1e686110bca0fbc1f985af135a0ea444384f7141a188436e96a88b5f23cc43a8895133d149630885690ba614941ad8365134e25fc8e1891e8a4b149430085af106a21b431084ef141116be1cf83cf0c225ae41ea83ad0b5e1d6c4eb45af87ca1e3c3c345698b7e0f942b489ef073e16bc4c783b313960d848ec45af8ad20f944f789cb2c961d146ef45698b7e0f9430883c10ad2263c100852787ea0fcc4e59217119a149c408456987520f9444389148a4f182450f445b9bda0f944bc845b1286180c2d744ad8c0624b222dc96708b60f94271897888b70f944bc8621112648c49ed80e106ee259a1bec39f2d710dde1f883f30c0213220e7c3e507ea0fc40e789790bfe0df4256894326ae06242b5845b10fe0ddc8d587730e622532256c1cf04020df41f289790bfe0fd41f98811119a485c4a6445b839e0df41f289790bfe14aa1becded039f073c29385bf08b6203c2b485ff06fa23e442a83ef07e612b21bec5ff0b7e0fbc1f9837d13ca13bc256c619112a216c1d5955709590df62ff83f507e25c841be8893112a21f48d5966b0ec25cc22b4c80f07ca15a49248a24901f116c2df83e507de0fccb6380c3101e242450a8931127212b2498c3e51a16260c512480f88b65b1c68585bf12c2203c47c849d10ab135c47e480f8b7e215440784e51411203e2ff83f507e6203c4988984901f4f342e483f107e6203c1df91b30312038447b8a0890ab17fc42a96c692c317fc06183ef07ea0fc41f98901141a13bc256885910fa20442b582010312258249cc4db143d116e0bb83e5122a05dc0ba85bf07de0fd41f883f30bfe4fbc6b38d5b08b6357a48ac915144924c610093ec90ab13bc1f783f3018624e2293c1cf2492149a2dfc3e50bca17bc50a41ab8342) (ReplayFast.packedGroup 6 0x26fe1ce839b16dd26e693e8796931b05940eb48b78d7219123ecd3231e210c2630080eb03ef1ba4b89412b86120f9c4c681f7025605d417889b917ba1f649248c5b194a276490b88b7195526e617888010fb31f645c3498d82ea26e40fb4309931a07dc095817506120bbc4b48c42861327144c6812b02ea26fc11283a7061126fe0ba81f70256263411285e509ee26fc301861f112622548d291ab1bc624e24e2c9e119a205d4095898d199a136c4e249e182ea04ac4c684f7138b342c4fc873d12b126fe1778bb48177067c0b780ba93730bbc1788c22929b0e84108480193e61f2a1e8c0df25f107de0fb83d10f1a3f1a112c3a7240107de1e8812b137e05d440081f7044a58844a683b317892536b10839f07ae20b48d28bc51af631c2112c9b9129a1b8c1cf822529a20ecc5f749b9969a27845cc494d844a57b44a642259dc249244f341f790022f744dc8b87195603a430489c5076e320462d91fb0e62577c46688d51bc232bc8d287c102ae169c1128dab031201ec1b581f6938b35ec3f091ab23f6316a4dccca518b60e8c2fb85ef0dba350c46a885f195626e46aa480194125314400820d138a0ebc6df89ee900320044d98b989003531440083af13662dea400c39f298a26cc5bd8d4306b62002504ccab13662e1c65282d7874a17cc36e82d71a8527fe2d396e693cf279c4ecc5eb0bde33224dfc9ff07a226fc4ec817493cb0d6c95e49d98c1a27944ec95f313dd27964f28ee113de2e624dfc9bf13ff04ac924873d1f8627e6398872f18e927164e28b7a92870ec44a149f3875659624f7d62118d527b6458830493d71cf47e149678c06259a4c2c71d0bb90c2627b85e5130a481c44a83090c3e180c5fa49858bca2d34b3f89848f671ecc42b49e98f3a215a4edc3c10ef50f460ba83d109fe3ee2458c6530cb23d021e8c4f725610c6e18d82230e8a1f948d288ff100e20b437183d086370ecc1ac818b04461f943f191a5100e207c416831a863f0ecc18f412b916216fc0958175165e276c57689e187663b824edc9db15fa26ccaf98ad893b717bc1d882eb1d6122c609589db02ea0bc41cf89e1076622c45f749e1873e0f5c416882f234a46ac6a189e0929b0ecc4a649e1998a35ec5f749db8b7e278409589b302ea0bc44f485f313b527a61cf8b991163350c1b29674837306e4458470f83721c3a3cbc1b90f2d09760dc825c8f3306e43cc40038372000a3c8c1b90f21215e0dc8856914706e4451464583721912450c1b911411e760dc879c8f2b06e43ca49e1825616fc0ba89e113d2183c4ec49e993ca0e7c17883d7105e46ac6a18c3517de49cc2dc89e7832a31aa4f2c3b307622ed24f0c5f302ea0bc44edd5f32c4a31aa4ecc9d9073e0bc41eb882f2356350c5cc83ab29763f6466449d987620ebc5af8c1713970eac255487981d61ba4455412b82562cbc2f781750dba21e456c80cb2c12235442f8d55166921e609585bf10f22c82095c9cb0255275e35e876a93a71b749c4438f871e5a624e8c60901d23b5a4e5c3e70b7d2716af98c8c91571b7427882ef235e1c1c1ba8371115504ae09589bf970e05d43eccca50be64e5c06586dd0fb2217c6aa8caa825716fc43c812a9373030c48949a78cf642c2095c5bf134e04ac0ba8bdd194a17bc65588b7242e316a45bc0e90c1223348d2923128ca5c4cb118c808f7b1cbc372d1550976456217cd449251e22da167cfed0c623f82095cca517ba05d461182ef0bde13c436e83ab0256030cb52815703720bbc2f783b901ce27ac62d83a306c61cc490b8d4529a2537c46686b90d761b941bf82f905ee469440282cf1146088c3fc933a8257039c09587bd0f7e469442d94b91bc526ceb80860f07923c8a4d6d0070a661cf24d3cfc50b7d267e2f98d228b7f16fc4c6c80f02e9250e1d78c1687a30f4416a45bf92860efc2df8b3b0c2a26345d2885126ae4e0466985b10e5e0eecb2d8c790e7a49fc0b28f3e933b1cf4809498daa9631e22dfc9430b7e26324c5c601166916fe30a8175133a05d41d385bf1316481c44a8308931b250c4c6899f15b218541df9381075236146e78007002e251cb63499f82ea57cc597498d8c2a05d44c6899d90a216c44c7c4f709fe3ffa4c6c1750b7e262c18488950faa145c9cb8c6a8b7f17942df8984931705d4af98cc492f3552c635497387465b224a1c175128625cc59d8cb317f631e41d98953105a46946bd8cd092e7250c0ba85e512e6180c4bc83b3073e23d24bfc3591b0d25e60ba894312e6180c27b8cab01d253d436e8ca492e72f744708aec92cf18045fa494d875e2f424a1c943167631e41d1894d077a0d8c398954b074e0a845d2820512e60e5c46982f5102e578c18a8cd302ae4c024a6c17517f62cec63c83a31886039c1dc954b174a33346a188cd234a088c1dd8da2928705d44bf89790c064edc4a18b2f09ee1b74a7a80e91669250e4c585e5040a25344b389429317180c1d385e509ee187c44a91ab240e261690b8b6e92f325e40ba4983a40e22524bfc17512f2180c4bf8c352d920e8c604497f926605d24bcc4f70bca188444a91ab242e2f124bacb7b1a46313a4b9c3a31a8633324b3c6030bca13dc30f88952356224c8d283a905420cbc07094f504521b741b887730e6231aa4b0c26d05ba038467a494d831613dc49049438bca))) (q (ReplayFast.packedGroup 6 0x29dc16482c5200a4bbc7d24a7794de296ca1a8a70912323a41ee8085060a185c0c484ff1b6a3b647dc84b7058a364c7d244b794ee296c25b8a708a8f202c474836d010a0c1430b8503295a34cc76c8e290b6e42947a9889128f6073478b85470a8a401c7ef867508a211148008fef05020a1c2bf8fa51f22002c672c69f19c9435e01596e4a14b3b642c08fef1122112c222900126ea3f7a405c8e9010a0c141e786170212095c85280a504fe00e401f8503295a3e9475a8fdf1f723e4476c82c510154296474836d010a4cfc12b8109060a185c852843f09fe36d47c88ed91ea638a4028947b25ae07347ef80491e2d4296474836d010a042418286170a0652b469986211db216dc449889502f646943ea947b21ae145c5438a6f15120fcc52e4085ab0a23a41df83a707c2474447483bf0c26081c1d39293270206cc042884f1b9e1a1c1cb94892cbd3bce7f792cf1c51021630988e9077e4a4c68391d107220e9c10380848e47165c2cd8722803b00747794d5b8f0e356c3c44de38c0253524c7d2a3214a0ada182c8e9060a48fa34bc6172b12062434b43e3874e0f8a182c8e9131e25a418248858c221de42cb42e793fa09d417347fb8bca5a9a386c2a1074e378a182c8e92ba60c12191c2df06950c1647483a7131e23ec04584f70c2e13fc160855d276e4a0c95292cb254e3d4c958800b11960b7c7d2805f06461a7c13587fb110a1d443868304a5631d4cb2f52a780da493a952d67b0a7d4a0e1d3808b0c2208d61de8235252606cc9415299884e3f7a941cd5305420e9c18294d3109d49de90b92bb24db1cbc5e14d1f835e347a934c67b2b45499e2e585c90b1d361e9b48d86a4cb1844970525d9dea420408e8e60931f23a41d3898f2a3d4966286925d24b202ba060c2a30181497601f803b0aa5361e6c386eea4b3019c03594daa4ab55545d3524394fa2b2a920c6111b1248f614a923ba7aa3642915d21716a11ace359858e9bd34d2c6f45211886201e2905c0ad288547be2418489008a1b0420e4087836a021a829c25920a537a66c886a70529364614a8de90519263e4c791ef0b36185c280898f23de166c474836d242213dc0878fb91b2214fc145827f050a00e480080af0dfe01ac80184292415488e2228fdea423263c8f7859b11d20f743098d532526373ca2992b31b1947be8f79210a4433b8c7e1811d1c65485690b8c68a42323a41ee83a72422514c087960b0c264e046e7929725b63632908c8e906da185c4c785b70a7e09fc142846908ea13dc905cfb91db23e947c88fef2daa3f7a8ecd33f01be47628ffc259052147be30b84fea3db1de42c9498f8c2e263a8f2c611113a48d4afe4de3a43e378c15c4721872e1c84b228590a3b357940df41c7838e38aa8e8cd5311d146f632393e6a36f3c6480985231fc1428e8db90a28d970ef415083a7243e1a1c36586e0a36f45848af86f922d1458637a86ff22c146ce1049266a35f524415d4687857a1a1c15b4aa78a1a2a9a8d3c60112e51c863908396a33b00844e280c08eef48543bb519583660c12772cee52041460e07a8d2c8487090c8cf510d821e3b6476bd10d1dae2f62886c0e901d62eaa86bca53148e4a6c52250899fda34747cd5079875e0ec45385053854a1622474c8e90c2e1e3c30b84ff1b6a402a358c6b10d4a1222828c8a72d4540b6286858d00ea4d1a80fc5c10bc140261d783b118253fae34693569fb31a9c2c94f418b6e3ffa79fc601091e135c2644f2da99248ac8cf4eeda5f652da758c50d1d613b962218ffc9daf039c60f4eb18b3a37b66f693da9cb3510c15d4ded8352184c81693329bd31a043614de380864bf26ebcfef2002110c2258fdf007e38a26e6c411090d371601f88d08e7f37146e684430e7d37367f984511c4d37167ee8fe3089638926dcc2092871295601f804903e528fe1ce8900915322a452a8a3f02c22a2a6dac4e309da2ad26d6c39b120136ae301860114cd365624484830cfe10726c3c2a50579022e150808a9ae74d2c8344d67876653da6afc78f202d356e3a98d39060a40fc4534d578c025c4a6a2c2bd0576011c94b4d398c8e192c3248305254934ce30b8503295a3ffa696c6032cdd34a634f867919c934363668cf7817a126a580d29f19ee26ae58089aa99e340fc24d49ab935633c267ed62b0f112c064d58b0099f306f40da802099ef4a7cb2a4cf58c2e2022580c36506c22c02678cb1106c63112673c7310e5e3162669cfa906a628ca668c5cb281533265348ab114c131d651e8a8913c62af25fac2a1056d14a6397852886ef44344b8949721fd035606a8376966b4a0c01d848693c705944f14b05a48a177256cd0cf1cce111486c4abf85422afa391d34b28ce4842289c5130e452b1e00b851529312b0e12b82ba957f0eac98a49c581aa271255cc1ad0b1e01ac0f94aa78756172c28a891307b603740c14a9b871a4e0494b4a8d85e23ee2535c5a323c9295e27685e30e5e1b7495d88d311aa235c43b885f10da18642e185c1096254fc69940a38b46028a520d297072d028e01080a32abd28a630084d704f528961488a23856e0aec33d948e943f0d54b994a1b80e2008250ad49d268d28460088005030528366ca93b094131ccc3b649ef86ca0d8458649e78e8a3cb23fec79d0ff927861b2823985d608e24e2c0dd0041) (q (ReplayFast.packedGroup 6 0x4f3450884b4859325cc602419d828e0524ae985e30aba0ee469680e1033a036c0558138833b180c30f8893234a0ee4113929b112a46ac0ce921716110b1631088952356178c91582572bed07561d29008828f37c40a381490752185c30882c503aa3ffc2db85f920290b160a483bb07820ea430886170f163bb410285b70aee17e498589b5043a591405c8cf083ab185c27d41479bc6143431088952356224c91881490c2e0f043088115028e081c776830509f6354c48692931b66038407d8fef1e823fac7d2868d0d421b8c6868023013a355c2ee8ef31c5214f491141478292378c2868621112e1f444499231112a185c27d916105921b8c4cc814706a23ee40ea807b012209fc14285211f4a221416281891aae076cafb8ad683ab050409f80b728ce044c0368884828f1de431088970fa222548d583c10c22178c2ae8de9110a1a5c0c4924100f642940ea8ae9028e2b220eac1db03aa0c341ae8bb8933305246f182c90ef214341b38de9110a06f40da83a70c7e361c32386510d5e1b849da82bc8593458430b84fb02920f0430892650f163ee48028feb0592266476c419d8c42224c8d2929b07725a9c4ea95b316f2067462551618c4222548d58f409bd337a4048949d0a42232a852d1c50ee640261d18b3e9fd73ee480282c71f493ea67dd8fa7058e40427a0c5e313f648aa6f1c61709f6378a776c4fb1ffd37c630b84fb20151a5e1dc86968d671acc2c64de38c2e3d026dac6011455364e94b919c88c30edc23049d38bde274a515c5e314552cce27b8b328e1f017c387482980c220a269bc70122c1349e27b8db493370f144cd433f867e58fa4bbc065025523ee33a89768d13045447d431d8d120c7267ac39d28092cce30194f491c70eccb01470f8d3e1c3a414c6a127a51b7e1ae96128daf00cca0045e18892349a101c3b107662eba0a4c14904060942168c3650766179447142038dae20a436f8beb040630c459583650c060bb416883d90eb620b441a8611234a21b48cc85e103120fbc66148e3873e091a414c6d70406052430b882918622cac1b283b11a6e0e7c3c7935f0dfa238a414c6d704060524414970a93d30e7c2f288e690531804414837107620ebc6088905060a30ca414c5e50c020e7c47346df89c6052236bc4ed0291149e1ac85268afb05849b344b981ea56ca101c14902d7138c2768ca0819b0fcc58e40c794fa582406680c70dae1b7c4f44149840605ac0a484b90766364a25cd73b15e105262f2820302d60524301861f113e0b0e41b8d9a8293080c0b5855d0766180c30f8893234a089c44f8837112a46acb3880f3040254141cf87730cbe5cec16188290e4e0522168c60305da092425c8c8a82d7080c0b582d1175e28fc57342d1840605ac168839f07eb5b243008bb082ab0bb436e815485a3080c308816b0aba0fd49708b330dc60c6451f85e30c3e22644578893246220141d88ae9091e53b426382ed12021af41ba857d05a10fd61fa8b338c0228fc57443f58bc628fc1fa46cf85461b3a1fac61f113e20dc1fa8ae0840705ac2f2820315ea2eac301861f1126469494e8cf51819080e67a85e502d6258c30f8893234a080c599929d17ae36ae4b98bba96672f2494d8c7e92c718043018bd884072c6c58e8ae30bc60ee48c1416b82d6080c4b185e515f230c4300861f112a227c8d588371f523044182968692c705ac1018a3f16561794300839f1201165e8fd8b0682d7080c0b5859716662d6c57d896318720c148048c1306b211aa599ca3f1665364e1cf83652d1d2cce1d88ad71dda2ccc1828b1506b611aa391c9fb1595165e2f186011456224c9188597113e20dc44a91ab0aba1c8c6c989fb1f522d4a6c9c14715951c8e51f85e30c0228ac44992310b2e227c41b8722947f0bb447e472387ea28fc56743f586b60fd2101c16b040632845c18621074a4822101c2030e462e046add54b18a91c8e2f287229a7b55545b24cff81b2034c7f545978c264b849f586e30b2d1c8e30086170f1e4a8451586e30e451f260b18c588e47224c9188df11bc5080e67f816b840e185c391414783fe123c30085e31dda28ac449889510221f548d58a7d2726485c8e280cd028e05ac39387c9040533fe58e8ad10c02151c58d48e98d1a4a4a391d3570366184c1e6958507561e3c6ad459781c2378a12fc25f183508d6309842f0b0e162c2ee8d590d9a1bba032c8e900ca08d4a5843238c224b843ad8322846b23a40328969046a574c47443ef8b364d1a182c1bb0eb60fba11ac23519fe23a403283050c2e36d427f850d077a0e9c30893b71aca022c2cb92cb254e4ac439193468b2f09c4308850d260a27f43bc826f2c7e4d1c2cb859b24c508d6309820700ca23a41d38235011534ce00093172a2533fe1828c758c2e1cf463a92d909c6256253bd55514dd2906aaa8a5c931f1a9c2c648919a1e45da405d2d92025151e1d296c8883b00fc20e44b7ac8a29021eec053039a34f2032c8e9247e23a41d3952500c902169388cff05710196032952111d1019604288e9074e0f7414284b700ca263a25bc3dd04fe23a41b68085060a185c27f8db51db23ee47d2947b058a296c538818b096d0f76042810f101623a41b683dd010a0c141d386170a8e22446d584ff1b6a3b647148fb91ea651ec0e68fff1e2e166c0c191b3054a) (ReplayFast.packedGroup 6 0x67606d83ab26ae59a44db819c8593178c26b8bdc846b29dc11a830d05921a5c5c385e30bfe187444a91ab1aa6578452e42c9861a378cae185e30bfe34f4164430d828e05d4ae189670d2e178c6828893112a46943ea8975253a2caa11aca77028e0c3449082350bc6185c510861510a216c439e880a846b178c2ff861d112e1f441d383c12cb62de406d8351042e055cae78234861b29dc1864a218bfe187444a91ab14810c360a389210bc617fc30e889523560c3416493db1e8203842f185ff0c3a22548d58893246227ecaf081f716d50b262f185ff05921872186c5e30bfe187444a91ab112646944c1830c9243185c0ba89211a2e17e439e85b113f2404a490c92114424f6c0708c75112a34143008c712a962e7263ac5e30faa46ac640859318e928865a68bc514420752490c6031241354e2ff85e31a7b5bf41b896c898eb27ec5af4b878c2a214463a465b970e196a009c63f00260bfc0454cab8f5e4d5a5c3c5e30bfe187444a91ab1a7929de0a38b87077629dc655896d150532ae30b966919ce16c44ce4a7782ea316cb348cab145232ba520ca41130629da5c3c1471aa62e1a6f1c5e30bfe187444a91ab12da27ec5244d538bc617fc30e88952356574c69ec9fb1a792e1eae9865b970e316c26b865a99032e746918c7086932afc3b2899685470af415d83910546095c3d7834897bb2f7475d8c8096f30efc06d8d172d8e1724b2d938124fe4a4a490c5e30a8e062c27689208a8f151c5bd4b2b969a348c5e244d789ae32aa4c1c3b92df9244641691a523ea2caa365c4f30c410fd628689b4828f051c365432f875e27a20a3c065028e1a5c19785e507ea2b540a3891115ce180c1d3970b1306187a1fac14707ea244403243f580ca051c34b83f5065e179434686030c3a22548d584e3172a47ec63343f5865e2de45f5860107e92de619781470c06179430f889523561794b5d921716d12c065288d23150d145e624851716ed2b5e5a38d23177d0fd61fa8bbe931b0d544c64a2b875e3b8208cc1190e0d104e20980a50d82121a197c32f00c928961ac9594941f31fc8d38c44854f3434153849a865f0cbc30983fb028d278e1cf96c8865f0cbc36547498dc64992197c06513c60cbc0a3869715922ba436e960911aa217c3a480c3276e0e9c1508687243e46bc37082790d8e59da4f1c065065e1b2c0a3970b0d2e178c301861f112a0e9c903897315990cbe197806493ab0eac06d91fd0dc20eac15080db0d0d2666150865c92170f0c10283ab0542036c32e91fd121656d436880fd02020bfc010817b24ed0a9e15382e2932b03f4080802092170f0c10283ab0542036c4ca47cf87560a8406d91fd0d0e1b8436395ec8e4725cc62b432f865e1b2e30b878f16010cbe0a3832f0d2f0ea410282a101b6022c32e86cb2d8e053412b8101128d15f61d496ab261612d229ec18b076e15f229ac40f0aad12e630196c8865f0cbc0a343758dba283a197d3b705420e9c1ba8893112a46948d592072aaa178c59f8603253a350c36e8b6306e200044a7832e86eb13b431042d58e62548a128cd530782184494981b312b656149c0889d074e33fc04e8257144908d61d485e30782295c06d96692cb65b1c5e78bc306a2055ca9341d787be0e5a0a4c09d0521051e0328147029230c42718621112a46acaaa8c02829317940a381491656467c44a91ab2aaa2c1a0a4c149028e12e40eb823509c6180430e88932462354c07083bf0c2e1ba426684cf091a1254128861d112e1e8c44a91ab1126201490a872f120a1dbc1ba837107320b541f086ff06a21db2128d5851b66354c1df8613252606cc4ad82070a1a26d4391820709f63bb47d285350a6614f411e86a11e2e401c7ef87270e5a23ec4218856846b467c44a91ab2aaa2efa0ebcbeb1aa60efc30992930366256cac28c8b06ba062411a87cf112a23040eb81db0c42055c03d84d304a21a5c66189e318cd1a5e208859b0916242c2ab44b9877212e4b918895046b46ac11a468d89c62faa1facd01168d0b166018d2316b108d6aaa8c66828f13b40a38064833b429c10b414782920b140ce823507520fd41df86132526354c07d868d01ae5b1c02395851b66051c04f8a2487eb295cb348bb2858b05240ce823507ea0efc30992931aa603ec162868c87eb2cf41d283f4846b051c0a48697046a0ea44cc83bf0c26354c07d92932c5e221cb2d868d013e035c6d9821d2d8e05042e5894b052211e4231858d0ef23ea24ccc149046a1a5c0ce81471332188444a91ab0bc61b7493b499987820814286859b0bf25aac8f289b501a24a347d445938c0228ac37488932462355a11ac697033a051c21f81150292157430b86110782164c1038d5301f636cc949868d0046027c39185fb046a26647d38e2b108e3fc24ccc5830af24a344654723813e045428d850d0b3610447ff90171f4e38ac7f08fa90ef2435c2c6846320191a5e0a483bb2b0a06742c9c621059322548d581d583aa350a0cec19d0bc6180c30f8893234a0b243018593253a25cc5fe459392e62bc2186c6030e464a744fd8b52859305240ce92650dc61d6c30885e30c06187c44a91ab112648c410081470592123c6ab84c701c2107c18681bd036a4fbc282858d1e8212d409c847b02790c3694f875b24ca164c4428f410b36172c28a83a9043a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1f6c36e85ef13660cbc8ee83af146a494c567432f873e0bc451a8cd32b1d0c265178a2b15c10b461cf8d4311b220dc1d9865f1dc20d8451940cd96462c6c2f786dd05a22b444fd95f3119a235451b923110be22bc0668ae3079a52a445e8af501c22c74374848f09b207dca818705099618141ff86b7083e110c5908b190b3e3aca066cb1b0bde0e944fd88d70fb6083c46a885f119a1b740ff80cd02ae48c48d28b1d0c12123c26c950310220ffc282851f163e17d42a985991642351c4848b1085a3538458d8a3707560c242558ae3065e2bd407388ab0dc649940958d4f0fc246ac168432f960657844669231132e57b407086e3163a1824b8943098c1a0c2457183cd1e4622f2184c309146d03360668af486132c4418491a528ca2c72184c8cd05a3578458142a3aa6a2c8a14ec4231a4509760bd80f104ba051c09582a30bfe20d44b6832f1891097612e829d0c2a1ea214ec14701e204ac151817b12da0c2212ec17b01e20a8c0a386170b7e1794a9788950faa2c042f2952f112e1e8c3e8889523561f54449887d103620142ff84a71a0231244d7818f06ba1d3c48c86df2c1229f40ed832b0ae205640af866f0e4e0314091811700fa1a843ce939f10ae0ed414e40f18546051c16880f126ae360412e42c58e9e230a12ed3db0c2a0f3415181470c3617e44938d0d09ae126a078c2d10c2a0a8c0bd81470bca045439185ff2a5e224c44a88972462206c43e87d523561f443d184a71a4631240c789190e9e0d7436f960903b6057c0ac832b0ada15c43b5866f0e4e112c1fd85c50d264b3c16284e30dd2133407886d304b90c2662487fb177d0b4618482a3028e070c0bd86170fae1ec40c682d1106a0cec30d42d18bfe0b4219dc5f90a3604542be93cd009e3d542a285b51e9e10fc04983f71c290c26151817b028e1794184952f112a1f5456b96a70a2d0c266468b9917de0c2463542e7840a022c17f834885471f3c173817b028e185c151812b106a1e3c950935f0eaa21ec16086ed1a4e13fc0e7866722ba44e42d885b50a36103c21f9117080a20ec3fb853d21ce346419d907490f717fc4b689e90762300a41ac96d18a90a8e17382a30592186a3e7c2e70c2a0a8c3d4c8510c37051c30b85b102f6179439e901313f254bc44a91ab0e5e485229ec36306ca3152173c5e5028e05ec151861b05ce54bc44f88370f522efc5eb892f0a7a1f3c5d747a9aa5e224c8d282a302f63b4c3d487cf19425734550461b85ce32945f78c6b0bca0ecc4a9883510da186a173c7d70bca54bc44991a50f62260c69280e105cd196e1b3865a85cf25b41738c028faf2fbc49e8c6a8f6325b45df47858f0a2da40b28b968f0b05840b18c68854705ec0a38723094e1e142f2814702f60a8c391952f112a1f54691889f106e185c62a892f058a265c633810309c62a1c27f8a8c8f0b17940a3817b05461c8ca9788950faa348c44991a50f091ea6769898318391e1662a8ed315ad0a8e3c285e5028e05ec391952f112a46ac3ea83c7094e29f4b0480c30da20e9c1b382a3057a57dc3aa875920a51e162f2814702f61c8ca97889523561f5456b96fd13060dc416287850422030c6fc87748f0b05ec253472392f22e6230dd19f198914f6483835f0f5229920c3c3b70e9e061a253c96d16d1108e0b087d6866731fc2108c7a8613180c29e42c990c2129c07d86b5111e19041c280d7096a1ebca7442379a3a0c4a0eac3b113d105ee164820503aa0f3c0a386170756108c3c792a126be1aac30d8d2709fe45742d8830902f60f3c30b878f25424d7c35583ab040a08dc37782a506ca0ccc87342378c2a0f34150808b0dd608dc17f87b08c3759a44984423884607542f185ff0c3a224c8d28ed3112a46ac16483cf028e185c3c784ed147e4954472890b13aa1baca43878488470b240ea83cf028e185c09596690b62357a164c14703aa0b242ff89e282ab0ec40aa42c982560f3c30b8423079a1e3c9af87450c360a8408193c505c2062412d8343059226fc512461b89da178c30d8601147e30ea30dc61f112a27a48d583b11271108e4b389e2846b18541e68dc683ab075411a861709de04544724309a90e1d74b15871f0115075611a811503aa185427781470c2e13fc21181d5061208d408a85e312ee13bc2ff861b112a1f548d193970bc613bc2ff861b112a46ac449881b0bfe5784b648b6306e221ea184c235022a075430a84ef028e185c27f8309084721442114309846a178c08a897709de17fc30d889523561c8c7a085e3022a25dc27785ff0c36224c91883088e47178c08a897709de17fc30d889523561c8c08a89770bfe178c277861b1ebe2252391d55516d5075611a811503aa216c2ff8dab0bc613bc2ff861b11264694ae6872290b7051c09541d583aa04544bb84ef028e185c27f8fff0b625aac06185e309de17fc30d88952356216caf096c90dba0dc46aa96fd1781202e1b8832c83ab04542f1897709de17fc30d8895235634f40ea44238b623ffa063c4250846031a34bc18f031a297a32dc3c112c2553a2a3c5ff2d91135ea438d58861b11e427d42c9992218042a3423594ee178c0a382350cb60eac16485ff0c3a225c3e8830d15222a0c0c796a7131a298455283cd0c2a221a186c5e30bfe187444a91ab033a283cb5395e117750b2632d81750592) (ReplayFast.packedGroup 6 0x2ec4bb8089074e03266e49357033e0f3430a938127b6081c11a9453072e12dc4f64089839626a45b28c570bce17fc27b861f113222bc17796150f82224c918886d01d61ba41a280f10e121c1c26687cf018a032493e8089137219a42e284950f5a228c393874705f61c52096c26105a502ee30a83cd040e27cc1d580bb23864e04a2e8a9b096e085c1cb8d5928b651ba012c90b018e24444bb825d159a2c242f385ff09ee187c44c88af05de58543e088932462246c07586e90f9e03c41a2812d0e12009493e8d21018a171424a86bb0f2e1eb445187270e8e0bec438440ba6c2102c322491192160194095825d0c2a2c0c4288b0709ee1274585490b84ba28ca480c72f16d9239e1df965a839f073c9ef8d58825b139407584cc81e31394075812d122d031e06388e701e237249ed935717fa36cc60280fb0f0224040b78b509203179c1ce919f113e20dcb8883512b1d03c647380c701e22bc2473c3cf0c2e186c12e88e7160d069e1ad81a691db59a458541a58c020e742f3890082df261c68b89f302de17340d248e78b8e2c22470c6170c35216ea2d8d0d26a516f604e81408a1317fc4c540c7818e17941cf861512ee54bc44f88372d722ff48e180c714de238457841a78e9e5d02063c85b073e17941d883cd0c2a2a2430088e7120a28cc54580c70b7a2922063c39f151218041d88855246217944738a3311da07fc4bb952f112a091c3ea91ab06b65cc45408727034e4f140708a87091e3cfc9f78509018d216e175885b113e20dc8df485b8bca216ca978a1702552426300890189c6240242dc5e52a5e216a474c5b5202d22fe2f98a188ed31cc43b488bf118221f48d5949e91cb47244119612835755a40bb81aa918724d41714873876646fc416882f234a08a4439822681df03bc02c87cc916f17ac21148ab870a4f4244bc009000a0722447c06d250203e2443ceef1d0521ee02484188e83516c6d88740813f001cb074093813e024c0104857ac7643f23e9c9b726450a762f88d230fa648c4302829d1ba65c4a403d29b01ea1f948d28807105a1ba4b60483585fe05c4a744819815216a40fd47fb814e471a38cc7190a251f5e1d7897e8f9f137cb7f469392de206434947b1a8b60fc23d4c0a703e51ca61b5834a846319bc30d41a581b6256c11881a51b2515161d589f301b6085c2a2816f132906ae0d581f08e4707dc92b95e08d270e84adc466fadf6040c0cf81a50c7e15121a9c3532bdd16fe05385be8c371e3c2cb45bf84e20dac136959b2bda3644360805c811f023c01045978c2a0f346e1452982d214a22bec6090adb03d40fb4555903620e22a2c0a7027114f61b092bc8a531ccc203451783124cba230c35b08c10906283883e847f08fc120882489af1b74af085ef2c0d12c61d183a5159912aea5484b32d661e34355945b139a1d72253c5ef12f5124628385288847141c6a4440f8c0a2ac491491e6880b34346ac44038c0a559a1fbc4e90d7a1c121f9c61311d10d262fa8554865f0e948f042a3854610d2184c00b23ae404a168d263267259e2151d50f05450a9e5688b1f02d22c0a151c6ad26960b92128cb1506b62c72066c2a316620a9c5218b0f2bc2235442f88d30f46205c1d184f104a203341d385ef0dba24ec1e0873107c20eec1a88b1729f20bdc0ab8313279a5b1c2fc80c3167212bc2588403072612443b687290f3e22da153c251019a0e9c06d821702ae0a8cb348b39166217bc1e0965b06a21cbc1dd8b1729f22c3a128c2a316621b740668adb2be6290c00089fb11a6205c4669231239a030c1d282d115fe0a9c57793db04a22cdc0708b3b0c0a07da153c3a50dba473406189fb11a6205c00082a705a30f041d383e106a20a8404582b705ea27dc58742a795fe0fcc59b42a387ce033606682a716620a8c46688d9246220dc4978aff05a22cdc4078a430612570c5774309925e2bfc304890885a32c5c2e98b0e854f033416882a706110c8e0a281b886130c2457394a915f224bc41791ab29c2165c56a4309a9c22b542f991db160d0a9e06682d106120c8c1e382a729c217bc1cf86dd1a86235c46c87db106e24bc5658add2486083c57d80c302ae22f424784d901f61a744cd83ff04ae027402642a7a9c20f1c306839f29522b2457486dd1a860004466923115be577c575826d132e24242fa80fd054e18142ee850d15d90c8e19183b30bde1b748ee82ed23b62bc2191c3b3073e350c46688d9234a20dc1ea8351132e038411182290312181c19189ee86130334168839f1a86236441b892f06120cbcb5c8af2865f52a457093192b1d0c2646c88371356197a168c39f05a228ec178832f06122be449783b1105a20bc8d291ab29762cb41fb8ae7073e46aca5d8b2d078e18341a443f781ce353c1118b2f067706243ad810c86130b4451d82f106122b9c4d9833a86130bc41cf83b306110cbe1688a3b065e2b9c1e6839f05e22c4c1d783d7105e46ac30694bb165a0d26487833b95aa5884583432f873e0bc458983af061324441eb42d1873e350c46b88d90fb620dc49782d106120cbc56e8a3124a6272c565432f85a20e7c6a188d70fb6233491885ef065e28bc4d98a2d147a083c4548909060a1814095432f873e0bc4b1194d086130e7c6a188d9106e24bc184832f146228ac579432f873e350c46c883711ae)) (q (ReplayFast.packedGroup 6 0x4e4070868d0c3a2f642c98bd68d1b2eac5d987df0c01186e2ff855d02aa0e8402c80a90bce4f6c9ab8dc901f603fc07081890f02066c06c814109a6186444a887512de186c026861d1946164c654461d87622482026c6650099186e0aa85ff0bce186444a887512de1f5406c8059211e055c0268c2110723052026c0a90b52104440c8dcd050e013228ec51d17b216465eb871523f514761d895a889e72ed44b58bb289db13b4346427b835207ca0cbc361130503b63c080f880b3065c076896900b1090e3bc859080b3090c13d805918a509ee12181550bce09ec47c8c9884f705541d98361014e260a121c66f02aa179c5f1919f112a46ac8fd8bbc81db090c0aa8197022a537413d80c709e6277c07644f39166031a26ec2ed10e509eeb9d827a841f083c417427b89ba3262121d4dd032e090c4b38bbc8487065c30b861b17aa090c5d6419784f625a42798155022a147430e80591352065c622405982aa179c08a80588c3b16fc13d451d8d9613ce13d896904f619bc0aa851d0b7e13cc310889f106e2eec3268bb88a3b09ec33781550bce16fc28e873117b214945e6427ba9ba055408a88e10c3a09ec36580c7135203b2365c1550bce180c49e461d8d9622548d5861d23f62eea30ec89f106e23cc49780c684f7179c13d46018c9a58741768ba884f7180c30e889f106e0e74ad2932506c20bb4063409b8c7e026c0a04243876221c4a7b422980f653fa0aad4dd045205bc06d8d170a8a0eac10b92490bbe055c0aa86010c06090c4b9827a8c032eec5eb896312e5055611480db1a2e177c924854502aa180430b886509da59c4070890490cb0ecc48482ed04922194661490998663cb461846018c06031c124820393c6319a0aac2291a2e177c2a2816f0c02080c0aa9249075626fa300c0c702aa2efa114c229121217943008b8292132d94114c2292e761794114839b1302185c30d8b3d12122d224c0c5e50cde2d24300c9dd233d08a63008229018e09245b542298c060ecc2f28981045203841508b6b233e227c41b865f19b20d6c5b1460192ce0e7c5a386012d9109ee301861719461cdc7c7827b194a325c2d189cb8f1e1cf48c249bf94ae2eca101cbaf04060bb40ca49058272571409e48398e9e241441c427b89e609ea297c5eb0a5d06460a3819093730d8c50447cf8c0a1f3a173c3ab05cd12462f58490935b17aca86419d82de06721a9c39b06a524661cd891880f3040403c4323828e0c8a487c60f121d14f61cd853c93275c2c066451784ba145a4c8c0c7181509760e5825c931b35944d64961879625824c5c1152219260e1ce972e92ff2cd40c1497984122b1a4bac1e12645259e3378024929f143c39d493b92762ef21a2c34503f524f6479861c89c7138c5e0493b968a577c5f249398d061cea472c73306ae239249ac1af238d17b62f68918924317fc4c8491b8bfe25ca48cc3af2c7114be39b94c9258a14ba41ac8f30c3d06860d088348fbf0dac40c44dd89ba306c94d87df2aa9137630184dd1cd108ae17b83570455245e5df8db51781242e8e488231215090e063824318ad069606381a517810d3e1e3834e8a970614104854a922317942ff89f11491215627b885492170d5c3a789d6919f55fc07f80fb0cca06a42ce8d3b119d2416a658820919f14346f648a392da04aa438d72d105d20feace87d5112a407c41f47978e661e5a436c36b2ac921ae6678c3f034a32ba432c737282121562718a888f2f0d5cb0942c586ae0b12349c2f70d2508d646688d7234a1f6c11a420f8faa083a11ac227041f46941008229047e083a108c6ff204101661d983a50c06080430e956f2ada225402c87d513ea08d410842d38c06187444a8201074a24144fa82d28c0318045a4471591ae21b46da47098e5e2e12272c4e501d234b2359c1e526ad1a660058f530ace3fba334d2cb2cb9191634b92ae8bc71a643fc45bb8dba153203cc09104de01e228bc5e70bc62b52277c449227512e618186ec896f1afc3608588893b26dc9ab419b80ea073a0c3cd4703364694449952f0b76061a24ac89f106e24ba047c09b011d0d1645a81f88647097459742fba46a1aca169c3a50c0656ccab6861d10d6083a130c13d299a0502123c8cd11ae46943ed82270a2e4e4a0dcc5c7169103b62f383b90c0655b4ad9861d00b203b43e688948323097459040f1874a2f5c4b196c8818f300c0638b51074a009425c8ba6818f17940128ba7018e064407883a727e22ff41db80db014e253c09c4191818e00945d38603132603c40e58bff076617941cf8855120a46946039199045201640c88c092a5e351c0c98247112a2ff41a887d50372029c0d58b5083230164603839f1326072c4b58bfd2d720d6c0c8882f119e1f5439281b91bca2d42063ca6f12ee031c5ff826116a257cc601426181e2342c6038c0309de1272063ca6f004a2e9c1d980c6832f0edc30185e50c3a55b4ad98895032e1f543e680b114f9083e02c8323041d08d605887cc82f7066c0c340c79a6a3012012c025018e05ec1128bfe82f70094078caf102f6300a012c0c7004a03c4112935703124f6c0708dc9142e05bc62d8c4518ae2d942ff874f0dd2138c2f3945081e34f6c07081470bca09745848509160e5c2c37488651aad02263299560804b031c0128089044a2a0a044c025018e) (q (ReplayFast.packedGroup 6 0xbd228bc0bb100229a2284c0bb0442142417a8a99239220748d595e1156d14261d983612ce512560c3820301761254124880117b512562848495154914264728495152113b62f791da85eb1cc41b085f7040a0eac04583db05ea055c7c7963729be204c2f791a5198647d45f644d78c0e080445b4495a34209240618ca309ae32a2101c1870c1a02ec1e185f70aba08141d582a10bb6468492483db250a004428c8215258257b20c3c0bb2aa200940c3880f151d061e05d95510e6200943c78d6b15761b7456084ff09b245ca097c78f030d02ee05d94a3025e02ec24a855d17fe29bc1018ba707663b8460144958176528c05d855d040602ec097849509da0e7c2fb83ab24920f6c0ab81a109ef2f0c2488ab089db02ec09784e598aa17bc2fb83ab24920f6c6738c5902ae47a443b86dd11a61dba24ac12f15060e7c05d812f0bee0eac92483db150e4b6454581570bde1dcc248d2c5092102ee0978991017604bc4ed802518ba00941cf8a8f03422f1a162c5a70aae4834148412f817604ba114d4c91589080e9ab819f079a4f6c2fb860f040a373c6c29569017a177438e88b10a3107561769120825f492409741778f464ab2097c12f092a0b142fb820317662fcc43c8bec825f12540ea83b30c0e0b142fb83a309ca05dc2d3956926360bc406184d307ae20b441991a50f82089c114812e89cb125416285f703aa181c1d191db040649cc2f78c32892b49240ea82c50bee0e8c24a85ab2636134c10184e394f62af47fd8ab6892b1cc41b08203155e1af43b687a314f620c429e42c5804a07546db8025079e1e3c6b58a7f05da06542f78aba84bb009407480e7187907560ea94a304ba07549248249184109760ea94a3249209740ea8249194621e4654425d83aa528c0ea824924922a92124c5f704073e3c0ab85ae83ab07546b589db0f1d07560128aa914da342c56288e5143a2a720d0c60724e5061e0128d6b1551051e0128cac81fb01cc4fe40c78b623c62032d1ab2a690136a9a8a94804b051c4bb85ff030e179401280650c2e013406382031a4e467c44a8899113e46ac4578837073e5b24b988a8705e20f6467586e32661031e4f18bbe809b00941d985ff030e17941cf96c911ea2a1a012c025030e01940268bbb0c2a0fec0c38065009a2eec0128a83030e019412e8c55160657cc4008b64809b051c0c380650bca180c5418c5709ca0dc4b648c54804b061c06381a1058a013401281d505da03f427188fc83ab061c06381a1058a092430181d4849301341248b08858b061c0d089772e2e125406341a1830e031c01280651776217462b4187828e0b12032c14700ca06840c383a7040e022c30a83c126ae4e0427693b6830f097416288550342061c27b89db15be2c240748b330dba2c1a27bc1a1058a2154032812b0bfe179430f8893112a46941d39207167e351c32d8b62830f019409583a714ba28cc0c386211502225450e9207122113b6112833089630d9ca9e9524834309740d042c580ca228a0d0c14700ca068416284f70bca04ac2ff89f100490b16a6e81a1004a019409583a7058a549451a41a1a9ba051c03284b10342031a258c14700ca04ac2ff94dd0bca12c449984f713e22b7a258c147145e217451e434b8d520d2a1bac06703810c8e68685dc85a70a9c3e481a582c205945c24197a77e10dc0c8c071027105aeabd84ce82ab25f428c4147809a09740a381550c0605ac1918973161905ae12e804d032201340aa860304ba25b4b64839902d612c20c8c96d160d05ae52b88ec82ab01340aa825d028e06920aad5c30322055430a885102d50556026825d02aa03f20c8c04d028e09740d295c30322185c30a9357079a4e040cb4191809a051c12e8191034b2b9c576891b15bd0646026814704ba06940c88b03159a2c1c586839d0a8d0646026825d0322040c1e4804d028e097415082e104b64f142848189124625cc4cb8b12834b097402680fd009a09740d281919636246c0c841a5809a145c0a3825d0a12264c12e8dad12e62be20d0c96d15f905ae026816b04ba03f457581a115cd05aeae1804d028e4f6c9ab80ff11ce261c5bc814b067a05ac6ac41a194522ba20cbc987029633ac0b5c4b5130e0eac6c391bd1a890556026825d1326051c284851713e103f60128ade80b354d45d7404d809a25a402c81a502aa180c0b584ed06ea315202cc0fd02aa016405481a50766260c1ad8197073a180cb648c4881fb16fc02640f187860a8405481a101e203f20d2c04d12d2013433781a517760694026866f02aa16fc5dc864d252a245a0d2c04d0cde06945ec859102a909d62698140834b013433781550bce0d8441f85bf034a15a45e741a58c2e1e3c02c85a9202d04eeaad86eb119103f609d82e104ea18fa078c10101fa02a42d486650342265420895810aae122c0d7958712823342026c04d018e03c41dc81550bce072c16940f1a9ba01344b38155034a03c2279c6dd17ad06964b381a502a90136a6e804d00b20554054819709db180c2f3816b1069065e1d98196809b53740aa84ed009a13cc28e815489e720fc2f38bab176213cc92f86008b2706bc3fd404d80b205549ed9357142e03ec07f878103360364026883f10d513b62ff81550742016405485e70c3613b430c8895113e1f5443a883712de253484780c302ae) (ReplayFast.packedGroup 6 0x3d43918ca6816717cc1cf95a71dfa33d48fb882d105e1cac39a86d30dba201411f87d5272605740b38307104a02cc06787b50f221e4c45080f305da1b9c09640ef81de089a11acc3129522faa0cac07127bd026e012823506c2026c0ca8ba523f608c446c8bfb106e569a0cac235013608dca5494c51286183c3e283610e620a8c2f991fb032a234c17688170ad2305c1a984070b4e17d4b7383cd113a029c12581570c9e0b12151cb5f05da0a8a11bc3610e6212bc8fd88d311aa23643d188af106e14f4ad38bb50796183426382370d7a1d9c5f787450dba1e2c37183f6898f0d8446c88372b4e14f45da88d3102e14a42df8bd0895f1cc41b0839b169a18341d982a305da2d7c2df8b9d16f612bc27c8b990bca2e42257c0a713fe05045d080c3173227644d686dd09b25c7428f84ae854706542f78b9881e31954005409b846a026c11880250e620d84b2182a30be647ec46688d311b248c443b87a3106e25bc956853d2b4e2edc5fb860501e2134c5f886dd091e4c4c26e84c9098e03844d044dd8ac2157c3b440f1804a0d848fd88d9106e569c5fb853d176e2fa45fc88d3102e1cc41cd80f117a62fc4a9d86dd091e136468e869c854700945a780250c0e367c5cd8b9f242e151c4668b61103647242df8b7c813708d439883610c1a026c8fd88cd11a6236440d88770f4620dc4b7853d255a08dca6294a926ae0624a888c15181e13e44ff423786c247ec46c88372b4e235442f85f30c1a08dc5f284f901522fcc0a08bed018616ea11bc36123f6236441b95a711a6205c398839b13fe134c27c8be117c61b7424795a90d3a0de411b409b846a1cc41b082a32952026c27c85e707621372151c2a30e7a17fc2f684f90b1d17fe4d88b4b11b2069c41b8b410a7a16fc59e45ed8c1a0d841d985ff0bda15b22ffc3b30e620d842d580a90c6a177c90b819511a61e8c0a0876d0d6e1bfc381848b1b0645aa2f6c73106c21af43b688c123565324af08b968adb59cc5c742a38e620d841cd82a309f2163c2b68b4502ef05dc469458f8e620d841cd83b309ba179c2f686bd12161db446091ab0b7e163a2f6c4ed1715179e5ab8b590bcb1af4a4d953489bb0bb429e8d1110661b744578b950c462e2a26bd3570e9e58d2151c5a72e6d08d601282a316de31e411a8bc52952302463885c718d508d62f9839f03960ecc26b8c7118d6182411a44d79b2e59cc176835b181216fc62742a3804a0a8c5b884d704622f1a26bc025138e0454303846109ba31442df89908547135c15187c5298a52a404d84f9086e179439e85970c62179c39781a72282312c2108c468bcf31bc60385c718d1179627c85dba952183ca6287c5079a4d5c9ed8db3033e03ec4ad81350cca095c162c291058a100e9ea932c81371f149ab93db033e026c4ad42a38806134c27c82a30e7a176c5e18bc1177e2ef436e848f1349176e2ed872f206618c480942a38b4e17d41514235846a27ea151c51b0be607fc2ed8bc1177e2ef430286dd091e171c34e86bd08424c4c5d383ff0a0a0a8c2a8920d2275176e2f9839f039604541d9860708c208d44fd89af189216fc26e8c028b2346944b044038c1a27fc39e85f303fe0e7c2c88bc3297623345e08403091e2efa2c8c3b30c0e11842c8872f1b2e401c80987030df61c042d5901d205657048124591822a31344dd84dd0b7e301a26bc60d09ae2cfca548b5116d6171c5b444d7873e16445b684d716d6123c5b445918c0e08042d385f513fe13e45b58b6916ce17bc36e85c7091e10849898b510a0a0a8c000939b2279083e1d985f3073a569c471820f1059163ea758b768adb53ac5a34569987e35c460b45478a7a372c2b6452d8e6249b228ec1af24ca1d6c81d4517879649943ad8da68a13224439288891a1e45e2193c80f064d13de3be875b1b51139644384e522a6113c88c44e588a65a52271c0250e7a215a262ce4f210204947604495a4ba04840948dfe864f0094547836115510bf60128c9f06c23192121c611048508a62f794f88407276c04b41d5804a2a3c6bf8ac4835b009462e8c8307460bdc3bb40c9804a08a45474097812e0a8427280bb0256182c2fb85a10bb655641d580bb025606b4008820507960bf439040a3985630044d68c0e812f0eac272821b0e7a17dc1ed8157017604ac30585a10c6e176c0d68011001e27ccaac80c903aa0bf427e810f14d610c404b80a324221d143bc858f04b60a04282848707fe138c19387310e5e080a193c10f064e080c2f5852d15610c9e19382f11de242fc262909c864f0e6c19382f10bda2f32193c495064e304a271c73d19ce3b5c771420384062f0a17ec75b14d613f20eac4e5017604ac2fb83ab07b6055c2ed8011001e556426989f3043613f453580a30eb60d4427b907905fa0e6c27189ad03aa29c227bca83154a26b454844e5901e00945478731017604ac4048a9d15522aec2f78524894f0094861449585d6273a0c3c025132230dc60c85ef0ad102ee0c394a301750bf68d080c3150e1b74253420387663b8463440bb830e17dc1d583db02ae492405d89b30406139427b86070766125417e8ee118cd129e5448a87094e54d224aca8914ba2a1c545839f091e135a17ac60f122908ae074822a849318942ee42038406528c0c34203a492061c10184950176142412485171366)))) (q (q (ReplayFast.packedGroup 6 0x2ce230fc025196118760128c408c3700946604619804a2e9230bc0251999180e0128cb28c0300945f445ff804a2d3a2f6c02517e1179e0128bd28bcb00945e3458f804a2f7a2b5c02514d915a60128b228ab300946534547804a327a29ec02518d914ce0128a8e8a5300945874517804a31da289c02518f113ae0128c5c89c3009459d44dd804a2b6a263c025165112fe0128b88897b00945c944b9804a2e6a23dc02516e1109e0128a58878700945cf438f804a324a1c2c02515810d4e0128a42869f009461b431b804a2d82181c02518850bae0128c3c85cf009461242bf804a2cda158c02518e50abe0128cbc850b00945014273804a32ea131c025156509660128c648493009461741dd86b2062c1d982eb01ce0c6a057d5832381021ea618d8b241e44bc318913a80bb16942ab402f800a004415f8912804712143188486802709b4af68013004610fc01780af0492017415d829127321a0c23d847100bf404c7c98fe1084e3c6202ec0230492247c05789972bda00bc136801300be0c8c1d383852a260ac412c805d010e22ac3aa86ec810f343419e826503ba021c4ca84ff0c16098c31787190dd9077603681c1259613e43c781dc84cb04143d74263810e265427f859f202d0926af6826d00260922057d5ed04da004c0578249a4d233b415d828700b902be4cb95ed00260c8c136802300be00bc05783ab074e247c0be92cb026a13e41a9878f0562077681086571f8d02be0818105133613fa017d5ed002609b4011805f132e00bc0828caa805f008c21f80132bda09b41608319005e02bc145828505764e6434281dd04923ad47c88fa5288e1a548dd8264849310fc3818eaf1f6a5bc47c441dd9f2a400475c96f11fc502be017836b04da57b40098323074e265c1a98259028202ba0dac489053a1212057c3850dd61bb4965871b115601b40e08809266e06d202fc257014a0d4a017c26d002657b4017926900b900be13695ed051e096402e4023802657b426e80132bda0c8c1248023132e519c1d583a72a263434136802f056209cc148828f06d602bc4ca805f05ce1444157877f0f761e3a02fd6ed055e0a3c1b587790efe1e3c45596e712ea23bc25c402f802657b413682bb04b212fc00982bb24e257b412480230542265c01781412bda004c15d8259098d00be1e1802f00d202ba017d4670e7e0e3c6c68aaa804709244cb95ed00260c8c1d58399070a095c15d802504da4e6433d82910142033401783510076027403d86850cce1a0c36391bd0046519c160831909c20d3c28b877909d60c0c28981dd097a410495a87eb0fee418c1318d1900be3dd225ecd1d274a20ec3fb8529097a40e2294c529206e4cec7b245299e6e452421390448a271ce40ee92b50fd61fcc3fb88430a261104226840d09463b22289c51322063dd499d905a8a27111c9b0906089d73e4495a87eb0fee13ac29493610a264172294cf79225e4cec8324513a6c2110c83544eb89d6347428d85b311de3ce2275cf7720ba20a487f44e1852200ec990800b097213846eb8f912532401a270c4e128be3f0a270c7031fe63ae47f195f91f2912e678b8f1b0e063c3a124c0132bda265c13684fd026a092412b835386a60aea124c9972bda13f42df813509f6004c19183ab074e544c686826d132a1384148829504b249c412488ab12ea054c27584b927ba1cf225cc4b92bd913ae17386250c5614cc2ac4249aca64c7c2758181029e17d4124855089d74fcc37644e1abda137635184dba4d21b0a257d2d9095d1356082899a898f09b4142805c897f0dac02e44af91523d22181c303149e12bc528430386062e2c2708b94860713ac26d8b8c85cf060404385b2855f40847e3870320150a762d29444836b1cf4289401380260f0c1d582a1040a4a1406d95ed132e1bb417392f904b2012c33d82728027265c05b95ed1a1a09b400983a7055e131c148828d2d8a0dac14e81010266036431f84bf0d8204041c486eb0dda1c6c4558303036a1cf426a84730a6e1dfc80b44d58a3610fcac085330efe422225fc3850d8619fc25f8cf90a2d12fea33838905461e3c3bc877f115617540a985dd0bea18b44ae88ef1e310a8e474860d0c7612fc31c429d804a265caf68013074e0ad4157826d098e0a44146829d06d603341a886b701860a8c53e95f70fba20bc46c83d913f60bc4aa58a8685471b8c1cc84d501861cc415180e10dba294417887c309ce2e5226aca492bd22da2151c39929361dc214ec6b70dc60a745c08a4d16ca17bc36e84f10bfa485a14ec12f25fa0104022836b098e0e24686826d053a0c6430686eb0dda1c6c15185f529f90a8e1698ce70e7a0a8c7958f451c263c9c7a386710d3e57c214ec02525fa0104022836b019a0d4426386e304da1b04a3383d109fa13543bc88ab037604ac26e81611c120a7226ecc5715060b5c62a44d5825e059cb299356853b314c64c829d192d131e05b81312ba912be27584d514a5004eaf6899704da0a842578101002512be05b80df2bce4bf4aea884f04ae0d4e9cc867b05210c8e1508d2b23f90b162b587450a0a0c8c6ac42a38302339c39e8f30846f1cf488f4167879651a20aec6050a0e10842b5412d8056111432187ad245a211c30290d72c7a17a4283848f28c25c4a079c09b046200946128bdf004a32cc3038c5d195a) (q (ReplayFast.packedGroup 6 0x1b8c1fe416b8146024c1b2860f0bea4d5c0cd93db079a52a4103816b0f124d7c6b786390c6e516c355875d2b2604d419e853115b105aea5480a302d653845af954b181105ae05180930d7a0d940ae860f26ae066c1e6803b02d65b9ca70821909be1084868912f27aa4afc8e086c3050e43fc89a867b1f221cc441c86dd04a90866a548b5b2952552c6024177a7aa136a0b5c6bd0c1e4f6c1e68631026a2574201900c82bb183cb9240938076028ca548c3f06ca30e4619848f09b218149ed80fb01c24d5c0cd85ef2a6a1b740b5825f119a234c46a8c150dc648c43d1885f0362356426495030e8a20fc1ff876b18561adc27c80930909028e01d80872952561406693db26ae05740518c15186605aea9a88d9106e149c7d78b5c81474f6c07d82070c1e028a0aed3db01f6081c30794a900763084051c5f5266e14342cc84f9136a24349cd928d093616349a18649241d00ee0ae8235010e05ac01d94a9185a146c61a840115fa4d5c0c485b3048a2d7c39782f9046d00ee11a815d02d6021ca54958500762bcc57b835b15621cbc0bb403bab0a08d40ae816b26ae062428d80872952091401d8b5716a61af41ac90988077183ca5483cd2b0a36cc9ed80fb07e64d5c0d9890d270217dc25a89ab06de08640ab80490076028c91d8662848b0e74b5e416b810e52a427c816b007a167c2fb80cd26b6146c5ad8b5909b21b743de416ba6ae021ca548afd03360d94ba08ab10e5e1d14469935f015621dc3d1876d0d6e008c1ff84551811057604394a902ba2bec5058c0482bb08d49ab818902ba1b8c0b5415d846a05749ab93db010e52a40708605019a0914b898a0b180509160c486050a36219c43487d5235648949d891e70e8a3564a2d8d0d048a54d45ac42458c1e081c2fb824527710ff612f8c2682bb4d5c0c493db01c218140ae816b0dc6097eb89806510cd05ae6ac8745081d057604380cd09f2134c9ab818927b603842ae851b2952183c1038c2702d6057447b887f110612343ea87a527621f3c5ac86e30bee25144c28d58846b52a411a8c1f2b0a308c302825f0bbe17dc60e8b55091e07fc1d2842284bf08d430783c5252606c4ac2851b2952308c60f87b10a3222f407d82070bba307424d8d0d0d924a8412f86311055097ea54872f0bd6146c60e86dd09b21dbc37288d311aa13e443b885f04bd08d6a548c0d17fe021ca548a1f15e9021ea54860f142e08d42cb878d010e13e43a1864f184217dc04d4087a952021c11a85970f1a285c6158c1b045e026a11ad4a90b2e1e3428d83fd010e285ca62860f106a13e411a8846906b306c0d38c0e846b08d441a882b8dba17ac283882b119a531a415c60509b2123c6ea881087fb021c9ab819f27b603ec0478a170f8a5314a54860f187630b427c87430b564c1cac08c35187e308c1ff84d91055021e50b83fd02d6021a11acc1f034e304a0b5d4a9044208d42108c34810f0ff49ab818927b6038450b94a90c1e088404394a7254208d461a8c330dc6137c302816b02b9021e1fe8a170f1a021ca548c35298a52a4423cc11183a069c619408787fa10fc50b935703365314a54860f044227fc2d384d3046a304461a86bd0e9e021cb8243fd87fa13a49ab94a9142e066ca62860f0dba165c3c68835107220fc11788470842026c60f48478136308a41fcc3f084230e241cd1310c6244f241ac3cd237a4da46ac919b1b161b821fed4a9142e13a436e8401298a165c3c6882b1846307c3978507091e0ff2415c6dd0bd254d446a885f2a06304c0d38c3a90270ecc6dd446d82c603321a2c5f508d904c609883448ecb34bc66d81cd1a8118f66c596b2846708cc2a7c20306a508ce39c853306aa00e42b5818b07460bdc1db87310466055c18a94f9250e204a119c533143e4c0432a40d78b72538a06ad49b0edd00e601c83a9077e035c309929301aa085c42895851a0e239c119894b157e288c6c4829080730ea41df80d70c264a4c06a821703664e046838039128d03f63738a1f132100e601d80392d8d035e1df80d1025602ec06b80fd26ae3604a2640fd81ae0efc1d493b70542153c06e863d124a27143b280fc8a9f08742a785c92701035e9ab80d727b506de7e98e2f03a63c7206bc1b7109a034409580bb110220a2068c3bf11020ea45bc82c910c2034406b8217043a17248e193ff252617540d880470b62073c27d8a2312fd035e1df83a901a2085c10e85c923864ffc94985d500760502068c0d701a232aa2a7c217043a49fc2a748298b621e044ce463d877e0ea4102863d077e0ea42e491b3279920664e9882b2bc10c4617b8161062103d615885e501ea2642400c0cd06ca0d8c27547fb8d1a54ec12c47df8dba24aa3e4c78f0eee138a3e1cd3721461bec38191888f831b741a747bb873e47c23dac2e72536051a23bc477007e106a3d7c99105ce1c84483872a87fb17a41fe4025804a36da3c9c0251745033601280cc8f2300946d14781804a58ea3bfc0252c851dde012942a8ee700946cc4771804a363a3aac02519291cfe0128aee8e73009454e4735804a29fa395c025176d1c860128afe8e3300945544715804a331a375c02515751b9e0128c188d9700945be469d804a314234ac025191d1a360128c888cb700946414657804a32fa32ac0251589190e0128cca8c4700945fc4621804a) (ReplayFast.packedGroup 6 0x179401c847a84cb072c10681610fb1041e1e586ed1185040e08181071b9212c46b5935f084e0d4c299874506c65512083c80f020e040cac281cf070a109c6e4935704ca4d5c0c483530be61c641ce81ff02560c6416083271bbe5b0c3a28343067a19547cf8fcb1f9e5c1ca9b84250d4210842da872d04d610442048fc889b71bec3db44c9ad0a132426d8e788a2f0a5c9c5828c82633d440e68f14815316ac2ae80a9026204fa1f4c3672a4a54f41f444afa16a1bcc85b43f7aa962ef21c7c5b11f090c46aa5873e85570aac81842d38d364e9a0d2c2d3034a2d92155c903009246c2154c6f31f8109d617782f1184108d639e8181095d08c617887a683ef431c86884451cc106ce0dd9194835b1cc412c40fd8e4203f430e419d82c6145a0bbc4eb097e196c1f2861e81f704bc006c0a3040e0f340bb80fb26ae06741d580db001a06cc8d78d3919d503ee05180fb0462033207dd5c301f606b20bbc1ad2b86372406681f701f621849ab89870756036c0d88d4481f7367c11a81770f821b7417680fa801b00344c34235873e367c18d84b908f60bb41d886dd06be47c20d6c1ad03ef028c67591bd2b864da20d6c0a3035a036c25f80c30ab217bc0518379028d06b605195c305ce07dc2b481ad0dd2051a0fbc16f142e03ca0d6c0a309d60e8c15d824b0ab217bc36e81f70cb60d540d687370c3e59a425f8311102e234c4fd41f781461564af088cd2462028c9ed9585028e038411a860282ef17cc1cf8775125623640b08837125e2642096c161125503eeb12853c8147570c05195d31b65028e2cb93db01f6038401c80a3078611ec25c8d9f0dd2485c39186dd09b2235430288af0c321c143dc86b704ae0522051c207077e4f6c9ab859701463564b2383a503fe03841d39525072e0a640bb89fb119a04b41c794ab056104b6374812c82ef17cc1d281ff0bb623342e8412d83fe045436e89fb09b2123c46685c71aea48c435b84cb08860344055829105563a84096907a8147570c6d893990b2e4f6c070803902ee07dc1e1847b0c32028c25c41f7874a07fc30a83bf2b860e9c1038db1273205dc9019357270248e4198903f0dde4f5401c93db1a1a549449385fb0a360e5c14c85df24fe03349f2877928b61cec371859701c2174446688d311aa48c440b885f115e176c36e83f7204e0344055829103ee0aa413a41f78dba0e942e3875f03ee3d140b082b083ef07dca8186051a3a144ca9d87548bb71a54a55853c8ba327ec90b853c8b8f17f4b044597ab862644ae995c3077e0e9c1f083510dce00e418d82f72a5a058490087208abb02a427c81408a4f2d1c7698b988a2b4c4428a90f90dfa43da28ad3110a2a1bdc87a45158de64c42277cae5100e2c9226dc4471d21132622984ee868f1c6c1a3432986522f82234c469277d12ce2e585d08957005c24d4377a66e00f420d42f985f20ddc4b88988881f3d6471781cd1e39100e7ad81cd1e3d0ff686690df09463b1a14ec29d24e10ed61d9835886ff3c6471581cd1ea90de636e897b13f50d661cf8eaa8653309c4038cb485f30ddc17c844f088239ea17cce6f0892440a16ccd15277623fa162c5cd2785097e6689558846f18341c682a1054a33f4a3442198a1a14540c1419f8f1a4a7a06bc731073e197c47180d7105d0036023800c82ef4f6c07d83cd07e633fc561408f811e18541e695c31b9236cc076c6b323f248f2047c0ed26ae067c9ed80fb011e1344ae18dc91b6605dc0fd8047051905de1b6823081db05dc3e29357033e18fc9ed80fb295203b450b860f0b2e086431785bc84334d5c0cf93db079a081c10c885b1ab10866103919b0e3a52620bbc60f0bb627fa068c0d10126086401d8c9927b603ec070860f079a4e049ab94a9192e136424794e102d6233491895b10c0a3274ac281b307e636cc0bb863f0b7905de12b83cd026605dc0a4421981a2538411b825f04322e3212fc2370432034401d85c7171508de068825f29c208dc5ba425f873e034401d823729c22794122c82f235654d45c54237846e034401d82ed1f720ec417685f3125e477441786fd0de657dc7de94751f8108de068803b05da3f1c3188fba846b1814b89421981a2531401d80cd0be60ec417688bf23ba1b7462f40d181a2570c12440d181a208642a382af0b8e09ca068c31904b21cc41d180d1097a47ec46688d3100a1f4440b87a32b0a0abc30d86e90c0a37249ed9357098e03840c4836302c21da418b81d92a5a1db43a5866d06fe0de4af882d881a309643989585059203442d689ca84334d5c0c48039097a0efc34683b5074e0f841a882590be60bdc90b952d2a1623340b086571036131c46783290e9e186a0b5cc9713f62dfa049c2190d7a05ac01c96b729521e3425996b3012652842cb87410b060604b0f94cf11de3d2210ccd1301f600e4b5b94a90956341c3dc809d0f1a12ccb598d6f29421d04355843d0b0619240c0961f082a1b0c72988ef299e3d0a0b5c3671175028e3028722810f5a0472c403b8076021c9f2409389664d3cb5940878f1a00ee051803b2952183c9ed93570312021c0498c21183e308c2fa815d1836137c210860501c2081c60e848f099221a491282c50ae1021e04380cc812752a40b5809302ba028c6168c290c0a0d949ab8189043235643a287691801086630293db01c2))) (q (ReplayFast.packedGroup 6 0x563c0d5802d05d625ac57242fb83260e74ad282afa39e08bc1e7809b0b42558c28e899683c7064c12281ff03c60bec1d982ae85f746aca9a8c5e855f475405940ef8c120ecc0778d4c848b08bca5482451366064c542822f240a20bc2e981ab298a552c51c4245848a064c3d095f318bd0a7ea6791c4848b26cc117423fa66e32da11cc6d10de247aa117c3cf047208fc11782490cde15143008193076656a412c422f855e0ec41e7823f073e096417e95a92ce658140c98657045e180211fc4c7073e0344300823f048a24fc94f4245898e06ac1cf80d10c021f5c30482ae847f36f430d4239901e098a113d18522f61d7c8c3419d86fe03320b4c19d09ba14a40b48620833b1e4c0ce847a8333045411c81990c0e04aa0eecebf17c1075e3c694a48343181c0c683630ed1064e25e819307ce2dfa0c9c1a103260ebc1d981ab2b0a2d120ccd29f03ba06aa0c9c1930332293a0d0cb910326293c17881a115a60d9412283d8834312f40c98a4f06062d14a6281ab075e06667708b8a8327064c0d584bd0332531401684bd032606ac0cc85a10b25066625e819303561834569836503321d6c9329585168a0ecc2b6859912aa40b4290419995a62e44b4880d11689064e5c5953511b220dc2e98b66805b075c1e7809701360f3c0d581d7012e0bec09583030006004c90c40038be6181c1d98201073e204c75f83d706b24774a08882d105e1b4c8d2823f0faa089c53e8199032602c401680030f9a1e743cc81a101d20a7c24c838110061c4c183879a8607181c1cf8a4f235203a45c64097a9c2025a17dc1d717ce0beca7080ba85f7075c1e78b45177a026c3d08a6283af075c57282db05d6298c17883d906be2ef2175d4e107ee2d1216dc82f03c746aca9a8be083af075c0f182db1b3620b441791a523563b4ca9a8cb885b7538456941e3873e04ac30381e307660e7c7698907234a20b41eb82f11509078e51c91a901d22c920ebc0cd07665a741cf83652a66318a0d5c1e318f6075c0d58bca83af03440eb41e387ce1a320ebc1d718f61a340f194a316e9078e1d28a932aea32120ebca93190a1a3477095f30766472c5ba89b3179506ae64284ed188d056e20c96cb082d017e13f815b00be184419c81ab0782362498381d7040e0fec9ed8233275e0b6c6b58d5907be59320ebc33907823624039924f037e08240f193af05b6075c3c441e3827e14fc11941ab82b605ae19c836e82b7017c3088281067201cc12d818906a2078c0b5836d02b6162c94593af027e080c0d59337045109e65488aa5149a35c454142298e7a0c220d5c13f0a7e07620adc4c90912285c308815b2ab24cdc25985f7127616343a281ab18f6326c5bf83e518a506ae1cf83b307aa238c416860910360cac643416b8c22096c928923505f60db4a4a84c90966056e2a3825912461a3202fd237050209fc244815b00e60ce493f818904f206ac306816b0386225c4ff873d082e017a0b5c25b01a24ee4095930702d631ec5ba8a9305e25884623416b86a21d3c195881d235605ac40f883106f906ae19c825b03120d4430d868d0e9e0cac41087e7035636cc30d83390d1a06241a8825b0e9e0cac41087e7035603441318d6b0c2a207c41883cb04524f042a34229840e01cc1b683df27fe0cc492d41ab9a8e18020c3c3cb2a61056e140827f0991038e07e80e302b61ebc1818809030d056e0ad818781fa0b9c1b0818682b7561407e82e701c61c84aa5831b0e620c0c505861d03560b240ad41ab8dce1dc417b86df10462472071c0fd05ce0d84398822901c64b9446988d90f4620dc18a81ab142e372411783030dce1e5c30e41ab845203f417383610e62038c97288d9106e0c54466881b014e1cac175830323921b9c1b581ab0f1e138a175c72b045203f417383610e62038c97288d9106e0c544669231014e0eac06d82eb042e04e40a0834f0c12055c07084d3091e53e426687490dcd0c56173831b0136569c50b872a845303f40adc80f0e6903f60ad83150b2e1b9c39881cb01fa552c18d85f9279a0d3c0ab8228862b0e840add4dd0e4103961e0965a81c717bc1a7403383160bdc1db8363119a234c8d2881b102e088c47883252bde0c5407280e30e9a099c019815b0ff90e861dd954b06350c462f283110bfd08ce11981d88627050409f80d32c190766189923f062607642b584270e320c9c1d08175073a3f6ca99846106a60dac39c43a186264a7c39c84270e320e740ec856b07660c9cad49673070a18243eb820e86271e3c0ec856b084e0c4c39c83a10e6a14cc2e8856b2a9647ec1a988cd06d216421d0c1d90ad6109c29991fb084a2332189c427062607fc1d285330e6247ec46688d311ae52ac40b87db053254ec53e824b01860e9c15b4313884e0e9439a83a70a660bdc1ab873123f6234c46b88170fb60c4c53e824b01862fd20ecc1d907420c9c97543a183b20e84213836f142e1c6439c85330c9a20b440d84d702e90e86213836b06a6552c29941d9884e08941a98533074205841b185f323f61cc446994f90fa2205c3d193570e720c5c0c4824b0eda076435b807b06ce0a5a212d1a5084902a627c80a886f317cc1bc45db874a23741e945d18c120e122e3c5c709d60e7423d45c787360e8425f45b185060b922cbc6e706ae2642212d29b0709102605f839684d7) (q (ReplayFast.packedGroup 6 0x132e816926284ff09fc14081d884d708bc13544c98e7a38ca263c4c717b60f9c31144c7898e29a417884c915d60d941ec882f235654d45f644c9898e29a42008b4b099258845e144c9898e0bc453444c78c460f9c5ed94e116962f0c8fd954b11b22bac41b80a70136129449a85d3179d124624894ba898b1ed42c744bd85b60bf438544af85fa454a252c5a101350b5e5308b4317ae0b5c5ec4495892a403224ccfe108923ffa24acff1084e3f82245c5cb19a252746b044899dc22e52242c80b1af511de8a09159084a447a230c5f529e5115e17e917688ab182c2598a1304bd10fe21f93a4885710fc2154453887e4bb2016c45700591146228802c889f137c016444d89ea00b2225c44f00591126226802c80ff01fc0164447889600b2222c4490059110e223802c888311140164427888600b2212c4410059108e229802c847f498411f40d786c2035a12fc5a104bd0d1e1e38346854f00e4407402f875600ba0d2c1a5054d10862f785ba810f5124043409b879e026a201c4d52e010b4e06c85bc80b7016c1694401822a080a1fdc67f08ed024e049800c807700ec006432f8be60cba1fbd3bf2b1a0baa1f4c3ed26450f9626785c309950f86b0b803287af179439f969d0bfd0e86275865b0c3e35c425f40e381c626421cbc09f002e05fa1c2cd6b006503c60788f5487030a841d383bd072d0dde67885dc8103020401643598f86428c1ac84ae86bf4c0c1bb4359a1461bdc37e90ba83ef12547d94127898a07dc093411faa2a047c9f48eac86a70274048802080cf019c99388c503810cc60fd81c701990ca60a78153063f07cc0ce4315a8d6126c05e8138860f100c71843038c7e265409e42fd8d7a00b217dc0bd02790be61b281da83bb07740164017802e004408942eb89ca122c01642db89d200b2157c4a523a509ce1398fbf20061c0c80c4273850a09ca14fcfbf1f821bcc7dc42858dfa1bfc7dc42739f7a098e380900084b300b47728fec8493394401642458d0a4b0a11fd237273a0b82119c421005908beaf9853c834b072c0d242118c1e47e497f41f78252048c762411f823e046c6fa41dd83ee55ac72e84492189076624484c9005907561fe8ec309423b120d6c48505f200b20d5ce530059064e200802c819315c42e0856e806714cc01981d90e32080c1a980c918c21952064c0c912520762064c0330e3214cc2b591db0bde1baa037c0bd143500ce0ec803300de195411985330192234c40b88770f46153c2f583a30e660c641b181651bb6115449b89b9062e1c4435c86bb006e1d449fc88b880df14cc32a81d90176141c1a9816503a900ce37581d9070a14cc2fc83a92bc217bc46a885f1a7e16ea016c02d00de06b4037802d035632740ee850d0a8e16642fa860d0066064c4ff8c9909a6325c24786dd1aea4e1c49541dd80de00b464d80330326577c62941ab805a01bc0d581ad963200cc0c9954b18a506ae016806f193218140d5848f0a8e00cc0c985f3074a07fc36e89fb09b235d4211892b119a0ffc64d8157102217d42d39246835701bc0168c9680df0f9c037410da9ba033204bc0cb2b7d01bea6e84c70066064caa58258806701bc12c802d0a8e09cc36e9539119a234c40b81ad074600cc131809707d21fec1258998812f00b42a383a904920f041f08351005a151c01c860107761dec0d584c705ee062c165403380de09cc08a84f10a0600cc12482ef1f7100ce03782730dba54e40168547007218041d183a9050a0b0400981ab006653ec263406f80de1e3404b406f805a325c0378c1b021a21e464c410d805a0432037c02d00de0436a708a9e80df00b464b89b317aa080416085ef021a17dc1028115040613c427e8c9901d21824247860d1db201bc91385dd0a0a272440887e9119a59b46bd406f875617dc008800500de01c48d083db20063e947f78429056634647ef85e31f210666286939a821b025c3c6802d0dba325a04bd4e1012d03461088fc6812f17dc30684fd0c7100b604b80d1005a0434a9a88d9106e24bc5d68d671801043604b80d1005a0ca2077c82d105e46940774097847e0ec40169219012e0e7c1eb882f2356064c8fd8ebf18bd025e1178097021a13f49dc410d840608fc1d8802d243206640ee802d24320d941ec882d234a08fc94d8ed302562ab41b283d9105e46ac41691a5076208bc4f080e70b720c7c11181ab03121d6c08694cf25c90666277823e812f08bc101823f076200b490c80971f8a077204bc02d243203341b283d9105a469411f83b1045e3b4c0958599033218c475f809683330d9411f83b1005a486411781991b2e2aba11fc02d14ea08fc57b8203032609145d691e3105a46948fa8c28848b00b453a822f047e2bdc1018193243253148e58dbf184d08fe016921919c620bc8d59535184d078e3188fc6812f08bc65c9673047d00b604b8245005a064c0f182f107660e7c77083d7105a46948fa8cb483c704541018ae505e20b6c671402d812e091401695f317c100b61178097022a09140f1812b23c620b48d28d470059078e8f1882f23560a7c8f1822f11be20ba04bc245045e078c04b94e114c5025e11781e3079e0ecca70809714720abc4a98a84855f08bca70882f235654d455541e3832609140f1882f0be60abc53191db15090abe0c9839d045e091417d82af1276) (ReplayFast.packedGroup 6 0x3c93145979ba2108c6ee45939c4a112471645918b26164422584491cc9164e8638e6108a243722c8ce5d0846432a2b9c441229915c62258fe28adf110422591328aa706ac468855282f705ec89a8e8b0882444a2b6d15f08963a622b5c44908a23a1a2b4d3bb29861e2a2a9c2fd22e9153e6d892a88a9711047fe45479d4a453c22091288a5341f47819191229e4f247c344f59d26446c2289174881310242ee44e19d26446c1fec44122790abe7c893f5006e39aa0bdc17b220a1114738417b889605ea032c065105d07561fe82af03a91246662849119851376324849a897f0bf481041eb83d638a225cd155226210ec7bf4499a24645742258e9688f73fb480584251ff90f5ea248d5102810f0e84690a10896395a1ded0170c5e126480643b589ea0ed47f184251fe50ed622484431fb909fe2208e66843f000c4078033101216fc079412f93f62334918857d028d000e001821e81df0bf43b540039002000c16581152b860c443c782bf04da3ec411e80ef0ad2552c27540ef81de569a001c8010596000c006812f001a00cc13f83d9105e1f549c980cd06370584117400385962024001858f004a0f5a001c5f306320c6c07182ed00060ed427081610a250c6e2b482e709d6268c30142cb859612fc18d85ff08f6367c8ed431b801a0b2c10f41db8102076a165c3bd00660034ae986cb29ba13741ae85ff07820b2c18d82a108f60bdc39885472b5e289a165d5d329ba137429485ff0d960d7423d82f707460b2c2a543bd88f612e41e194dd2ba61b2c17b84dd06aa0a842ff83bd2b5e152e4668d9f242d0f0e10384b9077a11ec08a95d30e620e9c04583c309ce18549498151289e256225cc31b078621e425c45478dba12e216ecdc909ba0b741b1847a85bb151c05180330c2a0d9c2a5810305b9152e1e1831b0f620bbc37490831b62421423d454781460e12299c0db144514a6365818b0bfd0afe15f83c32a960ac2292c65928de40fa0e7c73d02d206043c08f208337066c2b981ce8a3b0cf4184450785fa42ba281d093213e110472d44f59fde3f7c213900089df3a3c220913889db003401944e9896235aa272c3bd05420e9cb3b94c119dd132672b8441211912b68468427212d122e1c1937e88b71e044f5416f82de1562132d45304c90f4629b967c8793002c7e7876320190cce8d8969706910906a6e880e81f703ec2d594dd04820bc4275424181f616ac2d481150b4602eca6e812b05e212fc120861e81f7537407d43278bca351c34e40bb817604aa180ce73084a39fa147d115226e1104746422585020a1c66f41eba00211447ef4123895a048a0bdce7d084a3a2a090c4ad1c6d03ee20080fb00de045427e812082ef1e0426441239c4a38b42138e26824304546c683d10a7d03ee08a80fb02460c9c09041238b3a0794091875b10da09fa091c40105e205da090c1ef03d63c440f28f4d028a03ec08a81cb025604842d6851b069a3f2c11981231fa20a243528f8b0dae47047eb4123884e3f249a28fd70e620ac2090c00b0ace4efc07d811503de0c9c7e540fb81f6048431881150b4204ac2d381ef03ca01bcb6c8ffd1dce0bc41198ed719522f646e0850702f60cca090c0fb0b4e1cf42718ee30242401a07dc5a7012a01bc08a812325f203ea091c06f012a169c2d09611022a18ac3188625079651a4913921b2596261207dc73d09c64b4480340ed8b424872037c0fb298a183c1128115079a4d5c6d98dcf01da01bc0ef812281db0f3430785ab01d901be08a822501f60f343078dcf00de5944091ce2b02463ada037c225022a03ec037820727b6183c1e68d85017a17d42ee850f1b9e53146d981fb232e0a3c1449665113501be11280fb0c1e04541e68dcf298a36cc180919700de0a3e14789a7057501be11280fb022a10040378301232e07ec9ab819b0512482c24a43018c1e0f3408a840100de4d5c0cd8dcf2ca236341808287288a121c27e4301879a183cb2894c51b660a4415d867b27c63564a4386e080df183c10385a12af206a4abf94532c160e0c1c6830100de06140f9845b25b501be2fa850d29b601bc2ee4301aafe06a42d0860f2c820c040fc8021015a02f42458eb10a950bd61778b5484ff0bc417782e681fb03f44c84225844a03ee17894dd01f508961e49579054208fc17a82252e020414b56827f0b56104c23b873d09c6404a23bc5ab0bea19942088553129e155a13fc3c92af20a8411f82f504ae028430794c5022a11dc6c5920f0a2e0a448fc84fd04fd11de1e49579054208fc17a8257044a028430792932e02531408a8d59275e5c4414891f903c248349e5855709fa11dc271c2f119cd12b62568fe308823fca256c44708a23f72203d2d52c510d3e3238438862f0ecc5df954b168d086e9df950f027d05be0b7821a843f203c019421b8d2a0d6c1d7839f0a7a1cc41ea95a90a4a20bc25c85df102a0eaca6c840682df35e4019834f02de12e4ad4853c82df35e4019816f0bda0d3c1d580db0a7a0d84398821f019a345c10d82170bbe190c0ab8f8f29be12b430b421f8e620d8406d839f12a6476c41785df102a46ac10f953902ae0c5a0b7c16f2cd2561406686430a7a282c30b434f87660ec42f695c3069d0c5eaff831689bf1ae43a5876a89af3f5471881d11eb5135674d9163088a4522267c1630921))))) (q (q (q (ReplayFast.packedGroup 6 0x142a12ac0292b965ba20b6c28b0cfe389206fc67f1fd900d606f867f006a3f7206fc67f051600d406f816d0d82012cade8e6c81bf037c01a867f0cf63f9206fc6c102da19fc34084c9009600d406f830f0c6240f401486f52dd2095488e430f89921b040b6867f0d02012c01a80df061e56f481e430f8cfe00a4b7487eb0fee34646f382ef00663b54099926882db00d4145867f1cea442433d867f006a05b489442558fd61fdc2bd416d806a1a0433f90410d8219fc264804b006a037c01496e90fd61fdc68c895f058236c489540df8502418c14095bd20bd00d601a80df0d82110402595bd1ff9037e360803508821324140868120ce410c1c980550fd61fdc4af913f228a36c43bc82c12b56450a01ac28b01be39e4145868101be38ec1c987f3108600dc01a804b03da05143188e80828b012c360866702d9037e01a804b05020a2c34086c10cce051406f8e491c7207b401b83930fe6210c0b6828b0502012c3188e4c82db16dc28d8501062e10320a2c7eb00961a043608393051638f427d86311c89037e340828b0992018c01a87f71a324d341608db11c8201fe01b804b05161b043338db11d2a07b41c987f31086020c206851b0b6e18c4754403589920a0414586810cf619f436080df006a01fc1e18e7d1c963a8cb7492e70fd61fdc68c934d058236c475340df9c16381c7028e0f00c600dcb7487eb0fee34649a682c11b62384203fc0df0a46012c14586810d8238ec187807f04a9037e291803509920a0414586810cce020c206883b108a1fdc3cf842d1c72018c68c934d058236c472040838d82012c03fc31709f9012e26482810516034c340867f0cf61b047c882af0106099cb7487eb0fee16f4360867f01a60a2c14084c90d023e4424c807f010619f40bd82af0cf6099cb7487eb0fee037c3f9884308823ccc29188fb0b72012c12085be81bf39ac82e90ff12be34642a091108107126403f868101a63e442648281051619fc33e86c10cce4d040418e6b20ba444c7978f77028a33941ee81cd0dae445407d851b0afe16ca041c4992682107c03f868101a63e4433d867d0d82191c0b6808322d612e424f8f3a8107034c1408499268205b42e1807f0d020a2c33f82af1f22132433e86c10cce5ba43f9838b1086170404181cb0096103428d85b30afe172c29180de8b973ca47858ce51e79012e18b804b0065170e02a80531ecd170607d85bf810203320b6c49900fe1a04069828b0cfe0abc7c8867b0cfa3a1c7458e0d1c325ba41878523028a1fc412a87c7062e012c0b6822f0065126634080d3051619fc1578f9109920a0433d86c11d06138c83491552dd21fac3fb895f22ae519c77b850b0d3e456c3bc849889c7442c7418441225901fe0f684e300fd16e634080d31f220a2c33f82af0d8219ec13396e90fe6210c333804b081901fe34080d31f220a2c33f82af0d8219ec13396e90fd61fdc03f80cc84cf16e4887407f89920a0414580d30cfe1b042de86c101a60a2c33f84c9050201fc2e0895f0ade36c416082670d3e16fc14745c1a0ba110483245bf92be15bc6d887790582346489c456f8ade44422dece6b1cee391c2de857b9a3215061608db089c7034c36084e30a82034c6b245418d82192432385be89c707b42a085b70c5a402a264c2810516034c340867f0d823e24264908b2142413c72a84a526823dac8458d151a5242aa24fc523039a127a264cfbb0d821324ac68d150af6059c6d884e30c624fda271c6c10992059c6d88d152d4656320b3c16709f51326145867f0d82122c318850289171b0427d42118992425a0b3c6311a2a059a06fc1cd1f01012e18b82810516034c340867b0d8213f47c88d3324d20e4c3f587f709c617042e185bd1b620f2c0258013074e0eac245836f01be084497c45c38c92191cac692630c16003c24d94410c69170632486472142395422090950b7f563493196d12881138e36080d305160c5c93484fd0c8e17dc2fa80df24c61294360831709fa19f433f828b0c8e49a406f926302f61a040698f9107261fac3fb82810cf616f46d8804b09164b6438684e28b7b16f473b8e4728123a222dec4410ade257c83244a59caa110484a43f38c8e0b4218bc0d307e61b04145867b062e1b742dc431787e61b041458647062d0ff680286f5053d0fce1f983fd0dba1b04145926901b613ec33d8d6d0cfe19f432486471206498ca1491b52cce5b3420781f301990ff636e828b0cfe19ec36083fd09f50fce1f9828b01a619fc33d86c1094a1b74ac685b907fb0ff431885468b7344c42208e868a4f38a42208fee87fb0ff474944a581a619ec360878f0dba55021f9c0d30d82024c1b6836703860fcc2da879109f63dea1f9c3670c790f4e47f81671b610f0e82384411c850c5e99c813e85b738942228fdc82df3f942128ff481a71b0416d85bf02de034c36082db0d0219fc33d867d1f2e40944968fe481a716fc2de86c1089e0b6c26986810cfe19ec33e87010de6338493480d901a60f4c65083c3062e03321e9c6490c8e183c1f993812d5e10dc2dc431786ca0e7ca7083170b820f4c2ed8903105a469429343c3a9c2029c25283c28b830d9418b85db1b2e2e5a2dfc6c1089e0b6c1f387148b7b1b042ddc44f05b6113455a45b9a122109484d45ad876a18c424a45a990f614e426ec64709ba) (ReplayFast.packedGroup 6 0x81406680810b361e0439e810b1e4207347ae9493254e0e02085c115007258b4508810a862f04541d495c7062d042603d8115075200e41aa834b0636072cae383670212071c19d81bd0b2a1ad4b16431b86aa01ec08a831b01990d2ea51834a86ab528c01c94dd00f60454066808109fe0d2c965810f283252c49db84e51b1a4be421891ec8697045427f807b0a7d0cee7e781d11ea90c6e05d836926dd0c5e01c810e861f3af480384a31fd10c2e342841c85bb511415d86852731093e12785a3015a24d2127d29f049e1684a6e878e8593075c1a586c2855f113422793c6849f347c0d7934b0eb61ca20ebc035241d06ee2cb8ce8833f2a1c0cf8aa10376299401981d714a2080c066824f156e0b2454a969101ae0cec0ba425384864992127c19f15420d840dd8a65076659ca0ebc1bb14ca067c1278aa0833f067c06682532a9629420cfc033033e075c55b419f8066067ca518a50833f00cc1578a95074652ec469887712de067c0ba42af80660bdc1ab94a32a1629420ddc1bb152a56140ba8a87055e0334185803283772a1c15780cd06aa0bdc0dd8aa1007229440b0952c855f06ec1578aa083772a1c01982dd152a53140669357037604ac185c3cd1416552c55b890f14a10b761e683af05ba17cc9ab8189150e5c640669579025647ec6ec951085bb00cc52882dd1f8a299216eca510593080c066818b01ae2a1a157c033079a55e405d8a51298a2a5409583a70f1a0abc6818a8706a21a4c55b42a7808a050213fc265006a0f2c907854f0f05099601a90b0849f0eccad4422f876e352a107c68b263d05a684f84272125040e304820e818f436413f90ce8147070c3c885b51ea9003600683670146031c019803905ba3724066822f0c2a4ffc9ab83630066099411740c7801a00e430a810327fd0036006821f0592093a006c00d00660a9c6e4818102d256140634233846644ea025d12300963a5a167d08d206a425a166c7732b510abe3c694b484cf10241bb4255a24e15cc74f4253a94600ca127c2a7006505b618d82ca82cf0bbc68c408d811a11f40a2c6a301a700d4361408d88ca02ac7f29019084e3fd203fc0292c51016e895915108823aa201ac0d300fe19fc360805b26960a0c33d826702ce051401a828f0ef21bd4046411d8a4e3f7a046c56f1d1100d6069807f0cfa19fc360805b26960a0c0bd80350ec2047202dc1450d02034c03f8f91006a19fc33d867d0d82191c12790df221e45ac8368037284a1fac3fb808d08724ce47438ef925ea016c3bc9026811b00d4069807f0cf6093c86f867d22d61a047c8867f221e00dca1287eb0fee41b489880631a3202349a6816c849f051403f803501a619f412782530ef2420485487612155094e127868101a601fc7c880350cfe19f436086470cce0b3c21c933928520abc129825500b63bd477d8a011d99095682a907120d2345412a405b80b63a2487092f522de34548ab42538ff249bc129830b21c641548708ef51eda1b14166870f21b63454872430b8616401a167c68101a63e4433f82cf0ff249bc1c9908a859f00d4069808da102413c84a806310964d84850808d1ed60c6485585831b1509563b09072849f199c33e867f01a600d403f86811f22093c3f587f70c8e1b041468439028a09547f586f52266346483742559b621de41608fa51a3244dc86887612269093e1c9824f2d62431a0a2c68101a601fc7c880350cfe19ec3608647028a0a3421c916d222e41d4856913907261fac37a87f70af645c20b6c2c11b6245a20a2c0d300fe19fc3608283269605120b3c4a5211505162779116823b431c86884411cc1037e37a915120fe413489596d51e0d020e37a918080ff01fc36084fc80ff01fc09b926880ff122c360807f0cfe020c31882cf2696152c71b40838d8201fc9a5867f00a101fe32380350d823642028ce2b059e11047f8404b8882451201ac0350cf6012c1408faa806b19f433d804b204a037c33386c10cfa19ec340828b006a012ca148083099201fc028802b023a103441d87f70a161a7c0a2411d8d8219ec01a80df009650a432392630a36148c08e8f8302da3c3208ec0df0a46146c33386c10cfa19ec340828b006a012ca1480830c8e498c0288167023a4124792816d83da28420b3c7eb0fee156c0a2d0271a2a403a08ec02b0cce2522028ce3f1c363a8c74980371a2a409c2ad87f9245a49bc4a4840c809701fc06f803509920a04145868102ce012c70e8e1f072646ec0b6404b82ce012c34086c100a256f47cd405180fe132408e805101be00ac0b3839304aa1fac3f981cb0fee210c03f80df006a012c264828102da3ec4318814482db191c325850b11b61a7c18c87f50015059e03f80df09920a0434081671f263e9c1c987eb0dea1fdc187901082cf059c1458e9682cf1a0482580df0cfa4614015866707261fcc42180832b7501fe025803528363b6c025803502ce506c264828100fe3b420b3d41b0cf63b7a03fc6f5006a1b04a14807f01be012ca0d86811a2a059c6d88ee91d9e34a4782407f81be012c01a941b09920a0414586810cfa1b043238dfd1bf6380c1c987eb0fe61fdc42192630106013c47d934d1bee01fc0b38e0081bf012c01a941b0cfe3b540b680df09920a04340867f0cf63f947c68fa100525ba437a87eb1fce1fdc187c7790982)) (q (ReplayFast.packedGroup 6 0x4c006836f1356011c4d980850b3e16940958a110166049c97c81f681671cf40e192d90c8a3dc2042c00329c2080c009800d06de26ac02383ab054202142c881452709011e00183ab29c20a844d985f7043a51cca77403780d64f7a019c003075653c2012c4870355007e01b940680334684001400da946000e00680190396007c00183a72a4a007a006c01f0776007c00c81cb0f1e2024498800d2cd200ca00fc0190396042c00f836f25d5007e00f82cb008e1b740128018808f00640e5804705960c44b04892b119a05848d2869d253a182415f409b8d5a00be0599262803f00640e583c1013618441d38047001a00cc10280db2d8e48cc0179669154e4934292962d13aa03f444e82610032072c00f800d0066031c46588a723fe02ac09a85b71dd5031e44295c90485026e00c81cb008e003401987910386026cb34873d0f020e3a04dc0470032072c0e1879101363d2c16586ff2c12233446b91a50fb60064023899f064e144a059c06b0321026e00f8f56809f48dc0d64019819a0064027809b001a00ccb34801f0f1e1e0439e84a7231e1be48c94019809e007c00680330a8a0eac06d96691b0e006405384fb042e0b7435786ad090e07b414a409b809e276c066404f819a537410f804f008e1dcc165809b2b520ac204dc2cb008e1dcc3bb809b059a179204dc0470efe0b2c00680b32ce6040a027c7770b8e1e3c023877f0596163c32d814709d6013c1d085f3076e1cc48fd82f72a4e2334469882502ae206c40b87a305324724a9d8603049618442ce82bb056e0e0c3c387890e8a1d5c3a993690ece1bb449c853505f9013e061812e803f007c140827d008e031c04d80f503861e4407980cd02163d8c1418e17005200347b483c12cb60b2c35480d3079e04343f787f3101a0e2c17996290582013c928410dadd204b412640f5803e1aa406980f3018e0a0404d80470782596c0e7859b0a1a479413780f5067e06fc104838081eb00d407983c1018e007c35480d301360a04b2d81cf0b3614348f2861107de536c98f936d0aae1544aa385cf070103ce00f8281013605b2063c01f04fa031cae9821e8137007c04d826d29ba003404d824f003e09f401980c701e5026ea6e801f0502043400f80f504de00d4141804701360c34198878f029604a40e4409b801a00cc2a282cb02820b4c18180c30346026c0a3812f86f21562086c01f050607c40fc80f504de0034019830d05a60c0c0b887c881eb0034019801f05061aa4023925100e60c4c18681f8818f003401983ab0a65007e01a800d0066007c05586c30d4619440eb80a70516011c08685b5025e03d40638346825f011c3c881c31ede5484400410da0a2232c3c740f5801a00cc01a828b01560b22063c2ff06e90096aa5853c803f003401980c7003e00941d482870a65009600f80c7026653741b382870596011c08683112bee552c3f0869d01ea08ba00fc0c702660d44023801f0da204bc1659609119a46942628047004a47da097c67b050e06ca00fc00d006604bc06d801e825f1e3c09790291f8e0bb43e0412f8596011c173858f025e1562099c0c7001a00cc10c82870576338415093bd05c20e9c099817682530f2c09d40c7818e04a410cc67b01c74e649a840c7aa420034019828d02521b44000867b0566095c0a0813919f6506c3c780e3018e11e4676821910021ddc0fc8549078e0d04ada4219a1f6421c1639058818f1e3c36181d7018e1a8c2a487768367003401986e1054a19720bed0290dea40ba0bbc78f1f8e40a4380900a82db1e3c4008fda825354843c781290eee3f6a094c00d0066087c1e380130756036c68b82bd0b924ca41528cfc82235b7c14841098e62526c955401981b60062072c00526e9028e04e82a6808f00342764039822a0204b7c400d8482033440780390212011c05182ef03960c4407e8207001a0e0424e888d02a24d5a051c047007205b408481cb1e1e0c4400687d326ad011e02381cb007204541108109025606340b680a31e960fa478740a3822a0e1417784b101f9011e0e58039022a08841c28109025606340b681c31a823c2408583c11e963d3417783df01fa022c272888b029a34e40238041235d00e608480e5077600e40e58791038638541d4882901464c2cb558099138904260848111101e072c0bb81290bcd05de08881090396203c188820504d6287c26385f907ea1234b5580c3103217b2094c3bb06210446407803902da184c08a811101fa0bbc0e58039077e4f6c9498f0f28a64c8a088c80f022a0e1401c8613077e081c1d3808b27b64a4c9db870d0366591c9fb864b273104264078221022a0424087825d022203f2084c4e9022a072c110810902da0afc07484e709fe0f8478b964f259605f2084c115021217e498684ff0f021cf480341098396088440783c12cb603941d48205022a0e14308821d07b6010410c85dd017251ac08481290f021cf40bb902505161bfc80e4129822a0e140e58221101e0ea407283c12cb60f6c10e80410432184410285dd017251ac08482ef01fa190413792c12ced042622d8e2126161904145936300d62214b0d40e5a946045408480bb007203941b38791038613fc7a581291ea5042e1b1835d0d390426084810b1a16166c2df410b8216528c03d87810e7a4882085d4dd29460c5c08481150072) (q (ReplayFast.packedGroup 6 0x73c1274257a91a371419841558bae534c0aa4229828e052c097939a844f051c0a5812f27365a020b5d4bf02d637140a591bd087212520b5d1bd297e052c1138073004a49c4a4686850a2e0a440b5831e844f4ce49a58691027104a609490ae80b301645d5419d8f5206720ddc0a311a106be22b915b0ebe454a072c1af01ca49aa0d7c1fd206a143410f81cf0376177426e841910f600140d741fda51210546a884170c8e07f40ec4215843e073c92c41fb89c607ec73684251cf1083e125903507ed082e2208e9483f7138c222844b220103de07b80ad014207b420c8417069e0d9a07bc0f7015a07eca4e81ed041602b421c95830611082e05681ed043e14341a081df142907ee07b80ad03da125207bc035015a07b436186a7220202b401a86c30d4e075c35181ed01ee077c141828b0512425c83390d320863cd489f914319aa46ec19041f9a45a10fa0fac21f0b9a55c43bc816c83e71c0c380917480c3018421541e981d2039c61841e18d4e034a0e4c67f062d06be0e783450376001c58241a9859a20ba04bc09710b2218c8d287dd090906660cc819f09ce32820ccc4f109b22a8a076c21f01d9061610f80d303ae263a0b8c3af12ad047e2868340821b0ba42ee40f781a6075c7ec40ed839e066200bc1ed030e05c40c291bd01a6005c0f68185035e092c0b8810d237a034c24184bb19da0c54162821f03f210f40d4928b028207b424181f9087a03b4125810f01ee047c0058761202506a60d1821f042906161258171021a07b417581e903be097c91781ed113505c60b8824b097505c60b8818503da07d4125830b035e06a42408368835f46f405680d28353162c284418584d6092c18581ed015a0a2c1a4417183da07cc0b881d90b1607b4125822882e305c412592750146360cb40944503da07ec1a881f3035e06a418a8327043e1adc22e858d0e8a0db46c68a2304f24b641cc87671182231c8d588372b4a33220b8c1ed03f60d440f9805f035e06a40d18315043e2ae413585df04960c9c175867b19da12ec8de86e10d8626f41b682870cb2162c083947707060eb48d780c30c7e043c29f810f04f246dc77e801516b904360249274802f07b405681e104be1ac43bc826b04961cf4193926526ae1d4c3be801714aa0b4c020810c802f1cf42e7818524ea0bac33d84b70502041c2928017056a04fc086cd8d01ef4b64187819e811f0c3405b813e80ef023c03b87a8811f029c03980f703c2023c18a82eb01460d141eb408f814e01cc07b81e1272a01d49a5926328fe0a4410f81a30b0e49c41a095830416095c31f8021027202f41af822680ef01cc05380770c8e1ab443d8079811e141a03bc07324c6029c0398011000a01dc1489271086a01e41268184811f13d4086901a80f3087c15b820f269101ce053802524e20a5c148836b066601cc947887b03c205c4325864710821d7415d8ce10c7e01e46d880f50f1501ce053802524e20a4414b836b06661ea4047802524e20a440398385112e072420b832906890e16012815b008a04e49d793428667029c36888d1237a5a04a468127000200240028a5524a2570c19981c9043e14da1c0cfe11fe210947ff4379a37a0b421bbd09721421094846436986d2442c880844322310da61b4912d084e454a1b4c425089244ea1b3c8410a1a077c1a240039f8a000a028c05100050d7e335800286ab0f4c001434b8b5a000a1a4c3bd00050d1e23b8002868b11840014341a7ba000a199c333000503b6076800280cf019c001433f88aa000a19bc3490005056e0ad8002864f130c00142ab8556000a054c0a90005097e12f8002853b0a7400142d985b2000a18dcdef00050c5e1af8002846f08dc00143158966000a189c33700050b16162800286230d14001415d82ba000a186c55d00050c0ea6b800285ff27fc00142f38806000a011c0230005017602e800285cf4c1c00141b5836a000a16ec8ff00050b3646f8002807b00f400142cb92ca000a163d6b300050afe4aa8002856f240c00142b187ce000a153d6e700050a968d8800285335b3400142959a06000a146ccf3000509f6b0c800284d755640014261a71a000a12ed4a10005093e98d8002849b5384001424ba66e000a121d2ff000509063a18002843f182c001421d8c4e000a10bc625000508262cc800283ef169c00141f18b4a000a0f6c5a10005078e2cf8002839f17d400141bf8b56000a0d9c60f000506ae3c68002832313e400141878c76000a0bbc637000505b63198002829718c400141478c5e000a09dc62d000504ce3158002825f18a4001412d8bee000a094d08d08a2395a093c6c90629043635b93428217078c001410388d203f60ca813e81eb183400140f3830e000a06ecfbf050a3ef2063c0030c1a031a06dcd1b25aa01fa063c3cb04c902ce22184471d19021600182fd2032403431880d0808f271400c403980060eac2fb83db000608141d5808b0796183401c826f04da0a848d99547138a0c8c9454039800653841018013001a0dbc4d58fcf00060214a708203019a011c009800d136626ac1b780390166388c0408479052902ce00181c302560dbc4d586310d2e3dca01cc00329c2080c009800d06de26ac1d585f7010a087406e80cd07b618c42cc859f0e7a284401c92d921f9021600183ab0bee0f6c00194e10406) (ReplayFast.packedGroup 6 0x740048369084a0144833401d80120da40289068801f42bc224908c8013003c01d819100120074a01802f032e11948de82092685007600e819100123424afd8084803b064400e80310695014635480d280630644004801d00d600ec14482ba803b002409a81910062014402d80d10106034c354801d0322003c0688009051601d4048809d01a6194410b81f70002097409a81cf00d20704255806680d3034c3548647059214a202dc191237a034c0c8825880a300c4007825d001202348de939926d2192c1aa80130eb900c60048135006204dc02840318da2003c28d803b022a04847658f01224e02c425480310ce25bbc06740518da2002409a819100d2020c06982890d52037c08540098076064409c8087001201cc025814b00a2140c37a805a80a306440438009007604e4039804b00a2034c8de814b0a8d012e108804b00d601da028c03b027201cc0048051004901ce007803b032200bc0cb87ff0ca233dc09140518012049c0074009810e002433f86852686052c0684009810e00ec09c800f032221ec20c800700120014475809f0246026c81a807300a2034a04fccf705d2194404f814b01a603460998069028d027eb5091c1268501ce18f8087001e073c0c88073038206cc0bb806b2685026e0e7821725a5021e0c88145013600ec09c8191013e0b7c14892712bb2021a04fc09b007604e40c88db12732021c93884192d8a0014097809e810f064401282490242052c094400f8322003c0a28087237a0644069800e810f021c0a580d10546403a068c14b1f75021e0be8fc6810742cc041917e801f021c0b4800f01a2052c04d813281a3021c857800f02d2021c04d9212801f06440078415092a05a40438191001e10540a5820b02660344094c1291d324494220914681a3052c0c8800f082a05a4068808c8417052c04390b882d3021c0c8806b2041021e0c8800f082a048403591bd273200bc0b486f9010d04860c8820b044e023427a814b01360482113c1910dfe089c04d8168844f06440a5809b0959082e113820b00d1089e0a3820b82964d0a0a3d1910df242f2099c0692315021e895842722a101a603486f10dfe4302034d18d0dea42e2007c03b01ea003c32380690f120e0c1c6868680d306440a5806b01a64d0a007c00f029601a2007c00f026601a604d8146801f06446d880870202003c946835500220f2c07a864b0076082c0a3813900d20e441c3839504ce15dc28c420ba6964eec17083950b09021e0c881450a42051c0a5808704b1051e0438191028a1252043c191010d04de0c88144813700ec0c8809a825f06cc148829704ee4942017c03b032200ba093c03b032208240cb814b0241048e10f81cf24f1014601d81390d4a1a9c0c88d5905ba031c04f814b26ea014203ac1350b6100ee0c8803b042e089c09b821f00ea5634097804a80eb00ec097821700e900ee01d8133028e089c09b81910246078402541238266051c03ac227026e064474b917b08a2448a01dc191007646d432880750296034c1138137032201e681082571c6d01d68da8651026e089c0c8807501a6009203ad1b50ca219249608137024e02e41138191248a10d403a9571241e01e201dc03b05320644091814b04fd048e0c880d30d461a9c1138137042201de27086f5227e082c88e403b84f217641138137032201dc0a5812328820b6200ec01d007504a637f825480ef01dc14c8279044e04dc0c884f50252009413e93bb05471bd4808427d844e04dc01283290a1a161c18f8041030501de14c8279032201dc11381370322052c151865304fa0482151c1ed03ee052c113813703221464008843702410a6614c91bd0322034a14cc191237a089c09b8299086a048a14cc19100d605dc13c85d9044e04dc14c812284f317746b485dd029635da12bc4511fd9089e0c8937d289249c42148649039e46d411382170a62095c2ee4227a86e0644a24827926fa19248da8647008a04dc11385530dfe50dc806429d81ea14e213cd37d0c9246d42149271289240d410f825d0a1a0d7c12bc389072a0ae2113d0af07fe395c0e784471b420b3c84b821f0b0a132a039c19103ee01ca107c18703ee07c416582a28293406480184431fe901ae3688149029604ec10e806b041e234411391bd297e000421d81ad02d6019e0f285dd0af2054c033422780d60524b6b820f00d6052495988d1029652fc0d6420f80d605240a5820f037646f4a5f843b0769083e03581492dae05240a5806b0b76083c6e294bf0769083e7f7820f1c52149c2238fdf20020a74b40854301a61aa47c88209200e1a3c7d28677136e0c64af8420f83ee0794b4081eb1fbe4d04293406780ce256c1ba41af878a06c4295410d94b629cc53d83b31b4901ae0358149043a04ec0a581af297e04340d680cd03ee5a020d7cdc500d652fc1a5410d835a50ecb4088d10eca14c4003810c82d751ac17d82e880d705240a5837900d646f421a406b829216ec0a582092d0205ac035843301a607aa0b5d1bd24c505260d594bf041e12ec113816b0b76052412b82eb293a06ba12bc16b09f9083e113816b09fa083a113c16b029213f41b4416b829246f4a5f816b05a20da20a4c6d124e25a04a4688d11b8a095c18f8009000a09e415a94bf237a052400092630672089c0399462856b13f413cd68104d7)))) (q (q (ReplayFast.packedGroup 6 0x540df96d6802b01a40df80d30d52078401a81d7028a006c0fb8079028e031c9ab814b021e005203cc00900ee0212034c01b037e02540a580a100f206fc03440a1812a052c00d81bf00cf019c71b4095837e006c0fb81ed01a2270c04f401b83ca006a033d021088e3ff2018c0ad0062107c07b93be8063029c27e801b067e019c0eb803080cf029c00d833f01e204aa00dc0a726ae019c0f681f7037e052c10e813b277e042c1da80d30142025432993790036489c9659352803706fc05381ed277e019c0a5810b076a0a0c0eb8145002b0b940f6812b037e006c34c801501f6113c53c410b83da06fc9df80a700ce052c0f781f707f64d14122810b277e0feca6e812b0292053400587790a2a08e41579004829b159c7fc4067815a019c05384fc80cf05340338186829b07b407b8303083e499a033c0ad08d2019c23d414783ae051416e406783ee019a042c08503c2027a018d3bf006104e632c9600826f1cc4480413583ee003c27e8133839e07dc12740a98152003a097c24d025504a6104821481cb0bac07281d8823b16cc007411b9b0607c421440f3805200242d98581289206b2073cbeb01d62eba00dc01b001500c60188ff081bf07b413d404983b2120c02481c8810b021408e40d78b76134c06b80e701be035c26c85bb09a6046c2788a6714a603cc0cc80f503564d6c55e81cf03e205b208dc0df01ae13642788a6701e600340cc40f3aa6a0b0c46c40df8006037c06680d709b213c452986dd1256058454440df81ae16ec26980de81cf033406fc1bf05ce04a206bc5bb01ae06640cf84e709a600340d58b95030e0e9409740d7833e139c2dd84d305e20e7c08d812d080203340998beb07665a2c41691a519ba04ac0f180df073e100406682f12d1620b440d91a5076604b41028d97198614341fa813501ce30c406b80f324ca1d1464588f118cd035e0fa818901ae319a09ac223045e06241298c8a8237067c273839f05e22e540998beb07665a2c41787d514fa046c409812b059a365c6614133833e139c26985bb00062e541cf812f026603341218dc9039e322c0b88cc2826717cc0ff819f05e2139c5038ce306ca4d6c416882f1062330c3ea91ab0fa21e8c0e782cd14fa58248e2832f0256049406286fd0db21b4c393850509be0be43b587b30aca2042097c1f103c606fc661846d092104a626c819909e21b7433088d9106e04bc0948a96825f0664497801314f104a61be8198824f143c38b8336813f07ac04f85928037006c7a54121878a06bc949410b9ea23d5c2218f5281bf087c0f1816c8127024c06f90d10846435206fc447088a4372068c2fd20023fcc2228e2c80b7016c8b28e9d088a452a067c40527b502ce17e84d481635b5c0d6409f83d6108c2b8409b839e16ba049ce611cbe110c732408d80123ee47db84251f69021e104821a810b0b6c212844b1c4d0146004805080ef0024051841a80eb00241b59552805302ac03a8029001238a4029c7011c4100a60df80cd00ea07c4004802900aa014c03b82870e02020a03bc029001204fc04281e3001206541ac4055849a0602029c029037e03340048f0f03a63ecc14380dc805301d40298f890ce600a4004813f03c6045414f81951f6e015c9fd962880a7002409f814100ea078c0df811500aa01042ea87010dfe3e4403f805300ae3df42338f7880ab06fc066807503c6021c004813f022a1c0437f80771f220ff4800807f0502065402a80571f45021e004813f022a1c047c883fd00fe065402b8f3280ff00a4b7487ed00fd021600481b481073c5c03bc1d31f9901d603a8fbe808b002408a8467008901d68148075037e07c45088181015600240a084b5029a053c109812d1ada08740d5807706de0f1c1334077837e07c403a8181015600240a0813f1ada087450884b5029e04b42ee8d0d00d6078c02085d520061bec26b407580d602ac004814101b201d40558d6d037e002409f81b7081e02dc1b7965300da008419a8153205204ec10e85dd1a1a1e2a03ac0ab03c606fc0d58093081e0f8c0e1406b837e0332022cff500ae009c03580452c5201ac066900f03c6055c3d587f7027e3efc20781b720060a0437d8fab20463464686936105820c6444781b3045a249c09d93e506dd011603581bf061a120c33f8045062501ae03580751c5e1114801406b80d63fd203ad00f029640a2035c06b07fe078427a807502963a94228814b231501d60f0806b0ad615b2035cd6d00d63f92039c00909f901ae81a821f00d6056c003800524c6491432384150a6e0aaa035c5a9251d01a60fb81ed1385019e23a8d5080b702cc73f8423226d014610e820e80770a3c180844b088a441a007c00f001209ac0fe4031a01a110c7ff402f86ca0d7463f401d8a1a5a6a007c00f001200743538380803b034c007c00906d2007400790a11dee454ca338030801f0024007818700d607ca00ec02f001200741b486ad237a4d0a017c009003a00bc21c8368803b034c00e80090d4e1a8c1bb86fb227e109488e401d805e0074004910b214200ec02886a7225a0a24b6a8f9080a3034c01dc009005e0da421c80092142454c35680318df2455a017c0e100610076004801d1ae60074017844900764d2c83b403b81c20074a018031801204fa017c01d2696417a00ec00906d20074028905e803b) (q (ReplayFast.packedGroup 6 0x55f2014c00104ea29ec1768aa4804f00040874021800213f40724011814a0264010400f8002143410481cb01020bf409481851d210026371848f1f31000600880270002003c00480ab1c521bec71840118022010c00786c7005202ac01b94d3096d00de004814100ee06b2014c009006e03f2013c00f000202ac710401781ea0902008c043001e078c00880ab0089004600781e3002202ac0ce4011801e00240f1824b002e087c18d81808003010c014800f002e002403d813f00a2013c02a867b0002087c0f1824b0636067407183968003010c02a800900f604fc02f810127c6001400880512e1a009c33d814128d61b44000800f002e0454066804903e2046c029802b008203d437086590a32177409685e102fe04c2020c055001201ec09f970d0086017c08093e30282012408d80530056003c0f88017019a013c02880291fee0c1c7ad8fad072e01040c7812e8093010c02a800900f604fc02f80052e1a19ec189804880bf002403d813f0052050405b81130086013c02a867b00be1964328810680bf0154021867b0dc10156027800900f60444021404f801201ec0a08043001e015402f81e30236013a02fc0090282003c0ec82eb1b3a48dc342831680ab014400b80cd00aa0a0419d4055802e0334021800900f6050409f80b7005201d4028800f022a046c2338281004e014c26b802b0bc23d440e88fca80a3002403d8141027e02dc0218029001e005c07c804503c6070c136807b008600240a080450236003c0f1813f016e00a407c8051020633b40d640518052005caf581c2808b002409f8141016e00a407c88b5008a092c1988d8300be08641754045801204fc014806d001e005c1f680512b01010e021804500aa1c0480740558012010c7ff40459f76010e0048273001e119c0138043008a029c7df4053804e3ed437d8fe6808b1c041544043801e11fc23380270086014c71740438012003c23f813f028202dc01480750086119c0138473008a01543808fb480ab002409f8141016e00a403a81150e0219c4ac58f9c808b0024007847f028204fc239846700d604540224043801e119c013800908fe050409f847300d6078c08a8055008601167f28fab1fea011401580631e3a58a445a87ab011a3d62021c027001e005c08a84a11fba3ed47d0805700fe3e3402182871f9234c40e98f4f0baa3c4a02ace2f09423892014c0830012015409d8095028200a406c80688053002404180550276025409f814126ae08b407f800f03c6005c10381c502a200a4156883c80ab003c05580090282015467f819a81070024121800f00520024007803d02ba05ac1038155140901560048049001e05740518d94803b00746ae4027804e02140048e28804f021c0078017001201ec02a808303e205040138091035a046c0794091801e078c1408287001201ec0a0813f1f4a1a8411e806d0186038402b800f002e04549fa962900821eb43d583190fee4adc0e28d190856114c0a186050f2a125c14d80b510de13343718fea804f009c0048f528107009c0048f5300aa002403d81d9010e003c0418091039e47bc0a04091801e005c0048243007a070a041c00900be0c64041828727e9020e00490690083015c00781150081015600b80cd004e00247a9807b001204fc0a088b50105009e0048027012207447e64041a8aa4d82013c07b001201049fa802700aa0a1c0ec4055801e07c400b800900aa3c5a020c0410123005c066404180123ffc03d800900820502046d2b70fee1a840504041839a021c0048f170186003c0f881e300ae0454b1487ad245a005c0048041005206040c186d11b060acc09781431ac63f7c7c885630ac219e406d823b087e17a43ca84932865021e0048fee810b02ac007407782360762028c6850625003e03b8095001e04ec048809d010e0144004821b05a215d49bc85dd011a0d4c05e8084811b00240078077012a021c1688651043604ec028897880ef01dc004809f010e0024a11813e810f02bc04380d3237a051403b8009011a1c0405440af810e034c8de8077001205bc80140a989b64012053c6fb2045021e03b80090769021605c813c80ef01dc00481ba80ef01dc0538009010901460078017043e014408e4077801e0024043800907e601da053c00901464dd204ac0ab01290286134818f0855025604986b7097d024e0a39020811f03d41fc403f807e50fa042c149050a098c06e4079892a0ed40a5825880eb0b7cb064071a8b603d41f8406983660482033c0f52d05016e30380e92b9a0fac3f285c52a31012624181fa807707a4073403181ea002418884fc8037077c0184017802a0024053801705d6006ca22800f061a07646c180a92b4201d41ac401b801204ca00bc015001209ac00d8015001e00ec3d48009014e023c0c3813f0152285c00b825f00921de40388225022500ee00a80a70012003c09f830d00da006c0d1863e8037002400a800f061a029c09f970d23dd005600a81bf03ee07b402d801b00d205140eb8df31ab2225a00dc015037e019c0a5801b03ce07dc03c81d703c202bc01d81dd0ec205ea03cc015037e019c0a5801b0161016e033814b043a006c0df83c704ca027c0fb801503ce06fc033821d078e099400d814b28865b5c14980930686016c3b0873d0165019e03c801b037e019c0df814680f3) (ReplayFast.packedGroup 6 0x57cc002407d9bd6001203bc0f527a901b66bd800480d303d44934067865a0012032c0f52521018e000922680bf03140024057a3520012029c0e9000901460758004809b032c002404b89e20012020c117000900ae03e800480530494002402185e2001200fc4e700090066177800480131c7cb2f40078002035a002c005000e0004002800d0356537411a400781ea06ac0e7831100e60982002c001000a067c551848f0bde001c0ba8605003e033400c8009000629340ff806310222a9428280f50002073c10385dd079a4f6c0678cf7017a521c0098d84803300040cf80050bde1b7442c88cd0a9a27ec061801914990026000800514c2080400f80cd1546001c0ba8605033e17bc24792311036204454191c903422a443a2855f0012019a00fc001000a2a8c00381750c0a067c2f7848f0332005405d8a4d03fe0e944fd8d75116e23341ff8aa524622044282834102ae2a0c16a8a911b9229842be801314e5001e000819f000a17bc551848f0332001c52689fb1aea23343ef800107fe07fc0cf848f000a055c02f8aa502c6147c51b8811142e182453040078002067c00285ef0dba2a8c00c80c30a9a217c46a9217150500160008007009a00140668365033e0e7ca9a88d711b21f6c41b801f15324ec452580032b4a297a00fc001033e001ca9a88d70fb6007c1768005019a0f3c01093b10026291c00180508043004c01440078002008400381f1033e1b74a9a91ad0979008600082ed000e07c4026802101a61a94351827100ce29c2010c001000e07c417e85bb00ee00042dd807322cd007e0008005019a0d940cf806507b1001e7dd801f000e403437f900e800f007c003800500421be4066836500560f3c808936900260dba015d0f321da1de445285088043403400fc0212916001c135932d004200ac14082870cf61adc069851b00a6143c36881070082423400f8f88808300041768005019a0d940848a6e805700840038005019a0d94879826b1b5e034c28d8041265a11f486990c90452398c0e3802b0a76015cb1490ef0f5a19d40fc4021800200140668365033e008436e90ea804303d41538001000e034c28d819f00824cb423e86dd227a3a4c88d805700560a1c8248679080e10fa003c001000e05d434786530c8e194401086a50d4e1a8c35491bd00d20a2c25b828700964df415d406980020014066804d06ca067c86990f120ae43ac3a3823d0db61b542054021a37a00843ac8089061101868ba90270ebe45f2010c001000a03341b283cf033e1b741b790ea800f03d4002850d000e00843ab858c8043000421786a702520082003cd69000e000400280cd06ca067c36e8069079e0dbc7e94007800a01a4066836524ca1d6c09183c725821b3468682bf09361bbc00380bf00c20f24000819f008250bc0ea4061964e0b82026c001000a03340cf94e72a690016000819f011a17c40ff80831b92005400283ad075e41e4abc87cb02ea2a5c048804d091e01b430281790822233440885050681001607a800101063724110801500c24f6c50b83cd009a05d446c883701220bfc043807f0f960414150823f000a01ca048c0010106372402688d310ee023454c896f15010016209800480c300040418a1702ea1d3c9ab818906b6067c04685f10dba54d43dd81a7119a234c176881b0f460caca8880ef04b600049ed8a6f15161f2c08280ad00c20012046c00101063724101819f14964d5c50b818902ea54d43a788cd0aaa2922041c001040602340cf8a4901060e6cb13882e811b00040cf85f12a6a236441b837d011a02448ed801315010246000801314bd0236000819f2a6a236441b892f14b6476c537408780020d6c1b08a5d1b922a02042c2a104de0b8a041c001148a359c524407f80020e7ca8b8a7080f703d417e8265089e408403bc14b200101d60f181bd23bd01b607a82fd04ca15a41194005800a0d1a035c1cf065d01a610480ec80c70e94267402f805e0942030c03523fd002ea6e800a80bf082408f40558002080a029c1cf0aa10146000810c808b06040d2873d19ce3c82021c0f511aa217c5c184f10bde1b74a81804311a6205c40e801316e62d9417b873106ae54ec1c987eb0fee4adc02286e306f5011636e88ad10ce207427880450e0e1c14aeb83e502ce1ae417e860500c20c92027c867009346acaf08b64808b1b74278885f115e04642104043970621e45aa401d854a0adc104841108b24c8c00e404188c60782012c00b019a552c5c0400b8002067c2008b81002a01040218049009e0144095800b0aae1c948e288cd234a328430280ad008a009463e819b1a8e2f5a005c00100a204ac6508605008a0004028812b18fa002c5eb89c118a9002e0008051025631f43a780431942010420881cf01ea081c9ed82950f9613440058779183a02f462a831d0dd21cc48154051800201240218041033e10045c0801512d60b34125811f18fa1f842388ca101be51945eb404f8092010c0208015009e092c237811e809f00040278c7d0092010c020801502561d3c35f800b024e1d72027c001008237244b58bd70256181c02240498002067c2008b8102ae37843988c54808b00046e48bd70086067c2008b81002a02b4009836b18aa30748fd83b9048d010e09a80418002067c2008b811946577c62a40378aa20174288801b8036))) (q (ReplayFast.packedGroup 6 0x5c9ab82f3195611bc03880bd053a032c28e83308013001c005800d060a066c0048001001e004401a802280230004005800d001e004c00b847d03e2073c6d880370d064d0a007c00f001a0004003800b26ae06c40f881cf006e006c39d850f0681003e003800b001a0c140cd800900020f340e5802300ee4d5c00980a100e21624991813900b900360058007039e072c00683cd27b601a467b9487019d00360058001000e072c00b8207024600749ed813919ed002600580b50003001c1e681cb0102031c004800105fa02e47488e8502963a7a000c3cd018e00046be807921d20d346ac4009801e002a003c0050012001c5a18bd9000a2f5c059803917550026002800706ca035c41791ab001254d45a3400986ca035c010800b001207c441791ab039e00e4127800509a6016401383b1001a0144019400d800a008475f8bea8017001400584c7000e1cf4296800d16862eec5eb84f30bd60d8c1d18165135a14bc50580d51bb62f240c9812f0d6e1d140f18061237a00e49b49264801302e40408365003200241458fb2801b0d9455888d9106e035a005c00b0e7a001c00181cb026e004c05f8045001a0d944f3400d8396001c09b90332026335c0a580cf00960262005c0030e7a001c0e5813706de26ac7eb4009805e38da003c00b06ca035c41787d5272605640af8157000e00240f8800b06ca035c41787d5011220c43d191ab105a0e742f98a7d0eea4b94166805f0e4a027402e84df001a00ac01481cd00820044806846f002d004643e86f10ebe505406484531092281c3ca400d80160d9406b882f0faa001c00481f10be646ac972872500ba0b3404e806b0a22175c53e80c3073a1dd441887a30fa20be40c4800d0dfa02dc07080c100220dfa006c76b0ace117a004c00b06ca035c41787d523560e742f993930eea08340214007800a002c0108365141a02e400c8007028a075c004400b80fe356a004cd59098d001e1b280d710621e8c3e8883310a60bf4040803f001e00b43b585670139001600381ab000a002c02d800d041a009462a4007800a002c02d800d000e007c004900b26b600c46514009800a0834110803b0012009a01dc00700a63b9a005c005000e014c3048057001500ce0238efe80170334005800d800a001c0268097001a1bd4046807d0f7e0dc4033400d800a001c0298609012a5c4c1b8886f0fd201b2002c00701b200cc1e5803b001a088406694dd0016013c37186dd0bde004c9258085007a2dcc0538063076e048c3848b650ede0e8c8d58004807b00ec04e800d000e0334a6e803300262dcc0698b64806700ec066800d007600cc01e80070dd25374027800a807b2b2ca6e8b54807708840038049004e014c00f803b05fa011c049403b8442001c02480270076014c0f1803d03563bfa024c03d03560034004403d80b6001c01d800d0c122e0402786e324ca2dcc94e80490fc100ee04e81cb000e063401d801f007900ee003818d00a6072c1108f6101763b9a006c055001a04bc032818d00e601d401d803d800e014c110803d0176011a03ac01f000d01ce006812f000e01940c680550442070c7b0801f0079019602a80cc808f3b6c0a58ed8807b3d540a58f52801b011c006403381b2001a006c055019a001c00f800d025a088402d8033007a093c05883cb00f500ce003805300663b9c0a58eda806700cc02a8221010e02ac0c140478136081412e8209024605cc1d580470d9e13dc057405b800e014c3048e34809f001c0298609009e5c4a01dc007253e0a34047812f0e8a1b8c02d402f9c52052c715401985fa408417e900d0296022a003c065000e0ac45c183b301a1001e02a80cd0072003402a822100ea01cc017803b0152307c63f8019031608bc3f087e50fc646ac457881f000e328436e8d430bde1c2c3b78373283d00ee02a802f00ea088432f809f105a469401d822f191501ce006807500e646944168d9b001a01d403987e123563284af08c5680eb0ecc1dc8c1e80e70f1c1108027001a337404e92650dc6020c111807303c60bf40638edc80e706243ad83c7025a01cc03a9571015a011a041c0a9010600ea039c0c700e6036a045c2fd01724002032c091019a01941b2839d076611ac6de91f307aa33140d48cc280cb022c10681ab00120192045c07f194101961108091019a083411b80a3074e0b1c03286ab26d2022c06e818b1ec2029415e40dd80fe322a045c0cd253e02740c6808b1ec1028e01380a91dcd022e146833d2a41002603282c7074e254419180a701460024045409181ba0ecc2f9809123b6319a06ec07f0015036e05c84ae80af0e7402b40bf804202fa033c7d500cd020e010839f0105010e36e8784800b010c00240d9a3720012007c00f0009016e02d8004807f076c002403b80760012000c001007d025e04b800481af4f0400240d384560012068c4890009032e07a83d0818f03d413240c580020b5a037c06f000902fe17a80048177000433440b9889a0012040c081000902de1188004816b03d418840b390f20012058c98b000902be07a902c815b03d46dc40ab8002593a054ced70009029e3448004814b00048ec40a38002579a050c00128a5027e7708004813b0004095409981ea263204ac9d1000902464138004811b49ec0024089a4a60012043c0012595020ea68800480ff) (q (ReplayFast.packedGroup 2 0x600082b1000a001c57180550189001e0008065000a001c1cf80210016350c46c8837001a2cf459f80130011003600280070372002e0028007168d002648c8b40800f001403f80212c422efa001c0cd00030ac40038003000e4f6c0058001001200342388016801b002c0008009082200340f88007040e) (ReplayFast.packedGroup 0 0x1000a3eea000c00300de0002002c0150005)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36950 : (runProg 6 (evenMask 217) (s36950,get4 s36950 0) p36950).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1.H1 := by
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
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
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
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
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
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
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2913 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3370 := (m.bitC 4 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3903 := (m.poolC true [13] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3997 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4069 := (m.poolC true [11, 25] [16] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4425 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4433 := (m.poolC true [25, 37] [16] 0 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4441 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4481 := (m.poolC true [26, 38] [16] 0 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [35, 47] [16] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4589 := (m.poolC true [37, 38] [16] 0 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6173 := (m.poolC false [9, 15] [12] 0 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6317 := (m.poolC false [15, 39] [12] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6589 := (m.poolC false [34, 57] [12] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6609 := (m.poolC false [39, 53] [12] 0 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6646 := (m.poolC false [43, 58] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6702 := (m.poolC false [57, 58] [12] 1 0 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 58] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h16 h22 h44 h56 h60 h62 h64 h80 h84 h86 h88 h90 h102 h103 h120 h124 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have u63 := (R u127 Z3211 127)
  have good : Claims4 f s36950 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3517,(R (R Z7462 u16 16) u80 80),(R u1 Z3 1)⟩,⟨(R u45 (R u29 Z634 29) 45),Z4568,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1723,(R Z5511 u90 90),Z1723,Z1723⟩,⟨(R u45 Z2384 45),(R Z6741 u44 44),(R u45 Z2384 45),(R u45 Z2384 45)⟩⟩,⟨⟨Z159,Z3719,(R Z7635 u88 88),Z159⟩,⟨(R u84 Z1024 84),(R Z4826 u90 90),(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨Z1865,Z5657,Z1865,Z1865⟩,⟨(R u113 Z2552 113),(R Z6855 u64 64),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z332,Z4023,(R Z7734 u44 44),Z332⟩,⟨(R u93 Z1293 93),(R Z4979 u90 90),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R (R Z2081 u103 103) u120 120),Z6066,(R (R Z2081 u103 103) u120 120),(R (R Z2081 u103 103) u120 120)⟩,⟨(R u56 Z2856 56),(R Z7162 u64 64),(R u56 Z2856 56),(R u56 Z2856 56)⟩⟩,⟨⟨(R Z508 u90 90),Z4206,(R (R Z7829 u44 44) u64 64),(R Z508 u90 90)⟩,⟨(R (R u29 Z1483 29) u61 61),(R Z5139 u102 102),(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨Z2224,Z6366,Z2224,Z2224⟩,⟨(R u127 Z3246 127),Z7374,(R u127 Z3246 127),(R u127 Z3246 127)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3578,(R (R (R Z7478 u16 16) u64 64) u80 80),(R u65 Z34 65)⟩,⟨Z724,(R Z4632 u103 103),Z724,Z724⟩,⟨Z1770,Z5535,Z1770,Z1770⟩,⟨(R (R (R Z2460 u16 16) u44 44) u64 64),(R (R (R Z6781 u16 16) u80 80) u88 88),(R (R (R Z2460 u16 16) u44 44) u64 64),(R (R (R Z2460 u16 16) u44 44) u64 64)⟩⟩,⟨⟨(R u84 Z181 84),Z3765,(R (R Z7660 u44 44) u88 88),(R u84 Z181 84)⟩,⟨(R u93 (R u86 Z1070 86) 93),(R Z4850 u102 102),(R u93 (R u86 Z1070 86) 93),(R u93 (R u86 Z1070 86) 93)⟩,⟨Z1936,(R (R Z5717 u102 102) u103 103),Z1936,Z1936⟩,⟨(R u49 Z2591 49),Z6874,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z363,(R Z4072 u90 90),(R Z7752 u44 44),Z363⟩,⟨Z1369,Z5006,Z1369,Z1369⟩,⟨Z2154,Z6138,Z2154,Z2154⟩,⟨(R u113 Z2939 113),(R (R Z7199 u16 16) u80 80),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z541,Z4395,Z541,Z541⟩,⟨(R u29 Z1506 29),Z5172,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨Z2275,(R (R Z6466 u44 44) u88 88),Z2275,Z2275⟩,⟨Z3331,(R (R Z7413 u16 16) u80 80),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3637,(R Z7530 u64 64),(R u65 Z66 65)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4745,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1819,Z5567,Z1819,Z1819⟩,⟨(R u49 Z2494 49),Z6802,(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨Z244,Z3859,(R (R Z7684 u64 64) u88 88),Z244⟩,⟨Z1148,(R Z4878 u103 103),Z1148,Z1148⟩,⟨Z1994,Z5774,Z1994,Z1994⟩,⟨(R u84 Z2670 84),(R Z6971 u88 88),(R u84 Z2670 84),(R u84 Z2670 84)⟩⟩,⟨⟨(R (R Z405 u80 80) u88 88),Z4122,(R Z7779 u44 44),(R (R Z405 u80 80) u88 88)⟩,⟨Z1402,Z5061,Z1402,Z1402⟩,⟨Z2175,(R (R Z6234 u16 16) u80 80),Z2175,Z2175⟩,⟨(R (R Z2997 u90 90) u126 126),(R Z7276 u44 44),(R (R Z2997 u90 90) u126 126),(R (R Z2997 u90 90) u126 126)⟩⟩,⟨⟨Z560,(R Z4444 u90 90),Z560,Z560⟩,⟨(R u127 (R u93 Z1583 93) 127),(R (R Z5239 u90 90) u103 103),(R u127 (R u93 Z1583 93) 127),(R u127 (R u93 Z1583 93) 127)⟩,⟨(R u45 Z2302 45),Z6562,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3395,(R (R (R Z7430 u16 16) u80 80) u88 88),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3677,Z7591,(R u1 Z103 1)⟩,⟨Z955,Z4773,Z955,Z955⟩,⟨Z1849,(R Z5610 u90 90),Z1849,Z1849⟩,⟨(R u113 Z2519 113),Z6831,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z300,Z3976,Z7708,Z300⟩,⟨(R Z1195 u88 88),Z4925,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2037,(R Z5982 u88 88),Z2037,Z2037⟩,⟨(R (R (R Z2781 u102 102) u120 120) u126 126),(R (R Z7078 u16 16) u80 80),(R (R (R Z2781 u102 102) u120 120) u126 126),(R (R (R Z2781 u102 102) u120 120) u126 126)⟩⟩,⟨⟨Z471,(R Z4155 u102 102),Z7804,Z471⟩,⟨(R u60 Z1426 60),Z5110,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨Z2204,(R (R Z6314 u16 16) u80 80),Z2204,Z2204⟩,⟨(R u60 Z3056 60),(R (R (R Z7306 u16 16) u64 64) u80 80),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨Z594,Z4515,Z594,Z594⟩,⟨(R (R Z1653 u80 80) u88 88),(R Z5268 u102 102),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u45 Z2330 45),(R Z6646 u44 44),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3462,(R (R (R Z7446 u16 16) u44 44) u80 80),Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3543,(R (R Z7466 u16 16) u80 80),(R u65 Z21 65)⟩,⟨(R u109 (R u93 Z663 93) 109),(R (R Z4591 u102 102) u103 103),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1735,(R Z5515 u90 90),Z1735,Z1735⟩,⟨(R u45 Z2397 45),Z6754,(R u45 Z2397 45),(R u45 Z2397 45)⟩⟩,⟨⟨(R Z165 u20 20),Z3737,(R Z7643 u88 88),(R Z165 u20 20)⟩,⟨(R u84 Z1031 84),(R (R Z4830 u90 90) u103 103),(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1869,Z5667,Z1869,Z1869⟩,⟨(R u113 Z2556 113),Z6859,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z347,Z4031,(R Z7740 u64 64),Z347⟩,⟨Z1321,(R (R Z4983 u90 90) u103 103),Z1321,Z1321⟩,⟨(R u45 Z2096 45),Z6086,(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨(R (R u56 Z2865 56) u64 64),(R (R Z7173 u16 16) u80 80),(R (R u56 Z2865 56) u64 64),(R (R u56 Z2865 56) u64 64)⟩⟩,⟨⟨Z512,(R Z4224 u103 103),Z7833,Z512⟩,⟨(R u93 Z1487 93),Z5143,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2232,Z6410,Z2232,Z2232⟩,⟨(R u127 (R Z3261 u125 125) 127),(R (R (R Z7399 u16 16) u80 80) u88 88),(R u127 (R Z3261 u125 125) 127),(R u127 (R Z3261 u125 125) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3596,(R (R (R Z7482 u16 16) u64 64) u80 80),(R u1 Z38 1)⟩,⟨(R Z748 u16 16),Z4675,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1788,(R Z5543 u103 103),Z1788,Z1788⟩,⟨Z2469,(R (R Z6785 u16 16) u80 80),Z2469,Z2469⟩⟩,⟨⟨Z185,Z3823,(R Z7664 u88 88),Z185⟩,⟨(R u86 Z1127 86),Z4854,(R u86 Z1127 86),(R u86 Z1127 86)⟩,⟨Z1943,(R Z5725 u103 103),Z1943,Z1943⟩,⟨(R u113 Z2605 113),(R Z6880 u64 64),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z372,Z4079,(R Z7762 u64 64),Z372⟩,⟨Z1383,Z5016,Z1383,Z1383⟩,⟨(R Z2159 u44 44),Z6162,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u60 Z2949 60),Z7219,(R u60 Z2949 60),(R u60 Z2949 60)⟩⟩,⟨⟨Z545,(R Z4425 u90 90),Z545,Z545⟩,⟨(R u93 Z1529 93),Z5223,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨Z2283,(R (R Z6490 u64 64) u88 88),Z2283,Z2283⟩,⟨Z3339,(R (R Z7417 u16 16) u80 80),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3644,(R Z7547 u44 44),(R u65 Z70 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z4755 u90 90),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1825,(R (R Z5589 u90 90) u102 102),Z1825,Z1825⟩,⟨(R u113 Z2507 113),(R Z6811 u44 44),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z258,Z3866,(R Z7690 u44 44),Z258⟩,⟨Z1158,Z4904,Z1158,Z1158⟩,⟨Z1999,(R Z5796 u102 102),Z1999,Z1999⟩,⟨(R u113 Z2713 113),Z7003,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u1 Z420 1),Z4136,Z7784,(R u1 Z420 1)⟩,⟨Z1409,(R Z5065 u103 103),Z1409,Z1409⟩,⟨Z2179,Z6254,Z2179,Z2179⟩,⟨(R u60 Z3003 60),(R Z7291 u64 64),(R u60 Z3003 60),(R u60 Z3003 60)⟩⟩,⟨⟨Z564,(R Z4450 u90 90),Z564,Z564⟩,⟨(R u93 Z1593 93),Z5247,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u109 Z2313 109),Z6578,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3420,(R (R Z7434 u16 16) u80 80),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3683,(R Z7605 u44 44),(R u65 Z117 65)⟩,⟨(R Z960 u20 20),Z4777,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1853,(R (R Z5618 u90 90) u102 102),Z1853,Z1853⟩,⟨(R u49 Z2523 49),Z6839,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z309,Z3984,(R Z7712 u44 44),Z309⟩,⟨(R Z1199 u88 88),(R Z4929 u103 103),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u56 Z2042 56),(R Z6002 u44 44),(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R u56 Z2797 56),Z7091,(R u56 Z2797 56),(R u56 Z2797 56)⟩⟩,⟨⟨Z478,(R Z4160 u103 103),Z7808,Z478⟩,⟨Z1445,(R (R Z5118 u90 90) u102 102),Z1445,Z1445⟩,⟨(R Z2210 u44 44),(R (R (R Z6322 u16 16) u44 44) u80 80),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R (R u60 (R Z3075 u44 44) 60) u64 64),(R Z7332 u88 88),(R (R u60 (R Z3075 u44 44) 60) u64 64),(R (R u60 (R Z3075 u44 44) 60) u64 64)⟩⟩,⟨⟨Z605,Z4527,Z605,Z605⟩,⟨(R (R Z1657 u80 80) u88 88),Z5272,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u45 Z2334 45),Z6690,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3467,(R (R Z7450 u16 16) u80 80),Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3559,(R (R (R Z7470 u16 16) u44 44) u80 80),(R u65 Z25 65)⟩,⟨(R Z695 u16 16),(R Z4599 u102 102),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1753,(R Z5523 u102 102),Z1753,Z1753⟩,⟨(R u127 (R u109 Z2420 109) 127),Z6760,(R u127 (R u109 Z2420 109) 127),(R u127 (R u109 Z2420 109) 127)⟩⟩,⟨⟨(R u84 Z173 84),Z3756,(R Z7648 u88 88),(R u84 Z173 84)⟩,⟨(R (R u84 Z1038 84) u88 88),Z4838,(R (R u84 Z1038 84) u88 88),(R (R u84 Z1038 84) u88 88)⟩,⟨(R u45 Z1879 45),(R Z5681 u103 103),(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R u49 Z2576 49),(R Z6863 u44 44),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R Z351 u103 103),Z4052,Z7744,(R Z351 u103 103)⟩,⟨Z1328,Z4991,Z1328,Z1328⟩,⟨(R u109 Z2116 109),Z6106,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u49 Z2907 49),(R (R Z7191 u16 16) u80 80),(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨Z524,Z4236,(R Z7845 u64 64),Z524⟩,⟨(R u93 Z1493 93),Z5151,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2238,Z6426,Z2238,Z2238⟩,⟨Z3317,(R (R Z7403 u16 16) u80 80),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3616,(R (R Z7486 u16 16) u80 80),(R u1 Z42 1)⟩,⟨(R Z772 u80 80),Z4737,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1800,(R (R Z5551 u102 102) u103 103),Z1800,Z1800⟩,⟨Z2478,(R (R Z6789 u16 16) u80 80),Z2478,Z2478⟩⟩,⟨⟨(R u1 Z195 1),Z3830,(R (R Z7669 u44 44) u88 88),(R u1 Z195 1)⟩,⟨(R u86 Z1139 86),Z4862,(R u86 Z1139 86),(R u86 Z1139 86)⟩,⟨Z1948,Z5733,Z1948,Z1948⟩,⟨(R u113 Z2615 113),(R (R Z6936 u16 16) u80 80),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z380,(R Z4091 u103 103),Z7771,Z380⟩,⟨Z1389,(R Z5024 u102 102),Z1389,Z1389⟩,⟨Z2164,Z6178,Z2164,Z2164⟩,⟨(R u62 (R u60 Z2959 60) 62),Z7254,(R u62 (R u60 Z2959 60) 62),(R u62 (R u60 Z2959 60) 62)⟩⟩,⟨⟨Z550,(R (R Z4434 u90 90) u102 102),Z550,Z550⟩,⟨(R u29 Z1555 29),(R Z5227 u103 103),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R Z2291 u124 124),Z6518,(R Z2291 u124 124),(R Z2291 u124 124)⟩,⟨Z3359,(R (R (R Z7422 u16 16) u64 64) u80 80),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3652,(R (R Z7571 u44 44) u88 88),(R u1 Z89 1)⟩,⟨(R (R Z906 u20 20) u22 22),(R Z4759 u102 102),(R (R Z906 u20 20) u22 22),(R (R Z906 u20 20) u22 22)⟩,⟨Z1834,(R Z5593 u90 90),Z1834,Z1834⟩,⟨(R u113 Z2511 113),(R Z6819 u88 88),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z275,Z3875,Z7697,Z275⟩,⟨Z1170,Z4910,Z1170,Z1170⟩,⟨Z2003,(R Z5823 u103 103),Z2003,Z2003⟩,⟨Z2734,(R (R Z7069 u16 16) u80 80),Z2734,Z2734⟩⟩,⟨⟨(R u65 Z446 65),Z4142,(R Z7793 u64 64),(R u65 Z446 65)⟩,⟨Z1413,(R Z5102 u90 90),Z1413,Z1413⟩,⟨Z2183,Z6270,Z2183,Z2183⟩,⟨(R Z3025 u63 63),(R (R Z7298 u16 16) u80 80),(R Z3025 u63 63),(R Z3025 u63 63)⟩⟩,⟨⟨Z573,Z4471,Z573,Z573⟩,⟨(R Z1627 u16 16),Z5252,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u109 Z2318 109),(R Z6602 u44 44),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3434,(R (R Z7438 u16 16) u80 80),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3706,Z7609,(R u65 Z127 65)⟩,⟨(R u84 Z969 84),Z4814,(R u84 Z969 84),(R u84 Z969 84)⟩,⟨Z1857,(R (R Z5626 u90 90) u103 103),Z1857,Z1857⟩,⟨(R u49 Z2528 49),Z6845,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z316,Z4002,(R Z7716 u44 44),Z316⟩,⟨(R u56 Z1221 56),(R Z4966 u90 90),(R u56 Z1221 56),(R u56 Z1221 56)⟩,⟨(R u56 Z2046 56),Z6030,(R u56 Z2046 56),(R u56 Z2046 56)⟩,⟨(R u56 Z2841 56),(R Z7115 u88 88),(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨Z489,Z4166,(R Z7814 u64 64),Z489⟩,⟨(R u29 Z1468 29),(R Z5122 u90 90),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R Z2214 u44 44),(R (R Z6338 u16 16) u80 80),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R (R u62 (R Z3180 u61 61) 62) u64 64),Z7350,(R (R u62 (R Z3180 u61 61) 62) u64 64),(R (R u62 (R Z3180 u61 61) 62) u64 64)⟩⟩,⟨⟨(R Z612 u80 80),Z4536,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5280 u102 102),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u45 Z2338 45),(R Z6706 u64 64),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3493,(R (R (R Z7454 u16 16) u44 44) u80 80),Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3570,(R (R Z7474 u16 16) u80 80),(R u65 Z29 65)⟩,⟨(R Z719 u80 80),(R Z4623 u103 103),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R Z1761 u102 102),Z5527,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R (R Z2456 u44 44) u64 64),Z6771,(R (R Z2456 u44 44) u64 64),(R (R Z2456 u44 44) u64 64)⟩⟩,⟨⟨(R u84 Z177 84),Z3761,(R Z7654 u88 88),(R u84 Z177 84)⟩,⟨Z1042,Z4842,Z1042,Z1042⟩,⟨Z1894,(R Z5709 u103 103),Z1894,Z1894⟩,⟨(R u49 Z2587 49),Z6869,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z356,Z4066,(R Z7748 u44 44),Z356⟩,⟨Z1360,Z5002,Z1360,Z1360⟩,⟨Z2133,(R Z6122 u88 88),Z2133,Z2133⟩,⟨(R u113 Z2927 113),(R (R (R Z7195 u16 16) u44 44) u80 80),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z530,Z4382,Z530,Z530⟩,⟨Z1500,(R Z5159 u102 102),Z1500,Z1500⟩,⟨Z2269,(R Z6450 u88 88),Z2269,Z2269⟩,⟨Z3321,(R (R Z7409 u16 16) u80 80),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3620,(R Z7500 u64 64),(R u65 Z62 65)⟩,⟨Z830,Z4741,Z830,Z830⟩,⟨(R Z1814 u103 103),(R Z5559 u103 103),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R Z2485 u80 80),Z6793,(R Z2485 u80 80),(R Z2485 u80 80)⟩⟩,⟨⟨(R u65 Z227 65),Z3852,(R (R Z7677 u64 64) u88 88),(R u65 Z227 65)⟩,⟨(R (R u86 Z1143 86) u88 88),(R Z4870 u102 102),(R (R u86 Z1143 86) u88 88),(R (R u86 Z1143 86) u88 88)⟩,⟨Z1984,(R Z5755 u102 102),Z1984,Z1984⟩,⟨(R u60 (R u56 Z2633 56) 60),(R (R Z6940 u16 16) u80 80),(R u60 (R u56 Z2633 56) 60),(R u60 (R u56 Z2633 56) 60)⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z4099,(R Z7775 u64 64),(R (R Z400 u80 80) u88 88)⟩,⟨Z1394,Z5037,Z1394,Z1394⟩,⟨Z2171,Z6202,Z2171,Z2171⟩,⟨(R (R Z2993 u124 124) u126 126),(R Z7265 u44 44),(R (R Z2993 u124 124) u126 126),(R (R Z2993 u124 124) u126 126)⟩⟩,⟨⟨Z556,(R (R Z4439 u90 90) u103 103),Z556,Z556⟩,⟨(R u29 Z1567 29),(R Z5235 u90 90),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u45 Z2297 45),Z6538,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3382,(R (R (R Z7426 u16 16) u80 80) u88 88),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3671,(R Z7587 u64 64),(R u1 Z99 1)⟩,⟨(R u86 (R u84 Z922 84) 86),Z4763,(R u86 (R u84 Z922 84) 86),(R u86 (R u84 Z922 84) 86)⟩,⟨Z1845,(R Z5601 u90 90),Z1845,Z1845⟩,⟨(R u113 Z2515 113),(R Z6823 u88 88),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u86 Z285 86),Z3879,(R Z7704 u64 64),(R u86 Z285 86)⟩,⟨Z1174,Z4915,Z1174,Z1174⟩,⟨(R u56 Z2033 56),Z5966,(R u56 Z2033 56),(R u56 Z2033 56)⟩,⟨(R u62 (R u56 Z2745 56) 62),(R (R Z7074 u16 16) u80 80),(R u62 (R u56 Z2745 56) 62),(R u62 (R u56 Z2745 56) 62)⟩⟩,⟨⟨Z460,Z4148,(R Z7800 u44 44),Z460⟩,⟨Z1419,(R Z5106 u102 102),Z1419,Z1419⟩,⟨Z2187,(R (R (R Z6302 u16 16) u80 80) u88 88),Z2187,Z2187⟩,⟨(R u127 Z3043 127),(R (R Z7302 u16 16) u80 80),(R u127 Z3043 127),(R u127 Z3043 127)⟩⟩,⟨⟨(R Z589 u44 44),Z4487,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R (R Z1631 u16 16) u64 64),(R Z5260 u103 103),(R (R Z1631 u16 16) u64 64),(R (R Z1631 u16 16) u64 64)⟩,⟨(R u109 Z2324 109),Z6622,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3455,(R (R Z7442 u16 16) u80 80),Z3455,Z3455⟩⟩⟩,⟨⟨⟨Z139,Z3712,(R Z7614 u44 44),Z139⟩,⟨(R u84 Z1017 84),(R Z4818 u103 103),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1861,(R Z5638 u90 90),Z1861,Z1861⟩,⟨(R u49 Z2532 49),(R Z6849 u44 44),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z323,(R Z4015 u102 102),Z7723,Z323⟩,⟨(R u29 Z1261 29),(R Z4970 u102 102),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z2074,Z6050,Z2074,Z2074⟩,⟨(R u56 Z2847 56),Z7147,(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨Z500,Z4171,(R Z7821 u44 44),Z500⟩,⟨(R u29 Z1473 29),(R Z5130 u103 103),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2219,Z6350,Z2219,Z2219⟩,⟨(R u127 Z3242 127),Z7362,(R u127 Z3242 127),(R u127 Z3242 127)⟩⟩,⟨⟨(R Z616 u80 80),(R Z4559 u103 103),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5293,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u109 Z2362 109),(R (R Z6733 u16 16) u80 80),(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3500,(R (R Z7458 u16 16) u80 80),Z3500,Z3500⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3524,(R (R Z7463 u16 16) u80 80),(R u1 Z18 1)⟩,⟨(R u45 (R u29 Z638 29) 45),Z4569,(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨Z1729,(R (R Z5512 u90 90) u102 102),Z1729,Z1729⟩,⟨(R u45 Z2386 45),Z6745,(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨(R Z162 u20 20),Z3721,(R Z7639 u88 88),(R Z162 u20 20)⟩,⟨(R u84 Z1025 84),(R Z4827 u90 90),(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z1866,Z5658,Z1866,Z1866⟩,⟨(R u113 Z2553 113),(R Z6856 u44 44),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z334,Z4024,Z7735,Z334⟩,⟨(R u93 Z1299 93),(R Z4980 u90 90),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R (R Z2082 u102 102) u120 120),Z6070,(R (R Z2082 u102 102) u120 120),(R (R Z2082 u102 102) u120 120)⟩,⟨(R u56 Z2859 56),(R Z7166 u64 64),(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩,⟨⟨(R Z509 u90 90),Z4211,(R Z7830 u44 44),(R Z509 u90 90)⟩,⟨(R u93 Z1484 93),(R Z5140 u103 103),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2225,(R Z6374 u44 44),Z2225,Z2225⟩,⟨(R u127 (R Z3258 u125 125) 127),(R Z7378 u44 44),(R u127 (R Z3258 u125 125) 127),(R u127 (R Z3258 u125 125) 127)⟩⟩⟩,⟨⟨⟨Z35,Z3579,(R (R Z7479 u16 16) u80 80),Z35⟩,⟨(R Z745 u16 16),Z4651,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨Z1782,Z5536,Z1782,Z1782⟩,⟨(R (R (R Z2461 u16 16) u44 44) u64 64),(R (R Z6782 u16 16) u80 80),(R (R (R Z2461 u16 16) u44 44) u64 64),(R (R (R Z2461 u16 16) u44 44) u64 64)⟩⟩,⟨⟨Z182,Z3767,(R Z7661 u88 88),Z182⟩,⟨(R u93 (R u86 Z1076 86) 93),(R Z4851 u103 103),(R u93 (R u86 Z1076 86) 93),(R u93 (R u86 Z1076 86) 93)⟩,⟨Z1937,(R Z5718 u102 102),Z1937,Z1937⟩,⟨(R u113 Z2602 113),Z6875,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z365,Z4074,(R (R Z7753 u44 44) u64 64),Z365⟩,⟨Z1380,Z5007,Z1380,Z1380⟩,⟨Z2156,(R Z6142 u44 44),Z2156,Z2156⟩,⟨(R Z2942 u125 125),(R (R Z7200 u16 16) u80 80),(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩,⟨⟨Z542,Z4404,Z542,Z542⟩,⟨(R u62 (R u29 Z1507 29) 62),Z5173,(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨Z2277,(R Z6470 u88 88),Z2277,Z2277⟩,⟨Z3333,(R (R Z7414 u16 16) u80 80),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3639,(R Z7532 u44 44),(R u65 Z67 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4746,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1821,Z5572,Z1821,Z1821⟩,⟨(R u49 Z2497 49),Z6803,(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨Z247,Z3860,(R (R Z7686 u64 64) u88 88),Z247⟩,⟨Z1151,Z4883,Z1151,Z1151⟩,⟨Z1995,(R (R Z5789 u102 102) u103 103),Z1995,Z1995⟩,⟨(R (R Z2675 u120 120) u124 124),Z6982,(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨Z406,Z4123,(R Z7780 u44 44),Z406⟩,⟨Z1406,Z5062,Z1406,Z1406⟩,⟨Z2176,Z6238,Z2176,Z2176⟩,⟨(R (R (R Z2998 u90 90) u124 124) u126 126),Z7280,(R (R (R Z2998 u90 90) u124 124) u126 126),(R (R (R Z2998 u90 90) u124 124) u126 126)⟩⟩,⟨⟨Z561,(R Z4446 u90 90),Z561,Z561⟩,⟨(R u93 Z1590 93),(R Z5240 u90 90),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u45 Z2303 45),(R Z6566 u64 64),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3397,(R (R (R Z7431 u16 16) u80 80) u88 88),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3679,(R Z7596 u64 64),(R u1 Z104 1)⟩,⟨(R Z957 u20 20),Z4774,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1850,(R Z5611 u90 90),Z1850,Z1850⟩,⟨(R u113 Z2520 113),(R Z6832 u44 44),(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨Z302,Z3978,Z7709,Z302⟩,⟨(R Z1196 u88 88),Z4926,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u56 Z2038 56),Z5990,(R u56 Z2038 56),(R u56 Z2038 56)⟩,⟨Z2787,(R (R Z7079 u16 16) u80 80),Z2787,Z2787⟩⟩,⟨⟨Z472,(R Z4156 u102 102),Z7805,Z472⟩,⟨(R u60 Z1429 60),(R Z5115 u90 90),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨Z2207,(R (R Z6317 u16 16) u80 80),Z2207,Z2207⟩,⟨(R u60 Z3061 60),Z7309,(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨Z599,Z4516,Z599,Z599⟩,⟨(R Z1654 u88 88),(R Z5269 u103 103),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u45 Z2331 45),Z6658,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3463,(R (R Z7447 u16 16) u80 80),Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3546,(R (R (R Z7467 u16 16) u64 64) u80 80),(R u65 Z22 65)⟩,⟨(R u109 (R u93 Z664 93) 109),(R (R Z4592 u102 102) u103 103),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1736,(R Z5516 u90 90),Z1736,Z1736⟩,⟨(R u109 Z2409 109),Z6755,(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨(R Z166 u20 20),Z3738,(R Z7644 u88 88),(R Z166 u20 20)⟩,⟨(R u84 Z1035 84),(R Z4831 u90 90),(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨Z1870,(R (R Z5672 u102 102) u103 103),Z1870,Z1870⟩,⟨(R u113 Z2557 113),Z6860,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R Z348 u103 103),Z4032,(R Z7741 u44 44),(R Z348 u103 103)⟩,⟨Z1322,(R Z4984 u90 90),Z1322,Z1322⟩,⟨Z2107,Z6094,Z2107,Z2107⟩,⟨(R (R u56 Z2866 56) u64 64),Z7180,(R (R u56 Z2866 56) u64 64),(R (R u56 Z2866 56) u64 64)⟩⟩,⟨⟨Z518,Z4227,(R Z7836 u64 64),Z518⟩,⟨(R u93 Z1489 93),(R Z5148 u102 102),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2235,Z6414,Z2235,Z2235⟩,⟨(R u127 (R Z3263 u125 125) 127),(R (R Z7400 u16 16) u80 80),(R u127 (R Z3263 u125 125) 127),(R u127 (R Z3263 u125 125) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3613,(R (R Z7483 u16 16) u80 80),(R u1 Z39 1)⟩,⟨Z750,Z4676,Z750,Z750⟩,⟨Z1789,Z5544,Z1789,Z1789⟩,⟨Z2472,(R (R (R Z6786 u16 16) u44 44) u80 80),Z2472,Z2472⟩⟩,⟨⟨(R u84 Z186 84),Z3826,(R Z7665 u88 88),(R u84 Z186 84)⟩,⟨(R u86 Z1128 86),(R Z4859 u102 102),(R u86 Z1128 86),(R u86 Z1128 86)⟩,⟨Z1945,(R Z5726 u103 103),Z1945,Z1945⟩,⟨(R u113 Z2612 113),(R (R Z6886 u16 16) u80 80),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R Z377 u16 16),Z4084,(R Z7765 u64 64),(R Z377 u16 16)⟩,⟨Z1384,(R (R Z5021 u102 102) u103 103),Z1384,Z1384⟩,⟨(R Z2160 u44 44),(R Z6166 u64 64),(R Z2160 u44 44),(R Z2160 u44 44)⟩,⟨(R u62 Z2953 62),Z7224,(R u62 Z2953 62),(R u62 Z2953 62)⟩⟩,⟨⟨Z546,(R Z4426 u90 90),Z546,Z546⟩,⟨(R u93 (R u86 Z1534 86) 93),Z5224,(R u93 (R u86 Z1534 86) 93),(R u93 (R u86 Z1534 86) 93)⟩,⟨Z2286,Z6494,Z2286,Z2286⟩,⟨Z3351,(R (R Z7418 u16 16) u80 80),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3645,(R (R Z7551 u44 44) u64 64),(R u65 Z71 65)⟩,⟨Z883,Z4756,Z883,Z883⟩,⟨Z1828,(R (R Z5590 u90 90) u103 103),Z1828,Z1828⟩,⟨(R u113 Z2508 113),Z6815,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z262,Z3868,Z7691,Z262⟩,⟨Z1160,Z4907,Z1160,Z1160⟩,⟨Z2000,(R Z5797 u102 102),Z2000,Z2000⟩,⟨(R u113 Z2714 113),(R Z7026 u64 64),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4138 u90 90),Z7785,(R u65 Z434 65)⟩,⟨Z1410,Z5066,Z1410,Z1410⟩,⟨Z2180,Z6258,Z2180,Z2180⟩,⟨(R u60 Z3007 60),(R (R (R Z7295 u16 16) u80 80) u88 88),(R u60 Z3007 60),(R u60 Z3007 60)⟩⟩,⟨⟨Z565,(R Z4451 u90 90),Z565,Z565⟩,⟨(R u127 (R u93 Z1594 93) 127),Z5248,(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,⟨(R u109 Z2314 109),Z6586,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3422,(R (R Z7435 u16 16) u80 80),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3684,Z7606,(R u65 Z118 65)⟩,⟨Z962,Z4778,Z962,Z962⟩,⟨Z1854,(R (R Z5619 u90 90) u102 102),Z1854,Z1854⟩,⟨(R u49 Z2525 49),Z6840,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z310,Z3996,(R Z7713 u44 44),Z310⟩,⟨Z1209,Z4930,Z1209,Z1209⟩,⟨Z2043,Z6014,Z2043,Z2043⟩,⟨(R u127 Z2828 127),(R Z7100 u44 44),(R u127 Z2828 127),(R u127 Z2828 127)⟩⟩,⟨⟨Z483,Z4162,Z7809,Z483⟩,⟨(R u84 Z1447 84),(R (R Z5119 u90 90) u103 103),(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨(R Z2211 u44 44),(R (R Z6326 u16 16) u80 80),(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R (R u60 (R Z3077 u44 44) 60) u64 64),(R Z7335 u88 88),(R (R u60 (R Z3077 u44 44) 60) u64 64),(R (R u60 (R Z3077 u44 44) 60) u64 64)⟩⟩,⟨⟨Z606,Z4529,Z606,Z606⟩,⟨(R (R Z1658 u80 80) u88 88),(R (R Z5277 u102 102) u103 103),(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u62 (R u45 Z2335 45) 62),Z6694,(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,⟨Z3488,(R (R Z7451 u16 16) u80 80),Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3563,(R (R (R Z7471 u16 16) u44 44) u80 80),(R u65 Z26 65)⟩,⟨Z714,(R Z4602 u102 102),Z714,Z714⟩,⟨Z1754,(R Z5524 u103 103),Z1754,Z1754⟩,⟨(R u109 Z2421 109),Z6761,(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨Z174,Z3758,(R (R Z7651 u64 64) u88 88),Z174⟩,⟨(R u84 Z1039 84),Z4839,(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨(R u45 Z1880 45),(R Z5682 u103 103),(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨(R u49 Z2578 49),(R Z6864 u44 44),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R Z352 u103 103),Z4054,Z7745,(R Z352 u103 103)⟩,⟨Z1329,(R Z4993 u102 102),Z1329,Z1329⟩,⟨(R u109 Z2121 109),(R (R Z6110 u16 16) u80 80),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u49 Z2913 49),(R (R Z7192 u16 16) u80 80),(R u49 Z2913 49),(R u49 Z2913 49)⟩⟩,⟨⟨Z525,(R Z4369 u90 90),(R Z7850 u64 64),Z525⟩,⟨(R u93 Z1494 93),Z5152,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨Z2239,Z6434,Z2239,Z2239⟩,⟨Z3318,(R (R (R Z7404 u16 16) u44 44) u80 80),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3617,(R (R (R Z7487 u16 16) u64 64) u80 80),(R u1 Z43 1)⟩,⟨(R Z773 u80 80),(R Z4738 u90 90),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1811,(R Z5552 u102 102),Z1811,Z1811⟩,⟨Z2482,(R (R Z6790 u16 16) u80 80),Z2482,Z2482⟩⟩,⟨⟨(R u1 Z200 1),Z3831,(R (R (R Z7672 u44 44) u64 64) u88 88),(R u1 Z200 1)⟩,⟨(R u86 Z1140 86),Z4863,(R u86 Z1140 86),(R u86 Z1140 86)⟩,⟨Z1950,Z5738,Z1950,Z1950⟩,⟨(R u113 Z2616 113),(R (R Z6937 u16 16) u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z383,(R Z4092 u103 103),Z7772,Z383⟩,⟨Z1390,(R Z5029 u103 103),Z1390,Z1390⟩,⟨Z2165,(R Z6186 u88 88),Z2165,Z2165⟩,⟨(R u60 Z2962 60),Z7257,(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨Z551,(R (R Z4435 u90 90) u102 102),Z551,Z551⟩,⟨(R u29 Z1556 29),Z5228,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R Z2292 u124 124),Z6526,(R Z2292 u124 124),(R Z2292 u124 124)⟩,⟨Z3370,(R (R (R Z7423 u16 16) u80 80) u88 88),Z3370,Z3370⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3656,(R (R Z7577 u64 64) u88 88),(R u1 Z90 1)⟩,⟨(R Z907 u20 20),(R Z4760 u103 103),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1837,(R Z5598 u90 90),Z1837,Z1837⟩,⟨(R u113 Z2512 113),(R Z6820 u88 88),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u86 Z276 86),Z3876,(R Z7698 u44 44),(R u86 Z276 86)⟩,⟨Z1171,Z4911,Z1171,Z1171⟩,⟨Z2030,Z5838,Z2030,Z2030⟩,⟨(R u62 (R u56 Z2736 56) 62),(R (R (R Z7070 u16 16) u80 80) u88 88),(R u62 (R u56 Z2736 56) 62),(R u62 (R u56 Z2736 56) 62)⟩⟩,⟨⟨(R u65 Z447 65),Z4144,(R Z7797 u44 44),(R u65 Z447 65)⟩,⟨Z1414,Z5103,Z1414,Z1414⟩,⟨Z2184,Z6278,Z2184,Z2184⟩,⟨(R u127 Z3037 127),(R (R Z7299 u16 16) u80 80),(R u127 Z3037 127),(R u127 Z3037 127)⟩⟩,⟨⟨Z579,(R Z4479 u102 102),Z579,Z579⟩,⟨(R Z1628 u64 64),Z5253,(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u109 Z2319 109),Z6606,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3451,(R (R Z7439 u16 16) u80 80),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3707,Z7610,(R u65 Z128 65)⟩,⟨(R u84 Z970 84),Z4815,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1858,(R (R Z5627 u90 90) u103 103),Z1858,Z1858⟩,⟨(R u49 Z2529 49),Z6846,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z317,Z4007,(R (R Z7717 u44 44) u64 64),Z317⟩,⟨(R (R Z1222 u20 20) u22 22),Z4967,(R (R Z1222 u20 20) u22 22),(R (R Z1222 u20 20) u22 22)⟩,⟨(R u56 Z2047 56),Z6034,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u56 Z2843 56),(R (R Z7117 u64 64) u88 88),(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨Z492,Z4167,(R Z7816 u64 64),Z492⟩,⟨(R u29 Z1469 29),Z5127,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2215,(R (R Z6341 u16 16) u80 80),Z2215,Z2215⟩,⟨(R (R u62 (R Z3181 u61 61) 62) u64 64),(R Z7352 u64 64),(R (R u62 (R Z3181 u61 61) 62) u64 64),(R (R u62 (R Z3181 u61 61) 62) u64 64)⟩⟩,⟨⟨(R Z613 u80 80),(R Z4555 u102 102),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5285 u103 103),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u62 (R u45 Z2339 45) 62),(R (R Z6716 u16 16) u80 80),(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩,⟨Z3495,(R (R Z7455 u16 16) u80 80),Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3572,(R (R Z7475 u16 16) u80 80),(R u65 Z30 65)⟩,⟨(R Z720 u80 80),(R Z4627 u103 103),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨Z1762,Z5532,Z1762,Z1762⟩,⟨(R (R Z2457 u16 16) u44 44),Z6774,(R (R Z2457 u16 16) u44 44),(R (R Z2457 u16 16) u44 44)⟩⟩,⟨⟨Z178,Z3762,(R Z7656 u88 88),Z178⟩,⟨(R u29 Z1056 29),Z4843,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨(R (R Z1920 u102 102) u103 103),Z5710,(R (R Z1920 u102 102) u103 103),(R (R Z1920 u102 102) u103 103)⟩,⟨(R u49 Z2588 49),Z6871,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z357,(R Z4069 u90 90),(R Z7749 u44 44),Z357⟩,⟨Z1362,(R Z5003 u102 102),Z1362,Z1362⟩,⟨Z2136,Z6126,Z2136,Z2136⟩,⟨(R u113 Z2928 113),(R (R Z7196 u16 16) u80 80),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z531,Z4384,Z531,Z531⟩,⟨(R u29 Z1501 29),(R Z5160 u102 102),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨Z2270,(R Z6454 u88 88),Z2270,Z2270⟩,⟨Z3323,(R (R (R Z7410 u16 16) u64 64) u80 80),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3632,Z7522,(R u65 Z63 65)⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z4742 u102 102),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1815,(R Z5560 u103 103),Z1815,Z1815⟩,⟨(R Z2486 u80 80),Z6797,(R Z2486 u80 80),(R Z2486 u80 80)⟩⟩,⟨⟨(R u65 Z232 65),Z3854,(R Z7678 u88 88),(R u65 Z232 65)⟩,⟨(R (R u86 Z1144 86) u88 88),(R Z4871 u102 102),(R (R u86 Z1144 86) u88 88),(R (R u86 Z1144 86) u88 88)⟩,⟨Z1987,(R Z5756 u102 102),Z1987,Z1987⟩,⟨(R u60 (R u56 Z2639 56) 60),(R (R Z6941 u16 16) u80 80),(R u60 (R u56 Z2639 56) 60),(R u60 (R u56 Z2639 56) 60)⟩⟩,⟨⟨(R Z402 u88 88),Z4101,(R Z7776 u44 44),(R Z402 u88 88)⟩,⟨Z1395,Z5042,Z1395,Z1395⟩,⟨Z2172,(R Z6206 u44 44),Z2172,Z2172⟩,⟨(R (R (R Z2994 u90 90) u124 124) u126 126),Z7267,(R (R (R Z2994 u90 90) u124 124) u126 126),(R (R (R Z2994 u90 90) u124 124) u126 126)⟩⟩,⟨⟨Z557,(R Z4441 u90 90),Z557,Z557⟩,⟨(R u93 Z1580 93),(R Z5236 u90 90),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u45 Z2298 45),(R Z6542 u44 44),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3385,(R (R (R (R Z7427 u16 16) u44 44) u80 80) u88 88),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3672,Z7588,(R u1 Z100 1)⟩,⟨Z936,Z4770,Z936,Z936⟩,⟨Z1846,(R Z5602 u90 90),Z1846,Z1846⟩,⟨(R u113 Z2516 113),(R (R Z6828 u64 64) u88 88),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u86 Z287 86),Z3881,(R Z7705 u44 44),(R u86 Z287 86)⟩,⟨Z1186,Z4916,Z1186,Z1186⟩,⟨Z2034,(R (R Z5970 u16 16) u80 80),Z2034,Z2034⟩,⟨(R u56 Z2746 56),(R (R (R Z7075 u16 16) u44 44) u80 80),(R u56 Z2746 56),(R u56 Z2746 56)⟩⟩,⟨⟨Z462,Z4151,(R Z7801 u44 44),Z462⟩,⟨(R u60 Z1420 60),(R Z5107 u103 103),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨Z2188,(R (R Z6309 u16 16) u80 80),Z2188,Z2188⟩,⟨(R u127 Z3044 127),(R (R Z7303 u16 16) u80 80),(R u127 Z3044 127),(R u127 Z3044 127)⟩⟩,⟨⟨(R (R Z590 u16 16) u44 44),Z4495,(R (R Z590 u16 16) u44 44),(R (R Z590 u16 16) u44 44)⟩,⟨(R (R Z1632 u16 16) u64 64),Z5261,(R (R Z1632 u16 16) u64 64),(R (R Z1632 u16 16) u64 64)⟩,⟨(R u109 Z2326 109),(R Z6626 u64 64),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3456,(R (R (R Z7443 u16 16) u64 64) u80 80),Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z141,Z3715,Z7623,Z141⟩,⟨(R u84 Z1018 84),Z4819,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1862,Z5653,Z1862,Z1862⟩,⟨(R u113 Z2549 113),Z6850,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z328,(R Z4016 u102 102),(R Z7729 u64 64),Z328⟩,⟨(R u29 Z1273 29),(R Z4971 u103 103),(R u29 Z1273 29),(R u29 Z1273 29)⟩,⟨(R (R (R Z2077 u102 102) u103 103) u120 120),(R Z6054 u88 88),(R (R (R Z2077 u102 102) u103 103) u120 120),(R (R (R Z2077 u102 102) u103 103) u120 120)⟩,⟨(R u56 Z2850 56),Z7148,(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩,⟨⟨Z503,Z4172,(R (R Z7822 u44 44) u64 64),Z503⟩,⟨(R u29 Z1474 29),Z5132,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2220,(R Z6354 u88 88),Z2220,Z2220⟩,⟨(R u127 Z3243 127),(R Z7370 u44 44),(R u127 Z3243 127),(R u127 Z3243 127)⟩⟩,⟨⟨(R Z617 u80 80),(R Z4560 u103 103),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5298,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R (R Z2381 u102 102) u126 126),Z6734,(R (R Z2381 u102 102) u126 126),(R (R Z2381 u102 102) u126 126)⟩,⟨Z3503,(R (R Z7459 u16 16) u80 80),Z3503,Z3503⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3536,(R (R Z7464 u16 16) u80 80),(R u65 Z19 65)⟩,⟨(R u109 (R u93 Z654 93) 109),Z4572,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1733,(R (R Z5513 u90 90) u103 103),Z1733,Z1733⟩,⟨(R u45 Z2393 45),Z6750,(R u45 Z2393 45),(R u45 Z2393 45)⟩⟩,⟨⟨Z163,Z3733,(R Z7640 u88 88),Z163⟩,⟨(R u84 Z1029 84),(R Z4828 u90 90),(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨Z1867,(R Z5663 u102 102),Z1867,Z1867⟩,⟨(R u113 Z2554 113),Z6857,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z340,Z4027,Z7738,Z340⟩,⟨(R Z1304 u90 90),(R Z4981 u90 90),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨Z2083,(R Z6074 u44 44),Z2083,Z2083⟩,⟨(R (R u56 Z2861 56) u64 64),Z7168,(R (R u56 Z2861 56) u64 64),(R (R u56 Z2861 56) u64 64)⟩⟩,⟨⟨(R Z510 u90 90),(R Z4219 u102 102),(R (R Z7831 u44 44) u64 64),(R Z510 u90 90)⟩,⟨(R u93 Z1485 93),Z5141,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2229,Z6386,Z2229,Z2229⟩,⟨(R u127 (R Z3259 u125 125) 127),(R Z7380 u44 44),(R u127 (R Z3259 u125 125) 127),(R u127 (R Z3259 u125 125) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3589,(R (R Z7480 u16 16) u80 80),(R u1 Z36 1)⟩,⟨(R Z746 u16 16),Z4655,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1783,Z5537,Z1783,Z1783⟩,⟨Z2466,(R (R Z6783 u16 16) u80 80),Z2466,Z2466⟩⟩,⟨⟨(R u84 Z183 84),Z3773,(R Z7662 u88 88),(R u84 Z183 84)⟩,⟨(R u93 (R u86 Z1077 86) 93),Z4852,(R u93 (R u86 Z1077 86) 93),(R u93 (R u86 Z1077 86) 93)⟩,⟨Z1940,(R Z5719 u102 102),Z1940,Z1940⟩,⟨(R u113 Z2603 113),(R Z6877 u64 64),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z366,Z4075,Z7754,Z366⟩,⟨Z1381,(R Z5013 u103 103),Z1381,Z1381⟩,⟨(R Z2157 u44 44),Z6146,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨Z2946,Z7210,Z2946,Z2946⟩⟩,⟨⟨Z543,(R Z4422 u90 90),Z543,Z543⟩,⟨(R u62 (R u29 Z1510 29) 62),Z5178,(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨Z2279,(R Z6478 u88 88),Z2279,Z2279⟩,⟨Z3335,(R (R Z7415 u16 16) u80 80),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3641,Z7533,(R u65 Z68 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4751,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1822,(R Z5587 u90 90),Z1822,Z1822⟩,⟨(R u49 Z2505 49),(R Z6805 u64 64),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z249,Z3861,Z7688,Z249⟩,⟨Z1154,Z4884,Z1154,Z1154⟩,⟨Z1996,(R (R Z5790 u102 102) u103 103),Z1996,Z1996⟩,⟨(R u49 Z2682 49),Z6984,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u1 Z408 1),Z4124,(R (R Z7781 u44 44) u64 64),(R u1 Z408 1)⟩,⟨Z1407,Z5063,Z1407,Z1407⟩,⟨Z2177,Z6242,Z2177,Z2177⟩,⟨Z2999,Z7284,Z2999,Z2999⟩⟩,⟨⟨Z562,(R Z4447 u90 90),Z562,Z562⟩,⟨(R u93 Z1591 93),(R Z5241 u90 90),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u45 Z2306 45),Z6570,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3399,(R (R (R Z7432 u16 16) u80 80) u88 88),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3680,Z7597,(R u65 Z115 65)⟩,⟨(R Z958 u20 20),(R Z4775 u102 102),(R Z958 u20 20),(R Z958 u20 20)⟩,⟨Z1851,(R Z5612 u90 90),Z1851,Z1851⟩,⟨(R u113 Z2521 113),Z6833,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z305,Z3980,Z7710,Z305⟩,⟨(R Z1197 u88 88),Z4927,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2039,Z5994,Z2039,Z2039⟩,⟨(R u56 Z2791 56),(R (R Z7080 u16 16) u80 80),(R u56 Z2791 56),(R u56 Z2791 56)⟩⟩,⟨⟨Z475,(R Z4158 u103 103),Z7806,Z475⟩,⟨(R u60 Z1432 60),(R Z5116 u90 90),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨Z2208,(R (R Z6318 u16 16) u80 80),Z2208,Z2208⟩,⟨(R u60 Z3067 60),Z7311,(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨Z600,(R Z4519 u102 102),Z600,Z600⟩,⟨(R Z1655 u80 80),Z5270,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u62 (R u45 Z2332 45) 62),Z6666,(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,⟨Z3464,(R (R Z7448 u16 16) u80 80),Z3464,Z3464⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3547,(R (R (R Z7468 u16 16) u44 44) u80 80),(R u65 Z23 65)⟩,⟨Z671,(R Z4595 u102 102),Z671,Z671⟩,⟨Z1737,Z5521,Z1737,Z1737⟩,⟨(R u127 (R u109 Z2411 109) 127),Z6756,(R u127 (R u109 Z2411 109) 127),(R u127 (R u109 Z2411 109) 127)⟩⟩,⟨⟨(R Z167 u20 20),Z3739,(R (R Z7645 u44 44) u88 88),(R Z167 u20 20)⟩,⟨(R (R u84 Z1036 84) u88 88),(R Z4832 u90 90),(R (R u84 Z1036 84) u88 88),(R (R u84 Z1036 84) u88 88)⟩,⟨Z1871,(R Z5674 u102 102),Z1871,Z1871⟩,⟨(R u113 Z2558 113),Z6861,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R Z349 u103 103),Z4050,Z7742,(R Z349 u103 103)⟩,⟨Z1323,(R Z4985 u90 90),Z1323,Z1323⟩,⟨(R u109 Z2110 109),(R Z6098 u64 64),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2893,Z7183,Z2893,Z2893⟩⟩,⟨⟨Z519,Z4231,(R Z7839 u64 64),Z519⟩,⟨(R u93 Z1490 93),(R Z5149 u103 103),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2236,Z6418,Z2236,Z2236⟩,⟨(R u127 Z3300 127),(R (R Z7401 u16 16) u80 80),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3614,(R (R Z7484 u16 16) u80 80),(R u1 Z40 1)⟩,⟨Z767,Z4733,Z767,Z767⟩,⟨Z1791,Z5545,Z1791,Z1791⟩,⟨Z2473,(R (R Z6787 u16 16) u80 80),Z2473,Z2473⟩⟩,⟨⟨(R u84 Z187 84),Z3827,(R (R Z7666 u64 64) u88 88),(R u84 Z187 84)⟩,⟨(R u86 Z1131 86),(R Z4860 u103 103),(R u86 Z1131 86),(R u86 Z1131 86)⟩,⟨Z1946,(R Z5727 u103 103),Z1946,Z1946⟩,⟨(R u113 Z2613 113),Z6890,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R Z378 u16 16),(R Z4087 u102 102),(R Z7769 u44 44),(R Z378 u16 16)⟩,⟨Z1385,(R Z5022 u102 102),Z1385,Z1385⟩,⟨Z2161,(R (R Z6173 u16 16) u80 80),Z2161,Z2161⟩,⟨(R u62 (R u60 Z2957 60) 62),Z7248,(R u62 (R u60 Z2957 60) 62),(R u62 (R u60 Z2957 60) 62)⟩⟩,⟨⟨Z547,(R Z4427 u90 90),Z547,Z547⟩,⟨Z1553,Z5225,Z1553,Z1553⟩,⟨(R Z2289 u124 124),Z6498,(R Z2289 u124 124),(R Z2289 u124 124)⟩,⟨Z3352,(R (R Z7419 u16 16) u80 80),Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z87,Z3649,(R Z7563 u64 64),Z87⟩,⟨(R (R Z904 u20 20) u22 22),Z4757,(R (R Z904 u20 20) u22 22),(R (R Z904 u20 20) u22 22)⟩,⟨Z1830,(R Z5591 u90 90),Z1830,Z1830⟩,⟨(R u113 Z2509 113),(R Z6817 u64 64),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z265,Z3873,Z7692,Z265⟩,⟨Z1167,(R Z4908 u90 90),Z1167,Z1167⟩,⟨Z2001,(R Z5802 u102 102),Z2001,Z2001⟩,⟨(R u113 Z2719 113),Z7060,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4139 u90 90),(R Z7786 u64 64),(R u65 Z440 65)⟩,⟨Z1411,Z5067,Z1411,Z1411⟩,⟨Z2181,Z6262,Z2181,Z2181⟩,⟨(R u60 Z3008 60),(R (R Z7296 u16 16) u80 80),(R u60 Z3008 60),(R u60 Z3008 60)⟩⟩,⟨⟨Z567,(R Z4452 u90 90),Z567,Z567⟩,⟨(R u127 (R u93 Z1595 93) 127),(R Z5250 u103 103),(R u127 (R u93 Z1595 93) 127),(R u127 (R u93 Z1595 93) 127)⟩,⟨(R u109 Z2315 109),Z6589,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3424,(R (R Z7436 u16 16) u80 80),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3686,Z7607,(R u65 Z125 65)⟩,⟨(R u84 Z967 84),Z4779,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1855,(R (R Z5620 u90 90) u102 102),Z1855,Z1855⟩,⟨(R u49 Z2526 49),(R Z6841 u44 44),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z314,(R Z3997 u90 90),(R Z7714 u44 44),Z314⟩,⟨(R u56 Z1210 56),Z4931,(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨(R u56 Z2044 56),Z6022,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u127 Z2831 127),(R Z7106 u64 64),(R u127 Z2831 127),(R u127 Z2831 127)⟩⟩,⟨⟨Z484,Z4163,(R Z7811 u64 64),Z484⟩,⟨(R u84 Z1456 84),(R Z5120 u90 90),(R u84 Z1456 84),(R u84 Z1456 84)⟩,⟨(R Z2212 u44 44),(R (R Z6330 u16 16) u80 80),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R (R u60 (R Z3078 u44 44) 60) u64 64),Z7345,(R (R u60 (R Z3078 u44 44) 60) u64 64),(R (R u60 (R Z3078 u44 44) 60) u64 64)⟩⟩,⟨⟨Z607,Z4531,Z607,Z607⟩,⟨Z1659,(R Z5278 u102 102),Z1659,Z1659⟩,⟨(R u45 Z2336 45),(R Z6698 u64 64),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3489,(R (R (R Z7452 u16 16) u64 64) u80 80),Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3564,(R (R (R Z7472 u16 16) u44 44) u80 80),(R u65 Z27 65)⟩,⟨Z715,(R Z4603 u102 102),Z715,Z715⟩,⟨(R Z1759 u102 102),Z5525,(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R u127 (R u109 Z2424 109) 127),(R (R Z6764 u16 16) u80 80),(R u127 (R u109 Z2424 109) 127),(R u127 (R u109 Z2424 109) 127)⟩⟩,⟨⟨(R u84 Z175 84),Z3759,(R Z7652 u88 88),(R u84 Z175 84)⟩,⟨(R (R u84 Z1040 84) u88 88),(R Z4840 u102 102),(R (R u84 Z1040 84) u88 88),(R (R u84 Z1040 84) u88 88)⟩,⟨(R u45 Z1885 45),Z5693,(R u45 Z1885 45),(R u45 Z1885 45)⟩,⟨(R u49 Z2579 49),(R Z6865 u44 44),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z353,Z4055,Z7746,Z353⟩,⟨Z1330,(R Z4994 u103 103),Z1330,Z1330⟩,⟨(R u109 Z2122 109),Z6114,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R Z2916 u61 61),(R (R Z7193 u16 16) u80 80),(R Z2916 u61 61),(R Z2916 u61 61)⟩⟩,⟨⟨Z528,(R Z4370 u90 90),Z528,Z528⟩,⟨(R u93 Z1496 93),(R (R Z5157 u102 102) u103 103),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨Z2240,Z6442,Z2240,Z2240⟩,⟨Z3319,(R (R Z7405 u16 16) u80 80),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3618,(R (R (R Z7488 u16 16) u64 64) u80 80),(R u1 Z44 1)⟩,⟨(R Z774 u80 80),Z4739,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R Z1812 u103 103),(R Z5553 u102 102),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R Z2483 u80 80),(R (R Z6791 u16 16) u80 80),(R Z2483 u80 80),(R Z2483 u80 80)⟩⟩,⟨⟨Z218,Z3833,(R Z7673 u88 88),Z218⟩,⟨(R u86 Z1141 86),(R (R Z4868 u102 102) u103 103),(R u86 Z1141 86),(R u86 Z1141 86)⟩,⟨Z1982,(R (R Z5753 u102 102) u103 103),Z1982,Z1982⟩,⟨(R u113 Z2617 113),(R (R Z6938 u16 16) u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z386,Z4094,Z7773,Z386⟩,⟨Z1392,(R Z5030 u103 103),Z1392,Z1392⟩,⟨Z2166,Z6194,Z2166,Z2166⟩,⟨(R u62 Z2964 62),(R Z7258 u44 44),(R u62 Z2964 62),(R u62 Z2964 62)⟩⟩,⟨⟨Z554,(R (R Z4436 u90 90) u102 102),Z554,Z554⟩,⟨(R u29 Z1564 29),Z5229,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R Z2293 u124 124),(R Z6530 u64 64),(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨Z3372,(R (R (R Z7424 u16 16) u80 80) u88 88),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3665,Z7580,(R u1 Z91 1)⟩,⟨(R Z908 u22 22),Z4761,(R Z908 u22 22),(R Z908 u22 22)⟩,⟨(R Z1839 u44 44),(R (R Z5599 u90 90) u102 102),(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨(R u113 Z2513 113),(R Z6821 u88 88),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u86 Z281 86),Z3877,Z7699,(R u86 Z281 86)⟩,⟨Z1172,(R Z4912 u102 102),Z1172,Z1172⟩,⟨Z2031,Z5954,Z2031,Z2031⟩,⟨(R u56 Z2737 56),(R (R Z7072 u16 16) u80 80),(R u56 Z2737 56),(R u56 Z2737 56)⟩⟩,⟨⟨Z455,Z4146,(R Z7798 u44 44),Z455⟩,⟨Z1416,Z5104,Z1416,Z1416⟩,⟨Z2185,(R (R Z6294 u16 16) u80 80),Z2185,Z2185⟩,⟨(R u127 Z3038 127),(R (R (R Z7300 u16 16) u44 44) u80 80),(R u127 Z3038 127),(R u127 Z3038 127)⟩⟩,⟨⟨(R (R Z587 u16 16) u44 44),(R Z4481 u103 103),(R (R Z587 u16 16) u44 44),(R (R Z587 u16 16) u44 44)⟩,⟨(R (R Z1629 u16 16) u64 64),Z5258,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u109 Z2321 109),Z6609,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3452,(R (R Z7440 u16 16) u80 80),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3708,(R Z7611 u64 64),(R u65 Z129 65)⟩,⟨Z979,Z4816,Z979,Z979⟩,⟨Z1859,(R Z5632 u90 90),Z1859,Z1859⟩,⟨(R u49 Z2530 49),(R Z6847 u64 64),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z320,Z4008,Z7718,Z320⟩,⟨Z1254,Z4968,Z1254,Z1254⟩,⟨(R u56 Z2049 56),Z6038,(R u56 Z2049 56),(R u56 Z2049 56)⟩,⟨(R u56 Z2844 56),Z7120,(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩,⟨⟨Z496,Z4168,(R Z7818 u44 44),Z496⟩,⟨(R u29 Z1470 29),Z5128,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2217,(R (R Z6342 u16 16) u80 80),Z2217,Z2217⟩,⟨(R (R u62 (R Z3182 u61 61) 62) u64 64),Z7353,(R (R u62 (R Z3182 u61 61) 62) u64 64),(R (R u62 (R Z3182 u61 61) 62) u64 64)⟩⟩,⟨⟨(R Z614 u80 80),(R Z4556 u102 102),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5286 u103 103),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u109 Z2356 109),Z6720,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3496,(R (R Z7456 u16 16) u80 80),Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3574,(R (R Z7476 u16 16) u80 80),(R u65 Z31 65)⟩,⟨(R Z721 u80 80),(R Z4628 u103 103),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R Z1763 u102 102),(R Z5533 u102 102),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R Z6779 u16 16) u80 80),(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R (R Z2458 u16 16) u44 44) u64 64)⟩⟩,⟨⟨(R u84 Z179 84),Z3763,(R Z7657 u88 88),(R u84 Z179 84)⟩,⟨(R u29 Z1057 29),Z4844,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1930,Z5711,Z1930,Z1930⟩,⟨(R u49 Z2589 49),Z6872,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z359,(R Z4070 u90 90),(R Z7750 u44 44),Z359⟩,⟨Z1363,(R Z5004 u103 103),Z1363,Z1363⟩,⟨Z2144,Z6130,Z2144,Z2144⟩,⟨(R u113 Z2933 113),(R (R Z7197 u16 16) u80 80),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z536,(R Z4387 u102 102),Z536,Z536⟩,⟨(R u29 Z1503 29),(R Z5166 u103 103),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨Z2272,(R Z6458 u88 88),Z2272,Z2272⟩,⟨Z3325,(R (R (R Z7411 u16 16) u80 80) u88 88),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3633,(R Z7524 u44 44),(R u65 Z64 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z4743 u103 103),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1817 u103 103),(R Z5561 u103 103),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R Z2487 u80 80),(R Z6799 u44 44),(R Z2487 u80 80),(R Z2487 u80 80)⟩⟩,⟨⟨(R u65 Z233 65),Z3855,(R (R Z7681 u64 64) u88 88),(R u65 Z233 65)⟩,⟨(R (R u86 Z1145 86) u88 88),(R Z4876 u103 103),(R (R u86 Z1145 86) u88 88),(R (R u86 Z1145 86) u88 88)⟩,⟨Z1989,(R Z5763 u103 103),Z1989,Z1989⟩,⟨(R u60 (R u56 Z2645 56) 60),(R (R Z6943 u16 16) u80 80),(R u60 (R u56 Z2645 56) 60),(R u60 (R u56 Z2645 56) 60)⟩⟩,⟨⟨(R (R Z403 u80 80) u88 88),Z4103,(R Z7777 u44 44),(R (R Z403 u80 80) u88 88)⟩,⟨Z1396,Z5059,Z1396,Z1396⟩,⟨Z2173,Z6210,Z2173,Z2173⟩,⟨(R (R (R Z2995 u90 90) u124 124) u126 126),Z7270,(R (R (R Z2995 u90 90) u124 124) u126 126),(R (R (R Z2995 u90 90) u124 124) u126 126)⟩⟩,⟨⟨Z558,(R Z4442 u90 90),Z558,Z558⟩,⟨(R u93 Z1581 93),(R Z5237 u90 90),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u45 Z2299 45),Z6546,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3392,(R (R (R Z7428 u16 16) u80 80) u88 88),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3674,Z7589,(R u1 Z101 1)⟩,⟨Z953,(R Z4771 u90 90),Z953,Z953⟩,⟨Z1847,(R Z5603 u90 90),Z1847,Z1847⟩,⟨(R u113 Z2517 113),Z6829,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u86 Z290 86),Z3903,Z7706,(R u86 Z290 86)⟩,⟨Z1187,Z4923,Z1187,Z1187⟩,⟨Z2035,Z5974,Z2035,Z2035⟩,⟨(R u62 (R u56 Z2748 56) 62),(R (R Z7076 u16 16) u80 80),(R u62 (R u56 Z2748 56) 62),(R u62 (R u56 Z2748 56) 62)⟩⟩,⟨⟨Z465,Z4152,(R (R Z7802 u44 44) u64 64),Z465⟩,⟨(R u60 Z1423 60),Z5108,(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨Z2189,(R (R Z6310 u16 16) u80 80),Z2189,Z2189⟩,⟨(R Z3049 u124 124),(R (R Z7304 u16 16) u80 80),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R (R Z591 u16 16) u44 44),Z4496,(R (R Z591 u16 16) u44 44),(R (R Z591 u16 16) u44 44)⟩,⟨Z1639,Z5262,Z1639,Z1639⟩,⟨(R (R u109 Z2328 109) u125 125),(R Z6630 u44 44),(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩,⟨Z3458,(R (R Z7444 u16 16) u80 80),Z3458,Z3458⟩⟩⟩,⟨⟨⟨Z146,Z3716,(R Z7626 u64 64),Z146⟩,⟨(R u84 Z1019 84),Z4820,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1863,(R Z5654 u102 102),Z1863,Z1863⟩,⟨(R u113 Z2550 113),Z6853,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z329,(R Z4019 u103 103),(R Z7731 u64 64),Z329⟩,⟨Z1278,Z4973,Z1278,Z1278⟩,⟨(R (R (R Z2079 u102 102) u103 103) u120 120),Z6058,(R (R (R Z2079 u102 102) u103 103) u120 120),(R (R (R Z2079 u102 102) u103 103) u120 120)⟩,⟨(R u56 Z2852 56),(R Z7154 u44 44),(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨(R Z506 u90 90),(R Z4202 u90 90),(R Z7824 u44 44),(R Z506 u90 90)⟩,⟨(R u29 Z1475 29),Z5133,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨Z2222,Z6358,Z2222,Z2222⟩,⟨(R u127 Z3244 127),Z7371,(R u127 Z3244 127),(R u127 Z3244 127)⟩⟩,⟨⟨Z618,Z4564,Z618,Z618⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5509 u90 90),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2382,Z6735,Z2382,Z2382⟩,⟨Z3505,(R (R (R Z7460 u16 16) u64 64) u80 80),Z3505,Z3505⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3540,(R (R Z7465 u16 16) u80 80),(R u65 Z20 65)⟩,⟨(R u109 (R u93 Z660 93) 109),(R (R Z4589 u102 102) u103 103),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1734,(R Z5514 u90 90),Z1734,Z1734⟩,⟨(R u45 Z2395 45),Z6751,(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨(R Z164 u20 20),Z3735,(R (R Z7642 u64 64) u88 88),(R Z164 u20 20)⟩,⟨(R u84 Z1030 84),(R (R Z4829 u90 90) u102 102),(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨Z1868,(R Z5664 u103 103),Z1868,Z1868⟩,⟨(R u113 Z2555 113),Z6858,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z343,Z4028,Z7739,Z343⟩,⟨Z1317,(R (R Z4982 u90 90) u102 102),Z1317,Z1317⟩,⟨(R u45 Z2084 45),Z6078,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R (R u56 Z2864 56) u64 64),(R Z7169 u64 64),(R (R u56 Z2864 56) u64 64),(R (R u56 Z2864 56) u64 64)⟩⟩,⟨⟨(R Z511 u90 90),(R Z4223 u103 103),(R (R Z7832 u44 44) u64 64),(R Z511 u90 90)⟩,⟨(R u93 Z1486 93),Z5142,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2230,(R Z6402 u88 88),Z2230,Z2230⟩,⟨(R u127 (R Z3260 u125 125) 127),(R Z7391 u64 64),(R u127 (R Z3260 u125 125) 127),(R u127 (R Z3260 u125 125) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3591,(R (R Z7481 u16 16) u80 80),(R u1 Z37 1)⟩,⟨(R Z747 u16 16),Z4656,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1787,(R Z5542 u102 102),Z1787,Z1787⟩,⟨Z2467,(R (R Z6784 u16 16) u80 80),Z2467,Z2467⟩⟩,⟨⟨(R u84 Z184 84),Z3774,(R Z7663 u88 88),(R u84 Z184 84)⟩,⟨(R u93 Z1083 93),Z4853,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1942,(R Z5720 u102 102),Z1942,Z1942⟩,⟨(R u113 Z2604 113),Z6878,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z369,Z4078,(R Z7758 u64 64),Z369⟩,⟨Z1382,Z5014,Z1382,Z1382⟩,⟨(R Z2158 u44 44),Z6154,(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨(R u62 (R u60 Z2947 60) 62),Z7212,(R u62 (R u60 Z2947 60) 62),(R u62 (R u60 Z2947 60) 62)⟩⟩,⟨⟨Z544,(R Z4423 u90 90),Z544,Z544⟩,⟨(R u93 (R u86 Z1528 86) 93),(R Z5222 u90 90),(R u93 (R u86 Z1528 86) 93),(R u93 (R u86 Z1528 86) 93)⟩,⟨Z2281,(R Z6486 u88 88),Z2281,Z2281⟩,⟨Z3337,(R (R (R Z7416 u16 16) u44 44) u80 80),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3642,Z7536,(R u65 Z69 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4754,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1824,(R Z5588 u90 90),Z1824,Z1824⟩,⟨(R u113 Z2506 113),Z6810,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z256,Z3864,Z7689,Z256⟩,⟨Z1155,Z4889,Z1155,Z1155⟩,⟨Z1998,(R (R Z5791 u102 102) u103 103),Z1998,Z1998⟩,⟨(R u113 Z2708 113),Z6987,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u1 Z415 1),Z4134,Z7782,(R u1 Z415 1)⟩,⟨Z1408,(R Z5064 u102 102),Z1408,Z1408⟩,⟨Z2178,(R Z6246 u88 88),Z2178,Z2178⟩,⟨(R u60 Z3002 60),Z7290,(R u60 Z3002 60),(R u60 Z3002 60)⟩⟩,⟨⟨Z563,(R Z4449 u90 90),Z563,Z563⟩,⟨(R u127 (R u93 Z1592 93) 127),(R Z5242 u90 90),(R u127 (R u93 Z1592 93) 127),(R u127 (R u93 Z1592 93) 127)⟩,⟨(R (R u45 Z2312 45) u61 61),(R Z6574 u44 44),(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,⟨Z3417,(R (R (R (R Z7433 u16 16) u64 64) u80 80) u88 88),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3682,(R Z7598 u44 44),(R u65 Z116 65)⟩,⟨(R Z959 u20 20),(R Z4776 u103 103),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1852,(R (R (R Z5617 u90 90) u102 102) u103 103),Z1852,Z1852⟩,⟨Z2522,(R Z6838 u64 64),Z2522,Z2522⟩⟩,⟨⟨Z308,Z3983,(R Z7711 u64 64),Z308⟩,⟨(R Z1198 u88 88),(R Z4928 u102 102),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u56 Z2040 56),Z5998,(R u56 Z2040 56),(R u56 Z2040 56)⟩,⟨(R u56 Z2794 56),(R (R (R Z7081 u16 16) u64 64) u80 80),(R u56 Z2794 56),(R u56 Z2794 56)⟩⟩,⟨⟨Z476,(R Z4159 u103 103),(R Z7807 u64 64),Z476⟩,⟨(R u84 Z1444 84),(R Z5117 u90 90),(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨Z2209,(R (R (R Z6321 u16 16) u44 44) u80 80),Z2209,Z2209⟩,⟨(R (R u60 Z3074 60) u64 64),Z7324,(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨Z601,(R Z4523 u103 103),Z601,Z601⟩,⟨(R (R Z1656 u80 80) u88 88),Z5271,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u45 Z2333 45),(R Z6670 u64 64),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3465,(R (R Z7449 u16 16) u80 80),Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3555,(R (R (R Z7469 u16 16) u44 44) u80 80),(R u65 Z24 65)⟩,⟨(R Z694 u16 16),(R Z4596 u102 102),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1752,Z5522,Z1752,Z1752⟩,⟨(R u109 Z2412 109),Z6759,(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨Z172,Z3741,(R Z7646 u88 88),Z172⟩,⟨(R (R u84 Z1037 84) u88 88),(R Z4833 u90 90),(R (R u84 Z1037 84) u88 88),(R (R u84 Z1037 84) u88 88)⟩,⟨(R u45 Z1873 45),(R Z5675 u102 102),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨Z2575,(R Z6862 u64 64),Z2575,Z2575⟩⟩,⟨⟨(R Z350 u103 103),Z4051,Z7743,(R Z350 u103 103)⟩,⟨Z1327,(R Z4986 u90 90),Z1327,Z1327⟩,⟨(R u109 Z2115 109),Z6102,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u49 Z2895 49),(R (R (R Z7190 u16 16) u80 80) u88 88),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z522,Z4235,(R Z7841 u64 64),Z522⟩,⟨(R u93 Z1491 93),Z5150,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨Z2237,(R Z6422 u44 44),Z2237,Z2237⟩,⟨(R (R (R Z3316 u120 120) u124 124) u126 126),(R (R Z7402 u16 16) u80 80),(R (R (R Z3316 u120 120) u124 124) u126 126),(R (R (R Z3316 u120 120) u124 124) u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3615,(R (R (R Z7485 u16 16) u64 64) u80 80),(R u1 Z41 1)⟩,⟨(R Z771 u80 80),Z4734,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1799,Z5546,Z1799,Z1799⟩,⟨Z2475,(R (R Z6788 u16 16) u80 80),Z2475,Z2475⟩⟩,⟨⟨Z189,Z3829,(R (R Z7667 u44 44) u88 88),Z189⟩,⟨(R u86 Z1138 86),Z4861,(R u86 Z1138 86),(R u86 Z1138 86)⟩,⟨Z1947,Z5732,Z1947,Z1947⟩,⟨(R u113 Z2614 113),(R (R (R Z6934 u16 16) u80 80) u88 88),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R Z379 u16 16),(R Z4088 u102 102),Z7770,(R Z379 u16 16)⟩,⟨Z1388,(R Z5023 u102 102),Z1388,Z1388⟩,⟨(R Z2162 u44 44),(R (R Z6174 u16 16) u80 80),(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R u62 (R u60 Z2958 60) 62),Z7249,(R u62 (R u60 Z2958 60) 62),(R u62 (R u60 Z2958 60) 62)⟩⟩,⟨⟨Z548,(R (R Z4433 u90 90) u102 102),Z548,Z548⟩,⟨(R u29 Z1554 29),(R Z5226 u102 102),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨Z2290,(R Z6506 u44 44),Z2290,Z2290⟩,⟨Z3357,(R (R Z7421 u16 16) u80 80),Z3357,Z3357⟩⟩⟩,⟨⟨⟨Z88,Z3651,(R Z7570 u88 88),Z88⟩,⟨(R (R Z905 u20 20) u22 22),Z4758,(R (R Z905 u20 20) u22 22),(R (R Z905 u20 20) u22 22)⟩,⟨Z1831,(R Z5592 u90 90),Z1831,Z1831⟩,⟨(R u113 Z2510 113),(R Z6818 u88 88),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R Z270 u22 22),Z3874,(R Z7696 u64 64),(R Z270 u22 22)⟩,⟨Z1169,Z4909,Z1169,Z1169⟩,⟨Z2002,(R Z5817 u103 103),Z2002,Z2002⟩,⟨(R u113 Z2726 113),Z7064,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4140 u90 90),(R Z7790 u64 64),(R u65 Z441 65)⟩,⟨Z1412,Z5068,Z1412,Z1412⟩,⟨Z2182,(R Z6266 u44 44),Z2182,Z2182⟩,⟨(R u60 Z3009 60),(R (R Z7297 u16 16) u80 80),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨Z568,Z4470,Z568,Z568⟩,⟨Z1606,Z5251,Z1606,Z1606⟩,⟨(R u109 Z2317 109),Z6594,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3433,(R (R (R Z7437 u16 16) u44 44) u80 80),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3688,Z7608,(R u65 Z126 65)⟩,⟨(R u84 Z968 84),(R Z4813 u90 90),(R u84 Z968 84),(R u84 Z968 84)⟩,⟨Z1856,(R (R Z5625 u90 90) u103 103),Z1856,Z1856⟩,⟨(R u49 Z2527 49),Z6842,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z315,(R Z3998 u90 90),(R Z7715 u44 44),Z315⟩,⟨(R u56 Z1211 56),Z4932,(R u56 Z1211 56),(R u56 Z1211 56)⟩,⟨Z2045,(R Z6026 u64 64),Z2045,Z2045⟩,⟨(R (R Z2836 u103 103) u120 120),(R (R Z7111 u44 44) u88 88),(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨Z486,Z4164,Z7813,Z486⟩,⟨(R (R Z1462 u90 90) u124 124),(R Z5121 u90 90),(R (R Z1462 u90 90) u124 124),(R (R Z1462 u90 90) u124 124)⟩,⟨(R Z2213 u44 44),(R (R Z6334 u16 16) u80 80),(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨(R (R u62 (R Z3179 u61 61) 62) u64 64),(R Z7346 u44 44),(R (R u62 (R Z3179 u61 61) 62) u64 64),(R (R u62 (R Z3179 u61 61) 62) u64 64)⟩⟩,⟨⟨Z611,Z4535,Z611,Z611⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5279 u102 102),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u62 (R u45 Z2337 45) 62),Z6702,(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩,⟨Z3491,(R (R Z7453 u16 16) u80 80),Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3566,(R (R (R (R Z7473 u16 16) u44 44) u64 64) u80 80),(R u65 Z28 65)⟩,⟨(R Z718 u80 80),(R Z4604 u102 102),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R Z1760 u102 102),Z5526,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨Z2435,Z6768,Z2435,Z2435⟩⟩,⟨⟨Z176,Z3760,(R (R Z7653 u44 44) u88 88),Z176⟩,⟨(R (R u84 Z1041 84) u88 88),(R Z4841 u103 103),(R (R u84 Z1041 84) u88 88),(R (R u84 Z1041 84) u88 88)⟩,⟨(R u45 Z1886 45),(R Z5708 u102 102),(R u45 Z1886 45),(R u45 Z1886 45)⟩,⟨(R u49 Z2586 49),(R (R Z6868 u44 44) u64 64),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z354,Z4056,(R Z7747 u64 64),Z354⟩,⟨Z1333,Z4997,Z1333,Z1333⟩,⟨(R u109 Z2128 109),Z6118,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u113 Z2921 113),(R (R Z7194 u16 16) u80 80),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z529,Z4374,Z529,Z529⟩,⟨(R (R u93 Z1499 93) u125 125),(R Z5158 u102 102),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨Z2241,(R Z6446 u64 64),Z2241,Z2241⟩,⟨Z3320,(R (R Z7406 u16 16) u80 80),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3619,Z7492,(R u1 Z45 1)⟩,⟨Z776,Z4740,Z776,Z776⟩,⟨(R Z1813 u103 103),(R Z5554 u102 102),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R Z2484 u80 80),(R (R (R Z6792 u16 16) u64 64) u80 80),(R Z2484 u80 80),(R Z2484 u80 80)⟩⟩,⟨⟨(R u65 Z221 65),Z3840,(R Z7674 u88 88),(R u65 Z221 65)⟩,⟨(R (R u86 Z1142 86) u88 88),(R Z4869 u102 102),(R (R u86 Z1142 86) u88 88),(R (R u86 Z1142 86) u88 88)⟩,⟨Z1983,(R Z5754 u102 102),Z1983,Z1983⟩,⟨Z2628,(R (R (R Z6939 u16 16) u44 44) u80 80),Z2628,Z2628⟩⟩,⟨⟨Z392,Z4095,Z7774,Z392⟩,⟨Z1393,(R Z5031 u103 103),Z1393,Z1393⟩,⟨Z2170,Z6198,Z2170,Z2170⟩,⟨(R u62 Z2965 62),Z7259,(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩,⟨⟨Z555,(R (R Z4438 u90 90) u103 103),Z555,Z555⟩,⟨(R u29 Z1565 29),Z5230,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R Z2294 u124 124),Z6534,(R Z2294 u124 124),(R Z2294 u124 124)⟩,⟨Z3375,(R (R (R Z7425 u16 16) u80 80) u88 88),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3668,(R Z7581 u44 44),(R u1 Z92 1)⟩,⟨(R u86 (R u84 Z921 84) 86),Z4762,(R u86 (R u84 Z921 84) 86),(R u86 (R u84 Z921 84) 86)⟩,⟨(R Z1843 u44 44),(R (R Z5600 u90 90) u103 103),(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨(R u113 Z2514 113),(R (R Z6822 u44 44) u88 88),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z284,Z3878,Z7702,Z284⟩,⟨Z1173,(R Z4913 u103 103),Z1173,Z1173⟩,⟨Z2032,Z5958,Z2032,Z2032⟩,⟨(R u62 Z2742 62),(R (R Z7073 u16 16) u80 80),(R u62 Z2742 62),(R u62 Z2742 62)⟩⟩,⟨⟨Z459,Z4147,(R Z7799 u44 44),Z459⟩,⟨(R u60 Z1417 60),Z5105,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨Z2186,(R (R Z6298 u16 16) u80 80),Z2186,Z2186⟩,⟨(R u127 Z3042 127),(R (R Z7301 u16 16) u80 80),(R u127 Z3042 127),(R u127 Z3042 127)⟩⟩,⟨⟨(R (R Z588 u16 16) u44 44),(R Z4483 u103 103),(R (R Z588 u16 16) u44 44),(R (R Z588 u16 16) u44 44)⟩,⟨(R (R Z1630 u16 16) u64 64),(R Z5259 u102 102),(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R u109 Z2322 109),Z6614,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3454,(R (R Z7441 u16 16) u80 80),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3710,(R Z7612 u44 44),(R u65 Z130 65)⟩,⟨Z988,(R Z4817 u102 102),Z988,Z988⟩,⟨Z1860,(R Z5633 u90 90),Z1860,Z1860⟩,⟨(R u49 Z2531 49),Z6848,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z321,(R Z4013 u102 102),Z7719,Z321⟩,⟨(R u29 Z1255 29),Z4969,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u56 Z2050 56),(R (R Z6042 u16 16) u80 80),(R u56 Z2050 56),(R u56 Z2050 56)⟩,⟨(R u56 Z2846 56),(R Z7145 u44 44),(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨Z498,Z4170,(R Z7820 u44 44),Z498⟩,⟨(R u29 Z1471 29),(R Z5129 u102 102),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨Z2218,(R (R (R Z6346 u16 16) u64 64) u80 80),Z2218,Z2218⟩,⟨(R u62 (R Z3183 u61 61) 62),Z7354,(R u62 (R Z3183 u61 61) 62),(R u62 (R Z3183 u61 61) 62)⟩⟩,⟨⟨Z615,(R Z4558 u103 103),Z615,Z615⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5287 u103 103),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u109 Z2359 109),Z6731,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3498,(R (R Z7457 u16 16) u80 80),Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3575,(R (R Z7477 u16 16) u80 80),(R u65 Z32 65)⟩,⟨Z722,(R Z4631 u103 103),Z722,Z722⟩,⟨Z1765,(R Z5534 u103 103),Z1765,Z1765⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R Z6780 u16 16) u80 80),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨Z180,Z3764,(R (R Z7659 u64 64) u88 88),Z180⟩,⟨(R Z1065 u22 22),Z4849,(R Z1065 u22 22),(R Z1065 u22 22)⟩,⟨Z1931,Z5712,Z1931,Z1931⟩,⟨(R u49 Z2590 49),(R Z6873 u64 64),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z360,(R Z4071 u90 90),(R Z7751 u44 44),Z360⟩,⟨Z1368,Z5005,Z1368,Z1368⟩,⟨Z2145,Z6134,Z2145,Z2145⟩,⟨(R u113 Z2934 113),(R (R Z7198 u16 16) u80 80),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z539,(R Z4392 u103 103),Z539,Z539⟩,⟨(R u62 (R u29 Z1504 29) 62),(R Z5167 u103 103),(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨Z2273,(R Z6462 u88 88),Z2273,Z2273⟩,⟨Z3328,(R (R Z7412 u16 16) u80 80),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3635,Z7525,(R u65 Z65 65)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4744,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1818,Z5566,Z1818,Z1818⟩,⟨(R u49 Z2490 49),Z6801,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3858,(R Z7682 u88 88),(R u65 Z239 65)⟩,⟨(R (R u86 Z1147 86) u88 88),(R Z4877 u103 103),(R (R u86 Z1147 86) u88 88),(R (R u86 Z1147 86) u88 88)⟩,⟨Z1990,Z5769,Z1990,Z1990⟩,⟨(R u84 Z2664 84),(R (R Z6944 u16 16) u80 80),(R u84 Z2664 84),(R u84 Z2664 84)⟩⟩,⟨⟨(R (R Z404 u80 80) u88 88),Z4104,(R Z7778 u44 44),(R (R Z404 u80 80) u88 88)⟩,⟨Z1400,(R Z5060 u90 90),Z1400,Z1400⟩,⟨Z2174,Z6218,Z2174,Z2174⟩,⟨(R (R Z2996 u90 90) u124 124),(R Z7275 u44 44),(R (R Z2996 u90 90) u124 124),(R (R Z2996 u90 90) u124 124)⟩⟩,⟨⟨Z559,(R Z4443 u90 90),Z559,Z559⟩,⟨(R u93 Z1582 93),(R (R Z5238 u90 90) u102 102),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u45 Z2301 45),Z6554,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3393,(R (R (R Z7429 u16 16) u80 80) u88 88),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3675,(R Z7590 u44 44),(R u1 Z102 1)⟩,⟨Z954,Z4772,Z954,Z954⟩,⟨Z1848,(R (R Z5608 u90 90) u102 102),Z1848,Z1848⟩,⟨(R u113 Z2518 113),Z6830,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R Z295 u102 102),Z3974,Z7707,(R Z295 u102 102)⟩,⟨Z1193,(R Z4924 u90 90),Z1193,Z1193⟩,⟨(R u56 Z2036 56),Z5978,(R u56 Z2036 56),(R u56 Z2036 56)⟩,⟨(R u62 Z2751 62),(R (R Z7077 u16 16) u80 80),(R u62 Z2751 62),(R u62 Z2751 62)⟩⟩,⟨⟨Z470,(R Z4154 u102 102),Z7803,Z470⟩,⟨Z1425,Z5109,Z1425,Z1425⟩,⟨Z2203,(R (R Z6313 u16 16) u80 80),Z2203,Z2203⟩,⟨(R u60 Z3054 60),(R (R Z7305 u16 16) u80 80),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨Z593,Z4513,Z593,Z593⟩,⟨Z1645,Z5263,Z1645,Z1645⟩,⟨Z2329,(R Z6638 u44 44),Z2329,Z2329⟩,⟨Z3460,(R (R Z7445 u16 16) u80 80),Z3460,Z3460⟩⟩⟩,⟨⟨⟨Z150,Z3718,(R Z7629 u64 64),Z150⟩,⟨(R u84 Z1023 84),Z4821,(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨Z1864,(R Z5655 u103 103),Z1864,Z1864⟩,⟨(R u113 Z2551 113),Z6854,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z331,(R Z4020 u103 103),Z7733,Z331⟩,⟨(R u93 Z1292 93),Z4974,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R (R (R Z2080 u102 102) u103 103) u120 120),Z6062,(R (R (R Z2080 u102 102) u103 103) u120 120),(R (R (R Z2080 u102 102) u103 103) u120 120)⟩,⟨(R u56 Z2853 56),(R (R Z7157 u44 44) u64 64),(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩,⟨⟨Z507,(R Z4203 u90 90),(R (R Z7826 u44 44) u64 64),Z507⟩,⟨(R u29 Z1477 29),Z5138,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2223,Z6362,Z2223,Z2223⟩,⟨(R u127 Z3245 127),Z7372,(R u127 Z3245 127),(R u127 Z3245 127)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4567,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1712,(R Z5510 u90 90),Z1712,Z1712⟩,⟨(R u45 Z2383 45),Z6737,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3506,(R (R (R Z7461 u16 16) u44 44) u80 80),Z3506,Z3506⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36950 ok36950)
