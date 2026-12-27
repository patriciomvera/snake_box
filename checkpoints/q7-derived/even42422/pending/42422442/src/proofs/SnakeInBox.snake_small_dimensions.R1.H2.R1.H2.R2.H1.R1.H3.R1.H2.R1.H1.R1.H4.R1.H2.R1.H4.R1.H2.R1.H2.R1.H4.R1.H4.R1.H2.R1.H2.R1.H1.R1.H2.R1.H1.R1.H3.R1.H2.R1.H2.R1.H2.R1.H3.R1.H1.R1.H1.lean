import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1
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
private def s25527 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 954868679756505152) (lf 155655) (lf 155655)) (node (lf 3020251147) (lf 7822284274044454305838) (lf 3020251147) (lf 3020251147)) (lf 1744981) (lf 3416479)) (node (node (lf 13490266249) (lf 6420241635954756255760) (lf 13490266249) (lf 13490266249)) (node (lf 93089501971846011145191444) (lf 7527172407557188288576) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (lf 14564384969) (lf 3277139)) (node (node (lf 79724123619464) (lf 7527046288075924013086) (lf 79724123619464) (lf 79724123619464)) (node (lf 16980091053) (lf 118756651761676) (lf 16980091053) (lf 16980091053)) (lf 7047274535) (lf 918841536031588368)) (node (node (lf 157234323775510) (lf 963886879764824148) (lf 157234323775510) (lf 157234323775510)) (node (lf 48933166964745) (lf 1949806) (lf 48933166964745) (lf 48933166964745)) (lf 8389566549) (lf 1135001675037114412))) (node (node (node (lf 7158066364012550996100) (lf 963880277192015939) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 130303739125925) (lf 9298122879135705120814) (lf 130303739125925) (lf 130303739125925)) (lf 121510330671253) (lf 3473693)) (node (node (lf 5167521805) (lf 9297942718657935556624) (lf 5167521805) (lf 5167521805)) (node (lf 101717107957911) (lf 9298077857433082495048) (lf 101717107957911) (lf 101717107957911)) (lf 15101305037) (lf 3318163)) (node (node (lf 10182981059645083369476) (lf 954849988058710046) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 12819292335) (lf 101165002326036) (lf 12819292335) (lf 12819292335)) (lf 15638257865) (lf 819744752982736926)) (node (node (lf 1466531) (lf 918828887084269612) (lf 1466531) (lf 1466531)) (node (lf 1044953874296258756) (lf 118759604551736) (lf 1044953874296258756) (lf 1044953874296258756)) (lf 7986667575) (lf 1008901984982138926))) (node (node (node (lf 13221798021) (lf 963886881576763476) (lf 13221798021) (lf 13221798021)) (node (lf 61026049810471) (lf 1008916274136809524) (lf 61026049810471) (lf 61026049810471)) (lf 12618104419557713788998) (lf 3457325)) (node (node (lf 918828891648401546) (lf 7527136352371890192400) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 1405158271937331252) (lf 135249057988616) (lf 1405158271937331252) (lf 1405158271937331252)) (lf 123709958095064) (lf 3408249)) (node (node (lf 12282224791) (lf 7822320294045380313118) (lf 12282224791) (lf 12282224791)) (node (lf 1613893) (lf 118758262374436) (lf 1613893) (lf 1613893)) (lf 130307900154029) (lf 94569275613228)) (node (node (lf 10847144912192639614982) (lf 9298023798844391161900) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1495237412451287052) (lf 129755526299716) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 7852597305) (lf 116561319460916))) (node (node (node (lf 11208417415) (lf 711647909451644944) (lf 11208417415) (lf 11208417415)) (node (lf 4362444817) (lf 8265006136212335362102) (lf 4362444817) (lf 4362444817)) (lf 1777753) (lf 3408193)) (node (node (lf 96217938927759) (lf 9298122862643030704144) (lf 96217938927759) (lf 96217938927759)) (node (lf 1564843) (lf 90169349013516) (lf 1564843) (lf 1564843)) (lf 8929278100447367282850) (lf 3506559)) (node (node (lf 14563844233) (lf 864786797241565230) (lf 14563844233) (lf 14563844233)) (node (lf 6912925767) (lf 134152767569976) (lf 6912925767) (lf 6912925767)) (lf 16040911023) (lf 783720904101576748)) (node (node (lf 92919941079177) (lf 864786790262145070) (lf 92919941079177) (lf 92919941079177)) (node (lf 7449665551) (lf 135254426697816) (lf 7449665551) (lf 7449665551)) (lf 25636552814) (lf 963877534855512118)))) (node (node (node (node (lf 1204357) (lf 963877535526600768) (lf 1204357) (lf 1204357)) (node (lf 11745452171) (lf 7527172397661583638574) (lf 11745452171) (lf 11745452171)) (lf 48933972254741) (lf 3547567)) (node (node (lf 9814001136676590682123) (lf 7379472327789397770256) (lf 9814001136676590682123) (lf 9814001136676590682123)) (node (lf 93091568025198314593222676) (lf 9298059838636526469184) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (lf 15101272265) (lf 3424597)) (node (node (lf 1543675923) (lf 9297933719155262193694) (lf 1543675923) (lf 1543675923)) (node (lf 4362592303) (lf 91268994875406) (lf 4362592303) (lf 4362592303)) (lf 15638257863) (lf 963849490866397200)) (node (node (lf 122056462221454) (lf 1135024765116842070) (lf 122056462221454) (lf 122056462221454)) (node (lf 57729259970569) (lf 134154915053656) (lf 57729259970569) (lf 57729259970569)) (lf 139104664576213) (lf 107214061076526))) (node (node (node (lf 2483200005) (lf 1135017068199903304) (lf 2483200005) (lf 2483200005)) (node (lf 846771849111306380) (lf 918834384642424884) (lf 846771849111306380) (lf 846771849111306380)) (lf 9003002018649834406036) (lf 3408159)) (node (node (lf 5167751181) (lf 918813493921480720) (lf 5167751181) (lf 5167751181)) (node (lf 135801968320663) (lf 9298167929425630068808) (lf 135801968320663) (lf 135801968320663)) (lf 16980353229) (lf 3490145)) (node (node (lf 1237015) (lf 7379517371482252951582) (lf 1237015) (lf 1237015)) (node (lf 1441187619047702584) (lf 134150351650836) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 1049465172316979368) (lf 900806791725080606)) (node (node (lf 10773348927598900822020) (lf 1135001672419278892) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1044953874296258696) (lf 135252279214136) (lf 1044953874296258696) (lf 1044953874296258696)) (lf 135805928259798) (lf 1135002771931029550))) (node (node (node (lf 1543626759) (lf 1135023667417153620) (lf 1543626759) (lf 1543626759)) (node (lf 105015105872015) (lf 1008918473160097844) (lf 105015105872015) (lf 105015105872015)) (lf 135804250415303) (lf 3391797)) (node (node (lf 1140973575) (lf 9298023783451228373008) (lf 1140973575) (lf 1140973575)) (node (lf 12953526441) (lf 8560172030501967134728) (lf 12953526441) (lf 12953526441)) (lf 1990885) (lf 3219847)) (node (node (lf 14429905047) (lf 7822338308443889827870) (lf 14429905047) (lf 14429905047)) (node (lf 117111747322053) (lf 101166210285606) (lf 117111747322053) (lf 117111747322053)) (lf 16980484301) (lf 11275624500)) (node (node (lf 100616656707719) (lf 9298059827641410191404) (lf 100616656707719) (lf 100616656707719)) (node (lf 130305886871693) (lf 127556637229126) (lf 130305886871693) (lf 130305886871693)) (lf 1693418338862694456) (lf 123156241842228))) (node (node (node (lf 9740205138888510980100) (lf 7822131135164449013776) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 3691421747) (lf 7896107283534492270646) (lf 3691421747) (lf 3691421747)) (lf 6510288983) (lf 3547567)) (node (node (lf 711647915559436422) (lf 92369580359710) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 4362575925) (lf 108861046964236) (lf 4362575925) (lf 4362575925)) (lf 7315693605) (lf 711647910458277904)) (node (node (lf 118757323341960) (lf 116559507521588) (lf 118757323341960) (lf 118757323341960)) (node (lf 118210990497927) (lf 118760409858116) (lf 118210990497927) (lf 118210990497927)) (lf 1958121) (lf 864785690750451747)) (node (node (lf 128104447402121) (lf 963865983540690990) (lf 128104447402121) (lf 128104447402121)) (node (lf 183625824387086) (lf 135256305746036) (lf 183625824387086) (lf 183625824387086)) (lf 210014640652350) (lf 1135007169977434147)))) (node (node (node (node (lf 1204359) (lf 1135012670153392192) (lf 1204359) (lf 1204359)) (node (lf 7315234859) (lf 7822338317239982850094) (lf 7315234859) (lf 7315234859)) (lf 12544182333624451366932) (lf 3178773)) (node (node (lf 11476787339) (lf 9297933711458680799248) (lf 11476787339) (lf 11476787339)) (node (lf 65424767508503) (lf 9298077853035035983936) (lf 65424767508503) (lf 65424767508503)) (lf 1827037) (lf 3424599)) (node (node (lf 14161191059) (lf 7822203200455068467230) (lf 14161191059) (lf 14161191059)) (node (lf 4228309023) (lf 118756785979406) (lf 4228309023) (lf 4228309023)) (lf 16040911015) (lf 1134996725959720976)) (node (node (lf 1335331) (lf 7379481350381815316524) (lf 1335331) (lf 1335331)) (node (lf 128106595147973) (lf 135256305746036) (lf 128106595147973) (lf 128106595147973)) (lf 138554908754132) (lf 864786796906020910))) (node (node (node (lf 10000343173) (lf 954875284275494988) (lf 10000343173) (lf 10000343173)) (node (lf 8707709974640019669132) (lf 1135007169977434164) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 1761367) (lf 3522847)) (node (node (lf 112711552835723) (lf 1134986279256490000) (lf 112711552835723) (lf 112711552835723)) (node (lf 9076626847213796245654) (lf 9298122900026426048596) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 1843297) (lf 3309923)) (node (node (lf 10256632915856606773254) (lf 9297978755151535980574) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 565315) (lf 1228822) (lf 565315) (lf 565315)) (lf 1071986469458493610) (lf 954849988058832926)) (node (node (lf 1026915284316102818) (lf 7896026213243641315372) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 15772262603) (lf 9003056044246666379320) (lf 15772262603) (lf 15772262603)) (lf 135805122822326) (lf 105557411659811))) (node (node (node (lf 4765048839) (lf 1135024762163740739) (lf 4765048839) (lf 4765048839)) (node (lf 1071961176664260774) (lf 1135023662652096564) (lf 1071961176664260774) (lf 1071961176664260774)) (lf 122609976533143) (lf 3408183)) (node (node (lf 2080497675) (lf 9298059812248247402512) (lf 2080497675) (lf 2080497675)) (node (lf 516147) (lf 118756383326216) (lf 516147) (lf 516147)) (lf 1990887) (lf 3441021)) (node (node (lf 118209782210711) (lf 9298113863140357341214) (lf 118209782210711) (lf 118209782210711)) (node (lf 8412670172896167502018) (lf 134151559610406) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 130307497500845) (lf 105564391891008)) (node (node (lf 127005875364007) (lf 9298077842039919706156) (lf 127005875364007) (lf 127005875364007)) (node (lf 1062970472097464516) (lf 8560262136579375169606) (lf 1062970472097464516) (lf 1062970472097464516)) (lf 1711436585663037500) (lf 138551552344116))) (node (node (node (lf 11342520455) (lf 774711504548495376) (lf 11342520455) (lf 11342520455)) (node (lf 1089971177395601554) (lf 8265060179407863906358) (lf 1089971177395601554) (lf 1089971177395601554)) (lf 5973385289) (lf 3375433)) (node (node (lf 783713206178758790) (lf 963862689837924382) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 4094074925) (lf 129751768203276) (lf 4094074925) (lf 4094074925)) (lf 15638241477) (lf 783715955024183312)) (node (node (lf 118759605043336) (lf 963870387090407478) (lf 118759605043336) (lf 118759605043336)) (node (lf 1035937878814244998) (lf 1622086) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 16577896691) (lf 900827139401121836)) (node (node (lf 828755251310133384) (lf 7379517380278345973806) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 7718232147) (lf 9076897090125446414440) (lf 7718232147) (lf 7718232147)) (lf 1843393) (lf 900825483422728227)))) (node (node (node (node (lf 1335435) (lf 918844288233209928) (lf 1335435) (lf 1335435)) (node (lf 7315234853) (lf 7896161322331974303790) (lf 7315234853) (lf 7315234853)) (lf 117112149942421) (lf 3293463)) (node (node (lf 1140957195) (lf 7527055287578597376016) (lf 1140957195) (lf 1140957195)) (node (lf 93696104730989123407855638) (lf 8265105220901695832128) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 1827019) (lf 3391835)) (node (node (lf 3556941843) (lf 819741997224329246) (lf 3556941843) (lf 3556941843)) (node (lf 516127) (lf 108861181181966) (lf 516127) (lf 516127)) (lf 9076870068535266164902) (lf 774708756708950046)) (node (node (lf 417827) (lf 9297942734051098345516) (lf 417827) (lf 417827)) (node (lf 128107668906181) (lf 129753513033766) (lf 128107668906181) (lf 128107668906181)) (lf 2023543) (lf 963865988708352046))) (node (node (node (lf 11074117765) (lf 1135019267223158860) (lf 11074117765) (lf 11074117765)) (node (lf 7449468971) (lf 963875879145439284) (lf 7449468971) (lf 7449468971)) (lf 65426781003847) (lf 3162407)) (node (node (lf 112711552835717) (lf 7896026197850478526480) (lf 112711552835717) (lf 112711552835717)) (node (lf 35737953558581) (lf 101164197019656) (lf 35737953558581) (lf 35737953558581)) (lf 2883681) (lf 3285391)) (node (node (lf 10671546515) (lf 7896071241543333707806) (lf 10671546515) (lf 10671546515)) (node (lf 1614019) (lf 135249997512726) (lf 1614019) (lf 1614019)) (lf 16980484331) (lf 1008913529518686238)) (node (node (lf 1368103) (lf 7527136367765052981292) (lf 1368103) (lf 1368103)) (node (lf 1679437) (lf 7969885260326791331908) (lf 1679437) (lf 1679437)) (lf 7986815065) (lf 112161125400628))) (node (node (node (lf 13355786375) (lf 1135030264486920288) (lf 13355786375) (lf 13355786375)) (node (lf 8781505959233624260750) (lf 7379562420672666271798) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 9076798002144061571222) (lf 3391803)) (node (node (lf 87420906365067) (lf 7896161305839299887120) (lf 87420906365067) (lf 87420906365067)) (node (lf 1564861) (lf 8560262102494514708488) (lf 1564861) (lf 1564861)) (lf 1925315) (lf 3383707)) (node (node (lf 12416376969) (lf 94569274703916) (lf 12416376969) (lf 12416376969)) (node (lf 8412670172895966150788) (lf 118759604551736) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 909419) (lf 123156577386563)) (node (node (lf 8486285992611741450374) (lf 8265105209906579554348) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 8707854107422429315212) (lf 9076897071433748742214) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 16980549869) (lf 900819985864613942))) (node (node (node (lf 13490004101) (lf 954855489643642896) (lf 13490004101) (lf 13490004101)) (node (lf 31339638464533) (lf 9298113876334496874550) (lf 31339638464533) (lf 31339638464533)) (lf 119311441764553) (lf 3490125)) (node (node (lf 1140973577) (lf 774706000816341022) (lf 1140973577) (lf 1140973577)) (node (lf 8389107757) (lf 101164465455116) (lf 8389107757) (lf 8389107757)) (lf 15906676901) (lf 864770297789153296)) (node (node (lf 19059408908) (lf 1008911880922333248) (lf 19059408908) (lf 19059408908)) (node (lf 48933166964805) (lf 135253218738246) (lf 48933166964805) (lf 48933166964805)) (lf 1108019665060905138) (lf 963864889196724268)) (node (node (lf 1044936279962468488) (lf 8264961095818015064110) (lf 1044936279962468488) (lf 1044936279962468488)) (lf 14295916691) (lf 3219847) (lf 918839888039215168))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 954870336271843392) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11745468587) (lf 7896071250339426730030) (lf 11745468587) (lf 11745468587)) (lf 46734814781461) (lf 3449251)) (node (node (lf 7379454313395251101828) (lf 774698304234946576) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 93091568025198314593337380) (lf 7822320312737077985344) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 123709622493385) (lf 3342675)) (node (node (lf 9731948684) (lf 7822194193255813709854) (lf 9731948684) (lf 9731948684)) (node (lf 138551351550124) (lf 127552744914956) (lf 138551351550124) (lf 138551351550124)) (lf 7449927719) (lf 954842291477438480)) (node (node (lf 157234323775502) (lf 1008922876038611028) (lf 157234323775502) (lf 157234323775502)) (node (lf 57729259986953) (lf 1998964) (lf 57729259986953) (lf 57729259986953)) (lf 8389566517) (lf 1135014320024813612))) (node (node (node (lf 4630585349) (lf 963880284506996808) (lf 4630585349) (lf 4630585349)) (node (lf 130304812884133) (lf 9298167915131978907694) (lf 130304812884133) (lf 130304812884133)) (lf 134704470204565) (lf 3490077)) (node (node (lf 42334217707533) (lf 819734300642934800) (lf 42334217707533) (lf 42334217707533)) (node (lf 101717107859607) (lf 8265096218100487585864) (lf 101717107859607) (lf 101717107859607)) (lf 16980386013) (lf 3375457)) (node (node (lf 14295408787) (lf 963857187447668766) (lf 14295408787) (lf 14295408787)) (node (lf 12819292319) (lf 107762072190996) (lf 12819292319) (lf 12819292319)) (lf 15638257833) (lf 864780749256523806)) (node (node (lf 1351717) (lf 954857684640104492) (lf 1351717) (lf 1351717)) (node (lf 972888033719779464) (lf 127555697705016) (lf 972888033719779464) (lf 972888033719779464)) (lf 7986667575) (lf 1008901980485607470))) (node (node (node (lf 7231862348606289805445) (lf 1008922877850550356) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 91277957943849737030778894) (lf 1135017065582231604) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (lf 12618104419557713788950) (lf 3457327)) (node (node (lf 918828891447050372) (lf 7822284257551779889168) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 106115288719529) (lf 7305793433487435923464) (lf 106115288719529) (lf 106115288719529)) (lf 106994141370981130044981282) (lf 3424633)) (node (node (lf 14429708439) (lf 7896107270340352737310) (lf 14429708439) (lf 14429708439)) (node (lf 46734412161093) (lf 129753378816036) (lf 46734412161093) (lf 46734412161093)) (lf 16980484325) (lf 107213927809068)) (node (node (lf 100617059377319) (lf 7822320301741961707564) (lf 100617059377319) (lf 100617059377319)) (node (lf 1495254455082893324) (lf 134153572876356) (lf 1495254455082893324) (lf 1495254455082893324)) (lf 7852466233) (lf 117658683621428))) (node (node (node (lf 13355901063) (lf 6715326490739862650896) (lf 13355901063) (lf 13355901063)) (node (lf 167130062766124) (lf 9298023804341949300790) (lf 167130062766124) (lf 167130062766124)) (lf 53332287348821) (lf 3440961)) (node (node (lf 96217938911371) (lf 9298167898639304491024) (lf 96217938911371) (lf 96217938911371)) (node (lf 1466539) (lf 91268860657676) (lf 1466539) (lf 1466539)) (lf 7047258181) (lf 3539327)) (node (node (lf 14564139157) (lf 1008901985317683246) (lf 14564139157) (lf 14564139157)) (node (lf 5839052807) (lf 135252279214136) (lf 5839052807) (lf 5839052807)) (lf 131407344877742) (lf 94568939159596)) (node (node (lf 128104447402149) (lf 900815587817979950) (lf 128104447402149) (lf 128104447402149)) (node (lf 183625824419910) (lf 134155988795496) (lf 183625824419910) (lf 183625824419910)) (lf 210014640652350) (lf 1008906378532012067)))) (node (node (node (node (lf 1335429) (lf 1008911880586788928) (lf 1335429) (lf 1335429)) (node (lf 1417261) (lf 7896107279136445759534) (lf 1417261) (lf 1417261)) (lf 64327403610133) (lf 3211529)) (node (node (lf 9597722763) (lf 7822194185559232315408) (lf 9597722763) (lf 9597722763)) (node (lf 1499191) (lf 7822338327135587500096) (lf 1499191) (lf 1499191)) (lf 1008925627905638600) (lf 3539285)) (node (node (lf 5570224147) (lf 783713200071098398) (lf 5570224147) (lf 5570224147)) (node (lf 4362592287) (lf 101164599672846) (lf 4362592287) (lf 4362592287)) (lf 15638257831) (lf 1008885487810928656)) (node (node (lf 122058542669974) (lf 1135030262674980960) (lf 122058542669974) (lf 122058542669974)) (node (lf 57730333745161) (lf 134155988795496) (lf 57730333745161) (lf 57730333745161)) (lf 139104664461525) (lf 819750800632234030))) (node (node (node (lf 4630683653) (lf 1135017065582231619) (lf 4630683653) (lf 4630683653)) (node (lf 1062952877763674276) (lf 954863182198259764) (lf 1062952877763674276) (lf 1062952877763674276)) (lf 9002984002601856041108) (lf 3440927)) (node (node (lf 81000834017446539126980612) (lf 954842291477315600) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 7010591510958326464662) (lf 8265096220299510841420) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 15101321431) (lf 3514795)) (node (node (lf 47830836371475) (lf 7822239229252087496734) (lf 47830836371475) (lf 47830836371475)) (node (lf 12953575609) (lf 118757188632596) (lf 12953575609) (lf 12953575609)) (lf 16040960235) (lf 900827138461597726)) (node (node (lf 95119098552453) (lf 7084369473998944649260) (lf 95119098552453) (lf 95119098552453)) (node (lf 1044953874296242312) (lf 8560262128882793775160) (lf 1044953874296242312) (lf 1044953874296242312)) (lf 135805928259766) (lf 1135014320159031342))) (node (node (node (lf 2617368583) (lf 1008923970718318659) (lf 2617368583) (lf 2617368583)) (node (lf 131404458746023) (lf 1135019264605519924) (lf 131404458746023) (lf 131404458746023)) (lf 135804116164807) (lf 3424565)) (node (node (lf 25840603766799) (lf 7822320286348798918672) (lf 25840603766799) (lf 25840603766799)) (node (lf 105565532897448) (lf 108860778528776) (lf 105565532897448) (lf 105565532897448)) (lf 1876163) (lf 3375485)) (node (node (lf 100615985488019) (lf 8265060166213724373022) (lf 100615985488019) (lf 100615985488019)) (node (lf 117111478853765) (lf 1359910) (lf 117111478853765) (lf 117111478853765)) (lf 16980484269) (lf 11274838068)) (node (node (lf 127005875314855) (lf 7822338316140471222316) (lf 127005875314855) (lf 127005875314855)) (node (lf 130306960629957) (lf 129755660517446) (lf 130306960629957) (lf 130306960629957)) (lf 1693418338057388088) (lf 123151745310772))) (node (node (node (lf 1188989884648439812) (lf 7895918111459421437968) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 12282388627) (lf 8265042165009354391606) (lf 12282388627) (lf 12282388627)) (lf 5973401673) (lf 3195205)) (node (node (lf 783705509597364358) (lf 819747501761806366) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 4362575917) (lf 1146892) (lf 4362575917) (lf 4362575917)) (lf 7852564517) (lf 92369916657680)) (node (node (lf 118759605059732) (lf 117659019165748) (lf 118759605059732) (lf 118759605059732)) (node (lf 127008023044231) (lf 127556503011396) (lf 127008023044231) (lf 127008023044231)) (lf 1941737) (lf 864785697394393132)) (node (node (lf 101716168319113) (lf 1008901980485484590) (lf 101716168319113) (lf 101716168319113)) (node (lf 1504262753647902734) (lf 9003056061838852423768) (lf 1504262753647902734) (lf 1504262753647902734)) (lf 2072801) (lf 1135007172595253302)))) (node (node (node (node (lf 1335431) (lf 1135012667535679552) (lf 1335431) (lf 1335431)) (node (lf 24741897609229) (lf 7896125293534955274286) (lf 24741897609229) (lf 24741897609229)) (lf 12544308436063486623764) (lf 3277077)) (node (node (lf 13624270987) (lf 783705503489703952) (lf 13624270987) (lf 13624270987)) (node (lf 65424633258007) (lf 7896161332227578953792) (lf 65424633258007) (lf 65424633258007)) (lf 1810643) (lf 3490135)) (node (node (lf 12013723795) (lf 7895990176750040891422) (lf 12013723795) (lf 12013723795)) (node (lf 516151) (lf 129751902421006) (lf 516151) (lf 516151)) (lf 16577781959) (lf 1134986279256612880)) (node (node (lf 303139) (lf 7822203208151649861676) (lf 303139) (lf 303139)) (node (lf 110514274869385) (lf 8781397866791225835556) (lf 110514274869385) (lf 110514274869385)) (lf 134706416615636) (lf 878307492130979886))) (node (node (node (lf 11074084997) (lf 963882476215304259) (lf 11074084997) (lf 11074084997)) (node (lf 1062952877763625100) (lf 900825483422728244) (lf 1062952877763625100) (lf 1062952877763625100)) (lf 65426915254343) (lf 3178789)) (node (node (lf 95117487743109) (lf 7084369458605781860368) (lf 95117487743109) (lf 95117487743109)) (node (lf 9076653869361651826838) (lf 9298167936022699835476) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 23623114840) (lf 3342691)) (node (node (lf 10256777044239291965458) (lf 7379562407478526738462) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 581699) (lf 118757322850326) (lf 581699) (lf 581699)) (lf 1941613) (lf 963857187447791646)) (node (node (lf 8412490009117514285188) (lf 8264961094718503436332) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 13758980235) (lf 9076843020541638803512) (lf 13758980235) (lf 13758980235)) (lf 7986913385) (lf 105564055535668))) (node (node (node (lf 9597689991) (lf 1135024766928781398) (lf 9597689991) (lf 9597689991)) (node (lf 1071952929991475342) (lf 1008923970718318644) (lf 1071952929991475342) (lf 1071952929991475342)) (lf 135804116066455) (lf 3424567)) (node (node (lf 25840603750407) (lf 7822338300747308433424) (lf 25840603750407) (lf 25840603750407)) (node (lf 516139) (lf 127552476479496) (lf 516139) (lf 516139)) (lf 1892547) (lf 3506557)) (node (node (lf 118209782145159) (lf 8265105202209998159902) (lf 118209782145159) (lf 118209782145159)) (node (lf 7822338331541218279556) (lf 107764488110136) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 139104127393965) (lf 109964250382408)) (node (node (lf 127005338427527) (lf 7896161321232462676012) (lf 127005338427527) (lf 127005338427527)) (node (lf 990904631520952460) (lf 9002983994349209714758) (lf 990904631520952460) (lf 990904631520952460)) (lf 208915598835772) (lf 864791194952532022))) (node (node (node (lf 9731907717) (lf 92368640835600) (lf 9731907717) (lf 9731907717)) (node (lf 31339638579221) (lf 9298077847537477845046) (lf 31339638579221) (lf 31339638579221)) (lf 6510288969) (lf 3375437)) (node (node (lf 1187857) (lf 1008898686111711262) (lf 1187857) (lf 1187857)) (node (lf 499765) (lf 134149814779916) (lf 499765) (lf 499765)) (lf 15638241445) (lf 89619861766160)) (node (node (lf 156134677839884) (lf 1008906383364194358) (lf 156134677839884) (lf 156134677839884)) (node (lf 8486466154191170060422) (lf 118760544075846) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 16443662547) (lf 918828892922937388)) (node (node (lf 1044936279962468516) (lf 7527091332868290822190) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 102158438002440724053245970) (lf 9076897093423981297774) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (lf 16913268928) (lf 900825489529700416)))) (node (node (node (node (lf 1597579) (lf 954873077803057187) (lf 1597579) (lf 1597579)) (node (lf 7315234829) (lf 8265096203806836424750) (lf 7315234829) (lf 7315234829)) (lf 134704738771141) (lf 3375389)) (node (node (lf 3020005387) (lf 7822203192758487072784) (lf 3020005387) (lf 3020005387)) (node (lf 93696104703966975552176150) (lf 9298122889031309770816) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (lf 1728715) (lf 3440987)) (node (node (lf 5704425491) (lf 864777994169122846) (lf 5704425491) (lf 5704425491)) (node (lf 12953575607) (lf 118756785979406) (lf 12953575607) (lf 12953575607)) (lf 1908841) (lf 783715955963707422)) (node (node (lf 1351843) (lf 819749693805723692) (lf 1351843) (lf 1351843)) (node (lf 119310502109321) (lf 9076897053841562697766) (lf 119310502109321) (lf 119310502109321)) (lf 974963) (lf 963865983540813870))) (node (node (node (lf 13221601413) (lf 1135019264605519939) (lf 13221601413) (lf 13221601413)) (node (lf 3154436111) (lf 1008911876090232884) (lf 3154436111) (lf 3154436111)) (lf 47834326425623) (lf 3211559)) (node (node (lf 774698310208405636) (lf 8264961079325340647440) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 3825655861) (lf 1114120) (lf 3825655861) (lf 3825655861)) (lf 23623114840) (lf 3482023)) (node (node (lf 12282159251) (lf 8265006123018195828766) (lf 12282159251) (lf 12282159251)) (node (lf 1630403) (lf 7231952421693516349462) (lf 1630403) (lf 1630403)) (lf 15906726093) (lf 1134996726899245086)) (node (node (lf 10846928735012479320070) (lf 7822284272944942678060) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 59928551710733) (lf 8560181070686570725444) (lf 59928551710733) (lf 59928551710733)) (lf 7986815033) (lf 112155286855732))) (node (node (node (lf 10134610055) (lf 756691608480759824) (lf 10134610055) (lf 10134610055)) (node (lf 4362461229) (lf 7527136373262611120182) (lf 4362461229) (lf 4362461229)) (lf 9076770979996205891734) (lf 3522875)) (node (node (lf 96216999387275) (lf 8265096187314162008080) (lf 96216999387275) (lf 96216999387275)) (node (lf 1548467) (lf 78074720927756) (lf 1548467) (lf 1548467)) (lf 1925283) (lf 3408255)) (node (node (lf 14563860617) (lf 954857690277511212) (lf 14563860617) (lf 14563860617)) (node (lf 1630279) (lf 127555697705016) (lf 1630279) (lf 1630279)) (lf 909415) (lf 123158389915744)) (node (node (lf 8486322021408760414342) (lf 9298122878036193493036) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1062970472097415308) (lf 127557845188696) (lf 1062970472097415308) (lf 1062970472097415308)) (lf 16980549821) (lf 900827140072210486))) (node (node (node (lf 11342585993) (lf 963862688898400272) (lf 11342585993) (lf 11342585993)) (node (lf 64325255864357) (lf 8265105215404137693238) (lf 64325255864357) (lf 64325255864357)) (lf 14564384981) (lf 3359055)) (node (node (lf 1140957193) (lf 6715389548831227346974) (lf 1140957193) (lf 1140957193)) (node (lf 1024061) (lf 8707691942095406694412) (lf 1024061) (lf 1024061)) (lf 16443547845) (lf 878307490117713936)) (node (node (lf 156134677839884) (lf 1135012670488936512) (lf 156134677839884) (lf 156134677839884)) (node (lf 57729259987013) (lf 1769560) (lf 57729259987013) (lf 57729259987013)) (lf 2007157) (lf 1008900880973791267)) (node (node (lf 1044936279962452104) (lf 9297978763947629002798) (lf 1044936279962452104) (lf 1044936279962452104)) (lf 16309215443) (lf 3260675) (lf 918839882200670272))))) (node (node (node (node (node (lf 1106053) (lf 963875884313002048) (lf 1106053) (lf 1106053)) (node (lf 11611234443) (lf 8265006131814288850990) (lf 11611234443) (lf 11611234443)) (lf 64327135158293) (lf 3482023)) (node (node (lf 1138699) (lf 6715389541134645952528) (lf 1138699) (lf 1138699)) (node (lf 93091568025198314593337364) (lf 7896107289032050409536) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 15101272277) (lf 3375445)) (node (node (lf 9731948680) (lf 7895981169550786134046) (lf 9731948680) (lf 9731948680)) (node (lf 1564735) (lf 129751768203276) (lf 1564735) (lf 1564735)) (lf 6912794663) (lf 954870333050617872)) (node (node (lf 1288063580368977934) (lf 1135023665605214292) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 57730333745221) (lf 2015350) (lf 57730333745221) (lf 57730333745221)) (lf 7852433461) (lf 95661001654307))) (node (node (node (lf 1409392645) (lf 1008916274136809507) (lf 1409392645) (lf 1409392645)) (node (lf 130303739076749) (lf 864791188308672564) (lf 130303739076749) (lf 130303739076749)) (lf 9003002018649834406084) (lf 3522845)) (node (node (lf 3020005381) (lf 864770297587728400) (lf 3020005381) (lf 3020005381)) (node (lf 135802102669479) (lf 9298113886230101524552) (lf 135802102669479) (lf 135802102669479)) (lf 14832804045) (lf 3408225)) (node (node (lf 14295408773) (lf 1008893184392462366) (lf 14295408773) (lf 14295408773)) (node (lf 12819226783) (lf 1212436) (lf 12819226783) (lf 12819226783)) (lf 15638241449) (lf 864777994370547742)) (node (node (lf 10773132750418740527108) (lf 963864884029063212) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 1044945627757707400) (lf 129754720993336) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 135805995245751) (lf 1008913530592428078))) (node (node (node (lf 2617319431) (lf 1135023665269669972) (lf 2617319431) (lf 2617319431)) (node (lf 96218744414351) (lf 954875276826345524) (lf 96218744414351) (lf 96218744414351)) (lf 12618104419557713690646) (lf 3178801)) (node (node (lf 918828891648401540) (lf 7896071233846752313360) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 12953526455) (lf 107761266884616) (lf 12953526455) (lf 12953526455)) (lf 1892581) (lf 3449251)) (node (node (lf 12282159239) (lf 8265042151815214858270) (lf 12282159239) (lf 12282159239)) (node (lf 97926681115941660810297348) (lf 134151425392676) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 15906676941) (lf 95668787241006)) (node (node (lf 96218610196615) (lf 7896107278036934131756) (lf 96218610196615) (lf 96218610196615)) (node (lf 130305886871749) (lf 8560262135479863541828) (lf 130305886871749) (lf 130305886871749)) (lf 7047159865) (lf 117653516083252))) (node (node (node (lf 13356032135) (lf 7084261372214724771856) (lf 13356032135) (lf 13356032135)) (node (lf 167130062766096) (lf 7527172402059630149686) (lf 167130062766096) (lf 167130062766096)) (lf 5973401685) (lf 3506497)) (node (node (lf 96217938911367) (lf 774711505488019486) (lf 96217938911367) (lf 96217938911367)) (node (lf 104466222563498) (lf 101164465455116) (lf 104466222563498) (lf 104466222563498)) (lf 7047258149) (lf 10939293748)) (node (node (lf 14564139145) (lf 105564391079988) (lf 14564139145) (lf 14564139145)) (node (lf 98531217821732469624815622) (lf 108864805060676) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 16040960233) (lf 107213926858796)) (node (node (lf 101716168335497) (lf 918829986595897390) (lf 101716168335497) (lf 101716168335497)) (node (lf 183623408467982) (lf 135255500439656) (lf 183623408467982) (lf 183623408467982)) (lf 25636552766) (lf 1008906378532118582)))) (node (node (node (node (lf 1597573) (lf 1008911876090257472) (lf 1597573) (lf 1597573)) (node (lf 3020251173) (lf 8265042160611307880494) (lf 3020251173) (lf 3020251173)) (lf 64327135043605) (lf 3358987)) (node (node (lf 11476770955) (lf 7895981161854204739600) (lf 11476770955) (lf 11476770955)) (node (lf 65424767508531) (lf 7896125303430559924288) (lf 65424767508531) (lf 65424767508531)) (lf 680011) (lf 3359063)) (node (node (lf 10134659219) (lf 7084333437505344225310) (lf 10134659219) (lf 10134659219)) (node (lf 532543) (lf 108861181181966) (lf 532543) (lf 532543)) (lf 16577847527) (lf 1008885487811190800)) (node (node (lf 122058542669966) (lf 783720896652492844) (lf 122058542669966) (lf 122058542669966)) (node (lf 12101460469257547055112) (lf 134156257230956) (lf 12101460469257547055112) (lf 12101460469257547055112)) (lf 1135041812513980628) (lf 819750794189783086))) (node (node (node (lf 4630814725) (lf 1135017070347386952) (lf 4630814725) (lf 4630814725)) (node (lf 1062944631225090188) (lf 963870381587218484) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 9003002017000365523092) (lf 3473695)) (node (node (lf 95117487743115) (lf 963849490866274320) (lf 95117487743115) (lf 95117487743115)) (node (lf 9076653869361651925158) (lf 8265105227498765598796) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 15101321375) (lf 3539297)) (node (node (lf 30238650327047) (lf 7896026205547059920926) (lf 30238650327047) (lf 30238650327047)) (node (lf 12953559225) (lf 101165136543766) (lf 12953559225) (lf 12953559225)) (lf 15906726091) (lf 918821190502998046)) (node (node (lf 125905692598437) (lf 7379517379178834346028) (lf 125905692598437) (lf 125905692598437)) (node (lf 1663051) (lf 9002983986652628320312) (lf 1663051) (lf 1663051)) (lf 135805928128694) (lf 100066497314868))) (node (node (node (lf 2617434119) (lf 1008923977362178134) (lf 2617434119) (lf 2617434119)) (node (lf 131403384938639) (lf 963886874261880884) (lf 131403384938639) (lf 131403384938639)) (lf 118211661586583) (lf 3522869)) (node (node (lf 2080514063) (lf 7896107262643771342864) (lf 2080514063) (lf 2080514063)) (node (lf 516157) (lf 7969885227341442498568) (lf 516157) (lf 516157)) (lf 1876131) (lf 3391869)) (node (node (lf 118209782145171) (lf 9298077834343338311710) (lf 118209782145171) (lf 118209782145171)) (node (lf 125908377247941) (lf 129753513033766) (lf 125908377247941) (lf 125908377247941)) (lf 15906480301) (lf 13087604788)) (node (node (lf 127004935774343) (lf 7896125292435443646508) (lf 127004935774343) (lf 127004935774343)) (node (lf 121509793800333) (lf 134153707094086) (lf 121509793800333) (lf 121509793800333)) (lf 1693417238545760312) (lf 123158389325876))) (node (node (node (lf 9731907719) (lf 8264852992934283558928) (lf 9731907719) (lf 9731907719)) (node (lf 16308953267) (lf 9298059833138968330294) (lf 16308953267) (lf 16308953267)) (lf 53332287332425) (lf 3293509)) (node (node (lf 783713206245908618) (lf 864783498035593246) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 532541) (lf 118756651761676) (lf 532541) (lf 532541)) (lf 6778560549) (lf 774708755769425936)) (node (node (lf 972878684649324680) (lf 123156577386548) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 1035945575462789314) (lf 134153572876356) (lf 1035945575462789314) (lf 1035945575462789314)) (lf 15973843176) (lf 878307491996762156)) (node (node (lf 128104447385737) (lf 1135002771930906670) (lf 128104447385737) (lf 128104447385737)) (node (lf 1728595) (lf 9076843038133824847960) (lf 1728595) (lf 1728595)) (lf 2072769) (lf 1135007169977540662)))) (node (node (node (node (lf 1597575) (lf 1135014321366990912) (lf 1597575) (lf 1597575)) (node (lf 59926403964941) (lf 8265060175009817395246) (lf 59926403964941) (lf 59926403964941)) (lf 12544308434414017740820) (lf 3211543)) (node (node (lf 909820592747806859) (lf 7084333429808762830864) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 93694038668630720082395158) (lf 8265096213702441074752) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (lf 1810635) (lf 3211609)) (node (node (lf 945853788350218387) (lf 8264925058224903012382) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 4228243487) (lf 130851414065166) (lf 4228243487) (lf 4228243487)) (lf 16577781927) (lf 1135014318145765392)) (node (node (lf 319523) (lf 7895990184446622285868) (lf 319523) (lf 319523)) (node (lf 119310502125705) (lf 8707691955289546227748) (lf 119310502125705) (lf 119310502125705)) (lf 1135041812513980628) (lf 918829992434565166))) (node (node (node (lf 13221568645) (lf 1008918477656555596) (lf 13221568645) (lf 13221568645)) (node (lf 1433647) (lf 918839882200645684) (lf 1433647) (lf 1433647)) (lf 48934106488855) (lf 3195173)) (node (node (lf 112709673787525) (lf 7379517363785671557136) (lf 112709673787525) (lf 112709673787525)) (node (lf 9076653868811560468630) (lf 9298167937122211463254) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 23623114840) (lf 3211625)) (node (node (lf 10256777044238822162438) (lf 7527136360068471586846) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 614467) (lf 127553416003606) (lf 614467) (lf 614467)) (lf 68726792233005) (lf 963877533244899358)) (node (node (lf 1026913085091496068) (lf 9297978762848117375020) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 15772246155) (lf 9076897063737167347768) (lf 15772246155) (lf 15772246155)) (lf 7986913369) (lf 109962102112308))) (node (node (node (lf 10134560903) (lf 1135030262339436640) (lf 10134560903) (lf 10134560903)) (node (lf 1071961176664260750) (lf 1135024762163740724) (lf 1071961176664260750) (lf 1071961176664260750)) (lf 9076798002144061571270) (lf 3277113)) (node (node (lf 2080497671) (lf 7896125277042280857616) (lf 2080497671) (lf 2080497671)) (node (lf 417835) (lf 129751499767816) (lf 417835) (lf 417835)) (lf 1892515) (lf 3539325)) (node (node (lf 10134659209) (lf 9298122870339612098590) (lf 10134659209) (lf 10134659209)) (node (lf 8412634141899923931268) (lf 108863999754296) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 9298226494919463764140) (lf 112163273637964)) (node (node (lf 6715398561535624495238) (lf 8265096202707324796972) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1062962225558880396) (lf 9076770970644182138950) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 208915598770236) (lf 878307492667850806))) (node (node (node (lf 92918464454789) (lf 819747500822282256) (lf 92918464454789) (lf 92918464454789)) (node (lf 64324987412517) (lf 7896161326730020814902) (lf 64324987412517) (lf 64324987412517)) (lf 12691792317210438565960) (lf 3391821)) (node (node (lf 9346855575561) (lf 1134999475678314526) (lf 9346855575561) (lf 9346855575561)) (node (lf 8389107765) (lf 6789140486433576091660) (lf 8389107765) (lf 8389107765)) (lf 16443613413) (lf 819744752043212816)) (node (node (lf 19059081228) (lf 954868685393788992) (lf 19059081228) (lf 19059081228)) (node (lf 1035945575395639430) (lf 127556637229126) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 16443662515) (lf 918841537910636588)) (node (node (lf 1044928033423917192) (lf 7822239238048180518958) (lf 1044928033423917192) (lf 1044928033423917192)) (lf 14430150867) (lf 3162371) (lf 900825483422752832)))) (node (node (node (node (lf 1335443) (lf 954873077803057219) (lf 1335443) (lf 1335443)) (node (lf 59926403915789) (lf 9298113871936450363438) (lf 59926403915789) (lf 59926403915789)) (lf 119311307415701) (lf 3391773)) (node (node (lf 5167489035) (lf 7895990169053459496976) (lf 5167489035) (lf 5167489035)) (node (lf 93696104730989123407757334) (lf 9298167925027583557696) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 122060556353738) (lf 3490139)) (node (node (lf 3556941829) (lf 900806791724957726) (lf 3556941829) (lf 3556941829)) (node (lf 12953575599) (lf 129751902421006) (lf 12953575599) (lf 12953575599)) (lf 7047258185) (lf 89620801290270)) (node (node (lf 1368227) (lf 864785690750517292) (lf 1368227) (lf 1368227)) (node (lf 128106595131529) (lf 107764488110136) (lf 128106595131529) (lf 128106595131529)) (lf 974935) (lf 963877534318641198))) (node (node (node (lf 11074183301) (lf 1135019269370642508) (lf 11074183301) (lf 11074183301)) (node (lf 7449468967) (lf 1135012667535654964) (lf 7449468967) (lf 7449468967)) (lf 65426781003799) (lf 3260711)) (node (node (lf 918813498284261508) (lf 9297978747454954586128) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 4362543159) (lf 118756383326216) (lf 4362543159) (lf 4362543159)) (lf 15101321433) (lf 3252619)) (node (node (lf 14429642899) (lf 9298023791147809767454) (lf 14429642899) (lf 14429642899)) (node (lf 1663171) (lf 101166076067876) (lf 1663171) (lf 1663171)) (lf 15906726061) (lf 1134993975838007326)) (node (node (lf 10847144912193109418018) (lf 7896071249239915102252) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 59928551661581) (lf 118760409858116) (lf 59928551661581) (lf 59928551661581)) (lf 7986683961) (lf 116553870114851))) (node (node (node (lf 11208351879) (lf 6346391609265000529936) (lf 11208351879) (lf 11208351879)) (node (lf 3154485265) (lf 7822284278442500816950) (lf 3154485265) (lf 3154485265)) (lf 9076798002144061472918) (lf 3350935)) (node (node (lf 87420906365063) (lf 9298113855443775946768) (lf 87420906365063) (lf 87420906365063)) (node (lf 1548459) (lf 81373255860236) (lf 1548459) (lf 1548459)) (lf 1990851) (lf 3441023)) (node (node (lf 14564139159) (lf 963864889532268588) (lf 14564139159) (lf 14564139159)) (node (lf 5839069255) (lf 129754720993336) (lf 5839069255) (lf 5839069255)) (lf 909359) (lf 138549740724348)) (node (node (lf 8486322024707295297670) (lf 9298167914032467279916) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 7449698375) (lf 129756868477016) (lf 7449698375) (lf 7449698375)) (lf 139104664527037) (lf 963870386754863158))) (node (node (node (lf 13490069641) (lf 1008898685172187152) (lf 13490069641) (lf 13490069641)) (node (lf 64325255864341) (lf 9298122883533751631926) (lf 64325255864341) (lf 64325255864341)) (lf 123709622509769) (lf 3408207)) (node (node (lf 79724190736521) (lf 7084324430306089467934) (lf 79724190736521) (lf 79724190736521)) (node (lf 12953559213) (lf 107761535320076) (lf 12953559213) (lf 12953559213)) (lf 16443547813) (lf 918813493921341456)) (node (node (lf 1302559) (lf 1135017068535447624) (lf 1302559) (lf 1302559)) (node (lf 40136939708425) (lf 1900648) (lf 40136939708425) (lf 40136939708425)) (lf 8389566579) (lf 1008900885470511148)) (node (node (lf 1400875) (lf 7379562416274619760686) (lf 1400875) (lf 1400875)) (lf 14430134419) (lf 3293443) (lf 918841539252813888))))) (node (node (node (node (node (lf 1138821) (lf 963875879145463872) (lf 1138821) (lf 1138821)) (node (lf 15772000427) (lf 9298023799943902789678) (lf 15772000427) (lf 15772000427)) (lf 64327403610181) (lf 3514795)) (node (node (lf 1006739467) (lf 7084324422609508073488) (lf 1006739467) (lf 1006739467)) (node (lf 93091568025196665124454420) (lf 8265042170506912530496) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (lf 14564368585) (lf 3391829)) (node (node (lf 9731932296) (lf 8264916051025648255006) (lf 9731932296) (lf 9731932296)) (node (lf 4362592311) (lf 90169483231246) (lf 4362592311) (lf 4362592311)) (lf 16577798375) (lf 963849490866135056)) (node (node (lf 104464276177038) (lf 1008923975550238806) (lf 104464276177038) (lf 104464276177038)) (node (lf 48933166948361) (lf 127557845188696) (lf 48933166948361) (lf 48933166948361)) (lf 68727329169461) (lf 95668450787374))) (node (node (node (lf 2483134469) (lf 1008916280780783688) (lf 2483134469) (lf 2483134469)) (node (lf 130304812884109) (lf 900819985864507444) (lf 130304812884109) (lf 130304812884109)) (lf 8117540287063797563540) (lf 3359007)) (node (node (lf 5167489029) (lf 900799095143563280) (lf 5167489029) (lf 5167489029)) (node (lf 135802102669463) (lf 8265105225299742343240) (lf 135802102669463) (lf 135802102669463)) (lf 16980353237) (lf 3440993)) (node (node (lf 116558232961156) (lf 1134993975837884446) (lf 116558232961156) (lf 116558232961156)) (node (lf 1581121) (lf 118757188632596) (lf 1581121) (lf 1581121)) (lf 15638012073) (lf 878307491057238046)) (node (node (lf 10773348923200854310916) (lf 1008900880973856812) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 8560262138234951729288) (lf 134152767569976) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 135805189939383) (lf 1135002774548742190))) (node (node (node (lf 4764803079) (lf 1135023662652096579) (lf 4764803079) (lf 4764803079)) (node (lf 131403384971431) (lf 963882476215304244) (lf 131403384971431) (lf 131403384971431)) (lf 12618104419007622332438) (lf 3375413)) (node (node (lf 1171471) (lf 8265006115321614434320) (lf 1171471) (lf 1171471)) (node (lf 12416639145) (lf 7969876220142187741192) (lf 12416639145) (lf 12416639145)) (lf 1925349) (lf 3187075)) (node (node (lf 14429642887) (lf 9298059819944828796958) (lf 14429642887) (lf 14429642887)) (node (lf 97926681115943859833552900) (lf 135250937036836) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 15906676909) (lf 11274715171)) (node (node (lf 127005338443943) (lf 8265042159511796252716) (lf 127005338443943) (lf 127005338443943)) (node (lf 112713566560397) (lf 118760544075846) (lf 112713566560397) (lf 112713566560397)) (lf 1693418338862825560) (lf 117660831105076))) (node (node (node (lf 1122313) (lf 7379409277394614468624) (lf 1122313) (lf 1122313)) (node (lf 1466419) (lf 7822320307239519846454) (lf 1466419) (lf 1466419)) (lf 53332287348809) (lf 3522881)) (node (node (lf 6420178585566483398790) (lf 783718704742776862) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 1548349) (lf 107761535320076) (lf 1548349) (lf 1548349)) (lf 7315693637) (lf 734173610343907344)) (node (node (lf 101165137297544) (lf 109962437656628) (lf 101165137297544) (lf 101165137297544)) (node (lf 127008023060679) (lf 1605700) (lf 127008023060679) (lf 127008023060679)) (lf 1958125) (lf 819749701120606252)) (node (node (lf 128105521160359) (lf 954858784151732270) (lf 128105521160359) (lf 128105521160359)) (node (lf 183625824419854) (lf 130857722298476) (lf 183625824419854) (lf 183625824419854)) (lf 25636487230) (lf 1008913531129298998)))) (node (node (node (node (lf 1138823) (lf 1008913531800387648) (lf 1138823) (lf 1138823)) (node (lf 3020251149) (lf 9298059828740921819182) (lf 3020251149) (lf 3020251149)) (lf 12544308436063486623812) (lf 3178765)) (node (node (lf 13624254603) (lf 8264916043329066860560) (lf 13624254603) (lf 13624254603)) (node (lf 31339772698647) (lf 8265060184905422045248) (lf 31339772698647) (lf 31339772698647)) (lf 23220338762) (lf 3408215)) (node (node (lf 12013707411) (lf 7379481342685233922078) (lf 12013707411) (lf 12013707411)) (node (lf 4228309039) (lf 1163278) (lf 4228309039) (lf 4228309039)) (lf 16040911047) (lf 1134986279256350736)) (node (node (lf 999903581552427150) (lf 7084333445201925619756) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 119310502125765) (lf 135255768875116) (lf 119310502125765) (lf 119310502125765)) (lf 138554908754148) (lf 864786790262095907))) (node (node (node (lf 9463472261) (lf 954875276826345539) (lf 9463472261) (lf 9463472261)) (node (lf 1062952877763674252) (lf 1008906378532012084) (lf 1062952877763674252) (lf 1062952877763674252)) (lf 9003002018649834291348) (lf 3490079)) (node (node (lf 112709673787531) (lf 1008885487811067920) (lf 112709673787531) (lf 112709673787531)) (node (lf 9076653869361651925142) (lf 9298167931624653324364) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 14967038111) (lf 3228003)) (node (node (lf 47832447049751) (lf 8264961087021922041886) (lf 47832447049751) (lf 47832447049751)) (node (lf 106115624304824) (lf 108861718052886) (lf 106115624304824) (lf 106115624304824)) (lf 16040943819) (lf 954852741804097566)) (node (node (lf 774711505958748292) (lf 7822239236948668891180) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 630859) (lf 9076770962947600744504) (lf 630859) (lf 630859)) (lf 1112522164304265398) (lf 107214597963828))) (node (node (node (lf 4764917767) (lf 1135024764781297750) (lf 4764917767) (lf 4764917767)) (node (lf 855780147877691534) (lf 1008922871206674484) (lf 855780147877691534) (lf 855780147877691534)) (lf 135804653068487) (lf 3359031)) (node (node (lf 3154255887) (lf 8265042144118633463824) (lf 3154255887) (lf 3154255887)) (node (lf 499763) (lf 8560181037701221892104) (lf 499763) (lf 499763)) (lf 1925351) (lf 3416479)) (node (node (lf 100615985488007) (lf 8265096195010743402526) (lf 100615985488007) (lf 100615985488007)) (node (lf 117111747289221) (lf 130853024677926) (lf 117111747289221) (lf 117111747289221)) (lf 139104127590573) (lf 100066833752118)) (node (node (lf 100617059360903) (lf 8265060173910305767468) (lf 100617059360903) (lf 100617059360903)) (node (lf 130305886822541) (lf 135253218738246) (lf 130305886822541) (lf 130305886822541)) (lf 2072701) (lf 138549404860468))) (node (node (node (lf 92918464454791) (lf 9297870661063897497616) (lf 92918464454791) (lf 92918464454791)) (node (lf 16308920467) (lf 7896125297933001785398) (lf 16308920467) (lf 16308920467)) (lf 6510288981) (lf 3342663)) (node (node (lf 783713206245908614) (lf 954855490583167006) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 8389140541) (lf 127552744914956) (lf 8389140541) (lf 8389140541)) (lf 16443580645) (lf 878296495001272336)) (node (node (lf 118759605059720) (lf 138549740404788) (lf 118759605059720) (lf 118759605059720)) (node (lf 963880284776317062) (lf 135253084520516) (lf 963880284776317062) (lf 963880284776317062)) (lf 7986896979) (lf 900814488306286627)) (node (node (lf 128105521160329) (lf 7084369475098456277038) (lf 128105521160329) (lf 128105521160329)) (node (lf 5839167571) (lf 9076897081329353392216) (lf 5839167571) (lf 5839167571)) (lf 16980385985) (lf 1135014320695902262)))) (node (node (node (node (lf 1204363) (lf 918844280247222339) (lf 1204363) (lf 1204363)) (node (lf 3020201997) (lf 9298077843139431333934) (lf 3020201997) (lf 3020201997)) (lf 12544308436063486509076) (lf 3277079)) (node (node (lf 1155085) (lf 7379481334988652527632) (lf 1155085) (lf 1155085)) (node (lf 93696104730989123407855654) (lf 9298113881832055013440) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 1827027) (lf 3359067)) (node (node (lf 1220629) (lf 9297942726354516951070) (lf 1220629) (lf 1220629)) (node (lf 516143) (lf 134149948997646) (lf 516143) (lf 516143)) (lf 15503777959) (lf 92369916772382)) (node (node (lf 352291) (lf 8264925065921484406828) (lf 352291) (lf 352291)) (node (lf 128106595147913) (lf 118758396592166) (lf 128106595147913) (lf 128106595147913)) (lf 138554908639444) (lf 954858784151855150))) (node (node (node (lf 10000375941) (lf 1008918479804039244) (lf 10000375941) (lf 10000375941)) (node (lf 3154468903) (lf 954868679756480564) (lf 3154468903) (lf 3154468903)) (lf 65426915254295) (lf 3309861)) (node (node (lf 112711552868493) (lf 7822239221555506102288) (lf 112711552868493) (lf 112711552868493)) (node (lf 1515577) (lf 76974940848136) (lf 1515577) (lf 1515577)) (lf 23623114840) (lf 3244397)) (node (node (lf 10256777044239291965446) (lf 7822284265248361283614) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 680003) (lf 134150485868566) (lf 680003) (lf 680003)) (lf 13429720636300764741676) (lf 1008893184392585246)) (node (node (lf 1026915284114751620) (lf 7379562415175108132908) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1053954476615417994) (lf 108864805060676) (lf 1053954476615417994) (lf 1053954476615417994)) (lf 7986913337) (lf 109964249595956))) (node (node (node (lf 11208302727) (lf 1135030259721961539) (lf 11208302727) (lf 11208302727)) (node (lf 1071961176664227982) (lf 1135030259721961524) (lf 1071961176664227982) (lf 1071961176664227982)) (lf 8191327264458147414166) (lf 3359035)) (node (node (lf 3154370575) (lf 9298077826646756917264) (lf 3154370575) (lf 3154370575)) (node (lf 1414164371881738282) (lf 134149546344456) (lf 1414164371881738282) (lf 1414164371881738282)) (lf 1990891) (lf 3359103)) (node (node (lf 14563860629) (lf 9298167906335885885470) (lf 14563860629) (lf 14563860629)) (node (lf 8412670170696942895236) (lf 1507384) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 1957999) (lf 116559508168788)) (node (node (lf 8486322024707362447522) (lf 9298113870836938735660) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 1062970472097464460) (lf 9076870049835984470086) (lf 1062970472097464460) (lf 1062970472097464460)) (lf 1711436585663037500) (lf 900819985864507427))) (node (node (node (lf 11342520453) (lf 864783497096069136) (lf 11342520453) (lf 11342520453)) (node (lf 64324987412501) (lf 8265096208204882935862) (lf 64324987412501) (lf 64324987412501)) (lf 123709622509781) (lf 3457357)) (node (node (lf 1140973581) (lf 6420241643651337650206) (lf 1140973581) (lf 1140973581)) (node (lf 499757) (lf 9002749775282748817420) (lf 499757) (lf 499757)) (lf 15906676933) (lf 864780748316999696)) (node (node (lf 19059408916) (lf 963875884648546368) (lf 19059408916) (lf 19059408916)) (node (lf 1646665) (lf 134153707094086) (lf 1646665) (lf 1646665)) (lf 16577880243) (lf 954857684640038947)) (node (node (lf 8560118005452542083208) (lf 7896026214343152943150) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 16309199059) (lf 3195139) (lf 900827140743299136)))) (node (node (node (node (lf 1597587) (lf 954873085252239432) (lf 1597587) (lf 1597587)) (node (lf 90673421238057828838834188) (lf 8265105211006091182126) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (lf 134704738771093) (lf 3440925)) (node (node (lf 3020038157) (lf 8264925050528321617936) (lf 3020038157) (lf 3020038157)) (node (lf 101717107957927) (lf 8265060189303468556360) (lf 101717107957927) (lf 101717107957927)) (lf 15101305045) (lf 3539291)) (node (node (lf 5704687637) (lf 918821190502875166) (lf 5704687637) (lf 5704687637)) (node (lf 12953575583) (lf 135249460641806) (lf 12953575583) (lf 12953575583)) (lf 1621353597059760200) (lf 107212987334686)) (node (node (lf 1400995) (lf 900814488306352172) (lf 1400995) (lf 1400995)) (node (lf 128107668906121) (lf 108863999754296) (lf 128107668906121) (lf 128107668906121)) (lf 974903) (lf 1008901980485435427))) (node (node (node (lf 13221666949) (lf 963886874261880899) (lf 13221666949) (lf 13221666949)) (node (lf 7449468943) (lf 954873077803057204) (lf 7449468943) (lf 7449468943)) (lf 65426780905495) (lf 3309863)) (node (node (lf 7527046280383705464964) (lf 7379562399781945344016) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 4362543157) (lf 134149546344456) (lf 4362543157) (lf 4362543157)) (lf 15101305049) (lf 3375481)) (node (node (lf 10671546503) (lf 7527172388865490616350) (lf 10671546503) (lf 10671546503)) (node (lf 1728707) (lf 1343524) (lf 1728707) (lf 1728707)) (lf 139104127639725) (lf 1135014319085289502)) (node (node (lf 10847144907794593103878) (lf 8265006130714777223212) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1495254455082893380) (lf 127556503011396) (lf 1495254455082893380) (lf 1495254455082893380)) (lf 7852597337) (lf 116559171977268))) (node (node (node (lf 13355835527) (lf 6420178585559972954128) (lf 13355835527) (lf 13355835527)) (node (lf 4362461201) (lf 7896071254737473241142) (lf 4362461201) (lf 4362461201)) (lf 9076798001593970114710) (lf 3375425)) (node (node (lf 96216999387271) (lf 8265105194513416765456) (lf 96216999387271) (lf 96216999387271)) (node (lf 1564851) (lf 7231790286609372577804) (lf 1564851) (lf 1564851)) (lf 1990819) (lf 3473791)) (node (node (lf 12416360585) (lf 1008900885806055468) (lf 12416360585) (lf 12416360585)) (node (lf 47833655336967) (lf 130854232637496) (lf 47833655336967) (lf 47833655336967)) (lf 16040943791) (lf 138551552704636)) (node (node (lf 101716168335525) (lf 819750793317351470) (lf 101716168335525) (lf 101716168335525)) (node (lf 7449698319) (lf 134154915053656) (lf 7449698319) (lf 7449698319)) (lf 1139544861982818492) (lf 963870381587324982))) (node (node (node (lf 110512261177481) (lf 1134999474738790416) (lf 110512261177481) (lf 110512261177481)) (node (lf 64324987297813) (lf 9298167919530025418806) (lf 64324987297813) (lf 64324987297813)) (lf 15101272279) (lf 3457359)) (node (node (lf 79724123619464) (lf 7379472335485979164702) (lf 79724123619464) (lf 79724123619464)) (node (lf 16980123837) (lf 9002902897670079692812) (lf 16980123837) (lf 16980123837)) (lf 15369543845) (lf 918823943845543952)) (node (node (lf 157232243326990) (lf 1008918477992099916) (lf 157232243326990) (lf 157232243326990)) (node (lf 57730333745223) (lf 1933420) (lf 57730333745223) (lf 57730333745223)) (lf 8389566565) (lf 1008913530458210348)) (node (node (lf 3154485291) (lf 7527136368864564609070) (lf 3154485291) (lf 3154485291)) (lf 16309182611) (lf 3326211) (lf 954868685058244672))))))
set_option maxRecDepth 524288 in
private def p25527 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x6c20d9c19b036507560ce81d486a70ce41a9435986720d621b9c33b06e509c60d08270835f066c0d74d1185f6174a1aac33906a90d4619c835098eb018463a4d038a26340a0f3c06103cd319e0328c6699070ce46414c2f895230ba687c2e305c20ab2686c02109a6076243ac59f10e908ce09c8020845b08b416e82329a170e4c63d4cf980b20dd2658c51318f5138e01584e2872b143c63d4247872a0cec22482b283cb13dc67c41db83ca015c0ce8cb10a22091c12581da853f0ecc1eb41db83b60a7c1724d0989be13542d44ce38a1a16a263ac19d055231d2152c19d054a14540eb4cd38a26334a343c6cf0d0d138e19884e319c531a60328c688223044424e434586620d12663c061033a0aa46634cf389ea33ca22ec19508b9341e63b82b09a0b145c2274691891e1a44362869a889f017c1ba444b889e112a681c33b00c6114c1b9441d894a10a21b8c33b00b20dc20dfc195037d0e66278841d0731195e36c865705ad34062838529099216aa677c19519dd31862b885aa8c8b0cec284839706e110be0ce8c60885710ac249842e86af0ce41ab42658936126422a41bf837e099431cc6450c7133fe29484c90b5133f618d82ab05b60cba67ac50b03d20e7467a4cf9867200ec67c4cfb821204d2150c2a105c933e61e78354878f0f341e3849c8897112c24e4cf7833a076a67ac4f10a51008e198802306890e6619c839899e715c42ec858c8cd71874314460b8c1619aa678c5710b510e6601f83988383065428281c083cf142c0f3439987320d5a677c23b037d33b624c83d088bb08f40df445b88b6125c22e4ceb807e059a63bc06518ed33a623d8ce787ea1162672c57109f61382671c4090689305619c8c148567144c02c837285630ac416f82b2817f00bc07e80be99c313bc294436d86760db230bc6b90c2d337e02f837099bb179466dcc010301336624f8cd789561302630c06518c133560a184af08b1334e224836c99a3066c01c81ae8b2f127c24184c08b23165c26485908c831aec3204ccf8b06161454b4ccd89fe06da665c08b017531262b884fb0b1d2e9e2b1856c83bb0c8c19281dc96b30c8415545bf8b7e31245f141a78326009c10e81a68b7f16fc5ac8bde8b7f17142df8ba69993022c07545b18116039a05fc08b017d16b62d684d10b61331e28a81dc998b0c746364cc38672127c25083588cb71b8c16b86690cb5330614c8cbf8dba194e3628652854f0a9c22b4cbd895a130265dc08b017932e604580e8996f067c1028020996b0c741974bef802613825d7cbef0b8216fc5d74bef976a17145f74365866601441b24bab8b6e16d45d54cb3833a14442704cb183ca144402b81d88d9307ac11446358c6a22c42c088aa8c6b160c2c288dc80d301a431a860b8d92182a322c6c70c891b5e36b86d90d0932be008801701d132b6101824e9957103c36886898d8a1a22366c339073600d41ab46018d9a1804654c6a5096d1b0e36885c90c07180c3614adf804e00b456f4ca78326069a2b9c57309390246101809101cd329657580f7161d328e1d783c0818b050c257818e8183030400380c4982f0c8c60b4ca1894a0d241e94c9f862a035c0c14c9d8b1616242704c9b8b3a178264cc2f90a6a175264bc6a90d56199264ac46d0965324e2218c5b0c55324601f83528bf3005c00884af01d117de00185f90bed323e25c8c8d8bce322e5ff86a2991313c41a841e7833a0a8c0f381da990f09b41724be5894a0f5a5d4cbe517422e8c2dc8ba897cb321c5ed85bd17c9321e2e285bb17c1195635c8654990b13dc1e58358990713fc02083548cdb1a843364c818d9218d263fc50918f531f608782e486df0cec1b74c7b86760dc263bc33b18ed31c60d580208c1318c425c86090d59189e638862698f3155c12a4c1187ca18b6302862c8cff304433f4c778a2e0dc263ac51503b531ce0ce81dc8cf70f9425c867b18e31b643514c6f824604940104c6d84060952635c4a5084d0dd619d837498d30cec28b837498cf067428b81dc8d7b1b6433d46138d72184a35bc6bd0d6d31962b8858c98c712841e9464d8c121932630c51703b51a3636c868c98bf187435246058c0a19fa62ecc090d491a4e355869298b7180c3484c598cda1a8431b4c5785fa30ca34ac66b0d921a5262ac64b0d8a187a629c14302dd3146186831713f9313e36b86d90c8d31361018250989713142d54b598b822d62624cb5b0b862e1a623c6070da531160bc85d5012e14cc6194c43863224a2620c5e5187f2ffc3654c3d8db630ee6048c2898730bf41974c2985e630a261bc2c9065d096615a82e304b130d60cf81a105c930c661883289867080c1174c3197fa179a617c3010aa6177a616c5b50b662e1a615c0530106001c0744c298b06174a613cc1b06513096330861d8d9e1872611c6610c931b3c3244c21867a0cfc24e4c1f88ca0fbc2094c1d82ee174c08b857b0851306e604866098330b1c0b74c178282062a60ac4fb06ad304e31980ef8d8e18e2076c0ed001e03ba333c6090ccd304635d86de981f0b1c038814502dd190e35d8642981b04340104c0b87ea10a2604c6cf0d99301e32f8c058db2189a601c18318031b84317c6ab0c5d2ffe36c86d697fb1b5c36c865e8c4705e4303c6070c452fee176817697f30c2c0c04bf7810205c25fac3b107a1) (q (ReplayFast.packedGroup 6 0xc2c1944e75815205e2739c1c3058e07e229dc53b0a8a1382738cc270ba939be18382950652198e32986629cdb14bc24e4e6b833e067412743678a9212a41fa847906920d9c2128bf5193939a61fa8479084d399e10482548a870ce419e83d08a73150c29c84e09ccb362c731cc8b096d398619184af02a2062a72fc4d1098a164a72ec3ab074614241ba4e5b864605040c34e59895e050c0c44e57895e050c0c5414f8646053c0c34e5583862d640fc82e30ad20942729ce4718be12da728ce471c9f317c25c43678a420d9c1d04e4d8936126422c4e4b8306392631384b69c8f0bdc04f81789c8b2efc569837d1791390e2b382509c83070c1294e3f898a133c2aa856c9c7b025c06381029c7714b41db406f80de0412708c3191c21362603d8106850f09a46c48c4f050d095e27e81b684a7095c17082529c73180464c4e378a920f4271ac3ef0d0138ce0e182b09c6316641564e2f857e0af45134e2d864237360e18d0f9a1e0942279c4f3036d36762f28d9d057e3732221c59d088538ae6048da29c5316741f783af1b321792713cbfd0bc938962558e2388fe1302710c5830b0a2a9270fc55703720c7412841d78a2a075a70ec3fd0229386e18e8c36806300c40414e099c121b4270cc3190bcd196e2cf82690cb6179270bc20d050138562ce86c31a21384e2e48d9d0bc93846600818498f3031c63c41b189f206c2707cc3f1b4938360e182509c170b54106828287870ebc1e1444387de11942214e098d12104a29ec5470a7a1382703c073020d38162bd8d109c071674700c30d0bc934c618d8d309bff1b546d14dfd85860cba6fdcd8d0d451b5e1f784650b3a104c36b85e49bf32ffc6fbc3191bb5310618c859d1882368a6fac4a1098137ce05980ad004137c624c83d69bdf13dc1ab4ded8c9a1a2a6f5c59902520ac26e9c5871ba537a66c686ca9bcf126c1eb4de5822e04a40b44de383720a5a6e9c2f51ba518ae329862a9bc313ec1aa4da78346369a6efc3f902293776312868a9bb716742f24dd98d9630a26ebc0d70309375611484f90369374e142864b0da2174a6e8c2c900e205ba6e7c3f508ad37362c285c89b970a5c32986dd1b1537262ce859f14d1371e1d783e69b8b1b3c1eb4dc385f617526e0c5810b0628fa6dfc237052d36f62a68dbb816e08ba316c62d07cd36e62568c169b2b168c1348d949b6f0c5c18c890e9b070c946c14db588d212ea6d9c319180617926d8c51306d936be1d78daa9b5b15742f34dab8bce36a633f83e69b4f025c1164da58b02174a6d1c5811a21368661f85d29b3f17246cec6030db9366e1f785e91b3319643704d978d12103a6cac65b0bd12f562358bd49b270c7412a4d9186ba11126c7c5a30bc936365ff8d8b862636262cf85e484eb125c212421f84ea087a6bfcd7f0781361e17880a91b0b047c0bd4d8381c21a7a6c0c0e104a935fe33b86209afb01ec07f4d7b8d261b826bcc51306e135de2cc85e48cbb19743694d7589fa06c20d7c03d035d35ce0948d718b320aba6b7c1c3049d06ce279803303651ac61cb86b0981b016c60640699aa203ec0344d3780ba34da28fc4af0315139628084e50a3d35b602f8394834b09e40d24d5989fe35626b5c037024d35a627f80410369359e03082a319ed359601e8d4e9ac700ec1a94d6189ca35426afc4ff00820d626aec6610651356e26b84c70b25356602083568d7300fc35c41e383c6350a22ec50308b9355e0318c7e9aab0ec42984d538a2e07626a8c027042e329a0d4c02b04f206a26a7c4fd0369353624884589a9702dc1ea4d49893e109c6a3c497098135162768ca718b20d126a1c4f30369350617e832f1a7f0b841174d3d89fe06ca69dc033035d191602c864487b70adc0b543d587aa12541ed4d398a9a15b269bc24d1a6b14446394d3387fe15dc08a4d31858a0cba2eec5710bba163a697c51503b134b621183589a5713dc1ac4d298a1e0dd2693c49f084d349625083d09a470b6415a4d21806a347e27883549a3b141c2944d1b863e061a67fc50719fd34660f480570105339613581149757129436cc42709360f4a367c49909811b1e318848e8d8b12b40c446bb810e17da35cc42318291ace02c836e8d63016434d46af8766025212cc32104b11aae17182b48d53083c13982d68d4313dc1aa469f895a0632309c61300051a7628b83728d3714241b94669867233921a3c5b3175506960c981a48353064c0d441bb86620d1a0cac195037506f60ca81bc89c70e1427146318cd218c2312c6690c49196635586588cf31aac354465d8d5619e22ffc65d0bfd17f635085fc8c331a8430c46778d7619da325c6c50c951836367860c85af1b3c16b46758d9e19d2340c6d90d01022636c80888c9f1b6432745fb8d7217ea2fac6c70be9130e35984c28d331ac426146978d5e130a247c69f091d1a0e34d848e8d031a5c24746598d3a123a306c699091d0fce34183f28bf71a041f942d78cb20b5a044c60d0111000e2fd80028beb17d400145fd8bfa000a2ffc5ff0005345e287836c9a2b11dc66c41c180a20702159c33b0565337e19d8cde83bb06740ee4ccd833633320d3c4e9034d2b7e0148ade99230ce46484d13863a30e2642c3391909322619c8c8883b306740ec41d7833a075a1dbc33d076d06de0cd81b6836b066c0da41b18336) (ReplayFast.packedGroup 6 0xb0c18c8f930302031c0948fd79fae35ba57fc35d15fd3f6612882c71faf0b8c7524fd5861a3f4e61d86611fa30afc1944fb185f63ec27e7c26b1d493f3616e832e9f97050467e4fc98626168c6608bae8bff046408e85fe9e77396c0a08f3b1d353f1e13582e49a8708ac01c8d429f8b04ec6ef4fc39ae63762335c66b1f253f066028bff1ae60b8c63c4fbf8406311436d862918f13ef60d182829f7730a461f8dda9f7335a41164fb78a660f527dacf53093632827d9c6250daa30a27d8c61d181205dc13e8d1084ff09fc6884faf85e6047c0bb4dd3823e374a7d6c3070651311617d861d1812311263cc31918f13eae2c18f5a9f5313142c74fa7987a362a7d2c61d02ed3e8e277858e9f4331541424f4385f63d0c5d64f9f845e08ac01c8d4e9f3b006400580bc9f3712641e94f478b3e3d1a7b1cf630cbd3e6612a825100ba32e27cbc01b001a02ea148c3130522186a7cac31903013e4e18c81829f2312941ec849b08593e3e6b9865e9f1b3014094817e9f170c3478b4f8997fa362a7c3c1b91f0b155c06382529f0711e41fa8f53869231aa315cf5314c10a5631582949807386418c8c029f0303a47354f7f80a632e27bec1c704a53dee2d185e89ef30fd423c84a5069210927bbcbff1eee155c70c4f77862230145ff81830526031c32b81fd04a93dd67b98061049d0a4e1898ea7052606027b9c255049e144467b4f71800a03aa7b3c571189616325b1c59f16c535ee6bd8440906f04a40dc82aa906b20d441b80209ae70c646028bff1ae53b4e7698f6714093dbe10a82d69edb1b842f44f6b819636ca7b4c3191d653d962548f649ecf097c12e89be9ecb15242ef4f6397fe3a9a6d6c3171b5909061878bff0c9e090432b4f618076332a7afcc1b1a213d7625283d0831f12bc0a8818e9eb73bb47234f438c4a3d0a79dcf3b055d3d6624884269eaf30941944c9387de324a7aacb7b1706101c5b34f539e5224ea02bc05300ae093a6c6cd8d0c353b16762897899bb16640948cdc82eb02840ba4f518c3630147594f4f85f63a4a7a6c55d16293d2e2ce8db29e930bec0bb4cdb8632336c70c4f478b3a29ea7a2c37b15953c9618c8f249e030bec7804f05812e3c127a1c6d50bad3a2674482289e831b2c5ff8bae8b63148c2704091812216c41174f3f8b3e36ca79ec2e304513cee28a805d03b137fe17d81770c4a37fa79cc3171bb53cde2ae85e89e6b045c0b64f33812e3bfa798c02f04513c96101824f189a031c2ab8f2503053cbe02b8d2e9e5b095412785111e57015c67b4f298b3e3c9e0668db29a6b015c69a4f2598023862791c40b0ba5075e0eb8c6703aa018422d4f2185de174a78fc5991d4d090612085e29e3b050c0b54f1b8b32155c2f44f19861a0af478bc59f1c4f389c1944f158a9a08b2789c66b1d253c461768e929e1f00ec2134f0d80a6016c0b4415d82ba062a785cc7708b535ce7538d7303013c266ac8f078926126c1ec4efd861a3bf263cce1918f2060a782c60717593c0e1de8b9c9e03175477fcc47175937c62488df09dfb1b2c36a8efb85223aea119c13f04653be602980829def04e46ef4ef586ba0f9216ac17102d60154041424185aa090414b4ef385f63bb40bb4ef1890205ba770c46102dd19760728ee08147326432e80a29ddf032c18a81829ddb311c6884eeb85c60942774c4a51d813af62938ebc9dcf0d241ea40a38a6a028a772c30906162452771c2bd125d3b8607180208eff1df43bf84e09dbf12941a48e7508493b7630d8c0503053b6e049808b07a53b66130895e9d9b094476682549daf00ec1d54ed586160c1c4974ed384be09844cb4ed18072332a765c3091d953b3e1858eb29d9b017467b4ecb860e27e2764c33906760e82763c03b06b13b1612f896299f30eac67c83a09d87015c0ea4ec186920f4275fc349090e10aa75ec1c3010207e2051c0a3078535561038d549d77199c1944eb99a22045c2bd842a9d6f0c2c0c14eb58c3a3a4a759c0cd030539d624d83d09ce3080c1154e0b8abe1584270406b85de39c2022c04500d5363e1788e0a83bb01940ee406f81be01ba0d2c029034935160168d4499df012c67745fb866e17ea1f9c33707e5334e17b8e74975f0c4c6c74bad85f605e22ddc33b19a516ce5d785b30b7616e45d6422589f20892696c4fb1a5934f60208d3c836707b40d94d21873a348234ec0650d3933360208ccc9d5f0c646028bff1d5d3ac618f8e569d5f3a9c0c0859902521162756c329184a39d2755cc8303ca08a2754c6cb180a2ffc0c1823f1c313a9e18c85e49d4b070c5ac4ea3822e05ca148cc0517fe060414885e49d43071c2b08c4c9927324c0c04e9f85c20b641154613810e00943094c438626310a74ec4b71917322c2f24d6f864235ba74dc14106460aaa74cc2ef1b493a5e17082d90a9a08ba74ac0a115013a4e0508178887310e43064e918aba282a112c03904490a761e283cb09390a6e14e82d10535077628b8375095e07740c54d2d807e34b2747c05b01e13a3616481f09d1700b42768ca69d13153405e4bef802a2fba0d4c4ed0351089611281b69d0f05240b54e85818e03fa741c48908fe0db2740c0f301d939fe02e80f09cfb327c603cc070651354e0328d528c27184c0904e7b98261172659c4d70aa914ae2958cb29cf301fc29383a49cef))) (q (q (ReplayFast.packedGroup 6 0x2ca287dc40b08122db26f0c4271bc210a2274c4e921d943e6288856ca1ef2df41bf8b70a1eb127c26050f380b632e21eec3dd0d0134f669e83d2a1e315745014225844a041a877c05f01d538467088ea68fb7167c3ed4cef8b3a27da3f0c59d0fc1304e26285a88a1b14342b145058a0a33bc6098e8aa1db086465350eb89f6302a7b6c317193e15743178f6ca1a70c3486950e988de12da873c0cd20c53eb615e8faca1cb12b418f818a8c73014411e845d04c718e413150e38e9e1d4415c874886cb14141b241bb805a06ea870c6db1812370a856d0ad1c01437e61f8e00a1bb0b6416d8d030d3a0aaa86dc49f0849436624d84950849435e2558dce98b3129421241bb98b206ea605c49f08ee302a86ac4b318ba34427dbc6a50c3a30245d68dc3012e3eda869c2ef096e3a7435286ad1812199c79085b70651434617e8d30a19f16745f050cd8a120db27e8c4bb192e3fca704c2e91fa1172e23485ca8b0f30a42c38e08a1970bcc0bb50c986320612222c59d0889431e18b8e9c9f970b147e54ebd858e3af2851c2ed21453f3e1638fce9def048c77b428786260a1a6cac3131b29196e189865a9cab0c8472a4d9d861a3672862c31313dd42d617690b49d530c247544961861a0c5c4b04c8d991a12da861c2f90ba5430617b8178a17f18745e250bd85b20aba851c2f7214542ee0078005018534360ce8d0ca17339944d550b785da0c3485acf5702f142ce27d8358a163311c64c50af86323a72763c00f000a02ea313c62709712b6635284b8879f0f3c7634acd98ea115207cc0f9161d2b1e5dc8ac7159a2b62856d06b0dc1322e64584b8a15714d458250a9877a2baa84cc19b2131429e24383a8a14b0c3464750a385f62702850c3bd1031427e1c48bbc9d5b0bdc75646098c123e4a0dfc23d037d427619f84dd09a616ac22f509b812e2f16176817897732ee45e2837d17a142660cf822a959b0dec5664bb987060e245dc48e591da239442d50979ab20f52281c12908b506fe28181bea12b13c41ab509398ba174a848cbaf14b9423e18d831d18cd42363a082610ea10f4625483d099671324659508b85da39da83fc19b20fd4226304817ea10f4214378825b0dd94216130825f0ec13c0e2398a849c9302d4010460b9c9205fa07cc0f9157501163058044974b3c0c5d250838c3a05e2840c07f020941fe0ce81f0a0fb2f1c5ed838315a141ee27b83509d8f13dc7635079a0b223b207acb0f15d603d455d46278c4e060283bce49030141a60198ef8a0cb4194834507595d603ec55d507388d211bc54950718286120422b48e584c22392837c25d140541b602c8104969f08fc11d8b4ea0d719e425c48cb88de11cc465506991fa243412e8864a0cf1344262858c80a7016c029816c984f3a641778c26a0cb419447b825f10b9419612d826110bd418e18590618972189c0c1505f88e624ca82ecc070305416e239846f15054166473825b11c9415e1858e4a98f32ffc6028203064231e282ac011000a049a829c4dd0996164a828c07b020906c669e81b119a20f521f6c3ed08bd408617d861d18122eb42ea8097204140ae2c2902aa09f09a481e5047839607e2811d0472046295a823c583208d039e81480e709c1413666681b709f20f427b8c97312da0ae44bc4007800e3dc25f7c007000a03a2073cbef0036039a81dc0cf207536161798d84a097167c4b942f585ea37627e7c13b1f9d41260978fc89f83051c029816e9f7f0bf418e8fbe9bc70bcc6f14f7b86263dea7c8c4af19cd35d61908fc0835f35d40d88cd1199a06bc7c850478b02293a822c2e90509410e17482eb134d410617785d485eb0bd40994ffd898a3ff27c3c5e91f263e1c14b503fa01e1b2a81ec1ff05e20b5a81dc55d1b8d175e17a85d69fdb031c7f64cdd8642070c18c8ea519ba0ab2331c269060e3eb433182969e273c4c7594f818032004c7c0503986020b9281bc1c3058e3a6a7e9c2f31fa509fe13f8176a06b06b4116503382b6062a818c11f165140be0d681f28b6314942d8502b85e640aa816c46102d140ae7d08faea053006400980e6a04f005c00880eaa04b0d3c02150238b0a2aca810c5330459407e6128ff2a03b28bc1768f8a9fbf40747ef8a3aa03b0afc15d8a60a03709b4156501983860c84792428384d20a0a80bc1c306423132618c30d186139be1348e6ea02b395c2d650138b063d0a737c2b91cdd09be13782e4a02340042f34009802e002405e500f980a2ffc63c500d8aae17826fec2e91fe504de18d8dfc826709a41204001826e0004099500b828212a425783f519d2169c24e83b1193940261768fd4a00f18747d750059f663eba800c2fb2001400e6238f4ea0031b6c3718ebb9f623aea7ffc19b033a07ca7fec4c70ac53e8608f8fa0817306ac05c822c9ff700bc05e4ff9863e30da7fbc26b055d3fd6365861b05e605dc13b8d108483167c1204ff3861a3f427f8c65f1fdf2ffc6ed4de38b3e378a10ac2150cad3fb609485990aae09626f1c313057609a47538db30cb61b7406381fd0ca6378c1274feb818e36ca7f4c6db1d4d3f9e08f858505093f962938349090e0eaa7dec57b1f793f8e16d82ae9fc30fbc2084fdf857a28ba0c7c323031d3f762b88e5f0b553f6e0e182589a1f0c840e182c31fb618bc3708ea71c3216642ab8d0e9fb7) (ReplayFast.packedGroup 6 0x132c2aa833907c62f745e08b0508de085c6a244398872003400d80c320e93ad61cf81069b57076c26c84cb0ada20f62f6855490330c5c2ae80cf1b551dc640c87710a6a20b241ac2f90ffb18042ea47558eaa20d23f7c0cd1e951d5658781db07c22e023a1cc3f1931076e0ed85af0e0343f476443e38eaa1d7c29a874283b7155c85285570fde076c1f187010ffa323c25c82cd1d691c0685286fa8873006c00680bd0e2a1c0426c84cb0dde155405490aa87c7076c3f785ed0ace006c00680bd077620f20edc5570fde10e485283e309b2134c006801b191e0c6439f856301c2040c08281db018510e62ab85ed214a0f8e3f78557191e12e418c831708720f8c393879301c2063a7dbcfb70fed44ae1628d128fab11842034439861a0c4c3ea43e38aae1a8c3528bff0d7a179c2f0830d0ffa20241d7843907c51fbe3e68557067a0ce41dd8c8f09720b3418c83130d4a1cfc3f7861d02f2025c1e98491182d44a617e8ff89807031c601418d81c206327a2c09702051f063e08f448edb1db466987fca24f058c216483d867242a441e41db85fa076a205c40b105942a65b390a916fd420e84186a48fc3167c3f041db995a076c68951259c9e334a891c2f7043605e275aceb50d4944867d787d0a233446440447ab87761eaa88cc35d0fed3fc619d83391fe239141bd838387062b127f8c33b06722edc3d28bc89c6f0d741f14c3b992e0ca260fc07d0209306e2598b9198761a9240ac3bb10292de6252842c8e7f0eec39f4b6f812e4302593c33b095e050c730909c90b3161460f480f82ee18743308eb88f9b12a471b45af90b2203c17685af02ee18743308ff30f99104e7d78ddd08252b065918b26957f132c26e85ed0b1d0ef61de86ca909b152c7384843863a132c00682c303860cbc68982dd036e09442b481f2904f306c73b47e7861a3fc23adcb5515720e0c5ad45afa232132c26e912302ca1f343ad82c71722209c2d7847b1086164c2c28abe8b5f1f9c269833b09ba0ce442685af0b422b045b7837d16f12afe19d8339157e44845bb4b918fce134c26584dd0902121c42685af1086164c2d085851721448e3e68859101e446419d82bf16aa047c421848708f6209c1ae884ca2430df45b64ff185d23fc47f9511f84d20aec82448598bda216288ec59d223730f47535071895e41c288cc1170996137419c87cd023e210c215c42b222a163a88bc07d02e1445619c833f2227129c21347c18b021f02888c3bb10911f062c187c0a21f371c35e861aa21b04a4884c59908b538de19e83391c6d1e766ed85e70aba1e72764d1091d92149c2f583bb0ebd442641885eb220d42c6251833d067e42c2764c5eb1d924422885cdad187e3a62884c831220f0eec4164dd384d2374a599c437166544161349048a1ff12ac22b50f1863e0312656c31d195921661dd8858a1db085c7a14e8b84323a2a858c4ad093942861928e569f6f1ff41a188029777134c265852897732ee41c0838b070e2eea564c37906fe2b227a2c8490b0a1f4273dc35d21e11dd60508774959f0e145674abd96d22dcc1be8abc8c4f0c44313418d864a0632420c33d067e20c425e84bf093920c619d883116510eee19c8b67077620c441a837b16f920d619d8b7090630cec5b890ff06fa0ddc26984cb0a5215a42b58b8115762dfc0f681e909ce2cfc5a5802d00a239ec87647a587123d123bfcac506f22b2a39cd0b119a510160cb819905ad0ef65ff8dac87770ef420583bb108643fc2e78dff1086132c26e840d0b1a2e0a201c4030d010eee87e83bb080a101e19d83391f6d1016202800d0036210405e83bd10621c140508aea880b13742e783bd0996163487f84070b022e221dec3bb077a120c20243bd8816007c00a800d0036428424884a5106a43fc1de86db0816136426984cb09ba362c3f38dad0f4a441436586d3182e181c39c8cd318f21dfa850c3bb090e4282882cc290f99428619c833f21413ede03e83a2881712e4882840b06723eda882d0ff09721a941dec61d18122eb41de8dc2881712e487f83bb06721a948828831090e102a6bfc0a11afd39e619d83391cf1440e2c090d4a203045c7a450ff86722d9a87ec4bf097a308275cc30d0651210625090fc8f6f11a4420440b8c3a302475c8f488777440441383bb2206207c3db840b15b1428687f84248f6f0eec19c8b69220e1a9430e8c090f6e2eb46e184a52141441e88084b7104d440e880882707760ce48818b691952441630e8c091e9210346885103a20211bc41351018776101440f85810776101440f85cf0996137419c8d110da6181c7a4858d21f62e22202c339067e127c20290ff884e436e2bd81171de5101619c833f21b50eee1dd8405103e10c42e784d3099613742c685a90b0216745c84405890a10123dbc339067e18746048f491a22045c2bd842c880b118441384b70d4a302468885830f6d0eee23090ff1032208c23f8827096e1a9430e8c091e922eb46888dc307761834202847b103d43fe19c90fd0942209c7db84b6a1fb0cf419c854307a614cc87bc0971e01101e20384091de5102e604861d067234447a4857b022e102c215881ea02b0e045db4ed7805e3b5a7accb01042e2cfa59cc3f51eb2373a597cdb920292ca687b8b7a886f2ca4597843716f12ca621a843316712c8e87d8b23080e)) (q (ReplayFast.packedGroup 6 0xf8e7108dc114850cee1fa847708490ce6006822f0456022c63842cf801a02bc72441db801a13e429540e98ae2406a00ac2cf0651003638085af001a0ce419d801501d2076c23088310e5611bc38a881f0c3610ac08b8bfa83b7076c19c830d0e023a742d741db8b32076c2cf84070f5d076e1f181db0816134e6d68c01193d102e203878883b703a40a483e306721c042d781db080e418c0638fdb0e99101e38085af07b60ce21f1c3390e0216bc006871f07b70ba47e840e9801a0ce407487350fce1c7a074c3390e0216bc0748e010dc219e41ed84b70e0211a42d743db8e0216bc19c8015061a208c2398e9c81d3167438085af06720054411847321a6214c3f0830d096e415c83b86a3018e04a45ff879d06421d4a00dc2b71ae9005619c830d0e0216bc1f180150faa3a741ed9057018e1d5200ac01b002a003407443e3801a005400d877501d303a43aa43db801a167439a43bb822e0f6a133c43f16e5003600682670b5e1214764426786720eec1768267096e1ab433383e31fe61f421f1c33904ce003425b86a50c3a2fec08b82ed222a11ec1f18fd10f8d0f8e19c8267073f12dc351833f97fe380a133c4611062003419c82ed077611a413384a7222a308408b84af0f8e407c5fd426786760cfc42990710815011e1768fac801b101c2d78b27001a011c1918c17028212442d7804706720c341cf84b70d4a187435184d309ba16a4176863917f605e415b8117055e05ac0b3826705b6414c245807d0cae177c10785490a960f8a006c407001a17ca023c339061a0e7c02344078eda0eec858884110590f861ae8bce86730ce437d8407001a0cec19f833907c241c4404876d0b5e118424388030b3a0f721f0c00d0e4e0ce437d83e10d462ffc75384070902167440443e186721bec1f087758902101a1f0c3390eda00344048db50b5d0ce600687f71062118419c85af08fe121440488030b3a0fbc1f087271d4e1b7462d911908810f8600687f710620ce42d7847f1012167426984dd0b521bec0ed833b1b061e4c88c855d17ad0ce600687f71062134c19d84dd067211ec40485a90b3a44645e74339896200343fb88310916118419d8339164e1c9c40a83191c9632343e68fb707c22d923b8c0e11cb51db62448ec887bb0fbc25986a317fe1a342f083dd08811bee3b686fb0b5d1db60068ec9091221043fb46fb801a1bec26984dd0ebe1c9c59388090b521d962ce8b848ebf12e43518c051ed101a65c0806916e11d4e35686670d4a18743518bff03b631b426984dd0b5200343e6876d04aa380417187e1055e1cfe15b86008e2b30145ff8bf9221a3802382c3251b011bbe257818c8c7312dc35686670c030bb475c455585f605ea2a1c2cd02f1136618e8c4c81cf2fcc11e8b9a801b003417e84d3002a13742f687050e2a16ac63980e71d623fe43f08abf0a861bba265c46f1cc9039e30084d309b21c1426e84cb01ce005438a8c730bda0034105832703b60cec2aa8b0d161218e458a4715a1a20032382c00d05fa076c2698015063a31343828d3119ed1c16006860b85fa386a300c00d05fa076c2698d310c020c741018e1b1d99180626984dd001a0bf469885ab0bda005419c833f18e6180418f8eb11ff20cbc3f08abf0c16124437787c1224e1092377c00d04160c9c0ed833b17b22fcc31c8b9a8c17057441884070ea5180600685ed05fa34c43008015003603c40ed8b150aba1eaa300c01509a631cc2aac1db169e1eaa2a1c74d0b061d7a215c4cb09ba0ce4215439f88de1eda19ec4691ca502fe61484690c01014617f8e1a808f1f8474e401f82ca056422d400d89a6132c19d801f002a003426e833900360144023807d0746118424084870bda39e42c685a9020a031c05f839f1a1a3f2c3f087c117d102fe2f885af003e003409380bf058a15540b340bf8fc236cc39f40478be216bc19c80471f2e0f54299833d00a232842f680bf0bda0eec3c1439f81c2420418f81db09a6038412a8d1b04a60b746b3832e817f44442378e53017d01a61f08b0e80a301a4028883108c217c42d780470bda076c19d8015067a0ce400d839f0a863d742b684911776122c03d8eb1020a031c0788843213a1556094860b0e7d11767f18d30873f14cc028883108c217c42d785ed073e025c22e86011b851176230878308730bdc84184b2873f014441884610be216bc02385ed067a0ce41e984a509661a9430e8c091b864484424406980a217c42d780470bda003419e8339003602ec1e983d50922129429980690e2a1c146e18c5d192901a64188015003601a465280eb01d20c7481940bf8dde20d438a40698ad63fc2028c5ed220d011e1cf84d3099636ac2948339087215545e0833b179636ac1cf84d309ba011c0f782c315aa16ac1be87db171d011e19c84390aaa2f043b28b3f005a13b419d8bcb1b56003400d805103d22b541be804700d2030c58240518872155419c8bc10eca2cfc27681db17ce0cec5e58b9900a21dc422e863b1902354458280bf07c22c723b8c1f10ecb132c00681b68aab1364265883c88730e7c2f885af0bda1dc4418846108721e0c25986a5181230a43b24439899600340db8219167d0e7e1cf8dab001a006c0618eb5080d0e7e2f6839e87c71dd4377439f801a006c06185f10b5e0ddc21c8dab0a4e0e7c0d98b3f09b2) (ReplayFast.packedGroup 6 0x137c2d5858f01ce1e1c15d859f06562ed2073c4cd09be04b42e7858f005a011426f831b09aa16ac0ce859f01ce0cac2b48ffe837f011418e831f0e321c6c12e86550dcd04b6022831f025a17b439d412d8bba188c022831b025a1d9c12e86f4825b01142ee8623060a0c9c33686f30dda167c15d8269207a1b6c32885e905320a5c09681be8cdb188c2f6825d0f01188e022831d0bda1e9a2eec045063a177432a87448bbb19543118045063617743a7465580f619b22eec045060a17743a44623808a0c143148183063a136c26a819d0ac62d3a2eec269207a1d02016c5ed008a0c7418d81bd0c4600b4299831b0fee43846c5402d86360c7432a86b5005a188c2f885dd0f6a1fde2c187ac8f73160c38e47b588e6399232ac823094a195235ac8230af619541a48ec1090e436232ac4df09aa16ac31186550a6a2e3c2c1859f0f5919562c187b88c471f3c3f587a7065b0bc413dc1ff0cb501160cf81a1008a0bfc1724045808a0cb461a4045808a1d8c3c0827b033a066c3fb427b833a067c0d0856918520944365876117fe0c5c6c585e51c621d9a022c32f0caa09ec26684df03360b9c41480450e92163c07d8c290c461ad2022c4df1ffe3e8c29385f1008a1f243da8473043612dc62f8bac808b002c0cd801901de02ec35a8565013e0112414c75d1ffe149c2f8882910aa11cc729807b0e211ad610d821915ed19560cf81a105ca1ad432a4823907a160c4184655865a41fc17387490eba1bac0838c290c47025c31186d28c7b0384127427b986a195413d45d7972a085c57d427b899a137c0cd85d704f61d243ae87410b1e160c411427b85920674005819f09be066c00c8fff0c7a3e8c2b580bb01fa2d745a18b4d171a093c589827b04761e1a411d0ed1689175e33682e70dd61d243ae88230c4a1b542c185d6904705e43bcc097020d195661a86550d6b002c00c80f3017641d2336c19d03363a3232ac65510461d24809875c8cab19541968ffe8cab002c00c80f3017607bc31ec56b09be066c5788b5d168621047d1876304f62e3231dc19f034218de17e82e48bbb1f242c188548acb1c442c186f28a57154c18090988a03047c3a444e585fa002c0cf819b00323a2484c43458a562af2160c4a11b89069e0948fc8834b18746048fb104fe2cf2077c07b20fd009e70090210db5008e2728023004e06840ce82ad0ec603bc7308d0881df03bc0798f8081df09743c3402780460c6c3d982610ec5008e01184e5004e03cc005819b003202ec022cae104f62b92016c7b50b0620a2011c02700460c6c191832101e640a40ce800b003202ec571850115b5008e2b284e5004e03cc266819d0016137c0d0819b00320a2c15682ab01762b845718ae50b261004011841f08362b745738adf09da06a4319863701de19b40e0834515d20ddc6814023804e03cc00580190aca02ec26f84cd0516069c27281a1033a0ab4155859315ca2b8c0cd8ae115da008c56e827902922fdc0b882b315d2070431d863d190219540d282610581008e200842315ce055401684ed156e0e1c02280228acb009c079800b003202ec5794501a10e08ec3c844eb98f6116a272c2c7034d06f63b185830f01069e3a08027033e06840d382610ea20c6c17282ff0e921d7426684df0b1e160c57941a781e6002c00c80ba81f71d242c1875c804f027c0798741004e0b0c3b1876b01f606f40d38f80837b1d0401382c3210a1daa0d3ce610fce1de207dc0f30642421a013c84301e603ec3b0802706461c6481480cb1615009e0ce88431692066c59e8741099a068414582ad055630d40138633190203bc35a81c116aa340c1bb852709ca2d6a013c027034e329c5ae84eb0bba2d8207dc19b10862cf40ce8b490e820684145823506423a9415680fb0c7632040d3856516b903ee0e081bd16aa140407d8d0316b60e5c55c4565833a067c7ff856504a1210e04f82b701e606740d08843055a0c6c19090870ed5210e04f82b709aa137c2d48599033a068474d871902922d647b587609083086c10b8b42907b1f3c2c28844906b0b6415548318b021efa416c1410b520ad2411c09f0e81207e03b81ab03e12056284844e901f167c45d480988de440a401cac915851fde0f98740801f003c00280bc8fc3301c0c04189801e00140c447db814242d23eac35d17a91f46192869e8f9b443c74947c786ba0fa23bfc77f0c351f0617686db0dc21874317817901ee3e4a0e9c1d304a51ede19280e1030d1ebe2388343082d1eae2c286d6831312b411980dd03111e762778c648f27376c5fe860083b7080c636824f1866076c114478985da203a3c1c61d181230723bfcc05193d1dd61868e9c8827047c20942218442088c1724037811600dc006476d80be0dba3aac3d5199a2cfa3a6c6db0dc21874317874c8ea71b2c3698c050c0e1d360c186139e92184c5d6473582760514167452d8a5a023c1db400d801a3032395c00d201508ce00682328cbb003432e453d801a14f2393c00d1c151c7e0068c6e8a73003429c4367801a0d9a29dc00d0a751c060068df28df7003465b45b1801a3272270c00d09c1008600680208b5f0164685452b8efe0e1c80a42cd9d3a12dc16690928a1700d41a941d59a5e0abc0ea44f99af2115a26ec5911892109a215c00d20fe16c2205c50b03d23caa203c5070b51)))) (q (q (ReplayFast.packedGroup 6 0x1d8e01c8cba8e9b09ac70e474b800a0dba361c5830d8630a23a3c0ad0e021c7c7e241db9cb6076a379c30d2021076e1908e6b0406093c0e781db05ca0b9c3ab8d6f0ec61bcc47a8fd511d11bce1908e6b0406093c0e781db05ca0b9c63685570eae35bc185877d0de61d1c3a585e719b635cc370861b0d9605dc3178e9902123e4c024874c8de70afc3798e768efb25bc7c78dfc8ee735a41ea4763864239ac101824f039e076c17282fd0eae35bc476897b1f8625923b0c47f02c234cc2d441db86420b6c135826d0e02076a3abc3210406093c0e783010eae3f1c380475786020c841018c8703b51d4e17686768cc70ba4331474f823e2162296c38115910f261e4852c8e7715046aa46638572198a13fc2f304fd1cbe1748e6e8af309b42bc471b88e60f6a379cd750cbd1bc66fc86a28cef30ec25b44e584d604ec5ac43bd8602154c6dd4231860208c2114c0b71e29089e1de8c28825b04b411382fd2132152c37884e50f9e0bcc0cf819b05fa08a404b81790c4219dc0cf819b05fa08a405b8839012e426429983c28de3067c0cd823785fa08a404b90990a663c02113c72f025a066c1139099045a0c0404b801d046e1d844084237803a025c11b830904730afc85a42378ec21e9a113c72f025a1cec11382d9060a067c0cd8229012e14cc2a5823704721e9c17785d50daa199c19482bf0f0d08e612f871105de175436a866706520afc3794237a16a3c0415b80ef0eb9089e0cf81a1033640e411c8027044e1e9c3d090210d4a00743a48db50e36395c3cc42278342067c81c8c35046e1d741138d88847314cc0d0819f2072153411c825f046e1c4211cc1a1033e40e43788794846f0c242a582ed0a6606740cd8dc300d61b2c36986071e92007413982790cae08dc11c856717251bc63d386f101423c0239dc533025a1cec04b854b1e02204239dc12d033e066c114812d0a6615343fc87530dee06740cd875100f615ac0fa472f825a1cec397874f03361bdc00988110eae08b404b87b30ec33ecc5d647578dee067c0cd85330a9a1fe43a98f9d04511d4e009881105ce400c2ea472f8e5e04b23a7c1bf0e461d3c408819d0336408436d86290c451d3e0cd821c8e771cec096473f85d21c7239dc19b043a009c19385f2825b04b43a0471d8ec639da31dc19d033e09441278557180504b631d871d005a1dac1638767025a3c6238ec4d509be03bc37680230b562d8c3b3463b805a1dac15b82bd0ece008c07786ec8a03122465e423d969e08f226dc63b00590cae15c8269208908c62a59098802717ac28080130336087411880f30016006405d8aeb00461c746fd84b88463202c130877c843b0c04426401381e6002c00c832b0a0208c400980cf210a1e42009c23101e6004c00c821d0ee603ac56d421d846203cc26d84d50026066c00c854901d62c4c5838adb043a158c7a687608463067c0cd83010a9608c2397c31d0c7508f6584823d16291c7604f87668dcb0bcc7494595857a1d3a2b2c47f1e3914ae08f87aa8a0314040cf819b05fe08a4016450181e60cee0058019065702ec29580bc837b128c65e401d803a1eca0c8c467096d007600e87ad01f73e24023401d833a068400e832302820ad42cc8d0901f6197c5ff8e00803b007420080270f921f3c0c881bd004e1f2400e84010f9e06443dc830b104d06f62db85c30ee9064637282ed03223bcc79086cb0da61b5460286790cce36d47d687c30f5a03ec38e830b03062fe402481090ea503ee0ce81a10646054439f82aa803b009c00e87c90f9e1efc23790d2803b007400581271046133426f859520620afc1768845061a19b2022c57b0655009e0138045056e345441182ed01f6211433683050616395c39740fb85da03ec3e78faf205618741688d5c81f70bb43369005060a0c2c72b871c808b133426f858f004e0c3439d882701f6344477986d3022e181c6058bad012e0cec80281bd008a140407786f2837b045c605847f099a002c0cf819b045a08a42a682d906b2395c0de8f810f0e3aa438e433b857e1efa0dec0ef171243ec3ab40fb804e1cec26684df0b1e12ac005819b1046127c1fa833b1816045c7a486250daa370c29980fb037a08b41e3859706a903ee13080fb01de1592413c2ed03360ca4336806b216a198410d902103791cee3e782bf061a11fc25582ed0652197c330861d1f5e211424f83f5197a3abc39d4773813e02843b947dd812e36123c9c3ef0825009e013830d09be13542d4819d03421e4c15b82bf05620ab409483230e3a1f0c6ed8c011f291e4e18687dd0f26213a3eec30d05da1e2c33685830f851e2e1868792804f137c26a85a9061a009c300865f17fe1e2a013c30d03360af43f587dd0b3a376c01386db0ece18745a3821717591fde24f848519791e2e6ed8d8b0fb91e062508cbc8ec7197c6028bff0c451d2617782bf104e30a213ad0f5093e09d238cc84115e21ad610d821915c119b67af83288cab0bb42ee46239f263e1470c45dd865242d432f8097180a3a140c1432b822e302a0dfc19d033e0c9431e412d85d20bac3b140e79c9a0f5a022cfaf1c8e1d8a016c045063600b43a7812d008a00b418e87450e821d2417c827a805b011418d831d01ce1e2c3b381bf025a00b486186cb180a3bbc32a86f481cf04b42e7802d008a0c7418d84d5099a) (q (ReplayFast.packedGroup 6 0x11fc3a0883e8c631d2c1a944118cbe37f21e0c2ed06160cdc19a86590d0218c4332861b077704a473b83bb02ed0a6e2308740837b17ac20881bd095a06341e08333066a1ba43d48dad0aba1b7436f86530c0a0fac063869f0d8a0c8c09487ed0b3e0af411d829a8dd306f42568597031a1ba4730863b0db636b46c5878c8dd30f041868337066a1be43cd910b107d10462f584110e7a0f041868411066e0cd430686590db61b4c6ed8e990e66345439841bd8e3e10440de85eb0e7906f6244871f082206f4374434b869639a20dec489037a0f04244871f0e8a1e0441d47459e22187433080471b721fb23a0c30d0e551ba637481bd0e25104e2c2841289b716b426d472b866e0ccc392c59d1af6376a29ec3490a7a15ec76f90d90a6643dc650471f87820c341778337066a1a04306865f0d961b6c19485d30b6e380237cc60d0e3d10566cc8dac878317c41e085eb10250f061e086f908221c94256859710020cc419b848900fa16046d186d10d12105408b840f02d2119439547358c3a3d3a1e0c5f1078119ce6ed8732878317ac4098331066e0cd434086730e6a0f043fd473588221c9425684a10982165c230868f10010f0605083c08e57050c403472786620cd46bf8f108e470ccc19a8c1103051c865fa8022888f0cdc199859d088d10462f584108c630cdc19a86308e3f1b6c6ed46bf8d7e1722388c2ef1ced16d6602862f0cbe1b8473b85bd1c01123e3658da2882310442478337066a1a0430686cb0db616d4688470180fa05a22dac5b51d4d1bb61778337066a1a0432f86cb1cee1b1e2e18f20891f123c2084683822e05c2247c48f063212ac42884891bee1b843178eb30e2601f434180c702091a0e18c8df70dc218bc3718667030a04a40b785f1056e1804409448f891e21442cb8465108d18c63638180891f12242608493094217c441d881306160bb4789871300fa3abc30d865f02ee180408b82b702e11046376870110a212ac2cb8701082217c440944118e02211c185848906620cdc199833516e62da42478683072618c434481811bca1042380c6ed09121c0437f871106160bbc19b8335091e18c4333862503023acc73b8f4902521c0c15b811700fa05b2388c6ed0e211c5e1d9819c8e230cdc19a86590da630a468a87c48e031c042f88d15100d1c0634785f110011bfe19883370b0232ac74c46f785de3c842db8e768deb045c0b445b1866e0ccc19a860d0b611bb619b83330b3a110462d86dd1bed1a3e1988337066a16046cb86828b631a3c2d846eb895e373a373c20305b609ac1158c3300720072334c3210386094438e82e3056e337232ec4b918be1b9231dc335066e18322d8c59d088116567ab81728a7b12947798d11022e1b4c78286d88a772d4c5ad837b16a914e619082c31b99138618d8ea51c66070c1718599201a094226fc30d05de434c19485bd0b86368470044d58282396c0b380d901ba0672266c3170aba323a1b3c6db0dc218743178179067738f47c9419584120252025c23b00960652005c00b0ead0ce60058746806f002c01b418980160622167c00b0e6908de00583388467002c167400d80160032118c00b0e550836005823283e7002c32e41bf801614f20cfc00b0e4d0676005871e8337002c29c412d80160d9a077c00b0a7500b60058700804f002c3344023801616c2010c00b09c10076005802080333ba424d8f52802711cc60d400b80161fe4016400b8016004c2f580268027002c2f588110026025c5d686250daa30a400e40139022133426f819b0f66163c2c18b4515e6085c096400b8016008c0cf80190e4603bc15b82c70fa61ecc134911f205620143ff847b037e004c37b807b0336067c0ce81f50462202c0f98b4108e6149c3f941f38ed60bcc106865a837f1ecc17984cd09be066c408858f1852160c3658b450cae083409640ef901606740cd81f101de020437b87f3002611cc4088e5109761dac81086a48033002c011819f033a066c0df81f301de006411b87110dce1d2400e40198336004c118833b0dda1ad400c856b15e106fe17681bf056e3c5a0dfc2c7056e1c843d687490fd6004c37a807b0ca9002e011819f037e135426f87cf0b562e142f982310016167c3b3400b803208c42ca800a8033004c0cd8097015221042a48d890dfd002e005819b003218ec57045958462002c00c821704321654578863b817603bc15b90b48b2b15ac85a82b71ffd06fe0df880a89b716845c241bf837e201423487cf1cca1f4a0dfc4d509be39843e487d28343121487a40238342008c186802d09b5008e0168023061a1bdc18c83170e4606fc3c841a1833e0684186859506261f4c18c83170e4640dc3c84595860a0bf461b44db86261f4a0cfc4db033e1fe437544db833e0c7c26d419f833e16543a882310059165638b819d05da04b412d87450e3a18ec1908594846f0984096419f8eba1c5c0cf819b0e8208dc3a847418ff21d041778327033a096c3a2871d0c760c8487147f9841604b211bc23700591bae3a08751211a096c37581bf0e891f3e26a819d09be06841918e5710591eae5ff8c050f5606023e4c5ab0f87167c5c2433f9d320cfc36547bf9b4237da3dccc0517fe3e543d5cdeb1d4d1e9e1fa847708b11e8619290388f3306b47384795885e2b323c3c47d19ad1df608480490be9) (ReplayFast.packedGroup 6 0x1dae3e48a028eb309a415d902a8ea31a646dc827d0b5a19c45c2825f0e691a6613e86990ea209f43dd86998ed61a645298c3d05fa34c46c58a7a8d331dac34c876b04fa1fb43f587588fdb0bf48948d310fb21ba23f5ce4f175a03dc30447d98b3e25c23d9c2ef1f6239da3b5c27d0fb21ecc3f5826113b212e43528c090ed51fae54c87e59ca226f23d9c7b309be261c1868a532002179c7008557202e167c53d47df932a097c4de47d98f66097c50f84b90d4a1d1e60487468f671ecc54c44119ed2301420847d385e605e23e7c00f19711f2e80b88f08f93134c49c46719b7219c452f47c5812e37c23e1c12502d51c2629287091ce5199683586648f7712e4352861d1812391c3b5469985fa1d2c25c45fd8bfa1a623d9ca390f5b2e4425c47a99f4e27da29ec4870a791e9e2cf89b08f47302461489228f37033406789128efb2604802896a8e6b167c67746b78b3e29ba34bc4b90e6a1a92319c0a1013e27322bfc4ad0b2d15f608a801c8a6f15642ad857f0afa14dc35b86968beb17d4319406780ce1df2309c0670c2517fe03385fe8007019c00145f580ce17d234bc0670d2d1a6603386988987019c26145fd80ce17f22fbc0670bed0a8618e82fd04060a846894797875a0f5a3c8cc9f14051e366148a388f03155c618468f8d1e40ea3b5cc2913491d9e3388a7c8ebb0c8452f4759899a244a3abc26120dd1d464ec8fab14a51d2e62286a48e8f30a44f447458b3e24b23a0c2db1e751cf66278ea68e6f06fc37347338aba36ba398cde91b4918b61d78c9f01ae157431646bb8cc2011a13ec27d11be17ac4708731118a09f446f86bb10d636e438388b88e6309f42f888de8e5b157461844df89be12e2207cda518ba43a213ec27d0bda231420784b88473025c11c440f8d5a199c6fe88ac84fb103c44688e109721a8c3528bff0c3a30246d68bad1b86227404b853318ae09f4462440f881e238213ec6a50d5a187460486671e923444300827d11591cae2ae90a489bf325c26f472989721c9e35686671bf9103e39c88d5081e1a946048c2911591c8e32f86a30d960ca4363c6c7096d1c362bd841c8d771aec269889c85270c646028bff0526195a331c59f0cc51c1e1778f188d770c6435d88c5115a21ec2088c0517fe188c2f281c30b3e22e235dc6bb063a1c1c17d8fbf111a22b436c8c051eee13ee7ca84fb1f251b6630d86cb2246370a35dc5ed11c119c62d687c285230c6485a8291178913ee0338583009230a477986d3021204743038135175a1aec30a440fa1d212dc46c846108e614f44664337894a08cc1a786d8866b13ec1a8406780ce0cdc19a860d15b10a6e12c812d18ed019e14d82b700ce1c8c207880c8537019c14d8758881f103c32f86008537019c39387e50ce21e8c394870d00f60a6c26987368537019c391880d02820c8c72b816f0536212a394c0670e46097c406467180ce1c9c3f28723101a0bb419081c30f9619c415f8737186240dc2ab8eea8ce3070c0338723101a0bb4338871c8e4f019c39180fb10191c8e033840f0d961f2c61485ed10ad1c7e06383ea825f0bb409787e08e270c2c85a470980ee3f3c038801c8e070ba47d646ff80fa041a348c08b02d23c34017801c8d1f181436f8dac8ce30afc3e546599dee16c410681868b6303742d8463b9cb60cc42d8c0d90039111e19281f3030d0cc606e814e837b154c61784231a95019e31d81bd088e0cc403385f1100d111e19b83350b62111c306846b02521b6c8728df70e5118ee1988067037a1fd4403846b0b61111e19b83350d22111a207c337081d0cc623f8330881f0cd434043318be2019c25585eb1026130403381bd0fea127c198880086cf0ec4010433188e21a3a033c40f0ce218ec186865905da019c2508337066a32f419887330bd6214434083670cbe1b2c37b85e48ddb12847114671895611fc6fa80678c76019c0de830d0cb220cc255847f0bd620ec376882f0ce2105439646ed88e21bfa198c73306621c2231dc1bd00ce205c31d86db0dda37d425684ab0e5220841858dda8ddb11840de847f0e822082022cc090c3a3d240228d108d3f12ac3d3467180ce20bc338830b0cb220cc25583f51d5e197c6fe87ba8ce7067400e834f084d19c60338485105d0f0601d8c1486670db41b784c5000a0d52033c3330782019a32cc46b0e550f0619a8337081e1964370830d07823454339433186160cc220ace59028633a41fa838d88ae144c66f4333895a019c20790f480cf019c19987270e06360c3cb8337066a1052199c5eb00ce103c65e833300ce12b420781bd09261bfc338874103120e3442846718e4e1c4a199c067066612b40de84710bd620ac60b8e991bd21f62199c067095a103c0de881d06661c0c65e849308d620fc0c4838d99aa050c6588456866706f440e833510321e5c23583251cae20fa033c06706661cc42f586ed108d0cce0de833308e21ca2199c40f0781019e34f80670e610cc6066872280cf06f440e8331066e0ccc19a87270d021834381861b0ce218a45e28f93012e031c080806707191a7e37f840f0bd60f0439e440f881e1a7a26dc28b09b51ba62d68b848d3f118423f869f095a305c2d68b850e82167c3ef469f8e821cca207c337066a1a0431d865f0d0a1b6c753846106620cdc34f840f0b6e180234fc461090a))) (q (q (ReplayFast.packedGroup 6 0x9e0ba8047004e12e4352861d1f5e117a201c61d0d4a43a2013c175008e0dac17984b90d4a18746048faf102605e404b8c290902050c0138a9682eb011c1b584b90d461a946028bff0d7a18740ba8403147a129c408847907ea12bc24e83ad1b1628940c78151018e126c3754175808e12e43518c05146e05d4408cf69123505d60238809147a12e435186a50c3a19d40ba8a35099a15d44f0440387a23d3c51a417581420ebc0ba84031945202e30e87ff8cc237f2023c36b0ffe1ca487384b90d4a1ab430e866717f6011c08b891909023a1c16388e88fff0dac25c86a50d5a18743338f1117f6045c3ff8f830e52011c7308a288fff1ca425c86a50c3a2f1404b8f1106d6206424081430ffe11bc0138763102d009e2a984a9185e397c6ad83d707aa009c72647ff8602291426685531866279a24dc35b07c90f467bc90db1f050dae1b5849b114a0bcc25c86a30d4a301430e8c0902f23ebc04b88c31852232418083d110ca1e8c40047a588e612da24dc36b09360c2c25c86ad0cce382425c86ad0cce418c063817d008e035c3ff8893040635bc439449b86d6126c3d287ed8e36219a3d2c49b06d61e941e888cb09761a94356861d0cce3ebc730880a8f4b12e435286ad0fbe199c1fa87030f4a11ec1c647a5831e1fb224dc36b114e218423984bb0d5a199c0238e6111450f063d1889286d71d7c24d836b0782417c23d8b7a8937439c1e0881906020bb424d84bb0d4a18740bc80970f460f6c266890a89371ca4239891c86d70f041b5905b09761a8c3528c050c3a3da43d2436ba1ce20641e0854b060212e4352861d1e222f1424d8097095230bc6198e5f01da209c117822d01ea08146ac84fd00660f640da84990ece01c463d836a8f4b24dc7d7891a893725247d7891e88bf1d7c49b43c1878212c42f983d18a96129c18085df08f6050c3b183b4878320643b183c120b612ec3518bff1cc213343d243c19cc220643b183c108c2205c6178fdd1cbe1d8c0a1854b095e39640038cdf182a117c24d83d08ec70c041928575043a1e8c3b180c489df047c3c443c19032050c180854b0782063c1c6849307f6177c2c98e5f1ab613bc5d343c18782204440bc4bb0d4a18741ed84cd102d0f0661784a91fba39341e883c107ad209e784822c90472a0c7d78a32871b050c257838d19a91e8610187a0904311cc45f481d8a4a15b240cc4b10be5205e78889e490271b94865811f1515204623984b90d4a187412f8a090dca278a3fcc0350d411f7e30e8c090fbe1fe446e8faf1161203646188ab0ff621a2405c8c3008e22da403c18f0b5520161fd85408eb700d401f81688d5f1d6c01a853a81631abc058801c9003327c44a47ff9166228c43187fb861638223fcc6351e411fd64f782bb13c1054e0a9814d00391fce6678a3d0b0228da3f6cdfd11451fae18686a31df61ab23f2cc2910c11f7e46487d1985222923e5c4931a99154643488651d3221ba2a0c5510a820082357c6af00391e966c589ee870739143d28383176d1f26186831721890ed625783f51f221bac2c4849d0a2616ac011818f076a43ba3ddc34d18b11abe37d86ae8a3331dc6b68c4c86d7117c3dd8456839b0dac0e685188f7711842cc87748ecf051c3b347a38a9630ca3cdc14708ae01640b4478d84d640e23bece6514c51dae0a38dd08d7f167c35f4767827a00723aec5851b16167c15d8d9e8e8b017c00e47178b3e33046c54699817217b42084671807a06da208c4110bd602e2319c1cf04b110463198a99017209f452986710d3210444a9469984be287c2ba826113b119c63198a9904fa2ab4788861d0cc237f452946338c661a6413e830d0ce209844ae82ed0972429435186ad0aae2ffc3338e010652166415b8e2d0f4d00667738ee900323b1c38b4633817218cc34c827d0eba15d43a2475d84be12e435686671bfa27a22bacc2f043a13f41808549186600e410183251a9e40e47508575033e1d4639d80208c671a6413e87510c661d5e25c90bf0d491d4634c80b904fa0c042a584b90d4a18743a8825f1e22284a3a2c27d097242943518557180a2ffc7008f690f961d123a8d09b18651a6605c827d0d322a343f285490602133425c8a030d4a30cc30e809702f20bcc51c469984fa12e4352861d0dca28e230bc1350a9f185c001453f8a9e14fc01040b984fa02e434c875713b639443a8475781721a6417e8d310ecd1d462f88ab48d3302e413e8a9b04c2097c4ed8a2113121a643b38db90642070c79289548d6f3d8c0234699817209f454d826113b6097c510820313121a6453e8fcf058e35bc0e19019103e07cc4aa469981722ad454d830d05da12e4356866706520ae452a40b984fa1a6405c85f10ce21adc3a88db9058e070c3ab82ef04c2241438e82bf13491d5e4de89391c8e35d430d47518b5a2e143d382610e8f167c52f46f78642383235bc95d04c225da338c7570fbd02e634c85f10ce202e413e830d0d6e1d447598629180a302432f86f68d6f1e8c3308dfd124502e634c84ad0e8e0c940c587d101c608345978db90ce22e1435b854d1bea02e4242877c8d6f0c3413e87bb0d6d19c63a382030ce224e43ae86cb0f191d765ff900f1b161d72338c6710d311d463e08ea68e8f09f43a8876b04be244c3cd8f930e8e18a23ddcf110fb618942db86d51e41) (ReplayFast.packedGroup 6 0x22e44838e611cb62764063855d07ce275456a895e87cf0ebc1f7860d0cfa0f9a45cc77b11712b6e1918f3a95ab01ec16384d4959b29247d78aaa908b080c42246bb85da065c0cc87e305ae1aea564c2f31fcd2b161798d850b0a3e82561c22f01fe0b8c1028ac19cfe0aaa55fca99157b36146ee874e908b1edc3b8832501c204e409f8845005a35f2141c2b905052ade0e18fcf10620b1c55b4ab980da007255bc0df01b6207c00e4a7b865631546c2485186022142195c11f065528a64ea89b3065716141954971858e3f5a4aec915143627ac15f8faf184a422a4a4c0a9137d04be15e812e920b39dc1948309122923c61f784650825239e0cb81990cad0bd615d82f491c30ebc2ae88e087c316741f048e18b3a366a21dc43b07d51be61d783190df11c7e3a18dda888b0d742ae8445088204a4246871f0d89237e04b807e87e717fc1f948d9875e38da46acdad197e23362cf82bb115a09a46df46e3893e10a200ac30b0b3e0af46d98e01018e1b7437182530ca6199c0dc8015052d232e3e384108f070bec3c140d3861a42d4053809d0c021e2432f8c0517fe3ce4069486b90d60db200dccd30c360c3400d8eac8df30fbc37c421f83fe087a462cf891bf922e618482bf0fce37f485a87890cbe029c04e8c0517fe034a456c2f30cb5034e7ca8f931d4e0424069859f0c2d1ade2cf86b6913b00b408045b9970a30b45c485b9171522361808f9f0bbd0e1e5df8bdb070e2b4a43dcc7b19be41b2435c76d0a1d1e3610183210f19200e5638bb91005143e2878c7704a51b0e1d585090745184e08486128bfb04a434f43638b421b0a1b0c36106c617f242cc59d0a69215e6d689fe90ab18748914853841200722f0c2090bc121461158fbd0bbd213e80b896e909b1674856484b99a6221a424c0bf140d211e35186a517fe30245d78885193222f2422c0e11eea1eda421c56d0a9617ca39bc5ad0ec90a863db80e1064a344c6568c6d05421cdc030856119ed20fe2ce90c6907b1b641778efd052608446e141db818e076a27dcc290d96301427d483b85f21cc241cce3310e5138616184e0905b00b43d1407f80fe041a403c5611ef91cce73289308d57036c06f801c8c83070c3558d6e8c43403c6ec45e18206041401780c28a6b398c2f0421f85f214d466980a90c3618847a186570c82087a281c317209d072e63b850280eb01d408341bf855e0ac4171826b04da072c0e481bf105917ee4038454800717ec001434b894e0d2a29fc03f0a7d1c5e18b8732854b0c4c38b412f862204ba0ebc2a503ad20762a3881c89b710c426d47a386021e8a419c0270d3120c61018d6e834b0bec0d2466d85da19b23f0c30b0fc10f7623183dc905f0c042a585de905b00b4117482b862e157464647e58b3e42b202bd0a302f1012e1018056804f009c4158eb10bda0c74101804b09721a8c352900f18121f92415c04b004e17b475884b90d4a30243f284d3114230a444947e58fca21ba414c5b317d50a966a982a50546116a413c03506b1205e2d2901a8c6f320c755822a8a230b240fc4057839e0744172404b8096015c895802680af009c0258eb1063a080c17e8e1b0a222fbc65780571f3218dc13884c9036a159c115451185fa386c6628cad0a223cac07c473784060bf46628cad0ace077c1154637863a080c31b41d184da074439b48138b0a2542396c3f52225012e013804b1d6203b22a0c49119d90fee7fe81b48097012c01390f105fa2c3c07c8d311d862d2c11d83fa8a1b0b8c08a86fa87f70334473428f87f60a72131c4c9189508fe117856d040e1432025c72d0096009c17e832f063e03b404080f8809708fc013872d05fa0cbc18f80ed0416204c18d832716ae2c3c598804b1696423c69a8068809708ec1478263009508fe09480270e5a0bf4197831f063603b4182881302b62c3c5bd8c8f047e11cc2a04813804e1cb417e832f063e204607680f88d43144c630453f8d421ae42ef4531894e14fc2ef8531004520362d280208af30fec2bc4807998e115a400cc771af20ac23a6c14d0e9915e62d285788fff15a40fc47df8df608da3b1cc2912a11cb616480268e4f350c117467b806a42ca313cd5708a9015e10182fd1baa315a019c20300ae020c0198f30881b2b045c4840d16d11506487862713e1126e137854088f31494817445f87160e14562440381da02c21e0c4931ce90efe2838c60876b0bbc33b436b87ea11540318ce6808f362c53c402786d6009c02388a505e60eec46183f508f212e435186a5180a187433a8c09219605e408b80971f0623041d78c2911920c0425384291cd20d041df8533076a21946198800876b129c180847902861e8c1da43bb88063eba023c729008d05d61d783e4808f0dac0238479004e0bb40ba886109721a8c35286ad180a187433383bb17f105d601384df11621cac3b18892808f009c023817509721a94356861d0cce3ebc4064175804e011c0ba872721d20ba415f87630e5a226a1d6c30d0ced05d63ef87fe808f009c17688ab081e43a445886a30d4a0c045ff861d178a025c6d683c0804f0dac0238175004e0eb425c86a50c3a1b9486581171f061d7c49a43ad86d6009c23c83f502ea011c25784b90d4a187460486e52196045c7c1907119aa0d6c2898c291522129c24e8429075a162433d80c7100d)) (q (ReplayFast.packedGroup 6 0x179482486dd1532194c23d829912f204a403d8d8900de05a4057819c838f107c00a8a6104d224ec0e38a8f14c23f7c2cf831119a6186c6028bff0c9e3e1a0e3c015083e24ec5028a610622167c28186db1e6d0056142841f0c661eac7ef81c711e600544b941c78a923b5417881c7125e09a42cf865b0bca084436d8b8f0c9221442d68d8f022e11ec1fa870c838f180432f8bff180a191c31187e10b323d1c0e381c5025211ec09684ea8f57096c20f872d918a27e2319c8c51451107e142841f02822b5419886c1120a185e25388d8883f185c20f8a050c6625e2061d0bb01860674787467d81b6399a334c47b0e5918ce03d82c7038639cc0f88525036e00e40834617883e0a1417884a7057e19a42a4867d11e60afc17886010c8e1f84618865f0b3204a42ab8c050d823e4c30b80c70c66258a33ec549061a129c16385df122a18043f0865f02521eac36081c90c2d19a615f841f0cfa006c3dd897e8bbf01ec16381c31f9e39cc0f886170a4a00140db441f850a0c5c11a825b127619a44bc8549094e0b1c8288d8901160b3c20f85df1cfe1cf616d88348d8309ac0918dde8cd32a3c4bc855d0cd217a42ce8a99029211ec33f4669875e157406b8da8850b17b4142464184d22b12142c6691fbe0a1451d8a2f0c8227ac2cf8aeb0c8f3d8c300464184b628ea142c6691fbe0bc439e86c1152a29842c2811f04d20a1432086471532395c3778305140a07fc32b473d85e219a47ef86c1152a24ec5308585023e09a42cf873d05091b0633486719bfa2314330900714ed19a63388a3b149e19a43b8825b13d519a6175892509a627ac3608a5312da0c8403d82c7038639cc33488170a4a067a360c30b0b3a11946498db30252031c4b8896c8ce31b0433887711cc2281450d8a1f0d0b0c3429546718d821ebc254854912922a54502868515320524338897892930afc4a484ef129d2526300895d0cbe19841fd861d1f5e260a3d7c67d12922a5454785851b0e047c30f86890f5e25e475e8a869293006c555880b90163eba342cabd0e9e0fbc04b86850f2e1a02360c6c1182e39844a485491be2025c12d8abe9293096c54a8949151d1b0612d86c0957f2afc54a494992922afa571ca0515c62852514ca61003629c2482c979003625fa33eca050cfa285246cc5490c2d214617886491c2e0b5a1fdc31907f51eee0e187ba87f730145ff8f931f2a031c0948e411e360fea3ddc30d05da1c744838ead1295185e119861682970c8c19881870296040a393c9a70fce2762375ca050d83134c49d46bb92da09a44b9468b80fa121c0b846838d0605ea33fc07b183119362358d90883f01ec163816f083e059a0a5c14b0465192e2438ede841f083c32b46418e9e37b4564461787aa0f5c1a783b3003917de2c587ba8237046c30b45c9857e25b21fdc3210c810fae49281bf12d90a4e00084d313d50a2603e8ef085033dec33f88d881a70e3472c407586b60faa000c0011fbe006c180854b01a601d414041998c92066416b4075894e20bc7ef82e90602152c1448075111a0b8c17082050cb202cc70340758af601ec03a8097016602b410685c91e8e380436d86dd0c3a180c149428985d224bc48a81330cbe2412140cfdf0c9a0a042fb8e5705c208bc393822b01660fec2b642818c9a0ba42fb81431cb2395c06e82df05c23a7c11782370346025c70e811702f6187c3258281051209a42c28a768c9b0ba44978915129e04cc323832a8bef3b2c1748f471c021b6c36e861d0c92194c3268a77119a286a2e4c47b0dd61a847c8429382f6172408b902c833307f44284075845e01d417182e1040a1962069cecb05d20c042a5817d216a241404b865f045e07f414986bb01a627e2000c01b033200042fb8e6111e5193608f85851b0a369c14445f78602152c4798331182e050472d8323092203644178f9f05c60ad472f85cd8672381c32c43e78b3a367c79c42b599e2076415a400180f60b1c0df8915057e0a2c1f38149000211ec0b7400188620ba44a7811f0b0a05bc0b38461090232444a283431676105c000868b0d0e1854312864d0d8232046c282891ac217321f3c30d12a617dc2ce8f39094e1b7441786030af61724230846b02de05c44a2814507cd06fe1808c17037e124441745f792a614ac4a741bf864639840a082c715aa06fc72f8cf083330a2c17483010a9605f418582bf216a24143c487e1012e0274053865f023208bc60281fd1f26195c02481990bee18543f3813487cf34b472e401b80360f9c57289a707ce006c5728ae914523b8c8508af18b5a3d1c5c24aeb924a0384828896c95d302a4148c291145d2b967ef8ae5136609a400a890721421edc0d389d8802b0ba46f1801504961c72572cfdf14511946328865305ae1b740fe85e90aae1c1200dc3e715ca269c3b8801b12492b963b882ed061a2b843bd89070fce37f415f87e10cbe1e2485a8c0517fe0ebc08e8119023e02747c98ea70d0201242cd800295c30afc514467180f60b1c0e18e7302ce07c4292867087cf0f9c5704ae3932e27e418682bd1d590d2e00e819d06952b8633e89ea94530c34756467d861a265c15f8eac87cf0f9c33e48d5875e38d21f3c3e704b626cc18488d4848326cc15c826905d209043238a2895bf15746ca48b9833a05a21f3c3e70cfb096c4d343e784b6) (ReplayFast.packedGroup 6 0x2ae2307c9310f6a251a01bc03702dd17ee35b8a788bef319c2fd45898c5a019a25ac2fb1c9641dc25b8c5f0c250f4618a81c99c9641dc25b86a50c3a0bec40484050c25048609084b48257134c033412188e62a22055c0730039021e36d8dac80cf1aec485883500ce0f4417e8d3113be39942cf84731b661c744f1406793c216244f086bb12160c2c1e8820b106a03cc3c282ed039211a46da905720ee1a8c352812b0c3a05e40bb8087004a019c30786110156235409041c993c20f4441a82ed0d76242c185878513d2046c4f386b713be05240e489e509720ebc35186a50d02418c6458c050c3a15bc06a80d117f205e408580a70005072636083010a6236f430b81c9037d046e176830b08de43a482b867720ee1a9406a80d1057a187408d817887a31aec485898d05ee17dc4f68739081e27944f383d1102e27a21e8c4a507a211ec1fa89e30f0611cc65445f78bee17b44f045f7931a0bdc35d890b0f0a0c2c2fb86c713d917de35d890b061615f44c688350d76242c3c289e9107e279c2fb912513c917de35d890b0d6e277c0a486c107ea11ec4c686170a9204b42fb800513c606dc2398b3f04322f7241fc30b08de43a482b875320ee1a9402482bd0c3a026a41ac8930d761d7c4854723902e20ca363c723081e30145fc81830c26187431286610d4a1b5436387108c2701243098176905b39944fd48179bf21a8c6da409b85ee430404d811b82ee009408d47bb9cc637da3c6c3df1c691aee3dd878d099a1aec3dd89e11d6227a42ce8469063e39941ee89df13ce075616281411a623f2c56a82db03a91eee26686bb13c21eec17e8eb10fcb34c431947bb8d7613344f08eb113d2224c19e898c8f5f11a473244d189a23ea23d5c2ff1ff11d063a08d308f1b01b406e81048ee719c4419414f80ba053a3a3c6790f491c9e2348f028e3b031c60f470d8b3a1d1a377c233020d1b5e2318e528d771cac35d872b1cc21f944ef46bb909a27a2339c46910b119c6234883e8ca302dc6c48530866f037406c8ef7033a0cdc2d84641816e153484b82288c6716b439a8b848b9b2ffc36c458989be27b21cfc411073e0c9c23484108afb36d47f786a28a6302dc2a68773045114360e1807b1c360b74164831d0ffe094210ac3151bad01ae36c806b042a42d227ec4a50ce5117e16786c10465107e23d8e8687d701cc0af857c86cf334469e434d82763fda15ac3d517ca0d341b3429384822b42148c3a5214e34aa142c2db1a45090622f8386840f2b4c83e837f159500560ea82aa8003005400082290a96352c02080b7185e13f46c481b4837f0b8417182c7055500062f68000834f025c85b4001802a152c00087a3012e002c7ef8845034e129c85b8a3b14c224ec2cf82f3062609a40df8ea6834f0054000884500161e8c04b8285034e24944978a7b129d069e33882908017002c06f878d105900060d38979002a152c0d380010536081417082e304820c04103841f1dee19641498005005900060d38979002a0ad420f81a70482152c1808293012e00044b64293845e0b8472b8af08483069c00a854b05260a6c17182e1040a0ad412083310b990ce619c8e068527069c00a8293083e0ad610381a712f10a4e2a583010282305c7308331092220bc72f8f9f05c60b8415a4207834e0a4c4bf41cd9b5a0bcc13481be800300045388a7b155506fe0cc86da834f00540e680b3012e06fc7ef87c915e2069c20f8e571cb20b7c2d88ef7216a0a120d3c015039a02cc05681bf0a960c040d386290c5e187437083eb094e13ac41786511c3216647a385570ece33a423d856d0932116c2848023040e14c20e6c0150a960c0411782e1037e2bc40e68e57083f24ec2c4894a839b00542a58301045e0814103822d035606b40df81a70c5218bc30e86e107d613ac01085230ca238642cc8f470aae1d9c0e683f5033a14320dfc0150c66177c0df8241034e18a4317861d0dc20fac78f841e834f3e4c32081a68bbf05142ef441f858e0ac4360841e8ca33a9c370862f0c823db450246418526327c50a4633858e00540df807b0a960c0411782e1040a03fc7478ac288570084215904687d70fac1498acc8bbf04ec016458980022492275c4a70b1220ba20fc1c900590906120893a87d72a547d78a3a8537129c446428594c22a547ef8641147509061938015129600041f541a781ae2812037c3ef08ca110200dc2f103fe2b7a00ac5ed002a269c4df801b00de09040d3895e84830c344ea8585023e1b5c4ec8e610dde09044cb406f802a006c4d389bf057e0ba448388c51bfa1c9c3238c311366197c33081490b32155c602861d1f263ebc06389d508f6116c269829b132d006e4df801b139d00562f68285002a01bc20f8925034e25b220fc0151476107c7ef901c883f00541428a3b00de134c4f5854905ee129c2ef85c90fc21c7409481cf0d82185a037ca3b0036292200ac5ed083e3f7c00a806f14c209a417883130b3e0cb450287b70252194414c406f802a107c7ef828500de069c0e384eb0f6e04a44b986bb1f92261a275c25b12c5071e23d83f5025a034a0d3c54900f641446c480d901ba02d40ce8617041a3bdc0b4816705b60b7c0ae8f6508361502037ca29003609a412d8ae321421edc0d38aac802b107c7ef8285002a24ec530831104d2071c2cf832d140a))))) (q (q (q (ReplayFast.packedGroup 6 0x2a40ff86db05ae18740bd827704e60f9a07dc7f514b502ae72d833102820b1406c86c101561352026c0430036037426d831301f60a9435d8269066e0cb415d859f1b1622b40ab86db0dba1b7c37081290c3a194c30286791a360a5c063804d032e1c5c4ca4197832e0bcc054820102f617fc33787a506ca05d2196c9cd065a284a19bc9bd065a280a152c7b70252055c52a85ed1471037672c80dd01b206740a1847b0e020e7a0abc2bb04d20a92021c01b00861aec0c68157066e0d9c11387a886cf006c0c6833702ae010c35d863304d730f479c406b857201aa0c6c4a5182e396c198814115aa126406c845f0d820d9c00e819d00e640920abc01b00861aec0ab818d04d6161c19bc4af028611ec1fa845719aa0e7c3508f7884d7006c02181570ce2063635d89fb0576167c6c586dd0dc2180c33c87a5141e01f41a4848707560cdc28d85cb1441055e00d80430d76055c2f681c7031a09ac52f832d137909ae462825b1361063600d81c70b5a17b40c6870d1709063600d80430a05055e00d8043038e18ca021c4a5031a1edc070894b076609ac24c813f027208340ab8233069e010c6be8d3c866f395c72c82df066d0e7e1fa80d284d706343db83b3092e04fc09c84fc834b220c4548e391161039e839882b1401006e13581a51d62039c00d845d0a81039e0d281431d6209ac00d854104c2268c25c90ad0d5a1664333895b0e06084c4d7401b834a3ac400d814304d6222c45588c3061a37f47e982bf0cbe237475690b50ea62ffc469809708c2380425485490b32039a0d2c26b034a11b472883dc834b0e7c135846d0a82394425c89d313461a8c35282f317fe18745d78177135e045c0a082c502ce138469d81a50bda275a2a0ce51137511b61cf826b003609f445588c3017e17b446e439f80360c9c1cf445d84c20f76266899284d7006c13583bb0d760c942a0845d08da0504043859907ba1a622a0ceb1114a39444ce446d88da150472889a48a83118c72989e5133511b631d827c88bb104445286d7133909ae135880b0d7509ae00d826b0282202c22e8261215a1664109895888bb0a3423688a71d7a21ca146c6390eea0adc2cc883884d7202c176826b04c23c644cd426b85da3c64451420f861a0bb435186a50d5a2ffc30e86671c0205e4300828d041d084e1638e32810f0b1422e401b8e621aec179808702820c8c00d82c50426118425b86a50c3a05dc08b816700f61d02109c32304d5006e0438e610e6227cc00d89d31432096c549401b8a0628044dd801b1b5a2a2c5ff82130db22a5a281c7e70d75021e39886bb13e6021c758850314ea274c1968a188a0727cc39880870a061a0c4a4450393e61cc404386710a81021e35d8503142e021c5004a178d7625c415c8a5c92e3395c18282df028639643c48753022e118470e897102d1140e35d8a170a06280250bca1713a6096c50c4a17942e29764d7825b13e9285e5d78bfd0e0527ce39883bb0d7525c603985b086c711a41b1468388d21cc441589931c7217b450e401b946e26ec054897108c2119c541807d0d06280438b801b018e396c52e468385e61edc3b8812914ba09a45d78fc90db60adc30e868292e320ac2598a010d461dc45ff9090929311a4398882b142122362f68a168feb17b45394797905627ca398c94b12911afe72d8e61018e2a3438b8a028c772794451461f9cc210421b1c2bb06c5161e53e832d13b509ae0a0867f02de3cec039826b0c75150644686bb096217b42c38a1d0a823e9c4fa45878bda3ac444686bb05e612c42a0861f08c6161a30fca210e6227da2c3c11f07de27942c389fa8a832234758831f182e0b140a08d310922126416d8f3b00f619fc6c4848b016a149c82681fa810f29ec043450393762a4c00d8a5c850f118c60d42138d760bcc2a48213182e39841988141092e37c42a0809704660d041358115022e41cc0bd861b0c3e2ffc3448dad14023f8450142138a921aec17984a904260a1c72b82d91eca15ec28189ab120a0aec09986be8a0736b436d850312e220aa143c287135626f44f289ba850f36b436d861d0a06297c53d8d8507de025c3cb860c84271aec17989ef131e2804134811f13ca280c72b82d91eca15ec3fa8287158a084c4564a7b9376140c52e488d92961edc070813f027208cc07f4187831622340c34a2991d61cc447749e58b3e0f723a1c7431b1527861d9871d01be08cc703801c93bf394c43746618d961b4c602860713bd184e32f86610c3a184a4efc1810c2730140c188e70c2527064e088871e9e26e23c6c8171379026e237830b05ee12dc82b8c8d20ee1a8c35287eb00921874202878d0135270e17d861d18123c8c0bb41cb9d4e3e54311859903951b1e23786c6931b394c4e049018142027c480497188de29724aec481089e0e924a5c7b7027e04e43b880e1064a01cc03d885092930384082490b8e6e1042425c84b1181241623789ba91b3323474e8e4b1fda41da429c31920ed0ece10480db076602bc04a47d990a61f6210bc2171681200e7d286a48a5b2b1c4018bb90a5a2b3a46ac4931bcd061e0c3818b199637c2446cdf10076150242cd0c1175a275a429c4310e6d21464298f7283a715840e9483f85ee05da41ac34f08591e1629383a88e3b0414081806d04651b1e23989c28c5b184c0c0461180e6) (q (ReplayFast.packedGroup 6 0xdde080801b01d60da647e91251269040600d80eb018a040408e83690a7a0d2c2698a0686d312c41b3847b07ea0ddc1c683690a9217ca1c6c4d313f90dde269898e86d311cc25b86a30d4a3abc30e8b6f1be10d9e18c8727096e1a8c1b2cc0517fe376c3c8411d899a2432080c0eb018a0ecc080811d06321e3423d8111136e11cc83b8e9d217204a42cc8f0b11b10d867d384fa823b12e4352861d02390d2e03e848706921b0c25285490e42192a080c0c5003603ac48d88fd020224f429e8c2912661d1c36941018a920cf449c8db50d461a945ff861d193643042ab809704a615b41ea8cf502010cf62a4847b025a24cc23987a50d4a21545ee433789a62822196c2a5065a12e4352861d1812334c6148908865b24fc009894c8473006c11c42d389721a94356866702450a9647c891f0e72249a11cc4b90d4a1ab430e86671bfa08e2091c61d178a048c5fd423991f2334c48f420f803601f41a484870756149c82c420182ae1c6c487825b11fd055e10088f881d7393c075411180fa0d247c183a306d2067206cc4871f69031606c80c50222055a0cbc31501ae41820abca3702ae2a0c03e8101031f025c72787d282af0ddc82d411188de031606c84b70d4a18740628157146d031606c84b70d4a187408880d9096e1a9430e8faf133a430404b8d7d036203644ce80c51eb1061e00d818e822304440c340d9818a03640cb820f05da0c2c15f86770bba01f4363420f8256268c23782ed06161d4c25b82b70d461fac6ba899a832f065c0d2c30b0cca3822035c2ed04d201aa0cbc09b032e0694100c25b00cd069635b8473145628fc75e8968832f0bb4185875320ee12dc15b81290d4a25a430e807b1e6a05da06cc0d9032e006c18683bb11de01ec11c8100832f006c0cb40d987b6006c06c419788de24820c7c91b077624da0c3cfaf13390446669883f1516047c51a40d991f212dc186825b041e036464640c588c212ec352861d022203147d781578fa6025c6be8974818b118425d86ad0cce1fec23084bb0d5a199c352801b0189044623084bb0d4a1874088899d023b3d14860411188c212ec352861d01d73d145e240d980ce24642ab8e4111d1031630e8faf0fa6432c091890281570444093404383ea0b2a012cf0718d5006e0218025018a006c0128043082212bc0a18ce9015603640758599097242b4352861d1ca22702075c0ab003600940218411095e050c674859908f60fd422b835b1cb2031c72b90a1060a179436f860507d215740ba889881b3006c012804308220364055c0ab00860094062ceb10d3102ae00d8043004a104472c80ab08f60fd4257814308ae12941c6805f01d60d2476d40ab88f60fd4257814308ae0c94062838d00be038c05540d9895e050c674847b07ea115c253844b01b2063c360838d00be024c1a540d9895e050c674847b07ea115c253844b0a2616ac26b83b701263962044c61d0d4a36d2012c0250086022406c811d02ae19742f680bf13a1055e02180bf0bda224208ec9a1110617b434b89a881b302240128043023a04c43f380d8823b21344ce40898086009417b8e51023a055c2f68187015211a42ce80bf096614d438786a30d4a211c5ff86bd0c3a19d472d8ddb02f6031c0444187817e235a0abc5ed024b11a40d2411d9ca2009402180fb224a0492044c2d3023a04641d7855902ea328c1e1860d0112139c1f88360824b1f9c46040fb9ca222a445280a90ead00960ab801b09721a8c3528bff0c3a009407d87d3012e02fc5d785ed094a26d479c8141182e2664360844709320d3c1e940fb82ae00942f6831f09721a946048431008626a46e187370a6605040c3402581f612e4352861d0d461a3435e8bff02ae010c00d817d032e432c3e98119004a02645d784690b3a1f9c09280bf131904963b484690a9200644db864d06ba110424683e5019204920cbce031339055e19e80fb808603ec44181570bda22441b18c29110a1b2c0a08bff10e23ce4270888082af010c44181318fce221a092c54f0261048e178830d0d523ae207dc01b008603ec2f68123017e17b418f84a5086211a473284b3117a1a8c0a08c1717fe1b0424b8f391142111c0438fcb024a0d3c28a8cf10859048e25286bb0f5e22c423488a321aa050460b857b0d82111c24b8125106903ee02180fb109a229405f88c881f7006c25284310a9211a425b86a50c3a430404b8737182e12641ec8ccd10810066243801881b326e432e899c815706747a9404d888e048c0b5404380360374021804d01f6055c06c81970d7602ac53789b10f520c5c10f41978ee2065a06cc15701f60134021801b01ba065c72d83310282036418686c1033a007403984d502d20adc23083b4832f29bc39c89b082af1cc435d80bf009903ee02680fb1f4e1aea07dc0fb009a010c00d80dd0f6e04a40cb81571349065e0ab8743148d03ee026873106c61aea026c0430036037402680fb032e0a9410080ab81561afa152c771040329f42f68a5e832f010c00d80dd01f6013417681971cb60cc40a080d9061a1b040ce801d00e613540b482b708c219da0cbca6f145a2b844d840fb809a010c00d884d0e6203ec72d833102822b5405580d90d82067400e807302d2118425986a317fe25846ed40fb8d7603ec2348197105617b44fd419785e61f244d589ef1bb6) (ReplayFast.packedGroup 6 0x55c72888a70bda1eb472888d082af02bc0ab8123802611cc0914157815e394417b812d008e000c085847300ae045c25b86a317fe3a9c2cc84b70d46301418c8e650afa3e5445e80b902520b1423d845b100205b2096c0af0006055c164807b1b1204b4828415782ae05fc56c415782ae000c2f6897c830f378c536417f85ee187460490c1043617520abc0af08e612dc35186a5180a187419d90c0825b025c06390c10c36187460286a502fe12dc0948ee0815f011c05784870006061c1648527010207ec66683aa815f02bc00d8157003602bc096847302161eb44ef4187815e006c728885a82af3944433412d9ca22182057c003008e006c08580af00fa121c60f810702ae0b14164818711d102be0858003008e006c057891d128e160c7d380bf1de624a44a18101822e0b1420f40af8036042c08080af06590406239801b021612dc352861d1812334c0968101054904b600d810b08e612dc352861d2182025c60481b10d6a370c0968926815f000c1648047003641446c480af0326069418d8d310a1a0b3c16d8ac0825b011c00d810b034a03544f08473002604b20d2c47300261cca0c9c4731056019c73289e101aa24620c3c8f51f4e23aa023c0470036061c48180030bda275c4d18777017e0d820c3c10b008e0eec40489a882770bc450e827b14f1011e7288003008e04ec45585ed0f5a237209dc46f1ca6042c02382f70276103c458413b823e015a035c13d029209c2023c003008e118400d810b00d604ec03e8c1f020e031c04b8157058a0b240c389851852311c42c4187924228ac1888edd10b104ee035810b008e006c09d846908e638844a0881b154a34443658bff1b1613ea01bc03702e1055e03e8037222d04ee2398a3e80d711bc0234057900612da023c00302760b24023831b00d6052409b82db055e16648578056808f015c09d807b00060b240858157008e12dc42986a502521874880816682af015c085815702470c640e44057827601ec00182c9021601ac00d805705e2048c0a4850d02ce045c0968c290da6181c3bc817a825b20ac48b4123803604b461486d30c0e3e9c49587dd1b11015e16489271242048c17d805702920c6c09b850d0d960b6c0338bff055e0c5c6bb413b8036042c001813b063601ac0a482c51a620b6c1578599215e23d440488ee8277042c09d8c1b008f12dc1dd80470d4504ee00d810b0276055c17c818707a2019a0c3c003063a12dc35186a5181236947bb8a2a82af3994518413b82460bdc514812c808f2ffc023412d92a21d744984123924e248441d8918824302a421c406b8006006c085806b0776048460d8ab082431eec4a8876306c61b2c4958bff1e72244428688ee80d70bdc0358121124229443de8319096904863dd840f124d042e2f6800281b30a442b640d19bee2a6a04dc8f900262422035ca55081e2932015c02b032617d40d4405b8fce104202bcda5124d000e00d806b00ae0da400180c70c11015e02b80d100d6026a02bc00300d60344085805b2146031c09083190306392c314861d00ae05dc04b811708e603641c64121800601ac068810b00b6129406380db01be067418c8f931c9618a460284610c3a1a8c02b809701b22eac1a7801d07f21e0c090405b818e15241a581230c2e037c02d805f06ce36cc23d91088247035408e82f306323e4c6d98e4b0c52166438684610c3a04f40bc87c519cd047651987b51449042e068806b0006042c0358003018e428c18c8f931c9618a4602861d1812015c08e8faf13762a5c7fa8f6f0ba9047651b89c31479042e06384a90a920c647c98db31c9618a4317859908c2416c83989050c3a1b848608e19012e155c1eb83d50ada0e4413240d180d6006c001891b11fa03440c382f3021624f425c86a50c3a302486085d504fe025c299875482170d2c08e893301be185c19e886b01aa24e42d683e081f7019c7d78a0080d701ac085800280d7199407d8665003601ac096812315b104b6130886080d7000c035810b818e418a035c06b04710406614894c80d701ac080801b099a23da080c01b00d6055c100820f0776096c48840fb803637f447c406b8e5201aa075c9e101ab04ec360406b85da1994186801b1d720adc474807b1e3215f448c892302923952001c06b0036000c06a80d109721a9430e875f1095035600d800300d6035487381a501f6220a06ac0d512021d5a06ac86105a62172035c01b000601ac068809b8ebe006c06888a5110e0c641788e4f1f5e05e40bb88c3022e12942be841108f60fd47c184271042333410b406b8036000c035809b0616439c44183bb111604c426f82bf082222443a9812d08e6222204dc8f9099a0c3447b84b9191e1ab42ab88e50cce390438188fa80d701ac001825b01360b4c873830b1126137c35b857d1162228c208812d0292229c239828c81370b4c873809b115501ae130801b0006218412d885f01aa01ac437854900321fb2035c30d10c21bcc035855710c6390442d40d590c20eec43440d191fa394443240c58b1228d2052c197140d000e1bb810101d60314200831900061da44dc899d09720ebc179857d0d461a948308c8b0d02301430e80d501a2166c7ca817702160fca001c2f7063212e48308c8b191e1a8c35280d501a20f7c60288e70c3a18347ca90c10ade10f408580a50005))) (q (q (ReplayFast.packedGroup 6 0x29444d411b9a621cda033c00b025a04ac09c891700ce046c0014139800604ac096806710661f9c2f6890c81bb197406e412d8ee6000a095c7230005048e3708dda823b096c4d2402593fa432c3e984870692045c04b8024823702fc41941198dca29ca062c0c51401044e58f8b1b08662c6207dc31101cf0bcc78940dd91e2284206cc31f0a3d03162318792814f0b6c85e40a587de11a4209409d816e154c1808c32803705ac0b7806d0339004e604861d05f6370c0bd8533012e3502005c0030036004c06c8819013a0294001801b0f46002c04b8757144a132c51b40a58036000c0c787a2813b000c00d80130962080c10e84eb024a06b4293819f1085026e17986a51d761ab2024c12902ad006e009807d0006006c02490d10bda041c0828097018e026c0338315030618a4317861d0dc22eb46c58a30813719ac3e94049803604ac04d801b0632004c03e8049102e134c3c78361140d026e04d801b0026000c25880a5013a0312024c2bf0ca9006e009800300fa029c06e90d1020e041404b80b7018e012400d81131c9e2eb2024c7d30c3618743128bff0d4a1b546da8c291b16012206ec819014f17b4001809b0036246c052c09b0e56019a04dc3bb0026000c258809d0136000c03e8107020a02cc05680c700a605b424384a702ae05a4417805f08460e8a04dc2bf01350276180834b1eca14c46ad8e5f0a4e158c421409b802601f40d3810680a70834747404994fa3ac449840138006004c024884500a643442f6831d01363efc0c38a428137026c48e4053896217cc0098003009221143d1800b012e310c029859f1915014e3ab8a588093004c001804921a217b4029809d0256247204ecdb70afa026c04e8fa70fae0d8204ec4d3141d026e4a38fa71251014e00180490bda434417e801300363ac47fc81390a62031c029809b1f4e1c5c532409b8e2e2a82029ca0b141e0d8c4f84049896217cc0098c5101ba000c2a583010962012411480b70c82352c6f883bd1eca06f42758d69040a106c15a8d7d0a4603c473f8e8f1086026c029836b037e155c15b8c8d014a0bb4393404998a2039c1c683370b121adc2be82ed057e37f485a87890fc2417432f809d014e04640248cfb11ce153a073c9330e56243a06ec01301ba000c00d82f3057e1f9c4b88e91186103764fe882b0e4e037482d40138006004c101884501ce0bf486885ed063a1e9435186a5188a403c30740e78006004c3d286a50c3a039c2398003108a1e9407d86a317fe3014732811d18f2188c18c8df718ee07243be87e914fa046c2fd847b0e29047648d84df124d03ee35686670d4a302435184731852000c4228dfd024631e449e40e78f46002c04b87d3178a0472009c013099a019a009c0030ca2004a052c7c918621c9c64640138006004c07380a521a211cc25b86a5181230a430781971059029623984b70d4a1ab46048667185237f4052893c81cf004c001854b0bda000c17984b90d4a18740bc8097045a320c23982f309721a9430e8177022e1ab43338dfd1056243407d866906cd004e00180e70bda3ac409c80c702ea004a073c0e71031048e6fe877c81cf0bcc23980e7024611cc73287968247000c2a583010962305c0968491105e12dc09186a315b62ffc15b83ad10ad039e23980030a960c0417984bb0d4a18740bc8097045e0b8c17082051cae0bcc23984bb0d4a18740bc80970d461af41dd83db01ce19640bf80731d09004e23980131056223209cc2fd063e0cbc68d813f0272056444e417580261e9435186bd02ea0d7438b8a2082ff05d473d8dc682db280438b8a8a8227245c38b894c81b3307c03e810701661aac10180b705fa434418e860b01b215842b4856704560b9463e8d69022625740b440d9863a080c26c8ecd085e148406c4157890e22e2096ce6102822b54245867e824b152c14d412385c63e7a090c1cf03a1011e257804682170ba4141410188c20902057c06713d500661058018813730cc11f404788f6105200dc8450d75000e00c810b0006006c02386970f5a220a023c8910cba26a200dc0190216026c4e887ad1341000e023809b000601f4243801b183e041c06390bb011606740b481292111006e001807d0216006400d88f91212041c7998c288007006400d809b02160cb40018123133e1dbc02bd11d06c1000e00c80030036011c04d810b065a27244d482f308e6205c732805713b604044da409b82421d7c085809b015e011c00c88910a7a2222090c10b0136011c00d8019121214f447f409b815e011c252801b0032048408580b907ea11ec04d8473096e1a8c3528c050f060492090c01b0032042c09088f9017e2422092cf69112102be001804702ae129400c8125015e27142f683f508f627243c18ad8815f00640238125021604b409180ae825b276c23d847316f50496001804702ae0064092899f017e17b44e44125815e04863788190815f006400d8003008e055c47f88f9002617b448440199ca202bc0b680190216048489288a90dfa0d8446b4121824a11a405f812111ad006617b8047025a000c2f6816d003215140bf81171c9e05da0bfc4871d7e3d4c1fb858e82db02bc023812d090e01f40ab8c1f020e031c0458097217643040ce861b1f1a05a20abcc1f0dfe022c088c07d090e0d2408883a3102a0eaa096c003025a) (ReplayFast.packedGroup 6 0x22449e407580062a74250849f15222a5c03a81c9153501d60018a9d08fa01d449e81851d4e16642cf87cb0292298a0c2c003153a01f424f8a970db6187408380971b0a28f203ac003153a128454883af0926360c5038185153615746d686df0c0a396483880c700e906160018a9d09422a4424f812383922a5a04dc0030b3a2a7422083ef090a2a5a044ca9b0632048c001809b152e2a74349807d0912110c54b8319025205bc15b87f30b3a022204dc003153a18bc18c84310906165c24c807d0b3a0124503809b15223ba41a4856b0d8633e2024c07d183e031c06f80db0092061204dc319075e157404d85e883931be449e8003153a12b40d08a971b72298c6c18a07061e2382068c003153a128471280d0837b0b6469f41478592004403881470ed6059c23d81268363000c578418380062454497892505ea255a09dc5d70432086c57a411d8006014c54c8003023a29840008a3b062602fa08ec003000228ec3b88a05062e02fe0018fbb153902ce0019005154502966fc86d881371b6c36f86e10c1a181431780b280a7000c04d80530002294c8048ab480a7026c05280530bd6360c6dc80bf0fee0afc12d81c8817f360c12d89e8814b17ac029809b014a0afc18682eb1fa6255435b81d1037a1f8424281290cfe2622052c30d124602942f58a54814b082c36c8c0517fe060c70c80c70aae04744f4806918d2188a04dc003013600042f9409b8136014c0528db90fee0c346c186851f7617ac09d40a58136014c6c187f70bd6029419f825b13cd029612d89ec8137014c3f3809a80bf017c694409b813616742f5892712de3fac828409b85d6082c2e7830d0b3a376c19f86db0dc2187460484050c5e34446e180a50af6069c29980bf090a127c16080971d46026a0c4c43704ce2e12090c30b05da180430987e080a706a402985f2814b0bec186820080a706a4090805305da29544d280a5124612b46c181a113d22934097ce0f1b59029635b8a2d014a29346d286cb1d5231e44f440a5890a06c44b5405380a60292059c2150aba035c21d40a5861a376c36d80a5135202cc242849f03120682052c2ed061a376c36d8c090c3a19440528485093e068424b812f0ba641042bd8533085209d408b817b012e36247dc412f861a376c370862f0b3a249c64f812f0c8e27b45188db3056e076a052c2ed061a376c36d84050dc218bc30e859d014a0cfc49082018c5a36ca052c30d0149014e25681a100a602ce4d4833f1345014e17684ad0342360c6dc830d1bb61b6c30e8651014a0cfc4f38a2b148a15744b482811b12414403d8a3f012e02cc056848902f6014c37a4189892e1e0a090c1a902420c343f38fd313b504860c487e703a20afc174830d02421adc30081bd1fa630c432f855d18f22882090c95518521b2c5ff8d8b0bce36b4496855712260354101832118da094433e80df0d56048419c41d1857e0c342778fd3156106f67e98a7c836336242ef867e831336e442284ad0b5a06240de90f5057e06c40e4ca191442374c4fb41bd88c212140d88a190e6a36720d8c30d1b5a1b6c36e8c090ca630a44668a7c831336e415f830d1bb61a1436d86dd1812194c0c4849f185229e44668a1c831316740c48501197a0dbc23084851c260f841f141ad8b3a191a0d4c0030bd600020d3c1a71242160449341a78b06204a0d2c1a5105216cc5d885bd17e106962bd83470b662fb42e18bb2832f229c46288b483272f7c56b838b17c5064600188af118a22ea0c7c0031db1061e001862a82030a4c080909f070d05fe0018261134e198c4d9413f827e05de0018ed282eb000c479416d8006410a0abc0030b9225e209fc003118e223c12d889e8273000c45782bf118d04ce0018a87057e2902096c12d130a160c4b4412d8b0216144b7412b8006412a08dc00312f104664fe868f15010376001873f1e5228ba064c0030dd50316001872d015d02fe47c871f123d02965258e2914a1026e6a3841c813315dc2b085a8811311947094067a02e070c1638479033d009e0e18fd8804b3d042e94019857604ca005cf470007002c0018067004e029400c8067004a031434b82fb09be026c3d884690b3a1ff416685370a6900960338003013600940448a3d214a42b42ab85a3013102260338089004a000c3d18097017e019a062c0670136213445240bf8a8615f2052c2fd0235026e04d846900cd026e00580a5013600940018067096e1a8c3528bff0c3a1f4c04b8baf017e031462b88bd0a9a046205fc067017e019c25b86a317fe2ebc35686671bfa298a062c02505fa1d2c25b409b8136019c3f38067017e029403384b70d462ffc00180251936155c80b897a809b1f0c02640a5804a000c25b86a50c3a1f4c04b87a28137009489580028133213c518404b84060c84643819f0642012c6264025804a019e001800b106500962188025099a000c17e87e4804b019c35d87e70006026c033800b099a1aec44a81390972153435186a50d4e1af4346861d0c061f4c8658025013221241ae8467112a04e43c78c2f0af6167433985c70882156c2ac851d091a0fc42618ef5019217fa04dc067099a1aec095800301ba031409680a5061a287404d84b8818b133403386bb185e15ec3f380c481bb133403380dd0d7504e632e89fe825b281c1438a008257133403386bb0016)) (q (ReplayFast.packedGroup 6 0x167c18982fd051a0f4c422831d040608148828ea7068e1b6c36e86e10c92194c3178ac9052e0a641b481b9025211ec024824f0a3218dc06d80df033a2ce2146c2f3057609a42cf83130aba17a436d86dd05ae194c6df41998bda00041f083bd060e019c20a86b7065a380436e865303320a3409f8325214216b4166821184d222b414b81fd042206e47218b8e833300041de83e1082a0bb403383071c021b6c324854b059a09a41958199094e0e42237c3bd082a0afa236c29304c20baa1f5c3a304c20a1a0c7c18f02350ad61938052855b301432f87fa854b1b9414942a180da0c7417182dd04120cbc30883fd07d509062878370835f16743d3415391de26044b4911d1309052e2648c12816b17c405a40eb89a233c2070c4890dfe01f40f98104816b03840a580b50b32054c19c8ea70db630240758fbf035d03ae0a580b50b32038419c8ea70db630246d180eb0569054e070850d02a5038628680b5063a03847e687b718ea18f20d7c2eb19320b4a0a9c14b016a166488d81748297000411c82c3038602d42cc831d026e33f416e81291ade18f40638e11040902d616280b482773bfc68840e181c204ec150814b0bc104ee19080e11a360a8c31e40ff89a2338205ac0ff196a0b746c980c706420b6c15781290e0a0bfc05a85f1040a432431786e11bee05241a340b58be203fc65a82dd0e0a0c8416d82af1b26031c05a8539025230a43658c05219205d205ac5f101fe32d416e8d93018e0c8416d82af02521c1417f8d130a7219f4148833905d64324314862f18121b846888dc319323a9c6fb85b7081e14cc16982a5035e04ec05a815281ff0c8465a82db055a0abc126824107660b3c1a6861101fd09062f88cb505fe0bf419082db055a070c114c23904821ce4114446981e60c3c14882e900ce1e041308283202e08e2233c30d062e0832231c1230b06080222ec59f0759112e057825f0525102617c825f042d0eee20483ba888b0a4c1d1875906ed0e2e1fc821a840f081c83e838b07022f22221c4931a8d11066f782c0887b34543c38356885716b43ec8b84883f014c3f9441b892a1b3a202c7cb1c4910062508f9b1be90fbe36586d3180a181c75b8e3d17890d2623283ef0e490afe1868e2684db00ec68f42318802125c21486611c09089e1418001051907ce07e803682af0ce406b80ae8273019c00082bf0522019c3b882b7083e055c55b81c30f721b6409c4157857e0ce209cc2bf05d5019e2028067056e04e420f82bf04c20bac12f80af03860c840cf8f250671019e0ab8405056e089c033819f8642070c0a090371fae06fc13680e31c1a1c240cf4067877a019c13d809f066e0fec30d90c080cf070c272832100ce20c440f901b018e07cc2cc8db3066d089e1de820d087a03240a08323062e0a4c17982b70882033c2ae87cd05f2089c6178dad0db61b7c30e860504623ebc2c58376846330bc20d8593099e08c4215834901021f1c17b441b985e1534010873b0a5e164c1188ee91eba0d242d4836d05ee106c2ce87d4844f089c187444184da0abc2d28349017e23c42758376887b05dc1de443b87e610141944439a0ce3382059c2010166048a21bc2671f4e08fa00dc47b003510ce16d8f3c87d705641f541d980da01ec0ec442f841a1dfc7a4439d873a00d41ab43bb870a138c34a83ba884f2e1c21a8b748007000c772441f80061722000c00300011056001880e8827000c7b8440f8006408a202c0031fbd0fe60018ec487e7000c76a43f180061f8a1f4c0030ef50f96001870a87c3000c45d43dd8006227a1edc003132d0f66001891487a7000c51143d180061e7a1e1c003155d0ef600188c68777000c23a43b7800627e21dac003145d0ebe0018a70875b000c53543a3800629821cfc00314fd0e4600188da871b000c4a74387800629da1bbc00315290dae0018a1a86d3000c5594367800627621b1c003154d0d8600189528697000c556434980062a621a3c00315690cf600189448677000c49743398006249219bc00312750cb6001886c861f000c54e42f980062a3a17bc003150d0bae00189a685a7000c52442cd800622ba15ac003149d0a960018a528527000c51d42918006295a146c003111d0a1e00189b28507000c4ee42818006241a13fc003139d09ee00189be84e3000c4ea426f8006261a133c00312d9099600189628483000c4af423f800625ca11cc003131508be00189828453000c4bf421b800621f210cc00311c5085e0018a14841f000c50f420d80062812102c00312ad08060018aa883b7000c41241d180062a7a0e4c003119d048e0018a4081d3000c50640d18006271a022c319008a1b6c3148ea7030216642fe404b858e405c02580d1033e0c841368569038603a45ac81f902b616fa068c5472069026e04580fd1ff5012e02582db10622adc81b87ce809720c4045901704060c84025822b0f3200e40cf80bd04de1aaa025c547009501d60018a9d039201d423f8a9a80eb000c54e809b127a360c50381c908c201d4544859d1e721b7436f8c5b0c0a111204dc09b00062a440e48a9d090a048a04dc07515120d740e484610136316c36e80d08393072454d807515120d74235859d178e36c45f041c980ea2a240e48a9708e22dea0e4c00319b22a720c2c47d011312ac6fa407580062a7403a85010f0e) (ReplayFast.packedGroup 6 0x56408380e7027a018408282a31a6e08cc0168d67012a000471f40958956110c3ca408981ce05640f382a3056e022404a8e250956068422184a30f2a0b242c8818702fe18d40c981970752114c2dc41878b2241d41e7810107560f8c5c1409581ce050c0ac81e7054606e409482b701ba061c83a80950ecd0226073813d028605640f382a300c206e409482b7011200740c38e250956068422184a30f2a17dc0ef82c90ada155c69b81911ce2428c0cc418781ba41d476b803b02020cf409183ad06323e5413482948113056404480dd20ea0256045816c8113061c04482e301ce079c1518e250956110c20d84a10f2a17dc0ef8e71018215b469b8094830f039c0ac81e7054601840c3816d095606840c8418783ce0a8c0c3419185ba0b9c16c82b703223dcc12a82c90aae05b471284a3033303e4618817e832343e4639408981ce05641518191011a022c0cc81d703be08ac0b680890181066617281e7049615b20c8d07501ba12ac221841b0bee082404a824905c9061e69b856c83070d54875835282ff22cc46188c91ba622920b6c10501f203720a7c3ad05ee1cbc09140e798d2079c0ac83a901ce0a8c0a3cdc90dd1039e0f38159040d009e190802681bf00042f940a3828e028c61486cb17fe362c1db831b0da21a241628d3105b6037c1ec911d1d4e039c10740df9a620b6c1628eb115b6083c56a874f06d5028e05183d907a2015a051c3dd0b0630a436586d117fe1a240a3800b1d620f6c107809f0e9e0dac758820f00160f6c2e783dd1b160edc1918141058a3f2c6988e5b029e31a416d80a319922b6c157821701be03ac57f80e8828f08342338fd28017002c86880fa815b02bc1e885ed00ae0f4a009cdad07b1002e868800105fa05fc61c8cb5063e061c0c8801b030605b40d581990ad606f408280ad01e23a3c0a381670016045c0098fe883330bf4868817f196a30e418f818702da0664288416d82da006a0ccc107020a02b473f419182fe30e417082fd0456061c65a90d10ad6006c0fd816c830f434403d817682ff0b248688177886e006a0b6c23f04ca0bd413340fb81f604ae00d85cf0be503ee07d810b9d6206c207dc0fb00330ce419d801b06260bcc6148fd30d960cdc2cf8313057609a45ff864f0032195c2f1829707b207f470f40fb81ba0c6407d83b51d6618a46048c29003503ee79f80cd01bb03ec1de819101f6019c06e832d077a0c2c176810b1cfa0f72085c0fb00ce037419683bd06160bb4194865f07f6086a07dc0dd059a0cb41f285ed00ae0862073c1491ae1037606e80c9077a0bb403382bf0b3a187a06ec0c9077a0bb4033846e8193032416680dd18521b2c5ff8d8b07c2086c6d6819f07b903762f6821881930b2410d404985423cb2011c47f02d1006e02485ed003603cc0248023019203742a5841307161e8c10e8203012e003c0048039053632ec4288305216a1112067c2f305da0a4a064c023009217b400d80c90826039c61782cb0362033c7ee812b1709033e61780f308f60fd407d821d01da033c58540fb9ad2359463540e78036012401180dd8bda063a06dcecf02e903262f6818f0bda15d41fc40238092006c064801f00460c9406d8e570015036e2f680230aea039c06d82610bda008c2ba80e701ba06e406d832501e6019c1d1829304d2027c18985e50cb62b1436f81fd06ee1814127825101be071c063855711960bda073c16d05e60a4a06ec0f300ce05fc1d1829304d20c4c6e540db81e6019c13d8f8b050d031617b8f8b0759008e2f680f300ce1524254802308ce03141d1820d039a0a4a062c0f300ce112c12f82e91f160eda011c5ed02ed007e00d8049019217b42a480c5003e031c011857b01e62fbc65780670bb6061c06d821d0fbe068c0e280dd01ce1cfc19d40dd81ba0ce2073c10b18461c0a06dcccb04ae1c6414380db05d5008e25485ed1eca20bc17381870876197c6028eb704c20a0200fc5ed0952007c7b2882f05b20b741278187037205fa00fc5ed01e6019c2a480fb100e31845c281b101f215b40408241003e157c22e802301cd03ee2b480f903d2094a073c53b0d5e305206dc8c504f5031600d80490bda061c12f80c4819f033406783d88193006c02480db0bda066406487a307d611b407d83f304c20a04073827e81f70cdc07d82f88333006c02480db0bda0b4c064c19901910b4e00d80f3018201242a58301001e036c65c82d31ce207ac07c42d38bda03cc0338b5685330a0412e83d8851b083c12e83668423084412e828705760baa108c3b7057602ba06dc04900361eac06d821107460be46c682a4842303cc033821105d23e2a108c30d0fb60eba0ccc30d01e6019c3ed840881b703cc3d58067076a0b4c14983070fb50126024829101b60c3a06fc0811fc9036e462839e80930e7c02482050622006c2cf85e50dc218bc06d8eef07a5036e18e8de30521012611c839f1d620c7c89483470506168414888ad175e16b418982bb03fe1b741e986530421006e0cc85f3033208641cf829100360d1c15d82691f920c4c8828ddb0252081436e87b70ca623341e9401b83320e7c10c801b059208e200dceb1040a0c4414882bb04d2012414182f10b3e179432d86db0dba07f40ff86490ca60f4c14b8299063a06e4094824f1592036c00d836880930a4415d82690ca2)))) (q (q (q (ReplayFast.packedGroup 6 0x1820bfc37900c105461af8060829f3c44152414d88fe10120a3c30d069104f603a88c8827313c41ce40878642021a087c15b0ec103c635990cd0201036605180ae81933564052407f99ce0fd4313406583122cca010c06108d6433a006c00d0272145c2d78065020a0372006c04103c60084126800d0ad9019627f804100ca145c1ba8cc30879003628b844f001a357c1e58021048a092409c804109fe145c0648497021e06dc111849a804300346af81391ad2010463b851709fe008406c83c51a0a01fc257849d100a06da03fc00d01b203b41e78d6900fe31da06cc4ff1ad231dc09c800d1abe0364010838f0a2e113c633851701e223546f883d708b20ec440640f180ca022c0ee80f0804312841e6802081b3319c28b80d9029a113a06cc041001a357c09c8c771ad2145c032801d0116036414f844f089a114414e40d98942008603f80dc801b04e402085170b5e04f40a384190042053c0064021828e106409e8041027213fc0f18021049a09240db80d9021f019400e86ab0126037409d849c81b3043c110856c8043145c0328041027a051c20c8375084631dc09c838f09fe16bc0f18c670af200840a780f101b232f425781b71cda210a0a7c08b0126127409d810701b9051e6b481df0a2e16bc63b838f02e104f663b838f1ad2077c28b85af084205c209cc5170b5e41d407980410a2e019427f81390116007409e8ed1028e0f1c2fc8374828f0ff41ff805f0ea104f60798cba8277145c03284ab06e904e628b85af01f104ce11e8632825f2ca403041238126040a00bc34500c1004600b801101e1040608083ab00c104661ae806081df028c1e940e98b3a09f2068c70d04c206ba064c28f01dd031643c887f067e21da05bc3a9040e0182059c2c7033d02961d2838300c102862968060813f0d0c030409d81261d12030c09f014228cc050809f013a160c04f80a100c202760648a8880c3029404f80a105ee027403080b71509018605082fb013e0bdc01287bf00c236e449940a5813e028405988bf1d2a04ea04ec0a1013e027417b80a5018a24ca04ec0a1013e029449980b3117e0bdc6dc809d21420462052c0a1013e02cc45f817d01a218a405240d18142027c30e882281670344059814681a302cc030809f01420bdc2f58d1515122a0c6f48da28167027c05087f1016624cc0648a8900ae28ca064c09f014217ac17b40b3813e028417b8d831cc231442f58a850142027c5448fbb1465028605080b30bde000407d40b3814217c400d81db016603a419e40b3814217c400d82fb00c23ac41b18463004902862f880b303a2002c06885ed014102ce2f880b31cc20cf406481db01d3015c09140b38be20d8c2f880b3019317b410040b381d20cf42e7800b01a2118c0598f5b031a0322074d11d024502de25580b6814b027c7b48932813f04bc09980e9061a027c05288890b9a1792052c09f025e04cc18685e504c240044cf409f813e04e4097813304c223fc7b48629180a197c3d9899e813f04e42cc812f026603a4186809f064e2224433825b112e1b64052883d180a2ffc20880611f263e542f384ab018e0f7c094855704b21a0463b83ec827304f407481331112096c09c8896827b04cc130825f132204e6192809f095a03a4193818b0b3e16740308151082104be097813301d2234413089c8826704e40978a4302661c1c0304133826604e44b34133827204cc04f825f13c636e480c891c82730c347e98133013e04bc1868139128e36e403082b9013a1f6c5504139825e04cc12f8a0f118a018480c897c826704cc074812f20122342099c0e9114d04be2f5809e8243167420840e9824204bc15a809f0956389423f84931d5e03a2097c09f061a04bc712847f1a2a124c06989471282309c6ff82b7057a045c7438060825f027c0a38db912861f9c48e4121813e128c71282b481d3186c32f8120818b36e40a3409f818a027c13081c8818b027c0e48123064e03440628201061a04cc6fe87db0cbe07446028bff1d6636b419e857501d10316186812e813f027c03082bd00020c9c10082ef0189027e00083270402053c19e830b027a03a409c8c27013d053e3b880e9027b0c240008201025f3f4c09141218d6e2fec3008061022e0adc74340e7863230145ff8f950bca37dc09485990d3e1042050c7390401027e7e98120812b028404f89ca8113099c3c9822e80d710d45bb4061812a296403080891251018604a8a5900d629b403083ad1b0627c417781471a2a04bc53340958be20eb2030c06114b202542f68a6c812b0bec45a809514ca3a4c31286d51852289a04ac0e71252018452c88b518863acc269862913e218747df8e471359018604a813d00c224a209ec09501cf02741d640b788ee37d204ec4ad0dda051a04ac8b514ca0c3471787da81130eb40448a65094238940a3408985da0c3478988b5075a01ac536814707de01146d18a6680d717ac1d6406189a627c403088b5075a01ac4d685eb14da134c4f883ad014a1b645348c0517fe11fc0e5406b813a080c05b8a6d1d2e18845134061875a0c347598629180a197c2f58a6d0e223ec4513402d825206e403082a303ce039c0ac813d0112041c082802d046634dc045801d1dae00ec08080950592053c71284ab0886128c2fb856d19660c0c122824900d60b9204ac1e70112) (ReplayFast.packedGroup 6 0x11e5f780f4805717ac2c840298056121401480470b2204b45c140478bd600aa019c74904cd00ae014818f01e60e2c2f9830100660c8407d402981e600ac0148067008d00a62f980f300ce10c40b2815b02c2173c5968b21003e0424145874d009a169c22485a516aa013c0cd813516ba185430c8c810c7e07045a481e1167a00a4274404d80ee01c40798213056204fc0f083010a961bec115401f800e007a023c16502b62cb40798411008e0acc08c8b54808f2e1421f86b3005603cc0b2806716a900ae0ad804716623294079847f0822121403b807102ca0584003836f0bd6013428580bd010a2dc40a88b57164a2d9c084818700562df40f68b3e80b704645b8404d994a013407984110162016c7eb873680b715340558ce507821b3426284c70ac62072026c09701e602ec046806b1ade419418c90a31ea205e2023c00702b6059423f8e81010e009e013821301323a92003c04d00b636e4059800708fe056c87280aa800f016c2f880bf00b612b40a18e59009a03cc8138007013a02cc6fa809b086217ac093856500d207bc0eb804706a616440e2809501f902ce02d84ad009a03cc06f80b3028639640b48007204e027409340b380b617c405940df81be016c6dc84ad009a11fc0ae831f0155037e02d85f10166034623f8c52815716b43198b8504be1c32023c4ad08fe395c0a18e59000e409c16c82e1008e027409381690d221b2204ec49f07ea373c04e849c808f39640a1847f095a3f042b2816f003a020404981e7008e02aa05fc0b300b70134068800b01e60e2c225806700b6097c05f84111cc203ea05fc00b11e20ddc2188467036202fc163859d09d62e14671855d16bd016e10680a300b6006a068c04d01e604fc2f680d104ba02be07780ae81a30134079813f1d620a341ed82eb04d60a0a026c04d0be201341928e57016736e4043c0f3121501ae2d680d117090136850804d016606c2026d0a10362396c07280e3033a050406f90a10bda0b140438fcb04de01340758c69081e01aa06fd0a108c2077c0598e5b01ca038c06f8487033a17b41378089881e02220cec18f0be6152c37387a081bf077c05980f31cb6038c0728c170922125c0a090a1064a122c0ce80d5088e07f415b82c50822033c06f81b883fb03cc0b39069005e00d421681fd031e17b4075808683fb10cc10e80eb055d077e85081b083b713141b841d7810201a20e8c00506ad06be359876d0209065613f85eb0329039e073865e832b0c344e88fd31341062e3e08e0283070bb42ca4177871a17c449b838d0bd625441868fd31241036e06e84ab04fa12b443280db027a04566fb8c3f0fa1036e2f580dc819b11fc15a406980d217c40664069819a05940af8115031601a42558df5030501a608a818b006a01a40418059019a05640b2815f082208240324069831600d408a80db00d203340ac816502be01b420d844303a205dc29882330c22065483c418b82be05940668d490bd6036c034816502be062a08ac0db00d203340b2815f0bd6110c08a8d27031716440e288ee822b059406684430bd601f403c80db00d205640af839303ae1044032814b1986137437181ae81b703340ac816502be0adc2568db90d8a036c0c585eb060a0c9408a8ef90a02165c249890b19aa075c7b381c512ea076c50e870713e9076e17683290cbe2ffc12f8d8b116d0716591840c824304845c241af834e01ae5c4806b166d06b61008b75170e05fc5b5417d96ce065c5bd40fd95ba2bb457783bb15cd01a60ed81ad02fa03340b2815f035e01a461580fd00e607140d484431a4215ac0e590a903bd01a60d781ad03fa1acc2b48068835f06b40fe86b3019a05640b2815f040e06bc0328201006a08261048df5092e052c1ab85eb01d61072104c14b06a9081e0fe81db12ed060e01a8182840308040c6c18d032e2d92100cb73030e2da20edc1ad03fa1acc0ed82b70402166415a81dc840305640b2806500a610420fec1ad019a05640b281c683b706b4066815902ca071c0ed41e789261f2c6bc90fe83b703cc20881ad056e05940ac86b300ca166432341ad819a05940af807d03b610440f382b70359079e2f584110fde04f4620911d05f60c64461849f0462165a0f1c2b70f15077e5458a91200a28d20edc0cd02b205940ed87870f96166479341db82be05940ac80cd00fa076c25582b70f0e17ac24987cb0b32191c461813d1d5e123a0eec64710ed076e24f8e6903af12ac1c9844308ad074601a81cb06a507365e68bc302fe2f7a0e5c49f1bc107260c38bc2838f12ac22184f9029906563558194838b03340b28df50956125c036807300fa12840ac815f035214c40bb861104660ecc14f81bd063214cc214857b00a6428c03a85d106ca1b2a0dec441080105de67282ca822b057c0b28159019a036c256818b064a001c36240db895a062c16f86c500e616c42218114819b05dc16280cd00fa036a0dcc1a3052506be2138b34835711a41e940db81ba099c08d80df02ea0ab406d40df8236016e730805a819b05dc0d58e6102ea0b1408d80df01ba033c0b280db185603342da8b10835705dc16280df0822046c06782b70347167415f40df82ee0b1406f419f98520baa0ccc0f301f501861c48060832f0e14030419388d601820c8c38100c106361bf806083130df4030418786f6)) (q (ReplayFast.packedGroup 6 0xb3c065834c80230b6c048800301ba031c00890c902521cf4157805d0a2a0764377404f8006014400080dd016a02bc05582eb03fe024419c831b04ce0b0c09b82db009d029e053800a8157000c02890d10be5029e0a48288802730fc00940a59f4e0ce2048c0a702160002030c591170500f60f881f9007a13ca025c4f7104d00ae6d981a6802b069c793863480170524030847f0056002c000831b009601b403d80b5002a34c2025c06108fe012a015c2c50001002e030847f000200ac030847b029202ac00580a50121002e055806108fe002c015847b02920324052cc77014a33ac1ab40ab80c211fc005802b08f6052405580bf019307dc1588ccd0892029205fcc77014a35640fd40ab80c211fc015809118ee029427b856d098e13142b180b50095024623f80a708f611840a482b10b3211240528341045e05d41338ea70b0a1b6c343811f082d00ae030847b08fe00ac0a48001058a17b4055840f012216ec68340ab8732059a030c149015602fc0b782c500c2389400040bf8292071c05f807b009502fe0a480ab08b602fc06480cb815a012c03680b51a5e33f2064c0bf000317cc000804a817f05240e340ab829202ac40080ad858e01a2055c14918ee02ac15882c5050a1f2c0a68169017e040428480ac817f00ac2f98f650a7d02f60ee885a8157169c63d80ab015b337c0b640ab8292345482a8168805702ac25581a1005602ae02580010b2200040a4847b0be602d41628cfd02de13440ec4045845a02b444380451116202c441404581ba17ac055827d01ba0fd424f847f1122011442e850101a502ce0738dfc815b17c406e40ab910604c406e80ab05e602b4448911d004a21746dc8884815b17bc06e40ab81ba160c2f78890814f012c730811d0e62029c191833103a9005616d8014814f0c8c72b80ab0282173c0568d31058a3f2c16d80a7081e145468886d30c0e012c05581410e62076456d816702de045c24588df0aa902b608e804a8157000c06e81a90e620da41e983171cc20d1c2958290814706ec745409d832a26e204cc0f3056a04f204ac97512ee2af44b2409392ee259488e88ec81232f3456b8189178502265d28af8805300a455d40879dda1552042c50910f501ae6b1850b020d019e0be8b7c80c3124424982a708a9014600080dc809f0c5406b855d1b5a1b7c37086430c5e090c41b8214809b2dc45b3818716f9012e00180dc807315ac080403395fa2c0c0cb8b00803f419c0d2401d995e049a003c5f10007066400e8007000617b40578d0f000617b4003800b003e099c7d58238803f0fa417580570505001e001800b000e0a0419c85ed1f56081200ec0030016001c11a8299193e18a412e8003001630242f682830016067a001c019000e03cc00e813f08960fe400f81170006047c1bb80fb041a03cc19b8c0f058e03540b880771dde18a430e814f08060be2001c01f022e001c079801d07f2112c09f801904be000c1ec811f06d600e460782c701aa05ac0b8812900ee0604314861d1e22100c204401f803a0fe4079844b027e0064003801f04be00cc01cc0a3003500ce0038019003a03cc09f83f9003e097c01980d9035500ce00e83f9058e001c0798019181e04fc00f80030602152c0338091161603dc0c1401f81e60cdc10680cb085e0c3c00d83010a96303c163806701222c2a00ec0f301f603cc033801d058e2d5a00ec01d046a001c0c78203024a06ac08d803302e900760798067000e007419b8377052640ac7d782d11ea100760798067000e00e400e801f07e6173c207866c8073099c405822e803b098400c8c0f1f9e17cc00e846d101609c200ec20310620c042a582368033006424480f30902007420880cf00ce06e400c8489090e03cc240801d0822001c01c88f1045e05dc75e911f070d00e6225803904be23c41b5403991e20dda00ec0190902121c244800b00720a34025825d0039012e2f680ae807300e4025401d803a09c2025c0190912120407980b900a209ba01cc0190912121c23081991d7a17b4044401d91e20baa00cc03908f6012c00e800b000e00642f6840f009e3d6c026404f850609741e985ed040a343c11c404d85d640141384019807211ec025801d009a006c2e78591081e002c0038b610032084418e8cb505ce0b7481f85d2809b012c00d801d059210da01cc04b003a00e416281b0807300e45c280f30b3a1a6201cc04b0362012c00e848b01e6002c69882ff21ba01340a580eb1a3a08a401c816102b633f428a85a907ee3cbc0e78b79069e020a026c01d1a620b7416d804d03863a9437b815b0ffd013600e804b0b32002c00382991ed602b2025c5f1003900e6079907501f23d84052401d803a0212014cb7d00c22d9a00ec04f08fe12140268029058e01ac0278029009a001c00e80f31021007629282c708fe121401381c31f9e05140f88d59007206dc00e88310126012c0458c62807303cc01c8046810b013c23f808680d707e40fd869d0191013e02680f300ce2d5c163812a809b013423f848508c2001c0798411009e25a44b285eb067e25ba027c04f01e610442f5879302a5013e2f5812c809b03cc026847b082203cc03380cf0346046a026c0f300ce01340278b6102c608bc8188266809f08bc2c28266809b0134079838b031e080c2f983010bb23e7a026c4850055) (ReplayFast.packedGroup 6 0x75c01480230b2203dc2cc8103001100b643290df0aa100ae389808700e9002600e8d6b00120414063802b17050076083802d01ea2fbc00e402d8c6a2e0a014c0a1005a040c06581d70292009c0808d5f03ea040c06581d7014205240138101016e114c0148ed7216616e2014c1d7020e040c06580a10292009c08080b708a6050c15b805d0b7242cc023808a804f017429382ca804b18d4013814711ba22dc1768024804f230c09e84651c29006600c8067012200a200cc067003201ec05080a70156091c0a586cd009a02ac053814b0d9a16b4067815b02ca02842b58cff0a0e009c07683d500ee01c406f80b100650066055806100ce028403e8247009a029c2d680ab00c2028400c816500ba056c67f81e903da1cf40df822b0182012a03ec06700f70174053812080cf024402e80ab014e164420f8b8280b7014c04a40298052029c05c80a100b500a605080a700ce4334014406d87ee15c407d404b87aa012a034c0a102d1019e05380ab01ae0dbc26281d080c30e6c285405780d62dec030810700ce015c55d819116e1019e05280491ac5018603380850035015e02b80b5035d0146322801a803301840488051015616445c180190c69003e007836e80a300e40d78061015601ec048856b00ba014403680cd0fe501460558091015e014427a858d00d215ca03dc061015641ea036cbe303922f32034c3c9024638ea030c0610ad6019a030c7f90ad602dc080907b009f032c19980f08027425409c803f02e1001e05a80a701ca001c009808100ee029c1aa835303b602ca003cb670026029c04080b500ae013c01c80cb000e019c0f68b3f09da2dfc05185911ea9004e00980a70a3602d402b804f019601a405385910b7d004e05380b500ae013c07980cb002601845be839708aa41c42cc879d002a2dda030c0a700c2002c036864500cd01b607980b508aa34040d64061819601b405a80a7002601840348b5480db04e405a80a7002601845ba85c5016a029c009806102722f44072867b0b822f4a030c03500b20e4c04140338176030404780fc800f01ec0038081013e0ee42858039014e0184060888b0e3202a40d9803280c301ec040800b116e00e4053806d045a01847fd406d83d607b445582bb1746065c5d04061811a00e474f822b1cae22ac17e830102ee230c3a488dc800f02041dc850b00f601dc01c80a700da07b40f781e9167e2d9c04f80071d3e08b40048ffb01360234115824f024e0c045ab806116362e5c59582790476279a030c5c300c1001e040803900f60ee4285806d03da07bc5b3809f0016030438c8089135e001c15e89ba80db02041dc850b00e2029c03e809d072a01b204ec0a701020ee4285807d00e22f6c5df817f072a2f2203ec0390ad901b60c6810e809708b485487190139010e1fa810a801b07e400681fa807315ac06980cb007201f4053810102be055407b8cf3014e16fa01cc56b0096029c0658039008633cc5d4404b8072010c053816b01a60124065804b0ad602f41d0806d021e170c0e640bd88a60692021c0d30092032c02580a700d2075c0f780668073029c0b48171029200b401c856b0085022e43a80bc8087034c02480cb1abe01740214039814e00e203ec03f190901ce37f808b020901b608e8ba080d701f40368013016a0dbc039806b01b2155c07c811f021e01ec02e80fe823f01f40f2856c81f3004c05a82b480e703642ab807b00d201ac0f9801300fa01cc03680f91a42425422f840b04a602d4099411d973a05fc5cf401b80362dea07fc19312ed03e65bd8013016a01b403e836f0035036607c8569170101ae03e801300e601ec03581a901f215ac6f88d1f01fe036207cc07d00da004c05a836f025d01ae03e807301f201ac0368013016a0dbc02681a900ba01f403980f900d601b400980b506de01ec21c841f0399007e159801f06e5043e5de8bc7030e2f6a059c11b07ea0554087400181660002011c0230001033606680008237435c0004119a1fe0002087c1cb0001042e693800081a30344000410982760002081c185000103f6692800081f71b8c00040f9837a0002070c0e1000103de0a6800081e7110c00040ef88360002075c57f0001039e280800081cb37d400040e38fee000206fc10f00010376160800081b309d400040d79d060002069ce250001033e6dc80008197345400040c9997a000205fc597000102d62558000815f12f400040ab890a0002053c47f0001029624f80008143122400040918bd6000202ec5f10001015e260800080a312fc000404f89460002024c4a10001004e5bd8001002637d403e8001034201ac00dcb7102fe2d9a009c645000237d403e81a100d6019a008c3a70141000e11281f48003004400d80910002029419d40018022000400d800301ba02440d88049076a3cfc063801302ad01267d383f100ad004e8288105063a0122008c00300a2000406e80b5015e0c5c055804f0022017411383c30152000c0288091040a0bcc18b80dd058a004c1a38df7157a1b6c1b4861d207a05ec08b827704e61a2c0c983e680bb0244162801300ba3eec1b0405d80ba087c88e834a80bb44741b340138006029c06e4011809e024400180510002037405a8011040a004c61440118006014400080dd016a02bc18d8dad0dc20b14317832f0022414408181050e3a))) (q (q (ReplayFast.packedGroup 5 0x44007804901ce004c2ce8df70dba316c037911d1155004e432833f10d1003e0078011000a002c29380a1010204046af809100ba00241ad859d005a033c0fd82b700490046000800500ba0294073800f10ca0c347dd8860801f0174000800b022a0bec0028527014202040808009000e003415b80e9057d0006005800906b60014048805d027a051c46e80a501ce21bc00088b08017024443f800f00161d24439400f8122017406280e310b5002e02e88768013001405080810f090016005801900ba00240038005001e005c05b856b01ba41d4641801a801f015c20880ad02b216b40324005800e433435980070d3a006402b805d00120404008804901ba03243b6836f06da345c0e980f5000a003c6f74011809e18c2005c00b002a004400390cd0d660032008c019025e005400980410021004e0098019001215ac83a801b80ae1c64022401380260056003801901e2006a009c0350021002e003801901e602440058013002a05ac085805500361ac400f401b8032006a00ac0570062016400d4013802e04040b780630d35002e00c800b0d7200fc2df8011803203bc00480131a3e15ac5f2400b80ae05c401a82d480130064004812f001600bc00890950012006a008c00b00120044690801a8023038c02b800b005e346400380971efe00542cc85ad0296141c008805d01aa02b429485a9022e0554038857701620aac04890a3060a179436d861d02e5005600380570eca1a62005c00900ae001c00b80b7001600ec278909501c61a6400a801d00ca43cc089401d8b5a141c00880d50a520b1c607803702de02c4154803c802b002405b85690016015c00380170d3200ec84a84f1018e00842d685070022035429482c7181e39040b780b1198e00f2008c06d080d003e072823d01b6217c00088928017005c13680b68013001c00480571d8e0dba004c0070012345c8668d388013015c0074007816a029c072800700160024065835104c6002400380cb066a322405385b88013002400380a70022005400b8c7f014e02d407990550f3500560038011014e0142008c0a70202008c0264009814e02941fa8425000e002c05a8009077e01fa004c0a70022024400440118086046c0aa80108013029c05283f5084a134400383710201001e0508007001205c40b7810d01e6009c06580910b2235ac00e4007814203cc00480270206032c0488039016a01740408079000e01ac1ad811908aa052463a85991ece098c41381b50096026c060820b002a2db458b8b450a0a2d42013c0d120e2008e1ad80068013040c06580a103ae00a407b8009019e009c13181010eb60d62004c0910196) (ReplayFast.packedGroup 3 0x24f46ed853d0db638ac49b400d80061fbc00040098122001400180a1001e020429380090202078c006400f8006002c00788f5061a3eec474400f8006062c000400b8006001c06787368007001402e80070822000c070800b019e0b2a005c005000e017420886ff012e038415b80a101e606a40358073183e002c00782b50132029408880c3127228e42ef858300d2045c015400b800e0174208800308550006000800b001f000c002805d0dfe025c003805a8017000c00281a900ba001c0758053012601d2001c0050dfe02840358c1f000e149c004810100be15b41e78003021202fa000c001001600241ad800500ba)) (q (ReplayFast.packedGroup 1 0x4004800d126a1a3c48680070b5a3af4476400f8012003c18c800b000a01740018091127a14f449b88f11235003e004800b000a0174001800d0122) (ReplayFast.packedGroup 0 0xc2ce8b85001e002c002805d0006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25527 : (runProg 6 (evenMask 217) (s25527,get4 s25527 0) p25527).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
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
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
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
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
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
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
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
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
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
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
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
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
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
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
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
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3923 := (m.poolC true [25] [16, 32] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4261 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4263 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [21, 35] [16] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4341 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4377 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4425 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4441 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4473 := (m.poolC true [26, 35] [16] 0 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4505 := (m.poolC true [26, 61] [16] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [35, 47] [16] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z6317 := (m.poolC false [15, 39] [12] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  intro h14 h16 h20 h39 h40 h46 h60 h63 h64 h76 h78 h80 h88 h90 h103 h104 h120 h124 h127
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u63 (R u45 (R u39 Z2396 39) 45) 63)
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u13 := (R (R (R (R Z6317 u16 16) u40 40) u80 80) u104 104)
  have u77 := (R (R (R (R Z6318 u16 16) u40 40) u80 80) u104 104)
  have u125 := (R (R (R (R Z6320 u16 16) u40 40) u80 80) u104 104)
  have u24 := (R (R (R (R (R Z7426 u16 16) u40 40) u80 80) u88 88) u104 104)
  have u128 := (R (R (R (R (R Z7467 u16 16) u40 40) u64 64) u80 80) u104 104)
  have good : Claims4 f s25527 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z4527,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u29 Z1050 29),Z5535,(R u29 Z1050 29),(R u29 Z1050 29)⟩,Z2136,Z3331⟩,⟨⟨(R u76 Z187 76),Z4799,(R u76 Z187 76),(R u76 Z187 76)⟩,⟨Z1328,Z5708,Z1328,Z1328⟩,(R u76 Z2277 76),Z3703⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z5213,(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨(R u93 Z1535 93),(R (R Z7009 u40 40) u104 104),(R u93 Z1535 93),(R u93 Z1535 93)⟩,(R u49 Z2579 49),Z4016⟩,⟨⟨(R (R (R Z747 u13 13) u16 16) u47 47),(R Z5397 u20 20),(R (R (R Z747 u13 13) u16 16) u47 47),(R (R (R Z747 u13 13) u16 16) u47 47)⟩,⟨Z1827,(R (R (R (R Z7464 u16 16) u40 40) u80 80) u104 104),Z1827,Z1827⟩,(R u60 Z2958 60),Z4362⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4567,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1128,Z5575,Z1128,Z1128⟩,Z2180,Z3455⟩,⟨⟨(R u14 Z262 14),Z4824,(R u14 Z262 14),(R u14 Z262 14)⟩,⟨Z1389,Z5759,Z1389,Z1389⟩,(R u109 Z2357 109),Z3756⟩,⟨⟨(R Z483 u12 12),(R Z5240 u90 90),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u93 Z1590 93),(R (R Z7191 u16 16) u80 80),(R u93 Z1590 93),(R u93 Z1590 93)⟩,(R u120 Z2660 120),Z4206⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5434 u90 90),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1865 u104 104),(R (R Z7705 u40 40) u104 104),(R Z1865 u104 104),(R Z1865 u104 104)⟩,(R u60 Z3009 60),Z4402⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4652,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1161,(R Z5612 u90 90),Z1161,Z1161⟩,(R Z2210 u47 47),Z3531⟩,⟨⟨(R Z297 u78 78),Z4850,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R (R Z1434 u12 12) u20 20),(R (R Z6791 u16 16) u80 80),(R (R Z1434 u12 12) u20 20),(R (R Z1434 u12 12) u20 20)⟩,(R (R Z2483 u80 80) u104 104),Z3859⟩,⟨⟨(R u76 Z544 76),Z5270,(R u76 Z544 76),(R u76 Z544 76)⟩,⟨Z1712,(R (R Z7404 u16 16) u80 80),Z1712,Z1712⟩,Z2770,(R Z4254 u20 20)⟩,⟨⟨(R Z960 u20 20),Z5462,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R (R Z1946 u40 40) u46 46),(R (R Z7743 u40 40) u104 104),(R (R Z1946 u40 40) u46 46),(R (R Z1946 u40 40) u46 46)⟩,(R u60 Z3067 60),(R Z4444 u90 90)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4771 u90 90),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u24 Z1215 24),Z5658,(R u24 Z1215 24),(R u24 Z1215 24)⟩,Z2242,Z3615⟩,⟨⟨Z334,Z4892,Z334,Z334⟩,⟨(R u93 Z1490 93),(R (R Z6932 u16 16) u80 80),(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R u113 Z2521 113),Z3885⟩,⟨⟨(R u76 Z606 76),(R Z5329 u20 20),(R u76 Z606 76),(R u76 Z606 76)⟩,⟨(R u39 Z1782 39),(R (R Z7441 u16 16) u80 80),(R u39 Z1782 39),(R u39 Z1782 39)⟩,(R u120 Z2820 120),Z4314⟩,⟨⟨Z1018,(R Z5510 u90 90),Z1018,Z1018⟩,⟨(R u39 Z1996 39),(R (R Z7801 u40 40) u104 104),(R u39 Z1996 39),(R u39 Z1996 39)⟩,(R (R u63 (R (R Z3232 u47 47) u61 61) 63) u64 64),Z4492⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4532,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u93 Z1082 93),Z5542,(R u93 Z1082 93),(R u93 Z1082 93)⟩,Z2151,Z3339⟩,⟨⟨(R Z218 u13 13),Z4803,(R Z218 u13 13),(R Z218 u13 13)⟩,⟨Z1333,Z5715,Z1333,Z1333⟩,(R u76 Z2286 76),Z3710⟩,⟨⟨(R u1 Z408 1),Z5220,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u29 Z1555 29),(R (R Z7069 u16 16) u80 80),(R u29 Z1555 29),(R u29 Z1555 29)⟩,(R u113 Z2604 113),Z4027⟩,⟨⟨(R (R Z772 u77 77) u80 80),(R Z5406 u20 20),(R (R Z772 u77 77) u80 80),(R (R Z772 u77 77) u80 80)⟩,⟨Z1834,(R (R Z7471 u16 16) u80 80),Z1834,Z1834⟩,Z2978,(R Z4372 u90 90)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4582,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1142 u88 88),(R Z5589 u90 90),(R Z1142 u88 88),(R Z1142 u88 88)⟩,Z2185,Z3462⟩,⟨⟨(R u14 Z267 14),(R Z4829 u90 90),(R u14 Z267 14),(R u14 Z267 14)⟩,⟨Z1406,Z5781,Z1406,Z1406⟩,(R u109 Z2363 109),Z3762⟩,⟨⟨Z512,Z5248,Z512,Z512⟩,⟨(R (R Z1629 u16 16) u64 64),(R (R Z7199 u16 16) u80 80),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,(R Z2678 u124 124),Z4215⟩,⟨⟨(R Z907 u20 20),(R Z5441 u90 90),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R Z1869 u104 104),(R (R Z7710 u40 40) u104 104),(R Z1869 u104 104),(R Z1869 u104 104)⟩,(R (R Z3046 u124 124) u127 127),Z4415⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4668,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1191,(R Z5620 u90 90),Z1191,Z1191⟩,Z2223,Z3564⟩,⟨⟨(R u39 Z307 39),Z4857,(R u39 Z307 39),(R u39 Z307 39)⟩,⟨(R u76 Z1456 76),Z6842,(R u76 Z1456 76),(R u76 Z1456 76)⟩,(R u113 Z2508 113),Z3868⟩,⟨⟨(R u76 Z548 76),Z5278,(R u76 Z548 76),(R u76 Z548 76)⟩,⟨Z1749,(R (R Z7412 u16 16) u80 80),Z1749,Z1749⟩,(R u120 Z2774 120),(R (R Z4262 u20 20) u90 90)⟩,⟨⟨Z970,Z5471,Z970,Z970⟩,⟨Z1960,(R (R Z7770 u40 40) u104 104),Z1960,Z1960⟩,(R (R u60 Z3075 60) u64 64),(R Z4450 u90 90)⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4777,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u29 Z1255 29),Z5666,(R u29 Z1255 29),(R u29 Z1255 29)⟩,(R u60 Z2248 60),Z3620⟩,⟨⟨(R Z348 u103 103),(R (R Z5195 u20 20) u90 90),(R Z348 u103 103),(R Z348 u103 103)⟩,⟨(R u29 Z1501 29),(R (R Z6937 u16 16) u80 80),(R u29 Z1501 29),(R u29 Z1501 29)⟩,(R u49 Z2529 49),Z3983⟩,⟨⟨(R (R u76 Z613 76) u80 80),(R (R Z5345 u20 20) u90 90),(R (R u76 Z613 76) u80 80),(R (R u76 Z613 76) u80 80)⟩,⟨Z1800,(R (R Z7446 u16 16) u80 80),Z1800,Z1800⟩,(R u128 (R u120 Z2871 120) 128),Z4325⟩,⟨⟨Z1025,(R Z5515 u90 90),Z1025,Z1025⟩,⟨(R (R (R u39 Z2002 39) u40 40) u47 47),(R (R Z7815 u40 40) u104 104),(R (R (R u39 Z2002 39) u40 40) u47 47),(R (R (R u39 Z2002 39) u40 40) u47 47)⟩,(R u63 (R (R Z3237 u47 47) u61 61) 63),Z4505⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4546,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u24 Z1099 24),Z5552,(R u24 Z1099 24),(R u24 Z1099 24)⟩,(R Z2158 u46 46),Z3412⟩,⟨⟨(R u65 Z232 65),Z4811,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1370,Z5723,Z1370,Z1370⟩,(R u109 Z2313 109),Z3719⟩,⟨⟨(R u65 Z441 65),Z5228,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u29 Z1565 29),(R (R Z7075 u16 16) u80 80),(R u29 Z1565 29),(R u29 Z1565 29)⟩,(R u113 Z2614 113),Z4042⟩,⟨⟨Z830,Z5421,Z830,Z830⟩,⟨Z1847,(R (R Z7486 u16 16) u80 80),Z1847,Z1847⟩,(R (R Z2995 u90 90) u124 124),Z4378⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4596,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1146,(R Z5596 u90 90),Z1146,Z1146⟩,Z2189,Z3467⟩,⟨⟨Z283,(R Z4836 u90 90),Z283,Z283⟩,⟨Z1410,Z5841,Z1410,Z1410⟩,Z2435,Z3773⟩,⟨⟨(R Z533 u12 12),Z5256,(R Z533 u12 12),(R Z533 u12 12)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R (R (R Z7299 u16 16) u40 40) u80 80) u104 104),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R Z2731 u125 125),Z4227⟩,⟨⟨(R Z931 u90 90),Z5448,(R Z931 u90 90),(R Z931 u90 90)⟩,⟨(R u109 Z1905 109),Z7720,(R u109 Z1905 109),(R u109 Z1905 109)⟩,(R (R Z3050 u124 124) u127 127),(R Z4425 u90 90)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4687,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1196 u88 88),(R Z5636 u90 90),(R Z1196 u88 88),(R Z1196 u88 88)⟩,Z2233,Z3574⟩,⟨⟨(R u39 Z315 39),Z4866,(R u39 Z315 39),(R u39 Z315 39)⟩,⟨(R u29 Z1473 29),(R (R Z6856 u40 40) u104 104),(R u29 Z1473 29),(R u29 Z1473 29)⟩,(R u113 Z2512 113),Z3876⟩,⟨⟨Z557,Z5296,Z557,Z557⟩,⟨Z1759,(R (R Z7420 u16 16) u80 80),Z1759,Z1759⟩,Z2779,(R Z4270 u20 20)⟩,⟨⟨Z980,Z5479,Z980,Z980⟩,⟨(R Z1971 u104 104),Z7776,(R Z1971 u104 104),(R Z1971 u104 104)⟩,(R (R Z3180 u61 61) u64 64),(R Z4464 u90 90)⟩⟩,⟨⟨⟨(R u76 Z175 76),(R Z4784 u20 20),(R u76 Z175 76),(R u76 Z175 76)⟩,⟨(R Z1304 u90 90),Z5675,(R Z1304 u90 90),(R Z1304 u90 90)⟩,(R u60 Z2256 60),Z3652⟩,⟨⟨(R Z352 u103 103),(R Z5202 u20 20),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R u29 Z1505 29),(R (R Z6941 u16 16) u80 80),(R u29 Z1505 29),(R u29 Z1505 29)⟩,(R u113 Z2551 113),Z3994⟩,⟨⟨(R (R u76 Z617 76) u80 80),(R Z5357 u20 20),(R (R u76 Z617 76) u80 80),(R (R u76 Z617 76) u80 80)⟩,⟨(R Z1814 u103 103),(R (R (R (R Z7453 u16 16) u40 40) u80 80) u104 104),(R Z1814 u103 103),(R Z1814 u103 103)⟩,(R u113 Z2921 113),Z4332⟩,⟨⟨(R Z1036 u88 88),Z5522,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R u45 Z2095 45),Z7840,(R u45 Z2095 45),(R u45 Z2095 45)⟩,(R u128 (R u120 Z3310 120) 128),Z4513⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4556,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u24 Z1108 24),Z5566,(R u24 Z1108 24),(R u24 Z1108 24)⟩,Z2171,Z3428⟩,⟨⟨(R u14 Z249 14),Z4817,(R u14 Z249 14),(R u14 Z249 14)⟩,⟨Z1383,Z5738,Z1383,Z1383⟩,(R u109 Z2319 109),Z3735⟩,⟨⟨(R u14 Z465 14),(R Z5235 u90 90),(R u14 Z465 14),(R u14 Z465 14)⟩,⟨(R u63 (R u29 Z1569 29) 63),(R (R Z7137 u40 40) u104 104),(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,Z2626,Z4194⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5429,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1858,(R (R Z7607 u40 40) u104 104),Z1858,Z1858⟩,Z2999,Z4398⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4614,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u24 Z1152 24),(R Z5602 u90 90),(R u24 Z1152 24),(R u24 Z1152 24)⟩,Z2203,Z3498⟩,⟨⟨Z292,Z4843,Z292,Z292⟩,⟨Z1414,(R (R Z6782 u16 16) u80 80),Z1414,Z1414⟩,(R (R (R (R (R Z2459 u16 16) u40 40) u46 46) u47 47) u64 64),Z3823⟩,⟨⟨(R u76 Z539 76),Z5262,(R u76 Z539 76),(R u76 Z539 76)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z7305 u16 16) u80 80),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u120 Z2762 120),Z4236⟩,⟨⟨Z936,Z5455,Z936,Z936⟩,⟨Z1924,Z7734,Z1924,Z1924⟩,(R u60 Z3060 60),(R Z4434 u90 90)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4704,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1200,Z5653,Z1200,Z1200⟩,Z2238,Z3591⟩,⟨⟨Z328,Z4883,Z328,Z328⟩,⟨(R u93 Z1484 93),Z6863,(R u93 Z1484 93),(R u93 Z1484 93)⟩,(R u113 Z2516 113),Z3881⟩,⟨⟨(R u76 Z599 76),(R (R Z5314 u20 20) u90 90),(R u76 Z599 76),(R u76 Z599 76)⟩,⟨Z1763,(R (R Z7437 u16 16) u80 80),Z1763,Z1763⟩,(R u63 (R u39 Z2801 39) 63),(R Z4295 u20 20)⟩,⟨⟨Z985,Z5494,Z985,Z985⟩,⟨Z1975,Z7794,Z1975,Z1975⟩,(R u128 Z3195 128),Z4475⟩⟩,⟨⟨⟨(R u76 Z182 76),(R Z4792 u20 20),(R u76 Z182 76),(R u76 Z182 76)⟩,⟨Z1321,Z5691,Z1321,Z1321⟩,Z2270,Z3677⟩,⟨⟨(R u24 Z359 24),(R Z5209 u90 90),(R u24 Z359 24),(R u24 Z359 24)⟩,⟨(R u29 Z1509 29),(R (R Z6984 u40 40) u104 104),(R u29 Z1509 29),(R u29 Z1509 29)⟩,(R u113 Z2555 113),Z4007⟩,⟨⟨(R (R (R u14 (R Z695 u13 13) 14) u16 16) u46 46),(R Z5368 u20 20),(R (R (R u14 (R Z695 u13 13) 14) u16 16) u46 46),(R (R (R u14 (R Z695 u13 13) 14) u16 16) u46 46)⟩,⟨Z1820,(R (R Z7459 u16 16) u80 80),Z1820,Z1820⟩,(R Z2942 u125 125),Z4346⟩,⟨⟨(R Z1040 u88 88),Z5527,(R Z1040 u88 88),(R Z1040 u88 88)⟩,(R u109 Z2116 109),Z3320,Z4518⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z4528,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u93 Z1070 93),Z5536,(R u93 Z1070 93),(R u93 Z1070 93)⟩,Z2145,Z3333⟩,⟨⟨Z190,(R Z4800 u90 90),Z190,Z190⟩,⟨Z1329,Z5710,Z1329,Z1329⟩,Z2279,Z3706⟩,⟨⟨(R (R (R Z403 u80 80) u88 88) u104 104),Z5215,(R (R (R Z403 u80 80) u88 88) u104 104),(R (R (R Z403 u80 80) u88 88) u104 104)⟩,⟨(R (R Z1552 u78 78) u90 90),(R (R Z7010 u40 40) u104 104),(R (R Z1552 u78 78) u90 90),(R (R Z1552 u78 78) u90 90)⟩,(R u49 Z2588 49),Z4023⟩,⟨⟨(R (R (R Z748 u13 13) u16 16) u47 47),(R Z5398 u20 20),(R (R (R Z748 u13 13) u16 16) u47 47),(R (R (R Z748 u13 13) u16 16) u47 47)⟩,⟨Z1828,(R (R (R (R Z7465 u16 16) u40 40) u80 80) u104 104),Z1828,Z1828⟩,(R u60 Z2959 60),Z4364⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4568,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1139,Z5579,Z1139,Z1139⟩,Z2182,Z3456⟩,⟨⟨Z263,(R Z4826 u90 90),Z263,Z263⟩,⟨Z1394,Z5769,Z1394,Z1394⟩,(R u109 Z2358 109),Z3758⟩,⟨⟨(R u76 Z489 76),(R Z5241 u90 90),(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R u93 Z1591 93),(R (R Z7192 u16 16) u80 80),(R u93 Z1591 93),(R u93 Z1591 93)⟩,(R u120 Z2661 120),Z4210⟩,⟨⟨Z883,(R Z5436 u90 90),Z883,Z883⟩,⟨(R Z1866 u104 104),(R (R Z7706 u40 40) u104 104),(R Z1866 u104 104),(R Z1866 u104 104)⟩,(R u63 Z3018 63),Z4403⟩⟩,⟨⟨⟨Z87,Z4656,Z87,Z87⟩,⟨Z1174,(R Z5615 u90 90),Z1174,Z1174⟩,(R Z2212 u47 47),Z3540⟩,⟨⟨(R Z298 u78 78),Z4852,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1444,Z6839,Z1444,Z1444⟩,(R u49 Z2505 49),Z3860⟩,⟨⟨(R u76 Z545 76),Z5271,(R u76 Z545 76),(R u76 Z545 76)⟩,⟨Z1723,(R (R Z7406 u16 16) u80 80),Z1723,Z1723⟩,(R u120 Z2771 120),(R Z4256 u20 20)⟩,⟨⟨Z967,Z5466,Z967,Z967⟩,⟨(R (R Z1948 u40 40) u46 46),(R (R Z7745 u40 40) u104 104),(R (R Z1948 u40 40) u46 46),(R (R Z1948 u40 40) u46 46)⟩,(R u60 Z3068 60),(R Z4446 u90 90)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4772,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R (R u24 (R Z1223 u20 20) 24) u56 56),Z5661,(R (R u24 (R Z1223 u20 20) 24) u56 56),(R (R u24 (R Z1223 u20 20) 24) u56 56)⟩,Z2243,Z3616⟩,⟨⟨Z340,Z4896,Z340,Z340⟩,⟨(R u93 Z1493 93),(R (R Z6933 u16 16) u80 80),(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R u49 Z2525 49),Z3886⟩,⟨⟨(R u76 Z607 76),(R Z5335 u20 20),(R u76 Z607 76),(R u76 Z607 76)⟩,⟨(R u39 Z1783 39),(R (R Z7442 u16 16) u80 80),(R u39 Z1783 39),(R u39 Z1783 39)⟩,(R (R Z2839 u103 103) u127 127),(R Z4318 u90 90)⟩,⟨⟨Z1019,(R Z5511 u90 90),Z1019,Z1019⟩,⟨(R (R (R u39 Z1998 39) u40 40) u47 47),(R (R Z7805 u40 40) u104 104),(R (R (R u39 Z1998 39) u40 40) u47 47),(R (R (R u39 Z1998 39) u40 40) u47 47)⟩,(R (R u63 (R Z3233 u61 61) 63) u64 64),Z4493⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4534,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1095,Z5545,Z1095,Z1095⟩,Z2152,Z3352⟩,⟨⟨(R u65 Z221 65),Z4806,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1360,Z5718,Z1360,Z1360⟩,(R Z2289 u124 124),Z3715⟩,⟨⟨(R u1 Z421 1),(R Z5222 u90 90),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R u29 Z1556 29),(R (R Z7071 u16 16) u80 80),(R u29 Z1556 29),(R u29 Z1556 29)⟩,(R u113 Z2605 113),Z4029⟩,⟨⟨(R (R Z773 u77 77) u80 80),(R Z5410 u20 20),(R (R Z773 u77 77) u80 80),(R (R Z773 u77 77) u80 80)⟩,⟨Z1838,(R (R Z7476 u16 16) u80 80),Z1838,Z1838⟩,Z2989,Z4374⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4583,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1143 u88 88),(R Z5591 u90 90),(R Z1143 u88 88),(R Z1143 u88 88)⟩,Z2186,Z3463⟩,⟨⟨Z270,(R Z4831 u90 90),Z270,Z270⟩,⟨Z1407,Z5797,Z1407,Z1407⟩,(R u109 Z2409 109),Z3763⟩,⟨⟨Z525,Z5251,Z525,Z525⟩,⟨(R u128 Z1639 128),(R (R Z7265 u40 40) u104 104),(R u128 Z1639 128),(R u128 Z1639 128)⟩,(R u113 Z2708 113),Z4216⟩,⟨⟨Z921,Z5443,Z921,Z921⟩,⟨(R Z1870 u104 104),Z7712,(R Z1870 u104 104),(R Z1870 u104 104)⟩,(R (R Z3047 u124 124) u127 127),Z4416⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4675,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1192,(R Z5623 u90 90),Z1192,Z1192⟩,Z2229,Z3566⟩,⟨⟨Z308,Z4861,Z308,Z308⟩,⟨(R (R Z1461 u90 90) u124 124),(R (R Z6848 u40 40) u104 104),(R (R Z1461 u90 90) u124 124),(R (R Z1461 u90 90) u124 124)⟩,(R u113 Z2509 113),Z3873⟩,⟨⟨Z550,Z5280,Z550,Z550⟩,⟨Z1753,(R (R (R (R Z7415 u16 16) u40 40) u80 80) u104 104),Z1753,Z1753⟩,(R u120 Z2775 120),(R (R Z4263 u20 20) u90 90)⟩,⟨⟨Z971,Z5474,Z971,Z971⟩,⟨Z1967,(R (R Z7771 u40 40) u104 104),Z1967,Z1967⟩,(R (R u60 Z3077 60) u64 64),(R Z4451 u90 90)⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),Z4778,(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨(R u93 Z1292 93),Z5667,(R u93 Z1292 93),(R u93 Z1292 93)⟩,(R u60 Z2250 60),Z3633⟩,⟨⟨(R Z349 u103 103),(R Z5196 u20 20),(R Z349 u103 103),(R Z349 u103 103)⟩,⟨(R u29 Z1502 29),(R (R (R (R Z6938 u16 16) u40 40) u80 80) u104 104),(R u29 Z1502 29),(R u29 Z1502 29)⟩,(R u49 Z2531 49),(R Z3986 u20 20)⟩,⟨⟨(R (R u76 Z614 76) u80 80),(R (R Z5346 u20 20) u90 90),(R (R u76 Z614 76) u80 80),(R (R u76 Z614 76) u80 80)⟩,⟨Z1811,(R (R Z7447 u16 16) u80 80),Z1811,Z1811⟩,(R u128 (R u120 Z2877 120) 128),Z4326⟩,⟨⟨Z1029,(R Z5516 u90 90),Z1029,Z1029⟩,⟨(R (R u39 Z2003 39) u47 47),Z7820,(R (R u39 Z2003 39) u47 47),(R (R u39 Z2003 39) u47 47)⟩,(R u128 (R u120 Z3304 120) 128),Z4506⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4547,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1101,Z5553,Z1101,Z1101⟩,(R Z2159 u46 46),Z3417⟩,⟨⟨(R u65 Z233 65),(R Z4813 u90 90),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1376,Z5732,Z1376,Z1376⟩,(R u109 Z2314 109),Z3722⟩,⟨⟨(R u65 Z446 65),Z5229,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u63 (R u29 Z1566 29) 63),(R (R Z7077 u16 16) u80 80),(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,(R u113 Z2615 113),Z4043⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5424,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1848,Z7497,Z1848,Z1848⟩,(R (R Z2996 u90 90) u124 124),Z4380⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4599,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1147 u88 88),(R Z5598 u90 90),(R Z1147 u88 88),(R Z1147 u88 88)⟩,Z2197,Z3488⟩,⟨⟨Z285,Z4838,Z285,Z285⟩,⟨Z1411,Z5845,Z1411,Z1411⟩,(R (R (R (R Z2456 u40 40) u46 46) u47 47) u64 64),Z3774⟩,⟨⟨(R Z535 u12 12),Z5258,(R Z535 u12 12),(R Z535 u12 12)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z7300 u16 16) u80 80),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,Z2734,Z4231⟩,⟨⟨Z932,Z5449,Z932,Z932⟩,⟨(R u109 Z1906 109),Z7721,(R u109 Z1906 109),(R u109 Z1906 109)⟩,(R u60 Z3054 60),(R Z4426 u90 90)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4688,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1197 u88 88),(R Z5638 u90 90),(R Z1197 u88 88),(R Z1197 u88 88)⟩,Z2235,Z3575⟩,⟨⟨Z317,Z4869,Z317,Z317⟩,⟨(R u29 Z1474 29),(R (R Z6857 u40 40) u104 104),(R u29 Z1474 29),(R u29 Z1474 29)⟩,(R u113 Z2513 113),Z3878⟩,⟨⟨Z558,Z5298,Z558,Z558⟩,⟨Z1760,(R (R Z7434 u16 16) u80 80),Z1760,Z1760⟩,Z2780,(R Z4276 u20 20)⟩,⟨⟨Z981,Z5488,Z981,Z981⟩,⟨(R Z1972 u104 104),Z7779,(R Z1972 u104 104),(R Z1972 u104 104)⟩,(R (R (R Z3181 u46 46) u61 61) u64 64),Z4470⟩⟩,⟨⟨⟨(R u76 Z178 76),(R (R Z4786 u20 20) u90 90),(R u76 Z178 76),(R u76 Z178 76)⟩,⟨Z1310,Z5678,Z1310,Z1310⟩,(R u60 Z2259 60),Z3671⟩,⟨⟨Z353,(R Z5203 u20 20),Z353,Z353⟩,⟨(R u29 (R u14 Z1506 14) 29),(R (R Z6943 u16 16) u80 80),(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,(R u113 Z2552 113),(R Z3998 u90 90)⟩,⟨⟨(R (R u14 (R Z692 u13 13) 14) u16 16),(R Z5358 u20 20),(R (R u14 (R Z692 u13 13) 14) u16 16),(R (R u14 (R Z692 u13 13) 14) u16 16)⟩,⟨Z1815,(R (R Z7454 u16 16) u80 80),Z1815,Z1815⟩,(R u113 Z2927 113),Z4334⟩,⟨⟨(R Z1037 u88 88),Z5523,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z2107,Z7849,Z2107,Z2107⟩,(R u128 (R (R Z3313 u124 124) u127 127) 128),Z4514⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4561,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u24 Z1111 24),Z5567,(R u24 Z1111 24),(R u24 Z1111 24)⟩,Z2176,Z3451⟩,⟨⟨(R u14 Z255 14),Z4819,(R u14 Z255 14),(R u14 Z255 14)⟩,⟨Z1384,Z5741,Z1384,Z1384⟩,(R u109 Z2322 109),Z3737⟩,⟨⟨(R u14 Z466 14),(R Z5236 u90 90),(R u14 Z466 14),(R u14 Z466 14)⟩,⟨(R u93 Z1580 93),(R (R Z7145 u40 40) u104 104),(R u93 Z1580 93),(R u93 Z1580 93)⟩,Z2628,Z4198⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z5431 u90 90),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1859,Z7630,Z1859,Z1859⟩,(R u63 (R u60 Z3000 60) 63),Z4399⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4615,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u24 Z1154 24),(R Z5603 u90 90),(R u24 Z1154 24),(R u24 Z1154 24)⟩,Z2204,Z3500⟩,⟨⟨(R Z294 u78 78),Z4844,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u60 Z1417 60),(R (R (R (R Z6785 u16 16) u40 40) u80 80) u104 104),(R u60 Z1417 60),(R u60 Z1417 60)⟩,(R (R (R (R Z2460 u16 16) u40 40) u47 47) u64 64),Z3830⟩,⟨⟨(R u76 Z541 76),Z5263,(R u76 Z541 76),(R u76 Z541 76)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z7343,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u120 Z2763 120),Z4246⟩,⟨⟨(R Z957 u20 20),Z5457,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1934,Z7735,Z1934,Z1934⟩,(R u60 Z3061 60),(R Z4435 u90 90)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4768 u20 20),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u24 Z1203 24),Z5654,(R u24 Z1203 24),(R u24 Z1203 24)⟩,Z2239,Z3596⟩,⟨⟨Z329,Z4884,Z329,Z329⟩,⟨(R u93 Z1485 93),(R (R Z6886 u16 16) u80 80),(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R u113 Z2517 113),Z3882⟩,⟨⟨(R u76 Z600 76),(R Z5320 u20 20),(R u76 Z600 76),(R u76 Z600 76)⟩,⟨Z1765,(R (R Z7438 u16 16) u80 80),Z1765,Z1765⟩,(R u63 (R u39 Z2804 39) 63),(R Z4296 u20 20)⟩,⟨⟨Z986,Z5497,Z986,Z986⟩,⟨(R Z1976 u104 104),(R (R Z7797 u40 40) u104 104),(R Z1976 u104 104),(R Z1976 u104 104)⟩,(R u128 Z3197 128),Z4476⟩⟩,⟨⟨⟨(R u76 Z184 76),(R Z4793 u20 20),(R u76 Z184 76),(R u76 Z184 76)⟩,⟨Z1322,Z5693,Z1322,Z1322⟩,(R u76 Z2272 76),Z3680⟩,⟨⟨(R u24 Z365 24),Z5210,(R u24 Z365 24),(R u24 Z365 24)⟩,⟨(R u29 (R u14 Z1510 14) 29),Z6987,(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,(R u113 Z2556 113),Z4008⟩,⟨⟨(R (R u14 (R Z696 u13 13) 14) u46 46),(R Z5371 u20 20),(R (R u14 (R Z696 u13 13) 14) u46 46),(R (R u14 (R Z696 u13 13) 14) u46 46)⟩,⟨Z1821,(R (R (R (R Z7461 u16 16) u40 40) u80 80) u104 104),Z1821,Z1821⟩,Z2946,Z4349⟩,⟨⟨(R Z1041 u88 88),Z5530,(R Z1041 u88 88),(R Z1041 u88 88)⟩,(R u109 Z2121 109),Z3323,Z4519⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4530,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u93 Z1076 93),Z5537,(R u93 Z1076 93),(R u93 Z1076 93)⟩,Z2146,Z3335⟩,⟨⟨Z194,Z4801,Z194,Z194⟩,⟨Z1330,Z5711,Z1330,Z1330⟩,(R u76 Z2281 76),Z3707⟩,⟨⟨(R (R (R Z404 u80 80) u88 88) u104 104),Z5216,(R (R (R Z404 u80 80) u88 88) u104 104),(R (R (R Z404 u80 80) u88 88) u104 104)⟩,⟨Z1553,(R (R Z7011 u40 40) u104 104),Z1553,Z1553⟩,(R u49 Z2591 49),Z4024⟩,⟨⟨(R (R Z750 u13 13) u47 47),(R Z5401 u20 20),(R (R Z750 u13 13) u47 47),(R (R Z750 u13 13) u47 47)⟩,⟨Z1832,(R (R (R (R Z7466 u16 16) u40 40) u80 80) u104 104),Z1832,Z1832⟩,(R u60 Z2962 60),(R Z4369 u90 90)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4569,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1140,(R Z5587 u90 90),Z1140,Z1140⟩,Z2183,Z3458⟩,⟨⟨(R u14 Z264 14),(R Z4827 u90 90),(R u14 Z264 14),(R u14 Z264 14)⟩,⟨Z1395,Z5772,Z1395,Z1395⟩,(R u109 Z2360 109),Z3759⟩,⟨⟨(R u76 Z500 76),(R Z5242 u90 90),(R u76 Z500 76),(R u76 Z500 76)⟩,⟨(R u93 Z1593 93),(R (R (R (R Z7194 u16 16) u40 40) u80 80) u104 104),(R u93 Z1593 93),(R u93 Z1593 93)⟩,(R u120 Z2667 120),Z4211⟩,⟨⟨(R Z904 u20 20),(R Z5437 u90 90),(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R Z1867 u104 104),(R (R Z7707 u40 40) u104 104),(R Z1867 u104 104),(R Z1867 u104 104)⟩,Z3041,Z4404⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4666,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1186,(R Z5618 u90 90),Z1186,Z1186⟩,(R Z2214 u47 47),Z3545⟩,⟨⟨(R Z299 u78 78),Z4853,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R u76 Z1445 76),(R (R Z6840 u40 40) u104 104),(R u76 Z1445 76),(R u76 Z1445 76)⟩,(R u113 Z2506 113),Z3861⟩,⟨⟨(R u76 Z546 76),Z5272,(R u76 Z546 76),(R u76 Z546 76)⟩,⟨Z1736,(R (R Z7408 u16 16) u80 80),Z1736,Z1736⟩,(R u120 Z2772 120),(R Z4258 u20 20)⟩,⟨⟨Z968,Z5467,Z968,Z968⟩,⟨Z1956,Z7748,Z1956,Z1956⟩,(R u60 Z3072 60),(R Z4447 u90 90)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4773,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R u24 (R Z1226 u20 20) 24) u56 56),Z5663,(R (R u24 (R Z1226 u20 20) 24) u56 56),(R (R u24 (R Z1226 u20 20) 24) u56 56)⟩,(R u60 Z2245 60),Z3618⟩,⟨⟨Z343,(R Z5193 u20 20),Z343,Z343⟩,⟨(R (R u93 (R Z1499 u77 77) 93) u125 125),(R (R Z6935 u16 16) u80 80),(R (R u93 (R Z1499 u77 77) 93) u125 125),(R (R u93 (R Z1499 u77 77) 93) u125 125)⟩,(R u49 Z2526 49),(R Z3923 u90 90)⟩,⟨⟨(R u76 Z611 76),(R (R Z5341 u20 20) u90 90),(R u76 Z611 76),(R u76 Z611 76)⟩,⟨Z1789,(R (R Z7444 u16 16) u80 80),Z1789,Z1789⟩,(R u120 Z2867 120),(R Z4320 u90 90)⟩,⟨⟨Z1023,(R Z5512 u90 90),Z1023,Z1023⟩,⟨(R (R (R u39 Z1999 39) u40 40) u47 47),(R (R Z7806 u40 40) u104 104),(R (R (R u39 Z1999 39) u40 40) u47 47),(R (R (R u39 Z1999 39) u40 40) u47 47)⟩,(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64),Z4495⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4535,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u24 Z1096 24),Z5546,(R u24 Z1096 24),(R u24 Z1096 24)⟩,Z2156,Z3361⟩,⟨⟨(R u65 Z226 65),Z4807,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1364,Z5719,Z1364,Z1364⟩,(R u45 Z2306 45),Z3716⟩,⟨⟨(R u65 Z434 65),Z5224,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u63 (R u29 Z1557 29) 63),(R (R Z7073 u16 16) u80 80),(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,(R u113 Z2612 113),Z4031⟩,⟨⟨(R (R Z774 u77 77) u80 80),(R Z5418 u90 90),(R (R Z774 u77 77) u80 80),(R (R Z774 u77 77) u80 80)⟩,⟨(R Z1840 u40 40),(R (R Z7480 u16 16) u80 80),(R Z1840 u40 40),(R Z1840 u40 40)⟩,(R Z2993 u124 124),Z4375⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4584,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1144 u88 88),(R Z5592 u90 90),(R Z1144 u88 88),(R Z1144 u88 88)⟩,Z2187,Z3464⟩,⟨⟨Z276,(R Z4832 u90 90),Z276,Z276⟩,⟨Z1408,Z5802,Z1408,Z1408⟩,(R u109 Z2412 109),Z3764⟩,⟨⟨Z529,Z5252,Z529,Z529⟩,⟨(R u128 Z1645 128),(R (R Z7296 u16 16) u80 80),(R u128 Z1645 128),(R u128 Z1645 128)⟩,(R u113 Z2713 113),Z4219⟩,⟨⟨Z922,Z5444,Z922,Z922⟩,⟨Z1871,Z7715,Z1871,Z1871⟩,(R (R Z3048 u124 124) u127 127),(R Z4422 u90 90)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4676,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1193,(R Z5632 u90 90),Z1193,Z1193⟩,Z2230,Z3570⟩,⟨⟨(R u39 Z309 39),Z4862,(R u39 Z309 39),(R u39 Z309 39)⟩,⟨(R u29 Z1468 29),Z6849,(R u29 Z1468 29),(R u29 Z1468 29)⟩,(R u113 Z2510 113),Z3874⟩,⟨⟨Z554,Z5283,Z554,Z554⟩,⟨Z1755,(R (R Z7418 u16 16) u80 80),Z1755,Z1755⟩,(R u120 Z2776 120),(R (R Z4264 u20 20) u90 90)⟩,⟨⟨Z972,Z5475,Z972,Z972⟩,⟨Z1968,(R (R Z7773 u40 40) u104 104),Z1968,Z1968⟩,(R (R u60 Z3078 60) u64 64),(R Z4452 u90 90)⟩⟩,⟨⟨⟨(R u76 Z172 76),Z4779,(R u76 Z172 76),(R u76 Z172 76)⟩,⟨(R u93 Z1293 93),Z5670,(R u93 Z1293 93),(R u93 Z1293 93)⟩,Z2253,Z3639⟩,⟨⟨(R Z350 u103 103),(R Z5197 u20 20),(R Z350 u103 103),(R Z350 u103 103)⟩,⟨(R u29 (R u14 Z1503 14) 29),(R (R Z6939 u16 16) u80 80),(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,(R u49 Z2532 49),Z3990⟩,⟨⟨(R u76 Z615 76),(R (R Z5347 u20 20) u90 90),(R u76 Z615 76),(R u76 Z615 76)⟩,⟨(R Z1812 u103 103),(R (R Z7450 u16 16) u80 80),(R Z1812 u103 103),(R Z1812 u103 103)⟩,(R u120 (R (R Z2889 u88 88) u104 104) 120),Z4328⟩,⟨⟨Z1031,(R Z5519 u90 90),Z1031,Z1031⟩,⟨Z2083,Z7821,Z2083,Z2083⟩,(R u128 (R u120 Z3305 120) 128),Z4507⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4548,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1105,Z5554,Z1105,Z1105⟩,(R Z2161 u46 46),Z3424⟩,⟨⟨(R Z244 u77 77),Z4815,(R Z244 u77 77),(R Z244 u77 77)⟩,⟨Z1381,Z5733,Z1381,Z1381⟩,(R u109 Z2315 109),Z3726⟩,⟨⟨(R Z455 u77 77),Z5230,(R Z455 u77 77),(R Z455 u77 77)⟩,⟨(R u29 Z1567 29),(R (R Z7078 u16 16) u80 80),(R u29 Z1567 29),(R u29 Z1567 29)⟩,(R u113 Z2616 113),Z4044⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5425,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1853,Z7517,Z1853,Z1853⟩,(R Z2997 u90 90),Z4386⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4602,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1148,(R Z5599 u90 90),Z1148,Z1148⟩,Z2198,Z3489⟩,⟨⟨Z286,Z4839,Z286,Z286⟩,⟨Z1412,Z5855,Z1412,Z1412⟩,(R (R (R (R Z2457 u16 16) u40 40) u46 46) u47 47),Z3794⟩,⟨⟨(R Z536 u12 12),Z5259,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z7301 u16 16) u80 80),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,Z2754,Z4232⟩,⟨⟨(R Z933 u90 90),Z5452,(R Z933 u90 90),(R Z933 u90 90)⟩,⟨(R u109 Z1917 109),Z7730,(R u109 Z1917 109),(R u109 Z1917 109)⟩,(R u60 Z3055 60),(R Z4430 u90 90)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4702,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1198 u88 88),(R Z5641 u90 90),(R Z1198 u88 88),(R Z1198 u88 88)⟩,Z2236,Z3585⟩,⟨⟨(R u39 Z318 39),Z4870,(R u39 Z318 39),(R u39 Z318 39)⟩,⟨(R u29 Z1477 29),(R (R Z6858 u40 40) u104 104),(R u29 Z1477 29),(R u29 Z1477 29)⟩,(R u113 Z2514 113),Z3879⟩,⟨⟨(R u76 Z593 76),Z5301,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1761,(R (R Z7435 u16 16) u80 80),Z1761,Z1761⟩,Z2785,(R Z4280 u20 20)⟩,⟨⟨Z983,Z5489,Z983,Z983⟩,⟨(R Z1973 u104 104),Z7780,(R Z1973 u104 104),(R Z1973 u104 104)⟩,(R (R (R Z3182 u46 46) u61 61) u64 64),Z4472⟩⟩,⟨⟨⟨Z179,(R Z4787 u20 20),Z179,Z179⟩,⟨Z1316,Z5687,Z1316,Z1316⟩,(R Z2264 u12 12),Z3672⟩,⟨⟨Z354,(R Z5206 u20 20),Z354,Z354⟩,⟨(R u29 Z1507 29),Z6948,(R u29 Z1507 29),(R u29 Z1507 29)⟩,(R u113 Z2553 113),Z4002⟩,⟨⟨(R (R (R u14 (R Z693 u13 13) 14) u16 16) u46 46),(R Z5366 u20 20),(R (R (R u14 (R Z693 u13 13) 14) u16 16) u46 46),(R (R (R u14 (R Z693 u13 13) 14) u16 16) u46 46)⟩,⟨(R Z1817 u103 103),(R (R Z7455 u16 16) u80 80),(R Z1817 u103 103),(R Z1817 u103 103)⟩,(R u113 Z2928 113),Z4336⟩,⟨⟨(R Z1038 u88 88),Z5525,(R Z1038 u88 88),(R Z1038 u88 88)⟩,(R u109 Z2110 109),Z3317,Z4515⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4563,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1114,Z5570,Z1114,Z1114⟩,Z2177,Z3452⟩,⟨⟨(R u14 Z256 14),Z4820,(R u14 Z256 14),(R u14 Z256 14)⟩,⟨Z1385,Z5745,Z1385,Z1385⟩,(R (R u109 (R Z2328 u77 77) 109) u125 125),Z3739⟩,⟨⟨(R u14 Z476 14),(R Z5237 u90 90),(R u14 Z476 14),(R u14 Z476 14)⟩,⟨(R u93 Z1581 93),(R (R Z7147 u40 40) u104 104),(R u93 Z1581 93),(R u93 Z1581 93)⟩,(R u60 Z2642 60),(R Z4202 u90 90)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5432 u90 90),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1860,(R (R Z7689 u40 40) u104 104),Z1860,Z1860⟩,(R u63 (R u60 Z3005 60) 63),Z4400⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4616,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u24 Z1155 24),(R Z5606 u90 90),(R u24 Z1155 24),(R u24 Z1155 24)⟩,Z2205,Z3503⟩,⟨⟨(R Z295 u78 78),Z4847,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u60 Z1420 60),(R (R Z6786 u16 16) u80 80),(R u60 Z1420 60),(R u60 Z1420 60)⟩,(R u128 Z2467 128),Z3854⟩,⟨⟨(R u76 Z542 76),Z5266,(R u76 Z542 76),(R u76 Z542 76)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z7400 u16 16) u80 80),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u120 Z2764 120),Z4247⟩,⟨⟨(R Z958 u20 20),Z5458,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨Z1943,(R (R Z7741 u40 40) u104 104),Z1943,Z1943⟩,(R u60 Z3062 60),(R Z4441 u90 90)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4769,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u24 Z1204 24),Z5656,(R u24 Z1204 24),(R u24 Z1204 24)⟩,Z2240,Z3613⟩,⟨⟨Z331,Z4887,Z331,Z331⟩,⟨(R u93 Z1486 93),(R (R Z6902 u16 16) u80 80),(R u93 Z1486 93),(R u93 Z1486 93)⟩,(R u113 Z2518 113),Z3883⟩,⟨⟨(R u76 Z601 76),(R Z5321 u20 20),(R u76 Z601 76),(R u76 Z601 76)⟩,⟨(R u39 Z1770 39),(R (R Z7439 u16 16) u80 80),(R u39 Z1770 39),(R u39 Z1770 39)⟩,(R u63 (R u39 Z2807 39) 63),(R Z4306 u20 20)⟩,⟨⟨Z988,Z5501,Z988,Z988⟩,⟨(R u39 Z1989 39),(R (R Z7798 u40 40) u104 104),(R u39 Z1989 39),(R u39 Z1989 39)⟩,Z3202,Z4490⟩⟩,⟨⟨⟨(R u76 Z185 76),(R Z4794 u20 20),(R u76 Z185 76),(R u76 Z185 76)⟩,⟨Z1323,Z5696,Z1323,Z1323⟩,Z2273,Z3682⟩,⟨⟨Z380,Z5211,Z380,Z380⟩,⟨(R u93 Z1528 93),(R (R Z6993 u40 40) u104 104),(R u93 Z1528 93),(R u93 Z1528 93)⟩,(R u113 Z2557 113),Z4013⟩,⟨⟨Z724,(R Z5380 u20 20),Z724,Z724⟩,⟨Z1822,(R (R (R (R Z7462 u16 16) u40 40) u80 80) u104 104),Z1822,Z1822⟩,(R u60 Z2947 60),Z4350⟩,⟨⟨Z1042,Z5532,Z1042,Z1042⟩,(R u109 Z2122 109),Z3325,Z4520⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z4531,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u93 Z1077 93),Z5540,(R u93 Z1077 93),(R u93 Z1077 93)⟩,Z2150,Z3337⟩,⟨⟨(R u1 Z195 1),Z4802,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1332,Z5712,Z1332,Z1332⟩,(R u76 Z2283 76),Z3708⟩,⟨⟨(R (R (R Z405 u80 80) u88 88) u104 104),Z5217,(R (R (R Z405 u80 80) u88 88) u104 104),(R (R (R Z405 u80 80) u88 88) u104 104)⟩,⟨(R u29 Z1554 29),(R (R Z7068 u16 16) u80 80),(R u29 Z1554 29),(R u29 Z1554 29)⟩,(R u113 Z2603 113),Z4025⟩,⟨⟨(R (R Z771 u77 77) u80 80),(R Z5403 u20 20),(R (R Z771 u77 77) u80 80),(R (R Z771 u77 77) u80 80)⟩,⟨Z1833,(R (R Z7468 u16 16) u80 80),Z1833,Z1833⟩,Z2965,(R Z4370 u90 90)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4572,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1141,(R Z5588 u90 90),Z1141,Z1141⟩,Z2184,Z3460⟩,⟨⟨(R u14 Z265 14),(R Z4828 u90 90),(R u14 Z265 14),(R u14 Z265 14)⟩,⟨Z1396,Z5774,Z1396,Z1396⟩,(R u109 Z2361 109),Z3760⟩,⟨⟨(R (R Z510 u78 78) u90 90),(R Z5245 u90 90),(R (R Z510 u78 78) u90 90),(R (R Z510 u78 78) u90 90)⟩,⟨Z1606,(R (R Z7195 u16 16) u80 80),Z1606,Z1606⟩,(R u120 Z2673 120),Z4212⟩,⟨⟨(R Z906 u20 20),(R Z5438 u90 90),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1868,(R (R Z7709 u40 40) u104 104),Z1868,Z1868⟩,Z3045,Z4414⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4667,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1187,(R Z5619 u90 90),Z1187,Z1187⟩,(R Z2215 u47 47),Z3563⟩,⟨⟨Z300,Z4854,Z300,Z300⟩,⟨(R u76 Z1447 76),Z6841,(R u76 Z1447 76),(R u76 Z1447 76)⟩,(R u113 Z2507 113),Z3866⟩,⟨⟨(R u76 Z547 76),Z5275,(R u76 Z547 76),(R u76 Z547 76)⟩,⟨Z1737,(R (R Z7409 u16 16) u80 80),Z1737,Z1737⟩,(R u120 Z2773 120),(R (R Z4261 u20 20) u90 90)⟩,⟨⟨Z969,Z5468,Z969,Z969⟩,⟨Z1957,(R (R Z7769 u40 40) u104 104),Z1957,Z1957⟩,(R (R u60 Z3073 60) u64 64),(R Z4448 u90 90)⟩⟩,⟨⟨⟨Z141,Z4774,Z141,Z141⟩,⟨Z1254,Z5665,Z1254,Z1254⟩,Z2247,Z3619⟩,⟨⟨Z347,(R Z5194 u20 20),Z347,Z347⟩,⟨Z1500,(R (R Z6936 u16 16) u80 80),Z1500,Z1500⟩,(R u49 Z2528 49),Z3982⟩,⟨⟨(R (R u76 Z612 76) u80 80),(R (R Z5342 u20 20) u90 90),(R (R u76 Z612 76) u80 80),(R (R u76 Z612 76) u80 80)⟩,⟨Z1799,(R (R (R (R Z7445 u16 16) u40 40) u80 80) u104 104),Z1799,Z1799⟩,(R u128 (R u120 Z2868 120) 128),Z4322⟩,⟨⟨Z1024,(R Z5514 u90 90),Z1024,Z1024⟩,⟨(R (R (R u39 Z2001 39) u40 40) u47 47),(R (R Z7808 u40 40) u104 104),(R (R (R u39 Z2001 39) u40 40) u47 47),(R (R (R u39 Z2001 39) u40 40) u47 47)⟩,(R (R u63 (R (R Z3235 u47 47) u61 61) 63) u64 64),Z4496⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4536,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u24 Z1098 24),Z5549,(R u24 Z1098 24),(R u24 Z1098 24)⟩,(R Z2157 u46 46),Z3372⟩,⟨⟨(R u65 Z227 65),Z4808,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1368,Z5720,Z1368,Z1368⟩,(R (R (R (R u45 (R Z2312 u13 13) 45) u46 46) u47 47) u61 61),Z3718⟩,⟨⟨(R u65 Z440 65),Z5225,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u29 Z1564 29),(R (R (R (R Z7074 u16 16) u40 40) u80 80) u104 104),(R u29 Z1564 29),(R u29 Z1564 29)⟩,(R u113 Z2613 113),Z4041⟩,⟨⟨(R Z776 u77 77),Z5420,(R Z776 u77 77),(R Z776 u77 77)⟩,⟨Z1846,(R (R Z7481 u16 16) u80 80),Z1846,Z1846⟩,(R (R Z2994 u90 90) u124 124),Z4377⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4595,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1145 u88 88),(R Z5593 u90 90),(R Z1145 u88 88),(R Z1145 u88 88)⟩,Z2188,Z3465⟩,⟨⟨Z277,(R Z4833 u90 90),Z277,Z277⟩,⟨Z1409,Z5809,Z1409,Z1409⟩,(R u109 Z2421 109),Z3769⟩,⟨⟨Z531,Z5253,Z531,Z531⟩,⟨(R (R Z1653 u80 80) u88 88),(R (R Z7298 u16 16) u80 80),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,(R u113 Z2719 113),Z4226⟩,⟨⟨(R Z930 u90 90),Z5447,(R Z930 u90 90),(R Z930 u90 90)⟩,⟨(R u45 (R u39 Z1873 39) 45),Z7716,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,(R Z3049 u124 124),(R Z4424 u90 90)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4686,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R Z1195 u88 88),(R Z5633 u90 90),(R Z1195 u88 88),(R Z1195 u88 88)⟩,Z2232,Z3572⟩,⟨⟨(R u39 Z310 39),Z4863,(R u39 Z310 39),(R u39 Z310 39)⟩,⟨(R u29 Z1469 29),Z6850,(R u29 Z1469 29),(R u29 Z1469 29)⟩,(R u113 Z2511 113),Z3875⟩,⟨⟨Z555,Z5293,Z555,Z555⟩,⟨Z1756,(R (R Z7419 u16 16) u80 80),Z1756,Z1756⟩,Z2778,(R Z4266 u20 20)⟩,⟨⟨Z979,Z5476,Z979,Z979⟩,⟨Z1969,(R (R Z7774 u40 40) u104 104),Z1969,Z1969⟩,Z3158,(R Z4462 u90 90)⟩⟩,⟨⟨⟨Z173,Z4782,Z173,Z173⟩,⟨(R u93 Z1299 93),Z5674,(R u93 Z1299 93),(R u93 Z1299 93)⟩,(R u60 Z2254 60),Z3651⟩,⟨⟨(R Z351 u103 103),(R Z5201 u20 20),(R Z351 u103 103),(R Z351 u103 103)⟩,⟨(R u29 Z1504 29),(R (R Z6940 u16 16) u80 80),(R u29 Z1504 29),(R u29 Z1504 29)⟩,(R u113 Z2550 113),Z3992⟩,⟨⟨(R (R u76 Z616 76) u80 80),(R (R Z5350 u20 20) u90 90),(R (R u76 Z616 76) u80 80),(R (R u76 Z616 76) u80 80)⟩,⟨(R Z1813 u103 103),(R (R Z7451 u16 16) u80 80),(R Z1813 u103 103),(R Z1813 u103 103)⟩,(R u49 Z2907 49),Z4329⟩,⟨⟨Z1035,Z5521,Z1035,Z1035⟩,⟨(R u45 Z2084 45),Z7830,(R u45 Z2084 45),(R u45 Z2084 45)⟩,(R u128 Z3306 128),Z4508⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4555,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u24 Z1107 24),Z5557,(R u24 Z1107 24),(R u24 Z1107 24)⟩,(R Z2162 u46 46),Z3427⟩,⟨⟨Z247,Z4816,Z247,Z247⟩,⟨Z1382,Z5736,Z1382,Z1382⟩,(R u109 Z2318 109),Z3733⟩,⟨⟨Z459,Z5233,Z459,Z459⟩,⟨(R u63 (R u29 Z1568 29) 63),(R (R Z7079 u16 16) u80 80),(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,(R u113 Z2617 113),(R Z4190 u20 20)⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z5426,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1854,(R (R Z7605 u40 40) u104 104),Z1854,Z1854⟩,(R (R Z2998 u90 90) u124 124),Z4395⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4604,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u24 Z1149 24),(R Z5601 u90 90),(R u24 Z1149 24),(R u24 Z1149 24)⟩,Z2199,Z3495⟩,⟨⟨Z289,Z4842,Z289,Z289⟩,⟨Z1413,(R (R Z6716 u16 16) u80 80),Z1413,Z1413⟩,(R (R (R (R Z2458 u16 16) u46 46) u47 47) u64 64),Z3813⟩,⟨⟨(R Z537 u12 12),Z5261,(R Z537 u12 12),(R Z537 u12 12)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z7304 u16 16) u80 80),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R Z2757 u56 56),Z4235⟩,⟨⟨(R Z934 u90 90),Z5454,(R Z934 u90 90),(R Z934 u90 90)⟩,⟨(R Z1920 u103 103),(R (R Z7733 u40 40) u104 104),(R Z1920 u103 103),(R Z1920 u103 103)⟩,(R u60 Z3056 60),(R Z4432 u90 90)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4703,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1199 u88 88),(R Z5645 u90 90),(R Z1199 u88 88),(R Z1199 u88 88)⟩,Z2237,Z3589⟩,⟨⟨(R u39 Z320 39),Z4874,(R u39 Z320 39),(R u39 Z320 39)⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R Z6860 u40 40) u104 104),(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R u29 (R Z1483 u13 13) 29) u61 61)⟩,(R u113 Z2515 113),Z3880⟩,⟨⟨(R u76 Z595 76),Z5305,(R u76 Z595 76),(R u76 Z595 76)⟩,⟨Z1762,(R (R (R (R Z7436 u16 16) u40 40) u80 80) u104 104),Z1762,Z1762⟩,Z2787,(R Z4286 u20 20)⟩,⟨⟨Z984,Z5492,Z984,Z984⟩,⟨(R Z1974 u104 104),Z7792,(R Z1974 u104 104),(R Z1974 u104 104)⟩,(R (R Z3183 u46 46) u61 61),Z4473⟩⟩,⟨⟨⟨(R u76 Z181 76),(R Z4788 u20 20),(R u76 Z181 76),(R u76 Z181 76)⟩,⟨Z1317,Z5688,Z1317,Z1317⟩,Z2269,Z3675⟩,⟨⟨(R u24 Z356 24),Z5208,(R u24 Z356 24),(R u24 Z356 24)⟩,⟨(R u29 (R u14 Z1508 14) 29),Z6956,(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,(R u113 Z2554 113),Z4006⟩,⟨⟨(R (R (R u14 (R Z694 u13 13) 14) u16 16) u46 46),(R Z5367 u20 20),(R (R (R u14 (R Z694 u13 13) 14) u16 16) u46 46),(R (R (R u14 (R Z694 u13 13) 14) u16 16) u46 46)⟩,⟨Z1818,(R (R Z7458 u16 16) u80 80),Z1818,Z1818⟩,(R u113 Z2934 113),Z4341⟩,⟨⟨Z1039,Z5526,Z1039,Z1039⟩,(R u109 Z2115 109),Z3319,Z4516⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4564,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1120,Z5572,Z1120,Z1120⟩,Z2178,Z3454⟩,⟨⟨(R u14 Z261 14),Z4821,(R u14 Z261 14),(R u14 Z261 14)⟩,⟨Z1388,Z5756,Z1388,Z1388⟩,(R u109 Z2356 109),Z3741⟩,⟨⟨(R u14 Z478 14),(R Z5238 u90 90),(R u14 Z478 14),(R u14 Z478 14)⟩,⟨(R u93 Z1582 93),(R (R Z7150 u40 40) u104 104),(R u93 Z1582 93),(R u93 Z1582 93)⟩,(R (R Z2651 u20 20) u56 56),(R Z4204 u90 90)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z5433 u90 90),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1864,(R (R Z7697 u40 40) u104 104),Z1864,Z1864⟩,(R u63 (R u60 Z3006 60) 63),Z4401⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4651,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u24 Z1158 24),(R Z5610 u90 90),(R u24 Z1158 24),(R u24 Z1158 24)⟩,Z2209,Z3505⟩,⟨⟨Z296,Z4849,Z296,Z296⟩,⟨(R u60 Z1426 60),(R (R Z6790 u16 16) u80 80),(R u60 Z1426 60),(R u60 Z1426 60)⟩,(R u128 Z2473 128),Z3858⟩,⟨⟨(R u76 Z543 76),Z5268,(R u76 Z543 76),(R u76 Z543 76)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R (R (R Z7403 u16 16) u40 40) u80 80) u104 104),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,Z2769,Z4248⟩,⟨⟨(R Z959 u20 20),Z5459,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R (R Z1945 u40 40) u46 46),(R (R Z7742 u40 40) u104 104),(R (R Z1945 u40 40) u46 46),(R (R Z1945 u40 40) u46 46)⟩,(R u60 Z3066 60),(R Z4442 u90 90)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4770,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u24 Z1209 24),Z5657,(R u24 Z1209 24),(R u24 Z1209 24)⟩,Z2241,Z3614⟩,⟨⟨Z332,Z4889,Z332,Z332⟩,⟨(R u93 Z1489 93),Z6907,(R u93 Z1489 93),(R u93 Z1489 93)⟩,(R u113 Z2519 113),Z3884⟩,⟨⟨(R u76 Z605 76),(R Z5322 u20 20),(R u76 Z605 76),(R u76 Z605 76)⟩,⟨Z1774,(R (R Z7440 u16 16) u80 80),Z1774,Z1774⟩,(R u120 Z2817 120),(R Z4308 u20 20)⟩,⟨⟨Z1017,(R Z5509 u90 90),Z1017,Z1017⟩,⟨(R u39 Z1993 39),(R (R Z7800 u40 40) u104 104),(R u39 Z1993 39),(R u39 Z1993 39)⟩,(R Z3209 u125 125),Z4491⟩⟩,⟨⟨⟨Z186,(R Z4797 u20 20),Z186,Z186⟩,⟨Z1327,Z5700,Z1327,Z1327⟩,(R u76 Z2275 76),Z3684⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z5212,(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨(R u93 Z1530 93),Z7006,(R u93 Z1530 93),(R u93 Z1530 93)⟩,(R u113 Z2558 113),Z4014⟩,⟨⟨(R (R (R Z746 u13 13) u16 16) u47 47),(R Z5385 u20 20),(R (R (R Z746 u13 13) u16 16) u47 47),(R (R (R Z746 u13 13) u16 16) u47 47)⟩,⟨Z1826,(R (R (R (R Z7463 u16 16) u40 40) u80 80) u104 104),Z1826,Z1826⟩,(R u60 Z2957 60),Z4352⟩,⟨⟨(R u29 Z1044 29),Z5533,(R u29 Z1044 29),(R u29 Z1044 29)⟩,(R u109 Z2128 109),Z3327,Z4526⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25527 ok25527)
