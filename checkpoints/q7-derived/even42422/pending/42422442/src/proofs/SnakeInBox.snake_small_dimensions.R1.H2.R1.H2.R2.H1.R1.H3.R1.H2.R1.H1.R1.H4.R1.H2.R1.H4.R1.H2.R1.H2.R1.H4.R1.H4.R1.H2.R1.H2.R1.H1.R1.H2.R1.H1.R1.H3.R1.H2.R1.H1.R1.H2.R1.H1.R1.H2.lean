import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def s38106 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3227973) (lf 101165136543766) (lf 57349)) (node (lf 52228882882575) (lf 639011) (lf 52228882882575) (lf 52228882882575)) (node (lf 516143) (lf 8264952087519248678956) (lf 516143) (lf 516143)) (node (lf 1892547) (lf 16845553686) (lf 1892547) (lf 1892547))) (node (node (lf 7305658333200028598407) (lf 3506559) (lf 135253084520516) (lf 7305658333200028598407)) (node (lf 828755251310133384) (lf 7527055287578597376016) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 5302214667) (lf 1008905279020384308) (lf 5302214667) (lf 5302214667)) (node (lf 1941613) (lf 1130531060959739942) (lf 1941613) (lf 1941613))) (node (node (lf 43433863667727) (lf 864777994370547742) (lf 9076843020541638803512) (lf 43433863667727)) (node (lf 35737416622097) (lf 7822284261949826400280) (lf 35737416622097) (lf 35737416622097)) (node (lf 16309199059) (lf 138551351017536) (lf 16309199059) (lf 16309199059)) (node (lf 7986913385) (lf 1130537660177088582) (lf 7986913385) (lf 7986913385))) (node (node (lf 117110136283283) (lf 11678277678) (lf 117110136283283) (lf 117110136283283)) (node (lf 3825655861) (lf 10603839518) (lf 3825655861) (lf 3825655861)) (node (lf 1827019) (lf 85221546786828) (lf 1827019) (lf 1827019)) (node (lf 3490065) (lf 101164465455116) (lf 3490065) (lf 3490065)))) (node (node (node (lf 1335435) (lf 3178833) (lf 9002902903167637831702) (lf 1335435)) (node (lf 417827) (lf 15033720928) (lf 417827) (lf 417827)) (node (lf 140750441922748) (lf 918828887218683948) (lf 140750441922748) (lf 140750441922748)) (node (lf 7852564549) (lf 1130537656955863062) (lf 7852564549) (lf 7852564549))) (node (node (lf 9731907717) (lf 89619861782544) (lf 135255500439656) (lf 9731907717)) (node (lf 1417261) (lf 7527136352371890192400) (lf 1417261) (lf 1417261)) (node (lf 114912724082885) (lf 9298113875234985246772) (lf 114912724082885) (lf 114912724082885)) (node (lf 9298226494919463764140) (lf 114359611818032) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 1187857) (lf 94569275613228) (lf 1153056760912593012) (lf 1187857)) (node (lf 31339638579221) (lf 9298167903037351002136) (lf 31339638579221) (lf 31339638579221)) (node (lf 121510330671253) (lf 117661971955796) (lf 121510330671253) (lf 121510330671253)) (node (lf 1711436585126035516) (lf 1071984265065775208) (lf 1711436585126035516) (lf 1711436585126035516))) (node (node (lf 47830836371475) (lf 105564055535670) (lf 47830836371475) (lf 47830836371475)) (node (lf 516157) (lf 95668786348078) (lf 516157) (lf 516157)) (node (lf 8389369933) (lf 1130537656284774412) (lf 8389369933) (lf 8389369933)) (node (lf 3408159) (lf 1153035863212032012) (lf 3408159) (lf 3408159)))) (node (node (node (lf 9463472261) (lf 3539297) (lf 11140464678) (lf 9463472261)) (node (lf 125906229469349) (lf 83572547584016) (lf 125906229469349) (lf 125906229469349)) (node (lf 11953940565910645915652) (lf 138550008840236) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7047274567) (lf 15570526312) (lf 7047274567) (lf 7047274567))) (node (node (lf 11476787339) (lf 13087408144) (lf 8560181053094384680996) (lf 11476787339)) (node (lf 846771849111306380) (lf 6420178589958019465240) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 44535523139655) (lf 116553870327862) (lf 44535523139655) (lf 44535523139655)) (node (lf 16443662515) (lf 1130517868027969592) (lf 16443662515) (lf 16443662515))) (node (node (lf 79724190736521) (lf 117659019796566) (lf 79724190736521) (lf 79724190736521)) (node (lf 134702322573461) (lf 7822194193255813709854) (lf 134702322573461) (lf 134702322573461)) (node (lf 65426780905495) (lf 738675560167014408) (lf 65426780905495) (lf 65426780905495)) (node (lf 17249042624) (lf 140754334679156) (lf 17249042624) (lf 17249042624))) (node (node (lf 963857191877664902) (lf 105558351306816) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 1466523) (lf 123156577386550) (lf 1466523) (lf 1466523)) (node (lf 6376054815) (lf 1044920335231418382) (lf 6376054815) (lf 6376054815)) (node (lf 3162411) (lf 135249460641806) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1543626759) (lf 3252619) (lf 16509747248) (lf 1543626759)) (node (lf 127004935774343) (lf 864783497096069136) (lf 127004935774343) (lf 127004935774343)) (node (lf 13356277897) (lf 112161863598126) (lf 13356277897) (lf 13356277897)) (node (lf 15503777959) (lf 1044925283906158628) (lf 15503777959) (lf 15503777959))) (node (node (lf 95117487743109) (lf 954870333587488792) (lf 1107999865461932080) (lf 95117487743109)) (node (lf 91277957943850287122169894) (lf 94568200896536) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 44535523155985) (lf 8265060184905422045248) (lf 44535523155985) (lf 44535523155985)) (node (lf 1135041812513849524) (lf 1071964473856475204) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 12013723795) (lf 1008900885470511148) (lf 12013723795) (lf 12013723795)) (node (lf 31339772698647) (lf 963857187447685150) (lf 31339772698647) (lf 31339772698647)) (node (lf 6510272537) (lf 1130534357481406472) (lf 6510272537) (lf 6510272537)) (node (lf 3547567) (lf 130851011411976) (lf 3547567) (lf 3547567))) (node (node (lf 101715094446217) (lf 963882483530252364) (lf 101715094446217) (lf 101715094446217)) (node (lf 1024061) (lf 14362673238) (lf 1024061) (lf 1024061)) (node (lf 1153045214564942032) (lf 1130504671472320532) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3408183) (lf 127553281785876) (lf 3408183) (lf 3408183))))) (node (node (node (node (lf 155659) (lf 3211591) (lf 127553416003606) (lf 155659)) (node (lf 1288081174635470862) (lf 138546787237955) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 12819226783) (lf 954857684640120876) (lf 12819226783) (lf 12819226783)) (node (lf 1925283) (lf 1130504671606538262) (lf 1925283) (lf 1925283))) (node (node (lf 1188959098322862084) (lf 878285499884830736) (lf 130855172161606) (lf 1188959098322862084)) (node (lf 1044936279962452104) (lf 95667175669776) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 15772246155) (lf 7896071253637961613364) (lf 15772246155) (lf 15772246155)) (node (lf 13429720636300764741676) (lf 1130534359494672422) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 96216999387275) (lf 86866653634590) (lf 9002902928456405270596) (lf 96216999387275)) (node (lf 1369121227842879504) (lf 8265060162915189489688) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 8929188018558074372242) (lf 8265096220299510841420) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 7986815033) (lf 140754334302278) (lf 7986815033) (lf 7986815033))) (node (node (lf 117110136283269) (lf 98966985687092) (lf 117110136283269) (lf 117110136283269)) (node (lf 35737953542169) (lf 123155906297886) (lf 35737953542169) (lf 35737953542169)) (node (lf 2056403) (lf 882790748511567884) (lf 2056403) (lf 2056403)) (node (lf 3277077) (lf 127552744914956) (lf 3277077) (lf 3277077)))) (node (node (node (lf 7158066364012550996100) (lf 3211609) (lf 9076897045045469675542) (lf 7158066364012550996100)) (node (lf 1466531) (lf 1135030264486920288) (lf 1466531) (lf 1466531)) (node (lf 581699) (lf 9298077842039919706156) (lf 581699) (lf 581699)) (node (lf 16443580645) (lf 11141341222) (lf 16443580645) (lf 16443580645))) (node (node (lf 92919001391241) (lf 918813493921341456) (lf 135255768875116) (lf 92919001391241)) (node (lf 59926403964941) (lf 9298023783451228373008) (lf 59926403964941) (lf 59926403964941)) (node (lf 130306155323589) (lf 123157382692916) (lf 130306155323589) (lf 130306155323589)) (node (lf 7449927727) (lf 138004547862576) (lf 7449927727) (lf 7449927727))) (node (node (lf 26939175854089) (lf 98967322124340) (lf 26939175854089) (lf 26939175854089)) (node (lf 64324987412501) (lf 92369580376094) (lf 64324987412501) (lf 64324987412501)) (node (lf 1098999269653364884) (lf 123159664394326) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 141304224653533) (lf 1108013062084804712) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 84023517546404981246148614) (lf 116559171977270) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 417835) (lf 963865989043896366) (lf 417835) (lf 417835)) (node (lf 15101305037) (lf 698139315632504846) (lf 15101305037) (lf 15101305037)) (node (lf 3522847) (lf 8781325797102559870990) (lf 3522847) (lf 3522847)))) (node (node (node (lf 10000375941) (lf 3211625) (lf 130853024677926) (lf 10000375941)) (node (lf 8412490009117514285188) (lf 6420178585559972954128) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 14295801989) (lf 98967723868206) (lf 14295801989) (lf 14295801989)) (node (lf 7986798663) (lf 15973179502) (lf 7986798663) (lf 7986798663))) (node (node (lf 1155085) (lf 92369916723224) (lf 1107976775717486630) (lf 1155085)) (node (lf 8707709974640019669132) (lf 810740302104395800) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 61028197556295) (lf 963886874261880886) (lf 61028197556295) (lf 61028197556295)) (node (lf 2007157) (lf 1130534360702631992) (lf 2007157) (lf 2007157))) (node (node (lf 79724123619464) (lf 138549740724348) (lf 79724123619464) (lf 79724123619464)) (node (lf 134702591025317) (lf 9297933719155262193694) (lf 134702591025317) (lf 134702591025317)) (node (lf 135804653068487) (lf 137997836484616) (lf 135804653068487) (lf 135804653068487)) (node (lf 141304157438144) (lf 78074452492296) (lf 141304157438144) (lf 141304157438144))) (node (node (lf 1677910037) (lf 963875879145463872) (lf 1677910037) (lf 1677910037)) (node (lf 2056347) (lf 12886278208) (lf 2056347) (lf 2056347)) (node (lf 15101321431) (lf 1130534357884059662) (lf 15101321431) (lf 15101321431)) (node (lf 3359023) (lf 7674674275065304383502) (lf 3359023) (lf 3359023)))) (node (node (node (lf 4764917767) (lf 3375485) (lf 114361557975096) (lf 4764917767)) (node (lf 1035920284480454790) (lf 963862688898400272) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 15638077637) (lf 7896161322331974303790) (lf 15638077637) (lf 15638077637)) (node (lf 15638257833) (lf 1130537657895387172) (lf 15638257833) (lf 15638257833))) (node (node (lf 774698310208405636) (lf 13087473688) (lf 1108016358136594480) (lf 774698310208405636)) (node (lf 96218744414351) (lf 95667712540696) (lf 96218744414351) (lf 96218744414351)) (node (lf 1513254010252525584) (lf 1008911876090347584) (lf 1513254010252525584) (lf 1513254010252525584)) (node (lf 2023543) (lf 1107993270875504708) (lf 2023543) (lf 2023543))) (node (node (lf 1220629) (lf 1135001675037114412) (lf 1220629) (lf 1220629)) (node (lf 65424633258007) (lf 7527136360068471586846) (lf 65424633258007) (lf 65424633258007)) (node (lf 794649) (lf 1130538755527983112) (lf 794649) (lf 794649)) (node (lf 3227913) (lf 7674674271766769500168) (lf 3227913) (lf 3227913))) (node (node (lf 101165338640520) (lf 13690830915) (lf 101165338640520) (lf 101165338640520)) (node (lf 12685058221) (lf 6641611587432091074604) (lf 12685058221) (lf 12685058221)) (node (lf 876645) (lf 1130512368053829652) (lf 876645) (lf 876645)) (node (lf 3473723) (lf 17181081620) (lf 3473723) (lf 3473723))))) (node (node (node (node (lf 1204357) (lf 3293515) (lf 17181098006) (lf 1204357)) (node (lf 855771350710796430) (lf 14227767363) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 11806208975238779568176) (lf 1135001672419295276) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1876069) (lf 1130512368188047382) (lf 1876069) (lf 1876069))) (node (node (lf 84122371432583) (lf 92368640958480) (lf 129756331606096) (lf 84122371432583)) (node (lf 90068884478223274941366282) (lf 7527082309176361648144) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 59928551710733) (lf 7822338320538517733428) (lf 59928551710733) (lf 59928551710733)) (node (lf 139104127590605) (lf 1130538757541249062) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 96217938911371) (lf 963859941058854942) (lf 9003056051943247773766) (lf 96217938911371)) (node (lf 3691405331) (lf 1008889885857792024) (lf 3691405331) (lf 3691405331)) (node (lf 64327135158293) (lf 138552156323916) (lf 64327135158293) (lf 64327135158293)) (node (lf 958521) (lf 1071971070926241872) (lf 958521) (lf 958521))) (node (node (lf 7822230218758660702340) (lf 963869287243235380) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 106115288703145) (lf 810742502201393196) (lf 106115288703145) (lf 106115288703145)) (node (lf 9224371956932425629850) (lf 936833944040112140) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3424537) (lf 135249326424076) (lf 3424537) (lf 3424537)))) (node (node (node (lf 2483101701) (lf 3473755) (lf 108862657576996) (lf 2483101701)) (node (lf 10773132750418740527108) (lf 5829855753602429288464) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 1630403) (lf 11543363628) (lf 1630403) (lf 1630403)) (node (lf 15906676933) (lf 12349300792) (lf 15906676933) (lf 15906676933))) (node (node (lf 6198790635083801870468) (lf 107212048023568) (lf 17181868148) (lf 6198790635083801870468)) (node (lf 59926672416781) (lf 954842291477528592) (lf 59926672416781) (lf 59926672416781)) (node (lf 130306960629957) (lf 954868679756480566) (lf 130306960629957) (lf 130306960629957)) (node (lf 131407344877742) (lf 138005084799024) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 44531361882121) (lf 105564391891008) (lf 44531361882121) (lf 44531361882121)) (node (lf 64324987297813) (lf 954855490583167006) (lf 64324987297813) (lf 64324987297813)) (node (lf 1761367) (lf 698134917183275016) (lf 1761367) (lf 1761367)) (node (lf 9445872513899808129212) (lf 1130534364192292972) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 118208171548823) (lf 123158389325878) (lf 118208171548823) (lf 118208171548823)) (node (lf 1548459) (lf 918833291304992820) (lf 1548459) (lf 1548459)) (node (lf 16980353229) (lf 738675560569667598) (lf 16980353229) (lf 16980353229)) (node (lf 3260709) (lf 101164599672846) (lf 3260709) (lf 3260709)))) (node (node (node (lf 13221666949) (lf 3195245) (lf 12348489776) (lf 13221666949)) (node (lf 30239724199943) (lf 711647911196475408) (lf 30239724199943) (lf 30239724199943)) (node (lf 12027664488512300269574) (lf 1008901980485500974) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 16577798375) (lf 16846340214) (lf 16577798375) (lf 16577798375))) (node (node (lf 5167521805) (lf 89620398653464) (lf 1153035864956862502) (lf 5167521805)) (node (lf 26941189316623) (lf 963862689435271192) (lf 26941189316623) (lf 26941189316623)) (node (lf 52232104501263) (lf 14362001462) (lf 52232104501263) (lf 52232104501263)) (node (lf 68727329169461) (lf 140754334187576) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 114358941221000) (lf 810742495423397932) (lf 114358941221000) (lf 114358941221000)) (node (lf 6936804533563976614036) (lf 8264925058224903012382) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 999917328870719638) (lf 891797947497889800) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 3219847) (lf 91268592222216) (lf 3219847) (lf 3219847))) (node (node (lf 31337759285257) (lf 12886237248) (lf 31337759285257) (lf 31337759285257)) (node (lf 4362575917) (lf 1008918477992099916) (lf 4362575917) (lf 4362575917)) (node (lf 6510338129) (lf 10403086356) (lf 6510338129) (lf 6510338129)) (node (lf 3211569) (lf 1153056754067488782) (lf 3211569) (lf 3211569)))) (node (node (node (lf 11208302727) (lf 3473789) (lf 134152767569976) (lf 11208302727)) (node (lf 128104447402149) (lf 7084324422609508073488) (lf 128104447402149) (lf 128104447402149)) (node (lf 127557309087940) (lf 117659421818926) (lf 127557309087940) (lf 127557309087940)) (node (lf 7449976939) (lf 137999849750566) (lf 7449976939) (lf 7449976939))) (node (node (lf 918828891447050372) (lf 774708756708950046) (lf 7305793459875714990136) (lf 918828891447050372)) (node (lf 855780147877691534) (lf 98966247473176) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 14027432081) (lf 8265096213702441074752) (lf 14027432081) (lf 14027432081)) (node (lf 7986798679) (lf 1130517868967493702) (lf 7986798679) (lf 7986798679))) (node (node (lf 3556974613) (lf 107214061092910) (lf 3556974613) (lf 3556974613)) (node (lf 93694038668630720082395158) (lf 105563719991326) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 778315) (lf 698139315498287116) (lf 778315) (lf 778315)) (node (lf 3457291) (lf 9076870015751124008968) (lf 3457291) (lf 3457291))) (node (node (lf 1269899) (lf 116559171977294) (lf 1269899) (lf 1269899)) (node (lf 4362592311) (lf 7895990184446622285868) (lf 4362592311) (lf 4362592311)) (node (lf 106994141370981130044981282) (lf 1130531059751780372) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3375425) (lf 9002839851673342902292) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 1204359) (lf 3539277) (lf 7674674279463350894614) (lf 1204359)) (node (lf 8191210140077751713934) (lf 14362001475) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1441187618913452080) (lf 7896071249239915102252) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 7047258149) (lf 1130533258909286422) (lf 7047258149) (lf 7047258149))) (node (node (lf 10268778631) (lf 878296495001272336) (lf 17181573200) (lf 10268778631)) (node (lf 11745452171) (lf 9297969740255699828752) (lf 11745452171) (lf 11745452171)) (node (lf 59928551661581) (lf 12080234548) (lf 59928551661581) (lf 59928551661581)) (node (lf 1135037413930598604) (lf 107762541953072) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 783705509597364358) (lf 10603749406) (lf 1153055658985029712) (lf 783705509597364358)) (node (lf 16308920467) (lf 116558433779736) (lf 16308920467) (lf 16308920467)) (node (lf 64327135043605) (lf 14362001486) (lf 64327135043605) (lf 64327135043605)) (node (lf 2056427) (lf 140751448268880) (lf 2056427) (lf 2056427))) (node (node (lf 30238650343447) (lf 12080021539) (lf 30238650343447) (lf 30238650343447)) (node (lf 105565532881064) (lf 1008900885806055468) (lf 105565532881064) (lf 105565532881064)) (node (lf 794717) (lf 1130533258238197772) (lf 794717) (lf 794717)) (node (lf 3473693) (lf 1044912086343614476) (lf 3473693) (lf 3473693)))) (node (node (node (lf 4630618117) (lf 3375457) (lf 130852890460196) (lf 4630618117)) (node (lf 99517413531813) (lf 7084234350616960499728) (lf 99517413531813) (lf 99517413531813)) (node (lf 55531042086981) (lf 117659287601196) (lf 55531042086981) (lf 55531042086981)) (node (lf 15369543845) (lf 13288824902) (lf 15369543845) (lf 15369543845))) (node (node (lf 9814001136676590682123) (lf 963849490866397200) (lf 7305739405685070168100) (lf 9814001136676590682123)) (node (lf 90673421238059478307651596) (lf 9298113855443775946768) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 8707800064226900869260) (lf 112155421147190) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 131407344877742) (lf 1130511270958104632) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 10035389073414974177288) (lf 11274928195) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 101716973740197) (lf 6641602572536254922782) (lf 101716973740197) (lf 101716973740197)) (node (lf 5839052823) (lf 1130484879457419272) (lf 5839052823) (lf 5839052823)) (node (lf 210014103650366) (lf 1108016360619688046) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 711652314142883974) (lf 138546787147830) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 1564843) (lf 1135006073419169844) (lf 1564843) (lf 1564843)) (node (lf 794719) (lf 882790748645785614) (lf 794719) (lf 794719)) (node (lf 3211559) (lf 127552879132686) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1006706695) (lf 3244399) (lf 15570108464) (lf 1006706695)) (node (lf 10847144907794593103878) (lf 774711504548495376) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 14430036103) (lf 8265006131814288850990) (lf 14430036103) (lf 14430036103)) (node (lf 16040911047) (lf 828752501791981604) (lf 16040911047) (lf 16040911047))) (node (node (lf 81000834017446539126980612) (lf 918841536568459288) (lf 1071957873766367280) (lf 81000834017446539126980612)) (node (lf 61026049810471) (lf 7527046284777389129752) (lf 61026049810471) (lf 61026049810471)) (node (lf 100949364644900102929432590) (lf 16912449590) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 139104664330421) (lf 1044942876092203076) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 10109185075051545919507) (lf 918841537910636588) (lf 10109185075051545919507) (lf 10109185075051545919507)) (node (lf 9002857884217955877012) (lf 98966650126366) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 9076798001593970114710) (lf 1130531058946473992) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3326211) (lf 108860778528776) (lf 3326211) (lf 3326211))) (node (node (lf 10330428896601853558792) (lf 1135012667535679552) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 499765) (lf 1376334) (lf 499765) (lf 499765)) (node (lf 141302345474257) (lf 1130494775867523092) (lf 141302345474257) (lf 141302345474257)) (node (lf 3391797) (lf 9932505108) (lf 3391797) (lf 3391797)))) (node (node (node (lf 13355835527) (lf 3383707) (lf 127556503011396) (lf 13355835527)) (node (lf 101716168319113) (lf 94567664025616) (lf 101716168319113) (lf 101716168319113)) (node (lf 127557309087880) (lf 138550143057966) (lf 127557309087880) (lf 127557309087880)) (node (lf 15906726059) (lf 891803996086911014) (lf 15906726059) (lf 15906726059))) (node (node (lf 43432789811215) (lf 810737553727979550) (lf 8707800052675719594040) (lf 43432789811215)) (node (lf 1071961176664227982) (lf 1008889885857595416) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1728595) (lf 117660629778496) (lf 1728595) (lf 1728595)) (node (lf 16577872086) (lf 1130533262130511942) (lf 16577872086) (lf 16577872086))) (node (node (lf 5704687637) (lf 95668451000366) (lf 5704687637) (lf 5704687637)) (node (lf 93696104730989123407757334) (lf 8265060166213724373022) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1810635) (lf 16845471756) (lf 1810635) (lf 1810635)) (node (lf 3244303) (lf 8707529812508821061644) (lf 3244303) (lf 3244303))) (node (node (lf 156136825651212) (lf 117653516173379) (lf 156136825651212) (lf 156136825651212)) (node (lf 4228309039) (lf 7527082324569524437036) (lf 4228309039) (lf 4228309039)) (node (lf 1876163) (lf 1098963531162615828) (lf 1876163) (lf 1876163)) (node (lf 3522881) (lf 1153055654958497812) (lf 3522881) (lf 3522881)))))) (node (node (node (node (node (lf 90117) (lf 3293509) (lf 107762206408726) (lf 90117)) (node (lf 1288063580368977934) (lf 1335374) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 516127) (lf 98967589650476) (lf 516127) (lf 516127)) (node (lf 1892515) (lf 738675561106538518) (lf 1892515) (lf 1892515))) (node (node (lf 1122313) (lf 3539327) (lf 17181474884) (lf 1122313)) (node (lf 1044936279962468516) (lf 783705505234534416) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 99740291179273090748661770) (lf 12080037940) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 68726792478765) (lf 1062940781927301158) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 81604190059559036492267526) (lf 918823944785068062) (lf 9003074058645175894072) (lf 81604190059559036492267526)) (node (lf 35737416605713) (lf 8265006119719660945432) (lf 35737416605713) (lf 35737416605713)) (node (lf 14295916691) (lf 954875276826361932) (lf 14295916691) (lf 14295916691)) (node (lf 974965) (lf 1107994370387132486) (lf 974965) (lf 974965))) (node (node (lf 99516071190661) (lf 13087653934) (lf 99516071190661) (lf 99516071190661)) (node (lf 35737953558553) (lf 1134993975838097438) (lf 35737953558553) (lf 35737953558553)) (node (lf 2056415) (lf 137998104920076) (lf 2056415) (lf 2056415)) (node (lf 3490067) (lf 107761535320076) (lf 3490067) (lf 3490067)))) (node (node (node (lf 1597579) (lf 3211601) (lf 8560226081394077073430) (lf 1597579)) (node (lf 1351843) (lf 15033172035) (lf 1351843) (lf 1351843)) (node (lf 140750441922744) (lf 7822338316140471222316) (lf 140750441922744) (lf 140750441922744)) (node (lf 7852564517) (lf 1130538756467507222) (lf 7852564517) (lf 7852564517))) (node (node (lf 92919001325701) (lf 79169333936144) (lf 17181769832) (lf 92919001325701)) (node (lf 26941055131685) (lf 864770298527350800) (lf 26941055131685) (lf 26941055131685)) (node (lf 130306155323595) (lf 8265105214304626065460) (lf 130306155323595) (lf 130306155323595)) (node (lf 1135037413527748780) (lf 127553751547952) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 9346855575561) (lf 107213927809068) (lf 9346855575561) (lf 9346855575561)) (node (lf 64325255864371) (lf 138548666662936) (lf 64325255864371) (lf 64325255864371)) (node (lf 134704470204565) (lf 9298122900026426048596) (lf 134704470204565) (lf 134704470204565)) (node (lf 14020088509751603462204) (lf 1130534363923857512) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 47832446984211) (lf 112161125400630) (lf 47832446984211) (lf 47832446984211)) (node (lf 499763) (lf 918829992770109486) (lf 499763) (lf 499763)) (node (lf 761933) (lf 1107970729880502284) (lf 761933) (lf 761933)) (node (lf 3440927) (lf 9003074034455920082956) (lf 3440927) (lf 3440927)))) (node (node (node (lf 10000343173) (lf 3162467) (lf 108862791794726) (lf 10000343173)) (node (lf 99517413499013) (lf 9297843639466133225488) (lf 99517413499013) (lf 99517413499013)) (node (lf 97926681115943859833552900) (lf 810743594062610478) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7047274535) (lf 16846225512) (lf 7047274535) (lf 7047274535))) (node (node (lf 13624270987) (lf 1134996725959720976) (lf 8707908128071660404772) (lf 13624270987)) (node (lf 1062952877763674276) (lf 7526983234382605828120) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 61028331806791) (lf 117653516173366) (lf 61028331806791) (lf 61028331806791)) (node (lf 16577880275) (lf 1130531062167699512) (lf 16577880275) (lf 16577880275))) (node (node (lf 114908697059469) (lf 123156577935456) (lf 114908697059469) (lf 114908697059469)) (node (lf 103916265447589) (lf 7895981169550786134046) (lf 103916265447589) (lf 103916265447589)) (node (lf 135804116164807) (lf 747682759421771784) (lf 135804116164807) (lf 135804116164807)) (node (lf 141304157438144) (lf 140753998405750) (lf 141304157438144) (lf 141304157438144))) (node (node (lf 963857191810515078) (lf 954868685058244672) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 2056371) (lf 1376310) (lf 2056371) (lf 2056371)) (node (lf 778319) (lf 1062934733740933134) (lf 778319) (lf 778319)) (node (lf 3375405) (lf 17181032462) (lf 3375405) (lf 3375405)))) (node (node (node (lf 2617368583) (lf 3449251) (lf 2097200) (lf 2617368583)) (node (lf 783718705347707014) (lf 918826692624613392) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 15638077639) (lf 963865983540903982) (lf 15638077639) (lf 15638077639)) (node (lf 9076870068535266164902) (lf 1062939682415673380) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 112709673787525) (lf 1008895936929988632) (lf 140751447654448) (lf 112709673787525)) (node (lf 91277957880799342247591950) (lf 9297933715856727310360) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 53331750412305) (lf 112163071557696) (lf 53331750412305) (lf 53331750412305)) (node (lf 1103514964915290292) (lf 1130534361507938372) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 14161207443) (lf 1008913530458210348) (lf 14161207443) (lf 14161207443)) (node (lf 65424767508519) (lf 1008893184392478750) (lf 65424767508519) (lf 65424767508519)) (node (lf 712729) (lf 1098963530357309448) (lf 712729) (lf 712729)) (node (lf 3383707) (lf 134149546344456) (lf 3383707) (lf 3383707))) (node (node (lf 84122707067016) (lf 1008918477656555596) (lf 84122707067016) (lf 84122707067016)) (node (lf 12953559221) (lf 15033761888) (lf 12953559221) (lf 12953559221)) (node (lf 140752589668560) (lf 882790749048438804) (lf 140752589668560) (lf 140752589668560)) (node (lf 3424567) (lf 129752305074196) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3227975) (lf 129752439291926) (lf 77978150488493595035746308)) (node (lf 10551960982613777367054) (lf 963886874261880899) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 105565935485086) (lf 963864884029079596) (lf 105565935485086) (lf 105565935485086)) (node (lf 1990851) (lf 882790749182656534) (lf 1990851) (lf 1990851))) (node (node (lf 1188963496369373188) (lf 711647910458277904) (lf 135253218738246) (lf 1188963496369373188)) (node (lf 1400875) (lf 9297942718657935556624) (lf 1400875) (lf 1400875)) (node (lf 1053954476615417994) (lf 8265006135112823734324) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 139104127639757) (lf 1098969578946330662) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 87420906365063) (lf 107212987547678) (lf 9076734940747651481668) (lf 87420906365063)) (node (lf 1369129474381430800) (lf 112160387203096) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 1744981) (lf 116561923440716) (lf 1744981) (lf 1744981)) (node (lf 974905) (lf 1044949473161969744) (lf 974905) (lf 974905))) (node (node (lf 810731505810817156) (lf 864790095440904244) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 4362543157) (lf 9298167906335885885470) (lf 4362543157) (lf 4362543157)) (node (lf 1728667) (lf 1130511268005314572) (lf 1728667) (lf 1728667)) (node (lf 3162391) (lf 129751768203276) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1089541) (lf 3277145) (lf 91270471270436) (lf 1089541)) (node (lf 1351717) (lf 16912769148) (lf 1351717) (lf 1351717)) (node (lf 614467) (lf 954857684640317484) (lf 614467) (lf 614467)) (node (lf 15638241477) (lf 16845684774) (lf 15638241477) (lf 15638241477))) (node (node (lf 10268844169) (lf 918841536031588368) (lf 135255903092846) (lf 10268844169)) (node (lf 33538393350181) (lf 918813494055895056) (lf 33538393350181) (lf 33538393350181)) (node (lf 114912724033677) (lf 9298167918430513791028) (lf 114912724033677) (lf 114912724033677)) (node (lf 7449731119) (lf 130852286480432) (lf 7449731119) (lf 7449731119))) (node (node (lf 44531361898505) (lf 11274731555) (lf 44531361898505) (lf 44531361898505)) (node (lf 31339638464533) (lf 864783498035593246) (lf 31339638464533) (lf 31339638464533)) (node (lf 1098995421161226388) (lf 9298167937122211463254) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 141304224653501) (lf 1130538761970434152) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 87421443301523) (lf 117658683621430) (lf 87421443301523) (lf 87421443301523)) (node (lf 1414164371881738282) (lf 1008901985317683246) (lf 1414164371881738282) (lf 1414164371881738282)) (node (lf 16980386013) (lf 698140415144149006) (lf 16980386013) (lf 16980386013)) (node (lf 3178789) (lf 90169483231246) (lf 3178789) (lf 3178789)))) (node (node (node (lf 11074117765) (lf 3228009) (lf 134151559610406) (lf 11074117765)) (node (lf 8412526037914533249156) (lf 6641539514444890226704) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 117111747289221) (lf 864786790262161454) (lf 117111747289221) (lf 117111747289221)) (node (lf 7986798631) (lf 16375832692) (lf 7986798631) (lf 7986798631))) (node (node (lf 3020005387) (lf 774708756306296856) (lf 8560181054193896308774) (lf 3020005387)) (node (lf 1062952877763625100) (lf 92369177722904) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 43435743043599) (lf 1008922871206674486) (lf 43435743043599) (lf 43435743043599)) (node (lf 8389566549) (lf 1130537659237564472) (lf 8389566549) (lf 8389566549))) (node (node (lf 936828446616682632) (lf 783720904101576748) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 134702591025301) (lf 7084333437505344225310) (lf 134702591025301) (lf 134702591025301)) (node (lf 122609976533143) (lf 828747552714588168) (lf 122609976533143) (lf 122609976533143)) (node (lf 3162371) (lf 81372987424776) (lf 3162371) (lf 3162371))) (node (node (lf 31337759301641) (lf 1008911880586788928) (lf 31337759301641) (lf 31337759301641)) (node (lf 9224227824150015983770) (lf 1135012670488936512) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 15101321375) (lf 1098963530759962638) (lf 15101321375) (lf 15101321375)) (node (lf 3408175) (lf 9076626824669780443150) (lf 3408175) (lf 3408175)))) (node (node (node (lf 4765048839) (lf 3391869) (lf 127555697705016) (lf 4765048839)) (node (lf 1035923583015338118) (lf 11275468816) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14027366537) (lf 8265096203806836424750) (lf 14027366537) (lf 14027366537)) (node (lf 15638241449) (lf 1107975678689460260) (lf 15638241449) (lf 15638241449))) (node (node (lf 918813498284261508) (lf 1134996726496591896) (lf 140753461166128) (lf 918813498284261508)) (node (lf 105015105872015) (lf 9297942723055982067736) (lf 105015105872015) (lf 105015105872015)) (node (lf 1513262256791076880) (lf 12885540928) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 974935) (lf 1130538759554515012) (lf 974935) (lf 974935))) (node (node (lf 1677893651) (lf 810743601377476654) (lf 1677893651) (lf 1677893651)) (node (lf 34638307581975) (lf 864777995108745246) (lf 34638307581975) (lf 34638307581975)) (node (lf 1549291054145634328) (lf 140747891343368) (lf 1549291054145634328) (lf 1549291054145634328)) (node (lf 3260681) (lf 1153022668803866632) (lf 3260681) (lf 3260681))) (node (node (lf 101165338624136) (lf 13691805772) (lf 101165338624136) (lf 101165338624136)) (node (lf 16980091061) (lf 783720896786710572) (lf 16980091061) (lf 16980091061)) (node (lf 827427) (lf 936833944576983060) (lf 827427) (lf 827427)) (node (lf 3506491) (lf 828743699055116308) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 1335429) (lf 3375437) (lf 747680004737122326) (lf 1335429)) (node (lf 999886538786652302) (lf 14228676692) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 1441187619047702584) (lf 7527136367765052981292) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 7315726437) (lf 936833944711200790) (lf 7315726437) (lf 7315726437))) (node (node (lf 92918464454791) (lf 107213659176976) (lf 130855843250256) (lf 92918464454791)) (node (lf 11745468587) (lf 810727102998806544) (lf 11745468587) (lf 11745468587)) (node (lf 59928820162629) (lf 7896125296833490157620) (lf 59928820162629) (lf 59928820162629)) (node (lf 139104127590573) (lf 140748629696550) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 96217938911367) (lf 963857187447791646) (lf 9076897071433748742214) (lf 96217938911367)) (node (lf 7717969971) (lf 10201186328) (lf 7717969971) (lf 7717969971)) (node (lf 7852433477) (lf 963886874261880910) (lf 7852433477) (lf 7852433477)) (node (lf 860217) (lf 1130537660848177232) (lf 860217) (lf 860217))) (node (node (lf 954862087049461892) (lf 963877534721294388) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 106115288703129) (lf 918828893258481708) (lf 106115288703129) (lf 106115288703129)) (node (lf 1810525) (lf 1044920335097200652) (lf 1810525) (lf 1810525)) (node (lf 3375389) (lf 17181016076) (lf 3375389) (lf 3375389)))) (node (node (node (lf 4630585349) (lf 3490139) (lf 114360215797796) (lf 4630585349)) (node (lf 10773348923200854310916) (lf 756688309945827344) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1663171) (lf 7896161321232462676012) (lf 1663171) (lf 1663171)) (node (lf 15906676901) (lf 16845832248) (lf 15906676901) (lf 15906676901))) (node (node (lf 1138699) (lf 954852740864573456) (lf 17181884534) (lf 1138699)) (node (lf 59926403915789) (lf 9664315408) (lf 59926403915789) (lf 59926403915789)) (node (lf 130305886822541) (lf 963875879145439286) (lf 130305886822541) (lf 130305886822541)) (node (lf 131407344877742) (lf 135250333057072) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 44533509398541) (lf 112161461657676) (lf 44533509398541) (lf 44533509398541)) (node (lf 93089501971846011145191444) (lf 1008898686111711262) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 5839151175) (lf 1130480481410842632) (lf 5839151175) (lf 5839151175)) (node (lf 9335178535360133824700) (lf 1130537662727225452) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 118207768879239) (lf 1335350) (lf 118207768879239) (lf 118207768879239)) (node (lf 1548443) (lf 954862088324022324) (lf 1548443) (lf 1548443)) (node (lf 1826911) (lf 747682759824424974) (lf 1826911) (lf 1826911)) (node (lf 3309861) (lf 107761669537806) (lf 3309861) (lf 3309861)))) (node (node (node (lf 13221798021) (lf 3244397) (lf 13153894448) (lf 13221798021)) (node (lf 56628540203047) (lf 7822131135164449013776) (lf 56628540203047) (lf 56628540203047)) (node (lf 12027736546106338197510) (lf 11677384750) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 15638257863) (lf 747687708499165220) (lf 15638257863) (lf 15638257863))) (node (node (lf 42334217707533) (lf 83567380447256) (lf 9003074048749571244070) (lf 42334217707533)) (node (lf 61026184060967) (lf 1008898685709058072) (lf 61026184060967) (lf 61026184060967)) (node (lf 61028197523471) (lf 1135024762163740726) (lf 61028197523471) (lf 61028197523471)) (node (lf 139104664576213) (lf 891820488761327684) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 1204243) (lf 94568939175980) (lf 1204243) (lf 1204243)) (node (lf 9002857885867424759972) (lf 95668115193886) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1108007568553951382) (lf 1130512367248523272) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3227907) (lf 9127198728) (lf 3227907) (lf 3227907))) (node (node (lf 1677893641) (lf 12885450816) (lf 1677893641) (lf 1677893641)) (node (lf 532541) (lf 13691584588) (lf 532541) (lf 532541)) (node (lf 6510321745) (lf 16845537300) (lf 6510321745) (lf 6510321745)) (node (lf 3244337) (lf 82473304375316) (lf 3244337) (lf 3244337)))) (node (node (node (lf 13355786375) (lf 3506557) (lf 135252279214136) (lf 13355786375)) (node (lf 101716168335497) (lf 7527046280379342618640) (lf 101716168335497) (lf 101716168335497)) (node (lf 114362498449544) (lf 9298122879135705120814) (lf 114362498449544) (lf 114362498449544)) (node (lf 7449960523) (lf 1130504672680280102) (lf 7449960523) (lf 7449960523))) (node (node (lf 918828891648401540) (lf 878296495940796446) (lf 8560181064089500958776) (lf 918828891648401540)) (node (lf 1071961176664260774) (lf 864774695634255896) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 123709085556881) (lf 116561118134336) (lf 123709085556881) (lf 123709085556881)) (node (lf 7986667575) (lf 1044943975603830854) (lf 7986667575) (lf 7986667575))) (node (node (lf 5704458261) (lf 864786790262095907) (lf 5704458261) (lf 5704458261)) (node (lf 93696104730989123407855654) (lf 9298023791147809767454) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1558297154291384394) (lf 1130484879725854732) (lf 1558297154291384394) (lf 1558297154291384394)) (node (lf 3195149) (lf 1153056753664835592) (lf 3195149) (lf 3195149))) (node (node (lf 156134677839884) (lf 116553870327875) (lf 156134677839884) (lf 156134677839884)) (node (lf 4362592303) (lf 8264925065921484406828) (lf 4362592303) (lf 4362592303)) (node (lf 1892581) (lf 1130533258775068692) (lf 1892581) (lf 1892581)) (node (lf 3408193) (lf 1153035863748902932) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 1335431) (lf 3359055) (lf 7674728322658879438870) (lf 1335431)) (node (lf 303139) (lf 14362894422) (lf 303139) (lf 303139)) (node (lf 141300197744825) (lf 8265006130714777223212) (lf 141300197744825) (lf 141300197744825)) (node (lf 7852630117) (lf 1071941933532561430) (lf 7852630117) (lf 7852630117))) (node (node (lf 11342520455) (lf 783715955024183312) (lf 129757942218856) (lf 11342520455)) (node (lf 15772016811) (lf 918813493921497104) (lf 15772016811) (lf 15772016811)) (node (lf 100344827939109294114947140) (lf 7896161325630509187124) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1135037413930598572) (lf 138001863180336) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 783713206245908618) (lf 13087522846) (lf 9076897090125446414440) (lf 783713206245908618)) (node (lf 1089970077883973778) (lf 9298113859841822457880) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 102762974726246480931749908) (lf 15033172046) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 2072701) (lf 140754334384208) (lf 2072701) (lf 2072701))) (node (node (lf 47830836387863) (lf 12080930868) (lf 47830836387863) (lf 47830836387863)) (node (lf 105565532881048) (lf 11544100908) (lf 105565532881048) (lf 105565532881048)) (node (lf 6241820749) (lf 1071941932861472780) (lf 6241820749) (lf 6241820749)) (node (lf 3490077) (lf 1098955282677366796) (lf 3490077) (lf 3490077)))) (node (node (node (lf 2483200005) (lf 3408225) (lf 134151425392676) (lf 2483200005)) (node (lf 95119098552453) (lf 7526956208386795044880) (lf 95119098552453) (lf 95119098552453)) (node (lf 11953940565911115702338) (lf 9298122878036193493036) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 1892455) (lf 16845946950) (lf 1892455) (lf 1892455))) (node (node (lf 9597722763) (lf 1008913528579162128) (lf 9076626836764408348708) (lf 9597722763)) (node (lf 95119232770189) (lf 117657408552976) (lf 95119232770189) (lf 95119232770189)) (node (lf 8707854109071898132620) (lf 963882476215304246) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1990771) (lf 891813891691561016) (lf 1990771) (lf 1990771))) (node (node (lf 10035389090457605750796) (lf 13087604814) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 101716973740181) (lf 7084324430306089467934) (lf 101716973740181) (lf 101716973740181)) (node (lf 7986667543) (lf 698140414741495816) (lf 7986667543) (lf 7986667543)) (node (lf 1720439936224313406) (lf 1130538762373087342) (lf 1720439936224313406) (lf 1720439936224313406))) (node (node (lf 7895918115861830975622) (lf 918839882200670272) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1564827) (lf 105564391079990) (lf 1564827) (lf 1564827)) (node (lf 6510338079) (lf 891797947900542990) (lf 6510338079) (lf 6510338079)) (node (lf 3227943) (lf 129751902421006) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1543577607) (lf 3285391) (lf 15838576688) (lf 1543577607)) (node (lf 10847144912192639614982) (lf 783718703803252752) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1035945575395639430) (lf 105564793733166) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16040911015) (lf 882795697320525860) (lf 16040911015) (lf 16040911015))) (node (node (lf 95117487743115) (lf 83568118751256) (lf 1107986671322202160) (lf 95117487743115)) (node (lf 34637770711055) (lf 7822194189957278826520) (lf 34637770711055) (lf 34637770711055)) (node (lf 100949364644899552838074382) (lf 918839882334961728) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 134705544077493) (lf 1130531062973005892) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 10134659219) (lf 94568939372588) (lf 10134659219) (lf 10134659219)) (node (lf 9002857885867424645268) (lf 864777994169139230) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 712789) (lf 1062934733338279944) (lf 712789) (lf 712789)) (node (lf 3350935) (lf 114358336749576) (lf 3350935) (lf 3350935))) (node (node (lf 84122774184073) (lf 954875282128011340) (lf 84122774184073) (lf 84122774184073)) (node (lf 8389107765) (lf 1008922876038611028) (lf 8389107765) (lf 8389107765)) (node (lf 1153045214564942032) (lf 85222083657748) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3424565) (lf 101165002326036) (lf 3424565) (lf 3424565)))) (node (node (node (lf 11208417415) (lf 3408255) (lf 129755526299716) (lf 11208417415)) (node (lf 128105521160357) (lf 9297933711458680799248) (lf 128105521160357) (lf 128105521160357)) (node (lf 127557309071496) (lf 864790088797044788) (lf 127557309071496) (lf 127557309071496)) (node (lf 16040943819) (lf 1130512369261789222) (lf 16040943819) (lf 16040943819))) (node (node (lf 43433863553039) (lf 89620801306654) (lf 9076734934150581715000) (lf 43433863553039)) (node (lf 8781505959233624260750) (lf 10200989720) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 5839167571) (lf 9298122889031309770816) (lf 5839167571) (lf 5839167571)) (node (lf 135805928259798) (lf 1071965573368102982) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 83418980840614172431630340) (lf 954858789453594670) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 1515577) (lf 112160789856286) (lf 1515577) (lf 1515577)) (node (lf 2056413) (lf 738675560435449868) (lf 2056413) (lf 2056413)) (node (lf 3375377) (lf 90169349013516) (lf 3375377) (lf 3375377))) (node (node (lf 1279072875734794252) (lf 117660831105102) (lf 1279072875734794252) (lf 1279072875734794252)) (node (lf 4228309023) (lf 810742496161595436) (lf 4228309023) (lf 4228309023)) (node (lf 1876131) (lf 1130537656821645332) (lf 1876131) (lf 1876131)) (node (lf 3547567) (lf 90170020102166) (lf 3547567) (lf 3547567)))))) (node (node (node (node (node (lf 90119) (lf 3342661) (lf 108861718052886) (lf 90119)) (node (lf 1288081172555022350) (lf 639043) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 12953575599) (lf 9297969755648862617644) (lf 12953575599) (lf 12953575599)) (node (lf 1990891) (lf 747682760361295894) (lf 1990891) (lf 1990891))) (node (node (lf 9739988966106397196292) (lf 734170311808974864) (lf 114362497499206) (lf 9739988966106397196292)) (node (lf 1044928033423917192) (lf 7822203192758487072784) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 15772262603) (lf 1135006070465806388) (lf 15772262603) (lf 15772262603)) (node (lf 68726792429613) (lf 1130533259983028262) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 81605370723237347941498886) (lf 918841536971112478) (lf 9076897063737167347768) (lf 81605370723237347941498886)) (node (lf 11215908654132681342992) (lf 105563317338136) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 16309215443) (lf 1008918473160114252) (lf 16309215443) (lf 16309215443)) (node (lf 7986913337) (lf 1130538759688732742) (lf 7986913337) (lf 7986913337))) (node (node (lf 117108257235077) (lf 1135002774548742190) (lf 117108257235077) (lf 117108257235077)) (node (lf 4362543159) (lf 116558836432926) (lf 4362543159) (lf 4362543159)) (node (lf 1826971) (lf 828747552983023628) (lf 1826971) (lf 1826971)) (node (lf 3522835) (lf 108861046964236) (lf 3522835) (lf 3522835)))) (node (node (node (lf 1335443) (lf 3244369) (lf 1153035863883120662) (lf 1335443)) (node (lf 1368227) (lf 15033983072) (lf 1368227) (lf 1368227)) (node (lf 140750441906360) (lf 7896125292435443646508) (lf 140750441906360) (lf 140750441906360)) (node (lf 6778560549) (lf 11007123492) (lf 6778560549) (lf 6778560549))) (node (node (lf 10268778629) (lf 864780748316999696) (lf 130857722298476) (lf 10268778629)) (node (lf 26941055131661) (lf 7822284257551779889168) (lf 26941055131661) (lf 26941055131661)) (node (lf 114912724082829) (lf 117659824472116) (lf 114912724082829) (lf 114912724082829)) (node (lf 1957999) (lf 138004279394352) (lf 1957999) (lf 1957999))) (node (node (lf 26939175854093) (lf 95668787241006) (lf 26939175854093) (lf 26939175854093)) (node (lf 29140480991253) (lf 774711505488019486) (lf 29140480991253) (lf 29140480991253)) (node (lf 1098999269653364932) (lf 123159530176596) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 141304224719085) (lf 1099005862830047336) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 30238650327047) (lf 10939383862) (lf 30238650327047) (lf 30238650327047)) (node (lf 516147) (lf 95668786544686) (lf 516147) (lf 516147)) (node (lf 1024093) (lf 1130538755796418572) (lf 1024093) (lf 1024093)) (node (lf 3473695) (lf 6124994650483552600078) (lf 3473695) (lf 3473695)))) (node (node (node (lf 11074084997) (lf 3309923) (lf 114360350015526) (lf 11074084997)) (node (lf 6641602578041397330052) (lf 756691608480759824) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 14295867589) (lf 7822230230848925761582) (lf 14295867589) (lf 14295867589)) (node (lf 7449927751) (lf 15838961772) (lf 7449927751) (lf 7449927751))) (node (node (lf 13624500363) (lf 1134986279256612880) (lf 9076870031144286797860) (lf 13624500363)) (node (lf 1062944631225090188) (lf 7822131139562495524888) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 44535523106831) (lf 123151745400886) (lf 44535523106831) (lf 44535523106831)) (node (lf 16577880243) (lf 1130533261190987832) (lf 16577880243) (lf 16577880243))) (node (node (lf 114908697059465) (lf 1376419) (lf 114908697059465) (lf 114908697059465)) (node (lf 103916265447573) (lf 8264916051025648255006) (lf 103916265447573) (lf 103916265447573)) (node (lf 118211661586583) (lf 1130494775062216712) (lf 118211661586583) (lf 118211661586583)) (node (lf 141304157438144) (lf 76974940848136) (lf 141304157438144) (lf 141304157438144))) (node (node (lf 1253401) (lf 963875879145439267) (lf 1253401) (lf 1253401)) (node (lf 1400987) (lf 105564391194688) (lf 1400987) (lf 1400987)) (node (lf 6375989279) (lf 1130533258372415502) (lf 6375989279) (lf 6375989279)) (node (lf 3391789) (lf 747675606690611214) (lf 3391789) (lf 3391789)))) (node (node (node (lf 4764852231) (lf 3187075) (lf 107764488110136) (lf 4764852231)) (node (lf 1035923583082487970) (lf 92368641048592) (lf 1035923583082487970) (lf 1035923583082487970)) (node (lf 14027382921) (lf 1008901980485697582) (lf 14027382921) (lf 14027382921)) (node (lf 1908841) (lf 1071946881670430756) (lf 1908841) (lf 1908841))) (node (node (lf 112711552868493) (lf 10939990040) (lf 1108013059601662000) (lf 112711552868493)) (node (lf 91277957943850287122169870) (lf 6641611576436974796824) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 53331750395921) (lf 9298077853035035983936) (lf 53331750395921) (lf 53331750395921)) (node (lf 9298262528114529304756) (lf 1098986071620747332) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 14161436819) (lf 11544059948) (lf 14161436819) (lf 14161436819)) (node (lf 65424767508503) (lf 10603642910) (lf 65424767508503) (lf 65424767508503)) (node (lf 794709) (lf 1130537656016338952) (lf 794709) (lf 794709)) (node (lf 3178761) (lf 135249057988616) (lf 3178761) (lf 3178761))) (node (node (lf 101165338640532) (lf 1008918479804039244) (lf 101165338640532) (lf 101165338640532)) (node (lf 12953559213) (lf 1135030262674980960) (lf 12953559213) (lf 12953559213)) (node (lf 140752589652176) (lf 1130511268542185492) (lf 140752589652176) (lf 140752589652176)) (node (lf 3359035) (lf 134150351650836) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1106053) (lf 3293511) (lf 130851950936086) (lf 1106053)) (node (lf 105014031999119) (lf 963886881576763476) (lf 105014031999119) (lf 105014031999119)) (node (lf 1581121) (lf 1008900880973873196) (lf 1581121) (lf 1581121)) (node (lf 1990819) (lf 1130511268676403222) (lf 1990819) (lf 1990819))) (node (node (lf 1188963496839159814) (lf 878288798419763216) (lf 17181491270) (lf 1188963496839159814)) (node (lf 3154485291) (lf 810727101388193808) (lf 3154485291) (lf 3154485291)) (node (lf 1679437) (lf 105565196386356) (lf 1679437) (lf 1679437)) (node (lf 139104127639725) (lf 1130537658029604902) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 96216999387271) (lf 954852741804097566) (lf 1153035866970128452) (lf 96216999387271)) (node (lf 1466419) (lf 9298077831044803428376) (lf 1466419) (lf 1466419)) (node (lf 5704933445) (lf 117661435084876) (lf 5704933445) (lf 5704933445)) (node (lf 958569) (lf 1130531063778312272) (lf 958569) (lf 958569))) (node (node (lf 954846693886673028) (lf 918841538447507508) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 3825639449) (lf 138549069316126) (lf 3825639449) (lf 3825639449)) (node (lf 2056395) (lf 891797947766325260) (lf 2056395) (lf 2056395)) (node (lf 3211543) (lf 130851279847436) (lf 3211543) (lf 3211543)))) (node (node (node (lf 872488965) (lf 3359067) (lf 11006246948) (lf 872488965)) (node (lf 29140078338053) (lf 16912449603) (lf 29140078338053) (lf 29140078338053)) (node (lf 680003) (lf 963864884029276204) (lf 680003) (lf 680003)) (node (lf 15638241445) (lf 1269808) (lf 15638241445) (lf 15638241445))) (node (node (lf 11342585993) (lf 89619861979152) (lf 17181818990) (lf 11342585993)) (node (lf 26941055082509) (lf 112159850332176) (lf 26941055082509) (lf 26941055082509)) (node (lf 130306960662733) (lf 138550545711156) (lf 130306960662733) (lf 130306960662733)) (node (lf 13503516619794991923246) (lf 138004682096688) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 44533509398543) (lf 11275624502) (lf 44533509398543) (lf 44533509398543)) (node (lf 64325255864357) (lf 918826693564137502) (lf 64325255864357) (lf 64325255864357)) (node (lf 9003002017000365523092) (lf 138552827412566) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 9445872513900345131196) (lf 140754334580840) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 118207768879251) (lf 117653516083254) (lf 118207768879251) (lf 118207768879251)) (node (lf 1564861) (lf 11678318638) (lf 1564861) (lf 1564861)) (node (lf 14832804045) (lf 1130485979371716622) (lf 14832804045) (lf 14832804045)) (node (lf 3195173) (lf 91268994875406) (lf 3195173) (lf 3195173)))) (node (node (node (lf 13221601413) (lf 3309929) (lf 135251071254566) (lf 13221601413)) (node (lf 8412526040113556504708) (lf 7084261372214724771856) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8412670172895966150788) (lf 954858784151748654) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 6912794663) (lf 16846323828) (lf 6912794663) (lf 6912794663))) (node (node (lf 5167489035) (lf 783715955561054232) (lf 8560226090190170095654) (lf 5167489035)) (node (lf 1433647) (lf 864783497632940056) (lf 1433647) (lf 1433647)) (node (lf 61028197556239) (lf 14227767350) (lf 61028197556239) (lf 61028197556239)) (node (lf 8389566517) (lf 1130538758749208632) (lf 8389566517) (lf 8389566517))) (node (node (lf 114358941237388) (lf 878297596391964716) (lf 114358941237388) (lf 114358941237388)) (node (lf 134702859460757) (lf 7527055295275178770462) (lf 134702859460757) (lf 134702859460757)) (node (lf 135804116066455) (lf 1130504670667014152) (lf 135804116066455) (lf 135804116066455)) (node (lf 3187075) (lf 82472499068936) (lf 3187075) (lf 3187075))) (node (node (lf 1677910025) (lf 1008911876090257472) (lf 1677910025) (lf 1677910025)) (node (lf 1548349) (lf 954875282463555660) (lf 1548349) (lf 1548349)) (node (lf 14967038111) (lf 1107970730014720014) (lf 14967038111) (lf 14967038111)) (node (lf 3457327) (lf 1153022669206519822) (lf 3457327) (lf 3457327)))) (node (node (node (lf 9597689991) (lf 3416479) (lf 129754720993336) (lf 9597689991)) (node (lf 101716168335525) (lf 1134999474738790416) (lf 101716168335525) (lf 101716168335525)) (node (lf 15637979273) (lf 116559910174766) (lf 15637979273) (lf 15637979273)) (node (lf 128108541542568) (lf 140748495478820) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 7527046280383705464964) (lf 1135014318682636312) (lf 140753863868464) (lf 7527046280383705464964)) (node (lf 131403384938639) (lf 810731499434704920) (lf 131403384938639) (lf 131403384938639)) (node (lf 1513262256791060496) (lf 1135012667535769664) (lf 1513262256791060496) (lf 1513262256791060496)) (node (lf 974903) (lf 140750642962500) (lf 974903) (lf 974903))) (node (node (lf 3556941843) (lf 95668450803758) (lf 3556941843) (lf 3556941843)) (node (lf 65425170161703) (lf 7822284265248361283614) (lf 65425170161703) (lf 65425170161703)) (node (lf 778333) (lf 140754333794312) (lf 778333) (lf 778333)) (node (lf 3293449) (lf 1153035862943596552) (lf 3293449) (lf 3293449))) (node (node (lf 1302683) (lf 1135019267223158860) (lf 1302683) (lf 1302683)) (node (lf 16980091053) (lf 7527055302971760164908) (lf 16980091053) (lf 16980091053)) (node (lf 876647) (lf 1130517865612050452) (lf 876647) (lf 876647)) (node (lf 3522875) (lf 936830091722620948) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 1597573) (lf 3391821) (lf 8781397859094644441110) (lf 1597573)) (node (lf 999903581552459926) (lf 1135023665269669972) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1441187619047702576) (lf 864785691690139692) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 7852597349) (lf 1130517865746268182) (lf 7852597349) (lf 7852597349))) (node (node (lf 9731907719) (lf 774708755769425936) (lf 134154378182736) (lf 9731907719)) (node (lf 11611234443) (lf 7822230214356251344912) (lf 11611234443) (lf 11611234443)) (node (lf 44535388872717) (lf 112162266251316) (lf 44535388872717) (lf 44535388872717)) (node (lf 130307497500845) (lf 140754334040102) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 6420178585566483398790) (lf 1008895937332641822) (lf 9076843033735778336848) (lf 6420178585566483398790)) (node (lf 12148170899) (lf 1134990677303214104) (lf 12148170899) (lf 12148170899)) (node (lf 5704818709) (lf 14227767374) (lf 5704818709) (lf 5704818709)) (node (lf 2072827) (lf 1107999867945271376) (lf 2072827) (lf 2072827))) (node (node (lf 954862087250813060) (lf 1008905283517022260) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 101716973658265) (lf 94569274916908) (lf 101716973658265) (lf 101716973658265)) (node (lf 6510321741) (lf 1130531059214909452) (lf 6510321741) (lf 6510321741)) (node (lf 3391773) (lf 9002749775282748817420) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1409392645) (lf 3539291) (lf 127554355527716) (lf 1409392645)) (node (lf 10773348927598900822020) (lf 6420151563962208682000) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1728707) (lf 8265096202707324796972) (lf 1728707) (lf 1728707)) (node (lf 16443547845) (lf 13154607172) (lf 16443547845) (lf 16443547845))) (node (node (lf 1006739467) (lf 954842291477438480) (lf 1098968476816900132) (lf 1006739467)) (node (lf 90671650296583557193433100) (lf 1134986279256702992) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 8707854109071898132676) (lf 1008911876090232886) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16040935598) (lf 138005219033136) (lf 16040935598) (lf 16040935598))) (node (node (lf 44533509398537) (lf 112163273637964) (lf 44533509398537) (lf 44533509398537)) (node (lf 93091568025198314593337380) (lf 11275583518) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 6376054855) (lf 698136016694919176) (lf 6376054855) (lf 6376054855)) (node (lf 210014640652350) (lf 1099009161364930670) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 118208171532435) (lf 1597494) (lf 118208171532435) (lf 118208171532435)) (node (lf 2056381) (lf 1008905283852566580) (lf 2056381) (lf 2056381)) (node (lf 6510338135) (lf 85221681004558) (lf 6510338135) (lf 6510338135)) (node (lf 3326245) (lf 108861181181966) (lf 3326245) (lf 3326245)))) (node (node (node (lf 7231862348606289805445) (lf 3309933) (lf 13288128560) (lf 7231862348606289805445)) (node (lf 10846928735012479320070) (lf 86871082516496) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 12027736550504384708614) (lf 7822284274044454305838) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 15638257831) (lf 90170355744804) (lf 15638257831) (lf 15638257831))) (node (node (lf 3020005381) (lf 864780748853870616) (lf 882806686598234160) (lf 3020005381)) (node (lf 61026184060943) (lf 11275534360) (lf 61026184060943) (lf 61026184060943)) (node (lf 100948774286038799349235726) (lf 15033172022) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 139104664576181) (lf 1130512371275055172) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 1543675923) (lf 864785697394393132) (lf 1543675923) (lf 1543675923)) (node (lf 9002857885867424759956) (lf 7084360459103108497438) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1108003719927611542) (lf 936833943771676680) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3260675) (lf 101164197019656) (lf 3260675) (lf 3260675))) (node (node (lf 3825410069) (lf 13087801408) (lf 3825410069) (lf 3825410069)) (node (lf 8389140541) (lf 1135019267558703180) (lf 8389140541) (lf 8389140541)) (node (lf 1585320401457348688) (lf 738675560972320788) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3309873) (lf 90169885884436) (lf 3309873) (lf 3309873)))) (node (node (node (lf 10134610055) (lf 3539325) (lf 17181376568) (lf 10134610055)) (node (lf 128105521160359) (lf 774698305979777040) (lf 128105521160359) (lf 128105521160359)) (node (lf 1044949476048404616) (lf 123156980039726) (lf 1044949476048404616) (lf 1044949476048404616)) (node (lf 16040960235) (lf 882796796832153638) (lf 16040960235) (lf 16040960235))) (node (node (lf 1171471) (lf 783715955963707422) (lf 9002902921859335503928) (lf 1171471)) (node (lf 1071952929991475342) (lf 918817891968008216) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 15101206673) (lf 9298113881832055013440) (lf 15101206673) (lf 15101206673)) (node (lf 135805928259798) (lf 1130531063107223622) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 46732801155093) (lf 864786790463569966) (lf 46732801155093) (lf 46732801155093)) (node (lf 93696104730989123407855638) (lf 918821190637289502) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1827037) (lf 698140415009931276) (lf 1827037) (lf 1827037)) (node (lf 3244301) (lf 78074720927756) (lf 3244301) (lf 3244301))) (node (node (lf 156136825323532) (lf 116561319460942) (lf 156136825323532) (lf 156136825323532)) (node (lf 4362592287) (lf 95669054717996) (lf 4362592287) (lf 4362592287)) (node (lf 1925349) (lf 1071941933398343700) (lf 1925349) (lf 1925349)) (node (lf 3473729) (lf 9003074038853966594068) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 1597575) (lf 3408207) (lf 8560181045397803286550) (lf 1597575)) (node (lf 319523) (lf 1135024766928781398) (lf 319523) (lf 319523)) (node (lf 141300197728441) (lf 105564659515436) (lf 141300197728441) (lf 141300197728441)) (node (lf 7315693637) (lf 1130534358420930582) (lf 7315693637) (lf 7315693637))) (node (node (lf 84122371432581) (lf 878297594512916496) (lf 130857453863016) (lf 84122371432581)) (node (lf 15771984011) (lf 954842291477331984) (lf 15771984011) (lf 15771984011)) (node (lf 100344237589254090412032012) (lf 8265096207105371308084) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1067481769849749676) (lf 108862053597232) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 783713206245908614) (lf 1134996726899245086) (lf 9003083094431732973676) (lf 783713206245908614)) (node (lf 1482805) (lf 117657945423896) (lf 1482805) (lf 1482805)) (node (lf 117112149942421) (lf 1135030259721961550) (lf 117112149942421) (lf 117112149942421)) (node (lf 1711436585663037532) (lf 1062977065811017832) (lf 1711436585663037532) (lf 1711436585663037532))) (node (node (lf 47832447000599) (lf 1135006073083625524) (lf 47832447000599) (lf 47832447000599)) (node (lf 101716906541208) (lf 1135001675372658732) (lf 101716906541208) (lf 101716906541208)) (node (lf 8389369941) (lf 1130534357749841932) (lf 8389369941) (lf 8389369941)) (node (lf 3522845) (lf 8707691942095406694412) (lf 3522845) (lf 3522845)))) (node (node (node (lf 4630683653) (lf 3490145) (lf 135250937036836) (lf 4630683653)) (node (lf 125905692598437) (lf 684626313432203280) (lf 125905692598437) (lf 125905692598437)) (node (lf 11953868503918561476612) (lf 123156845821996) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 7449944167) (lf 13959913552) (lf 7449944167) (lf 7449944167))) (node (node (lf 11476770955) (lf 10939924496) (lf 9002893903664964468772) (lf 11476770955)) (node (lf 130303739125901) (lf 123154966773776) (lf 130303739125901) (lf 130303739125901)) (node (lf 8707854107422429315212) (lf 1008918473160097846) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7986913395) (lf 1130512370469748792) (lf 7986913395) (lf 7986913395))) (node (node (lf 10035389090457605750792) (lf 116559508168788) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 134702591025331) (lf 7527046288075924013086) (lf 134702591025331) (lf 134702591025331)) (node (lf 47834326425623) (lf 10402988040) (lf 47834326425623) (lf 47834326425623)) (node (lf 141304224555201) (lf 140753461534830) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 963857191877664914) (lf 105558351282211) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 2056383) (lf 116559507521590) (lf 2056383) (lf 2056383)) (node (lf 6376054863) (lf 1130512367651176462) (lf 6376054863) (lf 6376054863)) (node (lf 3309863) (lf 130851414065166) (lf 3309863) (lf 3309863)))) (node (node (node (lf 2617319431) (lf 3309935) (lf 15972810800) (lf 2617319431)) (node (lf 96218610196615) (lf 810740301567524880) (lf 96218610196615) (lf 96218610196615)) (node (lf 14027382981) (lf 9298023799943902789678) (lf 14027382981) (lf 14027382981)) (node (lf 16577781959) (lf 891802896575283236) (lf 16577781959) (lf 16577781959))) (node (node (lf 112709673787531) (lf 107212584894488) (lf 936856480001851440) (lf 112709673787531)) (node (lf 61026049777679) (lf 7895981166252251250712) (lf 61026049777679) (lf 61026049777679)) (node (lf 1712209) (lf 7822338327135587500096) (lf 1712209) (lf 1712209)) (node (lf 1135041812513980628) (lf 1062957274601717828) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 12013707411) (lf 107213927071788) (lf 12013707411) (lf 12013707411)) (node (lf 31339772796967) (lf 918821190502891550) (lf 31339772796967) (lf 31339772796967)) (node (lf 5839167513) (lf 1130533257969762312) (lf 5839167513) (lf 5839167513)) (node (lf 3482023) (lf 127552476479496) (lf 3482023) (lf 3482023))) (node (node (lf 101715094462613) (lf 954875284275494988) (lf 101715094462613) (lf 101715094462613)) (node (lf 499757) (lf 14228455508) (lf 499757) (lf 499757)) (node (lf 123709958095056) (lf 137998641790996) (lf 123709958095056) (lf 123709958095056)) (node (lf 3506485) (lf 107762072190996) (lf 3506485) (lf 3506485)))) (node (node (node (lf 13355901063) (lf 3441023) (lf 130855037943876) (lf 13355901063)) (node (lf 128104447385737) (lf 6641611572038928285712) (lf 128104447385737) (lf 128104447385737)) (node (lf 1663051) (lf 918833285130797108) (lf 1663051) (lf 1663051)) (node (lf 15772246187) (lf 936839992360697894) (lf 15772246187) (lf 15772246187))) (node (node (lf 43433863536651) (lf 86865915330590) (lf 1153035866164822072) (lf 43433863536651)) (node (lf 35737416622125) (lf 7527136356769936703512) (lf 35737416622125) (lf 35737416622125)) (node (lf 5704933395) (lf 123158187999296) (lf 5704933395) (lf 5704933395)) (node (lf 16577773782) (lf 1130534361642156102) (lf 16577773782) (lf 16577773782))) (node (node (lf 99516071190675) (lf 1008901984982138926) (lf 99516071190675) (lf 99516071190675)) (node (lf 35737953558581) (lf 954849988058923038) (lf 35737953558581) (lf 35737953558581)) (node (lf 1810587) (lf 747682759690207244) (lf 1810587) (lf 1810587)) (node (lf 3408145) (lf 91268860657676) (lf 3408145) (lf 3408145))) (node (node (lf 1302559) (lf 123156241842254) (lf 1302559) (lf 1302559)) (node (lf 516151) (lf 7822230229749414133804) (lf 516151) (lf 516151)) (node (lf 1925351) (lf 1130538756333289492) (lf 1925351) (lf 1925351)) (node (lf 3178821) (lf 91269531746326) (lf 3178821) (lf 3178821)))))) (node (node (node (node (node (lf 548871) (lf 3162439) (lf 114359276273686) (lf 548871)) (node (lf 1288081174635470870) (lf 1597518) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 12953575583) (lf 864785690750533676) (lf 12953575583) (lf 12953575583)) (node (lf 1925315) (lf 85222217875478) (lf 1925315) (lf 1925315))) (node (node (lf 9739988966106397196292) (lf 684626312694005776) (lf 127556637229126) (lf 9739988966106397196292)) (node (lf 1044936279962468488) (lf 7895990169053459496976) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 13758980235) (lf 864790089736650804) (lf 13758980235) (lf 13758980235)) (node (lf 68726792233005) (lf 1071947981182058534) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 87420906365067) (lf 89620801503262) (lf 8560181070686570725444) (lf 87420906365067)) (node (lf 1369129474381430828) (lf 918817892102406168) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 14430134419) (lf 13690847308) (lf 14430134419) (lf 14430134419)) (node (lf 974953) (lf 140750777180230) (lf 974953) (lf 974953))) (node (node (lf 117110136316053) (lf 1135002771931029550) (lf 117110136316053) (lf 117110136316053)) (node (lf 3825655833) (lf 117658348077086) (lf 3825655833) (lf 3825655833)) (node (lf 1728715) (lf 1130504670935449612) (lf 1728715) (lf 1728715)) (node (lf 3178773) (lf 114358605185036) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1597587) (lf 3424597) (lf 9076870023447705403414) (lf 1597587)) (node (lf 1400995) (lf 1135030262339436640) (lf 1400995) (lf 1400995)) (node (lf 565315) (lf 112161729380396) (lf 565315) (lf 565315)) (node (lf 15906709733) (lf 16845668388) (lf 15906709733) (lf 15906709733))) (node (node (lf 11342520453) (lf 864770297789153296) (lf 134156257230956) (lf 11342520453)) (node (lf 24741897609229) (lf 105562780467216) (lf 24741897609229) (lf 24741897609229)) (node (lf 112713566560397) (lf 9298122882434240004148) (lf 112713566560397) (lf 112713566560397)) (node (lf 7449960495) (lf 129752774836272) (lf 7449960495) (lf 7449960495))) (node (node (lf 44531361898509) (lf 107214062026798) (lf 44531361898509) (lf 44531361898509)) (node (lf 64324987412517) (lf 783718704742776862) (lf 64324987412517) (lf 64324987412517)) (node (lf 990909030104334484) (lf 138552693194836) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 141304224719037) (lf 1130537662458789992) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 47832447049751) (lf 5235040310) (lf 47832447049751) (lf 47832447049751)) (node (lf 516139) (lf 954858789789138990) (lf 516139) (lf 516139)) (node (lf 15101305045) (lf 140747891376140) (lf 15101305045) (lf 15101305045)) (node (lf 3490079) (lf 675618012652552206) (lf 3490079) (lf 3490079)))) (node (node (node (lf 13221568645) (lf 3178857) (lf 129753513033766) (lf 13221568645)) (node (lf 8412526040113757855906) (lf 6346391609265000529936) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 13758931077) (lf 8264952088618760306734) (lf 13758931077) (lf 13758931077)) (node (lf 7449927719) (lf 16846258284) (lf 7449927719) (lf 7449927719))) (node (node (lf 7453250302387237781643) (lf 734173610880778264) (lf 1153055656032239652) (lf 7453250302387237781643)) (node (lf 1062952877763674252) (lf 86871619387416) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 61028331806735) (lf 639030) (lf 61028331806735) (lf 61028331806735)) (node (lf 16309182643) (lf 1071957876786708536) (lf 16309182643) (lf 16309182643))) (node (node (lf 114908697043081) (lf 1597608) (lf 114908697043081) (lf 114908697043081)) (node (lf 101716973625493) (lf 94568603549726) (lf 101716973625493) (lf 101716973625493)) (node (lf 135804116164759) (lf 85221278351368) (lf 135804116164759) (lf 135804116164759)) (node (lf 17248813248) (lf 9076428662987640897544) (lf 17248813248) (lf 17248813248))) (node (node (lf 13745439023113) (lf 963875884313002048) (lf 13745439023113) (lf 13745439023113)) (node (lf 2056363) (lf 1008911880922333248) (lf 2056363) (lf 2056363)) (node (lf 778271) (lf 1071941932995690510) (lf 778271) (lf 778271)) (node (lf 3457325) (lf 1107963581577953294) (lf 3457325) (lf 3457325)))) (node (node (node (lf 2617434119) (lf 3219847) (lf 108863999754296) (lf 2617434119)) (node (lf 8486285992611741450374) (lf 954855489643642896) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 15637995657) (lf 11677581358) (lf 15637995657) (lf 15637995657)) (node (lf 197919140266084) (lf 1098968479434702884) (lf 197919140266084) (lf 197919140266084))) (node (node (lf 112711552835717) (lf 10201096216) (lf 1099008059235991600) (lf 112711552835717)) (node (lf 91277957943850287122137102) (lf 8264925054926368129048) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 12396644407632502292496) (lf 954868679756595264) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 1135041811574325428) (lf 1130537660042870852) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 7748434236364146507923) (lf 13087637548) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 30239992635415) (lf 1134993975837900830) (lf 30239992635415) (lf 30239992635415)) (node (lf 696345) (lf 1107970729612066824) (lf 696345) (lf 696345)) (node (lf 3211529) (lf 17180983304) (lf 3211529) (lf 3211529))) (node (node (lf 828746454143238280) (lf 13691543628) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 16980123837) (lf 16912810108) (lf 16980123837) (lf 16980123837)) (node (lf 843877) (lf 891797948303196180) (lf 843877) (lf 843877)) (node (lf 3391803) (lf 135249863294996) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 1138821) (lf 3342663) (lf 135249997512726) (lf 1138821)) (node (lf 122606218043535) (lf 1008922877850550356) (lf 122606218043535) (lf 122606218043535)) (node (lf 11806208975238779568176) (lf 11543167020) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 8929278100447367282850) (lf 891797948437413910) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 1188963496839159812) (lf 92369916657680) (lf 127557308317776) (lf 1188963496839159812)) (node (lf 3020251147) (lf 7084360451406527102992) (lf 3020251147) (lf 3020251147)) (node (lf 44535388921925) (lf 9298023803242437673012) (lf 44535388921925) (lf 44535388921925)) (node (lf 130307900154029) (lf 1107976778201088038) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 96217938927759) (lf 954849988058832926) (lf 8781695123058330501190) (lf 96217938927759)) (node (lf 3691421747) (lf 954846689524039704) (lf 3691421747) (lf 3691421747)) (node (lf 5704933397) (lf 123158993305676) (lf 5704933397) (lf 5704933397)) (node (lf 7852597305) (lf 1130533262801600592) (lf 7852597305) (lf 7852597305))) (node (node (lf 954862087250813074) (lf 954862087988478004) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 4362543129) (lf 783720904437121068) (lf 4362543129) (lf 4362543129)) (node (lf 1663131) (lf 1130512367516958732) (lf 1663131) (lf 1663131)) (node (lf 3277079) (lf 134149814779916) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1409359877) (lf 3391835) (lf 101166076067876) (lf 1409359877)) (node (lf 55528894341157) (lf 16913031292) (lf 55528894341157) (lf 55528894341157)) (node (lf 1614019) (lf 1008900880974069804) (lf 1614019) (lf 1614019)) (node (lf 16443613413) (lf 2056240) (lf 16443613413) (lf 16443613413))) (node (node (lf 11342651529) (lf 79170072240144) (lf 135256305746036) (lf 11342651529)) (node (lf 59926672416805) (lf 9298077826646756917264) (lf 59926672416805) (lf 59926672416805)) (node (lf 130306155323533) (lf 105558351282230) (lf 130306155323533) (lf 130306155323533)) (node (lf 16040935654) (lf 134150821412912) (lf 16040935654) (lf 16040935654))) (node (node (lf 26939175837705) (lf 13087604790) (lf 26939175837705) (lf 26939175837705)) (node (lf 64325255864341) (lf 92369580572702) (lf 64325255864341) (lf 64325255864341)) (node (lf 1098999269653250196) (lf 138553498501216) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 9445872513900345000124) (lf 1071986464089030764) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 87421443301511) (lf 123156241842230) (lf 87421443301511) (lf 87421443301511)) (node (lf 1548467) (lf 864790095776448564) (lf 1548467) (lf 1548467)) (node (lf 16980353237) (lf 10403037198) (lf 16980353237) (lf 16980353237)) (node (lf 3227941) (lf 9529851918) (lf 3227941) (lf 3227941)))) (node (node (node (lf 11074183301) (lf 3342697) (lf 17181229094) (lf 11074183301)) (node (lf 1368103) (lf 7526983229984559317008) (lf 1368103) (lf 1368103)) (node (lf 1630279) (lf 963865983540707374) (lf 1630279) (lf 1630279)) (node (lf 16040927463) (lf 16510050422) (lf 16040927463) (lf 16040927463))) (node (node (lf 3020038157) (lf 810737553325326360) (lf 9076734924254977064998) (lf 3020038157)) (node (lf 26941189349415) (lf 954855490180513816) (lf 26941189349415) (lf 26941189349415)) (node (lf 61029271330887) (lf 1008923970718318646) (lf 61029271330887) (lf 61029271330887)) (node (lf 7852433461) (lf 140749837656120) (lf 7852433461) (lf 7852433461))) (node (node (lf 114358941237384) (lf 810742501865848876) (lf 114358941237384) (lf 114358941237384)) (node (lf 134702322458773) (lf 7822203200455068467230) (lf 134702322458773) (lf 134702322458773)) (node (lf 1108007568553951430) (lf 882790748243132424) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 3195139) (lf 7674521149379438624776) (lf 3195139) (lf 3195139))) (node (node (lf 3825410071) (lf 1008913531800387648) (lf 3825410071) (lf 3825410071)) (node (lf 4362575925) (lf 963882481718313036) (lf 4362575925) (lf 4362575925)) (node (lf 1843297) (lf 698140415546802196) (lf 1843297) (lf 1843297)) (node (lf 3178801) (lf 8781587005880947834894) (lf 3178801) (lf 3178801)))) (node (node (node (lf 10134560903) (lf 3441021) (lf 130854232637496) (lf 10134560903)) (node (lf 92919941079177) (lf 6641602564839673528336) (lf 92919941079177) (lf 92919941079177)) (node (lf 15638077577) (lf 9298113871936450363438) (lf 15638077577) (lf 15638077577)) (node (lf 1925227) (lf 91269867372582) (lf 1925227) (lf 1925227))) (node (node (lf 918828891648401546) (lf 92369916772382) (lf 140753998102576) (lf 918828891648401546)) (node (lf 131404458745999) (lf 7084360455804573614104) (lf 131404458745999) (lf 131404458745999)) (node (lf 15101206733) (lf 7896161332227578953792) (lf 15101206733) (lf 15101206733)) (node (lf 7986667575) (lf 936857584546742342) (lf 7986667575) (lf 7986667575))) (node (node (lf 5704425491) (lf 95662008352814) (lf 5704425491) (lf 5704425491)) (node (lf 65424633159703) (lf 8265006123018195828766) (lf 65424633159703) (lf 65424633159703)) (node (lf 761931) (lf 698136016963354636) (lf 761931) (lf 761931)) (node (lf 3326217) (lf 9003074032256896827400) (lf 3326217) (lf 3326217))) (node (node (lf 1269907) (lf 1135019264605519939) (lf 1269907) (lf 1269907)) (node (lf 1564735) (lf 783720898397323308) (lf 1564735) (lf 1564735)) (node (lf 843843) (lf 1044920335634071572) (lf 843843) (lf 843843)) (node (lf 3350935) (lf 7305739396888977145876) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1138823) (lf 3457357) (lf 1071939182068629526) (lf 1138823)) (node (lf 999903581552459918) (lf 1008923977362178134) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 1441187619047669808) (lf 7822284272944942678060) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 7047258181) (lf 1044920335768289302) (lf 7047258181) (lf 7047258181))) (node (node (lf 92919001325703) (lf 774698305241579536) (lf 135253889826896) (lf 92919001325703)) (node (lf 15772000427) (lf 98965710602256) (lf 15772000427) (lf 15772000427)) (node (lf 59928820162573) (lf 1008905279020580916) (lf 59928820162573) (lf 59928820162573)) (node (lf 139104127393965) (lf 138001057775664) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 711647915559436422) (lf 10940039198) (lf 9076870055333542608976) (lf 711647915559436422)) (node (lf 16308936883) (lf 7896161310237346398232) (lf 16308936883) (lf 16308936883)) (node (lf 7852433429) (lf 1135023662652096590) (lf 7852433429) (lf 7852433429)) (node (lf 2056435) (lf 1130538760359821392) (lf 2056435) (lf 2056435))) (node (node (lf 1237015) (lf 1008913530995081268) (lf 1237015) (lf 1237015)) (node (lf 106115288604825) (lf 963864889532268588) (lf 106115288604825) (lf 106115288604825)) (node (lf 8389402717) (lf 1062934733606715404) (lf 8389402717) (lf 8389402717)) (node (lf 3440925) (lf 828739301008605196) (lf 3440925) (lf 3440925)))) (node (node (node (lf 2483134469) (lf 3318163) (lf 129753378816036) (lf 2483134469)) (node (lf 88255274414894044026257412) (lf 6641512492847125954576) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1613893) (lf 116559775957036) (lf 1613893) (lf 1613893)) (node (lf 16443547813) (lf 16845930564) (lf 16443547813) (lf 16443547813))) (node (node (lf 5033287691) (lf 954870333050617872) (lf 1107975676205858852) (lf 5033287691)) (node (lf 90673421238059478307651620) (lf 116557896908816) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 8117504253868195217548) (lf 12885426230) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16040902830) (lf 882806692436803640) (lf 16040902830) (lf 16040902830))) (node (node (lf 10035244958226898321416) (lf 11275624526) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 93091568025198314593337364) (lf 6420241643651337650206) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 7986667591) (lf 698139315229851656) (lf 7986667591) (lf 7986667591)) (node (lf 210014640521278) (lf 1130537662861443182) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 118208171532423) (lf 138549404860470) (lf 118208171532423) (lf 118208171532423)) (node (lf 1564851) (lf 12080971828) (lf 1564851) (lf 1564851)) (node (lf 6510338127) (lf 828747553117241358) (lf 6510338127) (lf 6510338127)) (node (lf 3162407) (lf 114358739402766) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1105927) (lf 3162479) (lf 13959299120) (lf 1105927)) (node (lf 10847144912193109418018) (lf 9297870661063897497616) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 15503909063) (lf 7896071250339426730030) (lf 15503909063) (lf 15503909063)) (node (lf 16577847527) (lf 137999715532836) (lf 16577847527) (lf 16577847527))) (node (node (lf 5167751181) (lf 864774695835664408) (lf 1044936275599491120) (lf 5167751181)) (node (lf 25841409253391) (lf 1134999475275661336) (lf 25841409253391) (lf 25841409253391)) (node (lf 100949364644900102929465358) (lf 1135030259721961526) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 139104664461525) (lf 936856485035114564) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 3422724115) (lf 918828892922937388) (lf 3422724115) (lf 3422724115)) (node (lf 9002839869819446395028) (lf 8264952079822667284510) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1108007568553853078) (lf 1044920334828765192) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 3293443) (lf 107761266884616) (lf 3293443) (lf 3293443))) (node (node (lf 3825410057) (lf 1135012670153392192) (lf 3825410057) (lf 3825410057)) (node (lf 4094074925) (lf 123156577386574) (lf 4094074925) (lf 4094074925)) (node (lf 141302345490641) (lf 747682760227078164) (lf 141302345490641) (lf 141302345490641)) (node (lf 3375413) (lf 91269397528596) (lf 3375413) (lf 3375413)))) (node (node (node (lf 11208351879) (lf 3359103) (lf 114362363281476) (lf 11208351879)) (node (lf 128104447402121) (lf 7822194185559232315408) (lf 128104447402121) (lf 128104447402121)) (node (lf 127556637982856) (lf 9298167915131978907694) (lf 127556637982856) (lf 127556637982856)) (node (lf 15906726091) (lf 1130511269750145062) (lf 15906726091) (lf 15906726091))) (node (node (lf 25840603766799) (lf 878297595452440606) (lf 8560226100085774745656) (lf 25840603766799)) (node (lf 1071961176664260750) (lf 963853888912801816) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 123159329734800) (lf 8265105220901695832128) (lf 123159329734800) (lf 123159329734800)) (node (lf 16577872102) (lf 1062958374113345606) (lf 16577872102) (lf 16577872102))) (node (node (lf 3556941829) (lf 918841538044854318) (lf 3556941829) (lf 3556941829)) (node (lf 93696104703966975552176150) (lf 7896125284738862252062) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1810643) (lf 10403020812) (lf 1810643) (lf 1810643)) (node (lf 3162383) (lf 81373255860236) (lf 3162383) (lf 3162383))) (node (node (lf 156136825651220) (lf 117658683621454) (lf 156136825651220) (lf 156136825651220)) (node (lf 532543) (lf 7084360466799689891884) (lf 532543) (lf 532543)) (node (lf 1990885) (lf 1130534358286712852) (lf 1990885) (lf 1990885)) (node (lf 3506497) (lf 9003083046053221351444) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 1204363) (lf 3457359) (lf 8781541974282720559126) (lf 1204363)) (node (lf 352291) (lf 15033172003) (lf 352291) (lf 352291)) (node (lf 106115624304824) (lf 9298023798844391161900) (lf 106115624304824) (lf 106115624304824)) (node (lf 7315693605) (lf 1098963531296833558) (lf 7315693605) (lf 7315693605))) (node (node (lf 92918464454789) (lf 810737552788455440) (lf 134155988795496) (lf 92918464454789)) (node (lf 8633859947400709554314) (lf 9664118800) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 100344827939109294114947084) (lf 116560312827956) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1135037413930401964) (lf 138001997414448) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 783713206178758790) (lf 1134993975838007326) (lf 1153056760509939822) (lf 783713206178758790)) (node (lf 31339638579237) (lf 123155503644696) (lf 31339638579237) (lf 31339638579237)) (node (lf 134704470319253) (lf 16912449614) (lf 134704470319253) (lf 134704470319253)) (node (lf 1711436585662906428) (lf 1130533264412213352) (lf 1711436585662906428) (lf 1711436585662906428))) (node (node (lf 30238650327059) (lf 105557411676195) (lf 30238650327059) (lf 30238650327059)) (node (lf 105565532782744) (lf 810743601713020974) (lf 105565532782744) (lf 105565532782744)) (node (lf 761941) (lf 1098963530625744908) (lf 761941) (lf 761941)) (node (lf 3359007) (lf 9076626823570268815372) (lf 3359007) (lf 3359007)))) (node (node (node (lf 4630814725) (lf 3514795) (lf 17181212708) (lf 4630814725)) (node (lf 99517145063557) (lf 7822104113566684741648) (lf 99517145063557) (lf 99517145063557)) (node (lf 11953940561512599404548) (lf 9298167914032467279916) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 7986815079) (lf 16846028880) (lf 7986815079) (lf 7986815079))) (node (node (lf 13624254603) (lf 9664225296) (lf 9076680879959936892964) (lf 13624254603)) (node (lf 130303739076749) (lf 138548129792016) (lf 130303739076749) (lf 130303739076749)) (node (lf 8707854109071898083468) (lf 13690830902) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16577896691) (lf 936849887965347896) (lf 16577896691) (lf 16577896691))) (node (node (lf 10035389090457605734408) (lf 116561320149076) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 134702322573477) (lf 774706002561171486) (lf 134702322573477) (lf 134702322573477)) (node (lf 65426781003799) (lf 16845438984) (lf 65426781003799) (lf 65426781003799)) (node (lf 17249042656) (lf 1130538762775740532) (lf 17249042656) (lf 17249042656))) (node (node (lf 963853893275631750) (lf 105564055650368) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 1466539) (lf 117659019165750) (lf 1466539) (lf 1466539)) (node (lf 778327) (lf 936833944174329870) (lf 778327) (lf 778327)) (node (lf 3326247) (lf 134149948997646) (lf 3326247) (lf 3326247)))) (node (node (node (lf 4764803079) (lf 3482023) (lf 16375513136) (lf 4764803079)) (node (lf 127005338443943) (lf 92368640851984) (lf 127005338443943) (lf 127005338443943)) (node (lf 15637995717) (lf 7896125293534955274286) (lf 15637995717) (lf 15637995717)) (node (lf 16577781927) (lf 1130512369127571492) (lf 16577781927) (lf 16577781927))) (node (node (lf 112711552835723) (lf 954852741401444376) (lf 1098992666072973360) (lf 112711552835723)) (node (lf 91276186993368266130636814) (lf 8264916047727113371672) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 53331750412365) (lf 7896125303430559924288) (lf 53331750412365) (lf 53331750412365)) (node (lf 1135041812513980596) (lf 1130533261996294212) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 14161191059) (lf 954857689941966892) (lf 14161191059) (lf 14161191059)) (node (lf 34638441930791) (lf 954849988058726430) (lf 34638441930791) (lf 34638441930791)) (node (lf 794711) (lf 1071941932593037320) (lf 794711) (lf 794711)) (node (lf 3514795) (lf 129751499767816) (lf 3514795) (lf 3514795))) (node (node (lf 101715094462601) (lf 963882476215304259) (lf 101715094462601) (lf 101715094462601)) (node (lf 8389107757) (lf 1135023665605214292) (lf 8389107757) (lf 8389107757)) (node (lf 140752589668572) (lf 828747553519894548) (lf 140752589668572) (lf 140752589668572)) (node (lf 3359031) (lf 114359142055956) (lf 3359031) (lf 3359031)))) (node (node (node (lf 13356032135) (lf 3473791) (lf 134153572876356) (lf 13356032135)) (node (lf 128105521160329) (lf 783705503623921680) (lf 128105521160329) (lf 128105521160329)) (node (lf 5302231115) (lf 98961281433652) (lf 5302231115) (lf 5302231115)) (node (lf 9224444023324234301610) (lf 1044926383417786406) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 25840603750407) (lf 864780749256523806) (lf 9003056044246666379320) (lf 25840603750407)) (node (lf 26941189365777) (lf 864774696573861912) (lf 26941189365777) (lf 26941189365777)) (node (lf 14430150867) (lf 9298167925027583557696) (lf 14430150867) (lf 14430150867)) (node (lf 135805928259798) (lf 1098987171132375110) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 117108257235091) (lf 11677319203) (lf 117108257235091) (lf 117108257235091)) (node (lf 31339772813337) (lf 1008893184392675358) (lf 31339772813337) (lf 31339772813337)) (node (lf 1827027) (lf 1130494775330652172) (lf 1827027) (lf 1827027)) (node (lf 3457297) (lf 9395634188) (lf 3457297) (lf 3457297))) (node (node (lf 34636696838159) (lf 123158389325902) (lf 34636696838159) (lf 34636696838159)) (node (lf 4228243487) (lf 7896017206044386557996) (lf 4228243487) (lf 4228243487)) (node (lf 1990887) (lf 10403102742) (lf 1990887) (lf 1990887)) (node (lf 3195205) (lf 10066722838) (lf 3195205) (lf 3195205)))))))
set_option maxRecDepth 524288 in
private def p38106 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x164294fc6750d614a7605d80e8a5371afc36f52998d7e18d436f421787660eb42e58216a52f16ac3a0426b881209aa94ac15b03754a4e2f985f50d61213e3f7884e8467086c01b82b304654a4605d81148dfb02ec07646f98df217fc37e528f8d2e1cfa8b8c1ed22e21642946c2250cbe09aa945c40523a94a261dc82c28bcb10bc2d385a90899178e2f285750bc51fb644183ab0ff61fb2943c37510fa1f8e43187e2a50b0b0c165829501d54a0e20286b0a503172c2ee527f817603aa93ec1f101d549ee05d8116a41b0cec0c550e5a41a439293cc227052a00a2927c05f249d49de89d8397031549d61b1825aa4e7101420f5271859a1aca937c01b0c1d49b632684538852114a882c70d0e264412935c6590d5d49a6214806b08a9499e1d983c505814996112865b0c1d498e02e805f2195498612d925fa2b21d9292ec3b30b21496e13c82c0a4b30b3435a4f47826604d47a34a99a4b22a643658a94a4b31b343678ab8a4af02243d6c7ad24ab219c3b347d390c21f4a929c66704b2492e8ac88468f9f21943e75241a482492c0445251a4722082927c42908a649360448807900e492e4328764a493006400f8116a48f0a4c17852458d9637ea413c863104d490e30787170d861642920c429043a1edc403825b0dde115291fc64f0cd948f610d91b5046d48ee1f98410887f109c21f523990ca201a91bc57d0b1e12da91ac21b046548ce17886b2a463097435952298c5e1c9434d86990e821cfc1f285a92452177415e85830b0a1ad48cc914f230a1b7c19e83caa45f109c30b843ea45b1dd43d7522ba12e1c1c84752298e820f9435a9199229e461414986df06920b02913c29301820452912c6d90e5d488e0ad818c81e706c42e6821881df03bc00780f2a44316b422284b6a43f0fec0cc8206a43b0ffc0808208a4371b5c369860ea4330f7c3438720a42f175420a883d107e1fda10ac1ed0429485628b81f68e6316c439841958e2a1cbc39886bf0c5e183a0c7c18f00220652212c223008a18dc1a482790495108e21283ad08451d463b3874f80161d443a752138cf6122a22dc07d08b548462ea8739241f44f441c479190c61e4222dc4310a9a197422d50e5a1ae1c2c872520d8e261c1c86d520b844a09d413451ff80be04bc8ff9054a413186411951ff825e016c7ff812f0262415c097805d00ae10c4820866123fd481e32a8268a40b18a433652038cba47ca900c5ad0975445688a90f70e0e43ea88ac7130e1644528ffc46308b641642a6870720c147f6217822300a600a28fdc4ff0b2112c631884b1089947e614982c090af219442b4dc99b92371c2c851f7a3ea2122401c837100547d643387aca3e71afc37d51f1863a0e6a8f7c15d07951ed6027834f03211d6e3ad87b4818f07c4063482b90b620aa8dbc0c3022d1e7e8db879ea3db46a46da46e5867e18dc36086e48f5308ec01447618f5217543b08840a3b7476c3cf51eb8d4a0bda8f4c4d50eba1e928aac8390ba9207e8aa881ea3cf19d435751e58cbe09a28f1c22504d547860b081b8a3bf056c0dc51dd89de17728edc879107147660bf81850051475e30286dea3ab0a4c17b51d38b5a149a8e8c65d239f10c422d51cd8862198422d51cb844a198413551c98b5213bc25b51c790021dd64308774903721e440d478990b61e22429c86110a5471635f86dca38734bc34b8c3ca38320a42b551bf8e2a1cc28dec8670ffd46ee3308268800f001c000861d0d1210fc4298861100146e63ca883a8ebb1d7440f47c590da1f128dbc87910d146d640188370f6546ce2d884bca3630f948be48298ffe219c41451af8fb6218c3cb51ad836207a28d5c7ff10ce21228d4c1ed03e2045a8d3c6cd07b61c7a8d2c37b083d468e32b86ae90ef21dc43c87d6a3430a4c179469585261a5411e82c2a33f17cc37b519d8e1a1c44835519ba0e21c4c84f51998bfe181435751978be617d43575195a25a21ca8c9c79310d246460fc872101921a048be518f8cae1bda8c6c737231744f4434518990f6461e4359176a30b0f9420f517787b245da8c1c3e523030e5c20f5139872644e28bfc22704520f2a8bdd17b082545f614982c6a2f744cc39c51798e2a0fb434b8732a2ef1694366871ea2eb458420947c18fe61e5643687948f034584208475f8ebe1e023a6c3e9052608e48b984af05850a463a687c1052145ce11c83e9058145c60b182148fb321b43ec516f886610d42c8516d861e0cda8b5c44b005145a619c9164a2cf07dc38f81690d9214a28b2c29307d20f2a8b1c5a503ed458643587f2a2bf169438f515d830e07aa8adc7ab22b321943db46b78e6e44cc20b46b58d6a17f435b411d81ee3eba08dc11b002e04728abc88308221fe63b087f890871d3442185f0a2ab217c43f51538e720b9443f87cd90be1f328a8c5c70e71453e20287408f9321e43e4514d82b600a28a5c1ed042d452627f852890d721b44355147841245163f8914390f21e7a8a0c209227f22043d3c83f0f4d44f643c88768ec721dc43f87630eba21a440f87210ade135a89dc39122730f8c20f513787d20b0a89ac415226721dc43c87f0a2630fcc1e982fd082a033c3fb912f83f244b63af879a883316dc2ea441788320e8420b512b8b320f4c0fb51298b760fd41035127815e07aa892c4850969448e33f83c50b21) (ReplayFast.packedGroup 6 0x10fa99dc43f0bce114a925d1ab257d484e92592be894f02fc2539212a61f4afc30b803d109246f422052f58c82114a96bc06326754b3e3218258a57f185c33352bb8c82114c95cd25109d50c8615283210ee14ac624a922ea42b48549365253a6da19341689214a483172c8a552298c9e479a912c1052562096290ac80f0f7e0962906c65b04cd48263c4800aa33b192c920519b8b324852891c1f1257121e632f86f690b7017442d486d8c86494a433c6130ccd21960f6934890c7191496b486180d64b3a069c3df01a5217e33a9228908b1c64891483fa33a466a41ec059267520de02e92da906b10bc95f483380d64bd2418c429257520be035930e905b05749064825843648223fdc715244908de10d82368463086c1184235843608d221dc427087510f6213843c8887109c2214255843a095222ac42908a9096610e825884af087412b4451885211420acc7fb02b11e763fd879c8fcf20fc3f34755907e1d523f7c83f10791d663f787588edf1fbc3b74483906e120a3abc8370ead203641b880c8173217c05c481790be205a3bfc85f0efd1f6e43187da8f0b21b43c2477190da1dc240ac86d10291fa643c87e88fbf21e43ef481190c220923b9c8670ee51d2e432874a8be321142f84573906a15ca3f5c8310ae51fa641685728fcf20cc2b94785905e15ca241c81109050eae3f583aa8f071fa41d547718fce0eaa0acc78502b11d563c1815881731dc405c400b8eaa002a3a9c75300151d2e3a5800a8eaf1d5c00547598eb2002a962c7250c5e4b129b6c64d00d61314229531180ca4c4296ec06b25b909ae112826aa547088c95142338c3e08ca936c06b24d903ce0f680f2a42710cc90947318e2a1cc290ec5c524394dae2029184896310bc258416783de059a14fc227053d099e1128266891710cc245424d84460932125c2230495091e11182468493088c1244263844a098a226c42f089919fe38c867e8e5f1c54397472d8e2a1cb218dc2290635142621a8508848b088c122421383da084a10cc1ed043108460f682108e671c54399515f87c2457a9b4c07b23c9482e03d920aa39701fc8e551798b6245e29b3c2ed0d694d9627f854ea6c7041c01453618bd21ab2968c27323750b2e0ad92d0858b0b141d882caa6b315cc1d5935910654d7e01e92bca6bb007c074535b8cea1a623cdc79b07564d6641f87eaa6af09cc9aac07104d3089432d8268a6a70c740c8535180e209cc8f247bf8fde1efa9a7c6570de9494e10e82d324a54d369258666a697007c08c52118b7248429a4c22504d608429a3d2c90ccd0996112865f04c9479611291e4a57b109c30b92bca67b10a499e534580fe4732950c15f0b21148629092a08883109c220425b843a096a96bc21d26220b7496b534382460222972c62f25c94d060288028a67f00bc0e9808aa67b14e422a52c7843a4b1a99dc64325b54ce605f8590a66f01e48e753358c2e4cce31e8666a66304bc04452ed8d7e18d4976532f8d7e4cb632f86f4a65719dc2c8532980a2488a993c675264b1c9434c484f8ede213c3335323909e1dba990c7ff01154c7e0aa81c90351152692f80848a8715242a1476d8eda0c2441b87d4a63b16b4294400980120412428c86710a11dde432877690b3218442c52ff8562187424c92fea6371edc1845319823e0b341845317803e047a3e7c21d0f9d1f9643c87e507554c561f48358a5b7087496d52cf8a724b3a989c627011d4c4632284d308a54b3e214864d259e4c3e1b092dca40f1afc37b51bb844a46ea297c225240d14ae29585770a5d4c060359300a61b0f94160530b8c5248fa8f9c65123e54c26326806b08520e1c2b192dd259f4b3c22a530788a64c16082877910154c0e328866c8f9f096418587b78f9e1eda3c5c8650f154c0632492cf24eb087493a52ff8ce21a2297ec34b031d4bee3158472a5f318043018028a5ef0b3408c52f588520dbc95d92dd259f4b3c40645438a861642979c05f0c914bc63928740a5df089413452ed8a460d2c37152eb843a017493ac64b24e9023e33a869c811b0234000808ea5d3109c0198440a5cf193c35952c3a5861a62972c6bf0e4a1b72971c7950f41495614d83ca8fff49543ff52e18066155a96fc21d0c960dbc12d52dd843a193412d520b8caa482a930c21d03960d84930808ca5b70b4412c52d9859a047a96bc80d259e0962324c4290c9214dc22a52d58a621be2969d1bd10114b461a58190a59f20dc3de52cb8cae4b2c8c752cd8cae1bfc965c6050d714b2691c8846a58f0b4c12c52c58d364b0e30286dc8aaf109c3108513088115562aa857f0aad4b0627f8552a57f1afc31a860ea57b1454220478f86de1e3a95dc6490a82115295cc049003e02f490683caa56f022c95ac8370ed94ace02081410df91e3e10e878ea5631eec3bcc8610ef14abe008800d03714ab600681ba90b7087412c925f01151e3e321806704b50d6e42d878e86af0d6c1d78356a55744fc10352a98b4e4a9e2e485dca37701fc8dd4fe9836217342a94c8f89de1b825fbcc05191e0f7c5fb4c0587aa0f3c1e88c048383075c0e98fda837b070400c81bc90e342c481f83311fd11b9e0ad818a8dc3169c2ee46a38dce17dc370469f8d4617d434f40d38b42034c90c8687057221c43e3c85f0f8d4a963a085e2a54718e412652a18a3a)) (q (ReplayFast.packedGroup 6 0xf6ca6e54f187f617040d386ef04160dd43f187a2a9df01dc17b54ed8a06059aa75c147058d53a6435871ea9cf1bac39b54e590d2469aa71c5c50202082aa70c2c129bf18cc12554dd866e1f6c437871ea9b70e5c04b81e8a9b308e4a6a94d78e4a0b0aa6ac23906a5534e1f29498a9a313fc2a854cf8d920d52a66c4f50bc5532e9ba84baa9930f8439054c780ee00a2a62c2bd07960c6ca61c5f728dd53061678372a97f01b408f54bd81ca0b1aa5dc59d234d52e63768374a96f0d2c351549b8de60c3ca4d54b587ce5262a42c409290952ce20191410e6d52c62e1847f103d52be0648681058d52b63558738a95705c40fb54a990f621ac8d354a797b21aac5d6481f8e72207c26b54a58cfa122a944d289083d528e2ce86cb0e3d5286365915ea93f462c38f549d8fce2202a4dc7ed0e7552662028420a92f1bcc39b5495a27a5242a49c5c329230ff4a47c6ed0e6d52362bf8524a91717242ef5489a8f61272a43c17903f552160879240a907169c2ef5481872e108aa3fc10f05ed51f612782f2a8f7205c3cc547981520522a3bc3db234e05c4439912d03ed51d62458590a8e70b0414b8698a8e318bc36f946f8c0a1a62122c04f048951b63168246a8d730c406b8d068f4b1dfc3d2546980ba1934045880708a9519e31293daa8cb076c94a4a31947a28d40808a30a8c718b43c1c0450491120602c812901090dae0e893d90f5a02320d1c21b08521d9c3b291f522b248e491a92dd08a6115415582a306d60d9c0d187830e9e120405c514d80ea4532a30c1350119517e3268258a8bb4f6c0979256a8b74ad4046545982ba0c6a98bc075262e070aa2bc031025e495ca1551ff811647fc04654558c86514e30c8666a65f4cbc3b354518066075ca27d3210aad5136017933f0ffe4af2a25c15114c54dfe28c937ea41b01dc90654498c0a1b8a16dc19f0e9d0b5e30c80310c8601643b3876523ea45644128235107a4b3c12d830f07ae0b5c16d87e50f860ae2a23c02f277551161958230a8871ef495a8088a883188c1988085287f1eb411a53ff809e4ffa9a9c62526a550f62e6914aa87718b491f54398c5209d491f543784e2092aa1ac6c1063550ce0248192a86301ec977542f809e18dc1a7824aa85b2c4c26f8b1ea85718649ed54298c72014c22654278ee250963f98412a847190401894218c325052a0fc0330115057e0af8508a83b18142fa86e2a837186431e93b727b54d0e0168059268550660ad83470321505e13691baa82b213c04447898f1208d2a09c48d087d50460eb808ca81f12ac93f540d8c2e501a9a3c63d09864d1aa05c62527755026312843f246a123415086fca80f110421f859b09f6501624f9403902e1faa297c2710a5d4b1e32392c6a8030ab406c53ff84f618b49fec34704954fee3238836a7eb0cb49fa53f9891a4fde312843ea7d7191c016812327d54fd63118234a69318949a453f38c8a00b409884c3249d4fc6242867e8f131e240bd53ef8a2a4ed29f6c64700ba04ac9f5c2dd27d3022492f8258a7cf01ec29753e58cc2099a9f1c02d02464f8602c9311100e021a9a3d34708a54f7e9dc843ea7bb01b40a080bb25ed4f6e01b82ad24694f6601e93d7865608d29eac06706c2096a9e9c63704954f462ba8552a79f0fa48be53cd830e45229e5c1ad02cd4f26038852ea78f18b412453c5880a44ea9dbd1f5276d4aee26292baa787169c29393c18afe17729dfc03f0c4a4eec19593bd900a1d6c11a53bb8a2a11029dcd1bd276f212433353b58c4a48d49d9d1b508814ec631c824aa75f0f9420f93ad87720b1a9d5c63904914ea603781df01614e9e02282448f6347d41c082348f131e243d853a586f607929d1c03f0c32199c42491bd23ea10fc91a848d05424aca9a9c03f088208d42859352a17f190c85f44bf80ba4cfa25cc4b90af212fa9d0d2f7273f007c0df52158c9a01ac16984c324294e2e01e938aa5ef1934035915925ee09629cec2ed271f196c8f1536382b64d8c94a520d85da4832925d24b25614d463208849108e46f491c922f09c2114a99ec069267902f615e867901794cee01c849509d2208c41091bd24724cea982c06526220b54982532fa37a10fa81ac29b0c1d3eae7d5903504e64d4481e938f0caa1c0c99750359f5640bc81a82770caa1c44997d205207540d681790350e121c3c81e932f20754e6e291844ca7330b54541429f8bfa1a6205ec0bd053d4e3e81a938f0e0e4d4481e5397880e108285bc5690abe2c727d5cfab205642dc81990bd2059471e30e80b500720ac406c91c7087d42de81590b708ce40c29cac52503214e368cb923ea16f4e3423890b720694e4e3279388a723124c917538fa06a1c4c817538d88c240c29c5c51508794e26313866ca70f18c4226538586961492929c659239d484e1b7853b177d480e2d38526a17b018c92950b78c861c1c38690b725ae456442392bf217942de85b9203216942fe90992d6a17b42fc90190bca70716a425a48358cea20d29c0c18102cd4ac601c92b0a6ff1884220537d833a11523a9c61710d904163a98104a44b0b44912537b880e08423bcca9307162a8a3a9c7790ea54de69698454a6ef149c2c384b6a6eb16042ee5373902220029b8c5cb0425430605a874ea173430438990b8a6df121c0634e5f9cba397c2c85349892a) (q (ReplayFast.packedGroup 6 0x4bfc72d80511baa47fc42ac1ef03da07140e381b91c051aee42a86bb1c49211601581d723fd1aee35d88551c9255f411987af0fa62fb40f881ed023e36ba35dcad907660f1416388f310aa3924abe857d0b0a163c2c58845005635ec698861f246a1eac8ac8d970d7635f44a8c05d258d1aee3388d7b0c3e00ac91a87af10a61a248fa88490f56086c009801507660f049998d930caa09d46c289511b12563c2138dc310861aec30786291b3e0d4c1968c029b8719142318d8c92a336146bd821b002600541d983c100a218ac6b883510c1e0cac35d895117d21aa44214d9787660f1416381f103da567c5c74ad99aee15f42c788f3008e12f41d983c5058e215472486712afa07c40f68ad90c3e08cc3d788530fa64bfc344958f17da56346dc4bed85aa04941844ad9808e07c40f68e5b09322fb45c982d5013e04546d8495982e62b6242ac8551c91253632a826690ab07c40f791fd11e6013c02283b3078a0b1c42a89591b1234c46b8861d129a35f4133863b0caa55e46c9495985622e6a42ac04f008a07c40f791fd0056256415888551a9e378c0978d971cea0b4c323805d06121edc12c4d9783e207bc8fe826d04e23adc76c81d10c7a219c99191fe90ab126430e92ff10aa25de401843e92b3013c02281f103de47f46c48d311ae218744a68d7d04e2364c31e9578929b0b4c323805d04b21ee48de944691e70ecc1e282c703de0eec0f89595129a088c11591fd2b2e256401488f312ee0ac4abf8d9b1afa0bcc6adc2d3130525de218857d0b1e12f41e283bb1b2e3cbc76e8ef71ab60bcc74182d301ae25da6adc645007209bc1388d5b1e3a04bc02f8d4781124c8c95f48f39c8a0ecc1e282c70afa163c0f881ef129a47f425e8223005225641159595077655fc17988f2929b56541d983c5058e07bc1dd81f11a8e5674abe894d05e608944b38028929b55f40f781f103da2534ad088f31e5e398c16982d5006e3a0c6e18225022a00a409095872b123c72479c94d03e207b408f81ef03e256141128029085e23caad0c94d03e207b46cd959f85aa047c6b7557dab3e55f46cb559d9a8e56541d983c5058e163c0f783bb0afa07c425e842f005208941798ea72b0a2534acf959d1b2d567e15682b11cc55616ac282d505a23a1aac2c58f0b0a15f42c58db305a63722753c1f103da047a6a3d59507660f14163858f03de0eec2be81f103da3a9c6c08eab1caa351c15984bd085e00a411282f31cde253416e811f1b69351e72a82b303de07c44ab849709323a8474c842f005208942358469050a24824accd811d4e0ecc1e282c70b1e07bc2be81f1044647f4acb8029097a3a6421884990c3a00e474e8959019e22ac21f80ad100a351c3b79584ab3b35f46b78d7b05a20abc4a6559783de07c4acb559b878a0eec919559983e207b408f91a9059a04849f455978492088c2fc8028ab2b07bc0f895930052562e300958aab27180c30486aeab230fd4209495783de07c44ab89590051563eac7849709263622ac7cd9109323b5a479c1ed12ba256447981011b7212646b74145828a46a2ac6c1450229562e30386aeab1310bc76e8625055a00e42188ef7124609dcac08d5aab0f22642188ef7104a248c3d980ad256a356cac2c05f0111560e9db8824ab03017ca2e557f8bf210c4217957f0562259aabfc1ef1b1236346bd861d049209b413782711b0a34c46c9803300be19043338849109a46f495a84410116142c0e281d1031a35c24a6c1ef03e225344a58028aafb0abc6bd557b824246a2abcc1f103de47f46c4802b008a013c6988d71261e199c28c884d1b3e4ad431b957703a236141368246aaef07c40f6808d0902048408b8d6e8ff716bc1f587fa848f0d24123556781ae07e2a3dc4df0b2a035c0fc947b2acd55d6318862f0a4955ce113822505e155c62cc94aa836f06d40db8028aadf16e42cc8784aadb13fc293554f869e553aab5c29905ed55a621784330969559e2ca9520a2a70a3407d9152aacb17fc2f986e2aac711ec2398653239d55862cc9554aabf17340d88212aabb17340d88214a2a70bfc20086ab22a5556e27185b72ab31664aaa9557a3721752aaac3dd019e07e2aa9c677091555460548150aa9f18dc12642f984ba0a0217ac2f907720bd2a86c5c12a1950162cd9404aa9b06cc0f4554b8d560b92aa4d1330e6d551e18794f0aa6f16aca9b55458b2e469aaa1c50702cd55062029180aa7f0f9c39e8420aa57171c20186f32a5554f603b8262a2a3100c8a8553b8e7e108aa67c169299d54e62029138a89318bca24869caa6f1cf48df553586961b7aa99c6ed061e1fb439b553185460ccaa97c07b23bd51663629458aa5b0f8ca4c552b834e1cec89f820aa3d703d48f543718ee21f841b855298b4e522aa93c30f07020cd2a92c6570d61548e1c98422a433168490c552188fe127aa8fc5c90bc11d5e3ab85f0aa3b02740a8551b87ee539e2df94e6aa331b248af551787ee1cdaa8ac8752941544e11c831506a1544689e950f8b725242a86c40329cd46362e084030dd64634a50550b89e616a42ee550981c2036c014550784720a02a82c4f301ca1a5ca6555038da25372a80c5c72921523e20887f1227a523aa7fd1610e4153f627994fb81ca054224dc47f093553e60b494f7832e078aa7ac30f29b953ce1278372a9bb) (ReplayFast.packedGroup 6 0x10bc42292e51b4e39b4a2b941b00ba4c2a422c1f103de47f42918f3d1b4e39b48b5802d108a50aa79ec7251e7945ae0f781ed038a07340e981b91b9d3d0e04691ff026a364279ec631085e07bc0f8869b0d3e18248b54f078afa162c75b8ee51dda3c1c7744e1f800a10dc389870d0e0e387c2be858b1a96358c6b58d671e0f18bc97286bf0e4a54d42934e1f800a38b43898f3d1c3e46f442492bf1c5a00143898f3d1c3e46f4424933500661c1c38684370afa162c31d86410c863c1c29292bd1e0639e435f88789e0f001495e8f069e7b00cc383870d0c2e1d9c95a91bd109a110499a855b1e7a18ec32086430066185c220850b1e0e10c47a14f3da56a213499a80330c2e1d9c8de84410a163cf43b29239265e4ccc7834f3d9e723cf49728f34a667196433a8431256a213499a876522b21d9c8de86171e860174938d27104b14cbe02f8454a57b4af47478f391b464e749a18dcca57b116c8f38d9b257a386a70fc0330c2e10dc9af84410aae142c7189385025e47fc04481c51c3e017474592fd1bad387e9c2812f0112017c8ff81cd038a07bc0f88225266609b470f8de700aa4cba70fc1ed1c3d4e166b88d9f0696063c0e281dd0116016c6ba533383da04bc8ff8089038a073402f93331c3f54bc0c7834b1c3d4cce8dd8de6a65f10c401453278066075c8ff95769e8700cc970843f088212342858f4323ce3cd27a1c62f26163ce49938f42a61718bc35f92e51e7a3a4c97fc67524c93c1e7818f0725ca3bfa97cc1ef0afa162c0c6938503154af60e691fea38f185c30c8e9900a63952797c725078a0ecc96286a31e3b090c1604ef780be398e0eb808a9bf307bc0f892f89bdf0f141dd81f103da193c32a8ddf85e6047a5c8c515179925664228232800b001471648f386562e42002c0051c89225e02d81c701091dd61d983c118462e4c0bc895917f20e541a846bb816a049406c400587660f1416388f3000a34f435d80471c6a15f42c78047097a0ac444b46bb8056163c2be8d31008e011402184bd1b1255f46bd8d710d76364c237958f1ae236242be858b0a4e145461146bb904a05ae3d98803257900160028d76800f017c0f881ed023e0bb456c8d7c800b001c479802b07660f14163812f000a1aec3ba805f02d6213c6e08ea705da39fc56cc64d2b31213e02f86130c8250520b5c05f085204bc01580b5109e2b6476c805300a239846f7821b04661eac3d9874b256a05ac0424ad9825e2b62427c6130c82213c9a1477580561dd409782b11de6377c3dc87d106120b347538dbb25ae4e3c73c4ddf8c26163c0f785850afa162c0f891bd23ea08cc72f91fd1da6214624c843e8eeb0ac42c7857d03e207b432c845d097a1dd46ef811f05da225c76c88511ce91dd609782b10eea0b341849343256a1f526efc2b11b72225e24c8c268eeb04bc02c8ad91db21dd416892cf24be4d0a3bac0591db239d4309826728ba396c13687131d6d1aee002812f0562020c479802b07660f14163858f0afa12ec35d84972b1e3c2c0299033043650ac3d587af0f661f4c95a8309059a3a9c0a58dbf00b21dd424046bb8b1e15f425d812f0562020c1d983c5058e1aea428c05d0c865662422c7b3256a47fa35dc15114e50016479802b0d76187c4229581005600123bac02b14e6225c24b958f019a01443a5816b1bd5001630f93db0f5e1dd409782b128ba001406c84972b1e117c77748458d76187c9ed87b3256a001c479802b03e207b4231945d2686017c02e8dbb1cc639e235dc12f056223cc01583b3078a0b1c2c781ef0afa162c0f886bb108a21448fe804f0c5a08fc13d84bd1bf2377c24c8eb71cea378c0e8805d010a1d948ac92751dd21afc29386e29bbf2fe477b8dd71bc6377c02e861d071a4cbc0424ef78afa162c0bc8527184537e62be858f097a0ecc2c587330a5a3bdc5fc8c2918461b440bc8df89def126475b8ee51bc60cbc60148518056394c02e812f05620ecc1e282c70b1e15f44288ef70976309a77bc4691cb6187421f8edd8ffe0222428c499092e396c2349032908b0ac41d983c5058e2e6a35dc00711e60ecc1e282c710a21aeca1d864f04ce0b341bd812f05620ecc1e088450ed24c2c3e98353060a0e2c5c846bb800e09c435d8e8383e207b4731c2ed023d1aee09782b1010623cc0158db10d7602d473187670ee6036424c84691cb5398e02c802b01112146428827104ea3962428c0070c9e21446cbc62d0cd92b6624c91c690a339648f28e6b28721c0c73346bb87660f14163858f0afa12ec0a59033092e29ca003c3c507761aec17b82cd11e60ecc16381f103da001c6cb802b15b221446988047008a3624abe8d7b0c3a0c2491a8dc3a3ea1f42428c2b106121f4442891f525fe08cc6e18053008e35026e1cd4f008a396a56cc58f0afa366c6af82b1008e12f477084991726027c53940078d760b34479802b000e55f456c861f246a1ebc3e98309078a0eecabd82f6800f0f141dd86bb05e60bdc47981f103da001c6cbc121022d001e02782cd0056001c0f881ef23fa365c044400783e207bc8fe8007011a365e3b38769237a1f4c18482b11b1235c430e9446800f016c0f881ef23fa07b40e28d97037219c46ba8e0b056212640034d9780be37d477d81d1282e3b1a56cc02b2afa35ec732812f06121f443ea8851256a)))) (q (q (ReplayFast.packedGroup 6 0x1545d38d551a622e7c00286270862163c0f7857d0b1607c46a186752836088c8fe8029096e353c027869d092a34dc11d85271721506e0028b9f1a8619d402a86270b1e0f141d9857d0582117c9f1c4b70d39350e5d38d4300aa2e7c71683c507760bcc6af82d308be3554698858f0afa12dc6a7849518c12e9e716805528762e7c00286270862163c1e281ef076615f40f893e31afa01745d384b7060a02243b29159258e506c6cd542780a237aa2a4c05d0a924b1a9f1ce2d00aa50ec5cf80050c4e10c42c783c503de0ecc2be81f1174e12dc9f1941b8cea1a741608223005208ec9c953e3805a10c40f781f11ace088c014804f27c6017404487670eca46f48ac92c71e223b846fa849527154f8e6b381f103de10c41118029009e39f473a8dd7092a4d243b391bd27154d260e9808c9acf00b46b38e7d1cea394c916d467236a4d226b3c02d00ba02243b3876523ea45649638e6528ce3b825d3c45f173f01544228e2d078a07bc1d981f11b26355c7858e7f005a04bc02e8b9f1db247f41608e61050a0ab452c814b28ba179cacc4b9f80ba04bc016849501121d9c3b291bd22b210fc2f3883704b255e46e04927805a0336a2192c680ab211472092631c5a00141e283b30776189c02a82c1019a34c46af892708c63544336827105e64ccc7538d34924f357c0f881ef23fa0f141dd86550ca619446fc8d4305e6013c1698d371ace35446a785850afa162c2a785270a2a14dc63440cd9c5a03341e2926307760bdc49386552b0a48b45d649279c5a0334a0d83c524c60eec17b81f103de0ecc02a82c123fa0c14111857d0b16118c91682672b0a249c0148243009e149c9ed805d173e02245d3876502f245646fa93fb1b514f6e6be8e871cf24ccc6d94927ab0a249a916d263019a38b4a0d83c507760bdc0f881ef076601541608223047609c4014958502922272912c2f31d4d0c1601680331b1103361d983c500aa0b04002862724c6033211fc655060903360f883c5077607b408f829105e501569318469019a08fc02a4b8f87660eec20f423f9c5a0f141dd84f1047e0bdca0d8b8f23af2a245538f3d85fa29e25c7ce2d28360f141dd82f707662a24ac2865504ce09d420f4247a3ae1a6a02ac00508d2033431392631c5a0f140f783bb0afa162c0f8869d0c0e18242fe8029048e2e3c336852504ea09ec17980551d4e506cac28f3d07220e5c0c74f3d800a1a045fa8c5b18ce318454483d109ea51ec63a4b8f800a091c0f881ef0c4e1a743038609005200ac23480cd24c638b41e283bb171e0a4417984631d4e506c912922d0ece1d948de923927b64b8479e53db9dfe3cd49888dcaa45b0224a08805f1d7548960468767237a48946c492e11b3d489691292e11dc23b4c9f18db8a44b3bfc79a93e31b952e3e002857d0766091c0f881ef0c4e1a743038609005200ac23480cd1c5a0f042c5805506a614940c781c5171e35ec72d8e6723fe34ee3ff92e0971f50e42318b8f28221d9c8fa93f51dca519c6cf424783e207bc00286270d3a181c3048029005617f434f8469019a498c71683c5077607b43928463048e3a9c1798291060a2e3c69d8116a2b719149274d3b824250447368da70ece47d4a338eec971f361475d8eb71cb2017c337c62528b90c1613a866c848f05242c280050d3e1c942be85df09ed03369318d5f1a6238b41e283bb019a350c17986471d4e34d405a812500c6489426984631aa103367169263000a189c69880cd0d3e1a6c2fe8d4f078a0eec123823f05ed091e246803904ce3a9c1388d351a8202d409282ad0c4a4f6c91680d8847f13c48d440cd9a9e357c31383c5077615f42c580cd0522350c17982d3047e09ec12393ff1ac634dc296851918d908fe31382911a860b4c6b587251a96088c6a7857d0b16358c182866f009e08fc69b852d0a320cbc622466f83de07c44c18028860b0ecc1e0946d2b2e013c1aa42918caa5622066cd5f0c4e3504ac7848d0d3a19bc0668d4122b60ab418282911ad50c162c2858b04ea4794a188d671a76154c29d8b968523352c39287111ac503366a08625055a086c2138d5f078a0eec0f68d4305e60b4c3239467166e2e3c3d587af05020344066915910861f4c1bd83050522095c18983f507a6509a8adcd410c7619543298d431aa20b4c035946722b60962ac7d4670c4a00e44bbc9770f65498eac79262ab2b00c40168d7aa4c700144228e2d1b26355c016812f1aae479c31d86590cb6498c73f80890eca5664aca559d809e553aacad159106e3702926c05f249a4bcaac7d2290009563611d866cab1309c43365587823e0522ac0c1c500b606e4707557fa2b220f2abdd24d265d55e61668ea6aaef3b4ca118e5aaa6b47f423a543b826a04bc6c85439825e35daa11c05f2845506e094812f1add4e3e0a891a8a70b01ac4365333816a0494982c4d326094c2e32b91e6a60f01949834e1f888e00a2422ce2d000a0f140f783b303e2387c4228d311a9e18c48fe82c11a82506c6af86750e1a358c6b587250d354af623b916b8cb2479a79ec1c503ae074c75b8de3009e4be2783c0510dcd21167168005078a07bc1d981f10e261c343838f0723fa0b0479e88451b3e399ca2b941b00ba016479a8e8b273a372a79ecda31cd6515ca0d805d00b23ce47478e831b9921160f881ef23fa) (q (ReplayFast.packedGroup 6 0xab4712432b878a0eec912400587660f1411882c1000a163c2be842f0bf2181c9f142319c7a07c40f791fd0b1e15f425b80071c5a35dc0f881ef0446011401491fd1c6a04cc24a88ab015a24d202ac1ef03e224844918028800f38b41e283bb03e207b402a8b91000e3554777943b24c63c4411882f31cfa047c169814b1b7e134c541423180aa001c6aa8b911dde017c2f58e2d2876364442286bb078a07bc1d981f1044a08c41609033088e09d475f832b005210bc3378ed68657017c1954447a0660ab4777822503de16142c581f1124600a4223920b23ca15647098f150a822e5a223d0331dde017c75f832b855a0224a2e87670c4a47d476b9445284d08c67168055108a2e4435d865524c60f141dd827104ce4e3c17b416f8c9a493a003c32b0bd605bc716884500aa2e4435d8005088e08c43b684951b1a001c3ba476d9da6017c26184c51dc236e433a864f0d660bb456c8e74846305bc19585eb088e38b402a943b091a21145c886bb000a163c1e281ef076616141dd857d0b1607c40f6842f23fa0b0498987750eda397c77d82ad12ae131c3e887d51b7647d495a811f04623d0c1798225005205c40288de68edb163c2c2857d0b1607c40f6805f098613147328dc9055a047c04482cd0ed91dd65d38d8c8bd707bc0f8959523fa0c12223c32b1722111c6c68e2d00aa50ec002924f0c7619148f38d9a888f0cac0b7848d1c5a211402a8b910d76001424a84471da61dd47168055065650ec1d983c50582088c0028e2d108a01545c886bb0c4e07bc0f88ab3140e052c0148def2b19111e0b7848d078a07bc1d981f123fa0b04a35432b82de1234716884500aa2e4435d8005078a07bc1d981f11a62354424a8d4f23fa0b046a09313055a357c2618c3082df0014716884500aa2e4435d81ef03e205bc698832b1a8247f46a792291aa200e409981f103da357c26186452666350c69a88231042047c8de8857059a4d8421f432b87660f1411582c102de34c471682ad000a211402a8b910d76163c0f781f1065634dc2239313246e17ac217805100524884490818d03260e5414044479aa207bc0f88d5f098630844ad895d268248da195c3b3078a08ac1608d311c5a0ab40998b911aa2211402a86bb077607c40f68169088e357c2618b9514ea0cac6ef814a888f0ecc1e2822b058234c471682ad000a211402a8b910d76189c2c781ef03e219d4989869b246e10bc91084470052257c28b8d6b0e4a358a4abc1f103da2fb418492d91b7505be7168055287621145c886bb02de255c6c64ba78986366a4abc05f03de07c44ab8d7b23fa0c146c480890ece1da48de8811087e350c2f38d9b249e001e26280071add255e02f8005078a0ecc1158031058202243b387650ed246f491c881127ee36246a18d9b262617ac6be936d0c9a56646b7416f9c5a211402a8b910d7600142c783c5076615f40168ba7045648b4160816f096e3b4c3bad31327e63b820b7c05502de38b45d383b3078a08ac160943b17223b3c5398957029601442248c230eea387c6f34ecf885e0ecc1e2822b058238b402a943b03de07c4223802902a2225270fc02d00be4fcca2e80890bce1d9c8fa82312b3205e46eb939d1be92e9e7168055108a2e4435d80050b1e0f141d985850afa162c70f82c11cbe017c016943b27e602247328765262648e491b85eb174d387e02a8b9103e207bc8fe84729b4f074c6eb4d578c4e352e32a866c9a87130c2744ba780be355a0b7cba70eca48e43b38e2d055a0a840168055000a21145c886bb1a86352c9f9816f1cca4c4c91b85eb1aaf394c9b6864d2b3236c22f5c42f03de07c41128e1e82df4fcc21491bd054200b42c781ef0afa07c48fe84b726263b8421f85eb0c423cd4ace816f1be9352e8de82ad054207bc0f88e5d23fa3b4c213843f0bd6188477f959d1bce05be065816e9a8738b402a943b108a2e4435d858f03de15f40f8805f00ba39e472e91fd04e212dca254ba79c5a0ab41508055287621145c886bb174e017c02e805b1cf2397470782712b2e482c0278ebb1bce07440464ba79c5a00b402a943b01111aee0f781f11b261aec1568ba682df46f43a7816f08791aee6c98d571e163bcca1d81ef03e21aec5d3d5351cc11aee5d3805f005a07c40f693f30112517479087670bce1dcc35d8dc12b32047c1768e7e974f017c01681ef03e207b424a8ed923fa3984156808928ba1da42f387d3249e131498c8dc0972321145c88e40973f09d49c94b9197222e7c13a91ba973f38b402a8ba72876163c2be845f096e2e445cf8da71d9e504478c876723ea3bb424a946717a609c47364b9f974e163c02a857d08be12dc0f881ef08622e441128029005638b4002858b173e36146c493270ece46f42ab8d9f0e4a3cbca3881890a4d2e7e5d3845f000a189c5c8866100aa38b45cf8ed71d7e4c9c3b391f528ce56248194b9f9c5a01545d3858f0afa117c25b81f103de10c45c88225005200ac33080051a863adc5cf8f430ece47d46a582712375352e1e283b30582396c34f93f50e4a3b926a1c495000a189c71683c5076619b413882c1184e1a7c15687251cb21c447334ba78b1e01542be845f096e00143138b910cc20f141d98d4b1ad61c443368d6304e21c94160869e973f075c75b432b9a6e0ecc1e082751a960d441958c029723) (ReplayFast.packedGroup 6 0x20cc6bd930b020535ee01680890eca456491c8d911c0a496496748339de6364c73f8e17005a193441980891e521d949129524906b020c23c41039aea35f44198da2810319bc08180811de636ec74e8d8d1c8a4d0c3b2915925ae39e40028057001a001c9c78d8d1b763bec9f593db05aa391431993430ed21f4c18482a1049209b43898eba810319bc0028057000e0204320883500f635ec0168089249e1d9491c8dc1267a36aa6e0c00500f639142698d91271e386a6c8c641267935ee3208d6f1aea4f8c495c76524724cf241ac641000a015c72283c507760bc441a802d1b0235bc6be883d10c61ef46cd880d0cea1154a9285371b4520d61dd83c505e2001402b80071c8a163c2c2857d0b1602243b29159106a36d46d992c71b9249346e68657253d20d60028057000e02243b2923922b20eec1e282f11c8a4c4441a8eab0cea54949268eb2906b4b5c35a93da8103001402b80071d46364c6e0802d01121d948ac80811c2e01ec73f821b8c9a20da040cea31b82364c002866f0106065c10d80808edb0b3494f421ba6663c8432d81a1a3ce3912081c66f000a015c00383c5077607b4933959501121d9c3b291f524721db42148835059a0bc403d825d02063a8c7308d931b82385c10d945d055a02d43a785e7164a068422a41038852001c00280572b2a02243b287772472190422a8d911b6235ec70180b5020606840d3892b0e95364600394228edb3bcc74e876d104a397241ac0051b22020c1428261000e015caca80890eca48e441a8f252846384a792d29f1c8920d60028083050a098403d800700ae565472280890eca48e43b391f500363a8c7308d931b82385ca33945d266620c476c86231e423ca441a8f249c2736c49888e649b973a746da8ea31d5618f46e3c4d3249d36460038083029229aa337c00500fe19bc1dd8079078a0bc402b8e4502d6364473f8e531cde515c6be4d91800a015c6c88eab1e423994a2b8d9a9b2356540028057000e510c3a9c647258e096416e8db48cdf0eec0028079078a01fc17880571c8a19bc0b5845d0ea63aac7378db527d636023a9cd911b8e37046d987531b7136469f18765256a45644268a87107a4fec7904a879cfe3a1c99a8e748cdf020c002807f077601e41e282f1000e052c9db807900fa01fc02b8a871b26385c6e08e7f0cde4822543c05700fe01f403c85ef03da372cac28a49150611645438d911b6636ac6e38d6f033600b42a44d91a7c6131c3b2957f1d0d17be6df8e131b2239f49f1802d016a0b442f74dcb8036391433a8633003a1964307807900fa01fc02b93e51b6636ac6b78643005a02243b292b522b221343c786671b9a185435f8dcaa7cb01fc9f1876522b24b5c71453e3a68635da9dbc3bb000a01e41e2807f05e239147378db51b023a8401693ed02d63aaa9cec6590d654e3e32d91e6a6c34f6c737531b80964c6a8f2c3c507760994a7791e4801300240d453598c6210bc0288ecf268211342548478a683148c3868e66a64f076c058531b8c660afc1245319895e49f2984d1a925cf050400252d9801a01040025263876615f434f869d0c5e1cba92bc1ef03e2181c3048028a45b077c95793a884031ffc99f41ff83fe08049ac5225859a48923c4c62306621e22912d15904b148260169343016a17be2f787649e870b440e583610902497c12a4f35819e252a797ca6f01ae2a4278cc04d095649f278ac3c5076607c407580ef00960b0a785c04901d13b3e0f781f1044a01fc0144ea78c4a00fc718d2572469387e2c7857d03e203bc074804d096917be10e877722b2096412a81030bde067c3a54def8c8650826efc2d11501370e2e382089b1301e47534d6b801a047a6b1d57d056639526afd373087d354603b811e9a8f351c76b4d4f9d423c449638e7c9a873bec6a0ce1b028a3a1a69bc5a5299134d675084c31d3934c68a28412974f257426384c51df52e5603f93e497231fcc2074ad98b4a1c824bbc4c71b3525762c785850afa162c6df8dc9098636ea4abc1ed148a163c1e28585077615f42c582f714ca296c0808db51b7e3724ac284c300fe36ea491c5c72a0244fc90f48aba85622666e1830891130b4c98d92c6888f48240bd416b8cb24a7a0a2c1cd0a7251a2003c0051c5a35dc092812f1b5e01b469e400582d6001c0028e2d1aee04940a2416b800e0014235816b015a029c71683c503de0ecc0f888890052088c160844711292226002800708ca11ac0b580af015a38b41e283b3111235dc71c8923058222ac06b8898924709bc13c8e29261238c2455ce252b1e38d20a2c1451b5d05ae00280071c5a0f141d9816b04460b0449088ab055a05141128d7d077655cc6b782d1124922ae1118d7b01ae033c49984f1111d05ae0038923008600ac4558e2d12ae35dc71a8dd102d650aa4abc0451c49248e0f781f1128e00a2455ce41000a11bc0034857892a563a422c6250fab25dc91a47d1a85618649db47759da6130c7704447888e35da3b6c58f0b0a15f42c58d8d055a397a35dce2905a63922337cdc105a239fa2a0ce5305a236c2118c67525cd015672992d71cc1001600283b3078a08c41608e3d000e38b42c7857d1aee150425b813300aa029c05085eb94c6035c52c4055826607bc0f880548a8304cc0f781f1008e01560148e25055a01540568894888f))) (q (ReplayFast.packedGroup 6 0xa846d18767256a47d44268825266a4afc6ea863f26fe36226d1c08900b236ba6c9c1ed100a1dbc044808d00b2016c0e292af1b5505d60ba82349b1339947358e671a8719d435f862f24c924ae0f68121026a04ac93d8db4924f13240068927024204d409591ec924f020426480490bd2249c044808d00ba369a493c0810992012c024804d002617a402a92b5109a249c495805d1bdd24ae95a884d0ece46f42188e451cea2a1c6eb86750cb24dfc95f8e8b0c7e18bc74786bf0c1d249e72d8e530c2e190c33344c98bd2015421880811c8a07bc0f88ecf0992123425989271b12364c04487670eca46f48ac8d43245e396c73a8223107a00a403c892a9b2707bc0f8805700ba00a41118e529b1302042f484c9124e01542188ecf1b263622493ce4503e2048409a80e9124e46d46a14d939c8a12cc2468767256a46f4426922f28aa39d2264c05508623b3c2f4808103e203c493e82a10242132441287b3256a3626044883580ba38a2264d27d024239140f880f1057e10c47678e551ca6017432180890eca4ad48ac884d107a4b3c95f84c88bd301542188081010639140f8802b006600c40178ecf020618c4259844d01e20afc9a08dd4899324ac1668d888207396c6f1863326360afc1268347050d015604080831c8a040c33a84c900aa00ac0198031005e17a426e84788eeb12cc71a45e99c8a07c46bd80f1057e396c6ea86312682113202ace4503e2368c41a8055024203ac98c80e91c060a8415f88050bd240ca02ac8351b4639140f88dc100be02243b391bd23ea380c0788055054220943ba8d929c0712349178d7a80ab017c044876522b21d9c8fa8e450cea020c2be858b03e203c415082bf104a1dd402a8e5b044a196c2178631089a1a649ac921b0a51370672281f11dde12bc98c814301e236ec15082bf00b2397404487ad104920d626e88349b47391433a800d009a01240258e031b4612340718dc1237a48bc7698d7b1cb6383e09a94229c07012c024800d054203846e091f5104a38926e0cdc103de07b43b388090112022c09481c51c72190422a8531235206ec6d481c71b5537060f881ed00be017402c8e791b760bb408a4da38096012402681ed01de04846d187670112023402f805b038a4abc7074da39c8a47d46d18de31cb6186411a869d066218bc7724da3a37a39143ba8de726fe3bfc317869c8eeb017c04492b5109a372a264ce4503e23a7402f84c90eea02243b391bd23ea249c6a180f1009a01248e38e991bb611049bf850b1d5e4b149314d43891a12cc9178e98924f391415082bf104a39523bac1f10ee9132602f8e4503e20484264802b006603ac2598e988993048472281f1099203ac074848d09660a8415f8e99245e395440285e98eb62092264c1210c820324026804b238e3a6472a84c901de0a8441287ab0f6648e4401845308aa10fc23f85bd09c25032264c04d1d32190472284af1d424d4495f41038102020c7228103024217a474e8eab00be249c01584c8924f07c40759319096611d2264c64101923914026804b238e3a6472a93471d4212bc07782a1104a1eac3d99239100613222f4c1211c8a163c2c2857d0b1604a409a85e9124e372478893191a6b00348d449278c8239144938d7b24fa03bc015804d00960a8472d86192b05249e320805f019200cc99a8849108e46f491c84c988a6115426784c9281917a67228efb1dde12bc98c8f1901de00ac0258ed30542397499a91f71049040e04081ef03da040c11285e91a8634d477d863d124e4cd442692b50112023402b9580924f39140f781f11da610bc0268029124e015ca104d359c8a07c402f8641249e02243b392b523ea21346d18dc11b963b8469a84b3104a373615080f09b97190495f4dc18c82013495f8ee09b47391426984c3266a508c6c9804d009655da6c9cd7b03e224ac07580f10286364615f90329af712bc2598ed69a87089472281ef03e200040158003006600c40178d35124e4c144958077005210bcabb8de3057e553c0788ee5095e18549a38ed6924f163c2c2857d0b1607c472f89271da534d60f88ee1124e3992495c1f11b72249c6d845e98206020472281f11d3a3aac32085e91b961dd6015892a8bd33a7411280770bd2493c69a866f828646a22f4c1ef03e200ac0198029085e3a62081c0811c8a0f141dd81f105e6040c02e86430bd23a7475588631b6a19bc3ba924f125700cc0188e991caa249e2598833857e03c23bac1ed1a6a050c08d466f80ba003401595988bd3040c0408e490c86017472281f105a64b1c43688890f761ef42f486170542216495a86ad011200ac07884af09661dd476b41038102020c72281f11cf23a1c02f94231ca618cc98d82bf00960a1c12680f1069212bc7458e7d0c2a4d1a040c005000e015c337808100ee01d44198927020635f473c8e05005a19044958088820700140408077106619bc493807500ae001c3218d43060a00b40178d811b1a35d40818d9b1ae24e1493086151b0a4bb46cf4d43800a01d402b800701121d948ac92cf1a860b4c74e81451c0d350e002807700ea350a493c00500ae001c7518d931cfe249c79048338102391433a800500ea01dc3378057000e20cc6bd8d8d1cf2383c01680890eca4564967878f059a54947814d7b800e001402b866f010201dc03a8e450cea) (q (ReplayFast.packedGroup 6 0x3894722808f020600cc0f882bf0eea03c20d0c031006607c423483051cb612bc419410380be023c02a8e4503e20f040d0810308d212bc98c814301e2048415082bf01121d9491c8e131d4e36e49888ee0820706841e0805f089e38b404780551c8a040c1b584cf0eb602243b292391c2617a44ae8ba726223c422f4c05f01121d9c8de8e4503e2493c41b8645054203c424684b327ee3b82267ce4506d6089406481ef03e207b403b927b00520484217866f00be02243b292390ece46f47888ed7206619149fb8625249e115423f84cf280d0dae138931a8207017c1e283bb03da0bcc081811b024202243b2915906d5040e2f4844f0eb6493c4ae8ba7020639f23adc1350eb5068602a864f0341215634b80e8908b007493743c19c8a015491483c09003193c33a83c5077648cc9c9864f0cea48c400243c180be001c0448765247245640028e2d1c8a015431388010782195403d88450bce19146cd945d2b12384a422c05f01121d9491c924f08aa211429c8e1a908b134c29c8daa9003017c00380890eca48e48ac800500ee01d42f4845510024b1c29c8e049003001403b80751a8117a6322864d1d0d0f0622793612b0a517a1b5ce49258e38a2195ce4503e203ac074848d05420afc4228e5484cf12346e6408f9c5a0034002804b009201340158055078a0eec047832b0caa0f0440082f704ce09d41b5805f10aa17a40e88897011620f43b292391c25225e7708db902524f822f4c00d000a01240158df50bd236a43228dc690ab3b1c6db863f8c8a18fa41ec30b03a24adc3d9436b9da6379c72e8dbb1d761894094836a906f1d9c3b291f52472114c2f38645246a3992400c00d000a020c026808f100207b493d4801828611ca337ce490c97130c8ad43c180aa0cac32a81a086570f040478e4500aa48a40068e7900563a1c19586451b6618fe0948dc68783023c00680551c8a093c02e9229065656141e0876522b24b1c12c864d1df50f060068005009200ac044808b03a617a2081c05d049e04a4044876522b248e49638d4f26da3bea047c00d000a0154047846300ba194c0258049009a00ac009800d002a39143138103078237546f5813501123a9c3b38765054246f48ac93f7258e12349898df48783017499f87670eca46f48ac92c7288e012c72285e70c4a09643b68e64820701747228de31cb63b5c0e98135267e1524a2087651dc23b948ac86750c1e1afc774864b106e56646dc408f80aa118c71480550ca60034002804b009201347228103026a023c0bac2752711040e02a800d000a012c714804d0056040c0ba81d3011a1d9c8de91f507823adca058e5887830034002804d0092012c1d983c106a2162c2be85270056391431f8e5b26fe4e2c733848d1cda1c94a38463f9c8a0c2ca2293f505423b949628eec899318941b5430b8c4a4f6216bc17902e628da0bac58b001a39142c2827524162e7c8f285532399040e006800500923742047ced71bd640cc9df8ebe80ab01547204081a37a504c07840558102020c72281f100aa10c4185808f005600cc018802f1d9e35ec08180f108ba3642047c30b00aa0204722817505ae132433782d71c8a35ec2188ecf1d060134024804b1b723a646f18e5b00b204a404481d30ece51048fa808f1dc913260408055061605d416b843109923b3c026804900963a6444b8121025246a46dc44c981020154185817505ae07bc0f884c923fa11748198f111d4239f430c8800899339d431f805d1d3236e409480891d32561442a42d79c8a35ec06481f1001a015c03f807901e249f441e82bf0242117472d80891cea0b5c6dc4175861601540408e45078a0eec0f8843702ea1324006805700f20bc441e84af02d64c64078812105420afc0448ea71caa150442a483d9d4220f473e44c982ea0c2c02a80811c8a1324337c66f1cfa0174495466f878a0eec0b5866f05e124ae321892a907b36fc0949443107924ae72283c5077605acacc82f0899305d430b8437061601542188081099239bc750805d12560124a268dda9257391425781ef03e24c6401480f10242088c1508ea71ca9132631f95850992016442a89278252022242ac765256a456442692cf150d13266d984c910030174436463f81ea46a42648121028618f473e805d1a8d05d618580550862020403f8ecf009205d40908e2d025218fc8d48da88c7f18fc03f8129099218f428a930e8c7f10c4767804b009201fc74185e90c7e3a843adc1291b7d18fe0908e45095e03bc150863f00b2513231fd3ef1b6117a66ed81291b5105d6040805508623b3c02580490cc2185c72281750bd24cd48f38df48bd34d243b391bd26bd023e412862f0542023a264c58f0b0a15f42c58dc90cde3c42185c055010217a4264800d009a01240258927125638b46a18e83112e185c0ba9335257e39946fa863f06d63ce4763928d059a4d7c40088050fa61dbc3ad830b011a08d420681c523e105d600681ed109221348de91f5256a1104044808d00b607140ba92af1b9d05d60ba8854912f07b472d8de30c323b8431e8667109a4ad40468897038a4abc7054d43801a0134495804b009210c47228d891cb6378c6dc861900b202243b392b523ea213411a8667066218fc31e8ee51dd2350c7704d89801a24ac025804909ba10c40418e451b2648bc246814f01de) (ReplayFast.packedGroup 6 0x48b26d4c5c322a5369e2e394b29b470f64a554d9f805a47fa6cdc3e929a9364e01e93ba80c7018c96d44838856120a54dc3dd153529a62e38a6892ef0ff44bb483787c220da6c8c03f27ed3636035945e9b1300f49bf4d8583ba54ba6bec06f28c935ee31694369aef101c9204d7589a6191416a86710d5935c638391048fab18cc3ea477586821dd22f4c6350bd135be2188ece9acf014c9d54d4f87ce54da6a3c27d28c5350e02992a29a831c5425484a124ba46fa5cfc403228644f45cf4ba7880e55725cfc5c714d2081c37481970aa52a6e2d19566950f172c2ef4a838b46104c3e0956694d3100c39b4a5b87c216943ca886b03ee533c8af4a3787d6061c36c835492ef16fca4b493b8b7e0fdc3759549127525761e88303081d255e2cf955486cb171c8a1913d040e0d9439b48358b4620d249dc38f082d24ae1dc83ad0585111e05a8035088d22b62e0819b040d22a69078736913711fc2cd8572912f0efc1d782390585224e17982f70176531a431c3d5294520de2d281f88e631a5c398483581a207e2419c239051120061f882fd051a103c1d5835d05bd1f5602582bf04991eee31792fe86f300cc30b864106f2022c3b38765237a48e4220855b265d0de632080330c2e159c2b1937908810dde1bc83a506ed08162e291e904091dd60ae94348eb7017496745efa37a47d49a945e980a24e6a2a0c03f0c4a1102195c62f25850c166bb81231b5d0a46198823484cf4d3412c408f80ea047a02ac055011e34f2081c3970501023e0478103028f01b49734103811e4b647228095000a051c96c81ef03e202b4081802908620c12081c3bb044a55cc4928e291b5e0b44716408fa5b239140f781f1020600140a3927d01d217bc24684b305420cac1488225005210c4047930904ee099c4494291820600140f6927b0206001496c8e450bde49f4259832b03e203a4150848d028e0f140f783bb05e2099c14885411136227401442919c8a4b640818005028e17bc93e848d096607c407482a10656099c0f785e9086222f401442678522133c1334103a5b239142c2858b00e601c404d809900da01bc2a8875b000e040c93e85ef096617a47d5475b87760f1417881ed14b628cc5228a690336381c70282d11b5517a60f880e9054249f42468e450bde0cac26785e8811f49f472281f101d21a3c150848d0bde0cac0478e611db2133e31284ce8783189401f83c08ea7039434c466f833237fa2f7c1f1057e03a22f4ced31dae39d485e8db8811f07c4075848d01d20a840f78df9011e00a42f48617099e23048d482668bd323048d48290811f46a404744cf807e1f52195ce551d3200fc195408f844a0eec0f695732b36023c4bc88ad120e561407b8db4811f2e9c4ae808f1dde3c44035886287834dfc19893bc860b24ec71e8e39098a36ba16dc64d00d6456493842919dae04b46dc4267a06604b46d84147828e4c620d0c03f0c4a48d2081c1212632001a047ce7d1b66131c743405580aa0b6c2318e4500aa023c16d81a108d2040c7168ed304ce0014003805701121d948ac85e90b0a040c2be858f0b16391402a808f05b611a476982671b1a38b40d08007000a015c044876723ea519c72f876522b2189c4008efb0ea60a4473c42679c8a07c42579319028603c40908dbb057e01641338e5c85b7040c16d8e3884cf00c40448767237a07c4753826727ed0b6e16d808f00aa10c4767845f099e0c148d48121106a38d42188ecf03e207bc0148223078200cc0448767237a56642f3843f091a03c41508ea71c490f061e08e74860b10c40478ecf060a017402c8db2860b0eec218808f1d9e0f141788e2d03e207bc26780290446495c16d805508be194c3598304878307c472983c104ce3a9a267c2db00aa391422f8431011e3b3c71683c5077607c402b807d00f21d6c17884cf2b0a0c1498d82bf04f603c4246866f006602243b38765237a456421e843f0bde142c2f392c504b23a4a337ce0b1cea3b8475b864724c117be019843f0bce188412c8e8a899f194c94f43058eb6133c1828ed71a9e00cca2144cf83e2399477080311d4e0224150876701e246f49fc430583e20c1415080f1091a0f0496387bb0f7a204495a84e90112131c0198db88783394c73a80311dba4fda182c8891ca63a9c73a42db820638b40478e4500aa020c1e283bb000a001c00e84cf07820c14767807908be0b6c178814b24ce4c4cac28d67150625dc6b74305811e38b40818005000e133c02b8e4500aa020c6c6802d01121d948ac83050bd301dc73c92c724523bea182c007078a0eec6dd814b10023bec5d382f727310b6e0478e2d0206001400384cf0782015c00e805501060f141dd8ecf00fa01e422f82f102960c1404487670eea0b6c6be8d751ade3d0c6c242db83da17a473a8e051b66109c24a80b51152293c16d8a9a8bd319bc2f48e0b0bde36aa3bac005000e391413d939312ad19be75b8db70bdf12546ef45e986c23d0c6dc84951535133e02b801d1dde3b3c03e80790bdd0f0691b848d000a015c00381031c5a0154722845f1b1a00b404487650ed24564408922900ae3bec96384e91cf201dc5d34103811e01540f78103005a00bc1e095951ae24ffc6c285e903260d3c26745e980aa0f04081802d005e35c4182959527fe361429184cf8e22367a1e0c1030062))))) (q (q (q (ReplayFast.packedGroup 6 0x5084709543b87a63424a1cc7c10825384ea138e13286f2b4c36c940b07a62b9e68487950fe6105c20a83f315cd509ea038cfca847012494254218e62501c3a354138b3e504a684c3d32842167c684481f8b86207aa10c3d31a1207dc41a81731611506e2cf83d3282705cc0fb540da3e233a2a05d40712c633f219fc3bf067e0b0aa03c3e915a62f8c1c8841f07220fa41db83b929b2108a9fdc71507d2385c161857d06921cca9fcc44d2852013416053f79b4e1bb466a534187d2090c9a053598ca24d6437b53e381a207d2777cb6f196a1bb47778da6a2d30f8441a4ad3a2d22b4c67e52ab81f633a2877c6eb1b4d3f461f0916295a73f44203953b07260e445694fd1a2d24f8c67e4f738806171c9559150999f1bac6674b339fa243bc0948f7295a72ccc56989231781456e1f0915aa7df03248e353ed90ea1c8a9f5c21500ea452a9f3c869227a25da9f2d0411f5e0b7482e53e387d24f6e39f8420a7b30b4c855479f808202c238ec79f0e394efe36e8352a77701bc0dc53b7a44e4a4416353b58dda369a9d5c3bf05814e6e35590aaa6f301b49bc80b0a70b194437b537f87c2458c3ce9514a6f3003c08a536d8b82100c4bb81a725554d8620094e6a6b317dc33653558d56346a9a8c6ed21654d2603781bea20b0f848825343870e2c0a9a0c04105814c66203841ea6230bdc9aa82f0a61301c497753059716335c3768da701f23472976c071251945a62069168a5cf10248b252db83320dd290fc5c7243d4b662d084970e4145a68688ec717c6384c697829322e61a041ea9168a59f0fc41c18412a4c705a493152c387a6105295dc3d50e3d4ade5a2875f17e54a8e3768c5092c7258c7249266a4e31ba45344963a4ce258c7638be31c260a4c340869707a645cc68780c9106a168c3cc881724df381468d4ccb83f215b42cf87370dda332a933c74720c5498e06481f287530ea439a4fcd9f9a07e2632c5c318c949860d881e4a4bb061c1ab525784720b124b1c96307a6335c1fb83850dda104c3f8913d0e6e170c68e523789c2346a101c0f7040548ce76c8956a4630faca6c522d9db220d2912d2e3106948268b78194a4031d1c83a51ff987a255c69251fd8db2386a8fbc3d31069258e4b1839517c547c62e194aca3d72f04a498bd6a36b013429350fd80da01d40f14fcd8ada1cda7b5c3f51ca53c866f788829ccf399c6064edda37615526f3c1b308b215526f1ce53185d258e8da8f211bce46d47908303181a0fdc1ea8de321fa46d476e8f21060620dc092812f12c539f62bb85870979258e606896112c61c6c3a183851f9a39f47b591eb01463ada790c3f707aa10543f987950fe244f479494931e4147b63ca83031e85378e3ca87f31bc5379e1818de6a3d7061c18a8f24a3d308ac1ab51e584523a8a8dad0fd05260f548da871b21a140961fb9024a39b45448f58dc2a2b716948ad51c7a25a20da8dacbe31c2645cc34091698b4a03248adc721232a20da8a9c681279d4416435879507d2169452d88370e420efca5750fd8e363b1c868c74520c540d638c82970795080e8a187c904061f92733d50116891d7e2e38e66827b1d7c09e502590d221d47d5c3651bdd3b7638d87431dba41d27a1c7f308293cf66eb8b449e73375c5f94f299bae3032792c1ab29d93c866eb8c2e9e3303249004f11861a1f921d4c3a905b20dca781c86b0e413bfe0f7831522c93bee2d283e11dda07da75bc1131d6d3bce868902506c243f2777c0f919d13bb68ca915e9dd31f1c3cc4ee5906a32f2743d14b0176397a741cb63198a17145b18e870411379e74183d5181a30bc5a283850b8a104c8a28de69dc30e3c1c28af89dbb0e145e04ed98f82105276bc44509713b4e1ab8d670a55379e5a28de7185d3b3e33a82c295cf0e3c5734ec7860231d275fc3bf07620f147454ebb877e0ec41a94eb7822200a2759c21522e206fa757d0750e26428a755ca21144a183a751c3150051376e2d684451bb61492101c2df06ce080a74ece9d0f253a861ef85a51bae46543904e9da286082274cc7f30f2a375a749c1871c351d7e3af87f69c3f0bcc73c82f6897715f42c78e1f09753a3e026847a9d1745fc81a83ca9d0f331407c8b629d070fd41f88b629cff0c041818bf29cdf0fcc7374e7d87aa303461a83f122ea218a6f3c3f51bcd39e603b92ee9ceb1f0420b40d38606034a737c3f118a139b60988f7e9cd70c5c1e54e6781ee0822732cfb90e0e3f02684c8351a11398e2fb85f30df5373e6e783589c2f0fa470b4e619cc2319407c8b5097a320d45e84e6181ee03ec5bf4e5f842a452c03a81189cbb01342264e5b89ee426272cc07104c5395614983e900aa45a41604e5381f217141044e49860630f270dc4450a55385e161833986720f2a709c3e906022f8c63a8e0b84723732703c38f20e9381627095209c070a5c9f84df587e245d26f7c7f9082537ae8af81690d9214aa6f3c0f90411378e1c2841281a70f5490c80d310ea0e9c3fc84149bbf069c2e08206912f0fa411c889706b1376e2c384b49baf1694aaa4dd5852644da6e7c3bf0591373614982c29b9300eca204d418b6235026e3c12d2575370632188669b7f01747314959806e25626ddc5ab2a0936e601f93b49b6f19043334db584e24f9a6d9c05d24c10a4631182909b630c0479e4dab84e6) (ReplayFast.packedGroup 6 0x4a7256fcb991dda3c4409b8c01181a0c3c2d286cd07022b7ca6e8169224d552e1fe86f3250e25da3acc16d02ee1d62788c1372a6a3c42a11c38d07022be2776c37b072e2b7c09b8eed1e2332047888c969ddb0dec1cb953515bd091e317824695bf04dc6068c0115be0f64aa58171061e1b34a6c4b999dda2e625ebd42317ad566e319959aab4b0a4c8be95a385865686025959f8c5a092aacdc045049556668bb8b56ab2f20dc9718dc2874f0a4c8c8887b0f424732173c13718022d5c6eb84030f26450c7298c9685c70b9c1d382e2ab2b1e7443a91a6ab1f45dc8c594e6ab1b18a433685ff0dbd562631682c4ab0b50dc2c39220ab031e7443a9176aaff1e544359163065e457aaa5c5a52a953bb65f28137176a1b34776557987b2167c0bc81f6aa0716940bc9502aaef54d460d55738fe6559e1f88412a3230f842d2879510d646428e6c4032399553e187887b10fa1f643f1833703920dd2aa5cda31bae2b7aa9bc0430315377e1fd8ddeaa6b1b34730552f8be61b7a8c9c3e10b4a464aa90c5a529525402a8cd27f058154560b0831aaa0b1e540fb53b180a64ec2a77c7db0f4553b631486dea9b346bc19b54d58022006405853ed8b4a0f849f68836a99f0b1c16194c980964f4a73fc4650aa1225e2c084b6826f04dc44b8e4924cd04de73f8136999f1bb466754c782563d4aa59c7c30fe12dfea808b7e8d6f0fc437685c30d6d52be006818ca95b0bc417b94abab164992a4bc2f705e601dc93d5237a46e343a1b2c3fd06ca1e4aa4ac5c70806081aa3dc3eb0db216bc399547188060d926e1c4031b854d0e9a18cfea8db112c0c491d2a8c716b425e85870a593b8677094629e23375c7888792a4ab49540228350a6870c0c8684e999d321d5a770cee1268551ae31486dd28cb17fc33654639dc232d209bc13728bf0f8c93954558d0e343aa25c45708f1511657c9493162139267248cfca8871a9407a82f4a88313fca1bc44523a5501e317869aa557089c11282f2a283454420185c7228149561a88957049148ce319869aa3f71c6492a51e989fe16b422285249e7b09a403d82f09e730fec729436987fa171c5348369040d3c462e194949cd71c5c7354eed9cc22f92134c2f704d20bc2774c5ad23f5381e0068118826f3ba43a38897026e381c8314ee9826e39fe1c88be29c0f2b4c1c8825299d31afc8cf86dc9997141c2c849e587a210524f1c9e313ca00a2573d073174e1be24e6c8692945255e1a8863706a9094e73f825318b11f26141828900e2478a353c4031ca50ae6021818c84a70c0417f8c1a826f094c1f58137112e31d47338eed07ba033c14682b912ae1a9a3e3c8810f4e22b23e1d13d14d1094e09b88970f8e49bc1298e7f0f86225c61f828d05721f24a118d1c8f8f169412987c32262094c3e188971cfe0fcc1e9875715ce1fc23e1c8971cfe0f4c63b8f390f2a1fcc3abc3f70829094e44b831d04a633fc62c8c1b07c2033c4e68dd684a704dc44b83e318ea399c1298c3f24de0f7414686a705720c343e18cd684a731d41f181370f8e3bb2128c25304a21d5a4b1c07503711f0e1fc87e485730f743c987c303e60ae415a46a787ba0d4c1aa822b02d21a9a4abc30d08021f921d4c3f9227a1f7c1d487e48f8f0a3406783dd112e399c6eb87930f321f1c15a822b19aa0d4c1fc8f10900319548f146a79dd207ca15cc16923d1080e03680b0826f0ae436c8203112e0c74353880112ae332c4b180cf07ba2c0c67881372825332e35380fb19d2258e1f980cf1dc2332a4abc0cf07ba1b6418e896319e2255c4e6d2ab026d200644b86a7183630d44b183d31cfe0fcc56f84150f82504a353cc5917e631ac1e98e7f07ee48ca172d16108290ae610194370d92225ca2094071e7a033c1ee831d026e375c5908cff0e86381a09bc401051a0bfc3c987990f2a44b43e487e50efe1f1c3f982e505be088409b82b9056a1aa4353805d0c3e00c411a87ab22b2096c1898801139a210a79ec8970d92080ca03944101f63cf2a20cc1b187e2fcc1e98e7f07e61054a1dd16122bd50de44b896319fe306c6eb87930f92306c62c82ff051a509e6749423880203ecaa5542189263642951d2a30e6d4ade2d684b4a3ff05cc9bf4f3d9cc23472684c65d0ded2b9e89e91f1185d080e1f1931904062b9c36c889708022e24684879323fd2b9e77686d918d6255c3c9914316a2100c5734eed912e30f2101c3e32632080a763d12d11011d463a8808a9ccf0bfc61e4e619dda375a101d4210d92225c2008ec71cc2399c95b8f3d07be0a3417f820310d2546295bd3b517153ba677482b49ccf4adc3d388811ccd50863648897280d502e2039138a7db1e749f6540798ee3bb479c4f3d9dda3cf2937c0cf187d3ca62c4857b0a4d3b1e66b8f2916c6384e3c984011a13450c3af4ae79cc2370a569cbab05fe2e6244bcad3280e495c5698ae7112e1a045f183e9052608e416080c9284e384c8bc940b1a121e6440b8d0f0b4649ba573cad3280e495ca138ad31d8e0f4c709917928162b9a92bc7470ff5225e0908be31c262b4c8bc823907d2225ca1192569c272b4c38a94211c261a0402a87250d2e1b64a03940b19fa3b8483a833d22ca0fbca1d542195a6384c34b940719fa3b1ca1b4ccb87a6104c3f887f3227a1e546654e1395a60fa45f182391b9a)) (q (ReplayFast.packedGroup 6 0xf2c090927f09ee48dc360804d009240cc7f9910d0e5e446428c85af16111a5624f87ed0812094c1498af91b9a28a46e68137139e07b4204874314420a4c4ae8cd50d2a039c3478eb70fbe21dc30791a10cae4d4257cc2530fda127c3a1840905262be48ea82f104de46648c78cd50dda2cca57cc253047604dc3f6849f024207b42048a21139e0a4c57c8eb723421f7c588d18f093e1d0c9a88cd484bf475412f82f096130cc464e4a29a3aa0bc433a825f84be1aba4e7c997139e28a44d883d907ee46441be942495f3044c088840903da0a4c11e823b01d600a43ef887695a7418c7e181291ecd257620481ed024249fc27b9237002208ec78d94c51b9921de149825f05da183c34793f08fbf1c5c18c83ca8fbb182c013831a8e6b007c00880ea8ae3007c075449f8fda094c24f83e52932101409b873f19520a4c1ec85710e6a1e6c3c982e71dc91e6e8a1913d23991cd61ec8b6316f20ff418783810dda20d43c9913d0fbe1cd41b986a5049e46822b8c3d90d2e45e48be8dcd0d920324115833505ce335219ac3d916c60ff418783810dda0cd43eb87dd227a44b47e6449f826e32a409b82530fda325c1f281ed080a0a4c38a83cb198a0c34aa083d92846127c41a879b1dca2c2437680c907fa05c46d182c10ada08ac39b88770665127e09b82530fda325c1f281ed080a0a4c38a83cb198a0c343cb87db0f32205c3c9913d07ca5504a1183d912ba48dca498d05162203440b8849f06661a041158dcc893f0ff468285a30dda127c2b8873692bb1e5c3ed8799102e508c1ec8cbd15f203440b8833304563734340895c8d831b04a1a94ad002249fa396cdcd0e5a46fc11e86c115a533161f281ed080a0a4c38a83cb061a1a5c8bc917d1b9a1b24064822b19520f94aa083d9198a1f5c3ee913d225a07cc0b89444998b0f6420291a50669325e09b8cc519560f948c9913d192e524c6404cc587ca550466283d91a5e4c1458f4cc587ca55043c9913d198a170ca489200998b4c6468e4c658e7e534a581c3cf1d311fb663a87ed01ee4fda3f6cb892546094c58181370fda31946238c8106023812632cadf079e3314628837d0dda559c3f8913d18ca545a662c3cf060210543f8913d23e20f3c1c58cc519ef0c3c1d447ed87da2b7c09b8c59191632d41ec830f07020ea43c987d7106a338434b91790d920cd411582c305161fb4a064b03a54604dc5818cf729ba311a67bd2a316060c0409b8cf7190238161c28e0499ef4a8c56f8cf716072c0c62c553181820b1aa79c30120c548b618083d32459537663b916387a6448a67bc30107a610543f987f1227a47c443591771a392c0e09b8c8b19fe0f648bb85a529b221a44398cf1227a44b49b0883522c6368c67b8ce102d22c0c27f85ad0a52149c94c8fe8a9b355e48ca94ba9bdf0f846f7547d871250e46d14def90f6220c5738dee8507088c1128282a1d71ad48754b21964232a2951cbe3026e4a8c65444d788fe138426b52a384a60f948c092a3284651f409086b5246e13dc9aa9092a8fb2b7c12991790d920f6463a8cd5163e346c376954f23e151de0bc94d8a6ab4d5463a5427831e05cc7ed535d808203aa951c73f254546062039180a6870674aa553198b4a51dc588530582e2458a194c8690f260f648b1832922bd4a8e129926f880e0f9421043a98dda0ea2900ccd715f23c462d294769d330fdc5cc4c1b8fe244f4a7342e78dda0b9a129cc3d04a61d1c60d4e6785521f92724c64d10b5381635b8c969bc70e6c9004c2f89ee3e1a60dc2531c92418a5f9c38b16dd2c8667e8389163d0b9e1fe8381061e171c5348da72a6621f407a828b0fc653cc178425397c60b9c129813719520f9caa080cf07ba2c8458f8171071a07cc3c987970fb6335418794dc9643101406783e7083e0f9c38a8121072e3dfc5908fd902e22c7a4aeccbd198a1f2e2d18e048f3720d40f981711611094e61e82531cce31d2129c1371952094c63a42b58ca6183a129c28d04a6100415a87a10ebe2e22129c1370f36094c3e58c0117e6306c1ec83f3185e2574a3e840e92bb1fc489e83f323e11f2e3cd87cb18b204dc623838b07ee25743f887f3227a1e54aaa856d25452f5e05781e68f971f2c09b8f108f971e6c12984010f960a3415a87f307ba2f5a3e5c79b04a60a3420082b50f96509a606c38519012f5e1c5840e856b033c15a4bab80924d74a19479b8f3630f25a2c6bf2aca1bda569c5af0dc51e6e09b80cf0f362ed45d58ad3051a100415a87cb17ad1e6e1738c7515be033c09b8b45072e32a414683dd0f352d161f3931895bf10041fe8c508f372c7c66a8171061e1e6a15ac3dd0f2a1f1415a877085cf2b7c1739304856b07cc19282b485cf0b9c56f8b45181a04dc60083fb230e1e846f142e795be375cac082e695bf2b7c74c9343187d3a6656f813707c249bc6458c0106063a62a3ec38b183549be1f0957722470fdc785d1870fe62e661c584129643448c7854ae787c255fa56fcb99026e101c56f926f19560f6466b830f07021bb41fe8ae7072e2c840b881f30f2644f43ef83a90fca1cd41b98c7705161a94a3e4ae799ae0ff43768cab07022b9c655830f07b230fc59095a702e207cc3c987970fca1f6ca9855a799562c841bf9050a9bb0ff419982a30fc91e6e3cd81f29e2336a464b4eed8092) (q (ReplayFast.packedGroup 6 0x169c8a44dcf87d208e46e7532baaea1a6438c932aab873f44ae0d2e3040d4d0e1879342a7e30e4ca9d510d8b9e1d1a36bc38b22191a2e34593f08d231a4436b873297330f3c5cc55bf8b9e56f63a38730ab770f640fb55b98806082a9f1c5a327c547f60c391fc86f3017c1bc4dc780ca371a77bc0311ded3c960bf8f24a3e310048f84a878b4e2a1a148c03b052108fe314823eaae30f64ab855b7878a015434083b3058d50260189032834701ac0d153a180ea4e82955c03f2811224e9558892a9370ff4a4d553387fa54ca9b1c07526c54676035919cab6b11249c0802898970ff462555a787a6569a3efc1ef0fbd56c6ad880f0ab670f7c38f55b1803e0632ad7c3dd03f156b61f783caab571e54a624ec79d8e44aa781c3d51e0556a600b800d01e1569ea1c81f8a77f05f49df53698c6a11328cad19524314d461fa88aca5b7005c00680e89eeb4b6c2ea4f498cc2183a7a2c5bb0f261e548a1883b041204b42ea4f0b9e163d147a4812f1ee939762598e5ca4874da42a7467fa4864d447a481351f6d0a7614e867eab330fac39951cda39a2202454c8a90ba956062dc9516aaff0edc1d68352aaef16e41fb921681db007c00880ecaa9f12647c354ad844652b2a77c0c1079553961df8e1ea703140c9c04a8387ba2a0aa6ec4350c16180437b854ea88b0b4ca2254c7886a182c30086f70ab153161e981f8a95b089c1614b25964a2caa3abc3d50ead2c965928a44a90f1a0402a5455a57e46ac91753bf8a0e4efaa22c6470f9d45168a289e4a86b0fdc172433f87d20cfa912c921060624c2736d2251cd9508e1e99590a81b0e540c39126a7ef4fdc523530584464c129fbca9b149d038e0718028a7030c549c053cb8c661e0a9dfc3152795059e0de8166a73f0fd420a5351a48604a40968f5aa63302b40a75305844a0a02951c795153539763188e5c96532cac1c28b289e8b04a40928f4482474a8c98281231f0d0d0e2b483428247048c7ad5305824e04ac7a252dba3b6081a951cfb71eea04c47a452439f5e531c82b4b1787ea451a1a1c55f0aca2c5a19cc343067148de0f1834703d12b2e5658385159948969128f87025e3d6a912c133026a3d12900c3bf07620d62736d0571cda3d4a8f5c1b10aa12c961818b249d4745fc75183caa0930b541689048a39b1fbc2ea51af8bfe17cc36e51a5844608a48d24ac58ad2159456242e587aa0b9495d51a58c1a17ec9df519390c60f548ba4acf8aca2b3a8c3c5bb07ea45ee2ea91db0411455e2b48565160104f609e8416a247005c9cf5119803200340c947c195361f044f2510d87ee455ca734ad9861e0f640b8921f29de0cca510c3e10f2a21ac41b8ad901922882584c6cf1611438e3e2830f19161f82868c5a31b453fce3c98da29f9b0c3c6454fa18eb6497c25f4f6d8c6e1b7a41ec03310793c6e04587ad24692be61c8831a908b2be4422860e9d073a0c4b14f0b9efe3d4c0918fae9c0f003c7034ef3801e003408b4eefa9aa4d22772c04501613a0e00f80190229211642280230229381618d83ca9a3b02bc14046c58d8a0c6a26bc5c301f6135a682c3d90b3e521a67fc5af0a49325e64b94e4998b069caa543a787ca10141d34cb587b20b9a3afc4010ebd32ae1e78336993b0f543904c9787b633da3e3c65d24851e8e90f87a30fc61f1a645c28d07ae1dc23e3c6ed0f8b0c3c1bf92da89af1aac26b472387b61c8a193c4030f8e539a15bc7c50ee20c9c15b4c0da32e4d6a5f9cd2f28aa30f2398c3ed0e612f9613682c0866b08ec19a4bd1a44a394a5e3c3ed07952dfe1ec8f0a96df461c3f9838b082d2cce2d6844509792c861608675162318cc34c4b0987b251dcabc4af98042006c08a4a29803e006408c45f58bea1b7a510c681058925768d78da28fdb01240c5433581ce0b02129c6c70a0e0c6a11ec7ed047a094c19a46958f823a62129c137176a0f641298293093e2f443c9913d23d5127e1f68697299e45e219ac23d17ca04dc5da83d9066a448c5e3433584a631943f6423d8fda094c09b849f047a1a544ae8eef066a2d5c64083d310ef273cab3433587ee0f3c20987f10fe61e5489e9143106a0cd47298b7f1d050cd61f6829316f21a5c8bc8dcd058e1b2411580c906691a5624f823d026e434443b840312ba1a546558c8b19020f8420989cfa266540234ac13712ba21dc20189cf079e104c3f887f3228644f43ca8a690dda1a524e7ccff2a4232d24aec95d181a322a4aec38b070232d243bcb5716de2fcc5c583d907ee104c8b095988d2b2d8c34a81251b851f761fb917a8d833e04834813320a11a5641b8cd6847b127c3f68253047a0fb43a28cd5081204dc34a86c107351cb628a8db88d2b1fb424f8253047a0fb43a28cd5081204dc34a86c1a6a2557437c4695964241d212fc4090c06182435792aa847b094c3f682930d2a45f420481ed093e1d1c36087150d2e1a341e5825f026e1f7414982c10476088c20481ed02423adc66a84f7246e1f7c0b090e31f4208f40978ef304f23db2360c2530fda0a4c34a917d081228a409b82530fda127c3a382930d2a0b0411d8223139e10240f68eb70fbe08f458891a0847b08f4111812104de21dc27b923721c63e840978f6c8d2b07b43f6840904a60a4c34a87150796127c09b87470e621cb434686930faa097c0f684090e2a) (ReplayFast.packedGroup 6 0x16242bd862d265a14941208f3f0a262f72a0ccf330e0642a29cecdf3285e3cca9c2c46f27094e561e383b529d54e163168241270a359433686510e0635a29c2c62d265b090438b8715285e3ca436e52338e321c5434c44b5848216342bd84b7263612d27b6c2d30986319a6adc2b5044618e44338e810482356c6b347018e121c0475c92d51dcd3d2679d8e1d8e023cda5d0c7011ac925c66b08d45078e0ef417989711a910ad6111862d056925c61698ba0848309044b8826d04e2088c43386371c8638269c28e4c9be31c347654de58cbe3af4afc8ef48483090471d4d6d80664e42433c7190e2e10c47a443798e321c549198699057e12346998039245d09061bc824112e209b47048d6c900f201c228437992e209c413683791d86219c31b8d8b8e223c9a433c97104e209b41bc8ec300be1c5c4338edb1b163c9c38288791e55362e019897104e209b476187190e2e1c547b686dd04720d3c2858df103a2022c3b391bd299210f478f848d0d41219e4b8827104da3b0caf1865f0e163caa1bcc71312e20de4af1865f04da57921bcc97104da38741bc81d7272a3b9c320805f10ce4cb49974867901e20343b7884d0116367c433802f1b163b7c6f287d5869e1f52996c53112e24cb4af5539592e209b49c2532d8e2e4cb29c2c70f1c394c8e0279418a64310c438c858d0792160c2bd82230e0e3a443e3863726413a362c1842f044618e42bd87190b1a0f243e38e9125aa1c0474653218e1a3a32980c7d502a1342638b8d089d2b18e421787190b1a0f242c1857b0446199c30a8f010f8e1c1c79f4e198e1a3b9a4b8c9710e2e1c5474a8e191c994ba638c939c9c331c3470c52d58e2e1c5474a52cd8cce4c8cae852758eca48e496a9268a3473a1c7364e9586923db270cc97104f6390a6adc2a12bc6017475286591e4611747868135111125c64b88241050d25c633482230c5a0ad44b88e1d0e321c5caf1860f1ab63b5401987170dee39ec78292eb1c2b1ef495a8dbe9ab738546ad93011c123a526adc3c7077a3ad4748958b05e6356c79d49719c32387412082231ab218b44b88d451a920f1c1de86510c9e35a41798d6106c60b4c62949718e321c5c30789711ad2385638b86f692e335246a2871912e2385215ac7190e2e10c415a4ed18e3216341e485830af63bac76a84310f8d3b3699092e89c571c5c38a86dc9c4700b40178d729c3b38247684971878e0ef435282d305e61bb44b84e19848219941434e158d5e3582708d1bd25c138363758c4e9c130ed46d6c3bd0e2a1e3e20f87408dff1c5c9c2461b8aa21be212bcf170e123b02120c27d0482186c12b8ef48c37090413e95ef22b209bc7408ea5247201ac6c692dd24d24b1c16692750a624b34791425784fa09bc13c82411d4a118421895ef22b23b0c7408719078e16341e48583077a15ec11195f305e63c8c32382d304ae186c1b187c71e55186e76d857b0b1218dc79385250a2631b2120d5ef22b209e413787192be2468c42491bd048238ac32192d70f1e1c5c2c185891c1236b40368ecd1c46186c708855100d61bfc96386571c39186e38c858d0792160c2bd8223086219743e395e30c6618dc7068e191c42186c2328e149d9b160c2c486e906c64c042a982571c220b4c9298e1c8f1f019c9ea878f04b24b1c7648ecd059a5492120c26f04f257c48d18849237a4e5431d8643048257b29cac2792bde57c48ac87172bea38ac12d9275272a19742a686fea72b48e48ac92c704b20b3437c87190a621154afd5275abde4564963923904f249d47668ec92be63af43799268a4eb57bc8ac92751ca138ae1378e2a848309bc21880450e321c5c2bd85890446578c3078e770c6e09047468d891bb2076c0ad9394abeb57d422d95f6abf7549477e55f784de57daafcc7091e0957de71d806b1c5557d613c95e6abe71c6493555ef84f209f4af78ea52be31c4c74b55ef84fa09bc13c88472346390aaf1c7190e2e088c21786390c1d186e30d8513092610ea8d1c7190b1a0f242c1857b0446468c21892bf0c721f1caf352bf8e324afc75c933524d63b2295fc4310e32163438b83c90b0615ec11192bf0f8e183c32c95e32bd71c2477555e3a66a1c2479d534f9e624cd476f52bf8c6618dc95f86430e1e3a3295fc8670e1e3cca8d1c7192bc657acaf686b5059a57bc95f91a32bd14afe9a792bf1da94d3e38b8d8d0f7a203493485311b961c249a78eeaabdf57b495f8eb8abdb19043218e7aabd71c6438b8223085e18e430786572bcd57a63848e90abcf1c4caf2c7071d99578eaf187131d79578eaf187131d91578e99a95e30e263ae2af1d5e3242a1c4c2358ec0abc71c4c73955e189de50a26afc4930c3a357c276557587ce55d2aefc2af2469577655f86871559099e3218266abb70fd42dd9216a3371fcc3ca886b2336457aaecc3852acd575e2e5840704295326019861d0881110e31284429e370abc78d47b786925322183c7b7060d5756496893106fa24a2998c02d2661574e0188088aba3017404452698c9a49a2ae7c27d263508de01f82369db33b64895554987ee16fcaa48756ab9b0e0c56a51cda39a545aae5c5a70a49483e2dd85d5241e29a2ae4c5870af21492ae3cc370d0e342aae2c5c929a122a62dc88a8a47b16b42924443a47a110aa57c019295d55d639e872ea293)))) (q (q (ReplayFast.packedGroup 6 0x3a04795931b10b6467249ac9351742095c0c895e3048248547988f23263619445888f3b005a467249fc3c7077a35246a28d590c9e0bcc7b68d609087210c49f8d491a8a48546b0493f8cca113c0c895e30cc6095c120805f126a49d45d08089005a2c4498d893f1d512e8612b8241026a04c4754931b1b052c466c192151b3924d612b82411d0a3a2498d93f31afd210e33282570322578c1208657108624d47428e711d224c6c09a885b249924d60c895e30cae095c4ab8e2f026a24d4ae849578cca064431c8241005e216c98d90a91be61c247738ec4926b1d948ac92591b19216e0c88639048200b47118ee70d79210e0c895e30cae09049d88d690e1235341a48ba08fff130c5ec46bd9b2a36943848d8688eb14dc5f0425789ba160c2bd85dd032209046b3825717c62f6426f84e317a60394535425783221a0412082571acd099e773852884af0f1c1da82c683232c445ea847516220ad40c882570d7a184c3ff8e9b1cee0174133886d059a4ba477147ff84ae11d40c88b11056a1af46b691bd1092370499046bd9db63a9474080330c3a124c09a86718ffe10fa23acb11056a064412b86bd1dbe3c7c019861708ea3a1475484b58c8604d496644758d7a088c38b8719162210c423a8f310cb2183c31b8f3303223b7c0198257048248347548dc5026a016469d808888eb1af458882b51e3e088c23a8e8510ce18dc3868f3288eb1af476f8b11056a3c7c30b819100ba21b4754437985a61c020c8c25709ba12d40c883c7076a088c1bc862d056a3b546a98d470d7a3be4163849310863bf468384750ce1210e38c87170c9e27ac30746bd84ae137425a895686f30de45884671898e36f21bcc3790ce2095c26e84b51dd61c344ab8f328ce30de4218825709ba12d41208719078e1c5c1de82231e3e3b6c98d86331b2a219c3078ea5092a3a0432c8f2305e60b4c5d143799c6e095c24984dd096a09045e942578322095c5d883790ce224d477a4671856a11bc6a943799762095c1bc81910482216c76a8ef5084e18743168bcd27fe4b546f48f011b121ff4336863b0c9e194432a8efd1e0a39ec33886bd043a210a5e6c1911d7a2f34328870b1e092f3631682410e321c5c11189470c1d216e15a8bb12be63b6c0198241179a46ec7618ea51e463a0432382d303ae216a5e6cbb1056a3a94af98f231db64b545ea8f271d0201749638e110f712ec60c88bcd17623b54af98ee297632f3412b8bb11b41372e03793269b431c64588846524d635825d8cbb10106199423b4bb1979a2ec496a95f31ae71c3479b426780ba099a5d8c43104ae1c6438b8223176218ec30786371c112ec61bc861327720de43098667109a4ad401992e126be35cc6df8e4d0482088c31b942f176135ce1208eb91d964d7ca178de09a730b4c3ad4bd5848246ea5e6c241162246ec35283c7077a0bcca534bb190ce3762588c1911c750de60c883791df21c544ab84ef0e7e3c223ffc7ff2ba10de612087190e2e088c21882b506f23b6c78f931b0c663654433860f1d4a00e4740863b0cb23c8c1698701126b11946ac4701825e01749f443798e3249ac1bc819104463b7c31987011da10de621887190b1a0f242c1857b04460de49a793350c66219c3e392bf1e764b5470e4379909246f430b8465126a18cc4ab8379091a00cc21f493584824d7c386939c84af064477882b51e1a24d40c88ef1056a3c3421887190b1a0f242c1857b044618dc3e392d504ad24d63868f1288eb01140a0927e887b019426292f4832338dc0c884b5048224d45d884750c5a10f40b4819104822c447948e2a962305a42bd85890a5a3c4c28c8bdc88eb24d421e803d02d2064425a82410af6162458886370a5a2f343208bd508ea3c4a5ead3912356372a5e6cf0d1e4e124c28c8bcc962324d40c884b504822c445d88f0c962324d40c884b504822c445d8c49317a52c46320843d03221c5c38a8bb0926b064425a87190e2a24d45888f0e97634c3c28585190dba3c4a49aceeb087a05a47948191096a113c238893512af1c6438a8b1088eb1464987443d848215ec2c4843d285e149423a485184823ccc98d8da088eb11d40c88e3e8da300e44284475848210f4a178191096a1c6438a847509261b443168699126b18b412087190e2e088c7998ea9126a183c32a864f1d0a24fe90a8f30926b144c49f46d18322113c2384475832212d41208bcd0482064425a8935089e1c6438b85830b12088c238862d0c1e19442a7855b179d10f60c884b5048237b423a8f29087a2f34120871517aa4b5492244758482124c24a8df3263635ca21ec191096a37b421e87170e2a1b740c88ded089e090438c8717076a0f0c111835504960054022804b0c1e34e423a8d7327e6193c6fb443d84820ed42bd871507861624319863712ae37cc6fd852d09262f345ea86d11761064677592f31c3216242bd852525e610f42278241265a11dc02281910e1a190438a8dfb26be1ff491c8f410e7e4cf427a93a91c414cb670492f2832309047738347032218cc9ca8244a5e710f4721523380be00bc0e8808a832301141a381e129aa0642775c63726593b9e02793fc887b3bac38193851dd61ba4316932d0e164bcc40491bd1dce3b2c21e93ff0a2a37ea21ec033299210f4a0c848d24653baea7586ff1dd553ae31682412606) (q (ReplayFast.packedGroup 6 0x2fb600e802303fa03e408b8daf10b52f56218842f09ea11c25e6c0f91f852ec6187950297430c3c6624a178b921542509c3fb0f45283e203943c93ff1c543a049fb880a491a4fac2ad27d9278615781a093bb172c2c849b188125572221c03f088525c6217843519fd24fe2dd83fb1ee92376204914a91b316a4ab4485b8c0e180435784f5086200742198435004621442c8908d215a172c26981171f85214621984350bae17642c8484b87165642296d1951535146689e91f0804f14640138a128a33216c4284027927e009a24cc4090429009e28c884b004e007400a80230a5a16b44f18851093221ec28c88d88a5b1464425852d10f62366a4889b09097146449f884b12e2285a425c5b30862537228cc84b0b4a16d446e88d910a210bc41d879510d614647e8883722be34dc0b480c90d921a04a318a1291bb214446e883b09331e544358837093234da46ec84b0b4a16d62ea85b30b7616d42db8431086a242c4fd856911b926362b488e891b3212c2d288d910a210bc41d851913ea2772482c0d1291123768f588dc91b317542d988d890a3212c4c688510e361cfa46cc431086a17542af85690b76278446c91eb120926364c68851085e175c2ec8e371c6a45ba4cbc1691fa12636217907692e316f44ff493587c6108245dc3f70825212e42584dd085e10c423884730e3618042fc8027002a182c33680af04fe02b413e8935117604dc4cb86df031653642958a0e926b137438d86070bf2009c00a860b004624fc0c686dd06ae24d434c80eb12e22774a6c898c926b16a449a497192e22e824cbc8bb026e265a5d0c42f17422e8e24b907a974310bc7c14a0d815a19b245bc55f1419212e26e842f086211cc42585650ad2238405588b696230f843ca886b25b220da425c4dd109627ae50384df13d527d63ca886b1bd63f4245bc8b709c627d24b8c4950926456a28cc79510d63f4428c915e927f10bc21a85a7127e149c4abc6c902d23bea49fc42f086a572a296c42f086a1e544358fd122be05a4364852c926b10cc2179569096e1a04433c0c922b5216e28985151df521462179082909710cc21784350b5a149495b84b70d921a0406493ec9087010474747d38c3e3c6a3e3c6750cf20bda3c7c5f30bfa1a7235ec05b0d791c268ac923926fa096a368c05f006238c235ec0310396022a331c1df2691195e31787252535163630e86d08a2f145c802853b2115145e29c8537201d12fe25f8fdd0a263f9225fc5170a2a41fa23ac707212d0ad630f95de84cf108c20f83e70e7d095e30c8db6848316acaba419184ae099c0c895e304824ec423a8ec106923c4c3868703056911d63858713056b3c5c3288f0c84cf09040c893b104ce50bc1a4845d08d211acaf183b5077a1c5423a878f056911d66f08ec31a9a3af4af3865f1ce649d425f42b58e263cb2133c2410322099c31c8ee70af6162429495e108d2390c38a870d0e7e3d02133c19108d2099c6f88ec284cf06442348e091b15095e0c895e304ce197c32b865d04ae0ad43898e971ce63af490a8ec886130f848ba8d3684cf0ad4af382578612095c0c88639048215ec2c4842504cd0c2612b82410322578c2c1858908c20c2432f854f17ba0de62ad8be08613064431c825708c20ad433295e304820f1c1de830905e6198c38a8bd9175a1aac8e28d7286c71bac5f043098b06064431c825708c21624af186570a9e0ad4120837906120d8ca178ee71c110de61208bdc8613160c0c8863904ae11842c4854f04821c5c38a85170dba0c221b1cde908ea37f2184cf0108ea3cfa15ac257032211b4721425784ae064431c824110860d8c77382b50612356c0c895e30c76090477c8ef51bd24c6c3278655005e363c74f8efd06f239ea184c2b50482064431c83631dce4ec41a4884304ae578c31d8d67054210bc38c87170b1a3be47808de9263618540178d8f17423a7c25a86671cf6212c93287d31dfa0c245f682cd2a7a36f22c6c223032218e443383631d1a0644af1824127620ad411186391742160c217857b0e3216341e487c706c60d2442182570c7601744ab8089256a213474a42b5848206449d883630692210c6a98d65056a1c346ac436390860644af18639085e090438c858d0792160c2bd82230d7a354c6a688670f8e19646a28d6906c625c235ec8430322578c35e86550cc2379235ecba1108609040c88d670542578c35e8d5b1dea3a7c73d864f00ba222477e46bd9742210c12b81912bc618ec120885126361af46c78e9f1d7a39ec01687010e120b4c78286571df91af63328ba10322578c31d82411ace0a8431c842f0e3216341e485830af6088c3e386590d7a216c49a8e971d920de47394935abd201743848eb511123cea428c2410322359c15095e31df23aa4742865900ba22247984843926a0644af188430cbe1c6421787170c72499432a8851127e2c4479d87091d912c4612087fe927f095c1208f1f1e464c6c9f98d9490a309040c893b10692210caf186551c8624d40c895e31086197c38c842f0e2e18e49328f4900be095c9f993470c2a214249ac4dd0e32064421787170c72210c9328257048235746a48d612636130c699813302a22aca421c2570322578c1208843127e24d47548ea52636193c6c193f31d5924d60c895e3108624fc5d08257048224d432786571e3e) (ReplayFast.packedGroup 6 0x3a6e203953e9a6334c41034e998b4e11148e485870a4d3a5e13793089d2b168c06895a69d2316743c24e8fa0e61c1c8354e8d87e60bf43e04e8b88124902345c29b0d150846204810f04213a262048e188daf0f3c36b4e8585fa48ea740c629238939ee35391db083139de28381b50aa539ce1fb838f1caf539c89985f89c93575c6f88d769c770f54a7f84149c630f4c06791ed2b5d212e14982f122fa212c1604cc587a63312715c1690f2a3f42713c5291e0e1492711c6ab296138868a191289c3b0fdc1e785a528f938662e59241002a0852708c79510d6459a704c3d3071e37f6a1c94129bf7482c96884709bef00c409a957a9be7029404c80288ce300cc3384df18176012400a4ded86ae359ca3147bb860639d4aaa46a18f7619d436986a0924f01644934481a5ae497c2404deb8cea19643074de9a12e3f040958f64888f3f4422388369bcb17249b246fd82861bf231ac04d1cba113431a8732802b00548a64de1802a56d26ecc01523c9371600a8ea29b7b005475b4d45802a3a2a69dc0151d7d224e00a88929a33005497f47bb802a1eea0dbc015036d342600a91d899ff0054a844c2f802a4d8a5d7c01524f11ec600a921a832b00540ca460f802a183a014c0150051096e321805d00622ebc12d87b1070e022a3d8c6190f621d9a5d7c05d0c3200c43dc87bd23ea4ad411a838d01152b2695c843c90ab1c4c8434045808a2152100c201288d28be21f940508812896018805b011517be0ad81db008617ba50ec0492555186e2c185891a12186a4f5c7170af61c542c486df0d4618d429349d58d464a6429349b5995a300c3438c949327075c724498d8c4e1a6a4c1c65504ee4c224b8c05d2ba5259e0c88e56928f0644713491b8c3a00fc157958291c334643558c708833138c20c48d987ea0f4c2cc81f90f2a3d147a148c189fe14923d4c015058e0b0c05d87a8916f0efc1d8835091570ab445540e3802a0374071485190a22b341c58ac890a30e341c78bae9097005431992fe80074c1c001924e8d2b004495645b58b76175442087f907ae212a217c3a30825009e8f8913f2439005600a88510b69005600a8851144a009c6a2842f09ba175441c913d2b0221043fc870b0bf110d60b493a488630c0c4f24027918222dc0f6801507a6009c2af84310e2a16bc4b888d922de1b640b485cd13261a54895443191c210c421a89dd1439242e1e995d8916f214451288e11a7622da47bc0d1185d23864c688c190a22892446d09319fe4212305c40928fd18062e688dc8bf30f4c45d4015802a27522f0d06903a23f7a219c57b0b06178200ec0f511c1005600e801510a228942fc89eb086628ba2fcc851144a16e42cc85f90ba900764608851144a00744c645f9907244f46e2401d803a1bb44da401d8bf200541f2958b0c02007420282932a82387a00ec601003a478a2fcc5f90c16562c00a88ed111a260a305c6010c162e9c37a488dab16005447688f7111a03dc48548f79b4e246a476c4052341181e4768fc68bf32144512958b0c0e18042fc860b128e101420388450b32413485590611f820b74096920f11ed251e00a83e5083e0e5c4a348eda1920b7487448e1a0924f922dac599144900564b38851144a166447080150b6a20ec3ca88ed0b320f740fb816911b116d621784dd10a216d451248ed804e15a447648e1802a21444708a249b5f101c133492f880622b245bc565116d005600a8851144a10bc26e8599118216e42ea883b0f2a55844b340238f36455200ac015125e36bca404015925e02a4217801d002a008c1f39541230213c46de492f885e13744288a25125e16e4a8788810fde16642ea4dc5aa1e26d26dec0f12b0d33fe2698fb6885f2144512842f086211cc67f898c9b5f214439f4da588021aac07d881e9acb0f1c6b2489d81ca12da446c88d113a03e447b488d820203ec4464da1a31648626cac1910581363e1fb8d8b871e569a6c3c3e52301133e15784ce9b0703d48a048dd821e23726bfc7952b5d35ce24a84931f1535b61f984149ad341dcaa790909acb06441614d6193f64d5c9b54d5daaae2a6a6adc3dd056207e26acc191078e0ed41614cff8c0217e4218842f19fe11c26a9c59907a6576a6a6d2a31075352626f85d49a8f02ac0a748e18ad215944704d458b6e16ec4854d3b886217340d894c6998b07dc3ca8bd58fe622ea5e6c6cf1fc9286e8b09590941b0fdc1e78c1b1d31281e187838119891e06375918914d110ce219842f0d2e03948d943db87b61e04a5d49dd8b9a47aa474c0ab03d523662178435116316bc293485b87aa4b3a42ac27d049521464288bd50c0217e4218842f1419214642a84ef143621444588855145e16ac38a885a90a3215451788e90e2a2f5423784ef10a22362474c5ab0e2a10cc21a89dc91b3281c00e8023022e2f3448d4851803a0054428927d1a65215651785ab002a10cc217802311d2236442a84b691d3181c3008a2f0d5e16ac38a8bd50bf210c400e8433085e10d401185e30e7a19b42398277015e286c2c892810b92045c17a88e89437007400a927d000923a64608a1b13aa260c4748301127534ce8d48305860a34f2506c4f5141a11ca67fc0af0cd92fb62e4854e97ab2f54517c027145d2f56217843108e22f5421984350e2a16ac4608a0717da246c4eec1ed13b9))) (q (ReplayFast.packedGroup 6 0x286e3a09528869b004c0128445286e57241a6818a94071fc48a1913d112927d622e92a6931f0d440c391a4931b165c1ea838b1436469a4b6c6e10b4e52324b5c7952ae1258676f8f8b12973b6c4a5494f87e20fcc3d186b912d9252e77a8f7a91eb165c95d48dfa876104a466c3d31109232e1e98dfc913f1e8c112840b07a6104c3f887f3228644f43ca8895118e506c48648959b86510c8a848858b76166420995a70fe21fdc06491430fde08242ea80f509ba052a3f0c86b2a891e8e1fa83f111f51cee0b491488d7308941138409131919be2dc87388c0f033c0f9428385063c5c46f428382e605c44c741a593a236a445e411d9302259417e89d08207251408182830cde10144fa8a031179040e4b0866f080a101c1f7810311e223e447d88f5051a0c3c1eb88ef023a231c1bf87e50fae232a08ec397022b08941118d1c820725843378405034a040c466894a8207069408180250cde006c20381b9080a008408a83ef0c06183437b811d044a181c07b86b905fe1e8c4a746b99f8a3f1c1b78fa68c0f227c44a88850dda438a0d2c1030d7219bc202801b0042101c08a81a5023b254c45082ff02390696306866f0c061bdc2e381030d72101400d8021080e04541f7840d044a25ac44f88950dda0e041878c8b10f61f8439d837506e61a940d294450c0d25ae306866f0c061bdc08186b9080a006c0108407022a03dc4b582ff12c925ae3768fc68d7319bc2028225044624941cb8d1c8207258433784050d72252c466810312492336202896d12d60c3c1f788cd03320dfc76887e129713b46202896d06fe0c3c1eb87d9119705c419b46b98cde1ae476888cb004e2692465c0250036101c0dc860d0c061bdc1f788cb119e1bb40cc900e91970c3c64587a38f46232a768c1030d723b4449641038152040a768c66f07de3b4449446b98cde0fbc2e387a1041210143048603044a1ae400e4f238d560404a954ed1861e322c490497b833240424b0c6c90cde101c1f783ad044a088c791824112f6253c478895312c21b3c376950f12be21f449085af0fc61cbc3e2841b1a3a232a4bdcf230c1a19bc30186f70d9209042028407075a3b44795872f0b5e16e44bd8565131d25ee1eb86cf12f61a6c4d44f2b880e101436482411da2106c4d985b90446266c37683d7070254cc86d82a321753b4648a89af12fa3b444ca4ef187ae1a6a768c3d71cd3171c34dc28d2a6519be4b28ed10bf619bc38a86090d3639a42fd860d0e2a1b7c7918f329cd317ec30687150dbe088c7918e69055e3ac2768d13b1e623b42771c6ed136d3b461418ed10cdd0a0e1c882829da324b430686030dee1bb472849f58c0617ec33683910e4702b4982466f8cde089c11483e70796259476880548cdf17ec3068f2b13ea3bc41f1841d0cde1b7c79b8f2311ca3fe40b8899a8cdf3cac4fa8ef107c619bc39183971dc617ec30686df0026088c0108f2d015603a2778c66f0e46089c11483cb1da3088c712ce25055e38b2337c9f5044e006c01282291da20e4c1f188cb12a60f2c0f688f1037219ba768c9f51e5617ec30686df1de23cdc49083971da13cde009802503c2062a4fac96513ea107a798c6030bf619b24facf2b0e4617ec3068223079a0f8c5158f311252169436f8ee322ee27d47964f318c1a0a0ca768013044600847918f2d015a03a2796cf2d05660ac485a4f2d9f2a0abc7cd4f2b8e463cac798842307c63cb477185fb0c1a088c36f892121da0abc8634f2d8bf6004c012860d0446040c93b86df1e5a3bc483182af207d3cb611190ed218e3cb47fc4f319e561082796c2af1dd53cae391822704523cac1e58f2b083e088c2fd8013004a18347128e2d055e248489d810324ee3bc436f8ed19dd63f92765ced10d9a3b2a795c41d260a25124fac0c9225e21ca4c6c10f05e11c8e02a917f07c617ec30682230e462634494894912421b7c36689f4931b0f8c7968609044a004c113860d044600841418f2b29da2634074814120b641b481b9047214e0bc47dd832d05a225aa796c3e30026009420e92771e6226744a78f2d22b527d682f89f520753cc62fd860d0dbe088c438472387c60894009802504461c8c4a789210502040c93b8f3111951c8e1f182250026009411187230502040c93b8f2d22b623ac798899c9e5b18242fd82231e593cc630485fb02e21a6c7f1472387c60f3449489490b4a3cc43ce88750d9a1c8a798c9490b4a18242fd822303f23cb634d8ede8207089411181029e5718244c6860d04463e2c83690371dbe53b44a7832d214d3c9e113822907ca52b4a4383ca9e47266c3668a2a9e3f1a5c1f694ac9e37101c1f3917e9e2f05e44674f138b52532a787c1972a953c361be8f069b530c0c4b24a0392ca280c6d489809e1302a49824f07944255ca782c5bf2a2e288443d4b918ee22e42780c3d928f93bf62cc89949df313bc2f14ef5855e3dfa778c94f0d9a25a2775c94f02e2232a771c9290d9a252276fcedb206e0ab482d4edb85660ac48164ed591d626741c489d69da326743678a149d971b2c4c74ec9814608ec1404ec58db24f32761c653266d3b062718c309d7f1c2c38191029d7b577453c4d6380aa1a046b14eb99482138c5894eb78b9e50b45854ead85ee34641784ea99d3e09a2752c4e317013a8e52884df149d3a7e00b800d01d5) (q (ReplayFast.packedGroup 6 0x9401095a705b616644f1492d929e089c11189b7125a0fb478f8f09072a0b044d18f3711e123e611189450e360d9c1f488f911a323444d94945881a088c0d283d3145625141bd8f071365251611282231a3a2512468c3d31e19231e5019590913f089411382f305e21a946c14723861e552a358cdc305aa45421b7c6ab21590d9e30485fb044e088c160875329590bbe849907d0926429216cc5cb023b13d42ee408587de097c4a986090c06021435c86b10e4625ec1e984130fe604744c0905d044a41041f782d927ca1dc41068fff06ce26ca08ec3ef075a089c111811d1e3e0b0406482ee810b254c12f80850e4625ec1f7836f0b6225141e98747082613cc3f887f3227a1e544ad88c7113e4aa4468495b8036009405492a702a2070c93181e286df254c391895b12f6279c1f783ad044a089c11183d305b62a0c20980c90fe20b048a1913d06dd25ee2a4897892b7182430186af044a006c010811f1302007600e89f091e3032416d472384be27422a4c37b0e450dbe44a88f085df0b6c4f34085a0c6089482789530c12180c04286b90d6242b4169898085b7168cad3408592a6097c4a2872306f6089482780850c06006c012860d0dee0e6c0dc90b30ff640441b7889f134102164a98217038a182430182250446413c81f9063128a02a41428f6700ba00c404285490eca42b416d908d08c6053c17786b284bf1c5448b825f12a6106c3918944922f3c9c081425f84be006c012891713662514a4088e5037225ea4a9c2171179241e1be830f1955085e48382270e2a085c4d48409045207b41e583ed0242004c01080e9079a286c0d282250b3226fc4a98f7d03f21e543f9883b082e105420c835f1349254e2cc80cf12a6256c76083f10b6e485a4d4c9db143626a446c89169353276c50d8121120e069411382230192034406781271352240a093c3d307ea16ec6a98415024e451a4edc90713a126a647883ed13b5085e0908907042e06943048603003600844d481190d6656f40908013004203a44fa49a99436048448381a5135227442cc83d32aed27f648a921d13f9286e10b86030c1a17ec3048eaa942b166471849f7880a3c9a4f8cfad1f7a0b4c7d749ed87a63b624dfc9552ab626fa4a9c0cf12a526ae1ec883491a3244419389231355231e46388d114d125e61c2892c85f70e3c1c588ce834b004c01082fb13da0692483c9f1120d0bee1138223120e06941f682c0842f564c00d80210242085c08b89f10e2a0894113822905f6001417a890708162f1c0d24907844e088c1f382c102050beeac9801b0042048410b8117044a089c4bc82fb07de10144e889b307a610543f89143227a27dca80890693ef394c48b4979842e25e44e8873d20c525e61fb83d3082a1fc48a1913d1e0a241c3af897884bf07b438a8f1a842f27c409085ab0b96177c39e9593044e006c111802104be046410b82c1034a27d61128f7f27ca3cd24f8c1210026008407489ed9e3e03aa4edc697059126a627289e6933b0f4c2d181f6932b16ac940498f869a289a4b4c8f91315257e7998edb07c62552486ce9d03f123e61a68995131222ce48587a3aa221fc23abc7f1227a56021a6c7a3069a22cc3ab840d04463b6c1d683f71e2e263a3abc34d0eae27dc2fd8013004a183447c48b3869a1d5c4fb85fb0026009430688b311f31b7c0c591491d963cc2459c34d0f463cca1a6c7a30eae27dc114822311d60fdc1c788b3069a46941a885a709fe05a447c83d3044e088c20987f30f2a3cac0f948f987ee17241e9896908262a0c3f887f313da1e540f980cf118613cc715434d93ee1d5c3d188eb071e22cc1f4834d12d122ce47585fb0026009430686df031626748a481711d963fc21a6c3b507661d5c475838f13ee0fdc2e48a83119627b450a85a909fe0d342c847a393ee1d5c3d1837b081a234450d83f711961bb44d447a393ee28ac1fb837b07a6104c46f87f30d921e544358fd102d24524a5083d308261fc489e89f10b86545a39dc6c90e751d5e4fb86030c1a1d5c47c87a30b4e13fc0c385270dee169c4fa8de48f4727dc3ab88f90f460dec1e985fb0c1a1b744868a150b4a0c2420995a70d021fcc064879510d607dc0b48f2d12be14b471889db1dea22ca486c9f70eae23e41ca894913ee1d5c1bd91930f470fbcaae87a291f30dec2fd860d0dbe3cec76583d311f2285446f83ef07ea557448648f987a623e44ce957916121e541d2942491f30f4c46f94d907de0fd4aae88f89e7717242d388c122920774a68845d0dc11d5e3ab85fb0c1a1b7c30185fb044a088c68e866d107d3cde1c58385131138ae9408b9f1239263e2d283d3082a38ac1724757931e0eb41f489f72aba1e8c48b83d3081a3c5c3ab84150fe23b8c3e1475784461d5a799c3e91db52b262628ac89e630a0c77d4f2d8452088c98a4f2b81920b0278bc225044e0474ac982f28eaf1694a1a87571c571b243f98e2b06ad3c168f889809deb13cc7894edb8452088c1a9895706a13b460b495049caf1fc43f987e50f2a0a9cad7498f8452088c4c74dfd87ee395a4fbc60d0c061bd41fb8dfd0bf21fc489e89f69bfb0fdc1118385136e26ac37594e72a923c1443d89530f2a40f415688369b531d0454349f7a9ce26aca4989f69223539c48848d18dda2342459c8c3294222ca645c5a92501) (ReplayFast.packedGroup 6 0x4aca000c0b92142000481e8619028a3d94230846b2116425c21e92c91b6d0516000903d0346413405c90a11fce00ec02c892728ae05143b392b51f2242a48fa884d0c6212cc72e882505220a8485786a102a742ac31e9452828b000481e8fe70076187c15a4003856a0abc44c4001817242847f38003000200d40178f911eca0514137807123764c6c977908b2152196c85584d31aea217440692f4800702e485080031eca054c137807123764bbc845865b00ca42ac26992f52666202c7c88859263635d4854415380063d9405c90a1028b413496b87bd101a1184845843d08d6425a001c0b921423f9c094814503a2071c839900f0006413496b87bd256a5742001c26d282e01ec13192ef21160b3431d865b0006134c8554145890241340a2908b237609b456c414589024134094884f27c242a49c790aa81731eac3fe80b91f8201948308fe7025a1314227846d1eca00bc0b781d3209a021c3b3876523ea48e422984510bce145c03d920b0a5e41cc9eb903c81733f9c05c807500da01e403b900f1eca422c826802f028902e622f908b20c21db481e846d1eca393c297904d1fce074c017805d1ca20514a34900f0a6214d4299808b0eca45644a890ab0ffa01740458765247249b48ac8d8d059a4c5c107820d04620b3c214821d00a603d426e84c1123609ec0f581bf2742054c0a887510192129c05c894f0b261faa48dd1591b1a0b349e3959f07d2246c97b8e872a61246e1f48151020e0aec6e2476d8eda1ff623490968edb1c3c8268fe70eda418401d846d08be3d94845813503a6192c855920d04ea449c520476d89ba418432a8225007618ac090846d08be3d940a8908b03a6017c32587d31b9242ac85490af0cea397425987b10d311c3e0d190608ce31c3c85741a38ce23d940d1908b0eda1184840476d8ffa1db484b47fd8ffa3f043388f650346422c233885721423e4432193a28ffb19c47b281a3211642fc23390a08edb19c47b281a308ca422a338c76d21421ff4840862500ba068c8458463212e04d469d86711d4e42ac246849305424c4c854476d8ffa4204312805d0346422c321891b0eda21b4854816b859a05ac85547fd8062068c84587fd2142186422e84b5212d1ff60d187ab88be422a3b6c6430eb645646c1461f8f664ad449341a38346187c7b28d530e1311bc84b461f8346193403580310eda425c3848f91006e04bc380861f19560b34854823121551db601881a30c9a01ac90a8135215625c432787670eca47d48ac82b504b21db485447098062068c23490810c4a1c243b287ab0ffa249c91a8d911f820a842468bd48e1319340359159258e096492c90aa834701ac85086190e123d9401884b5006e068c84b4709a14219346a990970fa242840d1cf910c3219340358d631eca00c46c1915904361d6c7e082cd028602ec08c8075201e1c240d1808a9b0718646c14d638c3219346b18d83908e199a6b1d15927ba4b5c7e04d538c9a42f47e08d53214218646db87d1108e4f747c84d53a17a3f046b18f9100824f740a087ab0ffa4aac6a94d6390ae354e23690809a7704d4655c97124be25425eac14301dd2f1e31e8225026a5054333805b109a403c95a8df1011a074c7f34ad98e2641ca515c1d3039a3f9c6f8900e944f16042bf922124c650da50dc4ef256d0d261a493d2940700cc76649f58066513a4f8c011001a06fa4f3c16903f5278e1e987f10fe6450c3ca9129039207da4edce2500a926fe0f692e69353017499849a586fe4d0a4d1c5a72a3d26160648d629303010c6e5497b8b9a39da460c5a7118125960ee93228d2316c434842378c4a08da4adc5c72b7123e61dc88f8808b18b4022468f8d1e380a15bc3d7056d094610e8250929f4fac75949458e2a4822496c5bf293524761db94e492070dfc56c46b7870a1ada01bc03728b90ce60c883388f8b0fec3e248f9878e34ea478c4e317b123261fa84309187140c29348bd87da1a5ca5e432387021c8a00dc965044e08a400d83e5295a1a0402a8323010a23422a4d15b13090c8e5158227044606961f282c1019252b4340915a803706944b2822704461524a5682c5226e0f341f680c912d2006c46489d6803725a4064834d117a0c041f988c301ca006c1bd832312923c2476a43238192089411188370f261e7443a915f06460cb43f282cf2055230e46185a50716569a45ec8c9130915260d2896513a222f40428548917b1a0402a8227045223442a4c54913020c0445e48d18e2a2f1a2a4c22306ce0fa44b488d1145506960d2854913a123262d29595106d15262a4896490e3089c11488c88a930894ac988ec834b25944788549081a06942068227044628ac2d288710d0234dc439912d106e032416083e912d2368c4724871844e10341a68013004a088c16291370192062c4b488370f3a21d48af86c90e9221c2464c71507da52b43408055010a0f2a2a4c22507a6152446386b9044e08a411188c90e2a0fb478f94ad0582240c34080c90b460154ad695a691930f4c11186b9123a28845ea45498a920e3c46448f192ca251435c88f9125a0e144a783d311e202a44ad8f1f131e221448e495b8c1217ec113822312b6032416282c107da1a624adc94f07a6104c3f987952b4e006c2c984f512b523c6113822312920fb478f82c111e224ca00dc0130036)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3f9c0e881c720e6482c80740038caa000c9848f648007020484b80012102020c019808b201e016c001903d27fe14bca17907300ee42bc0e58de90c42021c3b391bd087e124c24a90a906d63e42001c0030102425c045900f00b6000484080330a6202247e0920d20c242ac09a864b268a422a044c001210200cc32a812b01121d9c8de9421271242a2045c0030a62195403d808b239e422a045c0010102020c22784728103000c32a8001210211bc7b284632116145c02f920b20e6514490290ae8007000c9ff903d0102022c2378f6481170004840803f2416403c02d80d9100a1dbc0e6808a81b30004840823f25c242ba040d0970002420400193ff207a189401f920b201e02047b280710086078423380b1211601a406c8fc1098a114440491bd0882155c28592fd215d03660908001210248340a090ab1f22130c99d4081a12e0004840800327fe40f4312803f2416403c02d80d91f82418401b813501123a9c7c88767054202ec024808081b3000484090972416403c02d80830c4a00fc07a812b20c2053c4938ea70ece0a8415791bd215210fc532848d098e4c4c8554003800646ec845407fa58a42ca001d3c91eca017c0009081000601dc906852f20c242ac81e86450c4a11546fb80371012425c7c891bd23ea050c50e4003a7923f0400193c91eca017c83980012102137403f84511012203c8de876f25c23bdc857942f207901fe0eb805f0002420401984cb09a24184094941128a21d9c3b290af237a47d491c942f265e40f42f387d30a82519c2868a2e80073f047b2805f0002420401990971bd21314403808880030004850800308da3d92016c27d0965000603f903d00063d942359097005a422c320800101b2211c91c933d087a403c7e0870f209a08946f890610fa23e4206cc07f207a00b40b7407f80063d94000870d215e148c1a7942f015e063a016c00308c23d92001c00321421eac0008003214201fc81e93ff20e6393c0288233201e36d4826805d043a056c0eb822302d23944214821b1f8201d46f880151f2202cc061802d1b3e1d444c994690ece1d9429885330ee6456496e835f06ba070c3aa820f0a4250a4234848d212e04c406c83dd051a0eaa10dc07f207a000c85080010466403c6da904d27fe41cc0eb9061043604a4a2d87bc8467000400190a100fe40f49ff907303ae020c0cb81e90466422c2aa851710c241341388ad08467000c22f90a082a71c44857407f800642843d580032142017c22780310e1e413403f900f0a2e073404587670eca47d491c933d08a2191485581531f8213143fe415385da418411882b5215101fe387904d044a000400190a100fe1234018808300a2056c905807b20e600a477b80b30ece1da43b9881108d2425c0a98fc11bd213142744153844a37c48308f911e8e500203fc20d0002000c850805108be422c2f490af00fe41cc3158469212e113428582752416403c2aa8517039a017c5128bcf0eca1dac91c882b08a2137c2b5407f8c4600c477b832d287d000e000825b00fe41340a9909704ae01fc82680032116383c8304153800212ac2548f912152054c81e8959038a0734253900e82a701fc0a9904c80ff0004321807f09021d9c3b291f524720b3c22284b508ba12ac254908b1f2242a499e8233201e259481e44b5859e1114240876522b21d6c166807f01060004028870f207a0d1c6a1906129f64b5c0c9911926963f02240c48109671c3c81e44a780a21114911448180fe00041a3906113523e4416784450956063c84b81c528c10b3e000825b8bd205aa03fd06120e61994041800100fe3e4412d80032116017ca2b825680ff000424082cf000701fc00144818cca020c839825ba09a0a1c12d903d285e19c21a4d00f1be23f02167d073010619940008479095617a4338426b84da3b9a001d06108ba425c00190ab0c7a1984000813504d60234389870d256a41cc85790b3109a0d2c29186a30cce1c9430990a884d70894000805103ae0734839900f02b63614014826b23c636f4ab5400382d61c4c839906108ba425c00085e9091a000c131d16b2151000e09a8613000609b481e803104c5000ea178b95207a0b34018800284c70ad415787af23ea214c42486890bda199a106c70f209900060009060828b046410694ee81730b3c56c4001817242840008145207a098c167c42502d5098e56c90a082d71c34857400181723f9c7b2802f04c60004845845d1eca413402e90a1212e12d409a8613011242a43b291591a7205ac3ad40019eca098c82680b921423f9c0178001212e485425a90ab0c2a184c85790a910be42ca000c0b92142098c826805d1fce00bc0a2903d00023f041a490ab090242a41678dc0890318e405c90a1095219d434c870d21661c9485743498c86017402982d310da1c043098f91215212cc15f86fc859f213495a933e852342cc42f90ae84c702e4850814504af40f40a9c0530e1a1c4c857907304da0d220a2c0011f8202e48508fe70076068c30c904d028a3d9412b90a90c62054c42491f5285620941488f91054242bc02684b31cba1bf43509097178e42aa0a9d0a102de068c82690a102a61984176929e84af068c82690a100760ad48fa884928a618f49b390aa828b42840a291f5109211840b7c25721150516a158825056a3e4415090a90966) (ReplayFast.packedGroup 6 0x8941e9815700360bf44928979118d055e47783d307ea089420a87f1228644f444a8925004e24da01dc94911de089c111816b1286166401d816f126100ee1fa81a112420f54206822500760bf449288c7113e0dec1d68edb2ba900ee1ea83f5044640b417284151db2395c8cd89e30076055c3c441a187aa088c150801b082a28843f9416b82d62524113822302df0694081416b869a24c20acc9211262489417e888f0d7224920a9c22704464c3408141458a321fc2098c595127d04ae6b98f82820b35a46b98ba281fb138c90b40ed8b2e106206cc6ed000102e6301860d0dee3b8c00040b58dd60002059c86310d244f4a8d408da93e5432045c5971c75022620488d0810f46ec921405b8b621cca02cc2431bb100de22f805b00b200dc84a405b88ce3d6c02d93ff1fbe00bc22f9077006e42542ab88050ede3d6c7ef933f00ba505c822405b88ce3d6c83481d700b6117c83b8037212a27d402e852f2089016e03c807d0cfe053c0f48a3280b309f47ad8271208a017413d906928a2117c83b40378c5a088c83b803704fa09c413d8f5b208a41a482b80331b7e1d9c3b291bd22b22544975909300021afc6f590910c3a53246c9850b1fbe0d3c3714037806e46ec8224037a0ee119c7ad942f1fbe017482b933f04021d942f3861d22b209648488951059a08c4849400380c202d40824001a0c200dc000800308f600dc7b28001210200cc02c884d256a249c7e08003214221248de922f091a47d402d858d13c23e4481e814300ff012c93f405ba152016c82680371eca0004840803300b2213495a89271f8201dc00190a1109246f4917848d044a185c9708d93215e3f9c317807f024204bc27b8f91017649ec0248e89023101fe02c8849237a000484080032142185c6c98fe7006e3d94019884d256a249c7e091f500b64134112808d282228ac8398f9104d6519c81e4059800642840009081266a42ac02d904d006e3d9403f90a9010e01649b38fc0810f000c850870d215e1c4c839805b209a00dc7b28001210251347f38087207a18dc135408780660abc3e985671b7101fe0018001006e4af202dc001210200dc7b280032142185c02e886d2156016c845807f1b82098a03fc0371eca000484080032142068c81e822300ba211c4269159256a4b5ca0f89a91f8228ac7c8405b806e000c000844f08ed00de00190a120c200dc82681a3017240f201bd06100064284000908100e200dc31d86412116119484b805b2152124c267903d04de4bba02dc003214200dc320908b08ca18f4855800321421c3414840378002420400190a1006e185c333805b212e492c7c893df091e21248de84410b3647d4246807120c211c4386850d1b2619848578fe7011240f40d082350bde4e8c15582a3201e3f04432812d00fe02ac05781e1148a41cc18f81fe80ff0684150804126a603b405691ba80b7000484080032142185c42491bd0882142c423923908ca422c3868d93267a42bc7f3900f03b617bc0ad87b5207900de00190a10002420401e803f1fce40f4137942f02d500b6392832a8007000c82684b3005a3f9c9ff805a805b00dc7b28709005a193c85580371eca119c8458003209a000484084c324da20248de938b0926125485495cf1f2100b60168d9680b741cc016942f02a500b601b8f65000600b4826403780b641cc001904d00fe00dc81e862d04f641844a8923f215501fe001904d09661ef495a87b9237a000c826805b20e6000484093ff04f63f9c6c490af0f6e3e444d4906080b7000c8268001210200cc70a8003209a0004840803300b6021c402405b806e40f4001904d00ba0004840803300b6422c23192e1212e42bc04485e70c3a096403f90a881130004840843f1b26124c24a8fe721521f547c8405b8006413400090810066016c40780878ede36fa040c075028a3a0a02dc003209a4b741ae8d8d059a20bc01b903d24d249b402d90a904624e6a02dc05d00024204019821d0c3a532421f805b0ece36fa03fc2cd0006413411893d920c1016e2de900f0446000484084270872364c7f3805b009e1d3c05980fd002a3f0202dc4fd02b2226a01bc20d0007016c7f380012102000c138903d0c4a09dc7b2803304ea41cc830822500fe422c02f80371f22021c3b391bd23ea364415a81a10102123485482a1212e022c989864b2155021e00090810066249c35e834881030004840800304e240f4312906104ee3d9403f908b00be00dc7c88033056a068485482a1095e4c4c5ea90ab0c7e3f0203fc0012102000c13b8f65006609d4839906104e240f40408767237a47d42a082b503424fd428590a9054201fc857408180b63f9c0009081000609dc7b2803304ea41cc8308271207a089449386bd1f82403c2318df1212e215c7c8405b8002420400182771eca09d48398271207a0c2c3d992b52466422c231808b0991000e040903d00b64f247b280012102000c7f384632116017c41e83c1011241ca040c08127923d9483081291f8201dc297408180b602049e48f65000242040018fe7007a118c845805f010e1d9c8de8d89215e18a46a5405ba792022c02d90731eca000c7f380012102132481e862d1a95022e84b8f65026a418202dd3c91eca482c807805b0002420404080031fce00f40438767237a3624044c23f215d02069e48f650006)) (q (ReplayFast.packedGroup 6 0xd245059193070a26b21a4c26313e6236c9bf9193036210d2198c26307ee0f54216842b0fd21e143f8886910f6104c38f87052a2d0abe1fb842d085616fc3c282ae864b0c9413183f707aa0e3c60d8412865b0324ac2432584c60fdc192838f1d2a464c18485a51b1e277c505868101923b5a192c263064a16948ff842d08560b943f887e90b8627ca192c5a504c60e3c18fc3f707aa331439d88de8547047444585cb05461b8445a42a38b4a098c216842b10c621a43f485c3115d098e131829113a60bb413182a30b961b8445a855b0ace22e45d3888685470bb42e589d309ea1b8415185c30b7e27cc4fc8567174e236a151c9d305da3a6c2e584f5145a0f8437082a285f747c42e1949c85071b2439086811bb5098e17d8263063e28b41f082ed064a0a0c2df8a19174e159c473432585da172c3708a10863f0bec4ec89c10b86098c213842d085616943f48813064a26ec270831e864b04746458900863f034424e430b8db2452217dc9d31d360bb608e891884c7047426e84ef13a628144f48427085210ac48c8d7701ea168c068849d1026206c2e184d4845b109c21591f70b46241208ec26305f61cf44e98263023a27a417685c70b5609c49538a192a1a08b41e9887b144e08bc2cf8a1085db047417642fb823a178c176c4ef13d10a4627a88be823b0bb42e48263052216ac08e88be85db171c50c950d05da21ea172c38f0bf10a46090848d0b8e10a4215829105ca281426a881d05db168c11742e581f22812167d4030939081607c8204855f21eca7342ab87aa5642131ca2d0b8e10b421585a50fd21e14434887b04c6457a151c28314210a4650289e909c222fa141c42d085616743f489cc84e316a48ee426b8156078a131c70314d1097e0b481e284b7096c07d80f71701096e63380f916a509660b7821884af0fdc14683d1172108fe02580288467450c89e86b0841b08342b78da4845f10ac2168784845b1e543f9890b0f2644f41fb94e719a108a61e78171287207ca113c5ad1df6457c0b4887327de4dda112c385070e0e04577422387aa37d495d412b8b561cca082c10502550876035864925a6150210dc5972952543a012c03f0049085e1fb83d50b2e104c3858711293e5602107c5b90ba9083620084e30d564842100c3d12aed07fe08782f483a305043cf4013802637c20e5c0131be506de0098dea834b004c70c41a3802639220d0c0130f51038e00980e2802b004c00a4195802637820b7c0131b7905ae009894482a7004c0db411580263422081c01319fd02e60098c2e8117004c3d840858026065201dc0130c1d00a60098028804b150431293bc8043019c96f401b89e20542009c6090c0617ec112860d0026040c0a983e5054221c406494ad0d02006c717891713ee101c1b39283108a4f942a440138172022c010803b02d61c5408a8e2d0026068417d4013822a418c71688710026009411181a303163f6477580851dbe569c0b78efc810b1c5439580848347045471687150341045638a82230036276c08a81a187d60216042917e822b0bec00980250316266c00d822302de0ab408a8fd482df0f4c20987f30f2a569c0f9859902e2238a0b5c0b90116008401d87430446418c81f801b055a0abc8ad898f11d616646c5411582e2239205cc0210076272c2b488d480772744009802504460d3438a8871010a3c5c8168e2d20c645fc39383eb20be062c7ec8283066245244c8893b119d0086045803b017204541a6802112a602a4074c4f502a100861a6887107a616ac0098021019203c40748f09015213cc1bd92a7029e03d40ab95a7082615b43f89143227a082448841578b560b6208ac0b90076055c01d822313ae0f8408a80c9106e1e7443a917722be528c4b486c913860e5492e411593ae088c08a839512be3c244a58ea1114904564eb85fb0c1a088c4c586df0d9a417c81d8f8f055a006a05cc0b9038a022c01d816b139623fc2dd811506f60e544d0898b061e281c584816f042e21c4452895501520684111803b044a0a1481690411ea608bc116805d140651a4829845f20a90686111887103421d1c81f41a192aa0f64151953282df262c1ec85fb0c1a088c4eb86df22ee1b34434905f20761f94151801a82d702e4045803b044a088c68e837b02d624541e9822508261fc48a189fd118e25f20b5c3d302d60dec3d1841282d70e541bd88fb135e26244c689b7042e228405488cc8173180c30680b90df6000437689b28173557404282230e8602e4831903f00360ab4157915a82b31bbc000415790e2040c10b88a51e1226841ca898b061e02a41bd85ab09ea053c95380f5138e53c416c88fe8117055c1fb81030115055e01d83f7011621c415083ef0c0617ec1128013004a183448b913b07ca107c93b86df00361bdc6ee8eb112ce39c475a833106da2622045c3fd134100ee0ab89310076223c10b894907ee022a01dc157126200ec35c892507e60f4c045894910e224840ac8e8d051a279449987f10fe644f43f2879502d616642cf8943127a13cc95494e7128105ae1118157007621c40ac902d20c6248411481f903ee3b7c0b483250e561c941ac89288117055c498803b04461c6c2d2834d0342250c490815913ca40b404587f3056635fa0abc1030076101c48b82a1003638ba01dc03b02ae097c498415791de) (q (ReplayFast.packedGroup 6 0x45f462248278aca085c65048258b321d862dc84d0891f16642dc85d51072210489e87f90ec105ae247816a903b47a44ab9440824b1664092481ba34e2dbc4398133238d20460bc8cc4901b16e48e6408985260222405c39b044a41d2403c9ab2b7605e466e480583de332a17cc2f901be00a216bc2d7147e05c454a47fd9566137c55647eb88f211cc315844c8fcf0fd45cc47d5956a137c55747d380ea477a3e8c5bb22f51f1633d87bd8186122a112c7c5044a1ef23e2c2250f891ed63b487b48f8b0e3c1c58aec8f7b2bcc1c68c7a8f6b1d2472d47b1870e2eea3d7c31b0bfe4bba3d5c5651562009c54247a98aca2a723d2cb0315251e365818a8c8f130fdc41c8fab10811dce2bb93d08edf1594529476d8aca15a451f42f985f200a23b5d59f276211da3b4c4e309ca341a3b3c56518d91d961fb840118950966204825885f32ebc9b74097872a08e404b82f88ec30fdc5cc950f18fd1c060d987008eb3159467347558ad215945874751891618142fe86f68e9f0a0c675474b87724fac5d7473b8b9a10248a58215036a05ba395c4e309ca336a393c56516d91c3e2728b748e1306cca6d4705a5964362380c1ad00511bf65d783ca8df700a40e5954c8ddf137c55146c387462c4a35ed1f116251ae603c80288d631bb4943950e8d4322dca6b83568d1308e48b982c50e4a3aea33bc38f1cea506a1adc3a51611002e1ad800a8ce30fdc50a45098d86058c28446618d261a3401d464ba966242a324c6ed1965190e8cc831a8c7f1be400086218dda334230fc3d515ce564230ad5a527124e4c32a88ec8c1f0f640fc41c380de070a306ce9f24f518268cc8e048a5f0fcc2974603a31652ea2b9c4830ae517ee20c91db1e7117c610d8c4e8bdf1bb470645ed9c2645a22f3c5bb0ec21d7a2b7c56f168516f62e187dc823b08e489b4003823a000a223c11d088d166e08e875884a30474128400b823a002a2c6c11d0e9515ce08e85f08adf1a9c6164105820a35a22abc4690a4915260e690108a6b370c3d281388a6716946d1452f87e2313a291c6a50fb9135e47090ac87470e8c26b428389c60832093c2830e3d049646c8127024a04cc8c34521880a4f6a28dc6ed16c1146689e92708a1b10247458215035605ba27ec6ab09be52c2269c3f707a247c417e913489a3175442087f91605133e8a184cb8fe221a420984c98e2223d2260c3f505fa451490e44b582363f0a1b4c403228644f41b487e489670f54a4891332bb106a6a4a81a91b8510b62d2879310d2356c69b442b8e7a534a1b2c5a308060b6c1b294c48353047436680611e2245dc77d887302aa05dc89681a9106e43043c643c18b5a038c2259376855f02a40f3426390964a2a08ec42d08560474ab7887b04c61e848a885b90b3220ec2ea8dc3098e543c4d34263855e098c08e842d085655bc43d83c1174e543c47e43c1823a10b4215956f10f6157ca8789ac855f0abc08e842d085655bc43d83c0855f15a408e4263823a098c157856911ad098e13182af023a16e42cc842d085655bc41d85d50f4221ec48091511b86131c4e042af823a10b4215956f0fe621ec1e983f72b021c2c2094263823a1664216842b2ade20ec259879d0fe60abc25a8419114e228c1e983f7082644ac131837b02d222e444881b117ad12d6157811d0b721664216842b2ade20ec2ea84b30f3a1fcc4e083d307ee531420a8133115d0abe25a811d0b721664216842b2ade20ec2ea84dd055e13044b7810f1a8d130608e8599055e098c26089750c022722260c11d07fa10b421584b30f3a55bc3f983d3082644ac1bd816911d112d608e85b90b3210b4215956f1076175426e84b30f3a2704a6280c92aa224e2259c11d0b3210b421585b90ae5047608e8a22894f0f4c0d385c11a61123e33b91be8903022c8f4443d87e648b221cc7030e3d10d60b8838d22d90db620385cd06da283a214c5cd02a60862213c3cf2bb1104622284f12b9212da1e0d50f11a50eae05d81e321fa010401443a38eba21fc8f84375832e256a1afc7c50fc60d7a1b6c01304290dae1ea95d886cf042c083802886bf21f4534435d89e64a021a6d151098e370a1a4c5ab0e7a177a198c86b0f2a3f4439d915e864b1724960431f822a00a4225852686171b648bc42fb9e0621ea176c5a5063d0abe216842b05f50a8e1c28e9485231be40004263885a10ac2df949d12ed097e0b4830a845f1fc4581422da54e4a5c2f1411d823a08bc484822f045a13d41318427085a172c14886e1141227cc2ce88630d96156c2b3886f13f2097c46d422f854608bc157425f904e02ac0d8825f0a3508be11685cb11ba098c214842b07ee170c117898723e21aac43e887f11061f8c3ae87f909b603d49b8819713721bb41c2837506ee0e8c1688410845f170c11685cb11ba1694117887b23e2524c4b742af8546047448f85c304c60fdc11684f5023a10b421585a50f0a1f9c43d887329ce218c48992a9121d0a8e08e8919052316ac16c822d84c60a8c26e84ef052208b44f442a385da0a8c08e82af132a098c1518325191627ba192d1f70f2a1fcc48589b8855f222c4ca88c482b31be40ac42a3855e0a8a113c445044e1b246ed95c90d02219c91042af864a169c940833104c6047448985a5055d0cc695483258b4a0c9413183f7023a0abc19885c31232) (ReplayFast.packedGroup 6 0x196c98484f70cfd039e3a5820d040a173c94791b101ce4dac39d8559a51e46c41498405292e039c1f282c30e7e46648cb917927f6463c12586e304da13fc4fd924924f6229c03c807511a216142ac48a59de649fc432474b841a08142e788a526d612b4202829307ca1cfc27b88d10e963bcc92488a706725462453c40505260f941ce831b233223b4a4b8be4914b08142568253841a283c088873b0b9a101410a829307ca173c39f84f70e2a234403f88a30d2613fc2a2825327f24d0423947af802208ec3d7407f85260f9403f48a38e521a34a3a48a1880a0a4c468873e913f0a4c0f6873b066a039c44c839c913701d48f0474ba516358433f44ad80aa001c3408f1481f703ec5974205840a08341f284ad023628a470381ed0b9a101c74385e70e96107c44cc339058112b61068a0f040a1664256488789fe22c242fc569159d214e3139588900b115c3288554895b23c425641f5a5c607d23bac47908e618ac91f46578186554a2f3c407174e0e7420f45358bee467a256c4ad0bce2cd2256cba51cf62c9a17cc6b52125081610683e5040a107c203811b077a0ee41db85cf0e7e1ad491884ad09ba13dc19a869722f216c434782c70192037c25284ab0cae020c057809b05f220142d98535288205a43ba46578b9e1cfc445885309ba221a256c11b0cfe02bc32b8697058608ac42f84ac8caf195c25648918cba481a14ac295018d223e02380430a4d01be037807329a1222e04584570cd211da438c47308f20134335844c90af0f942e68a0f27d608540da8e07175e0682424cfbf20be04a47b1465789ca138c5838b75124632e2257c9d50a510816106841b07220e5c2e7820509fe21c427b9437095e046c70385cd0dce0852257c5cf041a0f941cb820510e213fc27b943702d247a426e841b0722283c257809b08ca477c2aa85510cae16042d98b3301921dd62cc8856895f13fca1b91e90eea111478584af01ce356437392f903160f2c81a80190576212439f82850cd2022a2b8d2af1d3e15c2438c20d08360e5c438811b095a15a475c44ad84b63eda102c88b0236222c102820d08360e441f285cf03da173427b8e5f1d0e0a54061883d058e0b0425681910b21222e10284dd041a0e441cb85cf141e13dc443808304f21cfc34b82c5019214d6562875501f214d2443c5991e162b1406485bb0bce175441c883b22861e540fc81f507420f6410381c915c90816106841b10e2046c106841b072e0e4443885cf0e7e1c540c783e50cfe026c053827f04f21ad4443917905f216c434b8b4503de0b0c1df9543032e222c283854b0409222e3aa84e3111908162c8854f08fa113c562875509c60812443d2850ed200b484a870d211d21c61f285cd141e08540da91a3014e09e43a5815301760b0203fd1b100fe0b0a437d5a3058d15c62b881b890db49bc10647498b161d22433cb1916465364578486585260f94a7091b0838307047a581d51ea9206e40d8b5290c3283c106485f89c63a9475c8c991206331a14fc5f3053d21662c5883c90af175441d879503e9214e38081e8909f07bc8f7484da8e60b12424d1cb251a1552422c40507ca4a2c4fd88452332465c8fd94aa908b10141498269251600643214633858e18cc160483d8b12094c1e5482fa286525240dc28317011d262828253206a00ea221d23d069e474a106c443154e4434106882f0ff61d2440d482f888620ae2b28cf2904f04043e8481ba21a173c221872b1cb51ea62d78ec48e9b11c402384788887443440d8731041a1d3422185b90aca1eac3d484b31571110e886881b041a1d3422147ab830e5102221c48d063a0a843b6856523d2111422194408edf1eac3b7481b8e9a173c3a385cf09ee1ff484c47b58cba194423c47a5830250da03ec4ff0a9e01f4960478d87a61d823a6c74d041a1e341858749891a13fc285820d063a0a842e787490f49110e1a79083088640fa3d2d1e9088a420c2219437069e40fa3c6c74d041a173c3a387fb0f691d5e1808bac8e9b123c2718599083220ec3ab820d07d2173c3a3909909ee1d34398919117cd1d5e1e98599091e106442087f90ec220ec3ca91f70b9e1d1c63087310aca085c637448f8aca3452106c20d154e123c3ab820d0b9e1e94ade881b10821fe4213878c903716dc2cc8d4915591e96247820d0f4913562db847f09be13523d2d163157d1d5e40d820d0b322a4c1e787790eae16e452895910fe61fdc3ca87ef225617540b494410ff91d5e106881b09fe15a451e8fe90dd21d5c3d2481b841a201e2b28ab6891f2a5c106c20d091e201c40d8ceb0b32106441d8795135656ec0b494411cf62da2412c1692881206e40384ff091e083440d8599083220ec3ca886b135656ecab8816928822bf44ee8fe90cba45dc67285af0a521b4c37b481b841a33aa403c48f041a173c3ac8599083220ec3ca886b2af2201c8bb95bd19e9123e1068c8709c616dc2cc85d5107244f4a878c7a841b0834247881b104a1e543f98b02904b44ac0b494410ed1206e2cc84e509c60e2c40d88250f2a1fcc5cc83a516123452412c5cf2af2340cade8d168ec30c046b6448f841a138c64c420d8b32123c20c883b10821e543fc91f7225605a410694410ec2242c63e420d904a1664247841910761e54a6280c923ee21043fc88270aca0fb4648820d0d2e)))) (q (q (ReplayFast.packedGroup 6 0x2b840648ae922a6202a176cafb16462c7c5828af110ce0df417648d7961a2bf457a8ac30b8e12ca46ac19d03362d72469c2990051233e02495b0834306848eb48c7ab8e349a18cc4df063123161f482931b2a26fa45fca9b14e10e861d08834915f15843e2863e914b043c79e821088731be405a442d8fe210b44f2421787aa0fdc10b84cb0fe644f443584392b011e8e3d195d88f8b15a41378b0a8b6f2ab4aaa8c26835345dc434914303510c1e8ea810307da466442542638b6e3534131426f84de1bf4183826f115d0c1e13787c50b2a0c1a3e2c01d14f11d2e3e288a5091509be13785cd11ba1d2a137c26f0ff922e62e78c64916b2c144858afa84df15a475b826f0ad222d441d8795116d09be2b488b5107222e42ca826e90172c8c64e8b0484df1d2c2e78747227a0a4c53486e9080616ec137880b019245cc44a48b98ad222d441c874b10761e54202879b052622de54d8ae0916b16ec2ca8eb70ba909be2ea88a9107656ac13748b1968e1a1c5c648af803a173c07788f6912b44f48a19495112a065c76e48a781ae291a452c29b05e52286084810d0051227e4858b6491332e0c2968b3e911f350c142488d9dfe4fec340869300aa39547358103021a3ab2436c14d029e0104078476f88023f323a5c74b18c216642008d070d561dbc90848618ad2159456d48578b6e46e4131483d8d562e023fec569158d19f633e848a8f9f2a6c60747af9246331a3b7c5691d6d1d2e2b4874a8cfb19f41e5474b8e962c4c41c87698b6e098a3a5d13d0d7a2ba2394c4e514810836395820c8d6300343d744fd880213f2253c3fd0d6110461fd84a6871316b42084229871208a2131c5951a9106861318121034110d61ec84348dfb1da43fe46ef87d2544a0acc53102b11b462228a1a8d8b007431f41d180da0742359c2731cb112b609084ac8d1f0e44351463da6d60a4c20295b707ca2262319c3f51a6118666ac8e168c130484699429787060a5a2accce309ef137c67544b59536305218cc3ff104d0c1e2dc8d5c85f30fcc17e89e4853b15a4589429787a6559a13fc3d11d0909de081917284df1bb4579426398b60bfc60e425395561a1c53a420d8dde2a82102c489053906866d8830317e904a60978f5480c70f645fb401d841a007403194d281cf19343e7406380c6007410685cf025254e45d3840505260f9439f928f0e961c5424f91b124920684a4b8205036646642c280e6840b101414983e52362356430494968253083400e80632a722e9c1f29541114a10141f2928b13f6465c8cc8d1910963c541024063841a0074202806307ca173c129945f072204a42ac82930b9e13dc3fe8e3d06720b043068ea884a7083400e85cf04a6098c2ac936a84c7094c106801d080a0a4c03183e50b9e13dc3fe873f0e2a4dac71e83cb114e007c0088319249203ac1314253841a0074094936a840b101414983e52362356439a8e04825307b4106801d080a0f9444f825280df011c226401d803a018c535403780de223c058401d841a0f9401b8129003904c636286fc803b083401b80630542108c00e91cb04e609b413a8f67207e428c84686190da100de102820d006e0f941374037806e0834102841b023608341c883970b9a08540da8e0710ae09fc34b86a3026109be20f84070235081601b820d07ca173c13b820504e609bc20f83b9251e0b0a13bc037041a018c2e78a0f0d6a1a3c39f91790ede1114445420580c6007635a801d151104c603191e905ae063c18340df840a1aca01bc0df02360a5c03185cf006e04c413b92ed09ee1ff488a4131852e037c03185cf09ee1ff47db905720d241141688a7f06c204c201bc0630b9e13dc3fe803723963edc82b86b5111a4e64849403780c61ff42e784f7052e037c14082871eb63edc82b9069208a00dc84282d10c9a36cc098429781be08341f282f904f212d40368296896b0be4139820d072e037c03185cf09ee1ff47db9057208a28c41688a4914fe066409842f981be046c106839701be018c2e782f909ee1ff47db8f5b200e0734518430795323f9217cc0df00c6173c0cb84f70ffa3edc82b813105aa0be2098ca81149204c453f40df841a101c1f2841f10c2083420385cd03da018c1f285cf072208549f581b501be20f40d084b502a613dc3fe8e87018638fc319859107961ca418344b59c0e2182183d46f15f1037e2e6820d080e08545d38861077e0f940f683c70101018e10680df29a6018a094d3970235018e03180df041a0f94094926f060e01b49bc8297276e548cacd4307841a037c937825b1f8504a6094811b01be2b4a13fd1e928820d2c0c5412981be21b2031c6b501be42b4831820d07ca10842038423081a0a8425a82d502523d9c13f82732146413c31e830700c5190e94c956c8b1720143364335975e0b0214bd22725220b02102c2971d9d039e149918f0636154c2c583ca81bf173c106820501ce190c3a58ba701be23b403b927b251e46c206fc5cf041a081407386430e9654e45d3829307ca1cfc947849f23620cd406f8701233249ec03c918f0aa91d2e94589fb0cb654e414983e50e7e465c947919922f2127c8d882c30dc60cd41cb825d01be3a5c08a870103cd190e1068205095a039ca9c8ba7080a0a4c1f285cf2a821d2c779924910ca525c32188a08e970f94aa0928b13f6) (q (ReplayFast.packedGroup 6 0x196c12e807b0cc2096419f85752b3100460da809f00220714114824f24de024c5f1424f813e1d1c3fd8011038a3b8412784010666338467885a302e6331467e424f98b231ac73788ca836b004466a89231711024e1f6823907221a2435080e1036a0c5404941b5872248c41dc913a81270634a3d86d90d12366c0818317012619841309506813f08a404f81b5052607b4305808904224664a8a41b58022093c0da8c80849f0044212809f080a08a4149824f14262e22127ccbd16c6168c3cd8ff2813f027c65441b592462d5a04fc229084a00441f68715054a1c1415381ed080e49bc2e68a0f0bce08549f58107032e06d40a981030476027c16282c10d26228c14587490cd20a1412783d915be33541878370854f0a943eb82a716a11f5e66a83d919ee284c3c990d116f11c160088d29134a3352329c00d0315109667e801107ee343c2918ca882fb07a41a581e2802305f4008822902c31a5c07282c522f24ebc212801a802305f4069801129022f8a008c22902fa034c008913911b62f8a008c22907da05f4069801101c205843298293080a5504161824b0d6317cc8cb8e1e8ca72f8c11483971b0e460c1f786b51712346c63a8cd51952171c35591f1070221f486c87e3116d058611483ed0e2a1a0415e82bf00aa194c202954111a2211408681410206213c0b081e28ca72f8c1cb828981520a04144865523c601ec0f442fb8b5e194a008c22907da05f406995b7002205f406986b1174e0bea358cb891a3631d4687840308fe1aac080881f17c61374aa8417d845256f40be401185261014aa088650582234400886b10636466447646efaabe4efc1b345a187ee38221c3c0a924a90dde33d94aa84ef0f5c146827686eb56a4078811523690d7ea5985f8856f167c408422997c633541af8377045233f4a9c8c7507260f9c054913b23020edc5c486ed146e29a469288810f4e156c69482b70152346c91b810106e90dde58f8be306be08a467e839119aa44ec9e2840718ea0e1c3768b8914d2066443e88810fc61e9c1bb895b05ba0b442d0435f86be2f8a173c40505cd0d7e1148cfd06be30f465483d707ce55048c08c7519aa39a45c4435f99522c7c61e83d719aa1bb41af8c75051a346c2e1953286bf2694694860106be2e2236acbb5061e2f020ffd38d241607fa2d0c70521b5103e2789318854b0dfc1524353851a170c17642b787d60d4c14482810daa195443c8de723c50a9e6288a13188d0a961c68c80845316846878c3d056e103c5c4810f045208440d781ab01c651e45f1422999aa0fdc2068b1f070608a465488cb24ae3492114ccd5163e0e0c18782a707ee0f4417282290fe20a943f2440f99aa0e1461e8cd507a221da199c8cb1a490a9e1f883d1081e0a9c3f942b7987a31d42698d1a85671b648f442a782e20c3c3ec879503e60ccc19b82b3054e0ada2d0c40d091a05f42d085a301ae363a2d0c40d0e8e12340be838f07ee168c4658f01186a1fec60045238b463c02217c0ab03d105e63eb817885f71be4667800084ef1aac496417d9a1e33f413b80d3085e05f46978b890b4226c41838d2919aa2fcc17d8976860f0a4c183442f8a4605f204bc395012d05f613b87451129025e04b817d0ddd10ae06d81030e0202440f4427799fa2f8c06988e50856148c13b8b88885710bc5c489b1021e34a466a947912ee0324215887a885f30f41e8842e91cb1d1c44acc750d6a0dbc68d452387a610be2178cd48a33146444a442f8b8e10bc1c2852291c70f6468286cf28ed2296ab29204860f0844204810f035606bc452810328f109de1088409021e06ac0d78306812f0a4c04b417982f209da46fc17d030600a213bc6cf120d025e04b827691b70ee41db8395246110461c284108443087c11087e48a7b0e0464b44db8a7a136a46cc0bb023d144628881fa91af4f9c90c48b78dda0e04176830f298122d62d38528885f171c1fa86ed070a369ca8b80f510fa220c17a87e30ff2093c217837290170f84708423387ee1e4c3ca82331e85095e17e837d061e095a34ec9cf160519e6790951688571e5443340d381a62c7a176c3d92a65034e069880b0cf210ac574873d24de0bb456346798482353c317868107ce1c5434e867916162b8445a8ae9051a100445b83dd0f26450c3f2830d00aa0f2c2038b13243a2b1a45ac73d2969219e2d194c49017202c57488b50fe244f435e480b90162c2c5828a4107ee3a541c28afa8c971bb4325480ba90a2b1c57d89cf11691b0e00087030e0e427a329c3ed0e6651eca67433f867e533a1d3cb0102f22bba1b2c47b0ca611ca069cb1f1616034c1b28b230a5a2b821b2cb0b0d862c8c520916901a21e4c8ad91430d020e9c5638d7700fe0d921d3ca41074e1d7c57446c396162c8c27a86c315d21ad458991f10d5621ec58890928d8752141d38ac6888f0554223443d86f60aaa1b2c6c315d10bb60138b12823b065c19240d396160bb45828a4116462bec1fb843d01a6034474a8ae915c2456cae6837d05261a0408e8af085db0bb45828b23163e2bec1fb852d15c20d9458e897710f637bc5788a2104722b521b2cb23290a2ba45828b130b42170c23f91f110f61e5443583310f0a267495d851116310bb646b8ac705da2b1c57d936d16390bb61768afb164616845828b1307aa14b41b28027204a) (ReplayFast.packedGroup 6 0xc741f9889507fe54b443c87a5158a21848ab885f07a20fd405685d30ba2053c0a880f5019224323d2c5030f49197e1b2847b0cda18a43138dda8567197c18e83f3004a22541ff82b3037a4e0443c48958532042424380dd018d21e62788089029e054408680e28567173c159865f863a0fcc2e78747278a217a221d1bb2612197c2aa4025891e142c18e88790abe18fc27f84452106110c012903e90f315d424785cf05670acc39f4877880a099a432c44509e211c2427c3031735212e4788a6a904f14c421c481191a609a23ebc29b05ed01c603880b08edb0f742cc81f687ff157c1ff47498cd219ac01d4729a68a1d2417a42a78e520a9c51d474985e246648cb865911f1165614983e91e39123e3b688612ab61d521ffc569063a0fcc31f87c50e76159458c84ff28d90fce2af826e8633173c3a3831884df09bc31f43198ff60d0a137c14b07e6090c1ff848d04de0e4c2e7953b0b2a0c64246826f0f52123a1f9c24307fe1234137839301fa173ca9d848d07e609ba264c14f029a024407143ff84860ffc3eb814b09921d223f2c0271a0d1c76223820689931ea426443ff8fae052c3e283ff0b2e009c3aa84ff0b5a15a435e880b10f50ffe3e283ff0e3a0c2c3f243ff87fe040438e87c510221f9443d84ff0db216643ca931d02d207dc1ee8c3087ff0ffc2dd82090f4e2204408471d8ad21c72408c5690d791f9601387548faf090c07e87d70fca2dec1c988e909e202ac00d814f0ffb004c0f447e5803a1f923e1ca570f862d223f2cb470f831f0452a47d781fa1ff23e1d55b17051f062dc8ea52ab11e6e2968c148ecf0074554852d14e11d3e2b28aa48e3b009c58a46c7829a52fc0a8467790f647c21b8c02719d5090e12183710cee33e42b48b1d07a616ec2b28d21030e02ac668838529ee18ca33bc14b06e219dc36385990e3a085c68f471d87a616641ff921d02021e848a191870f2a137c895816909961324a208d108993159426446c782960ffc68085970aca33cc40e8559104e33aa33bc3710296159433b84c90f521f1233bc565056613260138d1486e303f45c380fd06e22dc41528b8c86e303f40a5837107e71ea41c3c56517090dc63e2837106162dc41f98ac71c122e121b8c7c506e22dc41598ac70cee2e121b8cb7105fa2d1a121c63f003a0dc20cfcea514a9052e0a58c48803702ac00d414b8dde067c1c983e30296165c07e84c90b761b1c3a78187070e44e41db83ef06a20d542f782430d924efc21581e5275e065c340871d040d0e1e1c9818707c644e41db838722b91d3e1c983e322720edc52d856510f6540462647498b9e4fc2363c31f0dde052c3b386c717e91d0e22382088d8f14b419f87ab18c1132626483930aca2d3c0c388e889931b1c5248565169e398429686c91d262d320cfc0fd0dde052c0cf85bb0b2e07144bf8c5b07ea0f542658565228644a410484470f2a1e743f9887509920aaa223c061088e07da0cfc597042e2d2a001c5bb228644f4a38912904124544ad38cc5033e131c00147058f261c2c3e1414b8296157c638414b98f21bbc3d48766806b03940a54003806a000a377c56915d11b1e59b801d0bdd0dc62e781a124cd03f61b880fd1892316c203913b175917fe2ff952e8d27300c64a921919590dc61b886930d8e2e9c2af8ca48d8f0dc4350c56915e11a4e1b880fd19191a26363831a8cc303440678bf88c170bfc60145e79a2a47fc68f437181fa179c305940b0b9e1d1c35a83710df21886310911f0c931aac67546218dd61922305c5e701fa502c3a78aa68bcf03f42b48b05080e44ec56a43c190d61e541f088371fa21c8406481690d0237b21b7d3610d8903f61b780fd18910dbe20685cf0e8e03f435a836f1931098608581071e4a04541e0836681fb03f413085e706e217be37c85ef0001179e20685cf0e8e179c3fd87668bcf16642b4821715d5098607e826106e215d637c843189720002130c40d0b9e09843a387fb08621f141a144b98dd61882218c261081a173c3a387310ad20a2e1458ae084c3166410b8260884b13c4113438985fa3102130c3d307e62c8c68f86ab04c10dc637781830dde06c404e81e28517134c58942618b721f7433781d51d8d03f607e826114fa0fdc1458431063e2fa2145c0fd04c21fc489e950f1885098607e826105160dc42b48a3486e30cfc3d4856515090a2e07e8261054a2a2a130c0fd063e19c45f783f709c6166445486ed17d503f607e82611526134c2af86c514dd098607e831f04c103f607e828b063e0dc42af85650c7e1ea455884d314ed0dc620685cf24ae1db207ec31f01f90a9e2728b0a81fb0a2c15383710b320c041f9856507a644c42dc80fd18550dc63d4833f8abe18fa199c04125390a9e145840d0b9e495c2cc82a710821fe43c642a788321d52145c28b054a0a9c53d831f8abe1b12153c3f305fa1f044f68aaf0abe15940b4863f28822ae2152c597042d0a2e20685cf0e8653ca130c59907a644c43b087f70fde10645fd425d87fe538a12cc5a5085a0c2473395a6849f16b418f4229888a488424284b9280e0e220dac6811e3105867af81d31fc5027e7e981cd1e95024e0078d6a8113028404a8028802308a40088161045256f4008c22907da1c5404f81b503da0044149860b021e10240448e6b10960bc477f80e10206))) (q (ReplayFast.packedGroup 6 0x2fc427e8c2c843f087c1ec80d7051e0a340fd859b18c6203c93484d4844f30947788c5e83ff30647788c56835708440cb81af194e06ac644410baabe042c0838115036209aa0d7c381061e129a0d5c211035606bc39483e724e646040ff416b821e0d9c07e816b0712089c2f8821b06a6330a113c10f071205ac1b380fd0bde089c9b0416b821e0d9c07e816b04c209dc1c485b907810e262e681b109fe15447f4889123d109de087836701fa05ac13085310b9e1cfc13b86b5088e52042648cd884c313c4130855f18e505ae1c4810f06ce03f42e786b50822132c200816b174e0f9c47091810cde21ec668876f172d05ae3a3816b088d132e208810f06ce1ad407e85cf0a62111c1f39181178613264bb887b0ede2e6a223c6f90e8e1882208c10f06ce1ad407e85cf081a1d1c50684d702d71c542d681ed02d50e2608783670712316c1f39181021e0d9c5d643898e2a16b40f685cf081a1d1c1c48c7102d71734aae81b109fe15447f48ee9075a19740b543898a6217ba130d55d2abe0edc130427781da30141fb8389226a09da1b3c8dd042222542bf81af0356093a1a9d1f1044f1f8443d41e7956a2a2c27e8aae82932acc3558a88821f079c5d38565021e05242cc80ed0ce22ff4615841910821fe42138c0883cf159408781e70abe344a0f3d55b186d052660b955b19cd043e2b28ab7021e03f42b28149174e157c6648c331a260d4c634414981fa052411381e718a9089e07e809d06fa0d9a04ed55d076e06c4aaf8599198a05a4aa1809d03c5052607e8149044e31520a4c149199230cc12b8c68829305241b3cc09189a134c660414992ee44cc213410f8aca03b44d88729021e16e42cc8367029e052426e80c90baa46e430743678abe326a04ec09d06cd0f066698ef1187509de8f88d1e83cf339c0f38676844f305c6738cef04ee32c20f3cc170ede32c20c1c7290422043c0d781ab01c605220bdc183014a07aa0aacda12921049e44a84c9021a038ca8e802881db0c741f98227024e0f4c07688790f46166427b412781da009443c953916e103b60aa812701da0c7401283c10a16071411383d303ce05ec3f98795099e33642088d2c83cf055418e80250782089c1e983f501da142c0e2859918821d9c894844707ea16ec0f384ca844f00941e095390bf505ee4858bc282ab049c01283c12a7216ec3d5859902aa1f0c2ea87d109ba14b4113855f19bd055601295390782049c3d585bb02aa17548fe855882ab20ec3ca8839228616ec285831d004a07141ee81f903ee0354065874f0412081c030815502f61e1c2c6899f034e2712093c0ed063a00941e0850b038a1ea409383d317362f9c22384cf8b2e0fd42dd842d03ce3882223c025030e1e543ce87f310ea508c47a837b1171049e18e8025078254e43d4859909fe16ec0c3850b038a307468083df024e21a44399143225a32dc1fd820703cf450c1048221088d049ead992190d924c7467140ed804a0f040769539030e173c1ca80a90eb21e6c09383f507a61e240f38197099e44a23c4c7890fe2450c894819703cd049e2cc85bb0f561f0c2ea84dd03ce065c3e8812710d2450c10383fb0abe32ca093c3df2432049c67147d18abe33ea3e1c839228632dc6ef8cf88f57157c60c479baa72495a3acc02501da02a41ca83c1030e1ea40f381970eb20fd41e9912922861fc42658789921633623b3d1430fe20f4c265890b18211d66012953907821ea43ac84ff0b76061c2cc85d5183a34041ef8767263a15623b3c6c90e3e20bc43447598b7620e48a19129040e1d3e1fd8cb681db03b41e0940d00491c1660f8a7122d2304a2fdd10d0ff513de10b8b66878321e41e0838686d30fd454d87051505000e2dd85990f12175409283f50006087c1b443c1878215943258ccc878315941e08024882f338c54d8795107613dc2ea43c1aa7233ca18cc0af03d1083e73d8c3081db0094076820f0f5215d2076c025082e061c07683c10abe18fc18c876728822a8220bc3c101da0c643a743c1882e03b41e085fb063216642dd889907f61f44676879b2ab2336c26e82268bf70f040128417030e03b443c85fb07263b4c3648e610f8517eeaad8b6a878303b41e083190b3217ea1e0c41701da21e4012859916762d241c983c11076106459f44178632105c2cc80ed1cf61d6220bc0ed10f20094a9c872687831e54435883722be228c36483c0863354e401240ed804a03b419f83190f5629b452c852d14c503b6092840d10f20094592833f1022061c27f8b29082e1fcc3fb879510d61fbc07648b98d923b4a451c0d1019e2cf244cd55b195d17ee60385fb182903b63e188f50d924c749fb80ed11322dd23e8c4e301f21f42107c879041d223652f864b14c1212e8dd92ef0caa11e2107c8110b32212c1078839227a29a43768565177920462b28b308e5308440d781ab021e102404e80a9102107fe108810f0812052440881ff0e52013423b487988120094430d55d0ae9217e45f8aa086331594533402587fe0c644308025063a0fcc42f8569052603948b98599159a085c56b431990c2009418e83f310be0a4c45e87c506312186012885f063a0fcc45c945f080a0fa414987151119217e18f80248ba739ec68a45d182d21db2012c02507ff22bc3e282b3904e1be406c8af6804b0acc01284f12132) (q (ReplayFast.packedGroup 6 0x6a6070859482cb0c741f940dd863a09ba054c1650d1100360e288ae80130c1c07e400381ba16ec054800d0b3203b40018c03234e21cc3f780090ba9000e00180a91881000e2af80dd00060f9c0548c31000616ec054800d0b32009c0048c3917ea08042ea410f888a56ec30781690192083470d862f021d018e03185bb0b3229e476085d5107220ec8a187950ade2094add40638b3203b459c8a47167e2d0c1ec8419041e5102006c00d0b32018c05481ab168d0556a9081a8801b03b40318003001a0552100c8392a82146206ec0a900c62d1a054c20101ba02a42cc85bb0dfa175441d8795153616da106ce1b286e140436f420181ba02a42cc81550abe0804ab087930f2a44f441d950f043d08062cc85bb15662aec07f85d128810376031800302aa03b400680a901ba2a6c13b95110f250376076820107ba1f9413b82e701b908062cc85bb192a083454d400d801a0802104c0ab088a08242398ec308f5080605584f1040208a41cb816d081d080627884450cbd00361f38201072e55040068288841f3b4441d420d81fe3262054c0630f82000c0aa806301da2d641ee85b901522e341f3820d2a822d4c34d8b64841b018c59a40a98a5a10945bd404b9d7e42a2006c0a907ce1a44126800f001a012cac34201815607de348844509e2079e1b2866d08f505560aa8565186d06ae1078a7882ab018c0aa85650356079c2cc85d283cf055440341ab94a6556c5be419f848a4e9c0f541778ffa07aa0b6c0ab0ffa23a20aac565000605541cb8bdc82ab05542b2840302da02a45ee416d8b7607ac0f48169032e57043b6415584b2000c031856502aa10bc1cb881082ab065c0d78b5e824b01dc425400b8ce61ab4241885c8013309c26f8c308007000c0318009001608342dc859902da175441d879510be067c0aa400b8012000c03180ed00160fd40928177155629d43bc8a8282ef018c0048003001616ec09281ab0b3205dc26841ab81da29bc54884df04c1002e2cc85b90016228ca6287951076106438785d4801716e42cc80ed1496291c751800a833f166473d417782ee08ba001c00900063074675955b154d05b659d8b6b2ab62932001c009033e04942cc800301da2a5c113816d0c7d067e2cc806301da067c5ac85b90baa20ec42087950ff244aca628201168d000e03181e7024a2acc53c800309822a22001c2cd024a03b454b80030355079e2cc80ed033e2d642dc81e70ba905de8a1913d069901861e983f70465002e2ea883b10821fe43ca94c5040244aa004c061001600241b88c5a80c3002c2dd800900c2166460e8417112a157c1048cf88017018c5b8800982ee00240058bf5004e30c2005c06102ee0024076800b01ba3a343f240dd98ce098c630400b8b5a157c0058209088a13c406e8487096d002e638800b194903ce0f880f2801305dc110800901da300c1668003181d00262af81f70b320b3409081c516060da42da80090fe107de0768c9503ee086a13bccbf198e215c3e7422182ee018444a822107a60fd412bc0ab04670e2c442422181da157c652820981561114278944108e6116408a417780c2018c0768b59168e05dc5bd8a9b0f2a20ec12941778abe2e1c2cc816d8716209466240ff8f261e548a1913d10760d342ea406180c220aa005c25707a616641fa85bb05f20bf411987f113da07e48a1913d044205dc0b680cb2252082439b853b01fe002c98f425784ae000e1e9842700061fc2004c3d307ea16ec8a1913d0006082439c84c707ea16ec89480090411086e3b48c9880c3086c12c856507a60fd45ee80a9110a0df4666400980c213a441087770f16002212cc0ed0aca327a0fbc3d30b3203b441c883b1082450c3ca87f9225207dcac8819702d20dec1578bb684a72e043b48b7a8437018c1c341e7907621043fc87952af2183cadd8201168105ae0c981ef2541055625a8cda821f39f48e940f38b5a1644243824e80c7086c0b5810f0436055431f85cd03624b04079827700c6079c27184e50e5619c461041e78b321ba42dc85d5101a20ec3ca95590e09018e079810f0436055431f82770b3203b403185cd03624b0437481e70faa08341fb958110f644f4435872104a6137c5398a9115ce0ca412c41e781e6043c10d81550c7e09dc2cc80ed00c617340d892c10dd213fc2a8844f0b72557c07a955d13620fbc0f3873710f621fc435875d0e42094c26c86ab09aa2a0213bc10f043618fc079827682d72e9c31f40f3821e055410d80ed0c7e557c079828f09fe17340d8855100f204648f484870176091c59940f389fe17340d88551081203cc03c811102d50a3e27f85cd03621544960865d03da1c547748485090109de2e681b1258207b427f85510b5e1c542a1865d0dee181424580c32abd0986aac859915222a3c06b955710cd08061eb83f704020c8445d422781da2a5c5068aa6843f1064663421b82b205540d541ff8cba4cda0d5ca9f198e556c607416b822a50da0aac55f02aa06ac0b5810f021632ec2968c0a82ab06ac0aa821b01f905562af81ab02d6043c08580ed11ba08442d9819702aa06bc5ff4155835e055464941ab821e042c0d5855f19a106ae0b5810f021603b40ac85990b720ff445981ab01fa0c3c0ff822707021bb4a8782ed035e21ec43e887f032e1e543f1875d26f60dcc07a8067043e) (ReplayFast.packedGroup 6 0x22043c2875d0f4e06aa012c003087200940088ca322c634aa012c43902de02cc0ab9485194a36a41c5852f07a205e417e827f0fe2009466983db199105be21c816e8403169c16c41f780f2494a0d7cef50192279c03040ff8b522272059c0ff0166059400183f7035e2dfc69541af80060fdc2df86d729ce21f43f181af2b1e30fc1838c77116e335a0d7c00307ee1bac1c5958f06be2e2a0b2c003195102ce07f8165016506ae2df825d0d56040426d40b38e8232b465285a50166546c64f887b0b4e520c2bf880a82cb03fc0b283f7141a2dfc61d417998d231cc5d88c4e82cb1d040bc8307150e1be40b286a30dd644842ad86cd1a4d03fe07f8439194903fe07f8179941a05be5c3864b19a105961e78cd118e23484012817881ff000c0ab8010803b007446440fd8e1a4162076cf63213e3e8482540dd81ba35c487f870b2235037636487031ae21c4488040a98e0e000204ec00321ae43547f5935f0a2a4702045c08b17be1b345d9408b8d961b3c5dc40638c0629a2030d31d0a5615fc25585dc80b3172c2864027a7ce1c7a012c38119ed008e001823c803b1fc48a18f6a80130a4c1f488c500b20b02001c00301da059401240038ad2000c00e800915e1007610080030d41003689e89771905000e006801d00c210940068023003a1664a6c9571004e16e40018601170a03fc68a40278ac253646904023801a00740308425001a536400e80091631003600e800d0ad20024591401d801a06bc00e85690aca157c362863f004620740548a428047027451f953515b5007600e833e801b003403080630006022c01385b109e211148f480ad1116008c3454027801a000c03080270116018c1f384050d22225438a944123d207dc369808903de056c0ae8d450b16115c432408b801a002485b40638b32002400183430b721804562875501fe55c406e400d835e009c00184050abe1b1424785690b721b1485b84ff001a16c42cc87150006018c0f685cd0b223ae424284870baa20ec3ca95bb02d2221c294844b011610a40b7815312f61974a6840638b722904362800d1d725564031400d801a00740d58abb2ab22b72013c0fd0012009a07ec201004f08942e78de2804719d489240038ad2008c2af8ae90006002436240238ad203f41418b1301fa009c00181210d8a008c5d3843881fb06bc106820f0b721af443d88810f2a1fbc2cc802300c203f42ea84dd0c1e56ec06481692b09083e2008599147a1aac75c9210841b06bc06e4027804e0a0c58981210401009e01180fd041a0a9401180fd041a083c013828b2b7e2c8a107c02301fa00240018a0d0d890836200831d035e2bfc51c86ab23e201842cc921110f613743ca95bb0c1e05a419683a6835f000c0b2c009063d009e030801d0abe2aea011c1af0012009c01185691581008e013816516b208342008027004619bc4b5887a841b009c0d78009158d009e2b48027035e00245744027835e15a401380091625080618f8002835f06bc40d8a55035f06bc2af86c500061bba0d7c1af0ebe1e9c4408283053a0dbc00141af9512009c559414b956e0c0c61b40dd8aca2c6200ec7c5003a000a054c00315c6556c58a409d8aca2c6a04bc3d917a10246200958e80c300241ff403583ca07a40488114804720f45a94009800600242e7803507ca14840018009006a54e400d8405013a0a4c0548061192a326426f802280c3159465a8ccc806b02742cc80dd00c232dc1fd800301561bb46d388a901ea137401a855880c302740018009015616641fa8061119a0e140a580971785052e10b8c8481bb000c0048293117a02742dd859901ba15642ea8839227a543c65b40dd815602741fa88cd070a03742b28ccc81bb037404e85cf24ae043e646810b8c96320a06ec09d015615940308cf30156000c004809d00c20a4c45e83ed0b9e16bc3a3872f0d920f642dd85990ab2175441d87950fb207e406482c10456549c65b409d8006002404e830707ca52642e7873f01520e1a04ec00300120c1c04e810b16e603745aa83e916b6543c8c8887a8217000c004830701ba02745aa85cf24ae1c9a04ec00300120c1c1e9809c81bb000c004830716e2000c1ec8009060e02763d18b648037039400d4009813a037404e80030012157c100409d813a042c055810f004e331c0d7819717b20e5c217410f8b7616646338c5301fe06bca7c95ba821716e42af809d0d6a042c200810f107a19bc43e87e308022d941c088b7166a0e5c86c410f80060f945d3918117c1042e00183e516a62e9c8c08ba8813b027408580dd8296157c06e80271931042e04e84030abe042c2e787470006100c2cc820d0e621564908864918b5042e1ec8256813b000c04e810b0abe090a085c00916b102763b2855f013a2dc42e787470d6a42b42b28cf30216238204ec21b0abe2e643f987950aca2dfc1c5831d0b32083c0878b8d013a348a10dc21b07de157c1fb840118e255745a5421b8b9e1d1c00187310abe15942cc820f0b7215642ea8839227a1ce4679864911c2042c5a5420f87162e643f887f7227a1fbc2dc873911c20274129420d841a009c4de815519d908364b9815518b9008e2dc8599004508061378b5881530a4c20283e52a82534ca9c85af05f61a04392805511a221140548109021a045429440f381e6093a0d5c2a701a5))))) (q (q (q (ReplayFast.packedGroup 6 0x540454f422f880e1cfc49a422b8e8a42b20e3c5e3252e17720d7c5470ea216420bcc04d02a1051e0d6817f2a85045e7ed8f5529aa54da071cf7903aa3e7203bc6d10b02323a017c8b116f5001e0f881ef00aa1a0407180051a6a00a403b806d005e001cadb811702873af46a7828e822f4f14adb80550d02163c2be84bb097a11a444740e7833606745b2402f8286038c0028d3503de07c401492db00aa1a041e283b3058608e40c58e9f00ee01b403c805700aa1a041e283b305860b34206936b04f600bc2558e2d1a7a38f47148e39026a039a017c48d1ba234f47148e351c723904017864d28a900160a181ef03da0012071c14303de07b408b8005914204340a380050092038c069896302cb374469e81c71bfd045e1d98405083e015434083c5076603d408b95b705861edc06480550d0215f41d9873303da05e208bc1f103da045c96d800714d5050e1d98405083e07bc1bd8393072e0594450810d000a0324024804d028607bc0f881cb2ac615f4953956d04b20be4471825682cb0e5c02a868103de07c41e283b31a6a00a403c816505864a740038a592afa26146c04165872e0e4c0f781f103961daa0a2c56d29d104562d2853c821f0ebc9d5407184e601c2085d35f011b20a4144400d82ca02345ac800d195a042c74d8c8c821705940468b5902162bc464183f1001a32b42d5822f194a26c4953955f1892137407a810f152e13cc64c8e231929043e0468b5902162bc41178ca51362312464183010d6e3262085c38f021610340e2839b193e0714a13410b82ca02345ac85cb00c22bc41c7810b152e0fdc1388e951929042e20681ae801b043c652810b021e32940468b5907c2051464a8115152e20d40068792828b05940468b590b96323a087c10f15e21c6c0468b5902ca320c1fe8145191a575c37691ff000214d494d8c9f0a8e169c7134145821e2bc40b28383052e232c11587f2821f02345ac810f152e0f8417d8c8d047a32944d88c490ec2051464c42fb811a2d640308c9f174e156c652423d821601860468b5902ca0184543410f82ca02345ac85cb021e327c0309482821f16740878c8d07aa05940468b591906521462483f9004a557c07a8c9902ae170c3558c9523e211fc43d881f0f2a21ac3c292d90a22457a087c08d16b205942e58ba709ea3294370810b8ab6327a046c10f05f6042c54b823d194a02341938af085f7059408594cd152d000e001935485f3000c36a401180060042069c00301a50bb60018ac885cf000c6af42af80062fca153c0031b8d0a9600191c28547000c273429d8006287a147c00315790a2e0018d2e8513000c2b54283800613b213fc00309d509de0018d2884df000c5c44263800633f2130c003163d09760018c3c84b3000c5da425780062f6a129c00317c5093e0018d1a849b000c63a42458006343a121c0031a4908ce0018cd48217000c654840304662bc41268ca50216169c03085df0bc615fc64c8e530f421e5412281690a4e093c60194d30485093e0018ca91536375c64a8cad0952353a085cc9f049a3294085823315e252045db424d800632a409085c9047a177c1a485a9195a325406885ed1892534c077869f136a3e2a119c4031932394c3d08795102a09140b48173193e0934119800309fe32a42e4873d1a9e1a044d1888709ba10dc6a08c950b46126a126c563194909160018ca91fa24f8c6568c950e7a1cc460183dd0c0d090e6248f23190508f60018ca90e7a08ce0018cad1952172408e8c9f0d465284365937f10d205a489e8b9f14d215dc38384bf254e11a484f411d8806171c198887b0f4229a410386e9023902360308c9f194a0234085c00319521cf48c68cac80c3018428581c504662d64085863f021e000c2e08ca913321cf465683e10b4a100c37594e71b4e21ec44087950f4e1c72085c00304662d6465485a70a1607144cc85c909fe042c646873d195a0f842d285c70806202c5cf87a10f261d0c103410b8466042c5ac4233952e08f45d38233191908f60018ca91906172c31f823d191a35dc4bb887b10d6000c654873d195a34dc3408a971932323c64a8693074601fc624423d952e08ce0018ca919060fc42d3928109de0a8c64a422f82b2320a030c0031952169c03082d916b102360128c8c80c3000c65485a71932043c39e84f5195a4aa42ee83e10b4a32942bf8403011a539c364806110f614a41f2879510d605a46418d3703f63c8c34080c922fa3122115c331193d06be64683f7022a2d640d78ca529ce22043d39351004a2bc20d7c0031952049e27a92a880c3000c3648ca9195a1b2c27a8c9f25523294375806110d244f4534811516b101860018ca909ea4aa46528c03195a0f7c34985a51a6e1a040d78c49290a22545ac84032a1a22043d388ad15e2049c00c8060835f000c65484f5255232942d3936110f61e540d741158006080465440618b4e3bd408a8060845315247b34227817605049ae42258fe60b92110c293164245f210fc3a11ca5086e2e48270842f189c9ad420f8e2e1c6401d420d819e03445c941ab87a62f420bccb352b2e2f9a094d05102523e020b7c3ad275904de0018136816f000c7aa900103d20734069400b8b7e0fdc2d2842d0a5a450c89e94951b8629a48a886f10a7e1fa405b84cd0015055e2d4835c816711fc8f8887b10fe) (ReplayFast.packedGroup 6 0x9841bf82cd049e000c2de40cb801a032c09b823d00220354117826e81ab002c13089230465032e0068137047a095c13182330016098442d87f1227a524c127400b82ca08cc005800d061e032c126800b01aa0032005c00b072a094a080c40d0049032e005837b0466032c13b954b0466065c0d3821104dd035612b81150465032e12b800b046626c413780cb0726548400640cb84c6095c4d8826f0b8e12cc119400b8466040413b800b047a25dc44187f9019608cc1318137084e0032065c10104ee032c06a824d0812099a06ac10104ee002c0658233047a25dc44187f91b5e1e3413140cb84664db4137400b8016095c008810104ee08cc1fe897710f61e5443580cb049a54e49b5800d07c2097418794bb0b4a34dc8af82430ee20abc1b382a904de07ec1978ba08197002c08082770466032c12e9185049e101c791826e819708cc080827712ee21fc3e6887b10d61e5400582570b7e0ff414e828d07be235c2d28d3722be1dc43b786850d061b241868313062200341f1835502d2061c0fd824301960ac406a84fb04a23a4416f82e1099a1aa42b9400b80160044181400b820209dc2df82330de6098ca8b887b04ae00948828011020209dc2df82330de6098ca8b887b10d6095c69b82cd04ba0abc005818304dd0406080824d0352098c4d8826f0c9608ca0d4c10110ee0932080c1a901ea557c1378101049d06a61668003036e06a400882cd228209bc5d3822a835308f41808263174e09bc0d49140836f06a40db8ba704de0b34119915110fe22043e687a705c6256c35a836121b106de0d482cd05fa004411e813704c608cc00683cf06fa1f742e1824e83530b340014165804608f2086c38d0019031e23f84e10939006e14c956b018e0bc48cb919906ed0016202953f07ca0a4c9b5801b000a0b0413c826d29fa08841794005824e4dac00d8397278a063c1f284052a7e03940028e5d02ca189c27a80ad08f500169b5801b072e03940698127278a063c14983e5290a10141618d5904f209b41788005021a0f2c8f0809e82cb034ca4286810d3201543e391fb1136050404f401ba6d60a4c202953f0d62006c1ce81650c7a1c643a98d58803713d420282930d620f94093953901d202ac00d80e103524fe4450824b024a11cc3ef82c3036e0bca0d4c29304d23cf488c81e282cb101414986b126d6049ca9f839d1dfe06a431e818d1142039444993111e7a034c9ad81650c31049e093857486a71bac28d427b84f6235465d4063966a2f740318be6869b1b341a6416d81d202ac0b6814e86a318b4981434d8d9e349a0b9c17102e632821a1cf1100190cfe2d580108663009c5cd868717cd0cb624a92b106534dcc1414321918201448a4431f82e20032183c39106a1042e28a810a8607000c11542fd8e8a43aa074c0ab01d10bee0cd8f7285f340640e68f6884571ad411540ff89e603fa15bcf61039a4032155d00d039e41ba095c529270e04aa14bc57727810a3e1c787b084f723540cc8b76813f027c0e981c91e99097e4138d2081672dc467585c5004e316c6758b7119f2168c05942598af24dd2122c773254d05662d488972a15009e0138d0d02b232fa013c02701a6091412c8d11197e159c685833110f6524c6834259848a1724112834919c508961128d11048a096401380d3071e0fdc17288cb0fe2342c89e827b2a2e15b47808cc504be003213dc6ed197d089612c802701a609148ff8d0b0662089212cc2591a19009e13d8cbf048a05646868ba705122dec6888027023a342a12cc3d30b7e1bac12c8385197d09ee14b800d19c632fc13d83850dda342c000859f17a6331429a8395051d0a5e18e8297048a338c15582891a222e9c5bd9521197d0aae6718cbf1a1a0c3c5038b7b0702091478795d682ab1e040aa4297801a103458187f30f2a55e413d8d0a851f05a40f5851500de419213dcce3197e09ec006830f070a0f4c21387f1141a1a741d48d0d16f626c4630427ba81a2f4a013c5a507c252843658869004e44f46869501174e2dea12bc011051508f6147823d14aa095c55f8e9b154e09ec14b8a9f0dda09642e18ab2852f0a3c11e8a5504ae2afc74d83d3154d09ee1c28a9e84b30fdc33c425784b2095c553827b156e218c434913d052e2a7a13dc28f047a2a1c52a425984ae1c6c3a0425784b20034366825714820e340b885a529ea2a7a12cc259156e095c2b38a4084b32a7c14783e10b4a096455d827b22921b2438f8869227a0a5ea498ab284f70a3c11e8a5504b22aec95484dd09fe0ff42d383e11aee03d420385cb03da0db40c481a50e76030c55981490d6a164427785c32926207c6ce8aad09221d8a12cc257051e08f452a85a707c21694aeb8d7700ea14c401381bf0d92056c0b1852884af08f452a840704ae44e40064257847a295454f8ba715760f842d286cd004d08f612b823d052e2aec13d83e704b25264544425984b22a7a11ec297157609ec11e828f0e7a1e0455f4297851e09ec11e8289157e548454f427b847a0a3c55383cf0b8e0e2c506863306be0adc55d81970dd20c9455b414583321b340a2423d851e003413d8aa7047a2afc12086d9156e156c55d82898b920d2213dc64b153d05161ea82ab0c6605143f942599e462aca12bcabf047b0a3c11e8ab7023a2aec9b68a9e847b0f84a518869227a)) (q (ReplayFast.packedGroup 6 0x4e60ef800300b2078437c81a70272145c31f41a7815608f41c981df2bae069c39e82411a9e3be42f1944908de534c08d825b1cc9069e31f80cb0d46093c11284670d8504f602c8393001904e623284612785016605580a50006077c1bd85750b92071c26e813900b22f249b880f5010608f43ab813c827315d400181df03c204e413180ab0436094c1bd81c5034e03245b883f704ae0b6c52742579d2a2cb20d3c5310436095c0d38a4d01a22da20d3c21b034e08f20e5c1f103de072a086c0ef0219098e00181df08ce11bc14b8a170c7e145c731930284af3ddc7c4810b1f0504e6131813904ae18fa131c0ab027208f431f80b50dd2369c07c8cea84af0dec6fe41398006077c1bd82610436020c12b8ce319d6034407c84e102721dec3be91430f2a087a12bc5c90bf21fc489e8b9f14d20a5c374825684c302ac11e425d8b4e55b4129c5c908d61184129425788ca1552129c2970aa1094667c800d16e22e8465b424f8a7214dc814405580aa3bca0a1c681028505662798158849b0f8c183403380660b9a125c1410665090e2a38508822b0454acc40e181c210aa11dc0c30e950826278820884670a5ca1b40198032194a0c6c09300c20632059c0b305f108be15688f281e713fc03e92c1035a03ca112d1132042155429d863e83b30a4c1f2840507950576277822681f719f42c840f781ee03ec59340f781ee03e45d2412b894a3ba2086c69f02ca00bc7c540d98bca4a9a05cd2810005009600981c08023004427a8024816f07ac0e080d2808b078c0914025804a03640228011067e17742f185c90e7a02dc05580d2808b03640128011021a02e4236804512d9040e0818334808b036408680b9004a1b640228011255247cc233846d004e0cfc1f692810bc60a5c29387251afa0b0c14985170d6a2384177410d8156009206ccdbb002102e6008802501a6009c05c873d01b24aa437c86c281b3004495485a301060cfc36486d9001a0c7c08683d9250256ec3cb87910fb6076419b822f074a148a05cc5e3002102de2b382328167075c1124025804a11ec05980b71d86053a05bc011067e4a9a059c02508e5018600f8019023d009601280b300c2053a059c0110e7a108a030c06102a20cfc1f680e50c690186012806128f61b6434680b31b3620cc18b874881670184012812b0616054406c8013044202da030c011004a04ac19f928107da01849d8805502a2039406992a90382214405c80b680ab038402a406180220094095833f25020fb405980e100c104ae0bb81508167004419f9281004a0fb40a880db01ca034c2ee81c10b0a17a40c587330032057415f82bd023e23441758280804b00940a84061847601568fc8092804b0cfc030917907da18d407080110482053c14b812b004a22840bf81810735009603083ed22f2038419f8011052e04ac39992a7057a18d4940868100aa09041218187004a02ca121c82d08162342030c37b00220cfc1f6928102a2039431a86d90486092c9538025029e03d40308cf916e2551c65b424b8736090e008873d299908ce6798e731a4108be5b8819b19f108ae2498026844b073c7a74115867e16ac08a41339f3e04cc87d4221851e2b2a0fcc0c30d7106d62d685a507c21e54435880b03f234dc2c381b4842354a400141fb81a21f2a0f9c7350fd906de39e8002834f0344112416d8cc23cba0b2c8a3114e293a0a2c0d1019e308a091c09f01a501ee0cd8199177d01c603d920b028a01c409181ad02ca05440a780bb108600a20b2c145024606b4038920b00f60594014823d108639b20b2c071047a39b405d81648247000c0a2920b00e211e42a5812300f607ec0dc801f255e06dc23d81a723c64a9c13881512552053c25880f105d60ba430c80050735048e03d81fb0372477c9578003028a482c03884790a9611ec0d392ef04da49249538271255216ac25893690ae20b14091816d0722050c16b8a991fe905b60d38071241611e40a281fb00f606e492480030a9609c42b8812308f64abc977826d25524da406991df23c2478c1bd839b06b248041d683cd05ee05b40f986a50b7907ee9058145034e01ec8f181fb10861cea0fdc071000601ec0d391e3290a39b411e41f38ace2a920dbc1ed255e35ba0d4c48b0cf61f5a0d3c071028a482ca254183852e000a038c14500f6077c13986b3286201c404385830b0a17242e693bb1b5647848ef8dfb073a0e7c008801f0be609cc20283e31dfe0f2c3c182e9240246bc222886c80e3077c03d81630372051427f8273286217cc35992d124161d346fd815300e22254226416d8ace2ac20b2c14f0cfe08f20a2d345241611e40ef82730cc61acc0de94d5026f52140014115826e08f206cc1c122ba034a06ac3e50c29032e1a6800c818b13d40b64023818a0f2a005c95d0869000e005823304c2000c491826e800708cc065800b04c2093c001824d23e221ec3ca87d90ede10d412e86c90196002c13085331b460a2c2d180228007032c00582610466269413b824f0b860ff400183d902e2180411e80d50dd21cdc43d87950fb214cc4d581f3086a0a2c01380cf0d920f9c152805a81ab03641194023a2f2009a001c0cb001609841198003049a008c11e80d5134a180413b40d5804608f412b80cb04c608cc005826106fe051413740038196098c1e782330016) (q (ReplayFast.packedGroup 6 0x8c07d414787c60e4489d82392afe0cac94440cd80ba033209ac395020104ce76184728263131c2618fb48257407c29b9026810f17248dd8087142d008e011859082530cc402541178df20d8c0004113870a523a012c141004904467cb87131f3103ce58b85f881670acc001821b01a500ce09a803281631914051c4c304a502660b193ba80db169c32191488013000c137826d0526002405885cb02610026051839f00da000c137826d014613bc0698121013202c4089811100120744059927e81330264058c06d0256000a04cc0a310a201b4001826d054209bc089811109de034c09080b101e6020c2358ee5022e026483240f3825202ce02481c08163048410180eb02510266396902e80db000c051812101660264036879f026501b6051839f016601b404c863f014608840a340998b9202cc051812104da09bc14980f3013202c43cf8ee50e9a0b044c1938d075a0bca04cc26d04de0a4c036813100ee0262079c2932376116422b879f1dca0b0416283ad23ce4682059c0a302de0e7c33f80f3016607040098e6c82df028c56a409981460e7c11080991f91051e37c86eb1f9604b487d4133814608841cf863f0df21bac0994099814608841cf809901e703cc26e8e6c81e703cc26e81770cfd03ce09a82211ea902660968099028e1374360409981e604b47d880990122048493d414783a23ec2098c4091e7a0862051c04d012201dc05140f38122000c02680f3025609b41378131028e2f0c59a8bd917ce3ce43d0879510d63f440b48e9910c62f720a3c26f04da2f145958bbb17963ce42d283e10f4221ac38f9191036a0fa404541318526127c34b93ce81e7024402680f2825713bc079cbc9004e2f0c59a8bd907e206aa051c0a316564ed45dd40a39786192c59a407797b203e459a404d8006013403b809101460e5c0798185000103ce1cb8b8f0846048437c85c90e124a3407986ff015e449c0f48d1d02b6151c08d804f005219fc78585d9267103ce1cb86f90e124a3407940a3800601dc1cb84230e7a028c000853519d2503494d40a3800601dc02686e90972028c1cb84230e7a04ac35191af0f9208e4ace9126825737948e580f3815e0a1a051c39708461cf438480a31bca118c95440a38d4646bc8f180af224e0d3c1404077809a000c03b800101e60a24051812b01aa51ac0c2412b80060a2404881210726018c35180cb026103ce03b84308147013413980030b4e0f9403b81210aea172419284ff035a04ac20f83b907760ef42c880f3014504ae00180770aea4aa46f284ff064a169c0ee845d0a4d01de02682650006048413986f90a6a4b2c9ac8289025601dc8e28147107e0e4c20d80cb2161051e13983e50122048489c841f0196018c098c11b109101de37c82890b92169c95484ff00ee3564277932a82571aec5d640778df213fc95495290b4e0a242e4859100ee0edc1dc841b028e028c09584a302dd028e1f2932b275e0b0c05f8e9f047d01de37c85c9051214d41f29139083e4a6c8a4832103ba05fca688459026101360018405227254fc026841f07620ecc1da80a30b4e01dc2ba85c909fe16440cf853526b24a6c41f419f89fe17246f280f30aa646ec11d8f3c80ef028c001804d00ee169c41f818500021be4953846911810616381870b20e101de0518003009a4dac202953f227204842ff8247240e000403b80af01de1c2c09440d580021c2c74740a3809a0354893840522724dac04881211756061405181a0830b101489c819302b60c62076d2490325035600184052a7e44e4351804d083e0ec49b581210aea032c06a8bab1f1e086c10640d5a0e2067c81d81e503d63cf41258fe5045e3e3a026c003080a54fc89c82cd072e018c13a83e5052603542ba85c910b20134351818503c6021c04580ed1fc906161f28293080a21641cb81dd2232154c13494590c36001c0ec404d84ea0f941498003080a44e41cb857510b2018c09092a9009a077413b8184809b0a4c0f192031e7a4ec402682c084eb000c202953f227209e413a827f0bfe481c2ba92a909fe379422e920284ff45242ba427584f20e5c0318003080a54fc89c86a304ea02440908f63109204bc87e927b1f1d09e61cb806300061014a9f91390242077413b81850d463d8c424812f1dda3e3a0c2c1dd072e018c00184052a7e44e40bf81850aea172419285350c364a6c72581f9109109de00184050d9209d42ba85c92552230422e94d084eb000ca9f91390195099e08d8f0a809b0134a0741a19de63c2a048c00304ce048404881a104de15d42e581ed2aba06c4aaf8e0714520eb41dc83bd04ea0e540fc819303c60eac92d41f98b4e13fca6881f90b2109d60d8831884df1d5c5e440918006099c5d3940b1d36575c31f819704de09d417f860b0122310213ac00d0646314a139cbad05fe2e6a137c0032bae065c5d3863f080e502c6c383e5083e0dec0068723178509b64278bc884cf1024430426389524c92129c25308a5097603284c5044a114212bc0af00c5094e928827e827304e46a5424f8236046403a95d6844b494415141df83be089416a82d1202908967d282d31f51077e809901705ba3e9a0d3c7a1228644143f8843c827b3d540e69000827309cc13a847880c7000c02c81e103be575c09e8139051209740d386e900c5069e2aa84650489) (ReplayFast.packedGroup 6 0x1561f28055000a46c41498ef3058218f46bd922911d901561f2811b00c209e4363885302a2005c06180c100aa0b1c13e80ff056b08ec33640ff88da03fa12fc28704c9096e12f855b19f100c601882b50f5a574a12ac279029d040e28b88e0810b091c042405580aa040a091c26b024508d68ae91ae8217021c052803d089e0236143826d030611c414685350a9d021e057803d089e0a1c2378183010d019e12d823c807b02bc17e8067007a023412c806f05ce018c3899069045641b2046c03d05fa018c3899064807b0bf401e907900ce060c143808d08ce0d442a7408d88ce0a1c033826d048e060c17e81d100c6153c2a88e8103b644241ab808a807b0a1c03382fd030600f42338087a6b2153a01ec03d08e20294143826d048e15f42bd827503a2018c055808724c207942a6808d01ba18dc9e986e50f06453c8b2408d823608f412d8fb8810f00f4a178063107d00f6037847104b20b9c0c18063010e00f42a6808d21ee43348118361178502360858026807b01bc11a828704da14c40e2877303b63f8428a803d011a110211ac6250c3a430a085c4932135019e052846508de019c84381c50a62018c17e81db0e2643c4879810b1fdd019e237846500c60794033942f046a0c0487942358e260c2a033c46f08ca018c85c82ff0be611942aa806300ce1c4c386920721e9019e30884650006018c0f282fd08de074488390f3203a110c865806706c208d49ea82550c8e0b34949910e846b00fc3dc91f5046a0c740c942ff88ca0bc428282fd08de074403182ff0606441c879901d0c4a00fc183844321950c2e3889110860f019c1b0830727aa095432382cd0d6a443a183c7b923ea08d49fa831d0dc64442181c46500c61c4c83342ff88ca11bc03190b883a30a1c14b84ff03a20ba217ec2fd05fd0c0638690f485ff1184031906685fb11b42308854857f18ac06c421f83f6204c40c91430f3a087a14ac027047a138467541e189fe0ba20b7c16f14890386402944a80df01bc17f8275054a091c11f81e106060a5c03782fd08e6189c0f3802d0d3e085c14381e901c20a549b581c6852b054423981e9035a46b412c91cb02360a5476486fa81c306b400980e1009250cc15f80eb1a3a55fcab591ca83c30a9414b806f05fa09d423d81e103b60914972883e85f3019c444406f854a08fc12382f9060601bc13a829705f2095c97280d480df0be412b81e5054a08fc14b806f048e0c0c180847086070a7c05793888603153406e42f985f20a9411f82470d3e18c414b8e5d285208b41f2884c85f307ac152823f048e11ec14f82f885ff0a9414b825703ba09143da82fd05f211ea17ec05109610be69c4839704590bde07480bb029d061616b88910561000e0c28002810f021c00142f3ab8a000a178ca1700050ba69018002849f093c001406d80da000a119c2330005086e10d800285cf4e0c00142e3916a000a002c00500050b861908002824f049c00140c5818a000a16fce9b00050916122800285130a24001415982b2000a06cc0d90005096612c800285bb520c00142018402000a0e3c1c7000503a6074800285b7522c001411d823a000a0abc157000503fe07f800285b30d24001422d845a000a16bc325000509c6138800285ab1b4400142d39e26000a168c2d900050b264b68002857b379400141a38346000a15ccef900050ace21980028563230400142afa292000a156d5d7000509061208002855335dc00142a5a54e000a151d24100050a76952800285334dc40014297a552000a147cc8f00050a362f2800285171b8400142878b92000a140c5a7000509fe2e5800284f313d4001427789de000a13ac5e3000509ce2ef800284db177400142658bb6000a129c5d90005092e2eb8002848f16ac001423f8b52000a11dc78f00220a7a0fbc1f7029d08be99b934505e906966ab82f48343000c279815108da05620cdcbed000505c6001804902b64d249549222825f04bc00187150b0615ec2ef874109ea08f40268e2e82cb013411e415da9da155a097c12f0006160c2bd8dad0bbd04be00185830b1215ec2ef815d08d604bc27784f503221c541e1816529aa05c41ac8f29005a391c6b2833082e30d2c29282b882cb0e443a0415d800604bc27780d302ca374c18e8d3f03420d2c72689470c4600c411a87b310064b8471b84690e1a390a097c00309de034c27a822f02ba05946e981f31a7e35e40978e2e82cb074c69f415d800613bc06984f503220f1c232846b02ca3ca40b882c1000616242c184ef08ca034c27a83bd0e6a057492081a50c7e4d240cd855d170906962b8855082e31c5434f8e47136a05c46e941658006034c2c1857b03220f1c1e483bd0e2a16240f9818f2a6e010c995801f02b6061416481a50c7e066c0b2802f1b3108be00184f509de15ec2c4822f13d6374c29482d6845f06441e383c90b0615ec38a858903e6063c99582c91d7a391a0cdc19b1c0101ce039925283f3000c2e481f8844b1c2c85440df8c9e037a110c3e306b1086614f938883af4c041424179808e05e20cec19d0336156c5af41d183b639fa0d5c5630c7d06860eb8e32827b020c0eb813c833f0894229406f8c6201ba0c2c507142d05fe0f881ef005105de136823c81af2abc06b8a7a82df297c52e952114d9057e0a88e5d08f503ee28f815e8047)))) (q (q (ReplayFast.packedGroup 6 0x2bc052804b009a095c0f2883f285e03540e5804100c2000c97882c480c31afc07d85e9000603ac05f87410dea1c54123865d0b22092c2384059800602ac057804b009a095c0f2883f0bd250bc0218041010607440168bc902560fdc0048055058a032409f877f0fea4b0a02ac0ef023a3dfa026c46f08ce060c80382f101b618fa025c0ab01c9010e055827f04e209fc24c80af0006071c23782570532089c001823d004e09bc0688110808302bc13a800300b211bc757402b8056563431480450db900f6072823f04d900d630285f4805717dca32401b803606a2001c02b000610c2015c6f90007000c144802b0502011414b84ff08c611a40ae819b0d7e0ac2015c003010e086c1448ba7007a048413c80c505ee053c0378393072e04949c69359114a091401a87010056022c198911d21ce434c0668f6e807b000c043803d07260e5c025821b008222941448ba70116010c0f3927f06620132025c003007a0e5c1c988a5010e0a245d38ef30087022c424823c807b000c043821b051207ac01e80550432010c32880610092012c9d7833080c3000c02186510512086c01e8219010e01540948003010e07ac0f481ad00c1010e001808703d607a40d6804300c601869b580610325018e001803d0cda17dc04382890436086402a86f70251010e001803d010e0a2410d821900aa07ac0bd804900860cc4045804d823a3e8a021c219275d00f6001808703d206b40d981eb04360a2401e869f028e4dac0c988011d9100f6001808703d206b40f5821b0512010c001866b0436021c0f581e905122e9c01e85770b0e090c28287490dba03bc0268ef300963c2c0a1404d80ce0a1c380816b040a4f1435a403d843603bc1448003007a118c0cd8669010e07ac0f481ad0366065c0b4821b00ce2e9c14386f7009a1814245800f03264f14030404d809a050c01786090806171c2c895c3040e164c06b81f4809b39142c88253084500f610d8003010e07ac07281e9035a0a2403780510a9a00f40218103009a089487c404d9cda050a021c14728664eba01ec003010e07a410d81eb01ca01442a6806f05122e9c9c68055047a012c198936b017a03dca538fce800703b40318289021600f4227804d03ca000c021811b03250136076806301fa14c40e281db04c201340cc809c821700f422782870502011427f936505e6076c25740fd88d6042a031c39700c503b607e816501fa05241c9839705122e9c0b7847901da086c5d382f701d2053c0bc845901e2001408f40fd851205241c980ed009a03f482f86a325320a5c27f845d033503f602680fc81db061c23d8279031605240ce81e3051211dc1c98185296e2e9c0768848833b052423b83970726062c0c282890115062e0a48393051207740f08187009a1a8c065905e830f11ec0b2c2790479052610d81e9029211dc062854d02ca43920a4c1eb0bd220fa08dd45f00c1019e2bd812f054901861c980c52816046c0308149009a019c7d740618d6a0184026905c80c30e4c062823c808b061c0c58045033a0e4c8ae81df08d601840f0940b0385077e14082a50ae906760ce8574808b011412b81e4833b0a0416d87a90e8106663899058831709dc11940d781ae033c06b80d1185104be1da812e82ab18949d98236825b359c1ca8d4282572234522411d841a17aa028c47908e6014415f40ed9de603b2081c0ef00920bdc07840e581be039207fc2470549039e36c8169055d037e06f802681cb137407280e7052a091c05c8027047a2e041e991f70f261e548a187f31b8604b49cf40e7836e09d2072c02701be039c07f80d301ca08f45008d1f170217b40aa8c672a72003207fc0e7004e037c11e8d1f17020f8441a8793228603fc497863e81ff009c06f8d1f01ce2e0408e80fe81cf039c069827f09ba0a2c07fc02701be179a073c02701ca2e9c2ba40e581be0a54663823d01be47dc3ca87f306d6347a06fc4e10479036e29c90848183039c6688199170d024e10982150812381a030c2810302230a02ad58d240a0e4c11a4041a7120a7cab28240806b00d41f28279000a053c0a6804101ca036c0568055032218b4ad082bb04ea119c13c9303271a19b405580951bf2034c0c1819b1b8a06f420d80c10555015613c8035029e053407280ad08da036c002801107ca037c030806301a6015404a8089058625341df809302e203fcac682c9031d03fe13c814f08ce060c178846d27024d6406080ff0206077c638410385de09ea07fc19d025503060c182f10205024e0c1846d05d2024ca3582208127018c1ce406187ca107c49580558c4e0ad201ac0550176030408d809300c2023c6a880e5028202f407f81e70246064c01a818a83cf030408d8055017635440a080bd01fe0394047806101260e5c0c5812281ff0e44a8340bd817a030408d80550176050408f807901fd02f6060811b00aa024c05d808f0282047c02b8079017a039413c85f30ca2193c02281e70b1611340c380b302060ada070c27904e902f607283e52b3e03fc05e823b10dd02f607f865107ca037c13c8121017a038413e84b9294e431487480311ee109f61b190a881ff09e497d866c818301541f28005080a001c1499497018203fc9c995a481ff0a4c202945f27261862060c007000a101402a8293292e193c335820f03b249249b5919915f1) (q (ReplayFast.packedGroup 6 0xa9413a82970246091c467818d26b6018201cc2790106054400a847b024e3972019c083002a00cc13c815108f211ec42193450c620362019c031002a00ac32a80b302ea04f2018c083002a004e13c814f02a202ec046808f002609d4012821b054a0a5c05b82471cba01c423d821700c21a7a012c08d005606f200ac039002a09e4090809d004a027c02981cd027a402c0198479200a4ffc02f80311ff500ce0128039013a014c0e680150086402c0199003013e09e40a8814f0176023403c845f023e4024166861300924d1499b8ffd0c764d343ad4049809200ac13c821b052e03c40c794291ba9014e13c803902a20274012809f0092053c05d808d00563d340e78f5500a601e408f805d04360a5c078818f068e375202ec08d0181014e01c809d004a3d3413c8183011a0bc406040258072009402e806a804b00e404e802504f205440a7801302c2014c0e9804304b202ac173802680bb00e413c809d004a05440a7801302c2014c0e9802b011a022c000845f0e0e3d72029c2790072053c0a8808d00e2004c0218015005604847a58fd7006601747ee803102f23f5431c80d90379010e13c803902a2053c7ad809d039a074c80380131fbd00e613c82590056020c04a8039029a010c00880891c7e118423382e7211e034c02990690152401c0e48fdf08ea47440378297048e52dc3869094815309e40088467211e0234015808b0151014e0158279039e075480381711fbd010e0568bd9007202b404a804308c209e412c82e700a6009c26382ef00e6196435786b5045a0a6c202826880a73eec1158fb2808715d405080ad00a500e6015827902820b4c06980f5015a00e4082846104f2060c0468b351b4e0c9c374819b17c100e60a0827905a6009a00ac27904b2048482b905b002a4164021846d08ce414c17384930c3a02bc7d781411efe00e4194843e815f00ac069905504f2415c090856304b9010e13c814f02a23d4c04e804303a6004c7ec4015805609e433280af029e05447a980bb108602cc02181d3002a3f62057d05b0c2609e482b825900560484057905508c2414c173849301a60a0c41191bd0ace10ea057d05b04f2415c09082ed1f5e05041698f7f092e009a055cf5f09263d5a052c3b702cd02360468093843615d2046c1370d6a023413c82d1048e02940a881a30126101c01580d3040202ac89d86a3009a032c7fb40ab8402159c5ee40a58552041c1568201015a02845ee815306f1024e09b8093015a529a049c08d055a0b44123802b01a604dc100827902a2068c01294a70d1e0e4402680cb1fc9023613f8279038d009613c814f004a0542035c279029e0234015806b04f211e4239862b012605e414640938126095405282790549029603a827908f211cc315808d00561a540dd9295051a1fac0b191f30a51024e046823f005609e4057408d84f211cc100815702f21faa035c1bd12c6058c0cd405384f2060c0cd93590119004613c8053200e027400881cf00d5014e008809d04f2014c052809320d10296050802b014a080491140a582b600ac9dd409384f207547ef406b84f241a2008c01100d609e4915406b84f200443a684710a6a09e406c86f88023014c07080a1015a09e403590330c5a0924981923f00221d0404e8279000a060c0cd84b90ac6238488b406b80a602b49ac8053014a02e4055846d0142024c015827900d64374870821d0a2a144c2858fed0596437a035c093014a01ac3268455101e1efc02980ad04f24b1c0c1938d03360d8c88b40b9812601ac32680ab08aa203c3df846d013a09e405c8567043a008480d40b98156024c04e856700d6193422a8809237a11b413c80b90a82442a05cc0ad26b102ae2b1809c814b029413c9044814b260c029c05304f23d6a044c27903e207bc0448d5480a7029413c900704f2020c02980ab050208fc4388150815700ac13c80b880a709e40558071010611e42398053281218ac0908775260605e406c83632126438406690ce80a718ac015827900a60a3405cc0b9015f0a940de40ab805602cc0528279200e020c13c814f02a2004c2f040a5839a027601580b2812709e4842408b8a9a06f2043c27f012501de00180b280cb0194262819e80df150c8e840678a060ba2031c38f0b8a03ca030d14f2341016e0c893b11dfe359a02cc3e107a63402026c31f0165001e00381d915f239e2025c04b0006034c0138c370a5a2a6c693879305be450c5c2921f1999012e67983d304f2052c0b28145009613743cc87950efe1fcc09d939f082a03d45c283ef0545012e41a8026808707347ff402b84f2000c14e8279005602ac23c847b018a091c00882a5025a4d141428116805702ac13c82f70306053c074800300560a04104829d00220dd2015c0ab04f20bdc0a780c501d2000c015826b0092010c0be88df068a01e423987eb1cba016c14e404380860404026404384f2000c116402b84f2000c11680ab04f2053c0cb80f5018a0dec021804b0056091c168826d0b6601341fb83d308260fdc3f8914304162e142ad8b86809b000c12d404b815609e40a780e90096013408a8e5d0265013613c80030539012e02180c500060e62021c0c5072a09e41bd8003038e09fc09a82508083010c05580af0082086c31f823d166a01dc87740418156000c057804102ee0152020c0590156) (ReplayFast.packedGroup 6 0x1e6440b806f0b4600f46758cb7093a036421b868103c20ac40b486c91df610d4680947b0019002604680bb01163404073800c8007000c00e80430012000c0398062803b00740db800300e600c49da8cd88063000c018802707c2100c05c4031800601cc877821b0c7d00760fe803104ee007405f802700de3e4a018c00300e6025c7db803101c9025e01881fd0006037c01380bf00de3e1a018c23f00bd007600180731f85002600180970192450c3f883f507a602e403b802701961054aec87e7001a00c41f5801d0d2e314c7058008803b000c06491430fe20f4caec801d181d00c600180970192450c3f883d307ea576400e80b9004e1e8443580ad19b2218c01881b5186d02b604b800307ea0f4c05c8277004d025e03b80030087024c06f8027000603bc340847f0b8a02b467980431a0251ec0068403012d02b603785a3000611fc2e280ad0116145428782ce815b000c3c991430159000e04980030f5e034a001c00307ea024c07980af070a331a079c64b1971000e0018cea81e308e412640998066019202ac48900c9010e2d1806f011a1e4c3cc879d0fd2205c43a84f9093a457c21b86c9008500a604c819a802700a4009400180020152008c0110002099a043c001010d03be10f801081bf000406f40e580020392076c00103e503ae0148e7e80130024008409181220042074c001049d008e014802281c3000408640db800205b200ec01d002103660fd8010818f031c00840d780520b7206ac029038d025e04b801081a300040a540cf91460042066c001040501fe000807e81971d8400840c99ed60042062c0010ae1030e00087348183000451440bf8002183205ec02905b102060008080817726ac00840b997a2004205bc001130102c63dd8010815f3a5400840ad8d4e0042055d1f7002102a67858010814b39b400840a380023a0a050c0011dc902760008eee812b00049ae408f80524faa046d1690021022e9f18010811300a44a74083800200a4743407d805245c203dc00124fd01e6067801080e703e4008406f81a20042035c00101dd01a6000811880cb00a42c84061805209ca02fc02904c9005600080292352005201ec0010052137401e402d836200b202ec2230612569c3f986c90d0203243ca89971b9d016e014828e80af0ff408940538502389a01fc03f02a9012602081e2808b04bc15940438502149201cc029050200d428f9474806f00dc18e8f1102e61a8c001818f179900de7888d268063450c3f887a10c3e069c006402d808207a2014c2870ae9005e1408045050e13fc14b812f005a00c401b8591043600a400b81af00f900a60ad91df0052030c1544037806200b402281ed0fa6000410d927d00020c1411e4033800200ca018c001005a0a5c143821109fe078415786db006207c40f7858f005201f490385fd04c60b54019c4ad047900c609783e30502164425080b708360cf4011402d831211240f0402b8a02147437a865108ed009614b82d705e6197422e9207056100860db87fa802b46dc2c8401380020a0427f80368023000411e4005814e026c014400184f200040088013002a423c84e80050ffe421a002c0050022008200ac0050026004401980150c4e06940a081a1056900160098011000200140188279029e3d6c7b08f5d1d861ffc7ac4013802200040028031011a00ac13c8121015a053c7ad8f611eba3b0c7ac80b100d206f47a64011800a00540098011015a48a40164011800a004c00886a50002005404681212452421c8f3863b0476123459a8065228100060158665000200b401280b30d4a02b4002808d17c20bec59a402d84f211e2012c025000200cc1668005002a02340158121015a02840218141114200b401c80491f0a22ac81893cb00b60a8417581bd20860be4802404980021ffc008403984f2010c0168183014200cc4508141015a009400082cd000a0054046802b024242247c688ab2072537c02d80a5037a0d1c01c82ab15a1010e0568025000200445ec813121120a9c7de402d84f20004332847080030014009800080431184021401384f201cc0fb4001800a4d1433280330062005413c82f500f204240ff80010042118401680131ea206547a681d724250086002934500660bd40ff8001045e18ec018801500863d447ab86170cce211c8ac801300423d32021c033000a4d1417a822f002a05040ac823a804b00cc002803104f2048482b8f53012a0094230934508ce494c829905900860bd2012c0311ea602b400a802b04f241540128fff00d2012482c8627260602cc00081cf1062414440781390f7e014a024c0251ffe415400a8641267a203c3df80490cea4c2c35780010cb6014e01090408093415432080251ffe01a413c90570242028c82e40438282010a012c0050049010e1968f7e806700cc0568042806700c400a82790242053c7ad803300f2015c7ac80b11ec208c423c4043811a2cd40158005016601ec002802b01663dcc2b188e0807314e48064033811a09e40a788d902a100b613c815e800b09e414b821b002a02340158005005a053c009818d024500b600a821b047609e414b82a5048e530c0c18275015a00cc01686f70d8500ce31384672606066a002c279002a0a94123821b0d3e00141164031802a023401582790106053c0a88031006600e431385750436))) (q (ReplayFast.packedGroup 5 0xa0400c800d0012001402d80ed002a0044202801a801f010c006c009001a06dc00281c503da0ab4009818f0dce077c02d800f025e00e417080530c7e02d422d802a8027002415681c502b60aa403a81bf00120f8c15682a900ea068c20381ed001a00140e280170436488c994800f009e01a431e93c5002600740288009036e1a7c4b0804b23fe2e7200ec00508c60292009c21b08ee11ec2a6854504a604bc011833b06820372006c00d038a035c0c7400d81ae00340e294af00120f8c9cb91de801b08a4002c003001a004c0ef8005001a11ac158804280272e14004800504820072002c1c5008e00140098030800b000c01f804700521afc0068009038a0e4401080310db6001400f8181062a1e9404a80f10d3e00ba002c4ff0502026c053817f000a015c01d820f00a9015e22b81b905e500c600180310043000c004803f001a0084026c567170900fe02380290012071401f8281002613fc02680a705d2015c0db8003001a0d0c5c64057838a097c37380ea809b11ac94c81b700bd00be067802f01c5011e37c8028807f55940234029801a010c01482bd08ca077a014c00d038a00fc07f846500521552023c6a3283a0f9c0db808480870a440018352807f000c018c00d170a0076001800d23fe2e32006c009055a003418e81c50062029c37382df006e077c00e846b00ce4d22018c00905be00340e282ad016e0c7401b801d0139003600482ad038a00c4006821b0139003600482ad0062071410d9123055203a49e2800c806300242038031001a44ec00482ad038a004c04e403180620024203913b001900d600482df0d3e26d406d8f8a806300241548227038a0334203808f0142011c0188035007b002416f8567118d00d600482df0d3e41ec81b8f8b0ace01e401f4031801e0024154800d0c7a03a200ec1e100da118415e400b806a1ef2004c009003a002c1c78031007a349c61b85a5016100f61c7859f28361e7443a886301623102018c01d001200c40068e1d0ace349a018c01d001200c45ee941b0f3a21d44318be680630e3c00e80090b42016469385a5199a0fc402e9566803b002c004838f0062003400e81c5009a0e3c1728cc50fe215b489e95170dda3332018c031001216841c783ed05ca0fdc3f880af227a009c34b8bdd0472373463691f11a2900c6004800b07a60e3c2d08c3701a202c42b68057199900761ad8e08801700242b38cf2801300241c7805b004e0fdc0574009803a0ae40138ceb0b4601bc0d580090f32205c063843703c20ac40b486c9196e002c00687fb1df6340200ec05b0356000c01389ff16e207b414084ff00ca11f400487970fb6) (q (ReplayFast.packedGroup 4 0x21c0014017801e01040024015801a03042ba80051362000a009c575000600b400240118aea0014aae8002801f15d400281b1000500362ba80052abe000a004c0050122000a003c1ed0007001c0018b71001a002413b87f30f2a02ac0134005800a02ca006c003113d002e00389ff0089002606a800780ee0016004800d038a001c002809f0126031401980a5025e002c05480a311360762005c0030012001c04980bd01c1001e0498009017a002c01b800707c60f940358034800f003c097800d0016001404f8011000e004c01e81608027002415481ed038a0b1c03f83bf0101001e0048011001e101c2108253025e0aa40f680bd000a003404f81c1038a1a7ca61829f181a195c03e800701020efc08783390635001e00388ec8023003c0978009080e0aa40f680bd000a00340e0806b0106030c0ec807f29860a7c6068af91239003e0048407055202f4002800d013e0704052807100d6020c8d08c0d00fd002e00482a903da02f4002800d013e070414081df00c204bc20e800f00220b8c005806480230a040048407038a161c27f8088801f04bc1408009080e023c0f68005038a005c4f88089224652946e2400d80060044006800f009a00140048017004900460e2818f001e016c14b812f09fe0a0404c800f038a063c14b812f09fe) (ReplayFast.packedGroup 2 0xc04980090002002c00d8011000e0b02001c003000a0e5400940078006001400b800f246d000e00c80150006001c0c9400b80060034049807a800f0054006800b001e15d4003800303f100461dc801080370eb40084019801e01240024003801e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38106 : (runProg 6 (evenMask 217) (s38106,get4 s38106 0) p38106).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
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
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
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
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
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
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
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
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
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
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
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
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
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
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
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
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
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
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4265 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4283 := (m.poolC true [19, 38] [32] 0 0 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4377 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4453 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4469 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4521 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4633 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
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
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h14 h16 h20 h44 h56 h60 h63 h64 h78 h80 h88 h91 h100 h103 h108 h120 h124 h127
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u36 := (R u100 Z1818 100)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s38106 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3635,(R (R Z7296 u16 16) u80 80),(R u1 Z3 1)⟩,⟨Z742,(R (R (R Z4633 u56 56) u103 103) u120 120),Z742,Z742⟩,⟨(R u63 (R u29 Z1568 29) 63),Z5438,(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u113 Z2513 113),(R (R Z6236 u16 16) u80 80),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z139,Z3885,(R (R Z7451 u16 16) u80 80),Z139⟩,⟨(R Z1036 u88 88),Z4817,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R u45 Z1886 45),(R Z5593 u91 91),(R u45 Z1886 45),(R u45 Z1886 45)⟩,⟨Z2734,Z6428,Z2734,Z2734⟩⟩,⟨⟨Z320,Z4211,Z7721,Z320⟩,⟨Z1209,Z5005,Z1209,Z1209⟩,⟨(R u109 Z2115 109),(R (R Z5748 u56 56) u120 120),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u60 Z3054 60),Z6592,(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨Z495,(R (R Z4406 u56 56) u120 120),Z495,Z495⟩,⟨(R u60 Z1417 60),(R (R (R Z5288 u56 56) u103 103) u120 120),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u109 Z2319 109),(R Z6054 u88 88),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3397,(R (R Z6935 u16 16) u80 80),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3689,Z7367,(R u65 Z29 65)⟩,⟨(R u49 (R u1 Z850 1) 49),(R (R Z4694 u56 56) u120 120),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R (R Z1656 u80 80) u88 88),(R Z5473 u103 103),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u49 Z2530 49),Z6284,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u100 Z180 100),(R Z4002 u91 91),(R (R Z7477 u16 16) u80 80),(R u100 Z180 100)⟩,⟨Z1095,Z4850,Z1095,Z1095⟩,⟨Z1951,Z5636,Z1951,Z1951⟩,⟨Z2785,(R Z6462 u88 88),Z2785,Z2785⟩⟩,⟨⟨Z353,(R Z4254 u20 20),(R Z7852 u64 64),Z353⟩,⟨Z1310,Z5049,Z1310,Z1310⟩,⟨Z2180,(R (R Z5839 u56 56) u120 120),Z2180,Z2180⟩,⟨(R (R Z3182 u61 61) u64 64),Z6658,(R (R Z3182 u61 61) u64 64),(R (R Z3182 u61 61) u64 64)⟩⟩,⟨⟨Z525,(R Z4470 u91 91),Z525,Z525⟩,⟨(R u29 Z1468 29),(R (R Z5328 u20 20) u91 91),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2337 45),Z6092,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3462,(R Z7015 u64 64),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3764,(R (R (R Z7411 u16 16) u80 80) u88 88),(R u65 Z62 65)⟩,⟨Z924,(R (R Z4747 u56 56) u120 120),Z924,Z924⟩,⟨(R Z1736 u36 36),(R (R Z5504 u56 56) u120 120),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u49 Z2578 49),(R (R Z6326 u16 16) u80 80),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4036 u56 56) u120 120),Z7533,(R u65 Z232 65)⟩,⟨(R Z1142 u88 88),Z4923,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1978,(R (R Z5680 u91 91) u103 103),Z1978,Z1978⟩,⟨(R u113 Z2928 113),Z6504,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z380,(R Z4290 u20 20),Z380,Z380⟩,⟨Z1343,Z5215,Z1343,Z1343⟩,⟨Z2209,Z5974,Z2209,Z2209⟩,⟨(R (R (R Z3312 u120 120) u124 124) u127 127),(R Z6708 u64 64),(R (R (R Z3312 u120 120) u124 124) u127 127),(R (R (R Z3312 u120 120) u124 124) u127 127)⟩⟩,⟨⟨(R Z563 u91 91),(R Z4523 u103 103),(R Z563 u91 91),(R Z563 u91 91)⟩,⟨(R u93 Z1494 93),(R (R Z5358 u20 20) u91 91),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2395 45),Z6146,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3517,(R (R Z7080 u16 16) u80 80),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3854,(R (R (R Z7432 u16 16) u80 80) u88 88),(R u1 Z99 1)⟩,⟨Z972,(R Z4788 u20 20),Z972,Z972⟩,⟨(R u100 Z1848 100),(R (R Z5555 u56 56) u120 120),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u113 Z2617 113),Z6378,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z285,Z4096,(R Z7665 u88 88),Z285⟩,⟨Z1170,(R (R Z4962 u56 56) u120 120),Z1170,Z1170⟩,⟨Z2034,Z5720,Z2034,Z2034⟩,⟨(R Z2995 u124 124),Z6554,(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨(R u65 Z446 65),Z4350,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1368,(R Z5252 u91 91),Z1368,Z1368⟩,⟨(R u44 Z2249 44),Z6016,(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨Z3339,(R (R Z6789 u16 16) u80 80),Z3339,Z3339⟩⟩,⟨⟨Z605,Z4600,Z605,Z605⟩,⟨(R u29 (R u14 Z1510 14) 29),(R (R (R Z5404 u20 20) u56 56) u120 120),(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨(R Z2485 u80 80),Z6192,(R Z2485 u80 80),(R Z2485 u80 80)⟩,⟨Z3574,(R (R Z7196 u16 16) u80 80),Z3574,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3644,(R (R Z7301 u16 16) u80 80),(R u1 Z12 1)⟩,⟨(R (R Z748 u13 13) u16 16),(R Z4643 u103 103),(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,⟨(R u93 Z1593 93),(R Z5447 u91 91),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2517 113),Z6252,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R (R Z164 u20 20) u36 36),Z3976,(R (R Z7457 u16 16) u80 80),(R (R Z164 u20 20) u36 36)⟩,⟨(R Z1041 u88 88),(R (R Z4822 u56 56) u120 120),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R u109 Z1917 109),Z5602,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R Z2757 u56 56),Z6436,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z329,(R Z4223 u103 103),Z7738,Z329⟩,⟨(R (R Z1224 u20 20) u56 56),Z5024,(R (R Z1224 u20 20) u56 56),(R (R Z1224 u20 20) u56 56)⟩,⟨Z2133,Z5797,Z2133,Z2133⟩,⟨(R u60 Z3061 60),(R Z6600 u64 64),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨Z505,(R Z4422 u91 91),Z505,Z505⟩,⟨Z1425,(R (R Z5303 u56 56) u120 120),Z1425,Z1425⟩,⟨(R u109 Z2323 109),Z6062,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3417,(R (R Z6940 u16 16) u80 80),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3726,Z7395,(R u65 Z34 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4704,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5479,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2550 113),(R (R Z6298 u16 16) u80 80),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z184,Z4013,(R (R Z7481 u16 16) u80 80),Z184⟩,⟨Z1105,Z4857,Z1105,Z1105⟩,⟨Z1962,(R (R Z5643 u56 56) u120 120),Z1962,Z1962⟩,⟨(R u63 Z2805 63),(R Z6476 u88 88),(R u63 Z2805 63),(R u63 Z2805 63)⟩⟩,⟨⟨Z359,(R Z4262 u20 20),Z359,Z359⟩,⟨Z1317,(R (R Z5196 u20 20) u91 91),Z1317,Z1317⟩,⟨(R Z2185 u108 108),(R (R Z5853 u56 56) u120 120),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3198,Z6666,Z3198,Z3198⟩⟩,⟨⟨Z536,(R Z4486 u91 91),Z536,Z536⟩,⟨(R u29 Z1477 29),(R Z5334 u20 20),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2357 109),Z6102,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3467,Z7064,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3794,(R (R Z7419 u16 16) u80 80),(R u65 Z66 65)⟩,⟨Z932,Z4770,Z932,Z932⟩,⟨(R u100 Z1753 100),(R (R Z5517 u56 56) u120 120),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u49 Z2589 49),(R (R Z6334 u16 16) u80 80),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z247,(R Z4058 u20 20),(R Z7576 u88 88),Z247⟩,⟨Z1146,(R Z4939 u20 20),Z1146,Z1146⟩,⟨Z1989,(R Z5687 u91 91),Z1989,Z1989⟩,⟨Z2946,Z6520,Z2946,Z2946⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),(R Z4306 u20 20),(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨Z1348,Z5220,Z1348,Z1348⟩,⟨Z2232,(R Z5984 u88 88),Z2232,Z2232⟩,⟨(R (R Z3316 u120 120) u124 124),(R (R Z6733 u16 16) u80 80),(R (R Z3316 u120 120) u124 124),(R (R Z3316 u120 120) u124 124)⟩⟩,⟨⟨(R u44 Z569 44),Z4531,(R u44 Z569 44),(R u44 Z569 44)⟩,⟨(R u93 Z1498 93),(R (R (R Z5369 u20 20) u56 56) u120 120),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2409 109),Z6156,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3536,Z7120,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3873,(R (R Z7436 u16 16) u80 80),(R u1 Z103 1)⟩,⟨(R Z986 u91 91),(R Z4793 u20 20),(R Z986 u91 91),(R Z986 u91 91)⟩,⟨(R u100 Z1856 100),Z5566,(R u100 Z1856 100),(R u100 Z1856 100)⟩,⟨(R u100 Z2664 100),Z6392,(R u100 Z2664 100),(R u100 Z2664 100)⟩⟩,⟨⟨(R Z294 u78 78),(R (R Z4108 u56 56) u120 120),(R Z7683 u88 88),(R Z294 u78 78)⟩,⟨Z1186,(R (R Z4975 u56 56) u120 120),Z1186,Z1186⟩,⟨(R (R Z2053 u36 36) u56 56),(R Z5727 u103 103),(R (R Z2053 u36 36) u56 56),(R (R Z2053 u36 36) u56 56)⟩,⟨Z2999,Z6562,Z2999,Z2999⟩⟩,⟨⟨Z459,Z4362,Z459,Z459⟩,⟨Z1376,Z5259,Z1376,Z1376⟩,⟨(R u60 (R u44 Z2261 44) 60),Z6024,(R u60 (R u44 Z2261 44) 60),(R u60 (R u44 Z2261 44) 60)⟩,⟨Z3353,Z6831,Z3353,Z3353⟩⟩,⟨⟨(R (R Z616 u80 80) u108 108),(R (R Z4607 u56 56) u120 120),(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨(R u93 Z1531 93),Z5418,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2491 49),Z6200,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3594,(R (R (R Z7201 u16 16) u64 64) u80 80),Z3594,Z3594⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3668,(R (R (R Z7306 u16 16) u64 64) u80 80),(R u65 Z21 65)⟩,⟨(R Z771 u80 80),(R (R Z4659 u56 56) u120 120),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R Z1628 u64 64),(R Z5452 u91 91),(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨Z2522,Z6260,Z2522,Z2522⟩⟩,⟨⟨Z172,(R Z3987 u20 20),(R (R Z7463 u16 16) u80 80),Z172⟩,⟨Z1065,Z4829,Z1065,Z1065⟩,⟨Z1934,Z5618,Z1934,Z1934⟩,⟨Z2777,Z6444,Z2777,Z2777⟩⟩,⟨⟨Z340,Z4230,Z7784,Z340⟩,⟨(R u29 Z1266 29),(R Z5031 u103 103),(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z2146,(R (R Z5812 u56 56) u120 120),Z2146,Z2146⟩,⟨(R u60 (R u44 Z3068 44) 60),Z6614,(R u60 (R u44 Z3068 44) 60),(R u60 (R u44 Z3068 44) 60)⟩⟩,⟨⟨Z509,Z4446,Z509,Z509⟩,⟨Z1450,(R Z5314 u20 20),Z1450,Z1450⟩,⟨(R u109 Z2328 109),Z6070,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3434,(R (R Z6944 u16 16) u80 80),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3738,(R (R Z7402 u16 16) u80 80),(R u1 Z38 1)⟩,⟨(R Z904 u20 20),Z4734,(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R (R Z5484 u56 56) u103 103) u120 120),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2554 113),(R (R Z6306 u16 16) u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z188,(R Z4020 u103 103),(R (R (R Z7487 u16 16) u64 64) u80 80),Z188⟩,⟨Z1111,(R Z4876 u103 103),Z1111,Z1111⟩,⟨Z1967,(R Z5656 u91 91),Z1967,Z1967⟩,⟨(R (R Z2835 u120 120) u127 127),(R Z6484 u88 88),(R (R Z2835 u120 120) u127 127),(R (R Z2835 u120 120) u127 127)⟩⟩,⟨⟨Z366,(R Z4270 u20 20),Z366,Z366⟩,⟨Z1327,(R Z5201 u20 20),Z1327,Z1327⟩,⟨Z2189,Z5954,Z2189,Z2189⟩,⟨Z3208,Z6676,Z3208,Z3208⟩⟩,⟨⟨Z545,(R Z4496 u91 91),Z545,Z545⟩,⟨(R u93 Z1486 93),(R Z5343 u20 20),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2363 109),Z6114,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3493,(R (R Z7071 u16 16) u80 80),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3811,(R (R (R Z7423 u16 16) u80 80) u88 88),(R u65 Z70 65)⟩,⟨Z953,(R Z4776 u103 103),Z953,Z953⟩,⟨(R Z1787 u36 36),(R Z5527 u91 91),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u113 Z2603 113),(R (R Z6344 u16 16) u80 80),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u14 Z262 14),(R Z4074 u91 91),(R Z7611 u64 64),(R u14 Z262 14)⟩,⟨Z1154,(R Z4946 u20 20),Z1154,Z1154⟩,⟨Z1995,(R (R (R Z5694 u56 56) u91 91) u120 120),Z1995,Z1995⟩,⟨Z2965,(R Z6532 u64 64),Z2965,Z2965⟩⟩,⟨⟨(R (R Z405 u80 80) u88 88),Z4319,(R (R Z405 u80 80) u88 88),(R (R Z405 u80 80) u88 88)⟩,⟨Z1354,Z5230,Z1354,Z1354⟩,⟨(R Z2237 u108 108),Z5994,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3320,(R (R Z6780 u16 16) u80 80),Z3320,Z3320⟩⟩,⟨⟨Z579,(R (R Z4538 u56 56) u120 120),Z579,Z579⟩,⟨(R u29 Z1502 29),(R Z5385 u20 20),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u44 Z2440 44),(R (R Z6174 u16 16) u80 80),(R u44 Z2440 44),(R u44 Z2440 44)⟩,⟨Z3546,(R Z7172 u64 64),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3877,(R (R Z7441 u16 16) u80 80),(R u65 Z117 65)⟩,⟨Z1019,Z4802,Z1019,Z1019⟩,⟨(R (R u100 Z1865 100) u108 108),(R (R Z5573 u56 56) u120 120),(R (R u100 Z1865 100) u108 108),(R (R u100 Z1865 100) u108 108)⟩,⟨(R u49 Z2682 49),(R Z6404 u88 88),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R Z298 u78 78),Z4194,Z7688,(R Z298 u78 78)⟩,⟨(R Z1195 u88 88),(R (R Z4987 u56 56) u120 120),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u100 Z2069 100),Z5733,(R u100 Z2069 100),(R u100 Z2069 100)⟩,⟨(R u63 Z3016 63),Z6572,(R u63 Z3016 63),(R u63 Z3016 63)⟩⟩,⟨⟨(R u14 Z471 14),(R Z4376 u91 91),(R u14 Z471 14),(R u14 Z471 14)⟩,⟨Z1381,(R (R Z5264 u56 56) u120 120),Z1381,Z1381⟩,⟨(R u45 Z2303 45),Z6034,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3366,Z6879,Z3366,Z3366⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4622 u103 103),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1554 29),Z5425,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2505 49),Z6212,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3614,Z7245,Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3679,Z7345,(R u65 Z25 65)⟩,⟨Z776,(R (R Z4679 u56 56) u120 120),Z776,Z776⟩,⟨(R (R Z1632 u16 16) u64 64),Z5458,(R (R Z1632 u16 16) u64 64),(R (R Z1632 u16 16) u64 64)⟩,⟨(R u49 Z2526 49),Z6276,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u100 Z176 100),Z3992,(R (R (R Z7467 u16 16) u64 64) u80 80),(R u100 Z176 100)⟩,⟨(R u93 Z1082 93),Z4836,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1943,(R (R (R Z5628 u56 56) u103 103) u120 120),Z1943,Z1943⟩,⟨(R Z2781 u120 120),(R Z6454 u88 88),(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨(R Z349 u103 103),(R (R Z4239 u56 56) u120 120),(R Z7816 u64 64),(R Z349 u103 103)⟩,⟨(R u93 Z1299 93),(R (R Z5038 u56 56) u120 120),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2156,(R (R (R Z5824 u56 56) u103 103) u120 120),Z2156,Z2156⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z6626 u64 64),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z518,(R (R Z4453 u56 56) u120 120),Z518,Z518⟩,⟨(R (R Z1461 u91 91) u124 124),(R Z5322 u20 20),(R (R Z1461 u91 91) u124 124),(R (R Z1461 u91 91) u124 124)⟩,⟨(R u45 (R u14 Z2333 14) 45),Z6084,(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,⟨Z3455,(R Z6976 u88 88),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3758,(R (R Z7407 u16 16) u80 80),(R u1 Z42 1)⟩,⟨Z920,Z4740,Z920,Z920⟩,⟨Z1729,(R (R Z5495 u56 56) u120 120),Z1729,Z1729⟩,⟨(R u113 Z2558 113),(R (R Z6314 u16 16) u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R Z218 u13 13),Z4027,Z7513,(R Z218 u13 13)⟩,⟨Z1119,Z4887,Z1119,Z1119⟩,⟨Z1973,(R (R Z5672 u91 91) u103 103),Z1973,Z1973⟩,⟨(R (R Z2839 u103 103) u127 127),Z6496,(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨(R Z375 u16 16),(R (R Z4283 u20 20) u103 103),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1335,Z5209,Z1335,Z1335⟩,⟨(R u44 Z2198 44),Z5964,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),Z6694,(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨(R Z559 u91 91),(R Z4507 u91 91),(R Z559 u91 91),(R Z559 u91 91)⟩,⟨(R u93 Z1490 93),(R Z5350 u20 20),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u63 (R u45 Z2385 45) 63),Z6130,(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,⟨Z3500,(R (R Z7076 u16 16) u80 80),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3821,(R (R (R Z7428 u16 16) u80 80) u88 88),(R u1 Z89 1)⟩,⟨(R Z959 u20 20),(R Z4784 u20 20),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R u100 Z1800 100),Z5537,(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u113 Z2613 113),Z6358,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z270,Z4088,(R Z7639 u88 88),Z270⟩,⟨Z1161,Z4957,Z1161,Z1161⟩,⟨Z2002,(R (R (R Z5703 u56 56) u91 91) u120 120),Z2002,Z2002⟩,⟨Z2991,Z6546,Z2991,Z2991⟩⟩,⟨⟨(R Z429 u13 13),Z4336,(R Z429 u13 13),(R Z429 u13 13)⟩,⟨Z1358,(R (R Z5243 u56 56) u120 120),Z1358,Z1358⟩,⟨Z2241,Z6008,Z2241,Z2241⟩,⟨Z3327,(R (R Z6784 u16 16) u80 80),Z3327,Z3327⟩⟩,⟨⟨(R Z586 u16 16),Z4547,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u29 (R u14 Z1506 14) 29),(R (R (R (R Z5393 u20 20) u56 56) u103 103) u120 120),(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨Z2475,Z6184,Z2475,Z2475⟩,⟨Z3564,(R (R (R Z7190 u16 16) u80 80) u88 88),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3881,(R (R Z7447 u16 16) u80 80),(R u65 Z127 65)⟩,⟨Z1029,(R (R Z4809 u56 56) u120 120),Z1029,Z1029⟩,⟨(R (R u100 Z1869 100) u108 108),(R (R Z5582 u56 56) u120 120),(R (R u100 Z1869 100) u108 108),(R (R u100 Z1869 100) u108 108)⟩,⟨(R u113 Z2714 113),Z6414,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z309,Z4202,Z7707,Z309⟩,⟨(R Z1199 u88 88),(R Z4997 u91 91),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2083,(R (R Z5739 u56 56) u120 120),Z2083,Z2083⟩,⟨(R (R (R Z3048 u91 91) u124 124) u127 127),Z6584,(R (R (R Z3048 u91 91) u124 124) u127 127),(R (R (R Z3048 u91 91) u124 124) u127 127)⟩⟩,⟨⟨(R u14 Z478 14),(R Z4390 u103 103),(R u14 Z478 14),(R u14 Z478 14)⟩,⟨Z1385,Z5280,Z1385,Z1385⟩,⟨(R u109 Z2315 109),(R (R Z6044 u16 16) u80 80),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3385,Z6912,Z3385,Z3385⟩⟩,⟨⟨(R (R u14 (R Z695 u13 13) 14) u16 16),(R Z4627 u103 103),(R (R u14 (R Z695 u13 13) 14) u16 16),(R (R u14 (R Z695 u13 13) 14) u16 16)⟩,⟨(R u29 Z1564 29),Z5434,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2509 113),Z6222,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3619,(R Z7291 u64 64),Z3619,Z3619⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3639,(R (R Z7297 u16 16) u80 80),(R u1 Z4 1)⟩,⟨(R (R Z745 u13 13) u16 16),(R (R (R Z4634 u56 56) u103 103) u120 120),(R (R Z745 u13 13) u16 16),(R (R Z745 u13 13) u16 16)⟩,⟨(R u63 (R u29 Z1569 29) 63),(R (R Z5439 u56 56) u120 120),(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R u113 Z2514 113),Z6238,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z141,Z3886,(R (R (R Z7452 u16 16) u64 64) u80 80),Z141⟩,⟨(R Z1037 u88 88),(R Z4818 u103 103),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1894,(R (R (R Z5594 u56 56) u91 91) u120 120),Z1894,Z1894⟩,⟨Z2743,Z6430,Z2743,Z2743⟩⟩,⟨⟨Z321,Z4218,Z7724,Z321⟩,⟨Z1215,Z5007,Z1215,Z1215⟩,⟨(R u109 Z2116 109),(R Z5789 u103 103),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u60 (R u44 Z3055 44) 60),Z6594,(R u60 (R u44 Z3055 44) 60),(R u60 (R u44 Z3055 44) 60)⟩⟩,⟨⟨Z499,(R (R Z4408 u56 56) u120 120),Z499,Z499⟩,⟨Z1419,(R Z5290 u103 103),Z1419,Z1419⟩,⟨(R u109 Z2320 109),(R Z6056 u88 88),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3408,(R (R Z6936 u16 16) u80 80),Z3408,Z3408⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3690,Z7371,(R u65 Z30 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R (R Z4695 u56 56) u120 120),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R (R Z1657 u80 80) u88 88),Z5474,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u49 Z2531 49),Z6288,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z181,(R Z4003 u91 91),(R (R (R Z7478 u16 16) u64 64) u80 80),Z181⟩,⟨Z1096,(R Z4851 u103 103),Z1096,Z1096⟩,⟨Z1953,Z5638,Z1953,Z1953⟩,⟨(R Z2786 u120 120),(R Z6470 u88 88),(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨Z354,(R Z4256 u20 20),Z354,Z354⟩,⟨Z1311,(R (R Z5052 u56 56) u120 120),Z1311,Z1311⟩,⟨Z2182,Z5841,Z2182,Z2182⟩,⟨(R Z3183 u61 61),Z6660,(R Z3183 u61 61),(R Z3183 u61 61)⟩⟩,⟨⟨Z528,(R Z4478 u91 91),Z528,Z528⟩,⟨(R u29 Z1469 29),(R Z5331 u20 20),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 (R u14 Z2338 14) 45),Z6094,(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,⟨Z3463,Z7028,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3765,(R (R Z7414 u16 16) u80 80),(R u65 Z63 65)⟩,⟨Z926,Z4749,Z926,Z926⟩,⟨Z1737,(R Z5509 u91 91),Z1737,Z1737⟩,⟨(R u49 Z2579 49),(R (R Z6328 u16 16) u80 80),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u65 Z233 65),Z4042,Z7552,(R u65 Z233 65)⟩,⟨(R Z1143 u88 88),Z4928,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1983,(R (R Z5681 u91 91) u103 103),Z1983,Z1983⟩,⟨(R u113 Z2933 113),Z6512,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z383,(R Z4294 u20 20),Z383,Z383⟩,⟨Z1344,Z5216,Z1344,Z1344⟩,⟨Z2229,Z5978,Z2229,Z2229⟩,⟨(R (R Z3313 u124 124) u127 127),(R Z6710 u64 64),(R (R Z3313 u124 124) u127 127),(R (R Z3313 u124 124) u127 127)⟩⟩,⟨⟨(R Z564 u91 91),Z4526,(R Z564 u91 91),(R Z564 u91 91)⟩,⟨(R u93 Z1495 93),(R (R (R (R Z5359 u20 20) u56 56) u91 91) u120 120),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u63 (R u45 Z2396 45) 63),Z6150,(R u63 (R u45 Z2396 45) 63),(R u63 (R u45 Z2396 45) 63)⟩,⟨Z3527,(R (R (R Z7081 u16 16) u64 64) u80 80),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3861,(R (R (R (R Z7433 u16 16) u64 64) u80 80) u88 88),(R u1 Z100 1)⟩,⟨(R Z983 u91 91),(R Z4790 u20 20),(R Z983 u91 91),(R Z983 u91 91)⟩,⟨(R u100 Z1850 100),(R Z5560 u103 103),(R u100 Z1850 100),(R u100 Z1850 100)⟩,⟨Z2626,Z6382,Z2626,Z2626⟩⟩,⟨⟨Z286,Z4102,(R (R Z7666 u64 64) u88 88),Z286⟩,⟨Z1171,Z4964,Z1171,Z1171⟩,⟨Z2039,(R (R Z5721 u56 56) u120 120),Z2039,Z2039⟩,⟨(R Z2996 u124 124),Z6556,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R u65 Z447 65),Z4352,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1369,(R Z5253 u91 91),Z1369,Z1369⟩,⟨(R u60 (R u44 Z2252 44) 60),Z6018,(R u60 (R u44 Z2252 44) 60),(R u60 (R u44 Z2252 44) 60)⟩,⟨Z3341,(R (R Z6790 u16 16) u80 80),Z3341,Z3341⟩⟩,⟨⟨(R (R Z613 u80 80) u108 108),Z4602,(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨(R u93 Z1527 93),(R (R (R Z5408 u20 20) u56 56) u120 120),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R (R Z2486 u80 80) u108 108),Z6194,(R (R Z2486 u80 80) u108 108),(R (R Z2486 u80 80) u108 108)⟩,⟨Z3575,(R (R Z7197 u16 16) u80 80),Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3645,(R (R Z7302 u16 16) u80 80),(R u1 Z18 1)⟩,⟨(R Z750 u13 13),Z4651,(R Z750 u13 13),(R Z750 u13 13)⟩,⟨(R (R Z1604 u91 91) u127 127),(R Z5448 u91 91),(R (R Z1604 u91 91) u127 127),(R (R Z1604 u91 91) u127 127)⟩,⟨(R u113 Z2518 113),Z6254,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R (R Z165 u20 20) u36 36),Z3983,(R (R Z7459 u16 16) u80 80),(R (R Z165 u20 20) u36 36)⟩,⟨Z1042,Z4824,Z1042,Z1042⟩,⟨(R Z1920 u103 103),Z5603,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2768,Z6438,Z2768,Z2768⟩⟩,⟨⟨Z331,(R Z4224 u103 103),Z7746,Z331⟩,⟨(R (R Z1226 u20 20) u56 56),(R (R Z5025 u56 56) u120 120),(R (R Z1226 u20 20) u56 56),(R (R Z1226 u20 20) u56 56)⟩,⟨Z2136,(R (R Z5798 u56 56) u120 120),Z2136,Z2136⟩,⟨(R u60 (R u44 Z3062 44) 60),Z6606,(R u60 (R u44 Z3062 44) 60),(R u60 (R u44 Z3062 44) 60)⟩⟩,⟨⟨(R Z506 u78 78),Z4426,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R u60 Z1426 60),Z5305,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u109 Z2324 109),Z6064,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3422,(R (R Z6941 u16 16) u80 80),Z3422,Z3422⟩⟩⟩,⟨⟨⟨Z35,Z3729,(R (R Z7398 u16 16) u80 80),Z35⟩,⟨Z883,(R (R Z4714 u56 56) u120 120),Z883,Z883⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5481 u103 103),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2551 113),(R (R Z6300 u16 16) u80 80),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u100 Z185 100),Z4016,(R (R Z7484 u16 16) u80 80),(R u100 Z185 100)⟩,⟨Z1106,(R Z4868 u103 103),Z1106,Z1106⟩,⟨Z1963,Z5645,Z1963,Z1963⟩,⟨(R u63 Z2807 63),(R Z6478 u88 88),(R u63 Z2807 63),(R u63 Z2807 63)⟩⟩,⟨⟨Z360,(R (R Z4265 u20 20) u91 91),Z360,Z360⟩,⟨Z1321,(R Z5197 u20 20),Z1321,Z1321⟩,⟨(R Z2186 u108 108),Z5855,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3199,Z6668,Z3199,Z3199⟩⟩,⟨⟨Z539,(R Z4490 u91 91),Z539,Z539⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u61 61),(R Z5335 u20 20),(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R u29 (R Z1483 u13 13) 29) u61 61)⟩,⟨(R u109 Z2358 109),Z6106,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3488,(R (R Z7068 u16 16) u80 80),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3795,(R (R Z7420 u16 16) u80 80),(R u65 Z67 65)⟩,⟨Z933,Z4771,Z933,Z933⟩,⟨Z1756,(R Z5521 u91 91),Z1756,Z1756⟩,⟨(R u49 Z2590 49),(R (R Z6338 u16 16) u80 80),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u14 Z255 14),Z4062,Z7599,(R u14 Z255 14)⟩,⟨(R Z1147 u88 88),(R (R Z4940 u20 20) u91 91),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1990,(R Z5688 u91 91),Z1990,Z1990⟩,⟨(R u60 Z2958 60),Z6524,(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨(R Z402 u88 88),Z4314,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1349,Z5224,Z1349,Z1349⟩,⟨Z2233,Z5986,Z2233,Z2233⟩,⟨Z3317,(R (R Z6749 u16 16) u80 80),Z3317,Z3317⟩⟩,⟨⟨Z573,Z4534,Z573,Z573⟩,⟨(R u93 Z1499 93),(R Z5371 u20 20),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2412 109),Z6158,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3538,Z7126,Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3874,(R (R Z7438 u16 16) u80 80),(R u1 Z104 1)⟩,⟨(R Z988 u91 91),(R (R (R Z4795 u20 20) u56 56) u120 120),(R Z988 u91 91),(R Z988 u91 91)⟩,⟨(R u100 Z1857 100),Z5567,(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨(R u100 Z2670 100),Z6394,(R u100 Z2670 100),(R u100 Z2670 100)⟩⟩,⟨⟨(R Z295 u78 78),Z4114,(R (R Z7684 u64 64) u88 88),(R Z295 u78 78)⟩,⟨Z1191,Z4977,Z1191,Z1191⟩,⟨(R (R Z2055 u36 36) u56 56),(R (R (R Z5728 u56 56) u103 103) u120 120),(R (R Z2055 u36 36) u56 56),(R (R Z2055 u36 36) u56 56)⟩,⟨(R u63 (R u60 Z3005 60) 63),Z6564,(R u63 (R u60 Z3005 60) 63),(R u63 (R u60 Z3005 60) 63)⟩⟩,⟨⟨(R u14 Z460 14),Z4370,(R u14 Z460 14),(R u14 Z460 14)⟩,⟨Z1377,(R Z5260 u103 103),Z1377,Z1377⟩,⟨(R u44 (R Z2264 u36 36) 44),(R Z6026 u64 64),(R u44 (R Z2264 u36 36) 44),(R u44 (R Z2264 u36 36) 44)⟩,⟨Z3355,(R Z6838 u64 64),Z3355,Z3355⟩⟩,⟨⟨(R (R Z617 u80 80) u108 108),(R (R Z4608 u56 56) u120 120),(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨(R u93 Z1533 93),(R Z5419 u91 91),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u49 Z2494 49),Z6202,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3595,(R Z7227 u88 88),Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3671,(R Z7320 u88 88),(R u65 Z22 65)⟩,⟨(R Z772 u80 80),(R (R Z4660 u56 56) u120 120),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R (R Z1629 u16 16) u64 64),Z5455,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u49 Z2523 49),Z6262,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z173,(R Z3988 u20 20),(R (R Z7464 u16 16) u80 80),Z173⟩,⟨(R u93 Z1070 93),(R Z4830 u103 103),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1936,Z5619,Z1936,Z1936⟩,⟨Z2778,(R Z6446 u64 64),Z2778,Z2778⟩⟩,⟨⟨Z343,Z4231,Z7794,Z343⟩,⟨(R u29 Z1267 29),(R (R (R Z5032 u56 56) u103 103) u120 120),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R u44 Z2150 44),(R Z5817 u103 103),(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨(R u60 (R u44 Z3072 44) 60),Z6620,(R u60 (R u44 Z3072 44) 60),(R u60 (R u44 Z3072 44) 60)⟩⟩,⟨⟨(R Z510 u78 78),Z4448,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1451,(R Z5318 u20 20),Z1451,Z1451⟩,⟨Z2329,Z6078,Z2329,Z2329⟩,⟨Z3451,(R (R (R Z6945 u16 16) u64 64) u80 80),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3739,(R (R Z7403 u16 16) u80 80),(R u1 Z39 1)⟩,⟨(R Z906 u20 20),(R Z4735 u20 20),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5488,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2555 113),(R (R Z6308 u16 16) u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z194,Z4022,(R (R (R Z7488 u16 16) u64 64) u80 80),Z194⟩,⟨Z1114,(R (R (R Z4879 u56 56) u103 103) u120 120),Z1114,Z1114⟩,⟨Z1969,(R Z5657 u91 91),Z1969,Z1969⟩,⟨(R (R Z2836 u103 103) u120 120),(R Z6486 u88 88),(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨Z369,(R Z4278 u20 20),Z369,Z369⟩,⟨Z1328,(R Z5203 u20 20),Z1328,Z1328⟩,⟨(R u44 Z2191 44),Z5956,(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨Z3209,Z6680,Z3209,Z3209⟩⟩,⟨⟨Z547,(R (R (R Z4498 u56 56) u91 91) u120 120),Z547,Z547⟩,⟨(R u93 Z1487 93),(R Z5345 u20 20),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2382,Z6118,Z2382,Z2382⟩,⟨Z3495,(R (R Z7072 u16 16) u80 80),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3813,(R (R (R Z7424 u16 16) u80 80) u88 88),(R u65 Z71 65)⟩,⟨Z954,Z4777,Z954,Z954⟩,⟨(R Z1788 u36 36),(R (R (R Z5528 u56 56) u91 91) u120 120),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u113 Z2604 113),Z6350,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z263,(R Z4075 u91 91),Z7624,Z263⟩,⟨Z1155,(R Z4947 u20 20),Z1155,Z1155⟩,⟨Z1996,(R Z5696 u91 91),Z1996,Z1996⟩,⟨Z2978,Z6534,Z2978,Z2978⟩⟩,⟨⟨Z406,(R Z4322 u91 91),Z406,Z406⟩,⟨Z1355,(R (R Z5231 u56 56) u120 120),Z1355,Z1355⟩,⟨(R Z2238 u108 108),Z5996,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3321,(R (R (R Z6781 u16 16) u80 80) u88 88),Z3321,Z3321⟩⟩,⟨⟨(R u44 Z580 44),(R (R Z4539 u56 56) u120 120),(R u44 Z580 44),(R u44 Z580 44)⟩,⟨(R u29 (R u14 Z1503 14) 29),(R (R (R Z5386 u20 20) u56 56) u120 120),(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨(R u44 Z2446 44),(R (R Z6176 u16 16) u80 80),(R u44 Z2446 44),(R u44 Z2446 44)⟩,⟨Z3547,(R (R Z7173 u16 16) u80 80),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3878,(R (R Z7442 u16 16) u80 80),(R u65 Z118 65)⟩,⟨Z1023,Z4804,Z1023,Z1023⟩,⟨(R (R u100 Z1866 100) u108 108),Z5575,(R (R u100 Z1866 100) u108 108),(R (R u100 Z1866 100) u108 108)⟩,⟨(R u49 Z2693 49),Z6408,(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨(R Z299 u78 78),Z4196,Z7699,(R Z299 u78 78)⟩,⟨(R Z1196 u88 88),(R Z4991 u91 91),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2071,(R (R Z5734 u56 56) u120 120),Z2071,Z2071⟩,⟨(R u63 Z3018 63),Z6578,(R u63 Z3018 63),(R u63 Z3018 63)⟩⟩,⟨⟨(R u14 Z472 14),Z4377,(R u14 Z472 14),(R u14 Z472 14)⟩,⟨Z1382,Z5266,Z1382,Z1382⟩,⟨(R (R u45 (R Z2312 u13 13) 45) u61 61),Z6036,(R (R u45 (R Z2312 u13 13) 45) u61 61),(R (R u45 (R Z2312 u13 13) 45) u61 61)⟩,⟨Z3373,(R Z6883 u64 64),Z3373,Z3373⟩⟩,⟨⟨(R (R u14 (R Z692 u13 13) 14) u16 16),(R Z4623 u103 103),(R (R u14 (R Z692 u13 13) 14) u16 16),(R (R u14 (R Z692 u13 13) 14) u16 16)⟩,⟨(R u29 Z1555 29),Z5426,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2506 113),Z6216,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3615,(R Z7271 u64 64),Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3680,Z7354,(R u65 Z26 65)⟩,⟨(R u49 (R u1 Z840 1) 49),(R (R Z4680 u56 56) u120 120),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1639,Z5459,Z1639,Z1639⟩,⟨(R u49 Z2527 49),Z6278,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u100 Z177 100),Z3994,(R (R Z7474 u16 16) u80 80),(R u100 Z177 100)⟩,⟨(R u93 Z1083 93),(R Z4840 u91 91),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1945,Z5632,Z1945,Z1945⟩,⟨(R Z2782 u120 120),(R Z6456 u88 88),(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨(R Z350 u103 103),(R (R Z4240 u56 56) u120 120),Z7840,(R Z350 u103 103)⟩,⟨(R Z1304 u91 91),Z5040,(R Z1304 u91 91),(R Z1304 u91 91)⟩,⟨Z2161,(R (R (R Z5828 u56 56) u103 103) u120 120),Z2161,Z2161⟩,⟨Z3158,(R Z6628 u64 64),Z3158,Z3158⟩⟩,⟨⟨Z519,(R (R Z4454 u56 56) u120 120),Z519,Z519⟩,⟨(R (R Z1462 u91 91) u124 124),(R (R (R Z5323 u20 20) u56 56) u120 120),(R (R Z1462 u91 91) u124 124),(R (R Z1462 u91 91) u124 124)⟩,⟨(R u45 Z2334 45),Z6086,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3456,(R Z6979 u88 88),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3759,(R (R Z7408 u16 16) u80 80),(R u1 Z43 1)⟩,⟨Z921,Z4742,Z921,Z921⟩,⟨(R Z1733 u36 36),Z5497,(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨Z2575,(R (R Z6316 u16 16) u80 80),Z2575,Z2575⟩⟩,⟨⟨(R u65 Z221 65),Z4032,Z7520,(R u65 Z221 65)⟩,⟨Z1127,(R (R Z4890 u56 56) u120 120),Z1127,Z1127⟩,⟨Z1974,(R Z5674 u91 91),Z1974,Z1974⟩,⟨Z2893,Z6498,Z2893,Z2893⟩⟩,⟨⟨(R Z377 u16 16),(R (R Z4284 u20 20) u103 103),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1336,Z5211,Z1336,Z1336⟩,⟨(R u44 Z2199 44),Z5966,(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨(R u63 (R Z3237 u61 61) 63),Z6696,(R u63 (R Z3237 u61 61) 63),(R u63 (R Z3237 u61 61) 63)⟩⟩,⟨⟨Z560,Z4519,Z560,Z560⟩,⟨(R u93 Z1491 93),(R (R Z5352 u20 20) u91 91),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2386 45),Z6134,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3501,(R (R Z7077 u16 16) u80 80),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3823,(R (R (R Z7429 u16 16) u80 80) u88 88),(R u1 Z90 1)⟩,⟨(R Z960 u20 20),(R Z4785 u20 20),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R Z1817 u103 103),(R (R Z5538 u56 56) u120 120),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2614 113),Z6362,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z276,(R Z4091 u103 103),(R Z7641 u88 88),Z276⟩,⟨Z1165,Z4959,Z1165,Z1165⟩,⟨Z2003,(R Z5717 u103 103),Z2003,Z2003⟩,⟨Z2992,Z6548,Z2992,Z2992⟩⟩,⟨⟨(R u65 Z434 65),(R Z4338 u103 103),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1359,(R Z5247 u91 91),Z1359,Z1359⟩,⟨(R u60 (R u44 Z2245 44) 60),Z6010,(R u60 (R u44 Z2245 44) 60),(R u60 (R u44 Z2245 44) 60)⟩,⟨Z3328,(R (R Z6785 u16 16) u80 80),Z3328,Z3328⟩⟩,⟨⟨Z593,Z4594,Z593,Z593⟩,⟨(R u29 Z1507 29),(R Z5398 u20 20),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R Z2482 u108 108),(R Z6186 u88 88),(R Z2482 u108 108),(R Z2482 u108 108)⟩,⟨Z3566,(R (R Z7191 u16 16) u80 80),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3882,(R (R Z7448 u16 16) u80 80),(R u65 Z128 65)⟩,⟨Z1030,Z4811,Z1030,Z1030⟩,⟨(R (R u100 Z1870 100) u108 108),(R Z5587 u91 91),(R (R u100 Z1870 100) u108 108),(R (R u100 Z1870 100) u108 108)⟩,⟨(R u113 Z2719 113),Z6416,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z310,(R Z4206 u91 91),Z7710,Z310⟩,⟨Z1200,(R (R (R Z4998 u56 56) u91 91) u120 120),Z1200,Z1200⟩,⟨(R u45 Z2084 45),Z5741,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R (R Z3049 u91 91) u124 124),Z6586,(R (R Z3049 u91 91) u124 124),(R (R Z3049 u91 91) u124 124)⟩⟩,⟨⟨Z483,Z4394,Z483,Z483⟩,⟨Z1413,(R (R Z5281 u56 56) u120 120),Z1413,Z1413⟩,⟨(R u109 Z2316 109),Z6046,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3392,(R (R Z6932 u16 16) u80 80),Z3392,Z3392⟩⟩,⟨⟨(R u14 (R Z696 u13 13) 14),(R Z4628 u103 103),(R u14 (R Z696 u13 13) 14),(R u14 (R Z696 u13 13) 14)⟩,⟨(R u29 Z1565 29),(R Z5435 u103 103),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2510 113),Z6224,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3620,(R (R Z7293 u16 16) u80 80),Z3620,Z3620⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3641,(R (R Z7298 u16 16) u80 80),(R u1 Z8 1)⟩,⟨(R (R Z746 u13 13) u16 16),(R (R (R Z4635 u56 56) u103 103) u120 120),(R (R Z746 u13 13) u16 16),(R (R Z746 u13 13) u16 16)⟩,⟨(R u93 Z1581 93),Z5441,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2515 113),Z6242,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R Z162 u20 20),Z3974,(R (R Z7453 u16 16) u80 80),(R Z162 u20 20)⟩,⟨(R Z1038 u88 88),Z4819,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R u109 Z1905 109),(R Z5596 u91 91),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2752,Z6432,Z2752,Z2752⟩⟩,⟨⟨Z323,Z4220,Z7730,Z323⟩,⟨(R Z1222 u20 20),(R (R Z5008 u56 56) u120 120),(R Z1222 u20 20),(R Z1222 u20 20)⟩,⟨(R u109 Z2121 109),(R Z5791 u103 103),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u60 Z3056 60),Z6596,(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨Z500,Z4414,Z500,Z500⟩,⟨(R u60 Z1420 60),(R (R Z5294 u56 56) u120 120),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u109 Z2321 109),Z6058,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3410,(R (R Z6937 u16 16) u80 80),Z3410,Z3410⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3691,(R Z7376 u64 64),(R u65 Z31 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R (R Z4696 u56 56) u120 120),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R Z1658 u80 80) u88 88),Z5475,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u49 Z2532 49),(R (R Z6294 u16 16) u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u100 Z182 100),Z4006,(R (R Z7479 u16 16) u80 80),(R u100 Z182 100)⟩,⟨Z1098,Z4852,Z1098,Z1098⟩,⟨Z1954,(R (R Z5639 u56 56) u120 120),Z1954,Z1954⟩,⟨Z2787,(R Z6472 u88 88),Z2787,Z2787⟩⟩,⟨⟨Z356,(R Z4258 u20 20),Z356,Z356⟩,⟨Z1315,(R Z5193 u20 20),Z1315,Z1315⟩,⟨(R Z2183 u108 108),(R (R Z5843 u56 56) u120 120),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3195,Z6662,Z3195,Z3195⟩⟩,⟨⟨Z529,(R (R Z4482 u91 91) u103 103),Z529,Z529⟩,⟨(R u29 Z1473 29),(R (R Z5332 u20 20) u103 103),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 (R u14 Z2339 14) 45),Z6096,(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,⟨Z3464,Z7055,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3773,(R (R Z7415 u16 16) u80 80),(R u65 Z64 65)⟩,⟨Z930,(R Z4768 u20 20),Z930,Z930⟩,⟨(R u100 Z1749 100),Z5514,(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R u49 Z2587 49),(R (R Z6330 u16 16) u80 80),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u65 Z239 65),Z4043,Z7562,(R u65 Z239 65)⟩,⟨(R Z1144 u88 88),Z4930,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1984,(R (R Z5682 u91 91) u103 103),Z1984,Z1984⟩,⟨(R u113 Z2934 113),Z6516,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z386,(R (R (R Z4298 u20 20) u56 56) u120 120),Z386,Z386⟩,⟨Z1345,Z5217,Z1345,Z1345⟩,⟨Z2230,Z5980,Z2230,Z2230⟩,⟨(R (R Z3314 u120 120) u127 127),(R (R Z6716 u16 16) u80 80),(R (R Z3314 u120 120) u127 127),(R (R Z3314 u120 120) u127 127)⟩⟩,⟨⟨Z565,Z4529,Z565,Z565⟩,⟨(R u93 Z1496 93),(R (R Z5365 u20 20) u103 103),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2397 45),Z6152,(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3528,(R Z7095 u88 88),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3866,(R (R Z7434 u16 16) u80 80),(R u1 Z101 1)⟩,⟨(R Z984 u91 91),(R (R Z4791 u20 20) u103 103),(R Z984 u91 91),(R Z984 u91 91)⟩,⟨(R u100 Z1851 100),(R Z5561 u103 103),(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨Z2628,Z6386,Z2628,Z2628⟩⟩,⟨⟨Z289,(R (R Z4106 u56 56) u120 120),(R Z7676 u88 88),Z289⟩,⟨Z1172,Z4966,Z1172,Z1172⟩,⟨Z2045,Z5723,Z2045,Z2045⟩,⟨Z2997,Z6558,Z2997,Z2997⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4354 u56 56) u120 120),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1370,(R (R (R Z5254 u56 56) u91 91) u120 120),Z1370,Z1370⟩,⟨(R u60 (R u44 Z2254 44) 60),Z6020,(R u60 (R u44 Z2254 44) 60),(R u60 (R u44 Z2254 44) 60)⟩,⟨Z3351,(R (R Z6791 u16 16) u80 80),Z3351,Z3351⟩⟩,⟨⟨(R (R Z614 u80 80) u108 108),Z4604,(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨(R u93 Z1528 93),(R Z5410 u20 20),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R (R Z2487 u80 80) u108 108),Z6196,(R (R Z2487 u80 80) u108 108),(R (R Z2487 u80 80) u108 108)⟩,⟨Z3589,(R (R Z7199 u16 16) u80 80),Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3649,(R (R Z7303 u16 16) u80 80),(R u65 Z19 65)⟩,⟨Z767,Z4652,Z767,Z767⟩,⟨Z1606,(R Z5449 u91 91),Z1606,Z1606⟩,⟨(R u113 Z2519 113),Z6256,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R (R Z166 u20 20) u36 36),Z3984,(R (R (R Z7460 u16 16) u64 64) u80 80),(R (R Z166 u20 20) u36 36)⟩,⟨(R u29 Z1044 29),(R Z4826 u91 91),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1924,(R (R Z5604 u56 56) u120 120),Z1924,Z1924⟩,⟨Z2769,Z6440,Z2769,Z2769⟩⟩,⟨⟨Z332,Z4226,(R Z7747 u64 64),Z332⟩,⟨Z1254,Z5027,Z1254,Z1254⟩,⟨(R u44 Z2138 44),(R (R Z5803 u56 56) u120 120),(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨(R u60 (R u44 Z3066 44) 60),Z6608,(R u60 (R u44 Z3066 44) 60),(R u60 (R u44 Z3066 44) 60)⟩⟩,⟨⟨(R Z507 u78 78),Z4436,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R u60 Z1429 60),(R (R Z5308 u56 56) u120 120),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u109 Z2325 109),Z6066,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3424,(R (R Z6942 u16 16) u80 80),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3733,(R (R (R Z7399 u16 16) u80 80) u88 88),(R u1 Z36 1)⟩,⟨Z900,(R (R Z4715 u56 56) u120 120),Z900,Z900⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5482 u103 103),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2552 113),(R (R (R Z6302 u16 16) u80 80) u88 88),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u100 Z186 100),(R Z4018 u103 103),(R (R (R Z7485 u16 16) u64 64) u80 80),(R u100 Z186 100)⟩,⟨Z1107,(R (R Z4872 u56 56) u120 120),Z1107,Z1107⟩,⟨Z1964,(R (R Z5648 u56 56) u120 120),Z1964,Z1964⟩,⟨(R Z2810 u56 56),(R Z6480 u88 88),(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩,⟨⟨Z363,(R (R Z4266 u20 20) u91 91),Z363,Z363⟩,⟨Z1322,(R Z5199 u20 20),Z1322,Z1322⟩,⟨Z2187,(R (R Z5858 u56 56) u120 120),Z2187,Z2187⟩,⟨Z3206,(R Z6672 u64 64),Z3206,Z3206⟩⟩,⟨⟨Z542,(R Z4491 u91 91),Z542,Z542⟩,⟨(R u93 Z1484 93),(R (R (R Z5336 u20 20) u56 56) u120 120),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2360 109),Z6108,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3489,(R (R Z7069 u16 16) u80 80),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3799,(R (R Z7421 u16 16) u80 80),(R u65 Z68 65)⟩,⟨Z934,Z4773,Z934,Z934⟩,⟨Z1763,(R Z5525 u91 91),Z1763,Z1763⟩,⟨(R u49 Z2591 49),(R (R Z6340 u16 16) u80 80),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u14 Z256 14),Z4066,Z7606,(R u14 Z256 14)⟩,⟨Z1148,(R Z4941 u20 20),Z1148,Z1148⟩,⟨Z1993,(R (R (R Z5689 u56 56) u91 91) u120 120),Z1993,Z1993⟩,⟨(R u60 Z2959 60),Z6528,(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨(R (R Z403 u80 80) u88 88),Z4316,(R (R Z403 u80 80) u88 88),(R (R Z403 u80 80) u88 88)⟩,⟨Z1352,Z5226,Z1352,Z1352⟩,⟨Z2235,Z5988,Z2235,Z2235⟩,⟨Z3318,(R (R Z6764 u16 16) u80 80),Z3318,Z3318⟩⟩,⟨⟨(R u44 Z574 44),Z4535,(R u44 Z574 44),(R u44 Z574 44)⟩,⟨Z1500,(R Z5383 u20 20),Z1500,Z1500⟩,⟨(R u109 Z2421 109),Z6162,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3540,(R Z7127 u64 64),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3875,(R (R Z7439 u16 16) u80 80),(R u65 Z115 65)⟩,⟨Z1017,(R Z4797 u20 20),Z1017,Z1017⟩,⟨(R u100 Z1860 100),(R (R Z5568 u56 56) u120 120),(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R (R Z2676 u120 120) u124 124),(R Z6398 u64 64),(R (R Z2676 u120 120) u124 124),(R (R Z2676 u120 120) u124 124)⟩⟩,⟨⟨Z296,Z4116,(R (R Z7686 u64 64) u88 88),Z296⟩,⟨Z1193,(R Z4979 u91 91),Z1193,Z1193⟩,⟨(R (R Z2056 u36 36) u56 56),(R Z5730 u103 103),(R (R Z2056 u36 36) u56 56),(R (R Z2056 u36 36) u56 56)⟩,⟨(R u63 (R u60 Z3006 60) 63),(R Z6566 u64 64),(R u63 (R u60 Z3006 60) 63),(R u63 (R u60 Z3006 60) 63)⟩⟩,⟨⟨(R u14 Z465 14),(R Z4374 u91 91),(R u14 Z465 14),(R u14 Z465 14)⟩,⟨Z1378,Z5261,Z1378,Z1378⟩,⟨(R u45 Z2297 45),(R Z6028 u64 64),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3357,(R Z6862 u64 64),Z3357,Z3357⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4614,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1535 93),Z5422,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u49 Z2495 49),Z6204,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3596,(R Z7230 u88 88),Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3672,Z7328,(R u65 Z23 65)⟩,⟨(R Z773 u80 80),Z4666,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R (R Z1630 u16 16) u64 64),(R Z5456 u103 103),(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R u49 Z2524 49),Z6264,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u100 Z174 100),Z3990,(R (R Z7465 u16 16) u80 80),(R u100 Z174 100)⟩,⟨(R u93 Z1076 93),Z4831,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1937,(R (R Z5621 u56 56) u120 120),Z1937,Z1937⟩,⟨Z2779,(R Z6448 u64 64),Z2779,Z2779⟩⟩,⟨⟨Z347,Z4234,Z7806,Z347⟩,⟨(R u93 Z1286 93),(R Z5034 u103 103),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u44 Z2151 44),(R (R (R Z5819 u56 56) u103 103) u120 120),(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6622,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R Z511 u78 78),Z4450,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1453,(R (R Z5319 u20 20) u103 103),Z1453,Z1453⟩,⟨(R u45 Z2331 45),Z6080,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3452,Z6956,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3741,(R (R Z7405 u16 16) u80 80),(R u1 Z40 1)⟩,⟨(R Z907 u20 20),Z4737,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5489,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2556 113),(R (R Z6310 u16 16) u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u1 Z195 1),Z4023,(R Z7509 u88 88),(R u1 Z195 1)⟩,⟨Z1116,(R Z4881 u103 103),Z1116,Z1116⟩,⟨Z1971,(R Z5658 u91 91),Z1971,Z1971⟩,⟨(R (R (R Z2837 u103 103) u120 120) u127 127),(R Z6488 u88 88),(R (R (R Z2837 u103 103) u120 120) u127 127),(R (R (R Z2837 u103 103) u120 120) u127 127)⟩⟩,⟨⟨Z372,(R Z4280 u20 20),Z372,Z372⟩,⟨Z1329,(R (R (R Z5204 u20 20) u56 56) u120 120),Z1329,Z1329⟩,⟨(R u44 Z2194 44),Z5958,(R u44 Z2194 44),(R u44 Z2194 44)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),Z6690,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨Z551,(R (R (R Z4500 u56 56) u91 91) u120 120),Z551,Z551⟩,⟨(R u93 Z1488 93),(R Z5347 u20 20),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2383 45),(R Z6122 u88 88),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3496,(R (R Z7073 u16 16) u80 80),Z3496,Z3496⟩⟩⟩,⟨⟨⟨Z87,Z3816,(R (R (R Z7425 u16 16) u80 80) u88 88),Z87⟩,⟨(R Z957 u20 20),(R (R Z4780 u56 56) u120 120),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R Z1789 u36 36),Z5535,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u113 Z2605 113),(R Z6354 u88 88),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u14 Z264 14),Z4078,(R Z7633 u88 88),(R u14 Z264 14)⟩,⟨Z1158,(R (R (R Z4948 u20 20) u56 56) u120 120),Z1158,Z1158⟩,⟨Z1999,(R (R (R Z5698 u56 56) u91 91) u120 120),Z1999,Z1999⟩,⟨Z2979,Z6536,Z2979,Z2979⟩⟩,⟨⟨(R u1 Z408 1),Z4326,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1356,Z5236,Z1356,Z1356⟩,⟨(R Z2239 u108 108),Z5998,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3323,(R (R Z6782 u16 16) u80 80),Z3323,Z3323⟩⟩,⟨⟨(R u44 Z581 44),(R (R Z4540 u56 56) u120 120),(R u44 Z581 44),(R u44 Z581 44)⟩,⟨(R u29 Z1504 29),(R Z5388 u20 20),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R (R Z2459 u16 16) u64 64),Z6178,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3550,(R (R Z7188 u16 16) u80 80),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3879,(R (R (R Z7443 u16 16) u64 64) u80 80),(R u65 Z125 65)⟩,⟨Z1024,(R Z4805 u103 103),Z1024,Z1024⟩,⟨(R u100 Z1867 100),(R (R Z5577 u56 56) u120 120),(R u100 Z1867 100),(R u100 Z1867 100)⟩,⟨(R u113 Z2708 113),Z6410,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z300,Z4198,Z7702,Z300⟩,⟨(R Z1197 u88 88),(R Z4993 u91 91),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u100 Z2074 100),Z5736,(R u100 Z2074 100),(R u100 Z2074 100)⟩,⟨(R (R Z3046 u124 124) u127 127),Z6580,(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨Z475,Z4379,Z475,Z475⟩,⟨Z1383,(R Z5277 u103 103),Z1383,Z1383⟩,⟨(R u109 Z2313 109),Z6038,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3375,(R (R Z6886 u16 16) u80 80),Z3375,Z3375⟩⟩,⟨⟨(R (R u14 (R Z693 u13 13) 14) u16 16),(R Z4624 u103 103),(R (R u14 (R Z693 u13 13) 14) u16 16),(R (R u14 (R Z693 u13 13) 14) u16 16)⟩,⟨(R u29 Z1556 29),(R (R Z5427 u56 56) u120 120),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2507 113),Z6218,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3617,Z7284,Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3682,Z7364,(R u65 Z27 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4688,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1645,(R (R Z5460 u56 56) u120 120),Z1645,Z1645⟩,⟨(R u49 Z2528 49),Z6280,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z178,Z3996,(R (R Z7475 u16 16) u80 80),Z178⟩,⟨(R u93 Z1088 93),(R Z4842 u91 91),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1946,Z5633,Z1946,Z1946⟩,⟨(R Z2783 u120 120),(R Z6458 u88 88),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R Z351 u103 103),Z4246,Z7843,(R Z351 u103 103)⟩,⟨Z1307,(R (R Z5043 u56 56) u120 120),Z1307,Z1307⟩,⟨Z2171,(R Z5830 u103 103),Z2171,Z2171⟩,⟨(R (R Z3179 u61 61) u64 64),Z6654,(R (R Z3179 u61 61) u64 64),(R (R Z3179 u61 61) u64 64)⟩⟩,⟨⟨Z522,Z4462,Z522,Z522⟩,⟨(R (R Z1463 u91 91) u124 124),(R Z5325 u20 20),(R (R Z1463 u91 91) u124 124),(R (R Z1463 u91 91) u124 124)⟩,⟨(R u45 Z2335 45),Z6088,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3458,Z6987,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3762,(R (R Z7409 u16 16) u80 80),(R u1 Z44 1)⟩,⟨Z922,(R Z4743 u103 103),Z922,Z922⟩,⟨(R Z1734 u36 36),(R (R Z5499 u56 56) u120 120),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u49 Z2576 49),(R (R Z6318 u16 16) u80 80),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z4034 u56 56) u120 120),Z7528,(R u65 Z226 65)⟩,⟨Z1131,(R (R Z4894 u56 56) u120 120),Z1131,Z1131⟩,⟨Z1975,(R Z5675 u91 91),Z1975,Z1975⟩,⟨(R u49 Z2895 49),Z6500,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R Z378 u16 16),(R Z4286 u20 20),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1337,Z5213,Z1337,Z1337⟩,⟨Z2204,(R (R Z5970 u16 16) u80 80),Z2204,Z2204⟩,⟨Z3306,(R Z6698 u64 64),Z3306,Z3306⟩⟩,⟨⟨(R Z561 u91 91),(R Z4521 u103 103),(R Z561 u91 91),(R Z561 u91 91)⟩,⟨(R u93 Z1492 93),(R (R Z5356 u20 20) u91 91),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2393 45),Z6136,(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3505,(R (R Z7078 u16 16) u80 80),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3824,(R (R (R Z7430 u16 16) u80 80) u88 88),(R u1 Z91 1)⟩,⟨Z968,(R Z4786 u20 20),Z968,Z968⟩,⟨(R u100 Z1845 100),Z5540,(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R u113 Z2615 113),Z6366,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z277,(R Z4092 u103 103),(R Z7644 u88 88),Z277⟩,⟨Z1167,Z4960,Z1167,Z1167⟩,⟨Z2030,Z5718,Z2030,Z2030⟩,⟨(R Z2993 u124 124),Z6550,(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4340 u103 103),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1362,(R Z5249 u91 91),Z1362,Z1362⟩,⟨(R u44 Z2246 44),Z6012,(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨Z3335,(R (R Z6787 u16 16) u80 80),Z3335,Z3335⟩⟩,⟨⟨Z594,Z4596,Z594,Z594⟩,⟨(R u29 (R u14 Z1508 14) 29),(R (R (R Z5399 u20 20) u56 56) u120 120),(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R (R Z2483 u80 80) u108 108),(R Z6188 u88 88),(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩,⟨Z3569,(R (R Z7192 u16 16) u80 80),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3883,(R (R Z7449 u16 16) u80 80),(R u65 Z129 65)⟩,⟨Z1031,Z4813,Z1031,Z1031⟩,⟨Z1871,(R Z5589 u91 91),Z1871,Z1871⟩,⟨(R u113 Z2726 113),Z6418,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z316,(R Z4207 u91 91),(R Z7711 u64 64),Z316⟩,⟨Z1203,Z5003,Z1203,Z1203⟩,⟨(R u45 Z2090 45),(R (R Z5743 u56 56) u120 120),(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨(R (R (R Z3050 u91 91) u124 124) u127 127),Z6588,(R (R (R Z3050 u91 91) u124 124) u127 127),(R (R (R Z3050 u91 91) u124 124) u127 127)⟩⟩,⟨⟨Z488,Z4402,Z488,Z488⟩,⟨Z1414,(R Z5285 u103 103),Z1414,Z1414⟩,⟨(R u109 Z2317 109),Z6050,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3393,(R (R Z6933 u16 16) u80 80),Z3393,Z3393⟩⟩,⟨⟨Z724,(R Z4630 u103 103),Z724,Z724⟩,⟨(R u63 (R u29 Z1566 29) 63),Z5436,(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R u113 Z2511 113),Z6228,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3632,(R (R Z7294 u16 16) u80 80),Z3632,Z3632⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3642,(R (R Z7299 u16 16) u80 80),(R u1 Z11 1)⟩,⟨(R (R Z747 u13 13) u16 16),(R (R (R Z4636 u56 56) u103 103) u120 120),(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,⟨(R u93 Z1582 93),(R Z5443 u91 91),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2516 113),(R Z6246 u88 88),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R Z163 u36 36),Z3975,(R (R Z7455 u16 16) u80 80),(R Z163 u36 36)⟩,⟨(R Z1040 u88 88),Z4820,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R u109 Z1906 109),(R Z5600 u103 103),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2754,Z6434,Z2754,Z2754⟩⟩,⟨⟨Z328,(R Z4222 u103 103),Z7735,Z328⟩,⟨(R (R Z1223 u20 20) u56 56),(R Z5021 u103 103),(R (R Z1223 u20 20) u56 56),(R (R Z1223 u20 20) u56 56)⟩,⟨(R u109 Z2122 109),(R (R (R Z5792 u56 56) u103 103) u120 120),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u60 (R u44 Z3060 44) 60),(R Z6598 u64 64),(R u60 (R u44 Z3060 44) 60),(R u60 (R u44 Z3060 44) 60)⟩⟩,⟨⟨Z501,Z4415,Z501,Z501⟩,⟨(R u60 Z1423 60),(R (R Z5299 u56 56) u120 120),(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u109 Z2322 109),Z6060,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3412,(R (R Z6938 u16 16) u80 80),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3710,Z7393,(R u65 Z32 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4702,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5477 u56 56) u120 120),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2549 113),(R (R Z6296 u16 16) u80 80),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u100 Z183 100),Z4007,(R (R Z7480 u16 16) u80 80),(R u100 Z183 100)⟩,⟨Z1101,(R (R Z4855 u56 56) u120 120),Z1101,Z1101⟩,⟨Z1957,Z5641,Z1957,Z1957⟩,⟨(R u63 Z2802 63),(R Z6474 u88 88),(R u63 Z2802 63),(R u63 Z2802 63)⟩⟩,⟨⟨Z357,(R Z4260 u20 20),Z357,Z357⟩,⟨Z1316,(R Z5194 u20 20),Z1316,Z1316⟩,⟨(R Z2184 u108 108),(R (R Z5848 u56 56) u120 120),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z3197,Z6664,Z3197,Z3197⟩⟩,⟨⟨Z531,(R (R Z4483 u91 91) u103 103),Z531,Z531⟩,⟨(R u29 Z1474 29),(R Z5333 u20 20),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2356 109),(R Z6098 u64 64),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3465,(R Z7056 u88 88),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3793,(R (R Z7418 u16 16) u80 80),(R u65 Z65 65)⟩,⟨Z931,Z4769,Z931,Z931⟩,⟨(R u100 Z1751 100),Z5516,(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R u49 Z2588 49),(R (R Z6332 u16 16) u80 80),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z244,Z4054,(R Z7565 u64 64),Z244⟩,⟨(R Z1145 u88 88),(R (R Z4933 u56 56) u120 120),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1987,(R (R (R (R Z5683 u56 56) u91 91) u103 103) u120 120),Z1987,Z1987⟩,⟨(R u113 Z2939 113),Z6518,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z392,(R (R (R Z4300 u20 20) u56 56) u120 120),Z392,Z392⟩,⟨Z1347,(R (R Z5218 u56 56) u120 120),Z1347,Z1347⟩,⟨Z2231,(R Z5982 u88 88),Z2231,Z2231⟩,⟨(R (R (R Z3315 u120 120) u124 124) u127 127),Z6729,(R (R (R Z3315 u120 120) u124 124) u127 127),(R (R (R Z3315 u120 120) u124 124) u127 127)⟩⟩,⟨⟨Z567,Z4530,Z567,Z567⟩,⟨(R u93 Z1497 93),(R Z5368 u20 20),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u63 (R u45 Z2398 45) 63),Z6154,(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩,⟨Z3531,(R Z7116 u88 88),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3868,(R (R Z7435 u16 16) u80 80),(R u1 Z102 1)⟩,⟨Z985,(R Z4792 u20 20),Z985,Z985⟩,⟨(R u100 Z1854 100),(R (R (R Z5562 u56 56) u103 103) u120 120),(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R (R (R Z2651 u20 20) u36 36) u56 56),Z6390,(R (R (R Z2651 u20 20) u36 36) u56 56),(R (R (R Z2651 u20 20) u36 36) u56 56)⟩⟩,⟨⟨Z292,(R (R Z4107 u56 56) u120 120),(R Z7679 u88 88),Z292⟩,⟨Z1173,Z4974,Z1173,Z1173⟩,⟨(R Z2052 u36 36),(R Z5725 u103 103),(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R Z2998 u124 124),Z6560,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨Z455,(R (R Z4356 u56 56) u120 120),Z455,Z455⟩,⟨Z1374,(R Z5256 u91 91),Z1374,Z1374⟩,⟨(R u60 (R u44 Z2258 44) 60),Z6022,(R u60 (R u44 Z2258 44) 60),(R u60 (R u44 Z2258 44) 60)⟩,⟨Z3352,(R (R (R Z6792 u16 16) u64 64) u80 80),Z3352,Z3352⟩⟩,⟨⟨(R Z615 u108 108),(R (R Z4606 u56 56) u120 120),(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R u93 Z1530 93),(R (R (R Z5413 u20 20) u56 56) u120 120),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u49 Z2490 49),Z6198,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3591,(R (R Z7200 u16 16) u80 80),Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3651,(R (R Z7305 u16 16) u80 80),(R u65 Z20 65)⟩,⟨Z768,Z4656,Z768,Z768⟩,⟨(R Z1627 u16 16),(R (R (R Z5450 u56 56) u91 91) u120 120),(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u113 Z2521 113),Z6258,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R (R Z167 u20 20) u36 36),(R Z3986 u20 20),(R (R Z7462 u16 16) u80 80),(R (R Z167 u20 20) u36 36)⟩,⟨(R u29 Z1050 29),Z4827,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1925,Z5606,Z1925,Z1925⟩,⟨Z2770,Z6442,Z2770,Z2770⟩⟩,⟨⟨Z334,Z4227,Z7783,Z334⟩,⟨(R u29 Z1255 29),(R Z5029 u103 103),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u44 Z2140 44),(R (R Z5807 u56 56) u120 120),(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨(R u60 Z3067 60),Z6612,(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨(R Z508 u78 78),Z4442,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R u60 Z1432 60),(R Z5313 u20 20),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u109 Z2326 109),Z6068,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3427,(R (R Z6943 u16 16) u80 80),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3735,(R (R Z7400 u16 16) u80 80),(R u1 Z37 1)⟩,⟨Z901,(R (R Z4716 u56 56) u120 120),Z901,Z901⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5483 u103 103),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2553 113),(R (R (R Z6304 u16 16) u80 80) u88 88),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u100 Z187 100),(R Z4019 u103 103),(R (R Z7486 u16 16) u80 80),(R u100 Z187 100)⟩,⟨Z1108,Z4874,Z1108,Z1108⟩,⟨Z1966,(R (R Z5655 u91 91) u103 103),Z1966,Z1966⟩,⟨(R (R (R Z2834 u103 103) u120 120) u127 127),(R Z6482 u88 88),(R (R (R Z2834 u103 103) u120 120) u127 127),(R (R (R Z2834 u103 103) u120 120) u127 127)⟩⟩,⟨⟨Z365,(R (R Z4268 u20 20) u91 91),Z365,Z365⟩,⟨Z1323,(R (R Z5200 u20 20) u103 103),Z1323,Z1323⟩,⟨(R Z2188 u108 108),(R (R Z5864 u56 56) u120 120),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3207,Z6674,Z3207,Z3207⟩⟩,⟨⟨Z543,(R Z4494 u91 91),Z543,Z543⟩,⟨(R u93 Z1485 93),(R Z5341 u20 20),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2361 109),(R (R Z6110 u16 16) u80 80),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3491,(R (R (R Z7070 u16 16) u80 80) u88 88),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3800,(R (R (R Z7422 u16 16) u64 64) u80 80),(R u65 Z69 65)⟩,⟨Z936,Z4775,Z936,Z936⟩,⟨Z1765,(R Z5526 u91 91),Z1765,Z1765⟩,⟨(R u113 Z2602 113),(R (R Z6342 u16 16) u80 80),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u14 Z261 14),Z4070,Z7610,(R u14 Z261 14)⟩,⟨Z1149,(R Z4945 u20 20),Z1149,Z1149⟩,⟨Z1994,(R Z5693 u91 91),Z1994,Z1994⟩,⟨(R u60 Z2962 60),(R Z6530 u64 64),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨(R (R Z404 u80 80) u88 88),Z4318,(R (R Z404 u80 80) u88 88),(R (R Z404 u80 80) u88 88)⟩,⟨Z1353,Z5228,Z1353,Z1353⟩,⟨(R Z2236 u108 108),Z5990,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3319,Z6771,Z3319,Z3319⟩⟩,⟨⟨(R u44 Z575 44),Z4536,(R u44 Z575 44),(R u44 Z575 44)⟩,⟨(R u29 Z1501 29),(R Z5384 u20 20),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨Z2435,Z6170,Z2435,Z2435⟩,⟨Z3545,Z7148,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3876,(R (R Z7440 u16 16) u80 80),(R u65 Z116 65)⟩,⟨Z1018,Z4800,Z1018,Z1018⟩,⟨(R u100 Z1863 100),Z5570,(R u100 Z1863 100),(R u100 Z1863 100)⟩,⟨Z2681,(R Z6402 u88 88),Z2681,Z2681⟩⟩,⟨⟨(R Z297 u78 78),(R Z4190 u20 20),(R (R Z7687 u64 64) u88 88),(R Z297 u78 78)⟩,⟨Z1194,Z4980,Z1194,Z1194⟩,⟨(R u100 Z2067 100),Z5732,(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨(R u60 Z3009 60),Z6570,(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨(R u14 Z466 14),(R Z4375 u91 91),(R u14 Z466 14),(R u14 Z466 14)⟩,⟨Z1380,Z5263,Z1380,Z1380⟩,⟨(R u45 Z2299 45),Z6030,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3359,Z6875,Z3359,Z3359⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4615,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1553,(R Z5423 u103 103),Z1553,Z1553⟩,⟨(R u49 Z2497 49),Z6210,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3613,Z7239,Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3675,(R Z7339 u88 88),(R u65 Z24 65)⟩,⟨(R Z774 u80 80),Z4676,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R (R Z1631 u16 16) u64 64),Z5457,(R (R Z1631 u16 16) u64 64),(R (R Z1631 u16 16) u64 64)⟩,⟨(R u49 Z2525 49),Z6270,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z175,Z3991,(R (R Z7466 u16 16) u80 80),Z175⟩,⟨(R u93 Z1077 93),(R (R Z4834 u56 56) u120 120),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1940,(R Z5627 u103 103),Z1940,Z1940⟩,⟨Z2780,(R Z6452 u88 88),Z2780,Z2780⟩⟩,⟨⟨(R Z348 u103 103),(R (R Z4238 u56 56) u120 120),Z7813,(R Z348 u103 103)⟩,⟨(R u93 Z1287 93),Z5036,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u44 Z2152 44),(R Z5821 u103 103),(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6624,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z512,Z4452,Z512,Z512⟩,⟨Z1456,(R Z5321 u20 20),Z1456,Z1456⟩,⟨(R u45 Z2332 45),Z6082,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3454,(R Z6971 u88 88),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3756,(R (R Z7406 u16 16) u80 80),(R u1 Z41 1)⟩,⟨Z908,Z4738,Z908,Z908⟩,⟨Z1712,(R (R Z5490 u56 56) u120 120),Z1712,Z1712⟩,⟨(R u113 Z2557 113),(R (R Z6312 u16 16) u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u1 Z207 1),Z4024,(R Z7510 u88 88),(R u1 Z207 1)⟩,⟨Z1117,(R (R Z4885 u56 56) u120 120),Z1117,Z1117⟩,⟨Z1972,(R (R (R Z5659 u56 56) u91 91) u120 120),Z1972,Z1972⟩,⟨(R (R (R Z2838 u103 103) u120 120) u127 127),Z6494,(R (R (R Z2838 u103 103) u120 120) u127 127),(R (R (R Z2838 u103 103) u120 120) u127 127)⟩⟩,⟨⟨(R Z374 u16 16),(R (R Z4282 u20 20) u103 103),(R Z374 u16 16),(R Z374 u16 16)⟩,⟨Z1330,Z5208,Z1330,Z1330⟩,⟨(R u44 Z2197 44),Z5962,(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),Z6692,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨Z556,(R Z4506 u91 91),Z556,Z556⟩,⟨(R u93 Z1489 93),(R (R (R Z5348 u20 20) u56 56) u120 120),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2384 45),Z6126,(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3498,(R (R Z7074 u16 16) u80 80),Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z88,Z3818,(R (R (R Z7426 u16 16) u80 80) u88 88),Z88⟩,⟨(R Z958 u20 20),Z4782,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨(R u100 Z1799 100),Z5536,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u113 Z2612 113),(R Z6356 u88 88),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u14 Z267 14),Z4079,(R Z7637 u88 88),(R u14 Z267 14)⟩,⟨Z1160,(R Z4950 u20 20),Z1160,Z1160⟩,⟨Z2001,(R Z5700 u91 91),Z2001,Z2001⟩,⟨Z2989,Z6538,Z2989,Z2989⟩⟩,⟨⟨(R u1 Z414 1),Z4334,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1357,Z5242,Z1357,Z1357⟩,⟨(R Z2240 u108 108),Z6006,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3325,(R (R Z6783 u16 16) u80 80),Z3325,Z3325⟩⟩,⟨⟨(R u44 Z585 44),Z4546,(R u44 Z585 44),(R u44 Z585 44)⟩,⟨(R u29 Z1505 29),(R (R Z5392 u20 20) u103 103),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨Z2469,Z6182,Z2469,Z2469⟩,⟨Z3563,(R (R Z7189 u16 16) u80 80),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3880,(R (R Z7445 u16 16) u80 80),(R u65 Z126 65)⟩,⟨Z1025,Z4806,Z1025,Z1025⟩,⟨(R (R u100 Z1868 100) u108 108),Z5579,(R (R u100 Z1868 100) u108 108),(R (R u100 Z1868 100) u108 108)⟩,⟨(R u113 Z2713 113),Z6412,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z308,Z4200,Z7706,Z308⟩,⟨(R Z1198 u88 88),(R Z4996 u91 91),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R (R Z2080 u103 103) u120 120),Z5738,(R (R Z2080 u103 103) u120 120),(R (R Z2080 u103 103) u120 120)⟩,⟨(R (R (R Z3047 u91 91) u124 124) u127 127),Z6582,(R (R (R Z3047 u91 91) u124 124) u127 127),(R (R (R Z3047 u91 91) u124 124) u127 127)⟩⟩,⟨⟨(R u14 Z476 14),Z4388,(R u14 Z476 14),(R u14 Z476 14)⟩,⟨Z1384,Z5279,Z1384,Z1384⟩,⟨(R u109 Z2314 109),(R (R Z6042 u16 16) u80 80),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3382,(R (R Z6902 u16 16) u80 80),Z3382,Z3382⟩⟩,⟨⟨(R (R u14 (R Z694 u13 13) 14) u16 16),(R Z4626 u103 103),(R (R u14 (R Z694 u13 13) 14) u16 16),(R (R u14 (R Z694 u13 13) 14) u16 16)⟩,⟨(R u63 (R u29 Z1557 29) 63),Z5432,(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R u113 Z2508 113),Z6220,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3618,Z7287,Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3684,Z7366,(R u65 Z28 65)⟩,⟨(R u49 (R u1 Z849 1) 49),(R (R Z4693 u56 56) u120 120),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R (R Z1653 u80 80) u88 88),Z5462,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u49 Z2529 49),Z6282,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z179,Z3998,(R (R Z7476 u16 16) u80 80),Z179⟩,⟨Z1091,(R (R (R Z4845 u56 56) u91 91) u120 120),Z1091,Z1091⟩,⟨Z1948,(R (R Z5634 u56 56) u120 120),Z1948,Z1948⟩,⟨(R Z2784 u120 120),(R Z6460 u88 88),(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨(R Z352 u103 103),Z4247,(R Z7851 u64 64),(R Z352 u103 103)⟩,⟨Z1309,(R (R Z5047 u56 56) u120 120),Z1309,Z1309⟩,⟨Z2172,(R (R (R Z5833 u56 56) u103 103) u120 120),Z2172,Z2172⟩,⟨(R (R Z3181 u61 61) u64 64),Z6656,(R (R Z3181 u61 61) u64 64),(R (R Z3181 u61 61) u64 64)⟩⟩,⟨⟨Z524,(R Z4469 u91 91),Z524,Z524⟩,⟨(R (R Z1464 u91 91) u124 124),(R Z5327 u20 20),(R (R Z1464 u91 91) u124 124),(R (R Z1464 u91 91) u124 124)⟩,⟨(R u45 (R u14 Z2336 14) 45),Z6090,(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,⟨Z3460,Z6990,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3763,(R (R (R Z7410 u16 16) u64 64) u80 80),(R u1 Z45 1)⟩,⟨Z923,Z4744,Z923,Z923⟩,⟨(R Z1735 u36 36),Z5501,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u49 Z2577 49),(R (R Z6320 u16 16) u80 80),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z4035 u56 56) u120 120),Z7529,(R u65 Z227 65)⟩,⟨Z1140,(R (R Z4899 u56 56) u120 120),Z1140,Z1140⟩,⟨Z1976,(R (R (R Z5676 u56 56) u91 91) u120 120),Z1976,Z1976⟩,⟨(R u113 Z2921 113),Z6502,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z379 u16 16),(R Z4288 u20 20),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1342,(R Z5214 u103 103),Z1342,Z1342⟩,⟨Z2205,(R (R Z5972 u16 16) u80 80),Z2205,Z2205⟩,⟨(R (R (R Z3311 u120 120) u124 124) u127 127),Z6704,(R (R (R Z3311 u120 120) u124 124) u127 127),(R (R (R Z3311 u120 120) u124 124) u127 127)⟩⟩,⟨⟨(R Z562 u91 91),(R Z4522 u103 103),(R Z562 u91 91),(R Z562 u91 91)⟩,⟨(R u93 Z1493 93),(R (R Z5357 u20 20) u91 91),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u63 (R u45 Z2394 45) 63),Z6138,(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩,⟨Z3506,(R (R Z7079 u16 16) u80 80),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3830,(R (R (R Z7431 u16 16) u80 80) u88 88),(R u1 Z92 1)⟩,⟨Z969,(R (R Z4787 u20 20) u91 91),Z969,Z969⟩,⟨(R u100 Z1847 100),Z5553,(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R u113 Z2616 113),Z6368,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z283,Z4094,(R Z7664 u88 88),Z283⟩,⟨Z1169,Z4961,Z1169,Z1169⟩,⟨Z2032,Z5719,Z2032,Z2032⟩,⟨(R Z2994 u124 124),Z6552,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R u65 Z441 65),Z4342,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1365,(R Z5251 u91 91),Z1365,Z1365⟩,⟨(R u60 (R u44 Z2248 44) 60),Z6014,(R u60 (R u44 Z2248 44) 60),(R u60 (R u44 Z2248 44) 60)⟩,⟨Z3337,(R (R Z6788 u16 16) u80 80),Z3337,Z3337⟩⟩,⟨⟨Z599,Z4599,Z599,Z599⟩,⟨(R u29 Z1509 29),(R Z5401 u20 20),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R (R Z2484 u80 80) u108 108),Z6190,(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩,⟨Z3572,(R (R Z7194 u16 16) u80 80),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3884,(R (R Z7450 u16 16) u80 80),(R u65 Z130 65)⟩,⟨Z1035,(R Z4814 u91 91),Z1035,Z1035⟩,⟨(R u45 Z1873 45),(R (R Z5590 u91 91) u103 103),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨Z2731,Z6426,Z2731,Z2731⟩⟩,⟨⟨Z317,Z4210,Z7720,Z317⟩,⟨Z1204,(R Z5004 u103 103),Z1204,Z1204⟩,⟨(R u109 Z2110 109),Z5745,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R (R Z3051 u91 91) u127 127),Z6590,(R (R Z3051 u91 91) u127 127),(R (R Z3051 u91 91) u127 127)⟩⟩,⟨⟨Z489,(R (R Z4405 u56 56) u120 120),Z489,Z489⟩,⟨Z1416,(R Z5287 u103 103),Z1416,Z1416⟩,⟨(R u109 Z2318 109),Z6052,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3395,(R (R (R Z6934 u16 16) u80 80) u88 88),Z3395,Z3395⟩⟩,⟨⟨Z741,(R Z4632 u103 103),Z741,Z741⟩,⟨(R u29 Z1567 29),Z5437,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2512 113),(R (R Z6234 u16 16) u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3633,(R (R (R Z7295 u16 16) u80 80) u88 88),Z3633,Z3633⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38106 ok38106)
