import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s33361 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3408207) (lf 135249326424076) (lf 57349)) (node (lf 125905692598437) (lf 12080775220) (lf 1044953873959944260) (lf 125905692598437)) (node (lf 565315) (lf 7896026213243641315372) (lf 565315) (lf 565315)) (node (lf 7315693605) (lf 2056240) (lf 7315693605) (lf 7315693605))) (node (node (lf 9597722763) (lf 11275624592) (lf 108861718052886) (lf 9597722763)) (node (lf 1062952877763674276) (lf 83570400542744) (lf 9076870068527682142312) (lf 1062952877763674276)) (node (lf 61028331806791) (lf 98961147363380) (lf 61028331806791) (lf 61028331806791)) (node (lf 130307833233580) (lf 127553751547952) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 29139004465171) (lf 864785690750451747) (lf 127556637229126) (lf 29139004465171)) (node (lf 6936804533563976614036) (lf 116558702215196) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 9003002017000365523092) (lf 117655261069388) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 7986913337) (lf 1107999867945271376) (lf 7986913337) (lf 7986913337))) (node (node (lf 7896026205551489900678) (lf 15033172035) (lf 936856480001851440) (lf 7896026205551489900678)) (node (lf 516123) (lf 783720904437121068) (lf 516123) (lf 516123)) (node (lf 6241820749) (lf 1062934733606715404) (lf 6241820749) (lf 6241820749)) (node (lf 3260709) (lf 140748494503944) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1335443) (lf 3359067) (lf 129751902421006) (lf 1335443)) (node (lf 88859811120685952352403462) (lf 116557896908876) (lf 1153035867104346182) (lf 88859811120685952352403462)) (node (lf 97926681115943859833552900) (lf 94565516820524) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7449944167) (lf 16509747227) (lf 7449944167) (lf 7449944167))) (node (node (lf 95118293049483) (lf 92369916723224) (lf 1153035863883120662) (lf 95118293049483)) (node (lf 91277957943850287122169870) (lf 86871887822876) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 62128917192783) (lf 864791188845625398) (lf 62128917192783) (lf 62128917192783)) (node (lf 62129856946257) (lf 1071957876786708536) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 99516339658901) (lf 864786796906020910) (lf 16376332404) (lf 99516339658901)) (node (lf 93696104703966975552176150) (lf 774706002426953758) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 135804116164807) (lf 123159664394326) (lf 135804116164807) (lf 135804116164807)) (node (lf 17248813248) (lf 1108013062084804712) (lf 17248813248) (lf 17248813248))) (node (node (lf 118759605084310) (lf 819740903752515612) (lf 1107999865461932080) (lf 118759605084310)) (node (lf 2056363) (lf 954862088324022324) (lf 2056363) (lf 2056363)) (node (lf 6375989279) (lf 882790748645785614) (lf 6375989279) (lf 6375989279)) (node (lf 3408175) (lf 936849882931986440) (lf 3408175) (lf 3408175)))) (node (node (node (lf 11074183301) (lf 3309923) (lf 9076870019049658892302) (lf 11074183301)) (node (lf 128105521160357) (lf 702645112269930520) (lf 9076897071433748742214) (lf 128105521160357)) (node (lf 1035945575395639430) (lf 819750794793762862) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16040911015) (lf 1130531060825522212) (lf 16040911015) (lf 16040911015))) (node (node (lf 9961448981879698046982) (lf 85767007789084) (lf 11140464678) (lf 9961448981879698046982)) (node (lf 1369155863667154988) (lf 94568469331996) (lf 1369155863667154988) (lf 1369155863667154988)) (node (lf 14295916691) (lf 117659958689846) (lf 14295916691) (lf 14295916691)) (node (lf 16577896691) (lf 1130534361507938372) (lf 16577896691) (lf 16577896691))) (node (node (lf 30238650343447) (lf 1008905279020490804) (lf 1153029267752779812) (lf 30238650343447)) (node (lf 9076653868811560468630) (lf 819741998432305182) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1008925627905638552) (lf 138001863180296) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 3547567) (lf 1062927584632881160) (lf 3547567) (lf 3547567))) (node (node (lf 990878240020267148) (lf 98967321968692) (lf 140753998102576) (lf 990878240020267148)) (node (lf 12953559197) (lf 11275206728) (lf 12953559197) (lf 12953559197)) (node (lf 141302345474257) (lf 747682760227078164) (lf 141302345474257) (lf 141302345474257)) (node (lf 3359035) (lf 140750776483848) (lf 3359035) (lf 3359035)))) (node (node (node (lf 11208351879) (lf 3252619) (lf 7674728321559367811092) (lf 11208351879)) (node (lf 59926672416811) (lf 95667712540696) (lf 9076897076931306881104) (lf 59926672416811)) (node (lf 5302214667) (lf 11677581358) (lf 5302214667) (lf 5302214667)) (node (lf 15906726091) (lf 1044926383417786406) (lf 15906726091) (lf 15906726091))) (node (node (lf 783713206178758790) (lf 10940039198) (lf 114361557975096) (lf 783713206178758790)) (node (lf 64325255864341) (lf 864776895597117468) (lf 64325255864341) (lf 64325255864341)) (node (lf 119311307530389) (lf 117660629778496) (lf 119311307530389) (lf 119311307530389)) (node (lf 134706416615604) (lf 1130534361642156102) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 100615985504407) (lf 116553870278723) (lf 8707745999584586399782) (lf 100615985504407)) (node (lf 106115288719513) (lf 10603790366) (lf 106115288719513) (lf 106115288719513)) (node (lf 1810587) (lf 698136016963354636) (lf 1810587) (lf 1810587)) (node (lf 3162391) (lf 13153894408) (lf 3162391) (lf 3162391))) (node (node (lf 319523) (lf 94567664582700) (lf 9076897063737167347768) (lf 319523)) (node (lf 12819226783) (lf 783720898263105580) (lf 12819226783) (lf 12819226783)) (node (lf 1925351) (lf 747682760361295894) (lf 1925351) (lf 1925351)) (node (lf 3162439) (lf 140753058463752) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3277139) (lf 8707800028486463782924) (lf 77978150488493595035746308)) (node (lf 6641602578041397330052) (lf 954863186225037366) (lf 140751985475652) (lf 6641602578041397330052)) (node (lf 1614019) (lf 7896071249239915102252) (lf 1614019) (lf 1614019)) (node (lf 15906709733) (lf 13288824902) (lf 15906709733) (lf 15906709733))) (node (node (lf 13624270987) (lf 9664266307) (lf 129752439291926) (lf 13624270987)) (node (lf 1062952877763625100) (lf 117657945423896) (lf 1153056760509939822) (lf 1062952877763625100)) (node (lf 61029271330887) (lf 1008905279020564532) (lf 61029271330887) (lf 61029271330887)) (node (lf 1957999) (lf 134148203610139) (lf 1957999) (lf 1957999))) (node (node (lf 46731190542357) (lf 107213927055404) (lf 135253218738246) (lf 46731190542357)) (node (lf 9002857884217955877012) (lf 1008892085954936860) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 47834326425623) (lf 917580) (lf 47834326425623) (lf 47834326425623)) (node (lf 206716105818168) (lf 138004548747372) (lf 206716105818168) (lf 206716105818168))) (node (node (lf 31337759301653) (lf 711652313672171544) (lf 1071964470836232240) (lf 31337759301653)) (node (lf 1548467) (lf 94569274916908) (lf 1548467) (lf 1548467)) (node (lf 6241755165) (lf 1098963530625744908) (lf 6241755165) (lf 6241755165)) (node (lf 3211559) (lf 1098969576328445960) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1409359877) (lf 3490139) (lf 8781388847497343172622) (lf 1409359877)) (node (lf 100616656707719) (lf 123154966773838) (lf 1098997069622706246) (lf 100616656707719)) (node (lf 125357547602052) (lf 116559775957036) (lf 125357547602052) (lf 125357547602052)) (node (lf 7986864231) (lf 2097307) (lf 7986864231) (lf 7986864231))) (node (node (lf 95118293049477) (lf 819738698689306648) (lf 9076897045045469675542) (lf 95118293049477)) (node (lf 131403384938639) (lf 92369446305820) (lf 131403384938639) (lf 131403384938639)) (node (lf 62128917192777) (lf 105565330604086) (lf 62128917192777) (lf 62128917192777)) (node (lf 62129856716849) (lf 140754334187576) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 117110136316053) (lf 95662612439086) (lf 130857453863016) (lf 117110136316053)) (node (lf 135802102669491) (lf 94568603549726) (lf 135802102669491) (lf 135802102669491)) (node (lf 9076798002144061571270) (lf 137998104625160) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3162371) (lf 1130537662727225452) (lf 3162371) (lf 3162371))) (node (node (lf 253979) (lf 10470162460) (lf 135254426697776) (lf 253979)) (node (lf 4362575925) (lf 100066833006646) (lf 4362575925) (lf 4362575925)) (node (lf 1843297) (lf 118757658837006) (lf 1843297) (lf 1843297)) (node (lf 3211569) (lf 118760409694216) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1105927) (lf 3309929) (lf 1153003977911222292) (lf 1105927)) (node (lf 127555698237606) (lf 86871619387416) (lf 1071975472529522768) (lf 127555698237606)) (node (lf 57729796874311) (lf 864786791067549742) (lf 57729796874311) (lf 57729796874311)) (node (lf 9076870068535266164902) (lf 1130534359360454692) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 87420906365067) (lf 10940022812) (lf 129753513033766) (lf 87420906365067)) (node (lf 7717953587) (lf 7895990175650529263644) (lf 7717953587) (lf 7717953587)) (node (lf 8929188018558074372242) (lf 12885491776) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16577880243) (lf 1130538759554515012) (lf 16577880243) (lf 16577880243))) (node (node (lf 47830836371475) (lf 100066497790006) (lf 9002902910864219226148) (lf 47830836371475)) (node (lf 3825655861) (lf 864777994706092062) (lf 3825655861) (lf 3825655861)) (node (lf 778333) (lf 138002668584968) (lf 778333) (lf 778333)) (node (lf 3260681) (lf 891794094777597960) (lf 3260681) (lf 3260681))) (node (node (lf 1302559) (lf 116559508013140) (lf 1153029269094957112) (lf 1302559)) (node (lf 1564735) (lf 1376332) (lf 1564735) (lf 1564735)) (node (lf 1153045214564942040) (lf 891797948303196180) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3375425) (lf 1098992666072973320) (lf 3375425) (lf 3375425)))) (node (node (node (lf 13356032135) (lf 3539321) (lf 9076734914359372414996) (lf 13356032135)) (node (lf 59926672416805) (lf 810731503327019032) (lf 1071984269159415912) (lf 59926672416805)) (node (lf 42336231399437) (lf 8265105211006091182126) (lf 42336231399437) (lf 42336231399437)) (node (lf 1941613) (lf 1071947981182058534) (lf 1941613) (lf 1941613))) (node (node (lf 13959831694) (lf 98967322124340) (lf 135252279214136) (lf 13959831694)) (node (lf 93091568025198314593337364) (lf 105563585773596) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 134705007239381) (lf 622664) (lf 134705007239381) (lf 134705007239381)) (node (lf 2023543) (lf 1130538759688732742) (lf 2023543) (lf 2023543))) (node (node (lf 118209782161559) (lf 116553870311491) (lf 972886382303821862) (lf 118209782161559)) (node (lf 101716973658265) (lf 86868935409694) (lf 101716973658265) (lf 101716973658265)) (node (lf 1826971) (lf 738675560435449868) (lf 1826971) (lf 1826971)) (node (lf 3391773) (lf 15570108424) (lf 3391773) (lf 3391773))) (node (node (lf 1368227) (lf 864786795630952494) (lf 972886384317087812) (lf 1368227)) (node (lf 1441187619047702584) (lf 6715425585324827770924) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1990891) (lf 891797948437413910) (lf 1990891) (lf 1990891)) (node (lf 3342663) (lf 1099009158747635720) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 1335429) (lf 3424597) (lf 9003074034455920082956) (lf 1335429)) (node (lf 8412526040113556504708) (lf 105562780581952) (lf 1153051260133146692) (lf 8412526040113556504708)) (node (lf 1613893) (lf 954857684640268332) (lf 1613893) (lf 1613893)) (node (lf 16443613413) (lf 1769499) (lf 16443613413) (lf 16443613413))) (node (node (lf 24740957888523) (lf 116557896908867) (lf 17181098006) (lf 24740957888523)) (node (lf 26941189316623) (lf 6346391615862070296604) (lf 26941189316623) (lf 26941189316623)) (node (lf 100948774286038799349235726) (lf 1008905279020580916) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 110620845065368920025317422) (lf 17180262427) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 46732801187861) (lf 1008900880973979692) (lf 129756331606096) (lf 46732801187861)) (node (lf 31339772698647) (lf 819747501761806366) (lf 31339772698647) (lf 31339772698647)) (node (lf 12618104422856248672278) (lf 123152819290190) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 2056427) (lf 138005219836022) (lf 2056427) (lf 2056427))) (node (node (lf 101715094462613) (lf 810731505474502680) (lf 1044943972181000240) (lf 101715094462613)) (node (lf 1564851) (lf 819750800967778350) (lf 1564851) (lf 1564851)) (node (lf 14832803997) (lf 698139315632504846) (lf 14832803997) (lf 14832803997)) (node (lf 3162411) (lf 114354578391048) (lf 3162411) (lf 3162411)))) (node (node (node (lf 2483134469) (lf 3408225) (lf 140747018207246) (lf 2483134469)) (node (lf 6715398561535624495238) (lf 14362476630) (lf 9003056051943247773766) (lf 6715398561535624495238)) (node (lf 98531217785703672605851654) (lf 123156845821996) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7986798631) (lf 90170355744804) (lf 7986798631) (lf 7986798631))) (node (node (lf 774704907278172292) (lf 10939990040) (lf 107763145932836) (lf 774704907278172292)) (node (lf 1071961176664260750) (lf 11275567132) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1712272) (lf 1008906378532192310) (lf 1712272) (lf 1712272)) (node (lf 62129454063665) (lf 1130517868833275972) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 117110136283269) (lf 95665028186147) (lf 135255768875116) (lf 117110136283269)) (node (lf 135802102669463) (lf 783713204097630238) (lf 135802102669463) (lf 135802102669463)) (node (lf 9076798002144061472918) (lf 137998775795720) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3227907) (lf 1130538762373087342) (lf 3227907) (lf 3227907))) (node (node (lf 1269907) (lf 810734804009386014) (lf 140753058463792) (lf 1269907)) (node (lf 4094074925) (lf 105564391178304) (lf 4094074925) (lf 4094074925)) (node (lf 1585320401457348688) (lf 1130534357884059662) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3391797) (lf 1107993268392067080) (lf 3391797) (lf 3391797)))) (node (node (node (lf 4764803079) (lf 3309933) (lf 129752305074196) (lf 4764803079)) (node (lf 11745468587) (lf 11275534360) (lf 9003056057440805912656) (lf 11745468587)) (node (lf 44535120437257) (lf 105564793733166) (lf 44535120437257) (lf 44535120437257)) (node (lf 15638249700) (lf 140748495478820) (lf 15638249700) (lf 15638249700))) (node (node (lf 96217938927759) (lf 810734798842003486) (lf 13288128560) (lf 96217938927759)) (node (lf 12282388627) (lf 810733699934355484) (lf 12282388627) (lf 12282388627)) (node (lf 64327135043605) (lf 1008911876090331200) (lf 64327135043605) (lf 64327135043605)) (node (lf 958579) (lf 1130517868967493702) (lf 958579) (lf 958579))) (node (node (lf 47832447049751) (lf 1008911876090257472) (lf 1153051257985663012) (lf 47832447049751)) (node (lf 35737953542169) (lf 8265006123018195828766) (lf 35737953542169) (lf 35737953542169)) (node (lf 778323) (lf 129752774836232) (lf 778323) (lf 778323)) (node (lf 3457291) (lf 140747420631048) (lf 3457291) (lf 3457291))) (node (node (lf 86441664369572064459407374) (lf 810742500590780460) (lf 1153035866164822072) (lf 86441664369572064459407374)) (node (lf 4228309039) (lf 116559507750996) (lf 4228309039) (lf 4228309039)) (node (lf 843877) (lf 1044920335634071572) (lf 843877) (lf 843877)) (node (lf 3506497) (lf 129756868476936) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1188963496369373188) (lf 3391869) (lf 1153051256911921172) (lf 1188963496369373188)) (node (lf 90673421238059478307651596) (lf 7896026202248525037592) (lf 1099008065946943596) (lf 90673421238059478307651596)) (node (lf 59928820162573) (lf 11677859886) (lf 59928820162573) (lf 59928820162573)) (node (lf 7584194637) (lf 107762541953072) (lf 7584194637) (lf 7584194637))) (node (node (lf 12013707411) (lf 11275624560) (lf 14497120324) (lf 12013707411)) (node (lf 134702322573461) (lf 10469572636) (lf 134702322573461) (lf 134702322573461)) (node (lf 134704738771093) (lf 14362001480) (lf 134704738771093) (lf 134704738771093)) (node (lf 135805189939383) (lf 1044949473161969744) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 100615985488007) (lf 639043) (lf 972891879862042662) (lf 100615985488007)) (node (lf 833265998702641304) (lf 10603839518) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 2056395) (lf 828747552983023628) (lf 2056395) (lf 2056395)) (node (lf 3359007) (lf 16509747208) (lf 3359007) (lf 3359007))) (node (node (lf 29140078338053) (lf 954858788178526254) (lf 9076689904751377694788) (lf 29140078338053)) (node (lf 141300197744825) (lf 7896017206044386557996) (lf 141300197744825) (lf 141300197744825)) (node (lf 8929278100447367282850) (lf 1130533258909286422) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3457353) (lf 140753998102536) (lf 3457353) (lf 3457353))))) (node (node (node (node (lf 1335431) (lf 3359063) (lf 90169483231246) (lf 1335431)) (node (lf 56628003266567) (lf 12886081600) (lf 8707800060372300988486) (lf 56628003266567)) (node (lf 46734412128261) (lf 963864884029259820) (lf 46734412128261) (lf 46734412128261)) (node (lf 16443547813) (lf 16846225512) (lf 16443547813) (lf 16443547813))) (node (node (lf 9887652997285959254020) (lf 9664593987) (lf 1153022669743390742) (lf 9887652997285959254020)) (node (lf 34637770711055) (lf 711654508266242076) (lf 34637770711055) (lf 34637770711055)) (node (lf 53331750412365) (lf 8265105214304626065460) (lf 53331750412365) (lf 53331750412365)) (node (lf 16040935598) (lf 1130511270958104632) (lf 16040935598) (lf 16040935598))) (node (node (lf 117108257235091) (lf 11544059948) (lf 17181573200) (lf 117108257235091)) (node (lf 65424633159703) (lf 11275583518) (lf 65424633159703) (lf 65424633159703)) (node (lf 122610110881943) (lf 117661971955796) (lf 122610110881943) (lf 122610110881943)) (node (lf 208914457788476) (lf 1071984265065775208) (lf 208914457788476) (lf 208914457788476))) (node (node (lf 101165338640532) (lf 711654512695427100) (lf 1044949469739221040) (lf 101165338640532)) (node (lf 1466539) (lf 95668786823214) (lf 1466539) (lf 1466539)) (node (lf 6510338127) (lf 1130493675953225742) (lf 6510338127) (lf 6510338127)) (node (lf 3457325) (lf 130849266073608) (lf 3457325) (lf 3457325)))) (node (node (node (lf 4630814725) (lf 3514795) (lf 1153035863346249742) (lf 4630814725)) (node (lf 8486322024707295297670) (lf 756690509505986584) (lf 9003074066341757288518) (lf 8486322024707295297670)) (node (lf 126458200121538) (lf 8264952088618760306734) (lf 126458200121538) (lf 126458200121538)) (node (lf 15638257863) (lf 1130512369127571492) (lf 15638257863) (lf 15638257863))) (node (node (lf 43432789794827) (lf 783715955829489692) (lf 129753378816036) (lf 43432789794827)) (node (lf 62126769446959) (lf 774704902915325980) (lf 62126769446959) (lf 62126769446959)) (node (lf 5839167571) (lf 7896161326730020814902) (lf 5839167571) (lf 5839167571)) (node (lf 13577312604388730732592) (lf 1130531062973005892) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 7822230218758660702340) (lf 11677491246) (lf 135256305746036) (lf 7822230218758660702340)) (node (lf 9076653869361651925158) (lf 810734799580200990) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 123709622509721) (lf 137999849668616) (lf 123709622509721) (lf 123709622509721)) (node (lf 3416479) (lf 1062926485121237000) (lf 3416479) (lf 3416479))) (node (node (lf 10478164998020038606860) (lf 954849992085504030) (lf 1108016358136594480) (lf 10478164998020038606860)) (node (lf 499757) (lf 12886278208) (lf 499757) (lf 499757)) (node (lf 141302345490649) (lf 9932333076) (lf 141302345490649) (lf 141302345490649)) (node (lf 3359031) (lf 1044943972181000200) (lf 3359031) (lf 3359031)))) (node (node (node (lf 2617434119) (lf 3408241) (lf 8707601874500905631764) (lf 2617434119)) (node (lf 15772016811) (lf 6641611576436974796824) (lf 9003074071839315427408) (lf 15772016811)) (node (lf 5302231115) (lf 1008901980485681198) (lf 5302231115) (lf 5302231115)) (node (lf 15638249640) (lf 936839992360697894) (lf 15638249640) (lf 15638249640))) (node (node (lf 711647915559436422) (lf 86866653634590) (lf 15972810800) (lf 711647915559436422)) (node (lf 29140480991253) (lf 7896026204447548293148) (lf 29140480991253) (lf 29140480991253)) (node (lf 102762974726246480931749908) (lf 12885540928) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 7852433461) (lf 1130531063107223622) (lf 7852433461) (lf 7852433461))) (node (node (lf 87421443301523) (lf 10939367496) (lf 936839987327270950) (lf 87421443301523)) (node (lf 106115288719541) (lf 86866653675550) (lf 106115288719541) (lf 106115288719541)) (node (lf 1827037) (lf 134150821412872) (lf 1827037) (lf 1827037)) (node (lf 3162383) (lf 11006148616) (lf 3162383) (lf 3162383))) (node (node (lf 999903581552459926) (lf 94567664287788) (lf 1108004267937939512) (lf 999903581552459926)) (node (lf 12953575599) (lf 15033761888) (lf 12953575599) (lf 12953575599)) (node (lf 1925349) (lf 10403102742) (lf 1925349) (lf 1925349)) (node (lf 3195205) (lf 17181638664) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1188989885655097348) (lf 3506557) (lf 91269531746326) (lf 1188989885655097348)) (node (lf 103915460010125) (lf 954846689523990552) (lf 140753864687732) (lf 103915460010125)) (node (lf 100344827885064449117683724) (lf 100067638165556) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 7315497005) (lf 114359611818032) (lf 7315497005) (lf 7315497005))) (node (node (lf 14161436819) (lf 783720897659125804) (lf 135253084520516) (lf 14161436819)) (node (lf 134702591025317) (lf 10469605404) (lf 134702591025317) (lf 134702591025317)) (node (lf 9003002018649834406084) (lf 7516831820) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1112522164304265398) (lf 1071971070926241872) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 6715326495144419672198) (lf 14227767363) (lf 1153052357631524902) (lf 6715326495144419672198)) (node (lf 499755) (lf 117658348077086) (lf 499755) (lf 499755)) (node (lf 6510321749) (lf 1130517865075179532) (lf 6510321749) (lf 6510321749)) (node (lf 3490079) (lf 118758261948424) (lf 3490079) (lf 3490079))) (node (node (lf 10773348927598900822020) (lf 819754097892048948) (lf 8781587035567761784900) (lf 10773348927598900822020)) (node (lf 1153027620231151800) (lf 7084369473998944649260) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7047258181) (lf 16845668388) (lf 7047258181) (lf 7047258181)) (node (lf 3457357) (lf 107761535320076) (lf 3457357) (lf 3457357)))))) (node (node (node (node (node (lf 90117) (lf 3457359) (lf 972867688861040652) (lf 90117)) (node (lf 99517145063557) (lf 864791193677463606) (lf 1062968272469459012) (lf 99517145063557)) (node (lf 581699) (lf 819749697698054188) (lf 581699) (lf 581699)) (node (lf 7852564549) (lf 13153894427) (lf 7852564549) (lf 7852564549))) (node (node (lf 11476770955) (lf 94567664214060) (lf 114359276273686) (lf 11476770955)) (node (lf 1062944631225090188) (lf 10201186328) (lf 1153052362060709992) (lf 1062944631225090188)) (node (lf 44535523106831) (lf 954862082686779444) (lf 44535523106831) (lf 44535523106831)) (node (lf 15906717868) (lf 129752774836272) (lf 15906717868) (lf 15906717868))) (node (node (lf 46731190509587) (lf 864785697394393132) (lf 129755660517446) (lf 46731190509587)) (node (lf 9002857885867424759972) (lf 8265105201110486532124) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 9003002018649834291348) (lf 14362001484) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 7986815033) (lf 1130538760359821392) (lf 7986815033) (lf 7986815033))) (node (node (lf 7896026205551422750854) (lf 1335408) (lf 118760409694256) (lf 7896026205551422750854)) (node (lf 417835) (lf 864785697729937452) (lf 417835) (lf 417835)) (node (lf 761941) (lf 1130533258238197772) (lf 761941) (lf 761941)) (node (lf 3309861) (lf 936839987327189000) (lf 3309861) (lf 3309861)))) (node (node (node (lf 7158066364012550996100) (lf 3391835) (lf 130851414065166) (lf 7158066364012550996100)) (node (lf 100617059377319) (lf 9664593996) (lf 1044953874094161990) (lf 100617059377319)) (node (lf 125908377182341) (lf 11543363628) (lf 125908377182341) (lf 125908377182341)) (node (lf 7986815079) (lf 16510050422) (lf 7986815079) (lf 7986815079))) (node (node (lf 86321394720901) (lf 774708756306296856) (lf 1062968269382451222) (lf 86321394720901)) (node (lf 91277957943850287122137102) (lf 783718704608559132) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 53331750395977) (lf 864791189114060854) (lf 53331750395977) (lf 53331750395977)) (node (lf 62129856946225) (lf 1130537659237564472) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 117108525703317) (lf 95662344003630) (lf 16510550134) (lf 117108525703317)) (node (lf 93696104730989123407757334) (lf 774706002561171486) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 118211661586583) (lf 14362214486) (lf 118211661586583) (lf 118211661586583)) (node (lf 17248813248) (lf 1130538761970434152) (lf 17248813248) (lf 17248813248))) (node (node (lf 118759605084308) (lf 85771571232796) (lf 127557845188656) (lf 118759605084308)) (node (lf 2056347) (lf 1008905283852566580) (lf 2056347) (lf 2056347)) (node (lf 15101321431) (lf 891797947900542990) (lf 15101321431) (lf 15101321431)) (node (lf 3457327) (lf 140749836845064) (lf 3457327) (lf 3457327)))) (node (node (node (lf 13221666949) (lf 3342691) (lf 1153052356020912142) (lf 13221666949)) (node (lf 101166412513444) (lf 85772107743256) (lf 1153056757825585222) (lf 101166412513444)) (node (lf 44535120453701) (lf 7822239238048180518958) (lf 44535120453701) (lf 44535120453701)) (node (lf 16577781959) (lf 1062939682415673380) (lf 16577781959) (lf 16577781959))) (node (node (lf 9961593105863866925062) (lf 85767142006812) (lf 107763280150566) (lf 9961593105863866925062)) (node (lf 1466419) (lf 6715398554930970476572) (lf 1466419) (lf 1466419)) (node (lf 16309215443) (lf 123157516910646) (lf 16309215443) (lf 16309215443)) (node (lf 16443662547) (lf 1098986071620747332) (lf 16443662547) (lf 16443662547))) (node (node (lf 47830836387863) (lf 12080930868) (lf 972886382169604132) (lf 47830836387863)) (node (lf 1515577) (lf 819741998834958366) (lf 1515577) (lf 1515577)) (node (lf 119311374647448) (lf 108862053597192) (lf 119311374647448) (lf 119311374647448)) (node (lf 3178761) (lf 1098956382188716040) (lf 3178761) (lf 3178761))) (node (node (lf 990895282651873428) (lf 105564391735360) (lf 7305793459875714990136) (lf 990895282651873428)) (node (lf 12685058221) (lf 1376328) (lf 12685058221) (lf 12685058221)) (node (lf 141302345441489) (lf 85222083657748) (lf 141302345441489) (lf 141302345441489)) (node (lf 3391803) (lf 118761215098888) (lf 3391803) (lf 3391803)))) (node (node (node (lf 13355835527) (lf 3424633) (lf 7674737328758622568468) (lf 13355835527)) (node (lf 59926403964941) (lf 6715425574329711493144) (lf 1153055658985029712) (lf 59926403964941)) (node (lf 15772246155) (lf 7896161322331974303790) (lf 15772246155) (lf 15772246155)) (node (lf 15906726059) (lf 1130531060959739942) (lf 15906726059) (lf 15906726059))) (node (node (lf 114908697059469) (lf 10603749406) (lf 14497022008) (lf 114908697059469)) (node (lf 64324987297813) (lf 7822284264148849655836) (lf 64324987297813) (lf 64324987297813)) (node (lf 134704470319301) (lf 123158187999296) (lf 134704470319301) (lf 134704470319301)) (node (lf 134706416484532) (lf 1098987171132375110) (lf 134706416484532) (lf 134706416484532))) (node (node (lf 118208171548823) (lf 589891) (lf 8781532975879558823974) (lf 118208171548823)) (node (lf 101717107875993) (lf 86866653708318) (lf 101717107875993) (lf 101717107875993)) (node (lf 1827027) (lf 698139315498287116) (lf 1827027) (lf 1827027)) (node (lf 3277079) (lf 13288128520) (lf 3277079) (lf 3277079))) (node (node (lf 352291) (lf 11543904300) (lf 1153055657374416952) (lf 352291)) (node (lf 1581121) (lf 783720898397323308) (lf 1581121) (lf 1581121)) (node (lf 1990887) (lf 85222217875478) (lf 1990887) (lf 1990887)) (node (lf 3211591) (lf 1071986461069115400) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 1106053) (lf 3293523) (lf 1062968268711362572) (lf 1106053)) (node (lf 8412526040113757855906) (lf 1008906381753581622) (lf 8707908145663846449220) (lf 8412526040113757855906)) (node (lf 1630403) (lf 864785693971841068) (lf 1630403) (lf 1630403)) (node (lf 16443580645) (lf 16845946950) (lf 16443580645) (lf 16443580645))) (node (node (lf 13624500363) (lf 9664299043) (lf 130851950936086) (lf 13624500363)) (node (lf 1433647) (lf 1008889886931681304) (lf 1433647) (lf 1433647)) (node (lf 52232104501263) (lf 98963563315252) (lf 52232104501263) (lf 52232104501263)) (node (lf 62129856897071) (lf 138005084799024) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 46732801155093) (lf 107213927071788) (lf 17181491270) (lf 46732801155093)) (node (lf 9002857885867424645268) (lf 123155772080156) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 65426780905495) (lf 116555749425230) (lf 65426780905495) (lf 65426780905495)) (node (lf 206716105719864) (lf 130856380489838) (lf 206716105719864) (lf 206716105719864))) (node (node (lf 31337759301641) (lf 92369178460184) (lf 140750642249776) (lf 31337759301641)) (node (lf 1548459) (lf 1008900885806055468) (lf 1548459) (lf 1548459)) (node (lf 761885) (lf 1130537656284774412) (lf 761885) (lf 761885)) (node (lf 3227943) (lf 140748628738056) (lf 3227943) (lf 3227943)))) (node (node (node (lf 2483101701) (lf 3539291) (lf 7674593210272011567118) (lf 2483101701)) (node (lf 127004935774343) (lf 1179726) (lf 1108004268877463622) (lf 127004935774343)) (node (lf 1026937276495052932) (lf 963864885774172204) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7449927751) (lf 2097403) (lf 7449927751) (lf 7449927751))) (node (node (lf 702640716170477700) (lf 819744752580083736) (lf 1153055655092715542) (lf 702640716170477700)) (node (lf 855780147877691534) (lf 92369446338588) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 12396716473473078755400) (lf 963870381587365942) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 62129722695761) (lf 891820488761327684) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 99516339626117) (lf 107214061273134) (lf 135255500439656) (lf 99516339626117)) (node (lf 135802505339063) (lf 6641611579735509680158) (lf 135802505339063) (lf 135802505339063)) (node (lf 8191327264458147414166) (lf 85221680726024) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3187075) (lf 1099009161364930670) (lf 3187075) (lf 3187075))) (node (node (lf 221195) (lf 92369581113374) (lf 17181638704) (lf 221195)) (node (lf 4362575917) (lf 954863187835650102) (lf 4362575917) (lf 4362575917)) (node (lf 1585320401457348688) (lf 1044920335231418382) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3244337) (lf 1044942872669356040) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1006706695) (lf 3342697) (lf 101165002326036) (lf 1006706695)) (node (lf 127555698237604) (lf 810740302104395800) (lf 1108004269548552272) (lf 127555698237604)) (node (lf 44535120453641) (lf 7822284274044454305838) (lf 44535120453641) (lf 44535120453641)) (node (lf 1908841) (lf 1098968479434702884) (lf 1908841) (lf 1908841))) (node (node (lf 96216999387275) (lf 10469531676) (lf 130853024677926) (lf 96216999387275)) (node (lf 92487031301390908245950482) (lf 783712104586002460) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1744981) (lf 105558351380544) (lf 1744981) (lf 1744981)) (node (lf 16309182643) (lf 140750642962500) (lf 16309182643) (lf 16309182643))) (node (node (lf 47832446984211) (lf 12215148598) (lf 1044953871812460580) (lf 47832446984211)) (node (lf 35737953558553) (lf 864777994974527518) (lf 35737953558553) (lf 35737953558553)) (node (lf 761939) (lf 14496784392) (lf 761939) (lf 761939)) (node (lf 3293449) (lf 936830091722391560) (lf 3293449) (lf 3293449))) (node (node (lf 10551816850382935736334) (lf 123156577779808) (lf 7674737348549831868472) (lf 10551816850382935736334)) (node (lf 4362592311) (lf 11275206734) (lf 4362592311) (lf 4362592311)) (node (lf 1153045214564942032) (lf 936833944576983060) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3408193) (lf 1107999865461932040) (lf 3408193) (lf 3408193)))) (node (node (node (lf 891803995751956615) (lf 3187075) (lf 1153035863748902932) (lf 891803995751956615)) (node (lf 59926672416781) (lf 98966247473176) (lf 1099005866923688040) (lf 59926672416781)) (node (lf 59928551710733) (lf 117659421818926) (lf 59928551710733) (lf 59928551710733)) (node (lf 7584194667) (lf 1098969578946330662) (lf 7584194667) (lf 7584194667))) (node (node (lf 13959831692) (lf 100066832859171) (lf 17181376568) (lf 13959831692)) (node (lf 101716973740197) (lf 85767007830044) (lf 101716973740197) (lf 101716973740197)) (node (lf 121510599237781) (lf 7516831816) (lf 121510599237781) (lf 121510599237781)) (node (lf 7986896983) (lf 140754334302278) (lf 7986896983) (lf 7986896983))) (node (node (lf 100615985488019) (lf 123151745384515) (lf 8707755006783841157158) (lf 100615985488019)) (node (lf 106115288604825) (lf 10603823134) (lf 106115288604825) (lf 106115288604825)) (node (lf 1728715) (lf 1130493675819008012) (lf 1728715) (lf 1728715)) (node (lf 3440925) (lf 15838576648) (lf 3440925) (lf 3440925))) (node (node (lf 1400995) (lf 95667175882798) (lf 8560181070686570725444) (lf 1400995)) (node (lf 1441187619047702576) (lf 810742495758942252) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1925315) (lf 936833944711200790) (lf 1925315) (lf 1925315)) (node (lf 3375433) (lf 1108016358136594440) (lf 3375433) (lf 3375433))))) (node (node (node (node (lf 1597573) (lf 3473749) (lf 1153051256375050252) (lf 1597573)) (node (lf 1368103) (lf 954868683783176256) (lf 9076870048736472842308) (lf 1368103)) (node (lf 46734412161093) (lf 94565516771372) (lf 46734412161093) (lf 46734412161093)) (node (lf 15906676933) (lf 1769627) (lf 15906676933) (lf 15906676933))) (node (node (lf 42333143932939) (lf 123154966773795) (lf 7674593214670058078230) (lf 42333143932939)) (node (lf 61026184060967) (lf 6641539521041959993372) (lf 61026184060967) (lf 61026184060967)) (node (lf 100949364644900102929465358) (lf 12080234548) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16040935654) (lf 17181138992) (lf 16040935654) (lf 16040935654))) (node (node (lf 83418980840614172431630340) (lf 94568939651116) (lf 130855843250256) (lf 83418980840614172431630340)) (node (lf 65424767508519) (lf 864783498035593246) (lf 65424767508519) (lf 65424767508519)) (node (lf 119311441748167) (lf 15033172046) (lf 119311441748167) (lf 119311441748167)) (node (lf 208914994790492) (lf 17181925592) (lf 208914994790492) (lf 208914994790492))) (node (node (lf 119307280507029) (lf 83572548026392) (lf 1071965570347876400) (lf 119307280507029)) (node (lf 1564843) (lf 95668786495534) (lf 1564843) (lf 1564843)) (node (lf 123160135106716) (lf 698140415144149006) (lf 123160135106716) (lf 123160135106716)) (node (lf 3309867) (lf 14495907848) (lf 3309867) (lf 3309867)))) (node (node (node (lf 4630618117) (lf 3440993) (lf 9002839848374808018958) (lf 4630618117)) (node (lf 8486322024707362447522) (lf 15033565280) (lf 9076843028238220197958) (lf 8486322024707362447522)) (node (lf 98531217821732469624815622) (lf 11543642156) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 6912794663) (lf 828752501791981604) (lf 6912794663) (lf 6912794663))) (node (node (lf 774704907479523460) (lf 10201096216) (lf 108862657576996) (lf 774704907479523460)) (node (lf 1071961176664227982) (lf 6420241642551826022428) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 15034097808) (lf 12214435894) (lf 15034097808) (lf 15034097808)) (node (lf 13577312605488510992464) (lf 118760410406980) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 6641530511650192507012) (lf 95668451278894) (lf 17181802604) (lf 6641530511650192507012)) (node (lf 135801968418967) (lf 95668115193886) (lf 135801968418967) (lf 135801968418967)) (node (lf 9076798001593970114710) (lf 1269768) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3260675) (lf 1108019659154571380) (lf 3260675) (lf 3260675))) (node (node (lf 1269899) (lf 819742003264143390) (lf 1071986461069115440) (lf 1269899)) (node (lf 4094074909) (lf 954868685393788992) (lf 4094074909) (lf 4094074909)) (node (lf 193520556818512) (lf 1107970730014720014) (lf 193520556818512) (lf 193520556818512)) (node (lf 3424565) (lf 140750642249736) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1543626759) (lf 3162479) (lf 134150351650836) (lf 1543626759)) (node (lf 11611234443) (lf 8264916047727113371672) (lf 9076843033735778336848) (lf 11611234443)) (node (lf 57729259970569) (lf 95665028399150) (lf 57729259970569) (lf 57729259970569)) (node (lf 128108541542568) (lf 91269867372582) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 96217938911371) (lf 819744752982736926) (lf 13959299120) (lf 96217938911371)) (node (lf 16308953267) (lf 810733702350274588) (lf 16308953267) (lf 16308953267)) (node (lf 12544308438262509879364) (lf 12885524544) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 7852679221) (lf 118760544624710) (lf 7852679221) (lf 7852679221))) (node (node (lf 84023517546408279848181778) (lf 105564055928896) (lf 1153052357497307172) (lf 84023517546408279848181778)) (node (lf 4362543157) (lf 864777997390446622) (lf 4362543157) (lf 4362543157)) (node (lf 778315) (lf 138004547862536) (lf 778315) (lf 778315)) (node (lf 3178765) (lf 10066509832) (lf 3178765) (lf 3178765))) (node (node (lf 105014031999119) (lf 819749699845537836) (lf 1044953873154637880) (lf 105014031999119)) (node (lf 4228309023) (lf 14228455508) (lf 4228309023) (lf 4228309023)) (node (lf 843843) (lf 1130531059751780372) (lf 843843) (lf 843843)) (node (lf 3522881) (lf 130856380121096) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1188989884648439812) (lf 3416479) (lf 9003083046053221351444) (lf 1188989884648439812)) (node (lf 90673421238057828838834188) (lf 100065759117336) (lf 140753327816812) (lf 90673421238057828838834188)) (node (lf 59928551661581) (lf 7084369478396991160372) (lf 59928551661581) (lf 59928551661581)) (node (lf 7584194605) (lf 138001863180336) (lf 7584194605) (lf 7584194605))) (node (node (lf 14161191059) (lf 1376419) (lf 127556503011396) (lf 14161191059)) (node (lf 103916265447589) (lf 954848888547278876) (lf 103916265447589) (lf 103916265447589)) (node (lf 134705007206597) (lf 15033172040) (lf 134705007206597) (lf 134705007206597)) (node (lf 135805928259798) (lf 1130531063778312272) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 118208171532423) (lf 1008922871206674499) (lf 8781587019075087368230) (lf 118208171532423)) (node (lf 864792845361676440) (lf 954849989938020382) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 1663131) (lf 882790748511567884) (lf 1663131) (lf 1663131)) (node (lf 3408159) (lf 2097160) (lf 3408159) (lf 3408159))) (node (node (lf 55528894341157) (lf 1008901983707070510) (lf 1153030369411907652) (lf 55528894341157)) (node (lf 141300197728441) (lf 8264952087519248678956) (lf 141300197728441) (lf 141300197728441)) (node (lf 1876069) (lf 1071941933532561430) (lf 1876069) (lf 1876069)) (node (lf 3375437) (lf 8707529812508821061644) (lf 3375437) (lf 3375437))))) (node (node (node (node (lf 1597575) (lf 3408215) (lf 91268994875406) (lf 1597575)) (node (lf 10846928735012479320070) (lf 9664299080) (lf 8781587036667273412678) (lf 10846928735012479320070)) (node (lf 97926681115943860034904130) (lf 1008900880974053420) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 15369543845) (lf 15838961772) (lf 15369543845) (lf 15369543845))) (node (node (lf 9887797121270128132100) (lf 1335440) (lf 7674728322658879438870) (lf 9887797121270128132100)) (node (lf 61026049777679) (lf 7822131141761518780444) (lf 61026049777679) (lf 61026049777679)) (node (lf 62127843434573) (lf 117659824472116) (lf 62127843434573) (lf 62127843434573)) (node (lf 16040902830) (lf 891813891691561016) (lf 16040902830) (lf 16040902830))) (node (node (lf 99516339626131) (lf 11543273516) (lf 15571026024) (lf 99516339626131)) (node (lf 93694038668630720082395158) (lf 6641602572536254922782) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 135804250415303) (lf 1008922872280514644) (lf 135804250415303) (lf 135804250415303)) (node (lf 1711431637323710524) (lf 1130534363923857512) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 118757524684948) (lf 774704907478728732) (lf 1062963868517138480) (lf 118757524684948)) (node (lf 1466523) (lf 11678318638) (lf 1466523) (lf 1466523)) (node (lf 6510338079) (lf 747682759824424974) (lf 6510338079) (lf 6510338079)) (node (lf 3506477) (lf 17180262408) (lf 3506477) (lf 3506477)))) (node (node (node (lf 10000375941) (lf 3539297) (lf 1044953870336065550) (lf 10000375941)) (node (lf 101716168335525) (lf 6346382606463792283672) (lf 1153051260267364422) (lf 101716168335525)) (node (lf 117661100425350) (lf 810743597954924590) (lf 117661100425350) (lf 117661100425350)) (node (lf 15638257831) (lf 118758262923300) (lf 15638257831) (lf 15638257831))) (node (node (lf 25840603750407) (lf 878297595318222876) (lf 134151425392676) (lf 25840603750407)) (node (lf 62126769446957) (lf 774704903049543708) (lf 62126769446957) (lf 62126769446957)) (node (lf 102158438002440724053245970) (lf 954863184077553718) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 1990771) (lf 1062957274601717828) (lf 1990771) (lf 1990771))) (node (node (lf 7822230220957683957892) (lf 98961147199523) (lf 17181868148) (lf 7822230220957683957892)) (node (lf 9076653869361651925142) (lf 7822230222052832739358) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 123709622493337) (lf 10402267144) (lf 123709622493337) (lf 123709622493337)) (node (lf 3449251) (lf 666610811518697480) (lf 3449251) (lf 3449251))) (node (node (lf 85837127663780156267462668) (lf 1008893187614048286) (lf 140753461166128) (lf 85837127663780156267462668)) (node (lf 499741) (lf 11274911816) (lf 499741) (lf 499741)) (node (lf 141302345490641) (lf 10403086356) (lf 141302345490641) (lf 141302345490641)) (node (lf 3408183) (lf 1062958370958917640) (lf 3408183) (lf 3408183)))) (node (node (node (lf 4764917767) (lf 3457393) (lf 7674593213570546450452) (lf 4764917767)) (node (lf 8633859947400709554314) (lf 6715398552731947221016) (lf 1153051260938453072) (lf 8633859947400709554314)) (node (lf 7181279307) (lf 11677564974) (lf 7181279307) (lf 7181279307)) (node (lf 15638233256) (lf 1130517866820010022) (lf 15638233256) (lf 15638233256))) (node (node (lf 783705509597364358) (lf 954852741804097566) (lf 16375513136) (lf 783705509597364358)) (node (lf 64324987412501) (lf 819740901605031964) (lf 64324987412501) (lf 64324987412501)) (node (lf 12544308438262509764628) (lf 954868681635692608) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 7852564533) (lf 1062958374113345606) (lf 7852564533) (lf 7852564533))) (node (node (lf 100615582834835) (lf 5100863555) (lf 140748628820006) (lf 100615582834835)) (node (lf 101717107974313) (lf 954849988058873886) (lf 101717107974313) (lf 101717107974313)) (node (lf 1810643) (lf 138005084798984) (lf 1810643) (lf 1810643)) (node (lf 3244303) (lf 11140382728) (lf 3244303) (lf 3244303))) (node (node (lf 999903581552459918) (lf 94567664304172) (lf 140751985377336) (lf 999903581552459918)) (node (lf 12953575583) (lf 1376368) (lf 12953575583) (lf 12953575583)) (node (lf 1990885) (lf 16845553686) (lf 1990885) (lf 1990885)) (node (lf 3227973) (lf 1062977062656868360) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1006739467) (lf 3539325) (lf 10066722838) (lf 1006739467)) (node (lf 130304812884133) (lf 10201137176) (lf 140753998905462) (lf 130304812884133)) (node (lf 100344827939109294114947084) (lf 864790089602433076) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 110016382146554406048989228) (lf 138002668585008) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 7748434236364146507923) (lf 878297596391964716) (lf 17181474884) (lf 7748434236364146507923)) (node (lf 134702591025301) (lf 85769423798300) (lf 134702591025301) (lf 134702591025301)) (node (lf 8117540287063797563540) (lf 639052) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 135805122822326) (lf 1130534362313244752) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 7895918115861830975622) (lf 14362632278) (lf 9076897053841562697766) (lf 7895918115861830975622)) (node (lf 499739) (lf 1008893185466564638) (lf 499739) (lf 499739)) (node (lf 6510321741) (lf 118757658820620) (lf 6510321741) (lf 6510321741)) (node (lf 3178789) (lf 1062939679260966920) (lf 3178789) (lf 3178789))) (node (node (lf 88255274414894044026257412) (lf 864790094165835828) (lf 9002947964452679057476) (lf 88255274414894044026257412)) (node (lf 140750441922748) (lf 819749695013699628) (lf 140750441922748) (lf 140750441922748)) (node (lf 7047258149) (lf 11141341222) (lf 7047258149) (lf 7047258149)) (node (lf 3490125) (lf 114358605185036) (lf 3490125) (lf 3490125)))))) (node (node (node (node (node (lf 90119) (lf 3490127) (lf 936825693676109836) (lf 90119)) (node (lf 125906229469349) (lf 100065222393910) (lf 1071975471724216388) (lf 125906229469349)) (node (lf 614467) (lf 100067101294636) (lf 614467) (lf 614467)) (node (lf 7852564517) (lf 13154607172) (lf 7852564517) (lf 7852564517))) (node (node (lf 13624254603) (lf 95668451541038) (lf 14496743446) (lf 13624254603)) (node (lf 1062952877763674252) (lf 116558433779736) (lf 9003083094431732973676) (lf 1062952877763674252)) (node (lf 61028331806735) (lf 12080185396) (lf 61028331806735) (lf 61028331806735)) (node (lf 130307833233580) (lf 130852286480432) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 46732801122323) (lf 107213927022636) (lf 130855172161606) (lf 46732801122323)) (node (lf 9002857885867424759956) (lf 963856089681149980) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1761367) (lf 123152819290188) (lf 1761367) (lf 1761367)) (node (lf 7852597305) (lf 127557845606504) (lf 7852597305) (lf 7852597305))) (node (node (lf 1253401) (lf 917571) (lf 1044942872669356080) (lf 1253401)) (node (lf 11584834534455200006170) (lf 94569274867756) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 6241820701) (lf 1071941932861472780) (lf 6241820701) (lf 6241820701)) (node (lf 3326245) (lf 118758396182536) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1089541) (lf 3440987) (lf 135249460641806) (lf 1089541)) (node (lf 96218610196615) (lf 1179724) (lf 1062968272603676742) (lf 96218610196615)) (node (lf 125358554259650) (lf 7896161321232462676012) (lf 125358554259650) (lf 125358554259650)) (node (lf 7047274567) (lf 16846340214) (lf 7047274567) (lf 7047274567))) (node (node (lf 95117487743109) (lf 783715955561054232) (lf 1153049058022850582) (lf 95117487743109)) (node (lf 96218744414351) (lf 810740302372831260) (lf 96218744414351) (lf 96218744414351)) (node (lf 62127843418185) (lf 864791189248278582) (lf 62127843418185) (lf 62127843418185)) (node (lf 62129856913489) (lf 1107986673805738040) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 99516071190661) (lf 107214061240366) (lf 2097368) (lf 99516071190661)) (node (lf 101717107957927) (lf 7822194193255813709854) (lf 101717107957927) (lf 101717107957927)) (node (lf 135804653068487) (lf 15033303136) (lf 135804653068487) (lf 135804653068487)) (node (lf 17248813248) (lf 1071986464089030764) (lf 17248813248) (lf 17248813248))) (node (node (lf 1269787) (lf 85771571281948) (lf 129756868476976) (lf 1269787)) (node (lf 9224227824150015983770) (lf 98967321706548) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 15101321375) (lf 936833944174329870) (lf 15101321375) (lf 15101321375)) (node (lf 3506479) (lf 891820483057057800) (lf 3506479) (lf 3506479)))) (node (node (node (lf 13221798021) (lf 3178857) (lf 7674521155976508391444) (lf 13221798021)) (node (lf 1044936279962468516) (lf 8264852997332330070040) (lf 1044953874765250640) (lf 1044936279962468516)) (node (lf 57729259987013) (lf 7896026214343152943150) (lf 57729259987013) (lf 57729259987013)) (node (lf 16577781927) (lf 1130533259848810532) (lf 16577781927) (lf 16577781927))) (node (node (lf 9961593105864873598986) (lf 954852741669879836) (lf 114360350015526) (lf 9961593105864873598986)) (node (lf 3691421747) (lf 7084333436405832597532) (lf 3691421747) (lf 3691421747)) (node (lf 14430134419) (lf 12214730806) (lf 14430134419) (lf 14430134419)) (node (lf 16443662515) (lf 1130537660042870852) (lf 16443662515) (lf 16443662515))) (node (node (lf 47832447000599) (lf 12080144436) (lf 8707755005684329529380) (lf 47832447000599)) (node (lf 35737953558581) (lf 819742001116659742) (lf 35737953558581) (lf 35737953558581)) (node (lf 123159866687640) (lf 138001997414408) (lf 123159866687640) (lf 123159866687640)) (node (lf 3211529) (lf 738671705165299720) (lf 3211529) (lf 3211529))) (node (node (lf 990895282651873420) (lf 11275468872) (lf 7674728341350577111096) (lf 990895282651873420)) (node (lf 12685058205) (lf 123156577386572) (lf 12685058205) (lf 12685058205)) (node (lf 9445746397716005191888) (lf 882790749048438804) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3473723) (lf 1062963868517138440) (lf 3473723) (lf 3473723)))) (node (node (node (lf 11208417415) (lf 3449251) (lf 8707754996888236507156) (lf 11208417415)) (node (lf 33538393350181) (lf 7084360455804573614104) (lf 1153056758496673872) (lf 33538393350181)) (node (lf 128656485138570) (lf 954858786031042606) (lf 128656485138570) (lf 128656485138570)) (node (lf 16040943819) (lf 1062940781927301158) (lf 16040943819) (lf 16040943819))) (node (node (lf 9731948684) (lf 94569275613228) (lf 129754720993336) (lf 9731948684)) (node (lf 93089501971846011145191444) (lf 7896071240443822080028) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 117112149942421) (lf 12885819456) (lf 117112149942421) (lf 117112149942421)) (node (lf 1103514964915290292) (lf 1130537660177088582) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 100615582834823) (lf 1597512) (lf 1153029267886997542) (lf 100615582834823)) (node (lf 106115288703145) (lf 954849988058906654) (lf 106115288703145) (lf 106115288703145)) (node (lf 1827019) (lf 698140415009931276) (lf 1827019) (lf 1827019)) (node (lf 3424537) (lf 13959299080) (lf 3424537) (lf 3424537))) (node (node (lf 417827) (lf 810743600102408238) (lf 1153056756886061112) (lf 417827)) (node (lf 11806208975238779568176) (lf 783720900679024684) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1892547) (lf 882790749182656534) (lf 1892547) (lf 1892547)) (node (lf 3227975) (lf 1099008059235991560) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 1138821) (lf 3375445) (lf 1098997065730392076) (lf 1138821)) (node (lf 8412490009117514285188) (lf 12214992950) (lf 9076843027138708570180) (lf 8412490009117514285188)) (node (lf 1663171) (lf 105564659515436) (lf 1663171) (lf 1663171)) (node (lf 15638241477) (lf 13959913552) (lf 15638241477) (lf 15638241477))) (node (node (lf 7453250302387237781643) (lf 9664299075) (lf 134150485868566) (lf 7453250302387237781643)) (node (lf 26941189349415) (lf 123155503644696) (lf 26941189349415) (lf 26941189349415)) (node (lf 61028197523471) (lf 12080218164) (lf 61028197523471) (lf 61028197523471)) (node (lf 62129856700463) (lf 135250333057072) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 29139004465157) (lf 954857689941966892) (lf 14497218640) (lf 29139004465157)) (node (lf 1499191) (lf 10469900316) (lf 1499191) (lf 1499191)) (node (lf 12618104422856248672326) (lf 14227767374) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 206715971502136) (lf 138004682965102) (lf 206715971502136) (lf 206715971502136))) (node (node (lf 31337759285257) (lf 774702708455473176) (lf 936857579513495600) (lf 31337759285257)) (node (lf 1548443) (lf 94569275195436) (lf 1548443) (lf 1548443)) (node (lf 15101305045) (lf 1107970729880502284) (lf 15101305045) (lf 15101305045)) (node (lf 3309863) (lf 107756703318024) (lf 3309863) (lf 3309863)))) (node (node (node (lf 4630585349) (lf 3318163) (lf 1153012773601722382) (lf 4630585349)) (node (lf 100617059360903) (lf 1008922874427998292) (lf 140751985492038) (lf 100617059360903)) (node (lf 1630279) (lf 117659287601196) (lf 1630279) (lf 1630279)) (node (lf 7449927719) (lf 747687708499165220) (lf 7449927719) (lf 7449927719))) (node (node (lf 774698310208405636) (lf 954852741401444376) (lf 1153056754604359702) (lf 774698310208405636)) (node (lf 1071961176664260774) (lf 954855490448949276) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1835217) (lf 12214403126) (lf 1835217) (lf 1835217)) (node (lf 62129722695729) (lf 1130512371275055172) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 117108525670533) (lf 1008901984982138926) (lf 17181769832) (lf 117108525670533)) (node (lf 101717107859607) (lf 7084333437505344225310) (lf 101717107859607) (lf 101717107859607)) (node (lf 9076798002144061571222) (lf 137998238859272) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3195139) (lf 1130537662861443182) (lf 3195139) (lf 3195139))) (node (node (lf 1286299) (lf 774706006990356510) (lf 1062977062656868400) (lf 1286299)) (node (lf 4362575901) (lf 963870387090407478) (lf 4362575901) (lf 4362575901)) (node (lf 1585320401457348688) (lf 1130531059349127182) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3309873) (lf 1062957271447273480) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1543577607) (lf 3178861) (lf 108861583835156) (lf 1543577607)) (node (lf 3154485291) (lf 963862689435271192) (lf 8707908152260916215888) (lf 3154485291)) (node (lf 57729259986953) (lf 8265006131814288850990) (lf 57729259986953) (lf 57729259986953)) (node (lf 7584161865) (lf 1107975678689460260) (lf 7584161865) (lf 7584161865))) (node (node (lf 87420906365063) (lf 878296495940796446) (lf 135251071254566) (lf 87420906365063)) (node (lf 12282405043) (lf 95667980976156) (lf 12282405043) (lf 12282405043)) (node (lf 64327135158341) (lf 954868679756578880) (lf 64327135158341) (lf 64327135158341)) (node (lf 9224480056519836713138) (lf 140754334285892) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 30238650327047) (lf 12214362166) (lf 1062968270321975332) (lf 30238650327047)) (node (lf 4362543159) (lf 7822284265248361283614) (lf 4362543159) (lf 4362543159)) (node (lf 761931) (lf 16846094344) (lf 761931) (lf 761931)) (node (lf 3326217) (lf 1062930883167813640) (lf 3326217) (lf 3326217))) (node (node (lf 10551960982613777399830) (lf 1376400) (lf 9076689898154307928120) (lf 10551960982613777399830)) (node (lf 4362592303) (lf 1376334) (lf 4362592303) (lf 4362592303)) (node (lf 1153045214564909264) (lf 118757658886164) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3440961) (lf 140751447654408) (lf 3440961) (lf 3440961)))) (node (node (node (lf 40133852209159) (lf 3219847) (lf 1153049057888632852) (lf 40133852209159)) (node (lf 59926403915789) (lf 7084369463003828371480) (lf 1108013066178445416) (lf 59926403915789)) (node (lf 59928820162629) (lf 1008901981559586862) (lf 59928820162629) (lf 59928820162629)) (node (lf 7315742797) (lf 1107976778201088038) (lf 7315742797) (lf 7315742797))) (node (node (lf 1543675923) (lf 11275624520) (lf 108864805060676) (lf 1543675923)) (node (lf 101716973740181) (lf 954848888547246108) (lf 101716973740181) (lf 101716973740181)) (node (lf 134704738771141) (lf 639048) (lf 134704738771141) (lf 134704738771141)) (node (lf 7986798679) (lf 118761215713360) (lf 7986798679) (lf 7986798679))) (node (node (lf 118208171532435) (lf 7516815427) (lf 8781541983078813581350) (lf 118208171532435)) (node (lf 864792845495992488) (lf 954849988058923038) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 2056403) (lf 747682759690207244) (lf 2056403) (lf 2056403)) (node (lf 3490077) (lf 15972810760) (lf 3490077) (lf 3490077))) (node (node (lf 1466531) (lf 95667175915566) (lf 8707755023276515573828) (lf 1466531)) (node (lf 1441187619047669808) (lf 810742496027377708) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1925283) (lf 1044920335768289302) (lf 1925283) (lf 1925283)) (node (lf 3408201) (lf 140753461166088) (lf 3408201) (lf 3408201))))) (node (node (node (node (lf 1138823) (lf 3490133) (lf 82472901722126) (lf 1138823)) (node (lf 30239724199943) (lf 1008911879311720512) (lf 1153052359644790852) (lf 30239724199943)) (node (lf 42336097181701) (lf 11543314476) (lf 42336097181701) (lf 42336097181701)) (node (lf 15906676901) (lf 2056408) (lf 15906676901) (lf 15906676901))) (node (node (lf 42333143932933) (lf 123154966773827) (lf 936831191234248726) (lf 42333143932933)) (node (lf 61026184060943) (lf 7084261378811794538524) (lf 61026184060943) (lf 61026184060943)) (node (lf 1712209) (lf 8265096207105371308084) (lf 1712209) (lf 1712209)) (node (lf 131407344877742) (lf 17181925424) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 86321931657363) (lf 94565516730412) (lf 134154378182736) (lf 86321931657363)) (node (lf 30239992635415) (lf 92369580556318) (lf 30239992635415) (lf 30239992635415)) (node (lf 119311441748119) (lf 917582) (lf 119311441748119) (lf 119311441748119)) (node (lf 208914994790460) (lf 1062977065811017832) (lf 208914994790460) (lf 208914994790460))) (node (node (lf 119309428007063) (lf 954846693550620696) (lf 140750776483888) (lf 119309428007063)) (node (lf 1564827) (lf 95668786544686) (lf 1564827) (lf 1564827)) (node (lf 1826911) (lf 10403037198) (lf 1826911) (lf 1826911)) (node (lf 3375405) (lf 127550328537096) (lf 3375405) (lf 3375405)))) (node (node (node (lf 2483200005) (lf 3473761) (lf 972891878251429902) (lf 2483200005)) (node (lf 8486285992611741450374) (lf 1179760) (lf 1153049061244076102) (lf 8486285992611741450374)) (node (lf 98531217821735768159698950) (lf 6715425586424339398702) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16040927463) (lf 882795697320525860) (lf 16040927463) (lf 16040927463))) (node (node (lf 1171471) (lf 92369916755996) (lf 114360215797796) (lf 1171471)) (node (lf 35737416622125) (lf 6641602571436743295004) (lf 35737416622125) (lf 35737416622125)) (node (lf 15034097808) (lf 963870381587415094) (lf 15034097808) (lf 15034097808)) (node (lf 13577312605488510795824) (lf 138003206406212) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 7822122132367603810436) (lf 95665028358190) (lf 135255903092846) (lf 7822122132367603810436)) (node (lf 135801968320663) (lf 810734799177547806) (lf 135801968320663) (lf 135801968320663)) (node (lf 123709622509781) (lf 90170355646472) (lf 123709622509781) (lf 123709622509781)) (node (lf 3293443) (lf 1130538762775740532) (lf 3293443) (lf 3293443))) (node (node (lf 1286173) (lf 864777999537930270) (lf 1099008059235991600) (lf 1286173)) (node (lf 499765) (lf 1008911880922333248) (lf 499765) (lf 499765)) (node (lf 193520556802128) (lf 698140415546802196) (lf 193520556802128) (lf 193520556802128)) (node (lf 3506485) (lf 936857579513495560) (lf 3506485) (lf 3506485)))) (node (node (node (lf 2617368583) (lf 3244399) (lf 135249863294996) (lf 2617368583)) (node (lf 15772000427) (lf 774702706307989528) (lf 1153049061915164752) (lf 15772000427)) (node (lf 57729796874249) (lf 11677532206) (lf 57729796874249) (lf 57729796874249)) (node (lf 128108541542568) (lf 882796796832153638) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 96217938911367) (lf 86866250981406) (lf 1769520) (lf 96217938911367)) (node (lf 8929043885775664726162) (lf 98966515908636) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 12544200348022960848916) (lf 1008911876090347584) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 958549) (lf 138003206422598) (lf 958549) (lf 958549))) (node (node (lf 84023517546404981246148614) (lf 12886237248) (lf 1153055656032239652) (lf 84023517546404981246148614)) (node (lf 3825639449) (lf 105563719991326) (lf 3825639449) (lf 3825639449)) (node (lf 778267) (lf 130852286480392) (lf 778267) (lf 778267)) (node (lf 3195149) (lf 1062931982679457800) (lf 3195149) (lf 3195149))) (node (node (lf 855771350710796430) (lf 864785696119324716) (lf 1062968271664152632) (lf 855771350710796430)) (node (lf 4228243487) (lf 14362673238) (lf 4228243487) (lf 4228243487)) (node (lf 106994141370981130044981282) (lf 1071941933398343700) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3547567) (lf 134154915053576) (lf 3547567) (lf 3547567)))) (node (node (node (lf 9740205143286557491204) (lf 3441021) (lf 1153055654958497812) (lf 9740205143286557491204)) (node (lf 130303739125925) (lf 7896071238244798824472) (lf 1108016364713328750) (lf 130303739125925)) (node (lf 100344827939109294114947140) (lf 819754093328646196) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 62129722466349) (lf 108862053597232) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 12013723795) (lf 783720896249823267) (lf 129755526299716) (lf 12013723795)) (node (lf 103916265447573) (lf 963856087936237596) (lf 103916265447573) (lf 103916265447573)) (node (lf 121510330671253) (lf 917576) (lf 121510330671253) (lf 121510330671253)) (node (lf 135805928259766) (lf 1062963868517138459) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 118209782210711) (lf 116555749425219) (lf 1153035864956862502) (lf 118209782210711)) (node (lf 516157) (lf 116558836432926) (lf 516157) (lf 516157)) (node (lf 9224371956932425629850) (lf 891797947766325260) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3440927) (lf 747687700647411720) (lf 3440927) (lf 3440927))) (node (node (lf 10773132750418740527108) (lf 95667176210478) (lf 972891881875308612) (lf 10773132750418740527108)) (node (lf 106115624304824) (lf 810742498443296812) (lf 106115624304824) (lf 106115624304824)) (node (lf 7315726437) (lf 1107970730551590934) (lf 7315726437) (lf 7315726437)) (node (lf 3391821) (lf 90169349013516) (lf 3391821) (lf 3391821))))) (node (node (node (node (lf 1204363) (lf 3424599) (lf 9529851918) (lf 1204363)) (node (lf 10847144907794593103878) (lf 9664593992) (lf 9002947965552190685254) (lf 10847144907794593103878)) (node (lf 97926681079912863791333380) (lf 94565516804140) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 9003074085041038983332) (lf 15973179502) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 86321394720907) (lf 1179715) (lf 8707800033984021921814) (lf 86321394720907)) (node (lf 91276186993368266130636814) (lf 8264852999531353325596) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 53331750412361) (lf 123157382692916) (lf 53331750412361) (lf 53331750412361)) (node (lf 131407344877742) (lf 138003206307896) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 117108525670547) (lf 819750800632234030) (lf 15839461484) (lf 117108525670547)) (node (lf 93696104730989123407855654) (lf 6715389548831227346974) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 119311441649815) (lf 123159530176596) (lf 119311441649815) (lf 119311441649815)) (node (lf 2105568) (lf 1099005862830047336) (lf 2105568) (lf 2105568))) (node (node (lf 972878684850667668) (lf 783712106733486108) (lf 1071971067906097200) (lf 972878684850667668)) (node (lf 2056371) (lf 98967321378868) (lf 2056371) (lf 2056371)) (node (lf 6376054863) (lf 85221681004558) (lf 6376054863) (lf 6376054863)) (node (lf 3522861) (lf 882806686598234120) (lf 3522861) (lf 3522861)))) (node (node (node (lf 11074117765) (lf 3162467) (lf 1062968268845580302) (lf 11074117765)) (node (lf 128104447402149) (lf 6715317487938654404632) (lf 9076870049835984470086) (lf 128104447402149)) (node (lf 126457193447558) (lf 98967723868206) (lf 126457193447558) (lf 126457193447558)) (node (lf 16577847527) (lf 138003206144036) (lf 16577847527) (lf 16577847527))) (node (node (lf 43433863536647) (lf 810737553593761820) (lf 135250937036836) (lf 43433863536647)) (node (lf 1369155862660497452) (lf 7822194192156302082076) (lf 1369155862660497452) (lf 1369155862660497452)) (node (lf 14430150867) (lf 116560447045686) (lf 14430150867) (lf 14430150867)) (node (lf 7986913395) (lf 1130533261996294212) (lf 7986913395) (lf 7986913395))) (node (node (lf 7822230220957885309060) (lf 98961147322420) (lf 17181884534) (lf 7822230220957885309060)) (node (lf 9076626847213796245654) (lf 8264952079822667284510) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 123159866687700) (lf 16844718088) (lf 123159866687700) (lf 123159866687700)) (node (lf 3482023) (lf 738668406630367240) (lf 3482023) (lf 3482023))) (node (node (lf 103914386137229) (lf 10604380190) (lf 1108019656671526960) (lf 103914386137229)) (node (lf 12953559221) (lf 116559507521608) (lf 12953559221) (lf 12953559221)) (node (lf 123709890961617) (lf 738675560972320788) (lf 123709890961617) (lf 123709890961617)) (node (lf 3424567) (lf 1098987168514752520) (lf 3424567) (lf 3424567)))) (node (node (node (lf 4765048839) (lf 3482023) (lf 140747420860436) (lf 4765048839)) (node (lf 1417261) (lf 7822203197156533583896) (lf 9076870055333542608976) (lf 1417261)) (node (lf 5167996939) (lf 963865983540903982) (lf 5167996939) (lf 5167996939)) (node (lf 7449976939) (lf 118758397141030) (lf 7449976939) (lf 7449976939))) (node (node (lf 783713206245908618) (lf 954849988058832926) (lf 16509747248) (lf 783713206245908618)) (node (lf 31339638464533) (lf 100066027552796) (lf 31339638464533) (lf 31339638464533)) (node (lf 119311307530437) (lf 116561118134336) (lf 119311307530437) (lf 119311307530437)) (node (lf 7852433461) (lf 1130533262130511942) (lf 7852433461) (lf 7852433461))) (node (node (lf 118207768879251) (lf 13086851144) (lf 7674728331454972461094) (lf 118207768879251)) (node (lf 101717107974297) (lf 963857187447832606) (lf 101717107974297) (lf 101717107974297)) (node (lf 1810635) (lf 138005219033096) (lf 1810635) (lf 1810635)) (node (lf 3195157) (lf 393224) (lf 3195157) (lf 3195157))) (node (node (lf 8191210140077751713934) (lf 954857688666898476) (lf 1153049060304551992) (lf 8191210140077751713934)) (node (lf 12819292335) (lf 6641611587432091074604) (lf 12819292335) (lf 12819292335)) (node (lf 1876163) (lf 738675561106538518) (lf 1876163) (lf 1876163)) (node (lf 3293509) (lf 1099005860212703240) (lf 3293509) (lf 3293509)))) (node (node (node (lf 2885787659) (lf 3383707) (lf 101165136543766) (lf 2885787659)) (node (lf 130303739076749) (lf 963853888912982040) (lf 8781713156148537688168) (lf 130303739076749)) (node (lf 100344827939107644646129676) (lf 7822284277342989189172) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 15906717924) (lf 14496784432) (lf 15906717924) (lf 15906717924))) (node (node (lf 1220629) (lf 810742501865848876) (lf 114362497499206) (lf 1220629)) (node (lf 103915996881045) (lf 10469621788) (lf 103915996881045) (lf 103915996881045)) (node (lf 9003002018649834406036) (lf 116555749425228) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1112522164304265398) (lf 1098992668690514000) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 7896026205551489900690) (lf 14362001475) (lf 1153056755678101542) (lf 7896026205551489900690)) (node (lf 516147) (lf 123155906297886) (lf 516147) (lf 516147)) (node (lf 794717) (lf 1044920335097200652) (lf 794717) (lf 794717)) (node (lf 3195173) (lf 1071946878649925640) (lf 3195173) (lf 3195173))) (node (node (lf 99517413531813) (lf 98965710815284) (lf 9076734940747651481668) (lf 99517413531813)) (node (lf 140750441922744) (lf 819749695282135084) (lf 140750441922744) (lf 140750441922744)) (node (lf 7852630117) (lf 16845684774) (lf 7852630117) (lf 7852630117)) (node (lf 3539277) (lf 127552744914956) (lf 3539277) (lf 3539277)))))) (node (node (node (node (node (lf 155655) (lf 3244369) (lf 118756651433996) (lf 155655)) (node (lf 99517413499013) (lf 100065222426678) (lf 1098997069488488516) (lf 99517413499013)) (node (lf 680003) (lf 864785691555921964) (lf 680003) (lf 680003)) (node (lf 6778560549) (lf 16845930564) (lf 6778560549) (lf 6778560549))) (node (node (lf 11476787339) (lf 100066498052150) (lf 127553416003606) (lf 11476787339)) (node (lf 8707709974640019669132) (lf 963853890657894424) (lf 1153052362329145452) (lf 8707709974640019669132)) (node (lf 43435743043599) (lf 954862082686812212) (lf 43435743043599) (lf 43435743043599)) (node (lf 15906668716) (lf 138004682096688) (lf 15906668716) (lf 15906668716))) (node (node (lf 29139004497941) (lf 94568939356204) (lf 134153707094086) (lf 29139004497941)) (node (lf 9002839869819446395028) (lf 117658213859356) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 65426781003847) (lf 15033172044) (lf 65426781003847) (lf 65426781003847)) (node (lf 1693418338862825528) (lf 138004280311912) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 13745439023113) (lf 702645114417414168) (lf 1062957271447273520) (lf 13745439023113)) (node (lf 1564861) (lf 94569274900524) (lf 1564861) (lf 1564861)) (node (lf 761933) (lf 1130534357749841932) (lf 761933) (lf 761933)) (node (lf 3162407) (lf 1062940778772611080) (lf 3162407) (lf 3162407)))) (node (node (node (lf 872488965) (lf 3473755) (lf 17181032462) (lf 872488965)) (node (lf 127005338443943) (lf 116557896908878) (lf 1071975471858434118) (lf 127005338443943)) (node (lf 116561454579844) (lf 954857686519414828) (lf 116561454579844) (lf 116561454579844)) (node (lf 7047274535) (lf 2097179) (lf 7047274535) (lf 7047274535))) (node (node (lf 95118293082253) (lf 810737553325326360) (lf 1153052356557783062) (lf 95118293082253)) (node (lf 131403384971407) (lf 819747501627588636) (lf 131403384971407) (lf 131403384971407)) (node (lf 62128917192781) (lf 864791191529979958) (lf 62128917192781) (lf 62128917192781)) (node (lf 62129856913457) (lf 1130538758749208632) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 117108257235077) (lf 95662612267043) (lf 129757942218856) (lf 117108257235077)) (node (lf 101717107957911) (lf 774706004842872862) (lf 101717107957911) (lf 101717107957911)) (node (lf 135804116066455) (lf 85221546491912) (lf 135804116066455) (lf 135804116066455)) (node (lf 17248813248) (lf 1130534364192292972) (lf 17248813248) (lf 17248813248))) (node (node (lf 237595) (lf 954848892573876252) (lf 130856380121136) (lf 237595)) (node (lf 1548349) (lf 12080971828) (lf 1548349) (lf 1548349)) (node (lf 14967038111) (lf 1130517865209397262) (lf 14967038111) (lf 14967038111)) (node (lf 3178801) (lf 936856480001851400) (lf 3178801) (lf 3178801)))) (node (node (node (lf 882795696851353733) (lf 3211625) (lf 8707538824106122330132) (lf 882795696851353733)) (node (lf 127554691580068) (lf 711652311524687896) (lf 1062968273274765392) (lf 127554691580068)) (node (lf 40136939708425) (lf 100067235512366) (lf 40136939708425) (lf 40136939708425)) (node (lf 15503777959) (lf 1071946881670430756) (lf 15503777959) (lf 15503777959))) (node (node (lf 9961593105864873598982) (lf 954848888547205148) (lf 14496874534) (lf 9961593105864873598982)) (node (lf 3557187603) (lf 783712102304301084) (lf 3557187603) (lf 3557187603)) (node (lf 16309182611) (lf 105558217130048) (lf 16309182611) (lf 16309182611)) (node (lf 16577880275) (lf 1107993270875504708) (lf 16577880275) (lf 16577880275))) (node (node (lf 30238650327059) (lf 954863182198366262) (lf 8781541981979301953572) (lf 30238650327059)) (node (lf 31339772813337) (lf 100066161770526) (lf 31339772813337) (lf 31339772813337)) (node (lf 123159866671256) (lf 114359611817992) (lf 123159866671256) (lf 123159866671256)) (node (lf 3227913) (lf 747678904554258440) (lf 3227913) (lf 3227913))) (node (node (lf 8117414155484147122316) (lf 11275468878) (lf 972885284000137272) (lf 8117414155484147122316)) (node (lf 12684992669) (lf 11275206732) (lf 12684992669) (lf 12684992669)) (node (lf 1013431976714764496) (lf 1130511268542185492) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3350935) (lf 1071971067906097160) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13355901063) (lf 3506553) (lf 8707800032884510294036) (lf 13355901063)) (node (lf 26941055082509) (lf 810731500642664472) (lf 1062977069904658536) (lf 26941055082509)) (node (lf 59928551710789) (lf 116559910174766) (lf 59928551710789) (lf 59928551710789)) (node (lf 9224444023324234301610) (lf 1130533259983028262) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 114358941237388) (lf 95668787241006) (lf 134152767569976) (lf 114358941237388)) (node (lf 93091568025198314593337380) (lf 864776897878818844) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 134704470319253) (lf 7516815432) (lf 134704470319253) (lf 134704470319253)) (node (lf 134705476960436) (lf 1107994370387132486) (lf 134705476960436) (lf 134705476960436))) (node (node (lf 118207768879239) (lf 116559171977292) (lf 7674737338654227218470) (lf 118207768879239)) (node (lf 106115288703129) (lf 1008893184392658974) (lf 106115288703129) (lf 106115288703129)) (node (lf 2056415) (lf 10403020812) (lf 2056415) (lf 2056415)) (node (lf 3375389) (lf 1769480) (lf 3375389) (lf 3375389))) (node (node (lf 1351843) (lf 819750799357165614) (lf 7674737355146901635140) (lf 1351843)) (node (lf 11806208975238779568176) (lf 95669054717996) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1892515) (lf 1130511268676403222) (lf 1892515) (lf 1892515)) (node (lf 3293511) (lf 140753326931976) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 1204357) (lf 3391829) (lf 1108004264985149452) (lf 1204357)) (node (lf 8412526037914533249156) (lf 105562780532800) (lf 1153049061109858372) (lf 8412526037914533249156)) (node (lf 1728707) (lf 94563100852268) (lf 1728707) (lf 1728707)) (node (lf 15638241445) (lf 16846028880) (lf 15638241445) (lf 15638241445))) (node (node (lf 1155085) (lf 9664315459) (lf 135249997512726) (lf 1155085)) (node (lf 26941189349391) (lf 10201464856) (lf 26941189349391) (lf 26941189349391)) (node (lf 100949364644900102929465414) (lf 963869282075787316) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 61029808201775) (lf 138005219033136) (lf 61029808201775) (lf 61029808201775))) (node (node (lf 46731190509573) (lf 954857684640227372) (lf 127557308317776) (lf 46731190509573)) (node (lf 31339772796951) (lf 774711505488019486) (lf 31339772796951) (lf 31339772796951)) (node (lf 12617996332616565440534) (lf 14362001486) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 2056435) (lf 135254427000950) (lf 2056435) (lf 2056435))) (node (node (lf 1261038683667218452) (lf 783709907710230552) (lf 118760543928368) (lf 1261038683667218452)) (node (lf 2056381) (lf 11544100908) (lf 2056381) (lf 2056381)) (node (lf 15101304989) (lf 1130538755796418572) (lf 15101304989) (lf 15101304989)) (node (lf 3326247) (lf 108856349163528) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1409392645) (lf 3375457) (lf 936826793187737614) (lf 1409392645)) (node (lf 127005875364007) (lf 14228258900) (lf 8707908146763358076998) (lf 127005875364007)) (node (lf 47834058006599) (lf 1008900882047959084) (lf 47834058006599) (lf 47834058006599)) (node (lf 7986798663) (lf 1130494776941264932) (lf 7986798663) (lf 7986798663))) (node (node (lf 774704907479523466) (lf 89620399128600) (lf 11006246948) (lf 774704907479523466)) (node (lf 1071952929991475342) (lf 92369446633500) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 15034097808) (lf 963870381587398710) (lf 15034097808) (lf 15034097808)) (node (lf 62129722499121) (lf 936856485035114564) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 117110136348821) (lf 1008901980485607470) (lf 134156257230956) (lf 117110136348821)) (node (lf 135802102669479) (lf 8264925058224903012382) (lf 135802102669479) (lf 135802102669479)) (node (lf 9076770979996205891734) (lf 85222083428360) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3219847) (lf 1108016360619688046) (lf 3219847) (lf 3219847))) (node (node (lf 1302683) (lf 783713206245113886) (lf 1071984262045827120) (lf 1302683)) (node (lf 532541) (lf 12215189558) (lf 532541) (lf 532541)) (node (lf 193520556818524) (lf 1071941932995690510) (lf 193520556818524) (lf 193520556818524)) (node (lf 3309875) (lf 1098986069003108360) (lf 3309875) (lf 3309875)))) (node (node (node (lf 2617319431) (lf 3195245) (lf 14496727060) (lf 2617319431)) (node (lf 90068884478223274941366282) (lf 92369178198040) (lf 8781695128555888640080) (lf 90068884478223274941366282)) (node (lf 57729796874309) (lf 864786793483468846) (lf 57729796874309) (lf 57729796874309)) (node (lf 13282160193960349040712) (lf 1130538757407031332) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 96216999387271) (lf 810737553727979550) (lf 17181229094) (lf 96216999387271)) (node (lf 12148170899) (lf 810733699665920028) (lf 12148170899) (lf 12148170899)) (node (lf 64327135158293) (lf 963875879145537600) (lf 64327135158293) (lf 64327135158293)) (node (lf 2007157) (lf 936857584546742342) (lf 2007157) (lf 2007157))) (node (node (lf 47830836371463) (lf 105558351282211) (lf 8707908128071660404772) (lf 47830836371463)) (node (lf 3825655833) (lf 7896071241543333707806) (lf 3825655833) (lf 3825655833)) (node (lf 761883) (lf 138004279394312) (lf 761883) (lf 761883)) (node (lf 3391755) (lf 1071938082556772360) (lf 3391755) (lf 3391755))) (node (node (lf 10551960982613777399822) (lf 783720902826508332) (lf 1153030368606601272) (lf 10551960982613777399822)) (node (lf 4362592287) (lf 1008922876038611028) (lf 4362592287) (lf 4362592287)) (node (lf 1153045214430691536) (lf 138003206012948) (lf 1153045214430691536) (lf 1153045214430691536)) (node (lf 3473729) (lf 127557845188616) (lf 3473729) (lf 3473729)))) (node (node (node (lf 40133852209157) (lf 3375485) (lf 8781713109969049321492) (lf 40133852209157)) (node (lf 90671650296583557193433100) (lf 7822239225953552613400) (lf 140753059381352) (lf 90671650296583557193433100)) (node (lf 44535388872717) (lf 123156980039726) (lf 44535388872717) (lf 44535388872717)) (node (lf 7315742765) (lf 101165472088112) (lf 7315742765) (lf 7315742765))) (node (node (lf 10134659219) (lf 11275624524) (lf 114362363281476) (lf 10134659219)) (node (lf 99517816152213) (lf 85769423749148) (lf 99517816152213) (lf 99517816152213)) (node (lf 119311307415701) (lf 14227767368) (lf 119311307415701) (lf 119311307415701)) (node (lf 7986667575) (lf 138003206504528) (lf 7986667575) (lf 7986667575))) (node (node (lf 118209782145171) (lf 622659) (lf 1153030367398641702) (lf 118209782145171)) (node (lf 864792845495992472) (lf 86868935426078) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 1728667) (lf 85221546786828) (lf 1728667) (lf 1728667)) (node (lf 3522845) (lf 16375513096) (lf 3522845) (lf 3522845))) (node (node (lf 1351717) (lf 95667175931950) (lf 9002902928456405270596) (lf 1351717)) (node (lf 1441187618913452080) (lf 7822230229749414133804) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 1990819) (lf 1130531059885998102) (lf 1990819) (lf 1990819)) (node (lf 3424585) (lf 140753863868424) (lf 3424585) (lf 3424585))))) (node (node (node (node (lf 1204359) (lf 3539285) (lf 8781325797102559870990) (lf 1204359)) (node (lf 56628540203047) (lf 105562780860480) (lf 972891882009526342) (lf 56628540203047)) (node (lf 55531042086981) (lf 954857684640301100) (lf 55531042086981) (lf 55531042086981)) (node (lf 16443547845) (lf 15570526312) (lf 16443547845) (lf 16443547845))) (node (node (lf 42334217805837) (lf 10939924592) (lf 140747555078166) (lf 42334217805837)) (node (lf 25841409253391) (lf 711654508132024348) (lf 25841409253391) (lf 25841409253391)) (node (lf 44535523156041) (lf 116560312827956) (lf 44535523156041) (lf 44535523156041)) (node (lf 131407344877742) (lf 882806692436803640) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 99516071190675) (lf 107213927350316) (lf 135253889826896) (lf 99516071190675)) (node (lf 34638307581975) (lf 954855490583167006) (lf 34638307581975) (lf 34638307581975)) (node (lf 122610110881991) (lf 963886876006727764) (lf 122610110881991) (lf 122610110881991)) (node (lf 208914994659388) (lf 1130533264412213352) (lf 208914994659388) (lf 208914994659388))) (node (node (lf 119309428007061) (lf 10201727000) (lf 118761215098928) (lf 119309428007061)) (node (lf 2056383) (lf 1008901985317683246) (lf 2056383) (lf 2056383)) (node (lf 6510338135) (lf 738675560569667598) (lf 6510338135) (lf 6510338135)) (node (lf 3391789) (lf 129749620228104) (lf 3391789) (lf 3391789)))) (node (node (node (lf 4630683653) (lf 3490145) (lf 8781587005880947834894) (lf 4630683653)) (node (lf 8486322021408760414342) (lf 5829873772398985314328) (lf 8781713137456840015942) (lf 8486322021408760414342)) (node (lf 127008023044231) (lf 810743595539005486) (lf 127008023044231) (lf 127008023044231)) (node (lf 16577798375) (lf 891802896575283236) (lf 16577798375) (lf 16577798375))) (node (node (lf 25840603750411) (lf 774708756574732316) (lf 14496858148) (lf 25840603750411)) (node (lf 62125695688749) (lf 7084324429206577840156) (lf 62125695688749) (lf 62125695688749)) (node (lf 1728595) (lf 12214452278) (lf 1728595) (lf 1728595)) (node (lf 13577312605488242360368) (lf 1044942876092203076) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 7822230220957885309074) (lf 11678277678) (lf 17181818990) (lf 7822230220957885309074)) (node (lf 7010591510958326464662) (lf 810734799445983262) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 119311441764505) (lf 137999715434504) (lf 119311441764505) (lf 119311441764505)) (node (lf 3350935) (lf 140754334679156) (lf 3350935) (lf 3350935))) (node (node (lf 10478164998020038606868) (lf 86871082893342) (lf 140753326932016) (lf 10478164998020038606868)) (node (lf 4094009373) (lf 105564391473216) (lf 4094009373) (lf 4094009373)) (node (lf 123710025179345) (lf 1130485979774369812) (lf 123710025179345) (lf 123710025179345)) (node (lf 3522869) (lf 118760543928328) (lf 3522869) (lf 3522869)))) (node (node (node (lf 4764852231) (lf 3285391) (lf 17181081620) (lf 4764852231)) (node (lf 11745452171) (lf 94568200896536) (lf 8781713142954398154832) (lf 11745452171)) (node (lf 12101532530700077023300) (lf 963865983540887598) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 128108541542568) (lf 891803996086911014) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 6420178585566483398790) (lf 86866519416862) (lf 15838576688) (lf 6420178585566483398790)) (node (lf 1482805) (lf 7822239228152575868956) (lf 1482805) (lf 1482805)) (node (lf 12544308438262509879316) (lf 105560633098304) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 958517) (lf 1044943975603830854) (lf 958517) (lf 958517))) (node (node (lf 84023517546408279848181766) (lf 12885450816) (lf 1153056755543883812) (lf 84023517546408279848181766)) (node (lf 4362543129) (lf 86866519457822) (lf 4362543129) (lf 4362543129)) (node (lf 12765570287955020955674) (lf 138004682096648) (lf 12765570287955020955674) (lf 12765570287955020955674)) (node (lf 3244301) (lf 140747554865160) (lf 3244301) (lf 3244301))) (node (node (lf 999886538786652302) (lf 94567664255020) (lf 1098997068683182136) (lf 999886538786652302)) (node (lf 12953575607) (lf 123156577517664) (lf 12953575607) (lf 12953575607)) (node (lf 1892581) (lf 1130538756333289492) (lf 1892581) (lf 1892581)) (node (lf 3178821) (lf 135254426697736) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1188989885655097350) (lf 3473789) (lf 90170020102166) (lf 1188989885655097350)) (node (lf 130303739125901) (lf 105563317338136) (lf 1108019663248212084) (lf 130303739125901)) (node (lf 100344237589254090412032012) (lf 8264961099116549947444) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 7315693645) (lf 138001997414448) (lf 7315693645) (lf 7315693645))) (node (node (lf 14161207443) (lf 783720904101576748) (lf 130855037943876) (lf 14161207443)) (node (lf 101716973625493) (lf 85769423781916) (lf 101716973625493) (lf 101716973625493)) (node (lf 134704470204565) (lf 123151745400908) (lf 134704470204565) (lf 134704470204565)) (node (lf 135805928128694) (lf 1130533262801600592) (lf 135805928128694) (lf 135805928128694))) (node (node (lf 118209782145159) (lf 14228414548) (lf 1062968270456193062) (lf 118209782145159)) (node (lf 499763) (lf 8265105202209998159902) (lf 499763) (lf 499763)) (node (lf 1810525) (lf 936833944040112140) (lf 1810525) (lf 1810525)) (node (lf 3473695) (lf 891802890870751240) (lf 3473695) (lf 3473695))) (node (node (lf 10773348923200854310916) (lf 11678122030) (lf 8707800059272789360708) (lf 10773348923200854310916)) (node (lf 1153027620231151800) (lf 98967589650476) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7852597349) (lf 11007123492) (lf 7852597349) (lf 7852597349)) (node (lf 3440973) (lf 9395634188) (lf 3440973) (lf 3440973))))) (node (node (node (node (lf 1335435) (lf 3490135) (lf 14496677902) (lf 1335435)) (node (lf 10847144912192639614982) (lf 1179720) (lf 9076734941847163109446) (lf 10847144912192639614982)) (node (lf 97926681115941660810297348) (lf 11543347244) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1892455) (lf 16846274670) (lf 1892455) (lf 1892455))) (node (node (lf 95117487743115) (lf 734172511369134104) (lf 9002947939163911618582) (lf 95117487743115)) (node (lf 91277957880799342247591950) (lf 711654510547943452) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 62127843434569) (lf 12080513076) (lf 62127843434569) (lf 62127843434569)) (node (lf 62129856946281) (lf 1130531062167699512) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 86321931657349) (lf 864786790262095907) (lf 15973679214) (lf 86321931657349)) (node (lf 93696104730989123407855638) (lf 7084324430306089467934) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 135804250415255) (lf 14227996756) (lf 135804250415255) (lf 135804250415255)) (node (lf 2105536) (lf 1130537662458789992) (lf 2105536) (lf 2105536))) (node (node (lf 972878684850667668) (lf 810733704497758236) (lf 1098992666072973360) (lf 972878684850667668)) (node (lf 1400987) (lf 98967321411636) (lf 1400987) (lf 1400987)) (node (lf 6376054815) (lf 828747553117241358) (lf 6376054815) (lf 6376054815)) (node (lf 3359023) (lf 891813885987192840) (lf 3359023) (lf 3359023)))) (node (node (node (lf 13221601413) (lf 3260771) (lf 9003074035555431710734) (lf 13221601413)) (node (lf 128105521160359) (lf 702645109585575960) (lf 1153052359779008582) (lf 128105521160359)) (node (lf 1035945575395639430) (lf 7084369475098456277038) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16040911047) (lf 1044925283906158628) (lf 16040911047) (lf 16040911047))) (node (node (lf 43433863667727) (lf 85766739353628) (lf 17181212708) (lf 43433863667727)) (node (lf 1369155863667154990) (lf 774704905331245084) (lf 1369155863667154990) (lf 1369155863667154990)) (node (lf 16309199059) (lf 8265105215404137693238) (lf 16309199059) (lf 16309199059)) (node (lf 7852679251) (lf 1071964473856475204) (lf 7852679251) (lf 7852679251))) (node (node (lf 1237015) (lf 954862087988478004) (lf 118758262046756) (lf 1237015)) (node (lf 9076653869361651826838) (lf 98966650126366) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1008925627905638552) (lf 107762541953032) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 3514795) (lf 747675606019325960) (lf 3514795) (lf 3514795))) (node (node (lf 846763051944411276) (lf 95668787085358) (lf 140753863868464) (lf 846763051944411276)) (node (lf 12953559213) (lf 123156577386568) (lf 12953559213) (lf 12953559213)) (node (lf 141302345474265) (lf 1130493676355878932) (lf 141302345474265) (lf 141302345474265)) (node (lf 3522871) (lf 1107994367903711240) (lf 3522871) (lf 3522871)))) (node (node (node (lf 10134610055) (lf 3539313) (lf 1153022669609173012) (lf 10134610055)) (node (lf 26941055131685) (lf 783709905562746904) (lf 1153052360450097232) (lf 26941055131685)) (node (lf 7181295691) (lf 95665028448302) (lf 7181295691) (lf 7181295691)) (node (lf 16040960235) (lf 138003206160422) (lf 16040960235) (lf 16040960235))) (node (node (lf 783713206245908614) (lf 1008893184392585246) (lf 2097200) (lf 783713206245908614)) (node (lf 64325255864357) (lf 864776895462899740) (lf 64325255864357) (lf 64325255864357)) (node (lf 134704738771155) (lf 963875880890449984) (lf 134704738771155) (lf 134704738771155)) (node (lf 134706416615636) (lf 1071965573368102982) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 87421443301511) (lf 5235081283) (lf 972885282792177702) (lf 87421443301511)) (node (lf 106115288719529) (lf 86868935376926) (lf 106115288719529) (lf 106115288719529)) (node (lf 2056413) (lf 17181925384) (lf 2056413) (lf 2056413)) (node (lf 3277077) (lf 12348489736) (lf 3277077) (lf 3277077))) (node (node (lf 303139) (lf 1008900884195442732) (lf 9003074058645175894072) (lf 303139)) (node (lf 12819292319) (lf 7084333445201925619756) (lf 12819292319) (lf 12819292319)) (node (lf 1876131) (lf 1130493676490096662) (lf 1876131) (lf 1876131)) (node (lf 3342661) (lf 1108013059601661960) (lf 3342661) (lf 3342661)))) (node (node (node (lf 80396297311661228071944203) (lf 85771571191836) (lf 107762206408726) (lf 80396297311661228071944203)) (node (lf 846771849111306380) (lf 10201169944) (lf 1153051262549065832) (lf 846771849111306380)) (node (lf 100344827939109294114897932) (lf 105565196386356) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 130307833233580) (lf 16846094384) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 15944596496403) (lf 810742495423397932) (lf 14497136710) (lf 15944596496403)) (node (lf 134702322458773) (lf 954848890426392604) (lf 134702322458773) (lf 134702322458773)) (node (lf 9002984002601856041108) (lf 14227767372) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 7986913385) (lf 1130537660848177232) (lf 7986913385) (lf 7986913385))) (node (node (lf 7896026202252887867526) (lf 123152819290147) (lf 891820483057057840) (lf 7896026202252887867526)) (node (lf 516139) (lf 10604118046) (lf 516139) (lf 516139)) (node (lf 6510321693) (lf 1130531059214909452) (lf 6510321693) (lf 6510321693)) (node (lf 3227941) (lf 1098968476816801800) (lf 3227941) (lf 3227941))) (node (node (lf 95119098552453) (lf 954862086713409588) (lf 1153035866970128452) (lf 95119098552453)) (node (lf 140750441906360) (lf 7822239236948668891180) (lf 140750441906360) (lf 140750441906360)) (node (lf 7315693637) (lf 1269808) (lf 7315693637) (lf 7315693637)) (node (lf 3359055) (lf 129751768203276) (lf 3359055) (lf 3359055)))))))
set_option maxRecDepth 524288 in
private def p33361 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x102c21c430b80c610f2183c30b07120c1a9fcc58d0b46171a98bc069262d4fde0b185a70a594fd6091859109f94fce28d8438a7e318343284181a1c60634827417d8302005c0be53efa27642fc17190568dcf0f3c2cd936c8dc703bc09946878dce176c37146838d0e176434153ed84e24fae43b879990ba1e629f4c71f0b994f9e43d92c10f3b1f543ce53e5849a0a829f1c61b042121c627285748f430a8443888730f414f8632f8694a7bf1b04370432b86560ca41d2423987be0f8411c53dd87ba0cda9edc0ef02f54f662eb85d90d29212e3e3884a83ef077c018826d03ed4f5e09783048df7020405646f78dee178c37d5199a336467434f9198a59b06bc9668574a79f04749e753d583d24f4e32282388b9f0f6499245cd8b9e15642e647bd90ca1ef29e8c6ef14e54f3e2c883eea79b175c34a53cb8dea1bcc19a852aa7930cc429541c5835a07129e3c3d90d294f1604080aaa78706cc0d680aa81b3020406c53c183d6094c011539f80a24e7a9dfd29306d604ca9dec6350d250c4e189821ea7770f641fa53b98c6610c62018430a3b349dc38291d8a76f18fc34953b58806017421953b3809e01747de53b1859a0e929d7c19502f5474e38091d2a75b0e341cf827ea75707a432085f0a753087c9d3c6990e854e36225938ca74b190434953a38516037a4ffc6d70daa27fa9d0c0730efb1df443687448f5721843d5539b8c9e087434c88448f4f21ac3d3538da71a4e6c039539f880610c49cec0730fc24e6e4358742a733005c00e80d8a72f1bfc747539588aa11246a2539384a20aaa9c8c4d3271f21d4408c86510211b1e2f8870f0d8e15d29c6c40303c21e1c3f0821f0dde10ca0fdc1df261a07ea9c5c3cd07cd1ce64388739271320c42d75387875a0fa2431c8750e121cee39d8862a70b15f4389441d880210729c1c86b0fc1270e0ef81f69317262c1ab89c2a7030aac34b537f844a1a5a9bec3b50e294dee31a8650a6ef1c3c9bb5379880217e4227841ca6ef1b0c2ba537585ba17ec01a81f8816703bc09a40af815e003405952a987be4aa29b6d36d0b5d4dce0d483d3028207329b8c1a907aa02fc0e7535f879a4d7a9b7c3b90cf21c629b6c3eb08ff20dc41c87d083b306bc0ec447988f2153423f529f8af216aa1ffc5870ce24a7a09ec51126221dd209bc137001e04f21fec3ff070e0ff2397c043084d1cb6004872f0e594dae33284648883019c220476590ca1d92220c40b0a4e190c22053698c1a109232ac23d0ca94d9e2fd81f6a6cb102c9a7443f8a3610fa279c4e309e615d29b1c33526a94d8616983a4a6bf0ebc1f5443b881610ea9aec40903ce0114011535b8c2610923aec86d0eb9214e43588529b6336c46d78574a6b3186c02284288fbb20b43ee535790da1df29aac6c10df14d4e16b836e8877147421d53518c724d129a7c51d087d4d3607883a4a69703bc9a4c04105fe04e23c2c51b0df11cde39b8784811b06cc0465347881610ea9a2c40b08794d0e31f93418c8e0ab299ac40b26694cfe0ff8022a65700740c14771a6561dc299ec49126771cf43bb53398cbe1a4a99bc4910ffe21ba99ac64708794cce0f48238a66303d40bc532f81de05e23b6c58f0ed94cb61e381c2a65721f44175329825a047401153278232049c011532584a20ac20e1c59103854c8e2058440a6434c542d8531f8816191c220531d83d2191c11c531b87820fea98cc7db0eaf21843ab530f835a4c3a3ffc87d0ffd1d7e42b875e8f6f1b0436f47418e821eda3ecc86d0fb14c5e3238236903321f440c48038ed220c239ec73d10051e5e4398796a62b4a744185313903221f4437481f9072207a988c73b10394c3e1e081c4a61b1f744168782a6170efc97053098fb221b44235307835e06cc06c53058dae0ed438b53038cbe19fa980c25105594bfe31b8650a5fb182c37085e30ca14bee2eb86f48cb7446c38290e28cb319642eb865aa5f3178c2f48692a5ef175c2ec8692a5eb0b0c17352f38e7e21e2978c08f0cd24b82977c63d0de9216e39e885aa57f0edc95f52eda53a4b5a975c3bf07e94b5e1d992d6a5d30efc973c36b07e94b961b39290a5c707ac0f683a4a5c3094414252df82d2066a96ec38b05594b6e37f911aa5b3066c17681a0a5af162c36b8716a5ab0f2c95852d3a56a0fa2968c7cb0ed321cc3b44791a56a0f9a395c72b0f22093a967c1fd078609fa966c0f703b14b2e3e587b190e61ec2964c4b909ad4b1e25c8510a58b216435c52c381fa1b3c27e52c18ce609c295fc58b0ce61c6295ec2cd257709441e183a4a573069c2c581b6a56f0d4c36b83e70e2a4ad694e87caa5670f1409083eea5630b1418f52af86c60682956c58b0e2d4aae09481a2a55306bc0b081d8a54f182c32852a58c2e10aa34dc77b0d3321ac3c340df8d32178434d40dd81ba005406f47d38e821f4a41ec72b107a17523d1c85d0f451e7e43e879ea54703bc01141db835e076a950c4bd09f94a7e35a871910b3216494ec87310e14a6e3e4929990fa1dc23bcc8390ef14a5e0478284a52b0e2419c529386ca4a461de83f4a51f0f0c140528d86fe09c23b6c3c703891cfe39f876c838706b409181c287df06b40e143ed87de0dd41f6528b834e15fc1d681b68d6f06a42cd83cf039916d615c868d0d6d16ce2da85490b65199e333839f0ae9) (ReplayFast.packedGroup 6 0x1da4945549787160712193c32702fd50162c684fa9057197c4154cab806650125aec603083d2d065a08b5d028232aa5a0c14502862d02a4ac21f0a3210caa49c14508655226a44864ea92317e442b4731870e0d02061c7310185523e31a8656a91b0f041f7548b87b60752a44c5f308511d6e16780fa8e631d6c3984807900e1f6a952c5a503ad13de27b92a4a90f183421454859c6e38e42ba548387320d02a40c46f083951ce9849446881b02142065467a88e17e401b88470fb2107aa2bc05528cd5136313821ca88f17e4327543d8c7e4c8aa0bc51927c55016237937890db21b49b553cb8c2610a28a7c6b10d5e453a9cdc09d00454e3697b937aa6cf4be4a3952d58b4a076a960d2f70ca1474e31a933890fb163c1e281c490e7163c0e0486d8fd21e3c10e486b8c8208d2432c75f00112186318938c90bb19149e548578c4e4e6a421c5f528ad210631594168ccf1c44333483f87724b0232dc65b224120e60259466906f1a8ca23482d809e5062415c409280920a602e943c8e97100c3a5482780ba5132412c6ff23a5208e0ef9366836f069c0db41cb8352072a0e7c1a9039d07d60ef81f483f3077c0fc41b9834e06e20ddc1a70375106e200841a8843100421047d5868a4b520e8c1a903a107360d481cc84430784110421b83c2086a219c403086508760f0821c886b100c21a47bf8faa1efa3b7c7d50edd1ebe41c87ae902b20e441b4805907220523fdc83910091f1e41c87fa8e9b1f1c3a644bb905a12ea39ac82d0e691f9e41687e680ff217403f47f990ba1fe23f8c85d0fe11fbe43287ee8f6721943d9479390e61e4a399c8730e651d3e439874e8feb21cc3fa47c390fa1f0a3dcc87d0f711d4642b8750900f2184403475590da1d52394c86b0e51175642185d4904321042ea480b907e17522abc82b0aad202641285568f8b209c2ab47c39042155a3d7c8290aad1e4e41185568977202c25d4751901212ea1c2c7c507091cce3e1838485971ebc165424f8f26093a03fc75100fd002639980088e631cc400447298e52002239ac73500115036308940ca8ff18cc02e84830861512e0d6944aa89f18fc21c541d80ae513a9fcc53527f14f8e02e941c8617102c185423983d208e29dcc1e727c507de30081f6a6d701749dc440d881a4daa9b8c5a126e11cbe204872ea6d30f64975443b80ce10ea9adc40926b54d9620493688edb019c9b246cd835a1db207dc1b101f5132638786cc84b707ac12d423583d208d2232c40d08c906fe0d681be838306b40e041c7835a071a108c1e70421083e0f3820e8417079c105420d83ce0832118c1e90461109e204842685ab07b416a440f881e1322104c1e70411075e0d781d683bb06bc0ee41d5835e0752956c3bb255910a62048428884b1024212531d80d24c729acc40926b151f615480dea8f712f4294428982b2008a141c28307160a22a3cc63f268951de3099438a57b0f7495e478f8f8e1e3aa3ac55b0a5151ce31e86f2a737078414986a727355046a08864e846707a41978645046550be0f4942ea7e7190c9f9480f90e6203aa38c2d702250f9696883e4a8df19141979354a8db019c98f487180d24c7a27ac4f510e151ae0f0829b0439107e200841e843f078410f541783c2513c14d9416a7a701940f4833527a51ede30887b6a62f07a498b540f83c2503aa34c50d103b155c40e886510494c5e1969316a8cf189ca0c5465810a15d2a31c063264551862fc86210d4e193a189c6c10c2e0c4aa17c645285d517e32286f2a8bb19842ba534f8816191c9a7545b8cbe19f2425c74d1096193aa2cc84b0e99515e356864ea86f4e9c03845258a4a50daa21c067288513862708574887b18e420580690879213e436884e8eb321ac3ac485590c22152a23c26b0bfe11cca23541f8f0e0af23d3c1e10f4d1f0630684ef283d1d8e43e87c107091d263b188570e91515631c93f0a8a70f0c184541983c25062a28c6092605513e315848d08615136188941c8a071b0437a44ff89fe156c281442b881210aa3f2c0c30eb61f92a25c59103811e9e10e82bf0f0f1e9c3c3544987ae0cdc1c483f48ec321ac3b05439881250e2176c2f505da0e9203bc1e100ed511e32e867aa88b03b40aa54438c724d92a20c5e50bce008aa1fc327074950f620183190e96507428cc5190fcd50ee2058609287300fc21454378a4215d221fc40b0c6e10faa1ac63b0cad50ce0b481a0a86318e4328423783d208da189c4f705f61b9203cc01d016101de3188312800301dc0008078a85f0cbc11b542d880200b420f542b8c6a1a5aa14c08f01d5507e204941e8a6314c433e54278c761942a12c2590749508e0de813aa84307843188319043d507e021842aa83b0784319821e8e9f1d3c03f541b8812183421553a983c2062c18893a900ed5066148821ca82f1f9c28c821c816700ec05954158016006c30b84ed08551f863f0818b10d61d0c03a541389de04d228cc82d0f19145628c85150ae950469c18844a81f0a4c10e540d8cfe14c62f486de8a5f14bc2b18530a81701a499a54098a6e501e25e852ca80b1b0430b85f0a54b1024952540386324fea3a5c62f0a1610ca19fc82d0e950cf619e8391067d50063058656a6eb077c9ba53fb83c24fea3adc8610eb54ffe007800b02f14ff6005817aa7f7189c02c821e8873)) (q (ReplayFast.packedGroup 6 0x4bc1f744db89b616343418a4f0d861bdc6918c33198a19e4377913089b745dc26d85bd15b60ff2629cc650826314a56dc3652a79136e68484db22ee0ef43418adb07de04841fe854306ca0bec9384adb892a1b0c26d85870d0651a41dc867915b64a1465d8d170dde1bdc89854699806304c6108c2b184e2afc22c859d0dde10bc25c81a728d14a162c386d50e3621dc3fc847b08f211642098cea95b7263c04b845915de2b6c5828aff08261674377842f097211d428688190fe5136e68f9177092a0ef42d185c90a72342436a928519ea34546848d1f151e11642c0841308ea1fdc40884db01fa04241f78b0caa8f20442695545885e48f2aa1c3d907f5137e26f8574a2ef45dc684553b8b1e5232a9ac145063d45de68a8c33193e0ee433c858708b212548bb86d70e3621dc3fc9529aa5211ea8eac2c50ec545de1dc86790b0e12542c783c1038a023c23d87f910ee1b5c38d4a4f8b46293a871c3b10b02025c08881baa07b034496a500d8a762a062c685c894d30dac1fe4a4f8a6a1722520c0d105611e9e383873b10e91b0e1eb92910d86170c1fd83fd07820d841af8a4e8d870f5c94884952a760fd41df83c11a121b0c52090e306aa327a361c3d7201a1b0ca9d83f5077e342434183e3186619e48ea9267234a40f438187a7226245dc19a81a09483161c5348a8114aa290498284590cf254d2a9fc7c710f154eea9d83f306be0d842e092912a7e54c45274ba590ea1cec3864a4f978e293c2c38ba5155e55061da9305020e21e439f81b6aa7f0d7ca9ec683171a2f1c33c911ca4e32e345e886790daa49c2a9dc3d707f60ff41df835f0d06342493995398cf22e32a9bc4650ae954d604b953390ee1fe423d5531814e0712361c3d70d860efc1fa835f17b554be13f952d84aa19f2a95c4fd09f2546602193caa6ef0104a8c50119fe60a14141808704aa18641cf846526ee1b827f9c6110dc22b4e2f4867c8d8740340718d091fe617042e1899325221a0c808835f04964d6456986870c32084437080410d8613ea948c3d706b24a42808c68313262abc5c680970cf2402a7f9c99307ae0fec1fe83bd077e0d841af8683155e293c5d28b8d0dae041c04b8679201640447f984f10d0d40fe0208208a01b0f5ca9283fd07ea170c2e0865907160ef41df83c1207e038c68492fd0d062b4e8068c33012e2b4c33c86d724e14036805867917ea1b5c8065529812e2c32942c679186540fe97e8683092a4b54072808f29c234248da8b7f207e327a8dac223055540fe06f95291842317c33c86d7236a4a1414a903eaa5306a42d084590b0e4c1443788770f861fe425b847708f613e433c8c130826309aa93c6790b0e4dbc43b87f908f611d404b841315fd54961af8658aa47183c10549938b1e4c3a4c7cc2119f2025c57d49898b1e0712230c067268d0e1630394be862f264c4c780bf13110c56025807084cb0634a5e877d000101fe0ef84030e8a1d0c9ab86992706270c9f184310866099412f8317062a052c1c2872d08c201fa951c05f25455486319821caa3f1f0c40684d8aa3b4e84a5f551b80c252aa9a4c4f1269154660798132aa2f00ac9d094faaa2b189c027944d043e0b141e882a10f460e12a89c6270bf61ac4327551180c651e2a87c03d01d52d762688b5ca92b141418694948f8b1f6402781e1005a17e4396841f083a11842c0873d89261cf43e2486b80c221aaa86c03b284604ec971939aaa170f041fa4299828e1cb214bc5fb0056189c02587450e864d5c34c882303f220e4a26821f058a0ec414b82990f2b1d8c3ca8270aa1300f410641f585ba07d2a83c60505c601c43be81f8a9b70104a6d55058b4e076aa81c6c505a9508e01d9422aa0301941968236a9ff00fc21354fd8b86039425954fb8bf652faa75c61b29d553e61eb92e4a9ef1894226802b29eb17eca7454f3805a01d2a78c5fb0c421a9ca5894bea9df009ca76c04b00e54c5e11d9316a9d7011421554e9909601ca28bc5170a2615d23afc75f03f1539e2fc94dea9cb13bc39754e38c3650e2a08c6210d4a1204a0854e18c1a50e227bc04309ed537e20f841d0b0212e423d87f90f89537630294bea81f18b4a0754db8482183ca6cc2f7041d535e316882ca9a30b7ca6854d580ce4d42a69c6070839532e31680272995534630281f8a903181ca4054cf8c56009c240939ea99b18e4185475f8ebe044aa65c29b299301cca63d3a70439195e31c8656a98b191c11a54c38d62112432754c18e521d4c04d5411a82210c2984c41d2612193aa5fc03104ce270aa5ec03705ba07e2a5dc619041d500631d9400a973156429654b78bae4d12a5ac3c325c152ce0ae80faa9634d5c423864ea95f158c2e354ad80ba18cca0747a780aa0a4431387a6931b0ad44c647818c3608323afc75f0f011eee3dd831e90db18cc02e8293090221b2a44c625089210c49c18845291152ae1548641266521ae154886aa8e751cc65544c7898e1b2407d44e189d613829b1c64526c552a61b083f484ef09dc041c6630105529e1eb83f68fcb16bc3c9883080af015ca0e82950fc952961668300818f09642f840c58eb2031c00280c4a9470a544f7425b8bc219f2041c08304b552861ed83faa63317fc03d803304d6026c98c841ca93f158c27d549d8c6a526a9bcc46d26f1526e3048652a933) (ReplayFast.packedGroup 6 0x583414a82911cd158362b985690ac215bc6cd82931b6158060d981af01c13a0e1c6839f050a3a0c6b78e3104da06c40d9890908e658047384d3b9ade3a0c0d881b303ce4d740118e71081611cc73a895d088e34eab03c1b10366581ab05c1b3035e038414594c8ac134e9c0395607841a079c2ee8022abff06c40d9960500461794aff56058bce17b43495603879e0fa2484c1b10366241c48480229217242c238846d1ae5242e6bb84731d5d23360d7890b1212233405f8da108e63582b00c4090046177c21455ff8bd61a4aafec4091d76181c019840b1db6354422395fca96352c441155fd80a25472482c5dd08161024afe826b121211cc71a8eab041a08f469f8eb7089a2412afec1b1035a35cc6ba8d690bfe083411d823d1ae2349c6be802d08a6014435686250c9e211c42487d9067e107c03a84cb030a063409a8d6291f706c40d988fb11ee008aafdc2691ad157e60d981b126ba35cc31081e928ce008c2058d75088a193c6938849005a014419f8072a8cf06cc0d8935d1ae601046938d6308a6519c32784d11092362419f8619000206346b8823b05f2082aafbc097037157d61118363049157ce309861109f157c638886650ae957be0f581e9055557b62c88089010215d41c781c4abd715fc938417382da05cc01155e984ae0ac2af3c57b2b1157961ef85a702ea0762af1c59719c11b962f185d70dc957861ef816103a9577e2d3816303ad57762d3816303b1576e1ef817103a9576640185b0abaf1dc42d955d58ad6159429655d3839e57463b885aeab8314dcae055cf8b362d527cfc44308a23e7aae6c66108c9572e2c395332b1d09c61d582b504e1557e1c58387044a557aae4c61904210ace1128242855f0acc1c982aeab8f048ca25536f8af64dbaad1c3c52b4557162bd932126dd09c61268270ab8712e43e147af8f5e1c62ae0c12309f556fe3078210ab7b163c95955bb8b4614e42e3425f8dae19e4ac792b710de21d43b187b304bd40ce05f9032ab730f6415655b7811e06faadac57d260956ce36e82e8ab63131407d55af87b24b9aad6c5c90ab614b2ad5c2b7049a19d404b8270ab53110498f8338ab0f561c43a55a78b4233b2ad2c71d07f9568e09081beab4303f4a94559f87b24b92acec5870e311e561268794ab370894116837083a302fc0e847a5811e565a3bcc77905410c6e1bb831a8463019411847798ef21e92527c58d149d566623d85530b550b9e1c182e6ab2f03f40df559584460ab2ac9c63d0d29564612682b704e1563e33c85870e3556362c3936e84bf0e0c12f82e6ab1703f426a558988b211eaac3c81109ad561611693dcab071cd441054a987ae52a2ac0c87b197555ae36b956aaaff0d7c1fa557d83fa0b3c180557b814a027c011557983fa090aabbc2cd06091ebe3d78878aaeb1ee437787d4902f1e4438b47418e82205aab9c6dd2aa555c695a8718aadf54fc23a556d8b1e1b341f7803b01420454011556b858a554e1da955283a30f4c2cf81510dde074418f87bd8f7a1dd2ab4c5390b99559e30b8428aacb01841585559878e5562ab1c4c101f55586116955f819e0aaaaaec76f102d556e3e98868aab3163ca9855578b4202fc0e855558c2a083aaa9c2e90f6621d438b5551a58a1c4aaa7c3bb0b1619a438c554d82420c12aa5c1fd060555261df9542aa7b12f429555298d9e0c12a93c0a7037d51a62d185390b91124e22c8492a50b04a4182503d80c2008a18ec6d50dae320a146c28d063940462c1930495ef1694954498f87c240f2361c6430871143604786690509136e26d85c10b7a449226dc4db077e1b0c24a95310a1a2bdc94285c30b7651a464f8d09161a331468a8b7f076a0b1498283490dae11641ed887510ee4b543d987f901c64044174898f01fa044427f8d1ea8d306a457b8c9f1a122c346628d15076a0b1498284590b420d2436b886f10ea21dc3e187b30ff212dc174898f01fa044427d8d1ea50b143426d83bf2a621b0c24a954329420fec1e48c9f1a122c3467a8cc51a2a31c45bf8459017e4a1469185a3149e172468f86870a721b5c088813720a54a162d08151085e4cf40e85271820e06da8e3c6090cfa45de2f0865095ef161c2c58af69a174a74982450d8a1a0ff41b28bda8a1b342426d83bf2a62125436185c30b76143468a84590b0e2c3468f8cf508261b5495688770ff2263c878450d8a1a3452675c30907320a02286ccc508b2161c1df9531161a069c1dd8ceb1036143436792ad10de21dc43c87f90e7e263c68584fb096e12f43e1859d1a45342e07e81b68a1b11642c3850d26b2263c3fc88770e3219a41418281013e0e641cf83a104aa119427a83088a1b33d427c84b7097a348c2ce842f0dde1432675c4590b0e1fd494e8ceb131e4ab42ce86cf1a4612f427c498f8822263c334847499d74a743fa8587034e0eec95687930e321b3c25b866909f2263e208935908ee023c14144db8d8612548bb84db0b861704341898f1a1129562c186d50e2d263e1de8587131e2b6c619936f10ee1fe468a86790b0e1164a94498f931e07141f7808f0e5e04846758c031826309c52a84130daa0d3c90382fb238d33ae2c3867926de480c43b87f908f6116467584131a15263e4c784591866549c67a498f9842342c4c7867907724a1265dc6d52559136e26d8d0895b7))) (q (q (ReplayFast.packedGroup 6 0x51ba5f0c63f26712e166c68e4d2a2e53c4027804b1e5e39b441b8db295732ae4320863d1cd92ae679786451cd12ad60278072925701442194925836206b402081348f6f1edc99c8f2a8f6f18443db945b1e5d245e32f93aa92170cbc37a4909836206bc28e817a919b081c13f4855836206cca20484b8c1219423bec60d286918a63be8070800b37fc0028e1a83ef146c98f4033809a061c03840059a6600146b3401380a206cc0d780e1055235b4319960a800b004c0198025071a0e7c142800510aa014431487571b56580414582a91cc218cc10e960b0f12111c9ab8eb703ee011471f475780a21ab42fa844d0c4a53a2314c051080609ac012807b109618a475b8045008638fc6e881df03ee1dec3bf87830e521d5c19f809901fe01c2314c4470c51212e35685f5089a189442594ee90ab0094a3c826b1dae1ab442a87450f121ea415e828b119a010c6e496011b46515c18a8e57030e063432093331bd224161968e9a919b3aac2398453181d21562fa8573036215a42b0856f03661f649ab81f7290a4d74755847308a61072428ceb71caa013c313960a82631154a888ed6800b09ac0098033004a0e341cf8285035a0e6c09881ef03be1804a5f877b0f060cfc4288905000a100c028951d00e2111c2258eaf1dfa010c1848dcb05c62ad45f6809301fe1ca2002c8510c0252fc3c1833f0efe1d5c3bd81df0c6a09ac012838d073e0a14002807110aa039ca8888cc90ab00940d689d91336220c238890b0126010c39480ff1b950016002804b013611c442a490582621804a5f8783067e004c0198025036606bc9a889052a3a53bc028804f1b461d1c72b490590a218d44668447120a4fc475949058c6a4fc476588fb8b8612b2466c601297e1e0c3ee80251dc64fc475584730daa108242acda52a223b3a427c63527e104c600980330262183c9bd413184d60e341cf828510a2392c427863527e21b5c36a804717da04c460b48518c164dea427c63508e64fc471a48438ce22e1a41bc1b3035e1d1e15480e08c5311cc98c401380260a2c01986291aaa1d1c69347ada6ae1ea23a3c6a304d60af43d4884f26ae20dc0fb8d3f008a34d2314c39f072a004c15682b1051600cc01287472bf618a430089c30efe1eac15e86ad0d463c646c2863b299a3b7c028951d088e4fc475f4747873e0e5400982ad056200cc1c68285008206cc0d8935d051600940d7884310aa1a8c3a3885104d60af43d487ad109e0cfc41b80711b8a06140c3818d1bca3a5c45dc32d27fd21466b9844710a11d1e35181b303624d7403987450e8e1f643d582bd04d635cc6b185ff16ba3624afc8d7d047a500242acd851d7e09ac2398b870406088c11d8bed17fa0d247504843836606c49ae805110a2210c3338ede90a3199c6ba48438d4609ac15e87a9109e20dc75586678c8e0c2a314c0250ae615a42b0856f2bf635a472386a30c520af43d487ad109e0cfc41b8e35008636f43c3807100a2199a3c3c1b1035e06140c681871c663774196817880271e1c0098df68d77166cae9466786165212314c61f0c8e18ec71b8e3f00a217d422694e8887f5164039401380261e1c70e95fb0d4607dc3bf87ab0f1606cc0d780e11b29004e1c6839f050a00cc3c38e1d2bf615842b485730ade199c0128d691a4e18044e1877b0d32210c0098d6d05bb013ca0740138cba1a8c6b48601004a270c9ab88470ef61d840ef801100260e341cd88511afa18ec11f8d7105ba35cc200843f107a1aec2f8860b1b120c0c16f8bf4887f18a43158d8d1aea10fc6bd42dd9ae235a41c6839b0086358c18082dd17ed2146310864f08a611346b98d751af6010c9a7931f263a358c6b28505061a01340c3944490870e341cf8285036606bcb078b808f170a5415e47879c3a06cc0d8935d00660104012838d073e0a1432e86a30f0e210c6b98d271ac617fc3c58d6d046a187c31d94671af9210e135884308e6307a421c26b1a7e210c72a82350c8e18ec7558eb7089a2e12421c29317011e1e3518041036606c49ae80250406215413588511a7e37144218e55052618b402782bd0f0e0872421c1b303624d7411d823d1d2e3adc0c686211176210ca2c800091770e541cd844d1d563acc98e931f0c8e1db428d833a90a309ac0d684730bfe20dc5f08ab917da214414987dd083a10840888dc11a5e08f42298dd090ab1a8c32e8041036606c49ae80251ae6349c6b185ff0f1635b411e8d7d0c42519a3c5c1b3035e0a4c316804f043a1e2c3c68855067e1a446bd80e11ac2123418a8d75030e10ec6b24033871a0e7c14281b1072a06ccaff88fb03ce07bc9ae96071a76008c20588cd006609ac4828d851ae635d46b682ad0526349c22389248067102c1cf81ad072a36047928ebb1db600cc1568e65052624ac04b88ba806718ac019823d1aa23c54223805100e61a9ca2c9446919b386c1c6839f050a06cc0d888fb03ce008c69d81ef2bfe0e5448282ad119923eeaff838d073e0a140d8839503663a0cafd890911f60ab40f480231c8657f46c286a3122d57f620484731c09390e6c095fd1c8523eeafd81b1036623ecb0888cd1e4a390c1498e6503d257f401148cd91f606cc0d780e1036206ccb0681e900461024466561191f606cc0d78d852c1f0a540708d60abf7583cafd8d80ac1f099c1358e42ac1b) (ReplayFast.packedGroup 6 0x23e647c892713aa0adc50b4927856a0ae44f048f9939e27d415d89e891eb391c71b886b8c564e7a3c5c60922ee1a023aac6830009195631d8654813300ac0138d68802700141cf81b1071a06cc009809908d24d7413f89c488d351e42348453089a1cf2234cd43088a34fa0fbc1f708a6115475741f79a8e113c69f4099802637fc002839f071a11a413f886b08a6113404c8d7b1ad235cc6ba802b0c26546421287471ac613b46b08d890096541c0c281871db502664988e1d0e8e1a9c3aa80991c7607dc6d447558d4e38d40fb8da081331a9c3a3838d0736184c9e58043084a13b418480991b7a36440fbc26729f61eb43c54099873e0e543a382b1004e192c0d6809904ce365c03d804b052a1ea404b8c370eaa041c0fb47a9970a2a8a3aac0970202249c494872c81331a9c01387a90eaa4d5ca7d8d9700f6012c14a809911ea23e45ee81010e591ea601387450f5200cc3c582bd1b264d3cb064931804e15cc2b485610ade52147558edf1da6099ca7d86132796010c21286a70efe1e0c6e484ed0f560cfc77182bd00661bfc14582931bd23b9c9e98e5690d70e341cf846904fe004c6ff80050736349c6aa8d350d4e099ca7d877f0f561e2c69587471a8611146a58d3f0c264f2c02184251a5e13b46ac830905c62fd2234c0131bfe0e7c0d8839503664d742348d551a7e1a9c2228d431a961d1c69582b1052a06cc0d881e70816008c0208d2f035a2e645658203187604440838c6514be14dc9a34469836606c49ae81e71bfe114c2268d731d7e3aac353840b004611a43a3c39f072a06cc0d780e126820c2a234c0411b8a009c75f839f035a0e541588da100f6012c14a893517322b2c498820318760404083872d03ef1d1403840139bfe06c40d98d3303ee1d1c9ae8013004e11a44eb886b00a201cc19f884919553546a30941d1b4132ae70e94611c09275e2348e13073e0e540d981af13ae4d1432382ad01c20392640cdaf1baa37cc41c80ed030e39a40aa830d2665249678594611d652416025804d1b521db46c9486b804e06cc0d8935d035e3b7c75594610bf2211c42487d9067e107c000807309960614027804d124a395c6f48dc902f20634482446983ee1d1c2348d331bfe004c013800528f24ce430f86411cae013cb0580731b461d0c34c88388e7b51e475544699a6607dc3a38013004e06cc0d8935d0c4a01440398743270624ac28284691d6606c40d793671d8e1c0c3a58e97275e3792234cd3303ee1d1c00980270c4a4e7c02880730e864e0c495859d0e8a1f6424a85f9083e10742c084b908d21cf470994fd1c511cf634481a5016a1cf2009c1b303624d7400286691af635cc016886b1b0a51e40098d750c4a01449ce892a90d737fc00286a71d95004e016849528f2004c6ba474783ee12546ff8d33000a19a41cf838d04fe1d1c353886b1ad2361401594791aea189402880730e864e0c4958013177735cc4e2c6132605004e0288625034a4e7c039859d0e8a004c3ec8d61090e539a435cdff0e8e1a9c69989c510d60144a8b8df6938b51e470e47479bfe34cc3258747004e27144358bc1170b4cd412349c58c4a014473280731c760cfc424864f288e17cc2fb8e351c96257627684248e8f35ec6b485fb00563a0ca3c8d850c42193ca2c8efc83ef37fc699800503ee35ec6bb86b1170907de6ff8d3312ba07dc3a386b11c1907de4ae80050c2a516c0d981b112ba4d746ff8d33138a1ac40fb8eb308de339a0fbcdff1a6625744e286b103ed2bae4848de4938b06cc0d8935d1dda3be475786a71aa125766ff8d3312ba21ac6fb94fb29e227143c18ebb067e1ac478a8ef892bb009c0d981af0c4a01449cf9517216a533c2418e471b2e582c07082a91c5921ae32585730ad215842b794852a2e53c4027804b009a3b7c72b8da31bd221aca55832d049521467558e651c691d1e013864b036206cc0d7935d12ba3aac7578625273e533c2418ebf1b421d1c428495d804e2574767862500a210fa4aec1e7036206b40d98cab08de51cc3ef895d17762bac312874d0046080c00080411902041c6e44f258e9a00024e2d51729e2013c0258f0b1cba20dc6d441f78816009c0d881b303ce4d7401180411aa23afc6e28f251bca013401987430d32503c72a81b303624d740fb8ec70e063a5c11d80eb13893c960d88395073606bc48481950a3a56a40c14d518816009c6a8884710921f6419f8f25195600040198185121237aa6a8d461288e187c3118d511e5d3c960d881b303ce4d7401180411b9632ac6e24f15804e0004a778073030a013c02689091bc220dc6c94ebb84ce53eca8b877f0f06012c02687ab067e0af4000828b030a2424b008d92970b3aec7658d690bf600ac77e833f1092193c31086231b0a2e1428d943c9dfb00040398185009a3b6a765cebb081606c40d981e70c2a4d740118d73004a01046b18ecb000200cc0c28edb92123592765c745067e1f644248b5d28c2511c6c48d850c46189c32f8d8d1ada1b049d54ebb836206cc6ba8e830c4a01449ae8d73005a10fe21f94469d0735a46ba8e6580a253da4f5c07300a238224ebd3071bfe0e7c1c6839507360ac44e289eb2c1a191c999931f0eda146c19d823b06be09fc50782b513ad390e02e88569c6701ec02bc48d00ad360631e93389aa3146c9914d3b8a36)) (q (ReplayFast.packedGroup 6 0x1d143a1833f0fb24e0c42487591b3a13246d793cb1aa113260328d930d1213223acc00500ca386c24684c9287a37ca264c625009210cc282874b0992084c55c800b1c364f2c99c8ebe8993084c55c8e1b0c2a002c00d839b0ade17e420f84cb0f6e1d6411d820f05f220ac26489171e5d20ae9b3942e8f6f2ae470d87050f6d1d6699c8ea0891718942268e1b034a3584a3787450e861f649c184310866121c24584832796275ca738d7280ef00140058e1b00ee4f2c4eb4077872a0e7c155800500d6189422680491c3615cc2b485610ade06bc03987430d324e0c21985050eb236746cd940f27c636c4186817d00ee36cc31e93e080ef01cc3a1869900ee36a40ca8d9e8eb311343128005009201cc3a193830866141434c8395073e0aac0358e1b035e50743ac8e851ca6197c9f1830d2b2605f474680771cfa06547374759889a515c06f8a5e8e5b17e420e40c1800a01240058e1b1d0235f46d5802711ea01cc3a18699018237b40328e61045718cc41640c19d0236ac6be80050eaa04fc0358e1b001623d47198f190c82026699c8e1a80271d5400280491c360e7c1ca81af275a026449880730e8a1d0c9ab93830456100c009828b055608b41588065044a03047408e3f1afa36ac6f681df2a3a099c03d872d0ba22c3c0a484328183100c0028049013201cc3a1875927064eb431284331056365c6b48ddd00f603040a4815111d61ca2415c005009201cc3a193830c4a10cc20187590e8a077c4158d9d1ade378c03d872d02920302415c5fb1cca189470d81a52a2e1ac46b0942b177508ae76b8e751a7e208c71b4013800a004c123822b0092026470d8755126201cc3a1938310562e045c48e651e0a545c3538d8497034f8470d482b800a091c11580650092026470d8755126201cc3a193830e8a4d5c00c8e811c7e35f46d58ded070a5474719874b1d6e181478c8f2110563c72498d3ad000a002c76988f51dae35d42298eab138a24c2009c099275a1d54002800b1c3606bc6558f05002623d469f8da31a962e0247ac44d088e4f2c75b40138eaa02646558f050ae615a49d68005009215842b780730e864e0c47a8013172a2e24a424b95800a012404c80730e8a4d5c7828b950d1a0adc4118f18972b4eb40028049035e3644a8b82671a9636aa5c4cd97283a391a47ac09917122e5447a8267056e3642782ced31cea36747408e850c42350e246939e99574eb470d865f0d2e175c9814755800a01a43aa8247072a018c1cf82ab0092002c70d9441279632ac7308e2d1ca635b46a18e54995700140248cab1d0a3c647238d851d7e350e2299516995702649d68005009251143c6833f00e63c1414d8b8128e632ac2298d42a8e73a042298e70a88b18b4a07821d1ba30a6c6ce4755872a0014031839f00d20aac03380491c365114124944126b21d547428e711ca636747408d6f08a6532a3aac7551ba236bc6d58d9b292236826e8d46f0e860cfc34c88491a6a20e4a6b8f189a6b398473494611ca91d569ac89d71e0a34d42298eb31caa37943aa88391b8a1e3419f80329a6b3c144eb8d7d1bda398469a807b1ba13c166d584531b4137462e98f050e861d540198dd0a82736946f58d771cb251bc013807b0522504aa37d4ef1acd5116a378e811ade00140318d9d00d2394c024947329965114742547388a64d64738546f800a0e54031839f00d20aaca22960d0025519e9908718a88b0e540028063073e01a41558e1b2883197c31f8696a87b190499c543794be394aa1ac03d286950be1cf839504665594a1754358c2a09f41064d47836206cc6a345eb836206cc2f585ed0045507e145941ea85701440168073273e1d143a1848b090e1f649c194df12551d7e30282e30ebd507e34c821ca827174c3a146578482195a9d3c29103160c4418a93a70435500634d89c2a7e30e7c1c681ad036602ac057803d05014ebe0d881b303d201a401153a18c0e00e49aed3a11385174e0f087590d32087410d80c10ba6051c394534f8a7210e29a0c4550c4e53d24f6c29113d94cd603196008263112c098531980160382403c80708394c362fa864ea2ef0184070443f83ee10fc7574f159cf23be4a078e589e17162c1dd87189dfb39e42408e749ddb4dc476dd29b07d13b4e740844d1ce93ace2298eb2890b38ec24284831dbd3b2e03494c49d77162c38c4e83890a361271dc5730ad215842b78da51b6212046d149c7836206b4a0949bf835e26ac2b9839f0ad20e542b0856f0562271c4df80bf1b3a36946d8960d090201a46d14d919d0635f26acd4fb1aab1eb415e4d4b961e02fc5c448658526507ca07411390ca044a6a3c5dd0bbe008a6a1cd7d04ce38fa655ccab1ae534fe2b985690ac215bc6ba8267290934d66d582911cc134ae71682911b2d349e32f942a93eb0e7c1ca89f49957099c71a41f58c5207d261dc7df0e9a01ca5eec02700e52e163a28072833f05a40cf4acb80e64e9ca074aa3809e50dca074855804e215472c8e551c5a0e14986948090ab009c02780730e8a1d0c9ab8699281e391c1c28ebe802703944df40058026001470b4755836206b402082f7032e04ca002c005073e0e34304875504fe194442a81ff0cb1297e6b68e691cae38cc6cd49f5855a58024ebc027005a35ca49ace05088e3822494c38d072a0fd2493c2410cb1) (q (ReplayFast.packedGroup 6 0x3b0c76387591d7d02be358803d007612542058e1b035a20ac07480af04ba20e43a2833f26ae21244119461288e36f43118b5d0f6d20e6039804b1b2920ae0d787df0fb21d3442380730002511c025804d030a188c6c98db3066a4ffa3e2c10b03f11ede7238e4d1c961d6632f86c10c224eaa3aac0b30016122c02b875500e60004027804d030a37844848e5c8eab004c059803d007600fc008848b00ae023c19f88490eaa1edc02787588f6f0cfc42487450fb2102c70d8e531caa34d46e086b10cbe18fc5ae94471cd6188c3088e6d0d8217c23acc5fb0e8a4d5c0fc882307620cfc42487430d320694a899341289a1a9412682972a291d5671a8e311c5a17e435886270c9d02ce02b840b275e122c00981ad036602c412e80b310461e0c19f80730993013c6fd40b39c3606cc0d680b104fa102c9d78e311c5a013c03987430d3220e4059944c8917015c20580131c3601de012802d005600a49d7947700ed02ce245828b266901de71a8dc50c2a50d413e821105ee092202bc0131c36015c03b80b3004a00b401581ad036602c413e814ba8ee38d2059c14b01661d144f540b3811e386c2b981ad0ad215842b781b30fb24d5c2648e050162097413e882301665212264d4771c35052e70d865f029600f4005825d014a13249ab88231bed13265c281b3035e0144027804b1cae368c15480d6829700f401d803f011e06bc0a5874500e60004028804f009a06147558dc91c6e395c6f485f904ca22ec74d414b9c364d5c0a58dc51c6a17ec0fc868105c61844761414b8fb2386c0598dc916ba3b8c060c6110d0102ce0d280510c4a01cc9cf8743067e4e0c42487b7086501de70d8e7500a201dc039874526ae1a0c70d825d04fa208c7184077835a06cc0a54057802606c40d681af00ee07a4060805709923b7c31086a70eaa51842fc884710921f6419f841f00e600042658049009a06146f48179065a3a6c0c680b31b911d5670d81b103663aac204803f00461d5402494f48993386c0d681b300a218949cf80730e8a1d0c19f87d926ae4e0c42484330eb21f1426488231053097405847b78b3a18942fc94c30f6e10723e2c59d0c4a023c0d2803f007a3afc72385f929a6530c3dbc45929bd1d6670d86a7091a1204a308e650eb200fc01e88508eb306b40d9848b015602c4071827d2169015e0f48e1b036206b40d98025000600b401584c90d4e1d5402b848b00c2008c204831310a11d562b981ad0ad215842b781b306265212264c1ad03660c4c723448b835a06cc1898d96818301dc0098e1b035a06cc73a8e850c4a0304782814b804a122a060ce7503d20184060939f1dfa04c60719306818306c40d98025005a008c2048e7080ef004c70d839f035a0e540d982ad00ee013c31380c11cea3a144208d9d0262052c9cf848b805638c4189c27d0161052e0d78efd01c60372098c04f00160094b0540c180ee004c70e804f035a06cc353940f10ca1e3412e833f00e6009405840778026386c0d681b31ca6395c73486a71cca38b413e803d0161004e70d8005001601243aa801300c2030409880771ca635b40138073067e21249e58d3480ef001400980610182386c3aa81310916017c02486270296275c01380291ade35d46b280771b0a358c72193a90bee35c41898d888297189c00280490016386c0398743067e1a64424944d02960a4c73a939f0d1a4f2ca238e7082970014024862700e61d0c34c821f27061d141cf839500c20ab402f80b50016386c0d281af1dbe37cc201939f08661674284814b01ba03ac24a93cb0f8a3afa245c00500923a046be8e611e32009c5654131800a002c09840c18eaa00140058e1b018204c649888f509163b5a060c0131c36197c002805f00c21d540248131018235d472b8de9004e01cc3a18699289a500c14595931dcd030600280490eaa004c030805f1c36197c0608131001613246c080768993189405a802700e64e7c3a287430d324e0c2648de127465132264c6250866167420184951c36197c34481a50e961424264944d27c60a2c0a595930f8a4f2c76344c98d12386c55c933882633b5c6be8e611bda009c319882900e63c843a1941f2b25030670d865f000a004c02f80610eaa04c426480c11dae39846f688292b263c82060c755002604c40028049001603043c6833f00e600044eb8027005206146b189c71af503063aa80130262132470d865f000a017c03093e12b26030472b8de928063b9a060c0050026017c0308049001601dc060802700e61d0c9c187590d6239646f588291e011d666f1874b1d191326002806100920a2c06784c91dae395c3ac944c8993001402484c91afa3984013863329911326002804909921d64a268e530d6228723acc00500921e3419f8073004e359a264cd771cb2009cb04944c826304c4778844d1d9d030670d8077004e030447a8e611bda20a479040c18c3e113473280730e860cfc9c188490c9e511c2fb80c11bc237ac4308df48183187c3a58e4d1cda3c3c7638f33275213b475282f90dc901de6be8d651ada3634226882880271d5400980771dae368c73a8d751c36122ca7787430d32515c72b8005001650f46ba8da31dbe0304245c45326b23aaa060ce1b29de0cfc424946127963aaa03bce1b00261d54002804900160304226862500ee122c0138073273e) (ReplayFast.packedGroup 6 0x1d0c34c82650ad202642b085730ade386c009805700364f2c75580271aea37fc0988005009201cc3a29357070a52143a186990c120afc76f94450caa395a013ce1b035a06cc9e180e30162368c13e804b004e38da00dc09900363822013c1ad0366039a00dc01b1bfe015c0098e1b08164ebca1d81a5004e1324702840b275e06cc0d8802303ce07dc01680730e861a64a079511029507de0fb8e54804f102c02b93af004e013c0258d9a804f0e542058057275e0e7c1558dff036606c40d2802303ce17ac00d80131c3650ec31c8697004d07de0d681b301ce38b20d2c01b0026386ca1d840b00ae4ebc6ff839f035a0e540d9804900c60aac0d28313004d069631c93e0804f052c0138eaf1e2a00b4b04414b835a06cc7238ebf01cf20a49d04027835a06cc354882910ca38b49d08e54803702646ff80571c36004c304839f072a001400d814b004e4ebc0318429034a0aac07393ad28a2583442a89ef1d063582013c0571bfe0264002814b0092386c0098d75004e01cc3a1869903ee09960308e57281e474c76f41f7873e0e546d180e7057e3b7c24282b12945069602b8dff013200140a580490036386c0098609073e0e549d7806700c610a415580e713ae01cc3a28297034a35b46b28d61274e35c20d2c39b072a0cdc0d781a51caa37846cd840108de01ec44589b70532281a0d2c265034a37940fb8d92852f001470d8241293a26fa132ce971b3e07de23789ec834b0e541cd834306224e9c19b8da108de281a0a5c04900363b3c9d7806700c6504a04cc0130132009c014814b13ae358c3e08d7a8297386c04c802b005a052c70d8057035a06cc1894131805600b40d681b32796275c1898e348133014402b8e1b035a06cc14b809902624f2c9e180e30162097413e80730e864e0c5c493a11b42507475f413181320a5c028842d1bfe015c0098e1b04ca10c40d280730e864e0c0988e3b090a507477c413180a201cc0d681b3105204c20d2ce1b086207a404781b103660184011840903ee0144039874327061d143ec81a51df23abc85a862b29a6181c9cf843308b21224a6f4431847a50d2132c05100e61d0c34c82648133004c31a8098857f18d432f839f072a4e04a4e86350cbe4dfc00242979c36004c8e9805100e61d0c34c8dff0c120a5ca13842d286e5834a90429780a201cc3a18699000a0184132ce1d281e37ea02bc0571bfd04c63a2874326ae4e0c21885d10c56270c72340579c36004c098805683ef38740aac48110d504c631d884a80af04c402b8e1b0026474c0058005007e395472b8447004a39a44fa862b1a86366a098c0571c36004c098815523a6084c012800b13ea07dc6d18da510da36ba0fbc04f042601cc3a186992706503c78a947f1dbd055600580050c120552098c00b000a00fc304813102ab212c2f08681014a12c2098c131088e114476741319d56112c75740b38c0e52f2057c6391095015e00593510027386c1cf81ad072a004c02b947728e6385c226845303ee3acc75580af0016009401d803d08d2371471a8ebf0e8e0ac42fd8da100960a543d480b300e22a8c3a287431caa4d5c3b08647263e4c740fc876d0a0a0c3408081551bc902ce0c2818715d502be2058e1b035a06cc9d793c301623954071825d04fa189c6d08e35105a00ac34d882280ef079c01e802280af385c0098e1b00ae102c03b80af00ae004c70d80b304ca0a5c0988265081610b49d7803f0e790a5e00980570166102c14b93af007e00ec01e8e711d7e1a9c3ac42978026015c05780b304ca386ca3b8e711caa0afc02780731ce2583421f42659c36023c0d281ad0366002c024806900c602c413e93cb1c6a01cc72a82971b4102ce02b80131c360e7c0d683950366104413280b30016012403182ab288202c412e827d00e64e847188d2b087d02ce13280af00ae004c70d80b3026304c472c804f091504c61cf8395288204c4155448b8c4e386c1cf83952882582c15540b384ca17e420880af00ae102c009839f072a0ab40598e531d0a013c245803d048e1d1c6e88b92891706c40d681b3004602c40f3825d274238c2059c2bf2c1a02cc0258073087f1d0c19f86991092513469a40b39b3602cc0278856857f02d498380b301c618843538e59009e10fa132c01300ae102c9d7803d0076191c2fc8e1b0f6e09946e1946126723752132c05708164ebc009803b007a17e43db8069015e09943a287430fb24d5c34c8761083e51e4034840b275e00f42fc878700760e7c0d68395057e0ac4765931d04960d8c196848b1c6207e40888a3e8917191c482806928c23204282931e857f02d40599461026239e2132c40b275e00ec01e85f90f6e191c03480730096241441b80b328c237fa059c5730ad215842b78db102623be2057c0570026122c059800b007e00ec01e87551bfe1ac405788370eb217e43db9461288e391c6ea862304ca3cbc750832f27aa0a2c3e287db0fbe1eac3a68737057e00040fc83e3030a4d4a3e2d46116ba3cac69d89248f6f002c42388490fb24d5c19f841f00e6000402681850f0e36d44848dcc8f0f1f143c34759835e38d46e285fb1d7e1884327884710924d5c19f9375000200cc74b818511763792057c6b1007e00f401d840b1c3602bc71a8dc51b4217ec02580730e8a0cfc9ab884903f2193c17186230c42))))) (q (q (q (ReplayFast.packedGroup 6 0x7400780aa9e2b1b742c1810b2aa5055e38e954882a70f5cabf400782ae001c0a94f0f876a271a782cea525e64042780c3511c5a2142769ced318dd3bf61ed92e69df30f6c778c3bf07f53b9e2c595409dc70f64abf4edf87ae0d7c1fb4ed78c7217c2769cdbd1a4907761ef81dc9d9f10fc1cc85ea9c97392c3b54ecba5da1f2c763c35307d13b0e1a28cc29d7f0b442f5437f898212fc16a42a3845a0aaa107c60f041d0a7e151837f053d3ade3b7887b26093ace30586530bc61b82757c60f05053aae08895b29d4b0ecc2c28111036d3a862c581112ae53a6e3e58e9787960fa23dec3bb0b161da494e87bc93af0f4c4eb4e8d8bae1b823dec32125e21c6218fc1510b3e0c7c3de81cc9d0b0a141408e83807a52ea740c01f002202aa73cc03d00760c0273accc30dde3482738c6ef235139be0058134815b005400580ac9b2b080c6ca4e3f878a048471f95a29cdb0ef49dd48698cf234123dfc7bf10d139ae0f581e9055939a630a867e9cc31c44a1241cb8e66072a72ec5e10cfd05c60b8816b0045396611b80650555395e25e817e846f0ac41558641046d395637795349ca713142ba4d9b878a04ac6cd4e4d87560faa3bac7751c971d940c74e478d9e03f49644e3f9c7e54241804e4390de295271fc3010c320c124f6c2cd13d91de612687789b2f18549814217824a365a10ac217042a560a71dc05f02f138de95a83ea9c6b4ad49564dc9821237220eec5a702ea07723bcc68d0ef138ce1ed92e49c6304fc0c74e2da5a20fa270ec6ef097204f62cf813c9c0b16147024e098b0a0eb4702c109036d37ee0b295849beb35f434a4df38aca02840464ded87764ae26f5c4451f6936061dd8d809bd30b3419b4d858776162c6c24de5a0ba061c84b4de383b2017c0ed4de1878604ac05481be9bbb430480e829b21b1375636f83029ba30e6413f4dcd8c6e1bd26e4c3bb25721dbcac04dc1a23a447c34f911a9b7b1a3468942ef85de0e92286c3bb0a1936d61ec92929b670f8495d4db1815209fa6d7c58708e21c626d5c3cb06960fa26d4c3af0e2d369639090ea9b471c847154da18e4a437a6cfc0df21b136760fe8282833f0d740cf4d9b84060c026cbc203060d365609283009b27193435c4d918a7a068a6c6c42f21a1072e3b981ca9b1307b46404d858e324bcc1904d81a53a1da42c583210e32023c33494b48a1b4a743b483c30b1619541908719073214326bec71104aa0e92144c15f051135ee1c8952897270ebc5c983ea9aef0564ab14d75a53607326b9c537097a4fd26b7c1b1059e4aea6a1c58b077635bc0db40d581aa350a6b8c1ef060135be97992ac96bb076c0408b5c8ff71fec3e84d6d823604ac0114d698dbe0c1a6b3c3cf06ae3b6c2424d65878a4f5a6b1d29b039d2cbe1e683cf165d35860b981d89aa30e641c5839f018d352e1cc838b0605350e06980229a7f045c0114d3b83b24b340bf4d358daa44ea106c041041934ae42d87ce995719cc60d4c81859e008a3bcd37107aa1de25ddc6d50e112e563678308970b0ab45c282b0818f4b8c06383a497271f2c5c4d29d06452e160308236850f0a1c1844ab987862ae25c0cedb26e52d760ec81db00be036a575c01d02fd2b6e2d081ce9597081c1414ab985020bae17583a48e7b164439e4aa387964b4a52fc7d307d127d61e781ce93df05040e549ed87be0e924f5c13f033920ae1e2882a93af05442cf81cc89931f4c26449c78ce25672143c399050d1e6e3e3879a937f0f141f749b783fa092a4aec251050124d601a95069263013c9d349258c4e4c32484c1ad2bd924162bc84d691eb1124a0848eb8c4a530a45dc597258d052e302814a911712f4ae0486b819e03a2430c4992bcd00ce014803290ab0f14aa64851876649c2425c3c32a950c9e07a83268ea30154a0c44bb880e12ea3a7c4070ea10b2e0f282ca835706ac3a7424f83c6093a395c1e30e551e1e1db878686430eec190484180ba548241cc03716b920de1dc958e905b0f1ca98482b8b222b6a414c51f26c51d2e20593f280b7016c3a547db87b64b52348c3af256d123624686a30c560a5432e86908f8b476437f870323ad0c4e1e081c285e3185418940f185e203c23c0c0450f011ede02293b88f530f6caee42e78af6129c2d8426f85ce09ba3c3c5892bed0f962c483e52bed1d862d2853b0b911d662c483e925a257da3aad35928ee09fa39ec3ef038a02049944681825a071a32ac3bb0b161da494e81b72b424ab22f5c22327b917461e3956c8ae7029cad14569878606b405392bd0abe071a2abc1410d6d14c62cb857f0b5d13261ab83ec827b04f40e6448b87260e1c1404489878a070a089c07b005e044a242c59f02860732234c2b9271510fe1ee91b4886311642c0855687370e641c481fd05010e5615682b1010240f2191c3af14a90c862c581b8862700f413e8210857f184448b429986460df419041bd8472076203cc03b037a01e4a1140f181e2540a14bc04f2899099601c8607083d01de0d881b300ed07de28d86f6834b1844298414b85c607e2098c61312b9039e16b8686813350549a2405780be0382009c0131a65009e1b58242803700e430389c28027386c02b801b00264f2c49a40139c3602bc009401b9c36004c30494311c36004c02b801b02624f2c04c8dff1d56009c002804900e6) (ReplayFast.packedGroup 6 0x574e3878ec925de3b02ae8c0df1e593a5638795c09d0f17dc37f8e8f1cfe18f474a8e870e3a23d42e18e7aa8b3193ca2c8ab4ab97186c38882f903fa1a1479455c185f24cd2492c6ad124956ce38883a1072e18fc9c0d511270121963518864ab0f3c4c1208e18a9c7538c9e582849e2709247548397073a56a431b83391e260e3c1cb958307ee32b41a68cc89e27079c3078ed72b0e53acac1804507420e3c1ce8f130f8213b49e594e1060a0a143db55a98c1e1942a0bd41727695256319805d0e1e1bcca4a86f49daf1c44387840b1dad564e30d870f2b253a8e31c82489d3b1bfc74e8ea32b4313b489f4ea9ab063aa2acec7011e3e3c1cac9c4ed0dbd53ce22994f2ab1f0a4c6235587ab063bacac2cecd088e357aac1c38f072e0fd438f55819a9a3b542238eb49b9b1c3c6e6557f9d6a113c7775573aae611242278eacaae73b442228eb0aadb190c1854e9d8e063a72ab2c5d70de55556388870f03ce102430d85f0aa9b1c0c7644ebd9e4e518475e554b9db23ae42238d4e900f17e42fb8ec4895711b42ff88070955550613489c2aa6b0054232500384d2400a3d6c26900361eb416055318b7a145aa94c617254106f619681bca8cf129c3389466944719cc33c8a22aa430f040df55158c6a1904123551388fe3a5a1bcc1091c963812150c3cd05720fac1bc82a08ef302fc3bc5509869a3a5aa83c5a507b6076295dc02d0bfe107a0fdc60703f53a0e17c8e829beb0f0c95d8df4a9fb53f49165503861a4f8aa7ecfd9088e4822a7bc02b00e54ed631993b4a9eb263c34b531f87824c7aa78cc270cf233f2a77c5a32a7907ee0fd8420a9cf42d493182df23a139be00b8e6e9ac30f6c6b054df82820f4c6b141c78b1e071a950c58d0a6a4a82143c3c303fa0a1aa6bc58b0b564c54956545dabe619f4388945ca9a70aec7265285859a0d7494254cf90c636a2233c6d50b0e12e42cb929f105e20c4407929d09a61c5c389837b08ce1f0aa65c3bf295153161d782bb0ce655c472654c385760f9aa5ec3e9297711fc2d954b58afe26a2a59c34507cd219e40f8866a957443c87e94a38c7210e24d0d5e513413b1e1d48ec6a943165c2d7517fa0221b74ac34f959f2a114c226917e8e8f54443a34ebf86c63afa10bc369042d35de08c8d768ec316343b0414b806a052aa4ec3b32bd552461cf80130cd20e341424e6b805642d203fc05d00fd097e1dc825e872b39ac1ca426f876209ba2e9c0530ba51ebe1d787ae87cb0edc1f254678afa519aa37c3ad28dd3f3e1e683cb188d3ea67d4844f1f9d521618184f7060152061dc8716a8ff0edc0dc5473802a002c058546f9c5a06e2167c117059d51362cd859716f150962cd89bca70f4bccac64485879e121294bc7690642023c1e18285073219528f4c65506420e6494b5191879e4e1a3b8c7710b61461632385f09f2b461422391909f1f47a47d494251f9d3e367ca8f8d088a3e3a2b5c56b0aba13f2a22c3b7036d50f61c88387060550ee09081a29ff711cc7fd542783ce509a043c087074950de2608182a86b114c8fa49ed835e27b23acc3b70eb150c66b683eea85f023ca15c3ad037147a68f49201088e488aa13c1eb050150962228fb6a3d3113422991e8a83f28942518a1e859f13141674a218af615e4510541d82d237a2804c26904ce4022a0cd359084a1cbc30b8306a8270d943905411a5363932a01c3d707b24c729fac3c51b120c1418181e71ad94fce1d79602a75b079c9f94a95963e1e1c54a42cf859e52ca5d9c3cf07d513a69ac84e885ef0bdc9d644e989f60bfc27c44df89d2137a5c1cb83176534fe01d8d3ea7e707a41214ceb878633aa9f0cb13069a2c429eec0050ae91dc63b881cc9ac7166cae881cc85e70f3c6b142eb85e60baa9ebc19b05ee06829e1c39b06d2212a9dcc5e3081d4ebe02f80611bd14eb69ac82f909fd32069718c8107494ea628e853ca1970a5414890caa27f178c2eb86de9bab079c0f68dd49c6f0ebc71b8da89bab17bc2ef8dd4935f0c8c1d792d2935b26b415a89aea00f401c136913ea74f166c1e793a18b621dc40e74b1d869a2c722aac7c90aaa1d8a9cfc55b01f54dfe2cd83cf2ba54dd640a85b2a6cf0ee45ef4aeb802a2baa9b1c6790772572a5c1c3b917052ece52a8bb2a6ab16444165353802e002c09d52d18f0e4b447265341879e2df299cc2850082555281ec36107f93aee1dd8769253a0c8475d808f20790c961d2832505554cd630c86e08d831b0437085d726a9325636b8c9491171644445531f8b220712986c35f06ca0b52983c05f02f5035e06b8e3a9b6307fc6d852f18152047c0df52ed86620dba199c33325d9035e00e801701ad09163288244a5db03d4364420386d2080c12146c98d920b52973c2c5063f0f4c18f4ebf82b63afa966d2b5271535862d38d608d0316441e380a90d01325636a8c94a36b19cc8da515b8536456a95cc3a905d11f5609f87d4a56f0ebc38c5271898a03ec1ce85748d8f190c36351d987a6330a8ebc24d07621cca8eac3c1294146d636b87148e370ed438d51a9801a007409c4caba5ee516a434c8690ce232aa434c869185d3b2e1d98eca851b0a343b150c184fe425e32f86150cf941763778708a07b19a41414f3387a24752362c6c50dc13cbe3de87ca9e571b2c26282d49e43088c1ee93009e3b)) (q (ReplayFast.packedGroup 6 0x463a0fdc03903f53a7e87890ff088e3d9a3b8c59b07a61dc24b2c34b075e544c2d945dd87c2076a205c5b90b7e15d2204c965081610242ee8e9f1d5343b4879844d1ec13a7e4b285dd1d3e3a9e22384451ed13a7e4b285dd0816179688084531ec517762f285dd0ca137ae2298dea9bcf379c6f64e9da70e1e1a74cc35d28393a560f181e50e653a3e15c935e9d17162cab78f0a9d0f1b54a6b476b8ed6204426a4e77877a0fea72ec47121e937be1dd8769253a36bc1904de7a5e63c2a6ebc6cf01fa350a6e9c08f1b09373e26884208cbf197c33182b09b8f175c72e4ba18216041c5564a4b97422a940848a4a9b6f012c22a80729abf01346af4d8f8d324e0ca49821e9b170144015935c9b0f17ec3274d5f8056062c03a4d5d8782550a6a2cf951f1935061dc86730afa1c62698c3c10e7934b61418c1298bf446c886844921fd2f8627d956709f92efe3009540972316342e34ab58bf623aa4e2c5bb0959249632f93cd0cf9242e5eb864d177d107e01c841e90bb0eec9698f0a905316a438e4807809e21923f4c05f01b11f8631386b128b11e3e6ad86ff1aba08146a6478185260a5a3a6c04f29911c0e37f8f03040a3bba37ec71127791b1e0288029031a01d2324c70f0c8a242a317cbbd0dba2e721d1c00f00160cb40bf405b8746016c5e1462b808253622fbcced0d1a33d21d1c3a326b256042fb861b11f6561230dc61b0896111c758461b9a92110c6a045f7a6b20e8cac08d451d5a114476888fb1dd517562258e0e8ae34e546a4844d1da1147e35482930902317a1d1c3a30bee147c9ac8eb88a3f0e8c28f870f1d6a15c44928ec88ae31c0c37f8e991d2a3b1228fc05b29c61e021d1c61b08a6079c2ea82ff1a721c3c388840b0be218fc2b3855f0ae20e8c3638d5d1a9a016c1cb839d087634c41a083191aae34e41d08397055a147c69e45d58c36114c30c86150bae17e4200830b296e012403380691a6234e46a68d531ab634b431395b31aae197414d8221040a3572110c1e10d7a0c642ea878f0441186e70c85f783ce183c76b451f85262e420fbc04d031653ca02dc1f72816016c70542ff8e221c3c205918480b7016c0fb823b2b06357a02dc42d03ee08ec11e838f073a016c17f954b29d63c1c27684ef060a570217fc1f7047a016c388870f05fe187c317862b1e463c6c37a82230d390bfe0fb823d0476016c74f805105fe186430d8f1f1d721c040168f231e0e1924282851f12561f846f742ff83ee08f411d805b1d3e0144216870f0ace15b42fb8eb9005a0bfc78f87011e461924282892b0fd21d3403a885d0a3e062c6f742ff805a07dc11e823b1d3e1c4438793350dbe07f417f84cb1ba6063403a87450fb24aec3428f168bef07dc11e823b1d3e1c3caaa86452b3a3c8a02dc1f700b6555432285f70e0a1c0c78895931e6917de0fb805b2aaa191411d8e9d1d4d016e0fb823b1d5217dc0fb823b00b61bf4ac18f368dfb01440fb870f0c321bf417f880729e61d143ec86df099639ca403c18d0316373c6db88290e06375a37ec70f2669016e2fb8ec500b606140c6818b1d6a371c6f384f12695016e22686250dfa016c49546fd9e4a1fa202dc50503ee113402d8de72a9a1c3c32283350df9016e282870f00b6517c76445f783ee08ec2fb46498e1e517a2fbc7051d510816387892483ef37f42fb88450d323c4c1028d3d2b0e3a546ad86ff1aba35340fb830d06624fec69841f78e1e07dc9778d45295a355a2fbcf13040a34f4ac386270e2215c41d185670abe079c3248d410812186c4038e951ab617dc37f864f1aba35346af86c7272a35242e194132b81201e38886ad0cfa354a324cf13040a34f4ac386491ab6353438786ff1aba357c40384451a8a2496321851b0de5201e38794611aae1c7c1af92ee8c933a5478942059e263a54ac382050d32211455a844d1e2619244e289250f1a0cfc0278bdd0e22201c5f086ff1b1639dc7944be1ab0e081434c8845156a11340278f130c92271442b89250f1a0cfc5ee87e7276a14145f08d8f0dee18f41ad8ebd05e2361a6c7c7112262363c73bc27d1cd12f863888693292a3cc24e2c44d009e3a5474586ff1d0e52547474649ab0e2ad40278f132aaa3a543248e871d151926ac382050f1a1a644228ab5089a1f9c9da8505124a5704aaa842d2b0e3c4c120835b03fa572c37b86ff0c9227148984ab5840a1a644229587156a4d6473f8eb508a651844928f0d1daa2f847844e738bf2114ca164ab5a6b23c4c74a82050d3221143c6833f2b0e201c55a8e7308aa114c7584e738c4e193c73b8e730d623ac273bc04f005a01ca55acf131d2a08143c6833f0f121f640279587100e2ad4229942d29e6132c0c285470b8638aa55acead1d8a1bfc7668ec90b8607dc1af8720840b013cac38f13156a114c2268e952ba2081473b8e731d5a503c7604da79cf6515ca078da69cef1024313804f043e0c3438781e71cee503c77095b325de3b9437f8ee89dc31c442b883a30ace157c7968ee10d8e1bfc7984e778e2215c41d185670abe39dc74586c7272d5746ae895c11ce55746a0795c11d5a3b06ad98ec0ab83538c3db4da79df63b44a888da6a9c701141d0838f29c52ad6789870f2b82561c9ac8e01100e013ca078627043e0c3414b828b2ba21bfcae9802d156a1d143ec86d52859) (ReplayFast.packedGroup 6 0x11c47228f171dba1ac473244718812186c2ea803f00b609a43578e411c7211542fa88eb0c4a01443ab8845109223d4a448029067e39242418dbf000236640408471048e38bc4768d8f2546377a238c7110c820aa434e42bd8182147c715805b083e0af430d84711c8209a478b461b80b634dc1348d5288e338ac28f80c1083e0af420d84550d62016ca0582471781106e73d8ef6857b10b402d82bd08e242d46a4802b0836208a238c2bd00b6039c3588b8d2816091a17fc45518250af617f841f00b639047798f171a9e1abc300802b13861dfc3d582c1057a0f8c204803f01ce0e3c21484270bbe11c46d6806301021cf405844718522398c4388f070a6a1c8217fc41f01ce175417f8ef31e2e35fc357847118390bfe20f85d501ce016c30d86231aa634a4238861d170e241c30b82ff048d188e35884551a59187635885d500b634b422a878e8bab016c30e85d51c89187613482671b05186e216805b216a35246bc94fb08371dec34c861b1cb607a417f86170835186e0278da6883f039c38882058c261a12073c05b07420e3c13f9477270d030628f8e1901ce016c3888205216a3ac401c8607083e3bec30d80c128c2211c9ab868503f2184436b8efe8183107c77d861b2ae61c4438180c11dfd186e02d90b51d6200e412e882326ae211c6a69460883f3ac46a4841f0be30974341441f80b642d401c871110461dec492867d0d320a2c308829708373bfc37f8dcc840b147c0738e07089e1c44102841b083e4e946ab441f80b634dc01c85f90e22518442387d926ae107c00d81f904ba1a1430886d91ab5106e703841b00b637e220dc51f040a1ac4732940b1c150816227805b048e2f0a073ce070a3e016c073841b0c3a08142f8861b216a3bfc69e87032ae5186e2f886ad08da113c67345f180b60e841c782810c350816204805b07420e3c14087110e1e187c2f882051c823bcc134846d120d08160f486230c4e081472d846d12b1106e28f80e700b60e841c782811ad6106c3118627040a37342368c0f04d2393c3248e2e9b9b3c0c3248e5a840b113cab9957f040a3c0a6b5c05b07420e3c140851f0c37390430d8ef28837106c2278d4d88a6352220dc6ad0bfe016c69e90b508da016c3279309108e00dc3ec8dbf08360bec26586869a7b1ab42ff803904d252c2073c05b1dee391478b86b10072181c2278d3d1a9a511c42387d926ae107c0fc84cb01cd35363118627226219247334d3d88123c5c02d87110e1e18747948d3d0c3e189c2f881e91ccd34f602d8e450c0e00e4a2388470fb24d5c20f86fd8db207e228fc51f047e19622eac26b1ad5147e38883a1072e147c2ea86392701175637e87111b9a39fc786805b1c7a397c6a685d51e1134e6149862d009e531ca7b46fd87420e5c10282ad1c020e741cb9443068237f469c86fd1c4934e6a218dda8dfb387c18c958e8c3709a42368c1e8bab09a4403451f9c56186c47d8e0b07420e5c37e82ad275e17546a48d391a7a147c6ab53af87420e5c1568f271c3d186e38893bd1c56186c705856707423c341cb82ad0ada14a479393af282f343c635868d1a454ebe73f842f18c20a4c72f4f278bee3152724c05b1c9209a47934dcd8c1219f230dc5670ada37349d783310a56382c20488fb275e14146e6830d0c6e1c4438794170cb20d7c30d87210c1a14d42f880110855505ea0b8dfca75f1c3c31b86f2a7370d4494d533f897a14d427c507d88120a141408081267d39e6128843f07ba0e942f5801300be19a403b8280854710241ee8251059a4af46b781b3292239e401193af0545412e1cc838b060135661338d589ebf1024051939a974341f47af81872095292e5d08a4aaabb102430a891680ef102403b8004a7fb003c9fe5555875a5422aa6c0d12bc1552e40887f6a5a715f49695499a93220c2aa0c0d107c24c92a99c3a906a20fa2a89c3ab2c0529061f08a40aa0b0ebc37354e38b4e17726eec0b51bb95366259871d2231456e9c983a4a06340c48ad91baa9930efcad750cb814e03926eed0cb1bb952de053827e8ee305043b854a78daa52028eac71d23a9525636b94d6a9270f04a54545f84da099c8cd4e7b80b642d41348e7aa70f0e849c34fa5889211547d252c78b0612e4085917e903b2074963545980b609faa09c36126d13c961de8f24a7f73c44a4e53979f664e5c7e04efd877e3bf22eec0d10bb94f36237846d1ffd4e5e2228fe0a72b0daca855393802637fc3568e169ff743bc7fd9110a70f016c140535dabb21e1a9a5c3b704d606e299ac05b07420e3c14052f3875e271a969c3af26d94a6e242929b2c054b2687790fd088a443a914c7f91069481e217848ea30b11fc1f4500b893216c27cac5ab1a17342c4184f8d89361164a994f378b0a1b649644f359d4a557426b428d858a0a32798c49b2b113cb695a96029e4b0d64a534f23877a3c8a18fc2c506921bbc18f4817875e205a3c8c3b50f2240421cdc39b10953c8e166835906093c7e1d78daa866f0b341ac83d7066d3c6e24c95c49e271e1c788c8030b653bbe418929d202110c63b784309dd7168c2944ee9858a3a82772c5a30a553b861ed95049daf0e4c13f4ed587b24e4a768c5a51d9b163c2e44ec984d2006a762c2a901b53b061f095dc9d7b15641f74eb984ce402a75ad229088e481a756d183088e))) (q (q (ReplayFast.packedGroup 6 0xf3caee88da919f0eb44908f0507920f3caee88ce91c314e42d192a10322392ca9e48bd8bbe17bc4bd86e104da232447088bd1c6a38f46a180fd254224fc7828942927f0d4c49f4e3d84da25ec2ef85ef0dc200444748e398b1a10a499f4e358b160eb40f383e912422174a3787cb04d63aec71c48bd917a23861e483cf2bba238245ec58b0bbe17bc37083ad07d638dc3e588e90ed222f2717c0b101d538b62c583ad07d6260c71b497b919223bc1c381e904da5074aee88d312f535ae1e18e148f43093434687a1257d227e474889f1a8507b60f681e728a5228e0f481eb1146581415649838d9e1f2c6b5830692f7162c4c194c512f638560f681e706070c0c6eb830092f70f0c48c49378b4a0762136c8c9126e09b2477c1ed03ce23ba49bc5ef0bce1bcc44d81e903da079c1a1835706a60ce44588e151285226e1d6889b12f61f2cb0183e911c20f344c7893692f7162c0f38769253a37b4956930501fa1b3c4a1830706b623ca136c5ef0bce1bcc46483ad03da079c4bd894b1c5a162c1e586ef2aaa51bc42e89210f961b3c36b8769128637b407e83090786246413690bc9c5b0d344a54e1d8e3e1d8270cc5830daa533a70ac38711dd382e2be8e07875e0d4c79693049bff15f44998df7a62a52826eace151ffe382c71e8ff49aa739141be8f1492a70b1478a49338afa36a2490ce3507d1244e0a88e1c92070eb46a948fd875a0fa43e58769116238244bb48d3879e0f2c46945c58b4614d42e248f78b3623162be85ae917b37b445cc0fd254122b614d829522b1229e0f481eb07c2229a452c8a5293a22e244fc8bd113e22b245ec8bd118a24fa451c8a311ee248415d89329147228c48182b91225228e15a82b712a5009e451802691df0c040948dd4914723cc1b293ac839719ccaa8402791460f6c47081cb004e23ca0e5c8a307b224dc48c824d12860ec41eb894b058a06a41e488b1028223bc47e80b5039523f61ec893707ae252c4588141004200641ed817903d241e4148901491df0f5c4a588b10282008400c83db02f241ea472c68920620a54149902c916f1b5c4a148a38182228c45b88fd07fa0f041de88ef1c5a177c2f781e70dc223948df826922a923be2ef8011004217bc0f38027277e1b844778e3921be09a485f48ef83ce46fc8aa88ef20e923f645b83fa91df09a471748b7914607ac0f688b7074a22dc1fa81e7035a177c00880210bde37dc6ff826911ca4a4c01393bf1c721b84717905291d31b5c70348b787e622d69d688f2914f034415548a380264b8c1e083bd03d2004401081e7114e23f447288b70486009c9df88b51145229e1e083bd0bbe07a400880210bde079c453824307e64efc37088ef11d23612477c1e71c3123a62f685df03ce19fc70a48b58bda177c083867f20a1229e1e083bd116a23a42c588a70ede21ec36b871a914f1e1c477402783d2079c013489f914e044444f48c5820e2312733c3451c9d398e2f685df1cbf0f1c72dc67d284d393e75d8e9a9c97179c00c93449c930f3c4704e45a0224ad4a9948bd8212042c45e47758b3e050c3ba4e4187663c0271ec2691fed38e636b88fc9c5f23f44518107116d38b636b88e89c3f166c2d08d129c334fbc45e42f385e60fb270ace0b2172099c86b4e0b84da09ac8574e078daa24fa6b6c3dd04a20ac40d683c7074a0b441698d6d014202a40114e018936124a6fec1ff0485288e31c946293c3288c4ec867113c137e615888ed05550afe16682a30e1e016c9c382bf060502ae00a800b0155377e7258dec9bb705441a486ef07a64ac26e6cedb0399362e00a800b1b150c16166835d06093726217922a8f27160c3c94dbf879a0ad49684dad8286358a6d3c3e101a20752204c3e10811366615a938a9b17169414480cd03ad360e1e0858f1312360c1f74d8983b6378c39e4d878b2e34b26c1d5071a921f6a6bfc3af2ae20faa6b6c2511ad935e612893251adb0aac970955d04fd0de61ab83789ad703f43b48dec8813169496a840903b11dd61e78775039935861ab8d5b875e4a6a6abc769253a37b496187169aa738b47024d518dae0d4ca674d4f8b0a044479a421f8056013ca00821e84eb09d413d83a49a9b01847624d49810200ec2044d3f83b634de1c381c49a63018c9a34d2d8af216ba089cded02260c82694c3af14aa339e95a8f1e991712e42cb850e9903168ca3d46fb81c61bea60ec66118270214232440988124a8a607c4091a612fd62048d6097831024a184b8788124fd24acc4091b1124962048c80922f102469f4907881235b20b8c40902e10a26204828881ab102406a40c78812031a47ac4091aa11cf6204873c872b10241ca48ed8812245a15fc409057d174620485d082e710240b9478f88124c9a3abc40926511c0e204950c8d3b1024abd464988124f02311c4092755008e20480228c3b4d142f084648beb160c8bf45d58baa2fb43388bf48bab19e43398c8a818338ac06095828ae3090c32c451f8c1219fa238c3b91641107e5788c851e0a33ba20dcdc919dd030671580c111f6385217fc5c30a890af68eb87ca818303047004205a65e0d6c37140c18182039c28f805b057a081420f841b216a453c72082ff1a6d106e20d8470890718946c344719de63c5c6a78ed90c02112c6c5441b8ae23052102c0e70e22081402d841b0c36) (ReplayFast.packedGroup 6 0x8d48988613041e211c9ab94fb1046400412e803f0df64c0c88b897b2269083e7b88073219a44ac14a9109089a2ad4028820f222e545c3539001226a02040718d4c852b01cc33390cc846b3dc403990cd225600d43568bbf26ae211c10786672211083e2268482815f02bc8988f71008a44ac9ac90bd20aa00d45df8783067e1ab403990cd00663994847851d221102be9ac90bd00e64334022912b20aa00d40578295226a1904145861328ee4004a7d8783067e10a4005823526663dc41258033065a423a057cf710096083c898947720023564a8b80af0d4e1134005913528f24422107c6ad03eb2efc1348d54815f356435693cb2261011682a81f5204a437405791091ee200a421e90cd00e642f4022935129d6019c265908f030e03b4498803321d21d14120875d28e2083a057d0dd20aa5384800874d219a4d6405790bc8e9b01cc14b41f583ea0a5e9ac90bc83eb415403f90cd21ba5384a669001221202be13380351ee201443be823f21d202bc0fa422b81da1d7a057c18d22461f0482a407fa1ba01ce7b8807f221200ac14b90f900e644ac31c91230eda53348479025015e08ac8004073852e43e4303804f00fe442431384531a7a01cc42b91310516510489a4297809e01fc884829722561d34a079457226a5444812474d80561e249ab94fb177e4004a3b91308c03533488445d3a99a409214bc07f28aa4422057c29100fe44242e98bbf226201cc057912a80e7013c22982970d3201ca057c07f015e44222e9c291009e388c712877b0f061a6419f940f043a53b489a861f08a2448c88b840d08720e16a9884ac845700e4148838500f6174c3bd407f80ba01fc1158f71088e43e489194e12002099c4279135281e21943c4913126ae04c4a6e91388be32efc00d94d12262097489c8dc7254d08ae7b8807f0c660174015822b200200c43a686011a720a2c8988d27226908ae015807f29c243e4303822b0ef62efc4e185f1226108ae319805d0d32503c10e93a3226901fe02e912b0bf608ac7b8802b0fc200c403f9116845744ac2268f7080ff40042fd863300ba38847b8802b00e61a641158297204a0a2c071808101b6017c8478d8f00fe01d2039c02b0e8601ca4bdc6a70c4211540aa94e922120134847851da8da1474891496780164d1a4a4c57d0dae218c982494386aa1b5c5d288a4927f0d8437b492d83ae07542ac8d3685a7003c005817e857f06c434e9490845b0f74af78251055608b44898d6d264a0afc21f82d3131e0774af08919974e2ac45ec8bd514a25274401853085a7094421f892d16320f74af78251055608b41698913123252441d283a71ada4c9415f843f174e0f3c36b835312422ac2496c3dd2bde0944155822d05a6244c48c9491074a0efc21f8bb8923b104c745491987ba0944af782ab045a244c6b6843f1562094421f83dd2bde4c94155808f057e162c190876f10f64c145d3491387ba094415593250e1e1c4497b862285a70f741c482d105a61a746bc42bf87860afa486c3ad26d923f61a985e691eb517c802427580b609d2478c3d3122523be1d4939a91d3044479b48e7835e36ca472c0371b9d23862278dea8ef30adc3bc48bd809e2f722e2c58d0b8922d629a8c80910b163499f47478726221210ac0630e8d07860f08214915f378c69d432587ba0c92453c3c5178122961d891b491430d3c72a489787763aaa018c0312a390bae02d82ea910f0da46ca4885874223d22f3d1850b5d07ae48c888103d509164729043052245e20f5c91903d6079c122942705064a3c1e38943011e22844644245848a24644aa86690bce221415c88968bcf079c0f588cf117a23241d383c31286221c1e682b90b16238478085e7115d221e0f381eb119e07b4464892d1e1623844738879123a1cfc452836327590916122888712a922862c58eb70641221e48c8881877e22f2122c919048a221c0da88810bda177c0f38e810cfa0a0a443c5ed0bbe397c464488183d6079c46788c911020eb40f388a71d761f2c72483e8910322041a193ac91030d5c45042459232091445388811c92221c1a188b4910f0eb40f388d307d122060f381eb119e23222f3c8f112920d8c474424583ce398c46483ad048a0d0c727888106c6221a122c5e70bbe07a40f38245110123a62f385df03d2079c12288f091c30eb473348db86d223ba469cebb0f95233e1e394b6917b17b42ef8e5a913f377444f48ab8b1251ba451c345058a4ae244fd01b20460a4c80e489b8b86437a136c3ad0b1206da0f6c1ed04da2324467889f117a228c44d81e712960eb41e58e9713062482451c8a306ae0d3445548a387c607a40f38e15070e37a446d88a31c5900862ef8011004217bc0f381351ad1227e0f6826d1192177c00880210bde227c4678d6b1191233e464826d03da233c1e588d291b70f2c72481751295234e1a188c91136252a467c343075a0fa449087cb0d9e1da46f680fd254223f245cc6cf117122f60f6826d1192177c00880210bde227e37081332542227a0f6c26d1192179c2f788bd119e0d740f686f50a72392c64041ed84da22f446488cf06ba234c1a183ad0bbe17bc36f88db0b160fa43e58769036e03f40f6890d1d3a259a46dc8c904da22f4467834306ba26bc469c3c92bba234a467c3430bbe17bc37088e111d20eb446789210792)) (q (ReplayFast.packedGroup 6 0x43c488d945521fd1d76491875d12bd202632684568fcf129444447e1880210143388587075e271c43b87f90fc211d23f1c967084d1f86252849b12bd1d7605f875c87ff0ae41d7849b07fd1e3e40f87d087ff1a341ff478d8db2353a3b5c58502121dac704420f8dee083a3c0d58d0cf221dc3fc847c8efb162c200840719761b549c8475f91c61474465475d880610142d0933d039d1d5e09792a08e9b0d5c4d7473d8daa38da396c401080e10142c186d52a3d1c1633887ae8df71f0c72146df8ce23c2a363c401080e1b542c1939106451a7636a858309a51a16aa388088ccf101c20181430a1d195e1de93b08c9f0c6410f46419bca3e6a313c627241e111c91a462788a611348f9462586a6354a310c3c7014e4b82300c34d069e0d2453245ff875e2a8c6d445fb8906525c04641f7a01223d200cc01903ed17e62d2817103b117c61d594c28bdf0b5c36b868721cd17b60b095e10332032406682f88bbf0f1c0e241118bbe17b451f811114f117b6083810b15d9177e5678a670212320a15fc29100aa086a008c011057d174e0088d8a8813004420445d18022362228ec0111b050a8e00882a2899b004483e448380223d7a237c011181d10f60088bf488670044453441d8022245a18ac011120d05c600881708513004414440d58022035217fc0110e7905ce008817285f300443c7429780221d5a14ac0110d39099600885d080470044011423d80b25082115c1bf03820e1c0f6c55903b100d601a822a83d715f40f3c599093a3e520aac5a91b41009e39391b6802323cc0f6802703ce0554415801106b62554458894b1a5225da0f3c5df0bde1b8445b85ed0bbe079c86d90bb03d609a412e8685225d08d62c795ba804f398c01341ed83da220401341ed919208d40f68954846b079c39090df217e07ac13382691b09083e377803083ef4f347fc4021811e4fb200fc67110b900667fd93cd1cb900462ef8011003217bc00f86df170e00820f4c57d03a74c848084155878a236a06dc353102d035e2be8d7e818712f429a852c816708044ae40af808213fa03fc20712b1011607680530e5100ce029807b018500c6018912b008a43e401984531ee101d675e81d880a3502c12440339ee2011487c8031225617e403f87d91ce6132c0289109016600cc03a864f10920cfc05790e903ee448c89e908f0b864ea2057c051221201d402290f9006244ac06d9131015e42f469e90dc815f01448848075008a43e4018912b0bf202cc7b880d7227201fc3ec864f10920cfc73984cb005a0be437280ae81b7035c89c80312256011487c8f7100fe1f6473984cb0349035e019803122563dc402290f900fe1f6473984cb0e0a20e489190e9227a41542e181970a8d02be18594ed204901d6018912b0c4e02ba019cf71008a43e4018912b005a01fc3ec872d222e11bc8009379226202cc02891091ce617e406b91350c42193c42288490d320cfc6db902500c6020403a90bd03ce0bc401e827d01624374483878120aa00cc8664075a6ae011487c8031225617e40fc86d900ea44e206bc0b300a24424a8880e9143902ce018912b0166445c35890dc816702cc8914051a1ba00c4895804521f23dc403f87d91ce6132c2fc912300a223ac88b80b391f644f2028c62500a221144249383067e24aca798505030a150a03fd0dd108e1f8c3a2804521f23dc40168031225617e4a3094ed226a4094a88910900a218944759123086653cc88b8505030a074a03ac7d926ae099400d84cb04ba5032039c2d12b6100c67b88031219a011487c807521d201fc223910921ba01cc85e860f0cad01fe03a90e90062433403f80b3217a183c12090dd05ba523c89a407f8062433403f878d067e1e243ec8031219a01d4874804521f2536c1209055107244e474188bd200101d601890cd009e011487c802d1c4202cc85e80db01ae1e243c687d9067e1f9c03a9123030a06340c59055211e03bca219349221244e49da936b0c06167420e942d08b21604266881c81b7011487c802d0062433422391092246510ca6680db211d035e01890cd009e011487c802d1876035c884815529aa423a0aac0d7221200c4866804521f200b4a6680dba1ba24c481240d780624334027804521f200b49ce80da810f017c04380d681b700c486688410516209c9da936b01b644c4693913505ba437206dc59d008a43e40168e210bfe4aec20e84b90b02116440493110a2102ce06d8031808a43e431d8659047a08fc7b890bd21d200b401884472212448ca2194cd211e40940c583150e8a4d5ca6892a7227100c60599055008a43e432c823d217a181c7b8823f21d243740f4820f22120144018900102aa1d149ab823482ab011487c802d29da357c0aa4235808a43e432c823d217a43747b8802d047e17c4874420f808a43e432c8f71005a08fc87490dd047a42f410787450fb24d5c1328bbf00365344265913104ba503489c420f808a43e47b8802d29da174a059c04521f219647b8802d047e43a411e90bd031a02cc3c1833f062a409430084470d8d074e17f913c80ff01fc85e4155a11e35248124045808a539489140db80fe4332022c04521b902bea0590cc810f036c0e98086808b011414b4033805211540aa803300024424847818d262e43a2022c0af204a01148959055006a01cc2fd90cd1ee2) (q (ReplayFast.packedGroup 6 0x20f60e2883c8e6b071439a45eb86be3b7c1c485ea90ff1934385486787b20efc128943f26d1006600c8ffa90cb53fc397887290af43ec427c5c321e11fbe1e287ee908f162c428483787963112413c3cd18d520761b289b69037326c9498bd4902f0ed4a3348138b32343a406c34b170120263de8830900315f43fbcd0b11ed1fce36a8ba519751fc636b86d503f5036e36b80da8fdf163c4c483ef00760f7c2fc808125a91fb61eb835f2a151fae2d0868d017e4dc499d8e0086070f0c0fe82cd06051f9e9ba88788f3707f475d478186ae179a3beca55262a34b23b3c053016e00be3b4929d005d1d7e41788c48b6b0d342f3453f879e0ad4a089370805f07141dd858b1bda06e44e380ed005e530223fc58b0ece21bc9a58f0a88af193424f85b4880f11fca8444058ece20bc43783211b5e16c20e2c457038a15fc2038405034e14fc3f2475b86b239b2386c3ad02a2167c6e646c7a596228a34ec3a92a111a160e183872bb909c60e195c707120e1c051809d04e108ae11595df023e04543f043978b4e12f42c881ad03ae076c69f8173072e5192201c3c72a4d08ae0b195dd2bbe08ac1c88387019a0fbc9cf8482838f342c2d741c5838a232c0e3897c8803166478d41ed8796179a0e3c4570806238c2be889d2bca25342d385dd12720f440e389570d8e0d344bc93551056246c4a282b50dae205a0e3c96f038e260420084070b4e0f6c77085d103b2378c4b880b512f205b4241849903da548434e88008a93563415a92cc8a7f16644b8450f898a05b408d875a8807166c34241ed880610142cc8490838b232c0e281ed0a1e14fc3868597111a152420084050b56571441888830fea0f1cadb84768e1b071c44a45498932223a29fc1210246071c29f8123023e143c2008407080a165c3f284271c0514fe29f897283db07140f695c70ebe143e0e3857d0b0e25aa26ac19908f3056c0b2848284e335dc3f0828903a907b60e281ed04e215dc2a4854f0afa4acc23c427184e203f4200840712f2135440688190ebe04840e3850f0a7f14fc4a0450f8242045408f80fd0806322c09f877d08fb1f844964271838e101c201827112e623744b485970ebe06fc11583c7027e243c28793132b1909c60e3878112d6237c23e80a3013a09c4386895088fb071c20084072b4606fc4a083c70dba2444269938f106d09c60e38401080a023c051809d014e0a244888da70cf224bc23e879b04e11e062cb840708061d7cad181bf078e1e0440d850f027e08ac29f88d08f031004203880f253a134c36e893d2b1a23fa3afc08f014e25bc48d8401080a1e02386c2890e1907b60e2859f0352071c2008407080a1f9c95995a30ae615dc04787c30fe607b4488875f12d51f9e2cf81a90d0a11e60e3897308f225023f0c0cd0192008a3bec40711ba17d4468468583521a123aec7ff016a1242342c405080e15f43f2466787c203540ea453f8b06209a23cc401080e10142c186dd0d0907160e288b288df0e041ef859103aa076c0b58565090617ec3964381819a576a0f6c407080a06a43f241c591961d7422b859708f214140e289570802101c202857d075e1f940f6853f1c0638440c484ef1b710cde2be8df7260907b620384050bce0e043f241c58782050c09f81c507de164438688dc838b050c2cb8401080a071446e88d70b2215ec987808f0cce1df20e2c13f028607140a2948b066e11bc4bc41c5878204b401d88dd038a0f6c0f6477d8b5e48a423b4337827e005c03180610efa04e419b89468efb100420190ed09de43fa3afc67908f91d7622b85970806101c2879311106616bc2bd896e8e5b0a5ca2545d187820f6c2e8453f838e14fc708470d87b607b4a46469d901e562a333c1c711be126446c4479838e26042cb8d2d109e20c222bc981038f199c22b81c712c6232c4c28cbb08f2202222bc847038e06d42c7948d01fa115c3af81a90b3e1cb2333c96312e2125c4b74479a53a1fb20e3c7e112ae11e446581a712c6071c4be898512e2162c3f5447988ae25e40da8313105626143af88b312c625141aa864d0dae167c33388670e19115e4be81c7903a14d44bc877d12de071c3f381c7108e207429a84570b1e264ca469559011e03f423c8961094a25d223cc401080e10142c084d5102620443fc887508fa19c4ac6891488af071c45f84971185071e423881d0a6a10042028457038e231c45f887f0b021a7440987f10ff2202423b84db2851071e423881d0a6a100420384050b1e264ca46808f01fa071c448858108ee552c26a41c7908e0f0440e8535038e100423c85c321dd11e6aac88471326023c1e0851d0b1e207429a85a32a86172c26d931b079211e43fb87ef0eba20262008403101111e6200840508ee11e42c08675121d115e200840310ae204c3f8895b08ae19344b648579182207429a8969108e163ca4680fd0802101c2c184d4909f203c34ec401080e1a7240ec98512c6193440e47e78fce226240ec40108062072423c9570fc31f844b747eb880e1014423859d0f861faa424d29d0ed237b445c92ac908f1004201864d093e115a061c5a3018521160608574907310e49a385d7001610a20e3c72f29fe071a3aec75d11a91b36ab6852a88130f1c36680a107de02a420448278802101c80888238dba4e423f0c7e11309207e2ec8464903b) (ReplayFast.packedGroup 6 0x169c4fd8397019a032417f872d070e028c0b9c17303b127ee09595e5120a15245398a6b150a295c36e82c5078e029cacb955293f30eac6cc49098b4e12f41cb8909019a038c39648fd869a15261d7854891a30c8c98a88d08a1f0a5496743978b22169c1cb80a31a7d04ae2d3850f0256028c04e87e102e6075a095c5a70a1e04ac23e81730fc223f2095c3c5025606fa35ac2b70d6927963388c3293873a744ed48fd83b60e4c47e8d3e93830eec0dc408783ce021c414954885d70bac736498b8026262ca4849b993ee26f405f8a2a936f3aec4d4488da53a22324dac801140126ce4cb89bd29be28324d5c99714023b9c4d449718c7214a249ac7c524d5021e04389cc911b553c4464755809a061c49a4087810e27dc51a8a2b137a1fac512464fa6b21d5414044b38c62193a043d5e503ce0f6c1df83f512e2079c1ed85a7035e0efc2d481d91bc605b404384cd0966507c5ae8e0f0c2a0e94569930c810f169c0f383db03b21ea44b88399077e06bc1d0808693473f34850818720d522fe45f9098848b091481844938b32124a319c64904fd18463088308886b18cc21a49a18dfe498a4cfc36b049126661ba81ce80bf017c998498b8cd24fc24c2d305270a1b5459d498385f2068a4c0c2eb04fd25f63048eae92f729fc5b594df196525e62ed92fa92ef190c2814975a81625d2142c2850c2a19f20b7c16f00e525d675186c9849256a412145b5874a16d4364852c92e70184124418183023d9a4b8cee103cd096e2eb825a92df46644b6924d0d4e495a4b6c6a30d5a493a4b5c1b126992566a978282920f07f46a592ce91674c749ea852e8c470f641df85cf1daa22cc97c92f71cc2188a459c3d904a208dc2e7801711651856142861504fd236e25e88da902f2dac5bf8b3f16e2166440b45b58ada3cac1d241f3804607cc04644af8eca38c20f3c1e714310c5e05f894083cf079c18b89671c5638a495e83c3120e16a4257911912b225ac7979554862f259c48394b503ce16d4a12896d0b5e20bc418883b25321da43e98971251603f418b816906ba066218bc0dd204e0c5c4b7835706b643aa2dac9070b6925c64d2899d26e226624b7c98b27e626aa4b6d425296a25b22dad5e51f9e16d24b6c96d0b5d16d6a5a89a9145628341d685990b6925b641d87d313525554506496b940a128c5034969897a14a4033940692cf16a4390496587962d1a4b1c32316d925861e68c60928f0d3456e44918b32116424c849083cf241ca5a8947141e27ec0f38a10928f507c4a34959934612744d24947920e52d44b0859b079e16c441d87d31d8e52d42cd85b110761f4c9d380b5079e07244fe8959017e251c4f28251087e27024b0c963120e25843f3c7e725ad258e4838961136216cc41d87d32aaa57944fc4961a96a267c4cc89a507520d4c2cc85e7079626824afc831253a23724add4eb05051b360b185a70d9a4fda4accec72aaa267a300d5e506de1804875495392a628ba4abd2550d3e496a4aac2f909f9254e4d48f05140117967548ea70bc925460d88e52929b010c0cd494b8222415a4a3ca0313f226cc1e78ec6928b0f1c1f749418b364e8249ec6310c0e193a49cc60106de4382332c665125f02242324601925e1802496cd7d08c91806300892c925f1804497417782ee05bc01149318b362d8a497c35706a6298a496ca6d06aa31ca491c6d70daa31f248bc649050924462cc8a2a920f241c3408911122b248c4454911920e244448b81dd1056286448a89bc922f28644cb8a25143e28342518964920f244448395df284a15f448b492b8ab652e2483c57d120e0774a1289178b5e20c494e8a19064628ba488c3c71256070c2d48721122224ac48b8063059e07ccad1492b922e018c1e382ff0b521c842a391249247559c6b949118d0e244248dc9b9064626d248bc5a90e4212bc88c910b1ee6112c50f49159c162802488c9ff2275243e1668340920f28644cb8a2f1a5228321bdc37b0f25135e36a84d685df016c177490591fe29cc1a28a6a91ff0d2c1a88c7891b3236464946278c4e4e5a47ec55d011923ae12888ea91eb502ca88930091e70074262953691d70f1c6d842b386d207f415948e390761f4c76347a582ce1e920f9c0a103e5237e1d488fc91bb334c2bd930518fd236e1e3855b098a177c1f780a90271236665b83471a19235e2bc857b16c917fe1a286dd0bfd2356251929e8f4b05740114551894e15ec36a8671270a21d443b887910221fe440a85ab0aa6154423d87a5120923462cc8499253d232e2cc849903d1232613f82830c1254b2463c68d15050d1e1a38952918730742ba48c1802e002c09c48bf830e417a0f9c0a9004507c60f881f30e6922f62bf857b15e922e63468e00916f0f74aca48b3a5f20b52458c2c506923a82333c3d901ab1c7498d407587c209441e3889100ea199c06a82891be6076a03ac159022a01d2453c3b30371228e7f98e84913b14ec5c84899870e2d7223bc41308ed22561a68468906f0f3441b4891878e4bc2410d2bf27d620fa39ac7351041223e98a958c911b1da48f4488987721df2441c6710ce63062440c3cb19811c3e387936088130f3c5bc41c58b1e1022022c1c5008900ce0e28032822707140894221838a08820f0c1c503c100260e280088e5307143944821838a2082405c1c51015)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x246458831253a0bba310c3cf2a66166c3008bf68c2b0f3c39a456987ba06b41e38251014e188438786151bf10bbe1ee81ad11ba563460682510ad20bbc46743738f7a0f0c63f422d845a34a411688291a8508b6414822d06e6296c3e588311906573c5a3955515410dce2cd8c8b105e20c494c929d26e6331436f8adc845b002441485a91b461c941168e29257a205a116c5a90e4a16a46d18e29257a166c2bd8373045a02d42d7937f12bd0dce2cd834306e6239405a8c8b105e34fc94c89989a972a6474e8b229a87166c2bd85af105e20c441d92990ed21f4c03986b7062e2b041ab8d4280e701cc5744d498f0e30347048c289a871e1ca898ae89a7f20c441d929d0fa6580c46e4abf895a03a2414c00907b22afc414931a8da309443684d3d87824c7c9e784829a7756349828bf69a73029c4c04d37905e20c494c876926e629e2694cb7f14da129c7884c8b8b36320e2bd85ae880b0eec2bd8404990321443c38bf698fb20bc41892990ed24dcc639c85118f130ee0478980957f00242d4871d2a92550c1de8683226619c433c85d51dce2afa61ad29115a930665d293048f430f443d04c0f812e116424c8bf58dae4d8a5f1cd1f1196327a3e3c57b102a1f1cacc455196fe0f049aa855116e92f762008b7095672bf42008ac092f712645b8474f8b32308a368c3c1014e233c99c95208d6b15fc57c429d8b322222004c74f001228920f0c365049103fe2be8b6b0b3625ec2d78831253a56d4048d291191900263a78c5b156600243a786b507b6169caf281d91dc204fc0b680b50fc2009467d8599049a0ee42be8a7f196616bc3be83d1069e20bc418883319fe1e7c3b4929d0eca1744a408719031e2be42fe86d10cde4d2c07f947f053a02440f04ab38e9e316c004874f0d6a33ec2cc857d0b5e0f6c418929d183e0efcada83f5191a0d945e446b58e9e2dac2be874f07aa1ad467d474f8e9e2aca5e0d58d13c52e46ac68b28970316645aec80304412cc6ac68be695472a8c5244aed967e3c3c5bf4ad3a60a2cfa567cadd29be290a55cd29d0ed22ae4563d58d15812ae63c393fb17ed2ace4148ab294b74a7455086df16fd22b652d88ad205e0a4c8154ab5a8e60392559c5a9095a4462551caa127f62cfa53ccadd0f0e3012536cb290f0e2a82533c9a50f0e276a532c9a91e26278a531c5990441297662394df1665296e8ce9173052240da52cc73516d5292e0c49498817b126c05e41f38c9207ca4b6c1b124e11c361e9870c844315ec805405980b2088217ec6af12d90bbe17e82ee947f0f0cabe465787ae195a2fcc3df0bf125961e78964943b021c51848e584a210fa301c60311c926069b4825107b252441df898094230eb472747a1856e1e8212fc35304bd24861d68920941f0f3c6e642218c620882503d335157128161a7905c93fb061452542a387860a8a3d6c6ad0f5927ee1e683cf166525861e683cf166124e61d585e691b30f344fb47c387963312004c7c319f61f0c004849d19d11f0e004874f8946126467647358b3617fe2be85fe8d7f15f433646b598b602fc35d466d875e179a300c3ab0f0117fe1d7878089270eb43c04419879a316a20bc57f075a179a165c34b0925002616584170012298420c8b32897719c495b4419879e15f42cd85b110761f4ca99882f25324dcc418929d18b6311c61e82cd2b8a36a49f98be70d9e0d0c4258b9a882f0b2c62843978b322dc218bc3ad25160624b0142cb862e27ec16543178afa0c5a190c419082e1cd218bc3170012573c2d8882f25324dc466c431780122d52165c57d14ee002452493a7017e2a0a06bc3cd01ad0a1e3e98676849f094c12a846482eb56345fc40af87aa0c5a04ac0a505064d6405740939d3a334a039c78718190026004807318b60f3448b8a7e80e700240398175012631842cc95c517cd024e0498a2b079a04ac04a95e50641024e1e6874f0256579404941e7875636aa06bc2b50cf2035a0bac00900e615ec0f39355025657947e7809502ea52eca998f1f186905d652e8a590bfe296a04ad5e5025615ec1cb88d9012715ec2cc900b120a20ec3e983af07d101ce0398093127215ec2cc900b10624a7404a958d156502562bd8599201620c43b486b481270ebc1e6880b0c0101ce1438a6100e6258448b4073959a15ec2cc900b10761f4c418929d0ed220bc22c81e704ba14140d383ad251650ac704885101fa03fc04992b71b523c7c3e1866d0d7e12ec12782cb0ec63f3c61e817503ba01cc0668094850f27ec143479b8f3620c24fdc3cd122d0b861d6880a850f2a0c1e6857b0b32402c521883110760ebc3b4929d0fa64a2ca1592b71b520fa407e808f0cd21b3c1708a51050e29aa49ccbe31d3a2b1a48bc3af10170d5ca5e474f8af61664805883b0fa6278c33bc3cd0ced1ad63c38be68cef0ad4726460194ae36fc52145ad87565422249c3ad1d2d002600485a90e42286409586008643242449c40bd8d1a1ad204ad29d1e1619a40f38ebb052a0f0c1038916801333646698c5114ee141419084590b3215f42d6882f10621ffc3b4929d13f6069c1dd87871c0a06e40db8901012a024c07f87190fca1c5c33686770da21d3c40580090d1e02f424949fba6de2ada190c5990afa402c4188769253a23745748f0b064219a40478d9d17711ad633a86b4872f) (ReplayFast.packedGroup 6 0xeb42bd85970b5e20c43b481b9251603f43c383e31a9232040d3882f25321214536929d0ffe00242d48def12661c64367846b0fca124c5f3872112be4d6406882cd07be0c24183838b14820aac3448817065e0cb424785070a1242b2249c5970ee10c6e5838c2d10261e1c3b4883119050b862bd82e109261d6c2cb85af105e20ec94c87b90fa61214405881b13522a845668add04a20f84068834b079605141558e9704260c6a40dc3ad0b5e20c41e1881b0f7a3f3a40dc5af10761f4c41883e906960e6a405c5970b5e20bc3dc83cd0ee20ddc1d688a115b91dc61e687808eb72c1c4408cc106960eb474b87cb1bde202a249c8ff0926165c2d788310ed21d6c1e58c7315b91d6e2d7883b0fa654cc2f383ad15a9124e440875a85c3124c170857b0b2e16bc4179299090a20d4418929d059a1dc45508acd11ce0ebc38c866926691dc62bd85970b5e20bc94c8485106a20c416683c307c616a440d87711b46239a3b8c2cd0ee22e6a433c3c304a251644734835879a17fa40dc2cd15422c643b8c35b0ca90b861668a31160e03fc5bc82e118d6239c068891285c30b8424c8d0e85c30f341704493892615ec3b885970b5e20c43b4881b105e4a64242929d0b5226ac56980d111ca246240dcc3d293a2b323b8c57b19362c1c42887691062298c68744938af60f343ad85970b5e20ec3e9953309262b523adcc9b1c822c1a2a2c6cf12650e6e94e83af12661c642f386cf0cd20d0c1cd9297154d02f600480bd0b521c841bdc545224902f605e837a8b9f1bbc5d744a7866e31e21bdc57b00120dec2538a30841f28c41078a0c894f165c2d788330e760cdc50084a707b620aca859291145e0d0c50686ef177515462cb95c486f715ec00489a9146214c441887690f0e0dec4f144a7937a26cc498875b13ed0dee4d4853110621da44288a01136e07f44e640bd801202f42a895e319c2339466c857b094e16ac418845906f65714606437ba53a4d5466e89c709720dea2a8c5cf0aa114460a286ef0a21173e2d491d48aa300242d48667289a15ec40d8835094e1dc42d58831253a297449885510b9d1dc65bc8771198120d666294df16fd206e2d480d48b9f15ec4e18b9086eb034452540d587ae035205ec375103602f45748a5919c902f600480bd0b9e083c56e45cf817a002441a80d11b4e173c1698aeb0162039241ac57b0b2e16bc4188769106a069c06f8a5f11da219a52fc20f188d23b622c84a70af6165c2d7882f0ffe23b2433c20f196d20d61ed8b0d10a2327c9498bda817b15ec2cb85af106a216c4188769105e1ffc0d78a6514b202f42ee8da70ace219c55940bd95fa0f6c56680df017a1a345608e01077e02d41fa889f065a522a52cc57b0b2e16bc533883091db1a34700848f0fca02d4283948b00624f4c6ee481b86ea15ec0048ce1160e0f6c6878599044220c43b488511035173e06883db077e09449b485cf1daa296497c92f711da08ec4ae43758af60024a268a5f0b5e0dd44188ae919ca299e94e86de86eb51345338375041e2d1a1bac57b0b5e20c43b48dad12622b3c69b8c7d06ea297461d81b894cf51345338b7f094e4a445514a678af616bc418929d0ed236b41ba89c714cb2c344289291193d297ea26857b1a4633845838b7905ce20bc41892990ed24dcc4288cc12522326a525c3df1496075252dcc93258e343252cc0d11cb2369a525c38102d6120c07249c392622cc24d2c3910ca9266666094df16f126162cb881292bf151427f493187aa36b2004c22d001229fa23fc7c908fe393248bc599126123de2bc85e685df0f3c5b5400980120bba07fc3ad0afe166c1e785af0bce292c6b140098012538c07f822d19a62dac1e78a58911f507ca6c45d191ee4c546a040ff81fe0bbe1168a2481ff0024a7180ff045b08b448b8996845b08b448b941e845b08b448b808712be278c50683ab05dd08b648b941f130a245c1168009010e169c2e8888f0b65174660685d11852308c4658bf71b6a2e3a4c2c917010e2992096c665025a11924bdc59919b1257eaf2822c922f08b42d385dd001123761a587588e6b1664110873510760f2c1a58a5e902f205c61148299062298a40bce9d15f90bbe1e5880a845b0bbc1168a4885df0bbc2cd822d0af629dc54782e710624a7425d4725811e4b3c52842ef845a00242cd8a8f05ce20c494e85a90cce1b7c521422d845a0c5c1778831253a08b40438b908c430f749d842ef8b5208b439282ef010e15ec39091250c4220ac2a3462190761f4c418929d0c422372392c22d283e20bc94c859b26e608b404387250e6b571460247258af620c494e92911a751a064e189a485df08b41778317a84a320a177c22d010e20c43b48a6d10761f4c4188769105e4a6411682ef0d6e0c5c4d442ef845a0bbc4188769010e01ca177c22d05de20c43b480870932299a177c22d0b3620c40438d3725222ae2116c725045a0bbc4bd8965122d08b611682ef12f616ca116c831253a0bbc11680090af62e441ee81ad078e094405388cf25c215a402d82750cd2032c06792bd05a2008c34089848e4b20a41778b54825b0964156411d825a047430ac0cb019e008a177c57b0b3616bc177859b105e4a649b98cc510624a742bd84bb05de20a42cd882f25324dcc65442ef8c2a0bba387c223290610fa177c22d1052)) (q (ReplayFast.packedGroup 6 0x1c3e1ee870e8eb7162472047358d9a577a392c0c90a1f143c0cc470d86c617b2359c35d0d6511f621484f883e7029c3f0847d02be07ca159c369056507061e38891014e06fc07281150c29047e08f81c085670acc08b8a3e8e17027c3d281a08df70b3c15946b59b4e03440ac815f052a0392344c2231d7e23941b186888d670b3471f4689819e032c6fe802285670944159466d8a7a0672324c5a10c2302fc45c460186a617c2234c35308d1143e08b812500450ace159850e8bbf0d8c76745a79d8632722b4c2b9172d0f9615d83e48abf0d343ac4557869a1c320f2c4b90f19078e0f181e50ec51556aa486828a1328dc0a88a3c89af12e426b44bb89721bea257c6ef2371125e2ce95c2892754fc389448f8826462c2e1918288ef160422c849708ed11be2ce8459092e481a235c3cf03520b1412f41738b4e05ca233c58d09f9106679793f287ef0a5414143778776355a1bac1fd259e241c6eb904a868b09f41234213842610e215ec3cd068a0b1415e89f8869f0d14386431b80624b6c8904299861603a2109cd310c7e502c157401f951a29fc00f8a8f042609d44c9953b011e03f41e086710b0e295c1dc958d10ee1e64ac88a6107b24eec1a18a510fda4a4c539956b14d509d652b8e9d1485084e4cb8a7f151e556410986711486298436f88771506216c24d868d0d66193453d4213aab24da41a1825107b219c400983bf14860eec36f8d8510ea023c3d9930b130209fc53581ef04ea1b5c97a41e192b20e6430840ed81da044a00fc01f151a29dc53f8a8f075e271c43d87d31d1e29840f083cf1492263c4cb41e18b0e53144cb955914ad007e00f8a8d14ee29fc5218a8f0dbe3a74437887b14ae265c94c87d31d1e29844c78a49079e294447280b515b62a0a00fca7f003e2a3453b8a4314e62a3c1e585890ce2265c6bf898f0572298200fca7f1492007c5218a8f15063a7433887eb14ae361453082510e49007e53b8a43151e2594482801e827b1bbc4a4410b827a2b440858af2827b041c0848c86817b15f405e40ff87a61bbc09e40bd81fe02f400481e11a065284418929d066e0c8c646882b19fd078605e8cd3001202f468194a110661cec0f08c8d01fe20ac67f86d5140a4a4465941e1801202f419b8d0281ff02f435a8009017a078457c83af01fe340c2cb94a1106220ec3b4929d0fa650ac4288b6b191a4adc6d58cb3059a023c1ab878107da10641358867183d078605e86b5017a0c6c1ba8cd315f25284419873b10624a743b4882f0f7237b495680fd0d9e3c8c65981450dde0d3c14c870b0426192c0f08bc886eb5284418876915f22144646431b801202f4681430987be331217fcca5085e328214bc38108de032417f872d052e0e24051848302e2558a183c79904e50c061c583f682370f1c053811a85c30d6c6f441ed86b252920f3c5e1170902be24c80ae83b71264233418f84ae188205ec2e1017a15ec0048301061207b418385970b5e20bc419883b25321d943e9848506360dd40c789e303ce28320c7c3e101a207540ed813f0ab226fc07e8357031d0dd659481e7168d0c6e2cb85af10761f4c7e78375062b301433b8c46860f28c46608c2d06960eac18d8813060d07b62bd88ff075e0c545188a0d0b2e07b218ac315075e23fc2bd831b0b2e179c1e58cb709321cd218dc88119820fa43e487d1253220542ab8b790bba343c2ca8220862b0ebc47f857b1f9e0c542cb85e6862b3f3c6608c2d193631ac16283ab060e1a741268554861315ec1848315063628c450683758b2e0d2c2d785e7105e0ddc3dc88a086370f1c053831b0b2e36b42d7883b0fa60dd408dcde1037e046c219c7e101c90dd678f8b468637029c1e38cc113320d2c6f081bf1e3e03f408d87cd095e11f2184c31511fe0c2218ac3cb1f9e259450680d121950c262bd83090b2e19b2184ca3119364d543128d1886030b8405e857b00120c0418483150636165c2d7882f10624a6494e848517820dd45c8431b946230b4409831b06eb03442ee83811b4e15642b2816b0bf610ca18dc3ab0af610243c04315860215ec18d85970b5e20bc418883b25324a743e98485062a0dd44f1867713ed0dd61c082cd166219dc5c7893306b6366c3678b870192292a18dc57b185a209c40986008613002405e82e1060215ec18485970b5e20bc418883b25324a743e9848517820c6c1ba8b9086372cc41e686772a662fda18acb290cee2cca184c301185a204c78d8d0e860f0eac2bd88270f010c062bd83c7060e165c2d7882f10624a64407848506120c544158a2f139a0b341ad81fd0602391c425431584522c6405383c71bc2177c0df83810abe046c32489ec86130c1c2bd85970b5e20bc94c848510624a74184831514023c3c51a43158ad203445764309860e15ec2cb85af10761f4c418929d0612280446c953286130c24a9983cd26aa189463343098af64d5464984bb17c50c1e518881306120c1c64d8bd50453029c1ad81fd259e412c1298315045255e2184c827081203442b44307aa661f4440a82211a1d0b8605e857b00120b841838309160e2b74560859706960f2c49c4309875a0c24298883110761da43e98dab14f10c264408cc111ba30b2183c009017a0b842bd831b0b2e16bc418929d158e02f400482e1063615ec2cb85af10621da43c389e3017a) (ReplayFast.packedGroup 6 0x22244cd4919906219545504471862611c43be8b6484e721bc43b87630f320b0c6b8827291070eec2cd86bb1ac616bc40180ec8fa30eec3be474d8ae628722e8c9d51112284a254c0a116d502a620b83430151067e0948537033d128605f8c2287db1aec05f8cd885cf15f41ea859b0d7616bc6b180bf10622b844a78769077603b20ecd29d1235035e1dc95cf0ef902de3c082e70142076406b80b707da34542cd937125321d7a1f6c2b90d9502de3c080b70afa12a205bc78107aa166c1f684a10afe358c35d85af00a602dc418929d129e4afc01744a987aa1aec05f8cd689432b841f6d3710942575a173c0a10f02076406b8b5516fe0ae41e683ed075a0fac3e8881505ce16ca1f6ca990b324b4a173c4a109522d6206bc74d0b36035c48f8573017a29f45438a7505ce0ae441d87d307da0d34526822914e1035e3a685a912321c9c2e886832266220c61580d71a01174660485d119bd24662cd891900120484ad1857d014602743d285af033220ec1a187d327e524662cd800902421224ad1857d014602743d285af033220c41b4929d17051d360aa89190ae620ac5aa82b9079a291c3a68b72923f15cc004491992320ae415a8b2692332d4c15b8b1e83b328c404381d88f03098c61e40a9878602a446244d582421354ad141038afe0f3c2cd882f10624a643b486b7039e4a2ca15810f020600ca248c3670b52246429e943a84c71e0424880a11666098c48f836729f21c9429b92aa923f166ca7c872512322b341dd877d18cd24661b381212a4222fe0cc809d01461e92131c491117e02843c08491139e2ccc48c8367077a247c1dc859b035215f42d788310ed24a7432a81b90e320b0c166826313ce0f4c399491f8626267248cc9cf0b360ee43be89f0892302845998491075e166c1e7875f25321adc0e7877d0afa06a43c081850b5e1afc4188343069a1da494e8e9501da24cc3678acd078a0484abb84891885124648f80a10f022ccc2cd857d030a16bc4188769253a124456283bb255a32ec3678c4b12320f0c9428c3f07a6358c07686ba92332f7c74e8c4889231224248857313d103b602980ed036d23de1d588f6917f021c9488724910f0ebc3be4491965a166c24846cb8afa5412248cc4b26ce1df20ecc5a911f23682050c0a103b2124461e8e3318a112460ec8780853b178c74641d9853a0764050849118fe3bf45d3449183b20a7e5fb8c930802323210cc219053d11be3778c7888071b2c16a429d83b2100a14dc8bf031a062c82441899eae3e8c0c48f5084eb126474341f395c22adc14e8ae283b302840f989191c6609d40ec8ce10dee33644bd80fb15d20a6c24e8cc8853715fc2d5882f0ffe334c65486ef0b523324217846f09220a6c390917d263a490a0ecc1d92bba0e441c38887177124660f980a11c662862489c6ef141905d60ba8ca2921b1b5455649078d1a336247fc0bd14ed07ce05080bd03e629da2ffccbb14dd07ce1ed929314a1046e1a685fe8143046c05088ff120e07cc6494907992632345d388d114c6325c41d87d30e1a555463c48ff8236100e05e8a6a83e7166456a8c8d022a1264ae28bf6822b100c4168891022a15740f9411b8142046c47f878101f62b3247fc78104ea3f3c392816303b2049463081990b320d0c20b47258dee00c462386ef18d50e6e217922c83fb0d2c623411b8142046c13a80fb07c616a40fe8add069a0e6c58386f70dde1c848f2836915610e6e07d81d92bba0e441c38887156107f607d87250dee00c43a78dbf0f361bdc018857f079a07f42cb86ef29420e6c41841fd99822f541a681fc8f3730b43778c048e9f340c3778cb28e4b0f340ec816311fe04940cc8343082e16643a78dbf19f509d6af0835d02c20e04392411b84ea046c2be80bd148600245448a510f36528213ac0bd04ea290c4158a7f150623445424275836a09d453f49058b322bf20fec1fd142123fe1e181d92bba02941038ed681f74accad180a3013a03ea47ec1d9024a22360b1819a814302844fb4781817a29822ffc6ef1c31028650087810bfe22340508369139922360438a310b2e0f3444645ff8bfe4acc2ac92a911f91cf615a89dc8bff0f3439e82b5131a17fc4ed473d8afa1cf44158a27132a17fe2cc85fe91fb278c50688fd144922362ff89968f030ebca5a83cd11fe28741e18597111a28742cb83c3075e52d446286bf10620d0c3c048ff87c623e41d783cd07d61f2c94e88fe911b1df4a5088310d7e4a741a1834d126622341cd86cf250a269a47fcbc114491e064468781130d0dee2d4837a8153223441840a18242568c05480a105120662476c57f1219239e29b89828f770b141e891d70f7523761ea95568f7f376c3df905c91b3571c09184d48ecf0f3c9af87c90f964a640e78767039922e61e7858b298902e605c8053005d22862c184ba8e630e243984897801e002c0c148819f523f0a433c043085121460069318906b32548f14833814a2b2a2b4cbb50ad22f5a371c2d30dc5206e127857482cb068417d819a82b705940ad8294883b175c97b8b8483b3577c16787e081f70a242ad855903b2075c1c880cd0fc2107407d48178a6e12f439a4813819657a2406c24d0ec5202e1db95aa8f2b0adc3ca478d9b7a31ba3bac3cb10191d064748741112d1dc60e692990f92534a3b2c3570ee9))) (q (q (ReplayFast.packedGroup 6 0xd74166807b0b2e246c2e888550d9e37fa049c2d7022615f4014826307aa01ec05b85970a0a16a42d78d63106204fc0a8880f012603f409094f909ae2b5a029c0530af203fc504405387aa165c6b185af00a6054441d8287140501ee16b8029016e028403d853110621da40aa810385ae00a40508b2880f70b5c089807b0afe00a405b853110621da4a2280fd0b52141413183d51ac604fc049883b0fa619dc1f6409386ce19b203dc2d70052098c1ea857f09421aea029c3d51ac605444e9402980f6044c029802909122a84089818f0206035c049807b00523a7458a41038126040c03d8029021d063e03d80291379040e03d810281270fe403dc11300a601ec0c7809301ae044c2448ab08127044c0298489031e024c1e7859b128e1afa0c7c18f01260eb42bf83cf05ae044c02981a90996061423f81e31105063e049857f05160b5c08981850089024e08980530912567c049819f0afa063c55b8ae5294220c494e958d15bd063e049857d0b36063c2d78e9d0226014cacf83bb0afa067c166835d1bf620c43b4929d0e324d2c6658ccf268e363466340938226014c244959f15d20b5c089959f00a6024c10141c990de21e494c873f0391080e2bf84cb030a2fe448083d3110507663b480ec83930734076d2990352073c0f180ec81af0da416682231d7e37ec10180230196095c21f40d3878a0da4069805b294901ee2d4888e80a701ec0298029022616a406b83e303b20a3c20393e1059e51340e442cf80f600a406b83e30226014c0ec828f0b52101c9f095a3059e120c06780e9092a16cc418929d12c616640e441d9805201ec06b81d911ae12a20ecc3e303b220c213acb25163a26ba069c369078a0b3475f80d31bf6366c01140d780f600a4089959f01ad01ee089805300f60a3c95985770b3616a42038405079e133c13a8bad294220c494e8323175509d61e78113256615dc2cd8275099e044c95985770b5e20c441d929d0fa616b41c844cf822622fc22fc3430d7d10162cd811300a64acc2bb85af10624a74acf8404880f04841b488bf1b2101ee4e68db500f609862d487210a7a449203dc57d139a098422f859b0b5e044c03d83ab080e283222fc59b139a36d42e8426184c227346da8c0c876f279460f439186463092187c32317fd0a3e1ae84d484c3166c4438c28831f063c60641b98ed205563c38b6a821f25945a3855f16d5040e01481132b3e2d5203dc3dd0a81014e014815500a62c94014839100521f44548405382aa141a022c3cf0776166c0d485af26fe358c41880530ed24a7474a81b7037203b438b87190206043c03d85fd099e01140178793109a117c22c867a82ab0554014826116ea2e2441883971a590986089959f02aa00a406b41558afa044c0aa959f0772166c130877d15c509862cd85af10624a741dc8719290220bc94c81a9079e1b9c9bf86bf0d6e098405a813f121a1d8c147830f0a110556089959f0afa0edc2cd85af10621da494e8719269605522a5cb5d0f0d0fae4b283ea8a83088c74c450f8b3616bc41881a907761df474a888287f300a4594418f87b2044c1b383bd0b52063c1fc45098daa2b5a283c59b0d0112465a68889163d121e39091da83932c4c58b8b0f16220f2c47b418f9cda1c8207dc59b072d034e0d9818e818b034455f40298226034caa683e12bba1bdc0188da7130a034407d849103920a2c2d487211ee6409c07280e9011e12542be85b110621da44e08b07224a012c7138185032610ec82b910b0052141c03887e50e86121c06240d382261424166816106ba37ecaf080d30a1d14261f081132bba083a039c07319a512461f092e50225101660694a719b908be117890e81af2c7c06b8b4c872316645914317862e2a221bdd399260d0a6e3388f30844b08940354273a686518a0c4c29b0311044e139850502260dea18bc5050dee4f4401842c3a5221c82089c96705ae044c05e8db514a10a3e1ad8ece833b21c40ce82ae84e70024139419d85564be497b863f0e8d052612883c31199044e0899291017a02dc2828781014205f452483d50afa0a3c0a484cb03390a3e28285a910561504842815114e506760ce827582a2358a07fc9d702a24a6441794a10a9603fa0cec8a9147a15f44414149829215f46b188310a12054494e85fe8293165c46241138f0202dc05e88ff014229240898597075e1df45424113875e15f426581a9079a165c6ff94a10d7e1b2c9bf8d630d9e20c41a182b5051e02ec0a487691d2a1ccc08982c31aca28ec4258a38816f067405b83bd01420c5c13a83670e9a22f4a2683f507222c1c32a9388862f067405b8275146230b418b8b071d3a340a18bc313092109d60ce8273817a2a22116c39716ea09d45b8419d816e067411683670af61e04050831707aa09cc45f80af0b3608b457e83bb080a1df494c8d0d039a14dc09489ea8d03247c560427381421e0418b8273010e15ec057868084e7021c3c080a1062e15ec05789db0f02028418b822d2b46023c043812107aa06a41b383bd049a2f041dc867904e50c5e1168367077a0c5c45f92e507222dc448c8a62862f021c18b8831253a2e42254d4250b5d067605b800906ce1e0425483d5144a22fc2be89330a6e04a40ce813f1ac524ce2cd8af90fa233fa48fc7d11851246e48d89a6917f048445f95a29237) (ReplayFast.packedGroup 6 0x15f41c883150b360b3a18ac31516910e46000811f00522d2c63d8ccd0b360ec43be4315ab1a21dc3fc8879102a19e41c884a32b8a1f1c2cd808f2b8e2d32173c6d906921efa101c5970b362d3a000c3f9062a0b9c00083cb04060f421e5c31500020f2a1fcc315000227621e8ca6313b50f2e01489d0862b0b9c00080731c1600a41d783cf0b361df43af8bef25321adc09f83d117e203fc5f486bf06862362173c001050d05860b492ae80030c540b0800084c3073c05a80e882c3166c17340078c2a03a2000c073062a0984282811f030a00a40b0958d10f221ec40a87d314c61a741fc83d10d0e2db436a83cb211a3dbc0008749000d0fe60b48b4287db07ac5b643d1824614dc0cd43cb894616ca0b0d58d10f220540b04397904656321c8c4a30af6104c46a855308e90c561308073062a00a408f8b6b0b360eac705877d190d0c56091888b289600fc48a430f8d8e0a7a173d58d10f2205446242bda51a180214fc3cb29650986130811f00e6048ca25829f289a00a42be82bd059f1ce4ac642bd9c16323214fc08f16d6563433c88770ff221845b842759a1a1b7464941dd9dde361a0e9c579072e074a0dcc53725bd04f61ea8c5080e704f40398cd3170233620c7c8e314c502be2bd80ae80f715f4014818f00f6352c6858a6280f72d5c48b807b2929063e14f8a9282c32cdc5318b38827b05840c7813d00522fdc2bf859b0b5e20c43b481dc831f05840c7857b15f1063e0c7827482c3047c2be81b902c10a7e58d8e9d166d06e61cb85af106206e4594413d879e166c09e4287823e2ca2131c3d5017e12744a042219792177c6594203879e238a0eec7871919063e1e7859b11bd0586550811f823e05840c78a310a6e12f43d48a19005228041a982030d9a0772101c9110f521a144d48a19141a0f2c20b418f8406047cae3808f02c2278c5128bc110ee19e43fc818e8407080c0b0941e840705844f18597040605842bf935d1449080e0b089a883b700a45fb41b786921bbc43f419f88b22fd20bad5750f91058608f881702c2067c0ba819f02c2047c40b8271036e55344c2882708be17b20dbccaf18023a7456c419f833e0cdc050419f82c200a4aa684a682c3067c08f881704e200a45838161185a340c6078d0e833f067c08180a0833f034401480e9092a067c2a8810317ed067e0818c8c82eb330467083610bd9058605094e3193504f61a98416823f047c517811f027a05d408f81611461063e5158861144905862cb941f03d20566014829e827b0f8c08f80290b52063c34387210db244ea08fc26302c204f4115811f185a343c2008d02823f047c0508159033e33640819493196d067e08f88cb014105666698c1f19f6040ca49815882c3098c09e811f0142067c0b08c22833f067c09e811f01420ad41e6857901b5067e09e811f0456067c62e88d118ad067e63081db18b505864658c1e82b31004659411f8bba369c06885590aca057c0ac84830bf6047c011410f8db2043a09ec161027a28ba0bac7a9143105860b0813d005205d43b48831122234b20c7c029140105d67528a0082c326a409ec1750142063c2bf83b3033e4aa40b08595027a0d842d788310ed206dc07e8198827b067c9548595031e05d409e8c671852337415a83cd11d9067e0c78175027a067c3d480a10766069c6338c291a3232f41628203105e14c2101ccbd07a220320cfccdd0142069c6338c29057a32f20c7c13d160105d609e80291d8203444c28b010afe325c07480e5092a023c2d88803114d04f62bc813d014205d475287690f9620c40cf818f0f522614696419f9b0e02842bc8203033e4aa42ca85ae84075794050869d0629067e34e8c450cee300209ec5791d8203444c2813d0442067c10180e91d4a1254aec4221827a3b044c2954d01a215e40c782cf050e0b9c75287690f9620c434e822119690b9e0148bf10a96323a167cd03050f15e46c388310ed250bc072413d81a204f213ac02915a9098e67f8c2908023432101c7a90052326a0cfc1e5033d07ce25c85f4833f1ea44c280a11b4e0344aa6813f01d212542d5882f103222ec014846e831f00a46698c0d18fe438c4bd8cd90ed2126441885aa82eb2acc57c41558dde2b7209ec9050afa03a40728495011e16ac41887f515f22bf423b8af0821f0d2482e4103869204f2076c2c506921d02049c367277501ee251849d16c5014e44b9473265602c2014c053012603b416b8029014201ec2be80b704c65284418883b0ed21f4c33b8103152a2d2a081c2d70052028403d8aa105ae044c1b383bd005202dc2be94a11062269497240ed80f6040a049c489022501ee2be80530226122416b8029016e165c2d7883b0fa620c43b4826307aa358c41786bb017e01ec02984cb0226061404983d505ae044c0c28abb077603b2049c67705cd01ee2be82d702260d9c029802904c60f540948d63027e0662029c2d7005202dc2cb80a104c6044c03d805311ae16bc41d87d30126043c24883cd26be19dc4d6828f04e9043e16b80290142044c05b859700f6014c04988d70b5e20c494e8b9108e1024e54d88891521014e2be805301260b5c014826307aa01ec05b8597022616bc6b188311076054494e87d3021e0a3c0ba8677061d043e087867703e5043e55e8323156d014e16b81130052098c05b809300a6)) (q (ReplayFast.packedGroup 6 0xd4c28286f7122626f470c83e1145e28ac29d818f1b92287a137c26b014207741e7859f06a60ea418f89af141e32f409f81230a76066a135c1dd03a6141413241dd9432028457b89bd03ba381a132c6f70061043e087955b053d098e2cf81a9114108b60008bd883e300045be41eb800230c20f4cc97023631e2030c0a12b7a018450040ff8002285407f8a2c82bf000464e4115800220ac51640ff8002046c50540bd800226ec4788a0a80c303fc03080a1017a04540918c6680c303fc0af8061017a028457b811501fa048c39e81ea835753c43398671182d057e05e80a10a3a03fc08a812319b903fe05e80a101fe04562c785a510e622641f74061817a02842c7851d15ee169416b83c704ca4cb444883ef002a057c08a806100c606ac0f48a2e83d70ed436b830f197907a648983531c3106ae28286f70d0e248c0e9917b2152490493b819705fe0c448f040dd8002330a05ec0dd017a27ec2c781ab265a0f8c47c80bd13f6036c0eec587144906ae1a983e3145e07cc3c880fd128a23e206ec0011376000405e8b2f01ba06a41da89f311261b5c1a98a29017e4cb4ae389df011e093415a89f901b61a443e487cb0a9a19bc94c879f0ec61e5c3d881ab11ba4f9416482c704de053c34781f081bb000416b8687192a27cc516835305ce282c4e580dd14520d8c81941d1800239d2089c6730ce2301a07fc0fd03e502f64fb80bd01fe54ec07e831303e628ba07fc0bd076a285c07f8a13265a571c47c89d5011e09349f388a481ff160c50b858f260a07cc43b80fd0f3221cc1f7808f078e23e44ea824d107d02f60008a1513760c4c51682e714160f5c9ca89ca816f000463740a1800228ca043c2c506920742022c0011a2500ce0008ce28053000466a400980c6019ca4540018012044c050808700520f0c00087bd106214c2000c0090226011400089a8801300cc50080330011000605e80008013002419b8a30815f06b4090835d294a016c31040018066265c04380b70002567c5004001810e000403a8251078e02840d68a01143202bc0908dff073a016c5ca40af810e28044de862101fe2832050c001008a2872043c0bd03ba021c05780a083bb021c05080b7800201141164087806626f41318001143a02dc04383d5000228740c289a9066e07aa043c08710021e0205bc3370f01021e04380b71369021e0ee800100520cdc04341dd83ba07a4189826283d3077413183c7143207a46ff80ff0d9e4a1450641dd83ba254c4fb89a905ae02f41ea81ea83bb00245188a2104c628bc4fb800103ba361c1ea83c7140220c46b18121253a05445069493060a151450c4263817a265a0f4c3371401021e0f48990801300240438000845b0cdc50e41eb8afa143a0f4c9b10afa24c20ecc37107f9075e31d833c83ab104c1cb41d38dde32a20c7d34708c2018c0ea41158512075a081d34701f7018c07240af950607ac53d4033808a002405e8a89008a044c05e833714d500be0d387ba800700bca158003006502a61b681a280f70ae43b3407383b21f2a022c115000202a403d8045077e33a467687bd10510116054800100f61ad414581150afe01cc0c28cc916c2382c022407b815202bc00080fb299602a403d87a9195a040c67840fb815203ec057cb6118aa33b40578ce881f702a4000807b199231546748ced079a063a054c001022a15fc05486b501f6074c1df88090b5d074e05481150afe000435a80fb0b5e074c4188073030a07a41b9828b0afe01120f4cd81167d074e418929d25ae0452054c1d30f02000403d8115030a02a407d857f000216bc41881e919260d9c28641e98afe03ec2d7882f253212749b881e8815303ec2bf80a9027a143a054cb55167e27ec05441d3822a074c07d857f04d5074e08a822d0f52074a116c11504c608b46698fcf1d9508b62d487210459098e08a84a30fcd08b6af295e11a62442c7b98447089a43ec896912526b21f049b284ed27dd07a65b58001077e03ec1168b3f25ca0d9c0948d7b29ad074e0e981eb19f5074e4c284a3292904560008263014e03ac24a882d0aee04542cd85b110624a740e080e5016a25041ea95b50f0104560008263014e03ac24a932d0ae604540f48b5b03a62cd20f4c00104c6029c0758495265a15cc08a80fb167e07a41f6426395e22be41e58ab1120a00042bd82630d1253245508add15d20d341e785e701fe0ea458386fb15a9098e2bd826307972bc4000807b03d62bf21c8c35d0545098e5668afd04c62a8218ac09f04a205243d293d7251d0356aac80d4853f0ea414f40d38242034a112c0cf04490b561d48468859f34e4368413d879e04f20a4c0a5029108163c08c3880e7097403940b785ae02da101c0f9080502f60c280bc83b706c4479411f8322081203dc6b5014100060398001023e080c189807b0afa0b3c60a859b094616c4418929d260a076a03dc07b15210b3e0148bed0fee2c82143c08f092a03aa135c73925ad07de0fb90b4840701cc614826b0406166c1da877c84d701cc0ed420380e60a1a0e3d11d04d243520acc159200e09ac8014159a29a3ae48d240c785aa031a039c57d00e6166c0e3815880e7047c5ee8b6a80030004606807300022862039c073062a048ca2580a3122a00a408f8001072215f410182ce872315f45a587f718f50c560398001023e) (q (ReplayFast.packedGroup 6 0x4626421980023412100c001161107a60008d1a8393000464841c5800234920dbc0011a0d05beae381230a7611e40cd411f92f24bfa06cd13f254d006606c8f2103d23c8465580d905064d64790811f11ca03aca8885e50032286a08fc0d91e42088c08f81ff036e0a0a08fc8e51e4212c434480cf01a212b406c810d078e0efc1c7949104a24b3c33282230c2a08640e48247049208049ac816f0e62047c07b81c504425014343422189fe107a0e2c1c50b6e16f426f850082df4bb49ef816f026e03cc2c6826b09f105be31e84c702de1bca10ccf2103d318d44be86508393239479086650446544425684b10d12091c0ff93590c2a3e3c0e285b70b7a130426f84e10a01071609b816f0a8506260c3905682e3415c84881871ee503660e488eb014e239404080d902e21fa206cc22307ba0b8400081c90fda029c06c8a3100ea007c05081c51432280447789bc82ef1c7ca9d871c81b30f7411181c911d62394040817705c20f1c05380751e42236c77195e50e3e062406c8cab12b903660e488eb11ca02040bb83c704a206b4053805b01b2018c4b9832b0a66168c0504189800207241e383dd044623ac472808102ee0b840538075003e09440d68f2123a64cd414083a504820b440c4813903a3293c05041c99e42072413c8223048e545496041c99e422394111825107ba07240678011052a0b441d292f728b64cd20e4c0ab1e3a4f1426681ff036f516c3048246821b094486092e0820310bc24f921a81771b2432c409b80f600ca03ec58b075e4644a37892110ba1f243e586d30db619ac338879f03c61da46f68101021a0b6c3b1807d01361d4c394872b107a02ec15c868b043102e605c81cc82ab315467487eb19d9043e230934726a6066a076c61501c901ee000807b01da043c64c8b0306a64b5c437887b0f721f4c8c889f916ee31a4aa68da7197e07443ea410f81da01ec0878b07131e2bdc64d8e1d06a6069c41b83ab061e0ad412689f90f923ccc3c88cb8821f03b403d840919362c1c1a987591a0503b606d807b0e4203b40af8353021e55346d381d10dee47940ca927a821f00041a98c6f0a92341a076c00105fe057a06dc1e9131e2bdc03d86f70442036c087898f15ee3f3c30087cd0e761f3c42d82bb0b4a227424a80ed02aa19d41368d9319d9055665981b719d103b61a9815510fe2bc206dc98f15ee3f3c15e81c901da162c06d40ed931e0ad407642bd95ee174c29d9347058d08860f48af70dee263c2e98c9f268e0c120e5c6d70b16072a0f4c07b03d20b54188822116e22dac136c2bb0756162424d80970cea116423d87fd0fa61e7415e422186a60f3c1f281e519fe14ec1a9859f0756283c09f82bb05e602d41e783e5069e0884136431185762a841e786010f9e216c57e8af9093619d46c98af085ab07a403d8ad5167e0aec1e792d119190a3637b8dc883d307a464f407b80020a34690807b06220a3419b898f15ee20dc16a858b01b60ae463542d595920ae416a433786a62c1c96b887b0fa646445bc42d581b6161c57a428d80020c4403d828d066e0b9c96b887b0fa60b5461886b518dd0cde00082ff86a60cdc173c00116150a36188807b06a61c7c17381a725ae21bc43a887b10221f4c47482d523220bfc57b898f0ec20a3217fcb75166614ec5b88b6104260e6a173c71f05ce2bdc3b081c885cf2b04188871f00f62a842cf82e70a762bf457c8af105fe10bc566821324590b9e55083cf06a62c04173879105722b32188cd2300f62c342c592d710ea2044474831106e6000468e800117b21c340e88d5086e700041a98337a5ae21ec3e9919116f90c4658692d710ea2044474887b0fa621bc0d381e915ee263c70e828d8f720d4c1d48c67197a3f3c9c586ef051907a61a98b0d25ae21ec3e9919116fd0726580811b15b901ee64d8001193a327c56a807b15ee38740f4407b862212540e4868700f62cec59c8b37166a0c7e3388459123901ee18f807b17dd0c7e36a913b0b8644820e4c58b075e0614265853b0b1a0c7c58d8bed079e167c0e486de863f132c2c581a700f62ce459b8b350b3a19c422c83ff1d16193421787af1656104425b821309f24bf4911407b8b160ebc0c283cf0b3e155c0e486df173e24ec63a868900f630da188c71f062101ce1e7858b075a464450780730f910c462e6853b0d0e34d464b430f98c63ba4622430598f230f406f8c8519261bbc346954485ff0b543fd861084db0d4c1d4826d1666167c5078725027e4abc5cd426d86a60ea416a87c90f961f3c94c876910b60bfc2cf9371141e33ec09f826d01fa066a17fcb7108ae2d82173caa116020b9c56e868915610b2622b8d2b05a90b1e6918cf5198a3454144c6ef1b91043e1448add159a2c0415c810e85130a2416a80ed988e03b463342898f961f34407873b11d232f40db8cee84df387c4fa41dd9d6a3f5208ac9350d9e20943e2926c81ff220407f924508a2480207fc4552869034e0008687106902be0008bb481270004679407580c228c4050858f096256ea030c1dd078a018404981dd2b7a0f140308075038602bc07f40bd8f1e0f9a057c0d30d6501d60ee95bd078a01841288075015e02f408a41dd83ba28020eac58303a909ae2db857483bb077403080a12a7603f41e095af062607cc5e941dd83ba0184050826b04de) (ReplayFast.packedGroup 6 0x174caef816311fa1cd406488b3098a008c44681a100820db412394cd023e14ba0b6c2b902d905fe3268175931e3c9c06f9137005e1c7a0b6cf271b3d033635691ba805f04ac3ed8205016a0c7c0ba802f0c9a033477e81a6819b263c017864d02ea0f6c18f9293040a541c0b686e3019a1a1c06f8f27063a0772066d5070fb603340ba816d02fe03d4017864d07b6032405a8205025616940d7858d0182069c45783bf1259069e5788ced182a1e84656416d931e037c017864d07b60c7c9498205025605b40d3831d0d0e04dc1e481dd822241ca017c17507b60c7c94987db016a081409581dd005e31e464987a115a900be01787a902ea081413a8add1dce29ca13ac1dd005e0ec4095824d056e0f6c18f92930dae22940d3886f0d0e3a2479941dd805e07740ba83db063e4a4c1028ac1180a2fdc0d383490fe630a2017c1dd02ea0f6c18f9293040a00bc5608c0517ee1e6c1a486d70f4e4b5a017c12b040a541c09f83db063e4a4c0ba81dd005e1f6c05a8275160e1e846604275863e263c0ba80df02560814a83813f07b64a4c0ee802f0d1a0adc3ed91af1446464c37b91b9085e07f63778cac805f343c65b8afd1926308c3778349005d07760ba83db063e1f6c06695070b4a06bc1df8efd07ea05b419381dd0b1a03041d2824f115d07761ed831f25263be40b68efd003e09d40d783bf2a0e1f6c06683f5064e35f4064846502ea0b4c37b898f01be04ac2d2818f0182109c2a183a5115e1704075827703fa1d3c0ee849b249109d652d8d0e83bb1a1c34685f704ea07720fed13103961a343388cfa839746e4357925c82db3bf41ed92930fb6032406682052a0e05b421e81a703fe04dc23d41a7818207f20bac31f06be0ff43ed80c90bf2169495481750c961934125803d008229ec0d380ea82eb0c7c0a983bf0b4a4aa41ed929302ea29ec60a8943190905d609583db063e4a4c2d292a902a60efc1af83fd079257940c7898f01be0814218849f02ea326c6168b07056e072a218ca831926250c61143c98d1a17dc4638c93093a308a18fc98f02560c7c06f865922520dde3268bc2863f1a345e641d99cee0762165c03f01d508ae9ad895a808f038c023952304820ff40d3c5c3030105d621781010b86489a095c12b02ea03040d381fd8b1a1f6c06480cd0b4a06bcaf284bd0aea119430e85e90bc21bd445a41a782561f6c05a8205131e31846358c550b3a127c2178acd18b61b7c22c933682eb04ac10283db0456263c00f843103fa05d42c18c5b159a311c22c86df034e5794437849718d507f66338347187a4a4c5cd4175931e319a095c98f0256319c4c78c610456007c4c78c5b08b207f44c78c6b18aa10bc24f864d02ea0f240c794ab21fe0a262e1910a82eb0a241ab81fd131e31ac62a842f093e16740ba8acd075a1c941f483df0f921d7496a417586ae263caac829710562f9c6238c3d0be205140ba41fd851208ac095801f131e07f429a8c6683fb263caf28c47131e07f46338c5b0b1a12f44848acd059616241bb87ca83fb4fe4633412b8456263c530812b0512263c18f848f2bca3f3c2548fcf03fa2b0a095c31f091e57944c7812b188e0d1c61e448f931e31aa1bcc3ad06f10c7e18f8431931e318218fc4b905120c7c218822b003e132c4c78c5508261dac566955910ca2f9c15d848e886308ac18f801f08b2126c2c0898f0b3a12e41448431159a556433887050d063bd2218c1a708623822254c34b12062b3218fc98f18b50a264c78c5084570a244c78c61095208ac5668c5b063e3152254c98f0512174c62a8c6118b631ac2658af7082610bc9a38c6b188e1bdc32686ef24664d948f84289931e12a463385d315ee263c29d8817268e1bdc6238c61051231aa254c98f18a90c7e252831e83fb07f448144a78dae1b545f744a1a58a3c2a24ec64d12850ede1db84998ce619e4684443f828605145a241b1887e12640d8838d035e1854067800502a600ec71d84a3003d10fe24c81b1071a06b40d783d9094218540678025000a0fd401d803f01c6007c251817b087e38ec1ac89fd0ac215bc27d8535093910fe0098dc31a5e372c6e286af087d128e6dd8d33030e3762250c98b13c2004a24ec65908be385a24cc49906d619649c98bda89330f641c683f489232e9438942058a3a47520e4d293045906368728f6b031a414205fc1c9073a02fc1024483883e44ea23bc2bd065504860308121146205a40cc42bd86ae00ca057c0af05c20aec15e407f87860e94492807f014a11da23fd10b1ee6111c87d42fd84b6526a136c2fd12de1aa4358927c84d709ac338826c88f70a54011828326b6011a23bc3891ba110fe228843e845f0f74378822e88eb0eb46b340018002169a238c0011da511be000878c88d300042b4401f8002007a22fc001121510fe00084aa883f000464a441780024d02204c00123b1101e0008868880b000452244018002294a1ffc00112fd0fe60008cf687db000463b43e5800232c21e8c0011a390f2e0008a9c878b00045b3439d80022cf21cdc00116a10e5e0008b7a86e70004668434f80022fca19bc00119110cae0008a8c86230004545430f8002306a182c001185d0bfe0008ba285e700045cb42e180022e2a16dc001179d0b560008bc4857b00045eb427980023442136c00118b109ae0008c6c8443))))) (q (q (q (ReplayFast.packedGroup 6 0x4bdc9ef912e836b4da416781b5171d054e1ec822306be054c1c5959525ee4dec12442cf85d20f6404e86e92a161fb4167834306361b5c1db937d10ea1cec1bb870686370f64a85834305d202743748d09076a1b5c2c388630e2d0ba694882e90fda2e9a174cc3525220ba4948831b04a22fda18dc09d06360cbc1ec82ab03620ab431e832925222fdc34983bf1af90c6e948936917ee0ba674e8c8c84c30d3cac68336813b0274948831d06be0d8400f8ee7174d05de8d686a1235d04e6773801e823b170c2aa40a3836203a204ec31d06be2ac404e8327063a0d7c94882cf02ee1a0c0518c9f0dae04741db8138823b047407440a381461b5c1da8323064e0c740bb80fd06be0b3c04e898f06862c641db871510de21d494c87b305d20df45e685a104c104e6343912e81470c8c4c9808f063a0d7c16792910baa028c43b87f9191a161c7988c9281470c741af82cf25223234ac68bf6813b0c741b08323064e0304a9285bb0b82136c2e183f306be0d0c9488339035a264c0bb809d0146038c192825908ca15d4079813909ce0c6a19ccaa515522aac36b864d0ce2161c2484327863a0d7c6ae8ab086470c741af822c86433b9c202431da7760e241df831c863f0c7c3398842863f54e4684431d87ba0ce41118bdb07ba0ce41118b8f07ba0ce4111950b036b2ac45e481b517990c461ee9560860b0c1471c43098c5a51aa183c60703f10c16442804325410b667f3869f1fd9058e0b189570d421a9493f42c98b7a145215ed4750b910ad68e291cb088e3e82146c535116a0ccca9e428580660f3405b4279858a1e5213ac723040b11c406f820483c30f0c0f08282840f0f0c419820703c3078413f41b58b16025c0da41a5a266069489d4263952e121457a425fa14a3f840c3906c8433170c896414f829e3392100c55b295d067e0cf92c911c23e920f9d0891ed6061c82841e9806207962e78bd483bb117c93741058cb204120ead04f1ece061c84241b58ce23e3436f40bd817a345a0cfd2c9033e11442218fb8833f3eac22591ea82c74a1c94186ab24bd053e4838c50828b1f84952411b873e206a084c92b2b75041622f912c811b094c04f808d08c60a12069cae701a62c1206dc4bd02f24ffc99781db09f6176421440d381a2007c05e80d301b60804138839681b7034c05e83e30a76036c13893551056571c5b793e916d22c9c64f808f092a067a06dc0bd0a76034c2828a9f15f62bdc2e98cc5268e053c57740bd820a2c3468f80bd01b62a3c084876481b702f40f28c9f11e2036c6628c7101ae2f6a06dc4b9017a33d42c283ad14aa1b544378875253220449b884d3082633e205eccf516fe071405e810507c6141406d8af70a0a1bdc2e993471a2a10bc662834d0dde47341b48bda817b07145bf8d1f151e02f41bc813f028a0c2449b4105838a04140da80d1003e347c25c81b501a2040464f955902c62bdc08d8cc482c72c9c5af81d516d1053e377828c820b06d4069c0d1161a034c0808c9f06a6007c082816f198a1bbc9734105aab20ebc64f83530d06163c343810503e6046c1318e1901fa3314374887307de11e41c4838706760d8c5e384591795041636b835319fa309c0d5846b23be33141b18bd0820356f400f40d38b3e06a41008311075e034c95984890aee08640f484bb08b209e2069c3af07c61c9c1ff8c9f06a61b5c08081e901a61a1c25c81f31c32160c191810504c649e437586ed10ea065440882192156134c22e845b029e0c82080c3af079e06a49aa81232b8e08642038683060a41c4047958d04be21dc1c182d9060d034605e8d6116fd02f651a83e30e3e0d5c05e81850a0a0f8c0688101198a1bbc93d91e506de2c3441585428203141458681011da1034628286f707be24dc2208331239e476c0688101852e150a068cafb085e2bba05ec0bd030a14141f1820103d20af4393882b052e327c662836f0dae034205ec1c5017a2c343f792c7193d02f64c784b9198a1f0c5868c712ab230cc1d582b5069634542ce80bd0a21034637791e50d82478a062c29512f90026062871d01be11bc068811f1df20ff48dd8009247e0404941878b250e058c120915304d207aa0b1c1d305e504062268fec801300249a293511b8e4a0c356928681a3034423781dc81a3047c1f080d104ea4bdc97c816304a237e439184ad0202496c13bc671036d058e3918163023d09d6391811f2a82058a102d1bb031f063c0f541dd81be07720c7c2b705760882064c0c9031e081406280de840b032410280c508dd081606481dd8e4644da0c7c0c9023e0f6c3d4818f095a040407580e901a211bc06f921b1f8e111c22691f929c2493a0e9c2b705c1058e2038683095a496c080c49f094a0fe2064c0c90a722bdc08f8163025614ec2e9898f01be4d1c0e985390dee0ae40808cc11a1e115c164885f19361f4cade8b07075a2252080c4af196e10bc08085c3247d074e3469417035e046c68640c9805e058c09582b915ee263c06486f703a6505c73881ae83a7263c06f91a6835f1a3465b41a79d5a3e4a0bfcf93231e11348d14163805e03242e98af7005e04ac4c7811f120e037c0bf934702c614ec37b8175250248f49b29213088e3faa0bac1d319c1032629c80c882c700bc57b85d3268e047c66c86f719c2074c6e4411f82ea024a064d5e5131e) (ReplayFast.packedGroup 6 0x1964051c64f1f1d014e1ec804704a2014c97483bf2b3e027420e80db00f214ec2c680c10cb2028c9c983a50c460dfc36280cb019e255206dc8a30609014e023936904a20efc2c6803d07b2027406080530a6a4fe425e84db0c9e13ec27c82fb01e24bf48ad407984e60672029c98f02fa09442c680c1062e2d0467a8dd920f60e9402990830b86193c0ea82ed01e20dfc27c40538d5e1ac43549089210e474c8454047931e0274023825900a64fe403c817d01b60c5c5a0908320f633d435786b12112147c84340db81b6014c9fc809d131e01e40be804704b20e6407480eb054e084c076819f09de00fcab1861481db4fe4109817d0a3e0c5c07681cb031a04cc86990d108963d720c6d113220a112c7b641338d521a8c88840ed9ea6420c225908081b701e402993f907b2011c1c583f504b2263c04e80e9054a0a9c10980ed18be036c32c40ed82fa0c5c88f8b4120f2420c83d886d2101036e9fc821318be090428f82d90dee00c40e3879a81471bdc163407980a64fe4023838b0a7656bc109865918be2f0a029c04704ae09641d0839f0716163401e898f013a170c2dd84650aea130425e8053038601e444b8127033501e605880ec80a71634023839f007a16ec1d0825904ae11942ba84bd042602741ec86830b860e2c1fa898f07c6007c0be80530cb20dc417b83a1073e075427a819480a71634023839f007a16ec1d0825904ae11942ba84bd013a263c0be801f04261bdc26086830b8636d41128d3d004600c40ea9377007604ca023c58d007a0f644c7809d00a6011c2e185bb018201e400f80a31b6a07542c6817d2542036c14e850312d1028e00f81d502fa396406780da80f300f406085bb0b86263c04e83d92b3e01e40cd81a31cb20fcc0d880cf074a0ba407a828d030501e61b581a2808f014c2c6803d07b2028c023959f0a76227410084fd09f6159c30b86c5074a0fcc0d1404780a654ec023801d001e38ba023d3f9013a263c0be805301460f6401e86830b1a0f8c0238db5036a06341f980e904e61854075803f018201e497e83a5080614020c6c98f02fa007c341818d17420d542ea41cb887e348a0dad50f000d011e051809d07b2107402382eb0415011e02380ea823b1a0c6ea4047a7f202744c7817d07b21a0c1f18047046e09cc30a803f0cb201e2088d13103961a8c35091a080f3067c088831680a7014c03c80cf01c901e602983d9007a1a0c4c7809d07c601e400f932f023a107410680eb131e170c2dd82e90cb2219ca9e81959f1e044208ec05307b2027403c898f265e00f4341811d008203ac2e185bb05d254f437b8031026737543cd411d9b6a163402980e50196001401e861501e603ac2e185bb018215d423285e90bb21b84167411196820ac484440798232049c076405387b2263c04e803b008e34f4058801d019657a411b8db502660dac29d81a125ee4be402986e10609011e1ec80cf28e60aac41583c12a16070cacd403d813a0f6498d954907fa0fec1c5803d06d6011c03c8119024e185455a823680f355241ec83fd07f600f4023868306d6196473b903f07164c6c04e872f26a601e417486271baa2b045f58c1111622fea023c3fd07b20fec01e838b06d639dc04e80471cb2065406782e90cb20444313811d0d0e18bc890411d8b1a527c8064111931e04445278897083a10a2023c3fd07b20fec01e838b06d6027432c819b0a7214ec10980470c4e044620e8424808f00f429d83fd06d60f6404e8e7726362ef45ce8aa911622ea201ec3d907f60e2c04e81d92abe00f41749549036a04741c7838d1cee0ff498d898f008e05f49ff8179149e007405880e50222189c4a54111949e08fc09682c929fa04448274047aa920f6401e8683003e02740ec811d07f60e2c1c483fd03aa16f42db8219047e011c15682ab0c2a1994ab1896d0a85086608e821885d34d0c9a2421983aa136c0f982e90431011e0da809d07b2076408e83fb071639dc1fe9549047e011c15542e98d5a190201ec1b507b20fec04e81d92abe047473b954926360f8c01e935105d216342e5856325fa1402174c47f12950b6685a8f59089642ca01ec0eb01d2032c058803d131e4ffc00f82472816067c34181f305622d04527894a856341fc83d90770f5a421a0dac1b5013a0f6408e83fb07160e244c78429084e293c0be95630c2a4bdc15841b5813a0f640ec811d07f60e3c1c683fd2a92263c00693ff007e03ac07284db003e1a0c0ea85bd0b6e0b6452784dd042615d4332812d047e097c0da8b4121210b6604e83d903b200fc075811d131e4ffc00f95490d06136c0728e770f6e4c6c9b282472a36502c12f894b036b0b642269081030e413208ec1b502390b3e43384f8836b0f6498d8e77026e13c4892411d813a0f640ec931b1cee04dc527858d07f60e3c1c6838b07fa552416781b50b96172410994e5023a0ba406580e3025a08ec11f8dd50bca3052174c2b1081a0392167c3d9263639dc09b858d07f60e2c2b182cf056203a407285b700764bdc23e42cfa24a0f6498d8e77026e16dc27783d9263639dc09b8a4f07f60e2c139809d131e293c0be90912216446418b90fb08862d020dac13709c22a020a9c5db2ac902760a98bdb059e0ba404e835f06c2007c7738ab0813b0ba436b83d9013a4a449b483f50d060edc1c581b52b2a)) (q (ReplayFast.packedGroup 6 0xb9c86f8151031d017e792805f0cb2117c8ee91b108ee11a41c880ae80bf0d641ad805e80a7163c2c8805325220dbc1ad85470e4219640ee436f8b1e4a4402984770b1e164494880530a8e121a1a6d3c90a510d2e0af8151045900a636f886f0ffe192401440a381c625f2004c009014607c21a4c0a711910cee6e98374867308348d14333a31646541478f9a865f3f3414792208653093415b8820864f3e4c1479182864b460c146918e86474a84a1b846686434bdc215406180c228c2136c36b04da267a18ecfb104fe3efa18dd1fd243e0a3c7e54317a21e0af487743099f7a09fc7e4426d849621c413643058dde3312181cd3101d10bde4248ac085db3f74928829d24610bae3398c2285d325a49a242d98b1e0184a348a30859f079c10686b8859314e403d42c7925651a202cc65d00b106562c68be080e715740ca406f80de01ca15ec45300e50ad624f80728563114403942a7889e01ca152c41500e501b6036807285471134039429d889601ca14dc44900e50a3e2238072851b1114039427f888601ca139c45500e5046e1d0811a821314e40844053851e014a138c587053508aea7f822a80f70f8c03d405580aa0c22017c02f001104ae0958008834f0294385417f80e6069c9b2817e84db53ac0804265976e19c45d84259803e14ec9b2423b847628d212bc5a3057905de136896f02ee25bc35286ab236508ee515868d13ed08de30a82ae833b068c0c0801e81ef4ee40ce40f381e603dc0ba419d80e6194421c8f8e82eb066c0ce414f81be053c0ba927484333074232808901c90836326807284170a543194203944603a20fece9f00e5067e0cf807283db0d8c32c40ff81fe01ca0f3c4a500e502f605e8cda83b3435c86c86a121a5072e2608500838f189c03941c39a8a01ca0dac9131461067e15a8f9f1f3a112c8e1416d98be01ca0aac98f025b00240e2411f8bca01ca080c19f00e503d67c780728127104c039c1011992024c07a81cb00e64fe408f84b081eb070c0ec816d15e2211c642815514f6071c09680930b1a07640b68af11bda03f403980f50a6a12f4274412d83b205b4578812d01fa37b2096c12d195a024c0aa816d15e24a8436792ad14f606d443741d98ede21ec0b68af119ea1b7c67441cb8386071e0b6841b15e1047e08f84da8387055453d41b5a5322d84ad3937282ab05543d4807282ab33a40b68af11d3a04345b08c1519ea287c023815482db33d4049816d036a33a42c381c30e263c3c36786d500e632143ab8cee8387161c4c9808f10ee1fe47988cec836b19c467441b1a1be1ab4896416d9992040667a810102da3152080cce9036a040474e8af0820306c40498ce90b0e381c0808c848363024c0d88b60836b06d450f8c1516c2024caac8af101820f3c7658c85078610641a1834d054632b205cc5a1079e02e44fa41b5812606c64c78a1e82a30d6c181414187c6205c138807a81f349e493786ff24f501ce0398a7b19e2054457880f9199211d45b08a1f023e33d207cc15115e233c40398a7b02823214083835501f22d840a18dde81f301cc53d8141190a0d540a88af1020e024c07c950682834a44096407380e6024c0968af716c233d450f94cb013a305462a877919d901ce664809319e20544578812d15ee2d841e78ecb00e632145e183430606050467a4151825a054466487ed178505466788bc30126163c0a88a7b256606c41b18c8506a617ba0a8c0931ac22d843f78c850c4a33bc14b8a1e80e70ebc04983cf2536167c4d78a7b141e33bc0a88cad03622bc47658072836305bc030410182020f3c41589af19dd04061ab8100833b075400f41958aca17220c6d4eb2909050645c8c14826b10a4a948426826703a4050412d84ca07f46784121873a0c841e5410d8e3a29a411641058dae057a07cc13f1bbd03d61de81ec81db1b5c64f407f8a72066a008c01100fd036e1dd88d307cd022e04583a48147050406e40799c3e1dd202fc7270209014e1ae8120808f0f641df825126d2011c029827f04760434156405381820f6404e803d077e011c6da936906d65564003813700a6017c2ed86690026007c12883a504064c3407a8669002600f40ea85b90b7e230a029d369008e0dac00f80a52ab2001c6da813704a20efc01e898f013a0f64140933504760ab415586650362033c30a83a5266203e4029405f803e263c334867d00261c4432f86611cc2017c101805388160752023c03d0182011cacf83d9013a094420e9369077e001c4c780530362033c47a83a5040601e4051819b01ea0ccc7758182814725ac315870304fd01e606582510b7216fc2ba866503ce1192029d55904a208dc72c80e926a6170c0cd404787b20274128841d26d2556400383711ade05244c081350c2a0e5472c801f28b6128c5034007807a02741ec804726d2030403c853b0b86014c1b88d6f0292001a029c0790a6a00f42dc85c300a60304023936904a20efc2c6809d07b236d443580e90022032c13983a506fe193c2ba819f047e04b203cc04726d209441df858d131e027403c85a3097a193c27d84f905f60a7428188a3018625a41b5932e80f3163402980c1008e09441df83d9131e027403c80ed02fa036c6da822500220e941bf80a30c9e4bf427c40db80a6011c12883bf01b503b6029804704a20efc1ec92e901b7) (q (ReplayFast.packedGroup 6 0x4574147916683cf176c16e92ef036f0ef48fc40db9f4e3ed47c180db1082061e14593d88167001c0c380c10166001c70640b38bb2175c0594187832e13ac2a385bf22310166003805921a500d626881870069016686a88fb036e072c9ec94cd00b2076623891ba8397533411f938d055d06de30681b70b860cca0dbc60d0e3a0cca0b9c327231d016644d9443047e001c304860b0be6466c8cf90950e9646849c69159115a01648ce416b8e3e46aa055c187213d028e04b823f000e183c30484b1216a028c12e93351316006c3bd8699015605ac0b9938d01b505ce2ec85d729464d142d1801508ca145c2e3416b8bb2175c8cb8f91051e4634059d4a3268a54d428b40ab800e025c051897d0962175c2c7858d01564d1405680970962182c30685d712fa02ac9a283090c1e001c85a825d00361dec34c823f0c12036c9ec80b3078627fa06dc0db1f6a3e0ca568fc681b70a3c1de82dd22cd028e30784b101261834304860b0bae278405140ad9f220a3c8c640a381a6528c9a28885015a07dc4ee4097800e18242eb8097014619c40b540a3812e19c406d80a306ca030438f86091c3618342ec85d7073a528c9a2801524e61194a9840db81460d943048097000e1c9c256867124b5028e00380a3012e182406d867101a5036e05185d70531028e05186090bb2175c06d94cd02e6386c0db84ad268a535400a8465039607642e1911c83b303042d18e1b2a6256b20e5c5a30e9614840dd8ecd156906ee2e08844836f182499a897d014e12b43048e1b0c1a182c2ec85d7110a4d14a6a8c1326a654c40f9819b003d05ce338809681b7025c338860d0c12036c256416b8532034a06dc0c50b860e72069d219051e3f12068cf65051e43f2062c3891fa1028e04b860d0c12528c33883aa812f183430581c501b6025c26d836501da0c2204bc093012e028a05ec6d71831025e1b1801f06b6327c0e2834302e606dc05e8c7101a20e041ef8297126e034c0b585890766041c0628c33012e06ec3b487cb13f23392068cce512c21d6c0688d22836f07640e24173838a183430581b706c6071411f860d0c16175c2ed80bd0de616349c683dd02aa0abc45b80cf07320d049ed81cb02f5028e06d81c5054a08fc003860f0c1a182432585d70bb6028c0f386f9060a0c6c898847325ee0abc0b980e30b86403a0f3c1c501260766306860b036d028e06d81c501260a94003860d0c16028c4bc831b060a06de4428d1e81471c7c0e293d9047e183c30686090c16192c1ce897902e6221463294f1014609120b9c305077647048ab917d052607d2088d149051e3dfa06dc1c501260a941a1860f0c1a182c2ec85d70182036c239829909b64d4421c94d5002a005c005888508ca051466d8b73079e05cc08890b70b863944a984173a1aa170c7499530822307141348bbf184e1dfcaac87ab15fe22ac16040db8c12386c06081c50bb2175c14c93510872005423295312239001e30485d7092a001c6848a3501b611b413f82992205036e30680db0121042e307824281b7175c0038a35092a0a62048cf61053a43b2003c1e7036e001c0f3860d0c12024406d8c1f056a079c66582bb230e0ac47cb40db8122079c307860d0c12182c12e90b9225e1fc487a4091800e0fbc15a81e7092a183c30686090c1619cc35786a1183e122c4be80a5013e036c665810b0122007a06dc5d90bae16940b98de329ea4d1c1f0409186ae0ebcaac82ef01220f9c06d88850f924a64131410baab24f0c164837481230d5c17780db17262bca003c3ef056a079c30686090c16175c00383f9110a0244175849505320f6a048c3ef03ce125430786090bb2175c24580472ab24a4c9748695026e007c0ec810b0d5e1aa48374007856a079c1fc809107de079c24a86090c1617642eb85db0de60fec89881110ce61abc9e380df237a4a4c0038047094d0fee57c87ed0e9d02461f784950c1a18242eb85db0de602441b586c901d221c4a3e83ea8123079c00f80310e9e3b9c04843ef856a28aa1f5c3db0d5e1a848c482b11f310f868c4827f23250f6e1ed827f053a3eb21edd1ed05623eea17bd29d2b1a0bda18bc379062e3d841538f68862f09cc18b43cb9f46472415891d087930a3c91a43bd851e0ac490d4317a1e60ac418b43bba5064a240a992fe876b03d49e583b086130c2490e8fc9051e47ea1d8d267244a0a8c7e843ab9ed643d41479102874b3dcc87d83a1851e442a1cecfe724760a3c908408799be2d4c66b8ca7189e021c64f4397998a19c43398bfc829f1bdc0a743959fa2480c15e9266871f35d41f5408b811615d21c5cfd124060e2614792248707067439780fe86ff42d473580391f4d0c2618491ef053a3eba184c2b1061107a637b81e8860b0c14691437d85463d92089c1130932302a1bcc3171ec90b0e92392190eda4272117d0fb223209fc8854181845e0382029c2c30b1a014c21294ff2832175c072830b0699014e161836f00a60d6c32c405385860dc400f858d00a615642ad81811cde4d4477285290de20cd405d4377a9fe03aa1bad183232e0ac47c94371858614e40b4835d03410dbe89285c101fd0b0e161816906ba0dbca05833d0a3606821b7c2c302d2014c2ac855b0a5614dc2c942c3858608b2179c24505e50d362ac855b06990b0e161835b1e4a11dc6d243599e4a) (ReplayFast.packedGroup 6 0x14e4a19412f879e1dc2096c3ef1469044629a816902170d840d040db87a627ba069c61927bd03161e683511dd902ce8ca828d231502b62048417073502ae00f835102bd00d690480351fb1028e36a82da812f460c41c918e80e3483c1e48fe080db02844c9808f2a7604bc5128a2f1456160451a82710ce21b542494059825a0282027c3db01a501260958bda807319640038650806f485491f828f1fd9006e3518058800f006c003860f0c1a18243058049216a00e401b940b00b20c24069804f05be4e3402a86a3193e50f4949871e80bb03448774055836e3f1a01cc0070092183401c940b00a90166056918080ab0cbc8ff40398092006c0038038809f47148e5828f1f4100e630790b50c1a182c2f991ff22ea539c01c81f90ef61a6430592630c12496c30790b503be175c2f9938d24be18b432e8055107a40e435e830b24ca4884a81897880971a8c89b4049895a01242e180372816183442b83a11ee5012601b940b0c1a3d9c42b828f21fd00de00d810a806b0a3c916402b87b20fd49c692dc8037012402c802b0522006a015c609005608fc864401b8c161824015912f006e17cc30586090c1e006c01594d501460164024804b005a00d421087d70d321d44318805c806b182401a801b006e00aca5194d50bae4d1470d85d9099613440278df12146411c0cb88c11cde151c17a953118262622027c03709a2132c2f9860b0c12183c00d802b29aa028c2eb9345009601b4027914d20b21d2c0e58197118244c41ad8319188101b63bd8699047a0176898874b2239013e01685f30df9012e7bd8f551fca3f4401c874b226208f43c487d926ae1bf4210402b809200dc00d8059047e183c027802b1eb23d6c764869b00d900ae02780350c1e00ac47d90be8057012402c804b006e00b40278ec900561dec3c181850d321f740248037003600d402c823f00da433c2e1805c80db175c2ed8751057e18c418687850061013e00d8059047e183c2ec8f67216e431c1348807276e447a024c01b299a407c00d806d0092533402c823f0c1e406480d8269100e013a036d4cd0c124082027c01b29aa012401b94cd00b2183c3a581cb27b240a480b904104d224f2024c0370036533402c823f0c1e182430585d71e7e3cf47a08f431d921dec3c186990fba4d1405180490c06503c79d81cb00d900de01b801b00b208fc307860d0c12176487a90b1218609a440393b721ed00ae0158629177d00de3068f60803700dc30680350036213c38e8037803618347d991f30c12183400d92110036183c30691410c12183402c8035003600dc0158bbf0ef61a6442082dd05164f6490a4037847e45848b2823f22be170c0e286a3271a458a00dc03500b208fc304801b051e00dc027916b00e24e348b640718d4607142e1916e809f00dc00d828f006a4e34144801b009e00dc016828f00b2183c30481c501561d143c482dd246e025c3c187dd00ba061403840ab838a00dc00d802d051e016430786090c161f649ab80972472451402e814b032e419204bcec90d46451a01bc01b051e016411f860f0c1203148b491431d921dec34c82dd271a489a00dc01b1f6e183c00d8f7700b218247dd8ec90f061f7401c8037006a065c02e85c31f81017601a85f3012d006e01b803500b208fc30786090be6006c02e8f851eea3e1c0cb80391d921e0c3ee8097047e00d42e18f8a812f151c26584b5012e108200dc7d70ef600dc01a80590c1e18242ec85f3014602ac01c801b1d9207e4a5f84210c363f4416b8f390996065c4608137235200ec60985430a8e163c01185b712a102ae7bd8f7901564e347be40ab8d4607142e18f8080bb183c02c805d006e1a64420940f05164f647be806d807200d402c86090be64f647e98fe3032e3b243c187dd0146108426585470b863fb201bc059047e183c304860b015600dc03681111f7a3e247f28bbf27661dec34c8841281e0a2c9ec8fe881573d247a38f451e9a017401c8bbf0ef61a64420940f05164f647a7406d8156134401a80590c1e18247bb8fbb05c609a403681fa8157134401b8059047e183c2f980a308421f5c3ef86990e6e052c7ba805d1082503c14593d91ef901b604b84b0809b017421a403580b208fc003860f0c1a182485a837f006a034c5df877b0d32036c3068007047e016430790b5016601b401a860b06120dfc30480d3177e1dec34c804d0f061f7414790630146180a026cfa722ba479c16e8841030e47e201ac0b300da183c00390b50c1a182ca2180351f4e47ec8308755213500d6059842d00da183c00390b50c12182c2eb81e7009a4964161803520cd0136003823f0166510c0f3804d00da183c306837f216a016430585f3177e09a43c1833f0fba01c40c280a30842132c2a1851b03ee134405541f7a0b641142599068809b013c026909283cf02cc036860f000e42d402c86090c163f147e48f4b04d20b8c26880a303f502ce30780070c1a0dfc85a8059047e18242ed80b31f85028e04b80a3014102ce0599171248e2efc3bd869905ba4924a889035057e1d44186863125de492a059d1f51f860a3c90b406d832e02cc3078007216a0164306837f0c12034c5df877b0d3201b400f40d381a647da036c059047e001c30680db000e183402c823f00da07dc16e81b727b20a2c10e821b0c620c340f3831a83ef)))) (q (q (ReplayFast.packedGroup 6 0x11c0004135826a000201ec03d000105160a28000830b08040004181913a00020b7c16f000105e6432800082cb215c0004163909e00020afcecd0001030e061800082af403400041518b8a00020a6c8b50001052e4428000828f541c0004137a69e0002090d5bd000104364c48000820f264c0004105a5aa000206eca4f0001036e9f4800081af136c00040d5aab20002067c8730001032e9fc8000817f168c00040bd8b72000205dc5b7000102e629a8000816f14ec00040b58a720002057c58d000102b62d280008157173400040a78b920002050c5c7000102362e0800080bf16fc00040598b7a000202bc58f0001011600080f5076a4d6ca8c9477001e07540ce80e527fa035c71d4033a3060af47c940298cc20862013c64b1b81008601080271f960a9c7ef4027857a0ac49294021a41a3ec413991fc803b0a6c1518fca8007449c7fe847321e5000601380290006028400e82e701aa4d5400080dd068e0f42000c00102bd0076000815f0006071408382771bcd004631f800981f64d12000c001045a00a4010881c800300240088029038a0284000872304520d62004c011019e4a4402c801d0022002402b823101be1c74179400980121c7479240098022002200ec01100520f0c001818500b202840068015003a06cc129820b00b600cc32b81790013037c2388003038a028438e8009214d00ce01482530142027c96780cf002300a41e180a10022032c0464011806600a4050825100020f741888da3002100a601480a1004e027402f81c5008a0284001800905ce101c70f8409039a1dcc94e8f0a808b009c333802880670f640e44027804e00ca014c0b7038a07ac15b81c50042083438e91b0804f0f8c00181850089000e19580290142009c2568002804f1a0c20380ad004e02b40e280af031e02b401095f5000100a600f810d00020b9c0e28059006607c445c81eb005208b2010c021014718ec01c409b87ae4a54a54402985ce02840a880530135008632580a1015602d401480b7014e0f0405182410692101c1b2835f038a016401085770a9e161c987830f078a0cdc1f2808f07720f5413c402186ca0d0c20381c5092202f420f834f04c24c7c15b824d07720082051c3430c96071416a82fd0ce2161c05c882b0146124205cc2ff1d661b5c89740a78cb200a405580b5014e04341af836504820b9c02c80ad02423aec773877307da02fc06d40ad821a007a053c2e7016e192c05680a7038a02843398329050e1282053c0a705c102b60e281d3056e029e1b2836b069e3b9c2004029816a07143938205015602d41a180290cd2029c0a582e6814f182405083c7014e02e40564029814200a41e380a7050602e6a6d81be80531c9c01481c52266437c15c826a80530b9c0e2805904420e6c0148372816b02ac05a8659048202e44ae8019077e000205cc1eb015619641208007016a0714339871d236e454413390130142194431a8639055e038c0b140b5845a182405a94510cfe198cadc80b8816b02d40ab8000816b474c79040ab814202ac32c824300b6569405a80bb04fa09ec0ff80e5000218541688e788177365c7348663017322dc00040b5ab4a02ac69387230142196412180b504fa07fc07293cb299a11c401b40b58156371c05d40ad814219f412a88ce815715c4ad287270c1e0714328863521be012e025913280fb1b5c5d2937c80f318e414c4045845a0004195804500f202dc1ee805903e2387c1d7822300fa0d6c6f4813f08ee283a03ec3af00b207c470f813701560fa450787c90f9a04fc94c873b04de02d438781050dd21c2203cc05903e20ebc00080a1045a14fc0f580c502be0d2c11482e680bf01640f84003814e03aa000c033038a1c8c02f8723006601e4056805901ba00040f880a11d220a2c0e2800305ce07040f586730d0646da001ce1f038a0ebc02c858b11720e3c5d9814d028e1f243e5929903c61da405c800304dd00060e2803300f202b402c80a1057607c411681eb0352070415982e702be000403e405f80be0ae405b40cf8e46033a03cc059006607c406e80790655058e7f3925b053a48ea056c059015901e61d7807882c30b2ca0d414b850a2174019413780b2105a088c24304920104adf40d7866222d2067c46900bf037c0ec405380be05a429c805300ff06841b0871e80a705a4067810900be168c29c8a4f1d9a51a4163807f0e5e014c378935301ad042632c8363000e044202fc4ad00bd033e0e88169014214e416c9469058e01fc0d0834d06e21bc49a9934480bf0424ab481370212017c0b480a101d603a404081c5029614dc0dc82f902c246ac0678468829703ac074808100b2052c117829900c60604241414ba8ee00fca0d842b25ee058a09bd03d0213042429c8721021214e408641118216075c328410982d204240d08361069a56ec390410982d2502c088833d06c2042439041338e5e10a440f84f482231bc49a28111061604ca088c169046a56ec9fc819b06e24d4a085c659000e4bfa06bd34501e9017e06b805f0216044438f410b8d0e035c29c816902c9035e02f80d70d0e53e439040d782d214dc085872080bf017c1b1835d026e1a1c759853703b9017e09b814b014240f434380c1059a071402f80d712ea11c406f8275006e0f0c0c6414b82d214dc0d04137949e04dc1ae8686826f) (ReplayFast.packedGroup 6 0xfc40288702814b000407a80f3081e4d1c23083130082532ca3940978bb612fc26180f68107000447d80830bc604dc0e34083816a02dc47d8001081e005c9a381c6808f0a341518fb2804f471c12d8001004e10e408f402780b6029c009856f0ada00041c2811e802721140098669108a020c05381ad0366025c058871f071a0e7c1408001008e24a406b80df004e249c00980330d463c6204bc013014a0eda041c84511f638a201fc2bd21f50006a1c94ff26b200fca3b85d9015e304c00080bb09ba2114037c1ad071a0e7c0658d4680030004041803f29c200041da94ff2872175c2ec8c13012e030c00f935901c63da4037903b2296488c5df877b10a6123497b9268800350e42ec8c130bae51dc9ac94ff268a20e405f80dd097a00040d6838d073e032e1409472812f468c2088f93015e0a8c73e8e7f012e463c05f852505d1030e05b8024810f0544181911922160a747b9404f934609cc12f401b87d6015402783eb0035016e02d80870876030c04393cb11f6471c08040c380b6021c47d80c300f6096c8e3876d0201030e02d80870876021c47d805b025a43f40618f6501a20a8c877910f26b24d6c276878b007218ec85a80b9222a097430f90c50c0a0b4c186821e818702dc9ad837921de510c06840a984922732049c6f703ca008202fc3030201016e0498087017a017c47d80c1238e016c080801f016e4d6a02dc10129ca4d6c9e584a309ba003402d4093810e23ec0dd808711f604b4049883929460de2049c087025a23ec05c935b012610dc01c83788127096c9a240878152096c01c80ff0962030c12d80390d060a6404980868187096c01c80f5015319a49ac935b2a324f2c3099477018605d4007800b01a6036c0658087238e096c1238013268a0cb405480251cad034e1f989590d05032e25880da818f3f5c93682a32455030ea8c819c8153023447d89c528ba4d6a049c30b28160d1407240338066468a043c65911f6446c25888fb0106096c18580e528ee021c7b340899ece446c043c2bd02c5020e7b382a321fd01ee16593ca80ef0a3c7e9406b8b4204bc50c4069856a28d2032c0bf0072042c4b8405bab9a15d202bc5270229014600580b5017e059c0d0819b004a03ec21b801700ae502c0299353284606b406a815f018201940288237081a0004261824725ee016c0634065816a009407d800b00a60824178802280a302d405f801702ce066c01280fb284603049a9815f01aa06b400584270342502c029824700b616d4041805080b70fc41b64051876e0e52014c395032200a401293d706ce4b6417a8125022e030418f828309164a3c10580e3073e10dc18a8df50e3e05ac12280651731010602880250046066c0d08041072a1b0c02d836705f61c7c07c405ba68e002c00b813b01aa0c7a028c0250046066c0d08029008204a4028944f06da370406b4051818625dc0a540418e5e219c41c8979018500a601280e901d603fc031808105f20dda011c0230052066a011c02500a20644011818501fe0b2c0ca83768047009402881910882019c1b480c128164d1423082470bae02fc0ae852326b201dc0cb86e500460844006861d036e15d2011c07703fe0a5401180e50112000407c4029804a06841b4836b0052178c2eb863f0c86191c43382470082084406a86e100b604640a58145046e01ec04380650671016e087813b017e03cc2964029804a00a49a2405781960ddc07f402983420dac1b4834301fa009400a8017001601a412381ef00b64d641ca8439017e00a409d81ad00ae035410885d502260e5c2ec83a9058a119417285750f6a1ec425b88050f960a7c04982bb0356307c36c806a8127342407694f100d7024c2c084d880cb0e5401386a3225100a605f814b01a65022012c0f526b201ac125824706d20d8c1b580c100520ec4012872f0322048c08c81a900f6044c1418295044a053a012c0f526b201ac123824b06c60dac060802906d2066c032802502aa03249998ce50bae0504212402581ea4d641238065013e04d4006803f01ca45dc14582270049027e44b8183084e03cc0ca402580ca0ec407a9359026a009401f80e52a36027c0bf8dc103ea42da04fc18f0a060532014c6692796096c9ad95190052004c007800b129a4ccc0aa818f030602fc279406b815203d49ac806b033a1cbca8c92ab07620c7c141848b034e4bac03d826480d702a407a935902da048411580af00d627140ab809f00260ed41d8894d024e108c01f945d28b6096ca80867d01ca256410384bd0cc60e1c03d82ad10a20324672409f845602bc07393590cd20a0ca1c809f0c2e207c0ad819b09ca13d408d838d0c9d056e33482830322056c675836c82af05b403589c501ea048411580af01ce0d8406b804707e6032406f864f073e093c08d84f5097a066c44b93cb1b8101ae090806b01ea08ac0ab8563015e0ed41d88127007e54ac1038ff280d703d4090822b02ae158c9ac816d0cd20a0c24580e3287200fc04f861725ee06540e09325032201ac11980f882431a0c1db83b0815303d4090817902460c4c0b780a8838b43c487f827f2219070617c81948377096c14c4001837600020dfc87d000106e617b8000836f0dbc00041a9a9de00020cac1950001065ea028000831f0c8c000418d84b20002039c0730001061e12b8000808f)) (q (ReplayFast.packedGroup 6 0x1f8a008c0010605003e00e8fbf04e6487a006c0bd010d002e18d831d05620a748f84009a46a09cc7e04005875a283a001c00500020b2c07580090006521c0b64009815e53fa002c005000203fa002c00100f20712001c001014202fc1814001800600040728011000a002400688fb00160ccc35180368017000c008800500020394004800d001600e412d88fb073900360b9803500b6009a005c00101ca0024002800b01e9002600980010012040c10a85e1125e01c2005c00500ee004a002c0110006001430686131b8223ec00740058022000407280130006219c214800d000a24bcae685e1001623ec01c800f802a005c022400b8ad64a9c6e04005800210a40058005001e219c009800300e220e4011819d02ea009401780c903da027a017c86700260004214800b000a008c007807102ea4d6400880af000605ec056802f0256211405384e300b6025401990d905720adc60640338d1a0564611402582ea004400980af0006030c0bd80ad014e016c6e04023815e02ec26e88448023000407280130022199401186590186007c012935925ee219ca2d84290506002c002807101be05549fe831f03e5009600880230cb201cc07a4023a71a004400080e500460aa41239359212e0092011c011000203949ec945b004a4d6421495150016008c4284025800603d40e1804711f60102009c025271a004c12d80390049004e0128033009223ec00984250006012c013c38b0d46009a025c8fb21a9012686f804b000500ce00094cd01c9009600180250092014401988fb00220052019c013084a00cc0288049004a000c00891290d46449a028c013084a03d402480250026109400188fb00a201060208fdb24160a3c917405191f600948d84049804a016c896402580261094001804700b6096ca2d800901661a9c0124047808e01241ca88fb0022071a024c0030d5a012400880b2809323ec0088324808f000c023801711f63702023c003008a23ec1ca4045a50e1a9c8db4015802e49fa009c013002a44b400192f70026005400b85d7008a1a9c8db935b001202ca022c00325ee004c00a80170bae4a1c9ad8009004b4854146923e802f005c34f80cc802f4a0c35191b0802b175c01c4013a5ee175c00188fb00b600e46e040038006004c000801700b202ec47d8067002a4f6434b842509ba38a4af8401580020394009800326b20144012801505060a2c18f90d71ffe42e46ac9126804b51f4123401780020394028800326b2004c00b82470496546c154832d27b2219c0ba40178002004c0288011002a0ec4001935905060c7a001c013271a004c00a80011a12005c47d80110005005e0098017271a03d200bc01100250056655801280230004008401380a2011c0098009002a009400f93590002005c00680e500920384022811d01ae302c6108b8d164e0ebc12382230b421dd4601404580020394006801501c2010c0078025003e4d640a483f7193e19a402d804502624fba024c001008e005c02180cf00a2004c0048025003e4d6400a80d71a120554672802300922abc1e68dbf0eb62e340f08c9e804702b4123824b037a4cca00bc00100a2011c0098009002a00149ac8429084e4f2c2ec80af0506375400b8b27015a05545f28023125e1f8426088448047008c44f4017808e4d6400093cb0506375461080d71816109c028801300120054012801f002e04340df872d070e0e9c64f8813018a2f9200bc0d71816342456083af06ae359c8c88c2b03721f2a00ac025003e4d6406b80010016109c9e5828300a6005425e84e5002e06746ea8343181630ac6ad8b26802f002c00b8432802b014c0058427015e0054214861709fa030489289c51c2604ca029c00b084e02bc00a8429103e02ec47d84dd1c522112012c001004a030c05a8425084e176c2ec800f081e014a023c01300a20024039805101e9002600080088027342400085e10026016405d88fb00ce01fc06080472816040c07d851303b600140298845046e24bc1228c5321f5011e00980590002011a03fc001002602e40818059008f02ec03388fb04b6014468480038006011c8854077800202e4081807391f6071a009c0132816014432285d700e6109407a4073a81600940a680f510ce10a40ba83a3033901c605f80af097a2112009c25b00a200040099359048e0a0c6ea8b8c80a300e4000805100b202ec03388fb0c720e92029c0bb00b2014a033c5e10bae109421484dd00a7003400580c108ca4f72028c0390c6e18e42eb8051030e00d42128867085202bc0ba819d0016029c056809f03da4ff2028c0d70e3d000600089c501764492009cf6722360af4878400180260002014c6390071004e02c808d224900060098c130bc200a447d8039000200fe896803f1ee500a660985e1000200a401c80f4805301cc60985e10bb20214000861d0872019caea92ff0111009e91380772409004e0098001007218e40fe88fb0749008e11c81048027009c009856f0ada00040718023003e00a447d811f0876145ca058439268e513c10985e3002e227c20784e103e606c463840418d5a01c2014c0010112029a011c0270026000404180a701e603d404b80510046118403f80408047000407a940b0a46014c0ba81a1004600a41b64051800203d4a0580f30ade15b44cf80a5097a148c0ba81a10052) (q (ReplayFast.packedGroup 6 0x400180051402002c09c4005800227340008a350006289403689a90dbe21dc3cc867106ca36d44fb880b0676278a001c001143200045128a35000e007c00192f3099221ea001c001146a0aec4f1800507c6289438f8671001e000c36a81a48007000451a800300322722002c001000a28d4512867125e621641674005800228d4002800d00120aec15c89e3141a00644fb4005800a02bc1f18058801f00045068009800228d4003801f144a339c979400787c6001c02480da800b000451a800521be001405e90d4800b000405f8005002600244e280bd041e4a44500910d06aa1ac4357807c80130004002800907ae003c77889e2801f0004002800907ae28ac05689bd001602fc3bc89f7139a17ac1af822306f6012c1554009800202b44de80bf000a004c5188143001605f484840058002003c0008005027a02b42ca89b9039e1ddc94c87a30f920052002c001146a000450c8001003628ac00b80bf002228c42ca85670aae28341c88a0106a60024002401b800228ac4f1806b001304fc0008011000e01a400489c52219005e00080bf002201844d44015800202b44dc8a19146a08ec15089f68023000400f8011017e28c46b08a1880230004007c0ad1379000e00089f10572284a000c00f0002000c00d400f800201e400083170007000c000802f0022005400194e500020b2c09a800f085100460088001059601ec21492f702ed00569ac80110496000ca72800105960ddc09a80470e3e0d7c182401180020052004c017000e0044004912d00520e92004c0091ee60af40b24011a9ca05c400f4009802e00443258009004200947e682a71f66192c00480070046150c28d8ff1268a505400e4025857a09cc8ff874b24ca1bfc04c92628047054421c40218022192c00480170c86008415e827323fe4994ad089a08043192c00486431f9a3fc41538fb32b42007637f8fee8023424400e8fcd1fc2008431d86350c7218dc7c58fed1f820104240850b06320042010c01d00723f8200ec017003a495401087c113460632010c017000e007c00b822f0e964994a518151281645d49a891ff005a001c848818b134608f41e588c10f12536c16b9357060e42d200ec01d004200a41174021802e001c00f9091002e1f040c4401d8562005c0038035003e5394027401780a202aa009c00b003d00469f185190099001e005871f0092001c05b801126ca08ba008c009000f10ec05b80110cb2001c0098109016a083a009c00100460072008c01111f6005c009803e802f004447d8f73225a0a8c885400f82a600c2005c00f07fa002c01580b700a623ec01087e3004a1964a0d80d9042e005c4ff9114804300ac47d801d803600a418b4017801604b2008c0450049003e007800b0961003e02b836b06c2014c0f2802b06d61964010800e801700ac005836b06c20072005c02b0002004400b80b700a6009c13680e9002a288c01c810b01be0154005863b01360172013c0330056000432c8027033100ce0008017005602dc029819301d603a40a38081006619648bb80012892079404986f70fc6003a019c001005603ac01d80e9016e014c13680151446042c06c8033033e1c040054017805602dc02980370002004404e803d2b3e016c34386f7002e0c140769260806f014c01b9413041d00de096868309622784888402b805600dc4cf8053008607a201bc037008700ac029836103420ff402189c502da1104438809a8087017c1b081a329264a4402181a101de04ec00184b1030100de0158053000621c401b405f80a600ac07a8871133e03fc00089cc80af014c49f402b80ae00ac1b080a3013500ae32c805306d6000c02b8039271a18ec015805f036a49d202bc0530dee18dc02983612952068c0d083bf066a015c0a9865280af4a44088405380a602d403280510309014e029836b00dd014e05a800300ae014c033405780c602d40d081a3000601d434380ef0276010c02b80f480cf12c41c14063816a06840b481a300c603d4293811501e2148c0b380c1017e02bc094812711ce06cc033808b077e01bcae4824a80df02d400189cc80cf02d403180f50006500c0544063816a068c27b865a80bf1bdc018805da82e1bbc18281af188d016638f80a680a702dc00184b1016e036c1b392aa80a3000c258404b87260c02024c0010961011e0008086806f28c437b8913018d00ce184941b0065009601280368037006c02e4021816a004c0104045816a004ca5183168083490c932829d1fe10096012829d04e6440201bd0fd06fa443a01acfb304e6483a019c2ed220e0a8c7b7400f801e494c7ef829d2465009e013802f801a0dda013c43b02010086a5186c30041003600689cc804b3da414d8f628013009c0048025053a3f82013d25524420a8c7e6402585360022006c00101720c0c32c800102020004043805b059600949ac80c1015e003426e84290bb201bc60985748037024413f801a804b0004075400d80020032011c001059610aa008c011016e02d4000802300bd004600080b5040602dc0b08010804700041bb40118022024200ec0b700020ddc07480b50cb20404031932304b6190c00b83050041004613f80b50022006e1588f62802f000400b817701d254440808001002e05dc1658320802f00049c680390c72058400d40158596521a009c0b7016a) (ReplayFast.packedGroup 1 0x8a250006161c51a8671000a280436b871b10ee1fe400389a9020e023c7988a2a800f)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33361 : (runProg 6 (evenMask 217) (s33361,get4 s33361 0) p33361).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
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
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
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
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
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
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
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
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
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
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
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
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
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
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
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
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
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
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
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
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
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
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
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
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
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
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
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
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4073 := (m.poolC true [11, 26] [16] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4265 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4377 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4385 := (m.poolC true [22, 37] [16] 0 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4433 := (m.poolC true [25, 37] [16] 0 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4521 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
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
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6173 := (m.poolC false [9, 15] [12] 0 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6345 := (m.poolC false [15, 63] [12] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6481 := (m.poolC false [23, 57] [12] 0 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6489 := (m.poolC false [23, 63] [12] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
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
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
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
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6609 := (m.poolC false [39, 53] [12] 0 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [43, 58] [12] 1 0 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [57, 58] [12] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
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
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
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
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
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
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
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
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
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
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  intro h8 h16 h20 h44 h60 h62 h63 h64 h68 h80 h88 h100 h102 h103 h120 h124 h126 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have good : Claims4 f s33361 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3682,(R (R Z6944 u16 16) u80 80),(R u1 Z3 1)⟩,⟨Z922,(R (R (R Z4837 u8 8) u63 63) u127 127),(R Z7748 u44 44),Z922⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5448,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2529 49),(R (R (R Z6304 u16 16) u80 80) u88 88),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z3986 u8 8) u20 20),(R (R Z7298 u16 16) u80 80),(R u65 Z221 65)⟩,⟨(R Z1143 u88 88),(R (R Z5032 u103 103) u120 120),Z7838,(R Z1143 u88 88)⟩,⟨Z1983,(R (R Z5608 u100 100) u102 102),Z1983,Z1983⟩,⟨(R (R Z2783 u102 102) u120 120),(R Z6470 u88 88),(R (R Z2783 u102 102) u120 120),(R (R Z2783 u102 102) u120 120)⟩⟩,⟨⟨Z465,Z4325,(R (R Z7455 u16 16) u80 80),Z465⟩,⟨Z1354,(R (R Z5177 u63 63) u127 127),Z1354,Z1354⟩,⟨Z2187,(R (R Z5803 u102 102) u120 120),Z2187,Z2187⟩,⟨(R u60 Z3056 60),Z6622,(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨Z563,(R (R Z4707 u63 63) u127 127),(R Z7644 u88 88),Z563⟩,⟨(R u29 Z1475 29),(R Z5313 u20 20),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u45 Z2334 45),Z6082,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3493,(R (R Z6805 u64 64) u68 68),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3733,(R (R Z7077 u16 16) u80 80),(R u65 Z31 65)⟩,⟨Z962,(R (R Z4869 u8 8) u102 102),(R Z7775 u64 64),Z962⟩,⟨Z1737,(R (R Z5484 u103 103) u120 120),Z1737,Z1737⟩,⟨(R u49 Z2576 49),(R (R Z6341 u16 16) u80 80),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z281,(R Z4058 u20 20),(R Z7376 u64 64),Z281⟩,⟨Z1172,(R (R Z5072 u63 63) u127 127),Z1172,Z1172⟩,⟨Z2038,(R Z5653 u100 100),Z2038,Z2038⟩,⟨Z2843,Z6518,Z2843,Z2843⟩⟩,⟨⟨Z497,Z4378,(R (R (R Z7471 u16 16) u44 44) u80 80),Z497⟩,⟨Z1384,(R Z5213 u102 102),Z1384,Z1384⟩,⟨Z2229,(R (R Z5856 u63 63) u127 127),Z2229,Z2229⟩,⟨(R (R (R Z3313 u124 124) u126 126) u127 127),Z6666,(R (R (R Z3313 u124 124) u126 126) u127 127),(R (R (R Z3313 u124 124) u126 126) u127 127)⟩⟩,⟨⟨(R (R Z616 u68 68) u80 80),(R Z4756 u8 8),(R Z7665 u88 88),(R (R Z616 u68 68) u80 80)⟩,⟨(R u93 Z1497 93),(R Z5345 u20 20),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2397 45),Z6130,(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3538,(R Z6831 u68 68),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3773,Z7168,(R u65 Z69 65)⟩,⟨Z1030,(R Z4917 u120 120),Z7794,Z1030⟩,⟨(R Z1817 u103 103),(R Z5523 u102 102),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2614 113),Z6380,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R Z321 u8 8),(R Z4155 u102 102),(R (R (R Z7411 u16 16) u80 80) u88 88),(R Z321 u8 8)⟩,⟨(R (R Z1227 u8 8) u20 20),(R (R Z5101 u63 63) u127 127),(R (R Z1227 u8 8) u20 20),(R (R Z1227 u8 8) u20 20)⟩,⟨(R u109 Z2116 109),(R (R Z5697 u63 63) u127 127),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u113 Z2921 113),Z6556,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z518,Z4451,(R Z7530 u64 64),Z518⟩,⟨Z1412,(R Z5248 u100 100),Z1412,Z1412⟩,⟨(R Z2291 u124 124),(R Z5992 u68 68),(R Z2291 u124 124),(R Z2291 u124 124)⟩,⟨Z3339,(R Z6743 u68 68),Z3339,Z3339⟩⟩,⟨⟨(R Z719 u80 80),(R (R Z4786 u8 8) u20 20),(R (R Z7687 u64 64) u88 88),(R Z719 u80 80)⟩,⟨(R u93 Z1529 93),(R (R (R Z5378 u20 20) u100 100) u120 120),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨Z2475,Z6182,Z2475,Z2475⟩,⟨Z3589,(R (R Z6855 u64 64) u68 68),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3854,Z7249,(R u65 Z126 65)⟩,⟨Z1099,(R (R Z4978 u63 63) u127 127),Z7815,Z1099⟩,⟨(R u45 Z1886 45),(R (R (R Z5565 u63 63) u103 103) u127 127),(R u45 Z1886 45),(R u45 Z1886 45)⟩,⟨(R u113 Z2713 113),Z6426,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R Z352 u103 103),(R (R Z4250 u63 63) u127 127),(R (R Z7436 u16 16) u80 80),(R Z352 u103 103)⟩,⟨Z1323,(R Z5140 u103 103),Z1323,Z1323⟩,⟨Z2166,(R (R Z5742 u63 63) u127 127),Z2166,Z2166⟩,⟨(R (R Z2994 u124 124) u126 126),Z6588,(R (R Z2994 u124 124) u126 126),(R (R Z2994 u124 124) u126 126)⟩⟩,⟨⟨Z544,(R Z4563 u100 100),Z7592,Z544⟩,⟨Z1445,(R (R (R Z5276 u63 63) u100 100) u127 127),Z1445,Z1445⟩,⟨(R u109 Z2317 109),Z6030,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3422,(R (R (R Z6783 u16 16) u68 68) u80 80),Z3422,Z3422⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4809 u8 8) u120 120),Z7730,(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1593 93),(R Z5422 u102 102),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2511 113),Z6242,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3642,(R (R Z6873 u64 64) u68 68),Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3703,Z7011,(R u1 Z18 1)⟩,⟨Z930,(R Z4842 u8 8),(R (R Z7753 u44 44) u64 64),Z930⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5458,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2549 113),(R (R Z6314 u16 16) u80 80),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4011 u8 8) u100 100),(R (R Z7302 u16 16) u80 80),(R u65 Z233 65)⟩,⟨(R Z1147 u88 88),(R (R Z5046 u63 63) u127 127),(R Z7851 u64 64),(R Z1147 u88 88)⟩,⟨Z1994,(R Z5620 u102 102),Z1994,Z1994⟩,⟨Z2787,(R Z6481 u88 88),Z2787,Z2787⟩⟩,⟨⟨Z472,(R Z4336 u102 102),(R (R Z7459 u16 16) u80 80),Z472⟩,⟨Z1358,(R Z5183 u120 120),Z1358,Z1358⟩,⟨Z2204,(R (R (R (R Z5813 u63 63) u102 102) u120 120) u127 127),Z2204,Z2204⟩,⟨(R (R u60 (R Z3075 u44 44) 60) u64 64),(R Z6636 u44 44),(R (R u60 (R Z3075 u44 44) 60) u64 64),(R (R u60 (R Z3075 u44 44) 60) u64 64)⟩⟩,⟨⟨Z568,(R Z4734 u8 8),(R Z7648 u88 88),Z568⟩,⟨(R u93 Z1485 93),(R (R Z5319 u20 20) u103 103),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2338 45),Z6090,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3500,(R Z6815 u68 68),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3739,Z7091,(R u1 Z37 1)⟩,⟨Z970,(R (R Z4878 u8 8) u103 103),(R Z7779 u44 44),Z970⟩,⟨(R (R Z1761 u100 100) u102 102),(R (R Z5493 u63 63) u127 127),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R u49 Z2586 49),(R (R (R Z6346 u16 16) u64 64) u80 80),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z290,Z4073,Z7395,Z290⟩,⟨Z1193,(R (R Z5078 u20 20) u100 100),Z1193,Z1193⟩,⟨Z2047,(R (R Z5662 u63 63) u127 127),Z2047,Z2047⟩,⟨Z2850,(R Z6532 u64 64),Z2850,Z2850⟩⟩,⟨⟨Z501,(R Z4387 u102 102),(R (R Z7475 u16 16) u80 80),Z501⟩,⟨Z1390,(R (R Z5221 u63 63) u127 127),Z1390,Z1390⟩,⟨Z2236,(R Z5956 u68 68),Z2236,Z2236⟩,⟨Z3317,Z6680,Z3317,Z3317⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R (R Z4767 u8 8) u63 63) u127 127),(R (R Z7671 u44 44) u88 88),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1501 29),(R (R Z5353 u20 20) u100 100),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨Z2435,(R Z6142 u44 44),Z2435,Z2435⟩,⟨Z3546,(R (R Z6841 u44 44) u68 68),Z3546,Z3546⟩⟩⟩,⟨⟨⟨Z88,Z3799,(R Z7187 u64 64),Z88⟩,⟨(R (R Z1040 u68 68) u88 88),(R (R Z4936 u63 63) u127 127),(R Z7799 u44 44),(R (R Z1040 u68 68) u88 88)⟩,⟨Z1824,(R Z5533 u102 102),Z1824,Z1824⟩,⟨Z2626,Z6388,Z2626,Z2626⟩⟩,⟨⟨Z328,(R (R Z4186 u63 63) u127 127),(R (R Z7418 u16 16) u80 80),Z328⟩,⟨(R u29 Z1261 29),Z5109,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z2133,(R (R (R Z5716 u63 63) u100 100) u127 127),Z2133,Z2133⟩,⟨(R u113 Z2934 113),Z6564,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z525,(R Z4498 u120 120),Z7536,Z525⟩,⟨(R u60 Z1417 60),(R Z5258 u100 100),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u45 Z2297 45),(R Z6000 u68 68),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3355,(R Z6755 u68 68),Z3355,Z3355⟩⟩,⟨⟨Z724,(R (R Z4792 u8 8) u20 20),(R Z7696 u64 64),Z724⟩,⟨Z1553,(R (R (R (R Z5389 u20 20) u63 63) u102 102) u127 127),Z1553,Z1553⟩,⟨(R Z2484 u80 80),Z6198,(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨Z3614,(R Z6860 u68 68),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3864,Z7270,(R u65 Z130 65)⟩,⟨Z1108,(R Z4987 u120 120),(R Z7819 u44 44),Z1108⟩,⟨Z1931,Z5572,Z1931,Z1931⟩,⟨Z2734,Z6434,Z2734,Z2734⟩⟩,⟨⟨(R (R (R Z404 u68 68) u80 80) u88 88),(R Z4262 u20 20),(R (R Z7442 u16 16) u80 80),(R (R (R Z404 u68 68) u80 80) u88 88)⟩,⟨Z1330,(R (R Z5147 u63 63) u127 127),Z1330,Z1330⟩,⟨Z2174,(R (R (R (R Z5760 u63 63) u100 100) u102 102) u127 127),Z2174,Z2174⟩,⟨Z2999,Z6596,Z2999,Z2999⟩⟩,⟨⟨Z548,(R Z4595 u102 102),(R Z7598 u44 44),Z548⟩,⟨Z1453,(R (R Z5281 u102 102) u120 120),Z1453,Z1453⟩,⟨(R u109 Z2321 109),Z6046,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3452,(R (R (R Z6787 u16 16) u68 68) u80 80),Z3452,Z3452⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4815 u8 8),(R Z7734 u44 44),(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R Z1629 u16 16) u64 64),Z5431,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u113 Z2515 113),Z6258,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3651,(R Z6878 u68 68),Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3710,Z7028,(R u65 Z22 65)⟩,⟨Z934,(R (R Z4851 u8 8) u103 103),(R Z7762 u64 64),Z934⟩,⟨Z1712,(R Z5466 u100 100),Z1712,Z1712⟩,⟨(R u113 Z2553 113),(R (R (R Z6321 u16 16) u44 44) u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z255,(R Z4023 u8 8),(R (R (R Z7306 u16 16) u64 64) u80 80),Z255⟩,⟨Z1154,Z5058,Z1154,Z1154⟩,⟨Z1999,(R Z5627 u103 103),Z1999,Z1999⟩,⟨Z2810,(R (R Z6489 u64 64) u88 88),Z2810,Z2810⟩⟩,⟨⟨Z478,Z4351,(R (R Z7463 u16 16) u80 80),Z478⟩,⟨Z1368,(R Z5196 u20 20),Z1368,Z1368⟩,⟨(R Z2212 u44 44),(R (R Z5828 u103 103) u120 120),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z6648 u44 44),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z594,(R Z4738 u8 8),(R Z7654 u88 88),Z594⟩,⟨(R u93 Z1489 93),(R Z5328 u20 20),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2362 109),Z6102,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3517,(R (R Z6821 u68 68) u88 88),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3759,(R (R Z7117 u64 64) u88 88),(R u1 Z41 1)⟩,⟨Z983,(R (R (R Z4893 u8 8) u63 63) u127 127),Z7784,Z983⟩,⟨Z1788,(R (R Z5502 u63 63) u127 127),Z1788,Z1788⟩,⟨(R u49 Z2590 49),(R Z6354 u88 88),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R Z298 u102 102),(R (R Z4118 u63 63) u127 127),(R (R Z7401 u16 16) u80 80),(R Z298 u102 102)⟩,⟨(R Z1198 u88 88),(R (R (R Z5087 u20 20) u63 63) u127 127),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R (R (R (R Z2079 u100 100) u102 102) u103 103) u120 120),(R Z5675 u102 102),(R (R (R (R Z2079 u100 100) u102 102) u103 103) u120 120),(R (R (R (R Z2079 u100 100) u102 102) u103 103) u120 120)⟩,⟨Z2859,Z6540,Z2859,Z2859⟩⟩,⟨⟨Z505,(R Z4405 u120 120),(R (R Z7481 u16 16) u80 80),Z505⟩,⟨Z1396,(R Z5231 u120 120),Z1396,Z1396⟩,⟨Z2240,(R Z5968 u68 68),Z2240,Z2240⟩,⟨Z3321,Z6696,Z3321,Z3321⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4771 u8 8),(R (R Z7677 u64 64) u88 88),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1505 29),(R (R Z5364 u20 20) u102 102),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R (R Z2459 u16 16) u64 64),Z6156,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3564,(R Z6846 u68 68),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3816,(R (R Z7197 u16 16) u80 80),(R u1 Z92 1)⟩,⟨(R u93 Z1070 93),(R (R (R Z4951 u20 20) u63 63) u127 127),Z7805,(R u93 Z1070 93)⟩,⟨Z1831,(R (R Z5541 u63 63) u127 127),Z1831,Z1831⟩,⟨(R (R (R Z2675 u100 100) u120 120) u124 124),(R Z6398 u64 64),(R (R (R Z2675 u100 100) u120 120) u124 124),(R (R (R Z2675 u100 100) u120 120) u124 124)⟩⟩,⟨⟨Z334,Z4203,(R (R (R Z7425 u16 16) u80 80) u88 88),Z334⟩,⟨(R u93 Z1292 93),(R Z5118 u102 102),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2156,(R Z5720 u102 102),Z2156,Z2156⟩,⟨(R u62 (R u60 Z2947 60) 62),Z6572,(R u62 (R u60 Z2947 60) 62),(R u62 (R u60 Z2947 60) 62)⟩⟩,⟨⟨Z531,Z4535,(R Z7560 u64 64),Z531⟩,⟨Z1425,Z5263,Z1425,Z1425⟩,⟨(R u45 Z2302 45),(R Z6010 u68 68),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3366,(R (R Z6763 u64 64) u68 68),Z3366,Z3366⟩⟩,⟨⟨Z750,(R Z4800 u8 8),(R Z7711 u64 64),Z750⟩,⟨(R u29 Z1564 29),(R (R Z5399 u20 20) u120 120),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2490 49),Z6210,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3618,(R (R Z6864 u44 44) u68 68),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u20 20),Z3874,(R Z7286 u64 64),(R (R Z162 u8 8) u20 20)⟩,⟨Z1119,Z4996,(R Z7824 u44 44),Z1119⟩,⟨Z1940,(R (R (R Z5583 u63 63) u120 120) u127 127),Z1940,Z1940⟩,⟨(R u62 Z2748 62),(R Z6454 u88 88),(R u62 Z2748 62),(R u62 Z2748 62)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4298 u20 20) u120 120),(R (R (R Z7446 u16 16) u44 44) u80 80),(R u65 Z440 65)⟩,⟨Z1343,(R (R (R Z5156 u63 63) u100 100) u127 127),Z1343,Z1343⟩,⟨Z2178,(R (R (R Z5778 u63 63) u100 100) u127 127),Z2178,Z2178⟩,⟨Z3045,Z6606,Z3045,Z3045⟩⟩,⟨⟨Z555,(R (R (R Z4647 u63 63) u103 103) u127 127),(R Z7605 u44 44),Z555⟩,⟨(R Z1463 u124 124),(R (R (R Z5291 u63 63) u103 103) u127 127),(R Z1463 u124 124),(R Z1463 u124 124)⟩,⟨(R u109 Z2325 109),Z6058,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3460,(R (R (R Z6791 u16 16) u68 68) u80 80),Z3460,Z3460⟩⟩,⟨⟨Z900,(R Z4819 u8 8),Z7739,Z900⟩,⟨Z1639,Z5437,Z1639,Z1639⟩,⟨(R u113 Z2521 113),Z6276,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3656,(R (R Z6883 u64 64) u68 68),Z3656,Z3656⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3716,(R (R Z7068 u16 16) u80 80),(R u65 Z26 65)⟩,⟨Z955,(R (R (R Z4858 u8 8) u63 63) u127 127),Z7771,Z955⟩,⟨Z1730,(R Z5475 u102 102),Z1730,Z1730⟩,⟨(R u113 Z2557 113),(R (R Z6328 u16 16) u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R Z268 u8 8),(R (R Z4035 u8 8) u120 120),(R Z7352 u64 64),(R Z268 u8 8)⟩,⟨Z1165,(R Z5065 u103 103),Z1165,Z1165⟩,⟨Z2032,Z5638,Z2032,Z2032⟩,⟨(R (R (R Z2837 u103 103) u120 120) u127 127),Z6496,(R (R (R Z2837 u103 103) u120 120) u127 127),(R (R (R Z2837 u103 103) u120 120) u127 127)⟩⟩,⟨⟨Z489,(R (R Z4366 u63 63) u127 127),(R (R (R Z7467 u16 16) u64 64) u80 80),Z489⟩,⟨Z1380,(R (R (R Z5207 u20 20) u63 63) u127 127),Z1380,Z1380⟩,⟨Z2222,(R (R Z5842 u63 63) u127 127),Z2222,Z2222⟩,⟨(R (R u62 (R Z3182 u61 61) 62) u64 64),Z6658,(R (R u62 (R Z3182 u61 61) 62) u64 64),(R (R u62 (R Z3182 u61 61) 62) u64 64)⟩⟩,⟨⟨(R (R Z612 u68 68) u80 80),(R Z4751 u8 8),(R Z7661 u88 88),(R (R Z612 u68 68) u80 80)⟩,⟨(R u93 Z1493 93),(R (R Z5336 u20 20) u120 120),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2384 45),Z6116,(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3531,(R (R Z6825 u68 68) u88 88),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3763,(R Z7151 u64 64),(R u1 Z45 1)⟩,⟨Z988,(R Z4905 u20 20),Z7788,Z988⟩,⟨(R (R Z1812 u100 100) u103 103),Z5516,(R (R Z1812 u100 100) u103 103),(R (R Z1812 u100 100) u103 103)⟩,⟨(R u113 Z2604 113),Z6368,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z315,Z4134,(R (R Z7406 u16 16) u80 80),Z315⟩,⟨Z1210,(R Z5093 u102 102),Z1210,Z1210⟩,⟨(R u45 Z2084 45),Z5687,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R Z2866 u64 64),Z6548,(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨Z509,(R (R Z4419 u63 63) u127 127),(R (R Z7486 u16 16) u80 80),Z509⟩,⟨Z1408,(R Z5239 u103 103),Z1408,Z1408⟩,⟨Z2275,(R Z5980 u68 68),Z2275,Z2275⟩,⟨Z3331,(R Z6726 u68 68),Z3331,Z3331⟩⟩,⟨⟨(R Z695 u16 16),(R Z4777 u8 8),(R Z7683 u88 88),(R Z695 u16 16)⟩,⟨(R u62 (R u29 Z1509 29) 62),(R (R (R Z5372 u20 20) u63 63) u127 127),(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨Z2467,(R (R Z6173 u16 16) u80 80),Z2467,Z2467⟩,⟨Z3572,(R Z6850 u68 68),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3827,Z7210,(R u1 Z102 1)⟩,⟨(R u93 Z1083 93),Z4966,Z7809,(R u93 Z1083 93)⟩,⟨(R u45 Z1873 45),(R Z5554 u102 102),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R (R (R Z2679 u100 100) u120 120) u124 124),Z6418,(R (R (R Z2679 u100 100) u120 120) u124 124),(R (R (R Z2679 u100 100) u120 120) u124 124)⟩⟩,⟨⟨(R Z348 u103 103),(R Z4223 u103 103),(R (R (R Z7430 u16 16) u80 80) u88 88),(R Z348 u103 103)⟩,⟨Z1315,Z5132,Z1315,Z1315⟩,⟨Z2161,(R (R (R Z5731 u63 63) u103 103) u127 127),Z2161,Z2161⟩,⟨(R u60 Z2962 60),Z6580,(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨Z539,(R (R Z4554 u100 100) u102 102),(R Z7570 u88 88),Z539⟩,⟨Z1440,(R (R Z5269 u100 100) u103 103),Z1440,Z1440⟩,⟨(R u109 Z2313 109),(R Z6018 u68 68),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3382,(R (R (R Z6779 u16 16) u68 68) u80 80),Z3382,Z3382⟩⟩,⟨⟨(R Z773 u80 80),(R (R Z4804 u8 8) u102 102),(R Z7716 u44 44),(R Z773 u80 80)⟩,⟨(R u93 Z1581 93),(R (R (R Z5411 u20 20) u63 63) u127 127),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2507 113),(R (R Z6234 u16 16) u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3633,(R (R (R Z6868 u44 44) u64 64) u68 68),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u20 20),Z3878,(R (R Z7294 u16 16) u80 80),(R (R Z167 u8 8) u20 20)⟩,⟨Z1138,(R Z5014 u100 100),(R (R Z7831 u44 44) u64 64),Z1138⟩,⟨Z1947,(R (R Z5597 u63 63) u127 127),Z1947,Z1947⟩,⟨(R u62 Z2754 62),(R Z6462 u88 88),(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩,⟨⟨(R u65 Z452 65),Z4315,(R (R Z7451 u16 16) u80 80),(R u65 Z452 65)⟩,⟨Z1348,(R (R (R Z5164 u63 63) u102 102) u127 127),Z1348,Z1348⟩,⟨Z2183,(R (R (R Z5792 u102 102) u103 103) u120 120),Z2183,Z2183⟩,⟨(R Z3049 u124 124),Z6614,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨Z559,(R (R Z4671 u63 63) u127 127),(R Z7629 u64 64),Z559⟩,⟨(R u29 Z1470 29),(R (R Z5302 u63 63) u127 127),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2330 45),Z6072,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3465,(R (R Z6799 u44 44) u68 68),Z3465,Z3465⟩⟩,⟨⟨(R Z907 u20 20),(R Z4826 u8 8),Z7744,(R Z907 u20 20)⟩,⟨(R Z1655 u80 80),Z5443,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u49 Z2525 49),(R (R Z6296 u16 16) u80 80),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3675,(R (R Z6936 u16 16) u80 80),Z3675,Z3675⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3684,(R Z6952 u44 44),(R u1 Z4 1)⟩,⟨Z923,(R Z4838 u8 8),(R Z7749 u44 44),Z923⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5450 u120 120),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2530 49),(R (R Z6309 u16 16) u80 80),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u65 Z226 65),(R Z3991 u8 8),(R (R Z7299 u16 16) u80 80),(R u65 Z226 65)⟩,⟨(R Z1144 u88 88),(R (R (R Z5035 u63 63) u103 103) u127 127),(R Z7839 u64 64),(R Z1144 u88 88)⟩,⟨Z1984,(R Z5610 u100 100),Z1984,Z1984⟩,⟨(R (R (R Z2784 u102 102) u120 120) u126 126),(R Z6474 u88 88),(R (R (R Z2784 u102 102) u120 120) u126 126),(R (R (R Z2784 u102 102) u120 120) u126 126)⟩⟩,⟨⟨Z466,Z4326,(R (R Z7456 u16 16) u80 80),Z466⟩,⟨Z1355,Z5178,Z1355,Z1355⟩,⟨Z2188,(R (R (R Z5806 u63 63) u102 102) u127 127),Z2188,Z2188⟩,⟨(R u60 Z3061 60),Z6624,(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨Z564,(R (R (R Z4718 u63 63) u120 120) u127 127),(R (R Z7645 u44 44) u88 88),Z564⟩,⟨(R u29 Z1477 29),(R Z5316 u20 20),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u62 (R u45 Z2335 45) 62),Z6084,(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,⟨Z3495,(R Z6810 u68 68),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3735,(R (R Z7078 u16 16) u80 80),(R u65 Z34 65)⟩,⟨Z967,(R (R (R Z4872 u8 8) u102 102) u120 120),(R Z7776 u44 44),Z967⟩,⟨Z1758,(R (R (R Z5487 u63 63) u103 103) u127 127),Z1758,Z1758⟩,⟨(R u49 Z2577 49),(R (R Z6342 u16 16) u80 80),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z284,Z4062,(R Z7378 u44 44),Z284⟩,⟨Z1173,(R Z5074 u20 20),Z1173,Z1173⟩,⟨Z2041,(R Z5654 u102 102),Z2041,Z2041⟩,⟨Z2844,Z6524,Z2844,Z2844⟩⟩,⟨⟨Z498,(R Z4383 u100 100),(R (R (R Z7472 u16 16) u44 44) u80 80),Z498⟩,⟨Z1385,(R Z5214 u103 103),Z1385,Z1385⟩,⟨Z2230,(R (R (R Z5859 u63 63) u120 120) u127 127),Z2230,Z2230⟩,⟨(R (R (R Z3314 u120 120) u126 126) u127 127),Z6668,(R (R (R Z3314 u120 120) u126 126) u127 127),(R (R (R Z3314 u120 120) u126 126) u127 127)⟩⟩,⟨⟨(R (R Z617 u68 68) u80 80),(R (R Z4758 u8 8) u100 100),(R (R Z7667 u44 44) u88 88),(R (R Z617 u68 68) u80 80)⟩,⟨(R u93 Z1498 93),(R Z5347 u20 20),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2409 109),Z6134,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3540,(R (R Z6838 u64 64) u68 68),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3774,(R Z7169 u64 64),(R u65 Z70 65)⟩,⟨(R (R Z1036 u68 68) u88 88),(R (R Z4920 u63 63) u127 127),(R Z7796 u64 64),(R (R Z1036 u68 68) u88 88)⟩,⟨Z1819,Z5525,Z1819,Z1819⟩,⟨(R u113 Z2615 113),Z6382,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R Z323 u8 8),(R Z4159 u103 103),(R (R Z7413 u16 16) u80 80),(R Z323 u8 8)⟩,⟨Z1254,Z5103,Z1254,Z1254⟩,⟨(R u109 Z2121 109),(R (R Z5701 u63 63) u127 127),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u113 Z2927 113),Z6558,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z519,(R (R Z4466 u63 63) u127 127),(R Z7532 u44 44),Z519⟩,⟨Z1413,(R Z5250 u103 103),Z1413,Z1413⟩,⟨(R (R Z2292 u100 100) u124 124),(R Z5994 u68 68),(R (R Z2292 u100 100) u124 124),(R (R Z2292 u100 100) u124 124)⟩,⟨Z3351,(R Z6745 u68 68),Z3351,Z3351⟩⟩,⟨⟨(R Z720 u80 80),(R (R Z4788 u8 8) u20 20),Z7688,(R Z720 u80 80)⟩,⟨(R u93 Z1531 93),(R (R (R (R Z5381 u20 20) u63 63) u100 100) u127 127),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨Z2478,(R Z6186 u88 88),Z2478,Z2478⟩,⟨Z3591,(R (R Z6856 u44 44) u68 68),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3860,Z7257,(R u65 Z127 65)⟩,⟨Z1105,Z4979,(R Z7816 u64 64),Z1105⟩,⟨(R u109 Z1917 109),Z5566,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u113 Z2714 113),Z6428,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z383,(R (R Z4251 u63 63) u127 127),(R (R (R Z7437 u16 16) u44 44) u80 80),Z383⟩,⟨Z1327,Z5141,Z1327,Z1327⟩,⟨Z2170,(R (R Z5746 u63 63) u127 127),Z2170,Z2170⟩,⟨(R (R Z2995 u124 124) u126 126),Z6590,(R (R Z2995 u124 124) u126 126),(R (R Z2995 u124 124) u126 126)⟩⟩,⟨⟨Z545,(R (R (R Z4587 u63 63) u100 100) u127 127),Z7593,Z545⟩,⟨Z1447,(R (R Z5277 u102 102) u103 103),Z1447,Z1447⟩,⟨(R u109 Z2318 109),Z6034,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3427,(R (R (R Z6784 u16 16) u68 68) u80 80),Z3427,Z3427⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R (R Z4812 u8 8) u63 63) u127 127),(R Z7731 u64 64),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1606,(R Z5423 u103 103),Z1606,Z1606⟩,⟨(R u113 Z2512 113),(R Z6246 u88 88),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3644,(R Z6874 u68 68),Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3704,(R Z7017 u44 44),(R u65 Z19 65)⟩,⟨Z931,(R Z4844 u8 8),Z7754,Z931⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5460 u120 120),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2550 113),(R (R Z6316 u16 16) u80 80),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z4013 u8 8) u102 102),(R (R Z7303 u16 16) u80 80),(R u65 Z239 65)⟩,⟨Z1148,(R Z5047 u120 120),Z1148,Z1148⟩,⟨Z1995,(R (R Z5621 u102 102) u120 120),Z1995,Z1995⟩,⟨Z2794,(R Z6484 u88 88),Z2794,Z2794⟩⟩,⟨⟨Z475,(R Z4340 u103 103),(R (R (R Z7460 u16 16) u64 64) u80 80),Z475⟩,⟨Z1359,(R (R Z5186 u63 63) u127 127),Z1359,Z1359⟩,⟨Z2209,(R (R Z5819 u103 103) u120 120),Z2209,Z2209⟩,⟨(R (R u60 (R Z3077 u44 44) 60) u64 64),(R Z6638 u44 44),(R (R u60 (R Z3077 u44 44) 60) u64 64),(R (R u60 (R Z3077 u44 44) 60) u64 64)⟩⟩,⟨⟨Z573,(R (R Z4735 u8 8) u20 20),(R (R Z7651 u64 64) u88 88),Z573⟩,⟨(R u93 Z1486 93),(R Z5322 u20 20),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u62 (R u45 Z2339 45) 62),Z6092,(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩,⟨Z3501,(R (R Z6817 u64 64) u68 68),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3741,Z7099,(R u1 Z38 1)⟩,⟨Z972,(R (R (R (R Z4882 u8 8) u63 63) u103 103) u127 127),(R Z7780 u44 44),Z972⟩,⟨(R Z1762 u100 100),(R Z5495 u120 120),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u49 Z2587 49),(R (R (R Z6348 u16 16) u64 64) u80 80),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R Z295 u102 102),Z4074,(R Z7396 u64 64),(R Z295 u102 102)⟩,⟨(R Z1195 u88 88),(R (R Z5079 u20 20) u102 102),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R Z2056 u8 8),(R Z5666 u100 100),(R Z2056 u8 8),(R Z2056 u8 8)⟩,⟨Z2852,Z6534,Z2852,Z2852⟩⟩,⟨⟨Z502,(R Z4388 u102 102),(R (R Z7477 u16 16) u80 80),Z502⟩,⟨Z1393,Z5222,Z1393,Z1393⟩,⟨Z2237,(R Z5958 u68 68),Z2237,Z2237⟩,⟨Z3318,Z6690,Z3318,Z3318⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),(R (R Z4768 u8 8) u20 20),(R (R (R Z7672 u44 44) u64 64) u88 88),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u29 Z1502 29),(R Z5356 u20 20),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R (R Z2456 u44 44) u64 64),Z6146,(R (R Z2456 u44 44) u64 64),(R (R Z2456 u44 44) u64 64)⟩,⟨Z3547,(R Z6842 u68 68),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3800,(R (R Z7191 u16 16) u80 80),(R u1 Z89 1)⟩,⟨(R (R Z1041 u68 68) u88 88),(R Z4939 u20 20),(R Z7801 u44 44),(R (R Z1041 u68 68) u88 88)⟩,⟨Z1825,Z5535,Z1825,Z1825⟩,⟨Z2628,Z6390,Z2628,Z2628⟩⟩,⟨⟨Z329,(R (R Z4187 u63 63) u127 127),(R (R Z7419 u16 16) u80 80),Z329⟩,⟨Z1278,(R Z5111 u120 120),Z1278,Z1278⟩,⟨Z2136,(R (R Z5717 u102 102) u103 103),Z2136,Z2136⟩,⟨(R u113 Z2939 113),(R Z6566 u64 64),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z528,(R (R Z4510 u63 63) u127 127),(R Z7546 u44 44),Z528⟩,⟨Z1419,(R Z5259 u102 102),Z1419,Z1419⟩,⟨(R u45 Z2298 45),(R (R Z6002 u44 44) u68 68),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3357,(R Z6756 u68 68),Z3357,Z3357⟩⟩,⟨⟨(R Z745 u16 16),(R (R Z4794 u8 8) u20 20),Z7697,(R Z745 u16 16)⟩,⟨(R u29 Z1554 29),(R (R (R Z5393 u20 20) u103 103) u120 120),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R Z2485 u80 80),Z6202,(R Z2485 u80 80),(R Z2485 u80 80)⟩,⟨Z3615,(R Z6861 u68 68),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3866,(R Z7271 u64 64),(R Z139 u68 68)⟩,⟨Z1111,(R (R Z4990 u63 63) u127 127),(R Z7820 u44 44),Z1111⟩,⟨Z1934,(R (R Z5576 u63 63) u127 127),Z1934,Z1934⟩,⟨(R u62 Z2736 62),Z6438,(R u62 Z2736 62),(R u62 Z2736 62)⟩⟩,⟨⟨(R (R (R Z405 u68 68) u80 80) u88 88),(R Z4265 u20 20),(R (R (R Z7443 u16 16) u64 64) u80 80),(R (R (R Z405 u68 68) u80 80) u88 88)⟩,⟨Z1335,(R (R Z5148 u100 100) u102 102),Z1335,Z1335⟩,⟨Z2175,(R (R (R Z5764 u100 100) u103 103) u120 120),Z2175,Z2175⟩,⟨(R u60 Z3002 60),(R Z6600 u64 64),(R u60 Z3002 60),(R u60 Z3002 60)⟩⟩,⟨⟨Z550,(R Z4603 u102 102),Z7600,Z550⟩,⟨Z1456,(R (R (R Z5284 u63 63) u102 102) u127 127),Z1456,Z1456⟩,⟨(R u109 Z2322 109),Z6048,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3454,(R (R (R Z6788 u16 16) u68 68) u80 80),Z3454,Z3454⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4816 u8 8) u100 100),Z7735,(R u113 (R u65 Z875 65) 113)⟩,⟨(R (R Z1630 u16 16) u64 64),(R Z5433 u100 100),(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R u113 Z2516 113),Z6262,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3652,(R Z6879 u68 68),Z3652,Z3652⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3712,(R Z7030 u64 64),(R u65 Z23 65)⟩,⟨Z936,(R Z4852 u8 8),Z7764,Z936⟩,⟨Z1723,(R (R Z5469 u100 100) u120 120),Z1723,Z1723⟩,⟨(R u113 Z2554 113),(R (R (R Z6322 u16 16) u44 44) u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z256,(R Z4029 u8 8),Z7324,Z256⟩,⟨Z1155,Z5060,Z1155,Z1155⟩,⟨Z2001,(R (R (R Z5631 u63 63) u103 103) u127 127),Z2001,Z2001⟩,⟨(R (R (R Z2834 u103 103) u120 120) u127 127),(R (R Z6490 u64 64) u88 88),(R (R (R Z2834 u103 103) u120 120) u127 127),(R (R (R Z2834 u103 103) u120 120) u127 127)⟩⟩,⟨⟨Z483,(R Z4354 u120 120),(R (R Z7464 u16 16) u80 80),Z483⟩,⟨Z1369,(R Z5197 u20 20),Z1369,Z1369⟩,⟨Z2217,(R (R (R Z5831 u63 63) u103 103) u127 127),Z2217,Z2217⟩,⟨(R (R u62 (R Z3179 u61 61) 62) u64 64),(R (R Z6652 u44 44) u64 64),(R (R u62 (R Z3179 u61 61) 62) u64 64),(R (R u62 (R Z3179 u61 61) 62) u64 64)⟩⟩,⟨⟨Z595,(R (R Z4743 u8 8) u103 103),(R Z7656 u88 88),Z595⟩,⟨(R u93 Z1490 93),(R (R Z5330 u20 20) u100 100),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R (R Z2381 u102 102) u126 126),Z6106,(R (R Z2381 u102 102) u126 126),(R (R Z2381 u102 102) u126 126)⟩,⟨Z3524,(R (R (R Z6822 u44 44) u68 68) u88 88),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3760,Z7125,(R u1 Z42 1)⟩,⟨Z984,(R (R (R Z4897 u8 8) u63 63) u127 127),Z7785,Z984⟩,⟨Z1789,(R (R (R Z5505 u63 63) u120 120) u127 127),Z1789,Z1789⟩,⟨(R u49 Z2591 49),Z6358,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R Z299 u102 102),(R (R Z4119 u63 63) u127 127),(R (R Z7402 u16 16) u80 80),(R Z299 u102 102)⟩,⟨(R Z1199 u88 88),Z5088,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R (R (R Z2080 u102 102) u103 103) u120 120),(R (R (R Z5679 u63 63) u102 102) u127 127),(R (R (R Z2080 u102 102) u103 103) u120 120),(R (R (R Z2080 u102 102) u103 103) u120 120)⟩,⟨(R Z2861 u64 64),(R Z6542 u44 44),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨Z506,(R Z4406 u120 120),(R (R (R Z7482 u16 16) u64 64) u80 80),Z506⟩,⟨Z1402,(R (R Z5234 u63 63) u127 127),Z1402,Z1402⟩,⟨Z2241,(R (R (R Z5970 u16 16) u68 68) u80 80),Z2241,Z2241⟩,⟨Z3323,Z6702,Z3323,Z3323⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4772 u8 8),(R Z7678 u88 88),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1506 29),(R Z5366 u20 20),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R (R (R Z2460 u16 16) u44 44) u64 64),Z6162,(R (R (R Z2460 u16 16) u44 44) u64 64),(R (R (R Z2460 u16 16) u44 44) u64 64)⟩,⟨Z3566,(R (R Z6847 u64 64) u68 68),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3818,(R (R Z7199 u16 16) u80 80),(R u1 Z99 1)⟩,⟨(R u93 Z1076 93),Z4961,Z7806,(R u93 Z1076 93)⟩,⟨Z1834,(R (R Z5547 u100 100) u120 120),Z1834,Z1834⟩,⟨(R (R Z2676 u120 120) u124 124),(R Z6402 u88 88),(R (R Z2676 u120 120) u124 124),(R (R Z2676 u120 120) u124 124)⟩⟩,⟨⟨Z340,Z4206,(R (R (R Z7426 u16 16) u80 80) u88 88),Z340⟩,⟨(R u93 Z1293 93),(R Z5123 u120 120),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R Z2157 u44 44),(R (R (R Z5724 u63 63) u102 102) u127 127),(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R u62 Z2953 62),(R Z6574 u44 44),(R u62 Z2953 62),(R u62 Z2953 62)⟩⟩,⟨⟨Z535,(R Z4538 u120 120),(R Z7563 u64 64),Z535⟩,⟨(R u60 Z1426 60),(R Z5264 u120 120),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u45 Z2303 45),(R Z6012 u68 68),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3372,(R (R (R Z6764 u16 16) u68 68) u80 80),Z3372,Z3372⟩⟩,⟨⟨Z767,(R Z4801 u8 8),(R Z7712 u44 44),Z767⟩,⟨(R u29 Z1565 29),(R (R (R Z5402 u20 20) u63 63) u127 127),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2497 49),Z6212,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3619,(R (R Z6865 u44 44) u68 68),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u20 20),Z3875,Z7287,(R (R Z164 u8 8) u20 20)⟩,⟨Z1120,(R (R Z5001 u63 63) u127 127),(R (R Z7826 u44 44) u64 64),Z1120⟩,⟨Z1943,Z5587,Z1943,Z1943⟩,⟨(R u62 Z2749 62),(R Z6456 u88 88),(R u62 Z2749 62),(R u62 Z2749 62)⟩⟩,⟨⟨(R u65 Z441 65),(R (R (R Z4310 u20 20) u63 63) u127 127),(R (R Z7447 u16 16) u80 80),(R u65 Z441 65)⟩,⟨Z1344,(R Z5158 u102 102),Z1344,Z1344⟩,⟨Z2179,(R (R (R Z5782 u63 63) u100 100) u127 127),Z2179,Z2179⟩,⟨(R (R Z3046 u124 124) u127 127),Z6608,(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨Z556,Z4655,Z7608,Z556⟩,⟨(R Z1465 u124 124),(R Z5294 u120 120),(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨(R u109 Z2326 109),Z6062,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3462,(R (R (R (R Z6792 u16 16) u64 64) u68 68) u80 80),Z3462,Z3462⟩⟩,⟨⟨Z901,(R Z4821 u8 8),(R Z7740 u64 64),Z901⟩,⟨Z1645,Z5438,Z1645,Z1645⟩,⟨Z2522,Z6278,Z2522,Z2522⟩,⟨Z3671,Z6912,Z3671,Z3671⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3718,(R (R Z7069 u16 16) u80 80),(R u65 Z27 65)⟩,⟨(R Z957 u20 20),(R (R (R Z4859 u8 8) u100 100) u102 102),Z7772,(R Z957 u20 20)⟩,⟨Z1733,(R Z5476 u102 102),Z1733,Z1733⟩,⟨(R u113 Z2558 113),(R (R Z6330 u16 16) u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R Z270 u8 8),(R (R (R Z4046 u8 8) u63 63) u127 127),Z7354,(R Z270 u8 8)⟩,⟨Z1167,Z5066,Z1167,Z1167⟩,⟨Z2033,(R (R Z5642 u63 63) u127 127),Z2033,Z2033⟩,⟨(R (R (R Z2838 u103 103) u120 120) u127 127),Z6498,(R (R (R Z2838 u103 103) u120 120) u127 127),(R (R (R Z2838 u103 103) u120 120) u127 127)⟩⟩,⟨⟨Z491,(R (R Z4367 u63 63) u127 127),(R (R (R Z7468 u16 16) u44 44) u80 80),Z491⟩,⟨Z1381,Z5209,Z1381,Z1381⟩,⟨Z2223,(R Z5843 u120 120),Z2223,Z2223⟩,⟨(R u62 (R Z3183 u61 61) 62),Z6660,(R u62 (R Z3183 u61 61) 62),(R u62 (R Z3183 u61 61) 62)⟩⟩,⟨⟨(R (R Z613 u68 68) u80 80),(R Z4753 u8 8),(R Z7662 u88 88),(R (R Z613 u68 68) u80 80)⟩,⟨(R u93 Z1494 93),(R (R (R Z5339 u20 20) u63 63) u127 127),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2386 45),Z6118,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3533,(R (R (R Z6828 u64 64) u68 68) u88 88),Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3764,(R Z7152 u44 44),(R u65 Z66 65)⟩,⟨Z1017,Z4906,(R Z7790 u64 64),Z1017⟩,⟨(R (R Z1813 u100 100) u103 103),(R Z5517 u120 120),(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨(R u113 Z2605 113),(R Z6374 u44 44),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z317,Z4136,(R (R Z7408 u16 16) u80 80),Z317⟩,⟨Z1216,(R Z5094 u103 103),Z1216,Z1216⟩,⟨Z2107,(R Z5689 u120 120),Z2107,Z2107⟩,⟨Z2893,Z6550,Z2893,Z2893⟩⟩,⟨⟨Z510,(R Z4433 u102 102),(R (R (R Z7487 u16 16) u64 64) u80 80),Z510⟩,⟨Z1409,Z5240,Z1409,Z1409⟩,⟨Z2281,(R (R Z5982 u68 68) u88 88),Z2281,Z2281⟩,⟨Z3333,(R Z6731 u68 68),Z3333,Z3333⟩⟩,⟨⟨Z696,(R Z4779 u8 8),(R (R Z7684 u64 64) u88 88),Z696⟩,⟨(R u62 (R u29 Z1510 29) 62),(R (R (R Z5373 u20 20) u100 100) u102 102),(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨Z2469,(R (R Z6174 u16 16) u80 80),Z2469,Z2469⟩,⟨Z3574,(R Z6851 u68 68),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3829,Z7219,(R u1 Z103 1)⟩,⟨Z1091,Z4967,(R Z7811 u64 64),Z1091⟩,⟨(R u45 Z1879 45),(R (R (R Z5558 u63 63) u102 102) u127 127),(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R (R (R Z2680 u100 100) u120 120) u124 124),Z6420,(R (R (R Z2680 u100 100) u120 120) u124 124),(R (R (R Z2680 u100 100) u120 120) u124 124)⟩⟩,⟨⟨(R Z349 u103 103),Z4226,(R (R (R Z7431 u16 16) u80 80) u88 88),(R Z349 u103 103)⟩,⟨Z1317,(R Z5134 u120 120),Z1317,Z1317⟩,⟨(R Z2162 u44 44),(R Z5734 u120 120),(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R u62 Z2964 62),Z6582,(R u62 Z2964 62),(R u62 Z2964 62)⟩⟩,⟨⟨Z541,(R (R Z4555 u100 100) u102 102),(R (R Z7577 u64 64) u88 88),Z541⟩,⟨Z1441,(R Z5270 u100 100),Z1441,Z1441⟩,⟨(R u109 Z2314 109),(R Z6020 u68 68),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3385,(R (R (R Z6780 u16 16) u68 68) u80 80),Z3385,Z3385⟩⟩,⟨⟨(R Z774 u80 80),(R (R Z4805 u8 8) u103 103),(R (R Z7717 u44 44) u64 64),(R Z774 u80 80)⟩,⟨(R u93 Z1582 93),(R (R (R (R Z5414 u20 20) u63 63) u120 120) u127 127),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2508 113),(R (R Z6236 u16 16) u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3635,(R Z6869 u68 68),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3879,(R (R (R Z7295 u16 16) u80 80) u88 88),(R u1 Z195 1)⟩,⟨Z1139,(R (R (R Z5020 u63 63) u100 100) u127 127),(R (R Z7832 u44 44) u64 64),Z1139⟩,⟨Z1948,(R Z5599 u102 102),Z1948,Z1948⟩,⟨Z2757,(R Z6464 u88 88),Z2757,Z2757⟩⟩,⟨⟨Z455,Z4316,(R (R (R Z7452 u16 16) u64 64) u80 80),Z455⟩,⟨Z1349,(R (R Z5168 u103 103) u120 120),Z1349,Z1349⟩,⟨Z2184,(R (R (R (R Z5795 u63 63) u102 102) u103 103) u127 127),Z2184,Z2184⟩,⟨(R (R Z3050 u124 124) u127 127),Z6616,(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩,⟨⟨Z560,(R (R Z4690 u63 63) u127 127),Z7630,Z560⟩,⟨(R u29 Z1471 29),(R Z5303 u120 120),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u45 Z2331 45),(R Z6074 u44 44),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3488,(R Z6801 u68 68),Z3488,Z3488⟩⟩,⟨⟨Z908,(R Z4827 u8 8),Z7745,Z908⟩,⟨(R (R Z1656 u80 80) u88 88),(R Z5444 u100 100),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u49 Z2526 49),(R (R Z6298 u16 16) u80 80),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3677,(R (R Z6938 u16 16) u80 80),Z3677,Z3677⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3686,(R Z6974 u88 88),(R u1 Z8 1)⟩,⟨Z924,(R (R Z4839 u8 8) u100 100),(R Z7750 u44 44),Z924⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5453 u63 63) u127 127),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2531 49),(R (R Z6310 u16 16) u80 80),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u65 Z227 65),(R Z3994 u8 8),(R (R (R Z7300 u16 16) u44 44) u80 80),(R u65 Z227 65)⟩,⟨(R Z1145 u88 88),(R (R Z5041 u63 63) u127 127),Z7843,(R Z1145 u88 88)⟩,⟨Z1987,(R (R (R Z5616 u63 63) u100 100) u127 127),Z1987,Z1987⟩,⟨(R (R Z2785 u102 102) u126 126),(R Z6478 u88 88),(R (R Z2785 u102 102) u126 126),(R (R Z2785 u102 102) u126 126)⟩⟩,⟨⟨Z469,(R Z4332 u100 100),(R (R Z7457 u16 16) u80 80),Z469⟩,⟨Z1356,(R Z5179 u120 120),Z1356,Z1356⟩,⟨Z2189,(R (R Z5807 u102 102) u120 120),Z2189,Z2189⟩,⟨(R u60 Z3067 60),(R Z6630 u44 44),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨Z565,(R (R (R Z4719 u63 63) u120 120) u127 127),(R Z7646 u88 88),Z565⟩,⟨(R (R u29 Z1483 29) u61 61),(R (R Z5317 u20 20) u100 100),(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u45 Z2336 45),Z6086,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3496,(R (R Z6811 u44 44) u68 68),Z3496,Z3496⟩⟩⟩,⟨⟨⟨Z35,Z3737,(R (R Z7080 u16 16) u80 80),Z35⟩,⟨Z968,(R (R (R (R Z4875 u8 8) u63 63) u102 102) u127 127),(R Z7777 u44 44),Z968⟩,⟨(R (R Z1759 u100 100) u102 102),Z5488,(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨(R u49 Z2578 49),(R (R Z6344 u16 16) u80 80),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z285,Z4066,(R Z7387 u64 64),Z285⟩,⟨Z1186,(R Z5075 u20 20),Z1186,Z1186⟩,⟨Z2042,(R Z5655 u103 103),Z2042,Z2042⟩,⟨Z2846,Z6526,Z2846,Z2846⟩⟩,⟨⟨Z499,(R Z4384 u100 100),(R (R (R (R Z7473 u16 16) u44 44) u64 64) u80 80),Z499⟩,⟨Z1388,Z5215,Z1388,Z1388⟩,⟨Z2232,(R (R (R Z5865 u63 63) u120 120) u127 127),Z2232,Z2232⟩,⟨(R (R (R Z3315 u120 120) u124 124) u127 127),Z6674,(R (R (R Z3315 u120 120) u124 124) u127 127),(R (R (R Z3315 u120 120) u124 124) u127 127)⟩⟩,⟨⟨Z618,(R (R Z4760 u8 8) u103 103),(R (R Z7668 u44 44) u88 88),Z618⟩,⟨(R u93 Z1499 93),(R (R Z5348 u20 20) u120 120),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2412 109),Z6138,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3542,(R Z6839 u68 68),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3793,Z7180,(R u65 Z71 65)⟩,⟨(R Z1037 u88 88),Z4932,(R Z7797 u44 44),(R Z1037 u88 88)⟩,⟨Z1821,Z5526,Z1821,Z1821⟩,⟨(R u113 Z2616 113),Z6384,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R Z324 u8 8),Z4162,(R (R Z7415 u16 16) u80 80),(R Z324 u8 8)⟩,⟨(R u29 Z1255 29),Z5104,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u109 Z2122 109),(R (R (R Z5704 u63 63) u120 120) u127 127),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u113 Z2928 113),Z6560,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z522,(R (R Z4467 u63 63) u127 127),Z7534,Z522⟩,⟨Z1414,(R Z5254 u120 120),Z1414,Z1414⟩,⟨(R (R Z2293 u100 100) u124 124),(R Z5996 u68 68),(R (R Z2293 u100 100) u124 124),(R (R Z2293 u100 100) u124 124)⟩,⟨Z3352,(R Z6750 u68 68),Z3352,Z3352⟩⟩,⟨⟨(R Z721 u80 80),(R (R (R Z4789 u8 8) u20 20) u100 100),Z7689,(R Z721 u80 80)⟩,⟨(R u93 Z1532 93),(R (R Z5385 u20 20) u102 102),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨Z2482,Z6194,Z2482,Z2482⟩,⟨Z3594,(R Z6858 u68 68),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3861,Z7260,(R u65 Z128 65)⟩,⟨Z1106,Z4980,(R Z7817 u64 64),Z1106⟩,⟨(R (R Z1920 u102 102) u103 103),(R Z5568 u120 120),(R (R Z1920 u102 102) u103 103),(R (R Z1920 u102 102) u103 103)⟩,⟨(R u113 Z2719 113),Z6430,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R (R (R Z400 u68 68) u80 80) u88 88),(R Z4254 u20 20),(R (R Z7439 u16 16) u80 80),(R (R (R Z400 u68 68) u80 80) u88 88)⟩,⟨Z1328,Z5142,Z1328,Z1328⟩,⟨Z2171,(R (R (R Z5749 u63 63) u120 120) u127 127),Z2171,Z2171⟩,⟨(R Z2996 u124 124),Z6592,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨Z546,(R (R (R Z4588 u63 63) u100 100) u127 127),(R Z7596 u64 64),Z546⟩,⟨Z1450,(R Z5278 u102 102),Z1450,Z1450⟩,⟨(R u109 Z2319 109),Z6038,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3434,(R (R (R Z6785 u16 16) u68 68) u80 80),Z3434,Z3434⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4813 u8 8),(R Z7732 u64 64),(R u49 (R u1 Z850 1) 49)⟩,⟨(R Z1627 u16 16),(R Z5427 u120 120),(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u113 Z2513 113),Z6254,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3645,(R Z6875 u68 68),Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3707,(R Z7019 u44 44),(R u65 Z20 65)⟩,⟨Z932,(R (R (R Z4848 u8 8) u63 63) u127 127),Z7757,Z932⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5463 u63 63) u127 127),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2551 113),(R (R Z6318 u16 16) u80 80),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z244,(R (R Z4015 u8 8) u102 102),(R (R Z7304 u16 16) u80 80),Z244⟩,⟨Z1149,(R (R Z5050 u63 63) u127 127),Z1149,Z1149⟩,⟨Z1996,(R (R (R Z5624 u63 63) u102 102) u127 127),Z1996,Z1996⟩,⟨Z2797,(R Z6486 u88 88),Z2797,Z2797⟩⟩,⟨⟨Z476,Z4342,(R (R (R Z7461 u16 16) u44 44) u80 80),Z476⟩,⟨Z1360,(R (R (R Z5189 u63 63) u120 120) u127 127),Z1360,Z1360⟩,⟨(R Z2210 u44 44),(R (R (R Z5822 u63 63) u103 103) u127 127),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R (R u60 (R Z3078 u44 44) 60) u64 64),(R Z6640 u44 44),(R (R u60 (R Z3078 u44 44) 60) u64 64),(R (R u60 (R Z3078 u44 44) 60) u64 64)⟩⟩,⟨⟨Z579,(R Z4736 u8 8),(R Z7652 u88 88),Z579⟩,⟨(R u93 Z1487 93),(R (R Z5323 u20 20) u120 120),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2356 109),Z6094,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3505,(R (R Z6819 u68 68) u88 88),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3756,(R Z7106 u64 64),(R u1 Z39 1)⟩,⟨Z979,(R Z4884 u8 8),(R (R Z7781 u44 44) u64 64),Z979⟩,⟨Z1765,(R (R Z5498 u63 63) u127 127),Z1765,Z1765⟩,⟨(R u49 Z2588 49),Z6350,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R Z296 u102 102),Z4094,(R Z7397 u64 64),(R Z296 u102 102)⟩,⟨(R Z1196 u88 88),(R Z5081 u20 20),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R (R (R (R Z2077 u100 100) u102 102) u103 103) u120 120),(R (R (R Z5671 u63 63) u100 100) u127 127),(R (R (R (R Z2077 u100 100) u102 102) u103 103) u120 120),(R (R (R (R Z2077 u100 100) u102 102) u103 103) u120 120)⟩,⟨Z2853,Z6536,Z2853,Z2853⟩⟩,⟨⟨Z503,Z4402,(R (R (R Z7478 u16 16) u64 64) u80 80),Z503⟩,⟨Z1394,Z5224,Z1394,Z1394⟩,⟨Z2238,(R Z5960 u68 68),Z2238,Z2238⟩,⟨Z3319,Z6692,Z3319,Z3319⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z4769 u8 8),(R Z7673 u88 88),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1503 29),(R Z5357 u20 20),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R (R Z2457 u16 16) u44 44),Z6148,(R (R Z2457 u16 16) u44 44),(R (R Z2457 u16 16) u44 44)⟩,⟨Z3550,(R Z6843 u68 68),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3810,(R (R Z7193 u16 16) u80 80),(R u1 Z90 1)⟩,⟨(R u29 Z1044 29),(R Z4946 u20 20),Z7803,(R u29 Z1044 29)⟩,⟨Z1828,Z5537,Z1828,Z1828⟩,⟨(R u60 Z2645 60),Z6394,(R u60 Z2645 60),(R u60 Z2645 60)⟩⟩,⟨⟨Z331,Z4196,(R (R Z7421 u16 16) u80 80),Z331⟩,⟨(R u93 Z1281 93),(R (R Z5114 u63 63) u127 127),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2144,(R Z5718 u102 102),Z2144,Z2144⟩,⟨Z2942,(R Z6568 u64 64),Z2942,Z2942⟩⟩,⟨⟨Z529,(R (R Z4511 u63 63) u127 127),(R Z7547 u44 44),Z529⟩,⟨(R u60 Z1420 60),Z5261,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u45 Z2299 45),(R (R Z6004 u44 44) u68 68),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3359,(R Z6759 u68 68),Z3359,Z3359⟩⟩,⟨⟨(R Z747 u16 16),(R (R (R (R Z4798 u8 8) u20 20) u63 63) u127 127),Z7703,(R Z747 u16 16)⟩,⟨(R u29 Z1555 29),(R (R (R (R Z5396 u20 20) u63 63) u103 103) u127 127),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R Z2486 u80 80),(R Z6206 u44 44),(R Z2486 u80 80),(R Z2486 u80 80)⟩,⟨Z3616,(R (R Z6862 u64 64) u68 68),Z3616,Z3616⟩⟩⟩,⟨⟨⟨Z150,Z3868,(R Z7282 u64 64),Z150⟩,⟨Z1114,Z4991,(R Z7821 u44 44),Z1114⟩,⟨Z1936,(R Z5577 u120 120),Z1936,Z1936⟩,⟨(R u62 Z2742 62),Z6442,(R u62 Z2742 62),(R u62 Z2742 62)⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4274 u20 20) u100 100),(R (R Z7444 u16 16) u80 80),(R u1 Z408 1)⟩,⟨Z1336,(R Z5150 u100 100),Z1336,Z1336⟩,⟨Z2176,(R (R (R (R Z5767 u63 63) u100 100) u103 103) u127 127),Z2176,Z2176⟩,⟨(R u60 Z3007 60),(R Z6602 u44 44),(R u60 Z3007 60),(R u60 Z3007 60)⟩⟩,⟨⟨Z551,(R (R Z4607 u102 102) u120 120),Z7601,Z551⟩,⟨(R Z1461 u124 124),(R Z5285 u103 103),(R Z1461 u124 124),(R Z1461 u124 124)⟩,⟨(R u109 Z2323 109),Z6050,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3456,(R (R (R Z6789 u16 16) u68 68) u80 80),Z3456,Z3456⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4817 u8 8) u102 102),Z7736,(R u113 (R u65 Z876 65) 113)⟩,⟨(R (R Z1631 u16 16) u64 64),(R Z5434 u102 102),(R (R Z1631 u16 16) u64 64),(R (R Z1631 u16 16) u64 64)⟩,⟨(R u113 Z2517 113),Z6270,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3653,(R (R Z6880 u64 64) u68 68),Z3653,Z3653⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3713,(R (R Z7053 u16 16) u80 80),(R u65 Z24 65)⟩,⟨Z953,(R Z4854 u8 8),(R Z7765 u64 64),Z953⟩,⟨Z1725,(R (R (R Z5472 u63 63) u100 100) u127 127),Z1725,Z1725⟩,⟨(R u113 Z2555 113),(R (R (R Z6324 u16 16) u44 44) u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z265,(R Z4031 u8 8),(R Z7335 u88 88),Z265⟩,⟨Z1158,Z5062,Z1158,Z1158⟩,⟨Z2030,Z5633,Z2030,Z2030⟩,⟨(R (R Z2835 u120 120) u127 127),(R (R Z6492 u64 64) u88 88),(R (R Z2835 u120 120) u127 127),(R (R Z2835 u120 120) u127 127)⟩⟩,⟨⟨Z486,(R Z4355 u120 120),(R (R Z7465 u16 16) u80 80),Z486⟩,⟨Z1374,(R (R Z5199 u20 20) u102 102),Z1374,Z1374⟩,⟨Z2219,(R (R (R (R Z5834 u63 63) u103 103) u120 120) u127 127),Z2219,Z2219⟩,⟨(R (R u62 (R Z3180 u61 61) 62) u64 64),Z6654,(R (R u62 (R Z3180 u61 61) 62) u64 64),(R (R u62 (R Z3180 u61 61) 62) u64 64)⟩⟩,⟨⟨Z601,(R Z4744 u8 8),(R (R Z7659 u64 64) u88 88),Z601⟩,⟨(R u93 Z1491 93),(R (R Z5332 u20 20) u103 103),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨Z2382,(R (R Z6110 u16 16) u80 80),Z2382,Z2382⟩,⟨Z3527,(R (R Z6823 u68 68) u88 88),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3761,(R Z7145 u44 44),(R u1 Z43 1)⟩,⟨Z985,(R (R (R (R Z4900 u8 8) u63 63) u120 120) u127 127),(R Z7786 u64 64),Z985⟩,⟨Z1791,Z5509,Z1791,Z1791⟩,⟨(R u113 Z2602 113),Z6362,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z300,(R Z4126 u20 20),(R (R Z7403 u16 16) u80 80),Z300⟩,⟨Z1203,Z5089,Z1203,Z1203⟩,⟨(R (R (R Z2081 u100 100) u103 103) u120 120),(R Z5681 u103 103),(R (R (R Z2081 u100 100) u103 103) u120 120),(R (R (R Z2081 u100 100) u103 103) u120 120)⟩,⟨(R Z2864 u64 64),(R Z6544 u44 44),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨Z507,(R Z4407 u120 120),(R (R Z7484 u16 16) u80 80),Z507⟩,⟨Z1406,(R Z5237 u100 100),Z1406,Z1406⟩,⟨Z2269,(R Z5974 u68 68),Z2269,Z2269⟩,⟨Z3325,Z6704,Z3325,Z3325⟩⟩,⟨⟨Z671,(R Z4773 u8 8),(R Z7679 u88 88),Z671⟩,⟨(R u62 (R u29 Z1507 29) 62),(R Z5368 u20 20),(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R (R (R Z2461 u16 16) u44 44) u64 64),Z6170,(R (R (R Z2461 u16 16) u44 44) u64 64),(R (R (R Z2461 u16 16) u44 44) u64 64)⟩,⟨Z3569,(R Z6848 u68 68),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3821,(R (R Z7200 u16 16) u80 80),(R u1 Z100 1)⟩,⟨(R u93 Z1077 93),(R Z4962 u120 120),(R Z7807 u64 64),(R u93 Z1077 93)⟩,⟨Z1837,(R (R (R Z5550 u63 63) u100 100) u127 127),Z1837,Z1837⟩,⟨(R (R Z2677 u100 100) u120 120),Z6410,(R (R Z2677 u100 100) u120 120),(R (R Z2677 u100 100) u120 120)⟩⟩,⟨⟨Z343,(R Z4215 u100 100),(R (R (R (R Z7427 u16 16) u44 44) u80 80) u88 88),Z343⟩,⟨Z1304,(R (R Z5126 u63 63) u127 127),Z1304,Z1304⟩,⟨(R Z2158 u44 44),(R Z5727 u103 103),(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨(R u62 (R u60 Z2958 60) 62),(R Z6576 u44 44),(R u62 (R u60 Z2958 60) 62),(R u62 (R u60 Z2958 60) 62)⟩⟩,⟨⟨Z536,(R (R Z4550 u63 63) u127 127),(R Z7565 u64 64),Z536⟩,⟨(R u60 Z1429 60),(R (R Z5267 u63 63) u127 127),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u45 Z2305 45),(R Z6014 u68 68),(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3373,(R Z6774 u68 68),Z3373,Z3373⟩⟩,⟨⟨(R Z771 u80 80),(R Z4802 u8 8),(R Z7713 u44 44),(R Z771 u80 80)⟩,⟨(R u29 Z1567 29),(R (R (R Z5407 u20 20) u63 63) u127 127),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2505 49),Z6218,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3620,(R (R Z6866 u44 44) u68 68),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3876,(R Z7291 u64 64),(R Z165 u20 20)⟩,⟨Z1128,Z5006,(R Z7828 u44 44),Z1128⟩,⟨Z1945,(R Z5589 u102 102),Z1945,Z1945⟩,⟨Z2750,(R Z6458 u88 88),Z2750,Z2750⟩⟩,⟨⟨(R u65 Z446 65),Z4313,(R (R Z7448 u16 16) u80 80),(R u65 Z446 65)⟩,⟨Z1345,(R Z5159 u102 102),Z1345,Z1345⟩,⟨Z2180,(R (R (R (R Z5785 u63 63) u100 100) u120 120) u127 127),Z2180,Z2180⟩,⟨(R (R Z3047 u124 124) u127 127),Z6609,(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨Z557,(R Z4659 u120 120),(R Z7611 u64 64),Z557⟩,⟨(R u29 Z1468 29),(R (R Z5297 u63 63) u127 127),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2328 109),Z6066,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3463,(R Z6793 u68 68),Z3463,Z3463⟩⟩,⟨⟨(R Z904 u20 20),(R (R Z4822 u8 8) u120 120),(R Z7741 u44 44),(R Z904 u20 20)⟩,⟨(R (R Z1653 u80 80) u88 88),(R Z5439 u120 120),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u49 Z2523 49),Z6286,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3672,(R (R Z6932 u16 16) u80 80),Z3672,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3719,(R (R (R Z7070 u16 16) u80 80) u88 88),(R u65 Z28 65)⟩,⟨(R Z959 u20 20),(R (R (R Z4864 u8 8) u100 100) u120 120),Z7773,(R Z959 u20 20)⟩,⟨Z1735,(R (R Z5477 u102 102) u120 120),Z1735,Z1735⟩,⟨Z2574,(R (R Z6334 u16 16) u80 80),Z2574,Z2574⟩⟩,⟨⟨Z275,(R (R (R Z4047 u8 8) u63 63) u127 127),Z7372,Z275⟩,⟨Z1169,Z5068,Z1169,Z1169⟩,⟨Z2035,(R (R Z5646 u63 63) u127 127),Z2035,Z2035⟩,⟨(R (R Z2839 u103 103) u127 127),(R Z6508 u44 44),(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨Z492,Z4374,(R (R (R Z7469 u16 16) u44 44) u80 80),Z492⟩,⟨Z1382,Z5210,Z1382,Z1382⟩,⟨Z2224,(R (R Z5846 u63 63) u127 127),Z2224,Z2224⟩,⟨(R (R (R (R Z3311 u120 120) u124 124) u126 126) u127 127),Z6662,(R (R (R (R Z3311 u120 120) u124 124) u126 126) u127 127),(R (R (R (R Z3311 u120 120) u124 124) u126 126) u127 127)⟩⟩,⟨⟨(R Z614 u80 80),(R Z4754 u8 8),(R Z7663 u88 88),(R Z614 u80 80)⟩,⟨(R u93 Z1495 93),(R (R Z5342 u20 20) u100 100),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2393 45),(R Z6122 u88 88),(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3534,(R Z6829 u68 68),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3765,(R Z7153 u44 44),(R u65 Z67 65)⟩,⟨Z1019,Z4909,Z7792,Z1019⟩,⟨(R (R Z1814 u100 100) u103 103),(R (R Z5520 u63 63) u127 127),(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R u113 Z2612 113),(R Z6376 u44 44),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z319,Z4138,(R (R Z7409 u16 16) u80 80),Z319⟩,⟨(R (R Z1224 u8 8) u20 20),Z5095,(R (R Z1224 u8 8) u20 20),(R (R Z1224 u8 8) u20 20)⟩,⟨(R u109 Z2110 109),(R (R Z5692 u63 63) u127 127),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u49 Z2895 49),Z6552,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z511,(R Z4435 u102 102),(R (R (R Z7488 u16 16) u64 64) u80 80),Z511⟩,⟨Z1410,Z5242,Z1410,Z1410⟩,⟨(R (R Z2289 u100 100) u124 124),(R (R Z5984 u68 68) u88 88),(R (R Z2289 u100 100) u124 124),(R (R Z2289 u100 100) u124 124)⟩,⟨Z3335,(R Z6734 u68 68),Z3335,Z3335⟩⟩,⟨⟨Z714,(R (R (R Z4783 u8 8) u63 63) u127 127),(R Z7685 u88 88),Z714⟩,⟨(R u93 Z1527 93),(R (R Z5375 u20 20) u100 100),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨Z2472,Z6178,Z2472,Z2472⟩,⟨Z3575,(R Z6853 u68 68),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3830,(R (R Z7237 u64 64) u88 88),(R u1 Z104 1)⟩,⟨Z1095,Z4972,Z7813,Z1095⟩,⟨(R u45 Z1880 45),(R Z5560 u103 103),(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨(R u49 Z2682 49),(R Z6422 u44 44),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R Z350 u103 103),Z4227,(R (R (R Z7432 u16 16) u80 80) u88 88),(R Z350 u103 103)⟩,⟨Z1321,(R (R Z5137 u63 63) u127 127),Z1321,Z1321⟩,⟨Z2164,(R (R Z5737 u63 63) u127 127),Z2164,Z2164⟩,⟨(R u62 Z2965 62),Z6584,(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩,⟨⟨Z542,(R (R Z4556 u100 100) u102 102),Z7589,Z542⟩,⟨Z1442,(R Z5271 u100 100),Z1442,Z1442⟩,⟨(R u109 Z2315 109),(R Z6024 u68 68),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3413,(R (R (R (R Z6781 u16 16) u68 68) u80 80) u88 88),Z3413,Z3413⟩⟩,⟨⟨Z776,(R Z4806 u8 8),(R Z7722 u64 64),Z776⟩,⟨(R u93 Z1590 93),Z5418,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2509 113),Z6238,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3639,(R Z6871 u68 68),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3881,(R (R Z7296 u16 16) u80 80),(R u1 Z200 1)⟩,⟨Z1140,(R Z5023 u102 102),Z7833,Z1140⟩,⟨Z1949,Z5601,Z1949,Z1949⟩,⟨(R (R (R Z2781 u102 102) u120 120) u126 126),(R (R Z6466 u44 44) u88 88),(R (R (R Z2781 u102 102) u120 120) u126 126),(R (R (R Z2781 u102 102) u120 120) u126 126)⟩⟩,⟨⟨Z459,Z4318,(R (R Z7453 u16 16) u80 80),Z459⟩,⟨Z1350,(R (R (R Z5171 u63 63) u103 103) u127 127),Z1350,Z1350⟩,⟨Z2185,(R (R Z5798 u102 102) u120 120),Z2185,Z2185⟩,⟨(R Z3051 u127 127),Z6618,(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨Z561,(R (R Z4691 u63 63) u127 127),(R Z7632 u64 64),Z561⟩,⟨(R u29 Z1473 29),(R (R Z5306 u63 63) u127 127),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u62 (R u45 Z2332 45) 62),Z6078,(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,⟨Z3489,(R Z6802 u68 68),Z3489,Z3489⟩⟩,⟨⟨Z920,(R (R Z4830 u8 8) u103 103),Z7746,Z920⟩,⟨(R (R Z1657 u80 80) u88 88),(R Z5445 u102 102),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u49 Z2527 49),(R (R Z6300 u16 16) u80 80),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3679,(R (R Z6940 u16 16) u80 80),Z3679,Z3679⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3691,(R (R Z6975 u44 44) u88 88),(R u1 Z9 1)⟩,⟨Z926,(R (R Z4840 u8 8) u102 102),(R Z7751 u44 44),Z926⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5455 u102 102),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2532 49),(R (R Z6312 u16 16) u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4002 u8 8),(R (R Z7301 u16 16) u80 80),(R u65 Z232 65)⟩,⟨Z1146,(R Z5043 u120 120),(R Z7845 u64 64),Z1146⟩,⟨Z1990,(R Z5618 u102 102),Z1990,Z1990⟩,⟨(R (R (R Z2786 u102 102) u120 120) u126 126),(R Z6480 u88 88),(R (R (R Z2786 u102 102) u120 120) u126 126),(R (R (R Z2786 u102 102) u120 120) u126 126)⟩⟩,⟨⟨Z471,(R Z4334 u102 102),(R (R Z7458 u16 16) u80 80),Z471⟩,⟨Z1357,(R (R Z5182 u63 63) u127 127),Z1357,Z1357⟩,⟨Z2203,(R (R (R Z5810 u63 63) u102 102) u127 127),Z2203,Z2203⟩,⟨(R (R u60 Z3074 60) u64 64),(R Z6632 u44 44),(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨Z567,(R Z4733 u8 8),(R Z7647 u88 88),Z567⟩,⟨(R u93 Z1484 93),(R (R Z5318 u20 20) u102 102),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u62 (R u45 Z2337 45) 62),Z6088,(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩,⟨Z3498,(R Z6813 u68 68),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3738,(R (R (R Z7081 u16 16) u64 64) u80 80),(R u1 Z36 1)⟩,⟨Z969,(R (R Z4876 u8 8) u103 103),(R Z7778 u44 44),Z969⟩,⟨(R (R Z1760 u100 100) u102 102),(R Z5490 u120 120),(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨(R u49 Z2579 49),(R (R (R Z6345 u16 16) u64 64) u80 80),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z287,Z4070,(R Z7394 u64 64),Z287⟩,⟨Z1190,(R Z5076 u20 20),Z1190,Z1190⟩,⟨Z2044,(R Z5659 u120 120),Z2044,Z2044⟩,⟨Z2847,Z6528,Z2847,Z2847⟩⟩,⟨⟨Z500,(R Z4385 u102 102),(R (R Z7474 u16 16) u80 80),Z500⟩,⟨Z1389,(R Z5218 u120 120),Z1389,Z1389⟩,⟨Z2235,(R Z5954 u68 68),Z2235,Z2235⟩,⟨(R (R (R Z3316 u120 120) u124 124) u126 126),Z6676,(R (R (R Z3316 u120 120) u124 124) u126 126),(R (R (R Z3316 u120 120) u124 124) u126 126)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z4761 u8 8),(R (R Z7669 u44 44) u88 88),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1500,(R (R (R Z5351 u20 20) u63 63) u127 127),Z1500,Z1500⟩,⟨(R u109 Z2421 109),Z6140,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3545,(R Z6840 u68 68),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R Z87 u68 68),Z3794,Z7183,(R Z87 u68 68)⟩,⟨(R (R Z1038 u68 68) u88 88),(R Z4933 u120 120),(R Z7798 u44 44),(R (R Z1038 u68 68) u88 88)⟩,⟨Z1822,(R (R Z5531 u63 63) u127 127),Z1822,Z1822⟩,⟨(R u113 Z2617 113),Z6386,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R Z325 u8 8),Z4163,(R (R (R Z7416 u16 16) u44 44) u80 80),(R Z325 u8 8)⟩,⟨(R u29 Z1260 29),(R Z5107 u103 103),(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R u109 Z2128 109),(R (R Z5708 u100 100) u102 102),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u113 Z2933 113),Z6562,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z524,Z4487,Z7535,Z524⟩,⟨Z1416,(R (R Z5257 u63 63) u127 127),Z1416,Z1416⟩,⟨(R (R Z2294 u100 100) u124 124),(R Z5998 u68 68),(R (R Z2294 u100 100) u124 124),(R (R Z2294 u100 100) u124 124)⟩,⟨Z3353,(R Z6751 u68 68),Z3353,Z3353⟩⟩,⟨⟨Z722,(R (R (R Z4791 u8 8) u20 20) u103 103),(R Z7690 u44 44),Z722⟩,⟨(R u93 Z1534 93),(R (R (R Z5386 u20 20) u102 102) u120 120),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R Z2483 u80 80),Z6196,(R Z2483 u80 80),(R Z2483 u80 80)⟩,⟨Z3613,(R Z6859 u68 68),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3863,Z7267,(R u65 Z129 65)⟩,⟨Z1107,(R Z4981 u100 100),(R Z7818 u44 44),Z1107⟩,⟨Z1930,(R (R Z5571 u63 63) u127 127),Z1930,Z1930⟩,⟨Z2731,Z6432,Z2731,Z2731⟩⟩,⟨⟨(R (R Z402 u68 68) u88 88),(R Z4258 u20 20),(R (R Z7441 u16 16) u80 80),(R (R Z402 u68 68) u88 88)⟩,⟨Z1329,(R Z5144 u120 120),Z1329,Z1329⟩,⟨Z2172,(R (R (R Z5757 u100 100) u102 102) u120 120),Z2172,Z2172⟩,⟨(R (R Z2998 u124 124) u126 126),Z6594,(R (R Z2998 u124 124) u126 126),(R (R Z2998 u124 124) u126 126)⟩⟩,⟨⟨Z547,(R Z4594 u102 102),Z7597,Z547⟩,⟨Z1451,(R Z5280 u102 102),Z1451,Z1451⟩,⟨(R u109 Z2320 109),(R (R Z6042 u16 16) u80 80),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3451,(R (R (R (R Z6786 u16 16) u44 44) u68 68) u80 80),Z3451,Z3451⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4814 u8 8),Z7733,(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1628 u64 64),(R (R Z5430 u63 63) u127 127),(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u113 Z2514 113),Z6256,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3649,(R (R Z6877 u64 64) u68 68),Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3708,(R Z7020 u44 44),(R u65 Z21 65)⟩,⟨Z933,(R (R Z4849 u8 8) u100 100),(R Z7758 u64 64),Z933⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5464 u100 100) u102 102),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2552 113),(R (R Z6320 u16 16) u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z247,(R (R Z4019 u8 8) u103 103),(R (R Z7305 u16 16) u80 80),Z247⟩,⟨Z1151,(R (R (R Z5053 u63 63) u120 120) u127 127),Z1151,Z1151⟩,⟨Z1998,(R Z5626 u103 103),Z1998,Z1998⟩,⟨Z2806,(R Z6488 u88 88),Z2806,Z2806⟩⟩,⟨⟨Z477,Z4343,(R (R Z7462 u16 16) u80 80),Z477⟩,⟨Z1363,(R Z5193 u20 20),Z1363,Z1363⟩,⟨(R Z2211 u44 44),(R (R (R Z5827 u63 63) u103 103) u127 127),(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z6646 u44 44),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R (R Z588 u16 16) u44 44),(R Z4737 u8 8),(R (R Z7653 u44 44) u88 88),(R (R Z588 u16 16) u44 44)⟩,⟨(R u93 Z1488 93),(R (R (R Z5326 u20 20) u63 63) u127 127),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2359 109),Z6096,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3506,(R (R Z6820 u68 68) u88 88),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3758,(R Z7110 u88 88),(R u1 Z40 1)⟩,⟨Z980,(R (R (R Z4888 u8 8) u63 63) u127 127),Z7782,Z980⟩,⟨Z1770,(R Z5499 u120 120),Z1770,Z1770⟩,⟨(R u49 Z2589 49),Z6352,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R Z297 u102 102),(R Z4106 u120 120),(R (R (R Z7399 u16 16) u80 80) u88 88),(R Z297 u102 102)⟩,⟨(R Z1197 u88 88),(R (R Z5084 u20 20) u120 120),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R (R (R Z2078 u100 100) u102 102) u103 103),(R Z5674 u102 102),(R (R (R Z2078 u100 100) u102 102) u103 103),(R (R (R Z2078 u100 100) u102 102) u103 103)⟩,⟨Z2856,Z6538,Z2856,Z2856⟩⟩,⟨⟨Z504,Z4403,(R (R Z7480 u16 16) u80 80),Z504⟩,⟨Z1395,Z5230,Z1395,Z1395⟩,⟨Z2239,(R Z5962 u68 68),Z2239,Z2239⟩,⟨Z3320,Z6694,Z3320,Z3320⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z4770 u8 8),(R Z7674 u88 88),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u62 (R u29 Z1504 29) 62),(R (R (R Z5362 u20 20) u63 63) u127 127),(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R (R (R Z2458 u16 16) u44 44) u64 64),Z6154,(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R (R Z2458 u16 16) u44 44) u64 64)⟩,⟨Z3560,(R Z6845 u68 68),Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3811,(R (R (R Z7195 u16 16) u44 44) u80 80),(R u1 Z91 1)⟩,⟨Z1065,(R (R Z4948 u20 20) u120 120),Z7804,Z1065⟩,⟨Z1830,(R Z5538 u120 120),Z1830,Z1830⟩,⟨(R Z2651 u20 20),Z6396,(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨Z332,Z4202,(R (R (R Z7422 u16 16) u64 64) u80 80),Z332⟩,⟨(R u93 Z1286 93),(R Z5117 u100 100),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2146,(R Z5719 u102 102),Z2146,Z2146⟩,⟨Z2946,Z6570,Z2946,Z2946⟩⟩,⟨⟨Z530,(R Z4521 u103 103),Z7552,Z530⟩,⟨(R u60 Z1423 60),Z5262,(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u45 Z2301 45),(R Z6008 u68 68),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3363,(R Z6760 u68 68),Z3363,Z3363⟩⟩,⟨⟨(R Z748 u16 16),(R Z4799 u8 8),(R Z7704 u64 64),(R Z748 u16 16)⟩,⟨(R u29 Z1556 29),(R Z5398 u20 20),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R Z2487 u80 80),(R Z6208 u44 44),(R Z2487 u80 80),(R Z2487 u80 80)⟩,⟨Z3617,(R (R Z6863 u44 44) u68 68),Z3617,Z3617⟩⟩⟩,⟨⟨⟨Z156,Z3873,Z7283,Z156⟩,⟨Z1116,Z4995,(R (R Z7822 u44 44) u64 64),Z1116⟩,⟨Z1937,(R (R Z5580 u63 63) u127 127),Z1937,Z1937⟩,⟨(R u62 Z2743 62),(R Z6450 u88 88),(R u62 Z2743 62),(R u62 Z2743 62)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4278 u20 20) u102 102),(R (R Z7445 u16 16) u80 80),(R u65 Z434 65)⟩,⟨Z1341,(R (R Z5153 u100 100) u120 120),Z1341,Z1341⟩,⟨Z2177,(R (R (R Z5773 u63 63) u100 100) u127 127),Z2177,Z2177⟩,⟨(R u60 Z3009 60),(R Z6604 u44 44),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨Z554,(R (R (R Z4619 u63 63) u102 102) u127 127),(R Z7604 u64 64),Z554⟩,⟨(R Z1462 u124 124),(R (R Z5288 u103 103) u120 120),(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u109 Z2324 109),(R Z6054 u88 88),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3458,(R (R (R Z6790 u16 16) u68 68) u80 80),Z3458,Z3458⟩⟩,⟨⟨Z883,(R (R Z4818 u8 8) u103 103),Z7738,Z883⟩,⟨(R (R Z1632 u16 16) u64 64),Z5436,(R (R Z1632 u16 16) u64 64),(R (R Z1632 u16 16) u64 64)⟩,⟨(R u113 Z2519 113),Z6272,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3654,(R (R Z6882 u64 64) u68 68),Z3654,Z3654⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3715,Z7064,(R u65 Z25 65)⟩,⟨Z954,(R (R Z4855 u8 8) u120 120),(R Z7769 u44 44),Z954⟩,⟨Z1729,(R Z5474 u102 102),Z1729,Z1729⟩,⟨(R u113 Z2556 113),(R (R Z6326 u16 16) u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z267,(R (R Z4034 u8 8) u120 120),(R (R Z7342 u64 64) u88 88),Z267⟩,⟨Z1160,(R Z5064 u102 102),Z1160,Z1160⟩,⟨Z2031,(R (R Z5637 u63 63) u127 127),Z2031,Z2031⟩,⟨(R (R Z2836 u103 103) u120 120),Z6494,(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨Z488,(R Z4356 u120 120),(R (R Z7466 u16 16) u80 80),Z488⟩,⟨Z1377,(R Z5201 u20 20),Z1377,Z1377⟩,⟨Z2220,(R Z5839 u120 120),Z2220,Z2220⟩,⟨(R (R u62 (R Z3181 u61 61) 62) u64 64),Z6656,(R (R u62 (R Z3181 u61 61) 62) u64 64),(R (R u62 (R Z3181 u61 61) 62) u64 64)⟩⟩,⟨⟨Z607,(R (R (R Z4750 u8 8) u63 63) u127 127),(R (R Z7660 u44 44) u88 88),Z607⟩,⟨(R u93 Z1492 93),(R Z5335 u20 20),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2383 45),Z6114,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3528,(R (R Z6824 u68 68) u88 88),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3762,Z7148,(R u1 Z44 1)⟩,⟨Z986,Z4904,Z7787,Z986⟩,⟨Z1811,(R Z5512 u102 102),Z1811,Z1811⟩,⟨(R u113 Z2603 113),Z6366,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z314,Z4130,(R (R (R Z7404 u16 16) u44 44) u80 80),Z314⟩,⟨Z1205,Z5091,Z1205,Z1205⟩,⟨Z2083,(R (R (R Z5686 u63 63) u103 103) u127 127),Z2083,Z2083⟩,⟨(R Z2865 u64 64),Z6546,(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨Z508,(R (R Z4418 u63 63) u127 127),(R (R (R Z7485 u16 16) u64 64) u80 80),Z508⟩,⟨Z1407,(R Z5238 u102 102),Z1407,Z1407⟩,⟨Z2272,(R Z5976 u68 68),Z2272,Z2272⟩,⟨Z3328,(R Z6708 u64 64),Z3328,Z3328⟩⟩,⟨⟨(R Z694 u16 16),(R (R Z4775 u8 8) u102 102),(R (R Z7681 u64 64) u88 88),(R Z694 u16 16)⟩,⟨(R u29 Z1508 29),(R (R Z5369 u20 20) u120 120),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨Z2466,Z6172,Z2466,Z2466⟩,⟨Z3570,(R (R Z6849 u44 44) u68 68),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3823,(R (R (R Z7201 u16 16) u64 64) u80 80),(R u1 Z101 1)⟩,⟨(R u93 Z1082 93),(R (R Z4965 u63 63) u127 127),Z7808,(R u93 Z1082 93)⟩,⟨(R Z1839 u44 44),(R Z5553 u102 102),(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨(R (R Z2678 u100 100) u124 124),Z6414,(R (R Z2678 u100 100) u124 124),(R (R Z2678 u100 100) u124 124)⟩⟩,⟨⟨Z347,(R Z4219 u102 102),(R (R (R Z7429 u16 16) u80 80) u88 88),Z347⟩,⟨Z1307,Z5131,Z1307,Z1307⟩,⟨(R Z2159 u44 44),(R (R Z5728 u103 103) u120 120),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u62 (R u60 Z2959 60) 62),Z6578,(R u62 (R u60 Z2959 60) 62),(R u62 (R u60 Z2959 60) 62)⟩⟩,⟨⟨Z537,(R (R Z4551 u63 63) u127 127),(R Z7566 u64 64),Z537⟩,⟨(R u60 Z1432 60),(R (R Z5268 u100 100) u102 102),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R (R u45 Z2312 45) u61 61),(R Z6016 u68 68),(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,⟨Z3375,(R (R Z6778 u64 64) u68 68),Z3375,Z3375⟩⟩,⟨⟨(R Z772 u80 80),(R (R Z4803 u8 8) u100 100),(R Z7715 u44 44),(R Z772 u80 80)⟩,⟨(R u93 Z1580 93),(R (R Z5408 u20 20) u120 120),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2506 113),Z6228,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3632,(R (R Z6867 u44 44) u68 68),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u20 20),Z3877,(R (R Z7293 u16 16) u80 80),(R (R Z166 u8 8) u20 20)⟩,⟨Z1131,(R (R Z5011 u63 63) u127 127),(R Z7830 u44 44),Z1131⟩,⟨Z1946,Z5593,Z1946,Z1946⟩,⟨(R u62 Z2751 62),(R Z6460 u88 88),(R u62 Z2751 62),(R u62 Z2751 62)⟩⟩,⟨⟨(R u65 Z447 65),Z4314,(R (R Z7449 u16 16) u80 80),(R u65 Z447 65)⟩,⟨Z1347,(R (R Z5161 u102 102) u120 120),Z1347,Z1347⟩,⟨Z2182,(R (R Z5791 u102 102) u103 103),Z2182,Z2182⟩,⟨(R (R Z3048 u124 124) u127 127),Z6612,(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩,⟨⟨Z558,(R (R Z4670 u63 63) u127 127),(R Z7613 u44 44),Z558⟩,⟨(R u29 Z1469 29),Z5298,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2329,Z6070,Z2329,Z2329⟩,⟨Z3464,(R Z6797 u68 68),Z3464,Z3464⟩⟩,⟨⟨(R Z906 u20 20),(R (R (R Z4825 u8 8) u63 63) u127 127),Z7743,(R Z906 u20 20)⟩,⟨(R Z1654 u88 88),(R (R Z5442 u63 63) u127 127),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u49 Z2524 49),(R (R Z6294 u16 16) u80 80),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3674,(R (R (R Z6934 u16 16) u80 80) u88 88),Z3674,Z3674⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3722,(R (R (R Z7075 u16 16) u44 44) u80 80),(R u65 Z29 65)⟩,⟨(R Z960 u20 20),(R (R (R (R Z4867 u8 8) u63 63) u100 100) u127 127),Z7774,(R Z960 u20 20)⟩,⟨Z1736,(R (R (R Z5480 u63 63) u102 102) u127 127),Z1736,Z1736⟩,⟨Z2575,(R (R Z6336 u16 16) u80 80),Z2575,Z2575⟩⟩,⟨⟨Z276,Z4050,Z7374,Z276⟩,⟨Z1171,(R Z5069 u120 120),Z1171,Z1171⟩,⟨Z2036,(R (R (R Z5649 u63 63) u120 120) u127 127),Z2036,Z2036⟩,⟨Z2841,Z6512,Z2841,Z2841⟩⟩,⟨⟨Z496,Z4377,(R (R (R Z7470 u16 16) u44 44) u80 80),Z496⟩,⟨Z1383,Z5211,Z1383,Z1383⟩,⟨Z2225,(R (R (R Z5849 u63 63) u120 120) u127 127),Z2225,Z2225⟩,⟨(R (R (R (R Z3312 u120 120) u124 124) u126 126) u127 127),Z6664,(R (R (R (R Z3312 u120 120) u124 124) u126 126) u127 127),(R (R (R (R Z3312 u120 120) u124 124) u126 126) u127 127)⟩⟩,⟨⟨(R Z615 u68 68),(R Z4755 u8 8),(R Z7664 u88 88),(R Z615 u68 68)⟩,⟨(R u93 Z1496 93),(R (R Z5343 u20 20) u102 102),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2395 45),Z6126,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3536,(R Z6830 u68 68),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3771,Z7164,(R u65 Z68 65)⟩,⟨Z1024,(R Z4911 u100 100),(R Z7793 u64 64),Z1024⟩,⟨(R Z1815 u100 100),Z5521,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 Z2613 113),Z6378,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z320,(R Z4151 u100 100),(R (R (R Z7410 u16 16) u64 64) u80 80),Z320⟩,⟨(R (R Z1226 u8 8) u20 20),(R Z5098 u120 120),(R (R Z1226 u8 8) u20 20),(R (R Z1226 u8 8) u20 20)⟩,⟨(R u109 Z2115 109),Z5693,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u49 Z2901 49),Z6554,(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨Z512,Z4442,(R (R Z7505 u44 44) u88 88),Z512⟩,⟨Z1411,(R (R Z5246 u63 63) u127 127),Z1411,Z1411⟩,⟨(R Z2290 u100 100),(R Z5990 u68 68),(R Z2290 u100 100),(R Z2290 u100 100)⟩,⟨Z3337,(R Z6735 u68 68),Z3337,Z3337⟩⟩,⟨⟨(R Z718 u80 80),(R (R Z4785 u8 8) u20 20),(R (R Z7686 u64 64) u88 88),(R Z718 u80 80)⟩,⟨(R u93 Z1528 93),(R (R Z5377 u20 20) u100 100),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨Z2473,Z6180,Z2473,Z2473⟩,⟨Z3579,(R Z6854 u68 68),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3832,(R Z7247 u64 64),(R u65 Z125 65)⟩,⟨Z1096,(R Z4975 u120 120),(R Z7814 u64 64),Z1096⟩,⟨(R u45 Z1885 45),(R (R Z5562 u103 103) u120 120),(R u45 Z1885 45),(R u45 Z1885 45)⟩,⟨(R u113 Z2708 113),(R Z6424 u44 44),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z351 u103 103),Z4235,(R (R (R (R Z7433 u16 16) u64 64) u80 80) u88 88),(R Z351 u103 103)⟩,⟨Z1322,(R Z5139 u102 102),Z1322,Z1322⟩,⟨Z2165,(R Z5739 u120 120),Z2165,Z2165⟩,⟨(R (R Z2993 u124 124) u126 126),Z6586,(R (R Z2993 u124 124) u126 126),(R (R Z2993 u124 124) u126 126)⟩⟩,⟨⟨Z543,(R (R Z4559 u100 100) u103 103),(R Z7590 u44 44),Z543⟩,⟨Z1444,(R (R Z5273 u100 100) u120 120),Z1444,Z1444⟩,⟨(R u109 Z2316 109),(R (R Z6028 u64 64) u68 68),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3417,(R (R (R Z6782 u16 16) u68 68) u80 80),Z3417,Z3417⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4808 u8 8),Z7724,(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1591 93),Z5420,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2510 113),Z6240,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3641,(R Z6872 u68 68),Z3641,Z3641⟩⟩⟩,⟨⟨⟨Z218,(R Z3979 u8 8),(R (R Z7297 u16 16) u80 80),Z218⟩,⟨(R Z1142 u88 88),(R (R (R Z5028 u63 63) u102 102) u127 127),(R Z7836 u64 64),(R Z1142 u88 88)⟩,⟨Z1950,(R (R Z5607 u63 63) u127 127),Z1950,Z1950⟩,⟨(R (R Z2782 u120 120) u126 126),(R (R Z6468 u44 44) u88 88),(R (R Z2782 u120 120) u126 126),(R (R Z2782 u120 120) u126 126)⟩⟩,⟨⟨Z460,Z4319,(R (R (R Z7454 u16 16) u44 44) u80 80),Z460⟩,⟨Z1353,(R Z5174 u120 120),Z1353,Z1353⟩,⟨Z2186,(R (R (R Z5801 u63 63) u102 102) u127 127),Z2186,Z2186⟩,⟨(R u60 Z3054 60),Z6620,(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨Z562,(R Z4693 u120 120),(R Z7643 u88 88),Z562⟩,⟨(R u29 Z1474 29),(R (R (R Z5309 u63 63) u120 120) u127 127),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2333 45),Z6080,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3491,(R Z6803 u68 68),Z3491,Z3491⟩⟩,⟨⟨Z921,(R Z4831 u8 8),(R Z7747 u64 64),Z921⟩,⟨(R (R Z1658 u80 80) u88 88),Z5447,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u49 Z2528 49),(R (R (R Z6302 u16 16) u80 80) u88 88),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3680,(R (R Z6941 u16 16) u80 80),Z3680,Z3680⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33361 ok33361)
