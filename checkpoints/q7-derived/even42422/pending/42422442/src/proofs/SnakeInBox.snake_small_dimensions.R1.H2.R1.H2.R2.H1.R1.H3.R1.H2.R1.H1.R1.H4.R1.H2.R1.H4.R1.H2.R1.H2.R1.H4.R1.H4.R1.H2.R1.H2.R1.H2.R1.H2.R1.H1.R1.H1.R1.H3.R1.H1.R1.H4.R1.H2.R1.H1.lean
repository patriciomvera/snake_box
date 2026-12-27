import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1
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
private def s36119 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3228003) (lf 130855037943876) (lf 57349)) (node (lf 8117414155484147122316) (lf 85771571331100) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 98531217821732469624815622) (lf 8855401020266358947884) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7584161895) (lf 10402529328) (lf 7584161895) (lf 7584161895))) (node (node (lf 1122313) (lf 109964250185800) (lf 972868784883367974) (lf 1122313)) (node (lf 8633859947400709554314) (lf 7379400274593406222360) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 184725470322760) (lf 891797947497889800) (lf 184725470322760) (lf 184725470322760)) (node (lf 7986913395) (lf 130852286480464) (lf 7986913395) (lf 7986913395))) (node (node (lf 9731956875) (lf 1008892084880957468) (lf 1062977062656868432) (lf 9731956875)) (node (lf 64324987297813) (lf 8855148809891132719132) (lf 64324987297813) (lf 64324987297813)) (node (lf 6510288969) (lf 1071941932995690510) (lf 6510288969) (lf 6510288969)) (node (lf 141303352131776) (lf 9002902895471056437256) (lf 141303352131776) (lf 141303352131776))) (node (node (lf 87421443301523) (lf 900818892459933748) (lf 87421443301523) (lf 87421443301523)) (node (lf 1548349) (lf 7896017198347805163550) (lf 1548349) (lf 1548349)) (node (lf 140752589652184) (lf 14496784472) (lf 140752589652184) (lf 140752589652184)) (node (lf 3457325) (lf 10066722838) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1335435) (lf 3457393) (lf 16375513168) (lf 1335435)) (node (lf 1368227) (lf 98967321968692) (lf 1368227) (lf 1368227)) (node (lf 57730333745223) (lf 8855401021365870575662) (lf 57730333745223) (lf 57730333745223)) (node (lf 16040960235) (lf 1130512370469748792) (lf 16040960235) (lf 16040960235))) (node (node (lf 92919001325701) (lf 711652308504789016) (lf 140751984590896) (lf 92919001325701)) (node (lf 1062952877763674276) (lf 900812294651969560) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 102762974726248130400632852) (lf 140754333794312) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 7852433461) (lf 1130537662727225452) (lf 7852433461) (lf 7852433461))) (node (node (lf 79724123619464) (lf 900827138461597726) (lf 79724123619464) (lf 79724123619464)) (node (lf 12416606375) (lf 8855211860285916020764) (lf 12416606375) (lf 12416606375)) (node (lf 680011) (lf 1130511268542185492) (lf 680011) (lf 680011)) (node (lf 3547567) (lf 129751768203276) (lf 3547567) (lf 3547567))) (node (node (lf 7895918115861830975622) (lf 105564055699520) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12684992669) (lf 8855401012569777553438) (lf 12684992669) (lf 12684992669)) (node (lf 1925283) (lf 1130494776941264932) (lf 1925283) (lf 1925283)) (node (lf 3440961) (lf 1153055655092715542) (lf 3440961) (lf 3440961)))) (node (node (node (lf 78582687194285503361908741) (lf 3359103) (lf 135256305746036) (lf 78582687194285503361908741)) (node (lf 8412526040113556504708) (lf 864786795630952494) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 110514274869385) (lf 900825484228100160) (lf 110514274869385) (lf 110514274869385)) (node (lf 1957999) (lf 972885282054144068) (lf 1957999) (lf 1957999))) (node (node (lf 9597722763) (lf 89620398899224) (lf 891820483728162884) (lf 9597722763)) (node (lf 131404458746023) (lf 7895990173451506008088) (lf 131404458746023) (lf 131404458746023)) (node (lf 135804250415315) (lf 891797947766325260) (lf 135804250415315) (lf 135804250415315)) (node (lf 7986913385) (lf 675614716265152520) (lf 7986913385) (lf 7986913385))) (node (node (lf 15944596496403) (lf 11275624532) (lf 15944596496403) (lf 15944596496403)) (node (lf 3825639449) (lf 8855301932278463594524) (lf 3825639449) (lf 3825639449)) (node (lf 761941) (lf 882790749182656534) (lf 761941) (lf 761941)) (node (lf 3293455) (lf 6789140487533087719438) (lf 3293455) (lf 3293455))) (node (node (lf 101715094462601) (lf 1080973872671359048) (lf 101715094462601) (lf 101715094462601)) (node (lf 11806208975238779568176) (lf 963875884648546368) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 16443580645) (lf 1098968479434702884) (lf 16443580645) (lf 16443580645)) (node (lf 3457353) (lf 101166210285606) (lf 3457353) (lf 3457353)))) (node (node (node (lf 1543626759) (lf 107212988088350) (lf 7305793448880598712356) (lf 1543626759)) (node (lf 128104447402121) (lf 1080969473349779520) (lf 128104447402121) (lf 128104447402121)) (node (lf 15906414733) (lf 698134917183275016) (lf 15906414733) (lf 15906414733)) (node (lf 62129856913489) (lf 1130522267014070342) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 95117487743109) (lf 878296495806578716) (lf 1153040265016705092) (lf 95117487743109)) (node (lf 11289920812058490978322) (lf 8265042148516679974936) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 1777753) (lf 10403037198) (lf 1777753) (lf 1777753)) (node (lf 208914994790492) (lf 882780298319101960) (lf 208914994790492) (lf 208914994790492))) (node (node (lf 99516339658901) (lf 963864889196724268) (lf 99516339658901) (lf 99516339658901)) (node (lf 1564861) (lf 1008898686111711262) (lf 1564861) (lf 1564861)) (node (lf 1827031) (lf 11141341222) (lf 1827031) (lf 1827031)) (node (lf 3440927) (lf 891794094777827348) (lf 3440927) (lf 3440927))) (node (node (lf 1286299) (lf 774702708455473176) (lf 1286299) (lf 1286299)) (node (lf 1630403) (lf 7379508371979579588652) (lf 1630403) (lf 1630403)) (node (lf 7449927719) (lf 1044926383417786406) (lf 7449927719) (lf 7449927719)) (node (lf 3408215) (lf 16375513136) (lf 3408215) (lf 3408215))))) (node (node (node (node (lf 155659) (lf 3424615) (lf 13288210502) (lf 155659)) (node (lf 10551960982613777399822) (lf 92369581113374) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 118210990497927) (lf 7896017207143898185774) (lf 118210990497927) (lf 118210990497927)) (node (lf 128108608430249) (lf 127553751547952) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 9740205143286557491204) (lf 117657408552995) (lf 972885277557686320) (lf 9740205143286557491204)) (node (lf 59926403964941) (lf 8855139800492854706200) (lf 59926403964941) (lf 59926403964941)) (node (lf 5839167571) (lf 972862740790706184) (lf 5839167571) (lf 5839167571)) (node (lf 16443662547) (lf 138005219033168) (lf 16443662547) (lf 16443662547))) (node (node (lf 96217938927759) (lf 1080971123422527516) (lf 140753058463824) (lf 96217938927759)) (node (lf 103916265447573) (lf 900812294920405020) (lf 103916265447573) (lf 103916265447573)) (node (lf 123709622509769) (lf 1107970730014720014) (lf 123709622509769) (lf 123709622509769)) (node (lf 3219847) (lf 1098953083654373384) (lf 3219847) (lf 3219847))) (node (node (lf 10671562903) (lf 98961684193332) (lf 10671562903) (lf 10671562903)) (node (lf 532541) (lf 864777995511398430) (lf 532541) (lf 532541)) (node (lf 106994141370981130044981282) (lf 15838961772) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3244337) (lf 135249997512726) (lf 3244337) (lf 3244337)))) (node (node (node (lf 7158066364012550996100) (lf 3408249) (lf 134154915053656) (lf 7158066364012550996100)) (node (lf 10773132750418740527108) (lf 117659019640918) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 57729796874309) (lf 7896071253637961613364) (lf 57729796874309) (lf 57729796874309)) (node (lf 7584194667) (lf 1130522266074546232) (lf 7584194667) (lf 7584194667))) (node (node (lf 110512261177481) (lf 878296495538143256) (lf 140753326932016) (lf 110512261177481)) (node (lf 1062952877763625100) (lf 6420241640352802766872) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1761367) (lf 698140415009931276) (lf 1761367) (lf 1761367)) (node (lf 134706416615604) (lf 1130538762373087342) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 9731948680) (lf 963857187447791646) (lf 9731948680) (lf 9731948680)) (node (lf 16577405079) (lf 8264925057125391384604) (lf 16577405079) (lf 16577405079)) (node (lf 2056413) (lf 972862741596012564) (lf 2056413) (lf 2056413)) (node (lf 3260681) (lf 9002749775282748817420) (lf 3260681) (lf 3260681))) (node (node (lf 48929945346069) (lf 963877535526600768) (lf 48929945346069) (lf 48929945346069)) (node (lf 4362592287) (lf 94569274966060) (lf 4362592287) (lf 4362592287)) (node (lf 1876069) (lf 1130504672546062372) (lf 1876069) (lf 1876069)) (node (lf 3178821) (lf 101166076067876) (lf 3178821) (lf 3178821)))) (node (node (node (lf 13221568645) (lf 3473791) (lf 7969741127546529169444) (lf 13221568645)) (node (lf 10847144907794593103878) (lf 1008901983707070510) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 128107668906181) (lf 1008911876090396736) (lf 128107668906181) (lf 128107668906181)) (node (lf 13503521126143666995246) (lf 1130533261996294212) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 24740957888523) (lf 1008895936929988632) (lf 9002902928456405270596) (lf 24740957888523)) (node (lf 1071961176664260774) (lf 7379508360984463310872) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 135804250415303) (lf 972862741059141644) (lf 135804250415303) (lf 135804250415303)) (node (lf 7986815033) (lf 101164197019656) (lf 7986815033) (lf 7986815033))) (node (node (lf 29139004497941) (lf 123156577386563) (lf 29139004497941) (lf 29139004497941)) (node (lf 12416622745) (lf 963856087936303132) (lf 12416622745) (lf 12416622745)) (node (lf 15101304989) (lf 85222218137622) (lf 15101304989) (lf 15101304989)) (node (lf 3162391) (lf 91269397528596) (lf 3162391) (lf 3162391))) (node (node (lf 119307280490633) (lf 117660831105108) (lf 119307280490633) (lf 119307280490633)) (node (lf 141300197728441) (lf 1008916278968844360) (lf 141300197728441) (lf 141300197728441)) (node (lf 15906676933) (lf 140748495478820) (lf 15906676933) (lf 15906676933)) (node (lf 3342667) (lf 129753513033766) (lf 3342667) (lf 3342667)))) (node (node (node (lf 4764917767) (lf 94567664214060) (lf 9076680879959936892964) (lf 4764917767)) (node (lf 128105521160329) (lf 1080973871396290632) (lf 128105521160329) (lf 128105521160329)) (node (lf 15839297676) (lf 1130485978969063432) (lf 15839297676) (lf 15839297676)) (node (lf 62129722695729) (lf 1071965573368102982) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 11611021453) (lf 864780749122306076) (lf 1062958370958999622) (lf 11611021453)) (node (lf 1466515) (lf 8265105198911463276568) (lf 1466515) (lf 1466515)) (node (lf 48934106603545) (lf 747682759824424974) (lf 48934106603545) (lf 48934106603545)) (node (lf 1711431637323710524) (lf 1098953083654111240) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 702645114753925252) (lf 810743601377476654) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 2056381) (lf 7379472335485979164702) (lf 2056381) (lf 2056381)) (node (lf 12986944728738600517712) (lf 2056240) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3195173) (lf 1098959680723877908) (lf 3195173) (lf 3195173))) (node (node (lf 1286173) (lf 900803498022076440) (lf 1286173) (lf 1286173)) (node (lf 11953868501719538221060) (lf 8855247897879028072492) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 108203214782563847118569510) (lf 1130534359494672422) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (node (lf 3391835) (lf 108863999754296) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 1204357) (lf 3342697) (lf 130855172161606) (lf 1204357)) (node (lf 999903581552459926) (lf 864777999537930270) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1646665) (lf 7896071250339426730030) (lf 1646665) (lf 1646665)) (node (lf 1080992019110461640) (lf 134150821412912) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 92918464454791) (lf 123156242235488) (lf 1098987168514752560) (lf 92918464454791)) (node (lf 59926403915789) (lf 7084261376612771282968) (lf 59926403915789) (lf 59926403915789)) (node (lf 16309182611) (lf 1130533257969762312) (lf 16309182611) (lf 16309182611)) (node (lf 958579) (lf 1130534362850115672) (lf 958579) (lf 958579))) (node (node (lf 10671480971) (lf 878297595452440606) (lf 8707908156658962727000) (lf 10671480971)) (node (lf 134702591025301) (lf 1080956280015552540) (lf 134702591025301) (lf 134702591025301)) (node (lf 123159866687688) (lf 10403086356) (lf 123159866687688) (lf 123159866687688)) (node (lf 3318163) (lf 8781695088973470040072) (lf 3318163) (lf 3318163))) (node (node (lf 14429659287) (lf 963877534721294388) (lf 14429659287) (lf 14429659287)) (node (lf 4094009373) (lf 900806792530427934) (lf 4094009373) (lf 4094009373)) (node (lf 1876163) (lf 16375832692) (lf 1876163) (lf 1876163)) (node (lf 3326259) (lf 6789140491931134230550) (lf 3326259) (lf 3326259)))) (node (node (node (lf 2483101701) (lf 3219847) (lf 134155988795496) (lf 2483101701)) (node (lf 99517413531813) (lf 810742500590780460) (lf 99517413531813) (lf 99517413531813)) (node (lf 57729259970569) (lf 8265042163909842763828) (lf 57729259970569) (lf 57729259970569)) (node (lf 16175177963) (lf 1098979474550980664) (lf 16175177963) (lf 16175177963))) (node (node (lf 7379454313395251101828) (lf 810737553325326360) (lf 9002893914660080746552) (lf 7379454313395251101828)) (node (lf 61026184060943) (lf 774702704428941336) (lf 61026184060943) (lf 61026184060943)) (node (lf 65426915254295) (lf 1130493675819008012) (lf 65426915254295) (lf 65426915254295)) (node (lf 974963) (lf 140753998405750) (lf 974963) (lf 974963))) (node (node (lf 3422724115) (lf 1080971123556745246) (lf 3422724115) (lf 3422724115)) (node (lf 1107989974287270054) (lf 810733700471226396) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 1826971) (lf 1130537656821645332) (lf 1826971) (lf 1826971)) (node (lf 3178765) (lf 1153055654421626892) (lf 3178765) (lf 3178765))) (node (node (lf 31337759285257) (lf 109956800512067) (lf 31337759285257) (lf 31337759285257)) (node (lf 516127) (lf 1080959579355742254) (lf 516127) (lf 516127)) (node (lf 7047258149) (lf 972867689868099620) (lf 7047258149) (lf 7047258149)) (node (lf 3293509) (lf 118758262374436) (lf 3293509) (lf 3293509)))) (node (node (node (lf 11074183301) (lf 89620399390744) (lf 1098968476816900132) (lf 11074183301)) (node (lf 11745419399) (lf 98965710864436) (lf 11745419399) (lf 11745419399)) (node (lf 1044953874296258756) (lf 8855446067257749012544) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 132507192058031) (lf 1130537660042870852) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1206988891270258698) (lf 1080953530968047640) (lf 1044942872669454404) (lf 1206988891270258698)) (node (lf 35737416622125) (lf 8855247886883911794712) (lf 35737416622125) (lf 35737416622125)) (node (lf 135804653068439) (lf 1130533258238197772) (lf 135804653068439) (lf 135804653068439)) (node (lf 7852466233) (lf 127552476479496) (lf 7852466233) (lf 7852466233))) (node (node (lf 46731190509573) (lf 810742501865848876) (lf 46731190509573) (lf 46731190509573)) (node (lf 106115288703145) (lf 8855401011470265925660) (lf 106115288703145) (lf 106115288703145)) (node (lf 794719) (lf 1071941933532561430) (lf 794719) (lf 794719)) (node (lf 3490073) (lf 118757188632596) (lf 3490073) (lf 3490073))) (node (node (lf 972861642219094152) (lf 131948912214083) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 140750441922748) (lf 1080981569588297814) (lf 140750441922748) (lf 140750441922748)) (node (lf 15369543845) (lf 882796796832153638) (lf 15369543845) (lf 15369543845)) (node (lf 3342675) (lf 12348489776) (lf 3342675) (lf 3342675)))) (node (node (node (lf 11208302727) (lf 98966986424372) (lf 9076689887159191650340) (lf 11208302727)) (node (lf 8560118005452542083208) (lf 1008923973939626070) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 15973728454) (lf 1130493675550572552) (lf 15973728454) (lf 15973728454)) (node (lf 132507192107241) (lf 1107994370387132486) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 11611119757) (lf 900827138327379996) (lf 1153040265150922822) (lf 11611119757)) (node (lf 31339638579237) (lf 6346391615862070296604) (lf 31339638579237) (lf 31339638579237)) (node (lf 5973401673) (lf 891797947900542990) (lf 5973401673) (lf 5973401673)) (node (lf 210014640521278) (lf 882780299124572168) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 810733705035423876) (lf 900815593925050414) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 2056383) (lf 6641611579735509680158) (lf 2056383) (lf 2056383)) (node (lf 1585320401457315920) (lf 13154607172) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3326245) (lf 8560181044298291658772) (lf 3326245) (lf 3326245))) (node (node (lf 10478164998020038606860) (lf 1080947483117223960) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 15369576645) (lf 8265006130714777223212) (lf 15369576645) (lf 15369576645)) (node (lf 15638257831) (lf 1130538757541249062) (lf 15638257831) (lf 15638257831)) (node (lf 3318163) (lf 134152767569976) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1204359) (lf 3244399) (lf 14496235600) (lf 1204359)) (node (lf 319523) (lf 1008893187614048286) (lf 319523) (lf 319523)) (node (lf 40136939708425) (lf 963865983540953134) (lf 40136939708425) (lf 40136939708425)) (node (lf 1080992019110232232) (lf 17181925424) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 110512261111943) (lf 131951059927107) (lf 129749620490288) (lf 110512261111943)) (node (lf 103915460010125) (lf 8264852997332330070040) (lf 103915460010125) (lf 103915460010125)) (node (lf 64327403610133) (lf 1130537656016338952) (lf 64327403610133) (lf 64327403610133)) (node (lf 958549) (lf 1071984265065775208) (lf 958549) (lf 958549))) (node (node (lf 11745222791) (lf 864780749256523806) (lf 1153055660595642472) (lf 11745222791)) (node (lf 9002857885867424759956) (lf 7379472334386467536924) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 123159866572952) (lf 137998641790996) (lf 123159866572952) (lf 123159866572952)) (node (lf 3416479) (lf 666609713886167052) (lf 3416479) (lf 3416479))) (node (node (lf 10671546503) (lf 1080962877555081268) (lf 10671546503) (lf 10671546503)) (node (lf 12953559213) (lf 963857187447930910) (lf 12953559213) (lf 12953559213)) (node (lf 1892547) (lf 2097179) (lf 1892547) (lf 1892547)) (node (lf 3391803) (lf 8560027923010472411158) (lf 3391803) (lf 3391803)))) (node (node (node (lf 4630618117) (lf 3441021) (lf 135255768875116) (lf 4630618117)) (node (lf 125906229502117) (lf 963864887921655852) (lf 125906229502117) (lf 125906229502117)) (node (lf 57730333745161) (lf 1080962874132299828) (lf 57730333745161) (lf 57730333745161)) (node (lf 132507057823917) (lf 891820488761327684) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 1138699) (lf 900803493189935128) (lf 9003056044246666379320) (lf 1138699)) (node (lf 91277957943850287122169870) (lf 6641611576436974796824) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 103366625961301253300994070) (lf 137998104920076) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 7986798679) (lf 666607517010395144) (lf 7986798679) (lf 7986798679))) (node (node (lf 14161207443) (lf 98967321215011) (lf 14161207443) (lf 14161207443)) (node (lf 1107989973884518550) (lf 7379562406379015110684) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 1810525) (lf 747682760361295894) (lf 1810525) (lf 1810525)) (node (lf 3162383) (lf 129751902421006) (lf 3162383) (lf 3162383))) (node (node (lf 10330573028832560988180) (lf 963880284506996808) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 1564847) (lf 963869287578779700) (lf 1564847) (lf 1564847)) (node (lf 7852564549) (lf 1062939682415673380) (lf 7852564549) (lf 7852564549)) (node (lf 3227975) (lf 134151425392676) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1006706695) (lf 85771571191836) (lf 7969822192339821985828) (lf 1006706695)) (node (lf 92919941079177) (lf 900825488254632000) (lf 92919941079177) (lf 92919941079177)) (node (lf 1044953874296242312) (lf 8855401035659521736776) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 1974385) (lf 140754334285892) (lf 1974385) (lf 1974385))) (node (node (lf 9731940491) (lf 711654507528044572) (lf 140750642348100) (lf 9731940491)) (node (lf 1369155862660497452) (lf 8265006119719660945432) (lf 1369155862660497452) (lf 1369155862660497452)) (node (lf 9076798002144061571222) (lf 1130537656284774412) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1693418338862694456) (lf 17180983304) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 86321931657363) (lf 900814494413422636) (lf 86321931657363) (lf 86321931657363)) (node (lf 864792845361676440) (lf 864783498035593246) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 778271) (lf 1130538756467507222) (lf 778271) (lf 778271)) (node (lf 3490077) (lf 135249863294996) (lf 3490077) (lf 3490077))) (node (node (lf 972878684850651272) (lf 1080981571400237142) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 581699) (lf 7379481350381815316524) (lf 581699) (lf 581699)) (node (lf 7047274567) (lf 91269867634726) (lf 7047274567) (lf 7047274567)) (node (lf 3473749) (lf 14496235568) (lf 3473749) (lf 3473749)))) (node (node (node (lf 13355835527) (lf 105562780491840) (lf 8707908128071660404772) (lf 13355835527)) (node (lf 11745468587) (lf 756690509505986584) (lf 11745468587) (lf 11745468587)) (node (lf 130856783495310) (lf 828747552714588168) (lf 130856783495310) (lf 130856783495310)) (node (lf 132507124990184) (lf 138003205521488) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 25840603750407) (lf 963859940924637212) (lf 1044953867785797712) (lf 25840603750407)) (node (lf 64324987412501) (lf 7379409283991684235292) (lf 64324987412501) (lf 64324987412501)) (node (lf 6510288981) (lf 1130522263255973902) (lf 6510288981) (lf 6510288981)) (node (lf 17248944320) (lf 9076680864566774104072) (lf 17248944320) (lf 17248944320))) (node (node (lf 47830836387863) (lf 864790088797028387) (lf 47830836387863) (lf 47830836387863)) (node (lf 1400987) (lf 8264925058224903012382) (lf 1400987) (lf 1400987)) (node (lf 1153045214564942040) (lf 16845946950) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3309863) (lf 9002983966861419020308) (lf 3309863) (lf 3309863))) (node (node (lf 846763051944411276) (lf 783712106733486108) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1630279) (lf 8855337969871575646252) (lf 1630279) (lf 1630279)) (node (lf 16577781959) (lf 107762541953072) (lf 16577781959) (lf 16577781959)) (node (lf 3490145) (lf 13153992772) (lf 3490145) (lf 3490145)))))) (node (node (node (node (node (lf 90117) (lf 3260771) (lf 134153572876356) (lf 90117)) (node (lf 1302559) (lf 963856091828633628) (lf 1302559) (lf 1302559)) (node (lf 14430052551) (lf 8855446056262632734764) (lf 14430052551) (lf 14430052551)) (node (lf 7584161865) (lf 16844980272) (lf 7584161865) (lf 7584161865))) (node (node (lf 1188963496369373188) (lf 9664364579) (lf 1098979471933243440) (lf 1188963496369373188)) (node (lf 1417261) (lf 702645110390882328) (lf 1417261) (lf 1417261)) (node (lf 184725470445649) (lf 1130512367248523272) (lf 184725470445649) (lf 184725470445649)) (node (lf 7852679219) (lf 138004682096720) (lf 7852679219) (lf 7852679219))) (node (node (lf 87420906365063) (lf 1008913529384468508) (lf 1071984262045827152) (lf 87420906365063)) (node (lf 93091568025198314593337364) (lf 774711505353801756) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 53332287234073) (lf 1130534357884059662) (lf 53332287234073) (lf 53332287234073)) (node (lf 3162371) (lf 9076689871766028861448) (lf 3162371) (lf 3162371))) (node (node (lf 10268893331) (lf 900818886352986164) (lf 10268893331) (lf 10268893331)) (node (lf 4362575925) (lf 8264952079822667284510) (lf 4362575925) (lf 4362575925)) (node (lf 843877) (lf 16846094424) (lf 843877) (lf 843877)) (node (lf 3457327) (lf 108861718052886) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1597579) (lf 3482023) (lf 16509747280) (lf 1597579)) (node (lf 1400995) (lf 105564391735360) (lf 1400995) (lf 1400995)) (node (lf 48933166964745) (lf 8855446057362144362542) (lf 48933166964745) (lf 48933166964745)) (node (lf 15906726059) (lf 101165472284728) (lf 15906726059) (lf 15906726059))) (node (node (lf 110511187370117) (lf 878288798956634136) (lf 1071984262045827120) (lf 110511187370117)) (node (lf 1062944631225090188) (lf 92369177968664) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 102762974708232082422267924) (lf 698136016963354636) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 16443654372) (lf 1099009161364930670) (lf 16443654372) (lf 16443654372))) (node (node (lf 79724123619464) (lf 89620801552414) (lf 79724123619464) (lf 79724123619464)) (node (lf 12819308711) (lf 7084333436405832597532) (lf 12819308711) (lf 12819308711)) (node (lf 12765570287955020955674) (lf 891797948303196180) (lf 12765570287955020955674) (lf 12765570287955020955674)) (node (lf 3178761) (lf 134149814779916) (lf 3178761) (lf 3178761))) (node (node (lf 1253401) (lf 105558753960000) (lf 1253401) (lf 1253401)) (node (lf 864795044384964764) (lf 8855446048566051340318) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 1990851) (lf 90170355744804) (lf 1990851) (lf 1990851)) (node (lf 3506497) (lf 1153056754604359702) (lf 3506497) (lf 3506497)))) (node (node (node (lf 9463472261) (lf 3383707) (lf 17181868148) (lf 9463472261)) (node (lf 1368103) (lf 900815592649981998) (lf 1368103) (lf 1368103)) (node (lf 128107668906183) (lf 7896107289032050409536) (lf 128107668906183) (lf 128107668906183)) (node (lf 7584210991) (lf 1130522266879852612) (lf 7584210991) (lf 7584210991))) (node (node (lf 11476787339) (lf 83568521404440) (lf 7969885260326791331908) (lf 11476787339)) (node (lf 131403384938639) (lf 8264925054926368129048) (lf 131403384938639) (lf 131403384938639)) (node (lf 119311441748119) (lf 1130512367516958732) (lf 119311441748119) (lf 119311441748119)) (node (lf 7986913369) (lf 8559964864919107715080) (lf 7986913369) (lf 7986913369))) (node (node (lf 29139004465171) (lf 117660831776854) (lf 29139004465171) (lf 29139004465171)) (node (lf 4362543129) (lf 900805693018800156) (lf 4362543129) (lf 4362543129)) (node (lf 6241820701) (lf 1130511268676403222) (lf 6241820701) (lf 6241820701)) (node (lf 3178773) (lf 7969732108252646506510) (lf 3178773) (lf 3178773))) (node (node (lf 119307280507017) (lf 117653516222499) (lf 119307280507017) (lf 119307280507017)) (node (lf 1441187619047702584) (lf 1008911880922333248) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 15638241477) (lf 1130537657895387172) (lf 15638241477) (lf 15638241477)) (node (lf 3244363) (lf 107763280150566) (lf 3244363) (lf 3244363)))) (node (node (node (lf 2617368583) (lf 11275624592) (lf 7969876235535350530084) (lf 2617368583)) (node (lf 101716168319113) (lf 109960827142216) (lf 101716168319113) (lf 101716168319113)) (node (lf 15906611341) (lf 1130480481410842632) (lf 15906611341) (lf 15906611341)) (node (lf 62129856913457) (lf 1044943975603830854) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 9731940485) (lf 783715955829489692) (lf 9076843027138708570180) (lf 9731940485)) (node (lf 1482931) (lf 963853888913047576) (lf 1482931) (lf 1482931)) (node (lf 53332287348821) (lf 16845488142) (lf 53332287348821) (lf 53332287348821)) (node (lf 208914994790460) (lf 74772159791112) (lf 208914994790460) (lf 208914994790460))) (node (node (lf 99516071190661) (lf 963877534184423468) (lf 99516071190661) (lf 99516071190661)) (node (lf 1548467) (lf 1080956280149770270) (lf 1548467) (lf 1548467)) (node (lf 14967038111) (lf 16845684774) (lf 14967038111) (lf 14967038111)) (node (lf 3490079) (lf 81369229557780) (lf 3490079) (lf 3490079))) (node (node (lf 1302683) (lf 783709907710230552) (lf 1302683) (lf 1302683)) (node (lf 1728707) (lf 810742496564248620) (lf 1728707) (lf 1728707)) (node (lf 7986798663) (lf 1130531060959739942) (lf 7986798663) (lf 7986798663)) (node (lf 3424599) (lf 16509747248) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3178857) (lf 118760544075846) (lf 77978150488493595035746308)) (node (lf 86441664369572064459407374) (lf 774706006990356510) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 15503909063) (lf 8264952088618760306734) (lf 15503909063) (lf 15503909063)) (node (lf 132506789388457) (lf 138004279394352) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 1188989885655097350) (lf 117657408553027) (lf 1098986069003108400) (lf 1188989885655097350)) (node (lf 26941055082509) (lf 756691609017630744) (lf 26941055082509) (lf 26941055082509)) (node (lf 102158438002440724053245970) (lf 1130522262853320712) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16577880275) (lf 1044953871208480856) (lf 16577880275) (lf 16577880275))) (node (node (lf 10671497359) (lf 92369916772382) (lf 1071986461069115472) (lf 10671497359)) (node (lf 134702859493557) (lf 92369446404124) (lf 134702859493557) (lf 134702859493557)) (node (lf 123709622509721) (lf 1130538755930636302) (lf 123709622509721) (lf 123709622509721)) (node (lf 3227907) (lf 1107960283043332104) (lf 3227907) (lf 3227907))) (node (node (lf 118208171548823) (lf 107214463991860) (lf 118208171548823) (lf 118208171548823)) (node (lf 4094074925) (lf 7896071241543333707806) (lf 4094074925) (lf 4094074925)) (node (lf 1892581) (lf 16846258284) (lf 1892581) (lf 1892581)) (node (lf 3162419) (lf 17181098006) (lf 3162419) (lf 3162419)))) (node (node (node (lf 1089541) (lf 3424633) (lf 135254426697816) (lf 1089541)) (node (lf 10773348927599370608674) (lf 123156577779808) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 44535120437257) (lf 8265006135112823734324) (lf 44535120437257) (lf 44535120437257)) (node (lf 7584194661) (lf 1130533261190987832) (lf 7584194661) (lf 7584194661))) (node (node (lf 110512261243017) (lf 783715955561054232) (lf 1099009158747635760) (lf 110512261243017)) (node (lf 1433647) (lf 6641602569237720039448) (lf 1433647) (lf 1433647)) (node (lf 48934106587159) (lf 10403020812) (lf 48934106587159) (lf 48934106587159)) (node (lf 134706416615604) (lf 140753461534830) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 9731932296) (lf 963877533244899358) (lf 9731932296) (lf 9731932296)) (node (lf 12013854871) (lf 8855220867485170778140) (lf 12013854871) (lf 12013854871)) (node (lf 1810587) (lf 1044920335634071572) (lf 1810587) (lf 1810587)) (node (lf 3293449) (lf 1098955282677366796) (lf 3293449) (lf 3293449))) (node (node (lf 31337759301641) (lf 1008911876090257472) (lf 31337759301641) (lf 31337759301641)) (node (lf 532543) (lf 1008900885806055468) (lf 532543) (lf 532543)) (node (lf 7315726437) (lf 882795697320525860) (lf 7315726437) (lf 7315726437)) (node (lf 3195205) (lf 107763145932836) (lf 3195205) (lf 3195205)))) (node (node (node (lf 10000375941) (lf 3506559) (lf 828752495148138532) (lf 10000375941)) (node (lf 1324114368157466630) (lf 1080959577745129518) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 119310502109321) (lf 1080969471202066496) (lf 119310502109321) (lf 119310502109321)) (node (lf 16175194347) (lf 1071964473856475204) (lf 16175194347) (lf 16175194347))) (node (node (lf 24740957888517) (lf 1008889885857701912) (lf 9076689904751377694788) (lf 24740957888517)) (node (lf 1071952929991475342) (lf 810731501447970840) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 119311441649815) (lf 1044920335097200652) (lf 119311441649815) (lf 119311441649815)) (node (lf 7986683961) (lf 107761266884616) (lf 7986683961) (lf 7986683961))) (node (node (lf 46731190542357) (lf 131952670957680) (lf 46731190542357) (lf 46731190542357)) (node (lf 12953526441) (lf 1008892084881096732) (lf 12953526441) (lf 12953526441)) (node (lf 1810589) (lf 972862741730230294) (lf 1810589) (lf 1810589)) (node (lf 3211543) (lf 9932505108) (lf 3211543) (lf 3211543))) (node (node (lf 119309428007061) (lf 123151745450051) (lf 119309428007061) (lf 119309428007061)) (node (lf 106115624304824) (lf 1080973873006903368) (lf 106115624304824) (lf 106115624304824)) (node (lf 15906676901) (lf 91269867372582) (lf 15906676901) (lf 15906676901)) (node (lf 3178833) (lf 130853024677926) (lf 3178833) (lf 3178833)))) (node (node (node (lf 4765048839) (lf 107213927612460) (lf 7969885242734605287460) (lf 4765048839)) (node (lf 828755251310133384) (lf 117657408553044) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 15839494284) (lf 10402988040) (lf 15839494284) (lf 15839494284)) (node (lf 62129722499121) (lf 1130534361642156102) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 95118293049477) (lf 864776894858919964) (lf 1098987168514834502) (lf 95118293049477)) (node (lf 1990835) (lf 8855401009271242670104) (lf 1990835) (lf 1990835)) (node (lf 53332287348809) (lf 85221681004558) (lf 53332287348809) (lf 53332287348809)) (node (lf 7986864191) (lf 140746615554056) (lf 7986864191) (lf 7986864191))) (node (node (lf 810733705035423890) (lf 864786796906020910) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 1564851) (lf 774706002963824670) (lf 1564851) (lf 1564851)) (node (lf 12986944728738600517712) (lf 12349300792) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3227941) (lf 9002839851673342902292) (lf 3227941) (lf 3227941))) (node (node (lf 10478020865789331144716) (lf 83572548075544) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 11953940559313576148996) (lf 7379562415175108132908) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16040927463) (lf 1098969578946330662) (lf 16040927463) (lf 16040927463)) (node (lf 3440987) (lf 12348686392) (lf 3440987) (lf 3440987))))) (node (node (node (node (lf 1335429) (lf 3244397) (lf 134153707094086) (lf 1335429)) (node (lf 999903581552459918) (lf 900806796556959774) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 44535120453701) (lf 8265006131814288850990) (lf 44535120453701) (lf 44535120453701)) (node (lf 1080992019110461608) (lf 138005084799024) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 110510650499207) (lf 123154966773827) (lf 140750776483888) (lf 110510650499207)) (node (lf 90671650296583557193433100) (lf 7379409281792660979736) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 1089988771729391762) (lf 1071941932593037320) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 7852679253) (lf 1130537661385048152) (lf 7852679253) (lf 7852679253))) (node (node (lf 11745222795) (lf 810737553727979550) (lf 1153055659521900632) (lf 11745222795)) (node (lf 134702322458773) (lf 6420241642551826022428) (lf 134702322458773) (lf 134702322458773)) (node (lf 123159866687640) (lf 1130493676355878932) (lf 123159866687640) (lf 123159866687640)) (node (lf 3326211) (lf 9003056017858387312648) (lf 3326211) (lf 3326211))) (node (node (lf 10671546515) (lf 1008905279020367907) (lf 10671546515) (lf 10671546515)) (node (lf 499757) (lf 7896107270340352737310) (lf 499757) (lf 499757)) (node (lf 1876131) (lf 16846323828) (lf 1876131) (lf 1876131)) (node (lf 3391797) (lf 7231862349700968775702) (lf 3391797) (lf 3391797)))) (node (node (node (lf 4630585349) (lf 3375485) (lf 135255500439656) (lf 4630585349)) (node (lf 95119098552453) (lf 864785696119324716) (lf 95119098552453) (lf 95119098552453)) (node (lf 57730333810761) (lf 8855337974269622157364) (lf 57730333810761) (lf 57730333810761)) (node (lf 132507057873069) (lf 1130537659237564472) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 7379454317793297612932) (lf 810731500307120152) (lf 9002902921859335503928) (lf 7379454317793297612932)) (node (lf 25841409253391) (lf 7895981166252251250712) (lf 25841409253391) (lf 25841409253391)) (node (lf 65426781003799) (lf 747682759690207244) (lf 65426781003799) (lf 65426781003799)) (node (lf 974951) (lf 81372987424776) (lf 974951) (lf 974951))) (node (node (lf 3422740499) (lf 94569275613228) (lf 3422740499) (lf 3422740499)) (node (lf 1107989974287270038) (lf 7896017197248293535772) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 2056403) (lf 1130538756333289492) (lf 2056403) (lf 2056403)) (node (lf 3195149) (lf 90169483231246) (lf 3195149) (lf 3195149))) (node (node (lf 48929945329673) (lf 109964249694280) (lf 48929945329673) (lf 48929945329673)) (node (lf 1581247) (lf 864790095776448564) (lf 1581247) (lf 1581247)) (node (lf 7852630117) (lf 1130522264732368932) (lf 7852630117) (lf 7852630117)) (node (lf 3342661) (lf 127554355527716) (lf 3342661) (lf 3342661)))) (node (node (node (lf 13221666949) (lf 83572547936280) (lf 1107975676205858852) (lf 13221666949)) (node (lf 15503581351) (lf 963869285968166964) (lf 15503581351) (lf 15503581351)) (node (lf 972888033719779464) (lf 963880277192114248) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 16175194287) (lf 1107993270875504708) (lf 16175194287) (lf 16175194287))) (node (node (lf 1206988891270258692) (lf 1080947480969371672) (lf 1062957271447371844) (lf 1206988891270258692)) (node (lf 62125695688749) (lf 7379562404179991855128) (lf 62125695688749) (lf 62125695688749)) (node (lf 135804116066455) (lf 1071941932861472780) (lf 135804116066455) (lf 135804116066455)) (node (lf 7047159865) (lf 129751499767816) (lf 7047159865) (lf 7047159865))) (node (node (lf 46732801187861) (lf 878300894926897196) (lf 46732801187861) (lf 46732801187861)) (node (lf 106115288703129) (lf 8855446047466539712540) (lf 106115288703129) (lf 106115288703129)) (node (lf 6510338079) (lf 1098963531296833558) (lf 6510338079) (lf 6510338079)) (node (lf 3375389) (lf 129752305074196) (lf 3375389) (lf 3375389))) (node (node (lf 972878684850667668) (lf 131954482479188) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 140750441922744) (lf 1080987067146436704) (lf 140750441922744) (lf 140750441922744)) (node (lf 1892455) (lf 1130511269750145062) (lf 1892455) (lf 1892455)) (node (lf 3375445) (lf 13153894448) (lf 3375445) (lf 3375445)))) (node (node (node (lf 13355786375) (lf 98965710725172) (lf 1153030367264423972) (lf 13355786375)) (node (lf 1044936279962468488) (lf 1080981567977685078) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 14899789966) (lf 747682759421771784) (lf 14899789966) (lf 14899789966)) (node (lf 141303419363565) (lf 1130538759688732742) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 6346382602072256233604) (lf 89620667334684) (lf 8707908146763358076998) (lf 6346382602072256233604)) (node (lf 31339638579221) (lf 6420178592157042720796) (lf 31339638579221) (lf 31339638579221)) (node (lf 48934106505241) (lf 85221681266702) (lf 48934106505241) (lf 48934106505241)) (node (lf 210014103650366) (lf 7969876220142187741192) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 1237015) (lf 1008901984982138926) (lf 1237015) (lf 1237015)) (node (lf 1466539) (lf 7084333437505344225310) (lf 1466539) (lf 1466539)) (node (lf 1585320401323098192) (lf 16845930564) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3162407) (lf 9002902902068126203924) (lf 3162407) (lf 3162407))) (node (node (lf 85837127663780156267462668) (lf 711654512695427100) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 13490495621) (lf 900814489111822380) (lf 13490495621) (lf 13490495621)) (node (lf 16577847527) (lf 140748629696550) (lf 16577847527) (lf 16577847527)) (node (lf 3375457) (lf 135252279214136) (lf 3375457) (lf 3375457))))) (node (node (node (node (lf 1335431) (lf 3285391) (lf 15570108496) (lf 1335431)) (node (lf 352291) (lf 1080950781652107294) (lf 352291) (lf 352291)) (node (lf 48933703852103) (lf 1008901980485746734) (lf 48933703852103) (lf 48933703852103)) (node (lf 1080992018976014504) (lf 882806692436803640) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 84122371432581) (lf 131954482741360) (lf 130849266335792) (lf 84122371432581)) (node (lf 130304812884133) (lf 8855148807692109463576) (lf 130304812884133) (lf 130304812884133)) (node (lf 64327135043605) (lf 1107970729612066824) (lf 64327135043605) (lf 64327135043605)) (node (lf 958517) (lf 1130534363923857512) (lf 958517) (lf 958517))) (node (node (lf 11745353871) (lf 864777994370547742) (lf 11745353871) (lf 11745353871)) (node (lf 9002839869819446395028) (lf 774704903452196892) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 778333) (lf 828747553519894548) (lf 778333) (lf 778333)) (node (lf 3449251) (lf 6051207673089068548108) (lf 3449251) (lf 3449251))) (node (node (lf 118208171532423) (lf 900825483422728227) (lf 118208171532423) (lf 118208171532423)) (node (lf 12953559197) (lf 1008893184392724510) (lf 12953559197) (lf 12953559197)) (node (lf 1892515) (lf 2097307) (lf 1892515) (lf 1892515)) (node (lf 3350935) (lf 8781388851895389683734) (lf 3350935) (lf 3350935)))) (node (node (node (lf 2483200005) (lf 3473789) (lf 17181802604) (lf 2483200005)) (node (lf 6641602578041397330052) (lf 1008900884195442732) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 99135754527527676485877828) (lf 8265105214304626065460) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 16175177901) (lf 1130512371275055172) (lf 16175177901) (lf 16175177901))) (node (node (lf 1006739467) (lf 900803493190197272) (lf 1153049060304551992) (lf 1006739467)) (node (lf 96218744414351) (lf 7084333434206809341976) (lf 96218744414351) (lf 96218744414351)) (node (lf 103367511432038939215151126) (lf 828747552983023628) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16577880279) (lf 8559955857719852957704) (lf 16577880279) (lf 16577880279))) (node (node (lf 14161436819) (lf 98967322124340) (lf 14161436819) (lf 14161436819)) (node (lf 1515577) (lf 864776895999770652) (lf 1515577) (lf 1515577)) (node (lf 6510321749) (lf 1130494776001740822) (lf 6510321749) (lf 6510321749)) (node (lf 3211535) (lf 130851414065166) (lf 3211535) (lf 3211535))) (node (node (lf 10330573028832560971784) (lf 1008916274136809507) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 1564831) (lf 1008905283852566580) (lf 1564831) (lf 1564831)) (node (lf 7852564517) (lf 1130533259848810532) (lf 7852564517) (lf 7852564517)) (node (lf 3260743) (lf 135250937036836) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1543577607) (lf 107212853870620) (lf 8560118002699601379364) (lf 1543577607)) (node (lf 128104447402149) (lf 105562780631104) (lf 128104447402149) (lf 128104447402149)) (node (lf 1486246156182241290) (lf 1008923970718318676) (lf 1486246156182241290) (lf 1486246156182241290)) (node (lf 62129856946281) (lf 108862053679174) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 95118293049483) (lf 878288799225069596) (lf 8560262135479863541828) (lf 95118293049483)) (node (lf 1369155863667154990) (lf 8855301930079440338968) (lf 1369155863667154990) (lf 1369155863667154990)) (node (lf 9076770979996205891734) (lf 1107970729880502284) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1693417238545760312) (lf 7305649318299359805448) (lf 1693417238545760312) (lf 1693417238545760312))) (node (node (lf 99516071190675) (lf 900827139401121836) (lf 99516071190675) (lf 99516071190675)) (node (lf 516157) (lf 900812295054622750) (lf 516157) (lf 516157)) (node (lf 15101321431) (lf 140747891458070) (lf 15101321431) (lf 15101321431)) (node (lf 3522845) (lf 17181081620) (lf 3522845) (lf 3522845))) (node (node (lf 237595) (lf 702645114417414168) (lf 237595) (lf 237595)) (node (lf 614467) (lf 8264925065921484406828) (lf 614467) (lf 614467)) (node (lf 7047274535) (lf 137999850012710) (lf 7047274535) (lf 7047274535)) (node (lf 3490133) (lf 15570108464) (lf 3490133) (lf 3490133)))) (node (node (node (lf 11208417415) (lf 109960827043875) (lf 1153055656032239652) (lf 11208417415)) (node (lf 11611234443) (lf 6346382606463792283672) (lf 11611234443) (lf 11611234443)) (node (lf 62128917192777) (lf 1130504670667014152) (lf 62128917192777) (lf 62128917192777)) (node (lf 140753663541484) (lf 127553751547984) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 1215997189164187654) (lf 963856087936163868) (lf 1062968266563715152) (lf 1215997189164187654)) (node (lf 31339638464533) (lf 711654508668895260) (lf 31339638464533) (lf 31339638464533)) (node (lf 53332287332377) (lf 1044920335231418382) (lf 53332287332377) (lf 53332287332377)) (node (lf 17248813248) (lf 891787498379329544) (lf 17248813248) (lf 17248813248))) (node (node (lf 47830836371475) (lf 864790095440904244) (lf 47830836371475) (lf 47830836371475)) (node (lf 2056363) (lf 7084360459103108497438) (lf 2056363) (lf 2056363)) (node (lf 123709958095064) (lf 1269840) (lf 123709958095064) (lf 123709958095064)) (node (lf 3326247) (lf 9003056024455457079316) (lf 3326247) (lf 3326247))) (node (node (lf 990878240020267148) (lf 810733704497758236) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 12027736550504451858498) (lf 963864884029325356) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 16577781927) (lf 138001863180336) (lf 16577781927) (lf 16577781927)) (node (lf 3514795) (lf 118760409858116) (lf 3514795) (lf 3514795)))))) (node (node (node (node (node (lf 286725) (lf 3309923) (lf 135253084520516) (lf 286725)) (node (lf 10551960965571011592206) (lf 1008892088102420508) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 15503794375) (lf 7084360467899201519662) (lf 15503794375) (lf 15503794375)) (node (lf 13282160193960349040712) (lf 118757658394672) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 9740205143286557491204) (lf 9664364611) (lf 140749836845104) (lf 9740205143286557491204)) (node (lf 26941055131661) (lf 7895909108658213191704) (lf 26941055131661) (lf 26941055131661)) (node (lf 1513271053890756680) (lf 85221278613512) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 7986896947) (lf 134150821412944) (lf 7986896947) (lf 7986896947))) (node (node (lf 96216999387271) (lf 1080953531236483100) (lf 1099005860212703312) (lf 96216999387271)) (node (lf 93091568025198314593222676) (lf 810740302372831260) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 6510288921) (lf 1098963530759962638) (lf 6510288921) (lf 6510288921)) (node (lf 3187075) (lf 972852292208951304) (lf 3187075) (lf 3187075))) (node (node (lf 118207768879251) (lf 98961684070435) (lf 118207768879251) (lf 118207768879251)) (node (lf 4362575917) (lf 8855247890182446678046) (lf 4362575917) (lf 4362575917)) (node (lf 876645) (lf 15570526312) (lf 876645) (lf 876645)) (node (lf 3178801) (lf 118757322850326) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1335443) (lf 3252619) (lf 2097232) (lf 1335443)) (node (lf 1466531) (lf 109962438246472) (lf 1466531) (lf 1466531)) (node (lf 57729259986953) (lf 7379562419573154644020) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040943787) (lf 138001057972280) (lf 16040943787) (lf 16040943787))) (node (node (lf 92919001391241) (lf 92369916723224) (lf 140753058463792) (lf 92919001391241)) (node (lf 1062952877763674252) (lf 963862689435271192) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 102762974726246480931749908) (lf 698139315498287116) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 134706416615604) (lf 1130537662861443182) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 79724123619464) (lf 86867056287774) (lf 79724123619464) (lf 79724123619464)) (node (lf 12416508055) (lf 783712102706954268) (lf 12416508055) (lf 12416508055)) (node (lf 1827037) (lf 1130512368053829652) (lf 1827037) (lf 1827037)) (node (lf 3211529) (lf 135249326424076) (lf 3211529) (lf 3211529))) (node (node (lf 13745439023113) (lf 107215269298240) (lf 13745439023113) (lf 13745439023113)) (node (lf 1564735) (lf 783720904437121068) (lf 1564735) (lf 1564735)) (node (lf 1990819) (lf 137999715532836) (lf 1990819) (lf 1990819)) (node (lf 3522881) (lf 91270471270436) (lf 3522881) (lf 3522881)))) (node (node (node (lf 10000343173) (lf 3408255) (lf 17181884534) (lf 10000343173)) (node (lf 1324083581831888902) (lf 95667175981102) (lf 1324083581831888902) (lf 1324083581831888902)) (node (lf 119310502125705) (lf 8265042170506912530496) (lf 119310502125705) (lf 119310502125705)) (node (lf 7449960495) (lf 1044942876092203076) (lf 7449960495) (lf 7449960495))) (node (node (lf 765696608578928779) (lf 107212584943640) (lf 8560181070686570725444) (lf 765696608578928779)) (node (lf 131404458745999) (lf 8855220865286147522584) (lf 131404458745999) (lf 131404458745999)) (node (lf 122610110881991) (lf 85221547048972) (lf 122610110881991) (lf 122610110881991)) (node (lf 7986913337) (lf 90169080578056) (lf 7986913337) (lf 7986913337))) (node (node (lf 46731190509587) (lf 123156577386531) (lf 46731190509587) (lf 46731190509587)) (node (lf 12953526453) (lf 7896107269240841109532) (lf 12953526453) (lf 12953526453)) (node (lf 761885) (lf 891797948437413910) (lf 761885) (lf 761885)) (node (lf 3277077) (lf 9003074035555431710734) (lf 3277077) (lf 3277077))) (node (node (lf 119309428007063) (lf 117658683621460) (lf 119309428007063) (lf 119309428007063)) (node (lf 1441187619047702576) (lf 109962437754952) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 15638241445) (lf 1107975678689460260) (lf 15638241445) (lf 15638241445)) (node (lf 3260747) (lf 108862791794726) (lf 3260747) (lf 3260747)))) (node (node (node (lf 4764852231) (lf 13087604880) (lf 8560172045895129923620) (lf 4764852231)) (node (lf 128105521160357) (lf 963880281084444744) (lf 128105521160357) (lf 128105521160357)) (node (lf 15839494340) (lf 698136016694919176) (lf 15839494340) (lf 15839494340)) (node (lf 62129856716849) (lf 1130531063107223622) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 95118293082253) (lf 878297595318222876) (lf 9003074065242245660740) (lf 95118293082253)) (node (lf 12148170899) (lf 1008889885857841176) (lf 12148170899) (lf 12148170899)) (node (lf 48934106603593) (lf 738675560569667598) (lf 48934106603593) (lf 48934106603593)) (node (lf 208914994659388) (lf 1044909887320358920) (lf 208914994659388) (lf 208914994659388))) (node (node (lf 99516339626117) (lf 1008900885470511148) (lf 99516339626117) (lf 99516339626117)) (node (lf 1548459) (lf 6641602572536254922782) (lf 1548459) (lf 1548459)) (node (lf 1826975) (lf 393243) (lf 1826975) (lf 1826975)) (node (lf 3522847) (lf 1044916484390125588) (lf 3522847) (lf 3522847))) (node (node (lf 1269907) (lf 810731505474502680) (lf 1269907) (lf 1269907)) (node (lf 1613893) (lf 7896017206044386557996) (lf 1613893) (lf 1613893)) (node (lf 7986798631) (lf 1130533259983028262) (lf 7986798631) (lf 7986798631)) (node (lf 3490135) (lf 2097200) (lf 3490135) (lf 3490135))))) (node (node (node (node (lf 1106053) (lf 3211625) (lf 127556637229126) (lf 1106053)) (node (lf 855771350710796430) (lf 783713206245113886) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 14430036103) (lf 7379562416274619760686) (lf 14430036103) (lf 14430036103)) (node (lf 128108474212521) (lf 138004547862576) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 1188989885655097348) (lf 117660831580246) (lf 140750642249776) (lf 1188989885655097348)) (node (lf 59926672416805) (lf 6420178589958019465240) (lf 59926672416805) (lf 59926672416805)) (node (lf 16309215443) (lf 1044920334828765192) (lf 16309215443) (lf 16309215443)) (node (lf 9224480056519836713138) (lf 1130533263338471512) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 11745239183) (lf 774708756708950046) (lf 1099008059235991632) (lf 11745239183)) (node (lf 101716973625493) (lf 963862689703706652) (lf 101716973625493) (lf 101716973625493)) (node (lf 119311441666201) (lf 140747891392526) (lf 119311441666201) (lf 119311441666201)) (node (lf 3260675) (lf 8707836055084459556872) (lf 3260675) (lf 3260675))) (node (node (lf 10268893319) (lf 963869282075574307) (lf 10268893319) (lf 10268893319)) (node (lf 4094074909) (lf 8265006123018195828766) (lf 4094074909) (lf 4094074909)) (node (lf 1925349) (lf 15973179502) (lf 1925349) (lf 1925349)) (node (lf 3277107) (lf 6125057705276382412822) (lf 3277107) (lf 3277107)))) (node (node (node (lf 872488965) (lf 3449251) (lf 17181638744) (lf 872488965)) (node (lf 10773348923200854310916) (lf 131952670802032) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 57730333745221) (lf 8855301945472603127860) (lf 57730333745221) (lf 57730333745221)) (node (lf 7584194605) (lf 1071957876786708536) (lf 7584194605) (lf 7584194605))) (node (node (lf 6198790635083801870468) (lf 783709902542848024) (lf 140753863868464) (lf 6198790635083801870468)) (node (lf 26941189316623) (lf 7084324427007554584600) (lf 26941189316623) (lf 26941189316623)) (node (lf 65426915254343) (lf 16845471756) (lf 65426915254343) (lf 65426915254343)) (node (lf 16443539636) (lf 1130538762775740532) (lf 16443539636) (lf 16443539636))) (node (node (lf 1204243) (lf 1008893184392585246) (lf 1204243) (lf 1204243)) (node (lf 16577257623) (lf 7084360458003596869660) (lf 16577257623) (lf 16577257623)) (node (lf 1827027) (lf 1130533258775068692) (lf 1827027) (lf 1827027)) (node (lf 3326217) (lf 9002839847275296391180) (lf 3326217) (lf 3326217))) (node (node (lf 48929945346057) (lf 1080969474624847936) (lf 48929945346057) (lf 48929945346057)) (node (lf 4228243487) (lf 900815594260594734) (lf 4228243487) (lf 4228243487)) (node (lf 7852597349) (lf 891802896575283236) (lf 7852597349) (lf 7852597349)) (node (lf 3227973) (lf 108862657576996) (lf 3227973) (lf 3227973)))) (node (node (node (lf 11074117765) (lf 3539327) (lf 882795691481890852) (lf 11074117765)) (node (lf 11745435815) (lf 864790094165835828) (lf 11745435815) (lf 11745435815)) (node (lf 128106595131529) (lf 8265105220901695832128) (lf 128106595131529) (lf 128106595131529)) (node (lf 132507192090799) (lf 1130534361507938372) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 9887652997285959254020) (lf 1008913529116033048) (lf 1153030369411907652) (lf 9887652997285959254020)) (node (lf 1071961176664260750) (lf 7896017195049270280216) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 135804250415255) (lf 1130531059214909452) (lf 135804250415255) (lf 135804250415255)) (node (lf 7852597337) (lf 108860778528776) (lf 7852597337) (lf 7852597337))) (node (node (lf 46732801155093) (lf 783720904101576748) (lf 46732801155093) (lf 46732801155093)) (node (lf 12953526425) (lf 1080949679992766492) (lf 12953526425) (lf 12953526425)) (node (lf 1826911) (lf 1044920335768289302) (lf 1826911) (lf 1826911)) (node (lf 3277079) (lf 108861583835156) (lf 3277079) (lf 3277079))) (node (node (lf 119309428007049) (lf 123158389325908) (lf 119309428007049) (lf 119309428007049)) (node (lf 1153027620231151800) (lf 131952670539860) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16443547845) (lf 137999849750566) (lf 16443547845) (lf 16443547845)) (node (lf 3211601) (lf 135251071254566) (lf 3211601) (lf 3211601)))) (node (node (node (lf 9597689991) (lf 95668451541038) (lf 8560181053094384680996) (lf 9597689991)) (node (lf 1044936279962468516) (lf 123154966773844) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 14966907023) (lf 16845438984) (lf 14966907023) (lf 14966907023)) (node (lf 62129454063665) (lf 1098987171132375110) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 10537246853) (lf 900809546141335580) (lf 1107994367903793222) (lf 10537246853)) (node (lf 16308920467) (lf 8855446045267516456984) (lf 16308920467) (lf 16308920467)) (node (lf 6510288983) (lf 882790748645785614) (lf 6510288983) (lf 6510288983)) (node (lf 210014640652382) (lf 7305739390291907379208) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 810731505810817156) (lf 864786790463569966) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1564843) (lf 7895981169550786134046) (lf 1564843) (lf 1564843)) (node (lf 1585320401457348696) (lf 16845832248) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3260709) (lf 9002893894868871446548) (lf 3260709) (lf 3260709))) (node (node (lf 10478164980977407000588) (lf 963853892805378072) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 97926681115941660810297348) (lf 864785692092792876) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16577798375) (lf 1130537658029604902) (lf 16577798375) (lf 16577798375)) (node (lf 3490139) (lf 129754720993336) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 1597573) (lf 3162479) (lf 135253218738246) (lf 1597573)) (node (lf 8191210140077751713934) (lf 86871082958878) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 48933166964805) (lf 7896107279136445759534) (lf 48933166964805) (lf 48933166964805)) (node (lf 8855486620552901755048) (lf 138005219033136) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 92919001325703) (lf 123158389719136) (lf 118753162035248) (lf 92919001325703)) (node (lf 90673421238059478307651620) (lf 711652309645639704) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 64327403610181) (lf 1130534357481406472) (lf 64327403610181) (lf 64327403610181)) (node (lf 7852679221) (lf 1130538760896692312) (lf 7852679221) (lf 7852679221))) (node (node (lf 96217938911367) (lf 810734798842003486) (lf 8781713156148537688168) (lf 96217938911367)) (node (lf 6936804533563976614036) (lf 6641602571436743295004) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 119311374549144) (lf 747682760227078164) (lf 119311374549144) (lf 119311374549144)) (node (lf 3350935) (lf 9076842994153359736840) (lf 3350935) (lf 3350935))) (node (node (lf 118208171532435) (lf 1008905283517022260) (lf 118208171532435) (lf 118208171532435)) (node (lf 499741) (lf 8265042151815214858270) (lf 499741) (lf 499741)) (node (lf 1925351) (lf 16510050422) (lf 1925351) (lf 1925351)) (node (lf 3424565) (lf 7305649325995941199894) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1409392645) (lf 3391869) (lf 17181769832) (lf 1409392645)) (node (lf 99517145063557) (lf 900814493138354220) (lf 99517145063557) (lf 99517145063557)) (node (lf 48933703852041) (lf 963869282075836468) (lf 48933703852041) (lf 48933703852041)) (node (lf 15906726061) (lf 1130538758749208632) (lf 15906726061) (lf 15906726061))) (node (node (lf 7379454317793767399558) (lf 864780748853870616) (lf 1098979471933440056) (lf 7379454317793767399558)) (node (lf 61026049810447) (lf 8264916047727113371672) (lf 61026049810447) (lf 61026049810447)) (node (lf 65426780905495) (lf 1130494775330652172) (lf 65426780905495) (lf 65426780905495)) (node (lf 974935) (lf 666607514862911496) (lf 974935) (lf 974935))) (node (node (lf 10134659219) (lf 107213927809068) (lf 10134659219) (lf 10134659219)) (node (lf 1107986675349635222) (lf 8264952078723155656732) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 1728667) (lf 16845553686) (lf 1728667) (lf 1728667)) (node (lf 3244301) (lf 9529851918) (lf 3244301) (lf 3244301))) (node (node (lf 48932092846101) (lf 963880277192015907) (lf 48932092846101) (lf 48932092846101)) (node (lf 12953575599) (lf 900818892795478068) (lf 12953575599) (lf 12953575599)) (node (lf 7315693637) (lf 1044925283906158628) (lf 7315693637) (lf 7315693637)) (node (lf 3162439) (lf 129753378816036) (lf 3162439) (lf 3162439)))) (node (node (node (lf 13221798021) (lf 107212585435160) (lf 140748494602276) (lf 13221798021)) (node (lf 8486285992611741450374) (lf 1008905282241953844) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1044945627757707400) (lf 1008916274136907848) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 16040911023) (lf 1130538759554515012) (lf 16040911023) (lf 16040911023))) (node (node (lf 86321394720907) (lf 1080971123154092056) (lf 1098986069003206724) (lf 86321394720907)) (node (lf 62126769446959) (lf 864774696976515096) (lf 62126769446959) (lf 62126769446959)) (node (lf 9076798002144061571270) (lf 1130534357749841932) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1693418338862825560) (lf 134149546344456) (lf 1693418338862825560) (lf 1693418338862825560))) (node (node (lf 46732801122309) (lf 864785697394393132) (lf 46732801122309) (lf 46732801122309)) (node (lf 101716973658265) (lf 783718704742776862) (lf 101716973658265) (lf 101716973658265)) (node (lf 778327) (lf 1130537656955863062) (lf 778327) (lf 778327)) (node (lf 3391773) (lf 130851816718356) (lf 3391773) (lf 3391773))) (node (node (lf 7969822186296669536392) (lf 1008923970718318659) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 140750441906360) (lf 6641611587432091074604) (lf 140750441906360) (lf 140750441906360)) (node (lf 7449944167) (lf 891803996086911014) (lf 7449944167) (lf 7449944167)) (node (lf 3391829) (lf 13288128560) (lf 3391829) (lf 3391829)))) (node (node (node (lf 10134610055) (lf 107214464483380) (lf 8560262117887677497380) (lf 10134610055)) (node (lf 1044936279962452104) (lf 1080987065535823968) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 15973531790) (lf 1130494775062216712) (lf 15973531790) (lf 15973531790)) (node (lf 141303419363561) (lf 140750777180230) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 1171471) (lf 85767544659996) (lf 9003056051943247773766) (lf 1171471)) (node (lf 29140480991253) (lf 6641539521041959993372) (lf 29140480991253) (lf 29140480991253)) (node (lf 5973401625) (lf 137998239399950) (lf 5973401625) (lf 5973401625)) (node (lf 141303419248833) (lf 8707745983091911983112) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 17044108140563) (lf 1008901980485607470) (lf 17044108140563) (lf 17044108140563)) (node (lf 1466523) (lf 7379481342685233922078) (lf 1466523) (lf 1466523)) (node (lf 141302345490649) (lf 13288128539) (lf 141302345490649) (lf 141302345490649)) (node (lf 3211559) (lf 1044916484390387732) (lf 3211559) (lf 3211559))) (node (node (lf 103914386137229) (lf 92369446895644) (lf 103914386137229) (lf 103914386137229)) (node (lf 15369543813) (lf 7896107278036934131756) (lf 15369543813) (lf 15369543813)) (node (lf 16040911047) (lf 140754334040102) (lf 16040911047) (lf 16040911047)) (node (lf 3408225) (lf 17181376568) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 1597575) (lf 3309935) (lf 15838576720) (lf 1597575)) (node (lf 417827) (lf 94569275457580) (lf 417827) (lf 417827)) (node (lf 57729796874311) (lf 1080959575597416494) (lf 57729796874311) (lf 57729796874311)) (node (lf 7449976939) (lf 1130511270958104632) (lf 7449976939) (lf 7449976939))) (node (node (lf 92918464454789) (lf 734172511369134104) (lf 17180524592) (lf 92918464454789)) (node (lf 130303739076749) (lf 810740302104395800) (lf 130303739076749) (lf 130303739076749)) (node (lf 102762974726248130400632900) (lf 1130538755527983112) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 7852433461) (lf 1130537662458789992) (lf 7852433461) (lf 7852433461))) (node (node (lf 6420178585566483398790) (lf 878307491057238046) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 9002857884217955877012) (lf 7895981168451274506268) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 761939) (lf 1130504671472320532) (lf 761939) (lf 761939)) (node (lf 3482023) (lf 90169349013516) (lf 3482023) (lf 3482023))) (node (node (lf 14429708439) (lf 900825483422752832) (lf 14429708439) (lf 14429708439)) (node (lf 12685058221) (lf 1080950779504394270) (lf 12685058221) (lf 12685058221)) (node (lf 1990891) (lf 2097403) (lf 1990891) (lf 1990891)) (node (lf 3375425) (lf 140747555078166) (lf 3375425) (lf 3375425)))) (node (node (node (lf 4630683653) (lf 3506557) (lf 135255903092846) (lf 4630683653)) (node (lf 8412490009117514285188) (lf 1080958478233501740) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 119310502125765) (lf 8855401024664405458996) (lf 119310502125765) (lf 119310502125765)) (node (lf 15906676909) (lf 107762542051396) (lf 15906676909) (lf 15906676909))) (node (node (lf 5033287691) (lf 900827138058944536) (lf 1153052358839484472) (lf 5033287691)) (node (lf 131403384971431) (lf 7379481339386699038744) (lf 131403384971431) (lf 131403384971431)) (node (lf 103367511432038389123694614) (lf 1130504670935449612) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 16577781975) (lf 7231799291609604079624) (lf 16577781975) (lf 16577781975))) (node (node (lf 7748434236364146507923) (lf 98967321337908) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 35737953542169) (lf 7896071240443822080028) (lf 35737953542169) (lf 35737953542169)) (node (lf 794717) (lf 85222217875478) (lf 794717) (lf 794717)) (node (lf 3244303) (lf 135249460641806) (lf 3244303) (lf 3244303))) (node (node (lf 84122774184073) (lf 1008916274136809539) (lf 84122774184073) (lf 84122774184073)) (node (lf 12819226783) (lf 900825489865244736) (lf 12819226783) (lf 12819226783)) (node (lf 6778560549) (lf 1071946881670430756) (lf 6778560549) (lf 6778560549)) (node (lf 3293511) (lf 17181212708) (lf 3293511) (lf 3293511)))) (node (node (node (lf 2617319431) (lf 89620802043934) (lf 9002839860469435924516) (lf 2617319431)) (node (lf 101716168335497) (lf 963875883037933632) (lf 101716168335497) (lf 101716168335497)) (node (lf 15906611397) (lf 1080981565829988436) (lf 15906611397) (lf 15906611397)) (node (lf 62129856946257) (lf 138001997496390) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 10537246859) (lf 92369916755996) (lf 8707836088069808390212) (lf 10537246859)) (node (lf 1369155863667154988) (lf 900803493995544600) (lf 1369155863667154988) (lf 1369155863667154988)) (node (lf 9076798002144061472918) (lf 1130538755796418572) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2056435) (lf 8560036922513145774088) (lf 2056435) (lf 2056435))) (node (node (lf 99516339626131) (lf 94563637493795) (lf 99516339626131) (lf 99516339626131)) (node (lf 516123) (lf 92369580621854) (lf 516123) (lf 516123)) (node (lf 1843423) (lf 11007123492) (lf 1843423) (lf 1843423)) (node (lf 3359007) (lf 738671705970737172) (lf 3359007) (lf 3359007))) (node (node (lf 253979) (lf 711652313672171544) (lf 253979) (lf 253979)) (node (lf 680003) (lf 8855220876281263800364) (lf 680003) (lf 680003)) (node (lf 7986864231) (lf 972868789379727398) (lf 7986864231) (lf 7986864231)) (node (lf 3539285) (lf 15838576688) (lf 3539285) (lf 3539285)))) (node (node (node (lf 13355901063) (lf 109962102702152) (lf 1153022670817132582) (lf 13355901063)) (node (lf 15772000427) (lf 6420169582758764707864) (lf 15772000427) (lf 15772000427)) (node (lf 1513271053890756680) (lf 882790748243132424) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 140753663541480) (lf 138004279394384) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 87420906365067) (lf 963877533110681628) (lf 1071975465952673872) (lf 87420906365067)) (node (lf 64325255864357) (lf 7895918118056491204636) (lf 64325255864357) (lf 64325255864357)) (node (lf 5973385289) (lf 1130531059349127182) (lf 5973385289) (lf 5973385289)) (node (lf 141303352131776) (lf 7969885227341442498568) (lf 141303352131776) (lf 141303352131776))) (node (node (lf 47830836371463) (lf 864790088998453300) (lf 47830836371463) (lf 47830836371463)) (node (lf 2056347) (lf 7379508364282998194206) (lf 2056347) (lf 2056347)) (node (lf 140752589668572) (lf 2056272) (lf 140752589668572) (lf 140752589668572)) (node (lf 3375405) (lf 1153055654958497812) (lf 3375405) (lf 3375405))) (node (node (lf 990895282651873428) (lf 864776900026302492) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 12027664485213765386246) (lf 1008900880974118956) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 15503777959) (lf 108862053597232) (lf 15503777959) (lf 15503777959)) (node (lf 3539297) (lf 127556503011396) (lf 3539297) (lf 3539297)))))) (node (node (node (node (node (lf 90119) (lf 3342691) (lf 17181474884) (lf 90119)) (node (lf 10551960982613777399830) (lf 1080949682140479516) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 13490512007) (lf 810743596075876398) (lf 13490512007) (lf 13490512007)) (node (lf 132506789404841) (lf 138003205521456) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 1188989884648439812) (lf 13087408212) (lf 107757508788272) (lf 1188989884648439812)) (node (lf 24741897609229) (lf 8264843990133075312664) (lf 24741897609229) (lf 24741897609229)) (node (lf 1728595) (lf 137997836746760) (lf 1728595) (lf 1728595)) (node (lf 16577896691) (lf 138005084799056) (lf 16577896691) (lf 16577896691))) (node (node (lf 9731956871) (lf 1080949679992627228) (lf 1108013059601662032) (lf 9731956871)) (node (lf 103916265447589) (lf 864783497901375516) (lf 103916265447589) (lf 103916265447589)) (node (lf 5973286937) (lf 1130537656418992142) (lf 5973286937) (lf 5973286937)) (node (lf 3195139) (lf 1062924286098538504) (lf 3195139) (lf 3195139))) (node (node (lf 87421443301511) (lf 98966985932852) (lf 87421443301511) (lf 87421443301511)) (node (lf 4362575901) (lf 7379562407478526738462) (lf 4362575901) (lf 4362575901)) (node (lf 876647) (lf 16846225512) (lf 876647) (lf 876647)) (node (lf 3211569) (lf 129752439291926) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1597587) (lf 3375481) (lf 127557845188696) (lf 1597587)) (node (lf 1351717) (lf 11275468884) (lf 1351717) (lf 1351717)) (node (lf 48933703852101) (lf 864790090139303988) (lf 48933703852101) (lf 48933703852101)) (node (lf 1941613) (lf 972878684984377400) (lf 1941613) (lf 1941613))) (node (node (lf 110511187435657) (lf 774708756306296856) (lf 1099008059235991600) (lf 110511187435657)) (node (lf 8707709974640019669132) (lf 1008898685709058072) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 102762974726248130400518164) (lf 1130484879725854732) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 16443654324) (lf 1108016360619688046) (lf 16443654324) (lf 16443654324))) (node (node (lf 9731948684) (lf 107212987596830) (lf 9731948684) (lf 9731948684)) (node (lf 16577405095) (lf 7895990175650529263644) (lf 16577405095) (lf 16577405095)) (node (lf 1810643) (lf 85222083919892) (lf 1810643) (lf 1810643)) (node (lf 3227913) (lf 738667310071709708) (lf 3227913) (lf 3227913))) (node (node (lf 31337759301653) (lf 963875879145463872) (lf 31337759301653) (lf 31337759301653)) (node (lf 4362592303) (lf 900814494748966956) (lf 4362592303) (lf 4362592303)) (node (lf 8929278100447367282850) (lf 828752501791981604) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3547567) (lf 11006246948) (lf 3547567) (lf 3547567)))) (node (node (node (lf 11074084997) (lf 3441023) (lf 6789149506826970382372) (lf 11074084997)) (node (lf 1324114368627269666) (lf 963865987433283630) (lf 1324114368627269666) (lf 1324114368627269666)) (node (lf 128106595147913) (lf 963875879145603136) (lf 128106595147913) (lf 128106595147913)) (node (lf 7449927727) (lf 1130531062973005892) (lf 7449927727) (lf 7449927727))) (node (node (lf 1155085) (lf 963853888912908312) (lf 8707755023276515573828) (lf 1155085)) (node (lf 855780147877691534) (lf 7084360455804573614104) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 122610110881943) (lf 137998105182220) (lf 122610110881943) (lf 122610110881943)) (node (lf 7986815065) (lf 9127198728) (lf 7986815065) (lf 7986815065))) (node (node (lf 15944596496389) (lf 123156577935456) (lf 15944596496389) (lf 15944596496389)) (node (lf 12416622761) (lf 8265042150715703230492) (lf 12416622761) (lf 12416622761)) (node (lf 1843421) (lf 1130512368188047382) (lf 1843421) (lf 1843421)) (node (lf 3293461) (lf 90169885884436) (lf 3293461) (lf 3293461))) (node (node (lf 101715094446217) (lf 117653516222531) (lf 101715094446217) (lf 101715094446217)) (node (lf 141300197744825) (lf 963880282695057480) (lf 141300197744825) (lf 141300197744825)) (node (lf 16443613413) (lf 1130538757407031332) (lf 16443613413) (lf 16443613413)) (node (lf 3293515) (lf 11140726822) (lf 3293515) (lf 3293515)))) (node (node (node (lf 2617434119) (lf 94568939913260) (lf 9002893903664964468772) (lf 2617434119)) (node (lf 128104447385737) (lf 1008916277358231624) (lf 128104447385737) (lf 128104447385737)) (node (lf 14765555852) (lf 698139315229851656) (lf 14765555852) (lf 14765555852)) (node (lf 62129722695761) (lf 1130533262130511942) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 10537279629) (lf 810737553593761820) (lf 972886377069412422) (lf 10537279629)) (node (lf 16308936883) (lf 1080947480969510936) (lf 16308936883) (lf 16308936883)) (node (lf 5973401685) (lf 1130493675953225742) (lf 5973401685) (lf 5973401685)) (node (lf 208914457788476) (lf 1071931485487235080) (lf 208914457788476) (lf 208914457788476))) (node (node (lf 6641530511650192507012) (lf 1080958479508570156) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1548443) (lf 7084324430306089467934) (lf 1548443) (lf 1548443)) (node (lf 1843297) (lf 1269808) (lf 1843297) (lf 1843297)) (node (lf 3178789) (lf 1062930883168043028) (lf 3178789) (lf 3178789))) (node (node (lf 1269899) (lf 864774701003046936) (lf 1269899) (lf 1269899)) (node (lf 11953940565910847266882) (lf 8264952087519248678956) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 6912794663) (lf 1071947981182058534) (lf 6912794663) (lf 6912794663)) (node (lf 3359067) (lf 107764488110136) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 1138821) (lf 3309929) (lf 129755660517446) (lf 1138821)) (node (lf 999886538786652302) (lf 810734804009386014) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 8486466154191170060422) (lf 864786791604420654) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 132506789159081) (lf 138004682096688) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 84122371432583) (lf 123154966773795) (lf 1044943972181000240) (lf 84122371432583)) (node (lf 59926672416781) (lf 6641539518842936737816) (lf 59926672416781) (lf 59926672416781)) (node (lf 14430134419) (lf 1130531058946473992) (lf 14430134419) (lf 14430134419)) (node (lf 2007157) (lf 1071975468972752984) (lf 2007157) (lf 2007157))) (node (node (lf 96217938911371) (lf 878296495940796446) (lf 140753863868496) (lf 96217938911371)) (node (lf 134702591025317) (lf 1008898685977493532) (lf 134702591025317) (lf 134702591025317)) (node (lf 123709622395033) (lf 698140415546802196) (lf 123709622395033) (lf 123709622395033)) (node (lf 3293443) (lf 8707908112678497615880) (lf 3293443) (lf 3293443))) (node (node (lf 118207768879239) (lf 963869287243235380) (lf 118207768879239) (lf 118207768879239)) (node (lf 499765) (lf 8855301933377975222302) (lf 499765) (lf 499765)) (node (lf 1990885) (lf 16846274670) (lf 1990885) (lf 1990885)) (node (lf 3309875) (lf 738672805482364950) (lf 3309875) (lf 3309875)))) (node (node (node (lf 1409359877) (lf 3187075) (lf 130857453863016) (lf 1409359877)) (node (lf 10773348927598900822020) (lf 783720902826508332) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 48933166948361) (lf 900818887158333492) (lf 48933166948361) (lf 48933166948361)) (node (lf 13429734148749317144620) (lf 1130534360702631992) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 7379382255801213173892) (lf 810731499300347928) (lf 140753998102576) (lf 7379382255801213173892)) (node (lf 61026184060967) (lf 7379472332187444281368) (lf 61026184060967) (lf 61026184060967)) (node (lf 48934106488855) (lf 738675560435449868) (lf 48934106488855) (lf 48934106488855)) (node (lf 2023543) (lf 140754334679156) (lf 2023543) (lf 2023543))) (node (node (lf 1543675923) (lf 1080950779504255006) (lf 1543675923) (lf 1543675923)) (node (lf 855785096216887446) (lf 7379508363183486566428) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 2056415) (lf 1071941933398343700) (lf 2056415) (lf 2056415)) (node (lf 3457291) (lf 9003074034455920082956) (lf 3457291) (lf 3457291))) (node (node (lf 48932092846103) (lf 109956800512035) (lf 48932092846103) (lf 48932092846103)) (node (lf 516143) (lf 1008901985317683246) (lf 516143) (lf 516143)) (node (lf 7047258181) (lf 1130512369127571492) (lf 7047258181) (lf 7047258181)) (node (lf 3260741) (lf 11006509092) (lf 3260741) (lf 3260741)))) (node (node (node (lf 13221601413) (lf 83572547674136) (lf 1071946878650023972) (lf 13221601413)) (node (lf 11342766215) (lf 900818891184865332) (lf 11342766215) (lf 11342766215)) (node (lf 128107668906121) (lf 8855401031261475225664) (lf 128107668906121) (lf 128107668906121)) (node (lf 16175194343) (lf 1098986071620747332) (lf 16175194343) (lf 16175194343))) (node (node (lf 1206988890263601156) (lf 1080947480969109528) (lf 972885277557784644) (lf 1206988890263601156)) (node (lf 1071961176664227982) (lf 8264952076524132401176) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 118211661586583) (lf 1062934733606715404) (lf 118211661586583) (lf 118211661586583)) (node (lf 7852597305) (lf 9127460872) (lf 7852597305) (lf 7852597305))) (node (node (lf 29139004465157) (lf 878297596391964716) (lf 29139004465157) (lf 29139004465157)) (node (lf 12416524441) (lf 8265105201110486532124) (lf 12416524441) (lf 12416524441)) (node (lf 6510338135) (lf 1130533258909286422) (lf 6510338135) (lf 6510338135)) (node (lf 3424537) (lf 9932767252) (lf 3424537) (lf 3424537))) (node (node (lf 828746454143238280) (lf 131948912214051) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1153027620231151800) (lf 1008923975550238806) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16443547813) (lf 1130504672680280102) (lf 16443547813) (lf 16443547813)) (node (lf 3244369) (lf 17181229094) (lf 3244369) (lf 3244369)))) (node (node (node (lf 10134560903) (lf 107214061830190) (lf 9002902910864219226148) (lf 10134560903)) (node (lf 1044928033423917192) (lf 131951059927124) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 16040648847) (lf 738675560167014408) (lf 16040648847) (lf 16040648847)) (node (lf 13577312605488510992432) (lf 1130537660177088582) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 11610988677) (lf 900805692213452828) (lf 140750776565830) (lf 11610988677)) (node (lf 1482805) (lf 756691609286066204) (lf 1482805) (lf 1482805)) (node (lf 53332287348761) (lf 1130511268139532302) (lf 53332287348761) (lf 53332287348761)) (node (lf 210014640652350) (lf 7305793433487435923464) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 810733704834072708) (lf 878307492130979886) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1564827) (lf 8264916051025648255006) (lf 1564827) (lf 1564827)) (node (lf 1585320401457348688) (lf 13153894427) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3309861) (lf 891794095449096212) (lf 3309861) (lf 3309861))) (node (node (lf 10478164998020038606868) (lf 1008889889079164952) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 11953940565910645915652) (lf 7896071249239915102252) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 15638257863) (lf 1107976778201088038) (lf 15638257863) (lf 15638257863)) (node (lf 3539291) (lf 130854232637496) (lf 3539291) (lf 3539291))))) (node (node (node (node (lf 1138823) (lf 3211631) (lf 17181491270) (lf 1138823)) (node (lf 303139) (lf 963857191340261406) (lf 303139) (lf 303139)) (node (lf 57729259987013) (lf 8265042160611307880494) (lf 57729259987013) (lf 57729259987013)) (node (lf 1049465172316979368) (lf 17181138992) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 110511187370119) (lf 131952335257712) (lf 127550328799280) (lf 110511187370119)) (node (lf 90673421238059478307651596) (lf 7895918115857467949080) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 48933972254741) (lf 1098963530357309448) (lf 48933972254741) (lf 48933972254741)) (node (lf 958565) (lf 1130533264412213352) (lf 958565) (lf 958565))) (node (node (lf 10671480967) (lf 878300893987373086) (lf 9003074085033454960744) (lf 10671480967)) (node (lf 9002857885867424759972) (lf 7084324429206577840156) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1008925627905540248) (lf 1130494775867523092) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 3375365) (lf 1153055654153191432) (lf 3375365) (lf 3375365))) (node (node (lf 14429642899) (lf 1008905279020490804) (lf 14429642899) (lf 14429642899)) (node (lf 12953559221) (lf 8855337962174994251806) (lf 12953559221) (lf 12953559221)) (node (lf 1990887) (lf 16846340214) (lf 1990887) (lf 1990887)) (node (lf 3359035) (lf 7969732112650693017622) (lf 3359035) (lf 3359035)))) (node (node (node (lf 2483134469) (lf 3416479) (lf 134156257230956) (lf 2483134469)) (node (lf 125906229469349) (lf 94567664353324) (lf 125906229469349) (lf 125906229469349)) (node (lf 57729796874249) (lf 1008905279020630068) (lf 57729796874249) (lf 57729796874249)) (node (lf 16175177957) (lf 140754334187576) (lf 16175177957) (lf 16175177957))) (node (node (lf 7379454317793767399556) (lf 864774695835664408) (lf 1153040264211398712) (lf 7379454317793767399556)) (node (lf 61026049777679) (lf 8855211858086892765208) (lf 61026049777679) (lf 61026049777679)) (node (lf 103367511432038939215151174) (lf 85221546786828) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 7986896983) (lf 7305577260705321746440) (lf 7986896983) (lf 7986896983))) (node (node (lf 14161191059) (lf 95668787241006) (lf 14161191059) (lf 14161191059)) (node (lf 1107989974287171734) (lf 8855247889082935050268) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 1126021967398977690) (lf 738675561106538518) (lf 1126021967398977690) (lf 1126021967398977690)) (node (lf 3326221) (lf 118756785979406) (lf 3326221) (lf 3326221))) (node (node (lf 48932092846089) (lf 963880277192015939) (lf 48932092846089) (lf 48932092846089)) (node (lf 12953575583) (lf 98967321477172) (lf 12953575583) (lf 12953575583)) (node (lf 7315693605) (lf 1130531060825522212) (lf 7315693605) (lf 7315693605)) (node (lf 3211591) (lf 130852890460196) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1105927) (lf 89620667826204) (lf 7305739405685070168100) (lf 1105927)) (node (lf 101716168335525) (lf 1080962876280012852) (lf 101716168335525) (lf 101716168335525)) (node (lf 1044953874296258696) (lf 8265105225299742343240) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 1080995317913796782) (lf 140750642962500) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 95117487743115) (lf 734173611149213724) (lf 1107993268392165444) (lf 95117487743115)) (node (lf 62126769446957) (lf 7896071238244798824472) (lf 62126769446957) (lf 62126769446957)) (node (lf 8191327264458147414166) (lf 1098963530625744908) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1693418338862825528) (lf 135249057988616) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 83418980840614172431630340) (lf 878307491996762156) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 106115288604825) (lf 810740302507048990) (lf 106115288604825) (lf 106115288604825)) (node (lf 6376054815) (lf 1107970730551590934) (lf 6376054815) (lf 6376054815)) (node (lf 3440925) (lf 134150351650836) (lf 3440925) (lf 3440925))) (node (node (lf 972878684850667656) (lf 1008923977362178134) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 565315) (lf 7084333445201925619756) (lf 565315) (lf 565315)) (node (lf 7986815079) (lf 1130512369261789222) (lf 7986815079) (lf 7986815079)) (node (lf 3424597) (lf 655408) (lf 3424597) (lf 3424597)))) (node (node (node (lf 11208351879) (lf 105564056191040) (lf 9076770951952484466724) (lf 11208351879)) (node (lf 3154485291) (lf 5829873772398985314328) (lf 3154485291) (lf 3154485291)) (node (lf 15973728398) (lf 137997836484616) (lf 15973728398) (lf 15973728398)) (node (lf 141303419347177) (lf 118757658394704) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 25840603750411) (lf 107212853379100) (lf 9003074066341757288518) (lf 25840603750411)) (node (lf 64324987412517) (lf 7084261378811794538524) (lf 64324987412517) (lf 64324987412517)) (node (lf 53332287332425) (lf 972862741193359374) (lf 53332287332425) (lf 53332287332425)) (node (lf 17248944352) (lf 9002893888271801679880) (lf 17248944352) (lf 17248944352))) (node (node (lf 17044108140551) (lf 1080959579020197934) (lf 17044108140551) (lf 17044108140551)) (node (lf 2056371) (lf 783713202218582046) (lf 2056371) (lf 2056371)) (node (lf 141302345474265) (lf 13288824902) (lf 141302345474265) (lf 141302345474265)) (node (lf 3227943) (lf 1098959680724140052) (lf 3227943) (lf 3227943))) (node (node (lf 121506572181645) (lf 774704907478728732) (lf 121506572181645) (lf 121506572181645)) (node (lf 1026930679425286276) (lf 8265042159511796252716) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16040911015) (lf 138001057775664) (lf 16040911015) (lf 16040911015)) (node (lf 3440993) (lf 108864805060676) (lf 3440993) (lf 3440993))))) (node (node (node (node (lf 1204363) (lf 3342703) (lf 15972810832) (lf 1204363)) (node (lf 1351843) (lf 95668787085358) (lf 1351843) (lf 1351843)) (node (lf 44535120453641) (lf 8265105211006091182126) (lf 44535120453641) (lf 44535120453641)) (node (lf 7449960523) (lf 891813891691561016) (lf 7449960523) (lf 7449960523))) (node (node (lf 110510650499205) (lf 878287699444989976) (lf 1098997064119550000) (lf 110510650499205)) (node (lf 846771849111306380) (lf 864783497632940056) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 102762089264516544363790356) (lf 140747891343368) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 7852564533) (lf 1130534364192292972) (lf 7852564533) (lf 7852564533))) (node (node (lf 79724190736521) (lf 900806791725080606) (lf 79724190736521) (lf 79724190736521)) (node (lf 9002857885867424645268) (lf 8264916049926136627228) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 778323) (lf 882790749048438804) (lf 778323) (lf 778323)) (node (lf 3514795) (lf 9395634188) (lf 3514795) (lf 3514795))) (node (node (lf 14429642887) (lf 900827140743299136) (lf 14429642887) (lf 14429642887)) (node (lf 12685058205) (lf 8265105202209998159902) (lf 12685058205) (lf 12685058205)) (node (lf 1925315) (lf 747687708499165220) (lf 1925315) (lf 1925315)) (node (lf 3408193) (lf 9002839852772854530070) (lf 3408193) (lf 3408193)))) (node (node (node (lf 4630814725) (lf 3539325) (lf 17181818990) (lf 4630814725)) (node (lf 8412526037914533249156) (lf 810743600102408238) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 128106595147973) (lf 8855446060660679245876) (lf 128106595147973) (lf 128106595147973)) (node (lf 1080994218402152620) (lf 138001863278660) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 80396297311661228071944203) (lf 83568521142296) (lf 1153055657374416952) (lf 80396297311661228071944203)) (node (lf 131403384971407) (lf 783709903683698712) (lf 131403384971407) (lf 131403384971407)) (node (lf 119311441748167) (lf 882790748511567884) (lf 119311441748167) (lf 119311441748167)) (node (lf 135805928259798) (lf 7305586267904576503816) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 1220629) (lf 105564391891008) (lf 1220629) (lf 1220629)) (node (lf 4362543157) (lf 8265006121918684200988) (lf 4362543157) (lf 4362543157)) (node (lf 6510321693) (lf 137998776008726) (lf 6510321693) (lf 6510321693)) (node (lf 3260687) (lf 17181032462) (lf 3260687) (lf 3260687))) (node (node (lf 119307280507029) (lf 1008916280780783688) (lf 119307280507029) (lf 119307280507029)) (node (lf 1581121) (lf 105564391243840) (lf 1581121) (lf 1581121)) (node (lf 15906709733) (lf 1130534359360454692) (lf 15906709733) (lf 15906709733)) (node (lf 3342663) (lf 11140464678) (lf 3342663) (lf 3342663)))) (node (node (node (lf 4764803079) (lf 86871082819614) (lf 9076626836764408348708) (lf 4764803079)) (node (lf 128105521160359) (lf 1008911879311720512) (lf 128105521160359) (lf 128105521160359)) (node (lf 14832672909) (lf 1080987063388209236) (lf 14832672909) (lf 14832672909)) (node (lf 62129856946225) (lf 972886381565771846) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 86321394720901) (lf 774708756574732316) (lf 8781623064364780814404) (lf 86321394720901)) (node (lf 1466419) (lf 7896107267041817853976) (lf 1466419) (lf 1466419)) (node (lf 9076798001593970114710) (lf 698140415144149006) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2056427) (lf 828737101985349640) (lf 2056427) (lf 2056427))) (node (node (lf 86321931657349) (lf 107213927120940) (lf 86321931657349) (lf 86321931657349)) (node (lf 11584834534455200006170) (lf 963862689837924382) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 15101321375) (lf 16845668388) (lf 15101321375) (lf 15101321375)) (node (lf 3408159) (lf 882786895388868628) (lf 3408159) (lf 3408159))) (node (node (lf 221195) (lf 92369178460184) (lf 221195) (lf 221195)) (node (lf 1614019) (lf 7084360466799689891884) (lf 1614019) (lf 1614019)) (node (lf 7449927751) (lf 1130522264866586662) (lf 7449927751) (lf 7449927751)) (node (lf 3359063) (lf 15972810800) (lf 3359063) (lf 3359063)))) (node (node (node (lf 13356032135) (lf 109960827043907) (lf 7969876236634862157862) (lf 13356032135)) (node (lf 11745452171) (lf 6641530511643681980440) (lf 11745452171) (lf 11745452171)) (node (lf 184724396580936) (lf 1130511267736879112) (lf 184724396580936) (lf 184724396580936)) (node (lf 140753663525096) (lf 138004547862608) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 96216999387275) (lf 1008895937198424092) (lf 140751984590928) (lf 96216999387275)) (node (lf 64325255864341) (lf 8264852999531353325596) (lf 64325255864341) (lf 64325255864341)) (node (lf 5973385241) (lf 1130533258372415502) (lf 5973385241) (lf 5973385241)) (node (lf 141303352131776) (lf 8707754990291166740488) (lf 141303352131776) (lf 141303352131776))) (node (node (lf 10256777027746147745798) (lf 900818886352863267) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 9224227824150015983770) (lf 810734799982854174) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 140752589668568) (lf 14496235547) (lf 140752589668568) (lf 140752589668568)) (node (lf 3391789) (lf 90170020102166) (lf 3391789) (lf 3391789))) (node (node (lf 990895282651873420) (lf 900805697045331996) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 12027736542807803314182) (lf 8265105209906579554348) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1908841) (lf 138001997414448) (lf 1908841) (lf 1908841)) (node (lf 3195235) (lf 129755526299716) (lf 3195235) (lf 3195235)))))))
set_option maxRecDepth 524288 in
private def p36119 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1c143d4528f8b3a195a263c4c7251b130c29b528ba3c6202a944c2af04914a1e31f859d0d454a161eb85b9092a0fb28f6c79b0f7e0ffa26ec3e1088247b226dc4db0a5a1372941c49707d94a0628c84030a2549fe2e691eea27b0f7c89e4f27806200b4793527d8bc612d4200527b901e49e6044872b8fe21caa93bc1c324eb01bc05943378bf201cc2074335866a0dac19b52738b82185a8e4c217239149ae10c926a8e7b209439e52718b46165c937c4cb081d49b600681a0a4d7176c033824a863f206c3a6431b863e0d8c18d526983ba15441d886f1225a081a933c56108061352932c55b0af5498e2ae857ca4c30e241c98bdea4bf410c7de83011eb53b167598ed506023b12356c3a90aa64702353c6ad0b1e1a9a8a2c01f01ba451292ec83b0f03208c3c0525b8ba2090292cc6210cad495e06080f284270d9c1b0855f042549560888028a4a71904238525187720cba927c5a50051493609a81a0a497162c2c6c58d0cad1e0e297847285731e0c15c524989f22a0a408c79b1021491e2e49180a48b1c144055243826a05b284dc0c1023942662b08536a12f426484d865b212d45760f1915d0a6d49062a391cca47f0ed48d3523d8a4a11c22c0c55d08e108462b282108aff1604292857ea47715248e651a1877a468291cc6bf065a135a0ffc1e103fd48de1da8656a46b157c2bd5233844609ec014520580be4812918d12706ae059a917c3b5079548b608381288f6b1c8c382c7050f6a0ffa915c01b0b4d48a62f383ff87b20ffa913c3d900d61002912c2e306fd1c260e18708a4470d9c1bc829ea443014c0b4521f844217dc2d3521d8496486e89c8722a43304e42618492a3af107c8eb5217889a184290ac55d08e5484e12e85f700e20952908c69b0d322942907c0870ed31da4906c8310e491e264128788a41718141249209a272202a900c82f0f09475e8eb9201010d481e8f187caa40b0f641ff808724071ed4900c82f0e45210642088430fa547fe74391fd8d823a228fdc437083a320a8fcc279058d34c671982fb1a6147de0368472a3eb1a6c34c8bb6a3e712748f8c8390faf20b43eb51ef87be112c8f6c04907ed47ae2d386dd0d1614da8ebc2190ee6092a8bac5c70ce6475c22e84610c7e47ac8ba86f8a39f11243085175a39e15d435686a30d120dbc1bc9174a3d719cc37b51cb8bd6184a8bac399239645d241ac3a707811c6641a871923d31fd42b651e7870e0f0a415c8390db21c6e38d882aa3cb14f437043eb87ae0faa1fdc3d907f5478e41787b4a3c314ac23351df800e033a116c21704594776036807308e5476e1c786e2a3b317ac30851d7a3ae19cc2e3863f0dee15d42bb91d903ca079c1b7837908ce03bc35185970b46169432b802902320b1c03f8472a3b319cc37b85770aea171c35186898dba1a228ebc6730dee151c8e751d587ae16bc21483eaa3a71cd43b551d18b8e1a8a8e7c6f7239b15742bd51cb861e0a7a344c6890a6d472617d85b1007608ba8e3c13502d144fe1dd913ea38347042b651af874e46ba8e2c6b50dd9470e2b791c1878a46fe3fc87fb0f4546f60f1821087ab12ec8c7876082e3076c2b6849903dd05ae0b5801102e10f4e10f80470b9e0c3c131823e816f0f541b083d2816b02dc00680b48e1301bc05a470780161c2438351bb8ade46e637991b7a2561fca3a7c82d0e9d1d1e2d8822c8e231c443a351b58992103a8d9c2eb06fd46c61718330a35f0e241e251ad80a605b2681c3df043e01540144815905e2052680cd031a0214da3d8c7f10f6146a641887688ee304d4028831302d91c5638a8770818b079c062475da3521d728d5c641059946a642187f2a34f09e416651a588de40228d1d1930add46862b281e30236084a8c6c1e12319467e1cd83d08e6b209439a518b83c2462a8cec7af0e8b206c3a24813904a204a8cdc6870d4546662a38466a32f20c43d547df90861f7a8cac7550fe91dfe41b877ea32744cc3fa51918fbe210c41947e58ff61f928c7c71b0fc546362a5918b873607fa8c4c7b10fe21dba8c3c39922d51d662a58758a30b1eac418880c981b0eac1d78c0ca3071a6c1c786e4a303188431f517f84f20b2230dc5ed0c21186630c858b0c3545f638f883c9043031c313916a8e3b1c744105155872245528bdd12b106545e64229177a266459a8bac3990795459e1c69166a2e70d5c1e5517186a644928b7c0ed03fd45b6111822506fd45ae13c82a4a2d30d9416451678a8a1a6c3725165a2960f0a8b1c79f0eab20dc3aa5161a2960f028afc231073a0a7a8aec13904211e4e41b8792a2b70f8c29b515989ce122425051578c5a0a5a8aac5450c5a1b9a8a9c2e322a309e41ce837ea29f076c2a281eea29b0cfc34d83c10dc6452e899879ea2930d0c19f8ac8a28f0e7c0b081fca28b07fc0fd839f02d9450e1a781d6a2831514372513f83c60624108513d8b9a0fda89dc767227320bc3b947a5909a0f04390c7210f491e0e379884910461e0a89bc135005144d60f18212a26720dc41a51318f3a44be421875ca25b212c3b1c7fb0ec544ae4218840a253031c152512786a244961cb83caa2470e741505121878a447e42088430f391d660f080f1074207fa38fc71f0eb107f60f081fca23b076c29f838703dd446e0ee85530752081a2b9c0ab03b115c62b9851b0ae1) (ReplayFast.packedGroup 6 0x1942ec866d20ed4cce26993119f661b247dd50798cda19ac83c52f59f621b4c7d95283a5064b460e18514a58b14b423952bb9f6610747d65283867601bc7d79283105e4a8e7d8841b1f594a0e1368831106d035606a8028a4fb1bd405b52398776482e2af9134a3af15240fd4837906e41ac20e9074a39f48a42f382ad0ef71efc3bd8248a38b19d430c51758aba11da8b7c5f704a9455e8ab906b0826418a8abc4270836418283bc3ff0f721f3c824c4850ace145a7a1c745001520b67a19075209241dc031882d2545210e0d083bb0aca44d2416c5db00c61de43de882d20d610741ff48378866106c83648318bfa103a417c5ef081d20b626986c920ed20960d492c4904717948eb41718a7e05c240dc5fb247120262ed920a900f16ac97a480583c64c42401c06b25a1200631091748ff70e4c8ab47f980b24bea3f8c05d25351fbe03592ba8fdb0f6493e4747842e1d1a3f5c55523891fa62e191ce83df076c0f7420983ba08223f3c54b22dd08ae10b822a8453085c114422f842e08ba0f8c1db03e107ce0ed81f283d7076c0f541ed83b607b21f3c3d707cd0fa61eb83e887df0f5c1f7420b83ba082a103c1dd040d08160ee8204848b0864122440187b21002124c2190491091e10c82468f4f10b494147658f4e1d923adc7a70eb51e663fd87988fb71fec3fc479b8ff61f6a3a8c7fb0ea11c5e3cd87168e271e6c38947378f361cda396c79b0e591e2e3f8878a8e1f1fc438747bd8fe21ef23a0c7f10e8102fe41180be8f83208c3e045e9905a17a23cac82d0f291e4641b879086bf20dc1af47c390861f0a386c81b0e191e36412878c8f9f20943e7473390621cca397c82f0e5d1c0e41787028bd320242f44589900e16223e8c8050b111f2640185888f8f20042c445238fde148a3e2c7eb0a451f0e3f385228f331fb429147918fd2148a245c7d10915116e3e4845a8f1f1f1422d478d8f86116a3c5c7c708b50d7e3cc835e85c31e3c170472f8f160b8238bc79105c11c363c682e0817f1cbc05f40418e2e0102005c70d00151c2e385800a8e071c0c005470f8e1e002a389c71300154a1e2e39286a663167431f52b780ca4ada997c549246949c603e9270a53f01ac94f433787c20cda92dc21f24b5484e1109212a4330f8c90c522980d648a209ec1e502791a3636e868c8503088c1404255844209520fcc1e103f107ee0f081fa840307841004241843e090211fc21f047d08f610f823c881f0f84207449387c6124a11dc21f0475083e0f1820e842b078c10a420d83c608328a0c3952281134e2fc84d2a65b0dcc1b68330a65700a42cc8254a6530604014458581fa00a2154c5850c910a8e151836505514c9e2e684dca64b194c33c474d827e074a39fc74d01f6206c39f5283807a4a0a991c01f01e54c860868126a63f11141f084c9066d4c762928472a637157c28b51538772454a160c22124260af4160832086130f24184531985de05b23bdc79b0ef50c86190837ea62f17cc35f520b84320abc331920aa62b482430253138092112c93b51ed8bb247b28ddc55123754c461dd820ca61f4a2c302530d8aca11c28a2c54b22891f5641b87d4a5070f5c2d79282a5ff0f6497f530b826e14da1f6c3d707d9092e10c824a8f6b17643da53098b8e466a983c5d907fd4c162c28604a60700bc0d98088a603044c01452ff895e1002944c21925114bf625b87e38a461f8c41687eaa5f7176c94d52f98b5e175433186048ee720bc3b9926a8d531a1c2e686a890231cb44088604a5ef204439652f58cd21812979c12f035205fa976c1c725d949be90d8082902f01f4937446d88da14da269c3e100fa134c20747ff8c3a19242c4881710621ffa004c00901f51ce641787389033209440c52f1a4020b62975c5e700d6086415792ea85b7086416d52ef83924bb602280b2a5d71874124881f8c921dec3cd881ea53b170c94e43f787be013c1fb52e9817203ea973c4cd0a294b9608680b48f2f210c3cb835e8e531d3440d8728a55b17bc95652e384320ab4045921b04894a6e10c929a8af315742bc52e18d0e1afa968c4af25a14b7e17f849b02ad4b762c183fea5b71cb43cd87bf07fb0f641fe52d187b2179c968929ea5b3072402280aea52f01ac94b929ea5af06f4059529580d64a5294bd2970ef54b561cc829ea5a70f7c1fb52d1a5221002967c0fb0e7a1ee216dc24905b648069008772a59b179c03591eca5970ecc197836307954b262f88261258f113495752c5807a125c09783ed02fe1ea43a4c82f0e910c261848358a52b4a5494892a2a5334a6404452c38c3a18ba960c31102d50846108909aa57f04bc0bf526f8bde0f84221926ea57b16642cd8028a5770f6493e929f25234a443de445f88be14da956c5c3255946d61f085ed088646d295cc61d0cbe177c32452b78bbe0ffa95ac58324094ace41887ff0b114ac62f7843f255f170c30b52a1800603ea354c3110d51023610c805d2541022e045800101194ab621f8610a557031c095529d87be4a72954c5e724094a9e0868128a41b11bc09447aba41a1eaa952c1f502dd4a8e10c92a18bca092a94ec05325394a7e10c85e704954a7622483f6a43b08640d5921d01154a6e1568248a5331cb494bc79b0f7e48a294ac3d90bc612b42005293a32e1eda8f6d1ed0ef54a463f887788e0b)) (q (ReplayFast.packedGroup 6 0x1ac157877a87d300f41f4506f8bfa043412a506d8c7619e2835d23d08cd41a62ec841d26ad161609a858524994186161916ea09b00a40c9811ca09348247c84fb780d24bfa799c34d0795086610c8f32879b0ecc1e64fa98072210a7c9c56d0f221fd2421c4810f9a1f2c8cb91e310853e3e03292b705624b3a7bfc2e306291eee2fd825486170b341b9827f005204f42968476861304f401442199f2601c410c84111f5e0c2c1fc80651f1e09741938d5d1abe3eec2f183ff0f721eec40c831f1f52113c2f883251f6209549a68f7f0d860aac9798fb91f7a3d1c2e081c70612184c1608fa70cee3edc95c8fb49f5301942088fb320923ec40e68fa7267a4d127c7c30b07f23e4c10c8fa9209a113c7d886d10d963e3a826cfa91f661b243678fbb209a3ee282bc53108e53eb694992b69f570fe423a430b9f2608647d6906120d60f942ff8fab1b5a36bc2289057039a097419390710d8241bc839847505820c2c1e48358a0af415c36486cf20e241bc826c5fb25c13eb682690691f5941ae83a906d089e41aa83ac445088e41d27d5cfab043141268248fb2a667418c7c850698432111c7d9504d9f2617fc824d3330d8e0c9c7dd4fa5876e0f427c9cf331f4a3e4c10c8411266d3e4e7d28219269608647c993389f5711147d84f939f5e0864208933320d23ecc2ed86c70d9a3e4c824904d25f644e440593471f554d6e2f585bf0ce2184a9acc4f914d54d2e2238faca67b159c28953399f6211147d65063a0b21202830d063088a4182831d06b0882418a7c7cf8f08e941a610c844120da1b1c366906920e14c3e914920708fd0fa624b83e8a60b16fc30951cf8eaa447283bc36503fd3e3e7dd8f8f1f710f3e1da83cea0c3112c8305069a0de3e3c23a504d8bb641349a387731015414e28284ed13d9413e97d866d239d3e4e2ed80630d8e1b347c985af209218147cd880aa0931984336904f20a63e3c8284f939f260ca48344f9987fe19849874f8d901620b68f19228866f151c23242199e663e340388219066e09844164f958936314a19bcf8d00e2086419b882d816a1c160598043024d0cde7d7882d04320cdc7c6870500e220c412e8fad1f5e3e5483b8fa9035e3ec27cacadf095e41dc7d84f91807247527c7c687262d1c1603888311f1e02cc02480430e093e3e7cc807110623e542ec806507fe1ee43e7825d1f223e3c33690489f1b3ccc7d28f8d066e4cda951c5b907d93e367c692dd1f593e6e89c824a9f1b3ccc7c6833726713e5e5508bc702f22d6a7c6cfaf105a0cdc039933f081e174c7c68f971f4a01847d38fb31f6e3eac2d788089f2f3e5c99e4f8d9f323e347cd8063056e198412487772272206440593050c911c2e38580fa866f086428a8336a0bf170c8f74f9780e6103c2c591ee906f17b430b43379f5e4a8c039882f20bd08667998337106e08640219359269602940478f9726714d2e97a934aa6b33eb40328faf1f663e9c2ec866d26af0ffc9aac7b926a71f3c240534f873607f2988c3b704193e5e2f88255209611d27c8cf971f221b4c7cc433780e60cdc417934f039a4c447d4535185ca04f29a7c073105e4cf619b933ca097194c30c48379f5e20dc82553438cea184297ac26100e202c241bc83725ea11cc2ae8510906f4bd410c80431f5e4a0c41b52f58432010c97a50658a9607ea10cd343043220b40e69065263a119a832c073066e20c419a504ba096416e7d684131f55412e039882f1f5610a47d9470b8e7a1c2a10cc2191e653c6e949840084333ebc10c934320964d3a382cf1b1f323e547c985d900ca00e438291d484334d0c10c8faf2096049c83250598f9e1eb210cd343105a01cc19b88310432071c82c42199efe3ec40308fb31e8e3eac78e8fa50f4e04bc01a83d70176086482d504ba2ae01cc417904b20c610a483a534fa5ba20b4093934e8e0f02ec383534f94ca4d367d68fb1095e3dfa9a1d31b26854d2e7d292971f594d0e024931d25a64d062e4846aa6673ecc3698fa8a637012497ac07326854b76039882ea5a30124941c5c325a53d066d68daf0a6d210e96e83ea905b210c968806f105a20bc9418f40a5a301bc416882f1e8201240088faf22ae070c0d083bb263644d282dc7030f5120b6416884380de3d040088842905b416c7d78f410022012441692838386026c832ca65242a299c53184e31f61416e7a0801100de210c26981c10386416697a905a905b01bc825906509a620c442181c1038620b482c5209a30a4d1a8e7d209268d4196999906d08524182825c433084e4192823c79d07853d06941806f268201bc968882f25063ebc1308269208e3d04825905700c6473c20d9059038611cc2ae8516a5f7018c97d53498bb609229a3c5af0c094cfe2fa840ea5a34b4499f5343881e162c969533fa50601bc99f934326814d162ec866d07fe481c24253439f5e20dc7d4825d26714d0605981c11f514cfe269933d9f663ec43638fbaa0bf3ecc2198fb0a0b7416482f86c720b54cee948929ea66710742099064a50701bc7d79283016649dc0de92f5105e11d495185eb2666185433a8fbca6673d1c7d8833b0b8617047d5831b1f72125c17f8c2ea50701bc941933304c220bc99ccf331f5a3e9499bcfa7266b01948e7477b8ef648a2999d2831f5e4bd40e1933320ef3ccc7d98fad1f4e) (q (ReplayFast.packedGroup 6 0x18c631886370b4d547e1118221058d547629f9444aa3706540cd8028aa3315440ed853f0f2153ce18994f2aa2f0f7c23255158776158c0ce91bcaa270eec0c4820c841f158c0c5820eaa23158c0c591bcaa1f0eec0cc820caa1b03b4100550b84121d763ae856caa1344ac89783b1299a082432080f508f1541e2b08478aa0b09341655503820e103423a5501818e03d409354ff849a0d62a7ec091025153ee2628472a9f3122427484a084170ec410554f78a4a52e2a7ac0a5025553ce2e78240859f0d3c127826a85970b3c1b682caa9970e7ca6554f1821a194c16654ef818e048aa76c6af066153ae99682c8a8cb171412054358de250d419f9464a9d31c8429154e78d6a52daa72c7e129c744cca1d54e18a92451aa6fd4231881537607381faa9b70ed416454d98a7a460aa6bc48f027945ce1da9172a9ab103423954d389a620c419854d1a96a20e2a67c643299b0ec42ac86f2a99705840fc5463827e518aa64c3b522e14a3e2cb928ea98f13e456e54c58d6a20ac8a054c38db250d4378420ba25a082a8d5c0f5235553062a49262a97f093416454bd8a7613e42b454bb81ce463214bc27705a60a5aa5cc653021a11daa5bc48909ce12eaa5ac7d7094152ce1289250a9631c3c3e854af8d4e444a31cc6390c66169aa56c09b025552ae1d594778aaa51daa54c6b5294f0eac3784f3387663ccaa52c2792947043416354a1907e50eaa4fc34b079551be1d080e503f205640af808f014a48cca3748418912139c35a84a110821bc2a11c55707621ad4a11943aa93b151c2bd549381c2524aa4dd061066952661188314a92f17c430854958c861bcaa49c0d70051524608080c4a91f08c4135548d85c60c62a45c6f90afd51f6357947ca913119ca43c5c925a552163578173066950862a086d928421b92a41d14b0dcd5206074812a86070e3c1815475874251d2a3fd12b0de551f60c884d8a8f7194c164547984a2041416347dd8eb61f72a3bc6b50de151d62a4941aa8e713e45a1546f81ca51baa38c833230551be0fc82a5053e057c2e5823e86070c0c3ca946d90721b92a35c3950a8a189c373546984620c5aa33c399285d519634e86d8a8c71a3c18c54618a4e4732a2fc50b2399517603b8028a8b71a6434d8c2ea8b3450434c8adca89f1524a275457907a1f6c2b454558c7603a415254538a82460aa28c3110d4d513e37a9262a89b157c89f4b75875e0ec45ba5427877a509aa25c3b10de251268968208a88f44ac3785445829207baa21d133230551061b982a0a87f0db4150543d8a821a64372543b8d324502a1cd17b0dc950de36c94358e36211aa19c799109550c63eb849ca85f0ed41e8542d876a0b32a15c549269d50a60a981f2a84f0424905542586ae02daa11d17b0de1508638d88388fcb1f94425541f8d5e1bc2a0ec8390e361b6aa0dc0e503fd50661d99417868a4492a0ac3b104161bc4a09c17328231abc199540f849a0b1aa06c34b0c31502e2a4918aa81315240ff540780ba108c2f3808924061002a02c5bd271d500e96e8447032202ca96ec44725b9500602c8082a7ff06c49c68769011544de03a9136a7fb179c12453fb8f861f4c25253f9a41e4e3a9fbc58304914fd612080f102d54fce018920f27a94fc62ed805d04954fbe2ed85b10cda18129f6c04d02554a8e24d92a2a0c301dc83052a580964a940b7916d01a94fae7cd8722a6d700bc217936aa7d3013411e53e785f608a29f2c77908221cac04353e38b760c040418769045d4ed602893b4a0e716f483953e18ac644d29efc4110c214a9602592a4a7bb174402a9360a7b7454c12a53d980a2173c189823ea7af10f496953d58b624e3a9e9c3b322e14f463c482d88c4b176421280310b622042140c62505014f3e2d885d50cc64dc49c753cd805a4f2e02c8086a79304d4186816ca78f132c21e88309023204404353c58ba2015496944c5898a12fc29b476d8eda08ba9e1c1b701153e662ea8f98a78316f49b553bf80aa4d8a9dec05322794eee2dd938ea77310fc969536384b64d8a944c5e125114ede14580cea76b09942e293b3861a08fa9d7c2fd275d4ec62e08610a75f16ec11753ad85f62ed29d5c5bd07d54ea62ef93a7805a48129d2c2e306651db63b68156a747170c9d0c4490c2d4e7e043939da43609229cdc5ef0886185a9ccc5f10c2d4e5e03d9362860f17f412a4299860e0a629cac07101651cc6336841d0c091c0e3818731019d4e4e1d99126a72301b408f81c3015d4e3e01b828b04594e3601e938b85f608ba9c4c44f008e099c93b53878b9e08fa9c2c2e307720cca9c1c52509b14e061ce916aa6ff1714223937d8bde185a9bdc0e908d14de60c2813ca6ef01bc0e080b2a6eb099c023807126c54dce2e2823ca6e346a44068604a6df170c26e536d807e16f49b582fb0e2b1ecc38a822ea6d7125c1f65369905a1d9a9b3cf8d0c094d96216936485330a6411d53438bd64d0a9b2c5bd045a46241f653638be217149b0c255047e454c11e535f8ba208fa9aec1750e054d5e53289e902f2284a9a6c5d104794d2e2b08476a67b158426a533980e6111c05853378aca46f23b6c7450ed94c66024844d01614bfe19d8334a5c3058495cc39f2527152c0fe5209807e16c48b7c605101a41d68cb83eaa0e700fc98c822ea09f176c82750718bce) (ReplayFast.packedGroup 6 0x2f666a88c7318c218046b3837903ca0d9c1b781e70592324c15791e11a0610fc14f8c6f05162f626a8c52b08ce35ac6a88cb300ba359c0f281e71a0655fc7588cd31d1f021c90d92889ad735446598cc51ace18040f281e7085610d465f8cc91a0655fc94e88171d62334c6528ca9034a49ba6a8cd670c0207940f3802d2af247846818d511bb2367c21a828b1bba4a7440b8d151a72016c0d2955127c61c946f591a904520bbc3534d51aaf218048f0957f005a01746b58e81086a3a3c6a891b501063a9c39185e51f3555fe3008cf12a613546747929d102e34bc0d28d509ad70de40f3853106de078c32082c91ad611daabecdd908563742937c05d24de4a22abcc52b2af2119aabdd189275555e66b386010bde54c41bc81e506ce079c681843f053e33c4abc805d2af555e60f381e51a0616fcabc957b9bb2379c6cf866505162fe433b8df2aaf300b404387270f9e1c8c89c92890c2219642408e8099e319c495646018622359c1bc81e506ce079c6658c8d1cf63784abc8e9919e23914681829f1b6a09bc1458601143933c6abc8e9900ba00b421580870e4a1c8c8cb913907d6160c3f88cf0aaf3017401681e503ce199415792890eee1de43c4872b05b2021c145842b1b6a340c72255778242287aabac1e503c2014418681cb02cd55ce6598de71baa325c674553f805a00cc65f51d38be2474aa90c36706de0f2aa79c53108f14d769ae94f314660b4c53054f385a20b5451e535d945e292c16b8a40a583177c90251d384be184a89dd1d3019d3e3e89d92889e4f44ec1244eb1806200b46574cf188de33ea640c05129e53196163865690d3096c309431199e20c446b381e503ce36e4681886918c231bc642828b006e4f5420e876b19021cd4237954f18c921a61b3837903ce07941888db91a060a7c67884111ace078c21c8437084a39dc6628f271f5e396c10b828b27aa11bc99f87670ede049467984cb0e5621a450580bb00b235249ae940099e30c440f281e719e2340c6dcceb1086236e2758cc85085231f2678c3111ace079c0f18cf118c2324c637866305164f543b587892a7e0b6463282ab1ad704ac08e4cf183ca079c21c8431086e109471e8e77198a3c9c7408faf1cb60f7c331828b27aa1dac3b787890e560b641578dd904424f1c0148d4900a6554469343119ace31ac188953119e23324662866d1ad63ac465780311f1e4d4c3934cf18a56079c0f2956919e13706ab18d4099e3359c63583111b8233c46ae92c12a4133c62ff85310a5614d47a093f3279e017402c805b1cd237546788d452ae341841928274aadf079429581e72ad3340c23355658e5a022aa90d3f3279e0164747846f19ed4c2618786a6a5834f549f993cf0ede016402d872b0116068cab18d5108de337a7c7c08b010e068c02d8f8e9d6335ac1f081e503ce087c2e58d03005232fc0158051194a3ac4045955103463e3eab18ca89d631c943959197101e4a8c97c934719ae334c2eb85db0c42336c6598687243d35ae0f281e7198235ac2ec805f1a0632fc0198e31aa864d1a6e0c02d2a5535ae6578cc10c4b017c3124d53810e017c6bb4d378a6211c264dc06b1011325e05d8f8e8c0311bc09243119ace54c41bc81e506ce079c188860118c231f42e48d03053e31bc9e78c930c42327c339863e903700b40458087036e06b402e8da71a6e0c946cf46019ace54c40f281e70da61b3436386011a06206c9848cd71c6237049f9805d064e37aa40dccdb1b8a4fcc9e7805f00b23a9c738846f1a11180672793091ca50c46a9886cd0d8e0c4464b930919350c466b386c70d9a1b4c270803325820c443d4919723c6203497c8601268e19b43d38d531036017c6ad84f50111206e40d8e6c8f4f017404346019ace1b4c9608311232e203497c87ad0f9e1b1c36683e50bfe176430087a6903714c429a8e711baa1a1c40d47a7aa6235acab487a71aa611bc092952109091e9e270867308b23ac426987a6a5831c948cb80331d4716bc1f54d6b9d4e4c247514d5b80be10026a9ccc51d024f342378cf28f4f55946ad431180661e9c9428d6b0116021c0d1831100ba07846f592c11a290c460f0808b034606b4ab7832502d60c446a9556f864a343aab6c1e503c201440b4556b8c42487aab4ce71261239b2ab3c1e503c205a2ab2c1ad0115558e0f281e309960682927c1e503ce168c927556188224b4aaafc05f2abb06dc04452bd83ca079c95e555b8a6217ac2f78470aab316fcaabc6710c2155560f2836f06ea078c0d081c50661554e2e184492731554602d81a50105553e05d80cea0c7418c1f5554d886e11bc731554b87d61eac0435549aa9201540248c6eaa9331f40238daaaa8f35041928e1aa3bf477c0415545836206946d383251a6d550e97b8086aa83154ca8552bf80b6069495f553f85620b62a94c5f104a9480615785e100ba0b6490082489b7310dc71e4ccf9b7254a46674db985160a3c6dc4d019a020ac41568de69a0314c4295853519d20abc680553d9ba20ab4676553b87c211caa9ac1e503ce54d2a9cc0a90c1e1152a9bd21b010d54d611e821f0b2200a2a99c3a9078554c6295846aaa5f02a4137552da32e4a8aa95c5d92409253e0f281e7129e25340145529851a32baa93c17904094f762fe807f27b954961269523869e09caa90c4f914dd)))) (q (q (ReplayFast.packedGroup 6 0x54ee2de803f241f483c1164f279e4e08b2a9ac1e10a56079c079804f08c954c60d5808aa89744e412254078ab20822a02c41f2a9938c66dc8e311c794f467008e81251237629d0c545072a1b9a6a5d13107850c1e03f830689e713cc0bc8d4aa68b10749a253718ce6366a95ac53108ed496697b8806a4a7107c9d44f9b855e4bc49444f439e86055a401c423100536b60d684af280d2f6601f8bd8885b3e6c6d68417085a397a7cdce391c8a10847204dad9b5a398a73bc5910b2600a26d6c4151d1534369ea85b126e132be20e84291c713226a9d8028990b01140b74c6fa7aa0c469e8876a819f033c188852b04423e6a3d8c3e108e11d0633b86128623033c6b3837906ce0dbcab7829f18de0c441648741195e32aa3a0ce77129d0c463a095311ace033c6bd956f06ce0de414f831119121ec2637c74106220d9c1bc956f053e35ec0678d672a6232146448c6f1acd32163d88c6f9ac20abc6c647b18a6214ac29a846f19823d04731828b27aa19b43b787b11f2238e473a8c850ce6259a3a0c3792ade35ec0678d672a620dbc1638c6f0e8234046d691d9006e0a2c90b93d50ed61dbc39a87b11a1a3e44a9e4d0daa9e012495e92590ce6343290bccfb055a37828eccd9f055a33926d6c5310ce2478495684728e83359c637836f06f20b1c18883672ade0a7ca9881e10a6247644a688e3051603246d68d9f19ca018c8f0847701f61d043bc8cf11b3e4bec6da51d9819e14ac7cdcc8508cd39de517809d174932160f281e707be01240144c6f8622033c0f2852b03ce33041f08c6f005201242334c6f86de0de41638d671966328c156812710d90c46637836706f255bc14f8d7b019e359ca98852b190a0c442334c9f88263912188c1e503ce01240148c9f1cee357414583111d0b02a44334e7792b232be1458d5c993f1044a434c89aa62033c2df955b0ce2485c8f04c8587f214c46598caf23c23214665844d197e11c2642c41d18f33e349f74c6f8a560f7c233493586f20dbc0f381e3023a11bc164431183ca079c499893500510aa61fc8d36819f31bc64282a91cb6017c64f8d67198a0c44644853108e211cc73b92a91bb2033c63c8fae9cef0aa46b38311191254c42088cbe9b934aa46e84c9f83ca079c7588d032a7d31be0f2852b03ce327c6e4956918dd033e12d9060800f104c01c84811f521f340038733019d387e08681249b930aa4298847106ce0de4113829f1ace54c418882a9191235462df86210ce218fa65fc5bf1aa1327ea988d6706220aa464485bf193e104420f8cbf1cd2354633891d8997f14c49294c9f9ace0c441548c89193e330402f81e503ce35446578d032a7e32fc6b5c0870e4a465c95a83ea9aa3017ca9885bf1ace00c404387250e461c9c8cb91e30f9e4eac65f8d2919a619c46a892291965327e2958467193e35ac1ef836706f2089c14f81e503ce3724014812b10cd37261b38379044e0a7c6b3802d0552078402983f316322fcc6e48d230296054c045876904513726016805f18f135ae6b3831105523224a9885310a5614d4ab78f4100be00b42df93a9010e36f4391867123c635aa6e2c5f10c2534a63328480993f327c39191e31ace0a2ca988311055232242df8d29275255bc6de86711ad747846a892291b3d35461ef85eb03ca079c110802907e61842694c28b03ca14ac0f395691b59327e6b3828b05060c441548c89191a017c02e805b1baa36b46a2825b2a6a0c940288e1f1a4606c40454c8d805a021a644cccb191a39ec73181e50a56079c64495691b69322602f841f005a31e695a93f885530c441548d8498e710ac5ecd57b28090aa6a988d6b05512abe12f935a855314ac15484669037206c720842b1ced206e21784351c7918062ac944a855354c42df81e703ca0f8415482210052359c1bc836706ea340c21f8053053e20c43008bd918e631e418a8c9f09a607546448aaf05163ebc6d8881b1b7a1c9c68dc66526a5327e1b38375062a20c4298853509b206446448aaf051636c46d386cb1b892abe0f08b1917c22abc0a48c939a5206dc68d4c8986ce0dd418a8caf194a32ec0d882fb159131f60868a2498f314c429a825f064a20dc26c4c738bfa2fa412f93a097b3359ca9882a906ce0de40f381e51a060a7c300843f106212a41f082210052014c0158bd9198a329421a8cc9102e32a402d812f034a5544633c7230e9205fa5ecc531087e11dc41881e703ca0f84110802900a6340c015836706ea2f647d78d27051631cc73b81b318ce0c9418a8e2305f606445554c679a92554439291a927ce319c9584c738bfa205c6a4805b034a55449f187251d0a46a493993e718cf097c7114bd9887e20c40f381e507c2088401480531a060d9c1ba843517b20c1c12f831517d236c46948e27051606c417d8aab18c306440ea4be986de0dd48da881706652f66086843f03ce079468185bf0bfa2f641458dc90cee18425ecc24d143918060f381e507c2088401480531a060f946308c8519265524332828b2562319c1b3837504be31e418a82fb17d219dc64f42a99ace07940f386011aa231846428c7317b23e6c64982af0bc2199463e8d0318de00dc14582d90f0e1e148d48815055208b263ecc8506de0dd463e8427191255fe8da9579902e0ce27cdd57f23c12f66a98860117b235ae2958cf108cd) (ReplayFast.packedGroup 6 0x38e4691952d1cd91ece00680cf009e1ecc20c842b1cb51ece71c841f1c791aa600680cf065a1aa43d991b5102e0dd41b7824306711ece2f7804d0096013c0158013001a00546c485bf19521eca659c0870e4a465c9d54ca9809e206c02e802b010e1c94391919722724a241f5804d1b12160c2de82491b7a0aac557c6210ff319c432b47ef81de18fa3d9c81b00ba362468f8dab1c821ecc981926f27c61c8c7258e4f227218842d386871ca617943f8846f19d91aa66c4832d001a033c02686a91ac21fbc027802b0ff22abc65481b301161c948cb91a91966386c9e08da699670034067804f009a00ac65983e91b5532ce6c48c6727ce4ebc1418e4f1cae32ae33b9286995339046d88e27192716f49ff4c678b7a4e325f4cbe913ca052c4fd4be982a605344ed4aaf801a36241bc81e106de097c5578307059a41bc51389f50296054c4ef834914411fe600680cf009634423f7c00d0b7e1fbc5f446a9801a033c02786a92afa0cb400680cf009a012c027802b1b1216fc215881b1a4e3ebc40b87ef0b7a352471195510ed24e323f7c25f27351aa600680cf0096013c68f86a90f6706cc3d98e408d530034067804f0096347c19684110056206c41784a9102e350402d9551025e319a196c0811b121aa419684611b7236123d9c1a3034a37023b9c21f009a00a2196cd850d523624196877300661fba3b9c32d19661aa43b987b319560f843fc47b38d5232cc196877307c21ecc3fcd549009e38f23d9ccb3065a1dcc3fc81e503ce1ecc6818faf1d0238046ec85b119251ece3d98df88ff3015c03f80791c021fe46ec47738ee60cb46598ca91957376402e8e0108de1fe667995370ff132a63b983e5065a1ecc7004c9380ba20223d9c0811d0217543318dd900ba38c23b9ccb30d520cb46c487730e4a465c65b477387c25524025804d0b5e324c043877308de3a0497c8d668ee70164679432d99661aa46658773009e012c0268ca91ace19b4196846f0f6616bc64992f9268e36f469785d727fe3a9c1938e2c99270034406880f232e46a439583ed010e022c02d81a31956343c1929563192532ae67595448f6736ac68f85b11c961754302880d101e46a439591c92aa2551a196c66d009e013402583e11b120cb46d58d1f19da16c402c80870e4a1cac8d4880f045e181418085d70baa393c7298cab1c950cb633691d50f66465c396880d010e4d1c02c805b0bae337c1968d0899d705341174cab8c421a1c2e3921e99531aa43b9804b001a332c6598ca9010e022c02e805b0346345469c956303663772654c6a90ee6012c0278013199632cc654872b101e1c948cb83e11b12372c6e88cab1a2a19b431085f525464d1c6f585d70b8e37bc34385a699531c8c89c93f08ee7332c65983e10d5236240f281e72a9211846758cfb010e1c943919197227232a48ea8dab1ba2087c3fc802900f21dca67dc1e503ce015c02e8029043e367a675c6a9199632cc1f0954919d6362423087250e56465c4078ca923aa4fbc6e84ceb810e336e02e8d60999732cc1f086a9010236240158033006200bcaa484611b56347c2e59587053a0904186827299671aa46c48cb3198b00cc2308d70996732cca958e5a996f3a8c3f74cb399661c946a94cb3a32e32cc8ea8d70996711846c44ca988c238048ea8df88fdf118471e477388c233b2354c0cf0ee633ac03b8cc519f61aa46598dd52752379a354c0cf19d601dc662877319f6332c03a80570bb6336ca9f802d005e32dc6608ca90fde334c6528c9b243a16b465d86a919ad336e2ed80cf00ae021c39191392692336c15792051bf9336e2ed92051cd1332e06780571c12332c6f08e99005a3a3a662c0cf19d601dc3b98cdb198a398c6658de11a8b00b49544cc58ee633ac66d80cf00ae003466287790e56021c045802d005e068cab38ca4998b1dcc6758cdb019e015c6a285d9240a0ffc01687b9196e33143e78d4d8cda12026a2c77319d6033c03a80771baa49ac6a24cdba80a39ec2128e5a8fdf332c6548cb319b610943f74d2b8c4219cc32b4cfb99f6109420f8e7a99f7398c21b8e5a99cb339495b8dbc99d7415c3b9c0cf010236241bc836f00fe01e41638773244609bc0928ceb256a287c9b88a1d05a628b2655cde11bce4be46e847738102033c03f957704e601e403e8057001a33ac3b984110102362465594871b7132ae6658d4d1bc2485c73d802d086a512c74587232aea5544695477380f201fc02b8773199633ec6f092172ad1328e6798dd919560ab4aa6477380f201f403f8057279a33a466f8ca3005a1dcc04353cd80fe32ac391913925f63582655d3cd195533ae067807900fe01f46e58ceb1c1232dc69e8e01086e4f343b9c7730e4555de06780812aee382470084372b25468e8d186e6aaef033c03c807f010255dc90b95912b2701e420381251449564621b958f9bb20ab4679557786de033c03c837900fe0b1c0409576aae755cc6e5558d8af61bdaac3c04d2b0d1d062df8740801300240bf4c9f993e39eaac5c19103a556260de80acab0f172c14e823cab0b047c0674c9f993e398aac1c00d0086033a73bc1e503ce39daac0c06d20ad55ee29891dcaadf1eac981476d8b760c043b65569aa9a4f32aadc2652735553e15681ab2802553690d8244aa9307940f3822100fe00a2a9ec43f2685)) (q (ReplayFast.packedGroup 6 0x46f229ac05d269114c68d4907289e7170c9dc442d83ca079c3b9432d80fa134c1964375860208ba196c4cb2aa9026698a8248805700ac04c8c6a84330d5c1354099813208640369584843336241ba8219065a01cc82b432dab060794298852b03ce033c230857b05520f84aa4802908ee35ec6b8836f06f20b1c21484271d16381467b8ddd0ce20ab44b9847b12ed0aa66b88d81082a35da10cc0992b060dd40f2853103ce08641548c891ace33841b782212a3e25c41568d608553560c0f2853103ce02a4644836f0442547c49b8d6119c20ab46b3421986f214c41b7853503c601cc049807100de024404782c709ae2eb47cb832c8133560c6c481e503ce026406784610432088401483e1195209844324219ab06079c0f08099019e03cc1418d8908c2331410c841103c60aa484d8935055632cc40d8cb68553026406795831b12331410c841108c232940f3837903ca0dbc16382a923b221b44378028855308642088d892b0602640678cc508c2079c0f080f30506329415481e51976206c1f084471c8a38f4014866d112d026610c83750a6214d403980710132025c036806f09ae0dbc1bc82c703c6287c4ef8a09145205e4196c7b31a7908661ba83790a620dbc29a8219019e01cc038806d00de0b1c26b832d085a2abc7048dfd1a7a381427984af14c92abe1ba8219019e0dbc038837900da0b1c216832d00e614c429a806f09ae078c90b84f30f66289404a93568f6734e41568cde89e72abc20e84331cbd10b603985310a6a01bc26b81e31486287c5238a0d012a13cc4f1432d8432033c6c48cbf00e60cb210cd58306ea36242988535198a11843d992bd00e601c4036806f09ae086465d842d0bd653ca65dc1e703c203cc1418d89198a329440d8cc08f673624ac181e703c203cc31e8461198a0dd43d9957b249e02c40578ca907c2552413683550d4a36446c286cd1b0132a66c481e703c203cc1418cc505520dd42168ca5197636d4722881b8b7a32a23d9d5831b12079c0f080f30c7a332238ac5bd007e1c521bac7b3103601cc22283e12b06552495e840f09964c7c1ba836f0671334e05780b1039a09b2664c2a90c21206e0158c6b10363624ac19581019e11846b38cc9195e033c6c4853108e211cc0868653198a32ea664c1e30a62079c2399585023932be6578e5b082e38f240dc81b1b0933160f081e7053a03ca660ce391ba24cd46764cbb83c2079c079828303ca32ec0148cc50b5e32a46608fae998b38f4660c66d113532ee0f1822120ae426c1558cb30b6232a465bce390ef63742659c5310a5614d47a08d9f0ef701ac3bd4ca9807e32a2652cda31bf200fc65b4715a5460c0438a4aafab1e380240dc02b1036113c635481b9b1232fc69b47b3805631aa2f2c03f0b7a08b2196c53100da11e2154c1e103ce18ec079402b9b120cb41548411197e34dc1968d890a6200ac0678079197611da015c2a91b1211841f0802b2a920cb41b783750bca01e4abf881a8bcb0aa42088d89065a17bc2df955725690aa62f282a91aed17963d98d67005636241f0954908c233042f28cdb1ae20f84aa481e703ca00a410f8ca50066021c3919139251211bc55745e587c200acaa485e500ba016467445e586de0f84015954906f20b1c6b381e703ca3304014821f249e1ecc6c48461196633146768dd11b560ab40188971010e100c3919139262e4a6c2f28e52998b087c6c4846107c200acaa48d670066021c3928723232e44e465293ab07d647649fb4cc18f660cb46c4846107c200acaa48d6700ae01f403c8cbb1a0232ccac3829d04ca331401980870e4a1c8c8cb913907d633042c18cab049237ca662cd411ba2392c70d85e12439330601983eb0b0616e41248dea997717bc2df8671080e1842659caaf196638f49e880332a6d2abe6de8aaf1c9532ce3328ca525124d4c3bb4ca59b3e3744557c03119651ece1548d670056033c3d98aae99470dd41b7832e955f015c00e8e5b2a9201e465147b3a3c2033c00e8d6700563624196808106f20dbc55787b32a9201e41638125148633c468047b3819e015c1548d67065a36246608cbf005a021c39387cf0f652abe8f080cf00ae0aa46b3832d1b1210fc660802d010e1c9c3e787b30bd62abc73a47b39a5239a2154c02b065a07940f082a9005a00bc3d9953f1d62329494e93b5199232ec0b783130da2335a3d9cd89198a0aa615487b307f2362419685bf0a621884338863f08c20a0c14e80e919a611cc672805f2a763722672c1e703c60b0c03b811c99a7017c6b58daa9997007491547b387f2362419680cf1996188433885eb0f65332e02f80870e46478c89c8d671b120cb42df8ccb19e617c490285830bbe334c9fc8ce504b6184c33b8eaa99e70fe4ab98d0127f9332e02f80870e4644e406780771b1a4a246b047b38a621ecc32b4cb79b1207840f380f305060a746d185bd19530fac8c4822c955f14c469587b3823211ca015c02b1acd1aa663381b124f21dba015c6a91a6e0cb401585f10d5236242988aaf058611ca015c7b30d520034067804d009e00ac6e88d9f1baa017c20c8cb28f670174354802b1b120cb43d98d370bd62abc1558ca90ef639c42f2939e8ef7179c3bd4ca99b121aa419687b31a6e17ac00985bf002a18842d3800d019e012c027802b0d0e017404392a90e4a) (q (ReplayFast.packedGroup 6 0x55fc28384ff18a955fe57284fd15c155f637d8ff4aaf70e5c91755778ca611da25dc51d097555d613f80dd018955ce2e285c106354b162b092c4aad3190407a82caaacf171c31f5563a4b61bcaaafc27f01891c761118221059119be38e866ea89353341d885592891557618a953f0479555e2e5863eaaab155437945958b2a18fa173c641299906660cc819300510a0636e82e68187030c1404c5b89fe316a7a0c54b073e3d02aa8cad909ea3132aa7c7e5096d55362478536a56b0e7c0b292b48e9f0e141e241b98ec21d3c0dc55498d1e04fca7c53e9aa7e4fa418a5547a8321beaaa2c0f50c824d2a911c559076244bc8959222aa7f0c542e78318aa7b1abc26f553b8e2e16221eac55709d20f52a9ac28906bd54b61c9943caa571504370552790961d8c674550da256349aa79c5cb230152ce1d583c4a943013c92b54958ac60852a37d14b078951a61a18ec8a8c7452c8a0545d876e44d2a25c14b275551162b28476a24b0edc89254418aca44faa10c71f1095506e1db91709f7f1d6c7df5163a2c60f0aa02c5432809504e0c38804a81f150c1c39405829607ba9ffc06d00e20b1a9fec18d296539c67388bc2a7f317dc32b524f8d5e05cc92753f781b603129fac11710094fbe35a8600a7cf0e548a753e38dee02da1eac48907a948ae1d88559245653329ebc6530ded32de1d88cb6a3130e548c453d185c60cba7dfc83f0dd13cd61ce816501d607e215bcfbf1e6a0adc7ef53cd808602b29e3c40327831584238400f80da003c05653ab872a453c3ad94a0801f003c08e53a9893233b29cdc3af28ed4e360c4938d1981075609f81d4a62b15948de931522694e3619985fb04aa01dc1064cb784f20b1c8bf80f50c824e34a034239847232da9cbc0710f754e3689694cca6e71264372537182e646f29b2c0f126af152c23552c5a58a135a0f5c13f03d54d4e1c486e4a69b1bec6ce52a38c824a8a0f5c0c703d54d2637f8ff4a6831584418532984620a8a98bc3492b154c560c08116a60318ec15152e38806114a95ac23506294ace0b18314a54703d423b529b8df63f9293cc06d00ea074292dce311099495620184748813063c20484daa49f349c915d12d040d488e6939413040d485e2b28653242d48763cf83c4a42f046c23b4e5b844a396a8f0c25322fd46aea6691ab280d47668be8ca8a31344cc3aa854519521b9c063862727014546292846aa29b1bf47f25145830e4ca2729c3891ca60f12839c62d04ee0a52837c0f103f1415e1b98318a09f3a2c8a74117822e4952824c5450dcd3ea689986e69f3304649804f9783ca0b948a84f1b8a8a0e5478d81ee822b14340eb410f822a043a7a1c69909fe50827a0c1652a193c6e8be91409d631a8c18b4eab80f60952753c6a306313a660ae816500513a3e351831a9d17458c1e24e818312344273dd131078938e63078e389ceb173c3514e7186862a9a736c3a707522de2734d51b2379398e1b98365062d043e08780289cbf1a6482147518ea21e8a72dc2e5005114ae295953508d5395e02693729ca71e7c8998cb285cf0b9c1bf4e4f87be0f8422842a7854e0c72725c8130ed51a2e34585a69c8b1a8c8214e419b36454a71ec62d1fb938e612680ab04e538c639083c29c5b155c1044e278752082265fc231197e0c52711c27f1989386e13c9122854f0dcc15346938d264aca704c64b0c9e169a328c39f03f9193632686510b4d381602593f49c033404a374dfd88263ea23d9c4170f6537e602e954e9be70174aae4def8846557a6f3c03f26c9378620e8f988e6317643984ddd84b64e5a6ecc42920913756214904e9ba301749714dcb80ba4872657c00f228916ee1d7949486eb16ec1ba4c9f8b8654f2639ccaf193d0b3e0188c72812b02541674dc98aae549a6e0c02f2aa136f61c694449b730e74a344db580764f9a397c0372755122e1ee848a85c3087439741df843a0b8205fc1df017d1c5e10e87168e1b0874386478d87b61e3222dc3db08b51e2e1ed878a8f1f0f6c3c74d278ab2349a654c395195136c62a3846a9b5700fc9d54d2b8be634aa6d3c03d2545368e1d0941a9b3f014c9eb4299809a0a626c6c07d278d1fb603487ec9ad70edc9054d61871245326a9c65f0bbe0ac430e86488fcf07843f34d118aca3442437c5cb10dd35261f095489a8301549a6483180fe20c269ec05524b534de1d8912f225634da69cc3b72a2134de2ac8d27040e1abc0b984d89a5f14fc1c685050ada4654a8e4d298ab220cc41f912f22561c8410494cd056246ba693c3b10de1348e1ca85450eaa44cc0f794632281347e2a0814b072a07ba68ac24d24a134461de811b0429343e2a8856c9a134d042334d0181ca532a67dc54f0a7e15b267bc19d10090f561ea820699e70db4678c361054133b605d80351e8533a62ab8179040d339616a883499c3157c66fc6f50af9336e2b28cd7821644d2664c56d236e1bc2662c3b9281d33060c483bb065d32fe1b9836304620a8265dc2c9059a0304a2e4cb7873a510418b4cb3871250f2654c54503e124d649a8476994b014ca434c898a9607fa557d3c508d1299627c8c40926b426c03c847090df013414e824088bb117429b48658b8e55aa3d9c0330b5e17643d980890e4a1c8c8cb91e307da139c6ad47b38bb200cc2d784ff09ea3c6c1f647738776) (ReplayFast.packedGroup 6 0x343ab32c3912cca1d7ab66c4550a315b2e53c84ef161908e62e082389a530e9c69451b98aa246e42b656c989965aaab42c3e104425a12b63c317277a0c52b62c3930dc95b0e1c881f0a843508488e56c186c20cca275c4eb1372138c4d94fa987123ea2275c4eb09ee2722995c22126555afe8b181f085cb056c17256bd8a7a15b2b5dc69911ed5ae62a9856d0fe644aca6656b78dce20f43ed8d0e99d30ea467451299a4632a41b99128a3cf0ea48f34cc98aa60ec466456b58562501a28bc43d0a2d5aceb308616ad63159c28c56af8a5e11dab56c56109ad5aae03e840ead53005c00680f2ad4f17f42d356a5a696103ab51ca230686277ab50c551294d5a7e1b58361062d5a762a883ab23855a3e10f968ead370eac8dd56998a5e11c2b4bc437279d5a5691e9516ad273a640fe42db855e0b6ab48c38703e15a3e11182a0ad1b1d543cf968b87560f0aa59c38929655a26313802a85cb123c1725687870a0eac16883c4ad0b17f4318568383224f42b40c5c10b8a0c5a16dc5e105b559feb3f8ad509de311ab3fc4fb09c62b5ab3ed1930dc91e6e3cd87a2acf713b427c8b98acf3154466456778a7e14ec50056758ace1bea831c5b520c5396e1cf8e5b06320c5c10f8e98ace7152c23256718ace551ab37c3b12a8159b61c49532acc3087cb30566b90da0b444335669a5ba04a29bcc0e300510b961729378accf13b457e475d8aa61d7410256658eaa07c2a39c50128e5598e0548128acc30884135565f86760f0ab1cc5052c710c260e381c10611597603980470161596e2a9875d040d58e62769638acb3058c0ad8116ac7f58fc508565789da13e46235655881e165c249565385ca056c09e56518316143426b564f80ea01dc9e8564d8a7a4d4a50fca1f14453f2e15882ad1f95592e3ed856eac9313e42808a62ac8f165c2c586a29d63087c1128eb0a6cb18ec9b256458a0a13e454a546f871251bc9a9564381ce3222758c5a50b263ac2b20ccb307124592b1fca0b05a22832b1ec4f91429542e282950a94cb1404532550b89f22b52753c5530752542a343c3190d0e3a9ab1cc4f915c554fe3ed8570943f58e450f4ea7aa7e3a9ab1dc39317ad58e61688a1ca35744ac8978279077246aab10c10b041d583e00c800d02dd1e9608595128efb0eac3d29476852f1df414b55bf814a04a2424c3bb19b512ee25d91828cdf19bc42451cba3960e6cae751cba39656fc5dd51cba3960cec05b42f18762156417888450b7557461a680b6ab9f0ecc1e851cbac42573a3bed5d10ef916368e585eb0b1941261ca8755226632a482480c72c1d58de2b283b719ad528e12694a2ac6b45ec37356338d4e583485656318b9e1a92b06c69b2c191aa601986a8ac5f02243b4822c9997584466585a6ac5b03ac0af81f8ac5707048de401f803e006408e468ba2b61a2c29b4ccb9996008c08e562988de1142b13c26d04d602ac308562586aa08d4050826aa8530e342a1942883f7152c0af81faab83060cae04e698ac639a2837c3a120dd56761d583832b39573e0b595cf1eb5588e1db9336ab9f57ccae78a86abe70524af95621869a3fd2b0fc2df2445585e316961683f703b40fd561da8a62ff2b0dc48d0a6d504e08b9413005147ae2fc91eaac331a6c3539042a9f30534a7c56178d361b8ab0ac38f0dd157ae07a8474aa4f0ec4a939476a49f0ee412683b10ab234549278330852b1b8c3bf835f05ee0a52839d1810c4257aa178c27707261dfc1af82f120e53e961cd8fa4ab8b0e34ae25613827214dab08c02100360472aced59d0789583e31382a2ac1b1a6461b55af876a0e64ad7560b849a58261dc8cb6ac0f149423b55638756558ab02c4910d19580e71886f2ac030ef408d951eabff1514af755fda25e44ac8d543038d4215040a68302abf71bdca3355f98706578aa4fc3b3293d57de2018456abeb0e1cae355f3829a2d2aaf8d59f22fa514a718c3951c6157be19e91631b7938c6422884d2b4238c2af6c21f044209b2af5c58b0cad57a61cc949eabcf0ba4199514f90661d4c1c6914f05f24502af2c39907a156562a29594abc70eacae155e18f3a577e8959476abbb0a243cb55db8c1e19faaecc0f50c01575e2578206abab17bc2d355d386c60ccaae8d12b0b75573e0a4815315c957361dc824d069657343b1884b1a4e5334357864129d557361a583b10ab2501c10380f502e6572e66283731a2957263299504ab630ee4ad855c7875657168bb879f2b870cfc1e155a1872a5682ae0c2e91a290afe8a591da81870afc06155bf869602daadec189259556ee0a1814f0e2556e632086af0dd956de1d483c4ab6b094416355b3a44620cc8b355b1a25e44ac9118373235556be13c8821108a1d7c8d555ad8eb620fc8c155aba2ce56a68bd9476ab4f170430985970d49569632e86e6ab47189c2345595ab2a459aad0c7552266453c17f9140ab3f0e342a1815303dd56768bb879e90430e542a28755226620828d5c3b12355208665488210dcd566e3aa81eeab3301549af55978b821a92acac83d0e3e36f27dfc545072a3efc6545387809a4e1aac9c04d00960c52a86d50d0f3956461c28294ab1f183c13a55858632014418b55838046005407952b3846a4acaac0c5590762081aa03c3b1280d4fa61cf93e8aabb55740238314a7d305849f494caaaff))))) (q (q (q (ReplayFast.packedGroup 6 0x397474391eb23f9382e04688bd19de44e440587790e56228cb878e0b086e10c471f4e0b8bb618147058dfb0cda38fa705c05d0066021a6face0325f64a247418e5d08de33d26e8c5ad1d0d22f636e88bc9ab7181497b87a699df4fc445148bd861e58c2451c08d04ca361a403c65f1f35082e72c85f51d360a0c02e8e0b1f36199473e408dae56361c1b883772e5e087c2e295d52e5a35b475282370dbe1b7472c85a7100e38ec019808d08563972046cdd71bfe05cc36e808d0d5e1afc266819d032239840db8dd11146349c2ac820a811b375c02e8e732a6e0232403c37106ee0cc440384190dba0da41b886bf095213340c88d5b1bbe06dc45e860f19de37d26add33b244d201e36e8dd30bce5cc472a86bf09521334403929f2522356ab98cdd30bce02343bc87bd00be1ad4200841f1c7d5cb6b958237043e323c2e297311cb25cb463f573186e20ddcb97c5ed06615cb6aea8c8318ea4a5c6418413190d575636f86dd07c25752b95c2370bfe09cab94c02d005e329ab93c6cf1d0d5c962e886dd0d455c8e3678c98ae3f39642e883df0dbe0df42978529043e47ac2fa86c91d52196c81c571b887a4f12b8bc6c12c8e38ca71bce431c6d5c5636f865705561deab14c41127894a168f193069d4b0ddc1b8832e9c870da41b88cef87961be2403c8071916398420c8e42900f201c63f84231c75201e20a842f190508de1b8837704b2098c11b832e848b174426e4237846e1044131825906e20ddc122849589a60cc2122c237048a10449e28247848e10742148e3a848f397420b8e3e848b099c6c3423784ce08dc12382451cc9091e11b82671d4a09644168de2848b08dc1338ea5227209646f18e0b048e33f415680630489091e1338259046e382c75291391bc611bc74d85e1055e091a11bc26304b20dc41bb832f04b2098c7529717100e20348cb84950ba6176c11b9714892b3a9489c8cef049633bc12c8ea523c612541ff8dd6892b09641318dcf1d4a5c5c403880d232e1254b88423784b20f8402386df0dba087c72c85a71ba6173c11b8ded1b4e345c0de9242892b0f8436f837d0a5e14a410f85f9263e47ac72c8ddf0b96173c6e98de5092a37b2677c26704b2098c7529717100e20348cb91390dbe0df42978529043e0004b8d971f07c217e498f84d323d639642e78cef1bbe374c9428dec99df4bec12382af2c5233e467792851a0d58a6b148d8eae3f0964b8f57218d9239cab8fcd7900d6358ab8ecddb00d63972b8dc37706e209641318330ae2f44e4b8b8dccae3337dc3648e14ae2f37dc3648e150da6381c98f929f1bfd3a9613182671d4a382c6fb86cf1c26173c364919b1c295c4e3308dff0bea383a752c80b04c6096413388071b0d396636f86dd043e0f7c2e885a6892b16cc24a83e69c5347ac19848078dbe0df42978529043e39641f088070ba247ac7144807900e373c70e85db268e19b4712480787c21b7c36e837d0a5e14a410f880723d6169c2fa8ea50d923952752d2f90d923aa2403c5cb0b9e201c2ed86cf1bd9201e40386cf1d41396675297132e2a396415597171bae374c2d787311bb55c5e3bd8e3b268e19b472e4e59ae2a39647108e1d0b5e1cc471257158bb2176c6eb4e598dbe201cb8a85f30cae19649a38e491a563962b8ac6c91caa39cc2d787311d115c4e36f86dd043e0f7c2e885a70be638a2b88c6c91be138a671486d30d8e38d2714d7111c5238d493f86c11c655c4636797110d923a52b88d27f0d923ab2752cea51c4239ac97c86cf0da638ec737927f1cc13a96b888e2f0d9e3a94b898e4d24fe1b4c74857138b5e1cc474157118bb2198c97c86050b5a5c448388dd2ae2341c46e78ded0da649fc6ef570f8b5e16b4728570d80e20974058570b80d60262b84c28d04595c1e03182ad01315c16038804704b202c2b81c3250ee55c061cd81f8adff104c2da83ff00020faa04cc5db01311cfe03081a3014a0c1c155873f02fd5ba61d5853d2dd15bf632191baadf71e7c3d196f38eaa44cc3ed962f82e245029c3c55f076e46f296bc28d2c5d49ee1879386a1ff00cc2ec927b268d43c6037804525ad43863328f9aa19b438487790cd084e43c2870d6f321c2104c87f56f387f2106cb7956f981ce11a2b7bd139253d5bd60188086a44f179c91356f3a1b210548774e8b9d164472b78c07104a915ae8ca856a9cd30edc73442a7873a08c415356ef8a8a15a48c99140addb1fd4ad1c755226632a49d080c72b455bae16b874eadd30e2468796790fea1ff489987212dcf4d4c36283c2adcb20ac9a956e387323ccab70c38905ae18b4a41874eadbf53348db85708efb0cfc3be56dd876251daae1c3832b855b6e2a784ed0ad95346a2986a129a15b6603b9528ad4b5a9423a56d7875e59e2adec34d2b7938e61a78e388f67017c3d9534580ca4d126f7c0311bdd32be0f08caeab830d3cae0437580760dd28e9c5c123a554761c6951cadab044caaf560585da5812b69c3790056189c1b382a4a82b00c47d7430baa3e0c2a65dc55928291c7638e8cbaa9f71584a7d55098ab25422420c5551081210e2098842a5ff05cc97f458580ea1612826c075209920961eb8824904701ac41151a38a7a468aa69c07d29a550d61d59434ad9b4a04b6656d1ada2310427d8ad2ada3140c27b8ad4ad7f0e1cb5f56cf8fea) (ReplayFast.packedGroup 6 0x17444518e932b320c3c3da8e590ba60f7c730821f0d8e39bc69285ad005e37fc6ad8e551bae203c3958dc1064a351a363c21f1c8e17443b888a3117a391c72c85f519de0234acc8237043e174429783df0a521b7c1be91eb11460c3c3da8bb10ba6350414183e51cc2017466e80870e56203c3638605087a16b46a18f9b1c2508de0468e472b32228c18787b51906326411b93f1191d228e3da8e470ba20f7c36f837d0a5e0dc42948377043e228c64187711c51228e3da8e471cb2228c2f885fd1a2d228e3da808d1c8e35041418e591146082c7328dff1bae17ac02e90e11cd5228e3da8bb11c8e39642e98e61011a228cac38c7b198637fc7108dd7005a4e7c36482af1ce617cc7354c7b8bfe391c72c85d3011a350414185d107be398436f837d0a5e14a410f91eb0bea33bc64e8c7b1bee38bcaa18dce98f75c4402e86c91c2a3e6c75448a3811a391c6a082831cb2399c7068e2b1bca17d4b8f805d1f363a7a3dac3f90dbe391c1ef86dd0ba249ac7238e590f6a228c63b8dd10cca323c2f58c9491471ed45d88e61011a228c336866519aa3a7c6f495871a8a31ea66ace471cb2398404685eb1d2e378cac38d451999228e3da8e611b9a196470c930f1047159c37b47b59cc21ed46e6935524511ed67308e471cb21ed44518bb10ba6023441185eb0be63a5cac38c9d2409208e02f8e471cb2174c73088231bd20ffc68d87b890472ec47238e59011a39848388e9f1d36561c2f68c7b1d5200b441148a387f24a4464747b59cc21ed44518c7718ea41c464a48a397620234730805f114632e4043802d18f6561c8f68e0c99735bdc3914c7b997241c466a48a3976202346f28de92b0e494c65a47b59c8e39642f98c7b0f6a37346f888a30d92373a3dace471cb217cc5d88cdd00be39843da87a699bb17fc72385d1011a00bc64e9587207234b43648e931c551ed673087b4993b391c2e8808d005a5ca47498cdc98f7391c72c85f3011a566464e86c918f60c3c69d4bb19c8e39642e985d11cc20234297821f0c4e5594b18965d191e199c2d58bb1190611c42fb936718e92ec663b837b06e21dc42fa8c750cf232541648bb0acbb02347238d410c4e0dec1b482a52d4e59747238e59011a566402a83df0a5e0ddc299821f08e61954036811f018204740568d032cb2451409e56a7811a391c6a0862706f60da415296992cbb02347238d41088203a4b2e56319c8e3964ac4c237252133766668cdd0d9232f2ab2d5650102391c72c958904164a4422b8e4c900f017440355899c9a17fcab280811c8e39642028456aacb55943338e47011a56246a0862706f60da415280e9145955967238e592aca17dc726843d0892398473292971bc5562672395650ba20f7c36e821f1c1155967238e4d087a5a626adc5db0cda356aaa1c2af273d47de29791f6a4ef01cc222931f016649dc0e68332aa6f073405953f18d821b3464e8ca119154f260379588a7670abc29a539f80ba4e7a99dc6c10d9a3a246508e78a5ef019498352918bd65a62922c6752d3146168ea9185248949ae90f9698a48b17643339346a3fb1a645e251fb80720faa8f6d0711d3d38ce36686d31c6543fe02f802f03620222749c051276539d63618e1298ff31fc20f84191c7d31fe643841318fd39862088e4da78a391e046852908ce561c2324e37a3f6321c2128e5c88f314bc23c4e359cca387672384131cf93556294846697630abc5d8420b846e087c2e887711bc602341058d409a874f147264d3b8d82326211bc21f0b8a5752046c237011a095c12d821f0ee2173c6c38d930d9e35b268bc5fb1c425c847324237846e35e23b8c6df0dba0f84b5342378ee208dc046825b191e095c63d86dd1a2e1b3c3518c989a2f023412d82370ee2323c12b8c7b0b9e5c8a3b8c771011a096c6c347b3a5b602223b8c08d0ee239642fd87b30d9e1b24b928eac99df19b43308e0e8f6702343b88e590bf6095cb8b8e348ee310942ec805f011a095c3b88e1d0f66345c9a347b38066550a3b8cd3b011a095c3b887b31a423a4c6a181ab1aaa1b2475684cd899a33ba6a1c42500be43fc32c8e431d5d348636e8e748ee334ec7288e37034606c40d58d210ee2350a71bc4250bb2017c1ff95650f7d34ee04682571a761b3c70e4d3b811a095c21285d900be491469d4cef8dba33ba69dc5d9268e1b3c68bc6591c6d33be2fd86be99431b748f648bd8a5e0f7c10f85d10a521b7c1be91eb1be222f4634c6c11bd902360468d629147376c45e8ded0b5a109402f8e5900aa37843988de91016203c2f991e30e5637c43f68087011634ec01781a32792345a046cca1101644e411b808d19de228c45e8c990d823274194926b18d1328611b808d19de31dc45185db0dbe0df42978529043e328463f83df0ba2374445e8c990b5a1b043028c9d23d647ec6434dd18cda321a650c237011a33bc45185db1ba232643668c8b0dba1b0464e8ca11cc2105c64191ed8bf2132435f4e61a68e19641a586f89ba322f40464cef914633bc6e8842500ba47b2705c7bd260d1b1e72c85d107be1b7c1be852f0a52087c72a85ad1cde3a4c8f586c71d593746677913910161de439588a30bb6023410f88bd1c160f7c2e88e591caa01742d585ad1ba23a8421b8c8d08c2336272ace55086e181433697129cab1b7c1be852f0a52)) (q (ReplayFast.packedGroup 6 0x455c7d74d9187be35de6bb90cf082e43e26bbc41d0826436a699d0fd0826437a3d8cd330f61267e1f083e326791ec61f083df0f623bcc77e84131e091ec61f083df0f62107c21590c28f630f841ef90cf0832439a20ac5910b461a8a154c547119a10543d8899f0552164401380150b460f7c8e68dd10a1e0ddc1b48e470d461be46c996bb03fa05b41a2831685530aa447885491aee0f846bc8dd1239935de154859f0b320f841f1855d0a6e5a64239865705865c546b1499f9b3a10542c885a307c61a8c82196bb0a9227323d8c8cd0b22168c3d8899f0a925aec722499fa4c61ec66bb88cd082a1bd43d88d91133d1ec646684151aee37441f083df08a219d43d849bf8a8e545a4cfcdd105520f841f188f1133e152499783ab0a6e24842a6855b299a26e44df884b0d6a1d8c81595d72029364632087b18aba1ec26bbc2a907c20f7c2978e471ae636746bc8d5f1afa11c401f86750ce6361c8c28d8a939b157429b441583c216442d196bb0d463642154c3e107be27347108415055235dc2098dd69c430f846bc8417082601ac6c34415882a27341f18d710aea15dc29b4d7187c2388403588a2882b27341f090171c4a10546eb902c939b27341f083df1ae6401c7fb8d71083637447fd48cd87be207c7fc88cd103e01ac7148417203538a640f83e1201101ae1f09009204a273420c84110b32164430b8611268619dc80f8ecf1fae407413382610b6a3ebc7e3803f00d63e3cb84481f919a10442cc85911c56207c30b4e21884e104c805481f919a38ac71283e107be38a432c86750cee207c2158413201e3b347ea90110b6a099c82d803f051a3884b84481f9c560f841ef8ff71fa640047ff841f0bbe187476582611f8601ac157881f251138ae1f083df1c563fdc20e8ffc9c57104c214900c9c5338344664e2587c20f7c8038413202d383620885990b221842699cd3307c20f7c7064e219c964b0a706ce0d1dde106c7784e0d884e105477d4d33885e34ca6ffc21b043a0d7a6fbc2d5235d375e6bd8d7d1ba240926a3c3e107be54e26a1c6992ddd27361ef8ff8937f16642d186be919b26fc46689d71a8e0f7c6a189cd1ae6401c6b88dd18aee15d48ad4c9987c2159464c4d438b22168c3518d429b9f1d5c3eb849e9a870f7c34c90029933042c23949d79a8e151464c87f513ad32661ef95a2919b26fc6a3854507be23346a189cd2dda275e2708d0e919b26fc64c87f51052350c6a384e10a8a512c4eb850d1a1e23324ebc6991a8e13842a283e107be343c6e789d708aa17fc35a86d49a8f350c1ef83e11a8e114c4e68dcfa896225405388cc9a87151c6a14d4787be1544b768d469a9302a43094d479a8e15142b684f909da27226a3c5450ada351c44383df07c2114c05385051189351e6a383950eaa44ccb174d47908a0f8c93395b9278d32663aa913327ce126c8a049bf937e16442d183df13661a8c34c93ab193240a26a2c68f027e3c6a4dfc4e11a8a350c2a38551137d35162a283df1a86151c4df96ed0ad9350e1ef951708ce189c0638d3ba3b24e82699c3e107be10d421190c099974c3466543ef89360fba68dc5b725ad0c8e21b85af00660fac3d58d1a86430c8c1904d2d829a05245854d25976e2c140a58a9c9a4301c49764d1b80b210dc0434cdd80b6337268cc05f0062483a68bc5b10c09337601881ab011122f602e8c8d0f5622f266ac39b285d32761c9862d0a7a1b9a45ec5b523f5228e45e902720321074805473f80e2047c0e081cd014e4bb419382210086228c418830726820d3426c94b90a4e123ca2f80290dfe02e479f8f8b1eb6029c41884a9025e1cfa451c07125da0c9c26d88a319372f1c256c4ad1f0612c480a44ad895e12b47c44c998932125c80148a389b6228c8058fb11ea240ac7c293c507a612d47fd8f95205131ee2db9708976303a46a048bd917a406c2109008917b10cc20d900c9147402c79b901907f2409c451841d25164bda451d02720163f643dac5b10e6117ee5e9860317910fb601f83ec841701540468d4927b902362fd820b1cf2391c72c808d2b32228c712830f1d0e1b3436187b491471b2c36987b59d1217b473e45fb8f6a082c2fd8e7c8f6b391c363c449278917ee2fd820b1c4a3484b9345fb8416391c72c808d2b320c3c36385fb23fe391c72c86c70be21ed2363c20b1c8e396436395891cf91b1e363820b011a391c7449599061e1b0474347b5841639f2363c08d1c8e56641878e471cb217cc2f685f9041639847018e5d1d0e376c73e8e830b5a326a11bc39522ca4e82105c20b1c8e17441ef86df0dba13749358e470ba2082c26e96991c8e174410591ef09ba08dc5d88e59011a350429785330be613543638e8d1c0e3a5431d866d0d6a2f42363c52f1c8e174410584dd23de14cc72c85f309aa08dc5d8808d1a821b1c45187b527b23a4c71946c79c8e174410584dd1cb217cc11b808d07be398436e821f117a382436348a38a5e391c2e8820b09ba47bc29984d5046e2ec40468d410dba126435188a2917b37fc6e692951c291ed66928d191a5a1ed469948a39cde3a847098ead0f6b18ec33684ad17a11b1e3368bcc846f082c7238e4d089a361a105ce470ba202343da88a31d2608dc363820b1c8e39642e98e611cca34942f585f1005e37fc73595431bad1b1e11b808d1c8e) (q (ReplayFast.packedGroup 6 0x5401180f3023a0e6c1da881f1a661384430c53d07265ada40fc2c507c24c3426893c711a91fb61f082c508ea03d49e38027003a4c340d0923d07be1194063841105522254a5d811f090211543e591e3103e1fb44ec89311212372429f96648fdb10441f086771f623e2c80b87ed0c01207e40f889e8fd71fac7ff87eb1df621523f5c4d1058a0f843f58efb278e4c34446952710c11fae32c87eb09a2409c06382c507c20f7c46d88f108a5236e1548895058a0f8427093c7261a11d407a8e1d0a7e23f4a9388da9c3b3744b61966f11b537463aa96ce9997332c23a4d498b3e16441ef8d490c7e11926a4c2c507c248f23f5c3df0fd611a2268c2c507c21344b4a44eb8eba3ec2268c4eb0c4e0aa4268802b00d63524231915b0ac214424cfc3b312b7574c79948f1823e11d2275c2c507c20f7c83544d1855222546a483df12b6154429e8393119a23c4b398f850c4e1b9c41e87db0a7a0f841f1856d09c213ac4cf84d12d59355e282856c9a930b141f096989a67393c33b83d0993302347d7828d1c0531ce1bd909493af1504244814d29a10b1616289d3855222524dfcc991f6124460848cf691cb0dac8b843cd872e0f3244dc399287e5792162c89b058a19641f083df12223fa4b39867321b243bc88490810bb216bc4724911919a154444d86410a7a46ec2b7835b12221fd24b7c28d103523969a3916f10160004942489b87be226c232967311c9244689996bb0dc923de07a944891cb14e41628641119a23dc27c86531c66239244dc89b103e0b1431d86270c8225bc77d8911108a44cc29e86e7072621aa488c551058a1904a6686f3075e194c488496f91c2236c29e839312af58d4a66489b858a189c31d881f113619cc7d2896f0a7a255c373496f858a189c31d881f113619cc7d2883322560b1432085510de60eac1d7865312dd255e1c4839312ad226e162864111c2154429e83930ca61b9c4728833075e51fa443c0c7024d22063aa96c290b70ea4b7547eb8b3e164431f445186ae4062162c6410b3e16641f08657055634cc3f582c508a20a0c6a4885b112a15742a389bf08e6189c16188810056456a42dc90912620ec429f91ba88a30b142cc859f0cae34cc3f5893108a2138432083e1110e11cc2ae96df112915ae48483910a7e15aa162c59f0b320f84162888708e6157444a87eb0cae34cc49883b108a21384320885b2371221e2cc859f0cae16441ef810d13a6409a162c5990b3e195c69987eb1262221c16282c3196d221e6a4890907c20f7c98e847308ce1574074889513ae226a440c08d07c20f7c6ed971d1c7e39747d785e7007e16f479347eb8b32167c32b84510c821faa2b5c56b03e11fae69984e10b3216441f083df1aae1fac43094cd0ab2211c425918f0fb6374444a855d0a8e142c287888d110e184444086b5091231cc30184b71c3a456a6e8c56d0a76221a3f5cd3307c20f7c086931d08e6119c2b0855d01ce225427087eb076214f48dc4d579a6613841f083df1aae043498e847308ce15842ae80e7112a1fac1d88dd1237214fc44f47eb91b624ac3f591b719f537461d89527237214fc47e4d5790c25334425876310c20f846ab856108e6356607a94069aaf21544308599004e00742d186bf111a068435a81791aae3e8c6ac8dd10ded235649888d52a4e276284ac08d054142260538128a1030f841ef90d921de105c884507f87220a3c0f8505b811a0dec1b482a0a0230f841ef90109a930f7c2a580f108cd34ce1f08565023611ca228c4510b3e16441ef875913a718fcb39485b8a76274a228c06b1a6616642c883e107be114c2288d49119a216a813c59f0b220f7cac1863f08d140661cd83caa023114c2cc859107c20f7c22880ab0c25403e1c491c0a01733a48989532a0030cf472a4fff919a227a48bc92b124e245c271848929a1226e44d847b11013fa61ef86712ce53f9e19f869b0d5e5b927ecd1bf07853f0e288806a9f7f144c81648c58a0a13e44624fb1919a236a7cad4430fe93e3ea9f883c9f0b07842a5915a9eb71a6c85f4f51811a4d8279fc2670c2d3cde0c884da9e0b150c34e91589dfb5a340f74903ab3e1f742504895912a23344818efb87be152c07384669de7452ca994eef8a96039c1004e79875639e21e6c3450799391e1cb8e469d93152ca6e4ead88323b4274acec91fce10647f44e7987065784af14e6f8d6a39ae8bc8d269cc30d4c05b4e5987363cca72ac38f22c2514a726c5632ca1392e05381d89c4b1a647124e4785c60d1418c4e4585c60d141d9832e9c670ebc8dc4e258d36262a18ec31d03960c5a710c3ab2cf1383635784da9baf20cca294d918fea35de89994529ae31d6431f4d33919a23c23d8c3b727c1106e1da91f880d71ec46bb841b1ae201ac6994d7787be35c41f08ff69a670f841ef8d33218a10cc8604d338842106c86847b18f620f841ef8d911c4a35dc1308e211bae41fc70690cd0cb235dc33a86771a664bac86e4e2b85163efa6ebc3df1c4a35dc20885990b22184471284131bae43ec1ef8d7707c219dc8664dd79c4a1ec46c883df1aee0984209908104ce375c7108e2b2dee1d9a715c28d0bc938a629281fc9c1b38a470690269c53389420b83df1ff538961f0900a9b230f846c8900a9c43425420990889b2310442cc85910c2e36426ebc3e107be) (ReplayFast.packedGroup 6 0xda414f846118e514ce339907286131d046c389211b3a02342998faf1c7e0c2474185d50cc6482412386dd2676474474343099c7e02347d786df0ce60c24643843112620a0c839956705563a1c6d587a9227214d43c149318862023440d8fae900f3a1c3c1c6c1100d0c266aa837112620c242c9951f230211bc1418247103514ce4908d9d0a5219b46b9842912a6258c33989c108ce0c264c5837b0a5e0dc41bb8533008624c41848783058e20c412e8327064a49dc26c4309802a010c1bb8533023e030418480ae926324c4839498b80e647da4b1cd8f12be1754214866d2411254e4908d7312a6257e0468d5e92a736743a08953085219b436f895f14d2258c9fc82c30251258e110852f08e211dc3b880f50216171c5cb8d930d8218024afc66d085219cc6c785d52411254e046826f1ac610a42d7866d011a0dec1b88bcb0ce60b245d682af1b7e325401f8d5a928710dc0188d5a9263010c36f852f06e2195c2fa847301d201b4495c0af2c56426a490c52908c9201e74483271bb51d0600a8d9d0dbe1b742948807044217c412f85a70e82258a48ec28f1961201e6ce86df06f60dc449588070bde11bc33a8c64900f17bc294880725621d042324807926202341bd83690a5e0dc42948269123a0b241508953100e32547488e831d3e248421a866b12b2250c5fc4807811a262c4af8db31bbe322c4038e8c931702347d78ddb1cfe0a34157865f1315257e046866512be31d46388c91055e0a344c5cbdd129a250a4afc08d086a257c6f28dbb12e30abc2f0805d273a5bd24afc52912be57544b1c5c308c9257e046895912e20a341578da092a709a47038dcd1c06383c63b85e1086a254c2698e150dba0d1cacb8e7492a702346d2803100ba381c69f81ad27d602224a1c60b2ba924c6650837706e255e2403c28d100d24ae6ce8927248a09a46bc86df0a5e11c49a185eb0b86195c63f82ab0ef6358a493d2450c3124860468dbf051a3a7a48ec6772b19245e1578bdc921f162c35f490986e20ddca7648fd8d4e516c6c948f1826e45741b081fc91cb078c2a4932f251a46f2470c33d2015236e2358ca508cd235613c8cc507720dfc68a802b00ea189c15482a0913f00541dc827905c6454c7cb81e72da6564c014964f2b6922561b98365062921ae02a8d4127024d7a268c28b18dd037e00a80d926f1035600a80df01a910b620a8a9f067e2a7220ac34106862eca1f1cd2d1a490f86b3f9550858b00542e5956a8553005421680ce80d70044936402382c2526200ac2a9112a0b1400a84e100d613e44d940158046134400a40238d5e227c20a83e107c6008a00ac89f002a0eac154889510d610541f083e3124e14ecb3c86af0047064401148cd86924e1244fc2c5055221ac44f8fc31241227e44f84d189a2180244fc6b505520b147e189b88dd30cecad842c5858a0f8423a80f50dd24fbc37482c5278e00541d582a9112a227c46688a989da59e2374c2c511524f1c20a86e9128522a646a8763109622a415488950a76154400a82c5278e52a44e448d59152233416283e12bd6501a466c2a9112a14ec4358926918b1544a54489f90d6227a454c01507560aa444a886b082a4044270850d2cf21344753889f8d6a24aa446c2170b7a00fca5848758d6a50d242ac1092a25005600a89a510d624741d882a9112a14ec00a82c507c213e4aa0967901ea1ad442a486ba882105242ad5071351207e34c8541108110564e988c5082a0054b7485670df6397c4d247ed8756154429e900e8fd714fc68791bf0b311aae8e787f48b470e0c19e83c28b3f3a9c35682b1237116661c3968a8b2314a4297857c856f03d415b40278766009a2b5c345236115362a885ba89d70ebcb7e431d876a45fa00ac31d2dc60052268c0f5058a0f8423a42b79f960ada1efc0e5053d0c7615488950a7a0aa444a831d07be20f43ed88550aa2355a1efc31d2832460c43a431d802a0b141f0831d01ca48f48c5431d8552225429e88c5137e0aa444a82c507c20ec4af5954085970d0436d423d87225012013c3452749008e2b084de803b043416540158b220f84013801d002a168c1ef802309a215342cc94bb014e114c2708d491a8e1a8c11e812901ea0c74275856b265656f218ec39711ca0c72275c2a9112a14f4013801502de0d340e7817309d516662a684d1058a167c2cc859107c2168c1ef86ab204e152c1cd81fd2022072422a861322e6332a355c2c507be0f84355958320d51aae268854d055222543f583df0a960e6cb3991470d5607f2374c3e107be183c05584548d5704fc16283e11c4a1aac4c593c7261a14f44c8891707622102355ce250c4e0b141c586ab0a7a1ba49e3883d13921f6cb6d46ab9c4a16442d186ab07c20f7c27c9043205219dc0e484548fd7153426882a9112a0b1429e88cd11c2152c1cd914712be07f44a99453027e1a8441c87d722b24f1c4b1454d8a9a21ac15488950a9a52ec470853f1152134416283e1278e4c3423a8963121e03d4277966e8ad70edc1628109059a4c441658365064a0f2a2a6c2c507c20f7c83580c70fd6134420882a9112a0b141f08027003a00541ef802308e211d42a6881f2976047c08687ed08a63b3c7fc900909c200cc2b592a91a8e4cac7e3481f858a0f8491e83df08ca189c23a930d09a21fac1548895003a)))) (q (q (ReplayFast.packedGroup 6 0xb743a0877108f202641b88377048e12547524247811a0ddc71b85ff048e0dc41369313065d09c629e85512cf215b41ad967c813311e43a085ff05ba0234136809905ba11e4297837106ee44d41388b5b10960ec42ac8763040e05cc197427185ba11e404c852f06e244d44848d2716b5026616e874108f21dc427085ff011a0bfc13885ab179214f42a8856d0fe644ac6b18c6d1abe01742d889092cf25b5c376835b0132196c26645ab85ba1d0423c85ff011a0bfc13880f50ee214bc1b889090c02365c5ad944d25ce46f2266c53d2d6d0bfe16e874108f21dc42ff808d0dba0da4294837700da09b49778315176a0bfc93f86a50b8e119223cc8a3122e228c47e82dd0e821dc42fe85ff06fa0dc41bb8071099a070c48e85d70b56084423c44cd914623f46ce82dd0e821dc42fe84cd0bae02346bc8d5f1b1e35f469a85b100d237822ebc3710a5e01c447e82dd0ee217f41be84730bae047c10845d79b3a1b7c47e93f90ce624c2266c5fd0dbe14bc29484cd27f219cc239892b08d5133626685fd2e32249c2eb86c90cc62484406895f235224ac1b48529279e32f48e48ca7008a07fc8e3492b80864e42364cea90d9238ba493c5d72e32363c3318921124e35e2490c08d1a2e2482493c80b23c64adc67145ab8b5635a2490cda90d92371a451c2dd0e82228c3b8491d80e2070c05287aa91fb0b743a087710bfa23f471b88fd122f1d042ff82dd011a09d46ce877106d20dc41e586fb177a245c55083431ad9245e1d5850b178a2f1cad48cb291fb367416e87710e82390c32c85fd011a0da41b8837700e2228c1e586fb122e4b6418a88fc922f159c155808d1ad235e46af8d7d09a24d14656811f19c5228e2fe8d79083a35f2403c4890f771504a6845fd86ee20c426483710bfa5b2419945d78bae175475447ab8f760cca3c3c03100b602223c1d17b1a4d1dc63a082dd1b061b4c6b64747877e1be23a0cd870e82367416e87470b8616fc4904747802a023436f86dd0e8e57542d385f10ee209ac30c47718c0e249a3a3c59b2d651d066ce82dd1b0e0dc41b483cb0a5e1d043a386f9102e19d423847419b3a0b741b8836907961d046ce82dd06e20da41e586f90cea14bc23882dd06e20ddc98f83328e8f0dc41b483cb0e8314bc294857b0df50bfe04687411b52370c17f8d128e8334c417e83011a391b062df86c08e7f01c413092ee8d8319dc31f46578e5e1eac64645cd80ba5bd229ac34b060d0c2612e953685bb0b746b44247848e38d216ec30905ba0124a4385348b5702346af8d8f1b0e4f3c6564535802a0c2416e80490e8214a42e687710b5614d412e970d01661cfc23545ab809214bc1b8962b19ae02ba29ac5cd0e820c244af853506f60dc42d582ab05920b1c32080f508de1e0c403828d1d2e399c6f285b10cda5c2a2d5c74106120b744af87710b9a012429a86df0b561d1cb5786c10c8217d42d886570cb21e1c1468cff2e0e37923c3c5b116d253344258763280e5c1c6b145ab8b9a1dc418482dd009214d4297847108e6190407a85ab123a1e0ea248b688ee3262c16e45cd85ba14bc8ee8d9d0e820c2416e85cd0ee209743c18049011a334c29784730a52047c23547838b9a228a3b8c0490166073445145cd80920da429785290b9a02cc0e6857b1e661bea2e6c95f0a6a0dec1b8825d0b9a39f474b8de3051a19ac360846f0cf23a6c16489168d8339f474b866b0b6e0a346f18cfd055a018c16c87870f0a46a439c92a10459173612e85cd1bb610cc6ef8ca124fe31a46f845cd92be097402485350dbe0dec1b88771058e5abc2fa86570cb21e0c2e682ad19ea10cc67c8ca124fe342c3608d068b9b005436f86dd129a169c2e6892b19ea341c2198cf919421b04685492ba5e24bea3c1c28d1b151dc61bd837108de0b243a3c9310b5714bc1b8811f12550b7618485350e82367404682dd0ee21e0c3a38faf20f236dc2d58c708e8f02344b18e37174e09bc4c8880d101646a48f18747000200c49838c829323264473f8e5d0cd2176468b49918cda1ed468b86b3064e39ca4b1ce7d1d2e323c73285b712a7107c68c47838a6a1b7c2e4863f0ce65a623b8c535011a1b7c3b885c908c218fc32c86730f063ebc6388daf1962494c6df478385163334631862519851dc604688070ee21e0c6dd8e971cce250e33686248f071dc4046828d0cd636dc2d5cdaf00be41a216ec3090e823674046878305ba1dc42d58db7051a3a5a3b8c08d18e20a3464845ab9b3a1d04184878305ba362c40384370cda02342d5828d0ee209bc6d08bcb2e0e19e42378ce68ee3023411087710b9a370c36083271b8d201e64c8e7e85bb0fe404682dd12863ebc6438031100e1d1a4a1c2dd0f0614d4636866d086e2fe451a920d0cf10b763c1808d1b6e39f474b8c8f0cd616dc018822d0ed61e243e782dd077e59d424149318a5211aa48ec08d126224746dd4931851a0a2c66848078ece44e44988ddb04421dc42e68806926301746fa47838a6a023436f86dd0b92118431f86590ce65a14137878312623ebc6638e831bb60abc268493186f60dc41648931011a31d46d08de92d2e32d2498c08d0bb624c44a18c711b7e32c421b82af005a4e7a4a1c5b10516250c6314931974e2e9421b82af19291e0e0468db7191e333474d8de30516480229ac08d06f6) (q (ReplayFast.packedGroup 6 0x253c6998e111bd60ab468248ed8b2616941cd86a51a66232449983571b1d23260098025038e059a165c21905b6189c2cd8593002600841e5839b059623b446486111b16184a46fc6f30cba15ba464c39712a20e6c46f88c911db088410f8c72919308841118225016e49f433a896522ce0b244198551129a44ac1d78da485970f2c10c82db0b26169410f8381072e0e6c05b82cb11ba24ec2a286a51a32459c6878d2c859718b42d295ed2b2e0b2c2cd85930026087c01089990c2234b405480f285971694af695970bfe08840098223043e0084307927d0cea0b2446488e711fe23b434d85010a7a34b4b6280f31072029438d82cb1139232610f8545119226544c085010aa2342c2b6919519512326009821f004223246aa80f31af234b2464c013004a059c6988d7d11920d040a48f6a9a63087c6d485510442089469888ab22820ebc419912b1b4b53b43784d8b8152113407984689a5b34b4148828f20a134b6794828d1e55086616d8d8b1b4a02dc1cd8397043234646964db3804a004c0b3821f11ba24ec4528da9829236a2696c5930b4a087c3528933215a0a3483d42198b26004c01285a5043e086491886a51a5a34cc7f2828d1f7934b610f90ad20f634b47be4da99e960a347a34da59b160f42696c28d1a59362e16d8223044a362c1bf8d8b0796087c0f08593002600942d28d5d1ace0a344999127043248c469986a51b1f34b47ab4d8b879259841cd83970702237449d88630a8a04ac8b38d0f818e20f438f81f092d3042416342db805645b41cd83970b26169410f82db12d2237449d89330d4a1a6c6d4496987360e5c2c98013004a16944b483c92462343c3528da492d3168411080130446169410f80212bda02dc6c595970d8203cc08f8fdd1fda3ed47e49037058e3ce417e82ad12d1343e1cd8397002600941e482692462363c43889510152260469d85a10b26087c0638d0f0c7e049c33e846f1b660a2c7eb8fdb083a3f526d9d2bb1f5d36a67f08e2b1f71363e2c985a50d4a087c92f42db87360e5c1df85930442004c01285a5043e363c135826f04320f2491886a51b4a34ec955887105b621426d2c21f24be239a16dc5a10b26088410f8ec502923d2c7a48f5300ba18fc338865905b63d526c7c39b072e0e0443188dd127615146c7875b107e1a6cb0a4d8f8a8a4aac0f842198442087c10c4d8b8b4202dc36085a5043e3c847f68fb51a1e565c4a882fd206d361e009801b0042078407980ce9b07088c11283992d1e5a241bf49998d3626626bec69b132935e634d88709ac7358c4584d739276054c46e4d6d8a8e498a6b1c1531139357e0a488f29aaf18b446f4d55814a59824c5c7552266262a6a5c3ab28a6452c2d14d49829605344734bad8aae05e45d64d4782e656026a1c28d1e3d34fe2cd82210b4a1afc19a4d358c5a266267fc69b19fd34ce34d89509a631a6c4584d2d92a2229c0a488de9a4b1e7ca594d1d9276164c2d2821f0d4a1a6c7dc4d198d3624ea689c62d11a1343e6858fb505163f72685c291051e3e9a683c361065d33fe34c898699fb062435f8338858b0ee413c82cd03c20e841bf82e905d60b1406d80eb00510286050823304d533e627c8d4298e709b4499464d85c6227c36e808d18e6193418b4cf59a96081a678c2e306920c62676c5410f2133ae2af893099cf0ac4a664ce3813a048266bc62708d533460bc84ef2cb53336085880499970ef4084820c998f4b1423a8cc382e61904915477d87061df241ac2d1106932f61d595de996b17048cd4cb189f226e2656c0f50251329e4af8832994b14648164ca18ac2100c2394c9989de15b263ac39b0a92502463a81fc992b153c4dc4c8f8d3a1282645c4ef19f5320e1d5834318ff51dc63bd11f0b3131d69c38b5b1ad531c61c49483078931be2a8853b0e32514a636c4032d5931a61d585a2858b09e41624c6584f2469c162c2c722d60b1414f4c638fe62fe689596dc8ea30e1c77e41bb83761d441e14bdd821a56fa5e5d12f22352f261d58bbd870657fa5dac55f241600548de4bad875206e60dc8206974f0d0c1c4900a974b0e1c1a18b97a2c65012481c54302a6240a1eac17907a9028e2158656812f028c04b802896d300cc215805d2a952d6e060804b0029276621793c293a744d41b081fe939309e4678917e87db00ec8cb91a919d60fb23c3c1a50f0d270697d921b280126fe31085f506ed020e02c802d010526e629d856c9367211442587550ec608244d4d3e719da32a24afc55912bd26963a988331315258e2a296bf12c608da4c8c3f301da119a4c5cca92742258e06386271b61257e1d8912f2256501c37980f50c8245d2498c5470af924ae0c1818d01bd249e20f808a802b005489b4921802a39a248ec0152d25245e00a8e5a92130054b2c48fd802a3a620ccc0150331228e00a941290cb00548a24771802a4fd23a0c0151c111c7600a93148d9300547cc4117802a045a087c015021d196e00a871c8c9b00544324639802a18e2318c0150c9917f600a951a8baf005431845c7802a4a922d5c0152925169e00a8e00861700541854585802a1612297c0152099125600a923288f3005490f4377802a169a014c01500510bfe2158daa8497176c02e824b00ba16c401887750ef246a4395822f0682022216ec05126c5091eab7936a8133) (ReplayFast.packedGroup 6 0x31c491881b083623a240dc923018e227420dc5452b5a32a2012c02505b6106c313863b103621b416a88969037087c11183df12ce22741c0839d1246206c1d382d50a8a57bc4aa88d09037087c11183df10e222744b993a1126e20f438f88ab069e34d220dc62705b6106c0638d3b11d2039443b441b85b6088c10f829f05b60e84474839d12f657c44d0402585b6009420d885110ed106e15582db0442088c10f831d131e0e6420d905b01320a7c208881a90a3087c11183df12d223a448c8221043e4124422875f18e5206e230846f0442087c428877b1b42206c6e948519b5e206c71d402585b6088c10f88d711ce009419d89c911610096479802506c20e94b478627046d009647981e911820efc1108223043e0b243298545004a189c9d0883d0e3e32a4063829f073a248c6de8850804b088c0f483bf10e2004c012821f0546448c0638167124632a43ad883f22821a3c37e925e91e7088c10f88e7921a2272460c223043e0f7c44e88c1070e087c1d588e6918323cc19d821f04460f7cb3080a90132230419d8225073a2352479c3431149235e16d8221043e23cc4b488d70756258419d8d55121633046988e3118e525861c3821f11cf0f0c824879e91af087c11183df12d2088446e88d71aaa0d5419d88e7070623224aac94b069e2552479c8f312c20d3c43149618b36164c110821f2c4e218a4aac59b0b26088410f9627129523ce110821f0c7623ca4a6c3551d6124361d080f1053d23e628d88f79f521e7a1efc3a107bd219e1dc886685b70b6c49948c991f254ca433c22104460b24163864111ed0b6e16d85930442088c4338ff52bda3f04464841126863fbc157894d07720b22433c22310ce24344a8c3b9294524361a3895101e625544c082db129a0e9c1e1879d225e44ac73c89612a2a2434453cce7280d0b6e19d82db114e355443342db868603cc4aa42b785b640fc16d822106c21be41db83b501e6259cb088f3b056e21b216dcd490df20b6a6a4c5a10b3648da4b3c223043e03a414f42db92ce40d410f8fbd06c2166c2c9822305b60a0c14f968f08c2401c9ef881a85b73f9407983b905b5259e10f8fbd06c216842c98fe51a9218fc81d828d0cd2259a6a4c21f1f7a088c141829f2d1e118480390250852206a6a2c037227608b26a1c5bd16d134fe4a582d7126534d62cd85932bda598405486109a67360c079498f876a360a4c3c3871d15241628491cc91630d0c19f88b091c7238c32189048cdf19bca664923918225ea2c4c69f0d2a1622438c871124623040b4c593002600942d2821f02d23a3a460c87111822272491c89d07560cec4b149138a861d42438c98f10e222741a4833b19fe0e1c4898cd9074a0ea4a88892292270e1c66c95f1074a0ea4a88891290e334d444e83ab1a7e34cc6a18f1b130e57c46b98d5510e1261e19f89869a8734d467f4d338a8a0e1c10f83c319b208dcb5f879f051e41246994d3f8756151467f946e9a6b263c1108eb106c25a0a698d0490ebd330649d893313930e744e44c7f93161e7a460ccff11823c6a476c8ed2cd52726112821f062f0c5c4e2cd45062926562af91bc850f076c3ce879f0f2e1d5414396c2931f22741d585a50b361afc1108225132a0cec19f8335066205cc1b083bb1d62244c4c79477225a56024cac3ab132a59044e24995875631fa47fc547246922761d582cb113a0d0c4ca48f98f3a44bc8958c7291e7194c4e442cb85960d3c46e42cb9982235c47988f903220b2c4738d1311fe1a6c1c48221066a1abc693884522661b9429c945e859708841a482cb27a1344e29e8389067e3bcc8c14cc191e6545447c48f38442089447988d7198251340c483bb069223fc19c88e70a7a13b47f348f391e60cec1d489949a1f464cb6d48f3895234fc0b9855707520e2447988e7067e33d2479c5930b4a087c47986a30a821224659869909ce0c6c41c813f2969342e6858d431e3934161458de699b3518c1e14b97870e2e5a639d4072ad253324d6c5530a7e0f0cb5f879d018e44bc10480f5024926662a985052d792656b2088f292d3088411183bd12d126061c1838512a125de2a886f2915722aca8e88e292cb13ec4dc494f8a7a51ba460c94f1ac623024accf5d1e320a447b3494f9a92357c4c348ed8442088ca3d48c9acc23a144ac42db85b625344b582d712ed0b6e16d895505aa259a16dc2d105a626b2079c3b301e50b2e1b08eb0843314f4b6240f38b261694079836928321a9410c82cb07a21bdc32c8cff013210442d08221043e370c6f68e1305160a3466c8ea10d82118474e8e510bb64822165c0f306d20f4410c94190b2603cc2d086f50c7e0b2c2c985a50d4a33fc75042cb8b261694352821f0c5a26646e1828d1c250866a0c85930b4a03cc35285a11a66384c75782190dea18fc4b38ea10cd63a1a10cd4190b26169407986a51a6624cc75780990dee183c1a595ec81e7164c2d282db04320b2c476894f072e0e6c1e480f30d4a232467f896504d236ca4b2c6270cfe344c7be8d350292355c48240f384320b2c4a7839b072e0f2447682db06ae33fc2c985a50d4a189c2cd8013043e008469680f3014e185c33f862d1295253e47682db044608941bf821f1aba0a346b348eda8320b2c10c85930442004c111801b0b4a0894476837f019e361c352811f058e))) (q (ReplayFast.packedGroup 6 0x3341148149010506ce81185731e7a01947f185c31eb21e242f581b30ce21cd47e680371e7e3eea39ac5c30e6919c67ac85731e7a01940d987890bd63b5c094802f083e4aa47e68671127a3fcc3ba90ff0d8e27a43928583039e46a4454493d84be4e8a454cd95115119c62b981291dae3d64338902a83670fe46ca8411089a112476b902b005e4aa40d98fcd010a1c9439191a923c60ffc1fe8583095a22a603d832512aa3fcc9c58fba8f1315cc7d5473584c24e62363c41f240915ce7ac857300ea01b403c80771f123b5c80a8fcd0bc23eec0178dad0d8d15ce2b98fbb0e6a1b1e363902a8e6b15cc7dd87770e6a40523bbc43f27891cd62b98fbb0e6a3b5c6ca89551f9a3d640d9802f00ba108c94c4735889a4f122b9d0231eb217847e68fe30076170c2b9902b08924b2476b955304be3fcc3ba82fb25a6013c792828b04521dac3b787350e56477a2b9cf590bc23f343bb85730ce23b5c1308049016119c62708081086a06cc51289e904be07622b9c4e11eb21ddc7f1803b0822113421f8ed7202a06cc02f89272582346c392903d207246a483082c30ce2097c2b98ff313c627c41698db48eef3f8c9648ed70256013c23084f3207240542db828d12a51dd60db81b120564a747ac45e1806e3f8a121d02b24fe018e3679040806f00dc80a87751dae018c802936f2066408c33685e11e7a11bc81e82af0486047c2688f248487018c80287751dae00dc80a85e11e7a11bc81e902326de40cc024844100e6089c1218cd3115210cc81545e18eea3b5c01b901500c640149b79033204619b415692fb09a21ddc792878908c20b64146903880c7408c0318f3d006e40543b380631e7a1dd476b8037202a17843328c9b17b23c94021811f241240cc223893c993719940318f3d006e40543ba8ed71b2a365c2088429084e40cc81585ef25ba5b2425f8f8908da019c7cd828d051640e42318f2498f311bc80a476788de40f2031c7751dae2da4792804300c60ab401b901500e6408c6ea90330bde111c63c8c9b0bca1d9c3b587390f1203ec16c80b90cb219ac81c80250b7e4ec44df96050051326e01b90150eea3b5c22385ef051a556481c4c79806e40543ba8ed7088e01cc2f780f52d492da62de8971851602ec6a247758eea40142de8b6920451dd602e8037202a25c4819877525124bec81e8c6588de3cf23bac0310eea46a45e4d3d518f63c94230903892e300c402e8bc912e23cf415693cb0e4a1c8c8d4913918f6092481c858308c24e3c7924971806e4054237897120792f265e4902b086a408a5e4c037202a10fc2e185ef0062367cb648f591f1237040d2872524de46a481e92ad18f619c481c42fd8856408a01bc03705fa3b5c20f902285fb00dc17e8a9fa00a104c81142fd806e104496882fc806f2a7c01b8ed6953f00c495442fda06616c417e8a9f1dae00c46ad9022953f0bf401bc03720450bf6819841d204500de01b8c79206508ae7c68730806f4cd479e806d006e3c94416811f0ece1ea46d59005089a118498c903904d216dc63d828d1fe600ec1158f5905fa4ef48204037a0e240f45ec9005089a4da401b85eb18f64eec81c90410ce24ec254ec66d1a1924f649e9297202926ce26d8c9a927b090c0399339015e09a47f98335102e06f4815936d1eb122a6039822704864dbc2209033016202bc2d8880904da07040338f8890db198c2ea84371022016c40ac3251f111a4e3678ff2800b187433085d5085216bc1eb88152dfe47546d583e70f6e001401e8fbb0d263d649ec9040902b18743d487ad23c620543e783fb0c9211f41d7853d11511aa63698ff28caf195c3548f2516b63d6240dc449089e401476b85b50066017caa5464d86821a6ca0e886c88f3011c9ca42eba8a62bea163c1e50b565b4a162c3b92a3e09e4163825108f20b148d3864d05d6190466280e92da60dfc1cc881b284e33dca8989b3127a2a7c54e8939154d26ce5838b0f075614f4b6591b8927b151449e8bb317762ee41d584ef237124f62a28bc91b7a2f0c5e09195191524e61d585512c05206e1dc951f04f20b1c12882eb08f203a4b69837f07020b148d3864d198a319440d8aef2b8e2d5a40dc3b92a3e09e4163825105d611e407496d306fe0e0416291a70c9a190466283a9103624e449e8b050ab21bcc91592230a8a212c3a9879d106607bc3b18599196604bca0381a700c226ca40dc33f103654ca660d59908d131961dc951f04f20b1c12882eb08f203a4b69837f07320b148d3864d198a2d645d995b3160d11e682d86df0772469c13c82c70dba18f423c42eb87720d8c17482eb0b563192326c39d0c9932361c391c093230cfc20d41a9870e1e743cf912f0eaa446c0d481ee9303152c4c848e18706238216ec08d05b925ce0a98f0487df00f41f7496780ba32324b0c08d27b9255604693be923b02346ee490d811a4d8a479c05d2511239e02293c8879f0e641e7456b876615aa39fc44f0e7d235e12e8d2091a3107497b42058ab20812460c08d26e922c60468dba9157090c97f4897873e2472436c38b2c2d08e62df823890af0d54959468d85d61a32428c5612aed206ead8879c88373f642b642db81d24c02012c2db004a0e64111821f053e03c4111821f07320a7c063968f0c4e34ec4b38856804b0b6c111821f004a5a3c15191230742) (q (ReplayFast.packedGroup 6 0x10acaa5422da0ea1c92029d02301ea00b4802842b01020912017c02d200a00bc76b8053045a408c215824582522892116c053005e3b5cb6c902300ff00b4802842b18f9014e0178ff31b2a014c80a844300fe40ac16e8fbb005a401476b902313b2082e392919705fd0196655904480a700bc2088ed700be00b4802803325b6021a017c22100e20114a9482ab005e43c409a88e70822111c01480ff202a02e479e806500a500be038952905560ee46ca88c11f760114110802d200a3e249c2833305d200a405c802f0822111c80a806900a63cf40608fe3019b2f647924053a59e0ff2017c045044201c4174802906e654a41dc8d951b2e4bd42e39490805b00b476b8053206600bc9648fcc805f3f8c0178053206600b476b844d019a43c47c480371f764ed44558ff2819b014c819802d1dae020e133806280a703347dd802d1dae020c811844b2056104402990150bb200bc105880b23c63edc4688f891e7a17847e6822116b63f8c54e8f24841703347dd902300a640543da8fe2819b020c0168ed7005e03348208c8106264f643ac80ab02d50336041802d1dae112c1214053805a3b5c9b78441010640ca016c02d206603347dd80530eee4052029c02f005a40cc0668fbb276a3fcc6ca805304163e2448e8fcd253a40ac0db84231972022a105c02f005a40cc94e902b019a3eec9da8ff3036e02040b981d70416405426d84ad10063f3412d8aa4841700bc0169033253a03347dd93b520563fcc21f93bd035b1b4482040cd805e00b481985c300a603349dc9014819b00bc0169033253a40ac211805f07f200c40668f89095a06b43d940cd8bc23f34110802f005a40cc94e902b0846017c0188053026a0c9403d8ff3005237bc05c87250e461c9c39991a90e721f3c81180cd1e7a1b1c07d84810b063f8c169822c819b08845ad8fe3276e3c92016c02d1f9a082c80a8083082200bc1f89023019a3eec12b824500ee01ec7f98f3d1f1223449019530819b082c80a89431fc500b6041802d0e4e1f3c20890231a9a3f8a016c02d00c717847dd402d805a020c208802f0ba20c344b38f251c0a068c045402d9fc6020c2088ff30bfe0204017824b1e4a018c01680830822082c80a805f27e63eec12b807700f63cf47c481ab0199092e0418411005e092c1058420849717fc0408ff300c73f34139824b1f764f640314421a02a3fcc279825700f61082279d0150bb23eec01886c72045095e7f1820b202a17641108083082200bc2e882451fe6095c9d38f2484af405412b84219f1206ac2ec808308221184811903924b2249a12bc02f00a604d40148257205606fc21042578102020c2ff84e108ad091612b8e928417020c21e902b005e1b4c3668ff328a24102041c02f277a410436780831fe600bc9de90410b5a014c10582450bc23f3412e8fe31dae00c4a43903918f619a4146876b2352204c406862f0b0e1812210ccaf238d091610581b304ba091476b420b84163b5c122802f277a47f482042438d9a40aa105c02f11ae06ce2f08fcc81074f147dd402f9fc6082c7dd85d1005e47bc0419033005e40ac1058fbb03660f4c02a41b3836640ca02ac6cd208100be1058fbb00aa3cf40418f591dae00bc1218421202a58a476b8fcd00ba40cc043872322724ecc3b344219dae090c7e6808320663d6401784252551090e04190330842090c81e4421884240e4041903304163eec02a8f3d1eb2418412b8ff318f210942ec925921fd10861058fbb00aa3cf40419033084240f483082571fe613463678439a08a20048204421810640cc121cf59005e082c7dd8d95204610dc960901512c2095c7f986d32e3640aa105c0551e7a020c8198f590076090c21c9039041620348d493d508c23c92105d03308423b5c819824508de082a21cced7006e3f34819803b044e19a463d876f23521cac40682451a2e1e1c2ea8f892ae240f2122c4372045090e81985b117921dac8d48813101a090c81c8669051a0914210d01506231ed48114245a07211bc961903c848716c42e490230e62137480a420ba07a17543318d1680ab01547dd80371f9a020c8198f590076082c15582b1207a091481c866918f646a4406824306223b5a121c0832066484c7f98243202a4c9c03142438bb2345c21082428623020c81980551f763d6401d8c7b0ede1cac33480371f9a4f2c6e0862508723e2480a8d8d2055091602a8fbb010640cc2d8846112e23c92105c20b2072118479284d1045319b4811420b8cd231ec146831080ab020c8198f590452000401a802f1e4a3b5c12285d100aa03d46ca825900e2082cac38f51202a40e42fb903d1aa615cc40e84111c1508a62e8805501ea020c8198d9504523b5c279825900e2082c7a890150bee019481e857308224c1c64b87b91e4a2064ac38d53207115ce12c97051762049a279c2291dae020c81982459f9a4bec3bc87bd048a405446890228453174402a808320663d6406681b1034a3fcc7c483251f9a4bec3bc872b2ac21e9a066cd9513823f349e280cd202a258421e825703671aa481540cda78a1044a00872323c6016498340839eb215cc79e8fe3036640540418fcd006e1ddc7dd4083a6de3b5c017805909e61ddc0278fbb1e4a0a2c05d808301f60aac183825f1fe61dd46da87692801020e05d802f0e761cf439991a90e4e) (ReplayFast.packedGroup 6 0x46a46d3904101123fcc0e683d315420fb47dd408980e2001c8198d9523923eec02385cf2c8e3d42042c0631f9a01fc80a8fe3000e40cc016900504b23eec125880d0621020e003903300c63f34815808304ba1aa2041cfe3205601ec003903300fe26cc9bb86a880ff018c7e6883100fe132c0388085060e020c7dd80472e0a11e4184810d058a233411d408380fe018c7e68071010a4bbc7ac83071062132c7f180831e4a010c1848ff3270a4eb2042c07f1fc6018c7e68831000e40cc6ca8d9704b209747dd8ff301063c94811866d098a02143e68480810b00b4802803f000e40cc2d791a9239208bc7ac82ef039207dc0b54083805a2f64802407fa05601fc0318fcd04ba3fcc00386d3206501fe7f1902b00f6018c7e6883109524d040388221005a401400390330b5e36546cb8307077202cc0588191119a04347c484d91e7a0184247882500523d642e396d480f7001c819802d200a010c02280471e4a3d647dd84971a0901a617494d680cb01148788029026e1362031cfe300a3014480a902300a7001c819802d200a16bc11540519fc6014c0288f3c80a700b480280072066375481140519fc6001c81985db005a40142d7846f207a2024331800122dd001e0038fcd00c6014c03280511dae00b480285c5008e4dfc80a80692056113c03d8f5900fe07341e980b30c2e410403685eb1b4e3cf47d6903c80ff014476b806920564e24003833480f7014476b806920564e2400393b5066901a603d8f59276a01a203dc0511dae01949bf901500a6001c7e6802d200a48a43db919707d101a67f9806527b206b2029c05300cb014476b800701063f32029c41100a63eec2e2806526fa4052032c02d153d01460038fcd005a40140288ff300ca1064217901520563f8c01b8fbb0b8a556a032c0511fe600b480280071f9a019403f8f59010a3eec132806900ba091c2da807a810b01742de824680ff01447f980071f9a4ed4031407ba6b640e2034d03d00ca01447f980071f9a01740298fbb276a3d649818723227201ea032c0071f9a018c0328f8900a23fcc0038fcd00ba00b48028033276a09947ac81a51fc602243928723232e44e46d388f3208240f493d935b1e4a22f481c406580a23fcc81580071f9a205c80a806500a63eec2e282651fc623cc81e85eb26b6185c40d903880cb40ac40b9015000e4b347e64051800e3f3402e802d200a00cc03480510ef21cac3de8df3011240ac0d58f89102e0192034c02d05fa4012028c0071f9a00b4802803300fe3cf40288f891bf23f8a028c0071f9a01740169005006601fc0349015010e1c8c39c8f3d00a63eec40b807d205601447ac82470b061fc47f14051843e001c7e68051026a00a405c8fe3055a03ea03fc069202a001c7e6846f207a01ee4798fe280d3001c94f8fcc80cb48a480a40538366001e0169005000e098476b82fd005a401400382611dae00cc12f8ff31fc6096c7dd80530e4a46a463d85e5275e40e414180652081014e0298f59005a401400382611dae00cc12f8ff31fc6096c7dd82212796337479e8f8916b60332029c02d200a001c1308ed704be3fcc12d8fbb204610ac649402f883243fa003c053000e3b5c0169005005e3d6401e8d95204610ac0348ff319263eec03d807720c25b64486903d00fe0134960812b202a277c22181d880f7408c00380691fe63b5c0178f59005a40142158c931f7617140298d951e7a04a402c8a2513be07640e78443123a40546e2804d0cb237f47924069800e3b5c1928f8900b600b4802842b00a600bc7ac803d010a1c948cb8da7208201a4792927b05fe3eea034c02d200a1cbc9848fba80a7001c76b802f1eb206c40d288151fe5001e6ca88c11f76014c0038fe31e7a3c940168b692009001e0298f251b2a23047dd80712a5217c40178f5920c23f8c81e9023051600b4802803d0cca001c80a92dd088e4b940d181911f1204bc939904109361db2029c02d200a36544608fbb0b7a01c4a9483b9005e3d64021805320c20aec08f865b26724bd405690150822113c0c1902b1f1201a405140539e7a010c0389529077200bc811807b00a64054223904b0615014e7c48061005a40146ca88c11f7616f4038802f1eb20fe420980a32056113c18480530165028e256882480a736544608fbb005e3d642f881d300a6113c939904080f7010c01690051b2a23047dd8071005e3d641928ff32806405420980a3038601ea051c043005a4014059844f00f74db48154053805a40142098714805f08846ca8d97005e12a40298ed70e7e01c402292dd205654a41dc84ad026a06f4473832b0052161413f837f018a07d48e34053a04600b480280330856014c7c4805b00f63eec9da93d91fe641040d585b9045a021203dd02300a63e2402d802d200a10ac019820b010d014e81185f1044200b48028d95026a0c9403d8eab1fe60b741558fbb00a6405440b902b036e028c79e8b5b1fc60b3c79240a3805a4014215803300b2028c0448f250e46012c39c92e90051014e6ca807b05ba3eec1928ff3026a00b48029023085600cc040822107f2017c05186571e4a3cf40258053010e114c39281bf0a6100be0169005005e4ed47dd83251f12091476b88d70822111c80a806907fa1edc125d1971b550916811802d200a00bc9da8fbb0b7a00fc1928f8900b6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xb062ab83dd07b21ad416284b68577142415d87d5058213842ab82ad058b463c42396dc858313841eb83dd138e0afe34c854109390aee28484e10fc20aec28d82ad0a82271a15dc5090ab21f8427081dd055a271c15cc3d707ba0f6c34c82b7a8621f12156c3dd07b205e425c429989461474253429585d62bd2146d12f2256229a145c3f924290a1e1ca91a284db13eca2987bb107a147c3ed896484c301e4417425d81aa41dc062425b8092113494141998abe06648de425985de1a6c3538ff084af0eac1c496e90a7a0f0c36586d128725a8200ac5650a9603cc125837106d246f400a81fc849707844788536848f18ec8c34245874207fa121c7a30fb61e7489583ab0aa214f446f802c845f03a48a8406580ca08bc540815315b908be0a4814d168501965978ac9029630ba009c01300c908b600982c68457004c5ad40978026025a114c0131255089600989be8447004c5da4221802631d210fc013113d035600980d481bf004c06f401580260052105c013124107de00995d483eb004c34541bd802624220dbc01311f9066600981988367004c45141ad802621920d5c0130ee105a60098740822f004c38e410f80261b22079c013022d0336009810e8173004c31c40b1802618c2056c0130bf9028e00985d68113004c2d5408580261612041c0130a5d01fe00983768053004c014407b8a8e039ca448db080e3197433390a280c7159c94d4047875e0ae201dc60f2a5d0096a8a85148037039c09540138076006c0128047068e004a012c03b0036164c2d286a519fe018c2d0821f1fc2410c7dc802505160a3414183931e4640dc37186c1107e01fc07395ed0e42597c43b40638eb203ca00dc03b0442087c00d80f300e20e6414180c72d1e189c0128d691fca34cc4c783c704da19dc15b8d3b11c5006e00d8063010621c445a88e928962682031c06310e223a401d839500f6031c654875b107e50f44d0407b810a0d5403d40858b26169410f897b0d4a1a6c7f08fb91e460a2c01240638076018c1a7807b9aaa21da031c06300f600ec2cd85930442087c1a7826b1aaa589c05582cb070e224442e887d0a8a344c2a985011246470475889c906c223b2041c21f0df63f947de802505160a3469d407b80f603cc03fc3ab00fd01ee01d83ab00f601fe1d883af123258044b5407b874a57a201dc863010a24fc01d8223043e25a403f8937074e020c46e83df126601ec13b874f1aca1e7c899964301ce0e7c68582951275020e042893f007625a449b83a703d2021449f803b043e15144388089128e24cc03d874f1f4e00b43cf8291110101fe111821f070a0e1c49983df11b900ee4858223043e01fc4a3853d0076020c49f403b843e0ea40448933007623740518c711a16039c431403b87520224499803b01470b44433893680770e241d48553043e3e9ca3783c523823a2c14396fb035200ec098876c81130e2410f8283004a31c41e286270f3e5a3c82483a111b901fe2d0859300fe252c042893f10e21d644998d3f0c7e38f2042c223043e020e079807107321d6415080c711ba189c69d407f80fe24fc07986f50732573a03fc90b00fe22941d483432c82250203fc38910e2164c2d294e11a3a24ec3528d19067e3f84a998025051a0afa03dc933127e0b444318969126d01c6111821f25aa03ca031c59b0442169411283bb2a2233f202dc39f2c850166073854b0aca042c4e9402181ce4d5a00dc89d11d1004e2c980130036169401086a3122e05a202accb3197a20ca029c54100a350e4b6e4047873e253201cc6c30fd900b629e8c70800f44bc8959581290a349a002c06101761c2a000c007206600b480280010852408a000cfe300023b5c016900500660014407872b27963cf4406919700a23f341108063000e40cc2d7902308aa3e44237808701163c9481e805b10da3e247f98b5b010500de71491bc800b001c8198229006e40e4002902b000e40cc016900525f240f40008ed7006616bc30285d9202a408c01c80870e4a1c9c8cb87cf1f223c9424285672d9a13447f981cb1eb2369c820807f04963eea01cc05918c900de0039033005a401497c903d00023b5c2d786690c0a176480a902306463192002c007005a000403184e108b10006811800120723f8c0028fcd006e3eec023821f000e40cc2ed802d200a19b46ec80531baa3c9480a8f3d023e0304437829d00e6495c23188968003001c81980051f9a176c7f1802d200a16bc33486052e0e20344058f3d232e20b480a902323aa00044048766800b3f8c0318007206600b48028d9500e200142e985d9202a1114815807b007240e44b78fbb04b23d442e780548073001c8198063000a176480a84452056175481e800720661b3421c40059fc6001c8198229000a00b48028007206616bc8b74005800e40cc0169005007200f401f8f251eb23eec12c93d92b0e410481c869307a641040318007206636546cb8299058240f40029015088a090a002d023000e40cc01680052009020e0d88f5880ff0c3c437406380c63b5c0169005000e40cc019807f232e3a8a03fcfe3101a1c94016900500c63b5c0198007206616bc97c93cb207a3cf423780832029018e0169005000e40cc2d7807f202a3f8c031880d01071cc48114063805a401404180631f9a01c404292ef1eb2001c81985af232e) (ReplayFast.packedGroup 6 0xcfc4cb42b78306063406a425d86260ab42a5835d01ce451c76481fb02b2040c12e892d0aaa272c4cb81dd056d097609f83fd085d040e0ff8361020608340c3825d0359040e08180fd005110be1ee89250f7624521aec313110a4b841ae887287fb07742a783db07ba14f47c943f5877a0334106435d8a8212b215bc3d707ba0f6c2a086a1056d0aee29d82bb093d0c4e18982ad11960d7429d88c287d3040ca87432b83ba3e4a189c32b02f20c4c1f4844d02e6246c1dd933687db14f4687918287d305e40b9962312490cae19583d907ba153c25c918f0fee5af2195c313055a272a189c2ad0626240415688932c860e7c4eb899686270c4c254832a862714ec18943c780e64cfa195c2ad07ae0f646bf8d750a2e35ba16ec9b905970fd43fa42bb8faa47a2156c3c70a820ab41e382cb05760fb44db84fd06560b741f443ed878e139c1aec31306ba10ba163c8d903ba0c4a156c2c7055a22dc1f6944d12350fb616383b107d90ab616382cb134e0ab447581db078e150c0a583d70576267427283dd093e1f4c1ee83db0aaa1f0a156c3c705960b1c4d382bb133a13941eb83dd07fa0ab43f087d508b10ab616582c7134e15541e382bb133a13941ee83d9055a12e448d81730abe1dca1fec549078e0b1c09f814d0ca225f21e3c2cb138e0f1c15d89b1124a0ec425e43c7878e0ff416389a287db0b2c4d382bb097a26721f4c8fb044224a21e3c2c713460aec1f483c70aaa076c1ee83db0a8a0c4c3c884f1108a0fb21e3c3e903b64e1c0b98545078d0fb6b6e891e878f0f741ed85550fc60f1a1f4c2cb138d0c4e1ee83d907b6155435a92fc859f0f741ed849685970b3c920850b09c20f5c1ee8313110a214c2a182ca86270b3c0ed83dd07b6151418983e9099e24921f4d63707d10c4e16783ed24810b3e1f4855b0876118c3e987d7225620e4167847911ea24c437a89070a821a64370865d299a0c4a23cc3e929760b3e1f4924109c221644428221059e217a21dc4630fb21f0423c83e90a924904270855b05760f5c1ec94bb10fe10ec3018cdf113111e623187d90f820fa492084e10ab60aec1eb83d911de10ec49886030dea241a231d24109c2118c15f88f488c70fa423194bb1109118e1f48549269e04fc92084e107ae0f7422cc541093d115e4af89a487eb1f5415fc3d707ba0afa1f4d241058e268c2709515059e246a195c4fd07d10c4eb1b88d8858f0b1c1958313075612f447d924107ea080c24288c708470d0c4b143f586260cac1d584bd12520b1c189832b075612f426888fa86270fd41d582c724821384285845912be13cc1c4831287eb0aec04c855b0a8e108c16383d707b2078c92084e10a1614dca7d84c508f2123424780f30b023fdc1fa8168884719641df86f91ad90a663cd8298858f0cac163846308ae0d0c19f84231165118e19582c708c648ea22bc32b058e230c1958507058e0e242a483d70756115c4e3855b0af62214b218ec9073e1a9c4c4869b027e06ec8019021253a10dc81842c789fa0b1a211d2e111850cae15d842311de0caca4e84e109450cae15d855f0ab6247c4db832b1cf21292211c2bb2482138421188bb0a1611344db44f3858e230a03dc1fb00f513462ac854509a113661bf84b11a4d133e2ac87c31349046e2a381e30aba344408d917508e61954b5584cf013214da268c3db07ba07743cc883d0756212c37887a3058112f6278842e895b0f5c1ee94530d4247ca252c8bb29c2260a22cc8d908b22282251c2c7136111e623c8906892f15643e1448589c2142ca26844d125111e6469843f13a1118e270850b089a271a057c04900e602ba211c4e1057610fc4d8442182b206ca15dc46305750f4e270844c85770f4c1df84210cb211e415d842288f31424a45445789ea1132210c2bb08c624bc21083d30576249416384e109ce13fc2bf89291142100c05393c70cea115a231c8490841116621f8924889b0eac21744478d3a240a21fc3d707ba150c0a58dcf281d10be1ee83d9085d10e635a954f28ed10be35a94770aaa553a211c929124a139c1634421910a0aec42f842107a60b1c27f84e710a6222c91a818b0a4e31b2210c3d309c20b1c44243d387a6108c2178421110a0fa427384ff111634e4429442f884658dc1e9442388420aec2a283d310be0f5c1ee89250d3250ec1f4883909c213fc3eb88a1094a029c09f815303b20d4c48a442185760f4c210885f29762362210c3d307fb08841db8cdb10b10fb627083e885971a641658d1e87d315141eb83dd28761a648f943d387a6269c2aa82bb12360f741ed83e911d6076c2a287c3106650ec4d143e98d6a15541ee83d9265e13848d084b712da463c423939a87a7100c48282bb1236142499788eb0a4e39344d1944b116d0f1e1ee83d90d6a12f21bfc1dd07ba0f6c2918765040d0dde162837181ea08243b1884b05ce4f1a195c55719d213d43b0918f05590c8e1a1964086270d0c82343118d3251ba187d12f0ec61e7442595330d96529a15dc2bb24810c2e1eb83dd07b6150434c93fa86130e240ee83dd07b61f0c3ce88332a661b449a942fd8d5e5762175c54712090b3e0ee82ce85bb07744e382cf8ab20ae2165d4310ead0b1e1eb83dd0d3215048f98cb2858b100c66342c187120ea4b7342bb89c2142428782bb0582231a15cc5410571)) (q (ReplayFast.packedGroup 6 0x291c2ac83b1055a44bc89594070de60ad410c42ad80720e643a9883319524f9c24b91412742031c09f8a530d1e189c1a29057054908661ca83b103ba0ecc0b88a5322ce565441989ed0f2e0d34b0f4171868a121201cc3130ab20ec451c817114ba1d3c3ce912f2256501c37886f301ea19043a7879f226645d45388039043105c651c82cd148e15641c9817114e618b4a678297108a031c89993a1193a280ca058a7082e30ab45298a3902e2280ca2782dc855b28e40b88a03289e29c429e82ac82e30e4c1668a4704ee15641d881dd02e244bc89587972b021bc4a0386f305be05cc35780f50c820ecc23a92230a6a0ce20b8c7530fe620cc4d2914114e205c45354485872e0b8c69182ba86270c4c52982cd148e0a34419849686270b34523828d0ab20c4c51c82d305a229cc52e87f307fa280c2a5944f228e29c44f6896514d50c4e1668a47062629cc16a941914b90c4e18983dba6ca280a189c2cd148e0a34419875319524e840638627265228a2166c313090a28e41668a7305ae0f6c52e42cd947212945298393059a12b452e8a29067e093446444ad94a611e416eca710a7a0b72252ca2909470b8c1a3924e892f514c5354485ac1628a2140c2790772454c65b828120b6094c05c42cd9406121452e85590762128c51c8279092e294c71886f30c820b3441095a106c21664afe879c859b1d7ca0380f507720b32251ca0307fa28a424fd12f225609346394497870e15641d8839d104221143af879f0de256041e186af02e60cec9c2448594062224ad78a3907a6294c1fe817fa25e56040bf940687fb15143a9883320fe4e82189c31307b622241558a5314ba121453883b107060ff2242c2030ab20ec41c183c50f3a44ac37986f10bba253c01682430d2a1a7c3ff44798dea335216ed1832266396416e89ec887f57f4a3843fd878a257c3ce43dd84060e341e2879f0eaa1514a378c7119524f9c30e80bb2b7616221edd5cd14510c4e1d883d314ba52cc3ce83b905c6488c19d831287af090ca5942ada6b20ec4b2d82ad2cf10f4e1a2957a86bb0d0c189d64114d50b76529879f2bf22974529834104b20d2c514417f84061a6c030959522ce3c6c41e812f029e1c7c0bf8ca90e0e1d2a15dc75f108a349cac082ad8d5e05cc013420b814a0492101c2bb055a082c2a882030a7e0f741ed951903b63e4c3af884505ba34e418982cfa99a0b2eaa2940685770b2c101820b0a7e0f741ed95190fea5b6c46382bb07620ebc45083fd1a2222b215dc2cb0406082c29f83dd07b6076c2a88f930a0222eca8c87f52db60aec46342cb84161544101853f07ba0f6c0ed85051f250ab616782ad04161544101853f07ba0f6ca8c81db1f261d7c422891b299a0b2ca038641134e03d49a542cf909221e4156c20b0aa2080c29f83dd07b654640ed8f930f3e21141c383ab2d421b2c1e1420b84060ab410589ab059e232c4e584ff087d0cae0638cd6861715940858476859f0ab416785590aaa24b44ea962111250b3e167833b055a082c4d5830b04050b3e15682cf12910c2e185879d0b310c2e156820303b60f741ed832a859f0ab410182cf12ea224c052835d125a0c2c10182ad041626ac1c383ab03b60f741ed87c30f32148c3ce884b0eca0f14b5a86f286bb0ab410589ab03120eeca8881d707a62752195c7c30617150c4e542cf855a224c15682cf10aa24b2167c24d055a082c4d58203070e493c46482e306b9082e15689cb055a224c10182ad0416232c0a5854307ae0f7416787d309fe127a167c2ad059e58dc49643098d861b92105c69904060e542a282ad07ae0f7478d95f1287a04fc4cb883906a61f5c449849d09c213f472589bc84070ab41058309125a080c4e584e72a2a2752184c20b055a080c2ac847911960c2c4d5832b061111e610582ad040613fc4e5430b84160ab4480820309c20f741ed89cb09ce275469c892d03ba15641858ced027e21149a78d270a4e1494a3e44638a9607842b08ca1130214dc0808107091e00a2167c1dd059d10ee1db856308761ec210ac563015a085222cc8f70b450dfe06e80ed00510c4e27c89248417080c10582dd89da0b72165c3dd07b60774a1982ca82073b24073854b03f6056408142dd89f2271a165c3b109b1082e10184f90415074606081d124f2010c01442bf82c20b94a6580d5031e023c0e8420b8416154429e82ad07ba0f6c15f89a30df6095c6cc94e8857f0f741ed8d39124a07741d8837f0f861e440b98833108a460c37889890d5e009a105c2030a0a082a15dc84505731bcc12ec641278d082e10184f91185005608880148407080c12e82b905ba14f42a88313059652ec29e856d0fea1f5415d820b057d0aee09f82bb110911360b280f28597113429e855105951136b7489a287b33e542b642dd8aa20b744e342cb859615b215dc3d707ba0aea15cc203055a27541569515125a15640ee82ad0572272a105c56307ae0f643d883b72e0203048de820b009e3fec2658ff685330e0c34e8299078510ee11591bc885f0d0412c42bf857e24921fec19d03222282195c54113950c4e1ee83db03ba154c7c942c7891e06540ae935084bb0ab448083fd055a24042a883dd07b60cac10188fb2a2a2362101c25d04062364a208312840709742178203058d10be12e82ad12020ff629d88f486bb) (q (ReplayFast.packedGroup 6 0x1fd2107d34d1c81074e1ca85b0837b0e5442296f31095062e4b291951a3d03ae0c584e1004659dca8a85510ada1fd43fe91330e4203ac1d482c12cf106ce65080f51d4d062e26d86af2cea40b422680230da6592420181b308120cec0c5820f037a074a26dd675205a1134b24840309b6062c2044715873a32fa0d9c1b318ee5a82389c51f19611c3ea1d84f91f1d1c2e2808b908e0f14fc29d8b3a8d8f054c3a844098ac21384b1e840919861b1a381d12f22561b46a0392a329991b3e5c884fb15251b264fe959f149918f631e86c9082e3ab2364d00d08623b3231ecff71ffa109476545e783ca55322e6c1d7190a074a2b1cbe9140227ac0a48a50892b0ea4ae1440988125922078d06f0a9603c446d4409880611c2122c4f9181d08060cf819700510746286860f015657da066c69b0d32309a056ca1528a6283a03bc65b0489008e05680770ace1bec29e964903a2083c2a8856d0fe61fd4897912b226603ac69394cd2b021abc3208173019a0d2446682e3066a008c183950683a359242b386fb194902b603b80ad0a1a083c0e8819108063834b1e926902e61b1a0e8c077015a083c2a8850d0ace1bec29e856d0fe61fd4897912b226603ac69395810d5e05cc204811104021a9c0e842018742058417282008223149c9c140ad8a7a33dc18685510ada1fd489980eb0fe644ac20186c9299901de05680f50ace1bec03b8111019902b618685670df6329403bc40300ee02b42b386fb2c9240b2088c53d2c9212542b140ad81ea14f427080ad0222158e2a8856d0fe61fd48979133280e03ae50a8cb3142102b6b58807781ea02b403b80eb0b9a158c89f45cd8b9a58f430086af1e6d173635385670df60746908911281d702b42264077815a10442b386fb0952173406d80eb00ee1134172818503a11736a65844d8ace1bec816830d89f214144f540ad8ace1bec05680cd8d4e1b42056c0f509c214f422680ad01d6036c20885670df60e84254807703fa033429385252a7902b60b980ad0eba5ba450840cd8c7a03343674077845606dc80b8f8b00da01dc76c8fcf0bce489c6e587bf1fea1cb418685cd1f79113622686d38d4e159c37d86d1a422410a226c3a103f214f427080f5048a149c292844d0aa215b43fe87210d9e1abc26f81730eba095c50846cf8aa215b43f9944707623884508444d82ba113231ece212dae290231ac63d0c6a01fa366c699094102b606d80ac84db053413640ad81d602b20c7c7fd0e42570a0c2c18f03090806100865b81b6196a364c6412a0d1b1e26d86af0c0203d496246c386262b2a360c2ef0df65862066c563077a44d48de819501991aa627c8b88892b14f4a8883a5041e062c2b185fd058e451c0b094cb0a4e036c0e8802909c201e4a9e9678836713e45004185830a00a20d5c2c71e6a06ac079819b015a12549fb41118bfa54441b5820f031604440d9842129ad008e1d0802280330064006816c8d4b58e462d8ae88d475284232469f8d3a1b6a349c343067e2b32345c019081d0a6619e84ff029a0a62338d6391f7d196e07580288caf0e1c1c18b32863f0c7c00542b589fe0ad231cc3b9297d18ce1de8279074217f401b83f5019a4fdc0d640378302056401b4631871a07c2317c58f2661181634d8699186917f61d0962c8bef45542f2d25d0ff517861bf918c8bb745eca2945d781b6149c0d981ad027915ce2b985848bab1d5489440dd8aca07ec2a58015100a03744e945cf89f231722e3c393062516c62a883128b5f05840e943cf8ca619ec1e7867c8b5b0fc423245ab8dba46ca2d2c2312245080e09e8028800b080c00245a1840626a22cdc2031119164e10193a88017080c005458984061c4a2c3c2030f8d161610187d08b07080c3e4457384061c3a29ac6530afe1604221867c8a634c8c0d0452f81de043a1e7c627005616fc1cc83cf04f20c7431985f100fe1b741904523813211b228ecbef072650f4623451b8a2a260400a92388a2f46b48cc44f38a8a36f2278c0cd2ae91396320956289b3468459344d18d4e40a2267d671079912f61898c46897313ec60c44ad8a7a3e544cc44a58a7a0f62242c549281207f4025819887b718b414b4165873e50242a4865102ca06661dd81990182482a1aec3b30696406215ac14d191d00e61ed855114e200e450b835d14060ad42524317873a08c4171831686bb0f6c2a88a7100720d7450b442387560b5489085ba87b700e450b83db14e2108c501835d844229741d5944106ba27b2211c48514ba0f6c5388039142e108c252d44d13d9108e1ed8a710756108a24bc54719c112161ed8a710a8e00e450b91a11316338452388450b7629ca06ec0dd03590f761a1841a84870b541218df687b70f741ed8a5c87bb29ac189838f2832294a1edc039142e5ba4a209052862750f48c98cb085bb0b44ace4287872a0a1cb4e82cd8cbe5a6a15ad44b14d50ab603080f704331d5410c41338f3a1fcc41983c32d7a1b44b264039911200e4141813314e60b3452386432456533c422875510961d8ca0380f901ee08643ac8a028433080c1ca854527ce07c409780350e0504ce01c8313059a291c2ac83b103ba222410c8a5d296634a41c4879d0f3e44bc8959581280e1bc437980f90bba0ad4322835f02661a141ed820322824e841ee85b32a75086601c83db059a) (ReplayFast.packedGroup 6 0x1e5a474c313180d239e29d8a4491cb512c52848e38a7e095a46fc4ed00712376021925691b700e446cd6db11a7577c3f948d18a7a095a465c4ed2dd1231e1c284228e7f14fc646471d81d218ec66082da85930934052942522e60d941ab83b50e7e1c74164482981ce049a25dc69b0db2209c41487df226612ea101c545061208dcaee96be838f026c0e3820291871bdc8e548c18306579a45ec3a9235e1e743cf912f04120ab410348bb875222de2a296e0830f5244091c187024522d62a58da284f7152c13d413d8c4e358204fc363027901f603e81a08127027c04980289113583485f47ab8f560cba429cbc311122f4a195c1a30655168e1d488530b4522ce2b0818509bd22b6053812a91571ad427a9477068650da454c79f2d0d229e0e780a52ab90f561d886b507a92296422875f114d0076329801c91470d8c68348a1aa1a166244fc4fd18891b1e2a186c6912f0b445d7420d87760fa41068897024d17b61a282e32d02184c6e285ed0ad51a7e27f869e913b09dc169804701ea53bc14b4899814a450a44bc19301bd2256095886701bd1c56054812484f709ec777432b89ea1a92142c2850f2d0a4eac8832b0525169609781510009118e19f8bba84f7039c23188da812b0d242d282310e2a025413d815a822b029c08a48938d6a50dc9cd488d81fa02940ad81ce82170d2444640898112042c070809b0241169e07283a103f205642fe85a7024222140c3c1070051022666d8ccd06da06040c381ad011252423eed4290fba25ca2dcc7d712e63122050c24d2b8216e41a780a09123023c014488d85c64fa2050c10501fe02840144163867e33920adc15b02c600a2445c34f2b95222616a8bae910b09eca48474b8912139c223421d8e96055a10dc21b043a1e5a440c5550d6a52dc8c8943c90ff0ec440f487d8d360e3c02848798aaa1ad4a7294b690ef0e541c98a7a90e70e3c1ca8a7e8d9b122436648718e1a002a436c64312ad1d06436874115b521b616a82d315590c76a678383067e0c72433c10729f90c7618e884c90cb098423b4863abe22afa42fc34b24f9217635a8ab285030e741404859aa2a00e2226c2e3073a08c44e2844c8ca30eac3a98755051a487206ac39f0ca2057406a81fe90a70a343ce4835a4b6529a417c2d51fc920b60858126904b5404b4848218cca40ba40dc15328322a3a2d0c12f0b41206619d966c902b1be481d48138aa21d4c3aa875b22561fd441f94cd2b4a15ba407c50507b120362a78c9890170d1ca46480985aa2c82402c3451efd19c62b38670900709fc2d5431585c60d1c11883152a9236e20dbc0e5068e08c48af889504f606dc048824f291d0c661b983650631160e386858290030e0c1ee47ffa486579c0b647f98dfe3efa3fbc6412c0d1f8e08387e28e9f0ec466846ab8d6a5b5a1fec3ad19a10c263ce83fd0e9d095e1c483ab0aa25ba412b81330f3e44ac89983092d4115c623d857083530e1c29f8553075206a42b6841b0d56596a0bfd16702fe20ca3f8c385070628c21eec55107560f723f6c0a902551f8e04981288fc3053c0a180048b570ee491242a5874209e407282a4817309e41ef40b1877207841d0827901ca45ac15285ab017202c48f047d986865a2a3e9c0ff020a00a20d4c3870fa606a4a998753035e2f2a3e9d11d070e06a40da95328fa30e1457847c9821a194c09481270f925414a81804301651f3608695c88f93043492a47c78c820072398c10d0ca6541439847c5a83a460a3e0c09d02551efe0b4867a8f7b067401345858f7a16123dcc50509f22ac23cdc5050f351ec620187b08d9f140436747b7872a0e3c57a47b58ace3292204c50508111ece92593428f631584a8447a78a0a1404a63479b89f22afa355c1a70d5510860af8420835314fc0d44791807a4b7a112d28f0449136e33584da879f1bd41e745af86a616ba3c4c4e319291e1e1df842c89d313a44eb4779804600e2220c441263502be22080ae8b7309e466243ef8b720fba3bbc38719b11dd61d48cf48ee7156c4724771872a5bea1f1c1a307c5087e1ce821e8edf0e1c21142b9a2560ae21eec50507b91db629f838708351dae19e838308351d9e422875f059d1d9628c90a08ec32bdc3aed44b17111d5e28291b88ea305a49a5474b8e8a002a3a0c2d1156d17561ce85d48e570e1441a431d8e423392123d13506da0312112d24b0449043e1ca81f0815b0e3c9304023804602b4a338023015a159c411839904f218ec150824701de194c395810f063a19e408c81e512191cfe055860f04e5175689985d4815b008cb7180ac8dd70e5418940ad80465064186853d0d4e1544908856d04e21fcc3fa912b2266545439f86eb015a55043a082b11fc11d064f18a4504da28fa39fd1b9299a0ebc506473d8aa60c4a2ead46b0ba91cee3218e328e6b0e64a4f47338c76576a398c67d0cf611d42df84030816185a075c18501d51cbe31085eb0ff109ce1ab82728e574f5c91f47278d322dfa391d12b075e1bc2331c663203d1a36246868c80d3065c034468d8d761a3238ec27304d617149a146d38ebe44bc3aa91330fe658ba2e5d09709b64404331910a89b7197c3349102889b08c4731915e88132afc27b8abc854b0a942e5829e85834f1c04c40eb8a1a31b2011c0eb14b613e401189fd2a2a28442a989b929c6)))) (q (q (ReplayFast.packedGroup 6 0xdc43d346d3902607ba2f2c56108e224d420585b1814611aa099d4190265164e04d8890845708ac0eb44bd818e12f22b8d6890a5512f613b82d30bca327221dc3870aa60e9cb4383090f3e1dc489787550876446a13dc3950aa65504b2d856d232a168212eca330b8e296a0ffc3950da504ce468813304ba08742a981ff097a2cf20ffc0392cae4d940108bef0c4e21820d9c54b0042039ca44413384ba0874163823d0b6207fc0d981a307120eb42a981dd0a7a09ec0998209223603d407c8ca128e61d9c3288dff226607bc0f8812f0b264d4a13dc53d071215c20d9c5670df6154c29e81b30f4e1c2c9e387790c7603a4994937b0c9e19fc963812a8367159c0d98ca483ff154c970827b26ca07fc385c7a70f7232849e3827705a203d4476413387120eb42a9912f026516c6163825d075a15842a9853d0b5a15b4532837186e232822d6c7030fe51266060802884bb0874163823d04b90c4607488ad05b5097612e8039171612641d38b990a760c4224cc2d116be22345b6425d8b620e9c29e85ad04ba0b94436882f0ec20b44a37963d08a651cc4c384990e1521b63bc82db08a71434229482fadd216c23b0c4f916d5097629e85b1074e159cb2286fb194a09748dc45ada5c259140ff827b84f6008436e82c10c6e05a20ffc5610a960e7c0f08567269a07fc29b89350df61234327902d02d2028c2d685188b631d8457b83950b622e223b0d2e115221d845c4855106260e4c9b28b668fa3470439f87d08e1f14fc29d8afa8d53231c58e427b873e09ea2e7c62d072621b2151d647276109c607482a2843b09c4163805b0d521c3c417821d16a2173c1c3853f0ae30eb42cf421d858e09c402d86a90e1e20bc16a83ad0aa6242c2b8853f03520e1c4c383c50f3a1e7c89787550412446cb4880f701f204bc01a84f913860872485c82f05aa0eb42a9873f169223f629d873a905f20bc59e44bd872a12f2417d6570a7e1cec627470f8d5209c402d88d10e1d1dbe1c4831316991c3e2a9870f16820e541898c4a8e1f1c3c3aec4e12a16299417284538806029c6508453020e040447e470f858e14f439d46a9847a0b1c138805b0d522bf45d0876f17151aa611e82c704e2016c354870f11c62c02387c5670e0220ba354caf70eba1aa45c7853f072a2e24189943d0d321c3c28f883908f61f5c5c3849d0a1a029c1f292e28ebb2bdc3ae8a908edf15443b749078ac25352138c5670072008c13848e981d222b2163c8e9120e5b8c16348e9848a08f45b8855311d23012483c245120e2f52484c53f120523a61c488e8920f08f45b88553072623a2481cc632db52406332866b12ad229e171839f02c2532c15bc2b7114d169629f83a90aa61fcc3fa912f0eaa169247ec3f30051169688d8209223a1694b4848fb85c6229a472c53d193a11eca2b4245a832091221dc5a10411091629e8257048a08f416388fb0aa614f42b687f52266239421d8d01148123ee4688b728b4301842d081ee8eaf318c67d42c7858e2ae411e8b710eae549c6044757858e2ae411e8b71059726643f9912f0a7a0ec4165875691ef189c01042c7a8320b1a475d6b90f375514aa042c7847a1e6c16348e5964650ec607479b91ca1e6cb7448e595762dcc4cc87f5226623940748c0f28961a6459191e50a96335a472c8d108772dcc2a9843a8ff30e1416b853b0d591ef616b8aa889732c4c16b8b2a858f08f416384b90046159c37d867089731e6c2b3934d0df619c48168d9b1fca1464b1f8a1f0c1e154c33e867f087618dc1d58ca10ac205a407a848d2a8214e429b443b981e58ec18942c7858e159c3bc843b00461fe221dc4a909710b1e2b38271a6ba453211ed44111a20b1c11e82712c6e3012138d6371576016c591944b181d08f61638a3f04e20b1c4f1823d0eb21de44fc9677191623643fa835b0f7908f621d8a2f00721e3c4fc8c8b0fea1d5411e8a448f7b1d54a028a4488770e5c21d89f928962912138c2c711a21ef455d80390d6a14141388699181d1ef60118bd70aa20e4c1898c0e858f1ef43d287bd2c6e0b1a46dd43d184d0b1e16388d10aa22b1c3de8059184e062c59647bda8821ef2469d44b18711ef63de880d8e2e1de23dec2c70f7a279447289fa8f7b234416387bd073610ec01c871789da1c5a3ded2610aa20c4c613478f8aca0e6c3f3801528b90b1ea2082c68d57008c46d448b89f22cea163c849058d0ede34c8b0a858f122c46883b713ce0edc35585670df619c416383af2a1614f47a091b90c8203cca2246ab8a0a1c5ca8a8b3c876f1aaca8a83b700721e3cb1c89eb0d32224c19d90188f1f00e41d7855128ee211c8c78565237a05cca738a828e2f1ad429e96d68d5721641d788d30a7a203221dc54b269e10ec0ff448b9092122c01c84ed0a7e1aaa245c8d10046122c3dc853f0aa25b5c357839506261ef45f6448b84ee0e44254853f03b615441d7830d23725b5c2b686450d621fcc3fa87970eaa07c40f780c911d61c3438b878f1f260c4c245471d81d253d438e42db81d218ec55782da91eb44ac18448f18c4e133225cc8f109de12e2478cabf09c62b02477c5052491223611882da8ae313b427c8b4883130eec1719513069206249c683e91119140e281857090130b4440448ed8c82011a0dac53f0aa246e4ab18977036a5082475c1db0262) (q (ReplayFast.packedGroup 6 0xb5c3ce879f130e44bc3aa814502a2446c10481f1000a25fc650898c87eb0e1c29f83a90aa61db4b2d856d067605cc3fa87550e9a07ba17ac25d05ea0fd458d84e309ee2c746508b1887eb097417a83a90aa60fd45a6885b0f3a44bc895911b2d421bcc258848b8c824d2c5a443f584ba0bd41fa83830752154c271848b09720f143ce912b0de619049a58b510d522c9a1fac0631662138c27b8b3319422cba17ad4410e8614f41fa425da882018c12e852d1012076c1c387f90aa20eac2238b6b0da62ddc149d68705a209dc3ce879f130e1e5c895877f05ea1bcc3fb82928da755dc2b0967a8a5b5104445852c84bb0974a2088a707061c3c404844716d60eac3698b91194259ea404cafb09c613dc40448a780c61fe65bf84e309ee2e046508b7c84bb510412e87f890132be46508afc84bb5104387880904ba2dac6e8959e84bb1c3c404844704ba2e723fcc70f0ff11c4e57b8b7b088e2e22278c4e128821c4c38385510ada1fcc3fa912b0eaa0c3c27894cd07621904443838d0c62031cb0388f108d5221e383934b110d0c3e895912f0e0e018c5bd8c27165a2f7c4bc94cd280e560446396c3072219040978151000a4d2c13b830f18511c4e2708713111614f445348df8f3a570a453c3a90aa60e0c4c8488ba8821c3c1c1855107562642389c4e1288214b42a986e90a7e1c4a374c3a90aa6018c5988b150a7626e41c2859f08361ba43f9452d80c62bd43878b650aa20eac04f852d2371221e46c8b3c87eb0ea42a983830d5a15b4b2d87fd02e61c841fa480995e2097458047138ada1fd43aa87128ff3018c5c2825d16c91d0e0318b3716622c543fc8af48e27221cb4846e98dd20b1a296c2c70c8254145ab44f195ee567c5c443f5875212e44458743160505be0b781e5261506b690b823c830327ec73c89fc813f0e9c168873e806f07ec01b818109e206b201bc3bd07ea46f40ac80370a5a027a223d59f0eaa1fd427c8713088d201e27188068973202425c477b818a1dea448c6f7284920ae41596c490e31a6402846b781be52b4014430f875a596c0bd954101ee0c3cb6b406385de018c11e81330a9e21c429e84a92cf61adc2b645c795f6171c57848718a7a21c235bc7f322564e6c122430f8d6e0c3a438c2ef00c604cc1228803875a23622d0c833107a44bc38f85a08e875bac58845a1840e0f4e89781dd0412086c2d040ff86aa0b8c12695c127fa589401480ff1c450afe1cf8355057e02347bf406391a2018a15fc355073e0b8cae083d327fa4ad401440639006018c13f8743057e237c3e8c349114d0afe3a184e104fe018c15f88ec8ebb1ba43f947438aa609fc29e856d0fe644bc1d896792b021abc0b988cc8da713dc5ce855105ae11ec8e145a587520e4429f855303ba15b43fa8dff0b4903ee29f83a90aa60b5cb7589870f3a1e7c897875522360824b618061025e032c064815701f61ce43a145abadba00e2245c53b09f20ea41c285530d5a3a9c20d965b05ae03d419d81732b962c42031d1a104fe14f4031848b2992095c5b3448b80c614f413f848b2992095c58b448b80c614f412b83950aa609fca64848a899f24041eb448b86262fb21dbc3950eaa44cc9b981ee80c714f412b827f2992018c8d085510fa1097616b85510b55018e12e853d04fe018ca6483930aa60edc1898b3a876f154c2b687f522665b143f9912f1d4e446c07a817311220eda031c25d04fe5324031430f8aa615b43fa87f303ba596caa08dff0f2e018443840638a7a0e442a9856d0fea1d5489986e720fe018a12ec25d0a7a468413f84f92992095c5c4425d84ba14f413f94c904ae122a12ec3910a7a133c12e82570eba595a12ec553234209741878d4709c209fcb2486d306aa02ac0eb48ed89461b4a446c5530ada1fd40ee8395062637fc13d41d383a62bc2411d581000a501a3b0c4f90ec11b4e36991a1099e097612e85531421200e2a8827f234253243e8cb890b8e2d9a3dad1412d8a2bc2369c6d30aa60e241898a268f231bec85b46d3a34228222d5c3ab0fa1133ea64827e87a7079c401437187de46743c8420f85de21842b383d30df60f4c107402386e2008c17788610ace133c9a691530ace144cb1c8d8084ff0dc41ce82ef10c209e42b3827f0c76416c1e986fb1b3616aa338c08d0b5517760ee856d0fe644bc3fa83b1237259e4a0395811bfe18742ee86b70966161c7c980bd0f190dc6338888d2c8a0dc4b1c46718da60ec429e91b92832159c37d85670c8232949e386708da7506429e85510ada1fd4899888d2dd22d9c1c9943d17110dc61d883708b0744cc1ca93a1228237fc3cb85b30c3a160a1e8c53d072a1b4a13fc27f0f4e208c3da827f90460f4417788610dfe19c2062c27f01fe0364062477b812604a4095810501bd1c6606f84688dff043465043d18ace0f4437f830d205a146420882ef10c219c4155871925024f1c80b82c30ef63f3a38cc5670dfe0c348168519194219c21e8c2ef10c20ed41cb882307a106d61d581b4842b566c3fa419b8a7a1c648f2419582120ef4a4a819b032a085406f955e918f0e4429f81ee91230d1cae546098c12183403f488d85de4684430486d9522015454a486182661c5c163482f8a7623621fec53d07f91ee689987668ee304a4093808f01bd1d862808bf28e17168410343718aa6) (ReplayFast.packedGroup 6 0xb642a981d505e715b48bb87f483ab5104004806303360b642a981d5169a23945858b4317ba22b425e8b2483ab510400480630336075416cc56705b222445ae42d9888e2bf45808afb0a9e201c472813f15de2be41a680a5115a08a40e7419b8a7a066c2a982d9072215b43fa9133287a455461c42d98a7a0a4e5988b33072621c20cdcb8517022dfc31686990a9e066a142c6431139097607a86af11821dc2101caf92be22e420fdc38f062507c62a983d883ab154c1c58312836710c4408418f876255042588600830f0c4c61a41438f72514a004d441001223440a141818c3e19243c5881c828715440a18a1107621fcc0a7d12f2256501ca66947701ea19049a58038828732c452d410f8a7a133a07dcbf90f39032e6c88788812f0fb45bf4009808e0022030c6a128a647c42534047ac860d94764815903f6039ca488187012e06ca004c061008e002407d80f500c602b406540fb808e063a065c53f03b6018c1d894072a821d7c89787552266043c065959f17da453ca9a86e681970edc6134061808e0024a208af700c62cb407a94070ebe44cca298b3a808f01840658553001203d41d48209225e1e7402380632b8628c2030c0cb00c2154c00480f50752082489783088197011c1018060808f0024023855301ea0ea4104912f0f3a043406595c3225e1fcc2a9806319622f8a065c3a92d0e570c163404780c2011ca20806316ca57c45b540478196018400480f5008e510407d879f2d0e57c45bb404787560e1c0ed82c70aa20b4413b9687130e011c3ce879f0c8e44ac3cb96a10d0a04c42c140fb8eaa447489983870a7e076cad083ab03e21ed207ccb850a9a0b1a065c10d0011018600480f500c60184065855307520824897879d01f20e14a99833f13f5032ea2089f300c30024030855301ea0ea4104912f0f3a018c08680cb01f3570c58a40cbad0e57e4163406180121544a20806315ea2bc407a810d15e60b4413b8afb1116011c27184f70c822bf49e38af880135104030800901962844031890900721d9c52d87550d91032e004806113f9002612e818100c2068c03180cb0cb203e45188009146d03e61c3853f00c6050c07c82d1029e03ecacf8a4481f7154c3a98755225e44ac3fa876722365a8407d856c829f154c4288039029e0cec0ea87ea829f0ea4ad883088287050c1688a212b920b1a0a1c3a90d5a0f143ce912f22561c0c88d96a10ac203ee2588038819709740c080610aa60e1c0658a3d084628bc07d8a1c8197068c03180cb01f24d7416b8a2d01f70d3c36940f98752154c1c3853f03b61ab44c383c501f2053c0a1879d0f3e44bc10d87552236082400296908197154c1c38a570846032c07d84e309ee12e212ec18100c2080a0c0d44100c227cc2a980630fe227ec0c08039067e13949a54203a882018c5078447142907c617c82028197154c29f856d0e761fcc89795810fea1d5429f8391118e5b0c065812f225e07740f7c3b10436208a0eac3870eea12c4450406180c207540f784ed188e07c46508c4083e3104453241ef89f20756030818f0aa61c1c031856d0fea1d540ea8c27167618c4063820b177d0756030818f0aa61c1c2b687f50eaa0754acf8061031e154c383856d0fea1d543f99441061d07562a987070ada1fcc89583b1299a1904443418fa882018c389409f9672328459e406189e20974149818f013e07541c3853f0752154c19f841b135a029c3b04009870e0ea42a9959f02a61d4c3aa8651130e44bc3fa911b04121e2416c806100121e120eac3870a7e0ea40318be303aa0b1c27c859e83ab018c5f184f90a7e0ea42a9876d0eba15b204fc18f013e075429f86590752154c0d180f91cf2570c28081ef0f3903e61c3853f0752154c0ee968705a219443ce898703e244bc895821b029e050c064911b04121bc425880f9063e4bca0f7c7a305ea592a0eac3870a7e0ea42a981dd0e7e1db42b687f30fea1d540f781f105e60a1204fc18f0a7e068c031809f130a07541fa843b058d0fd62808c2f1c722eda0eac3870a7e0ea42a9876d2cb615b419d81730fea2edc3aa80a503aa07ba04fc4f9013d0bd689783f4813f154c04f85a4831f0ea417a818f0a76237c89583a90aa639e424586f2831f063c17a83a90aa615b424088df0752154c897912b22361bc436884b10ac22d22240c553031e32c21fac3a90aa6446c2408208831f0bd41d4818e85eb154c0318b3105ea44bc89586e909c61b442b08b3285eb1fcc658429384ba13c417a83f50a5a0a4c22383870a7e15bc3a981f1018e082c5d4456f8752154c897912b22365a8437984b10c824d2c5fd42938346097417a84f107ea14b42b783870752154c0ee86a90e720a4c60e4739939e0e1c29f83a90aa60aac39c879d0f3e44bc3aa911b041207bc3f081f08e7354cc19d8bcd0da7493c1b98cc48d53097417a84f10a5a0e1c29f83a90aa6077442d82d70f3a1e7c4c3912f0eaa053c0a1911b041207c46ff8423000915be29f83a90aa6567c0a984e309ee1d4c3aa8987225e1fd416882d7223608242b7848180c212043e580098e721d24004452d87ea018c2968be309c613dc5f28ca117c114b61c385530346018c2968c39084603ea296c55307ea0e1c03184e309ee14b421184b88a5b13dc27180631866328461e44b9870e14fc1d4855310b6))) (q (ReplayFast.packedGroup 6 0x2114423884b225648ac4ab847b096212bc25591331bfe05f40bd818f0c5618a433387990dca03dc22d878d0d2a086439687370b121eb42c3800307ce17a4159835f01160be417b804082bf057c4f2441b89f62cc2016c553013e0e9c4578ad105aa14f4b70802d01f2189c0108a7e87fb138c0e940edabe22a5200ac0ed00290fd64f3826d14b5005e00b800887b31d6400443d7826e05b21dbc8f708b10e461f68778871b12b450d436bab2a281a18fc3ed151d0c4e4ed95f113d5091e18989ea82bf0ff450740238046279208bc5f10669005e08b81590842057c00b865a822f17f408b836b074207e42eb81fc82bf15940af8159084203cc123431188ca21bc233430f80de068217ac10d10a10bce1b196c0859b19941eb425395ea06b60c58b7e812f094c1f681ad012e52ec0cd88cb05e5025e12983ed035a13bc2a7853d0ada1fd4899819b059a062c1ca91412742025c34b85dc85e7549c5bd42d98a762cc2166d52715e906b61f681ac84a7027c12994bb07da09fc439809f04fe153c3614253813e09fc1f6824391a22b1a116c3ab013e09fc163802126ca189c55582d10059087e073882900da04aa099c0cb15cd03ae0758452813f087c04f40eb802203aa07cc2d51179027e004856705ea04ccafd80f90266002404f8855048609e404c853f0772028465b825304a208b49ed843f0621090e29f830e82a319b481a413380125b8c07c8c0d013e14fc09988d902aa238c4cd817f184904ce07c809f0a7e212418740f9801203e417a85672bf6154407c885505ea027c29f81a30a0204cc23d85690fea44cc12181510a7e0b3400441338a02154442a809f0a7e068c2b687f52266090c099815187622232099c257171d03e617982f5013e14fc0d1850105b2054416380f9075e223207cc5510ada1ff439087f322560c7cafc88c5026603e218fcb8f0e762dca188c25718490c3e12b8b8685eb0b6c00442f3adc6002216cc5010a7e154417942cd84ae46245bd4243a2ce027a10fc8e90011027e0048311013d08761a4821e842b1a24b02409f80125b8c04f40eb891e03aa04fc09f0b4e002204fc21d042a1e9457b8553168200242b383b10e0e0e3c37e80e9059a2c8c2a6873b09d6212c121847b0ec6356404f42cd821a04940538b3908f646ec8d1865f2139090e2718b3a843b0854383821c842b085412188491a262c02121c10f059a0024044824315e50b360048855021a2bbc074820a842b08542a9876f042a043e1c4853d0aa60f5c08782cd234508560a88b0115ea0b640aa80d7042a153c1d382d50e1e0e24b3391c085b3002413c80e922be2bba10ec0090eb22d04074932116462cb410e8b3b09c61cea030c54100c10b262738874857f0d0434f4295877253aa149c3970bd90a1e2a086cc84f7058415f425d8aaa539a0b1c38302c509163d3957e845734043e84215895204ca0fdc107120d062642a818883e70b1c605419b834609fa0c3c2ef10c10556177813281af0bbc12240d381ae2212068c53f050d004e97780128007034c00180d082a3215411e400982aa51040a88b6b0012061c72c8b1a830f018c5f1895d07da05fa0a8c1550336054472c800882a3154c03181fb0aa61bac58a4145830e48ba002c553037a07fc1ca853b07a216ec40994072b0205140a880051951074e1c681f28337002472c944103a605560048e5900c651040aa819b142a2944b3b918307da1ee401c41f1a25e44ac167419b801239640aa81f10336154c65887f3225608542d541f182aa510403181f0842b1ec43f9419b8012396427c815500125104031819b042a0e4439e853b141e054c34c943b100e01843dd88390072282428f871b06ae33e421486d50d5e0ecc0c895d3293d0856004944100c627cc4fd94d9106644ac1d894771a4e0d341d980390d5e06444ad419b8a7627fc5098a4f0722066a0f9c53b0337054c0cd41f1941e111c4f9415580123964004815509c207c4053908902560d3410a41f183e2018c0aa944128e607cc2768501172226bc0bf41d98456076210ac0a70456392a0f9c501185d061e1b2818683e313e40aac0091cb205520cdc553042a15b20aac00903e20d5c1d981550322527c1b183330d5e09740f880a500120d5c29e819b02aa5104031827b071606441d9949f0592073c1b1813f06661abc14994d9107a1c7c95581f285270a5457988330aa21c8a13dc35716fe1edca1e855103220ecca4f82c910660d8c163912b06660ebca0f41f1a88200241d9815503220d3408a8f3306c60ccc35781f104bb14f4664420396621e0ca1e41f18a7a018c5ab82030d36536441c85510e362bbc5ae8cf90daa054c214806083ab583c0e7419b8012159c37b95d0830f0434a16415580123964004944100c614f40cd818702aa111c0ea81f11731075629e854f05b2460c419912b27362ddc1648b5c82ab018ca2081870a7a055457d887d1691055603194410012061c0aa8afd29b220cc897912b069a0ecc79983631a4e097465d415580c651040cd81870cb214f40ea84890a9e1a741d896dd0d6a21044228847109605543ea918f0fb61274a7384b7297a05f442141d58a9e51042e341878a7a068c0ea8391030e0a4c5bf8985076209ea0c3cb810aa6061a16ccc630ad90a4e2a7831283ab0a4c57a419b80c614f400494410336) (q (ReplayFast.packedGroup 6 0x5c00282f500b200242a880230316005c00280971869008e00b8005012e027c02c800305ea2b32002c0051092005a002c00900b2154400281ad000a1544011800900b2000c0c595af187200242a8818b072a14fc0ed805900060aac1e88813028e050465480d7106632745f140058aa2008c004853f002e027c02c800315a222bc54783b1072a0014ad785a1193a2aaa011c00900b215441ca80cb00462e145bd80d1059a06d2065c059002e027c5638ad1021e2a3a011c0090a7e005c04f8059000606a41d8874f18521bfcb6888ea8013016400480030046032c00b40238012016400b8b3701da2cb4011963715e9008e00480590a7a005c04f8a7f0e9e2ccc20d802281db002402c853d002e000c1d5810f2dc22bd458a810d061615941de8b0501d209e432a847319c61c5409293ff032a103a065c09705ea2cca011c00900b20ec416c88ea802f0164011801714a1008e065855100b229440c580ed0045005e02c84fb09c6005c01140ed80b2032c00b80031d021d5c50740cb801227ec02cc0f7019601640768505088e27aa07bc0cb013e000c2b396390dfe0912076c00911dd035e89781ee81971544252400981da002406594bb01ae066c29e875924c20f72076c0cb2976035c004819b184e13ec45a926101ed032e065853d01ae00240cd8a0f14a20ec43a784fb23721e6c01c402d83c200b206bc219001100b6329802c81974684001404183c205841a486711efd0026004809f297609fc12194bb013e14f412b950b18de2b52004c009004615441c782468013000c00480170c66016402094c902be283a020c003001218cc0f085670df6005c2a7800909da14f42b687f31b3a010202cc3ed002d0106001912b22a65b74507402d8ac24d2c08c8058802f002404f87788007000c11e802d0aa234bc0168003002e010411e826d164900b600b8041000608f4a20886314f9005e001802d0f1e005c020823d0a7a20040bd405988e2152c16085e7081614dc1bf848d0b61010606583af0aa2000c11e80590f1e58dcb3b80410072035ca8e87530eaa44ac3fa86f30ada19049e3964881af09b4500405981960ebc2a88003047a016406b830b0c8225dc422884b109a1d543ed87212a3a25946348b3a81af032c1d78551000608f428280d680b3032c0d183af0aa2000c11e8059061a035e0d183f50a7a1daa065c0cb005a000c11e9637062600b406580032c6e59dc06b40cb805a0ebc001823d019603b4185864112ee2114899945315aa24e454140ed800608f4016831301970ebc04f80cb0011010600183ed047900b6016878f000500b6001853d00b2005c12b89e68007010404f8003005a0554163402d805a15440018041030e03b410c825281db52ec0768b7f16f613ec1c480f791ee1332076d4bb0a7a0ebc13683b7171100b60018041030e027c54783af0aa22a5418f945318de2a5c41982b90d9d000e02080030a7a0ec40168cd1058e09b41c78c190ece1d548998dbd0dce23dc592402d813e00b404f94bb1576043c562809f012e2b0416387671aee2afa016ca7d058e027c55f83fd03a6567c56084090f621d4a001c041030e00b40018553031614f43a780ed059630d2076c53d0e9e54740a487551e361d9c30240038aa6027c0c38003012e03b45658acd037a07fc16740ed812e027caf880ec8007027c0c3800315a22b2c45780048007027caf8800301db22fc0bf402d8082061c01680ed0a7a1d3c2a980f7095a2cc40c78b3281ef14f41d694bb00424d9431380f724c2133437384fb1a52309a07bc53d0e9e0e3c13684590dce1ee462340ed808200b40c384ad0a7a03b459b80f7166103b629e874f297603b41c48c2d01ee309a016c187005a025c099809f030e29fca5d822d158d04ce04f838f026614f404f94bb0042189c37391331a521d9c56b402d8286027c53f802d29762b1a0a1c09f071e000c07681339506050c54240ed8a7a027ca5d80210c4e1b9c8998d290ece03b2001c09f000604ca07bc4fb0e7503b62b38c4f188e0f8447e4041808203dc16380ed02ab086454640ed80820b1c1c88008808303dc0208155030e0a0c2a880ed03162852076c0ed151d0a0e53b821915e9032e0658778843314f42a8880e808303dc0aa87170072591429e854b00820ebc0f091b9041319040be4155901a002207bc15501ee0b1c52295f113f103de104800901ed082629e88030ef1063e4b285610b5905f62b082c12c3617920afc53d1205055602083d9031e4d9407bc0f700720ec429e830d11d503de004806307da057a06bc3af0d560022020c5510082286c50685bb10961f6c06b8779001227744b28a1481af01042a88a1b141a16ec42587db0f122852020c0f70082035c0aa8a6f075a20ba07bc04100c60a0c0aa80d704fe154c2dd8643108a212c91587630fb605cc0be94070f1203dc441853d0e76043c10c84e114b616bc500417b858e2aec1368c0e823b079c08e4041808205ec3bc8009031f278c522826d058d05ee47389028083154c1d6804114ae16ec42587630fb6082407a817b00721de46508009149e140c4f2417b90961f6c3c48a50819759dc46c404187da1de4004853d00820e344f840418aa60eb42dd884b0ec6082439d84e101ea00e41629648800714f43a780cb071e0eb42a981dd0b76190c2e784eb0e76) (ReplayFast.packedGroup 6 0xdb41e581c18382071a267c40b116617cc9e043ad8c6a03a41d68468897b03a409580d301d2029c04d8593097a521c23385270306594a266c5450a820ae225ec0e908d222b41d6d3c504e1088607f829483ff10ac83141a9899a30f41d681ff170a12f459b8221035230b2266c1ff2a2a2e1225ec4bd11a62b4225ec3ad03fe51345c24003800639b225cc0032be5118e00184628967000c42944b18006225a257c0030bf512b6001960c8957000c73844a780064d12252c003153112760018ab4891b000c447448b80062922241c00317b512060018b7888ff000c561447d800611fa23dc00314e9116e0018c5488b3000c5cd445380062b92228c0031835111e0018bfe887f000c62b443b80062e7a210c003169d106e0018c4c8813000c5ca43fd80062bfa1fac00317050fb60018b8c87cf000c5d143e1800628621eec00315b10f6e0018c4487b3000c62843d180062f9a1dec003159d0ede0018c2a875b000c61f439180062ba21c6c00315d90dfe0018a8686fb000c5704377800628ea18fc00316dd0c760018bf08627000c601430d80062ff217cc00312890bde0018aa685eb000c5e742f180062eea16cc003175d0b3e0018baa859b000c5e142cb80062c7a164c003167d0b1e0018b46858b000c59a42b980062d2a159c00314090a560018b0e8507000c5e94281800628aa13fc003090509ee001847c84db000c4f7425780062ca2129c003183d092e0018c22848f000c609424380062d4a11ec00318bd08be00189ba845b000c5334219800630c2107c003182d080e0018bf683ff07fc61e8203166e508c61c41ff840607fc59b420394ae080ca5d8c2c8407000c61f85490e8e498a0ffc003187e156c61c944b28762b44419850b1a6e149ca2f41fd8ab20dda0f7c50f03ad07762a491470215037699780dd0a35074e12594fb06c21f9c079407f8dba1b7c03f41bd8b8a21a20dac073081d06b60018089167e31340018c2b22ce16e441c418180062d1caf88c54817b15541d581db0a8a0c24897912b2b02501c69394cd0d7212cc3e180bd0301066e2f58294831f07741784089800602240cd818f18762d3c19f9167107e1c848f3872b173e215460f418fa89a02240cd81ad2bea0eac0c78b2717ba2c320c7c2d1031d06b61d58b811666257c184419b835a022400181b5033615541648b4a836b000c1d58b3511ea51da0d6d44d011239e41c281b503b6068c1d586b50aaa51dc02a884510961d548998dff0ec645040d68186836b0e1457a86b50405063e19f8e551691058e053861881f359045a14089831e022407c83ab2b8a196437c81b5106620fc8958721037a058c26c8afc837b000c5a7831d164e5334931810d0fed06d6a298b4881f30cfc1c183ab0d6a1df4a3b8845108e44cc38d869b0dc619a436b408980060eac0d18089031e06d459980f9289a2e0207cc98d17ca156407c8c0901422ee20dac6590df206d41c383ab28ee21140ed8dff10961d8c89987550aaa1ad40d18055274206b43138ceb16ca08bc49841b580aa2cc2044cc3b13262f9c59a86b50aaa51dc02a884510961d543b181ad01122e0a0d6c3950a8a0eac0da418f831e06b432b8be5037a02245c041bd986a50f44198d29235630220d6c6b5035a06f457a8389040506f60d18387075651dc42281db1bfe212c3b187550aaa1ad42a2805516fe06d63858600835b022402a8be28353015461c418f831e0eac0d495c5163906a62aa82c903362c6a0c7c71d031d066e1d595aa831f0cfc73c818e832b0294a40418f96a21b1c62e418b800658745f341878d361c9a0bdc55b2939057e001889f1891055600186a71111051e0018b608287000c2318bc28283000c461410f9cb2042e029854901ef00dca2f803880a7000c353960d0df6410a020c0032c6500de01b804100a6014613d810a808300dc1cf805304f2010201bc05300a200dc1da942b2482072c80c4037806e043c07b40378eb2014c01b810f16f649841d89477108a44cc46d41338df25302087ce591cf2014c028944d0a92043c35a869b071e1d645c48b6700c6139c2a08881027e20ac0b981fd06760d8c68a8b58821f014c028810f0d365b74422913323b6189c423871b0d6a15248e684e10daa17fc992412580aa2e72087c6f92c3101460018a551cb2014204fc6b50762530a028ce7900060e3c029869b006e01445c64059875620d2029c05900a65384092810f044250ac5b8809f180d049602994e100b2043c110942b027e283c52883ad103d043e02994e100b2293407bc05514a103b627391f1050d014ea208e5900b2032c1cf816119e21a3c00b83890006014a06bc00314d903460018c488197000c52a4097800630da02cd4411cf2032c04b944f00b1032e0658b73075e51dc422913328a62e22065ca5b0a8221f204bce59012d014e50c800300a629b204bc003171a0e3c34d805180a21504624405980b2283450d8a150aaa176c2dd405980b2025c520942b148a027e09f887e812f016404b940b2856031c09f85570eb20e3c0318a6f07b628da04bc05914b6150453085492306018c41d813f0f02475c0fe80c707424d7451982770ff5018e24484e70f7501660018a5f0766114451540238006472a00bc00314bd002608692a70dfe07ec38240038006083c031400585020df410e40038006))))) (q (q (q (ReplayFast.packedGroup 6 0x51241568844875b241496943839f0e0e0c769438f881a101c28a4383834a3d4a1bcc4c52ca90dae0398445267d0d4e1d48b5480c7018c62e42a78712413a0f5c34918c10446088945e824b142c5a08b5100c7018c092855707520e1c15386b528ee549c02c8601108a212c573833b01ea1d543b18bcd2b0202940b981cf03d60482153c2a7024a155c1d486b506a618041fc80f524290c56419883d225e1c7c4128e26824b0a9c18a944d02490896112947686a7139c2448438862b0c5415f8a9b19062c0218ac1e900c70c5403180551699018e023805b03523b2409f806315cd0c5615f952702490b5e0d4814d16990afe4248206854f015411e428f873a0c52103c2a703521a6c1478a61040e286c5378541196620e43eb82bf13e253e442c42bf840e286ca26847a854f11ec1038a1b14de0a9ca2689f0854f0a3c5308cb3107a1c7c1038a1b08f6503c0b28a06851f50640d4869b051e27c41a0820714361e3c5039515007213d4a62428f840e286c3c78a0708f64e1c0b98d39007221e45374207851e27c415382071cb2281a103c2072be229ba153c20714c20a9c503833f0d8e29ba153c28f13e2081c177810a851f0a3c01c8179040e0a661a08220851f081c1538a6108f61a6c1a082ef06d61524a15813f051e138428486a714d229bc12c902100c250342149030851f499423d41b9891e05b20d9c4ff029a1a7419e83a907061564afc943503721e7c3d0829903761acc0bb87930e3600cc18282bf0b7a06ca103c20714c20ecca0b81a8840f0ea40d4847b040e281ca70828f13e10a9e1d4828f86865904537420787520a3c10382d6851f0ea4ae242078a8a0e540d482070eaa44cc65493e722821b9c063828f027e1a3c3138a3d054e28b2103c1a90ebe0ea43cf91e7067615641038173108a22943788a4b0d5e4e1216bce5314dd0b562ab870a856f0adc18e82d509050b2e23f82d309390ade16982d7048d0a8616982ce82671964099423b875239ec71642218aaa1ad427a84ba83fb07f457895151636088411d8a7b029a2c740318220847707f4578944d0595088658d8221162e07f457880552a2a2c72110c2cb03fa2bc458a8221163a15549c381730d6a0f3437a8b21054207f457885bb04750a86423918f296e2c6a11dd1a1162508860fe951515e107f64fb8b1b059608ec5908221162e07f453d8cb300aa20cc58e81912256142ca2f8d270d5e044211dc1fd14f608ec1ad83810ab20a8458b838f162a53241a98b130b76211c8c782b7163a2c6c40f825d027e05cc47d42b7859607f453d82a98ab6142ca4e42a1871208ee1d882cb0a8e07f453d945f163a51dc4229133287a2c6a0ecc11f03b108963f2825c83fb08941d882cb2a4e2c7428481fc844b0894a938b1c844b0b2c58d8225162e08845908b190476180c04c86990a820a843138ca70dc10a8658d81a30596151c6d884650bce4884027913d25a6391c2e18b15029a3dea11dc55d059508961d483231635088658d869905961bd482183cd0d4d06de2ad86f51261059e2ae9215044a11da0b0c5470d4636c20a7c58b0b2904760f1811c820b04141b3949e820b07940a7810501be033a0a7c367076a0f2c0f2814f0a5e5b4a0a7c02b0c4e053c0f281e1068a03fc00696a90476059c4fa8a1d13be28840a48ccf12b1053e1a683b506ce0f2a07fc2a906f20d9c0158627054214aa058c4e708a502867f68ed303623d4a028c513065612b4268400785c6532c0b08d01073e0ada002c377012a014419f885507720cec00380ff05c608840a39223000a0c24167400790aa0cec23181b7058a028412680070612053a028c377012a02c4028805286ef02540d783dd067e0ef402d81af07ba0cfc1de809509560cec1bf8377093a0eb425288bb071a11343e6847e889b12ac04a81af07ba0cec19f83bd06fe0ddc24e83ad094a0ea422643ad86ee12741d5830922560eb423f844d85a2394c22943ad87562444a3b839086ef03a422641df8e22077a0dbc33f07e9053e19f83d0812b06bc1368053067606dc00b82b3070e0a041d5944107c21564251848b084611ec04a83772d0e053c3ce40958c7602520dbc2e3006e05841cf80391efe1a1c0c8958b066a073c2869704835f0d0c00b88490df60d0c1a083b7034612ac1d681af07da5604915875f0c8244cc33d8627274206da0d7c1a309560d0c1f686fb06820edc171833b02e606bc0bc81a71a2a106c12384cf0ea620cc9f381b7859206dc25e831c899f0a343d88764875b0d0c1f686fb06820edc0d184ab07b20eb425181a7048e533c32188450eaa40fc9f382c9036e41cc01044bdaa5a03421d6c34306820fb41ec83b7094648ac321824685db0b3416782d7050508fe0518718838f170c2e4867e8383370439492be830b1c040c241ad89b6172c332866d222906060c08218830b18642579034813702642f3401381a603a425e88e905b65204047809b014a164c0e3858f0b2e0bb430a823f035a0614a6b8013233612bc25686f7223106b606994810b26071c24886dd01d25b4c47482db097a08fc29b808f05da07042ce8597008e103c91e81ad073248dc1e5423f8b1e026c292823e838f23a41d69481013623a4074858b038e08fe9698466838f520404d80a5097a162c11f808f01d2011c0698527099e06b41cc829f06e6) (ReplayFast.packedGroup 6 0x316208dcb7528ee2114078898b000103dea268a1302f603c62a580f12976046c07b80f10236074e04c92410a2a06e62ad83b307361f9ca15854b03c211ec2f394fb037217841a2964e823703c4a5d822c81e3011c1ed80f117d6074c5c3895f106654b4620410f878a1e740ed821b0a8a56743cf8755225e2e9c16a823a808f043c0f18047146a046c509895f08ae1e7400096870406290c52784a31449046e0f1810f146a011c10780010236262c4548a42841f074c023420383c60efc177810b040506ae1a38316821f078c0d5810f040727a46a58a62821f06ac17781e30756043cae280008357011c0f18a4f035653840008349062e28920d5c1e3149e21ec4f482030356284c1818343017600020d5c1e307560efc0d582d68407078c1c482b10071074e04c81d283c70264153820f04060eac1a19641008e151c04c855b293a078c5c84203854e080c02382df15250a9e10183ab054e0acc02d8ac9067e590456e42b3808e080c45c8001056602ea153c047041e156c1a181af2cd9083e10183ab041e2b7c1918c52841f0e24158805515b9080e0238203055251345c980551721080e02382a90756080c5e380a5032a53d41a78bdd17ea039c11481cf182a0b44000813f054d080e35a860101ea56fc1634047845a083c42484090752001c19e8013040622dc0238000841f0efc1b5840907520d9c107800506610d9e1b5840907520d9c10182d11ca6116a1b5c7a506790d9e009833d87560efc1bb8331ac82116a181c3ab0606590402d8a6286070d0c02d89e883a74cbc2ae854903c20c0c0e980dc86071dcc06e42df8a8e23fc0f1c1e3199a1e94263851480cb04fca15806481770e241d583c30f3a44aca668559225e389c3ba879f22661d54b2093e70a8a4e848a095c5195216cc348803511420f4c0bb817501761acc30e8572858f2f1402a8bc68567452402d817b88ae00020a5c2cd067a0bc207cc0f906fe0ef40a9845281f312e40a582c4800303e459c82b302f62d140008a8109d22d0a000c2c70002513457c400182f62d141d896dd2a4e21148958a8122662d0c0bd8b450d6a0004028881f1bae50f48cd813f165e0e04678417b81f22ce41638b430a821a642a3817b287a1b848c183810c4e2cbc171834508ca0afe9e296c682f703e459c817b06962c220bdc0f916725454163817b0a162a0457c83b3168620cc899922305760b7c5978341060505ee0bd82c68567506459740f981f227fa158c5550d6a0d0c02c40f985622a041d5834301f10ac616382b10a16064444c8b0885630b1ca268af9168a1ad430080f52b7e2c22156cb3928963102136c1e900ca4f9a123ca931a3e2e420c4c26d04ae459c41e871f031213cc23f4189848e09b412b9167106644ac1d988390fae0d347998363031212047378d27055a094a0c4cd390311091e1368257048e0ebcae2426d891652ec360418984a625cc228417f87a2565424e40cb84da12a40c483e10566123415f817f019509b61368331056600e41e682b101950afe15f826d81ae025400b82b30b321e7c3aa83311fea503c1d3834904d90cc637d82b303120f8415f80cb091a0c4e737817e857f06241f0817105650ab60c8941083130acc1568017070e02540c480590d6a2162158c74b01ad0ab615880cb056615148c1883322560ab421c42b1868a4492156d39b10b10a0e1cb880484b315142e782ac84971a6c0d442438ab21dd211ec38907260c720d7c7030f3906262aa8858800f062400381a905060f6419f82588313001c0d482830766406412195f10479001e10382830312090c0038330831350641ec82e3050606241f383a9035e0c4c15f838d0ab25604a038d270de605cc35788cd274a092c1b082b11a4634920c4c20703120cc60d7838c857f211489582be86271d7c89782bf9a460c241ce8312850706bc1c6834f050506be19883d9035e0afc1f383a92c8208f2198c33103521bdc1e643318dee0ecc8cf9595048508867b286671ecd054632e8fd6828302749f6410984ea525c13540979f0606947a640518b1e243a00ec01d00a204342ae92a724824c7c239401d82820074a0c82c500a21abc08483f51a4e2114899943b012d05060848151028e007402886af1a4e21148999453057201443578e6a803b050402883b520320c9c00e4141a83205020a8c34b076a0f2c1b28950828b40940a88fe4821304241064051828a0d341a5833105ee05141108331283212b435381e9069a05ac1a583670ef601a4028436782d6146412283e31ef10cc60a2834d06960022110c14506960d341108009821a00249209215254e0dac8ba40b380d602ca110c145044233541a582948443088432c86f684430884a5d8242844308840b9814519960d34a5d837f07fa05e41984221a97605141a6833b28320dfc162822106631f2421042c3a2660af6a2982b8828b051415e846307724064a0c922f06c60d9c1b483310666093416180c5095612ec14a82f12b2a0bda25dc2291182164c09044ab824e037c247c13908f7151c4e64463877251e215ec2bd26590b5e4ff8a63174a29620a4c1a902920b5a1d7c3ab075e091a226c6fb095a52ba0a5c14b012d10e68d0848a87f3590406b43a7802e035c1d382b302a6032a1d3c0950566244c06b41558df605521a9c3a706a50ab632194cf2456)) (q (ReplayFast.packedGroup 6 0x1f4316855910ee0a1453e9423157d01f61c98ab0803f01ac37a801f270e074c54b8a77027a0e5440d80ec80d700e437a801f03a61ad40358d27108a262c4ed406ba70e277200fc313003e01f4424806b094a506424e801d077a11fc165818f1fa20d2c17b407d803e005a035c399293e0bda00fc1d30a8e15748e68083003e468400e806b1b624664684862f029e491c90c807f08ee041422e401f8106151c6b691cd03a605cc189811d061e007c6b581610c4e18bc299814f0d7e1604b5580f3087a4664063855510ee01f453e8879157d01f614b864310ba3aa200fc54700d636c420881670b02007c03e411d80722acc5608a852c6e15142e78a96810710cc2a391cd061e020c28a80f38a8e47340a58075023a11ec09c83cf01e60682041c30f0866151c8e68099029602341bd8399053e03bc06080828867007401c830f03a60fce0b989db10f227aa1e7c54707e6124c8cc84650b1e16743f7430fac6e0f3c04c8431061e079424744318a8e04a4095807501be15740f29612879f074cb1b8547239a10243f180df03ca04e423d8369293e1002189c3130df20f3a189c31315d62b9c00381d315120e54a11888108262a6a189c3132a2a2a6a189c00703a62a24467831302e206a21e7cd6d000d08ee3a0823b1575052e2ae854708e6059c21e8464813b15742a3814b079e55dc32986f50af214d408c810502c219f4238863703ee0272215c27705a617da204c4671a1247bc095425d8cd600ca0d7c1af1522065419f83ab2c8106be2ae81af155a2b544af825c835f06bc24a42738812501a01bc037007109b61ab826d04e510a677c82d71e05109e86b90ed06063c2a212d01b00023fe220fcf0105ae3c22136c275106209b20f9d31f083d06260c481f2873b0e74903827a883f20c419a43af8f5a1f3c1d74249a272092220ec70120a910661d58322872751dc1238845027e44cca1583932879105e7899105066243d2209c173270d0e3e1c78474882341cc23544098ebe44bc2ea879d103110065518aa51516508c53c43ff8a8221c2035c06b2d5214c20dbcd41066e561c8cc4195942a04f609e8b9d032a2dac31681b717120ffc00e8b770c860b4c5ae834b030e1a9c85580b70a66429a0cacb5d08b251d457d813d032a1cd45c443ff96ba06dc9c98b88836f0efc09e86f9027a11640ca94c115f504f622c813d24fa0ffa09ec1b7080204f41e68b888803100422c41b788b206dc200c6f507fd06de0db83ff827a2e220dbc33b08b200745bb857f09c22dfc22c869b112606dc5cc413d88b2052c5bb83ff16d60b441d5840115f6016c010813d16fd0ffe2a380e90c7611aa0cacb9d0a8a0eacb708b6b07fe2ddc13c8a1516ba03a48af8b7f177a065454a440187120eac22c8c7f07890ffe22c8c7f1bed0fee2fa96aa81db03b4a1e43f9a8ee106a087c31d088e0c7c0fe8389021d0fae16782cd028e22ec14a4393872a0e4c0fe43e78aba005a1f0c50b05590f4e1e981cd24810f6e028883687b3155435a805887a70d341a4805283175b8c0c540878822021a1d7c41108f90eb620883ea874f1044200408b8822022a1cec41107fd0e6e20883fa84f7104413d4001886200021c6c4fd00010df6283800086d710ac0004367885200021aec43500010cf621280008663107c0004317883a0002181c41900010b7e20b800085af104c00042d5886e0002163c43300010aee3018000817b22ec05e424789ce091a088c50b02210ace33a87b283ff10a49994033806607fa112c3ab04490ab61df808881c303843e042a7823e23720dec5f1037907d603f81f4842304741084287884e00020c7c18f000d0a0625882ce84db4f14032425d906654b20e9c1d32816039c2a4890500724904270942b027e27ac123c81f050e1a642a0835b0fae51b211dc7410f7908662a383ac835b3b8c77286611dcd054e032846f0cf902762f784c5081d024604e8091005102ce5df8b0702a62eca037c06f0165009610c81ad004908be74a800080c7018c62541ad8cda198a0a8cfdd02a23f7a038c1ad0b9601c47ee422d8cce19a47eb42199fb6208480d420f811e48b2101c5c923dd078e009801683771904aaa418181f24f9a0bdc3a90375052e2ae94b8823718dc051807f2c3503de12285190d4e05ac25680f91ef103c651380551445035e0a582f68197071c969406588aa18f4000401780ca005c06580d700aa2162065c065012a005c1f083a907f1027e2aa86b509ea530a032c0cb06ba0a02023c557013d00967eb86611fbd0006012804714b2011c012899b07b603c40008849170e0c4c61280651886310415693ab15a604fc285931680cb011c0128849170e03c4a6f8000804b05ec032855f01ee0094a4e40658236019407b80f104da000208dc11b01e205c4000411b80ca03dc07882470001019608d818100ca1d54078800128962e4415d8c2e8237545442487530fbe05ec08d938702e6097453141818eb620fc07b80f128b20002032c17b05de03dc078806502d61a9ca2d8f5682f703c400080f706fa512c22d40f781ee398407b86a728b6410a08dc849007103de07b811b2a2a102411780f1000205c41898218823703dc21f80f702361024a0d80f10301046e078800102e239bc10c40f781e200042a386f5289a517c07b801d023630544da8b9304b2) (q (ReplayFast.packedGroup 6 0x4cc03dc05b01aa021403d81a30a92368c09e944f17de30a413b816706b206ac419912f2256212491d8b8b299a191405f820501ea598c28a40bf81aa15246d18bef07161a6c0d58833225621245c58d270d661ac491d84e110721f5c3ca883b00f60d040d1817502ee311c28a814d0a82018415a96630fda0c1429080f5018e02fc2cd41ab8a92368c28e416781aa01ec042944f085e30a209ec08501aa04f40b3944f1821059e03d84ff01aa02142a48da308f246845f7816718522e2c1c5814d068254b4419883922561e5438d94cd060a1b6c3208bc1044e17fc31c9505049a09bc1b2811f281104f6623801d1831035603d81a3077e0d0c06a83890d4e18140d581b31832468409e88c929fe3fc20d9c41900f506ae06a86a70a92368c1c4807b0686068c0d58be517f606cc4248b6c835718141df82d10e56039c841879f02560d6413191331a5a1b8a06ac07b034603540d5923a838f02a4ac740858a92368c600808517421e3c62791a118420b441d58c5d00f6071c80081a8838f02140b28ba0810b31742a48da3180201ec04294bb189d02162ac81a3070a06cc1a181a92ac60354320923b020e0e3a03dc08501ce22b403d408580b615246d181d315ae2acc414964301ce3b241b08365025601140428995152e0eac566869315c6514c72a883305a244ac5608aa505ce18e20ddcbef18522b5c3268bc10fda0aea0d5c7e30a29063e07d818f1d960d9c768418f85aa063a0d0cebb062e3ada0c7cffd06d6109206ac54901a903b65e080b301da2efa0c2c19516b201545af4123824643ac784830321a906061b380011e1105be1dc883129a649420b3cc290d3a311a0acced9200e0c0c80b414f80f204040ad802902b205ba098cfaf282a00fc7784123824643241988ef682470dac20f411d867a3b3a07dc4251d9d03e62a38017026203ec9e986fb03220b941a480f905c6102c206811d0cfa19ec9a585bf0202185c2c9815b005207ac42b84c906c24e9208ec131081a03e407d93d30df604740c882e5069211bc0918335060e037c1054123881a102c17286bb024605a2098c0fb27a61bec0c882e501f2149429384df0d7a1aec05187bf03f6048e0e3823e823b53dc07c40fb81f21494a5c80fb023a0c1c09886fb024504c672284d30ad5048e08e80f9079a091428c82db017a428207dd54701f603e433f81310d7a1aec05140fb823a048c292852701f604c4194851909ad04c629285270a321352091c6fb02461af42f8856a82470b8c37d8617072e0d14b40411daa8e0d1c07d401f803e04747fe82d7201904761b383171fed03ee1e6810e81f303e437b83cd01f6043e1bb957c81f703ec17280a5112904161e680d31fca06ac15b40fb8a521bdc1e680f90c3212bc85d90a506ee12cc10e82ec81f30d141a3818481930ddc12285190f2102f614082cc81230e249a986e70d1e189c34686fb0f7d002e00b83bf03d20384005803505561f340488147017a0bd2048c3ab07120efc18f844701f600141e1403581a603840a5800b0cb20eac1778387006a0c7c24186511a524f9c6549141027e031c34780910d32043a048c483002e0a34140879d068e202c1e1831b06320d84048837704160bf4460403581a600d41688253017a120201ac0d3070e076c1848545078a51bc638879f0eaa4f9c65482890f2e04c434182e10f9609fc7eb400b802e052c1d582ef01a603241c388b70612001c005879f07860cec01a87cd2b62051a064c01701a615140a580e1070e0c7c06487530f3a20cc9f38ca9296616648a086e7027e031c19d868f0c4e01a418c831b291a0d840488007056e11a4251886a81235244a788281012208d409140c983e20c7a01ac561070e22dc184800700161e7cb4387030901002e0ed821b0a8a1d5489993e719524504373813f006a032414882890d1e41fc0348fa70f2e1a34098868305c21c343d487cb00160fbc13f8057210e340c2e881010ea103860a580e101f2005c00980e92642062406983870ca2060207cc0d307ea57c40ca40e181c2034c0d5814681c3034c00b80e9024e03d4139400389020c7c16e800309020c7cb4382770f3e0e540ed875522660d7c9f38ca9228250ec01a813102ae1a440ef40d3823a07f400b80f905920e240a583fd01a60d841b683b904ae15642119455000d034e00b811d03fa004c07c814b052a219c06980e100520ff41bf82c90712053c00b811d03fa03e41648421020a33a4162875f0faa0ae4266828e829f0ba4100806906ee1564a9980590f3a1abc89787b124460ce4a0388d71959052e4248016823b005c07c82c9075604748d082572d0e1e748959515061606ec210411d81f2047416282c907fa052c168825709460a520a5c0f92535047607c82c9067e03e416483ab070a0f0c161879e820b0bbc07c82c908420ab4470837e81f303e4a20837f2a2a1084a0c82c509d20ae207cc3b307fa005c00e825728320b1414a834b293e0d8c15e8833225e44ac9cd94cd1976551421040f381f212b40b586a71ead020e35380f902d63de203ec6990d362b2a035d08d21260c0c775401fa0123fe416f901a801300241c8801f297658dc1bf84a52846114a00fc017001335b42a386f500d6473428a801f2cc600240a5401f80d6151c8e6840901d2007c1d886f50626074c08f810d023a) (ReplayFast.packedGroup 6 0x190433d867d0bfe189c1d883f900f6014c1ee8377278e0df4049810b076d024e34d941d23b501ee001805307ba0ddc00586fb02960fb400b80d32b2a3fd47f29527076e0d1c20d87310179014e005800302960fb411e803508360ffc0684035802e03ac049400b801650640f1800300f64d94069400b83c6002c0798021a976005a005c1e300060ddc1ee86fb00060edcaca80d30742005c072869b0cb2368c0fc80d10d4e14e409f84ff00c23cc488781ff02ed000e1df86fb000619f433f86410c4e002c1bb838907560f0c47c956280170efc00b80530042005c0a580d300160ab2010c0170006024c28680a72bed001633f812902a604aa001c0c9034600841df83890756052c01a843b1cf20f64a5583f50676001407c884501a617540014035819200841df83ab002e038400280f9006a0ab207cc01700a708ac02940e18ab20efc1c486fb0756005c1e195630f3a1904897867b280e189c07a82371052034a064c021077e0e241d5801706ee0f0c3ce912f22560324a0394cd01ea1904b34847481930e240a584a5056210ea048c17b228100861df83890df60eac32c80211c2e386484e80c9012203841bb83c10f3a44ac08a80f90236424c9588155098a428208dc2d70662423412d8eea822b12a4201827b21261f2c8f1839b0bbe178c37740e1802e024c0c88349022903261df86fb008100861df80170df61cc406480210026024c0e880bc81930efc00b86fb0e62024405e936501c102463078347012a0322010c3bf06ee005c37d873103120b4401082f7093a1ccc16d4021877e005c37d873103120e241d5809122ca0082048c14b028e168c1784021802e182c30380910a721514069802103c2046a048c3bf0121075e3ac82ec83830bb47f2411b8ac2046a0afc00702230adc7f240eb9942040407540dda506027e024809e8137151c2ae81fb120a026c06f40ab81ba057c0e086f9012a06440f7811101564e5c96541c1869a1be20afc6f701bb0254286815f0afe57440c8811511320cec25980dc82bf025400b850d0afd05660f2802882ab4274143908c812b0aa4049c15901260f4c04a815f018a05520afc159012607041e98095014a023c0c887ab06da057c0aac59305ca05520e0c3d3012a0dcc174859302bf0364a48409382b20f4c0c883b30126005a04ac0952af9056600b8159069a057c2b0819127a6548479986a7095a0da417984c9098204ac22f812282b3057c37d8191095205641a481cb0d4e12b47be8fa103823c5a0acc15f0df602640c881d705e6014c17180f9274a0afc1b784c502b1075e029815f09821bec04c80f91b3642620afc1dd0322075c1a4834d069e005c009844d0082057c1768731050107760c881dd03ad07a630c834f035f04cc0d7417ba2fa07b20aac3d3002e05ec0aa4093811e029400e80931e6507761a686fa8367132403241178c2e20dc08b41af8326045c30841aba53a073a0c9c6190266186a0bdc0a5028505c61a081aa813f013c095407d86821a6c27a83e7008e027c14c807d142103f651b80fd14660e2400b943d226605c44f081dd03fa005c1d58e532be228c4a268a1d1416128c4528a2e82e350f441f87210fb103f607e80392a2a282c0c981fd02e207f400b8a372a2a282c1d885590a8205ec419912b0de21abc1d98a312b2a27842858191069a23042e6419381fa00e400b8a372a2a282c1d885590a8205ec419912b0de21abca05942b0096506472c83b30ffe0d2c50e417ba306506451840fd81fa28cc51b801707260d6c1d888810826282a07ec055146d03768428349008102e607283a101720a9474981f88163205c8da82f281270d8c3d5407b81a2512c1ee405b8a1e016c2848093001219640588ae300f62a1456b8a970a86156418a943a8163016c049850f0a12002443693ef01ea04a4222921481270eec1f4820d132a03f40c98081812606ca02dc50f0a12002427080810eb2016c06e81af13c9016e0b2805a8103142428784e10072016c2af83bb07e646f203ec3a526e1016e4f580090072122443683b10aaa1ad4a3b93ef108e03d48c7828b096d011628784a90cb21384b21805b008a52ec0738ec9043e0e043f6812b027e49341ac80810896113c058817b048e2b543c3807d008d05ee123819481631a9c20a80b1030e42c485a90b903fe3cb2058c6a702f605e40668f9e810712b428980b10105054e230815281630cac05886a483bf50f406841b381be04aa09ac27b20b20eb2081d1c502664d0a00ac0150206042e02d8016820700543c78052802b1e3c022801525c2042a00ac485042600542af8361237a0e7c83281350a2d0116073964302063b240958361195e011411140d581aa06ca0edc625217100be6338769005d074e02e93e511e505d60188086826705d4099902482eb16fc30581750ded06ce0d990d28377407c32f8150836743a41818f0683570df40bbc69b0f89059e76583311fed04f61b58ed28267170c305813d0266001a09ec60d0b8a170c2df85c102ce11a4b7c8271018e04f40698d3b0c5a19ac186838d0d32427c845851906d6029477441758b860cda0b3c017027b170c099c5bf066d035606a82d706623bd206ad0c706d63bfa05fc08d1a7a51942368064810b039c09580852976016c764807b0cb215246d1948b09c207240dd4085877e)))) (q (q (ReplayFast.packedGroup 6 0x4a2068c0d1010a056484c4095812a100c0628191024e5ab2042c04903ce14da001c08500050116022800280b7016c001416387c2000a0b0c1b70005027604e800282bf10c400141558372000a0a9c2eb0005052e19b8002828f11ec001414582c2000a0a1c1650005049ea308002824b0494001412190be000a08dc497000504560cc800282231604001410f920a000a085d44f0005041ea608002820b257c00141019ada000a07cc931000503de2c8800281e750ac00140eba4fa000a072d1750005038690a800281af4cbc00140d3a332000a068c55b000503262ba8002818b142c00140bd8a12000a05cc55d000502c628780028157157c00140a78dea000a04dc57f0005024e2be8002812315ec001408b8aee000a041c549000501262a380028047527400140218626008c01280030aba151c02484651b62008408f949d0136485422583c6804301240118053000601246d88129021a020c010405786ba4442029cfdd045a3f6a024c0030a8e014c68484670256000c2ae804909ba4854083949d0432112c03d40538006118402b808b00a601cc04d807a8117008c230808a80af008c230803f00ae022e9068064810701ac004408180f601cc029406b8006026c035407b80064904020919900a6047c99f917480d7000c2a38905233211ac04f948680d3112c02bc44500a7000c2a38467023e4852020c0030a8e110490a811f0811008e011803f0256417c00191990047000c2a391cd004604a408680030a8e026c28a8449088611943978580807f490400140238006008c2ae949d1262113c08140238006047c8ba40218cb203a411d40018042000478583671e290006000836b220d00868718ef905aa435a00dc09f00c9005e6d8800280270f5c29b4007a4c6000e0098003000e1bdc0a240138026006c00b825f00d1004e00d801704be004c087401780061bdc00d85f100064c140de80211136000c00d85f10c26170c2d4802f037a005c7d3908d007e0eb41d7909c802f0084001800705420a4c00b801d0311008600980030042008c06b934880470084009801b0be2000c1bb86130e02421411c82ec8043008c010800300361bec2f881bd260a3f9470d82ec8047006c2f883250006474c37d80072de2095418384b3064e015c0119093215a3e7485781bd0c264c142f18681096a3e9c2d490a9074e085c314858480430d64009c01b0be2000c00b802f0042007412680530692004c001870105da0102029c003003617c40178021049a184c128801700a655cc062815a80a7000c00b801b0be200bc010801d049a0202017c61902661842010c07b003617c402993d31cb20d3401082551d560752010c01700a63964069834d07660f2c9e980030156006c0de807b0be2093c0358fa72cc622b40ec80c701621fa425686a7211600848418ee9005e4242035c1892dc6000c00382d3088e0f440c588390fae25cc18640538006001c02981e3056d014e00d805304be000c38081bd00f6068c2f8841d1dd64214018808b0e4a465c8d493af215a01ac84687e9214232d436590ae80d716f41d6405380061c0400d81bd0be24c1425980832151008e00d85f1000612cc30a85c300d5008606984cd0121006e00d80230eb2008401187592dc65064079401b8036099c00b80a9014a09a409980230006001c30881930bd61bdc049932d07be04140c480bd016e0dda011c0030dee014c01180938036000c00b813304d202a430881930335008e0118003038101ee0018017014a058a029c0230006057a011c3cd004500860698003000e052c1f580212c12051a010c003000e052c0a382f904b20b6200dc07b004201ec00d805301265b8c06980a705ee5654a0c82f0814f01ec00d805301265b8c1a880f28127034c04980a70006001c00b92ab0855029e167835106ae05fa049c2d906a2062203dc0530006001c37d81112902005a029c01b002e01ec0298265012633cca5240938036024c19d8017003a052c18f823d11920c72049c01b00f6000c003862d012640ea029c14b028e006c03d85ff0006001c05394cd108a44cc04980530cde4e840698cd503ad014e00b8053010501ee2ff8003000e052c00b86270b7e01ec0a380a70cde533442291332742034c05c8d7103ae354431194da814f1f1c00b407b8b7e000c03d8d51019218fa03dc27912a2005a00dc01700f6006c135808d014e034414e829b046604843e982e911a9034600194f32aae03263118638814f01a403d872f00061bf400b801b014e523c0c480bd00260dda05ed0bd210a0abc83e40a780d2000c00382b72299006e03d80170036561c095401b80f616fc00180070296005c03480a700360faa053c14b028e0b341d486270006005c05380d30a8a34ec63880c71c3e12ca053c003002e35c413e83de8127000c37b40838006001c00b862d04e20b3a040c0030e020bc40a195a71eb501ee00180690e02000c0038fe5207619ac812406980064f8a029c12b01d2395a01ac3890485002e107877102021ada001c0032832014c01a808300060ecc00b801d00160d3410783cb06c601a408086b70022060c46087ab00a2226412081c70a2101a6adf812704521eaa01ac053002e07ec01a80f702d6328403481010101014e01080038016000c11e80531066077a029c6fb0006052c1f6912b299a) (q (ReplayFast.packedGroup 6 0x5c01880c50b1e162c009812b025200140458051003a028c232401d8b9208a4a4d86788027162c00d80b1018a06d4009801e803700c400b80eb0036031405880dd003a07240e180a5022e1704ab985c50042058c94983db05e500860668f6d20ce42c417d8bb2803b02c4062812701ba00f200bc0310162005c30c81e9026602940c68183021204ac094804d0931005e01880171e660ecc00e83630042010404781c3014a1eaa010cf33018a02c404f92d300a20bcc0e182290255005e01880b100a64f1404f913d290e004c0958129002e031c07380d9045200840e7969f2c9e056a029c031018a02c40208045838605ea020c0c5016204ac0948065106201e420785f904520cd201ec01b02cd00c61a680308077029c0654033814e0402015c1cd025603a40e58ec901620314032883104de0d24156802a8063073409580e903963b240628349055a0d3c015c0ad01d9008606282ad00c604940d487dd189d006e00d83e50295006e058836706d60f9404c80c50c4e00ac024801b025604a40108127106201e499f840f08da3b9476e80df1e22174c15781390cca05dc13f806704921f2a010c01b025602c41b582d707ca068c010812300623adc01e83ef09361ebc3a28033038a3afc097815705de0c044378eda80673adc094812b0346073c776807506e204b406f40318162006c1f2802102460dac16b81cb1dda0f9403285bf0202056436281908043006c1f28065025603a46558100803702c41f280c50101005e00b86670cd601c47728331241a423a009c06b0081001e03585148007000c225814a800702c40958013003604ac0638003017a001c0d48ec916222f343ee8bd0800f006c0948003000e0084335866702a203547ed40218042006c0948003000e06ec23780d500ca566480d8faf0cd200c2010c01b0162000c01080070066017401d80f3008a0f8c75c4045825219ac0a880d500a500ee1ac842d1d9e19ac76f401b825600ec00380030036017c0228ece80bf02c4010805d9d92052475940539d6a3b8c7728667029101163358ec6803702c40018021000e006c0a08053008a017c224826528ca03d445a866b00b9017e058801b0282014c022812900063b2402f80a100c9017e0588021000e10f4237807100bb05243538165049609747b64053825205ac0b681372ada020c45a80be808b006c058800300423d2c0d88fd104ca014c02e401b8162000c010800700363e9c01980311d9205247a540318b6e00c4094815108de3f5402f80870e4a465c1d6805308923f4a019c03b0255006e00d812b006600ee0588012806702c40018021000e011401d80b100423b2435381651f7200cc0838f6d00be10f47b94045808a01767648148808b04a4335866901523ebc81081bb2036041c8e9846f00ba017c7e2401b825204ac0588003000e004c00d824b0cd63ebc0dd810708de017c804403b825219ac7d781bb020e11bc02f8f6e8037000c7d3801b03520c047a5401b806204a40a8846f1faa017c0438725232e46a41ba8f6304420bfc2248f5e8027039c0b54003800e02f405884e10cb2011400d812b0252015c060814b087a112404f867f0192022c05386a701ee02840e3803b0676093c19280ab0052079404b813f02d6004c0018d93019a2eb40c34097812e017c0838faf073a17647d94107806231ec3b4817481ef1a9cacc8359085a47d485981db20b903d67a780a983623faa00dc1790036015c3538ed528d2033200dc12901ea04ac05883590c1e19e4320846f0d4e006c08a8ed52892061a022c0a9016205ac05e8045000502a632c800701523ad47b180331ebe10f42248f611eca18940508fa68153196400380a90cfe112407b8fd300663f5a07bcee31dc216d401e813481533b1c02b80a70cb202c40d281b11fae3e047e8803306b20c947e9803b0143520469e4007816202840b58083000e028407b80a9027a1be207bc0b102d602a4095804b0252041c05380f70cf2183c1ac811e81ef032432c80b102d6020c6c4846f0cea004c6488e671d2e189445840a180ae02a409580f70142205207bc0a1015204f41c180f702bd02860508179814e19fc224814a814302a4058812901420e0c1ac83250c1e00ec33c846f00ca03a469e40578162015a08fc42d1fd902a6227844b023e113c22280a902f1047e35380a9023e47d488690a7222e4394797866d03fd05e68fa86a7221a429c87b9117094e3d1209ec6a70162008405e9637206e061c09e80a10792527c8fa413d8256362404580c9009605ac921800302f2353c00940d5821a163202bc05b0041005e02b80170372035202bc01700ae3bfc78383171e1d015e02b82d5066243ca02bd101067a43a200bc01700ae04f47834057802e0dac80e40179b1206dc0de81c1002e052c02781d12506015a0e8c14b009213140d041c19d2e39242e181f680af015c88041bd836e3bd478781b98b860fdc00b41b7836e3bd40dc8f0d058e3c1a0dcc1b9097e32446c48146837332446c481a0836f0b5480e41a1802e051c02792d30b1e162c34584928337068475c4199884e0646214836b0662432a0c5c33d062e3ae20c4c5ef005d05fe2f5802e815702ac137970304e901f603e8a4c81e303c401c417b83e6007a0bbcec11d7a0d9c7614165849605247bb41598cee186a093d2dd04c2) (ReplayFast.packedGroup 6 0xd1c17182f31a46002a00ac3230329004605c8003000e04840078011142200144f380830122138452d86990a820f5401c810f002a2934353814d02e201841b3818100323dda00ac0b90006020c0038121000a003c048801113ce28441ea8039021e02642a0869909c2078495c813f002e20e43eb8014802f000c1cf8c8925720574003834705c64ad40908083000a003c00889e714220f5401c86992a5a54ac07e862701b608c403b820119e6093c9e84011800600140038121001e004401c800300aa00dc5d389ea8023000c002800f0106078400889eb13ba32cc419912b299a1904016817c80230d0c00840158942121c84c40118006020c003800f07560e240f083c32c821e740ca912b093e0824a66400f8172000c00381212a2a0eec8de81730072001400789e700fa050c4fe887914b5003e05c8003000e0484a8a83bb237a05cc01c80050022089400740118172000c1d595150072035c0a1801f242222ac01d400f8006296c4f58c831401001e003800f02160272007c003001e15c400380b92aee0464089865308e2012401f8015003e00444c08443080a00a499280310145005616084c48023001c90b80050802000c01c95270309003e0038653017241b431d814b256211c2003c0070236000c002800f0022001c00a8017075627d45cb8a26802f000c4fe839514b6008442c401180065a8a007c003000a277a003c03f0006003c31d804908ca02e42358935002e193c00d80ef000e007400f8011081a12fc068401d8006040405380bd01e1005e3278675255e112404d400f8066000c50f800f0006288a007c00f071256dc082879c801f06545ac83531ca5001e0018005016a001c0578407279a034a003c003000a003c0704003800e02e43f1884900920074011815301f2102400b80df005e04a4001843d088611bc20284650062028c02081390276010c012803c80871afc37c83b306960cca020c0070006101402480b9004610f423287e3003a102406f8031014600bc094846f0886043407c801702a621240a383690df2527c0468007007a09540208043190e04c474181d31bb5010e67786651d3501060468dfb1f4e06b47018d431b9900c636e8491028d000e05c8007004600bc094810d0fc6012420480df01d203e400e811100620fc4001864f0c9605a40fa8214807b2d8c5e683d517a1000e05c80070046012420480f901d21f8c06f802f02520434088803108c2000ca0c86f88063012423284550ce64a1c695862126b65814304402f80d2001a00bc057000f00fc00b80068013003400440218d6a220412381a71e85007e00b8514803b079406780df01fd006e03f83f10131005e00680050df20402006c34d016e0d3401f80b1012a032404c8017001a006c0e1801e8037001404a803f01620d340648099002e0034017801b007a47ba00dc095007e02c41a680c90132005c00681ab0021003601088311946003200bc03f0192005c01780b1012a001400d81c32c4600740da80d30bea24d200ec01d007d006e0228189031d005e1a6803f016200bc04a80b7002e029413682b30081005e00d803f0162001430c80172596073c0179397133d006e017803f039206fc094801b25960c1c8308110803700fc0e4812b009604a40588095000a09b406e826103260a8c00d822f0d8a0662017cf33007e02c404a802f00860d341da836302de00c2021c34d005e00fca929173049a070c451402f876a00fc0588005005e18640bf85f122d245ca01dc05b004500de50880551429006e091928300350016002803e80570ec49088777001759045004005800a0314058800b003f004c008c0e10222004480d811d2349002e04c80b9001600340808d7b18d60b546c28c9f0081002e0c7810102060102002c0c5000a00dc05880990202022c00f81b500e61104005846700864af200fc1010116070c0628005006e02c400e8203278a03842358111028a01b43298cf3042100760588013003d002e039933f0882074423380e50c760a9a002c005011e02c4062807a800b04ac07180b105b601240948099018a00142378261017204040058679029e029c0f284610a6e04e40e7802b06220d540b040058256039c07180b105b601240948099018a013406e80cb25a61184002803b019219e4061820f001639dc29b8137003a073c1a48089074602cc1909522809b02c4022c0650027040408181108023004c19882d52019003602481a108ba521c008800d06f100861fd8020808302e443281108033006496c403da4960442018c11101c20004830832e800300040ce801702e600c43208040806348ac504401d833600c47b883311ee900060208001007a005c989803907f64f1402282830d4e0072022c17314460894513404180020084088403d837e1452018c19b03160b547b740219b1a49c419680e524320124291401da3ea006e20b9013067a3b5200bc001262604ac002c04f25a6163c90c8129013201d473b81468003005c03284cb0002145400280fa802f00040e19275008620b40e1806f0996007a000c70900ca132c01c84d30d6a0002009ced1062e3b32002c0310162005c00d8013014a09d49e280048027006c0188017018a02c40098021008a001605880050192022c00e4021813e4b4a00ec1290256026403280e30452053c0e740138036))) (q (ReplayFast.packedGroup 3 0x1a9c0b585631ead00060028003040e00fc05e8099057600040058005017a001c1a581af2832003a003c003017a003400380b5001e0e5c1718345004e0afc0d9400f800600342b1800e800302e405e8197033e132c26185e1010a00a4008800700010046001800d0e6a00442b18013001d0046002834b072e0b8cac282bf250e052a007c003001a4844353816b1ef5001e0038618801700340aa40058006001c00281210022002c4f389fd2896296a005c003001e0014008800b109e276c4f589dd017650ec19d88331a5256c44f1400b800e003c1d58011002a0d0c001855907560e24a998059006a00ac3cf86af02e6) (q (ReplayFast.packedGroup 1 0x34003833b068a484435380470db2209c89586ed00161e3c50784e90329002e0028003040e05ac2b18f770cca3da2003c00307660034a0c90192422) (ReplayFast.packedGroup 0 0x50172000402486f9012500060018001001200e427a86b50aaa)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36119 : (runProg 6 (evenMask 217) (s36119,get4 s36119 0) p36119).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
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
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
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
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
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
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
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
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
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
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2600 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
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
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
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
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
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
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3329 := (m.bitC 1 0 (by decide))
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
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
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
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4021 := (m.poolC true [7, 41] [16] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4069 := (m.poolC true [11, 25] [16] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4081 := (m.poolC true [11, 35] [16] 0 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4093 := (m.poolC true [11, 41] [16] 0 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4261 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4263 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4341 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4425 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4429 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4441 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4445 := (m.poolC true [25, 42] [16] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [35, 47] [16] 0 0 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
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
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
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
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 23] [12] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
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
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6345 := (m.poolC false [15, 63] [12] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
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
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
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
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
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
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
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
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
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
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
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
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h20 h60 h62 h63 h64 h80 h88 h91 h102 h103 h104 h106 h124 h126 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u27 := (R u91 Z1360 91)
  have u29 := Z1466
  have u93 := Z1467
  have u38 := (R u102 Z1924 102)
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u101 := (R u109 (R u103 (R u102 Z1899 102) 103) 109)
  have good : Claims4 f s36119 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3769,(R (R Z7449 u16 16) u80 80),(R u1 Z3 1)⟩,⟨Z722,(R (R Z4761 u8 8) u106 106),Z722,Z722⟩,⟨Z1789,Z5495,Z1789,Z1789⟩,⟨(R u60 Z2633 60),(R (R Z6462 u88 88) u104 104),(R u60 Z2633 60),(R u60 Z2633 60)⟩⟩,⟨⟨Z141,(R Z4012 u8 8),(R Z7605 u104 104),Z141⟩,⟨Z1091,Z4911,Z1091,Z1091⟩,⟨(R (R (R Z2053 u8 8) u38 38) u39 39),Z5994,(R (R (R Z2053 u8 8) u38 38) u39 39),(R (R (R Z2053 u8 8) u38 38) u39 39)⟩,⟨(R u49 Z2895 49),(R Z6614 u104 104),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u103 Z330 103),Z4171,(R Z7803 u104 104),(R u103 Z330 103)⟩,⟨Z1327,Z5069,Z1327,Z1327⟩,⟨(R u60 Z2259 60),Z6154,(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨(R (R Z3316 u124 124) u126 126),Z6853,(R (R Z3316 u124 124) u126 126),(R (R Z3316 u124 124) u126 126)⟩⟩,⟨⟨Z539,Z4430,Z539,Z539⟩,⟨Z1500,Z5241,Z1500,Z1500⟩,⟨(R (R Z2487 u80 80) u104 104),(R (R Z6322 u16 16) u80 80),(R (R Z2487 u80 80) u104 104),(R (R Z2487 u80 80) u104 104)⟩,⟨Z3531,(R (R (R Z7295 u16 16) u80 80) u88 88),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3829,(R (R (R Z7465 u16 16) u80 80) u104 104),(R u65 Z29 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R (R Z4786 u8 8) u20 20),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1826,Z5573,Z1826,Z1826⟩,⟨(R u113 Z2708 113),Z6500,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z181,Z4055,(R (R Z7672 u64 64) u88 88),Z181⟩,⟨(R Z1143 u88 88),(R Z4942 u20 20),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2159,(R Z6028 u64 64),Z2159,Z2159⟩,⟨(R u62 Z2965 62),Z6680,(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z4216,(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨(R u91 Z1388 91),Z5098,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u45 Z2306 45),Z6196,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3339,(R (R Z6941 u16 16) u80 80),Z3339,Z3339⟩⟩,⟨⟨Z560,(R Z4526 u106 106),Z560,Z560⟩,⟨(R u93 Z1534 93),Z5299,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2517 113),Z6352,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3616,(R Z7396 u64 64),Z3616,Z3616⟩⟩⟩,⟨⟨⟨Z61,Z3880,(R (R Z7486 u16 16) u80 80),Z61⟩,⟨Z934,(R Z4815 u8 8),Z934,Z934⟩,⟨Z1848,(R Z5710 u106 106),Z1848,Z1848⟩,⟨Z2787,Z6542,Z2787,Z2787⟩⟩,⟨⟨(R u65 Z221 65),(R Z4094 u106 106),(R Z7733 u104 104),(R u65 Z221 65)⟩,⟨Z1192,Z4973,Z1192,Z1192⟩,⟨Z2218,Z6066,Z2218,Z2218⟩,⟨(R u60 Z3054 60),(R Z6771 u104 104),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨Z460,(R (R Z4286 u20 20) u106 106),Z460,Z460⟩,⟨(R u60 Z1429 60),Z5144,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u62 (R u45 Z2335 45) 62),Z6254,(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,⟨Z3388,Z7084,Z3388,Z3388⟩⟩,⟨⟨Z599,Z4574,Z599,Z599⟩,⟨(R Z1628 u64 64),(R Z5367 u20 20),(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u113 Z2550 113),Z6390,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3656,(R (R Z7412 u16 16) u80 80),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z3984 u8 8),Z7522,(R u1 Z99 1)⟩,⟨Z1025,(R Z4855 u8 8),Z1025,Z1025⟩,⟨(R u102 Z1969 102),Z5954,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨Z2846,Z6576,Z2846,Z2846⟩⟩,⟨⟨Z285,Z4132,(R Z7753 u64 64),Z285⟩,⟨(R Z1278 u27 27),Z5016,(R Z1278 u27 27),(R Z1278 u27 27)⟩,⟨Z2242,(R (R Z6110 u16 16) u80 80),Z2242,Z2242⟩,⟨(R (R u62 (R Z3179 u61 61) 62) u64 64),(R Z6819 u88 88),(R (R u62 (R Z3179 u61 61) 62) u64 64),(R (R u62 (R Z3179 u61 61) 62) u64 64)⟩⟩,⟨⟨Z497,Z4346,Z497,Z497⟩,⟨(R u93 Z1484 93),(R Z5203 u20 20),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 (R u103 Z2419 103) 109),(R (R Z6298 u16 16) u80 80),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3463,(R Z7229 u88 88),Z3463,Z3463⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z4736 u8 8),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5433,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2588 49),Z6426,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3718,(R (R (R Z7431 u16 16) u80 80) u88 88),Z3718,Z3718⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3787,(R (R (R Z7453 u16 16) u80 80) u104 104),(R u1 Z12 1)⟩,⟨(R Z748 u16 16),(R (R Z4768 u8 8) u20 20),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1800,Z5515,Z1800,Z1800⟩,⟨Z2664,(R Z6470 u88 88),Z2664,Z2664⟩⟩,⟨⟨(R Z165 u20 20),(R Z4025 u8 8),(R Z7645 u88 88),(R Z165 u20 20)⟩,⟨Z1105,Z4917,Z1105,Z1105⟩,⟨(R u45 Z2084 45),Z6002,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u113 Z2927 113),(R Z6624 u104 104),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z334,Z4176,(R (R Z7807 u64 64) u104 104),Z334⟩,⟨Z1345,(R Z5078 u20 20),Z1345,Z1345⟩,⟨Z2273,Z6162,Z2273,Z2273⟩,⟨Z3320,(R Z6860 u104 104),Z3320,Z3320⟩⟩,⟨⟨(R u91 Z544 91),(R Z4443 u106 106),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u62 (R u29 Z1504 29) 62),(R Z5261 u106 106),(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R u49 Z2505 49),(R (R Z6330 u16 16) u80 80),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3547,(R (R Z7305 u16 16) u80 80),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3859,(R (R Z7471 u16 16) u80 80),(R u65 Z34 65)⟩,⟨(R Z904 u20 20),(R (R Z4793 u8 8) u20 20),(R Z904 u20 20),(R Z904 u20 20)⟩,⟨Z1830,Z5602,Z1830,Z1830⟩,⟨(R u62 Z2736 62),Z6508,(R u62 Z2736 62),(R u62 Z2736 62)⟩⟩,⟨⟨Z186,Z4064,(R (R Z7681 u64 64) u88 88),Z186⟩,⟨(R Z1147 u88 88),Z4952,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2189,Z6038,Z2189,Z2189⟩,⟨(R (R Z2996 u106 106) u124 124),Z6696,(R (R Z2996 u106 106) u124 124),(R (R Z2996 u106 106) u124 124)⟩⟩,⟨⟨(R (R (R Z404 u80 80) u88 88) u104 104),Z4231,(R (R (R Z404 u80 80) u88 88) u104 104),(R (R (R Z404 u80 80) u88 88) u104 104)⟩,⟨(R u91 Z1396 91),Z5110,(R u91 Z1396 91),(R u91 Z1396 91)⟩,⟨(R u109 Z2316 109),Z6206,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3355,Z6956,Z3355,Z3355⟩⟩,⟨⟨Z569,Z4532,Z569,Z569⟩,⟨(R u29 Z1556 29),(R (R Z5320 u20 20) u106 106),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨Z2522,Z6360,Z2522,Z2522⟩,⟨Z3632,(R (R Z7400 u16 16) u80 80),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3884,Z7494,(R u65 Z65 65)⟩,⟨(R Z959 u20 20),(R Z4821 u8 8),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1858,(R Z5733 u106 106),Z1858,Z1858⟩,⟨(R Z2810 u39 39),Z6552,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨Z255,Z4102,Z7738,Z255⟩,⟨(R Z1196 u88 88),Z4981,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2223,Z6074,Z2223,Z2223⟩,⟨(R u60 Z3061 60),(R (R Z6782 u16 16) u80 80),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨Z471,(R Z4295 u20 20),Z471,Z471⟩,⟨(R u91 Z1442 91),(R Z5172 u106 106),(R u91 Z1442 91),(R u91 Z1442 91)⟩,⟨(R u109 Z2359 109),(R Z6262 u104 104),(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3422,(R (R Z7189 u16 16) u80 80),Z3422,Z3422⟩⟩,⟨⟨Z606,(R Z4652 u106 106),Z606,Z606⟩,⟨Z1645,(R Z5377 u20 20),Z1645,Z1645⟩,⟨(R u113 Z2554 113),(R Z6398 u64 64),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3670,(R (R Z7418 u16 16) u80 80),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z3991 u8 8),Z7529,(R u1 Z103 1)⟩,⟨Z1035,(R Z4864 u8 8),Z1035,Z1035⟩,⟨(R (R u102 (R Z1973 u101 101) 102) u104 104),Z5968,(R (R u102 (R Z1973 u101 101) 102) u104 104),(R (R u102 (R Z1973 u101 101) 102) u104 104)⟩,⟨Z2853,Z6586,Z2853,Z2853⟩⟩,⟨⟨(R u102 Z289 102),Z4146,(R Z7771 u104 104),(R u102 Z289 102)⟩,⟨(R u93 (R u91 Z1292 91) 93),Z5042,(R u93 (R u91 Z1292 91) 93),(R u93 (R u91 Z1292 91) 93)⟩,⟨Z2246,Z6118,Z2246,Z2246⟩,⟨(R u62 (R Z3183 u61 61) 62),(R Z6826 u88 88),(R u62 (R Z3183 u61 61) 62),(R u62 (R Z3183 u61 61) 62)⟩⟩,⟨⟨(R Z507 u106 106),Z4370,(R Z507 u106 106),(R Z507 u106 106)⟩,⟨(R u93 Z1488 93),Z5212,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R Z2456 u64 64),(R (R (R Z6304 u16 16) u80 80) u88 88),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3489,(R Z7235 u88 88),Z3489,Z3489⟩⟩,⟨⟨Z671,(R Z4741 u8 8),Z671,Z671⟩,⟨(R Z1734 u38 38),Z5439,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2600,Z6436,Z2600,Z2600⟩,⟨Z3735,(R (R Z7435 u16 16) u80 80),Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3800,(R (R Z7457 u16 16) u80 80),(R u65 Z21 65)⟩,⟨(R Z773 u80 80),(R Z4773 u8 8),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1818,Z5536,Z1818,Z1818⟩,⟨(R Z2675 u124 124),(R Z6482 u88 88),(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨Z173,(R Z4030 u8 8),(R Z7657 u88 88),Z173⟩,⟨Z1114,Z4926,Z1114,Z1114⟩,⟨(R u109 Z2128 109),Z6012,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u62 (R u60 Z2947 60) 62),Z6640,(R u62 (R u60 Z2947 60) 62),(R u62 (R u60 Z2947 60) 62)⟩⟩,⟨⟨(R u103 Z341 103),Z4200,Z7818,(R u103 Z341 103)⟩,⟨Z1349,(R Z5084 u20 20),Z1349,Z1349⟩,⟨(R (R Z2289 u106 106) u124 124),(R (R Z6174 u16 16) u80 80),(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩,⟨Z3326,Z6870,Z3326,Z3326⟩⟩,⟨⟨(R u91 Z548 91),Z4448,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u29 Z1508 29),(R Z5270 u106 106),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u113 Z2509 113),(R (R Z6338 u16 16) u80 80),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3561,Z7309,Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3868,(R (R Z7476 u16 16) u80 80),(R u1 Z38 1)⟩,⟨Z920,(R Z4800 u8 8),Z920,Z920⟩,⟨Z1834,Z5612,Z1834,Z1834⟩,⟨(R u102 Z2763 102),Z6522,(R u102 Z2763 102),(R u102 Z2763 102)⟩⟩,⟨⟨Z190,Z4070,Z7694,Z190⟩,⟨Z1158,(R Z4959 u106 106),Z1158,Z1158⟩,⟨Z2199,Z6048,Z2199,Z2199⟩,⟨(R u63 (R u60 Z3000 60) 63),(R Z6710 u64 64),(R u63 (R u60 Z3000 60) 63),(R u63 (R u60 Z3000 60) 63)⟩⟩,⟨⟨(R u1 Z414 1),Z4240,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u91 Z1408 91),(R Z5120 u106 106),(R u91 Z1408 91),(R u91 Z1408 91)⟩,⟨(R u109 Z2321 109),Z6224,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3372,(R Z7035 u64 64),Z3372,Z3372⟩⟩,⟨⟨Z579,(R Z4563 u106 106),Z579,Z579⟩,⟨(R u63 (R u29 Z1569 29) 63),(R Z5336 u20 20),(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R u49 Z2526 49),Z6374,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3639,(R (R Z7404 u16 16) u80 80),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z3974 u8 8),(R Z7509 u88 88),(R u65 Z69 65)⟩,⟨(R u91 Z979 91),(R (R Z4831 u8 8) u106 106),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R Z1865 u104 104),Z5743,(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨Z2820,Z6560,Z2820,Z2820⟩⟩,⟨⟨(R (R Z271 u8 8) u38 38),Z4106,(R Z7742 u104 104),(R (R Z271 u8 8) u38 38)⟩,⟨Z1203,Z4987,Z1203,Z1203⟩,⟨Z2234,Z6084,Z2234,Z2234⟩,⟨(R u60 Z3068 60),(R (R Z6787 u16 16) u80 80),(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨Z477,Z4318,Z477,Z477⟩,⟨Z1450,Z5179,Z1450,Z1450⟩,⟨(R u63 (R u45 Z2385 45) 63),Z6278,(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,⟨Z3437,(R (R Z7195 u16 16) u80 80),Z3437,Z3437⟩⟩,⟨⟨(R Z613 u80 80),(R Z4659 u106 106),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R (R Z1656 u80 80) u88 88),(R Z5404 u20 20),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u113 Z2558 113),Z6410,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3706,(R (R (R Z7423 u16 16) u80 80) u88 88),Z3706,Z3706⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z3998 u8 8),Z7537,(R u65 Z117 65)⟩,⟨Z1039,(R Z4889 u8 8),Z1039,Z1039⟩,⟨(R (R u103 (R Z2024 u101 101) 103) u104 104),Z5976,(R (R u103 (R Z2024 u101 101) 103) u104 104),(R (R u103 (R Z2024 u101 101) 103) u104 104)⟩,⟨Z2867,Z6594,Z2867,Z2867⟩⟩,⟨⟨(R u102 Z293 102),Z4152,(R Z7781 u64 64),(R u102 Z293 102)⟩,⟨Z1309,Z5058,Z1309,Z1309⟩,⟨(R u60 Z2250 60),Z6134,(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),(R Z6840 u104 104),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨(R Z511 u106 106),Z4382,(R Z511 u106 106),(R Z511 u106 106)⟩,⟨(R u93 Z1492 93),Z5222,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R (R Z2460 u16 16) u64 64),(R (R Z6310 u16 16) u80 80),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3496,Z7259,Z3496,Z3496⟩⟩,⟨⟨(R Z695 u16 16),(R Z4747 u8 8),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u102 Z1750 102),Z5459,(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨(R u113 Z2605 113),Z6444,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3756,(R (R Z7441 u16 16) u80 80),Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3821,(R (R (R Z7461 u16 16) u80 80) u104 104),(R u65 Z25 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z4779 u8 8),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1822,(R Z5566 u106 106),Z1822,Z1822⟩,⟨(R Z2679 u124 124),(R (R Z6492 u64 64) u88 88),(R Z2679 u124 124),(R Z2679 u124 124)⟩⟩,⟨⟨Z177,(R Z4035 u8 8),(R (R Z7662 u88 88) u104 104),Z177⟩,⟨Z1138,Z4932,Z1138,Z1138⟩,⟨Z2152,Z6020,Z2152,Z2152⟩,⟨(R u62 (R u60 Z2958 60) 62),Z6658,(R u62 (R u60 Z2958 60) 62),(R u62 (R u60 Z2958 60) 62)⟩⟩,⟨⟨(R u103 Z345 103),Z4210,(R Z7841 u64 64),(R u103 Z345 103)⟩,⟨Z1356,Z5092,Z1356,Z1356⟩,⟨(R (R Z2294 u106 106) u124 124),(R Z6188 u88 88),(R (R Z2294 u106 106) u124 124),(R (R Z2294 u106 106) u124 124)⟩,⟨Z3331,(R Z6905 u88 88),Z3331,Z3331⟩⟩,⟨⟨(R u91 Z555 91),Z4454,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u93 Z1528 93),(R Z5292 u106 106),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2513 113),(R (R (R Z6345 u16 16) u64 64) u80 80),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3591,Z7314,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3876,(R (R Z7481 u16 16) u80 80),(R u1 Z42 1)⟩,⟨Z927,(R Z4807 u8 8),Z927,Z927⟩,⟨Z1838,(R Z5634 u106 106),Z1838,Z1838⟩,⟨Z2773,Z6534,Z2773,Z2773⟩⟩,⟨⟨Z194,Z4081,Z7720,Z194⟩,⟨Z1172,Z4966,Z1172,Z1172⟩,⟨Z2211,(R Z6056 u88 88),Z2211,Z2211⟩,⟨(R u63 Z3016 63),(R Z6756 u104 104),(R u63 Z3016 63),(R u63 Z3016 63)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4261 u20 20),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u91 Z1412 91),Z5138,(R u91 Z1412 91),(R u91 Z1412 91)⟩,⟨Z2329,Z6242,Z2329,Z2329⟩,⟨Z3382,(R (R Z7077 u16 16) u80 80),Z3382,Z3382⟩⟩,⟨⟨(R Z588 u16 16),Z4568,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u93 (R u91 Z1590 91) 93),(R Z5346 u20 20),(R u93 (R u91 Z1590 91) 93),(R u93 (R u91 Z1590 91) 93)⟩,⟨(R u49 Z2530 49),Z6382,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3645,(R (R Z7408 u16 16) u80 80),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z3979 u8 8),Z7515,(R u1 Z89 1)⟩,⟨Z1018,(R Z4849 u8 8),Z1018,Z1018⟩,⟨(R Z1870 u104 104),Z5775,(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨Z2840,(R Z6568 u64 64),Z2840,Z2840⟩⟩,⟨⟨(R u102 Z277 102),Z4123,(R (R Z7747 u64 64) u104 104),(R u102 Z277 102)⟩,⟨(R (R Z1224 u8 8) u20 20),Z5007,(R (R Z1224 u8 8) u20 20),(R (R Z1224 u8 8) u20 20)⟩,⟨Z2238,Z6092,Z2238,Z2238⟩,⟨(R (R u60 Z3075 60) u64 64),(R (R (R Z6792 u16 16) u64 64) u80 80),(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨Z486,Z4330,Z486,Z486⟩,⟨(R Z1465 u124 124),(R Z5197 u20 20),(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨(R u63 (R u45 Z2398 45) 63),Z6288,(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩,⟨Z3456,(R (R Z7200 u16 16) u80 80),Z3456,Z3456⟩⟩,⟨⟨(R Z617 u80 80),Z4680,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5421,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2578 49),(R Z6418 u104 104),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3712,(R (R (R Z7427 u16 16) u80 80) u88 88),Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4007 u8 8),Z7552,(R u65 Z127 65)⟩,⟨(R u93 Z1070 93),(R Z4905 u20 20),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u103 (R Z2029 u101 101) 103),Z5986,(R u103 (R Z2029 u101 101) 103),(R u103 (R Z2029 u101 101) 103)⟩,⟨(R (R Z2889 u88 88) u104 104),(R Z6604 u104 104),(R (R Z2889 u88 88) u104 104),(R (R Z2889 u88 88) u104 104)⟩⟩,⟨⟨Z317,Z4166,(R Z7797 u104 104),Z317⟩,⟨Z1317,Z5063,Z1317,Z1317⟩,⟨(R u60 Z2254 60),Z6144,(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨(R (R (R Z3312 u124 124) u126 126) u127 127),Z6846,(R (R (R Z3312 u124 124) u126 126) u127 127),(R (R (R Z3312 u124 124) u126 126) u127 127)⟩⟩,⟨⟨Z519,Z4425,Z519,Z519⟩,⟨(R u93 Z1496 93),Z5230,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R Z2482 u104 104),(R (R Z6316 u16 16) u80 80),(R Z2482 u104 104),(R Z2482 u104 104)⟩,⟨Z3505,Z7275,Z3505,Z3505⟩⟩,⟨⟨(R Z718 u80 80),(R Z4754 u8 8),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨Z1765,Z5469,Z1765,Z1765⟩,⟨(R u113 Z2615 113),(R Z6454 u88 88),(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3762,(R (R (R Z7445 u16 16) u80 80) u104 104),Z3762,Z3762⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3771,(R (R Z7450 u16 16) u80 80),(R u1 Z4 1)⟩,⟨Z724,(R Z4762 u8 8),Z724,Z724⟩,⟨(R u103 Z1796 103),Z5499,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u60 Z2645 60),(R (R Z6464 u88 88) u104 104),(R u60 Z2645 60),(R u60 Z2645 60)⟩⟩,⟨⟨(R (R Z162 u8 8) u20 20),(R (R Z4021 u8 8) u106 106),(R Z7640 u88 88),(R (R Z162 u8 8) u20 20)⟩,⟨Z1095,(R Z4914 u106 106),Z1095,Z1095⟩,⟨(R (R (R Z2054 u8 8) u38 38) u39 39),Z5996,(R (R (R Z2054 u8 8) u38 38) u39 39),(R (R (R Z2054 u8 8) u38 38) u39 39)⟩,⟨(R u49 Z2902 49),(R Z6616 u104 104),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z331,Z4172,(R Z7804 u104 104),Z331⟩,⟨Z1330,(R Z5073 u20 20),Z1330,Z1330⟩,⟨Z2260,Z6156,Z2260,Z2260⟩,⟨Z3317,Z6854,Z3317,Z3317⟩⟩,⟨⟨(R u91 Z541 91),Z4431,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u29 Z1501 29),Z5242,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u49 Z2490 49),(R (R Z6324 u16 16) u80 80),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3540,(R (R Z7298 u16 16) u80 80),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3830,(R (R (R Z7466 u16 16) u80 80) u104 104),(R u65 Z30 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R Z4788 u8 8) u20 20),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1827,Z5577,Z1827,Z1827⟩,⟨(R u113 Z2714 113),(R Z6502 u104 104),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z182,Z4056,(R Z7674 u88 88),Z182⟩,⟨(R Z1144 u88 88),(R (R Z4945 u20 20) u106 106),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2160,Z6030,Z2160,Z2160⟩,⟨(R (R (R Z2993 u106 106) u124 124) u126 126),Z6690,(R (R (R Z2993 u106 106) u124 124) u126 126),(R (R (R Z2993 u106 106) u124 124) u126 126)⟩⟩,⟨⟨(R (R Z401 u80 80) u104 104),(R Z4226 u106 106),(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨(R u91 Z1391 91),Z5104,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R (R u45 Z2312 45) u61 61),Z6198,(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,⟨Z3351,(R (R Z6943 u16 16) u80 80),Z3351,Z3351⟩⟩,⟨⟨Z565,(R Z4527 u106 106),Z565,Z565⟩,⟨(R Z1552 u126 126),Z5303,(R Z1552 u126 126),(R Z1552 u126 126)⟩,⟨(R u113 Z2518 113),(R Z6354 u88 88),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3618,(R Z7397 u64 64),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3881,(R (R (R Z7487 u16 16) u64 64) u80 80),(R u65 Z62 65)⟩,⟨Z936,(R Z4816 u8 8),Z936,Z936⟩,⟨Z1852,Z5711,Z1852,Z1852⟩,⟨(R u63 Z2796 63),Z6544,(R u63 Z2796 63),(R u63 Z2796 63)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4095 u106 106),Z7734,(R u65 Z232 65)⟩,⟨Z1193,Z4974,Z1193,Z1193⟩,⟨Z2219,Z6068,Z2219,Z2219⟩,⟨(R u60 Z3055 60),Z6773,(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨Z465,(R Z4292 u20 20),Z465,Z465⟩,⟨(R u60 Z1432 60),(R Z5150 u106 106),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u45 Z2336 45),Z6256,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3412,Z7088,Z3412,Z3412⟩⟩,⟨⟨Z600,(R Z4649 u106 106),Z600,Z600⟩,⟨(R (R Z1629 u16 16) u64 64),(R Z5368 u20 20),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u113 Z2551 113),Z6392,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3665,(R (R Z7413 u16 16) u80 80),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z3986 u8 8) u20 20),Z7524,(R u1 Z100 1)⟩,⟨Z1029,(R (R Z4861 u8 8) u106 106),Z1029,Z1029⟩,⟨(R u102 Z1970 102),Z5956,(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨Z2847,Z6578,Z2847,Z2847⟩⟩,⟨⟨(R u102 Z286 102),Z4134,Z7757,(R u102 Z286 102)⟩,⟨(R u93 (R u91 Z1281 91) 93),(R Z5036 u106 106),(R u93 (R u91 Z1281 91) 93),(R u93 (R u91 Z1281 91) 93)⟩,⟨Z2243,(R (R Z6112 u16 16) u80 80),Z2243,Z2243⟩,⟨(R (R u62 (R Z3180 u61 61) 62) u64 64),(R (R Z6821 u88 88) u104 104),(R (R u62 (R Z3180 u61 61) 62) u64 64),(R (R u62 (R Z3180 u61 61) 62) u64 64)⟩⟩,⟨⟨Z499,Z4348,Z499,Z499⟩,⟨(R u93 Z1485 93),(R Z5204 u20 20),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2421 109),(R (R Z6300 u16 16) u80 80),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3465,(R (R Z7230 u88 88) u104 104),Z3465,Z3465⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z4737 u8 8),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5436 u106 106),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2589 49),Z6428,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3719,(R (R (R Z7432 u16 16) u80 80) u88 88),Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3793,(R (R Z7454 u16 16) u80 80),(R u1 Z18 1)⟩,⟨Z750,(R Z4769 u8 8),Z750,Z750⟩,⟨(R u103 Z1808 103),Z5516,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z2667,(R Z6472 u88 88),Z2667,Z2667⟩⟩,⟨⟨(R (R Z166 u8 8) u20 20),(R Z4027 u8 8),(R Z7649 u88 88),(R (R Z166 u8 8) u20 20)⟩,⟨Z1107,(R Z4921 u20 20),Z1107,Z1107⟩,⟨Z2107,Z6004,Z2107,Z2107⟩,⟨(R u113 Z2933 113),Z6630,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u103 Z335 103),(R Z4190 u20 20),(R Z7808 u104 104),(R u103 Z335 103)⟩,⟨Z1346,(R (R Z5081 u20 20) u106 106),Z1346,Z1346⟩,⟨Z2275,Z6164,Z2275,Z2275⟩,⟨Z3321,(R Z6861 u104 104),Z3321,Z3321⟩⟩,⟨⟨Z545,(R Z4444 u106 106),Z545,Z545⟩,⟨(R u29 Z1505 29),Z5262,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2506 113),(R (R Z6332 u16 16) u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3553,(R (R (R Z7306 u16 16) u64 64) u80 80),Z3553,Z3553⟩⟩⟩,⟨⟨⟨Z35,Z3860,(R (R Z7472 u16 16) u80 80),Z35⟩,⟨(R Z905 u20 20),(R (R Z4794 u8 8) u20 20),(R Z905 u20 20),(R Z905 u20 20)⟩,⟨Z1831,Z5603,Z1831,Z1831⟩,⟨(R u62 Z2745 62),Z6516,(R u62 Z2745 62),(R u62 Z2745 62)⟩⟩,⟨⟨Z187,Z4066,(R Z7682 u88 88),Z187⟩,⟨Z1148,Z4953,Z1148,Z1148⟩,⟨Z2193,(R (R Z6042 u16 16) u80 80),Z2193,Z2193⟩,⟨(R (R Z2997 u106 106) u126 126),(R Z6698 u64 64),(R (R Z2997 u106 106) u126 126),(R (R Z2997 u106 106) u126 126)⟩⟩,⟨⟨(R (R (R Z405 u80 80) u88 88) u104 104),Z4232,(R (R (R Z405 u80 80) u88 88) u104 104),(R (R (R Z405 u80 80) u88 88) u104 104)⟩,⟨(R u91 Z1400 91),Z5111,(R u91 Z1400 91),(R u91 Z1400 91)⟩,⟨(R u109 Z2317 109),Z6210,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3357,(R Z6979 u88 88),Z3357,Z3357⟩⟩,⟨⟨Z573,Z4535,Z573,Z573⟩,⟨(R u63 (R u29 Z1557 29) 63),(R Z5322 u20 20),(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R u49 Z2523 49),Z6362,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3633,(R (R Z7401 u16 16) u80 80),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3885,(R Z7501 u88 88),(R u65 Z66 65)⟩,⟨(R (R Z960 u20 20) u27 27),(R Z4822 u8 8),(R (R Z960 u20 20) u27 27),(R (R Z960 u20 20) u27 27)⟩,⟨Z1859,(R Z5734 u106 106),Z1859,Z1859⟩,⟨(R u103 Z2816 103),Z6554,(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨Z264,Z4103,Z7739,Z264⟩,⟨(R Z1197 u88 88),(R Z4984 u106 106),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2224,Z6078,Z2224,Z2224⟩,⟨(R u60 Z3062 60),(R (R Z6783 u16 16) u80 80),(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨Z472,(R Z4298 u20 20),Z472,Z472⟩,⟨(R u91 Z1444 91),(R Z5173 u106 106),(R u91 Z1444 91),(R u91 Z1444 91)⟩,⟨(R u109 (R u102 Z2364 102) 109),Z6266,(R u109 (R u102 Z2364 102) 109),(R u109 (R u102 Z2364 102) 109)⟩,⟨Z3424,(R (R (R Z7190 u16 16) u80 80) u88 88),Z3424,Z3424⟩⟩,⟨⟨Z607,(R Z4655 u106 106),Z607,Z607⟩,⟨(R (R Z1653 u80 80) u88 88),(R Z5378 u20 20),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u113 Z2555 113),(R Z6402 u88 88),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3689,(R (R Z7419 u16 16) u80 80),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z3992 u8 8),Z7532,(R u1 Z104 1)⟩,⟨(R Z1036 u88 88),(R (R Z4883 u8 8) u106 106),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R (R u102 (R Z1974 u101 101) 102) u104 104),(R (R Z5970 u16 16) u80 80),(R (R u102 (R Z1974 u101 101) 102) u104 104),(R (R u102 (R Z1974 u101 101) 102) u104 104)⟩,⟨Z2856,Z6588,Z2856,Z2856⟩⟩,⟨⟨Z290,Z4147,(R Z7773 u104 104),Z290⟩,⟨(R u93 (R u91 Z1293 91) 93),Z5043,(R u93 (R u91 Z1293 91) 93),(R u93 (R u91 Z1293 91) 93)⟩,⟨Z2247,(R Z6122 u88 88),Z2247,Z2247⟩,⟨(R u63 Z3229 63),(R (R Z6828 u64 64) u88 88),(R u63 Z3229 63),(R u63 Z3229 63)⟩⟩,⟨⟨(R Z508 u106 106),Z4378,(R Z508 u106 106),(R Z508 u106 106)⟩,⟨(R u93 Z1489 93),(R Z5215 u106 106),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R Z2457 u16 16),(R (R Z6306 u16 16) u80 80),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3491,Z7245,Z3491,Z3491⟩⟩,⟨⟨(R Z692 u16 16),(R (R Z4744 u8 8) u106 106),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R Z1735 u38 38),Z5454,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u113 Z2602 113),Z6438,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3737,(R (R (R Z7436 u16 16) u80 80) u104 104),Z3737,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3813,(R (R Z7458 u16 16) u80 80),(R u65 Z22 65)⟩,⟨(R Z774 u80 80),(R Z4774 u8 8),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1819,Z5537,Z1819,Z1819⟩,⟨(R Z2676 u124 124),(R Z6484 u88 88),(R Z2676 u124 124),(R Z2676 u124 124)⟩⟩,⟨⟨Z174,(R Z4031 u8 8),(R (R Z7659 u64 64) u88 88),Z174⟩,⟨Z1116,Z4927,Z1116,Z1116⟩,⟨(R Z2133 u106 106),Z6014,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u62 Z2952 62),Z6644,(R u62 Z2952 62),(R u62 Z2952 62)⟩⟩,⟨⟨(R u103 Z342 103),Z4202,(R Z7831 u64 64),(R u103 Z342 103)⟩,⟨Z1353,Z5088,Z1353,Z1353⟩,⟨(R (R Z2291 u106 106) u124 124),Z6180,(R (R Z2291 u106 106) u124 124),(R (R Z2291 u106 106) u124 124)⟩,⟨Z3327,Z6871,Z3327,Z3327⟩⟩,⟨⟨(R u91 Z550 91),Z4449,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u62 (R u29 Z1509 29) 62),Z5271,(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R u113 Z2510 113),(R (R Z6340 u16 16) u80 80),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3564,Z7310,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3873,(R (R Z7477 u16 16) u80 80),(R u1 Z39 1)⟩,⟨Z921,(R Z4802 u8 8),Z921,Z921⟩,⟨Z1835,Z5613,Z1835,Z1835⟩,⟨Z2764,Z6524,Z2764,Z2764⟩⟩,⟨⟨Z191,Z4071,Z7702,Z191⟩,⟨Z1160,Z4960,Z1160,Z1160⟩,⟨Z2205,Z6050,Z2205,Z2205⟩,⟨(R u63 (R u60 Z3004 60) 63),(R (R Z6749 u16 16) u80 80),(R u63 (R u60 Z3004 60) 63),(R u63 (R u60 Z3004 60) 63)⟩⟩,⟨⟨(R u1 Z420 1),(R Z4254 u20 20),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u91 Z1409 91),Z5121,(R u91 Z1409 91),(R u91 Z1409 91)⟩,⟨(R u109 Z2323 109),Z6228,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3373,(R (R Z7068 u16 16) u80 80),Z3373,Z3373⟩⟩,⟨⟨Z580,(R Z4564 u106 106),Z580,Z580⟩,⟨(R u93 (R u91 Z1580 91) 93),(R Z5341 u20 20),(R u93 (R u91 Z1580 91) 93),(R u93 (R u91 Z1580 91) 93)⟩,⟨(R u49 Z2527 49),Z6376,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3641,(R (R Z7405 u16 16) u80 80),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z3975 u8 8),(R Z7510 u88 88),(R u65 Z70 65)⟩,⟨(R u91 Z980 91),(R Z4832 u8 8),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R Z1866 u104 104),(R Z5768 u106 106),(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R u103 Z2823 103),Z6562,(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨(R (R Z273 u8 8) u38 38),Z4107,(R Z7743 u104 104),(R (R Z273 u8 8) u38 38)⟩,⟨Z1205,Z5002,Z1205,Z1205⟩,⟨Z2235,Z6086,Z2235,Z2235⟩,⟨(R u60 Z3072 60),(R (R Z6788 u16 16) u80 80),(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨Z478,Z4320,Z478,Z478⟩,⟨Z1451,Z5183,Z1451,Z1451⟩,⟨(R u45 Z2386 45),Z6282,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3451,(R (R Z7197 u16 16) u80 80),Z3451,Z3451⟩⟩,⟨⟨(R Z614 u80 80),(R Z4660 u106 106),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R (R Z1657 u80 80) u88 88),(R Z5408 u20 20),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨Z2575,Z6412,Z2575,Z2575⟩,⟨Z3707,(R (R (R Z7424 u16 16) u80 80) u88 88),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z3999 u8 8),(R Z7538 u64 64),(R u65 Z118 65)⟩,⟨(R Z1040 u88 88),(R Z4890 u8 8),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R (R u103 (R Z2025 u101 101) 103) u104 104),Z5978,(R (R u103 (R Z2025 u101 101) 103) u104 104),(R (R u103 (R Z2025 u101 101) 103) u104 104)⟩,⟨Z2868,Z6596,Z2868,Z2868⟩⟩,⟨⟨Z294,(R Z4162 u106 106),Z7782,Z294⟩,⟨Z1310,Z5059,Z1310,Z1310⟩,⟨Z2251,(R Z6138 u104 104),Z2251,Z2251⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),Z6841,(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨Z512,Z4402,Z512,Z512⟩,⟨(R u93 Z1493 93),Z5224,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R (R Z2461 u16 16) u64 64),(R (R Z6312 u16 16) u80 80),(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,⟨Z3498,Z7262,Z3498,Z3498⟩⟩,⟨⟨Z696,(R Z4751 u8 8),Z696,Z696⟩,⟨(R u102 Z1751 102),(R Z5466 u106 106),(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨(R u113 Z2612 113),(R Z6446 u64 64),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3758,(R (R Z7442 u16 16) u80 80),Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3823,(R (R (R Z7462 u16 16) u80 80) u104 104),(R u65 Z26 65)⟩,⟨(R u49 (R u1 Z849 1) 49),(R Z4780 u8 8),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1823,(R Z5567 u106 106),Z1823,Z1823⟩,⟨(R Z2680 u124 124),Z6494,(R Z2680 u124 124),(R Z2680 u124 124)⟩⟩,⟨⟨Z178,(R Z4036 u8 8),(R (R Z7663 u88 88) u104 104),Z178⟩,⟨Z1139,Z4933,Z1139,Z1139⟩,⟨Z2156,Z6022,Z2156,Z2156⟩,⟨(R u62 (R u60 Z2959 60) 62),Z6660,(R u62 (R u60 Z2959 60) 62),(R u62 (R u60 Z2959 60) 62)⟩⟩,⟨⟨(R u103 Z346 103),Z4211,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1357,(R Z5095 u106 106),Z1357,Z1357⟩,⟨(R u45 Z2297 45),Z6190,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3333,Z6918,Z3333,Z3333⟩⟩,⟨⟨Z556,Z4513,Z556,Z556⟩,⟨(R u93 Z1529 93),(R Z5293 u106 106),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u113 Z2514 113),(R (R (R Z6346 u16 16) u64 64) u80 80),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3613,Z7316,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3877,(R (R (R Z7482 u16 16) u64 64) u80 80),(R u1 Z43 1)⟩,⟨Z930,(R Z4808 u8 8),Z930,Z930⟩,⟨Z1839,Z5638,Z1839,Z1839⟩,⟨(R u102 Z2776 102),Z6536,(R u102 Z2776 102),(R u102 Z2776 102)⟩⟩,⟨⟨(R u1 Z195 1),Z4083,(R Z7722 u64 64),(R u1 Z195 1)⟩,⟨Z1186,Z4968,Z1186,Z1186⟩,⟨Z2212,Z6058,Z2212,Z2212⟩,⟨(R u91 Z3041 91),Z6758,(R u91 Z3041 91),(R u91 Z3041 91)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4262 u20 20),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1413,(R Z5141 u106 106),Z1413,Z1413⟩,⟨(R u45 Z2330 45),Z6244,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3384,(R (R Z7078 u16 16) u80 80),Z3384,Z3384⟩⟩,⟨⟨(R Z591 u16 16),Z4569,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u93 (R u91 Z1591 91) 93),(R Z5347 u20 20),(R u93 (R u91 Z1591 91) 93),(R u93 (R u91 Z1591 91) 93)⟩,⟨(R u49 Z2531 49),Z6384,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3647,(R (R Z7409 u16 16) u80 80),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z3980 u8 8),Z7516,(R u1 Z90 1)⟩,⟨Z1019,(R (R Z4852 u8 8) u106 106),Z1019,Z1019⟩,⟨(R (R Z1894 u38 38) u39 39),(R Z5838 u106 106),(R (R Z1894 u38 38) u39 39),(R (R Z1894 u38 38) u39 39)⟩,⟨Z2841,(R Z6570 u104 104),Z2841,Z2841⟩⟩,⟨⟨Z281,Z4124,Z7748,Z281⟩,⟨(R (R Z1226 u8 8) u20 20),Z5008,(R (R Z1226 u8 8) u20 20),(R (R Z1226 u8 8) u20 20)⟩,⟨Z2239,Z6094,Z2239,Z2239⟩,⟨(R (R u60 Z3078 60) u64 64),Z6797,(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩,⟨⟨Z488,Z4332,Z488,Z488⟩,⟨(R u29 Z1468 29),(R Z5198 u20 20),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2409 109),(R Z6290 u64 64),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3458,(R (R (R Z7201 u16 16) u64 64) u80 80),Z3458,Z3458⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z4733 u8 8),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5426,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2579 49),(R Z6420 u104 104),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3713,(R (R (R Z7428 u16 16) u80 80) u88 88),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4009 u8 8),(R Z7565 u64 64),(R u65 Z128 65)⟩,⟨(R u93 Z1076 93),Z4906,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z2047,Z5988,Z2047,Z2047⟩,⟨(R (R Z2890 u88 88) u104 104),(R Z6606 u104 104),(R (R Z2890 u88 88) u104 104),(R (R Z2890 u88 88) u104 104)⟩⟩,⟨⟨(R (R Z323 u8 8) u39 39),Z4167,(R Z7798 u104 104),(R (R Z323 u8 8) u39 39)⟩,⟨Z1321,(R Z5066 u106 106),Z1321,Z1321⟩,⟨Z2255,Z6146,Z2255,Z2255⟩,⟨(R (R (R Z3313 u124 124) u126 126) u127 127),(R Z6848 u104 104),(R (R (R Z3313 u124 124) u126 126) u127 127),(R (R (R Z3313 u124 124) u126 126) u127 127)⟩⟩,⟨⟨Z525,Z4426,Z525,Z525⟩,⟨(R u93 Z1497 93),Z5236,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R (R Z2483 u80 80) u104 104),(R (R (R Z6318 u16 16) u80 80) u104 104),(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩,⟨Z3506,Z7280,Z3506,Z3506⟩⟩,⟨⟨(R Z719 u80 80),(R Z4755 u8 8),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R Z1786 u39 39),(R Z5488 u106 106),(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u113 Z2616 113),(R Z6456 u88 88),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3763,(R (R Z7446 u16 16) u80 80),Z3763,Z3763⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3773,(R (R Z7451 u16 16) u80 80),(R u1 Z6 1)⟩,⟨(R Z746 u16 16),(R Z4763 u8 8),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u103 Z1797 103),Z5510,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R Z2651 u20 20),(R Z6466 u88 88),(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨(R Z163 u8 8),(R (R Z4023 u8 8) u106 106),(R (R Z7642 u64 64) u88 88),(R Z163 u8 8)⟩,⟨Z1098,Z4915,Z1098,Z1098⟩,⟨(R (R Z2055 u8 8) u39 39),(R Z5998 u104 104),(R (R Z2055 u8 8) u39 39),(R (R Z2055 u8 8) u39 39)⟩,⟨(R u49 Z2908 49),(R Z6618 u104 104),(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨Z332,Z4174,(R Z7805 u104 104),Z332⟩,⟨Z1333,(R Z5075 u20 20),Z1333,Z1333⟩,⟨(R u60 Z2261 60),Z6158,(R u60 Z2261 60),(R u60 Z2261 60)⟩,⟨Z3318,(R Z6856 u104 104),Z3318,Z3318⟩⟩,⟨⟨Z542,(R Z4441 u106 106),Z542,Z542⟩,⟨(R u29 Z1502 29),Z5243,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u49 Z2491 49),(R (R Z6326 u16 16) u80 80),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3545,(R (R Z7300 u16 16) u80 80),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3854,(R (R (R (R Z7467 u16 16) u64 64) u80 80) u104 104),(R u65 Z31 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R Z4789 u8 8) u20 20),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1828,Z5598,Z1828,Z1828⟩,⟨(R u113 Z2720 113),(R Z6504 u104 104),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z184,(R Z4058 u20 20),(R (R Z7677 u64 64) u88 88),Z184⟩,⟨(R Z1145 u88 88),(R Z4946 u20 20),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z2161,Z6034,Z2161,Z2161⟩,⟨(R (R Z2994 u124 124) u126 126),Z6692,(R (R Z2994 u124 124) u126 126),(R (R Z2994 u124 124) u126 126)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),(R Z4227 u106 106),(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨(R u91 Z1394 91),(R Z5108 u106 106),(R u91 Z1394 91),(R u91 Z1394 91)⟩,⟨(R u109 Z2313 109),Z6200,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3352,(R (R Z6944 u16 16) u80 80),Z3352,Z3352⟩⟩,⟨⟨Z567,(R Z4528 u106 106),Z567,Z567⟩,⟨Z1553,(R Z5313 u20 20),Z1553,Z1553⟩,⟨(R u113 Z2519 113),(R Z6356 u88 88),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3619,(R (R Z7398 u16 16) u80 80),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3882,(R (R (R Z7488 u16 16) u64 64) u80 80),(R u65 Z63 65)⟩,⟨(R (R Z957 u20 20) u27 27),(R (R Z4819 u8 8) u106 106),(R (R Z957 u20 20) u27 27),(R (R Z957 u20 20) u27 27)⟩,⟨Z1853,Z5712,Z1853,Z1853⟩,⟨(R u63 Z2802 63),Z6546,(R u63 Z2802 63),(R u63 Z2802 63)⟩⟩,⟨⟨(R Z244 u101 101),(R Z4096 u106 106),Z7735,(R Z244 u101 101)⟩,⟨Z1194,Z4975,Z1194,Z1194⟩,⟨Z2220,(R Z6070 u104 104),Z2220,Z2220⟩,⟨(R u60 Z3056 60),(R (R Z6779 u16 16) u80 80),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨Z466,(R Z4293 u20 20),Z466,Z466⟩,⟨(R u91 Z1440 91),Z5151,(R u91 Z1440 91),(R u91 Z1440 91)⟩,⟨(R u62 (R u45 Z2339 45) 62),Z6258,(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩,⟨Z3417,Z7164,Z3417,Z3417⟩⟩,⟨⟨Z601,(R Z4650 u106 106),Z601,Z601⟩,⟨(R (R Z1630 u16 16) u64 64),(R (R Z5375 u20 20) u106 106),(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R u113 Z2552 113),Z6394,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3666,(R (R Z7414 u16 16) u80 80),Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z3988 u8 8) u20 20),Z7525,(R u1 Z101 1)⟩,⟨Z1030,(R Z4862 u8 8),Z1030,Z1030⟩,⟨(R (R u102 (R Z1971 u101 101) 102) u104 104),Z5958,(R (R u102 (R Z1971 u101 101) 102) u104 104),(R (R u102 (R Z1971 u101 101) 102) u104 104)⟩,⟨Z2850,Z6580,Z2850,Z2850⟩⟩,⟨⟨Z287,Z4136,Z7760,Z287⟩,⟨(R u93 Z1286 93),(R Z5037 u106 106),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2244,Z6114,Z2244,Z2244⟩,⟨(R (R u62 (R Z3181 u61 61) 62) u64 64),(R Z6823 u88 88),(R (R u62 (R Z3181 u61 61) 62) u64 64),(R (R u62 (R Z3181 u61 61) 62) u64 64)⟩⟩,⟨⟨Z502,Z4350,Z502,Z502⟩,⟨(R u93 Z1486 93),Z5209,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 (R u103 Z2423 103) 109),(R (R (R Z6301 u16 16) u80 80) u88 88),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨Z3467,(R Z7232 u88 88),Z3467,Z3467⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4738 u8 8),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1712,Z5437,Z1712,Z1712⟩,⟨(R u49 Z2590 49),Z6432,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3722,(R (R (R (R Z7433 u16 16) u64 64) u80 80) u88 88),Z3722,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3794,(R (R Z7455 u16 16) u80 80),(R u65 Z19 65)⟩,⟨(R Z771 u80 80),(R Z4770 u8 8),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u103 Z1809 103),Z5532,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨Z2670,(R Z6476 u88 88),Z2670,Z2670⟩⟩,⟨⟨(R (R Z167 u8 8) u20 20),(R Z4028 u8 8),(R (R Z7651 u64 64) u88 88),(R (R Z167 u8 8) u20 20)⟩,⟨Z1108,Z4923,Z1108,Z1108⟩,⟨(R u109 Z2121 109),Z6006,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2942,Z6636,Z2942,Z2942⟩⟩,⟨⟨(R u103 Z336 103),Z4194,(R Z7809 u104 104),(R u103 Z336 103)⟩,⟨Z1347,(R Z5082 u20 20),Z1347,Z1347⟩,⟨Z2277,(R Z6166 u64 64),Z2277,Z2277⟩,⟨Z3323,Z6864,Z3323,Z3323⟩⟩,⟨⟨(R u91 Z546 91),Z4445,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u29 Z1506 29),Z5263,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u113 Z2507 113),(R (R Z6334 u16 16) u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3559,Z7307,Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3861,(R (R (R Z7473 u16 16) u64 64) u80 80),(R u1 Z36 1)⟩,⟨(R Z906 u20 20),(R (R Z4795 u8 8) u20 20),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1832,Z5604,Z1832,Z1832⟩,⟨(R u62 Z2749 62),Z6518,(R u62 Z2749 62),(R u62 Z2749 62)⟩⟩,⟨⟨Z188,Z4067,(R (R Z7686 u64 64) u88 88),Z188⟩,⟨Z1154,Z4955,Z1154,Z1154⟩,⟨Z2197,(R (R Z6044 u16 16) u80 80),Z2197,Z2197⟩,⟨(R (R (R Z2998 u106 106) u124 124) u126 126),Z6704,(R (R (R Z2998 u106 106) u124 124) u126 126),(R (R (R Z2998 u106 106) u124 124) u126 126)⟩⟩,⟨⟨Z406,Z4235,Z406,Z406⟩,⟨(R u91 Z1406 91),Z5116,(R u91 Z1406 91),(R u91 Z1406 91)⟩,⟨(R u109 Z2318 109),Z6216,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3359,Z6989,Z3359,Z3359⟩⟩,⟨⟨Z574,Z4538,Z574,Z574⟩,⟨(R u29 Z1567 29),(R Z5330 u20 20),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2524 49),Z6366,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3635,(R (R Z7402 u16 16) u80 80),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3886,(R Z7502 u88 88),(R u65 Z67 65)⟩,⟨(R u91 Z967 91),(R Z4827 u8 8),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1860,Z5738,Z1860,Z1860⟩,⟨Z2817,Z6556,Z2817,Z2817⟩⟩,⟨⟨(R Z268 u8 8),Z4104,(R Z7740 u64 64),(R Z268 u8 8)⟩,⟨(R Z1198 u88 88),Z4985,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2225,Z6080,Z2225,Z2225⟩,⟨(R u60 Z3066 60),(R (R Z6784 u16 16) u80 80),(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨Z475,Z4314,Z475,Z475⟩,⟨(R u91 Z1445 91),(R Z5174 u106 106),(R u91 Z1445 91),(R u91 Z1445 91)⟩,⟨Z2382,Z6270,Z2382,Z2382⟩,⟨Z3427,(R (R Z7193 u16 16) u80 80),Z3427,Z3427⟩⟩,⟨⟨Z611,(R Z4656 u106 106),Z611,Z611⟩,⟨(R Z1654 u88 88),(R (R Z5399 u20 20) u106 106),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2556 113),(R Z6404 u88 88),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3690,(R (R Z7421 u16 16) u80 80),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z3994 u8 8),Z7533,(R u65 Z115 65)⟩,⟨(R Z1037 u88 88),(R (R Z4884 u8 8) u106 106),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R u103 Z2021 103),(R (R Z5972 u16 16) u80 80),(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨Z2859,Z6590,Z2859,Z2859⟩⟩,⟨⟨(R u102 Z291 102),Z4150,(R Z7774 u104 104),(R u102 Z291 102)⟩,⟨(R u93 Z1299 93),Z5047,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u60 Z2248 60),Z6130,(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),Z6830,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R Z509 u106 106),Z4379,(R Z509 u106 106),(R Z509 u106 106)⟩,⟨(R u93 Z1490 93),Z5216,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R Z6308 u16 16) u80 80),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3493,Z7254,Z3493,Z3493⟩⟩,⟨⟨(R Z693 u16 16),(R Z4745 u8 8),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1736,(R Z5457 u106 106),Z1736,Z1736⟩,⟨(R u113 Z2603 113),Z6440,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3739,(R (R Z7439 u16 16) u80 80),Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3818,(R (R Z7459 u16 16) u80 80),(R u65 Z23 65)⟩,⟨Z776,(R (R Z4777 u8 8) u106 106),Z776,Z776⟩,⟨Z1820,Z5545,Z1820,Z1820⟩,⟨Z2677,(R Z6488 u88 88),Z2677,Z2677⟩⟩,⟨⟨Z175,(R Z4032 u8 8),(R (R Z7660 u88 88) u104 104),Z175⟩,⟨Z1117,(R Z4930 u106 106),Z1117,Z1117⟩,⟨Z2150,Z6016,Z2150,Z2150⟩,⟨(R u62 Z2953 62),Z6648,(R u62 Z2953 62),(R u62 Z2953 62)⟩⟩,⟨⟨Z343,Z4203,Z7833,Z343⟩,⟨Z1354,Z5089,Z1354,Z1354⟩,⟨(R (R Z2292 u106 106) u124 124),Z6182,(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,⟨Z3328,Z6872,Z3328,Z3328⟩⟩,⟨⟨Z551,Z4450,Z551,Z551⟩,⟨(R u62 (R u29 Z1510 29) 62),Z5272,(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R u113 Z2511 113),(R (R Z6342 u16 16) u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3566,Z7311,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3874,(R (R (R Z7478 u16 16) u64 64) u80 80),(R u1 Z40 1)⟩,⟨Z923,(R Z4803 u8 8),Z923,Z923⟩,⟨Z1836,(R Z5632 u106 106),Z1836,Z1836⟩,⟨(R u102 Z2770 102),Z6528,(R u102 Z2770 102),(R u102 Z2770 102)⟩⟩,⟨⟨Z192,Z4078,(R Z7709 u104 104),Z192⟩,⟨Z1164,Z4961,Z1164,Z1164⟩,⟨Z2209,Z6052,Z2209,Z2209⟩,⟨(R u63 (R u60 Z3005 60) 63),(R Z6752 u88 88),(R u63 (R u60 Z3005 60) 63),(R u63 (R u60 Z3005 60) 63)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4256 u20 20),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u91 Z1410 91),Z5122,(R u91 Z1410 91),(R u91 Z1410 91)⟩,⟨(R u109 Z2324 109),(R (R Z6236 u16 16) u80 80),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3375,(R (R (R Z7070 u16 16) u80 80) u88 88),Z3375,Z3375⟩⟩,⟨⟨Z581,Z4565,Z581,Z581⟩,⟨(R u93 Z1581 93),(R Z5342 u20 20),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2528 49),Z6378,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3642,(R (R Z7406 u16 16) u80 80),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z3976 u8 8),(R (R Z7511 u64 64) u88 88),(R u65 Z71 65)⟩,⟨Z985,(R Z4833 u8 8),Z985,Z985⟩,⟨(R Z1867 u104 104),(R Z5769 u106 106),(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R u103 Z2832 103),Z6564,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨Z275,Z4108,(R Z7745 u104 104),Z275⟩,⟨Z1210,(R Z5005 u106 106),Z1210,Z1210⟩,⟨Z2236,Z6088,Z2236,Z2236⟩,⟨(R (R u60 Z3073 60) u64 64),(R (R Z6790 u16 16) u80 80),(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩⟩,⟨⟨Z479,Z4326,Z479,Z479⟩,⟨Z1453,(R Z5194 u20 20),Z1453,Z1453⟩,⟨(R u63 (R u45 Z2394 45) 63),Z6284,(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩,⟨Z3452,(R (R Z7198 u16 16) u80 80),Z3452,Z3452⟩⟩,⟨⟨Z615,Z4675,Z615,Z615⟩,⟨(R (R Z1658 u80 80) u88 88),Z5418,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u49 Z2576 49),Z6414,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3708,(R (R (R Z7425 u16 16) u80 80) u88 88),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4000 u8 8),Z7546,(R u65 Z125 65)⟩,⟨(R Z1041 u88 88),(R Z4894 u8 8),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R (R u103 (R Z2026 u101 101) 103) u104 104),Z5980,(R (R u103 (R Z2026 u101 101) 103) u104 104),(R (R u103 (R Z2026 u101 101) 103) u104 104)⟩,⟨Z2871,(R Z6598 u64 64),Z2871,Z2871⟩⟩,⟨⟨Z300,(R Z4163 u106 106),Z7784,Z300⟩,⟨Z1315,Z5060,Z1315,Z1315⟩,⟨(R u60 Z2252 60),(R Z6140 u104 104),(R u60 Z2252 60),(R u60 Z2252 60)⟩,⟨Z3310,Z6843,Z3310,Z3310⟩⟩,⟨⟨Z513,Z4403,Z513,Z513⟩,⟨(R u93 Z1494 93),Z5225,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨Z2467,(R (R Z6313 u16 16) u80 80),Z2467,Z2467⟩,⟨Z3500,(R Z7266 u104 104),Z3500,Z3500⟩⟩,⟨⟨Z714,(R (R Z4752 u8 8) u20 20),Z714,Z714⟩,⟨(R u102 Z1757 102),Z5467,(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R u113 Z2613 113),(R Z6448 u64 64),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3759,(R (R (R Z7443 u16 16) u64 64) u80 80),Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3824,(R (R (R Z7463 u16 16) u80 80) u104 104),(R u65 Z27 65)⟩,⟨(R u49 (R u1 Z850 1) 49),(R (R Z4784 u8 8) u20 20),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1824,(R Z5568 u106 106),Z1824,Z1824⟩,⟨(R u49 Z2682 49),Z6496,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z179,Z4050,(R (R (R Z7666 u64 64) u88 88) u104 104),Z179⟩,⟨Z1140,(R Z4939 u20 20),Z1140,Z1140⟩,⟨Z2157,Z6024,Z2157,Z2157⟩,⟨(R u60 Z2962 60),Z6664,(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨Z347,Z4212,Z347,Z347⟩,⟨Z1358,Z5096,Z1358,Z1358⟩,⟨(R u45 Z2298 45),Z6192,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3335,(R (R Z6932 u16 16) u80 80),Z3335,Z3335⟩⟩,⟨⟨(R u91 Z557 91),Z4515,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u93 Z1531 93),(R Z5294 u106 106),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2515 113),(R (R (R Z6348 u16 16) u64 64) u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3614,(R (R Z7342 u64 64) u88 88),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3878,(R (R Z7484 u16 16) u80 80),(R u1 Z44 1)⟩,⟨Z932,(R Z4809 u8 8),Z932,Z932⟩,⟨Z1846,Z5639,Z1846,Z1846⟩,⟨(R u102 Z2779 102),(R Z6538 u104 104),(R u102 Z2779 102),(R u102 Z2779 102)⟩⟩,⟨⟨(R u1 Z207 1),Z4084,(R Z7729 u64 64),(R u1 Z207 1)⟩,⟨Z1187,Z4969,Z1187,Z1187⟩,⟨Z2215,Z6060,Z2215,Z2215⟩,⟨(R u91 Z3045 91),Z6769,(R u91 Z3045 91),(R u91 Z3045 91)⟩⟩,⟨⟨Z455,(R Z4263 u20 20),Z455,Z455⟩,⟨Z1425,Z5142,Z1425,Z1425⟩,⟨(R u62 (R u45 Z2332 45) 62),(R Z6246 u88 88),(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,⟨Z3385,(R (R Z7080 u16 16) u80 80),Z3385,Z3385⟩⟩,⟨⟨Z593,Z4571,Z593,Z593⟩,⟨(R u93 Z1593 93),(R Z5363 u20 20),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2532 49),Z6386,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3649,(R (R (R Z7410 u16 16) u64 64) u80 80),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z3982 u8 8),Z7519,(R u1 Z91 1)⟩,⟨Z1023,(R Z4853 u8 8),Z1023,Z1023⟩,⟨(R u102 Z1967 102),(R Z5839 u106 106),(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨Z2843,(R Z6572 u104 104),Z2843,Z2843⟩⟩,⟨⟨(R u102 Z282 102),(R Z4126 u20 20),Z7749,(R u102 Z282 102)⟩,⟨(R (R Z1227 u8 8) u20 20),(R Z5014 u106 106),(R (R Z1227 u8 8) u20 20),(R (R Z1227 u8 8) u20 20)⟩,⟨Z2240,Z6096,Z2240,Z2240⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6812,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z491,(R Z4341 u106 106),Z491,Z491⟩,⟨(R u29 Z1475 29),(R (R Z5201 u20 20) u106 106),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u109 (R u103 Z2410 103) 109),(R (R Z6294 u16 16) u80 80),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3460,(R Z7203 u88 88),Z3460,Z3460⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z4734 u8 8),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5427,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2586 49),Z6422,(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3715,(R (R (R Z7429 u16 16) u80 80) u88 88),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4010 u8 8),(R Z7587 u64 64),(R u65 Z129 65)⟩,⟨(R u93 Z1077 93),Z4907,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R (R Z2051 u38 38) u39 39),Z5990,(R (R Z2051 u38 38) u39 39),(R (R Z2051 u38 38) u39 39)⟩,⟨(R (R Z2891 u88 88) u104 104),(R Z6608 u104 104),(R (R Z2891 u88 88) u104 104),(R (R Z2891 u88 88) u104 104)⟩⟩,⟨⟨Z328,Z4168,(R Z7799 u104 104),Z328⟩,⟨Z1322,Z5067,Z1322,Z1322⟩,⟨(R u60 Z2256 60),Z6148,(R u60 Z2256 60),(R u60 Z2256 60)⟩,⟨(R (R Z3314 u126 126) u127 127),Z6849,(R (R Z3314 u126 126) u127 127),(R (R Z3314 u126 126) u127 127)⟩⟩,⟨⟨Z530,Z4427,Z530,Z530⟩,⟨(R u93 Z1498 93),Z5237,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R (R Z2485 u80 80) u104 104),(R (R (R Z6320 u16 16) u80 80) u104 104),(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,⟨Z3527,(R Z7291 u64 64),Z3527,Z3527⟩⟩,⟨⟨(R Z720 u80 80),(R Z4757 u8 8),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R Z1787 u39 39),(R Z5489 u106 106),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u113 Z2617 113),(R Z6458 u88 88),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3764,(R (R Z7447 u16 16) u80 80),Z3764,Z3764⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3774,(R (R (R Z7452 u16 16) u64 64) u80 80),(R u1 Z8 1)⟩,⟨(R Z747 u16 16),(R Z4764 u8 8),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u103 Z1798 103),(R Z5514 u106 106),(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨Z2661,(R Z6468 u88 88),Z2661,Z2661⟩⟩,⟨⟨(R (R Z164 u8 8) u20 20),(R (R Z4024 u8 8) u106 106),(R (R Z7644 u88 88) u104 104),(R (R Z164 u8 8) u20 20)⟩,⟨Z1101,Z4916,Z1101,Z1101⟩,⟨Z2083,(R Z6000 u104 104),Z2083,Z2083⟩,⟨(R u113 Z2921 113),(R Z6620 u104 104),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u103 Z333 103),Z4175,(R Z7806 u104 104),(R u103 Z333 103)⟩,⟨Z1344,(R Z5077 u20 20),Z1344,Z1344⟩,⟨(R u60 Z2262 60),Z6160,(R u60 Z2262 60),(R u60 Z2262 60)⟩,⟨Z3319,(R Z6858 u104 104),Z3319,Z3319⟩⟩,⟨⟨Z543,(R Z4442 u106 106),Z543,Z543⟩,⟨(R u29 Z1503 29),Z5258,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u49 Z2495 49),(R (R Z6328 u16 16) u80 80),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3546,(R (R Z7302 u16 16) u80 80),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3858,(R (R Z7468 u16 16) u80 80),(R u65 Z32 65)⟩,⟨Z883,(R (R (R Z4792 u8 8) u20 20) u106 106),Z883,Z883⟩,⟨Z1829,(R Z5601 u106 106),Z1829,Z1829⟩,⟨Z2734,Z6506,Z2734,Z2734⟩⟩,⟨⟨Z185,Z4062,(R Z7679 u88 88),Z185⟩,⟨Z1146,(R Z4947 u20 20),Z1146,Z1146⟩,⟨Z2162,Z6036,Z2162,Z2162⟩,⟨(R (R (R Z2995 u106 106) u124 124) u126 126),Z6694,(R (R (R Z2995 u106 106) u124 124) u126 126),(R (R (R Z2995 u106 106) u124 124) u126 126)⟩⟩,⟨⟨(R (R (R Z403 u80 80) u88 88) u104 104),(R Z4228 u106 106),(R (R (R Z403 u80 80) u88 88) u104 104),(R (R (R Z403 u80 80) u88 88) u104 104)⟩,⟨(R u91 Z1395 91),Z5109,(R u91 Z1395 91),(R u91 Z1395 91)⟩,⟨(R u109 Z2314 109),(R Z6202 u104 104),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3353,(R Z6951 u104 104),Z3353,Z3353⟩⟩,⟨⟨Z568,Z4531,Z568,Z568⟩,⟨(R u29 Z1555 29),(R Z5317 u20 20),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2521 113),Z6358,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3620,(R (R (R Z7399 u16 16) u80 80) u88 88),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3883,Z7490,(R u65 Z64 65)⟩,⟨(R (R Z958 u20 20) u27 27),(R Z4820 u8 8),(R (R Z958 u20 20) u27 27),(R (R Z958 u20 20) u27 27)⟩,⟨Z1854,(R Z5732 u106 106),Z1854,Z1854⟩,⟨(R u63 Z2805 63),Z6548,(R u63 Z2805 63),(R u63 Z2805 63)⟩⟩,⟨⟨Z247,Z4099,Z7736,Z247⟩,⟨(R Z1195 u88 88),Z4980,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2222,(R Z6072 u104 104),Z2222,Z2222⟩,⟨(R u60 Z3060 60),(R (R (R Z6781 u16 16) u80 80) u88 88),(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨Z470,(R Z4294 u20 20),Z470,Z470⟩,⟨(R u91 Z1441 91),Z5152,(R u91 Z1441 91),(R u91 Z1441 91)⟩,⟨(R u109 (R u102 Z2357 102) 109),Z6260,(R u109 (R u102 Z2357 102) 109),(R u109 (R u102 Z2357 102) 109)⟩,⟨Z3418,(R (R Z7188 u16 16) u80 80),Z3418,Z3418⟩⟩,⟨⟨Z605,(R Z4651 u106 106),Z605,Z605⟩,⟨Z1639,(R Z5376 u20 20),Z1639,Z1639⟩,⟨(R u113 Z2553 113),Z6396,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3668,(R (R (R Z7415 u16 16) u80 80) u104 104),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z3990 u8 8),Z7528,(R u1 Z102 1)⟩,⟨Z1031,(R Z4863 u8 8),Z1031,Z1031⟩,⟨(R (R u102 (R Z1972 u101 101) 102) u104 104),Z5962,(R (R u102 (R Z1972 u101 101) 102) u104 104),(R (R u102 (R Z1972 u101 101) 102) u104 104)⟩,⟨Z2852,Z6584,Z2852,Z2852⟩⟩,⟨⟨(R u102 Z288 102),Z4138,(R Z7769 u104 104),(R u102 Z288 102)⟩,⟨(R u93 Z1287 93),(R Z5038 u106 106),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u60 Z2245 60),Z6116,(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨(R (R u62 (R Z3182 u61 61) 62) u64 64),(R Z6825 u88 88),(R (R u62 (R Z3182 u61 61) 62) u64 64),(R (R u62 (R Z3182 u61 61) 62) u64 64)⟩⟩,⟨⟨Z506,Z4354,Z506,Z506⟩,⟨(R u93 Z1487 93),Z5211,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2435,(R (R (R Z6302 u16 16) u80 80) u88 88),Z2435,Z2435⟩,⟨Z3488,(R Z7233 u88 88),Z3488,Z3488⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4740 u8 8),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R Z1733 u38 38),Z5438,(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨(R u49 Z2591 49),Z6434,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3733,(R (R Z7434 u16 16) u80 80),Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3799,(R (R Z7456 u16 16) u80 80),(R u65 Z20 65)⟩,⟨(R Z772 u80 80),(R Z4771 u8 8),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1815,(R Z5535 u106 106),Z1815,Z1815⟩,⟨Z2673,(R Z6480 u88 88),Z2673,Z2673⟩⟩,⟨⟨Z172,(R Z4029 u8 8),(R Z7654 u88 88),Z172⟩,⟨Z1111,Z4924,Z1111,Z1111⟩,⟨(R u109 Z2122 109),Z6008,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2946,Z6638,Z2946,Z2946⟩⟩,⟨⟨Z340,Z4196,(R (R Z7816 u64 64) u104 104),Z340⟩,⟨Z1348,(R Z5083 u20 20),Z1348,Z1348⟩,⟨Z2286,Z6170,Z2286,Z2286⟩,⟨Z3325,Z6869,Z3325,Z3325⟩⟩,⟨⟨Z547,Z4446,Z547,Z547⟩,⟨(R u62 (R u29 Z1507 29) 62),Z5264,(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R u113 Z2508 113),(R (R Z6336 u16 16) u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3560,(R Z7308 u88 88),Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3866,(R (R Z7475 u16 16) u80 80),(R u1 Z37 1)⟩,⟨(R Z907 u20 20),(R Z4799 u8 8),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1833,(R Z5610 u106 106),Z1833,Z1833⟩,⟨(R Z2757 u38 38),Z6520,(R Z2757 u38 38),(R Z2757 u38 38)⟩⟩,⟨⟨Z189,Z4069,(R (R Z7687 u64 64) u88 88),Z189⟩,⟨Z1155,Z4956,Z1155,Z1155⟩,⟨Z2198,Z6046,Z2198,Z2198⟩,⟨Z2999,(R Z6708 u64 64),Z2999,Z2999⟩⟩,⟨⟨(R u1 Z408 1),Z4239,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u91 Z1407 91),Z5117,(R u91 Z1407 91),(R u91 Z1407 91)⟩,⟨(R u109 Z2320 109),Z6218,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3366,Z7028,Z3366,Z3366⟩⟩,⟨⟨Z575,(R Z4561 u106 106),Z575,Z575⟩,⟨(R u63 (R u29 Z1568 29) 63),(R Z5335 u20 20),(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u49 Z2525 49),Z6368,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3637,(R (R (R Z7403 u16 16) u80 80) u104 104),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z3973 u8 8),(R Z7508 u88 88),(R u65 Z68 65)⟩,⟨(R u91 Z970 91),(R Z4828 u8 8),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1864,Z5739,Z1864,Z1864⟩,⟨(R u103 Z2819 103),Z6558,(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z4105,(R Z7741 u104 104),(R (R Z270 u8 8) u38 38)⟩,⟨(R Z1199 u88 88),Z4986,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2230,Z6082,Z2230,Z2230⟩,⟨(R u60 Z3067 60),(R (R (R Z6785 u16 16) u80 80) u104 104),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨Z476,Z4316,Z476,Z476⟩,⟨(R u91 Z1447 91),Z5178,(R u91 Z1447 91),(R u91 Z1447 91)⟩,⟨(R u45 Z2383 45),Z6276,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3434,(R (R (R Z7194 u16 16) u80 80) u104 104),Z3434,Z3434⟩⟩,⟨⟨(R Z612 u80 80),(R Z4657 u106 106),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R Z1655 u80 80),(R Z5403 u20 20),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2557 113),Z6408,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3691,(R (R (R Z7422 u16 16) u64 64) u80 80),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z3996 u8 8),Z7536,(R u65 Z116 65)⟩,⟨(R Z1038 u88 88),(R (R Z4885 u8 8) u106 106),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R u103 Z2022 103),Z5974,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R Z2862 u64 64),Z6592,(R Z2862 u64 64),(R Z2862 u64 64)⟩⟩,⟨⟨(R u102 Z292 102),Z4151,(R (R Z7775 u64 64) u104 104),(R u102 Z292 102)⟩,⟨Z1307,(R Z5057 u20 20),Z1307,Z1307⟩,⟨Z2249,Z6132,Z2249,Z2249⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),Z6839,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨(R Z510 u106 106),Z4380,(R Z510 u106 106),(R Z510 u106 106)⟩,⟨(R u93 Z1491 93),Z5217,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R Z6309 u16 16) u80 80),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3495,(R Z7257 u104 104),Z3495,Z3495⟩⟩,⟨⟨(R Z694 u16 16),(R Z4746 u8 8),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R Z1737 u38 38),Z5458,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u113 Z2604 113),Z6442,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3741,(R (R Z7440 u16 16) u80 80),Z3741,Z3741⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3820,(R (R (R Z7460 u16 16) u64 64) u80 80),(R u65 Z24 65)⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z4778 u8 8),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1821,Z5546,Z1821,Z1821⟩,⟨(R Z2678 u124 124),(R (R Z6490 u64 64) u88 88),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨Z176,(R Z4034 u8 8),(R (R Z7661 u88 88) u104 104),Z176⟩,⟨Z1119,Z4931,Z1119,Z1119⟩,⟨Z2151,Z6018,Z2151,Z2151⟩,⟨(R u62 (R u60 Z2957 60) 62),Z6656,(R u62 (R u60 Z2957 60) 62),(R u62 (R u60 Z2957 60) 62)⟩⟩,⟨⟨(R u103 Z344 103),Z4204,Z7834,(R u103 Z344 103)⟩,⟨Z1355,Z5091,Z1355,Z1355⟩,⟨(R Z2293 u124 124),Z6184,(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨Z3329,(R Z6882 u64 64),Z3329,Z3329⟩⟩,⟨⟨(R u91 Z554 91),Z4451,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u93 Z1527 93),Z5273,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2512 113),(R (R Z6344 u16 16) u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3589,Z7313,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3875,(R (R Z7480 u16 16) u80 80),(R u1 Z41 1)⟩,⟨Z924,(R (R Z4806 u8 8) u106 106),Z924,Z924⟩,⟨Z1837,(R Z5633 u106 106),Z1837,Z1837⟩,⟨(R u102 Z2772 102),(R Z6532 u64 64),(R u102 Z2772 102),(R u102 Z2772 102)⟩⟩,⟨⟨Z193,Z4079,(R Z7717 u64 64),Z193⟩,⟨Z1167,Z4962,Z1167,Z1167⟩,⟨Z2210,(R Z6054 u88 88),Z2210,Z2210⟩,⟨(R u63 Z3011 63),Z6755,(R u63 Z3011 63),(R u63 Z3011 63)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4258 u20 20),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u91 Z1411 91),Z5123,(R u91 Z1411 91),(R u91 Z1411 91)⟩,⟨(R u109 (R Z2328 u101 101) 109),Z6238,(R u109 (R Z2328 u101 101) 109),(R u109 (R Z2328 u101 101) 109)⟩,⟨Z3380,(R (R Z7075 u16 16) u80 80),Z3380,Z3380⟩⟩,⟨⟨Z585,Z4567,Z585,Z585⟩,⟨(R u93 Z1582 93),(R (R Z5345 u20 20) u106 106),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2529 49),Z6380,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3644,(R (R Z7407 u16 16) u80 80),Z3644,Z3644⟩⟩⟩,⟨⟨⟨Z88,(R Z3978 u8 8),Z7513,Z88⟩,⟨Z1017,(R Z4834 u8 8),Z1017,Z1017⟩,⟨(R Z1869 u104 104),Z5774,(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨(R Z2835 u127 127),(R Z6566 u64 64),(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨Z276,Z4122,(R Z7746 u104 104),Z276⟩,⟨Z1216,Z5006,Z1216,Z1216⟩,⟨Z2237,Z6090,Z2237,Z2237⟩,⟨(R (R u60 Z3074 60) u64 64),(R (R Z6791 u16 16) u80 80),(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨Z483,Z4328,Z483,Z483⟩,⟨Z1456,(R Z5195 u20 20),Z1456,Z1456⟩,⟨(R u45 Z2395 45),Z6286,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3454,(R (R Z7199 u16 16) u80 80),Z3454,Z3454⟩⟩,⟨⟨(R Z616 u80 80),Z4676,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5420,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2577 49),Z6416,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3710,(R (R (R (R Z7426 u16 16) u80 80) u88 88) u104 104),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4006 u8 8),Z7550,(R u65 Z126 65)⟩,⟨(R u29 Z1044 29),Z4904,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R (R u103 (R Z2027 u101 101) 103) u104 104),(R Z5984 u88 88),(R (R u103 (R Z2027 u101 101) 103) u104 104),(R (R u103 (R Z2027 u101 101) 103) u104 104)⟩,⟨Z2877,(R Z6602 u104 104),Z2877,Z2877⟩⟩,⟨⟨Z314,(R Z4164 u106 106),Z7788,Z314⟩,⟨Z1316,Z5062,Z1316,Z1316⟩,⟨Z2253,Z6142,Z2253,Z2253⟩,⟨(R (R (R Z3311 u124 124) u126 126) u127 127),Z6845,(R (R (R Z3311 u124 124) u126 126) u127 127),(R (R (R Z3311 u124 124) u126 126) u127 127)⟩⟩,⟨⟨Z517,Z4406,Z517,Z517⟩,⟨(R u93 Z1495 93),(R Z5228 u106 106),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨Z2473,(R (R Z6314 u16 16) u80 80),Z2473,Z2473⟩,⟨Z3501,(R Z7269 u104 104),Z3501,Z3501⟩⟩,⟨⟨Z715,(R Z4753 u8 8),Z715,Z715⟩,⟨(R Z1762 u106 106),Z5468,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u113 Z2614 113),(R Z6452 u88 88),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3760,(R (R Z7444 u16 16) u80 80),Z3760,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3825,(R (R (R Z7464 u16 16) u80 80) u104 104),(R u65 Z28 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R (R Z4785 u8 8) u20 20),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1825,Z5572,Z1825,Z1825⟩,⟨(R u49 Z2693 49),Z6498,(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨Z180,Z4052,(R Z7670 u88 88),Z180⟩,⟨(R Z1142 u88 88),(R Z4941 u20 20),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z2158,(R Z6026 u64 64),Z2158,Z2158⟩,⟨(R u62 Z2964 62),Z6676,(R u62 Z2964 62),(R u62 Z2964 62)⟩⟩,⟨⟨Z380,Z4215,Z380,Z380⟩,⟨Z1359,Z5097,Z1359,Z1359⟩,⟨(R u45 Z2302 45),Z6194,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3337,(R (R (R Z6934 u16 16) u80 80) u88 88),Z3337,Z3337⟩⟩,⟨⟨(R u91 Z558 91),Z4516,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u93 Z1532 93),Z5298,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 Z2516 113),Z6350,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3615,Z7350,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3879,(R (R (R Z7485 u16 16) u64 64) u80 80),(R u1 Z45 1)⟩,⟨Z933,(R Z4813 u8 8),Z933,Z933⟩,⟨Z1847,Z5643,Z1847,Z1847⟩,⟨(R Z2782 u126 126),(R Z6540 u104 104),(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨Z218,(R Z4093 u106 106),(R Z7731 u64 64),Z218⟩,⟨Z1190,(R Z4972 u106 106),Z1190,Z1190⟩,⟨Z2217,Z6062,Z2217,Z2217⟩,⟨(R (R Z3046 u124 124) u127 127),Z6770,(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨Z459,(R Z4270 u20 20),Z459,Z459⟩,⟨(R u60 Z1426 60),Z5143,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u45 Z2333 45),(R Z6248 u88 88),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3386,(R (R (R Z7081 u16 16) u64 64) u80 80),Z3386,Z3386⟩⟩,⟨⟨Z595,Z4572,Z595,Z595⟩,⟨Z1606,(R (R Z5366 u20 20) u106 106),Z1606,Z1606⟩,⟨(R u113 Z2549 113),Z6388,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3651,(R (R (R Z7411 u16 16) u80 80) u88 88),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z3983 u8 8),Z7520,(R u1 Z92 1)⟩,⟨Z1024,(R Z4854 u8 8),Z1024,Z1024⟩,⟨(R u102 Z1968 102),(R Z5843 u106 106),(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨Z2844,Z6574,Z2844,Z2844⟩⟩,⟨⟨Z284,Z4130,Z7750,Z284⟩,⟨Z1254,Z5015,Z1254,Z1254⟩,⟨Z2241,Z6106,Z2241,Z2241⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z6818 u88 88),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z496,(R Z4344 u106 106),Z496,Z496⟩,⟨(R (R u29 Z1483 29) u61 61),(R Z5202 u20 20),(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u109 Z2412 109),(R (R Z6296 u16 16) u80 80),(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3462,(R Z7228 u88 88),Z3462,Z3462⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),(R (R Z4735 u8 8) u20 20),(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5432,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2587 49),Z6424,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3716,(R (R (R Z7430 u16 16) u80 80) u88 88),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4011 u8 8),Z7590,(R u65 Z130 65)⟩,⟨(R u93 Z1082 93),Z4908,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R (R (R Z2052 u8 8) u38 38) u39 39),Z5992,(R (R (R Z2052 u8 8) u38 38) u39 39),(R (R (R Z2052 u8 8) u38 38) u39 39)⟩,⟨(R (R Z2892 u88 88) u104 104),(R Z6612 u104 104),(R (R Z2892 u88 88) u104 104),(R (R Z2892 u88 88) u104 104)⟩⟩,⟨⟨Z329,Z4170,(R (R Z7802 u64 64) u104 104),Z329⟩,⟨Z1323,Z5068,Z1323,Z1323⟩,⟨(R u60 Z2258 60),Z6152,(R u60 Z2258 60),(R u60 Z2258 60)⟩,⟨(R (R Z3315 u124 124) u127 127),Z6851,(R (R Z3315 u124 124) u127 127),(R (R Z3315 u124 124) u127 127)⟩⟩,⟨⟨(R Z536 u27 27),Z4429,(R Z536 u27 27),(R Z536 u27 27)⟩,⟨(R u93 Z1499 93),(R Z5240 u106 106),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R (R Z2486 u80 80) u104 104),(R (R Z6321 u16 16) u80 80),(R (R Z2486 u80 80) u104 104),(R (R Z2486 u80 80) u104 104)⟩,⟨Z3528,(R (R Z7293 u16 16) u80 80),Z3528,Z3528⟩⟩,⟨⟨(R Z721 u80 80),(R Z4758 u8 8),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R Z1788 u39 39),Z5494,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2628,(R Z6460 u88 88),Z2628,Z2628⟩,⟨Z3767,(R (R Z7448 u16 16) u80 80),Z3767,Z3767⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36119 ok36119)
