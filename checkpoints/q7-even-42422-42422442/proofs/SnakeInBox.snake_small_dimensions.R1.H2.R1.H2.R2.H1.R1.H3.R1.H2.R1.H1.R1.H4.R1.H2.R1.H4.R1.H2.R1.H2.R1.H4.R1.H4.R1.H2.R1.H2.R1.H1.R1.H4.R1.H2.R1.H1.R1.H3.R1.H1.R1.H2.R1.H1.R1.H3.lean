import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1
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
private def s31145 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3162467) (lf 57349) (lf 57349)) (node (lf 57728185999399) (lf 819738698689347608) (lf 57728185999399) (lf 57728185999399)) (node (lf 141300197744817) (lf 16845832248) (lf 141300197744817) (lf 141300197744817)) (node (lf 7986864231) (lf 7674728321559367811092) (lf 7986864231) (lf 7986864231))) (node (node (lf 110511187370119) (lf 14362001475) (lf 110511187370119) (lf 110511187370119)) (node (lf 97318524510375) (lf 954862082686615592) (lf 97318524510375) (lf 97318524510375)) (node (lf 630859) (lf 1071953478740197424) (lf 630859) (lf 630859)) (node (lf 7047094321) (lf 135252279214136) (lf 7047094321) (lf 7047094321))) (node (node (lf 117108257235091) (lf 918829992434565166) (lf 117108257235091) (lf 117108257235091)) (node (lf 134702322458773) (lf 9371846809433940754486) (lf 134702322458773) (lf 134702322458773)) (node (lf 7852433429) (lf 6493893499862860808200) (lf 7852433429) (lf 7852433429)) (node (lf 210015244697710) (lf 1153049059096592422) (lf 210015244697710) (lf 210015244697710))) (node (node (lf 1286299) (lf 14362001448) (lf 1286299) (lf 1286299)) (node (lf 499763) (lf 1130533258238197772) (lf 499763) (lf 499763)) (node (lf 6241755165) (lf 9003074032256896827400) (lf 6241755165) (lf 6241755165)) (lf 3326247))) (node (node (node (lf 1335443) (lf 3277173) (lf 1335443) (lf 1335443)) (node (lf 11611234443) (lf 6715425574329711493144) (lf 11611234443) (lf 11611234443)) (node (lf 97926681115943860034904130) (lf 747687708499165220) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 15638241481) (lf 1153011674626949142) (lf 15638241481) (lf 15638241481))) (node (node (lf 1155085) (lf 864780748853870616) (lf 1155085) (lf 1155085)) (node (lf 35737416622125) (lf 7527082324569524437036) (lf 35737416622125) (lf 35737416622125)) (node (lf 121510062301381) (lf 1130537659237564472) (lf 121510062301381) (lf 121510062301381)) (node (lf 13724904574675183108148) (lf 130857722298476) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 7822230220957885309074) (lf 900825483422728227) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 93696104730989123407855654) (lf 9371909869724328706120) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 7986667543) (lf 90169080578056) (lf 7986667543) (lf 7986667543)) (node (lf 141304291655872) (lf 8781695110963702595632) (lf 141304291655872) (lf 141304291655872))) (node (node (lf 19193643022) (lf 109962840309806) (lf 19193643022) (lf 19193643022)) (node (lf 1466523) (lf 1071941932995690510) (lf 1466523) (lf 1466523)) (node (lf 123709958095056) (lf 8707655913298387664908) (lf 123709958095056) (lf 123709958095056)) (lf 3359031))) (node (node (node (lf 13221568645) (lf 3473789) (lf 13221568645) (lf 13221568645)) (node (lf 90673421238059478307651596) (lf 9371900836136794882072) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1026937276964839556) (lf 140748495478820) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 130307900154029) (lf 1153051257046138902) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 7527046286980775231620) (lf 918820090991370268) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 3691421747) (lf 7527082325669036064814) (lf 3691421747) (lf 3691421747)) (node (lf 1504262754050588686) (lf 1130533262801600592) (lf 1504262754050588686) (lf 1504262754050588686)) (node (lf 17114783959) (lf 8707655926492527198244) (lf 17114783959) (lf 17114783959))) (node (node (lf 100615582834823) (lf 10200875032) (lf 100615582834823) (lf 100615582834823)) (node (lf 7010591510958326464662) (lf 828747552714588168) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 5704851481) (lf 8781388844198808289288) (lf 5704851481) (lf 5704851481)) (node (lf 3326217) (lf 9003074065242245660740) (lf 3326217) (lf 3326217))) (node (node (lf 99517413499013) (lf 112162400469046) (lf 99517413499013) (lf 99517413499013)) (node (lf 499741) (lf 936833944576983060) (lf 499741) (lf 499741)) (node (lf 1990887) (lf 8560036925811680657422) (lf 1990887) (lf 1990887)) (lf 3547567))) (node (node (node (lf 11208302727) (lf 11543273516) (lf 11208302727) (lf 11208302727)) (node (lf 8707709974640019669132) (lf 9371846795140289593372) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 57729259970569) (lf 1098969578946330662) (lf 57729259970569) (lf 57729259970569)) (node (lf 140203773485231) (lf 129753513033766) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 12013723795) (lf 139648916504616) (lf 12013723795) (lf 12013723795)) (node (lf 64324987297813) (lf 7379517383576880857140) (lf 64324987297813) (lf 64324987297813)) (node (lf 15034097868) (lf 1130537662727225452) (lf 15034097868) (lf 15034097868)) (node (lf 16443580601) (lf 6789194543922755797030) (lf 16443580601) (lf 16443580601))) (node (node (lf 1677910025) (lf 100066027552796) (lf 1677910025) (lf 1677910025)) (node (lf 35737953443865) (lf 140754333794312) (lf 35737953443865) (lf 35737953443865)) (node (lf 1826971) (lf 8707691939896383438856) (lf 1826971) (lf 1826971)) (node (lf 3359007) (lf 1153055660595642472) (lf 3359007) (lf 3359007))) (node (node (lf 88859811120685952352403462) (lf 116561923440716) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 8523341871) (lf 828747553654112278) (lf 8523341871) (lf 8523341871)) (node (lf 6778560549) (lf 129752305074196) (lf 6778560549) (lf 6778560549)) (lf 3178841)))) (node (node (node (node (lf 286739) (lf 3211625) (lf 286739) (lf 286739)) (node (lf 57727649128485) (lf 6420241640352802766872) (lf 57727649128485) (lf 57727649128485)) (node (lf 141300197695665) (lf 16846028880) (lf 141300197695665) (lf 141300197695665)) (node (lf 16577798375) (lf 1153051256911921172) (lf 16577798375) (lf 16577798375))) (node (node (lf 109960357789828) (lf 17046683683) (lf 109960357789828) (lf 109960357789828)) (node (lf 131404458762415) (lf 1144014369366392872) (lf 131404458762415) (lf 131404458762415)) (node (lf 128656552321162) (lf 1130538758212337712) (lf 128656552321162) (lf 128656552321162)) (node (lf 7986913395) (lf 129755526299716) (lf 7986913395) (lf 7986913395))) (node (node (lf 86321931657349) (lf 900818886352986164) (lf 86321931657349) (lf 86321931657349)) (node (lf 9002839869819446395028) (lf 7527172407557188288576) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 117112149942421) (lf 7674512142180183867400) (lf 117112149942421) (lf 117112149942421)) (node (lf 141304358953199) (lf 7231952435987167510576) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 1279072875734867988) (lf 98967589650476) (lf 1279072875734867988) (lf 1279072875734867988)) (node (lf 417835) (lf 1107970729880502284) (lf 417835) (lf 417835)) (node (lf 15101304989) (lf 1153056753664835592) (lf 15101304989) (lf 15101304989)) (lf 3375405))) (node (node (node (lf 1409359877) (lf 3211639) (lf 1409359877) (lf 1409359877)) (node (lf 8633859947400709554314) (lf 7527091320773662916632) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 97926681115943859833552900) (lf 828752501791981604) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16040960235) (lf 8560036930209727168534) (lf 16040960235) (lf 16040960235))) (node (node (lf 9887797121270128132100) (lf 918817891968114712) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 4362477615) (lf 7822284272944942678060) (lf 4362477615) (lf 4362477615)) (node (lf 130306960629957) (lf 1130517868833275972) (lf 130306960629957) (lf 130306960629957)) (node (lf 16443547829) (lf 135255903092846) (lf 16443547829) (lf 16443547829))) (node (node (lf 1237015) (lf 963875879145463872) (lf 1237015) (lf 1237015)) (node (lf 101717107957927) (lf 698139315229851656) (lf 101717107957927) (lf 101717107957927)) (node (lf 14430134423) (lf 107761266884616) (lf 14430134423) (lf 14430134423)) (node (lf 3219847) (lf 8560226100085774745656) (lf 3219847) (lf 3219847))) (node (node (lf 352291) (lf 123156980039726) (lf 352291) (lf 352291)) (node (lf 2056347) (lf 698140415546802196) (lf 2056347) (lf 2056347)) (node (lf 140752589652176) (lf 1153049057351761932) (lf 140752589652176) (lf 140752589652176)) (lf 3277113))) (node (node (node (lf 11074183301) (lf 3383707) (lf 11074183301) (lf 11074183301)) (node (lf 95119232770189) (lf 963856087935942684) (lf 95119232770189) (lf 95119232770189)) (node (lf 15503908999) (lf 828753601303609382) (lf 15503908999) (lf 15503908999)) (node (lf 1067481769849749676) (lf 107763145932836) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 122891) (lf 963856087936163868) (lf 122891) (lf 122891)) (node (lf 12282388627) (lf 7822239238048180518958) (lf 12282388627) (lf 12282388627)) (node (lf 663629) (lf 1130537660848177232) (lf 663629) (lf 663629)) (node (lf 16577650871) (lf 8781478931584518651940) (lf 16577650871) (lf 16577650871))) (node (node (lf 118209782145159) (lf 100065759117336) (lf 118209782145159) (lf 118209782145159)) (node (lf 9076653869361651826838) (lf 936833943771676680) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1549291054145536024) (lf 6789149491433807593480) (lf 1549291054145536024) (lf 1549291054145536024)) (node (lf 3178773) (lf 8781695128555888640080) (lf 3178773) (lf 3178773))) (node (node (lf 1026919682631049378) (lf 139650191573046) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 12685058221) (lf 1130533258775068692) (lf 12685058221) (lf 12685058221)) (node (lf 1990819) (lf 8707908115977032499214) (lf 1990819) (lf 1990819)) (lf 3260741))) (node (node (node (lf 1171591) (lf 12885426211) (lf 1171591) (lf 1171591)) (node (lf 26941189316623) (lf 900814488306286632) (lf 26941189316623) (lf 26941189316623)) (node (lf 7047028745) (lf 140748629696550) (lf 7047028745) (lf 7047028745)) (node (lf 131407344877742) (lf 101166881374256) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 1220629) (lf 864785697394393132) (lf 1220629) (lf 1220629)) (node (lf 93091568025196665124454420) (lf 7896107282434980642868) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 5839167571) (lf 1130538762373087342) (lf 5839167571) (lf 5839167571)) (node (lf 135256306679992) (lf 8707655927592038826022) (lf 135256306679992) (lf 135256306679992))) (node (node (lf 3825410069) (lf 116558702215196) (lf 3825410069) (lf 3825410069)) (node (lf 106115288719541) (lf 10403020812) (lf 106115288719541) (lf 106115288719541)) (node (lf 2056395) (lf 8707745983091911983112) (lf 2056395) (lf 2056395)) (node (lf 3490079) (lf 1153055660998295662) (lf 3490079) (lf 3490079))) (node (node (lf 1035927981531652258) (lf 117661971955796) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 17114341567) (lf 1130533258909286422) (lf 17114341567) (lf 17114341567)) (node (lf 15638241445) (lf 7231862348601457147924) (lf 15638241445) (lf 15638241445)) (lf 3342681)))) (node (node (node (node (lf 1138821) (lf 3285391) (lf 1138821) (lf 1138821)) (node (lf 31339370061833) (lf 7527046284777389129752) (lf 31339370061833) (lf 31339370061833)) (node (lf 1153027620231151792) (lf 16846258284) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 1958119) (lf 107762206408726) (lf 1958119) (lf 1958119))) (node (node (lf 1006739467) (lf 702645109250031640) (lf 1006739467) (lf 1006739467)) (node (lf 7010555477762724118670) (lf 963880277192015912) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 59928820162573) (lf 936849887965347896) (lf 59928820162573) (lf 59928820162573)) (node (lf 16577880275) (lf 127557308317776) (lf 16577880275) (lf 16577880275))) (node (node (lf 117108257235077) (lf 1144013269854871604) (lf 117108257235077) (lf 117108257235077)) (node (lf 31339772796951) (lf 7822338327135587500096) (lf 31339772796951) (lf 31339772796951)) (node (lf 134704470204565) (lf 6051207670890045292552) (lf 134704470204565) (lf 134704470204565)) (node (lf 9445881521099734106302) (lf 9076626843361478115376) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 846763051944411276) (lf 112161729380396) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1548459) (lf 10403037198) (lf 1548459) (lf 1548459)) (node (lf 15101321431) (lf 90169349013516) (lf 15101321431) (lf 15101321431)) (lf 3359023))) (node (node (node (lf 2483134469) (lf 3342711) (lf 2483134469) (lf 2483134469)) (node (lf 59926403964941) (lf 7822284261949826400280) (lf 59926403964941) (lf 59926403964941)) (node (lf 125908377215173) (lf 1044925283906158628) (lf 125908377215173) (lf 125908377215173)) (node (lf 16040943787) (lf 9076590800270807924758) (lf 16040943787) (lf 16040943787))) (node (node (lf 95118293049477) (lf 1144003925751349272) (lf 95118293049477) (lf 95118293049477)) (node (lf 4362477609) (lf 7896107278036934131756) (lf 4362477609) (lf 4362477609)) (node (lf 8707800064226900869260) (lf 1071964473856475204) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 2023543) (lf 17181884534) (lf 2023543) (lf 2023543))) (node (node (lf 3691175955) (lf 954875276826345539) (lf 3691175955) (lf 3691175955)) (node (lf 135802505339063) (lf 10402988040) (lf 135802505339063) (lf 135802505339063)) (node (lf 6510272597) (lf 130851011411976) (lf 6510272597) (lf 6510272597)) (node (lf 3350935) (lf 1153051259327840312) (lf 3350935) (lf 3350935))) (node (node (lf 1400995) (lf 109963242962996) (lf 1400995) (lf 1400995)) (node (lf 4362575917) (lf 1130493676355878932) (lf 4362575917) (lf 4362575917)) (node (lf 843843) (lf 114358739402766) (lf 843843) (lf 843843)) (lf 3473723))) (node (node (node (lf 1006706695) (lf 3506559) (lf 1006706695) (lf 1006706695)) (node (lf 103915728511117) (lf 7527046286976412385308) (lf 103915728511117) (lf 103915728511117)) (node (lf 126458200129670) (lf 936839992360697894) (lf 126458200129670) (lf 126458200129670)) (node (lf 1957999) (lf 130852890460196) (lf 1957999) (lf 1957999))) (node (node (lf 9597698182) (lf 95668450738216) (lf 9597698182) (lf 9597698182)) (node (lf 31339638579237) (lf 7822284274044454305838) (lf 31339638579237) (lf 31339638579237)) (node (lf 53331750395977) (lf 1130533264412213352) (lf 53331750395977) (lf 53331750395977)) (node (lf 17249001717) (lf 8707908128071660404772) (lf 17249001717) (lf 17249001717))) (node (node (lf 7896026202252887867526) (lf 116558433779736) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 31339772813353) (lf 1130533257969762312) (lf 31339772813353) (lf 31339772813353)) (node (lf 1827037) (lf 9076545756577952743432) (lf 1827037) (lf 1827037)) (node (lf 3277079) (lf 8781713142954398154832) (lf 3277079) (lf 3277079))) (node (node (lf 1368103) (lf 117660629778496) (lf 1368103) (lf 1368103)) (node (lf 4362592311) (lf 1130537656821645332) (lf 4362592311) (lf 4362592311)) (node (lf 7852597349) (lf 7674521155976508391444) (lf 7852597349) (lf 7852597349)) (lf 3457357))) (node (node (node (lf 1122313) (lf 13422362691) (lf 1122313) (lf 1122313)) (node (lf 61026049810471) (lf 1144008871808172072) (lf 61026049810471) (lf 61026049810471)) (node (lf 15638077641) (lf 882802294390292528) (lf 15638077641) (lf 15638077641)) (node (lf 7449976913) (lf 130853695766576) (lf 7449976913) (lf 7449976913))) (node (node (lf 29139004497941) (lf 1008900885470511148) (lf 29139004497941) (lf 29139004497941)) (node (lf 134702322573477) (lf 9371900851529957670964) (lf 134702322573477) (lf 134702322573477)) (node (lf 14295916691) (lf 140753864188020) (lf 14295916691) (lf 14295916691)) (node (lf 2056435) (lf 8707691956389057855526) (lf 2056435) (lf 2056435))) (node (node (lf 101715094462601) (lf 11543085096) (lf 101715094462601) (lf 101715094462601)) (node (lf 12953526455) (lf 1130500272888872972) (lf 12953526455) (lf 12953526455)) (node (lf 6510321749) (lf 8707800026287440527368) (lf 6510321749) (lf 6510321749)) (lf 3227941)) (node (node (lf 26940786663461) (lf 139652339056726) (lf 26940786663461) (lf 26940786663461)) (node (lf 1581121) (lf 140747891458070) (lf 1581121) (lf 1581121)) (node (lf 16443547845) (lf 6789194534027151147028) (lf 16443547845) (lf 16443547845)) (lf 3490139)))) (node (node (node (node (lf 1204359) (lf 3482023) (lf 1204359) (lf 1204359)) (node (lf 1400875) (lf 6715398552731947221016) (lf 1400875) (lf 1400875)) (node (lf 614467) (lf 16510050422) (lf 614467) (lf 614467)) (node (lf 1892519) (lf 135249997512726) (lf 1892519) (lf 1892519))) (node (node (lf 11476770955) (lf 774702703288090648) (lf 11476770955) (lf 11476770955)) (node (lf 8781505959783715618958) (lf 1144031961552699432) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 114912724082885) (lf 1130533261190987832) (lf 114912724082885) (lf 114912724082885)) (node (lf 2007157) (lf 17181573200) (lf 2007157) (lf 2007157))) (node (node (lf 117110136348821) (lf 963870386754863158) (lf 117110136348821) (lf 117110136348821)) (node (lf 30239992635415) (lf 9371900858127027437632) (lf 30239992635415) (lf 30239992635415)) (node (lf 1098995421161226388) (lf 7674521149379438624776) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 17249067233) (lf 8560226095687728234544) (lf 17249067233) (lf 17249067233))) (node (node (lf 8117414155484147122316) (lf 139649520484396) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1564843) (lf 828747553117241358) (lf 1564843) (lf 1564843)) (node (lf 193520556802128) (lf 135249326424076) (lf 193520556802128) (lf 193520556802128)) (lf 3522863))) (node (node (node (lf 4630814725) (lf 3375485) (lf 4630814725) (lf 4630814725)) (node (lf 59926403915789) (lf 7822338305145354944536) (lf 59926403915789) (lf 59926403915789)) (node (lf 1026937276964864197) (lf 1130534359360454692) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 893005) (lf 8707745990788493377558) (lf 893005) (lf 893005))) (node (node (lf 774704907278172292) (lf 783715955829489692) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 105564995961004) (lf 7896161321232462676012) (lf 105564995961004) (lf 105564995961004)) (node (lf 5436432399) (lf 1130538759554515012) (lf 5436432399) (lf 5436432399)) (node (lf 13798700558169410289718) (lf 8707610890496253411364) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 5838921751) (lf 1144030862041055299) (lf 5838921751) (lf 5838921751)) (node (lf 100617327796375) (lf 747682759421771784) (lf 100617327796375) (lf 100617327796375)) (node (lf 6510272537) (lf 6493992579054663139336) (lf 6510272537) (lf 6510272537)) (node (lf 3178761) (lf 8707800059272789360708) (lf 3178761) (lf 3178761))) (node (node (lf 29139809902597) (lf 123157382692916) (lf 29139809902597) (lf 29139809902597)) (node (lf 4094074909) (lf 1130500273425743892) (lf 4094074909) (lf 4094074909)) (node (lf 1925349) (lf 8560027918612425900046) (lf 1925349) (lf 1925349)) (lf 3408193))) (node (node (node (lf 2617368583) (lf 10469531676) (lf 2617368583) (lf 2617368583)) (node (lf 6936768500368374268044) (lf 7822203199355556839452) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 57729796874309) (lf 1062940781927301158) (lf 57729796874309) (lf 57729796874309)) (node (lf 1040495) (lf 101166210285606) (lf 1040495) (lf 1040495))) (node (node (lf 1543675923) (lf 105564055535656) (lf 1543675923) (lf 1543675923)) (node (lf 64324987412501) (lf 7822338317239982850094) (lf 64324987412501) (lf 64324987412501)) (node (lf 123709085556937) (lf 1108013062084804712) (lf 123709085556937) (lf 123709085556937)) (node (lf 17249001657) (lf 9003074047650059616292) (lf 17249001657) (lf 17249001657))) (node (node (lf 13745439023113) (lf 10469310492) (lf 13745439023113) (lf 13745439023113)) (node (lf 31339772715033) (lf 1130537656016338952) (lf 31339772715033) (lf 31339772715033)) (node (lf 1810587) (lf 8560081958509419560968) (lf 1810587) (lf 1810587)) (node (lf 3440925) (lf 8781713156148537688168) (lf 3440925) (lf 3440925))) (node (node (lf 56628003266567) (lf 116561655005256) (lf 56628003266567) (lf 56628003266567)) (node (lf 4228309039) (lf 738675561106538518) (lf 4228309039) (lf 4228309039)) (node (lf 7315693637) (lf 101165002326036) (lf 7315693637) (lf 7315693637)) (lf 3539279))) (node (node (node (lf 9740205152082650513412) (lf 14228414548) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 91277957880799342247591950) (lf 1144009971319816232) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 114912455598217) (lf 1044931880975925296) (lf 114912455598217) (lf 114912455598217)) (node (lf 7449747505) (lf 114361557975096) (lf 7449747505) (lf 7449747505))) (node (node (lf 46732801187861) (lf 864786796906020910) (lf 46732801187861) (lf 46732801187861)) (node (lf 101716973625493) (lf 7527172402059630149686) (lf 101716973625493) (lf 101716973625493)) (node (lf 1744981) (lf 7674476113383164837896) (lf 1744981) (lf 1744981)) (node (lf 208914994659388) (lf 8560226090190170095654) (lf 208914994659388) (lf 208914994659388))) (node (node (lf 101165338640532) (lf 12885426216) (lf 101165338640532) (lf 101165338640532)) (node (lf 12416622745) (lf 1130517865075179532) (lf 12416622745) (lf 12416622745)) (node (lf 6241820749) (lf 8707908112678497615880) (lf 6241820749) (lf 6241820749)) (lf 3162407)) (node (node (lf 31339370061863) (lf 7084252369413516525592) (lf 31339370061863) (lf 31339370061863)) (node (lf 1441187619047702576) (lf 16845684774) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1892455) (lf 7231952420594004721684) (lf 1892455) (lf 1892455)) (lf 3408225))))) (node (node (node (node (node (lf 90119) (lf 3195235) (lf 90119) (lf 90119)) (node (lf 57727112241161) (lf 864774695634141208) (lf 57727112241161) (lf 57727112241161)) (node (lf 106115557171377) (lf 13154607172) (lf 106115557171377) (lf 106115557171377)) (node (lf 7449927719) (lf 8560226080294565445652) (lf 7449927719) (lf 7449927719))) (node (node (lf 110511187370117) (lf 15033172003) (lf 110511187370117) (lf 110511187370117)) (node (lf 105015240155303) (lf 963869282075574312) (lf 105015240155303) (lf 105015240155303)) (node (lf 614411) (lf 1130534360165761072) (lf 614411) (lf 614411)) (node (lf 1657385143260479568) (lf 17181376568) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 99516339626131) (lf 1008901984982138926) (lf 99516339626131) (lf 99516339626131)) (node (lf 6936804533563976614036) (lf 7896161326730020814902) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 64327135043605) (lf 8559928836122088685576) (lf 64327135043605) (lf 64327135043605)) (node (lf 210015244697662) (lf 1153051258119880742) (lf 210015244697662) (lf 210015244697662))) (node (node (lf 1269907) (lf 15033172008) (lf 1269907) (lf 1269907)) (node (lf 499755) (lf 1071941932861472780) (lf 499755) (lf 499755)) (node (lf 761885) (lf 1153051256106614792) (lf 761885) (lf 761885)) (lf 3162411))) (node (node (node (lf 729663413244969092) (lf 3309941) (lf 729663413244969092) (lf 729663413244969092)) (node (lf 15772000427) (lf 7084360455804573614104) (lf 15772000427) (lf 15772000427)) (node (lf 97926090784102505085681668) (lf 1130494776941264932) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 128108541542600) (lf 6494001593950499291158) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 42333143932939) (lf 864774695835664408) (lf 42333143932939) (lf 42333143932939)) (node (lf 3288719405) (lf 7822230229749414133804) (lf 3288719405) (lf 3288719405)) (node (lf 130306155323589) (lf 1107986673805738040) (lf 130306155323589) (lf 130306155323589)) (node (lf 16443662549) (lf 134156257230956) (lf 16443662549) (lf 16443662549))) (node (node (lf 7822230218758660702340) (lf 900825483422752832) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 93696104730989123407855638) (lf 698134917183275016) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 65426781003799) (lf 91268592222216) (lf 65426781003799) (lf 65426781003799)) (node (lf 3162371) (lf 8781713125362212110384) (lf 3162371) (lf 3162371))) (node (node (lf 157234323701774) (lf 112161863598126) (lf 157234323701774) (lf 157234323701774)) (node (lf 2056371) (lf 1130534357884059662) (lf 2056371) (lf 2056371)) (node (lf 140752589668572) (lf 8707691942095406694412) (lf 140752589668572) (lf 140752589668572)) (lf 3424567))) (node (node (node (lf 10000375941) (lf 3506557) (lf 10000375941) (lf 10000375941)) (node (lf 90673421238059478307602444) (lf 783712100156768284) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 15503909065) (lf 140754334023716) (lf 15503909065) (lf 15503909065)) (node (lf 130307497500845) (lf 91270471270436) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 918828892453707908) (lf 954852741669879836) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 12282405043) (lf 7084369475098456277038) (lf 12282405043) (lf 12282405043)) (node (lf 183625824469006) (lf 1071971070926241872) (lf 183625824469006) (lf 183625824469006)) (node (lf 17114783927) (lf 8781442902787499622436) (lf 17114783927) (lf 17114783927))) (node (node (lf 118207768879239) (lf 94568200896536) (lf 118207768879239) (lf 118207768879239)) (node (lf 9076653869361651925158) (lf 1130504670667014152) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6510157849) (lf 9076536749378697986056) (lf 6510157849) (lf 6510157849)) (node (lf 3178765) (lf 1153051260133146692) (lf 3178765) (lf 3178765))) (node (node (lf 125906229502117) (lf 116560447045686) (lf 125906229502117) (lf 125906229502117)) (node (lf 12953559221) (lf 1130517865612050452) (lf 12953559221) (lf 12953559221)) (node (lf 1892515) (lf 8560081961807954444302) (lf 1892515) (lf 1892515)) (lf 3178821))) (node (node (node (lf 1122439) (lf 11678277678) (lf 1122439) (lf 1122439)) (node (lf 8707709976289488437388) (lf 783720896249823272) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 7047094345) (lf 1130537658029604902) (lf 7047094345) (lf 7047094345)) (node (lf 140203773452463) (lf 130853024677926) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 14161207443) (lf 783720904101576748) (lf 14161207443) (lf 14161207443)) (node (lf 93089501971846011145191444) (lf 9371765743541136310324) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 15034097864) (lf 1099009161364930670) (lf 15034097864) (lf 15034097864)) (node (lf 17248886969) (lf 7231916401692590342182) (lf 17248886969) (lf 17248886969))) (node (node (lf 3825410071) (lf 105563585773596) (lf 3825410071) (lf 3825410071)) (node (lf 11511056563710617616408) (lf 698136016963354636) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 1728715) (lf 1153022668803866632) (lf 1728715) (lf 1728715)) (node (lf 3408159) (lf 1153056760107286632) (lf 3408159) (lf 3408159))) (node (node (lf 100617059360903) (lf 117661435084876) (lf 100617059360903) (lf 100617059360903)) (node (lf 1040447) (lf 882790749182656534) (lf 1040447) (lf 1040447)) (node (lf 15906709733) (lf 134150351650836) (lf 15906709733) (lf 15906709733)) (lf 3211609)))) (node (node (node (node (lf 548883) (lf 3260777) (lf 548883) (lf 548883)) (node (lf 31338833158153) (lf 6715389545532692463640) (lf 31338833158153) (lf 31338833158153)) (node (lf 869299194305118384) (lf 15570526312) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1908967) (lf 90170020102166) (lf 1908967) (lf 1908967))) (node (node (lf 900803497552822404) (lf 17046986878) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 131403519221903) (lf 900825483422728232) (lf 131403519221903) (lf 131403519221903)) (node (lf 1679437) (lf 140749300785200) (lf 1679437) (lf 1679437)) (node (lf 7986896979) (lf 134153572876356) (lf 7986896979) (lf 7986896979))) (node (node (lf 99516339658901) (lf 963869282075697204) (lf 99516339658901) (lf 99516339658901)) (node (lf 9002857884217955877012) (lf 7822320312737077985344) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 134704470319253) (lf 8707529810309797806088) (lf 134704470319253) (lf 134704470319253)) (node (lf 141304358953151) (lf 7674674293757002055728) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 1279072875734867980) (lf 100067101294636) (lf 1279072875734867980) (lf 1279072875734867980)) (node (lf 1414164371881738282) (lf 140747891376140) (lf 1414164371881738282) (lf 1414164371881738282)) (node (lf 14832804045) (lf 7231790286609372577804) (lf 14832804045) (lf 14832804045)) (lf 3391789))) (node (node (node (lf 2483101701) (lf 3252619) (lf 2483101701) (lf 2483101701)) (node (lf 1417261) (lf 7822239225953552613400) (lf 1417261) (lf 1417261)) (node (lf 117111747322053) (lf 1130504672546062372) (lf 117111747322053) (lf 117111747322053)) (node (lf 15906726091) (lf 9002758787979561713686) (lf 15906726091) (lf 15906726091))) (node (node (lf 95118293049483) (lf 954852741401444376) (lf 95118293049483) (lf 95118293049483)) (node (lf 35737416605737) (lf 7896071249239915102252) (lf 35737416605737) (lf 35737416605737)) (node (lf 130305886822541) (lf 1044942876092203076) (lf 130305886822541) (lf 130305886822541)) (node (lf 16443416757) (lf 17181818990) (lf 16443416757) (lf 16443416757))) (node (node (lf 3691192343) (lf 1144019866924638272) (lf 3691192343) (lf 3691192343)) (node (lf 101717107957911) (lf 1130484879457419272) (lf 101717107957911) (lf 101717107957911)) (node (lf 16577716439) (lf 114358336749576) (lf 16577716439) (lf 16577716439)) (node (lf 3260675) (lf 1153035866164822072) (lf 3260675) (lf 3260675))) (node (node (lf 417827) (lf 139649654702126) (lf 417827) (lf 417827)) (node (lf 9224227824150015983770) (lf 10403086356) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 843877) (lf 1153051256375050252) (lf 843877) (lf 843877)) (lf 3309881))) (node (node (node (lf 13221666949) (lf 3408255) (lf 13221666949) (lf 13221666949)) (node (lf 103915728511141) (lf 6715389547731715719196) (lf 103915728511141) (lf 103915728511141)) (node (lf 15436792008) (lf 1130504672680280102) (lf 15436792008) (lf 15436792008)) (node (lf 130307833036972) (lf 114360215797796) (lf 130307833036972) (lf 130307833036972))) (node (node (lf 3154239495) (lf 1144003926019784732) (lf 3154239495) (lf 3154239495)) (node (lf 16308953267) (lf 9371765740242601426990) (lf 16308953267) (lf 16308953267)) (node (lf 6510223433) (lf 1130538760359821392) (lf 6510223433) (lf 6510223433)) (node (lf 140204310421687) (lf 1153022670682914852) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 819738705199775878) (lf 105563317338136) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 9076653868811560468630) (lf 1130517864806744072) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1549291054011318296) (lf 7674593206973476683784) (lf 1549291054011318296) (lf 1549291054011318296)) (node (lf 3195157) (lf 9003056057440805912656) (lf 3195157) (lf 3195157))) (node (node (lf 1026915284114751620) (lf 109964048269376) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 12685058205) (lf 1071941933398343700) (lf 12685058205) (lf 12685058205)) (node (lf 1089999768121016482) (lf 1153052356020912142) (lf 1089999768121016482) (lf 1089999768121016482)) (lf 3293509))) (node (node (node (lf 11208417415) (lf 12886237248) (lf 11208417415) (lf 11208417415)) (node (lf 61026184060967) (lf 918828887084204072) (lf 61026184060967) (lf 61026184060967)) (node (lf 14027399365) (lf 140754334040102) (lf 14027399365) (lf 14027399365)) (node (lf 139654017663150) (lf 114361021104176) (lf 139654017663150) (lf 139654017663150))) (node (node (lf 15944596496403) (lf 918828892922937388) (lf 15944596496403) (lf 15944596496403)) (node (lf 101716973740197) (lf 9371846808334429126708) (lf 101716973740197) (lf 101716973740197)) (node (lf 102158438002440724053245970) (lf 140753461534830) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 140753999036600) (lf 9076590809066900946982) (lf 140753999036600) (lf 140753999036600))) (node (node (lf 3825410057) (lf 117658213859356) (lf 3825410057) (lf 3825410057)) (node (lf 101717107974297) (lf 738675560435449868) (lf 101717107974297) (lf 101717107974297)) (node (lf 1663131) (lf 9076680864566774104072) (lf 1663131) (lf 1663131)) (lf 3522847)) (node (node (lf 1035923583015338118) (lf 123159530176596) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 12819292335) (lf 1071941933532561430) (lf 12819292335) (lf 12819292335)) (node (lf 16443613413) (lf 8560027921910960783380) (lf 16443613413) (lf 16443613413)) (lf 3359067)))) (node (node (node (node (lf 1204357) (lf 3375473) (lf 1204357) (lf 1204357)) (node (lf 57728186064937) (lf 7822194189957278826520) (lf 57728186064937) (lf 57728186064937)) (node (lf 1153027620231119024) (lf 15973179502) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 16040911015) (lf 114359276273686) (lf 16040911015) (lf 16040911015))) (node (node (lf 2885787659) (lf 89620398538776) (lf 2885787659) (lf 2885787659)) (node (lf 8781505959783715651750) (lf 1144024264971190312) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 59928551661581) (lf 1130517868027969592) (lf 59928551661581) (lf 59928551661581)) (node (lf 16577880243) (lf 129756331606096) (lf 16577880243) (lf 16577880243))) (node (node (lf 117110136316053) (lf 900819985864613942) (lf 117110136316053) (lf 117110136316053)) (node (lf 31339772698647) (lf 9371864829330008408128) (lf 31339772698647) (lf 31339772698647)) (node (lf 1098999269653364932) (lf 6124994647185017716744) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 9445881521099733975230) (lf 7674728336952530599984) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 990878240020267148) (lf 116559775957036) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1548443) (lf 738675560569667598) (lf 1548443) (lf 1548443)) (node (lf 17114603743) (lf 101164465455116) (lf 17114603743) (lf 17114603743)) (lf 3408175))) (node (node (node (lf 4630618117) (lf 3449251) (lf 4630618117) (lf 4630618117)) (node (lf 26941055082509) (lf 7896071238244798824472) (lf 26941055082509) (lf 26941055082509)) (node (lf 117111478853765) (lf 1062939682415673380) (lf 117111478853765) (lf 117111478853765)) (node (lf 9224444023324234301610) (lf 7674674279463350894614) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 112710479093893) (lf 1143997876692082712) (lf 112710479093893) (lf 112710479093893)) (node (lf 106114751783085) (lf 8265042159511796252716) (lf 106114751783085) (lf 106114751783085)) (node (lf 8707854109071898132620) (lf 1130534361507938372) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 69826975260727) (lf 6494001601647080685604) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 5838659603) (lf 1144026463994478659) (lf 5838659603) (lf 5838659603)) (node (lf 101717107859607) (lf 16845438984) (lf 101717107859607) (lf 101717107859607)) (node (lf 5839167561) (lf 135249057988616) (lf 5839167561) (lf 5839167561)) (node (lf 3482023) (lf 1153052358839484472) (lf 3482023) (lf 3482023))) (node (node (lf 1466531) (lf 112162266251316) (lf 1466531) (lf 1466531)) (node (lf 4362575901) (lf 747682760227078164) (lf 4362575901) (lf 4362575901)) (node (lf 876611) (lf 130851414065166) (lf 876611) (lf 876611)) (lf 3522875))) (node (node (node (lf 1543577607) (lf 3539327) (lf 1543577607) (lf 1543577607)) (node (lf 130304812916909) (lf 7895981168451274506268) (lf 130304812916909) (lf 130304812916909)) (node (lf 15436791942) (lf 1130517866820010022) (lf 15436791942) (lf 15436791942)) (node (lf 8523735147) (lf 135250937036836) (lf 8523735147) (lf 8523735147))) (node (node (lf 11678113930) (lf 98966985670696) (lf 11678113930) (lf 11678113930)) (node (lf 64325255864371) (lf 9371810776238875213870) (lf 64325255864371) (lf 64325255864371)) (node (lf 5436448841) (lf 1071984265065775208) (lf 5436448841) (lf 5436448841)) (node (lf 16577896681) (lf 8781695104366632828964) (lf 16577896681) (lf 16577896681))) (node (node (lf 963870386017198214) (lf 117657945423896) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 31339772813337) (lf 1071941932593037320) (lf 31339772813337) (lf 31339772813337)) (node (lf 1810643) (lf 1153012773199069192) (lf 1810643) (lf 1810643)) (node (lf 3326231) (lf 1153051260938453072) (lf 3326231) (lf 3326231))) (node (node (lf 30239724216359) (lf 123158187999296) (lf 30239724216359) (lf 30239724216359)) (node (lf 4362592303) (lf 1107970730417373204) (lf 4362592303) (lf 4362592303)) (node (lf 7047258181) (lf 1153003977911222292) (lf 7047258181) (lf 7047258181)) (lf 3490125))) (node (node (node (lf 40134925950981) (lf 13690830883) (lf 40134925950981) (lf 40134925950981)) (node (lf 61026049810447) (lf 900815587817930792) (lf 61026049810447) (lf 61026049810447)) (node (lf 14027399305) (lf 1130511270421233712) (lf 14027399305) (lf 14027399305)) (node (lf 7449976881) (lf 135251742343216) (lf 7449976881) (lf 7449976881))) (node (node (lf 46731190542357) (lf 1144008874291871788) (lf 46731190542357) (lf 46731190542357)) (node (lf 103916265447589) (lf 7379562420672666271798) (lf 103916265447589) (lf 103916265447589)) (node (lf 16309215443) (lf 140753998405750) (lf 16309215443) (lf 16309215443)) (node (lf 2056427) (lf 1153022670817132582) (lf 2056427) (lf 2056427))) (node (node (lf 101715094446217) (lf 11677319208) (lf 101715094446217) (lf 101715094446217)) (node (lf 12416639129) (lf 828747552983023628) (lf 12416639129) (lf 12416639129)) (node (lf 6510321741) (lf 8781587002582412951560) (lf 6510321741) (lf 6510321741)) (lf 3260709)) (node (node (lf 31338833174565) (lf 139653010145376) (lf 31338833174565) (lf 31338833174565)) (node (lf 11806208975238779568176) (lf 11007123492) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 16443547813) (lf 7674638249566820237332) (lf 16443547813) (lf 16443547813)) (lf 3539291)))) (node (node (node (node (lf 1335431) (lf 3178869) (lf 1335431) (lf 1335431)) (node (lf 3154485291) (lf 7084333434206809341976) (lf 3154485291) (lf 3154485291)) (node (lf 680003) (lf 16846340214) (lf 680003) (lf 680003)) (node (lf 1908841) (lf 17181098006) (lf 1908841) (lf 1908841))) (node (node (lf 13624254603) (lf 783715955561054232) (lf 13624254603) (lf 13624254603)) (node (lf 8781505959233624260750) (lf 7084333445201925619756) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 114912724082829) (lf 1071957876786708536) (lf 114912724082829) (lf 114912724082829)) (node (lf 7852679221) (lf 130857453863016) (lf 7852679221) (lf 7852679221))) (node (node (lf 117110136283269) (lf 1008906383028650038) (lf 117110136283269) (lf 117110136283269)) (node (lf 65424633258007) (lf 8265105220901695832128) (lf 65424633258007) (lf 65424633258007)) (node (lf 9003002017000365523092) (lf 8559964864919107715080) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 17249067201) (lf 8707800048277673082928) (lf 17249067201) (lf 17249067201))) (node (node (lf 4228046863) (lf 98967723868206) (lf 4228046863) (lf 4228046863)) (node (lf 1564827) (lf 882790748645785614) (lf 1564827) (lf 1564827)) (node (lf 141302345490641) (lf 1153011673955860492) (lf 141302345490641) (lf 141302345490641)) (lf 3375413))) (node (node (node (lf 9463472261) (lf 3391869) (lf 9463472261) (lf 9463472261)) (node (lf 90671650296583557193433100) (lf 7896125281440327368728) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 954875284611965060) (lf 1098968479434702884) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 892973) (lf 1153029266813255702) (lf 892973) (lf 892973))) (node (node (lf 918820095354028164) (lf 819744752848519196) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 12886352046) (lf 9371900847131911159852) (lf 12886352046) (lf 12886352046)) (node (lf 7449747471) (lf 140750642962500) (lf 7449747471) (lf 7449747471)) (node (lf 17114783987) (lf 1153012775078117412) (lf 17114783987) (lf 17114783987))) (node (node (lf 84023517546404981246148614) (lf 1144031961552699459) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 135801968418967) (lf 1130494775062216712) (lf 135801968418967) (lf 135801968418967)) (node (lf 5839069209) (lf 6789140484234552836104) (lf 5839069209) (lf 5839069209)) (node (lf 3211529) (lf 1153035866970128452) (lf 3211529) (lf 3211529))) (node (node (lf 88255274378863047984037892) (lf 139650057355316) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 499765) (lf 828747553519894548) (lf 499765) (lf 499765)) (node (lf 1990885) (lf 8781388847497343172622) (lf 1990885) (lf 1990885)) (lf 3473729))) (node (node (node (lf 2617434119) (lf 1335336) (lf 2617434119) (lf 2617434119)) (node (lf 8707709976289488486564) (lf 7822230220953321111580) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 44535120437257) (lf 1130533259983028262) (lf 44535120437257) (lf 44535120437257)) (node (lf 8523735087) (lf 107763280150566) (lf 8523735087) (lf 8523735087))) (node (node (lf 10134659219) (lf 109955995164712) (lf 10134659219) (lf 10134659219)) (node (lf 31339638464533) (lf 9371864819434403758126) (lf 31339638464533) (lf 31339638464533)) (node (lf 123159329734856) (lf 1130538761970434152) (lf 123159329734856) (lf 123159329734856)) (node (lf 16577798329) (lf 1153051257985663012) (lf 16577798329) (lf 16577798329))) (node (node (lf 31337759301653) (lf 94568469331996) (lf 31337759301653) (lf 31337759301653)) (node (lf 35737953542185) (lf 1107970729612066824) (lf 35737953542185) (lf 35737953542185)) (node (lf 1827027) (lf 8707655911099364409352) (lf 1827027) (lf 1827027)) (node (lf 3473693) (lf 9003074085033454960744) (lf 3473693) (lf 3473693))) (node (node (lf 88858040197222780681601030) (lf 117661166649416) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 516151) (lf 747682760361295894) (lf 516151) (lf 516151)) (node (lf 7315693605) (lf 107762072190996) (lf 7315693605) (lf 7315693605)) (lf 3342675))) (node (node (node (lf 79791760605869319544422404) (lf 14227767363) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 91277957943850287122169870) (lf 819754091852234792) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 128106595131529) (lf 1130531061630828592) (lf 128106595131529) (lf 128106595131529)) (node (lf 7315726417) (lf 127555697705016) (lf 7315726417) (lf 7315726417))) (node (node (lf 83418980840614172431630340) (lf 900815587817930787) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 134702591025317) (lf 7822320307239519846454) (lf 134702591025317) (lf 134702591025317)) (node (lf 7852433491) (lf 8559919828922833928200) (lf 7852433491) (lf 7852433491)) (node (lf 208914457788476) (lf 9076734924254977064998) (lf 208914457788476) (lf 208914457788476))) (node (node (lf 828746454143238280) (lf 13422362664) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 12953526425) (lf 1044920335097200652) (lf 12953526425) (lf 12953526425)) (node (lf 761941) (lf 8781695088973470040072) (lf 761941) (lf 761941)) (lf 3211559)) (node (node (lf 26940786663433) (lf 7379400274593406222360) (lf 26940786663433) (lf 26940786663433)) (node (lf 1441187619047669808) (lf 11812429872) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 7449944167) (lf 8560117993903508357140) (lf 7449944167) (lf 7449944167)) (lf 3490145))))) (node (node (node (node (node (lf 548871) (lf 3228003) (lf 548871) (lf 548871)) (node (lf 31339370061861) (lf 900803493189976088) (lf 31339370061861) (lf 31339370061861)) (node (lf 141300197728441) (lf 16845930564) (lf 141300197728441) (lf 141300197728441)) (node (lf 7986798631) (lf 8707908119275567382548) (lf 7986798631) (lf 7986798631))) (node (node (lf 83572078723204) (lf 15033720928) (lf 83572078723204) (lf 83572078723204)) (node (lf 97318524477583) (lf 864791188308672552) (lf 97318524477583) (lf 97318524477583)) (node (lf 15772262603) (lf 1130537658700693552) (lf 15772262603) (lf 15772262603)) (node (lf 1657385143260282928) (lf 114362363281476) (lf 1657385143260282928) (lf 1657385143260282928))) (node (node (lf 117108525670547) (lf 1144009973803499566) (lf 117108525670547) (lf 117108525670547)) (node (lf 9002857885867424759972) (lf 9371900852629469298742) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 102762974726246480931749908) (lf 5534689829625983565832) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 210015244632126) (lf 1153052357631524902) (lf 210015244632126) (lf 210015244632126))) (node (node (lf 1269899) (lf 17046683688) (lf 1269899) (lf 1269899)) (node (lf 516147) (lf 1130534357749841932) (lf 516147) (lf 516147)) (node (lf 15101305045) (lf 1153052355618258952) (lf 15101305045) (lf 15101305045)) (lf 3195179))) (node (node (node (lf 1089541) (lf 3342709) (lf 1089541) (lf 1089541)) (node (lf 11745452171) (lf 7084369463003828371480) (lf 11745452171) (lf 11745452171)) (node (lf 97926681079912863791333380) (lf 792723704772952100) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1925227) (lf 6789149499130388987926) (lf 1925227) (lf 1925227))) (node (node (lf 42334217805837) (lf 900803493190197272) (lf 42334217805837) (lf 42334217805837)) (node (lf 35737416622121) (lf 9371756731943835041836) (lf 35737416622121) (lf 35737416622121)) (node (lf 114912724033677) (lf 140749837656120) (lf 114912724033677) (lf 114912724033677)) (node (lf 16443662517) (lf 135255768875116) (lf 16443662517) (lf 16443662517))) (node (node (lf 7822230220957683957892) (lf 918839882200670272) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 93696104703966975552176150) (lf 1130480481410842632) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1540295949585891350) (lf 96766150443016) (lf 1540295949585891350) (lf 1540295949585891350)) (node (lf 3187075) (lf 8707746009480191049784) (lf 3187075) (lf 3187075))) (node (node (lf 303139) (lf 116559910174766) (lf 303139) (lf 303139)) (node (lf 1400987) (lf 1098963530759962638) (lf 1400987) (lf 1400987)) (node (lf 1153045214564942032) (lf 8560226075896518934540) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3178809))) (node (node (node (lf 11074117765) (lf 3539325) (lf 11074117765) (lf 11074117765)) (node (lf 97318390292645) (lf 900805692213231644) (lf 97318390292645) (lf 97318390292645)) (node (lf 14430052487) (lf 792724804284579878) (lf 14430052487) (lf 14430052487)) (node (lf 130307833233612) (lf 96768029491236) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 1171471) (lf 963856087935901724) (lf 1171471) (lf 1171471)) (node (lf 12148170899) (lf 7379517380278345973806) (lf 12148170899) (lf 12148170899)) (node (lf 1712209) (lf 1130534362313244752) (lf 1712209) (lf 1712209)) (node (lf 16577781975) (lf 8560118002699601379364) (lf 16577781975) (lf 16577781975))) (node (node (lf 118209782161559) (lf 95667712540696) (lf 118209782161559) (lf 118209782161559)) (node (lf 9076653869361651925142) (lf 882790748243132424) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1549291054145634328) (lf 1153011673687425032) (lf 1549291054145634328) (lf 1549291054145634328)) (node (lf 3195149) (lf 1153055658179723332) (lf 3195149) (lf 3195149))) (node (node (lf 125906229436549) (lf 117659958689846) (lf 125906229436549) (lf 125906229436549)) (node (lf 12953559213) (lf 1044920335634071572) (lf 12953559213) (lf 12953559213)) (node (lf 1990891) (lf 8781442890692871716878) (lf 1990891) (lf 1990891)) (lf 3195205))) (node (node (node (lf 10134610055) (lf 12080930868) (lf 10134610055) (lf 10134610055)) (node (lf 1433647) (lf 810742494416699432) (lf 1433647) (lf 1433647)) (node (lf 5436416009) (lf 1107976778201088038) (lf 5436416009) (lf 5436416009)) (node (lf 139654017663206) (lf 135251071254566) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 14161436819) (lf 810742501865848876) (lf 14161436819) (lf 14161436819)) (node (lf 93091568025198314593337380) (lf 7379562419573154644020) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 123159329734856) (lf 1130537662861443182) (lf 123159329734856) (lf 123159329734856)) (node (lf 140753999134952) (lf 7674638259462424887334) (lf 140753999134952) (lf 140753999134952))) (node (node (lf 31337759285257) (lf 109961632350236) (lf 31337759285257) (lf 31337759285257)) (node (lf 11511025036863824265240) (lf 698139315498287116) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 2056403) (lf 7674728314962298044424) (lf 2056403) (lf 2056403)) (node (lf 3440927) (lf 1153052362329145452) (lf 3440927) (lf 3440927))) (node (node (lf 127005875364007) (lf 123158993305676) (lf 127005875364007) (lf 127005875364007)) (node (lf 12953575607) (lf 936833944711200790) (lf 12953575607) (lf 12953575607)) (node (lf 16443580645) (lf 135249863294996) (lf 16443580645) (lf 16443580645)) (lf 3277145)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3309929) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 57728185999397) (lf 7084324427007554584600) (lf 57728185999397) (lf 57728185999397)) (node (lf 9445602264933595545776) (lf 16846225512) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 15638257831) (lf 96767089967126) (lf 15638257831) (lf 15638257831))) (node (node (lf 109961364447366) (lf 17046683715) (lf 109961364447366) (lf 109961364447366)) (node (lf 131403384971431) (lf 1144019866924613672) (lf 131403384971431) (lf 131403384971431)) (node (lf 59928820162629) (lf 882806692436803640) (lf 59928820162629) (lf 59928820162629)) (node (lf 16577896691) (lf 135253084520516) (lf 16577896691) (lf 16577896691))) (node (node (lf 117108525703317) (lf 1008905283517022260) (lf 117108525703317) (lf 117108525703317)) (node (lf 9002857885867424645268) (lf 7896107289032050409536) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 134705007206597) (lf 1153002877594271752) (lf 134705007206597) (lf 134705007206597)) (node (lf 141304358887615) (lf 8560118009296671146032) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 10478164998020038557708) (lf 105564659515436) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 1564861) (lf 698139315632504846) (lf 1564861) (lf 1564861)) (node (lf 14832803997) (lf 8707529812508821061644) (lf 14832803997) (lf 14832803997)) (lf 3440941))) (node (node (node (lf 4630585349) (lf 3277175) (lf 4630585349) (lf 4630585349)) (node (lf 59926672416811) (lf 7896026202248525037592) (lf 59926672416811) (lf 59926672416811)) (node (lf 125907840344261) (lf 882795697320525860) (lf 125907840344261) (lf 125907840344261)) (node (lf 15906726059) (lf 6789194535126662774806) (lf 15906726059) (lf 15906726059))) (node (node (lf 112710479093899) (lf 963859940656201752) (lf 112710479093899) (lf 112710479093899)) (node (lf 3288703017) (lf 9371810775139363586092) (lf 3288703017) (lf 3288703017)) (node (lf 8707854109071898132676) (lf 1130531062973005892) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 134705544077493) (lf 135256305746036) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 5838675991) (lf 1144024264971190307) (lf 5838675991) (lf 5838675991)) (node (lf 135802102669491) (lf 698140414741495816) (lf 135802102669491) (lf 135802102669491)) (node (lf 16577650839) (lf 127552476479496) (lf 16577650839) (lf 16577650839)) (node (lf 3318163) (lf 8707908139066776682552) (lf 3318163) (lf 3318163))) (node (node (lf 1351843) (lf 100067638165556) (lf 1351843) (lf 1351843)) (node (lf 1548349) (lf 16845537300) (lf 1548349) (lf 1548349)) (node (lf 942181) (lf 91268994875406) (lf 942181) (lf 942181)) (lf 3359035))) (node (node (node (lf 13221798021) (lf 3441023) (lf 13221798021) (lf 13221798021)) (node (lf 97318390243469) (lf 7084324429206577840156) (lf 97318390243469) (lf 97318390243469)) (node (lf 14362935430) (lf 882796796832153638) (lf 14362935430) (lf 14362935430)) (node (lf 1067481769849749676) (lf 127554355527716) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 122887) (lf 1144000075715338268) (lf 122887) (lf 122887)) (node (lf 8929043885775664726162) (lf 7379562416274619760686) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 663625) (lf 140751448268880) (lf 663625) (lf 663625)) (node (lf 140204310192311) (lf 8707745998485074772004) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 963853893275631750) (lf 109961363914776) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 1515577) (lf 1044920334828765192) (lf 1515577) (lf 1515577)) (node (lf 761931) (lf 8560036922513145774088) (lf 761931) (lf 761931)) (node (lf 3277077) (lf 9076843033735778336848) (lf 3277077) (lf 3277077))) (node (node (lf 1026919682161262724) (lf 112163071557696) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 12684992669) (lf 1130534358286712852) (lf 12684992669) (lf 12684992669)) (node (lf 1876069) (lf 82473304375316) (lf 1876069) (lf 1876069)) (lf 3342661))) (node (node (node (lf 1237127) (lf 12885450816) (lf 1237127) (lf 1237127)) (node (lf 61026184060943) (lf 954857684640038952) (lf 61026184060943) (lf 61026184060943)) (node (lf 15638012101) (lf 828759098861748272) (lf 15638012101) (lf 15638012101)) (node (lf 139654017630382) (lf 127555160834096) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 29139004465171) (lf 954857689941966892) (lf 29139004465171) (lf 29139004465171)) (node (lf 101716973740181) (lf 7822338320538517733428) (lf 101716973740181) (lf 101716973740181)) (node (lf 14430150867) (lf 1108019659154571380) (lf 14430150867) (lf 14430150867)) (node (lf 140753864818872) (lf 7674674288259443916838) (lf 140753864818872) (lf 140753864818872))) (node (node (lf 84122774184073) (lf 123155772080156) (lf 84122774184073) (lf 84122774184073)) (node (lf 12416639157) (lf 747682759690207244) (lf 12416639157) (lf 12416639157)) (node (lf 9224371956932425629850) (lf 1153029265873731592) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3178789)) (node (node (lf 1035927981061849222) (lf 139652204838996) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 17114325175) (lf 1098963531296833558) (lf 17114325175) (lf 17114325175)) (node (lf 15906676933) (lf 6494001592850987663380) (lf 15906676933) (lf 15906676933)) (lf 3391835)))) (node (node (node (node (lf 1335429) (lf 3408241) (lf 1335429) (lf 1335429)) (node (lf 57727649128457) (lf 7895981166252251250712) (lf 57727649128457) (lf 57727649128457)) (node (lf 1153027620096901296) (lf 16846274670) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 2023655) (lf 127553416003606) (lf 2023655) (lf 2023655))) (node (node (lf 2885804043) (lf 774702701744513048) (lf 2885804043) (lf 2885804043)) (node (lf 8781442908838841073806) (lf 954875276826345512) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 100344827939109294114947140) (lf 1044936279022436408) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16309182643) (lf 130855843250256) (lf 16309182643) (lf 16309182643))) (node (node (lf 99516339626117) (lf 918834384642531382) (lf 99516339626117) (lf 99516339626117)) (node (lf 65424767508519) (lf 7896161332227578953792) (lf 65424767508519) (lf 65424767508519)) (node (lf 990909030104334484) (lf 6789077433839769534472) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 9445881521099197104318) (lf 8560172052492199690288) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 990895282651873428) (lf 117659287601196) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 2056381) (lf 747682759824424974) (lf 2056381) (lf 2056381)) (node (lf 17114587351) (lf 127552744914956) (lf 17114587351) (lf 17114587351)) (lf 3457327))) (node (node (node (lf 2483200005) (lf 3187075) (lf 2483200005) (lf 2483200005)) (node (lf 59926672416805) (lf 8265006119719660945432) (lf 59926672416805) (lf 59926672416805)) (node (lf 125908377247941) (lf 1130533259848810532) (lf 125908377247941) (lf 125908377247941)) (node (lf 1941613) (lf 8707691947592964833302) (lf 1941613) (lf 1941613))) (node (node (lf 112711552835717) (lf 89620666974236) (lf 112711552835717) (lf 112711552835717)) (node (lf 105564995961004) (lf 9371846803936382615596) (lf 105564995961004) (lf 105564995961004)) (node (lf 8707854107422429315212) (lf 1098986071620747332) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 69826975162423) (lf 6789149506826970382372) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 3691175943) (lf 963886874261880867) (lf 3691175943) (lf 3691175943)) (node (lf 135802102669479) (lf 738675560167014408) (lf 135802102669479) (lf 135802102669479)) (node (lf 5839167513) (lf 17180983304) (lf 5839167513) (lf 5839167513)) (node (lf 3514795) (lf 1153055657374416952) (lf 3514795) (lf 3514795))) (node (node (lf 1351717) (lf 116560312827956) (lf 1351717) (lf 1351717)) (node (lf 532541) (lf 1130494775867523092) (lf 532541) (lf 532541)) (node (lf 106994141370981130044981282) (lf 135249460641806) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3350935))) (node (node (node (lf 2617319431) (lf 10939990040) (lf 2617319431) (lf 2617319431)) (node (lf 130304007577741) (lf 9371720694350722990108) (lf 130304007577741) (lf 130304007577741)) (node (lf 1646665) (lf 1044926383417786406) (lf 1646665) (lf 1646665)) (node (lf 8523735143) (lf 17181212708) (lf 8523735143) (lf 8523735143))) (node (node (lf 11678113926) (lf 98960543219752) (lf 11678113926) (lf 11678113926)) (node (lf 29140480991253) (lf 7527172397661583638574) (lf 29140480991253) (lf 29140480991253)) (node (lf 6510223437) (lf 1130534363923857512) (lf 6510223437) (lf 6510223437)) (node (lf 16577896633) (lf 9076843009546522525732) (lf 16577896633) (lf 16577896633))) (node (node (lf 963870385950048390) (lf 123155503644696) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 35737953558569) (lf 1130534357481406472) (lf 35737953558569) (lf 35737953558569)) (node (lf 1810635) (lf 6789194527430081380360) (lf 1810635) (lf 1810635)) (node (lf 3375389) (lf 1153052360450097232) (lf 3375389) (lf 3375389))) (node (node (lf 56628003282983) (lf 139650862661696) (lf 56628003282983) (lf 56628003282983)) (node (lf 532543) (lf 10403102742) (lf 532543) (lf 532543)) (node (lf 7047258149) (lf 91269397528596) (lf 7047258149) (lf 7047258149)) (lf 3408207))) (node (node (node (lf 9740061028098481635332) (lf 13691543628) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 61026049777679) (lf 918829986595848232) (lf 61026049777679) (lf 61026049777679)) (node (lf 15638012041) (lf 936845489918836784) (lf 15638012041) (lf 15638012041)) (node (lf 7449944145) (lf 17181311024) (lf 7449944145) (lf 7449944145))) (node (node (lf 46732801155093) (lf 810743601377476654) (lf 46732801155093) (lf 46732801155093)) (node (lf 103916265447573) (lf 7822284278442500816950) (lf 103916265447573) (lf 103916265447573)) (node (lf 14430134419) (lf 140754334695542) (lf 14430134419) (lf 14430134419)) (node (lf 208914994790492) (lf 8707745999584586399782) (lf 208914994790492) (lf 208914994790492))) (node (node (lf 828746454143238280) (lf 12080021544) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 106115288703129) (lf 882790748511567884) (lf 106115288703129) (lf 106115288703129)) (node (lf 794717) (lf 9076734907762302648328) (lf 794717) (lf 794717)) (lf 3309861)) (node (node (lf 22542605918217) (lf 702645107438092312) (lf 22542605918217) (lf 22542605918217)) (node (lf 11806208975238779568176) (lf 16845668388) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 15369543845) (lf 8560081965106489327636) (lf 15369543845) (lf 15369543845)) (lf 3318163)))) (node (node (node (node (lf 1204363) (lf 3195253) (lf 1204363) (lf 1204363)) (node (lf 90068884478223274941366282) (lf 7527055291976643887128) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1613893) (lf 2097307) (lf 1613893) (lf 1613893)) (node (lf 13282128667113555558440) (lf 6125057705276382412822) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 13624270987) (lf 810737553325326360) (lf 13624270987) (lf 13624270987)) (node (lf 1450033) (lf 7822203208151649861676) (lf 1450033) (lf 1450033)) (node (lf 130305886871749) (lf 1130534360702631992) (lf 130305886871749) (lf 130305886871749)) (node (lf 7852564533) (lf 135255500439656) (lf 7852564533) (lf 7852564533))) (node (node (lf 6641530511650192507012) (lf 1144014371850010678) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 65424633159703) (lf 8265096218100487585864) (lf 65424633159703) (lf 65424633159703)) (node (lf 1098999269653250196) (lf 8707538817509052563464) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 141304358772929) (lf 8781587024572645507120) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 157234323701774) (lf 100067235512366) (lf 157234323701774) (lf 157234323701774)) (node (lf 2056383) (lf 936833944174329870) (lf 2056383) (lf 2056383)) (node (lf 141302345474257) (lf 8560036924712169029644) (lf 141302345474257) (lf 141302345474257)) (lf 3424565))) (node (node (node (lf 10000343173) (lf 3416479) (lf 10000343173) (lf 10000343173)) (node (lf 90673421238059478307651620) (lf 8265060162915189489688) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1026932878649892996) (lf 1130537657895387172) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 7315497005) (lf 8560226081394077073430) (lf 7315497005) (lf 7315497005))) (node (node (lf 918828891447050372) (lf 864776894858919964) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 12886352044) (lf 9371909854331165917228) (lf 12886352044) (lf 12886352044)) (node (lf 7449698319) (lf 1044949473161969744) (lf 7449698319) (lf 7449698319)) (node (lf 16577880279) (lf 6789194542823244169252) (lf 16577880279) (lf 16577880279))) (node (node (lf 100615582834835) (lf 1144037461594194016) (lf 100615582834835) (lf 100615582834835)) (node (lf 105015642742935) (lf 792718755695558664) (lf 105015642742935) (lf 105015642742935)) (node (lf 6510256201) (lf 8560027915313891016712) (lf 6510256201) (lf 6510256201)) (node (lf 3260681) (lf 8707908145663846449220) (lf 3260681) (lf 3260681))) (node (node (lf 88255274414891845003001860) (lf 105565330604086) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 4094009373) (lf 1130504671472320532) (lf 4094009373) (lf 4094009373)) (node (lf 1876131) (lf 1153011674090078222) (lf 1876131) (lf 1876131)) (lf 3506497))) (node (node (node (lf 9597689991) (lf 11543085091) (lf 9597689991) (lf 9597689991)) (node (lf 8707655931444491223180) (lf 7379517370382741323804) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 7047028805) (lf 1071947981182058534) (lf 7047028805) (lf 7047028805)) (node (lf 909359) (lf 114360350015526) (lf 909359) (lf 909359))) (node (node (lf 12013707411) (lf 116559171977256) (lf 12013707411) (lf 12013707411)) (node (lf 64325255864357) (lf 9371909855430677545006) (lf 64325255864357) (lf 64325255864357)) (node (lf 123159329734856) (lf 140753058881640) (lf 123159329734856) (lf 123159329734856)) (node (lf 17248985321) (lf 1153052357497307172) (lf 17248985321) (lf 17248985321))) (node (node (lf 1677910037) (lf 95667980976156) (lf 1677910037) (lf 1677910037)) (node (lf 35737953542169) (lf 1130538755527983112) (lf 35737953542169) (lf 35737953542169)) (node (lf 1827019) (lf 7674674271766769500168) (lf 1827019) (lf 1827019)) (node (lf 3490077) (lf 1153051262549065832) (lf 3490077) (lf 3490077))) (node (node (lf 88859811084653856798556166) (lf 123158724870216) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8523341879) (lf 792718756635082774) (lf 8523341879) (lf 8523341879)) (node (lf 7852564549) (lf 114359142055956) (lf 7852564549) (lf 7852564549)) (lf 3424597))) (node (node (node (lf 9740205152083657170950) (lf 14362001443) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 91277957943850287122137102) (lf 864790088797028392) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 128107132035209) (lf 1062946279485440048) (lf 128107132035209) (lf 128107132035209)) (node (lf 7315726385) (lf 129754720993336) (lf 7315726385) (lf 7315726385))) (node (node (lf 86321931657363) (lf 900815593925050414) (lf 86321931657363) (lf 86321931657363)) (node (lf 134702591025301) (lf 7896107283534492270646) (lf 134702591025301) (lf 134702591025301)) (node (lf 7852433477) (lf 1152998479547695112) (lf 7852433477) (lf 7852433477)) (node (lf 1711431637323710524) (lf 8707908129171172032550) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 101165338640520) (lf 13690830888) (lf 101165338640520) (lf 101165338640520)) (node (lf 864792845495992472) (lf 1130531059214909452) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 6241820701) (lf 9076842994153359736840) (lf 6241820701) (lf 6241820701)) (lf 3260711)) (node (node (lf 57727649128487) (lf 774702701744554008) (lf 57727649128487) (lf 57727649128487)) (node (lf 1441187618913452080) (lf 16845766704) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 7986815079) (lf 9076626827968315326484) (lf 7986815079) (lf 7986815079)) (lf 3514795))))) (node (node (node (node (node (lf 548875) (lf 3178857) (lf 548875) (lf 548875)) (node (lf 26940786647049) (lf 1008889885857480728) (lf 26940786647049) (lf 26940786647049)) (node (lf 141300197728433) (lf 13959913552) (lf 141300197728433) (lf 141300197728433)) (node (lf 16040927463) (lf 1153049057888632852) (lf 16040927463) (lf 16040927463))) (node (node (lf 900803497552822404) (lf 15033172035) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 131403519221927) (lf 900819985864507432) (lf 131403519221927) (lf 131403519221927)) (node (lf 13758980235) (lf 1107982275759226928) (lf 13758980235) (lf 13758980235)) (node (lf 1657385142991847472) (lf 127556503011396) (lf 1657385142991847472) (lf 1657385142991847472))) (node (node (lf 117110136283283) (lf 819754099167117364) (lf 117110136283283) (lf 117110136283283)) (node (lf 9002857885867424759956) (lf 9371909859828724056118) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 134704470319301) (lf 81372987424776) (lf 134704470319301) (lf 134704470319301)) (node (lf 1720444884563640382) (lf 1153055656166457382) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 1286173) (lf 95669054717996) (lf 1286173) (lf 1286173)) (node (lf 516139) (lf 1098963530625744908) (lf 516139) (lf 516139)) (node (lf 15101305037) (lf 1153055654153191432) (lf 15101305037) (lf 15101305037)) (lf 3244331))) (node (node (node (lf 872488965) (lf 3162487) (lf 872488965) (lf 872488965)) (node (lf 15772016811) (lf 7379517368183718068248) (lf 15772016811) (lf 15772016811)) (node (lf 97926681115941660810297348) (lf 1130500274499485732) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7449976939) (lf 7231871356900223533078) (lf 7449976939) (lf 7449976939))) (node (node (lf 9887797112474035109892) (lf 918823944382414872) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 3288719401) (lf 9371765739143089799212) (lf 3288719401) (lf 3288719401)) (node (lf 130306155323533) (lf 936856485035114564) (lf 130306155323533) (lf 130306155323533)) (node (lf 16443547861) (lf 17181802604) (lf 16443547861) (lf 16443547861))) (node (node (lf 7822230220957885309060) (lf 954868679756505152) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 93696104730989123407757334) (lf 698136016694919176) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 16577650899) (lf 101164197019656) (lf 16577650899) (lf 16577650899)) (node (lf 3195139) (lf 1153029269094957112) (lf 3195139) (lf 3195139))) (node (node (lf 319523) (lf 117659421818926) (lf 319523) (lf 319523)) (node (lf 2056363) (lf 1107970730014720014) (lf 2056363) (lf 2056363)) (node (lf 140752589668560) (lf 8707908114877520871436) (lf 140752589668560) (lf 140752589668560)) (lf 3211577))) (node (node (node (lf 13221601413) (lf 3359103) (lf 13221601413) (lf 13221601413)) (node (lf 97318390292621) (lf 918820090991149084) (lf 97318390292621) (lf 97318390292621)) (node (lf 15503794311) (lf 1130500274633703462) (lf 15503794311) (lf 15503794311)) (node (lf 130307833233580) (lf 101166076067876) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 3154239499) (lf 963859940924637212) (lf 3154239499) (lf 3154239499)) (node (lf 16308936883) (lf 7527091332868290822190) (lf 16308936883) (lf 16308936883)) (node (lf 6510223437) (lf 1098992668690514000) (lf 6510223437) (lf 6510223437)) (node (lf 16577781943) (lf 8707691955289546227748) (lf 16577781943) (lf 16577781943))) (node (node (lf 118209782145171) (lf 98966247473176) (lf 118209782145171) (lf 118209782145171)) (node (lf 9076626847213796245654) (lf 1130511267736879112) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1549285556453179416) (lf 6494001586253917896712) (lf 1549285556453179416) (lf 1549285556453179416)) (node (lf 3244301) (lf 8707908152260916215888) (lf 3244301) (lf 3244301))) (node (node (lf 810742502000967812) (lf 123157516910646) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 12953559197) (lf 1130531059751780372) (lf 12953559197) (lf 12953559197)) (node (lf 1925283) (lf 8781587005880947834894) (lf 1925283) (lf 1925283)) (lf 3227973))) (node (node (node (lf 11208351879) (lf 12215148598) (lf 11208351879) (lf 11208351879)) (node (lf 26941189349415) (lf 864785690750451752) (lf 26941189349415) (lf 26941189349415)) (node (lf 57729796874249) (lf 1130538757541249062) (lf 57729796874249) (lf 57729796874249)) (node (lf 1144045712696983726) (lf 17181229094) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 7748434236364146507923) (lf 819749701120606252) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 93091568025198314593337364) (lf 7527136372163099492404) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1728595) (lf 1108016360619688046) (lf 1728595) (lf 1728595)) (node (lf 140753999134904) (lf 8560081975002093977638) (lf 140753999134904) (lf 140753999134904))) (node (node (lf 1677893641) (lf 112160655638556) (lf 1677893641) (lf 1677893641)) (node (lf 11511056563710483300376) (lf 698140415009931276) (lf 11511056563710483300376) (lf 11511056563710483300376)) (node (lf 1728667) (lf 8560172030501967134728) (lf 1728667) (lf 1728667)) (node (lf 3473695) (lf 1153055660864077932) (lf 3473695) (lf 3473695))) (node (node (lf 127005338427527) (lf 139651667968076) (lf 127005338427527) (lf 127005338427527)) (node (lf 12953575599) (lf 1044920335768289302) (lf 12953575599) (lf 12953575599)) (node (lf 15638241477) (lf 17181081620) (lf 15638241477) (lf 15638241477)) (lf 3293529)))) (node (node (node (node (lf 1106053) (lf 3342697) (lf 1106053) (lf 1106053)) (node (lf 57727112224777) (lf 7379472332187444281368) (lf 57727112224777) (lf 57727112224777)) (node (lf 1153027620231151800) (lf 15838961772) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16577847527) (lf 101165136543766) (lf 16577847527) (lf 16577847527))) (node (node (lf 109961364447364) (lf 734172511369134104) (lf 109961364447364) (lf 109961364447364)) (node (lf 131403384938639) (lf 954873077803057192) (lf 131403384938639) (lf 131403384938639)) (node (lf 44535388872717) (lf 1130511270958104632) (lf 44535388872717) (lf 44535388872717)) (node (lf 16443662547) (lf 17181474884) (lf 16443662547) (lf 16443662547))) (node (node (lf 99516071190661) (lf 1144013272338382900) (lf 99516071190661) (lf 99516071190661)) (node (lf 1499191) (lf 9371846814931498893376) (lf 1499191) (lf 1499191)) (node (lf 121510330671253) (lf 82472499068936) (lf 121510330671253) (lf 121510330671253)) (node (lf 9445881521099734106334) (lf 8707691961886615994416) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 103914386137229) (lf 109962706092076) (lf 103914386137229) (lf 103914386137229)) (node (lf 1548467) (lf 698140415144149006) (lf 1548467) (lf 1548467)) (node (lf 14832738461) (lf 8707538819708075819020) (lf 14832738461) (lf 14832738461)) (lf 3457325))) (node (node (node (lf 1409392645) (lf 3309943) (lf 1409392645) (lf 1409392645)) (node (lf 24741897609229) (lf 7527136356769936703512) (lf 24741897609229) (lf 24741897609229)) (node (lf 112713432342661) (lf 1130511269615927332) (lf 112713432342661) (lf 112713432342661)) (node (lf 16040943819) (lf 8707655918795945803798) (lf 16040943819) (lf 16040943819))) (node (node (lf 112711552835723) (lf 963853888912908312) (lf 112711552835723) (lf 112711552835723)) (node (lf 4362477613) (lf 7527172396562072010796) (lf 4362477613) (lf 4362477613)) (node (lf 8117504253868195217548) (lf 1130533261996294212) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1103514964915290292) (lf 17181868148) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 47832447000599) (lf 1144024264971190339) (lf 47832447000599) (lf 47832447000599)) (node (lf 105015777091751) (lf 1130485978969063432) (lf 105015777091751) (lf 105015777091751)) (node (lf 1108007568553951382) (lf 129751499767816) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3326211) (lf 1153049060304551992) (lf 3326211) (lf 3326211))) (node (node (lf 1368227) (lf 105565196386356) (lf 1368227) (lf 1368227)) (node (lf 4362575925) (lf 738675560972320788) (lf 4362575925) (lf 4362575925)) (node (lf 827427) (lf 96766553096206) (lf 827427) (lf 827427)) (lf 3391803))) (node (node (node (lf 1105927) (lf 3473791) (lf 1105927) (lf 1105927)) (node (lf 130304007577765) (lf 7379472334386467536924) (lf 130304007577765) (lf 130304007577765)) (node (lf 15436677254) (lf 1130511269750145062) (lf 15436677254) (lf 15436677254)) (node (lf 130307430383788) (lf 129753378816036) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 385039) (lf 94568939094056) (lf 385039) (lf 385039)) (node (lf 1482805) (lf 7527136368864564609070) (lf 1482805) (lf 1482805)) (node (lf 794705) (lf 140754334384208) (lf 794705) (lf 794705)) (node (lf 9372058511608756486326) (lf 1153029267752779812) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 963870386017198226) (lf 112160387203096) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 35737953558581) (lf 1130531058946473992) (lf 35737953558581) (lf 35737953558581)) (node (lf 190221686292554) (lf 8707610875103090622472) (lf 190221686292554) (lf 190221686292554)) (node (lf 3162391) (lf 1153049061915164752) (lf 3162391) (lf 3162391))) (node (node (lf 8412526040113556504708) (lf 116561118134336) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1564735) (lf 1098963531162615828) (lf 1564735) (lf 1564735)) (node (lf 7315726437) (lf 6789077440436839301140) (lf 7315726437) (lf 7315726437)) (lf 3375437))) (node (node (node (lf 1368199) (lf 13422362659) (lf 1368199) (lf 1368199)) (node (lf 25841409253391) (lf 963864884028997672) (lf 25841409253391) (lf 25841409253391)) (node (lf 13490495625) (lf 1130504673351368752) (lf 13490495625) (lf 13490495625)) (node (lf 7449976937) (lf 129754184122416) (lf 7449976937) (lf 7449976937))) (node (node (lf 46731190509587) (lf 963864884028997667) (lf 46731190509587) (lf 46731190509587)) (node (lf 99517816152213) (lf 9371864822732938641460) (lf 99517816152213) (lf 99517816152213)) (node (lf 16309199059) (lf 1130538762775740532) (lf 16309199059) (lf 16309199059)) (node (lf 2089211) (lf 8560118003799113007142) (lf 2089211) (lf 2089211))) (node (node (lf 101715094462613) (lf 139648446742556) (lf 101715094462613) (lf 101715094462613)) (node (lf 106115288719513) (lf 792718755963994124) (lf 106115288719513) (lf 106115288719513)) (node (lf 1810525) (lf 8560226073697495678984) (lf 1810525) (lf 1810525)) (lf 3195173)) (node (node (lf 8486322024707295297670) (lf 123159664394326) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 17114325167) (lf 1107970730551590934) (lf 17114325167) (lf 17114325167)) (node (lf 15906676901) (lf 6789149498030877360148) (lf 15906676901) (lf 15906676901)) (lf 3473755)))) (node (node (node (node (lf 1138823) (lf 3457393) (lf 1138823) (lf 1138823)) (node (lf 57728185999369) (lf 9371720692151699734552) (lf 57728185999369) (lf 57728185999369)) (node (lf 565315) (lf 16846323828) (lf 565315) (lf 565315)) (node (lf 16577781927) (lf 130851950936086) (lf 16577781927) (lf 16577781927))) (node (node (lf 9597722763) (lf 774708756306296856) (lf 9597722763) (lf 9597722763)) (node (lf 8781505959783715651726) (lf 1144030862041055272) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 100344827939109294114947084) (lf 1130531062167699512) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 9224480056519836713138) (lf 135253889826896) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 117108525670533) (lf 954863187500105782) (lf 117108525670533) (lf 117108525670533)) (node (lf 65424767508503) (lf 8265096213702441074752) (lf 65424767508503) (lf 65424767508503)) (node (lf 1098999269653364884) (lf 7231799291609604079624) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 9408965512754617893054) (lf 8707746005082144538672) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 990895282651873420) (lf 123156845821996) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 1564851) (lf 792718756098211854) (lf 1564851) (lf 1564851)) (node (lf 1843297) (lf 129751768203276) (lf 1843297) (lf 1843297)) (lf 3506479))) (node (node (node (lf 4630683653) (lf 3219847) (lf 4630683653) (lf 4630683653)) (node (lf 59926672416781) (lf 9371846792941266337816) (lf 59926672416781) (lf 59926672416781)) (node (lf 117111747289221) (lf 1071946881670430756) (lf 117111747289221) (lf 117111747289221)) (node (lf 893035) (lf 1153022669743390742) (lf 893035) (lf 893035))) (node (node (lf 112711552966797) (lf 774708756574732316) (lf 112711552966797) (lf 112711552966797)) (node (lf 11879694508) (lf 7822338316140471222316) (lf 11879694508) (lf 11879694508)) (node (lf 8707854109071898083468) (lf 1107993270875504708) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 69826975031351) (lf 8560036937906308562980) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 5838659591) (lf 1144030864524427348) (lf 5838659591) (lf 5838659591)) (node (lf 135802102669463) (lf 1130493675550572552) (lf 135802102669463) (lf 135802102669463)) (node (lf 6510272585) (lf 6125057697579801018376) (lf 6510272585) (lf 6510272585)) (node (lf 3547567) (lf 8560226106682844512324) (lf 3547567) (lf 3547567))) (node (node (lf 29140078370853) (lf 117659824472116) (lf 29140078370853) (lf 29140078370853)) (node (lf 4094074925) (lf 792718756500865044) (lf 4094074925) (lf 4094074925)) (node (lf 1892581) (lf 17181032462) (lf 1892581) (lf 1892581)) (lf 3375425))) (node (node (node (lf 1543626759) (lf 10940022812) (lf 1543626759) (lf 1543626759)) (node (lf 130303739076749) (lf 7379481341585722294300) (lf 130303739076749) (lf 130303739076749)) (node (lf 5436416069) (lf 1130531060959739942) (lf 5436416069) (lf 5436416069)) (node (lf 7449927727) (lf 96768163708966) (lf 7449927727) (lf 7449927727))) (node (node (lf 95667109314694) (lf 100066497314856) (lf 95667109314694) (lf 95667109314694)) (node (lf 64324987412517) (lf 9371846805035894243374) (lf 64324987412517) (lf 64324987412517)) (node (lf 6510223433) (lf 1130537662458789992) (lf 6510223433) (lf 6510223433)) (node (lf 17249001705) (lf 1153049058962374692) (lf 17249001705) (lf 17249001705))) (node (node (lf 1253401) (lf 139648178307096) (lf 1253401) (lf 1253401)) (node (lf 35737953558553) (lf 1098963530357309448) (lf 35737953558553) (lf 35737953558553)) (node (lf 2056413) (lf 7674638242969750470664) (lf 2056413) (lf 2056413)) (node (lf 3391773) (lf 1153055658985029712) (lf 3391773) (lf 3391773))) (node (node (lf 56628540153895) (lf 112163608428616) (lf 56628540153895) (lf 56628540153895)) (node (lf 8523358271) (lf 16845553686) (lf 8523358271) (lf 8523358271)) (node (lf 7852630117) (lf 96766955749396) (lf 7852630117) (lf 7852630117)) (lf 3457359))) (node (node (node (lf 9740205143286557491204) (lf 13690830915) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 91277957943850287122169894) (lf 963865983540641832) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 128107132035269) (lf 1130517867491098672) (lf 128107132035269) (lf 128107132035269)) (node (lf 7449944113) (lf 107764488110136) (lf 7449944113) (lf 7449944113))) (node (node (lf 29139004465157) (lf 819750800632234030) (lf 29139004465157) (lf 29139004465157)) (node (lf 134702859493557) (lf 9371810780636921724982) (lf 134702859493557) (lf 134702859493557)) (node (lf 1089988771796639890) (lf 6124949611188743929864) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 208914994790460) (lf 1153029267886997542) (lf 208914994790460) (lf 208914994790460))) (node (node (lf 84122707067016) (lf 12214255656) (lf 84122707067016) (lf 84122707067016)) (node (lf 12953526453) (lf 936833944040112140) (lf 12953526453) (lf 12953526453)) (node (lf 6510321693) (lf 1153035862943596552) (lf 6510321693) (lf 6510321693)) (lf 3326245)) (node (node (lf 57727112241189) (lf 6346382606463792283672) (lf 57727112241189) (lf 57727112241189)) (node (lf 1441187619047702584) (lf 11141341222) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 9003074085041038983332) (lf 8707655917696434176020) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3375457)))) (node (node (node (node (lf 1335435) (lf 3228021) (lf 1335435) (lf 1335435)) (node (lf 11745468587) (lf 9371729699350954491928) (lf 11745468587) (lf 11745468587)) (node (lf 46734412161093) (lf 2097403) (lf 46734412161093) (lf 46734412161093)) (node (lf 15638257865) (lf 8560027923010472411158) (lf 15638257865) (lf 15638257865))) (node (node (lf 7453250302387237781643) (lf 819744752580083736) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 26941189365801) (lf 7084360466799689891884) (lf 26941189365801) (lf 26941189365801)) (node (lf 112713566560397) (lf 1098979474550980664) (lf 112713566560397) (lf 112713566560397)) (node (lf 7852433461) (lf 17181769832) (lf 7852433461) (lf 7852433461))) (node (node (lf 7822122132367603810436) (lf 1144014369366499382) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 93694038668630720082395158) (lf 9371900862525073948744) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1761367) (lf 1153003977105915912) (lf 1761367) (lf 1761367)) (node (lf 17248821441) (lf 8707908134668730171440) (lf 17248821441) (lf 17248821441))) (node (node (lf 19193643030) (lf 105564793733166) (lf 19193643030) (lf 19193643030)) (node (lf 1466539) (lf 1044920335231418382) (lf 1466539) (lf 1466539)) (node (lf 1153045214564942032) (lf 8560081960708442816524) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3473717))) (node (node (node (lf 11074084997) (lf 3441021) (lf 11074084997) (lf 11074084997)) (node (lf 90673421184014633310388236) (lf 9371864807339775852568) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 1026937276696404100) (lf 1107975678689460260) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 7315497005) (lf 8707908120375079010326) (lf 7315497005) (lf 7315497005))) (node (node (lf 918828892453707914) (lf 900805692213452828) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 1466419) (lf 7084360467899201519662) (lf 1466419) (lf 1466419)) (node (lf 183625824469066) (lf 1130531063778312272) (lf 183625824469066) (lf 183625824469066)) (node (lf 16577880247) (lf 8560081973902582349860) (lf 16577880247) (lf 16577880247))) (node (node (lf 118207768879251) (lf 85772107743256) (lf 118207768879251) (lf 118207768879251)) (node (lf 135801968320663) (lf 1130500272620437512) (lf 135801968320663) (lf 135801968320663)) (node (lf 6510256153) (lf 8707601867903835865096) (lf 6510256153) (lf 6510256153)) (node (lf 3293449) (lf 1153049061109858372) (lf 3293449) (lf 3293449))) (node (node (lf 88255274414894044026257412) (lf 109963377180726) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 499757) (lf 882790749048438804) (lf 499757) (lf 499757)) (node (lf 1925351) (lf 6494001589552452780046) (lf 1925351) (lf 1925351)) (lf 3522881))) (node (node (node (lf 10134560903) (lf 11544059948) (lf 10134560903) (lf 10134560903)) (node (lf 8707709976289488486540) (lf 7822320292945868685340) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 4899512329) (lf 1130534359494672422) (lf 4899512329) (lf 4899512329)) (node (lf 8523735087) (lf 127554489745446) (lf 8523735087) (lf 8523735087))) (node (node (lf 14161191059) (lf 123156241842216) (lf 14161191059) (lf 14161191059)) (node (lf 64325255864341) (lf 7084369478396991160372) (lf 64325255864341) (lf 64325255864341)) (node (lf 14027423944) (lf 1130534364192292972) (lf 14027423944) (lf 14027423944)) (node (lf 17248985273) (lf 1153055656032239652) (lf 17248985273) (lf 17248985273))) (node (node (lf 31337759301641) (lf 98966515908636) (lf 31337759301641) (lf 31337759301641)) (node (lf 31339638497305) (lf 140747891343368) (lf 31339638497305) (lf 31339638497305)) (node (lf 2056415) (lf 8560117987306438590472) (lf 2056415) (lf 2056415)) (node (lf 3522845) (lf 1153052362060709992) (lf 3522845) (lf 3522845))) (node (node (lf 88859811120682653817520134) (lf 139651399532616) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 516143) (lf 1130500273559961622) (lf 516143) (lf 516143)) (node (lf 7852564517) (lf 127553281785876) (lf 7852564517) (lf 7852564517)) (lf 3359063))) (node (node (node (lf 9740205152083657170948) (lf 14362632278) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 91277957943849737030778894) (lf 900818886352863272) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 1044949476249731208) (lf 1130533260654116912) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 7315529777) (lf 130854232637496) (lf 7315529777) (lf 7315529777))) (node (node (lf 99516071190675) (lf 900815587818102830) (lf 99516071190675) (lf 99516071190675)) (node (lf 103915996881045) (lf 8265042165009354391606) (lf 103915996881045) (lf 103915996881045)) (node (lf 5704818709) (lf 6124958618387998687240) (lf 5704818709) (lf 5704818709)) (node (lf 2089087) (lf 9076843010646034153510) (lf 2089087) (lf 2089087))) (node (node (lf 101165338624136) (lf 14227767336) (lf 101165338624136) (lf 101165338624136)) (node (lf 516157) (lf 1062934733606715404) (lf 516157) (lf 516157)) (node (lf 761933) (lf 1153049057083326472) (lf 761933) (lf 761933)) (lf 3309863)) (node (node (lf 31338833174537) (lf 810731499300388888) (lf 31338833174537) (lf 31338833174537)) (node (lf 106115691389105) (lf 12349300792) (lf 106115691389105) (lf 106115691389105)) (node (lf 7047274535) (lf 1153022669609173012) (lf 7047274535) (lf 7047274535)) (lf 3539297))))))
set_option maxRecDepth 524288 in
private def p31145 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x59c6ec414f82a600640a750678d86419a87fc1ad008a071a87ec35f06a20d6c51250fba1f637640b18dcca1f705a40ae8e0ea1f3036c08e50f78b0a1682327c01d015a3eba325c64f0b72192a87ac4d90b0e12da879c8410f1f20643c750f1843609ea877c5f5039d43b6284856c86631964840432d86620cb41d550eb87d60d02874c0db0299438e377866a9f3f3e7c13d480f8f6a203a3c5d0e30f15439e2f68ff4a1cb036c0914f1d812e02f278dcf1b1e3a19bc78c50af871642bc41c50e3907a212a86dc10521b5438638f85a6a1070f9c84145a98b0a161c22045a78b5215442d347b387161f043d950df8646437642687a390661e8a86dc58d07f9065e0c08196a1b31c3486bc3e70ccd43560c281810175434e2778696903b20dc40e50d1812e0342867c7090cc943360d882210045432e18a81dea1930f9c20550c78ee620864088820a18b0b0c1d550c387260e9412c50c18096047a85fc1af0c26172a85ecfa50e7142ee03c876f8ede42e641b873aa16f3e9440350b5843e0a425e8cca105b62f423eec83f10661f72859c041087d42c62e586f10d2215b2857c8490f5942b60d29005037d42ae1e983f4a1530ed437b4425882e10926c5c0310072362a853d0a72152397c0f88e4ca15308240fe8e42a14f391473681f71cad42962ac856b095d428e18a8a86837706940dd50a18422250284fc9530272252284ec3bb0ded42563789094a137105c2e98459084942663a38770a12f19a410f83aaa12b1a3c2b6509385b6175401a81bc8f4b174c22e861c8ef30d943bc88350f49030e06d811e817f02fc00880c2a123162c21584aea11f1bbc2ca86cd0e2542361ed812b033d422e1ef80cf0341415e1e99056a1130efc31f86faa10f16641fc90858ff61ff43de44158b261052841c21f05660a5a840c57f0c72205220ac6ef0e3a104e1f48714824f14040c441218242004c093408f882a0e34209408d811e003c046507f809610ea394c01d00320342393c00d0e521c9a83ec62f0911126e04d849b017941de0369076a0f7166438290799f0e1fda7edc2b31fb541de2969020a0eb0fbc38b50738bce10e2838c5e90c4541be3f2873ca0db17540dd5069835e41a206ac28f01a941ae0d7861903d541a619981eca0cf0fb438850658a0e14342b65063835e18340f5506185960eaa82fc58b0965417635586e8a0b70b0c1a150598096048a82bc3b507f11e9e82187a6a0ab08ac15c5037830240da38bc6ef0e2d1ea640887a8a0a7093c3245051835a0134011504f89da15b2826c46d207912a62f684a90881208e825861c8e9720dc3a5472d8e5a208a5d1cba3174215b2825d043101141262fa804d0879411e3fa87caa08b1f8c821c8370edd410628f8546a07f11c481ec60b089d1dde06e83aa8e631cc43bb409f830a027a81dc28305020eaa3f2c8110fc940e604e80d0a06f15b41ca8198a04f184430c82928ec3409c3b050358ca20a5a7d1c7330ecd1f5e7d187d6a06718a433250318c32113a817c61703d90386070814aa05b036c0a5502b89b216823aec5890eb940a61e68194a04f21243fb50258202044401141958b1a0652811c58b0a29408630a8452a03f40242cc501d8c32114a0f7c1af0c3207ba80dc3c7082140662c384d9095d1f1e3e3874790561d1a80bc58d021a1472803c181200d40563e4874d90221d32809c587095d404641b87c4a01f18640f647df90921f7a806c7570ff11cce39987d6a01720f43c5500990761fe2803c3c7032d40163e587f50ee9400e1e28fd0a003151c7ffc7c5106e1f8a7bac58f1ee91d663ce88330eb13df62da8f7d0f851c4637787109ffb18747fdc7c5106e20227fcc18501a13fde15489a09feb18a43234ff3908e1a127f8c79d106620fa7f7c21f05253fb62e085c50cc93fae2db85b90cc93fa639a88429fcf028431a8fd09fcb19647ee8687108f211c42488129fc7046c21b851c9fc33efc31d88410d0a205e39988169f7f0ef47df4fdf9f0e20e27eec6590e013f6e1e2840a9fb30d2c1cf829a9faf02cc0cb4fd5836206cc1d54fd387ae19647e7cfcf07ed3f4610f825e9f9f3ddc3824f7b8cb23dea7e6c779106a1f0a7e5c05d011200440684fc99f6a0fda7e3c7b90eaf20f43ab47839f6a0fd2392c7250f0608727e2c0b5038209827e1c0e90d32145a7e0c63b04813efe2c1863b0df53ef61618fbb843e0f241d54fb98b0606227dbc2af131d3ed641d87b89f670f2c08583fc9f630aec12f4faf832e064c1e581229f5b160c37c4fab822605fa7d4c5f1087d3e9e3b68fa5906a1de2336cf7707f519ae33585bf0cd9034e069801701a91efe42983f50e6f1cdc3df47998e6e1e62400c725100216d27cfcf9f0e093e8e40c884e9f4305040be4f9f909e1e5640c87949f3b044c0bc479190921e427cdc0db00453e662768516902b1a1437d8815107720f441d4f9787aa0fe40d08f958f6e3e4e42487609f2319647c7c3e31f1b1c147c5c1a11f1321443b4c7fd0ed13e1e42488469f0b028412f4f83871e0d0a7c0c3c308153dfe1e4825a9efb20d44004f7b87ae1c147bcc3f91eef211c42487b69eeb060405b875d879a065a39ac7350eb93dce2678598832b0604086819487fb06040ca43fb87fa0dfc1fd4f718aee0ecc0c44f6f87aa067a7b6c48509593dae1ab83d107f5) (ReplayFast.packedGroup 6 0x478e2c384aca3c3174c0ef51dfa02220243d251dd820e039a8edc5d10c39426e019909aa3b3177421351d7825a04ac57e51d5871a0d2a8e9c5e7087947461e383fca39f018404451cd8592039a41ec83d1d8a3ad40fe8ebca397163c0c951c98a2a158c25751c78aba16828e2c061106d470e1578f7aa38314447d451bf80c611328dec063106546ee3068622a357121c04f4fd987d63f628cdc48f084946362f18622a2c3017c0a651358136127c83e511580b209a42ff81dc9da71a0433c8ed2a137123c84d506d8dda1a343754fe387d60d0a7ebc71f011d3f0638c85a69f5f16240c948498ab6145a41ec83d1d7e07e475b483d8402084c7594837850e184c0f5400d8e9a003241ac61908a120ce3058450824f15dc093482d80ba113a415c055222920660c08fae902317fc8cd477980aa1de2128c20104a120161df8fc08ffb00ec04247fb80a24632300c3150c011fd602a91348fe7016c8b047f1834a41b23f7c58b1fc51fb62c78fd6837f06940df41bd834a06f2210c4170841108e20b84228853105c21441e1834e07820edc1a703b507760d381dc8f8311748d5476b8f821daa3afc7c10ebd1ebe3fe87ae8fa71ff43fd47b58ffa1f4a397c7b50e5d1d063da87408fcf1fd43f347d190321f423cec8330f391e1e41e87868f0b20f43c247b190921ec23d0c8490f411fae408882c843b20ac10e472b906e1caa3a2c8370e891c8e41a87228b6b20142da454f8fe6153a3edc7ef0a9d1ec63f5854e8f5f1fc42a747878fda153a275c7db09d50e2e3d8838a8f0b1ebc1c5421d8f0e0872395c78504390036395800c8e471c8c006472f8e5e00328dcc5c50c8d459e0c09166a36f184422550ef835a43ba869c6f121a5362e01a8d8aa12708348494fdb87ce3f6a209c6ef082541a60359068a36b1834838475d83021d72073c18301cd1a5e3788696845306c4114470f8dde1c3a389c6ef0e251c56377871483d706bc0f541e9835e07a20c8c1810321064e0c08192833306040cc41cf835a073a0e6c1ad039907260d681c8839706b40e546338de618ca166c1b30599071e0d681c69f5b0f047d6502f80d640ba8b5c61522d544de0359136a0c7019c831508f87da423a8d9c06f03dd46c6252843ca35f0e7c1cc8342a33b11748ce41df8bfe069c85b81dea25f036c897426380c206bc14281ea84bb09741c88262a30f11bc227511380c6114a888c05b034e461c8889112a247117489151ad8c2a113a8d5c037224546a600e80b8a34f018c8d2c611089d454e2f691529f7b0fac7de47818f6a1e028afc20122bd468e19483aaa343165483a519f87e20d9a8cec0370f4a3fec891519b8402432c85bd0b70c3940be0d7833f205d46660d783350c2e07a20f6c1af03da07ac194903a8c9f163c3275145835e45128cbc2cf01f5448e20b85d32245203e02a861d101e463a071d0950ada038c27b519580de4072876c0df0ad9143e28790eca32717ac3224427882e109a8c8c1a703bd457e0d385ff22bd403e0d7900ea31f00a40b3807aa253069c894500f8666403a8c6c5ff2269462e0348452a28b185c8a250cf8c52433a315c62b0ad946263148644901f203c3a0518781b2057409d517182e645c28c2d0bd00e9149e2958526a307182c22a844ea2d701b429684509053162c28b48038c161d4e031844e8c0307fc02a860522d5002630086270d7220a441888370f6a200c3a985b5001204ea8c0c6070c4545fe2ee85030d411de60ff83150ef2432a8bec5930b491eb642487ad071545ee06c815d09fe00dc07d454782ce14042a3517987920c2a89ac1a703f644d28bbc0b7023d45d62f1807ea2e7171433445ad882e05a42d65171807a021a8b7c60b08ea113a8b6c1af201d45ae8658689229b1ae48a68780905f1b241a347c582da022a28ec03d0109146628c85530a3916b627f80370a8e1f8c3f388370fea1f1441784270b5a1ae28b4c3c504b1459e2c68192a2cb16e43345163873e0a423a7c8350e9d45862d785ab22bf0c4c0ef5153808e454a176c2f505da0eaa865c1a7219545763e284ff106e1f8c2a54f7d8c4e3df28adc2fd0241456606c813aa0c70a1483151578b86008a8aac5e3008e11b48a9c4ab0879149e293856ca2a305140be514f88da188a8a6c7b510611f2e0d781ec8e5b1cb43e54827906a209a8a5c6c908a5452685c8076a28f069c02a90cb8c0a432a03fc6290c9101f603e800100fd451619a81eca287105c0168426a28318a4334513f8eae1d8a89ec227075542e685c87c4831f063c092513b805a449a89cc1a70c0a0c740ef51378c1a41a289ac26903b944ce1439062a2630a2c069511b901a1872128c5ff0626446c85b912a848f094412383aaa25f0bf4091512d8aba12b2895c5cf0c3944a613581dca24f105c2ee84fd084d42ce23790b2a06301bc818512589da14ba891c4ff084d448618e911aa23f203439fc07b06931fd439f4347868e0e5c1a4511d80763c72849c1a52125446e0d39112a233004c007814aa22f003c0a65115834e07fc0ee90bd00f5444e2ff805b03bd44463be875190221d42887c069089d0c3636086c3029d0c26186838f061144361f1870322173e240cf51098b0a441e2c885a0a01f01bc8075105821a163428b510389b243da54fc3b5077e2a7a880c03b010a005c05e415382d6)) (q (ReplayFast.packedGroup 6 0x4e6e0858190a73317bc0e5539787be086c32e8481019e1e6613d879909814ca60749328a5db0ef4976869f0ebe21149b94dc5819e37129cac57f0df54a8e10d92a28d231a4427b52bf866601ac81646938d264afa9c9c3c3081d4e4609c87071f12068a8bec71d22f940d60629034a70302849c047898f5a1e2411e538f87c64d7a973c3df019e197424084c925cd4e361bb840e8f1b0edc1608351036e0b8c3c68242a71717bc0e453898d861c4a9c3c7690f2d4e169b98fe903194e0e2c292eea70303a40c8537f9f7e4df641c8f8726f70f749995379878e103a9bbc38726654dd610d82a304814dce31f857f0df94dc62c987190b4542262bf90888f1b1e743c644978902125a2d2c5910b494d361eb934ca6bf1bec9af8838a6df164c38b50eb83c643aa9b6c3d70e054dae1ad90aaa6d318a48c9520f87ca483a7ebc37b1fad4d9e1dd869f0df14d9641c8f8726c14d8e24087b0a6c30f8c999535586b64d529afcf8726654d762ae84b2a6b712cc25785ed087d4d663d78842a6af1e0c37c535585620fd29a9c2c1268d4d461fa934f9f6a1bea9a6c6591fe54d2e31c86f68f6b1bec24ac7b50929437635b832321ba1c0a9a4c48109294d1e34f8ff0908f044c28b4683908e1a0a9a1c58926854d1631c8494a6871d741fe8043015603f40114ff187763fc437c53418f461d9299fc5f108794cf630981e8a67716241fe533980ce0a5a99bc4f101cd4cd60fa8ee6a667196438253318bde0732997c3e90e360f141bd840ea65b0f042c186350df54cae0858306a5ef0f1415992f6a6531a64183532789021302992d1c709654c8e0898306a6430dec047531f8e3e4c7626f85a6a637033c0d1531987d21c6c208531780da40b27f9cff30e0936ee3078dbaa62b0f941b8840aa62743cc11e531187ca0dc42074f8b87c63e2c381530f8c2a112a3ebc7d7097d4c3638f8410a617120498253098cbe1c12973d2e709814c1e07881889fe33fc417353058e0a1f5c2605303873e096a980c4ed0a254bfe1cc825aa5f71c7c97d52fd82320ff297dc377011d4be67ef86f8a5ef0f9c20852f58b124742979c6b70e054bc638f92eaa5df16442d152ed876e15e405280f903194bae2c285a2a5d33fac8c052e79f46068a3ccc7990fb14b9630a87528f6b1ed442152e38be60722970c8410fa2125a7c0c3e506d23e0296fc371011d4b7602481c6a5b70dc47eb52d982521ac41a252d78bd2072296ac589200d4b4e2c48196a5a301b4226436f87ca0dbc20752cf87d6468c14d52cd8bc2492a965c4ff0a961f9401b87c924654b260b690e8a37b11d48de514f8bce453a963d26905ba1e9a7a0c5e50bce3d02962c05100e91dbe0b292490ede01f2961c03924d240148934f9b80ca3e6a960d0bb24954afe06e82cca57b00ac85d9292a5770a3c06b438b8bfe0154909919105820f6413d879507154ae613280d2a56f164c38952b580d24692959c60720e14ac6014918f2172448a8ecc50323b1035603380d4a55f2034956c5ff0c394aae2ff87a4a553033c4a252a78122076c952c1310e4d4a8e3d68789048145ce2e09172a54300a422f9232a53f01140e5529d88020eaa942c5f525094a6e10385df05c201d43b781bca4ef012493b418f8086063a94cc5f5009a48b294bc0490be60c040e65295808e10ea949c5d5249541f62fa804d0881026e04d907ca52300b403d528f8bf61872946c285056d4a2e013928980a201e2943c2fb03994a16026843ea507102415e511b8692446a940c16b00f949fe23591b0a4fb1784919527b8bce11dc8d851c1809647028d8c047236149e62f39252a253180c89452778bd249d617c81cca4e701bc82652718c061fd2934c2dd24d149be036903ca4db122c935c5e1084949663059258a4bb180c013925ca4d3177c0de519b8bc2466a933c4770c4549962428632a4c70b0c1a247a78f4e0d92930c60303b9497e301805524bb09d403c925ba17a077292cc471221d495e3058622a4ab092c17981c6a4a711b421e5251848a0eaa927c0610115493639187430151492e01882330375492601b82db0379491e02d8313232149162f981cca43f487c404524385860fac1a252418aa214ba91fc5b7089d48f61e48fd0a47704fc07352398bd2072a91bc55b0b4148d601c85e124660b6c3e68731037948ce27f8426a4630b6c84987a706cd48be30685e9245b1f2c0f581cd1f7a072a915c5f5039948a602084790111489e2fa81caa44b09340e55223807e071a411d0930baa208a910c037082e0364006917aa43f410c0de521d80c611d4044521b80c645ba90cc48b09bd485e08592158796163c1fe52138bfe080c0ee44b780aa080c8c744b18962155425b51f5806e47d2908c689224e1ae43f587c8a41f0dbc205520d87ca1032905c2c30605482630b81ea844f089c2e552078bd61bb2902c0e70045480e29086b8a403144422051ff8b7e19128fec6ab0a2547ee30391408f8f17640488033046e02a43e38424a3f3156c28a51f780c602128fac4ff084547ce167837c9b7346fc23a8db89ca30fb41d54dbb9fda1b3a6dcc0631c9639446dc867523da36ea8afc05b22bd39460318e4b0976114c3088e50a3e30bf428951ef87ce103a8aed15d0f8147b63088452a3d70c742909110a3d3161428a51e782661c8a8f2c5d30c39) (ReplayFast.packedGroup 6 0xd245d347a597f61e940014ba7974e184430a8ce68f4b505410a8bf10e760d24808880d19da1e925f8d415042a33c42e98c612022202433b87a522ae17e42ff8ba7830a2fc46328ce717124aec9458ba697e341dc5f890cf27e62faa5f8d3f317e1318610a802d0ba61f04213912709f22ffc03e807902ae505c02a818118c2456c5d95417830201f40ab8161282e4afc09082fd17d9505e8078ba8a82b33c45918b41282a07f459c91450ac2159c33b8b530c2641a42978452a82b50542fe85ff16b6451459c54158066174c0c181810c3a46744048b292022410c2139127259a13e45ab8b3505fa01240924cf18ba6060c0c0821319e218748ce8809101a4044821834925022c8c5948033259a109c8938b3509f22d5c024941386020492678c2130bf217ec2fe94150e76504c9408cf0a82b40446765413a5022d4a676c5ff0bfa17ec2fc85d319da2d4c678cb5b219e2d7a676c02d22761094245941319c633b48678cf0a82717aca09918919cd504e2f5868d0da233ac63494118c5242faa05c1f7184947c60c181810ab2159c08f91f102394fe62f68c32a7e7058403e51578bfa1872619c4a308792e2e0ff816b00f51926257864896ff060c0c2915694a31aec9fc869691d713fc54a4861862a29ea001c00317f51f1e20e845514a2146e85684248923123c4c840038006303a03ac05302b201d2001c8eb07260e9412f856b0ab230cc0018491046e146c02084b5234a1f1c43093fd1321218623e93f28f8f08dc24989908ee30244054451b80062cc2248cb23008200fc01e8b7f0cfa2dec24886dd171512465b28b6b16ea0e4c2ac83a10ace2e1c185851b2821000e5b4800301d719f460540a3869201f2001cc3311d61f1c81f856b0ab212cc10385db24961dd41a487710e8e1db40d28237004a0e4c1d2825f282611540018075004a06044c8895b10c212449fe80a300961c8c0758bc08007000c02880a90922502aa09c2070bb6492c3ba83490ee21d1c11b92c12516000c054849127fa2e7423692b4a8174ad45ce4cbb8dba32ea528c18114a215642b380f90a2a2ada9f8c6e3188130fe21290b900f11f1e3e3823700e20e4c1d2825f187e50044b84c3f846e23ac1c983a504be15ac0c185590ace061482880490bd24b5c25a8c3f27e24fbc28d93f703f631345d98c610926140c55b53f78c7229aa9f8c237189232340fd93f0987f08dc1c983a1069a08449fb47c7846e30cc4758393074a097c2b581830ab20e840c287c7069a084461f905100924b5c25a93f7860e29ac36e8493197530fe30387cb01aa2e4c0488c3ea36b061495d4c3f842208dc012830f27ee1cec39e87450f5202a42498c2d00962ebca05836505be30ee62086dd18751f1e6198607046e0e4c1d2825f0306061406a87cb187e414496b91b506da11545cc8c8d09261f1a61fc6070f960e4c1d2825f0ac2159c6149137228a2f6461f852f0a4205841b98a14a823140c1708aa2a81f503c02680411669503e5a2803f185950361999118a817060c0ab816502b230a45ec833302954fde9408b7f004a15ac2ac845502d64b1403a8b9300a62f6492c8835028a12cc725849114214566029815922b14fc62498a6a986719cc6094b7f98664fc45bf4c33846608dc6194c7d98fa09b41348c5c98fb15ac2b085590ace2e541358ba298b3061406b48eb87260e9412f856b030615640c28c5918fa2dbc9fb8c25047223ac25984b5004606bc62285c30b7a233c0fb926718f123ae6128239030606144758491092631d46388023035e16f4622843d08f22cf40fa88cea80f31341348b9aa7ef060c0c2940698b331640c1818527ee08d411b940716d5502685e8078a80f06b401153f787260e9412f8c5927ee15642b584b50c7223aaa02c3b328070f541fb48eb830606144758022a7fb4ff4248848d16e94ff65bb8493194d4fde1c983a504be4fdc0c1818520a2008c9fe88cf27fe11eca00d40103e2081c59c5401984207ec59a53ffa7fe08240fe8c20a7ff30c40f88c54a7fb0e4c1d2825f030a060c01193f727fa4fec2e185bd041207c43118c54a7fb06140c1905117e54fee0c28183119e008a62cc393074a097c9fb8183030a2dfc62c8023035a30cc11981f1119d4fe636e8712a7ef060c0c293f5835e008a9f9c67d19554fc611a8b6aa53318640379298a7df0bec0e453ed814a062a9f5c5ed0bd6144a9f4c1b1035e0a429f3c577260d4f4618093d0a7cb11fc30584529f3f0f847cf53e38be2470421f93e181660662121c5630aba14ba11fc243070608fa9efc4e309614f762c485a2a7b70a8c32d8f22a7b315fc9709372a7af042c184424187620a8412053d59a7e3b441018eb8a7a717ac32385c58b8a1aba9e8c5f3039d4f3e1f782998d821654389429585320e6414a5167821a459a9cdc3cb2735090610d8240a79b13a43d853cba6b21bea9d0c6cd27414f260868514a78f18ec157934ca78b050c0be53c3855e18f4264934ca783164c38c93bf87de1c529dec5891f653dde7bb8702a7770fa438e93a4a773185c0f453b789ea039a7cfc65b1f3d4ed601e8088a7674d947df53b187ce0f1c9d7c37b0e3e103a9d6c37b26f14eae2a9852ea7230f8c35b9390a75316249d3c71d27394e961e18375081d4e8e32d939ea74305141a2539f87c61c129cec5930b45))) (q (q (ReplayFast.packedGroup 6 0x6bc0378022850b178401c90bb0375035e14280d6a85b07d403c53fba26e18342b0856700de4feaa15d287039a0be428b45b1834e3e940ee81db0b6204c4391542984d2268a06bc18500ce035aa13cc75198644a462854258b060f0437d541f991607ec63454199f2a0fda835c06f20d550063c787baa7f7114c8a2852ea2472fec60581fd17ed41468288c45042a3152828c1fb040631e2619c3a507360a5c4b980cf172e01bc63e47c78422312207dc01b0c0e5082006c00d01f519263089140892318a4309839b0742178c66690bf0d7e0d12001c0030c92124445c87c6955f16f401148b98bda010423c8c328f8f1f1c5fd88b9035a06bc9ff885a91731924557803d004a22e45fd905116d2300c5d58ba70eea411c8915051807e2fca557c183030a008a45ccc0b0f8f5064248c649000615ac2ac88b9035e50ac25784910f8e2abc8288cbc955f192445c81af03060614a0087c716ee2fec45c8649035e50ac2b58559095e0e941c9818104b2392c104942c8f8f2fec3408003117215ac2ac8649035e50ac257849120a22fec9fd83a503060e4c0c28cab091e00cc011803f007a09646188bc5046617843e38457155d4fee45c8491000618a42b585590c9206bca1584af105a2dec769c5e30c8920b63408bfa892320b45fd8491198619dc65e44918c9222e40d78183030a50045fd8649117220b4769856b0ab206bca1584af074a0e4c12c9429092250946584ed3a8363b4c9fd540796f608cc6184ed3a85208cc76953fb96ee08cc725509ba84e2dd262cc60d23192dae0a286c9068920b61d2839b1172183432481eb052e11d441648b998b20e4c1d2941f04b2301c3248bfb00060e6c1488b6b117231f48fd93ff120208cc8ad8ba70eea411c9fd909b280d4fee02093faa2b72e7c1348c54920330841348b9291732dac1cd83a505220e4ca0f82590c9206048ad85c311c622e40528901230e42928adc64922b650ae0c181850082008a8adcbfb16d60e941c9941f04b219242b581810ab212bca1693ff08ea40f49ff4b6b87360e94148941f17f62db45b18b6b03e209a44b94c5987260e94a0f82590c922fec2b5855916d231648ad942b095e4ffc0c0942ca85f275c4b280a5131d50b64ac897d014a25c2a15d3ff00822fcc11993faa2b7000c3148393074a507c12c915a98b30e941cd8c58a8531a045bd5427846630b2a0fc649283706140c181ad280300fc01153e58cca1b8c389514f9ff20a42828c5e3231133ae2f18ff498c332c43d28c9b23b24fbc67147a5986e326c93b8bca81df404439380ef084519263d28c0b0c92506c0018c610bc618a430c856b0ab2453c2578644999b06bca104c618c92506c2b08567209a318480791450a5e4f944194c61a3063182663c45f08ca329a630cbfb28363184666867919d53186a00904d030a060c32481af004600945fd8c6116e62dd410892810e76404489386dd170d3186a00904d030a060c32481af00460094a0d8bfb18c2329c648821125021cec80891270dba331a630cbfb280241340c281830c9206bc0118c610cf232c2630c48f004a2fec33c8c9b04224a0439d9011233647d461b804917952b6612c864a91d71b6c297464995b2506ca0f8b49164615ac0c185590ace061432481ad20a2008c2578b450092123c594851511d519260018c61284e18a4a0d85e30ad60e941c9855904b250743245427a83e5006a0d8b4917f619e45a94ad9a83e2ce4a0d8b4916463184305800317f615ac1d28183073615642b3818503f250045a081ad20a249dc2578b451652145424784ff28420a4c5a9826b15b150862f183a10ace18a42e586e10db61a5aa0fcc6128362fec2b581830ab2159c0c2941f03f60844a008b6d18a231248289277095e313428a8bb3091e13fc4f0541f97f6506c63080030bc615ac2ac942116da0154a13941f095e4fcc03c87391f4a44a48c48b82a84f5084a0d846516ed508663091832841509633c8ca6a30b01548c29128a8432feca0d8c610006178c2b58559283e12bc8c4802703060614a1081ad00460124a12805500f21cec39c90111f4a44a46618cb11796123c8fa5425a84206140c181ad004601246288c4d1766123ca11873b202247d2a11c16700f95086013942118a2313461092cd200a466aa10c02700aa01e439d873920863e948948c37259a32c2a0fd04d18c15076305914e98c3506c3d28bfb074a060c1c9818516f62d3465e8c5503f63184655905104b230c4119897098c301540fd8027091e116c03c873b0e7240447d284250b561fd40ee8c61173d506e3d294191815505e2f1860b282d506630580030bc6505a842c3f7210a3dcaa0bc4710c4550562f1845524ad31661498c58a7e7009c0168b74a7a3081c1088c28a133426405452bb86da0c1a949c02b004e2daa8adc5e30c8d433e02493d097e31b5c5af47a58f4a2fc422a91a497e31e942348bf0a09702944c34cf18cee32c2676c349101a4792630c26518b12fc65a9867717f52e9e10492928f4b2fec3d28ba7168a19dc5a9868117e22d225d3cc0317f6000c1d28183072606148288259174e3182632c04b21f1318633b868117062ddc5f8c46b23492e9e10a8c6117e22e9a630c185030641442f686770d0230dc72584a300fd2fc62ea92932096455a5d3c21525264af433b877500aa) (ReplayFast.packedGroup 6 0x24413485b08e934a2c5b444918736000c03483a500de0a4403680d7181e31145cb8c7916de2f7463a802708ce497c9458c810e7218a43088fa52242321c333870919150cce80f86fa81f7128c82440d7981e035c07d833320a212442a3806f000512462488c79041e3092248c215040e30c2199c333166103ee19984910a8e2cc407d800300de1d2207dc6db01f612442a3806d00051d361b68379029d03ee07d8333166218343a486e3283d03ee24885470006003c2f181cd06662cc43a686e301f60db4a0f83a50736019c14b81e88e9b178c24885470006003c0e68333166206b41d2839b0742159c1a2874900ce07a414b86290b961a9434b47498e921f1c622474983f607fc6364547808a23aa248c33309222cf459a8333040a1d245a04491892230949f893d08923082c1038c6d066f1b8c6454131874a0e6c8cc93392289035e60781310a8e035c19b8333289a1b8c6204337866e124432880d7049e50dc00783a507363fe4a19433781ae0ccc36d944d0da650dc02483368923035c19985610736124431486070e9a4f94a26474d8c52178ca23449181ae151c2f18c5d2892339c0fa81ff286e093c2d68c9b0f4a00940e48cb127de0b3c22f8ce3126a318206bc5470ad6156462c80d7092211b423890bb27f6326c1058c37008a12bca2744918c1a20dc143806b092207a206bcc5901ae50dc02285ad289e11c485240d78c1a035c037914b22d9035e62c80d70e9a2e4c23884bb1c951d362b0860d18b2035c2a38567041601bc8b6847108a642ec2978145281a2e6425d8c908a8f0ccc3a4854718b20ccc06b8b270e9a2cb4035913316a611c425d8b488e9b151c8b6833302520e6c1d08bf10689151e199839b0ab20e842b38b390a8e2cb43a68b2902ba20845a0944d068205ec0f98313286e16b4a07851509fe28aa410cb2d1652057459c856107360e842b386db0a5e0d2c5ad831d0a4205dc516474d8666151c5968b390ac20e6c1d08567118a513436d852f06962d6c302831d0a421d3448c80fb16a61c5c32c8b068e9b0ccc36d8b5b004a012c5a294151041151e1998b390a8e1d34a2688c5809250da3a6c33303061b6c93b816f16b62cd43029317061e1d345a291f1282a00e4007814d0a3e2086370921116ad1d360c1818100960db408e45478666151c2d6944d0e931b8c5af45ad809a50da2a3c33316522d14a0a85470dc25134a1b800f0da62d0459c818307360e841a18b5b02aa0c54302851f0b59151ea0a8333165200dc20b8b39034e178c5ab85dd224e1f0c3e48821066e1b6c5ad86050d1245fc40082e10c4a511c59a433786660e4c1d0944d060e066e12792d68263303c1998183192a45240da85ef286e093c02493ef001e00940e482cf0262066ca078b4d16522d5c2e9845d246613fc3e4874d0fca20848bd917f165a1a245ad8337029605540ab90408337302c1018bf68263303c8a485ef049e07241678c9527de50dc02680490a3200940078045036a0a7419985610ace403c06b91450a5e1d242a38131173e2e345d28b9b08d2066c89d454797ce2f8c5d48bef16462fb2098c1310a42336465b8bd30ba64a840cdd01522f504c60c08131035206ac47788c5077a066c3c4413182622f4c2a38b88826301445ba8bc5179e2efc5b284690bfa44ec908841701221f34098872e96eb151c5bd8b8716ea2c8e234913b126b1a24396454782c201440489221195632d4234854720de01da3a4c5610ace14bc012940f16522c8c5968b2716b6105c8bd84ff01b2024402b85210e9224d43915149866651140378c950666511480785610ace451480ec52f203932561998c952292506ca255149968250e45a64c958666510ca1b824f00920094026928d166251440289149192a32ac5e2845f02d601dc3a087cd23ea122c325514980a211a410b8bbb191a059c8a487c0a887510c5a68b3904022d02a28cb9f042e2e62a27c24f0c955136a268b35167207cc5a0544998ba07d461b4c41988207d46345445a89251145a6472d8e5a45fa8a0c613050e4502a23c24f0c8d510ea219446a89b513410581ff1841513662481f51851512e64a820f1851506e10b941aa893512462a81f518615126101820f1841511e64a82031891511659c81f71669510e10b81ff18a950e610682171669506e5a6820b1861502e0a28178a7ff05b404248eb8bde095c0e54333a7fe0ccc5fb860d08ea4632199c33317fe07e40f988ea9233060c0c2891900454ffe1998bff1816083410988eb97e651045fd43338ac2159c199817100c623ac8a2852f106a06bc0c181850106008a557c4a721a923ae19981710ac2159c55788eb2379448e36a852e955f448ca05944117e50cce0318333155e000c01d808b16fe506c23a93ff20d22f645ee820917cd0ccea208aaf03062f5402f814b06662fcca1c940aa88300fca1b543988ea300e2f19256955f2abc01e80411756300c2ac85670a2a13fc0ae8950955f15ac2ac943900c6022c3fe943f08de12bc3228183030a2abaa1fc183030a171c011540b97ee07dc60553ffa7fe31e4a058c44a87b183c334543b8b7e191aa1cc473011950de1279398a50f17cc94354138a22504aa1ac027251602442d8c5b10e71057e0fd826902be0c4c96290bd03b53e9e7d381baa8670a6c15b54318076022285dc183030a)) (q (ReplayFast.packedGroup 6 0x50c2515c04b2401200e23d8802920308048f048ff91fe240410a82031b7d24066e181fb1b8123fe67f8d0103fa340a47ec0691ff123ee3088664918b0b840de473f801e113a2d8c5970e411246215847e866f0c4c0ef40c181822cc439f8183030a018c9fa80630006434403180030e7e303c2d888c508aa43542558337030a0e940c1839b0522124448088630045124606b88c508aa303c39f806300062abc2d890d5091612ac0c28181017208ac19b83a108ea124465548c58e7e20b60318088874317841d047fb82aa05e23fac12b17a91e9606789a08e7f003c01d80028b6306040c28257017112463408ca6874300e439f4337984a31c401c87f4826300e42f081ba8183030422a8c0f18061242060cbfb0262303c24880d7074a060c1cd818501820cdc85d847124b20a443248c7d11fa008c027806d155e0e6c1d2829118fa23ec47f83a100f21cec39c8fa50b621e945b68b9517b631a441686e306822b122d8c56b0ac215642b38b8318ba2e8c9538bea81831fec7fc81312176030402a8051172903061cd813121760e941488bfb030a060c3fd8023035a50fc2d88491181e455430580d70cd203023fdc5b10922303c8aa813121762fec06b83a50736013c034829123f6151c060c0c10cf2329ca13802d281103060c08185186e32c4015828500f208ac39d80c1202249b22d8c0d702622fec00185b10ff6013c60784910bc60e941cd860b217601b4034925305224fcc03c873b14a223145b68b6716c6057c5b948c587420e6c1a088c5189a2f6c5ca8417091e024443992a51381231651688c517c628ac5c74a518006006c06b8c0f284230ca516cc8d173228ae2479428918b0e6c1d0834d0626057c1a08b9b091e27022d8c04f217601b403485b08ff7000c00d8bfb0262303c24885e3074a0e6c462860b217601a414889a118fa18a433387fb0b952316852846d09210cde015802d0302061419b93f3185a129c46248ef80ce4342416c09125491fee2b0839b0742159c52847f581ae303c0c08185017602e4245822b04ae30942f0873f884a40140dd433788ee4fe2098c00f0006011c0988c7108be003c001804302622edc0228c25008e31c424880d7066e48d4636468d926a059439f87748263003c0018491181e04c4a0b80550c1601140218047004a00540078c0f0bc6035c663868d0fea2ebc03c82850e761ce411590111f4a49ac894848b22ea2f2a3fac047198e015401280d700f21cec39c90111f4a44a49508045181e178461b85e30c52191405a86468d1b331c02a80d7181e2efc6168167231e461494d8739196232d47d286290b961a3465b86050fea3fe45cd41318922003c81f8491001e000c02287fb105a011c01280d711de04c40b3807d0e7640448218a2b191a49f46144a2b801e000c0238045004a28ac61691d9187528ae06b893524d232ec65a476f8bc21dba49ac5e12491246648c894701e6257a48cc0f901ea24fa098c567001e182c6078561026123be248800f00061fec4168c0f0086182c2b0856711de2eec098d137199a04c480e48ef801e000c0228043175e011c5df85e11782009424880d7181e05ac03e873b2022410c93581bb091608ac8ba800f0006010c33c8bca905b1fec0078003008a010c023802501ae31345d98c210bc2508c39d9011246520860a5852e8ff7003c8c184918ff611a43fd8491181e11548a988208ff7302c2488c0f0302061441687fb004a00b401589191456030458389348ff720b424887fb145a23bc5938a2d181e246406b90bb236a011c0218045173631c45df8c2d00a201e40b3873b2536410c5318cb491df12443fd88ef2176011c6788c7091df124441687fb145a035c60788ef160e330c33b8c7491df31c46268b2300aa23bc03c4b078bda49fa477cc7118fa23ba516cc0f1232003c86a47fb905a124406b8c0f160e28b4007804f00d22abc63a87fb18a128b65838b2714591fee5ce94090ff52c9e60783a50736453c3244a2d960e20b424880d7145a311463a8055164e010c9588bb6964f2abc6074a2d964631f4516805100f223be39c8fa5242623ba591c0c5145b19dc5164b07892242ec022804300de20b406b8c0f160e2edc5d78bc10cee129c5e591b5171a0144142822b0c952c1e06b94230e7640443e04a638fe217ac115807e945b15ac2b085590ace3fe45d14a2b8a8e30b249ac2571c95246625384ab194d231612b80c08f8f128c32247498ba61092248c00301ae0e941cd806f00d20a443a490c30f8e12444b982a312e11f1e001806f0e920e6c03483a50522013c00780d7181e192448c87c718aa30846228b6d118a313248cc46b27f11f1e001804f0f8e32046698c37170632c4462c46125791f1e94990c30006013c3d2877f069201e43e3827514c6231484d8461280d231663c846118e11e96301912903ba09d45cb47498736000c03483a500de0a4402780d7181e1e9432488eb0e9232046388c45172e31e45b7846124b91d2606b88c50e922e8433b8b9e8e931d2439c8fa511de1fec9388cd291df315433b8c5c91d711ac07d48c5981e115407d84691043117c65547c7973e11845cd47a5800612443d2846908ca32f23d2c06900da01bc02780d70f4a2dec5f38b9f18aa456ca1a47a581ae013c037806d00d21a042d8cb9d17ca2ddc6288749004e) (ReplayFast.packedGroup 6 0x50862f485e50611507e253864aa83719440628294a82f13b4811c42b204550562f58646838b04540e28308a81f01ac14a50f3a1e61bdaa06c30327c6072aa04c5ef0c8d501e35b8706a7f70b0c35486a517dd44f6379913ca7f313b42c5842b0a254fce7c393f30ca24e7a9f9c3db1f263e1c0d0831b018a4fcc3d653f59f0e4e7a9f9c219052d4fc62c58f9886370f747ee831b033d4fbe021804506114fb614b82910c261f2a827c58b209d34866968d2303ee3482120c2410fd941e62c783cb20f1334e27a856c8fdb0ec41fc464f97120f2c0c0858f242e1fb43278cd317b94e86355858d27414a7e9f1929f06054f9641c86faa2ef0f8c8bb538987da4e229f1c3030be60c1a9f0c6990dd94f4687986fca74304647cc5395807a047a9b9c5ef1fe94d9e1eb83f884e30f647c387a104e21eb29aec21b04754d0e7da83f8a6733ed47d65335891a2e72995c58b09594ca639a8850a60f083477353039a9234dc1068d4ca5fb15942ab8514a4d749ac6938e59040639ea75fcfc707ed3ace2be92fc9a7334e475f93351ab134e669c8203041e3aca97fc57d07664bf60798188a5e707dc72c52d980ba018414852c9828243aa960d2ff081934e669c81f71a8d4afe3098666a57b084410a81fb1ddd4aee1e08fb8a56313cc35e86a51a01442e1f1910b273d3e361f18f8ca5570b0c1a0524981424922953c15d1a194a961e4811501620642950c0850ffa00f40c8529b90723e1c5cf4daf9cae36bc13a8e708fbb09ac75446f58fba1bd2949cc6f1686084c5a74c6f967e31bc10b8c7aa51b00ec0435201a402354a619c58d1865446688c805f010949f67ee831d1cb149c61f18b9f0272442a936d26d041607fc721526d9a4607cc690526ba4d608040ff8d2ca4d7397c10b8d22a4cf0bbc1d552658f421d5292ecef31aa6082c75d5253841a390a924c73514c548d616186c3068548ce01d82589f1b087c1488fef018a19447c6522780c21f2a912c4550c3948863908e82a42713f47934c878b1a321a900cd4503ee35fa8c7c2c3228a3ef4378918ea3e30f441ab83f6a3c30ecc7bd4cd981d233628ecd0c70d4146d61da86f8a3431b3438b519b8cd63aaa138c2710e0d463e1618fbd07d61bcc5f751858d56044c18451838c1e1b3a120d401048145fe0508260a2f70e6413051779f263e1c7ee92d9033d45962a98563096945760d98cf0a2770f5c89d5035a73e40d40d0515b9fd2298a8aac55126b9453e2b78fb2a2931bcc11183aaa28b0f240e186a9060944ee41c884522672d14634511580ba0222671c0b719c5444e33886faa20b40747dc50ef83861aa418450d59f2a067a861c17f02f2017c044432189da4412138c38904e20c82852c183058a3eea837c583078241bc0c4509d8c421aa4374509b8382043c1845079822a4f82837cfe91f59410603581eaa03f040c08a8022a03b3f1c1fc50178f720fea80ac12902f53fe605082409e83415c3db8f9321153a4e2db91649b87010c8bb4dc18142298a681c39f07220e941134d01858e1a5a396c72d172533fe36091a099e30b140114ce78b1610ac61d851299c7163c0cc4cd98d320c2a669c103004533367488e4b03ee3972661c3fd1986065a113cfd5044e0eaa663c0452471330e02180bc9977065c1fe80431e392fae5f5830a996f0eac7ea82230b9532d6a0c908c99633e541f94cab808e1102653c6391d4d3256889847e992301840f74c8d8c723a4a645c63b1cdd321e08c819899031ee463ec83b18f30ed46184c758cc6172a638c42b202d31b6111926498d31cdc1fb4c6187aa068262ac3cd016e097a628c73707f1313609481788c67088c3194c45808a48925c4c3cb1711310609c819e9877158c2564c338792046405b8198986318e49ca4c2d82261462612c11917e1302e21685f697e310ac28c4bef8b962f8c0f2834297db18ec7534beb873e09825f3c3d507f12f9612e8261043e0aea5f1c6bf0d8e172a5eec3cb07f92f6e10392c097ab07ec8c2415f80aa057a5c5c05517152f4e22e92b0979f11748ae490188ba2402327c0110c9d2d963558b6496a717c45a94b418b1a2d025e5c5d122ad23162ef88c4978b0fb49d04bc189da4f2203ac02900e92efe1e5932a976f0ee49834baf84024aaa25bc469096d2e962f39266974700c48cd4ba1806e48ca275c41b09d51c960d48724843b06a410e472b83521caa5b3c3bd16cd2e7e1ee92f294c70f045314a2d80c628b25cec03924d52e6e2f993ee9733178c7a04b978af64d9a5cac45f22752e4e01b91d882df05bc95f4b8f80be4b225c6c3bf26e52e262c692fc970f07f488a4b838f0642723f6c1810fd92dee1e38194864f17bc1934a2b8be228aa5bbc04d244d20d6037883496eb01348774b6f87c63e4c7c38b6e96e74d8483c8f7296df3f740cf86b1025214ba5b6c57316d313542cc4b678b024fb208bc11703312d96161811925752d8e1e085830eae20ec0c493291f592d6e2bd80f3078206225abc59307da1c4a5a9c4390b1e4f8a5a2cf931f0e067c18b87029683046459ac6ab0a2d2cc61e69342965b04ac7b74b298d860d12006c091005e0032593c12d033d2c8e83c8702960f15442ad88478d56211a557c3c926060c12531c58303150e162c78196864f011412b81ce864b0c9c1c2832494a301549094a2d88e6)))) (q (q (q (ReplayFast.packedGroup 6 0x72400785b70f9548d61b69234a79316349e44c258d563092a77c3db29dd2d961e58b64918b00d446253e787724f9a1d2c3a5018218d41c9825e8717080c1c540ef882e03ba9e5c3b527950cce2ba8332aa830f74561553b876654eaa9fc20903e23be2565c3d707a60f44565553d8bce11b421f518586f24612a9dcebf031548ee07f923a888317c422055399fd24222a9bc3d5164d54d603590e89f0b2d8c531839f1f0954ce844898c88a301b42285531802e003c05c47618ec21662a97c6190b95546650b8543156932ae2558caaaa27544c4a6853913b553e6a8c94f8aa5b25fc29f8940aa57083c0fa8ef8aa531aa4a944beb97d610eaa94c1c30bed549e3dc83f4aa4b2c8c2cc5523872e0e34182401d803a004c05e552181be047aa8ec1ad2a39407e1eb907a98df407c63755138a86544a864c3c32191321e1e58c86858b13c41624d259a4a39b41018e56a9f353e44a6529382d6281280fd2930422085464b4ee7a03e0ff26afcd5f1dcd547e1d9818aaa3b06c412d551b876a4d9a326c5ef0c9954662a1853d12a1545e4a595158a7e273aa89c53712a5544631a80c0a47713d491d550f8ae615c44f0550da09210e483f85f10611542e6ab81ff1dc954262f285e906092c562f3843e9463542451885391629542629f85311465541e1eb9342a57b41f41824beb809a2faa6afd2bd1abe07f41098d489abf4af46a681f91abd45761e5915d060e0c140d6901ea3bb0ed4a0142c5858a477291dc2c5247554164ce8c41134d4bce9798e46996f0f2465b54a1827e05e2981c5ed087132ae2f68caa8d970fb436594a0a40b05cc0b89204a557018c01f80888ec31d840cf4e518dde0b0c728433780b60cda762cec52a0a4aac0fb820f26055416762821704024c0a955cd3b04063ad2762cec5255607cc1059302a5573bbc0fa8d5e9d8b3b1475b81ff1a792fae1e4804700962faa773d2ab1dc23b9c10b8d46a5574aac6ac82011aa94aae10181ff1e19019e03280672555540e0f98e44a9ef268c1508990853f53dc14f55019f264232678cfd519e20eaaa7ac26d04d2398a533cfb507f50a7e4cf94f5053e299a9a1c3b5268646d2a7fc3d529fb16643b081a0853f0a7c4bc54fb86c20d5c4bb54f7a9ee261c1558972a9f314fc4ec53d98c7e0efc9ec54f785420a944b854f5853e2632a79d463227e3102a78c019001e04920cec3df033953be09c81a2a8ab1a8ca2a478ba6ea1e2c9d154eda04a05faa75c63d014a08faa74d3a304df3f7c618419d9f261e843d6819d04de0c7a13bc65b05820f7415194b90436212c3b187930e0e067c18e827696df13b45b754e79fbe1bea2e2c5eb0b8a1912a72c14103c60d1aa71d0ff25ba0642a70c10d03312f062c68bc08d1b00b43464b758b1a065a0e7cb75039e17bc25654df816204240c854dd8022003c06854db807e0212a6cc1f31c95535e2f985caa6830f6c9a054d58bd61abaa61c58f0212530a3dfc7bf173d534e3559322a9a304e486e4ce3879a338a08bc58d079a02c408b54cfa1a24fb2a66c63518a9532e0958e1aa99307dc6b7540787ba501aa63c3c5262151c61f594708f6706dc72a422f876e08bc16e82d10f651e7e3cf82190f1e08f2a62c6c90299522e1f2948a85cf0ebc17354c38166064aa60c7b7297f3e1ca2754bd876a1bea858c615216152ee7f88838a973086c1db8784a96f0eec37e54b586a60b9aa59c83b186152c6805878505ae08f2a57c6c90dcd519e7ca94609f73519c7dc54a78b1612d4a5384b2a95b17bc32254ab8d824492a54c6c30e2d529e21584e286470d4c19147598eb22edaa52c04302393f9e15983e7078a3f9aa51c3e31969528616583429f1b0fac7c642e585820b92a4fc3eb1fdd3f3e1eb8fcea93b11cc04346a78a2a145c353843ca937138c74c54998b86171c3325035803a004c05d4ff19f263e1c81a40f58d3e15ec07a8ff0a92f0d4c171547f9f723eb4074947ea7c34f847d65495875e3deaa49c3bb18615246a318fe9172d52361e0948ca91f0d7475f8bb6a91b212c4298c69a8da31a2a45c3710819522601d80baa90f04bc86e548585920d12138c2711071520e18e8fdca3430fb48d051a98c16172a16acf872745063e02191a9031d08ee16a823aa9030fb4361871b0e2551fe34c8f98a8fb07440628290a8db0f04a3648058436201286ec3dd21b91ece3d988450ded51ee0f18290a8f3087c7e8825b008a51de2f481cca1a70b2c35190d2a8eb0a048d75473807e0732a38cf931f0e45dc1cf90349fcf087c7f3884b0ec640d213ec65b1e6509e613e838704f151be0a2906b105d51b63ab883b1f720b7c7d6546b8d4e1a8c63a54698bca1abaa33c2e11f59519635386eca8c70ee42be80f903114d1e2c180f9268d51861e883f69fcf0f042c1875710763f9a81ac3e3206931061ed8c409fcf298c7f386faa8bf1824367545d8eae0622a2dc04d24554d0609c83232682067aa2cc3e705661032a2bc01300320212a2ac6a70b95514e1a88ef2a5e74bcc73d5451808a010c181544f87ae4cca63ac66118e951362ea81bca897003c08f5449860e012418248ef852e23bc1495447802e003c05e543f87c6067a5a2c3e3168950e601d91cea86b0f8c0d054338796042c94f939aa6bf15ec9af542986b2383aa13c2011aa5508e11280ad2355) (ReplayFast.packedGroup 6 0x173436d86d30c121b5c30d84130e0606e40eb8a7f0a360d5457041d783721b5c30486d30db618842f485e30bce063c30d84130e060ed42e686b105ae0d6c0eb8f271e6a3cc476583d7082e1a6c31c8637034a4d545ce87b70f863e1c40086550e0d0b5e543834f1e4e3cc476586390c760e820ebc1b90dae182436986db0c4217a42f185e7031e186c20987030b9a0d6c7938f351e623b2c20b869b0c7218dc0d28b9d0f8620048b68ef303ae0b5c28f8ab485af07d48de8d6283731b0c36b86090da61b6c31085e90bc6179c0c7861b08261c0c35881b915d629fc1588f7683731884361830f0dae182436986db0bd2178c2f3818f0c36104c38183b50d621d6c5498ab5125e24b4158835b07aa0fec7938f351e623b2c3db87b90c7206e416b8f93173a1e140cf81a10f86025409b91e68eb71d6c7bb829d05520abc1588a7314d20f34a3c475b87ae3ddc9b682b1291a2912381cae50e061b0c2dc85cd0eb62c3c7f586591dba0b747b4475b961e248c4908f271e6a3cc4765869b0c7218dc5ce87c3100219543328f328e072a2c57286b115e60d441608f311e0e18e45858b090b16144c27693411619104e4e582cf0b9a1ac455784130a361d6c52e8361144e1b0c1618a37228a0c141eb8a0f07961c0c31d89fb109620eca124a5d8d622a1c3618f7715251d6e1aa83571409146e7938f311d9618e431d80390a35104e557830901d2548c9eb918508260f443ad8a4f876a44123adca4514be0d5478344138eb62acc209863b15fa293c52e82c322892bf62ba8afb9ee22be63ab87f91ee52ad655a86c90d862c8255acafd0d822c02209c575076a1bec209884314be1cd47b84ab395fe2c741618413228a18ec559475b8d621d6c36486c115f62c04209863915f255642628fe4955f0a7415782b1155e29a23adcab50d86164c52e87150ca24aec1da875b0ebe205c422868718621314aac8af8956b16ec35886cf058645147bb8ab5163e18ec2094f7787ae3ddca8d500d8b0e4bba7abc58726e13c1e9098f349c833d5c6b64a7794ee35140f98d6294ef20d492e49fd878e2dd23e4c5630aaa144a210c55b0b3d104eab28f6686c753c49da427daa6250c20f5c1eb1a7e35840f98d4e83d707ac10581ff1d7107ae76381f51de10756108820b1d81063e20985e30bd2188436d86d7031e29dc6c1808d0dae1b6c04786d70db617a42f18413031e29dc6c18e4113fa2a620c7c6d70db617a42f186090da617342dd86210bce104c720861b0b7209f431d818f201a0acc0ab848b07e210840ea90ad06c63b2c6b18039173a07d43e681eb1de50d8e7838a6f173a082c9dc87c91b0e0c3c3d482dd06c53c1e6a28edf172a00b40ff87cd1d7607ae3a081eb009e01da0eace410c361b5c30486d30db617342dd85b90c4217a42f185e7082609f431d818f201a108420b82b3078a18dc245955f13fa48245378ebb1dbe13f40ea8429004a48720eac1a702ae0fc43e187c90f523c1c34d835103aa2002783c99b03a60d8a537c03903e629bc783877509fa411c2145209882e3b2c79a8ef3034a00e427e84290f861f3439881bf0d3620040eb81d583aa4c444ce4a6f837e07cc16e8f068843104c2f385e90db61b5c7678f2703e6082c77b89fd1ad9063e31d818f131e18ec4cb85370a7a264caaa8994881b162c289427d8c76023413e840d14de250a206c63b131d09f6046863b0d624034904827d13ba53e4aaa951284fb403414e82b3091655642068669098a4b04210816b134209f44ef52c19fca28da904c2b3011a42b6904845f1eaf3b3c1058f269c83179c2f486210b9a1b6c36986d71eae3902210cd6d1a8a358c6c3803909fa10841af90aca41335146b181f320d6354a7abc63b0c724c7427289e51e563c0e7258f3b1eae3c0c01c84fd215a10a2795c4d713ad3c0e7258f5705ba3caa720c6d70bc63a9a54ccf311db607cc7814a779db6082c79849fd8c12018490485e70bc617a431085bb0db61b4c36b9439056612c40c784e288270fc42f385e30bd218842dc85bb0db61b4c30486d72ac2104c54c818f13f9292600c944a831f161c7eb82b72aae557c97785a307ce29242ae93ad096a54c40c7943102fd27f6720863b14d229dc4fe4a99aac2161c1e2840d1532103a806c3c525812a661f2955a881b0f141f48415081a0acc3344a7782ae0234537ca6f02d6117c7934a6f9ac6058c8b58d1e94934dc498886ce8827186c36b86d30db618842f485e30bce55844c184130a7a25ea209c3f11c8218ec4c18a6f078a4b042ba829d05664f7c05080b712fe162c28c851301d2156c2b184ed265613142098537148a16641e0900d0319104e5248a77078206343ad88170d0e194432d8413153129be5348a6d0a6e162c9808a6ea00b40142144e419ece3cc476d8f4305ba00e4934877322d61ea4720816306cd559627e8f42aac70f0ca91840eaac3329c4be555faa464e92aaec5852601555e2c29556aab74bbc36755598b0e44b42cf55578a26156c2d155558b164c025c1c3af055e18ec5c155538b0a3e62a76c011001e020ca76462ba7d61914379862aa27f4aec89f819eaaa32edc89f8b26a90f0b04a43554f855e1fb2991c2c306d64c8aaa6c3b5055e18ec9a787ecaa970abc1fa5549869e0fd2aa3c60b089555161dc818883470f8c0d15543838e)) (q (ReplayFast.packedGroup 6 0x17bc5908b7d1e86172c63d803318ae17e43088cd504d6124c3268b4e892707ec02a925b12410cd637986ef11f6124c5908caf19be17ec3268b51005a0cd44094653900e194c4004813995e1d1c3968ce1252e46745e4472da3be449a19acb210c9a2d4401687470de61bc40d68bc70406316c30c916d20d2535c187833517d2338475285212421193623992aa892706b4249864d1e8617bc81884731ff519365fe81fd17f1124e57e8747035a124c3268ae50bde3d0c570464d8ba61d1c9478c8289271d1c4049011092631fc2a38b7100661d2424590048927202480887470cee337c2a38b8500661f048938812808b1bcc40d90c71ed232fc8d4849319263da465f80451952174c3a386f30dde1844536867d0cce31dc126828716f2314c76f8dbc89273da465f849318a601bc3378cc5106e4412249c493199232a43268f69197e1bbc33790ac8c9b3da465f85ff034e174c20b87470de615a437883a90abe155c0d690b1179a172c6658bc30c221a245c98f7d1989124e7b48cbf0de61bc40d685f30b9618448d4404599523da465f881b008a2de43268cc109261cb46648b9b0c7629aa536c213042e080463b8b4b238a314a326c6f30c991cb665484930d32155c2b2851309fa18ec55b404599521d1c02290ff03960b3c2f98cc914da0be45e1872d0d12332c36c8cce94db3da465f8045039617cc2a38cc1103641ec6648ca90aae159428984fd152a18fc53650ad9fd6331283dc045039643fc1ca83a319264f8c10b8213169631dc83d90aca35319bc6624b9b8be6072c5cd803f1926085c5a54f358de6181c79a51478de60e9c1ce86ef0cca19ac3098290a0a71bcc2f79052a28732a43408caca20b19f463b50c7a95a3302856c24d220141ee08580be9b7b00cc6de50058de652b27fdcb51042a31fa7f2c6d118d53f365fc82011801339630b81ff18ad29fe547869f14fd336ea2b812299af1bcc3778287257d2f565a88b21167d2f360249274978f326410b8b509027339494b8bcc8d0f1a1c9fa8812903715a42ab84af0a8e12b23a3c4550e8e4aac5ea47479f9a3da422a86f30ad20ea42af8557035a11a465685f528b641247a190b118ae336c58585ad103e33443a385d71036335a585cf6916162dda40fc5690aae16b449684b28e8f11a47b48fcd195a2bfc3088cd50abe06b42ab86f30ad20ea42fa90b119b63d0c62b85f916ee08ac22a92852092516c47591b119a22df4313881b0e8e335a40dc2cf252e0bec5e38c9702ce1de23a3c027034e13e424582cf0d121a8440d881f10021d1c00380a897ab3f345a38aff0c222d5422a8f69169e19d45a58aff0c222d545bb85f51ed22d3c1d3839511d646c45ea825e9f9b11747b4845f169e11549554f69835a17a47674f458cfa33027a1c6f30de254ba79ac6ef0cc93c9e379912b1e0e3c9c33b8cc50f8e337a793c6f318fe1f1c63b4f078d0219d4641432786020c9a781c46316953bde2e9846122853b7e7fd92ac96172bfc63d861119aa3b7c5be825716153b7e57f861119aa31ec1d383950142097c4758679197d3b3e37986f1235139060269412998f2f545aa45cf95fe17d437985690752157c2ab81ad216218442e7881199d219bc75245cf95fe18446638cdf18be173c02a84691021331e2fa841d0cde19d46638cc1228e49fc3bf8b810692009c2348b8a9c77009c03c4ad78cb22b5a710c66f193936f624984249b3719bc5908c10998f314c62788eb18b52c863798b2099671bcc639c6ef11f52f56379866f16a22c861279408963f11849484b1d8cee305257ecafd18e52c3e33b8cc4961719cc6684b09990619d463b4aff8de61bc40d685f50b952b8637986f1035a2b842e585f90c22479457ec67719652b9633b8cde95c317bc2f98ae10bfe19f462d4ae18cfa476c6704ab5a50a136483e4ab3846a06ea557c5f12aa52a2e26a863906652a1e1e3819094ef13f42ee86a0856b102415a4a739a42083c1018e42833b0f541d782c107e606743db427b87a60aa41fc838304f529be32d907a94d30f548434a5f877e18ec1994a458aea53f20c7c18f1489049e3ab883b024e3eb20dfc0350bbe06fa3e2c05f007a1f12295c52b261d297622a8429148b18243114a3782d605a46864a2da4ba07fc0f98d44944f009c5ea4a0f890a12ca46bc8d711b20d3c469475b804e1d6a4fdc02b285924b61268b76924301543adc1fb00f11c1e1268cc68e070f9c9c9465588fa188a2e6c6d70db63a0a214c60903ae18843a941d783ae063c2f385e30bd218842e686db0da61b5c214451ba18e06f2214c4291b06117c7a144298852117c793816b1e8a3b3c8b5802b1c764b1c187831322da3bda214c63b0c7235146c38d6d09fa04c401c900483af063c2f385e90c421b6c30486d70a36075c720845f14ee351436481f324ba01bc3e541d78a36179c2f486090dae075c76781f30caa3bda0ebc7030c7618e428d818f0bce17a431085cd0db61b4c30486d708ae3c0c8de86c9244e29bc75d916b00c628b492c91a503ae366c6de8e2100b63b74019831304ea180c2148fcd03c11c0e2f185e90db6182436b8a990cab01843e586c92379146e0c785e70db61b5c793845f1ac6188430487528827391c72c81f51a4d0b5e01c81be83af3b3c27e8ede83735174425418f831e179c2f185e90c42) (ReplayFast.packedGroup 6 0x116656e914315ba307c22c867d0cfe32fa22cc027198230d4668820908b21b7c66880270de61bc42fb8ce1215a17e42ff85cb035e316a856c027186a00e43964add8dc6307a56bc1f1040e2cea53bc027188e309c0fa8b3e904b197432c8adc8e63197456b42d78d12177c53b88250e6218ec16b50a3873a0e8c358834321450e961ae8cce80cf0fac10f82c31f7a42940c283a528a2008c033947aa0f70f040529384a0d30e7c1c88302a0a701345bb923d2455075e30481d70c4540160db823e962f383c69381591bb128c65188b169a4b17bca084b1b8026445a365c6cb18e92c5e58b8b1b0a6a28d2691cd251a4634b40fd8e5e9a4708540fe8d229f134e8c7c4908aa0070dac9214ffb875e4d527f7c3af06ba0fda7e4c5930e1d3f1e2b98b729efb15d45b94f69899e3cae32c901e8ef30ecc3bc468d84161a3276fc0c51dbd3c9e2bb8b729ab70f946ad4f0f86d2416a537c3e114dd3c1e1f382b31fdd3bbe7328ea904ea36d276fd4f51b5d3af61de8eb29ab70da493141d583aa3b0476382111a7d07560ea8d61040e3c3a0eac1d5040a356a75ac3e3164d388690081f5041e3c025bccb791ca920f641e8e21040a08240f88eee9c4338840f993068e230fa43884e8b878e483a617c027185e13f461e4dbd874e36f2570cae10c89353610381f10412353269dceb51d7a07ec69d4e219dc207dc7864cb1996254da5eac3c317a9378ea73939e97f70f54aa740eb818203ac5fd4dbd804e096a6cdc37f0df533a61de8237031529b61598a6c99cb0f1c2054cdf869e0ebc66ad4671881333ea9b8f952805331e0968e1a998b15d41da8a68995b52cc3dc4c9387d2324a64bc4d51e55324e38d93ac9907132424092e098ff009c9164c2d8d5630b2155c1b705563af2639c69f1bc5125e264849698af107c7424c53825637325f4c2a71a712f561b4920c97370f0c5cd4b2985860fb45944bc9876a4d5a5e3c3bb0f062e5a5e1cfc703112e6e1618369060d2e161da91f096fb0f941a04b799a6a07d47334b718aea2d3e3fb8f7296433a3c27f8de6882749b42094b0b8aea3dca57fc3ed24692bf639086e695cb0acc8014ae19eea191a55bc6af0dd92ace1bd8084952b0dd48644a6d87ce42d2535c5db15651d861ed876089b71a2426d49218e7a4aea415d53916cd207e0d481ab0f0920761549056892b160c24a942490370f04545480b81d24aea3bcc3d707ed1d1e2c18f728e7b3fa4a1246a18d3203a4837451b814214368ad94248a0f0cbc8d144db8bbe00e428d8a7688f701848b8446780a2119c03c4477877e18ec2ba86fa866b17646de42138426376c27e8de28427140427f8e8a81f711ec2f391808147128c2f584390a1a141c315859b09b500ce026802721764a62013c1ad0de21bcc01985f528b60b3c19a80270146324c07d84f920fa207c63b8f69197e084c85f8b0e84271bcc2b483a90abe155c62990b321622d2c3bc8cca81f7009c19a80fb1ed232fa07dc027066a00cc57f80fb0c22331207dc335004e028c64980fb252e2f0c0b4803315fe17e4a2d82cf0bea1d1c37786511b3631dc1098f2710161ea43f283670a960fc42cb8721199d03ee01383350146324c0198aff0bf21d1c6648611198a03ec8ed866f0426206c66040fb866a009c0198aff28b60b3c66485d11012207435086890c2a332a051c335004e00cca2d8aff0bea155c2b282fb179a145c83e881f18ee028c65f8611161d028e019945b05f617d45e685570aca145c942861f15fd009e019846b004e00cca2d86ab2509009e019945b004e17d45e685570aca145c55a83770dde1c8460f402780662bfc2fc945b059e2ddc3a383a7072a03ec942907d08f211dc25284a304be028c64b8b4f16fa05ac0138a6b18ae07fc5c5882b0e7a09943d4919f0575028e0198b7701f641f425283a7072a128c12f829d250a11dc23c8aff014624845ea4a6b8c2e1ba2490c6e90c1e2ada051c74700662bfc07d8ab5250a11dc83e84a31242085ca2d82cf0dde05ac376872107e20d9c05187aa9243326453586e881f700cc235803328b60e541d1830702262bfc3a380fb011a3da44908a6d20ba02343a38a9500662bfc3078b7701f60e9c1ca85f52362331c12f4ab78cde2d5254ac217252529b61ca83a3060e044c046892119324174535c60f1c4124861ca83a3060e044c64b8b4f02d62814672905c903716b463b481387823f24a12464d88de46fa2e7c36d20b9124e2d08720866b204c19a803309263da458585ad19a1124e24984c50066173c40f864d20f9124e24980331616124c2e7c03315fe18447834493866a00cc2fa81ad0b5a2d4464c8f691e86334410b85ce866b124c7b48335102700cc23792aa892700cc57f867b092619fc3388c7b0c0e320a249c4c50066516c1678aff103e41f432686711026184424948138c0e18243068ce9193a317c3bcc16b0ef1193601985f5009a155c2b2942a892719ec3388cd480673da4249864d102600cc3798c7319bd00ce01984c510364012409c675006519362498033098a206c37983a70de20e740d68cd1195a151c2f7905316fa3d0c2e58c7b091e315c3088cd5052609ac4d14493981a19ec01943358cf62d3a019cf6900663032022c05f27fd00ce0198cb3182900ce022866f0e8e1bcc37881ad1ed20cd46568cd10a8e))) (q (q (ReplayFast.packedGroup 6 0x2ed6161836b060d2ec697886ae974715ec3c34b81854242aa5b5c71915b92d76274936296b30b545cb4b57a96252da5aac3b5269e0fe25a5c21f05223f446928258968f0de40bc4b3f8b261c741f4871296770ecc5e18778965f1d5c41d947e965703a43ab92ba964b145c6328512963b3e4c7b74b0f87ae2c261d78583291d236e0138bfd1b7a2fd446d820918192bb63ab883b25763f0c37c4add8b124e7252dc02b03ea01547d39190904f49a4344876d104e1ae21c9c31706263baa07dce31062a388a05cca5b01f6181c328801f036600542de85c70caa2b7479a8aed017212c41d6829d10ea091e264908081730e4c12382bd078e02e2576c1b10366007c1d58559030215ac60784ad29124ff443a4add85120aec1f4866694b711d452d4aa3810602040114a9383f644a2541c02d08b6015461f4a81812e010c7cd4a7f8b7e0db416185c10b6e2fba532c6c316ad296e303918c93ff01a422649fb970e42f496248b98c5218442e54861a12a41943574849876a0ac45f3400da5760034531481187460e5401383030d5d1f1e42492ea8f8b116c99a407b8bfe01542ea820b00561f148c887c700f60d4c90f92ac8f8f175488d47c58bfe175410590b68f53095478e4601889e16fc244438b8b2a1b04387408b8716022c942945b0bea18045e681130aba4a14824849921ee15ac013929924d625044bd85431305180694290490ac6516c355882881174124243928528b601340d680630116008c162923b25a10e2e824848528b617d40d6860b0b964ac4225436580c6461a19bc36d20b50b5e024922e85ab0b5441c40a3a0620b5c1c58c1f004e0e9c1d4839507463f341b2833716121ea43e2860108d22cdc5ac845d168e17c48e080a323620c0c5958b51164a098416d823914c91f162348b428f5311a459d4601804e0e8c1ca8699060a3f341ce8469166e0b744fd916b06822cbc1898a7a866f0b5c1c58c01004e3f345fc8bf52146175460d916b066d0d9616b838b183e1bbc3e38ad90c0227fc3e286d106ca319c6258bb50bfa424c0b4919d0ee648c462787e507e201042f88721087e165c27c88610a890d9660089ff0f8a2b643008bad0bfe1754849816905b646743b990430f5220241b292ad062a118c3688ccb197222e4659881093ff157c2b286d10a5e46fa430c51f25a11f1e1c587c705ad0cde5fc833717ad1f1e031861b235a1ba2300c20d03ee312a16bc38b183e303436e82d706c72b643e38c0085af3034a0e8c0d183e0b5c36b838b0dba18044308c030aca155c289802707460e54182856906c627fa430c3a3073a0d0c0138395060a30bc52d84fd1942318c4308cee94b70e8c1ce8343191e313c4308cb886c718e431d8aed154612d40469431016e0d8c02f817893ff15942ab8513004e0e8c1ca8305193232bc6708c3518b613f40f98a808c03009c1d18395060a0e9c2b4855f073a155c2b2860d2872489c62c862304c20d142f387c50a2612d432990370c0232bc5c089ff09fa33824ffcaa314b6029457646018c7618e455042d7981a307c1c58027072a0e8c3008b43166e075c36e8b5d060a2d6416e89fb0c1a31643118b510bce0b5c5a349fb96ba009c59b8b43073a0e8c59d834310c307cc4304601981a307c1c5802717ea5074300820b180118062b286dd0aae144c01383a3072a0c140eb89fb182e00ac1ce83a305ba49a453f8a810eea411c0b58b950a6627fc65c8a830c022dac8b68c4e93f715942ab8513194229fc647845f1685236e3798ed2918b0d5ca5147c785ba305a329c0270ca630ac61e82df1761194e5e882dd05c22ef2257c60d244d124e5d190b91c750e2e1c5849288b301544fd438b871632cc58e41e583ca19921c5cbfd183e0e2c56c845908121b6425781f70ca611a43e3808d02e205cc60d8bd723d62eb23e3c6f308ba2d1c6598b550cde2d442f687c68ca707dc2ff861d1012201c8218fa50ca6306c5999121011a05c45eb465383ee00ac52887f104ca4152257cc1f08121bbc1c587210b2e1b6436f8ad9034a11642578bf91836305c66b8689182a194c1078b3300c211ec0468bad02ae48a49658c048ca717f48ab88db0ca62a4a257c55f0aca117423484af189e231459d4ad9804e2fd2462c0630082022222cc6df161d0e2e2498c1f15ba116456c838b181219d460a449395ba30321c5c49318f631dc231849318ee31ec0138c270baa311c0fb85ff0ca21b7c36c861d190a3224404880720863e94462912117722f7c3e2880d0692201c7d28809208631ec0138c270baa311c0fb8b3f0056294423387f1037a086c1df838a961f009c2ea85d118792c262348f0295b3116456c8cd717f92b6622c8add15b22c2463d4ad9983e124e2af85570dde124a257d00f095d124e20484928bef160ca9d44af8a5e20d222ccadd08b212bc2fb8cbf0cfe33422fbc4af0d023d12257c29d095e1bcc2f68646895f009c1d3839504b2454c6de445995ba303422c829d183e009c3408e4b04122c3c65480271c961bcc2578b4b08c217dc115864b282a122c6648b9d202220245e586d9199517de23080271c9600e437983a10fe2122c3ba8645208e17ac5ca8cc8895f12bc1ce90e30bee4ad49f444af804e0e9c2b483950aae12ba2fbc5f7228e00ec1d18565012e481404345f780ba451a257c4af15b1) (ReplayFast.packedGroup 6 0x9de07c80c107ce0f941f488f1127a246c4818277121908d6990908d113903ae8469321112d03060608395082208d406085c70b7a1b8c32380ea846b03041ca840a81d706bc0d68c11214e2fd45fe8235119d0306060863b0e7a06c400d8021036603ac1ba8f810786225c47383ab02961fd2075c73d036206cc20283ab01d61042202c405078e00540109321023a313c6f3473d8182102c1d683c3078e1cf44728811011e22dc0d781b3035a1c7c38d86d711e223cc1a188e707ba160c590884b0ff222ee38286710b3120460d781ad17951cf631d80c081d71b8c07540c181823f54408873c915734ec6aa81f51dc120462e385bd115620442e385bd035e07c43238e60915706b42e385bd0c8e393a39ec8cf078e0eb445a873d0b06171c2de81ad187a062a408c6471cdd16a60d881b3078a5474a8883aa8ab30d3c16090dc84270dc40a540f9874a232c07c8371118503e600a83a501f20f1c01088cb023a006c0a58213080643ec42a42138042006c465814b074a03e41e38811074a1c7c04780211196005408e85bd035e17240d6859125de4e0c5d885530b5214bc36d90a70426237207cc3a50e3e232c0d780150362006c01081b3035a4c4445d811d1156154c2a885570ab20eac0a58b6f0a5e03e41ff86db214e216a07cd0fb01f12dbe45d881091570e9438f88aa91770e9438f858911574bbc43fc01b0b86114a408c3a50e3e232c43288bb10a90e9643588cb074a219442a888f10f10e9643288110b120ed4465937110aa222c1ae9403074a1edc43f859116dd204646585bd002a00842e4811d11561abc408886510ae21e40788c729157232c2c2937110ca215442b8b0f1115204646588111155224e2e385c30e26224c3874b7d8b0e4c92539ca731a42397c0fa8e4c85bb395474182db05b92c863ab883b28da3ee47234a998b8e16f47ba83cd0c8a547248bc1af03663f8a465c85b1196171c2de81af002a006c0d6886b0e3e0dec87089170112136443a86450c722a6248bc8cb10d643842628fd7053a0dec43283bb0b8616f40d781ad02fe3b1448b862326e21364445833110e9245e00a80210b0a162409248d7899a4f1a465c8cb07aa0ed4a0183f911ae0ac446948d7853a0fc40d7834f06b6245c47088d717f60aa44678f8d11a1245e2de801500421c642c9937115ba299497585a9122e049459048cb8f6e3e4c7c388cb069a0f540d781b310ca0d3c433819f02520d041a383ed0d623f7444548cb8f7220ec3ab87b71f260ed40d688cb1c8e21947418b971f721c6443c885711160434626943e91970ed44654b438b0a4dc2465c3730f7220ec3db8f9310ca219c620887f1196215c2c492ef0dbe2e5c1908878919720ec3ab946310f21614a3f48c78b0a13b48918f98918706bc00d802103660f9461f88ac81f303e444f48bb90fe215c2c1955107c60f6c4458a6510cd22b60d781b316f9229e1d783a491430b049a3488f87aa223a449c3ef0cd1223e5cb8fb51fdd0b7616e906e904316142cf4811913a5244447470b89b2167a329c2b11ef5099e0a2882e833b1da4428933281f3319407c889d1752008400d814b0256383a07cc0f917523a0a07cc0f91752008400a8c65023a22ec0d881b304ce0eac0ce80f11bb106760ce88cb0582194c07a88c28ca7521c46385c30b7a005427686530a3220a421e846d06ca09c2329c4ed0b86006c01086d10dba09c41b285150aa22082138c1af035a3b1445a42678b7a17245de86530146204497e816708de2d0a07ccba900420054632811d117606bc0d6888f04e222841e880f91faa2ef46158c4b05c2160c5e481f1112503e61388ba901f2067445888a107a2223c1dc81af28062f0c3db8f8724f906760d7801b00421c2c0a58e0f1cb20c7474040f984e222841e8888f07720b045d48021002a319408e81af0036229c45883ef0296226c07c88ab175622b409c8c41033a1d8c3c282671c492eae2ca94aa81f306bc07c94f31bde373c456831d0d8237f2453c2711142223c5d481af07a20ee4a468bc329063bca138c88f1752008400a8c65023a006c45383e707d2052c44d88b117560ee416081af035a37fc7798ecb1c6e0b8418e82711f592eae1f488b107ce226c2e385c321b2196c73f48a780420054632811d117616f42e48fd50aca155c2af86531022028c811862b114e18e464c4ba98042006c0a58021002a319408e8ba91756314c44e4ba997522eae1a8835311252ea66328169113922ee00a801b00420604632811d188e052c45d8ba90fea22725d4c0210036311c0a581af035a2ea46248c2917c22eec18e82e11946327c3688ca4975306bc0d68ba905b62f641898c2097532ecc1898ba89177008462380150302319408e889f1176241c0788baa988f0e6c6234c65802a00840d981ad060a0c0c355811e98c713642d34c47835e006c01081b3188d31661ea90d517f51e9e16d909302d21e9a627c8e5112e03c445b4c15982a30ba61ec6471879311e1a08c3fa98a0d0a61ecc3d1c9e08cc7374c3d847208dc7224c2f835e06b47238e5903e239a260ac1af035a540c72b432385820c8a5a5c3eb043e0a5c0c083cd07560b241658b4b015602c40114bef89924c9a5efc63b0c7226425e8cff10fed2f2e41e88ce8177005c00780ba978750640cf4bb98b0a10ac80c85630a29)) (q (ReplayFast.packedGroup 6 0x30ac54182851d52122c246822b22ea3a92230c0791d1a19f423086771d4a09943248ea880f301540f88c391d3a01e48948b871d5236d495a8c3d88d62e9e3408e9680f300ac3bd8fa5208601e45d38a6b08aa36648a98ea4987300ac02a81f108da30e461e8db504d24a2439d873920863e9453581dd1d4a16ac8a9924b1b3130f695a8c2b1d5130e6236860b03e20a740da84651d2e49ec6cc8233231a09744b84c3584d207c42f08c3514d604c4752822b1872118461e8e9c88c301540f8846114a23e9403c4c3da2ea3aa422f8c2a9873122c2538a831d2d30d63ba834908be4a2203cc02b0e7201e2617c6811d3930ae22c90bd152530a63378ea884c711cc74b82631cca07dc7299441184f19ec7524263a38a18647548263097636d2611c16702c237945408e18984310a4a324c158afe12042a74a5d8dce297437641518026003c0a84c13807e493a5fdc3d517c23dba5facfeb217d2fae57c946297c30ed43b18f9310761edc3fb94bd07f219fc2cc4bdb87661edc3dc8f930eae3dbc0ae8188920f0db44834241854209025ecc02725312f2e2c0907a85af009c16b475b80aa1d6a5e4c353290d2ef6013922e8b4b16142d24a9380aa2a4a133c37304cd011601e804497770f14a2c4bb387ca3c3a594c36d165106fe17081be91eb0e6447a4a658e3229925d8c5e928e52ea61ca8dbc972306bc7a14b6f8c8231b259bc473234d2cae0138c2294cf009c61a493d804e30e249bc027166d24760138c269237009c621490f876e52c2117c239045d03be01b80ee921b0ee47dc490787d64fea120c3d3048124169818bea92070f2c77348f986da463a018c03117b51dbe105876e91ef0de4a6948f5874e340a34bc2cb0d2d23cea3887b68fb30434671479987d21c6c14c44c189e214521c1c3d30a9a13043cc87d907063142476d18516ee30b2474c3eb10cd16a647485a90b8e16f414e83c52a3a06c40d6825911e60a740d881ad078a0964050951d0c6a143442b45a98b5223b4154886291db16a447c82a711b116a6476886b11d206bc78385a90dde5262479c0b70c8923c61f783aa91db0ac442d48e9853a030447482b1119d09b6a1a826d273d23862e385c307d2435a0ddc031213206ea46ec2c129a109ae76f8daf1b6609ac6d648cb855e233a461c1af035a230c7338e5503e239d2461c8c3035e06b437190a6918706bc0d68c2f182a08140fc8e42840f34ec0f882071a9122de2698c56913f30747ea466d855219b49d142e7869e0b0417345a987ce0acc2d4489d97ee2e4413a8c128e2b164c38a4897853a1004442886b1127133c662487f819e19742648dc6874b05c429742f786e651ba17aca730dc6104a08fc35507ed03ae1ea8bc28043215c43f802111960fc41d28c65071a0f2408f83f1074a1c6407583d51185047e1f883a5035a0a6446e888a8043232c43f885707e2225c35883a506da0bdc44f83d107e20e941b6834d0766005401088e10e7a047c34c82f485ef225c35888cb10fe215c1f883a506da0d3400a802111c2047c17a869905ee1b7c837889d112622da44bc897119621fc47688569127164444948ed87e20e941b6834d0766005401088e1023e0bd434c82f70dbe1cf46798cf5079e3f5217ac3f1074a06cc0d6830b071a239c1f883a506da0bd2470c3f1074a164400d858509da1aac7cc902d0a5d0e4e34c839291634eac2cf4897919621fc42b83f1074a0db436086d505eb160c1a681b1035a225c17a891d11c2234415883d111e62d54a9d83c90c6a45fa17ac34d07ae22743bc84d707920bd43dc955310763efc47648978b06227c45883d1113a0f2444b48d19f7e0abc53348cb90fe0fc41d2837910ae0fc41d2859111e20f541f888cb071a0f2407588c3835a234446148f18e321b0444948e78e320a62472c3d52a99238e0d981ad22f1225eaa6889691bb2344075c1af03620a740759499052523462c195072a361a643dc8b2b0611230e2c1954d1186232e0d981ad060a1a8418148c3879223ca44ec3d7113922de0d981ad01d203cc18586ab126d22761d981b3035a160c39e8cd91675226e1ab8cb4902318d4a5e40f5858203d23fac57523691cf699c83f689af0ecc75f92fe880b50d4a0d939e872703a4aa942718aea4d0a07dc3bf151503ae07588e3055e23e2075c2a3055223a2060c0eb06ee023c07d80c1071a03ac0d981ad06ee0c141f381af0dba20f440882a311a103ee06083e501d60e340d981ad06ee0c141818271080a06bc07d86d1011d09c6074869906ee006c010814b09ae042c99086dd20de09c207dc73d072603ec7164393863a0e4c770473d9e220e4c71844d7803600840b6814a880b03041f288e707ce23dc1f4891d0b8e170c2de86670c76191c9ed4277877e18ec26b8332846b197c067939081d703041f383e507d20f3c13b80eb121e23cc48e89050776086c16087850ec64c8484688b081d709dc06080eb26420f941f388f7003600840a594cb113503ae9d1827701820f94428876901d608d448340eb81820f9443388510ed2212c06083cf058252e4075427790be171c2de86470b86030486c827707ce0fa4202890f11ea18ec9ed440581820f9c1f283e9079e10141df891d120a0b0423b821b215d10162e385bd0c8e170c06090d907ce0f94202863b27b623da202d37d08ed) (q (ReplayFast.packedGroup 6 0x85c74082031cca083c72980751d4a19bc7588ea904d20a1c99e800f056a0ca4197925524a101d62f7824f286e0724008800f05e60bac0f6903b0b7e08a428381ee80b301d40148e8d00ee34cc01680531d3a20341a4807b00b23a5a03dc0531d3a00a474680771a6600b4404901124321d2202cc4671b6a4ad402c407580523a340298e9d0ba618740298e9d0bfe01d203bc07500ee4aac729407780a63a740fb897a80a7014c90d8d3280a705bc0298e6500523a34016807700f61dfc1a48b8a80f7014c73280291d1a00b403d80a70f9901ee03d8e5300a639940ff805500523a3401681311c3201b481f8b951d2e3ab40ac85ab0bb20774752826523f601fc75483011526379473991f50e0e123c6cc415980523a342128ba1091a123c6f28ea5064e3662098c07b1ca6014c73281ff00aa00a4746802d0626491c3f981db0c0610941328ea923f63a9419a848d1b323a5c38392591ce6057c6da40a78e822e2a03fc26500a639940cd91fb0fba39ca03dc0531cca07fc02a80291d1a00b403b868d1bca01ec39d87392022410c09892690456029c74b92591d5a179411580291d1a2e742458fa500a6056403f8ea5066a3664a23903e82b339947548eef24c1029e0148e8d173a122c0298e65006239cc02a802d09261f146cc8ea5008645d43d48ea924be36d203dc0531cca00a47468077005a2e2a03bc02908be3a32029c05302b20b5c69980291d1a01ec6f280370c1a029c8318db500a201dc39d901120860a0c74081df1ca61166238907083bf082c49a4077805201dc74640a782b20b5c69980291d1a01ec6f28037014e36d402881df0f9a1d0403bc45f00ed077e739815905ae34cc03d82831d0205fc85040ef80de2ef2053d25900a73a5c16b80531d0234cc0538e73042201ec0ac817f1281029e03d8de500523a3416b8d331d2e116c0298e810ede394c0ac803720c61c1c6da8d9900a2024424780770e7640443a28425014e16bc077405385ae34cc89b8e1900a600a4746845b02b201ec6f2803700ee1cec8088b9303bd056616b8d3300f637940b281591d0244dc70c42d780c245ba0b7c16f1d010a0e0148e8d0dc22e5475641df8dc23ab203dc07b02df1b8c758407ba06201ec6998e8118321154037906b05ae05bc72980291d1a4b0c75686dd1d6105be60c8c1b041608447298e73009248e4a3b828305de3eea03dc475007a473a014c0291a66200c237816f1d3900a6014941d1d3900a601481df1cc900a60b78461085a01ec0148459179a394a22cc4590e723e9452882650e76410c03d8203006200ac3f88e7304560ad4758446188b20d24406820302de11540148a2b1d5a1744956445982de115423084591ca5118603d8365005101ee101816f08aa3a0403d8e5308c2115494044618bfe05bc22a80290e720d247d2880d22be476c70c8ead01b628ac8678f751c81077e0b7846b1d2e077c02c4269842a20dc73941df82de11ac74b86811ce64504613416f82de0d3430d802923821ba20b7c0291d0205bc1b28e5282df3a040ef8e6508c234cc25b8269005211ec0b78e18896f0dcc8b641df88c234cc01582690052470475685d100aa077c0ab8469223e4ab20efc0311ce611846998055005609a401491c11d5a174430d8469255a077c404830f0dca410c20491f3037911ee2348161140911860148173011909a601482691d020d94729820f03ee34cc23d8e6486cb17d45e642698052012c10b820d040234cc7298e65182617d494281130399016633a8ea8805300a473980591d3a379460c82331a6611a41348e81050a0d94729804d250e2f647568e650ba2080c407436580b23a740148e73050a08cc69984691bca17541078365101e39921b2c0591d3a08cc699820f005239cc1348e811bca059c234900f00de05dc41b8a051d5211ac33a8e96850b17fc2fd8e651d5201bc41b426980b23a741198d3308d200a47398de5042e09a4729807b10461e9c73285fb061e3aa414391b284d3016474e82331a66085c23480291ce6379460c8bd91cca17fc25b8349101a44ac752824f11d63a5c33a90e71d5108ce020846f105906ee33d8e96805300a46da80591d3a08cc0dd81f084672e9c74e41f188d6443a045c67d1d4900a66f2808b005207c2045c08b03e334cc02c8e9d06ca06ee30881ba8117016474e8de502ce30f410a89fb00eb40c473240599bca0164739846d100634cc01492731cca00c40fd8e53009a4134942806d09f238640ac80d900ea1cec3a5919728ed016602c88031a650166826805900da386202ccde502ce01c4094817700b2394c0378e6503ea182c2368a05174a119474b4059801e1c1ca1b860b08da49e45d292850116417a018c0311a66016474688031d3a2e9c0188d3300b23a3440181f080b301641198e9680b301646da80311a6619e475492b508ea30ba119c0591b6a00c4699925903e32cdc74e81bb8cee3aa202cc0311a6600e403180591d2e1a048b78e9c80b300c469981bb1b32016413480c5083a018c0f8829d03a211cc59b928d1d520a5489489a10ef6410c53581311d4a08ac25389a3017e107c4d28bc1237d06ee02c85e1006234cc0f88233259a02443b681bb1f4a123c89480799d2e2cdc754403180f23a3422f84611d3a01e474685e1005601540f880311b3230d46da92591d2e) (ReplayFast.packedGroup 6 0x242c1a7813a87070ed425b857f0af60e0c1c388a911223dd48e18898870722cc4668933070624e225bc3d5083610643c3884b0ec6067c290936d111910061ea83b5083610642c184010f621e1c3aa87b710961d8c95d9403033e03a41a681290a4205e49b688b288030f54200893a89271c64631447b8ca233fa233cb7b08ce160c2bf88c088cf106c20c87db0e66118620c84bf0ca2105432c888c88b718e4a1244258c721252200c41b0832153c3d793cb0e6e2144a8d86730e090ffe428936087430e844608b7b12490e8626c9103085643842ad93c911790e1e42c887b10ee0e0e08691030ab6408a1a4c4c50b4d0cf61e190c484930c7452d40bd849202f219ccf2f1afe07fc7804335893243b482c4323976e4994191432f8832106c3c3432987820cca193c58b20de3eb4074884324924722189c1f321950bd6251930284630ec4aa5422d870e08c4116901d03150bce112809e85d7008c08e812301562dd2170c3cd032d0b7610f829a80a31ef43e987b71f0e0f5c2ba88bb00a10b5e3988eaa856b0aa47bd428f8e323f22142c4c9289e196434142838c1210a432a426385c2098a134c6892405098e8ec81bc802b00545404229802a2a8a104c0151171081600a8b4a83db005453f4067802a019a0efc0150d95077600a94ec83b7005476741bb802a240a0d9c01528a906c600a8906835f005463a41ad802a51aa0cdc0150c9d05be00a88f882bf00545f14159802a4092098c015166103e600a85ca80470054011405b80b644e2010c04d250d00560108015118503060fc82051a6d01ee2c49106804300540d881ad0042237c2ba807b0182236203dc3d5076a00540d6954d119e16a454c8e4507f222d403d87b8804300542e385bd01f223640108a99119e232c3238c8a81f300540d881ad0183030407c83c51532096c05088b50c6a143207cc015036206b48b480c081734f5405c8efd03ea35e205cc20f03ee353a053c4cf0665022e267865d019e0e0ca7f407f85ea2de203ed08d1f2a3daa03dc83b0eae3efc95d890d1f5a233c07488d30d32238a03cc639102501de1df90890c7e4c4a03accfd0472360a02cce2124023aec1018ed680a718ec40a40458792394200fc3ef0e29006e38f8c1e802b007c022886b07fe100c204885b113e06bc00a801b18d6246c0fa8ab316c1011600f834d053a0f541da83f50f721ef441d87d3008a215c01085831ee62212022c3b5186221d47ba885f0c7611dca5e88850af621e45c480f8803f216c00f886b076a0a740d682bd008a0f341e4885710ca0d6c5909016808b007c02282bb10d6016403a805315b23f5203ac5c30b7a17240d981ad12363b2c113835511d1016600f804505760af443580591d06007c15d804510d60af402c805318023f52029c3b507d60fbc433889711162314010805301f101660d781b3035a0d6c1aa81f310ca219c18289171fca3ef2022c1af035a2fcc5fb81f317fd007e02c84070802007c432885b008a0acc43180750e36222a03ac5c70b8606bc0d686ff0cce196c03a8fd5193631740f98c3680eb24f464e81f318bd01162e385bd0c8e217c31d81b7181e299c7ea401f8802101c2e385bd035e00540d8801b003e0114323885f0c76303c6788a671932316c0f9885a808b100420385c70b8600540d8801b003e0acc431871b1116199c32d804519363274678404590c6216c0d981ad0606171c2e186ff0cb6199c03a81d303e607fc4338d41008a22b203ac1af002a06c400d801f18ba317c6784059835e01641e1840f11c20f941f483e710ce222c431865b1e0a074c42d405990b621940d781ad00b23bcc76581f703ea06dc7978d6310be02e42e682b31e661c44431865b111501660d78015003606b45168351010a219c1b783c705ba215a029d3bd10a901462ba8b5480634cf49dc870e805b0cf419c83aa8053014c74e80291d1a11740188e7300a63a7414280291d1a01d40298e9d0ba642dc0298e9d00ea0164699802d1b6a014403e816b02c23a0470c900f1cca4ae4528405180523a3403a805319da3a72016c0531d3a01d40148e8d00b234cc016872d1d5a174c03b8ef709f2446c02c8d3300ea014c74e80291d1a01445e98de525162c7c6cc815702d605840218e81225e386203bc07500a63a740148e8d0ba63ff2018c0531d3a19dc754808b00a600a402c80311cca3a34699802d00ea3a743148649051e36d4944873b20222e543a48ead0916464a018c0291d1a01d40298e9d0ba64ab402c8d3300523a340298e9d0062394c0d6805500ea201c4068fa506922e1c58f875b1b6a308c6cc405980b239cc0298e9d0cee1a0403c405980a63a7403b8ea5037611cc02c4077a882394c03b8ea9238a39940298e9d0bfe00a4746803900ea01ec3968eac80f718a40148e8d00ea17ac7fa86450456122c1d0407780a63a7402c867508e63a5a03ac0771d4a01d403f8d3280eb01ec73280531d3a306460d8215042e083c7398e8100ea394a03fc05900a63a7403f8e530412098c739407f80ee3a9403d8e6500c230642f7803f0c3231fa03dc0531d3a080c0fb81fd1a66394ca208e7280ef014c74e80771ce60854699805900a63a7423981ba80ef01640298e9d00ee399410182631a6501de0298e9d00de20dc614405980ee34cc02c8c1b1832014c74e82151ce6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x269a286c5fb0e3a09041e285930a190ca6120868d12d60ca44e883b515163dd44f1468d848215d4115887d06522744333c3d517c23dbc0d080570aea3dcc064863f0ff10ca6194871b0bf5031e02b80c70c7f1d5c41d863e865315d412083290d0a269c10f866713a20f541da84cf1516421c19989e3053a5332333c5fb07de199c12043298aea0904115887d12d61a344d384cf1ee60ca43fb87f90c6a3e4c3ab883b14c6028457289d129fe3dbc06680910c7d1a161ef84cf019e2912286c3e90e262604132840f2332399c0e99389138909064ca86cb13a20ec41ea850d0bf61b144f78589055e553c31d954d0f721eec2bd883b102e27a437b8241134e1c642c9801f0ca21a14262859e8483086c120890f0142321c4db470b8aea5532383d00916d11b2e28689950bf618ec36586c513dd1b2e2c492d50e3a45f4a0f8ea68d8b2654053c63b077e029a286c96b132a14344e8864f8b062392286c96b132a20ac4f185fb0a1a26dca4889e90b161b149d389ee8a1b25ac41589e30bf6193c7df863b1086143439a80a1257603a436289ef082a4eec32889531fc23af426689e91772276a362cfbf10861f4c3a3468d84ca033c0698db68bf727c42fd8f89134d18fe00283c10b064aec0c58c3101b200bc926431b87c63e4c7c3831b0f5917ee31f85fb132a193e15689808bf727c431f868d053a1b144db83bb0bf6087c1f38ff1107230c44f180b70c9e4b542ba89ee8d8b18a42fd468d8d1a17ee2fd89d08d1b25ac1f3829d07823f9c4ca864927e627141b894708c93160c3aa883919d2509231fc9f10c7e19244e89495136d1a0e1f183af07f21edc7c387051f2650d425d8cc48ccf0acc80d46498c9218fc33389ef25ea1c7c4db92f7132a260496e87b28ccf3df44f84655820a408a327c3e7043e0acc62a8ff10c6a4f92324c63f136e27c44b583b90c923dec4e8464992d627c47f3864e8c7f27c431f865513de4ef44a9866713a2546c1da88c50f6e27141f582c30c9245da333d3bd12a618a497a899502320efc31d89e90af61bec41c883b1f26182484689c48cab18fc4f8865513a20146028951a8cab18a44ca83bf08ee2a2c41c883b13c63e4c304858f138a3ecc84689528c7f27c44b5863f0c9f4ecc4ca464986da0ddc1bc89c513a201f44a9463f930218a44e883b30ca518a61598377219118761ea83b50c3a26dc9de895314ca226c4e2461d876a164c5328719138a0d3ca0187b910762e5c97589e88c1b0e348bb46098ec6212c7ee943f0d6204a46ad46038e3e4c422fdc2b1130117660948baa8ba317c421c45cd8d564fe22e5c6ab1735172636286bd01f1171e1d9813917850e0e0a080b2800b0e0c00245b3a98208c2059c0ad0166008a20dc57511c910661dd8a8a882f132c2cc43838aea106c20c87b116e10d262cc85c90e090c961548f40800b0014443400b83a60c92002c4170706171c0058005069214cc4978add117d105e2e58349882e16cc1c1893b082a19441a4800b083610645d187d5097d172e1c185b3001600142998535125e22949dd8a65121253cc48945c78e3e16ca1a4c5b30e3e0d22005c5c700160e0c4958b43124d171e1c1887b111a164c97843838706002c00285c712450e0e38f85a7098a10641c145c9897650d22e3c419099a0e0a20bc4170b67002c43644178b22105c212c71f27b9105e20b80050b66122c212871f1d1e4e0c839843b1d3e01042348d34884b171c2d98005084a22fa2e3c4c90b65170e18e91108b7b121407c45b38e3e164400284171d1e168c9c185a7094210e483f89310be2379c2808eae872720ec3ab92bb07263eb221bc591224905660ac8023086e14522d7c5211fb91006051856c801700144388401083221dc2c39371111a133400545ab889611342db800f087916a621e955c8a9f01b4227451b887610e4007923e810f010403180868803132420b84190801109620b84190849141e61894bf107112de15483b5099219748404401876a15fc20044678b120f343ae801507f911863ab8dc0880318e43da43ff85860dac5e2432788560c9c34c8ce70f9218d428d9090870f1324982400b8016513a1c1d361001719643eb4005800a136443b8005098a002a002c0050b4d0cbe32c910a800b1c7c0028719070621641ff83b5083610642308ba3065e15fc43d8387025a21dc2008880870f0f545e1835706c20d741c3446187aa1d8c3dc819f02c647721ffc383117a24ac1f183a1065e15fc492840112522c9c3b483fe8803136403d43a190964d821c3c8d516ca309448a4383883610642c183c10f621e1c3aa87b710721d8c95d8eb3176e1be484680e90d320e0c1c3812d02b6500c493955312510e1ea1f819f07aa24aa1c1c0e902ba50fc4888b9b123d0c462bf863916a904ee2c3870a800b001409d84d921c2001409d80070b26122c20d8419114624ac1f1933310962e8c19789270b060e8209dc13b099221da09dc41b0832002c49288a908ce118443d8ba30fa9002e20b841b083215fc3d887cf2689001600285a7082e11ac74740078b0e40aa002c4550b2e1c641c1851f0a921f8c3f0874f111a0ed47c483d50016001c00285b30cb2513c8e18fcf2216212c395813b06221e121c1c719076a11542cb800b000a10041c18549115e232449d87e10cb24ef43a78fcf2216) (ReplayFast.packedGroup 6 0x1776377870d2292425a2e4c5b70b91175e20c89e08b9316ec2dc82cd212d140e5d5806d0b1a4e8408b83cd09f6041417544fb879a0ff2268c6c10b2a22dc29784f5117109ce1b68272897714bc42a887c844711fc31088a3041206bc1118fb0883f3d347a58e031e6e140c2ee868904c50b866b78d730cde35c2139c3ed0d9a0f340c092a51ca2498c1108149028e008a102cf89134902567ba8095040a277c1398117116a150c4ab42738a7a27b2102c205012a3dd42ba83cd04e60b842c68117116a436c1fe82eb079a436c08b88b507ae0ed420f86c9029222ec818882f069a0fdc7e787b70ca23e4c7ec94350f4a150c954441f883e26fc2a18948883f231420f84bb0b310b862ba94f905c212e6818826685c3087417083b52276107c2cc84d113b22e5c4d8441f87ae1fdc89987fe86930d3c4a34273840a02547ba8575139626bc4e683bb09a216643fc883b117a1be434c83210a86252a102c095274208144f6853d13bd08160c08095274208140b782f729f108167ba8095274222b42cb84dd040a53e41bc8575043a09cc170c9c30a7a26fa139c3b5021644ec8da8699177e0e5c139853d09a216646628f890fee0a749f989a484e7276427e8501098e380210ec9e10a7a275a102c5971eea02549d088ad139a272c4e7841f09a213743908f3a812b0f3410281951eea15d404a89e713da087430e89ba843b21641024095840a3dd411582e10aea172427d83d70b2e02541b98afd0d3246d441c88431f263e1c3e98348812b15d42e484fb0aea12e41da83d711861b1489d83170d661ad43fa94bd07ee3f3c2eb87b70c4e3e4c18d9435035209cc04a821c8d8b27044e189ad0c3b1c1c5cb44fb8d621b2425cd36d10a21f4c2cc88530e6e212c41d83d7076a1fd41fb8f8b09721ebc27d89b5069e270a2e4c575139a1c1c45e42e1840a0b842e48445110222dc09488c28b93042c30e83790aea1ac42e4936d0446212c429883b0e6e48ec08583cd0fea52f4a8d86990c6a0a7484d825f01562194114817a85c308147ba857503020b840b786c485c33dd417086b1088a220445b8129115d081610293a1022e16341e690db07fa111417548af939a26f4263876085c327344de83dd16462da2102c5750b2e545c45988c10d62230c09488b710aa1114170887d21a214bc2af88af0e42081225dc4c7129d08161eb8db7040a1edc3de8f870fa61c1425d8598840b0f5c1da951b07ee0a740b18205255122be35883d70b2e22ba461c3d7076a165ca1f8bc30ec60d3441d87f50d322bf2460c3d7076a3e2c7ee910d10962144429883b0fa61cdc3fa859907ee12e40b1878709f62542457c721076a22bc3dc883b0fea1a641be86e6915f0fdc45794fb06b6251a45fc8510fa616644298737109620eca8d867f2979215645b844510aa0b8245ec9cf172e26ba45dc8b700d222e635d82e0916b22d45e04881879a042c91d8880916f154c92048b5a67e0c82459c9570a7e27b2320c6430c8203e2445c88b004522be4c2897512f225041eb8fee8eff1dfc19c48ad879a2d4c48248a98dca0bf437548a5804e499a1f0c3d707c25502451c61f0c4203e244fce3702c2358a44cc4f30a5d225ea2d92450a252246300856c911b10d4206488ba19a46aa443c0ab10c922160a2900290cb050c432488183321aee05586ba90fb0f342a984f505c20ff4058812290f7018ca4e44e589ca22da004cf871fba3e4c7b787f5297a477434485d7168a002243ccb11172e2b9a43bc1d3063d21d60e9945290e313b42c5884690db19ac5b7486b888a008a433c06302f9219609f802290c7131c4f3485f827e03f40bc4859a54a216242dc02304524f12362c99f07be033c3624859821648ec9cd80ab0046050c5a348578156027c2aa82e081eb0d4c07a4855815606ea41bc34f12ed1b164cf89d50d8a2732415c019001e048a411c53f1571205e01e8cda8477402c1d783d3043608eca5c46bb8162008a32ac6bb035d13c62788654902b0db4921480f8ae629ba401c65d17dd200630b86ce8fe73fb416647f1876a51b4a0147e187864eba0c5c3b903151f762dd91b88fb7161c2cd84d90801075e37386ed0506075a3eac6e714ba1f360c786ec8f930acc10f83c515ca09642f78bcd28b6146205dc0bb21a11f1631a91648f770f34a6f47b586f63f6a3d9cfdf172d1ea61598a948f1715d42cc9009211116d63ab8f84843b08742da477f842e509a125c24504960eaa3b7c10b02f11db608480b1150d00363789060800b0014006472f800a1cba391c0050e45002600280088b6b00142da475b800a2002393c0050e4d1d3e2bd869f296d1d2e1ed812b0e9303cc89f4747829e532a3a2c1611c351d0630a8c948e77160c5db47399076243c854472d8142529a395c32716191c7638d92f68e2b0fa438d938c8e270b0c5b147119ab654d45d9470f8c761e2a365c69f17051b1632f84c726151a3632e80cf21163e8c5f7461d86f243ba2fdc71f25ed14361d891c286530f5c1d893a305423de2045c2a9011509062fd832913de164c120861d13a21c749ee4241848225ac28689d107aa0c944d3868d07821d8c7c9875710761edc95d8a631f5a50941fc83f705be028431a829d247a26da346c24107aa08ac43e81a1033e0324066863f0f7221244c0450d848217ec38e850d25ee)) (q (ReplayFast.packedGroup 6 0x232c466866b088620bc45f48cd8cd6165c04684cf09c63a54695873108d2117c748941d1d09232e04a8799078a15d446593152366034c46148cba0d602543cc866b2a5a53e420488cb16de3dd446688cf08ea2162467c44529b5233693588a3256208740908dd91baa07fc68348cb812a1e6445f486d90da22fe2ba84cf118229bc45f48c98f320252461c66b04d623065b989aa917f1a344f342498c0a092245cd53f1dca07dc78c48afa11a2c02070c06501c1216ea0b81110202216c00b8222915b1544896488d8b2a4682445ce5d29b239e2440d0db0d7521f633b8e948443088404f4867808200f428a42cba4de14ba0fcc2cb2a1608440fc45dd8bba3a9a42cd2f30eff1dfc10092528eff39340f98e5e88830104220433986721dfc6b182031de5215e7258857041a07cc77c48579e5207dc776482fa7f22dbc0d945e3946e178c6b1481b9d2239e41008e5c82a7054c68381691a4d20462a8855d09691fce2db91fe8fdf1ba42dd87a58b82188a3bbc21f25b2022401f92328e1b39e469581ff1cb91ad678d86731e8e19dc7a846738ce619f47a4464383061dda2f1c1671bfd16c68368ab689cb33ec0fe8cf683f307e46a544cb87ce0f148418a6d09963fb47f5913d217d132e1f3821f27da420c00c87f288c3355c6a581fd1add0fee98b88b685334254a34414983c60524417428b80461aec04f425f8442215a122c027078a091494e41c3858203c4a5a410788d211746b2409583860a2c083809512c6097c26e82048517070c14593cf020e15d45b989d4824f0f04093428b820e02542ba8963133e273c1e0828b13aa049c9d1428b820e267c0e18299099e0f3c144c0cf29f909661e090808387070c27682590996165c95882890d5a1c840d78cfe8387041c04a89630aea096410f84cb0792165c958828b0e4233fc33181af1ee619040e187f908c20982145c2590b2e0a2c39084cb2562041c67f86c1035e42741bc95168517041c4e689cf0996165c4e586b509c9049e093884a84b3041c26582890516252c4388259139e14f44e5428b820e132c29f89cf0b9a150c4e54259a476111406982588513041c04a825f92c6206c4e64107820e0a2c9e784cb2562087c2ba83fb051208142f185cd25620f24753825f0b62177405786510c8648ec1bc885a8c8722cc1ea88bf0e090a26083828b07f6132c95882050512178e221864085134ac460f821f1d4e16c42ee91310512429422282228bbb3aac5b788a30cde3a7a2d8c3c91f890fee42a828b851616c2183c2c30d920fac1b6888524c60c1ca2480c285171bbc08384cb07de42942ca8095256233fc36081af05160b0c1b6914485171aa4014859705160de484e86e90fea0fec27185e70bc6154c61d428b8d52070c014821f07920fec32182611efe02d414582230fe2370c87786e3181653e21fdc1c30aea165c27084cf0b321fe43ff875710761cdc408821f079209847bf80a1053a0a1ca8f83fb1cba0c544b043ff854a26aa102c597099e526a083c4cb0b2e041c10283790e423a0c15d82f7236639d473381f9055225ca102c10707fe132c2cb872101a636dc954853f0a861e942e682051165041e1ff84cb020e48ec1bc80d304b2050c433425986f20f2411181c1016a043c83482bb04b1041e26586c10b2a1bbc1ff83c90bba13b43558bab0fe220a43f781070e19177636085950dde0ffc26592b129f2034c2ee81290aea2fea2eec8b7048614bc30e84450886088c32080b5085e45921ffc8550b2e17742cb84cb10b221f41ff872090fb00a4265885906f2165c27084cf1cf20aec8d98e6b1cba07e418a897690b3215442c85750b2e1c845d5812917f521662ba859701a613842678db10b324aa43fb853f1f26422c4d248558b2e13842678e988d6b10e42f889048d671acc29e86b48d5b1ab444647f180da4492386d0cd004640b40c2802d15fd132e04a84cb0aea1fc44d7896317d6273c7b987f90eae55140749417139a26bc1dc8a8a8d431c347b944dda7f21a84a0b44cb812a165c2ba87f1139626bc4b184cb0b321fe43ab9463139e5514074883b0772243437c8b2f0d32162c28c84dd2092392a41bc7230e851fc626780950aea16643fb8f931ede1ffc39b87f90eae20dc1d7940306b61fc44ac48378252257c1d98f71280603a41a6815b02f2251a3fac52f028646923d7c121043a379a386c7f90ffe1cdc3f846c58d8a27b2383cf4f0cde3d4a362c96f292226ea35ac9ed14de2692359c9a114de277a313c1f7233918760c18cd28bbb1b0439045c98082012c0bb4223911602bc011421d923225a44a880f1136902561e68095044608742c68117021a066405588651755140e377821f11e113461e680230d7604240cc421d8446025410e814504ce13440f1906a843b088c42c8223012a1b042ca86ef079a060410e844509a204fc35d8f750f764334432885701a60fbc83a86610b920a2c3228fd0897712ec41b897489770d6c1aa89ac8597357477681fb1e1508767ba821c84e71abc374421d992e15d410e85990ff220ec45e86392979088e04a8503044602542ca86c1097653e2111c0950c3a165c7ba84e129f2088c13984452059088e06d8595079a060482c882b024640b435d803d0886468484782230596177230ec3cd03223dd4a87812900da1aec0a38bfb115d) (ReplayFast.packedGroup 6 0x85c498c931041a07cc77e49319da2080475c42179e5a3b1c0fb8ef083ff24c40ff8201042e353a0ffcefd03fe35e246fc8df1266082c1068d78926735841078f2c91bf3b1c76882171a7d041e499810711bd24ce22b846308ca359a498cf2d1ac2080c778492f9b9a05846834785809610f232fd1c51d410536036814c84ff45cc74986ae82a3054487c406b80d605f20d1c3e30436197c0678785034609fa136c84b0ec609b2164c2c902024cda495c3e302721adc86f940692530dcc8a842a385464a8a48cc2ad1231249e2768b24924b03a45a34923819e1974a77938721e109be1d8826e91e723cc1fb491f86d6215239cc3b5069e1ce4a93491b8c724e3a48cc1b71d85245ea6883810f7f0f5c3df491585820d3ca68491387663f4a488c3ed29511e0ea5e82b106aa1e0a487c4c926912156161943290074b74911817e8e2f033c401410f87da416c93188550e2d03fe07f810f004506b683386c306e606b437341ab87821a7ca318fe9269506a60d481ab0f5910962c88424921b0f041df89f6921715fc9c749098afe320a0e0c1c10045241e10d82a11f3d241694d9088870f120432c838684df09bc9ba49038cb6378a18cc3b529d109bea00826e83470c640d144c78992131a1a4c34914020d6c51048f98b0a145a438c871188123c61e08aec8ed71dac60a48eb8722089466148d991b2112a474c34f0b8d238e157894291c319e474d48df9e6e117c6b748d993fe23263089031052920764aa881d1192192c46c871f17da284246cc81d1192192c38f8ca69193253c2fd868d128922ee2f4830a903b252c40e8a3d1176211439b8849140d20764a5881d1191001606c8004903b253c1da8c31108a1cdc40e894511b229944a448d990723e4c62088d58482233e38c93ce919b1b0414748c992ae23244a548cb8d761d72464c94f0a0f0ed428348c7825210da102c20526c122ee63c8a34902b0f541da889a8cd3053c66342638bbe098a318c3690e361b0c40a906728ea18c433448b3803a511c0a6475f8eaa1d5c3af8f870ff221149cf91130b311c4e1b68712913b0d741d783f290ef0f0c98848718ed22144a034669a87a19a43098bb28c930f6432448158e36522a3f6c2251101048e32181228fa700243dec539048119261ac887686370ab48024009913a00244a7422d8aea3da20e2c3d702920ed489d831b045a50920a4c7b70c921fb208ec16f075221c2004c89d11660ed4267800913820d5ca3087bd0fa60472004c009012a22cc45d889d028e0f542ba83b502920d748424149aa9a2a820a3c6c907d606041e5836d03da0b0c9588815029244f407c814703624f8c0e28023060a089417f48c387aa226a45dc8bb116722cc44e89cc917f2be49f348bb913a1f1c2ba83b5099e29a41588a4691673df43cc889d13cd22be1d883af1311229615681b71d81227626a80950b2e13843258c8c880b3e1c7c9916d080922061f590c490e30db403347c7876621c43e394030eaa058c58e48719ee20ecc3e38169280521b65b98aa690c304ac1ed808a901f187401144c785464e5a005c3590015002626380091efa1a143cc8ada898f131c3c5880f012a261a407c009101e02543cc8a5f1331216e2a188ae90ab184c820482fa096257240dc96f014a26623e4cb73143d0a2e866828a8b8f0f6c2e347c78aee2f6a33fc591118d19ce33f86728f5f0f3444041c38772070a17fc2ff11491dbe1ba876e867b0f9419e47a7812a090238ac3c30e29021e237808681df42ec07741ed87d607b239ec5f110c11ace1e08b2e8ae70ecc39e437f841a1e9a144c5850f8d019e1e48066811703c489f4009899e147c1bf808b051215d400485730aea3caa2b9c5750b321ffc39b91dd06c229e2004ca1f07ae407ca7f85990fee1fe43ff8f9310761cdc0cf805700110a26045837f159e3f1c569408b81160dfc14485731f122c4a1bfc37f07aa1acc2ba85990fee1fe43ff8f9310761cdc0cf81290f5e2cb47f78c79158e2ca456047af8aea16643fc883b18f22872359c08b06ff15d43598acf143616643fb8f93211a2b0c545841906fe2afc0cf870d82522ca2359c57505130f7c14445dd814a2632111c3c90445132e1e982a10fd909be1d88b80840b0f04137411d8aea1662070d2b10d5203e205dc6d90a5d025604a820525ee025410287b5012a08143148095040a0acc1e293150bba0254276820507ce087c1e280bb1fb63dd436f87c910524fe405a811d0146190a05dc5dd012a1e6410283e70566087c1e2859709c2133c7ed8c09180e1b6436f83ab09961f240708729117602ea2eec095040a0f9c159821f0f3215d44598bd11ee516d67c4899a89c7033c4d54223907616d2102c8c9012a0f14102822306de15d4069866b118236dc75582752366399a111c223012a0814464882f01a6165c1bd88bf0f5e21c442d84cf09c61c344458bb11035088e04a8205119220bc33580d306f621b445f87af0aea3dd446188c1113a1acc2ee926b10b20204041824504460374a5046b3899e1aca417c9731f12261240dc81b0812233a2eec8a3256217723d7c2f7236517767c486c4840b081446580950f3219ac4668855088620ba102c8cb012a1e64335820510aa110c7ba87af256219042ee48d3a7462722467ce911cba07f473545b5a65a16d2465c0950f32))) (q (q (ReplayFast.packedGroup 6 0x42c07d8c9301c206661cf824081f7043c093914f01f609040cc839f8a62273a0ccc37902162a1c90b9447003a21540aa876e81f714f4087923b024e0de408583cb0a7e0af407d90790b1e50340cc8397073e02b4059886525b205ea29fc10f024e051c1bc810b0796165c543921707ce1dbc94f817f025245b41cf911d00760a6c328910b1fd6133c27081cb0ec2222c54440fb81f6273229ec10f024e051c1bc810b07962634543921707ce1dbc94f817f025245b41cf911d05361944885899889ab1fdc7c98c41137911de0948924824f029c4ad80a708ee264c4cc812726c111de053810f0673264c298853d06f2090419c898e877b14c43cc824081c30de495886c119fe198c33081af01c2508437443b18d92221219cd2b10d8233fc84e81ae866f1adc7bb40ff85864b2413880fe80cb0194a074271830a1fb20f6d39b242e0074a23815483630af49f6410f821e0b3c02885970c5206c40b7811d0ac230743908aff050e24420d8c2cf00a2043c31487a7036228944a58575095a25220d8ca11021f043c0d887d30aea252c1ea83b52a9a28020d8c71503622e240878903059e01441f383770fa627c493881ed058645dc3fb853113d107b64fd80fb141506c608787d30e2a00241de878b09aa28fa087c1b103da043c4a58b8907aa1c2c2b8954d1285089624288a28363043c2cb81ed1712485413883b1020641e41e58181059e014423b83eb05860db489e81b1145a089401181e321d62bfc19b8129171e1c84358815f08520ce48868a7118b22a3223bc5390a7e2c0a1d8c597076228c2138c2cf00a207b40878b89028e09c4053898a84e315d41ed908d17c25452087c1ed04e211dc83c8543059e01441f3837707960604161810f227a06c45cd8a2d0e220894358915d21d604a488689568a8715d484f84cf14be1d84505447784e207b43cc93a10aea133c52f8599142e1fe441d8477138909c63de81ed059e01443cc81470aea09c4053886c84e304ac13841ed8a8615d40f685cd13f223944fb45cd814e283444a86668a8707b42a185cd014e14e452945cd8f8e173429c8aaa8b9b297c26285390e55150e0f685751efa150c0538a4d14aa0ed41ea889b17c23dbc3868a4a8a871f1c29f80a7155a173455443bd87860ef450a89f724e218c450543bd88ee20e441d8f930c12427ca1f41ed8e2a07b42ba80a716e6285a0f6c1ed014e208c1de853915790ef6355853914a60ef40748bf10a862ac20f6c1ed1efa14fc55d86ab27f254621dec57507821d7a0f6d2b1059e01441f383c31efa0ef416181ed142603e489e863b01ae26121deca330d564fe44e8879501d20ef43aa8f9310b528ce23b88391f26423429f8b0494271b24161837707861aa4a84905d060d27164e28a1287630f5444d83b1104714e441149038fa600244818a3a944b0f541ed8a24945b0b0c4408027060928a631c84968f171f4c50b87d30f1628fa510d0272315287e89e81b0877b0ef42bb81889437465450d8294943b25dc5cf898494370a447f68feb0c2223d23b5c76b134d1b3e2dd85b70d9d043e1e186ef021d282670d8e0f08123832385c70b142527ee5149271147d27a63e98b6d1471240e07d8a14906f122c5ef883b284a27ea3caca5504ee29823afc75f0311068e9d1884b109e21443ca876903451cae2cb8a331462150c39545cfaa121ba2028c68500a117362ca86c1175617344e887f1205a40f42e747c98c760efc481427b8ece3e4c3ca87b704f51dc67df863e80a3266c0288575118118c6389860880a31c54028410f9652520457f86310ac200b2028c7c900a2043c3b883c9012a165c39082c71349043e3e48051021e267a3b8c5310f4d043e3d38531134a2c1c087899d07aa15d4256cbe1188109c6267876080a31f2413884ad13560a7c02844ad9efa2b4a1bac4bd0f6109c6476837507aa0ed42ba829f198a0fe45aa8271098a13543db86350d32268c7c98f6f02522ca4a8283790d821ba412188b7096612b49f7953c86eb029c54d424b906e1dc202bcfb30aae042c0c0837507860f941618e8b0496482a002c057000a062205ec0910c7d0266a28809901791f263e4899a938b15c45b947c9941227142ba87150f91271638a853f0a8614e43e98a1b07861e9c12089ab13d22714304871312b927a629f8543211a1d8c4f486ab0b161acc9fc8a56943714e429f82410f4e4e844f44a0994122512508c5390f4d28265088a090fa614e42a1824113a217340748575159a2bec52b4a0994121f1c29f8a5894231f4c7ba8b890a7e27a2504ca1b0a7e2b42503cb9f133907660ec82788d2b1a541664a01951628423e2ca63284a02843e2410f86da1b0c08749fb88ee256a4f8c5390a6229024f7c0a7141127a60538a9c93c70ec4150935c93b71afc86942c786f21aac47b93230dda1b9c163945e93a31aac9f849c59592173456242a3876e0f7c15149b787aa32c24d3c3df263505662c5815889cb13940fd82151b3925ae9e8823c8f27197431d821b21e225ac3c9499587da1b0c1b98981827a52124b5c3bb10762d5a4a9c3d520ae1edc3dc8f930342031c0cf493d8af64e3a169c5832a990b4633d8e7a8547086c31d82d305a208bc151493b833e068449cc0c90f13015c31f42d38f120b4c879823c8b7b12c482f84350b7924ce1c791d4842f) (ReplayFast.packedGroup 6 0x20e41b78f87140d029e09383bb07be029c1e392d5275202847eb871f06f60a741b7817b01f61c3c087417b878e0dbc97a80fd27524b545bd8f75015603fc98e84e9045205f4094817b0ed61cba0bdc76b13cd03fe4f694e913c1029e09383bb014e53a407f89cc824f00141dd89d313522dec64989eb13e61a7c08bc57b25f24e8a087c235131503fe7ba829f0572034c37f866b133e19646e240fb933226ac49189c8814f2dac4ea409586a22372028d4e9134900162cb800500a203ec08780ff0f521c8408b80a706d602541e4822d058e14c4093411781fe014407d821f021e1ea41e480050b2e1c8460e8c1f1101029e02880fb021e03fc3d48597000a1c8460e8c1f1f7a15d41b580a707aa12b44e440a780a2043c07d80ff0f5205ea028c051014e1e9450887d2814f029c0288117292207043d38241292215dc45f89511286137413b894c838315dc28f85392a2607044a840a780a2029c49f85390f4e206a08bc051066a10644a74051822e3c9c02881170aee0dac29b80a7000a1b144ef81c18b160c9a08bc41701fe045c3da8575014e3da44b1418b81da3e1c7c983e3286a50fc9cf8fdd035212f208bc0a7000a25ba053c1170a721e9c2ba80a7000a18220bdc00513a9045e00281171efa255a08bc17b01fe060420b836b0f6a045c11689af02de49c44de417b81fe105c3da811706d6060400289bb1eea05bc2ba89c90272218c3b0411786d609c41de83d7073e07042ba8117122a16bc41d818a822f105c1e6870d0156045c08681c10b1a03fc164863109a21ac40bd95250102325a1cfc36b122a0f5c1d780ff0a621a0c4e1829d06e623cc1ad897e84e30ef420b836b04e20e7a1dec2cf06d6001429889ed038201421b5c7a7082d09c693883cd0e1a02ac08689bd05921aec0bd82290ebd03fe342857501fd07063ec841681ff00144604051800a279c20c89ba800b2c2c0288005021e03fc37780fb07de429400487a70ffe1cdc3fb8f93188221244bb418b98f2270207fc6ef00a2001407d83ef214a043c004871d0aea3dcc26a87a680130f241b5827101fe0b0c90592c90381001600483bd031600143de87c712bd00163d38009077a15d40c5853912be00147b943bd877a00243fa43bd9eea062c00483b5151626ca0c5c0090e3a26ba028c051001300240c588a70f4e1c2c1de418b8e3a002429c87a70c1900260c585750d4200242678cc506670ac44ac41998c9e13aa0c5c71d03161e9c20b894a83171c7433180090e3a06642c583bb0aea165c4b184cf1ee60ccc3fc86350eae23c40c585630e5900262eb8599082e002438588e311251c2e1d7835d114e03ac2ec82408b3300247ba84cf0aea16643ff8737075e500c1ad841912f9175e2eb809500120ef61ea85752a9a0ef22ebc241001214c42eb8417114e0f5438545d79eea14c42eb40098e3a002441b8f750c19002638e8009082e1f643314837866a1064517466388322732004c71d0012025430640098e3a00241208f750a62198a0ccc71d073d002638e80090331208e15789928013002404a84168feb03ec3e9c4cf14be26223dec41701f6251a38ec7bd0e3919a633482408e3b1f4c38e8417099e297c4a147d38fa61ef63cc87bc8fa71fd43e983c507d21a1404a87a70e364c64a63840f053a053c50c834d027228223fad32f0fa71a1420b89ee8f8b033c4ae47a5821e251a3c5c5211a22387c1018e1c8e5f08d44e0470d8b1a5382361c3e906e2419c36192df26220a1c7c146b3a1fe4b740c9413d827a4732345c5b10f4a1aba002c7f90eae3dc43fb8f931ede20ec1ea83b30aee1a2c7d6850100090f861e488f687b30f8456983d915ed1a2e1dc87f918d21ffa275c2a912a50ce619c87b8897b12f406680c90f621cbc291868b09d50e2e36087f507150a961d782a526d51a5631c834f26a106160c2815881ff0dac07f45718af64d4a250c3af0f15106e1ea870c81cb039434a433582ae1f4a183c4a1066908ee150823a828f051c1834263872a236a01ac03504c5105e20d857116f6105c5b688370ff1105e0538991082e208c2bb85710b16029c4c78327864e10ac26285990ff21d5c41d87c4882f15c441185770b1614dc12084170d661fe2411c41b0ae22dec40dc0a712b51f163e288f08ff708a47d080228fdb3fac1494571814e0ef64c980a708360ef42b847bfa6ca2e5a2b8c5710c111e561bd817c85cb0edc0db82e48f170f44aa4475f8a6e272a20dc60d1616106c1ea80fb131222bc3ff873707ee0d6c4b842e586a20b92395c4a50a291c361f183df15a50b2609e82c88b5f212c3b185ae8c132dcc4cc417b86e605040bd4185830a1822333cf931f0e16be2d7943e8cc7029c55442ab86b60aaa330c34f19a9060e092818321d918c61b994e507d62604011460d814e2632304c58b0ada121c0ac45cd9036279a2a1c3af069e1efa29ed2172736511c00e810b06f214fc07087fa80a70efc02944cb8c1a1c4a07dc2cf01f60142093c12715e91016265940113c50e1e1ee838686731d5c002cf93034206a400240fb821e23b407d4127a4e214c458c40fb81f6106c093810f01f614fc20282410672106c29e89988a7f042c1e5818105860fac50f8bb48a7b49c44c5440581f6106c07d83f1021e049c08580e1028e15d415e8999080a2d3a07dc10f024e)) (q (ReplayFast.packedGroup 6 0x1964c588d7137d018604c8b6b002a00747ba8047824e26f494d88bc803b005404c858900ae007436f805d11d60af4030810d032a459c28c838d288e011c78e93ec80c302642c4805d0d6600545b5806500c20f5c04a406181322dac00a806080cb0af40d8864b027a2a3202ec0152052019402e409584e22e7c50e82b101f5019613b809480bb02642c483cd07fa03a4814801516d6038c4ea401d8132005428f805d00ca07040a081cf003a03a40e8401d803a3eba0e8c1d1069e150c2b8882283a3270c29989be839f073c41c8f87173e2bcc2998af4838304348b3801da88e00720a0c09900ba00545b581278362275200ecfaf02f200740aa40658132162402b805d11d600545b5814100c20af40e083d700ca02040f1865103a20a54093829283a31f2c25785c10b6e185c139406580ae05fc0be80fd07ae147c0f181550ca201920e0c09916d6005402e80570b1223ac0a08061036327244f68999069e0f44365406193aa07440304141832a459c0ee838d288e3c740d84061973e26f202ec099002a2dac2c48057079a04c481483fd01d20704030805d013e0f5407181e30ca20a5414e814083c709c438241c181320704098409f813200545b5809e83a3212c41d81cfa92621e20e0c06d02f905062a180fb938612ec5e340e3939212ec2b889ec813f275404ac9bd012a25e200ac0990b120dcc07193dd0b4e156c00a810d01f640a48b3851502fe511c91440158132038c9ee855d06e6162402b809f1eea530c63182bd039e44540bf817d002a1f548e093d3096904f65568b130c722292071c05701320704071916706e604340bc812901f6162481488eb07d60af447786512215038e04c83730b12015c28f8181013e3dd4a61813d057a073c394911502fe05f40a0801520724d6c05180e2839f0dcc5b581d104de08ec1c892d2827b026404f94c31eea07041b98589000e136409e855d039e02b480c915521ce078c13bc3d7289e09c6425885310761cdc5cb8ffb12fd078e15e898d12f2196448c409f838202641b98b6b0b12015c04f81e30c9623ac35982bd04de537488a8bdf04e207544b893c312f909be1b983eb03a20a4414b8fed1fd64ba435786e9067e05e40be81090111078e04f81c101320dcc02b83eb079a087c09881e3028253940be86b10eee017414e829b0ca21c04425885310761cdc45e83af26cd027e04c837300ae0fac5b585890a3e09bc47582771f5e042407e87fb057a288404f41e58d7e1a5a04fc3eb013e0a4414b862f03c909de04c805706e609bc1f58b6b0a3e511c86882bd143509c615e8979114a2632137c1310eba1eec05580190ff5038e2cd87db01c61a443f784f68477530c059808901fa05fa0e8c3eb03c6458c964413da986001c3fd855b01fa04f20e0c099038216241b98b6b0d660af44ea8999055626120e0c37300ae147c098875d0f7602ac00c94e50ff64c3a04cc0051372015c04c83e716f607441bd81c119c908c631d878c83a3015c3da809883830a7400283c713d6260c4cb81b7076e1a7c2bd8b970c7625ac41f884107121e743c782e9270208fa04cc1c1014e00144e383d1069e0b041dd8057046a27942c78099027227cc1f78f75132e0abc31d8b8304622f1c39c86990f6e27ac10c8f930f420434a77831f0a32145c06281d1086a13bc0d7829a846b00141e880570afe18e463c935110720a741578f931f0e1e844cb8b9f043e27cc1f78139045b53bca3e831e8383029c0e0800506e6015c7ba8997045a1a6434f89eb021a2fc428c882913ba10d42ad84ef14ba1c840d78910845b00141ea8b8306b6260a0e0c0a7000a279463c83d5108a1cdc7fd8982814f00144e94099800a24544e34057814e015c9de899b00ae4ef405381c1078e4ebc1f2809900ae07047eb829d078e4ebc1f292d501422dec5b593bd014e2bc457184e309d204e4a77876b0ec62bbc8058f75100a2a920e0c1c100ae4ef405389af076a033c483898900ae4ef40538f7529d226ca0e0c05716d6029c9de89ba813308d44d64057800a26a402b8099192600144e3927113e5045e94d86f881330014053805702f6147c4e989c7027202644cb82a1000a265c15c863b242e07b43258e2e8133001409c83cb1eea27940ca89eb09d21daa02bc0a7013205ec02b891e8133029c0bd83cb02162d945da8699013200144e989f313d60ed408b40998796042c1b982c324160604728939b242e02620bdc0051371049e1c68cba821f2e5c4f540ff800a0f4c1dd89e5138e0aa42bf8694814f03fc05383f10776043c5b59029053e0f541fc87b71f26199c27181a0821f00144d480ff014e043c81483f105720a7c0868faf01420eec5b5812681f7043407d8fae824f0f546eb83f90f6e1ee4333823b133103ee1b980fa821f0014154902922ce265c05082a30c7609ba07fc10f01fe26ac3df89a481ff049c08780a7077605ec4f680ff1eea0ca44c9417b972e20e47c380a707aa0fc40bd829f178e4e8c151899882f72e5c41f879d10723e1c34f858907aa0eec1e681310f760ff400b801901d20b9c299817b03820d343fd88d283830aa45e3417b856a277a093c005021e27ac4d48b5913e5043e00280a716d627ac4d4800516d62e5c4228737054a260a07dc2c9070605e2053c127014e267c1e38b7b275226944d58b970e3e) (q (ReplayFast.packedGroup 6 0xf9c14e82d903c618ec1df8c0f05c607645c481e90af61bec420878f047e08f4050821905fe2a1a171c2b303c60b645bb8027036a0a7431d8c0f077e509441c88411f0e1e3c11f823d29d6028410c823b067a12c44088267098a3f84328937b039e1c6c9df42d9856617bc31a93732732003c01381d301ae53741f387dd056a23d414d833d0f950b260558865168d0b1e9778240857f36340b48da2856b16dca1d423182f60d7c0e941fd83fa05ac0b48d0483fb34540b38dce832b41445a68b3903fa2cf207ac7330e2d02a6133817b078e02a40e8805d032a078c0f4869f01ea18ec3a740f5907e1e7417281d28153099c0bd80f503d216341ed80a9039e4ccc425900b1076524c803823b014202dc0f181d30c760c6a054c71b02f60fa413380f503d216341a983bb05821e6412080a90f3620e4a4981d30476474407482e3036e3dd40f140a981ea07a42c6835302560eec16083db1f261eb44d3821904be02a497b900723a20a740f181d3014203a4118416582ca102473741659cfa34bc0b28de0855718e411d40f1858203c4a4b42a58ce61ad433c86811eb10a8e75b81fb1a790a861da9350852711f426f428b82d209c20dfc501037e411411a4279862a1a2441386b9000220c43c0831284ef117480087c084e704b43a44005800a2072138c005179d09be002888284cf00144e3425f800a26a211dc00513c908d60028544845b00142a441ed800a152a0f4c00513d5078e002899683b300144b641d3800a260a0e8c00512a9073e00289f283830f8c1c9884b0ec63f740cf86b1118d06c62c892f083230f041dd895e82b31d1469a414187ae17da09ec591000d04c637886f301f1049e38c8add14ca187c31080f703d2124c07b8a65024e04f43468130827b03dc5328973134625744ce857f078218e41ed813d0f06267a09ec0f7134618e4532899d082a2cfc3cc83e9078a462436d8241275e04e44a2830d06b238d2098c0d312fa27040e982a70cba033c6df827905761e5c3cc876929de0902093c64b056e2f7c093813112fa04f44e04131826204f42638970827b074c1538ee88263131c4c54127817e0adc4b989a3130e20bc1568da081ef1c6407b811787de4ada07bc655278103b600289d3138e0d3c4dc40cb8b122f72054c1391f261e8411640938b060ed4a02953b0ae6204c3db87b90d361a7431b86390f2206a43ab92bb01da03dc16c87ad012602a43a187230e4a1d6c06582a90cae0762087c7b70f723e4c49d410d9272067a084c3d70b0605247c98f87287e50d47ee939f0a460dd207fd44f2652518a07dc3d50b060ecca0280eb06721eda023c0150482014c2c88589220e13145b5805d008e03fc0568007097203ea07fc0530b1200541209107098a2dac02e80470b22137c07f80d501f74f1c0d840d588e624a2029c005002a090402989e5015a27ac2bd94c300ba265c4dc82af0c7652f441c88451f0e1cdca2784a113e6271c1b98267132a12e444687fb01aa508c17b4053800a01744cb8015048200142bf82af278612dc264805313e611ec4d440ad821a13b40ca9167282e03f41c780ad01f605c49db806302b103fe02e801504820604190819522ce2f04219839509361cf207ed4c302ee472c056886481f7163408684ed22ce219c45a885f02f2050c0594099894a4a5204ac00513b9019600289d3132e0a844d4405d802a090402f842500be1ed400a82410f323dd4069805c80bf00541208f750f76025400a8241079a065402f86b10d8200144dc89f313d61ecc7ee405f802a090402f8065079a065404c809f8f760f341fe8191110e22da04cc0e9000a26e44e989c7069e0262032c7bb079a1b240a28631116e02ac0cb405f802a090402f86c90f763dd403280958b12441c0988017003221ac26f405f81a6005412087bb079a097c4328243116e0ff402f84450129026600289b9138e15c44f54095802a090425c8f7509be441c032c005137226a407f89d280c3001408789b880bb19ac270805c80bf042407e828a80bb00144d4887f13c9015e42c897a802b015c00a805d0f52247c28f81ed0edd0176002805d002a015c29f93bd132e271c02f89f3120a485c4f2405f802a015c29e805d800a00540858ce300ae0de429f93bd13a627944e383b50afe04e402e89f3022e1a645df8983057e0d5486e405d800a00549de805713a614fc4e3810b19c627941da83cb0302140c15f898306aa08d200ecc7d0ec5005602b80992762005404c801d1eea2a7c5b589af13762624023863b099a4d8432c89b11096378c41d857b215226d434c8c70803b017400a801d01322dac4dd89b32786262200ec099002a1d7405089b30c72007202ec015135d011e4dd93c7131100764d9890918f1005604c8057276202645b58015003a4f742d3855b00ba3dd402f8047012a049a02fc589021a1cac8b3405d8132162400a805700ba23ac02f8099002a017404f8b6b04ee049a02fc19522ce0e34a2382bd299d007600a809916d6162400e8f7500c204340ca9167075a03ec36f817902fe04a402f80b309e204f40a0855900c9050604c8b6b002a00740308195075a459c2c4810d01f604f436889bd0d6e00a209ec9d50cc2272207dc8290a32156c25285a080c3026400e8f75002a2dac093809500c1038e2bd954c812b02641eb8b6b0129) (ReplayFast.packedGroup 6 0x277c4df82410d6e00a436783c725ea21c439883e708224de40c78bcd06ee1a4c9ee810f002a02341e381810abe40ec5398a8f0a6a28120c5c10f2752077c0a0858f0e3e4bbc4ef89bf04821adc01486cf002a053c96a92f10ab6169c25391b11b76103435186d30daa20049bc83e70e62398c7508e7f1d36094470b4141812a4c7438f810f80ce272a086c3d505a6043a033c2c913be019c0c5809480cf26840868095058e019c62c88cf02810b1e4b283d505a6019a086c2c913bd019e16489df012a043437783f107aa263c02f894d076a0b1ca018fef07f247c41a689b1053a019c4df42c7812a0fc402f894d07aa1edc7c98b2711a9043608687b9058d04364b2886f021a3e4c3db82c7909225ea086c3d5021a3182075c3d71fde1edc7c3835d114e3f7416380ea85930b244bd82b10a1a263c7ba91e112c90b264bd82cd13ad0a6637382990dd50b1e09486b1086e0902140c877137e053ca1441d98aa610820e2c591116106be6a885211a2506b61ac8ade835315742d1418b9eae099434682d88283090400a8241028204e44df410f87aa043a05ec3d5076a3e5c1fc87b70f723e4c0d48757033e298c09b80bc80bf4ef402f4141848225341ea80a3076a54dc66788a71f260d343db83f9053a3edc7fb80671361042621e8aaf087503d636f8645058d03b64de89cf12c622844d740c787de4dba054c48126b22e32022c0a900110076004876d00ba0054085939b05920902004c0c7003a0764022871b014e0c9432783d504be00240bd81af012500261f7864f03c60f541e086ef214a002413381d305620d54527847701d50116063801d03b203d4053864f03c60c9460e825f043e03b41bc804503163a0a076c0a707aa05ec049949101da06b40f440f5818e00740ec837b07d24c8420793a5053a00b41e2817b07be033c0f185830f25031e00e81d9039e160c063825f01ea029c0a0828103c604240e282410762099a140c379014e48843908c1d02de062e133835503a5050605383c10b0605eca4882810282501459d87b7005e062a140c17b014e06be1ad81d281eb097c1bd802d07ce3f6c864840b03c60e44a5d8280818f031c0e7401d83b2074407a801d04760f040d781cf068a029c58788c502f6099c0b2836b0ef10d161a2817b06ee031c137c25f005a4322063c26f0b061f2406343458b06022c39d9551025204ac3aa824104ce3e1c1f283710d920d141c79315261200b20d7c58301ea07440d787990e2a0904aa8817a835f03d40e880a70782160caa68b0903c605ec1e4835f04be0dd40f481af04822c9c46187630e26099a0d7d2b119fe13b435681ae86eb135c1b5c36103a50d7e1378198803b076400e835f014e0b340e9435f8f3208140e7401d803a03d61ef83db07aa0f8c12f8267014e073c38d86c2803b07441208581164e55443b1817b0eae03d45b3825f03c618a400e80a681eb07441208b2701ea1d9a0e1c75903850a361e5818105860fb472886cd111a46bc1a28613051a410219fc10b028a2d1a19ec8c90ea50ce62c291f925d5089e0988226866b2cac48e81fb126d0ca678f86711e410c9e31d93f6851b0a348d743218b5255740259552863f360c3378d84858f0b1c38386710cea3d7213cc60504f109de27f8276818f196c9d1910b1f1e031c425431b9c6605846ae430d861a19aa189ce4b2a5653246a540f381e62482166c3b505990c3674982ff824e460217bcd3102c2385a162ce1702c639fa06eca2b01ba0b1495e42e98aa648da173c34921fa288a172c38d22f50b8e497816702ba343a16fc3bb1bc50b661928ad4859b32b442442c79eca3d7c33d8f54856b160c6f1428f8dbe4baa144c555238d0a1e45b9106847b1aac144423188964c3c308828e8433162400a82c683bf0f1c30141c78d56554a0dbc71f10ed05d61ae85b282cb0db416187b709961ee2078d22700d61f2a016c25f005a05940ba82b303c60efc0e3821903a6035c078829d03be1c6c0bd8231039e06dc0e88281107221047c3878f26ee08f2140c0611f7e2dec0ec421983a6099c1a8835902f6074438a9185039e07a41ee935e838f074c0b282b301e200b41f381c72726073c0f1817b036e3b6c32c82b520663b720efc3e707860b0c50f8304838f05d40e9816501e200b41f382b303c6071c0ef939302f5077e0db835f06a2074413381ad20ce07a4143869f1262077c2f28ed8838f1c0c0bd82b306a2099c10c906682eb0acc0f181d301e200b40e3817b036e05d42038eca84331f740d78ceb240d05d60b280f1005a0acc0f181d3038e05ec0db8ec7056a05d438d81cf2066196476441c7856600b407881650786071c1d186f31932505418241c78786074c0b280d701e200b40e3871b039e086413382c3067a0c14368947484330acc0f1821926fe076210cc2b303c60efc5c481c9927a07a20e3c3c302eb03c48f7416585660592078c2b303c6074c1bb817b06e20dec13380a903a20edc0db81d901e21e7441f8fbe805b0acc14e802d080605941f3837703c60efc0e980d7004e06d40e381c929c605ec00985bb03b20dc41bd82cd04ce07441d5879f01e100b6159802d02cb18ec0f1402d843205ec0e982b325c6488c96e92d72716009c0ff9543050200b47988e0905be3d9a016cc0f053a101c0b2802d02ea074210cc1b50566))))) (q (q (q (ReplayFast.packedGroup 6 0xb6600481731f5e00ec02f8015288e0904044847300f50a9e4bc82a7133d08b622a822c85af115421342d588aa108a0f6c45503d9015e22f805685a3117402b407380e6015a165c4cd00ad0b262328056858f14ec02b42ab8a66015a152c46900ad0a662318056805b409c01640dd81b60372146c3d5227d0a062bf8a28846300c4118427f8c16116213ccacb07b109be2c188f084cf04c465b425f86c20d741ab8a7a84a30d241738a02847b16247d7803d103108ee58d90f88063002446788cd0e3200c4360938325de3f0445b806d207e09fc372421b88ae015a109cf75000900c6018800883fb1aa42e7406580ca0c6a0ecd26f2249071e7278e6104f23a8a093ce7905a239f2018c5950d821c6453280311152049c0e3859f03b20e2c1fd41c78d821c6401888a9024e403426f40318e32403436087990e32233c4738397071a0aec1cc88cd0062071c37286eb0d5207f48c48f7f053d071e09386070c461aa445d4031838e239c1cc838d072e233c4668a650e321654360821306160c0c35486e1231200c47bf821b088208ec8538326847737dc7528ee91e3e3b0478b86050c4d086e69c83271cdd084e473838d072e233438c86c103fa4f8c17f86ea83fb1c6417d86e5024e4aca0c2c54100ad04fe27687f1224a04fc0c241e98d7a22620f1c21f078a0f9c1d541d392fa26144b893c312f1052e06d814b0d9243a20e8c57b0dea14120e7c1cf0e3e036c83b806d0dd60dec1094151824205442c28926839f1c7c23885a68393196454b41b58cb226120d1c65913d9063e38f8157061e1d1a0bdc18f0cb2001487084c502f60f747ba83c712860efc31d81a31fe6251414e83e72619063e9d4895682f70f1c38f9311129105d615286b506521ad433a867b1e4505be30c806f0b22114a0aec6590cba26aa0a3c44d25a205f452440e182fe054c0024095962e058c0fe407780ee038404a406582d6019208fc11f02ba059c68c4141825a209208fcdd102c23422083c10708fe015a085c4d300ad0386340887c814f19ec33e8e6a80ef39b44708e9080cb058c68c4061804e41249428499209d014e0868848808b3a0c0b4816b1bce2e3c69a402da32a462c148401d80da47b2004c02d001200745b281e900a607441b68045051a027a022c1cf005a002400e8b6503d2011405382c3079606042bd80610d3246d441c8f872746097c1f58a1e80c3073c022806103c6014c016801d06da0b0c00483cb060a06d4070825f00ca086c085807701420e1411d410b808a029c20281e281c300b400e8009079607445b281e9028e027e29a824080c300b4004801d1eea08ec0c0816f04be011418c80a680a700740168009067e0502022c02d008a1c540e74045805a00741b48f8900a5007600e804504810076016801d00121e6436080a700c2074408580e104be047c11d82ab18f221043c7809f27363fe40f1411f805a01840e8921700110186133801d0f3220540534045801200540e880450a6a07a2022c009171200b200ec1cf04ce00b4004804506ee2e240f4857b00a61f249d181e3109a00747ba87a303a208ec09594e9070219240e9405384de00b2022c1cf014e53040538267008a014c5c281d080a70ed413383dd005a00240858ce3047630c44228737023e074a022c0a704ce078c02281d1001200b40a081e30c760ed49d081c8808b029c1ab83dd0b6500b6022802d014e05ec004805303a20d741d78f752806320411d404583c600b40538045039e0f5c0bd800900a605d40e8404583c600b4053817b0012014c0e8835d075e229ca0182410f7220ec03085d918b100b60048045078e05ec98a9311005a1c6c0e783bb031e4e8ca7489fd109608ec050900b1eea078c31d9374831f002402283c7262a00b416a806082830024087c0150481025673586751ce1015e0878057012a26c202bc29900ae050439d8964812b025402b814112ca0a645ad89d8812b05044b280571016025438f823c80af0a6404a87551f26094402b41438d920b0c3758bb32a1246ea02bc18f0eaa3e4c02b8143211a26fa0a1c0950e3e0dc436486eb0dce17940a191bb1765050e3648799012a1c7c0c787551f262baca1f8129086e050a02bc0950e3e015c57483c306ee4c4454891d70501063e3aa8f93012a063c14c824104a3310475a82508533015c4a64251937e29944ef418f812a1c7c0c789bf00ae094400295010ea909468068094831f025416783710d921bac37385e527061a2a0c5c3710d920b2c37541438b220dc4364852f048622dc2b3829880cf40d4a52405783160dec02b87cd0dcd015e02b85e524ad015e033818b06f605040a18bbb25c6015ca1780bf0c9636546c98d971b2208341934057812a050c033837b03162eec971906d0dd61a642c38f5725de015c187814112ca3a0c8378e9f06fe395202bc80100ad050e04a818b02863d5c398919a82874c7c04a4067812a43840c5837b03ae062c43b89bf274a0f9c04a93bb0d4a019c4ef82410d6e00a48c182d680cf0f0c0c593a5072e23dc43b83e7012a43841bd851f0b224bbc2a9858723665434033852f0dd6050c81f4067859e055c369818f00ce39ec73b8e59045a174c3f392ae80cf019c1b387ab0fce08b20c7c85924d60c0401f90c283171c7c04a4141812a062c08793a903be05042c7871f25de) (ReplayFast.packedGroup 6 0x18e49a5869912ea145c06b800b01ca078c0d840a98e2a061c04583e90012164c035837b275e4bc41e289b513262f7c32580bf014a368c1a8897e811700c412083db0e2a00241f4830f00d613a41398005275e0f145ef864b07d200249d783c506f63f5c20a8b3f0c1e1c7c2c0880301e20adc07b84290dda085c34c80a912e101ae03589b301162734067871513cd033e03589b30116273404f8967078600241bb871f25f6103c14e83e721c2268c26293a30cb6212c343883b0c364f82045c08b12ce21cc067810d23b9033e06789c106aa25f2067c0cf0116259c1d983d500d626cc1b6816507f20a740a48223023a09b44d141498116259c1d983d5019e01ac4d9816507f20a741b6899129ee51c40a440cf8012279c53289e71382022c4b3806b136621cc00480310482193c09c89910332171c14689a3069a03a487780f68117022c13389e6811701ac4d983b500124ef400288c513820b0c1b6808b1f2645dca1a83eb019d022e03589b300124ef400287b723ba0d844be406b811600140e089e700d6273400481df132206dc327896683bf27341f180090456017c4b3809306b625f2035c1c113ce002438f837b03be4bdc18189a312fa01ac43a89c083bf002410c83e3059e264405f8bdf0c9636ac798822f10063b6a0e0c3bb0012164c532803116d6270412089670272160c47489cd07d22cfc9d792f10d620f144f08bdf0d3e13a437e88390fbe1492045c0090116279c53289c110c20b12045c3bb0012022c4e6888f01d62782045c009011609042128967038252444f0408b87c600240968bc9011627040ef8966858b259c133cb6b001106de9de804681f703ec0db89bb06b626120dbc3b307e2193c4cc83c90e2626143dc8be7053a04741d840fb876a0fdc2b980fb0f721a7c4dd87130792193c4cc40fb801227b41da83f70f6e1ee47c98393048206dc1159537012603ea0dbc8d1133106c64ae88611335033e06789a2831f4ef402e40e1a28a099a06ec18f013e0f0c0d880e11456548c06e90c10fc20022070c309088203820d8c18f001206c4515871f2ac506c60c786ab0611063e004907d2092063c17782f101c223e423c82e8831f41f400481b116ee3f6c004907d0b0a4e9c08c866b02ba063c1f0814e831f0b147ce8004823306dc004409f80124ef4002818f03be002497a81191386109404f418f80124ef40028425031d0ede0af834a84bf170422541ad84be06b20eac64b17be07540e943b187fe2752153c2b1054d0e966c781631b450e8679280571ac10e7e18a8028847f181411f43998a4e4c3a1cbc59d08010da63c2850f002f16dc1b48017089d0e361d789b6871701b487481528713292403682e286d754dc1da836a870b0b2c9a64383a61e46dc9688fd88703387c68d81f51c510dd6371810686df0dbc6b482d11af10dbe02b82a51e790dae7c987b717cd0da62dc843509110d661ac8f3b059235b21acc21b00ae35da19ec33d1a590d4e36488b6856b0db435594ae82f70d4c004817b06be18ec115890d0cb20ad449f43538012250c38f80d2866b0cd456b8a768247087c1f58fbd0245034e1ac895706a64bdc33592a901a619646e54353800a3dd44ab894b0cb20ed44ab83d70e0a212c42987372a363f3c14e8353128e0d34111893e86cf1264287435f92ae0d660048f5700090d4e002895707ae513ca468f75127d0d26471894a835b09440d68a8506a629f20d6d0fd03590d1667c82a51b490cfe6bf82d11ad90cf61688d2886531e043f443258e1223ea16ac1ed1ffe0b5218dd45722c10c662c8904e85b713f45ca8fff03d908fe02d831d229906361db8da1047e36ac0c6840905b6368a185cd2702c2383a137d1f7020d07be5bb91e30a8e404a035cc9100d607ba101c2031a1d005618589af0776002400a89cf0632164c4ea85510ab619649b0884b109e20ec399826f12c63dd44c6863b0df61bdc2a686990a2610ac16584be84df00242c989d526c2212c00a89cf0aa2156c137430b802a273c2ad8b410616258a18cc9cd001212042c989d50cb213243eb93608617002400a89cf0b2627541f18591048215442ad8b07166a252c074812d227d0056004859313aa19642c8824109f20c2c4a5801512c615f42748869063220ec3c384831f22442c7df8788863300242c983a113a90c2e0048591048214d44e74303878a0dba160c2c112550b9e239828685b30dec03c426b916e4bba0b8c6d90b4502f61e48be480f302f403c91be817b0dcc0b8800922da018c01881730cfe0de42c8807905b20d3417392e5234a1d4c90d84c528620e942db90b309be45947e592ab0c6a02f419e829d01da4d3436240bd857609ac853897280f30c0c16c807901790b4e2908e14817b09041a680bd05a627541b98379137a23744d742d3869a0ecc1698985036a3f3a169c3b307aa0d3415883f30f6e3e4c620837307663dec4e440bd869a25644b1896f0562245c1b9896080f30c0c12082d9001205cc2c9800700f2259c4ac82cd12c501e6003830b07aa01e44be82b105a602f203cc3d5069a01e2185c007139a116c41c86390b0212042648495083a1ec49e684e723d2273a181c00902e20bfe17f8591017611cc17442ff88e6169a17dc5850d4d0b9e9728286835315540d442d9801205cc7d7803b002a0b64120813d1059)) (q (ReplayFast.packedGroup 6 0x155c2d186df05b2055c004855f0aae168c1d485690aca0e5c2358b33180a0b6c60b406f8012019c2af83a90ad215942ab85a3072e01bc23980090de6157c2ab85a3073a0e8c0be817f0202036c36881b3013a01b405f40db82fa1bc437988a3004e4614374902f1d8a0d8c4ba409d8c3206ca037c00900ce157c1d485690aca155c2d183970fb61bcc378839d07461c7c451806f02fa05fc06d806d20ee1ba404e81fd02622e4405fc4430686055204ec6f1004e0e9c377812529aa010c13082bd03a9019e004855f075215a42b285570b460e5c239800900ce15a41d485650abe155c2d187db000a00ae00480bf175a0b3c2af83a90ad215942ab85a3072e2ccc56c809d02c20bf45eb8c170056083c0fa8c0d226e2fe2015cad90bbe00ac0de8775208e2e542358c04817f059c5994067801215a41d485650abe155c2d187db000a01bc03381530dbe2eb428b821c80cf009c1d383a90abe155c2b28067024218ac1308bdf182101be004855f0aae168c2b483a90aca11cc1cb400d80de4654006406f80120f342c483fd001a01bc00488cb001a006427a80db0c321f2c36480090b2214ba006c009079a16241fe8009001a063c98b80be820b227c0b581631a3d02fe00481050216046c006810d031e02fc1854123a676002208ec12d0481046608c92a71a3d04660b381611ba5042e004818f021a00341be41058012063c10940bf835a094205bc06323d902c62908e26801b00241e68589001a0ff204dc979114e25d2034c10b00d5003600480b100120fac0c783cd030201a408c80090eba00240068069013604140c7858925d64e0c2d3855b24f6144c369814d068d003600480690136060410f83eb079a00340c786eb0dda1b1c6108511044e09bc19d811d016e001443d8070813700240c780bf21ca01a404d941d00121b7406d818f2aba053204dc00907d6063c1e6821f0b12060409183430dd20e8c288850b04de166c7ba819708ce15b404d829a824701b40a540bf801201a40c78f75000a046c038c071017d04763ae8008823700240c783cd00c64a82034c00914ca0fac187818f079a087c2c4818104ca3dd4002811b023a048c1d58643065a13e419584370482052437186df032e0bac027815100d24b3c16380290256148447d86251c1638440d280390bc20b5c3e18fa50eb607843448e2a82a3087c12687ed039905260048181031e0f3408e8123043e0cb41f583ab065610dc12080290a42386a095c5fd05a50476004811b07d6063c2c485650abe04741478512823b1bcc1d1882b21ca0edc1a585b72295046e00483eb031e0f342c481810236048c87283a30abe05c41a5411ba8b63dd41f5821f023600240c083cd001a1bcc2af85090b12028c315843104c203e422387ae823700247ba811b0bda4624a4f82550eb9046e004821f079a060419683eb07560cac21b85ab001210c4a2d83cd043e098412d810d031e162493f8009053a10dc12080050b420dac00a40b181621d7208cc12321ca0e8c1a0410d8bf60022060c0c11c8a043445540c1840e0844060410d83e6082c6a340f3801e474a078d16d14e503766638240817f343c0b1830a813b05ac600407180e205ac1854097813a025c80c40a9854a0a646ab40a59ab20b2478c4093854a015c79f408b87aa2564049897480a3014465e82a51691014616482991699002e03585810012002c0288b43011627241e0891a81170024028871f0b4e13149c182411686061c035837125b64c4414e83ad078a2f7c19889990b9a022c240800527b21a64054408f93b60dc41f2871f07861aac1618bd50b960ad408d87110dda0c143638c21286e48e4070815f177615ac1868632811702fc32585cd057e0e940e782c680a3002c028808b135a270c0d5806a81170144004871f011602a418193d317be3a9a045c051030e048410e80090e3e4c441e28bdf0c963822028c1190012002c38f806b13860f0431c805101e60012028c00927764e944e483e729d22672005c00b00d60144052808b000a0dec028806b0016002438f80a501160014054931d0b4e023c515847902fd023e004871f00a2161498e92f100d6002c9c18241014a022c002808f030e043415b81dd0ab6225c3258bdf017e06a42d3830f0672555c07481cf0d321a8c0be8101052608a408e86eb05e620040628217036a4e42045c1570115029600492f10ab616141bb80dd23f9022e0048585061e16040c383db025608144dd955103860c8c12086990d623e640a8843680a3022c00589ed00121c7c03580a507860ddc20783e707820142052c08b136a0ee400589ed00121c7c0358581030e53a431c8861134a30c400292f71082210c7eb80a9132602fc9e9878f0e6a0a74052818c8117002438f808b07860ddc20783e725f60a74005806b0b4e1314078411d97962662078c15d04b1022e045837b0012438427c800b061e1c7c0c3806b019e04345ef864b100603c44b892ed12e903c608e82930c3e03c40f5411d8b62085c46f85b7244d04360048fd7053a4384262871f25ee05740c89080819f4c7c00440a986f60024870871f0dda1b9c141817f02fa073c0eb408b8e960012005c08b0062090409c83db0e2a002459f86b10dde0c3c0358581030e064405480052aa22c9c89f89b50ec61d9407485850eae20ec3d18b671312) (ReplayFast.packedGroup 6 0x3d341528d7483f30a641648d7c8373160c1e0910b273e056c0dc40f38d1208fa049c093067d014619e82a500ae3a1a00bc01701e640f200bc51b0b56028c2768149028201442b68017087a1e1400781f884e7010416c90c32382075a044c089021507460e8823484b3029c0a48257808604020e8c1b7139e1a7c31d81d084a3063c0db834f131508d60d5818f131206dc4d7422d9dfa372413a8f58824f398472f866f1cc502260c68069814e137a033c063011201a411a82d10c36012416c812708860524070851f02ae019c13b8ddd02da384c1288e5d06a6489a033c0490a3e055c30d822d0fce20345d786750d0219ec033865f1cc108d60348063011201241198e850cf63a22034c063011208cc034847504160124114806b09923a42034c0630112082c11980490452486c0348e90811308cc16c81570112020c01e823504ae37e490d82d11bf5095e28f825704ee39da12bd21b1cf508d616c8089007a05e404184b9007e08cc28f815722da14b490d825704b208d4139427980861baa11ac859126a1dcc3f284ff046909ce12c8e8706fe0e7c72d42599bbe0b446ed425784ae37a41688dea84af392413b8e4c811311cc0444251a2be0ca4116422384d6495a0f0c7270ef60782110c1490aaa090c317832501b507f64c2850d12e107e60a0825900a200444484173865e31644ea4145899201aa076c3b317cd031601882b11f0e4d844c2409789da0942045c06b0d8a03b41eb808b05620c42024c19902ce025c1398049020e05cc0b68353018a05148b68858828b01ec0cc80a703fa03be0358985040a2562062c199012e059c1398049020e029c2f7828680930664053810b0c9607f404b820b0dc61b5c111816d028a09e4127804904ae03bc432806b044203140fc8977070e26120fcc4c903f109e608586d70446051404b816d0332029c371861b02aa18d403581fd22da104c4bc82851309025e08582790dba0a3404b82d903fa05e4094940b22da21641978984851b09e42f580970332029c143d441231201da13cc09705b205e490d852d0dd1025e0bb817f028a403c143837902ce066425480a729ba17b41a6856f0c6a01ec0aa81fd0c8a46243168097053a0aec14d83cf054203b204bc29501da09e404b82a085131b8c085428782fe0dd40854273809612a2136c14920c909ae2f284290dcd025e15882a914f229d41028a428013025c004408f811e00220dbc1b70011063e0c7800884cb0e5c004426385fe002210cc21900110986173800884b709ac00441ef83de002212cc2fb001109468f48008848f0c64004423da74e00220b7c16f0011073e0e78008827b04f40044231847a0022075c0eb001108be80980088453478c00441a98352002209dc13b0011017e02f800882130424004407b80f60022113c321001107160e2800884470a1c004421390420022108c2310011083e5a18008841b0ba4004420b85120022065c0cb001103de07b8008822f045c0044207a7ba00220fecfc1001107ce1c9800883cf10dc0044007800e002200fc01f0011078e5be800883bf169400441dd94ca00220eacb3f0011070e56e80088383318c00441bbaaba00220d9d553001106c655a8008835b555c00441aba77a00220d2d3af001106668838008832f4b4c0044191a5aa00220c6d2ef0011061e975800882e33f5c004416b9f5e00220b3d1090011059687a800882bf43dc0044155a1c200220a8c4150011052e80c80088293164400441418b0a0022095c5930011046e26c8008821b1c64004410b8b4e0022080c5a3001103862d0800881b7167c00440c78b3a002205fc59b001102ae2c48008814f161c004409f87663f3a04ec0c7001101be03786790d020b246bd406f868a01bc77c8f49144e35ba037c677054a35ca033ce6f014e39b2027c0090b22169436b81d880871c7c004402ba6e2002200dc0090abe155c2d18569075215943ed801b00ce013c65d802b0e3e0ae414f8bfc805700241ce855f0aae168c37983a70de21bbc941829117ea0a5a00dc0090aae019c2af83a90ad215942d187db031e001400d800d0012157c2ab85a3075215a42b2839708e600aa00dc0090aae019c1fe8197008615a41d485650abe168c3ed818f000a013c01383a700361b7c36c82bb04b618ac655806f059e2b6460b802904c6136c602406f902e4394004855f0aae168c377866b0aca02ec17b814117ad006e00d8008809f00242af85570b461c7c004804f00ce157c1d485690aca155c2d18397013e063c03783fd0fb6009c37983a70de20aec451809d04b631bc3158816809f002404f80670abe0ea42b485650aae168c1cb87db0de61bc40068fdb013a228c027409f801201bc2ab855f075215a42b285a3072e1f6c3258bdf14ce3264106820b19a211f45a8406f80121bbc1ce86f10de6157c2ab85a30ad20ea42b287db072e019c45183fd032e010c01383a700de013c04e809f031e096c002862b21ca205c038409f8c960c9c608409d8012157c2ab85a3075215a42b28067032e1f6c01386f307464ef418286a9000a19140158ba92201013e004855f0aae168c1fe8197004e1bc41d4839d07460af415d80ab001a06ec18280e1009e079c51586d1180a30040148bf9181a0c54480406f99ca0a7404f806b12ea06d41dd824680cf019c03780090abe))) (q (q (ReplayFast.packedGroup 6 0x8cc0704011803200440ba4023a61e4b4406c82408023008c11990311abe49fc00881b1009a4a1c1b29053036627fc968824111fe0b1c0bb92a88023008c93f8499046610740089031066a511469c825d09ca08dc08888d9052a049e0a4904f29ba10fa088cbe9130d008e8188233066a16dc2fa85f1221e511469c829502ea0a1c15380430dc9006600c85b9236e18440188664803346940078019236e05248188233066a10fc0118195209d03c62f6820881df3be40fd84608153029414c821508c1029605480a481c30c4c69c8d4d0d020a8a05ec3c306ee050a05dc35d0719022e08d810680f3148407940378016041c03c80bb00ce00dc6f88df5040246546f640378016041c03c80bb02ae022c005810700f202ec05e815701c23c5401b84ff05aa07b4246848f0fc63c7c6cf90110a8e0b5c2f08e4481c3019c1458201232a3b8a05ecf131e323c2c1458df2817705b403b408b9e123c341388df0810702f415e407f870214846be8eff03ea3b52025c1391379008600d807702fa05dc025802106ca01fca0e883514e501fe03b817d06e6096c078404b809601fc03b817d06e603c43718471021501fe107807702ee04440be837306f249dc94b945b179a4cc40dd8feb0d9e4654120812700520b4c2908202809701dc0be837306f20d340bb800b009600c412d813d22da29cc96e822b031e022a025c07702fa0de40bb810f29e2114c8ca85b7179a01fa010c07702fa0de40bb80510dc61b8412d8833043206b4a78401b803601dc086820f0062099c0be81771c3609041bc852129e24084014401b8016020c120801b027a0384077401b810609040a48021010609040a884df00ee05dc074817d00360524005825b01760de402884e709ea13b420e85c9009604941e681d112e1054603b817d0292037e10680ba810701dc0be80818a3e0d341b98379022501de06f8083243a037c040807700ce4082070c18f03a501de06f826105b205e4374929700ee11cc8ca814501c2215c4bb80291c260c5c73c407788e601da070c2d9068d037e03391be80e7029c070400b82e205fc06f810f05b2010c0aa818302a2075411e8715041e471414180a70dda16c4039800b0b8a17cc10b89588307055402180df02e205fc08782d9030605741f382b3034a4e941c881a90382002c32c896e83070554021817102fe037c08782d903060f9c15981a5274a0e440d481b5038209b20dac18307ce06941c88043274a05c41598155098a037c14e817f021e0b640d481c100e60f8c7f941a98352137c13e827303ae3f2c05384b502021f74a6a85eb0ab6219c7fa91cf0535060e021817103060c0c15b418382fe010c06f8241021e086c00581c1237d044e1208977130a25d40da82c081bf0dec0218113030605fc06f411386f6044a0c1c18308e205520c1c60b02fe11443ca417f80ce0dec0bf404b814e012c04c8499032e060a0bfc25902fa05fc0aa81cf09bd006e2ab801b0331086e4b789610f8a4e42089c17f039e05f2020c04102820de45838c2d1f5611e40704041985a044c1bc804083ff383c290921b0c9a1d04014401b872a006a00bc017020d07e6163824083d7029c08041e98b82153c0f441db814e076c0c681e1838e1b8c818827f0825076e02881c780ce02320d3c20b045102c686580b082cf17744b141099b16513202cc05912ea2564a48897e81bf4c3c375406980d20a941c040d9859207e414c85211a3501060bf80412185024645680e0811301ec08740778102082c23a846f08a602dc0a582290b6e16fc323825500ed01ce31c806a80d3345c1688d1a8047121424380f90892008a02dc0430381015e15e82dd057501564a48957066e252a027c04b01be2064a904035806a004420e836e806b004401a821b00ae35c201ac0350dae3a94008841d0dc60e84aa386dd0a3e40c413f81eb038d00d604495468043042c03481008023004401a81db009e40c408481671dfa069c02a805b03f601cc05c81ff1e3e4a140108365125a06cc7028da708964b444ff91b7261e17e471f8dc9045a3a9418e80d90122078202dd0311dfa029c60782c91e8e12641438ea500b64b4412085211c7d016e3028c0f0a3e05242b685291c7e0c7402d877d0ea21fac8ac82691c0a47047ad41678212004401a81db181e551c81e800f162a091c24c8166821300d479e860b24de38e4aa3851f009e40c477a8011014e076c60781090a4e3a9431185e917323b3434481f5047d04260a481e9090a090c21480f8802300d40ed804f181e004426f82c91e7100462d5814904ee0424008800f089e18042db843920ca089a0edccd1195e179c0ed425b82fa1b6c371825a84db002c4b7404f806a35a46bc85e70c16013c39f843c809f179c5a88c0f2a8e40f4007843f048e12640274035981e186c1528d6916a20a646b880351b024704685826d014e126414390311d4a353c142851f029201842b680b90a52170c68e426d8be2174421e8011001e16ac300826c806b0a646b88b51181e00d4752828d8a560a1c30a930f04ee113c0078108850f029c24c8398806b0a646b88b510c36303c3448035014e12648188d4f050a147c0a480610ada02e429480f31a390a1612092d10a42347201acb510c36303c8248d3f0a3613e481880b9006a342c2d5814904ef0da483f427583f2) (ReplayFast.packedGroup 6 0x46fc90d864d08e6018c00887fd045d00fe0a4831a80670524459402782920112012c12b12ae252c00cc3b51ef60ac44a040178db200a42908e12802305140138005006600440438027002e09bc0b7803b007e010c1208ccd013500460078145004e005c167836d06ee05bc2378063007632543a0826f29b61ff428e86df0fe60094725801111720062019c145004e001400b8107023e05bc1b28241062600cc1b68977025e384a019c0050482055404d4027804e0dcc16c8379002e0d34083812b22da516c5398112804f057c01382d906e645b41bc810728b60514189801701120d34089810d00b1009e003800e802f003c00b813d0289005e0078263002d006620f81090baa410c40492250bfa17fc77d4017802e05440854017801e052406f8e1b004e35dc0b080048023020c1be400f803200cc04680510032000c007804306e20042007c34d0006005c00c8241009a010441a92d10896137c226930f0b6e1294007843f190e0df44998196809b013412f8008809b0b1c002404184820b1c02b40198006005c12082110896137c2e080090101005e0018033069a006400b837306f2084422580410b8200240894017806600640838003106a005c026835f02f6090496891b7261e013c31a84ab0596252c037934c809f0b2c17082750a420a9471e404d800607e200bc033002e00668df80038066013436c805500320dcc1bc916d018e13140518043038e00c40a484df00b604fc0278051094a126430e800302ee1724092404f831e25e44c293c712e1006602680550db2071c019834d00b6014426f9031018e028c02181c702920064252849900ae013c001c06d234a000a027c1490a5e079c02782e280af0d7c501891313e9000e0a4806d0a5209941cd88fd00ae000a02dc14903d2002426f4055829201cc01981c7002d01360e38149006607ac020404983fa25e2020c4df002d00ce36d86e32a8e00cc93781c48023053c008403b802211cc08540359c363a0c0ad8de68023004403b808c802300441ac803500763d3c1648d7e80770a9414c8d76806b551c0a481df01b6029c83940118066004401a809301460a3201acb5f054a3372008c03b0066024c70d80490a4209040a4852f224a13cc0d882f5013200d40088fa9001e40c48d28041063e35fa020c2a51dae36a478085db04720922008c0490a42024c0088040809336241528f62808301041528d871a8a343403a81be80833d8476b8da91c0e08e40df4011a0fe00448188041054a3c040798f608083361c03c8d52807700cc04980a31c3604648e0816116be0a343724037801605ea019c4df014e0634aa34013802600ec1184027829204ea00cc181094a065c0b583cb06ce0c1a004c0190012009c0198041046600dc30c8a72806f00dc0058019008210b411980270066002408d80a701f20134242805b096601248ca403780320104216842b0466009c01980090236015402680370322001c0a48453071205ea02ac019004e00cc02082330c32002453940418032009c08d820b029500ce23682250295009e00c80330012009c0208054806f00dc02dc2bd01c1015615e800702de429a020c05b003100ce00c811b02aa00640138009057a00cc01bc16f000d00ce90d811b05120302013c019004e00cc3058641008100ce01380090032046c01980630ffa0b640339195107a095445680068067009c0458018804f08cc004801908da029c05a80af085a127c013919514e5009e0a48443088a04c440740098012009c4968019006e08cc0198d22809b029c07c8641141d009e0048019006e08cc019811b03c616b46914009803200dc004811b004e111c08382d929b5010608d81a6804f006408d8027014e03e42f78090804f029c01340378236029c305846d0bd203e4013c4851eda151c1174009804e006408d804d00c611bc01f94db00ce465405b84530b6e072c0208037054e0a5400480d0809b006408d8107006610b42178d5f188a50dc0f14027804e0062020c24f049a0592013c00b02360704003820b0ac205bc0bd81ef004e041c6af815328b60bbc122402780c6536a011c0a704ad0066011801900224aac0284023803200448188023237e4c3c968824100d201fc29082d1054a35aa011c0190022071c0ed81068033551c00c8149014e078408040198022300c0d34011a83a004400c861101e2008c0138041014e12cc8d2806d044246da020c233014644d48189445236e0524053820d0ad9009e2fa9285188a16f2011d1a5001e46dc0a482332062008c0d8806128864a1c1b281b2804732cc24c91a5001e46dc1199031288a091c21f80311fd500660088233206200640118027261e4b44120807f054a06bc0fb878b1a85009e8188233288a3b1425284a30932029c0a4804105ca009c02b8be503e216dc1ca812680830af4013c4090201008e00c84990022009c0d885f5009a516c0e58b6f01f218540118149048e1fc45bf40238482008c00582c702f5008e96889ff053a08cc81882bb00ae0e0c04e839b004602fc020815901a5008e12084990a1e05dc17180548033004400c80230bea31140f14023846640c41898023014e066200cc233206216b41658312802308cc8188335002218d4251849d0bda035c00c804d03964a1432082470c2a029405492d1048203640774019a062)) (q (ReplayFast.packedGroup 6 0x2664157801112ae01f45b289c8800300240088957000626ec00082af0552266400689aa800300040018009113a02ec3db82411f2642340cf89c902521b2489240078012000c0038b890a1a004c006815d006a0d742da4013915e03ac4c44007971200440098006802302b408740078002000c1f883491286001c31d80228013000c01580090052004401b8019003a25444a387b3289d007600183f100f6011c0108235003a264c07482510ae2262a00cc0370006006403388af289e19642868fcf1096264c4ad834d0eae00ca01bc003002600640338003289e212c41d803712d22e5c4af4037a89e212c3ab86590766027c329834d12fe00ce2be818901d24054197401992a224fc07f89468027063c00692a91f2100460148003001200cc008818f003100460048029002224fc009832e8023000c1d980030cb20cbc7e7865302520d3400889408067000c286894310ba3e4419781ab289e0334064895b0c7e212a014c00300120fc401483b50ca60122014c0331eea00a201ac66d1f9e0ebc4cd40338012058c19740298002001c0018009030a00a2004c9ed00060fc400b800901c62662004c02b13da0024017c96f0006222402989848013063c4ab8003111e26ec9588009130900ae0008007005627b415582408057090432c82cb0006513c4278733097e120c2a6802b10960fc400b848b00660ecc40f83b3289e212c3ab80cd0a1a0cbca8f8189026600bc1254033848200cc01a810f055625a201ac2ab12a100ce1208003289e21443b495368057513c32c884f0e66130a014c9690346027a001c00f0006090401589d510d20cbc7c89361026e04b4064884b129620ec087877112c5000e05380290006003c015801713aa00cc32c84c509724d8442580351eea263431d8ff3055a25e201ac7571296258c5ad81f3139d00ce000807280570774001c00f000500a608d81988007000c4ea8027814e00aa001c027001e26f432c83dd10d21c141978f8f109604a409a80c90006258c9bf863e804f003c4de865912960f7438288510ed24232012c1dd01f625ba011c38506bd008603380fc803b035425c400b82824faa001c1ab0016043c02f80890022000c08d8bdf00ee05dc96e892922da096c055802b03a6192c05c401787c60f544ea401582ce01aa007c001008600541b8800b001e04ec00286690002002c0218207002a0ddc00b81211bce00040058043040e00541bb821d002f000400a800f0086084c00b91250daa11ac0dd40178002010c1098015001e073c2358096802b000402181870002010c00b8037040e002c00a81cf0039005601b8153002a002c88c8043006a00da00eca490a3a041200bc0cf0002008a00ac0010086002c00a86c904f21b9c1358017000a04ec05e818b03b21a3c357401780860054364827904d6495c00a80430d9209e400b81cf2436178a00bc1c508e2088a00ac015006e010c06e401580160c6c01b81530002002c58d8043040e08ec04780c2800305241208017017e00040058149002a053c01b8371004d00560008037025a005200bc155000100560218e1a8003005c09580010836138c0d0801502ba09ec4d5400180020f5400a4001802a008400b801d004a0524000812b048215442ad8847137603ec66f89c8804b0524000810f0256005c12085610abe1b147de89c90b8e0d544c24021802e04ac4cc817302520084000401d82920004087812b12de005e1f1819d00020f8c0cf801382520082008c07702f900060a485510ab600040098017001e0044036814d003a43a422984c10a2e408c2db85bf08d603d2008c0010026005c01980250052003c2488010806705242a8855b0c9a00fc28986df0075005e0098001029215442ad8017237e1934239886704dd005e0098001004a05241c58149002e1bb437480bf261e12440a28064802f02542888107017e0412009c001004a05242a8855b0c16486caa3846d08a6144c03686e100e100060128149000247dc58d803d008100060098001002e00940a4803302a6051c52484532042187c37440338026000400b816f004a0524120812b001e1d340208a4905f2114c8f6861f05ee29cc29a81c8802f00940a480cb022a040c0a691f7002e00a605f8158802f05240658103029a009408a91f700e204ac2ad810b0db21b8c680801100123dd40244001802600940a480010196040c17e814d00e246fc23980630336051408e8e128003004c01281490482000458d874d01860c6c0a9400180020b8c17e807080030b3c0b78149237e486c32684730e82325408580290bf21b7c16990fb03fe0c049ca877f0e5236e42ea92251012201c8218fa5037a000401c80b0802700940a480170026048401982e321f646fc23986df021500ce00b814900da0112009c017004a154402684fb0326004c0a982e3001e1b7c0e080328027018c0098084809b005c0a4882b008b114c2e085b70d5d005e012814904820114026882b21d2114c8f69021089a16dc2df861f0dd21b9457080bf002222b4859802905ee005c33a82d2809b00940a485510ab613ec0918193071e013417180e7237e486c326847300c602cc3a080110dd1013601281490482156c0a7803303ca002404d404582de00940a482410242010458d806d25a2114c18d85b70c3e0734539809a808305242ae82e321f6) (q (ReplayFast.packedGroup 4 0x1f3c3e88f871082366c999400780060014000806b171208144b140058006003c4ea810d0386003c0018005133e00c412081dd000201ac02592e6800b003c0018963000a00c41f7821f005a043408b80f70852003c0018005043e007c1f783c1000201ac31c8581006209040ee86ef12f2035c003936904a61bb41d58009139e2d743e78839121e13f49a540098bda002c28c82ed01c9001e086811701ee10a40078003000a00c41208007041e273a003c00100d618e42c0800f00062d743e78839121e1d3c20e9529135d0016086800f038600040358003131a18f44b180150b02125c3e888412a65000e0008003000a01ac00381ab00ba06dc1338bdf076a242c4cc4007800201ac004800100d63204076800100d631e441c8f93000e31040628240800f0004035820501da0ac41ea802512ed000e000806b0c7231e44228737000624840b49404800700040358007076a31e441c88451f0e1cdc001896107a20d5c19983f4800707740014009859a2562003c267000e0004283806a800f001c00482b113090026000831100d5001e1f880168007513c4b74001804e001c0008003289e196442987370012546c158894112b206e48ee4009800e000ca2788530e6e546c158832f0252006a003c02f0003000c1f88017000e000400180091866) (ReplayFast.packedGroup 1 0xf0006001c4d780050cb2000403586390afe0b7a003c003000a00040358007139e15e431c820512c60f2c0cb80a10502)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31145 : (runProg 6 (evenMask 217) (s31145,get4 s31145 0) p31145).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1.H3 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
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
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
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
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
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
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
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
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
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
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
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
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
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
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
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
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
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
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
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
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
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
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3989 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4045 := (m.poolC true [7, 62] [16] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4061 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4165 := (m.poolC true [13, 42] [16] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4263 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4585 := (m.poolC true [35, 62] [16] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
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
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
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
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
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
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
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
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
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
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6702 := (m.poolC false [57, 58] [12] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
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
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h8 h15 h16 h39 h44 h56 h62 h64 h72 h79 h80 h84 h99 h103 h108 h120 h124 h126
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u35 := (R u99 Z1765 99)
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u45 (R u39 (R u15 Z2397 15) 39) 45)
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u13 := (R u45 (R u29 (R u15 Z634 15) 29) 45)
  have u97 := (R u113 (R u99 (R u65 Z1701 65) 99) 113)
  have good : Claims4 f s31145 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3765,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z998,(R Z4940 u84 84),Z998,Z998⟩,⟨Z1641,(R (R Z6308 u16 16) u80 80),Z1641,Z1641⟩,⟨(R u49 Z2586 49),Z7249,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z176,(R (R Z4027 u8 8) u72 72),Z176,Z176⟩,⟨Z1175,(R Z5345 u84 84),Z1175,Z1175⟩,⟨(R u45 (R u39 Z1873 39) 45),Z6478,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨(R u56 Z2859 56),(R (R Z7442 u16 16) u80 80),(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩,⟨⟨Z489,Z4386,Z489,Z489⟩,⟨Z1353,Z5671,Z1353,Z1353⟩,⟨(R u44 Z2152 44),Z6736,(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨(R (R (R Z3232 u47 47) u61 61) u64 64),(R Z7622 u64 64),(R (R (R Z3232 u47 47) u61 61) u64 64),(R (R (R Z3232 u47 47) u61 61) u64 64)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R (R Z4793 u8 8) u72 72) u84 84),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1469 29),Z6084,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 Z2338 45),Z6875,(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3506⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3847,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u93 Z1076 93),Z4979,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1733,Z6350,Z1733,Z1733⟩,⟨(R u124 Z2668 124),(R Z7319 u64 64),(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨Z247,Z4078,Z247,Z247⟩,⟨Z1203,Z5434,Z1203,Z1203⟩,⟨Z1961,Z6524,Z1961,Z1961⟩,⟨(R Z2970 u60 60),(R (R Z7479 u16 16) u80 80),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z508,Z4513,Z508,Z508⟩,⟨Z1382,Z5778,Z1382,Z1382⟩,⟨(R u44 Z2199 44),(R (R Z6779 u16 16) u80 80),(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨(R (R Z3314 u120 120) u126 126),Z7674,(R (R Z3314 u120 120) u126 126),(R (R Z3314 u120 120) u126 126)⟩⟩,⟨⟨(R (R (R u15 (R Z748 u13 13) 15) u16 16) u47 47),(R (R Z4816 u8 8) u72 72),(R (R (R u15 (R Z748 u13 13) 15) u16 16) u47 47),(R (R (R u15 (R Z748 u13 13) 15) u16 16) u47 47)⟩,⟨(R u93 Z1494 93),Z6154,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R (R Z2483 u80 80) u108 108),Z6977,(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩,Z3572⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3877,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1119,Z5041,Z1119,Z1119⟩,⟨(R Z1763 u97 97),(R Z6398 u64 64),(R Z1763 u97 97),(R Z1763 u97 97)⟩,⟨Z2770,(R Z7391 u64 64),Z2770,Z2770⟩⟩,⟨⟨Z298,Z4155,Z298,Z298⟩,⟨(R u29 Z1255 29),Z5512,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R (R u39 Z2001 39) u47 47),Z6612,(R (R u39 Z2001 39) u47 47),(R (R u39 Z2001 39) u47 47)⟩,⟨(R u124 Z3031 124),Z7507,(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨Z546,(R (R (R Z4735 u8 8) u72 72) u84 84),Z546,Z546⟩,⟨Z1407,Z5986,Z1407,Z1407⟩,⟨(R u44 Z2257 44),Z6802,(R u44 Z2257 44),(R u44 Z2257 44)⟩,⟨Z3359,Z7760,Z3359,Z3359⟩⟩,⟨⟨Z926,(R (R Z4840 u8 8) u72 72),Z926,Z926⟩,⟨(R u62 (R u29 Z1510 29) 62),Z6202,(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R u113 Z2512 113),Z7101,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z3991 u8 8) u72 72),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1146,Z5156,Z1146,Z1146⟩,⟨Z1834,Z6438,Z1834,Z1834⟩,⟨Z2828,(R (R Z7418 u16 16) u80 80),Z2828,Z2828⟩⟩,⟨⟨(R u65 Z446 65),(R Z4310 u84 84),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1327,Z5588,Z1327,Z1327⟩,⟨(R (R (R Z2080 u72 72) u103 103) u120 120),Z6680,(R (R (R Z2080 u72 72) u103 103) u120 120),(R (R (R Z2080 u72 72) u103 103) u120 120)⟩,⟨(R u124 Z3093 124),Z7567,(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨(R u44 Z574 44),(R (R Z4756 u8 8) u72 72),(R u44 Z574 44),(R u44 Z574 44)⟩,⟨Z1430,(R Z6028 u64 64),Z1430,Z1430⟩,⟨(R u109 Z2321 109),Z6834,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3460,(R Z7841 u64 64),Z3460,Z3460⟩⟩,⟨⟨Z962,(R (R Z4869 u8 8) u72 72),Z962,Z962⟩,⟨(R u29 Z1568 29),Z6250,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2532 49),(R (R Z7197 u16 16) u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3725⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3794,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1002,Z4952,Z1002,Z1002⟩,⟨Z1650,(R (R Z6320 u16 16) u80 80),Z1650,Z1650⟩,⟨(R u113 Z2603 113),(R Z7286 u64 64),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R (R Z190 u72 72) u84 84),(R (R Z4045 u8 8) u72 72),(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,⟨Z1183,(R Z5362 u84 84),Z1183,Z1183⟩,⟨(R (R Z1920 u97 97) u103 103),Z6488,(R (R Z1920 u97 97) u103 103),(R (R Z1920 u97 97) u103 103)⟩,⟨(R u49 Z2895 49),(R (R Z7448 u16 16) u80 80),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z496,Z4431,Z496,Z496⟩,⟨Z1357,Z5708,Z1357,Z1357⟩,⟨Z2171,Z6756,Z2171,Z2171⟩,⟨Z3242,Z7633,Z3242,Z3242⟩⟩,⟨⟨(R (R Z694 u13 13) u16 16),(R (R Z4800 u8 8) u72 72),(R (R Z694 u13 13) u16 16),(R (R Z694 u13 13) u16 16)⟩,⟨(R u29 Z1477 29),Z6094,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2359 109),(R Z6883 u64 64),(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3527⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3852,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1091,Z4993,Z1091,Z1091⟩,⟨Z1737,Z6358,Z1737,Z1737⟩,⟨(R u113 Z2708 113),Z7326,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z270 u8 8),Z4087,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R u56 Z1210 56),Z5457,(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨Z1967,Z6540,Z1967,Z1967⟩,⟨(R u124 Z2987 124),(R (R Z7484 u16 16) u80 80),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨Z512,Z4531,Z512,Z512⟩,⟨Z1388,Z5962,Z1388,Z1388⟩,⟨(R u99 Z2230 99),(R (R Z6783 u16 16) u80 80),(R u99 Z2230 99),(R u99 Z2230 99)⟩,⟨Z3320,Z7706,Z3320,Z3320⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z4821 u8 8) u72 72),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1498 93),Z6170,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R (R Z2487 u80 80) u108 108),(R Z7026 u64 64),(R (R Z2487 u80 80) u108 108),(R (R Z2487 u80 80) u108 108)⟩,Z3585⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3881,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1127,(R Z5082 u84 84),Z1127,Z1127⟩,⟨(R u99 Z1811 99),Z6406,(R u99 Z1811 99),(R u99 Z1811 99)⟩,⟨(R Z2783 u120 120),(R (R Z7401 u16 16) u80 80),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R u39 (R u15 Z315 15) 39),Z4167,(R u39 (R u15 Z315 15) 39),(R u39 (R u15 Z315 15) 39)⟩,⟨(R u93 Z1292 93),Z5525,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u56 (R u39 Z2033 39) 56),Z6620,(R u56 (R u39 Z2033 39) 56),(R u56 (R u39 Z2033 39) 56)⟩,⟨(R u124 Z3035 124),Z7518,(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨Z558,(R (R Z4739 u8 8) u72 72),Z558,Z558⟩,⟨Z1411,Z5998,Z1411,Z1411⟩,⟨(R (R u44 Z2267 44) u60 60),Z6807,(R (R u44 Z2267 44) u60 60),(R (R u44 Z2267 44) u60 60)⟩,⟨Z3412,Z7804,Z3412,Z3412⟩⟩,⟨⟨(R Z931 u84 84),(R (R Z4848 u8 8) u72 72),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R u93 Z1531 93),Z6216,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2519 113),Z7158,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3637⟩⟩,⟨⟨⟨(R u99 (R u65 Z127 65) 99),(R (R Z4005 u8 8) u72 72),(R u99 (R u65 Z127 65) 99),(R u99 (R u65 Z127 65) 99)⟩,⟨Z1154,(R Z5317 u84 84),Z1154,Z1154⟩,⟨(R u44 Z1838 44),(R Z6446 u64 64),(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨(R (R Z2836 u103 103) u120 120),(R (R Z7423 u16 16) u80 80),(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨Z459,Z4326,Z459,Z459⟩,⟨Z1332,Z5611,Z1332,Z1332⟩,⟨(R u45 Z2084 45),Z6696,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u124 (R Z3102 u108 108) 124),Z7573,(R u124 (R Z3102 u108 108) 124),(R u124 (R Z3102 u108 108) 124)⟩⟩,⟨⟨(R u44 Z581 44),(R (R Z4761 u8 8) u72 72),(R u44 Z581 44),(R u44 Z581 44)⟩,⟨Z1440,(R (R Z6042 u16 16) u80 80),Z1440,Z1440⟩,⟨(R u109 Z2325 109),Z6843,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3465,(R Z7850 u64 64),Z3465,Z3465⟩⟩,⟨⟨(R Z984 u84 84),(R (R Z4883 u8 8) u72 72),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R u93 Z1583 93),Z6276,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2552 113),Z7205,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3732⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3823,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1006,Z4957,Z1006,Z1006⟩,⟨(R Z1656 u80 80),(R (R Z6332 u16 16) u80 80),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u113 (R u99 Z2613 99) 113),(R (R Z7297 u16 16) u80 80),(R u113 (R u99 Z2613 99) 113),(R u113 (R u99 Z2613 99) 113)⟩⟩,⟨⟨(R u1 Z195 1),Z4051,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1195,(R Z5376 u84 84),Z1195,Z1195⟩,⟨Z1940,Z6502,Z1940,Z1940⟩,⟨(R u113 Z2933 113),(R (R Z7462 u16 16) u80 80),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z500,Z4467,Z500,Z500⟩,⟨Z1363,Z5718,Z1363,Z1363⟩,⟨Z2182,Z6765,Z2182,Z2182⟩,⟨Z3259,Z7641,Z3259,Z3259⟩⟩,⟨⟨(R Z718 u80 80),(R (R Z4804 u8 8) u72 72),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u93 Z1486 93),(R (R Z6110 u16 16) u80 80),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2409 109),(R (R Z6932 u16 16) u80 80),(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3536⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3857,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1105,Z5005,Z1105,Z1105⟩,⟨Z1752,Z6378,Z1752,Z1752⟩,⟨(R u113 Z2720 113),Z7341,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z290,Z4118,Z290,Z290⟩,⟨(R u56 Z1219 56),Z5467,(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨Z1973,Z6554,Z1973,Z1973⟩,⟨Z2999,(R (R (R Z7488 u16 16) u64 64) u80 80),Z2999,Z2999⟩⟩,⟨⟨(R u15 Z524 15),Z4595,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1393,(R (R Z5970 u16 16) u80 80),Z1393,Z1393⟩,⟨(R u44 Z2243 44),(R (R Z6789 u16 16) u80 80),(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨Z3328,(R Z7726 u64 64),Z3328,Z3328⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4828 u8 8) u72 72),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1502 29),Z6180,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u49 Z2497 49),(R (R Z7074 u16 16) u80 80),(R u49 Z2497 49),(R u49 Z2497 49)⟩,Z3594⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3885,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1135,Z5093,Z1135,Z1135⟩,⟨(R u99 (R Z1815 u97 97) 99),Z6418,(R u99 (R Z1815 u97 97) 99),(R u99 (R Z1815 u97 97) 99)⟩,⟨Z2787,(R (R Z7407 u16 16) u80 80),Z2787,Z2787⟩⟩,⟨⟨(R (R (R Z348 u72 72) u79 79) u103 103),(R Z4258 u84 84),(R (R (R Z348 u72 72) u79 79) u103 103),(R (R (R Z348 u72 72) u79 79) u103 103)⟩,⟨Z1309,Z5535,Z1309,Z1309⟩,⟨Z2041,Z6656,Z2041,Z2041⟩,⟨(R u124 Z3079 124),Z7552,(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨Z562,(R (R Z4744 u8 8) u72 72),Z562,Z562⟩,⟨Z1415,Z6012,Z1415,Z1415⟩,⟨(R u109 Z2313 109),Z6816,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3427,Z7808,Z3427,Z3427⟩⟩,⟨⟨Z936,(R (R Z4853 u8 8) u72 72),Z936,Z936⟩,⟨(R u29 Z1554 29),Z6224,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2524 49),Z7180,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3675⟩⟩,⟨⟨⟨Z141,(R (R Z4011 u8 8) u72 72),Z141,Z141⟩,⟨Z1161,(R Z5326 u84 84),Z1161,Z1161⟩,⟨(R u99 Z1850 99),Z6454,(R u99 Z1850 99),(R u99 Z1850 99)⟩,⟨(R u56 Z2843 56),(R (R Z7430 u16 16) u80 80),(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨Z471,Z4350,Z471,Z471⟩,⟨Z1342,Z5637,Z1342,Z1342⟩,⟨(R u109 Z2116 109),(R Z6706 u64 64),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7583,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z599,(R (R (R Z4784 u8 8) u72 72) u84 84),Z599,Z599⟩,⟨(R u124 Z1446 124),Z6056,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u45 Z2330 45),Z6858,(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3491⟩,⟨⟨Z990,(R (R Z4893 u8 8) u72 72),Z990,Z990⟩,⟨Z1606,(R Z6290 u64 64),Z1606,Z1606⟩,⟨(R u113 Z2556 113),Z7227,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3739⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3830,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1042,Z4967,Z1042,Z1042⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z6342 u16 16) u80 80),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 (R u99 Z2617 99) 113),(R (R Z7305 u16 16) u80 80),(R u113 (R u99 Z2617 99) 113),(R u113 (R u99 Z2617 99) 113)⟩⟩,⟨⟨(R u65 Z226 65),Z4063,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1199,(R Z5407 u84 84),Z1199,Z1199⟩,⟨Z1951,Z6516,Z1951,Z1951⟩,⟨Z2946,(R (R (R Z7467 u16 16) u64 64) u80 80),Z2946,Z2946⟩⟩,⟨⟨Z504,Z4490,Z504,Z504⟩,⟨Z1374,Z5737,Z1374,Z1374⟩,⟨(R Z2186 u108 108),Z6771,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u124 Z3296 124),Z7661,(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩,⟨⟨Z722,(R (R Z4812 u8 8) u72 72),Z722,Z722⟩,⟨(R u93 Z1490 93),Z6126,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R (R (R Z2459 u16 16) u47 47) u64 64),(R (R Z6944 u16 16) u80 80),(R (R (R Z2459 u16 16) u47 47) u64 64),(R (R (R Z2459 u16 16) u47 47) u64 64)⟩,Z3543⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3873,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1114,Z5022,Z1114,Z1114⟩,⟨(R Z1759 u97 97),Z6388,(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨(R u62 (R u56 Z2748 56) 62),Z7357,(R u62 (R u56 Z2748 56) 62),(R u62 (R u56 Z2748 56) 62)⟩⟩,⟨⟨(R Z294 u72 72),Z4134,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R (R Z1251 u72 72) u120 120),Z5488,(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,⟨(R u39 Z1981 39),Z6564,(R u39 Z1981 39),(R u39 Z1981 39)⟩,⟨(R Z3023 u60 60),Z7496,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R u15 Z531 15),Z4671,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1400,Z5978,Z1400,Z1400⟩,⟨(R u44 Z2249 44),Z6794,(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨Z3351,Z7743,Z3351,Z3351⟩⟩,⟨⟨Z897,(R (R Z4833 u8 8) u72 72),Z897,Z897⟩,⟨(R u29 Z1506 29),Z6188,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u113 Z2507 113),Z7089,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3615⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z3979 u8 8) u72 72),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1142,Z5108,Z1142,Z1142⟩,⟨Z1830,Z6430,Z1830,Z1830⟩,⟨(R u56 (R u39 Z2795 39) 56),(R (R Z7412 u16 16) u80 80),(R u56 (R u39 Z2795 39) 56),(R u56 (R u39 Z2795 39) 56)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4270 u84 84),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1317,Z5552,Z1317,Z1317⟩,⟨Z2067,Z6666,Z2067,Z2067⟩,⟨(R u124 Z3085 124),Z7558,(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨Z567,(R (R (R Z4752 u8 8) u72 72) u84 84),Z567,Z567⟩,⟨Z1421,Z6020,Z1421,Z1421⟩,⟨(R u109 Z2317 109),Z6823,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3454,Z7833,Z3454,Z3454⟩⟩,⟨⟨Z955,(R (R Z4861 u8 8) u72 72),Z955,Z955⟩,⟨(R u29 Z1564 29),Z6238,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2528 49),(R (R Z7191 u16 16) u80 80),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3688⟩⟩,⟨⟨⟨(R Z164 u8 8),(R (R Z4022 u8 8) u72 72),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1171,(R Z5339 u84 84),Z1171,Z1171⟩,⟨Z1857,Z6470,Z1857,Z1857⟩,⟨(R u56 Z2850 56),(R (R Z7436 u16 16) u80 80),(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩,⟨⟨Z478,Z4378,Z478,Z478⟩,⟨Z1347,Z5663,Z1347,Z1347⟩,⟨Z2136,Z6723,Z2136,Z2136⟩,⟨(R (R u62 (R Z3181 u61 61) 62) u64 64),Z7606,(R (R u62 (R Z3181 u61 61) 62) u64 64),(R (R u62 (R Z3181 u61 61) 62) u64 64)⟩⟩,⟨⟨(R (R Z614 u80 80) u108 108),(R (R (R Z4788 u8 8) u72 72) u84 84),(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨(R u124 Z1455 124),Z6072,(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u45 Z2334 45),Z6869,(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3498⟩,⟨⟨Z994,Z4910,Z994,Z994⟩,⟨(R (R Z1630 u16 16) u64 64),(R (R Z6300 u16 16) u80 80),(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨Z2575,Z7238,Z2575,Z2575⟩,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3767,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z999,(R Z4941 u84 84),Z999,Z999⟩,⟨Z1643,(R (R Z6310 u16 16) u80 80),Z1643,Z1643⟩,⟨(R u49 Z2588 49),Z7266,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z182,(R (R Z4029 u8 8) u72 72),Z182,Z182⟩,⟨Z1179,(R Z5346 u84 84),Z1179,Z1179⟩,⟨(R u45 (R u39 Z1886 39) 45),Z6480,(R u45 (R u39 Z1886 39) 45),(R u45 (R u39 Z1886 39) 45)⟩,⟨(R (R u56 Z2861 56) u64 64),(R (R (R Z7443 u16 16) u64 64) u80 80),(R (R u56 Z2861 56) u64 64),(R (R u56 Z2861 56) u64 64)⟩⟩,⟨⟨Z491,Z4402,Z491,Z491⟩,⟨Z1354,Z5687,Z1354,Z1354⟩,⟨Z2156,Z6742,Z2156,Z2156⟩,⟨(R (R (R Z3234 u47 47) u61 61) u64 64),(R Z7626 u64 64),(R (R (R Z3234 u47 47) u61 61) u64 64),(R (R (R Z3234 u47 47) u61 61) u64 64)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R (R Z4794 u8 8) u72 72) u84 84),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1470 29),Z6086,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u62 (R u45 Z2339 45) 62),(R Z6877 u64 64),(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩,Z3517⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u97 97),Z3848,(R (R u65 Z34 65) u97 97),(R (R u65 Z34 65) u97 97)⟩,⟨(R u93 Z1077 93),Z4980,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1734,Z6352,Z1734,Z1734⟩,⟨(R (R Z2677 u84 84) u120 120),Z7320,(R (R Z2677 u84 84) u120 120),(R (R Z2677 u84 84) u120 120)⟩⟩,⟨⟨Z256,Z4079,Z256,Z256⟩,⟨(R u56 Z1205 56),Z5436,(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨Z1962,Z6526,Z1962,Z1962⟩,⟨(R u124 Z2975 124),(R (R Z7480 u16 16) u80 80),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨Z509,Z4515,Z509,Z509⟩,⟨Z1383,Z5954,Z1383,Z1383⟩,⟨Z2205,(R (R Z6780 u16 16) u80 80),Z2205,Z2205⟩,⟨Z3317,Z7678,Z3317,Z3317⟩⟩,⟨⟨(R (R u15 (R Z750 u13 13) 15) u47 47),(R (R Z4817 u8 8) u72 72),(R (R u15 (R Z750 u13 13) 15) u47 47),(R (R u15 (R Z750 u13 13) 15) u47 47)⟩,⟨(R u93 Z1495 93),Z6156,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R (R Z2484 u80 80) u108 108),Z6987,(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩,Z3575⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3878,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1121,(R Z5074 u84 84),Z1121,Z1121⟩,⟨(R u99 Z1799 99),(R Z6400 u64 64),(R u99 Z1799 99),(R u99 Z1799 99)⟩,⟨Z2779,(R (R Z7398 u16 16) u80 80),Z2779,Z2779⟩⟩,⟨⟨(R Z299 u72 72),Z4162,(R Z299 u72 72),(R Z299 u72 72)⟩,⟨(R u93 Z1281 93),Z5521,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R (R u39 (R Z2002 u35 35) 39) u47 47),Z6614,(R (R u39 (R Z2002 u35 35) 39) u47 47),(R (R u39 (R Z2002 u35 35) 39) u47 47)⟩,⟨(R u124 Z3032 124),Z7508,(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨Z547,(R (R Z4736 u8 8) u72 72),Z547,Z547⟩,⟨Z1408,Z5988,Z1408,Z1408⟩,⟨(R u44 Z2260 44),Z6804,(R u44 Z2260 44),(R u44 Z2260 44)⟩,⟨Z3372,(R Z7762 u64 64),Z3372,Z3372⟩⟩,⟨⟨Z927,(R (R Z4842 u8 8) u72 72),Z927,Z927⟩,⟨(R u93 Z1527 93),Z6204,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2514 113),Z7112,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3632⟩⟩,⟨⟨⟨(R u99 (R u65 Z118 65) 99),(R (R Z3994 u8 8) u72 72),(R u99 (R u65 Z118 65) 99),(R u99 (R u65 Z118 65) 99)⟩,⟨Z1147,(R Z5313 u84 84),Z1147,Z1147⟩,⟨(R u44 Z1835 44),Z6440,(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨Z2831,(R (R Z7419 u16 16) u80 80),Z2831,Z2831⟩⟩,⟨⟨(R u65 Z447 65),Z4314,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1328,Z5597,Z1328,Z1328⟩,⟨(R (R (R Z2081 u72 72) u103 103) u120 120),Z6690,(R (R (R Z2081 u72 72) u103 103) u120 120),(R (R (R Z2081 u72 72) u103 103) u120 120)⟩,⟨(R u124 Z3096 124),Z7568,(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨(R u44 Z575 44),(R (R Z4757 u8 8) u72 72),(R u44 Z575 44),(R u44 Z575 44)⟩,⟨(R Z1436 u60 60),Z6030,(R Z1436 u60 60),(R Z1436 u60 60)⟩,⟨(R u109 Z2322 109),(R Z6838 u64 64),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3462,(R Z7842 u64 64),Z3462,Z3462⟩⟩,⟨⟨Z979,(R (R Z4870 u8 8) u72 72),Z979,Z979⟩,⟨(R u29 (R u15 Z1569 15) 29),Z6254,(R u29 (R u15 Z1569 15) 29),(R u29 (R u15 Z1569 15) 29)⟩,⟨(R u113 Z2549 113),(R (R Z7199 u16 16) u80 80),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3726⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3797,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1003,Z4954,Z1003,Z1003⟩,⟨(R Z1653 u80 80),(R (R Z6326 u16 16) u80 80),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u113 (R u99 Z2604 99) 113),(R (R Z7293 u16 16) u80 80),(R u113 (R u99 Z2604 99) 113),(R u113 (R u99 Z2604 99) 113)⟩⟩,⟨⟨(R Z191 u84 84),(R (R Z4046 u8 8) u72 72),(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1184,(R Z5363 u84 84),Z1184,Z1184⟩,⟨Z1924,(R Z6490 u64 64),Z1924,Z1924⟩,⟨(R u49 Z2907 49),(R (R Z7450 u16 16) u80 80),(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨Z497,Z4447,Z497,Z497⟩,⟨Z1358,Z5710,Z1358,Z1358⟩,⟨Z2172,Z6759,Z2172,Z2172⟩,⟨Z3244,Z7635,Z3244,Z3244⟩⟩,⟨⟨(R (R Z695 u13 13) u16 16),(R (R Z4801 u8 8) u72 72),(R (R Z695 u13 13) u16 16),(R (R Z695 u13 13) u16 16)⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u61 61),(R Z6098 u64 64),(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R u29 (R Z1483 u13 13) 29) u61 61)⟩,⟨(R u109 Z2360 109),Z6907,(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3528⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3854,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1095,Z4995,Z1095,Z1095⟩,⟨Z1749,Z6360,Z1749,Z1749⟩,⟨(R u113 Z2713 113),Z7329,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z281,Z4094,Z281,Z281⟩,⟨Z1212,Z5458,Z1212,Z1212⟩,⟨Z1969,Z6546,Z1969,Z1969⟩,⟨(R u124 Z2988 124),(R (R (R Z7485 u16 16) u64 64) u80 80),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨(R u15 Z518 15),Z4551,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1389,Z5964,Z1389,Z1389⟩,⟨(R u99 Z2232 99),(R (R Z6785 u16 16) u80 80),(R u99 Z2232 99),(R u99 Z2232 99)⟩,⟨Z3323,(R Z7711 u64 64),Z3323,Z3323⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z4825 u8 8) u72 72),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1499 93),(R (R Z6174 u16 16) u80 80),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u49 Z2490 49),(R Z7030 u64 64),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3586⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3882,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1132,Z5090,Z1132,Z1132⟩,⟨(R (R u99 (R Z1812 u97 97) 99) u103 103),Z6408,(R (R u99 (R Z1812 u97 97) 99) u103 103),(R (R u99 (R Z1812 u97 97) 99) u103 103)⟩,⟨(R (R Z2784 u120 120) u126 126),(R (R Z7403 u16 16) u80 80),(R (R Z2784 u120 120) u126 126),(R (R Z2784 u120 120) u126 126)⟩⟩,⟨⟨(R u15 Z317 15),Z4186,(R u15 Z317 15),(R u15 Z317 15)⟩,⟨(R u93 Z1293 93),Z5531,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u39 Z2035 39),Z6624,(R u39 Z2035 39),(R u39 Z2035 39)⟩,⟨Z3038,(R Z7521 u64 64),Z3038,Z3038⟩⟩,⟨⟨(R Z559 u79 79),(R (R Z4740 u8 8) u72 72),(R Z559 u79 79),(R Z559 u79 79)⟩,⟨Z1412,Z6000,Z1412,Z1412⟩,⟨(R (R u44 Z2268 44) u60 60),Z6810,(R (R u44 Z2268 44) u60 60),(R (R u44 Z2268 44) u60 60)⟩,⟨Z3413,Z7805,Z3413,Z3413⟩⟩,⟨⟨(R Z932 u84 84),(R (R Z4849 u8 8) u72 72),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u93 Z1532 93),Z6218,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 (R Z2521 u97 97) 113),(R Z7169 u64 64),(R u113 (R Z2521 u97 97) 113),(R u113 (R Z2521 u97 97) 113)⟩,Z3639⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4006 u8 8) u72 72),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1155,(R Z5318 u84 84),Z1155,Z1155⟩,⟨(R u99 Z1845 99),(R Z6448 u64 64),(R u99 Z1845 99),(R u99 Z1845 99)⟩,⟨(R (R Z2837 u103 103) u120 120),(R (R Z7426 u16 16) u80 80),(R (R Z2837 u103 103) u120 120),(R (R Z2837 u103 103) u120 120)⟩⟩,⟨⟨Z460,Z4334,Z460,Z460⟩,⟨Z1335,Z5616,Z1335,Z1335⟩,⟨Z2107,(R Z6698 u64 64),Z2107,Z2107⟩,⟨(R u124 (R Z3103 u108 108) 124),Z7576,(R u124 (R Z3103 u108 108) 124),(R u124 (R Z3103 u108 108) 124)⟩⟩,⟨⟨(R u44 Z585 44),(R (R Z4762 u8 8) u72 72),(R u44 Z585 44),(R u44 Z585 44)⟩,⟨Z1442,Z6046,Z1442,Z1442⟩,⟨(R u109 Z2326 109),Z6846,(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3467⟩,⟨⟨(R Z985 u84 84),(R (R Z4884 u8 8) u72 72),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R u93 Z1590 93),Z6278,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2553 113),Z7209,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3733⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3826,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1007,Z4959,Z1007,Z1007⟩,⟨(R Z1657 u80 80),(R (R Z6334 u16 16) u80 80),(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u113 Z2614 113),(R (R Z7299 u16 16) u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u1 Z200 1),(R Z4058 u84 84),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1196,(R Z5381 u84 84),Z1196,Z1196⟩,⟨Z1943,Z6504,Z1943,Z1943⟩,⟨(R u113 Z2934 113),(R (R Z7463 u16 16) u80 80),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z501,Z4475,Z501,Z501⟩,⟨Z1368,Z5724,Z1368,Z1368⟩,⟨(R Z2183 u108 108),Z6766,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3260,Z7644,Z3260,Z3260⟩⟩,⟨⟨(R Z719 u80 80),(R (R Z4806 u8 8) u72 72),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u93 Z1487 93),Z6114,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2411 109),(R (R Z6935 u16 16) u80 80),(R u109 Z2411 109),(R u109 Z2411 109)⟩,Z3538⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3861,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1107,Z5006,Z1107,Z1107⟩,⟨Z1753,Z6382,Z1753,Z1753⟩,⟨Z2731,Z7345,Z2731,Z2731⟩⟩,⟨⟨Z291,Z4119,Z291,Z291⟩,⟨Z1229,Z5468,Z1229,Z1229⟩,⟨Z1974,Z6556,Z1974,Z1974⟩,⟨Z3012,Z7489,Z3012,Z3012⟩⟩,⟨⟨(R u15 Z525 15),Z4619,(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1394,(R (R Z5972 u16 16) u80 80),Z1394,Z1394⟩,⟨(R u44 Z2244 44),(R (R Z6791 u16 16) u80 80),(R u44 Z2244 44),(R u44 Z2244 44)⟩,⟨Z3335,(R Z7729 u64 64),Z3335,Z3335⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4829 u8 8) u72 72),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1503 29),Z6182,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u49 Z2500 49),(R (R Z7078 u16 16) u80 80),(R u49 Z2500 49),(R u49 Z2500 49)⟩,Z3596⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3886,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1136,Z5096,Z1136,Z1136⟩,⟨(R (R u99 (R Z1817 u97 97) 99) u103 103),Z6420,(R (R u99 (R Z1817 u97 97) 99) u103 103),(R (R u99 (R Z1817 u97 97) 99) u103 103)⟩,⟨(R u56 Z2789 56),(R (R Z7409 u16 16) u80 80),(R u56 Z2789 56),(R u56 Z2789 56)⟩⟩,⟨⟨(R (R (R Z350 u72 72) u79 79) u103 103),(R Z4262 u84 84),(R (R (R Z350 u72 72) u79 79) u103 103),(R (R (R Z350 u72 72) u79 79) u103 103)⟩,⟨Z1311,Z5541,Z1311,Z1311⟩,⟨(R u56 Z2042 56),Z6658,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R u124 Z3080 124),Z7553,(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨(R Z563 u79 79),(R (R Z4745 u8 8) u72 72),(R Z563 u79 79),(R Z563 u79 79)⟩,⟨Z1416,Z6014,Z1416,Z1416⟩,⟨(R u109 Z2314 109),(R Z6817 u64 64),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3430,(R Z7811 u64 64),Z3430,Z3430⟩⟩,⟨⟨Z941,(R (R Z4854 u8 8) u72 72),Z941,Z941⟩,⟨(R u29 Z1555 29),Z6226,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2525 49),(R Z7187 u64 64),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3677⟩⟩,⟨⟨⟨Z157,(R (R Z4013 u8 8) u72 72),Z157,Z157⟩,⟨Z1164,(R Z5330 u84 84),Z1164,Z1164⟩,⟨(R u99 Z1851 99),Z6456,(R u99 Z1851 99),(R u99 Z1851 99)⟩,⟨(R u56 Z2844 56),(R (R Z7432 u16 16) u80 80),(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩,⟨⟨Z472,Z4366,Z472,Z472⟩,⟨Z1344,Z5653,Z1344,Z1344⟩,⟨(R u109 Z2121 109),(R Z6710 u64 64),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7587 u64 64),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z605,(R (R (R Z4785 u8 8) u72 72) u84 84),Z605,Z605⟩,⟨(R u124 Z1449 124),Z6058,(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R u45 Z2331 45),Z6859,(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3493⟩,⟨⟨Z991,(R (R Z4897 u8 8) u72 72),Z991,Z991⟩,⟨(R Z1627 u16 16),(R (R Z6294 u16 16) u80 80),(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u113 Z2557 113),Z7230,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3741⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3842,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u29 Z1044 29),Z4968,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z6344 u16 16) u80 80),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2628,(R (R (R Z7306 u16 16) u64 64) u80 80),Z2628,Z2628⟩⟩,⟨⟨(R u65 Z227 65),Z4066,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1200,Z5420,Z1200,Z1200⟩,⟨Z1954,Z6518,Z1954,Z1954⟩,⟨(R u62 Z2953 62),(R (R Z7475 u16 16) u80 80),(R u62 Z2953 62),(R u62 Z2953 62)⟩⟩,⟨⟨Z505,Z4494,Z505,Z505⟩,⟨Z1376,Z5738,Z1376,Z1376⟩,⟨Z2187,Z6773,Z2187,Z2187⟩,⟨(R u124 Z3297 124),Z7662,(R u124 Z3297 124),(R u124 Z3297 124)⟩⟩,⟨⟨(R u15 Z741 15),(R (R Z4813 u8 8) u72 72),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u93 Z1491 93),Z6130,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨Z2469,(R Z6958 u64 64),Z2469,Z2469⟩,Z3563⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3874,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1116,Z5023,Z1116,Z1116⟩,⟨(R Z1760 u97 97),Z6390,(R Z1760 u97 97),(R Z1760 u97 97)⟩,⟨(R u62 (R u56 Z2749 56) 62),(R Z7361 u64 64),(R u62 (R u56 Z2749 56) 62),(R u62 (R u56 Z2749 56) 62)⟩⟩,⟨⟨(R Z295 u72 72),Z4142,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨(R (R (R Z1252 u72 72) u84 84) u120 120),Z5493,(R (R (R Z1252 u72 72) u84 84) u120 120),(R (R (R Z1252 u72 72) u84 84) u120 120)⟩,⟨(R u39 Z1987 39),(R Z6566 u64 64),(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨(R u124 Z3026 124),(R Z7500 u64 64),(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨Z536,Z4691,Z536,Z536⟩,⟨Z1402,Z5980,Z1402,Z1402⟩,⟨(R u44 Z2251 44),Z6795,(R u44 Z2251 44),(R u44 Z2251 44)⟩,⟨Z3352,(R Z7747 u64 64),Z3352,Z3352⟩⟩,⟨⟨Z906,(R (R Z4837 u8 8) u72 72),Z906,Z906⟩,⟨(R u62 (R u29 Z1507 29) 62),Z6190,(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R u113 Z2508 113),Z7091,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3617⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R (R Z3986 u8 8) u72 72) u84 84),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1143,Z5120,Z1143,Z1143⟩,⟨Z1831,Z6432,Z1831,Z1831⟩,⟨(R u56 Z2796 56),(R (R Z7413 u16 16) u80 80),(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4275 u84 84),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1321,Z5558,Z1321,Z1321⟩,⟨(R (R Z2077 u103 103) u120 120),Z6668,(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,⟨(R u124 Z3087 124),(R Z7560 u64 64),(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨Z568,(R (R Z4753 u8 8) u72 72),Z568,Z568⟩,⟨Z1424,Z6022,Z1424,Z1424⟩,⟨(R u109 Z2318 109),Z6824,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3455,Z7834,Z3455,Z3455⟩⟩,⟨⟨Z957,(R (R Z4862 u8 8) u72 72),Z957,Z957⟩,⟨(R u29 (R u15 Z1565 15) 29),Z6242,(R u29 (R u15 Z1565 15) 29),(R u29 (R u15 Z1565 15) 29)⟩,⟨(R u49 Z2529 49),(R (R Z7192 u16 16) u80 80),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3706⟩⟩,⟨⟨⟨Z165,(R (R Z4023 u8 8) u72 72),Z165,Z165⟩,⟨Z1172,(R Z5340 u84 84),Z1172,Z1172⟩,⟨Z1860,Z6472,Z1860,Z1860⟩,⟨(R u56 Z2852 56),(R (R Z7438 u16 16) u80 80),(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨Z483,Z4381,Z483,Z483⟩,⟨Z1348,Z5665,Z1348,Z1348⟩,⟨(R u44 Z2139 44),Z6725,(R u44 Z2139 44),(R u44 Z2139 44)⟩,⟨(R (R u62 (R Z3182 u61 61) 62) u64 64),Z7610,(R (R u62 (R Z3182 u61 61) 62) u64 64),(R (R u62 (R Z3182 u61 61) 62) u64 64)⟩⟩,⟨⟨(R Z615 u108 108),(R (R (R Z4789 u8 8) u72 72) u84 84),(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R u124 Z1458 124),Z6078,(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u62 (R u45 Z2335 45) 62),Z6870,(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,Z3500⟩,⟨⟨Z995,Z4911,Z995,Z995⟩,⟨(R (R Z1631 u16 16) u64 64),(R (R Z6302 u16 16) u80 80),(R (R Z1631 u16 16) u64 64),(R (R Z1631 u16 16) u64 64)⟩,⟨(R u49 Z2576 49),Z7242,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3769,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1000,(R Z4942 u84 84),Z1000,Z1000⟩,⟨Z1645,(R (R Z6312 u16 16) u80 80),Z1645,Z1645⟩,⟨(R u49 Z2590 49),Z7278,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R (R Z188 u72 72) u84 84),(R (R Z4030 u8 8) u72 72),(R (R Z188 u72 72) u84 84),(R (R Z188 u72 72) u84 84)⟩,⟨Z1180,(R Z5352 u84 84),Z1180,Z1180⟩,⟨(R u109 Z1905 109),Z6484,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R (R u56 Z2864 56) u64 64),(R (R Z7445 u16 16) u80 80),(R (R u56 Z2864 56) u64 64),(R (R u56 Z2864 56) u64 64)⟩⟩,⟨⟨Z492,Z4418,Z492,Z492⟩,⟨Z1355,Z5692,Z1355,Z1355⟩,⟨Z2161,Z6748,Z2161,Z2161⟩,⟨(R (R (R Z3235 u47 47) u61 61) u64 64),(R Z7629 u64 64),(R (R (R Z3235 u47 47) u61 61) u64 64),(R (R (R Z3235 u47 47) u61 61) u64 64)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R (R Z4798 u8 8) u72 72) u84 84),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1473 29),Z6088,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2356 109),(R Z6880 u64 64),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3519⟩⟩,⟨⟨⟨Z35,Z3849,Z35,Z35⟩,⟨(R u93 Z1082 93),Z4991,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1735,Z6354,Z1735,Z1735⟩,⟨Z2681,Z7321,Z2681,Z2681⟩⟩,⟨⟨Z267,Z4083,Z267,Z267⟩,⟨Z1206,Z5442,Z1206,Z1206⟩,⟨Z1963,(R Z6530 u64 64),Z1963,Z1963⟩,⟨(R u124 Z2976 124),(R (R Z7481 u16 16) u80 80),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨Z510,Z4519,Z510,Z510⟩,⟨Z1384,Z5956,Z1384,Z1384⟩,⟨(R (R Z2215 u35 35) u47 47),(R (R Z6781 u16 16) u80 80),(R (R Z2215 u35 35) u47 47),(R (R Z2215 u35 35) u47 47)⟩,⟨Z3318,Z7692,Z3318,Z3318⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4819 u8 8) u72 72),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1496 93),Z6158,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R Z2485 u80 80),Z7010,(R Z2485 u80 80),(R Z2485 u80 80)⟩,Z3581⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3879,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1122,(R Z5078 u84 84),Z1122,Z1122⟩,⟨(R u99 Z1800 99),Z6402,(R u99 Z1800 99),(R u99 Z1800 99)⟩,⟨(R (R Z2781 u120 120) u126 126),(R (R Z7399 u16 16) u80 80),(R (R Z2781 u120 120) u126 126),(R (R Z2781 u120 120) u126 126)⟩⟩,⟨⟨Z300,Z4165,Z300,Z300⟩,⟨(R u93 Z1286 93),Z5522,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2030,Z6616,Z2030,Z2030⟩,⟨(R u124 Z3033 124),Z7516,(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨Z548,(R (R Z4737 u8 8) u72 72),Z548,Z548⟩,⟨Z1409,Z5990,Z1409,Z1409⟩,⟨(R (R u44 Z2265 44) u60 60),(R Z6805 u64 64),(R (R u44 Z2265 44) u60 60),(R (R u44 Z2265 44) u60 60)⟩,⟨Z3373,(R Z7767 u64 64),Z3373,Z3373⟩⟩,⟨⟨Z929,(R (R Z4843 u8 8) u72 72),Z929,Z929⟩,⟨(R u93 Z1528 93),Z6210,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2515 113),Z7114,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z3998 u8 8) u72 72),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1148,(R Z5314 u84 84),Z1148,Z1148⟩,⟨(R u44 Z1836 44),Z6442,(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨(R (R Z2834 u103 103) u120 120),(R (R Z7421 u16 16) u80 80),(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩⟩,⟨⟨(R u65 Z452 65),Z4318,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1329,Z5598,Z1329,Z1329⟩,⟨(R (R Z2082 u72 72) u120 120),Z6692,(R (R Z2082 u72 72) u120 120),(R (R Z2082 u72 72) u120 120)⟩,⟨(R u124 (R Z3099 u108 108) 124),Z7570,(R u124 (R Z3099 u108 108) 124),(R u124 (R Z3099 u108 108) 124)⟩⟩,⟨⟨Z579,(R (R Z4758 u8 8) u72 72),Z579,Z579⟩,⟨(R Z1437 u60 60),Z6034,(R Z1437 u60 60),(R Z1437 u60 60)⟩,⟨(R u109 Z2323 109),Z6840,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3463,(R Z7845 u64 64),Z3463,Z3463⟩⟩,⟨⟨Z980,(R (R Z4871 u8 8) u72 72),Z980,Z980⟩,⟨(R u93 Z1580 93),Z6262,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2550 113),(R (R Z7200 u16 16) u80 80),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3729⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3799,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1004,Z4955,Z1004,Z1004⟩,⟨Z1654,(R (R Z6328 u16 16) u80 80),Z1654,Z1654⟩,⟨(R u113 Z2605 113),(R (R Z7295 u16 16) u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R (R Z192 u72 72) u84 84),(R (R Z4047 u8 8) u72 72),(R (R Z192 u72 72) u84 84),(R (R Z192 u72 72) u84 84)⟩,⟨Z1187,(R Z5372 u84 84),Z1187,Z1187⟩,⟨Z1936,Z6494,Z1936,Z1936⟩,⟨(R u113 Z2921 113),(R (R Z7451 u16 16) u80 80),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z498,Z4450,Z498,Z498⟩,⟨Z1359,Z5711,Z1359,Z1359⟩,⟨Z2179,(R Z6763 u64 64),Z2179,Z2179⟩,⟨Z3246,Z7637,Z3246,Z3246⟩⟩,⟨⟨(R Z696 u13 13),(R (R Z4802 u8 8) u72 72),(R Z696 u13 13),(R Z696 u13 13)⟩,⟨(R u93 Z1484 93),Z6102,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2362 109),Z6912,(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3530⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3855,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1099,Z4996,Z1099,Z1099⟩,⟨Z1750,Z6362,Z1750,Z1750⟩,⟨(R u113 Z2714 113),Z7332,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z282,Z4098,Z282,Z282⟩,⟨(R u56 Z1214 56),Z5463,(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨Z1971,Z6548,Z1971,Z1971⟩,⟨Z2992,(R (R Z7486 u16 16) u80 80),Z2992,Z2992⟩⟩,⟨⟨(R u15 Z519 15),Z4585,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1390,Z5966,Z1390,Z1390⟩,⟨(R u99 Z2235 99),(R (R Z6787 u16 16) u80 80),(R u99 Z2235 99),(R u99 Z2235 99)⟩,⟨Z3326,Z7718,Z3326,Z3326⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4826 u8 8) u72 72),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1500,(R (R Z6176 u16 16) u80 80),Z1500,Z1500⟩,⟨(R u49 Z2492 49),(R (R Z7069 u16 16) u80 80),(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3589⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3883,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1133,Z5091,Z1133,Z1133⟩,⟨(R (R u99 (R Z1813 u97 97) 99) u103 103),Z6410,(R (R u99 (R Z1813 u97 97) 99) u103 103),(R (R u99 (R Z1813 u97 97) 99) u103 103)⟩,⟨(R Z2785 u126 126),(R (R Z7405 u16 16) u80 80),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨(R u39 (R u15 Z318 15) 39),Z4187,(R u39 (R u15 Z318 15) 39),(R u39 (R u15 Z318 15) 39)⟩,⟨Z1304,Z5532,Z1304,Z1304⟩,⟨(R u56 (R u39 Z2036 39) 56),(R Z6626 u64 64),(R u56 (R u39 Z2036 39) 56),(R u56 (R u39 Z2036 39) 56)⟩,⟨Z3044,Z7526,Z3044,Z3044⟩⟩,⟨⟨(R Z560 u79 79),(R (R Z4741 u8 8) u72 72),(R Z560 u79 79),(R Z560 u79 79)⟩,⟨Z1413,Z6006,Z1413,Z1413⟩,⟨(R u45 Z2299 45),Z6812,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3417,Z7806,Z3417,Z3417⟩⟩,⟨⟨(R Z933 u84 84),(R (R Z4850 u8 8) u72 72),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u93 Z1534 93),Z6220,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨Z2522,(R (R Z7173 u16 16) u80 80),Z2522,Z2522⟩,Z3641⟩⟩,⟨⟨⟨(R u99 (R u65 Z129 65) 99),(R (R Z4007 u8 8) u72 72),(R u99 (R u65 Z129 65) 99),(R u99 (R u65 Z129 65) 99)⟩,⟨Z1158,(R Z5320 u84 84),Z1158,Z1158⟩,⟨(R u99 Z1847 99),Z6450,(R u99 Z1847 99),(R u99 Z1847 99)⟩,⟨(R (R Z2838 u103 103) u120 120),(R (R Z7428 u16 16) u80 80),(R (R Z2838 u103 103) u120 120),(R (R Z2838 u103 103) u120 120)⟩⟩,⟨⟨Z465,Z4342,Z465,Z465⟩,⟨Z1336,Z5618,Z1336,Z1336⟩,⟨(R u109 Z2110 109),Z6702,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u124 (R Z3104 u108 108) 124),Z7580,(R u124 (R Z3104 u108 108) 124),(R u124 (R Z3104 u108 108) 124)⟩⟩,⟨⟨Z593,(R (R Z4763 u8 8) u72 72),Z593,Z593⟩,⟨(R u124 Z1443 124),Z6050,(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u109 Z2328 109),(R Z6847 u64 64),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3488⟩,⟨⟨(R Z986 u84 84),(R (R Z4888 u8 8) u72 72),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R u93 Z1592 93),Z6282,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2554 113),Z7215,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3735⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3827,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1008,Z4960,Z1008,Z1008⟩,⟨(R Z1658 u80 80),(R (R Z6336 u16 16) u80 80),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u113 (R u99 Z2615 99) 113),(R (R Z7301 u16 16) u80 80),(R u113 (R u99 Z2615 99) 113),(R u113 (R u99 Z2615 99) 113)⟩⟩,⟨⟨(R u1 Z206 1),Z4061,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1197,(R Z5383 u84 84),Z1197,Z1197⟩,⟨Z1945,Z6510,Z1945,Z1945⟩,⟨(R u113 Z2939 113),(R (R Z7464 u16 16) u80 80),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z502,Z4479,Z502,Z502⟩,⟨Z1369,Z5732,Z1369,Z1369⟩,⟨(R Z2184 u108 108),Z6768,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z3261,Z7646,Z3261,Z3261⟩⟩,⟨⟨(R Z720 u80 80),(R (R Z4807 u8 8) u72 72),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u93 Z1488 93),Z6118,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2420 109),(R (R Z6940 u16 16) u80 80),(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3540⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3866,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1108,Z5007,Z1108,Z1108⟩,⟨Z1755,Z6384,Z1755,Z1755⟩,⟨Z2734,Z7348,Z2734,Z2734⟩⟩,⟨⟨Z292,(R Z4126 u84 84),Z292,Z292⟩,⟨(R (R Z1249 u84 84) u120 120),Z5472,(R (R Z1249 u84 84) u120 120),(R (R Z1249 u84 84) u120 120)⟩,⟨Z1975,Z6558,Z1975,Z1975⟩,⟨Z3017,Z7490,Z3017,Z3017⟩⟩,⟨⟨(R u15 Z529 15),Z4649,(R u15 Z529 15),(R u15 Z529 15)⟩,⟨Z1395,Z5974,Z1395,Z1395⟩,⟨(R u44 Z2246 44),(R (R (R Z6792 u16 16) u64 64) u80 80),(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨Z3337,(R Z7731 u64 64),Z3337,Z3337⟩⟩,⟨⟨Z883,(R (R Z4831 u8 8) u72 72),Z883,Z883⟩,⟨(R u62 (R u29 Z1504 29) 62),Z6184,(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R u49 Z2505 49),(R (R Z7080 u16 16) u80 80),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3613⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z3974 u8 8) u72 72),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1137,Z5101,Z1137,Z1137⟩,⟨Z1818,Z6426,Z1818,Z1818⟩,⟨(R u56 Z2792 56),(R (R (R Z7410 u16 16) u64 64) u80 80),(R u56 Z2792 56),(R u56 Z2792 56)⟩⟩,⟨⟨(R (R (R Z351 u72 72) u79 79) u103 103),(R Z4263 u84 84),(R (R (R Z351 u72 72) u79 79) u103 103),(R (R (R Z351 u72 72) u79 79) u103 103)⟩,⟨Z1315,Z5542,Z1315,Z1315⟩,⟨(R u56 Z2044 56),Z6660,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u124 Z3082 124),Z7555,(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨(R Z564 u79 79),(R (R Z4746 u8 8) u72 72),(R Z564 u79 79),(R Z564 u79 79)⟩,⟨Z1418,Z6016,Z1418,Z1418⟩,⟨(R u109 Z2315 109),Z6818,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3451,(R Z7814 u64 64),Z3451,Z3451⟩⟩,⟨⟨Z943,(R (R Z4858 u8 8) u72 72),Z943,Z943⟩,⟨(R u29 (R u15 Z1556 15) 29),(R (R Z6234 u16 16) u80 80),(R u29 (R u15 Z1556 15) 29),(R u29 (R u15 Z1556 15) 29)⟩,⟨(R u49 Z2526 49),(R (R Z7189 u16 16) u80 80),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3682⟩⟩,⟨⟨⟨(R Z162 u8 8),(R (R Z4014 u8 8) u72 72),(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1167,(R Z5331 u84 84),Z1167,Z1167⟩,⟨(R u99 Z1854 99),Z6462,(R u99 Z1854 99),(R u99 Z1854 99)⟩,⟨(R u56 Z2846 56),(R (R (R Z7433 u16 16) u64 64) u80 80),(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨Z475,Z4370,Z475,Z475⟩,⟨Z1345,Z5656,Z1345,Z1345⟩,⟨(R u109 Z2122 109),(R Z6712 u64 64),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R (R u62 (R Z3179 u61 61) 62) u64 64),Z7592,(R (R u62 (R Z3179 u61 61) 62) u64 64),(R (R u62 (R Z3179 u61 61) 62) u64 64)⟩⟩,⟨⟨(R Z612 u80 80),(R (R (R Z4786 u8 8) u72 72) u84 84),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1451,Z6062,Z1451,Z1451⟩,⟨(R u62 (R u45 Z2332 45) 62),Z6861,(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,Z3495⟩,⟨⟨Z992,(R Z4905 u84 84),Z992,Z992⟩,⟨(R Z1628 u64 64),(R (R Z6296 u16 16) u80 80),(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u113 Z2558 113),Z7232,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3843,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1065,Z4970,Z1065,Z1065⟩,⟨Z1712,(R (R (R Z6346 u16 16) u64 64) u80 80),Z1712,Z1712⟩,⟨(R Z2652 u60 60),Z7307,(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨(R u65 Z233 65),Z4070,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1201,Z5424,Z1201,Z1201⟩,⟨Z1956,Z6520,Z1956,Z1956⟩,⟨(R u62 Z2964 62),(R (R Z7477 u16 16) u80 80),(R u62 Z2964 62),(R u62 Z2964 62)⟩⟩,⟨⟨Z506,Z4510,Z506,Z506⟩,⟨Z1380,Z5769,Z1380,Z1380⟩,⟨(R Z2188 u108 108),Z6774,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3300,Z7663,Z3300,Z3300⟩⟩,⟨⟨(R (R u15 (R Z745 u13 13) 15) u16 16),(R (R Z4814 u8 8) u72 72),(R (R u15 (R Z745 u13 13) 15) u16 16),(R (R u15 (R Z745 u13 13) 15) u16 16)⟩,⟨(R u93 Z1492 93),Z6138,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨Z2475,Z6965,Z2475,Z2475⟩,Z3566⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3875,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1117,Z5024,Z1117,Z1117⟩,⟨(R Z1761 u97 97),Z6392,(R Z1761 u97 97),(R Z1761 u97 97)⟩,⟨(R u56 Z2750 56),Z7371,(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨(R Z296 u72 72),Z4147,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R (R (R Z1253 u72 72) u84 84) u120 120),Z5498,(R (R (R Z1253 u72 72) u84 84) u120 120),(R (R (R Z1253 u72 72) u84 84) u120 120)⟩,⟨(R u39 Z1993 39),Z6606,(R u39 Z1993 39),(R u39 Z1993 39)⟩,⟨(R u124 Z3028 124),Z7501,(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨Z541,Z4706,Z541,Z541⟩,⟨Z1403,Z5982,Z1403,Z1403⟩,⟨(R u44 Z2253 44),Z6800,(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨Z3355,Z7754,Z3355,Z3355⟩⟩,⟨⟨Z907,(R (R Z4838 u8 8) u72 72),Z907,Z907⟩,⟨(R u29 Z1508 29),Z6192,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u113 Z2510 113),(R Z7094 u64 64),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3618⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z3989 u8 8) u72 72),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1144,Z5128,Z1144,Z1144⟩,⟨(R u44 Z1832 44),Z6434,(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R u56 (R u39 Z2797 39) 56),(R (R Z7415 u16 16) u80 80),(R u56 (R u39 Z2797 39) 56),(R u56 (R u39 Z2797 39) 56)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4286 u84 84),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1322,Z5576,Z1322,Z1322⟩,⟨(R (R Z2078 u72 72) u103 103),(R Z6670 u64 64),(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨(R u124 Z3089 124),(R Z7563 u64 64),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨(R u44 Z569 44),(R (R Z4754 u8 8) u72 72),(R u44 Z569 44),(R u44 Z569 44)⟩,⟨Z1425,Z6024,Z1425,Z1425⟩,⟨(R u109 Z2319 109),Z6831,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3456,(R Z7836 u64 64),Z3456,Z3456⟩⟩,⟨⟨Z959,(R (R Z4863 u8 8) u72 72),Z959,Z959⟩,⟨(R u29 Z1566 29),Z6246,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u49 Z2530 49),(R (R Z7194 u16 16) u80 80),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3710⟩⟩,⟨⟨⟨(R Z166 u8 8),(R (R Z4025 u8 8) u72 72),(R Z166 u8 8),(R Z166 u8 8)⟩,⟨Z1173,(R Z5341 u84 84),Z1173,Z1173⟩,⟨Z1863,Z6474,Z1863,Z1863⟩,⟨(R u56 Z2853 56),(R (R Z7439 u16 16) u80 80),(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩,⟨⟨Z486,Z4382,Z486,Z486⟩,⟨Z1349,Z5666,Z1349,Z1349⟩,⟨(R u44 Z2150 44),(R Z6730 u64 64),(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨(R u62 (R Z3183 u61 61) 62),Z7618,(R u62 (R Z3183 u61 61) 62),(R u62 (R Z3183 u61 61) 62)⟩⟩,⟨⟨(R (R Z616 u80 80) u108 108),(R (R (R Z4790 u8 8) u72 72) u84 84),(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨(R Z1460 u84 84),Z6080,(R Z1460 u84 84),(R Z1460 u84 84)⟩,⟨(R u45 Z2336 45),Z6872,(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3503⟩,⟨⟨Z996,(R Z4937 u84 84),Z996,Z996⟩,⟨(R (R Z1632 u16 16) u64 64),(R (R Z6304 u16 16) u80 80),(R (R Z1632 u16 16) u64 64),(R (R Z1632 u16 16) u64 64)⟩,⟨(R u49 Z2577 49),Z7246,(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3793,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1001,(R Z4947 u84 84),Z1001,Z1001⟩,⟨Z1647,(R (R Z6318 u16 16) u80 80),Z1647,Z1647⟩,⟨(R u113 Z2602 113),(R Z7282 u64 64),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R Z189 u72 72),(R (R Z4031 u8 8) u72 72),(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1181,(R Z5353 u84 84),Z1181,Z1181⟩,⟨(R u109 Z1906 109),Z6486,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R (R u56 Z2865 56) u64 64),(R (R Z7447 u16 16) u80 80),(R (R u56 Z2865 56) u64 64),(R (R u56 Z2865 56) u64 64)⟩⟩,⟨⟨Z495,Z4422,Z495,Z495⟩,⟨Z1356,Z5697,Z1356,Z1356⟩,⟨Z2170,(R (R Z6749 u16 16) u80 80),Z2170,Z2170⟩,⟨(R (R Z3237 u47 47) u61 61),(R Z7631 u64 64),(R (R Z3237 u47 47) u61 61),(R (R Z3237 u47 47) u61 61)⟩⟩,⟨⟨Z671,(R (R Z4799 u8 8) u72 72),Z671,Z671⟩,⟨(R u29 Z1474 29),Z6090,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2357 109),(R Z6882 u64 64),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3521⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3850,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u93 Z1083 93),Z4992,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1736,Z6356,Z1736,Z1736⟩,⟨(R u49 Z2682 49),Z7322,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R Z269 u8 8),Z4086,(R Z269 u8 8),(R Z269 u8 8)⟩,⟨(R u56 Z1208 56),Z5453,(R u56 Z1208 56),(R u56 Z1208 56)⟩,⟨Z1966,Z6538,Z1966,Z1966⟩,⟨(R u124 Z2986 124),(R (R (R Z7482 u16 16) u64 64) u80 80),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨Z511,Z4527,Z511,Z511⟩,⟨Z1385,Z5958,Z1385,Z1385⟩,⟨(R u99 Z2229 99),(R (R Z6782 u16 16) u80 80),(R u99 Z2229 99),(R u99 Z2229 99)⟩,⟨Z3319,(R Z7696 u64 64),Z3319,Z3319⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4820 u8 8) u72 72),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1497 93),Z6162,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R (R Z2486 u80 80) u108 108),Z7022,(R (R Z2486 u80 80) u108 108),(R (R Z2486 u80 80) u108 108)⟩,Z3582⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3880,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1124,(R Z5079 u84 84),Z1124,Z1124⟩,⟨(R u99 Z1801 99),Z6404,(R u99 Z1801 99),(R u99 Z1801 99)⟩,⟨(R (R Z2782 u120 120) u126 126),(R (R Z7400 u16 16) u80 80),(R (R Z2782 u120 120) u126 126),(R (R Z2782 u120 120) u126 126)⟩⟩,⟨⟨(R u15 Z314 15),Z4166,(R u15 Z314 15),(R u15 Z314 15)⟩,⟨(R u93 Z1287 93),Z5523,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u39 Z2032 39),Z6618,(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨(R u124 Z3034 124),Z7517,(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨Z554,(R (R Z4738 u8 8) u72 72),Z554,Z554⟩,⟨Z1410,Z5992,Z1410,Z1410⟩,⟨(R (R u44 Z2266 44) u60 60),Z6806,(R (R u44 Z2266 44) u60 60),(R (R u44 Z2266 44) u60 60)⟩,⟨Z3375,Z7803,Z3375,Z3375⟩⟩,⟨⟨(R Z930 u84 84),(R (R Z4844 u8 8) u72 72),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R u93 Z1529 93),Z6212,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u113 Z2517 113),Z7148,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3635⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4002 u8 8) u72 72),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1149,(R Z5316 u84 84),Z1149,Z1149⟩,⟨Z1837,Z6444,Z1837,Z1837⟩,⟨(R Z2835 u120 120),(R (R (R Z7422 u16 16) u64 64) u80 80),(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨Z455,Z4322,Z455,Z455⟩,⟨Z1330,Z5599,Z1330,Z1330⟩,⟨Z2083,Z6694,Z2083,Z2083⟩,⟨(R u124 (R Z3101 u108 108) 124),Z7572,(R u124 (R Z3101 u108 108) 124),(R u124 (R Z3101 u108 108) 124)⟩⟩,⟨⟨(R u44 Z580 44),(R (R Z4759 u8 8) u72 72),(R u44 Z580 44),(R u44 Z580 44)⟩,⟨(R Z1439 u60 60),Z6038,(R Z1439 u60 60),(R Z1439 u60 60)⟩,⟨(R u109 Z2324 109),Z6842,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3464,(R Z7847 u64 64),Z3464,Z3464⟩⟩,⟨⟨Z981,(R (R Z4875 u8 8) u72 72),Z981,Z981⟩,⟨(R u93 Z1581 93),Z6270,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2551 113),(R (R (R Z7201 u16 16) u64 64) u80 80),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3730⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3800,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1005,Z4956,Z1005,Z1005⟩,⟨(R Z1655 u80 80),(R (R Z6330 u16 16) u80 80),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2612 113),(R (R Z7296 u16 16) u80 80),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R (R Z193 u72 72) u84 84),Z4050,(R (R Z193 u72 72) u84 84),(R (R Z193 u72 72) u84 84)⟩,⟨Z1193,(R Z5375 u84 84),Z1193,Z1193⟩,⟨Z1937,Z6496,Z1937,Z1937⟩,⟨(R u113 Z2927 113),(R (R (R Z7452 u16 16) u64 64) u80 80),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z499,Z4466,Z499,Z499⟩,⟨Z1360,Z5716,Z1360,Z1360⟩,⟨Z2180,(R (R Z6764 u16 16) u80 80),Z2180,Z2180⟩,⟨Z3258,Z7638,Z3258,Z3258⟩⟩,⟨⟨Z714,(R (R Z4803 u8 8) u72 72),Z714,Z714⟩,⟨(R u93 Z1485 93),Z6106,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2364 109),Z6927,(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z3531⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3856,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1101,Z5003,Z1101,Z1101⟩,⟨Z1751,Z6364,Z1751,Z1751⟩,⟨(R u113 Z2719 113),Z7338,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z283,Z4099,Z283,Z283⟩,⟨(R u56 Z1216 56),Z5464,(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨Z1972,Z6552,Z1972,Z1972⟩,⟨(R Z2997 u126 126),(R (R (R Z7487 u16 16) u64 64) u80 80),(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨Z522,Z4587,Z522,Z522⟩,⟨Z1391,Z5968,Z1391,Z1391⟩,⟨(R Z2238 u108 108),(R (R Z6788 u16 16) u80 80),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3327,(R Z7722 u64 64),Z3327,Z3327⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4827 u8 8) u72 72),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1501 29),Z6178,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u49 Z2494 49),(R (R Z7070 u16 16) u80 80),(R u49 Z2494 49),(R u49 Z2494 49)⟩,Z3591⟩⟩,⟨⟨⟨Z88,Z3884,Z88,Z88⟩,⟨Z1134,Z5092,Z1134,Z1134⟩,⟨(R (R u99 (R Z1814 u97 97) 99) u103 103),Z6412,(R (R u99 (R Z1814 u97 97) 99) u103 103),(R (R u99 (R Z1814 u97 97) 99) u103 103)⟩,⟨(R (R Z2786 u120 120) u126 126),(R (R Z7406 u16 16) u80 80),(R (R Z2786 u120 120) u126 126),(R (R Z2786 u120 120) u126 126)⟩⟩,⟨⟨(R u39 (R u15 Z320 15) 39),(R Z4254 u84 84),(R u39 (R u15 Z320 15) 39),(R u39 (R u15 Z320 15) 39)⟩,⟨Z1307,Z5533,Z1307,Z1307⟩,⟨(R u56 (R u39 Z2038 39) 56),(R Z6628 u64 64),(R u56 (R u39 Z2038 39) 56),(R u56 (R u39 Z2038 39) 56)⟩,⟨Z3051,(R Z7530 u64 64),Z3051,Z3051⟩⟩,⟨⟨(R Z561 u79 79),(R (R Z4742 u8 8) u72 72),(R Z561 u79 79),(R Z561 u79 79)⟩,⟨Z1414,Z6008,Z1414,Z1414⟩,⟨(R (R (R u45 (R Z2312 u13 13) 45) u47 47) u61 61),Z6813,(R (R (R u45 (R Z2312 u13 13) 45) u47 47) u61 61),(R (R (R u45 (R Z2312 u13 13) 45) u47 47) u61 61)⟩,⟨Z3422,(R Z7807 u64 64),Z3422,Z3422⟩⟩,⟨⟨Z934,(R (R Z4852 u8 8) u72 72),Z934,Z934⟩,⟨Z1553,Z6222,Z1553,Z1553⟩,⟨(R u49 Z2523 49),Z7177,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3671⟩⟩,⟨⟨⟨(R u99 (R u65 Z130 65) 99),(R (R Z4009 u8 8) u72 72),(R u99 (R u65 Z130 65) 99),(R u99 (R u65 Z130 65) 99)⟩,⟨Z1160,(R Z5321 u84 84),Z1160,Z1160⟩,⟨(R u99 Z1848 99),Z6452,(R u99 Z1848 99),(R u99 Z1848 99)⟩,⟨(R u56 Z2841 56),(R (R Z7429 u16 16) u80 80),(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨Z466,Z4345,Z466,Z466⟩,⟨Z1341,Z5624,Z1341,Z1341⟩,⟨(R u109 Z2115 109),Z6704,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z7582,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z594,(R (R Z4767 u8 8) u72 72),Z594,Z594⟩,⟨Z1445,Z6054,Z1445,Z1445⟩,⟨Z2329,Z6857,Z2329,Z2329⟩,Z3489⟩,⟨⟨Z988,(R (R Z4889 u8 8) u72 72),Z988,Z988⟩,⟨(R u93 Z1594 93),Z6286,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2555 113),Z7216,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3738⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3829,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1009,Z4965,Z1009,Z1009⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z6340 u16 16) u80 80),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2616 113),(R (R Z7303 u16 16) u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u65 Z221 65),Z4062,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1198,(R Z5402 u84 84),Z1198,Z1198⟩,⟨Z1948,Z6512,Z1948,Z1948⟩,⟨Z2942,(R (R Z7466 u16 16) u80 80),Z2942,Z2942⟩⟩,⟨⟨Z503,Z4486,Z503,Z503⟩,⟨Z1370,Z5733,Z1370,Z1370⟩,⟨(R Z2185 u108 108),Z6769,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3263,Z7647,Z3263,Z3263⟩⟩,⟨⟨(R Z721 u80 80),(R (R Z4808 u8 8) u72 72),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u93 Z1489 93),Z6122,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2435,(R (R Z6941 u16 16) u80 80),Z2435,Z2435⟩,Z3542⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3868,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1111,Z5020,Z1111,Z1111⟩,⟨Z1756,Z6386,Z1756,Z1756⟩,⟨(R u62 (R u56 Z2736 56) 62),(R Z7352 u64 64),(R u62 (R u56 Z2736 56) 62),(R u62 (R u56 Z2736 56) 62)⟩⟩,⟨⟨Z293,Z4130,Z293,Z293⟩,⟨(R (R (R Z1250 u72 72) u84 84) u120 120),Z5474,(R (R (R Z1250 u72 72) u84 84) u120 120),(R (R (R Z1250 u72 72) u84 84) u120 120)⟩,⟨Z1976,Z6562,Z1976,Z1976⟩,⟨Z3018,Z7495,Z3018,Z3018⟩⟩,⟨⟨(R u15 Z530 15),Z4670,(R u15 Z530 15),(R u15 Z530 15)⟩,⟨Z1396,Z5976,Z1396,Z1396⟩,⟨(R u44 Z2247 44),Z6793,(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨Z3339,Z7742,Z3339,Z3339⟩⟩,⟨⟨Z894,(R (R Z4832 u8 8) u72 72),Z894,Z894⟩,⟨(R u29 Z1505 29),Z6186,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2506 113),(R (R (R Z7081 u16 16) u64 64) u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3614⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z3978 u8 8) u72 72),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1140,Z5105,Z1140,Z1140⟩,⟨(R u44 Z1829 44),Z6428,(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨(R u56 Z2794 56),(R (R Z7411 u16 16) u80 80),(R u56 Z2794 56),(R u56 Z2794 56)⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),(R Z4266 u84 84),(R (R Z352 u79 79) u103 103),(R (R Z352 u79 79) u103 103)⟩,⟨Z1316,Z5550,Z1316,Z1316⟩,⟨(R u56 Z2047 56),Z6664,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u124 Z3083 124),(R Z7556 u64 64),(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨Z565,(R (R Z4750 u8 8) u72 72),Z565,Z565⟩,⟨Z1419,Z6018,Z1419,Z1419⟩,⟨(R u109 Z2316 109),Z6821,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3452,(R Z7816 u64 64),Z3452,Z3452⟩⟩,⟨⟨Z945,(R (R Z4859 u8 8) u72 72),Z945,Z945⟩,⟨(R u29 Z1557 29),(R (R Z6236 u16 16) u80 80),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u49 Z2527 49),(R (R Z7190 u16 16) u80 80),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3684⟩⟩,⟨⟨⟨(R Z163 u8 8),(R (R Z4015 u8 8) u72 72),(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z1170,(R Z5334 u84 84),Z1170,Z1170⟩,⟨Z1856,Z6464,Z1856,Z1856⟩,⟨(R u56 Z2847 56),(R (R Z7434 u16 16) u80 80),(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨Z476,Z4374,Z476,Z476⟩,⟨Z1346,Z5662,Z1346,Z1346⟩,⟨(R Z2133 u97 97),Z6718,(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨(R (R u62 (R Z3180 u61 61) 62) u64 64),(R Z7596 u64 64),(R (R u62 (R Z3180 u61 61) 62) u64 64),(R (R u62 (R Z3180 u61 61) 62) u64 64)⟩⟩,⟨⟨(R (R Z613 u80 80) u108 108),(R (R (R Z4787 u8 8) u72 72) u84 84),(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨(R u124 Z1452 124),Z6070,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u45 Z2333 45),(R Z6862 u64 64),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3496⟩,⟨⟨Z993,Z4906,Z993,Z993⟩,⟨(R (R Z1629 u16 16) u64 64),(R (R Z6298 u16 16) u80 80),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨Z2574,Z7233,Z2574,Z2574⟩,Z3758⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3845,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u93 Z1070 93),Z4978,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1723,(R (R (R Z6348 u16 16) u64 64) u80 80),Z1723,Z1723⟩,⟨(R u124 Z2662 124),Z7314,(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨Z244,Z4074,Z244,Z244⟩,⟨Z1202,Z5432,Z1202,Z1202⟩,⟨Z1957,Z6522,Z1957,Z1957⟩,⟨(R u62 Z2965 62),(R (R (R Z7478 u16 16) u64 64) u80 80),(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩,⟨⟨Z507,Z4511,Z507,Z507⟩,⟨Z1381,Z5773,Z1381,Z1381⟩,⟨Z2189,(R Z6778 u64 64),Z2189,Z2189⟩,⟨(R u124 Z3309 124),Z7673,(R u124 Z3309 124),(R u124 Z3309 124)⟩⟩,⟨⟨(R (R (R u15 (R Z747 u13 13) 15) u16 16) u47 47),(R (R Z4815 u8 8) u72 72),(R (R (R u15 (R Z747 u13 13) 15) u16 16) u47 47),(R (R (R u15 (R Z747 u13 13) 15) u16 16) u47 47)⟩,⟨(R u93 Z1493 93),Z6146,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R Z2482 u108 108),Z6976,(R Z2482 u108 108),(R Z2482 u108 108)⟩,Z3568⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3876,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1118,Z5028,Z1118,Z1118⟩,⟨(R Z1762 u97 97),Z6394,(R Z1762 u97 97),(R Z1762 u97 97)⟩,⟨(R u62 Z2754 62),Z7383,(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩,⟨⟨(R Z297 u72 72),Z4151,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1254,Z5510,Z1254,Z1254⟩,⟨(R (R u39 (R Z1998 u35 35) 39) u47 47),Z6608,(R (R u39 (R Z1998 u35 35) 39) u47 47),(R (R u39 (R Z1998 u35 35) 39) u47 47)⟩,⟨(R u124 Z3029 124),Z7506,(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨Z542,(R (R Z4733 u8 8) u72 72),Z542,Z542⟩,⟨Z1406,Z5984,Z1406,Z1406⟩,⟨(R u44 Z2255 44),Z6801,(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨Z3357,(R Z7758 u64 64),Z3357,Z3357⟩⟩,⟨⟨Z908,(R (R Z4839 u8 8) u72 72),Z908,Z908⟩,⟨(R u62 (R u29 Z1509 29) 62),Z6194,(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R u113 Z2511 113),Z7095,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3619⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z3990 u8 8) u72 72),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1145,Z5150,Z1145,Z1145⟩,⟨(R u44 Z1833 44),Z6436,(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R u39 Z2807 39),(R (R Z7417 u16 16) u80 80),(R u39 Z2807 39),(R u39 Z2807 39)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4294 u84 84),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1323,Z5587,Z1323,Z1323⟩,⟨(R (R (R Z2079 u72 72) u103 103) u120 120),Z6676,(R (R (R Z2079 u72 72) u103 103) u120 120),(R (R (R Z2079 u72 72) u103 103) u120 120)⟩,⟨(R u124 Z3091 124),(R Z7565 u64 64),(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨Z573,(R (R Z4755 u8 8) u72 72),Z573,Z573⟩,⟨Z1427,(R Z6026 u64 64),Z1427,Z1427⟩,⟨(R u109 Z2320 109),Z6833,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3458,(R Z7839 u64 64),Z3458,Z3458⟩⟩,⟨⟨Z960,(R (R Z4867 u8 8) u72 72),Z960,Z960⟩,⟨(R u29 (R u15 Z1567 15) 29),Z6248,(R u29 (R u15 Z1567 15) 29),(R u29 (R u15 Z1567 15) 29)⟩,⟨(R u49 Z2531 49),(R (R Z7196 u16 16) u80 80),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3716⟩⟩,⟨⟨⟨(R Z167 u8 8),(R (R Z4026 u8 8) u72 72),(R Z167 u8 8),(R Z167 u8 8)⟩,⟨Z1174,(R Z5342 u84 84),Z1174,Z1174⟩,⟨(R Z1870 u108 108),Z6476,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u56 Z2856 56),(R (R Z7440 u16 16) u80 80),(R u56 Z2856 56),(R u56 Z2856 56)⟩⟩,⟨⟨Z488,Z4383,Z488,Z488⟩,⟨Z1350,Z5667,Z1350,Z1350⟩,⟨(R u44 Z2151 44),Z6735,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨Z3211,Z7621,Z3211,Z3211⟩⟩,⟨⟨(R (R Z617 u80 80) u108 108),(R (R (R Z4792 u8 8) u72 72) u84 84),(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨(R u29 Z1468 29),Z6082,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u62 (R u45 Z2337 45) 62),(R Z6873 u64 64),(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩,Z3505⟩,⟨⟨Z997,(R Z4939 u84 84),Z997,Z997⟩,⟨Z1637,(R (R Z6306 u16 16) u80 80),Z1637,Z1637⟩,⟨(R u49 Z2579 49),(R Z7247 u64 64),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3764⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31145 ok31145)
