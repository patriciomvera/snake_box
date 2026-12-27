import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1_R1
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
private def s18269 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 7084369463003828371480) (lf 57349) (lf 57349)) (lf 91277957943850287122169870) (lf 14027423944) (lf 3473695)) (node (node (lf 1155085) (lf 108860778528776) (lf 1155085) (lf 1155085)) (lf 9076653869361651826838) (lf 15101305045) (lf 3342711)) (node (node (lf 84023517546404981246148614) (lf 129754184122416) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (lf 8523341871) (lf 1908967) (lf 918820090991370268)) (node (node (lf 11745419399) (lf 135255903092846) (lf 11745419399) (lf 11745419399)) (lf 110514274869385) (lf 1103514964915290292) (lf 100067101294636))) (node (node (node (lf 7158066364012550996100) (lf 9371864809538799108124) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 11879702701) (lf 12544200348022960848916) (lf 3424565)) (node (node (lf 3154239495) (lf 90169483231246) (lf 3154239495) (lf 3154239495)) (lf 12416639129) (lf 15101305041) (lf 3506559)) (node (node (lf 31337759301641) (lf 1704016) (lf 31337759301641) (lf 31337759301641)) (lf 106115691389105) (lf 130307900154029) (lf 864786796906020910)) (node (lf 12416491657) (lf 15772246155) (lf 2023657) (lf 139649654702126))) (node (node (node (lf 2617319431) (lf 7084360467899201519662) (lf 2617319431) (lf 2617319431)) (lf 64325255864371) (lf 1540295949585891398) (lf 3408207)) (node (node (lf 29139004497941) (lf 114359142055956) (lf 29139004497941) (lf 29139004497941)) (lf 1548467) (lf 7047258181) (lf 12885426211)) (node (node (lf 120956816359564) (lf 8560226090190170095654) (lf 120956816359564) (lf 120956816359564)) (lf 112713432342661) (lf 1144045712696983726) (lf 918844288233209928)) (node (lf 15772000427) (lf 121510062301381) (lf 1720444884563640382) (lf 109964048269376))) (node (node (node (lf 1188963496369373188) (lf 9371864823832450269238) (lf 1188963496369373188) (lf 1188963496369373188)) (lf 9002857885867424759956) (lf 1810635) (lf 3514795)) (node (node (lf 99516339626117) (lf 114359276273686) (lf 99516339626117) (lf 99516339626117)) (lf 499741) (lf 7986815079) (lf 15033720928)) (node (node (lf 1351717) (lf 127556503011396) (lf 1351717) (lf 1351717)) (lf 1035937878814244998) (lf 16443662547) (lf 117657945423896)) (node (lf 130304007577741) (lf 7449665551) (lf 3514795) (lf 123159664394326)))) (node (node (node (node (lf 1138821) (lf 7822338305145354944536) (lf 1138821) (lf 1138821)) (lf 131403384938639) (lf 1728595) (lf 3195173)) (node (node (lf 112710479093899) (lf 108860778528776) (lf 112710479093899) (lf 112710479093899)) (lf 35737953558553) (lf 14832803997) (lf 3375485)) (node (node (lf 118207768879239) (lf 1507384) (lf 118207768879239) (lf 118207768879239)) (lf 17114341567) (lf 7449976939) (lf 1144000075715338268)) (node (lf 100617059360903) (lf 114912455598217) (lf 13798700558169410289718) (lf 116559775957036))) (node (node (node (lf 4630814725) (lf 7527082324569524437036) (lf 4630814725) (lf 4630814725)) (lf 105564995961004) (lf 117112149942421) (lf 3359035)) (node (node (lf 11678113930) (lf 114358739402766) (lf 11678113930) (lf 11678113930)) (lf 12416622745) (lf 1925349) (lf 10201096216)) (node (node (lf 101715094446217) (lf 1900648) (lf 101715094446217) (lf 101715094446217)) (lf 869299194305118384) (lf 1067481769849749676) (lf 963869282075697204)) (node (lf 15637880969) (lf 59928820162629) (lf 16443580601) (lf 112162266251316))) (node (node (node (lf 4765048839) (lf 7527091332868290822190) (lf 4765048839) (lf 4765048839)) (lf 64325255864357) (lf 135804116164759) (lf 3359063)) (node (node (lf 46732801187861) (lf 114359276273686) (lf 46732801187861) (lf 46732801187861)) (lf 1466539) (lf 15906709733) (lf 13422362691)) (node (node (lf 19193315342) (lf 8707755012281399296048) (lf 19193315342) (lf 19193315342)) (lf 8412670172896167502018) (lf 7449976937) (lf 954875284275494988)) (node (lf 1417261) (lf 130306960629957) (lf 1148553160883421374) (lf 123158187999296))) (node (node (node (lf 13490004103) (lf 7896125303430559924288) (lf 13490004103) (lf 13490004103)) (lf 31339772698647) (lf 122060556353738) (lf 3260771)) (node (node (lf 7822122132367603810436) (lf 108862657576996) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 12685058221) (lf 7986798631) (lf 17046986878)) (node (node (lf 15369347237) (lf 114362497499206) (lf 15369347237) (lf 15369347237)) (lf 44535120453701) (lf 1108019665060905138) (lf 95667980976156)) (node (lf 8707655931444491223180) (lf 1712209) (lf 3293449) (lf 6715317487938654404632)))) (node (node (node (node (lf 1138823) (lf 7084324429206577840156) (lf 1138823) (lf 1138823)) (lf 8781505959783715651726) (lf 14295916691) (lf 3162411)) (node (node (lf 112711552835717) (lf 130851011411976) (lf 112711552835717) (lf 112711552835717)) (lf 12416639157) (lf 17114603743) (lf 3473789)) (node (node (lf 819738705199775878) (lf 1605700) (lf 819738705199775878) (lf 819738705199775878)) (lf 1144019871287656622) (lf 16040943787) (lf 819749701120606252)) (node (lf 12416508069) (lf 1044945627757707400) (lf 17114783927) (lf 98967723868206))) (node (node (node (lf 13221568645) (lf 9371765739143089799212) (lf 13221568645) (lf 13221568645)) (lf 12148170899) (lf 1098999269653364932) (lf 3375425)) (node (node (lf 12013707411) (lf 8781388847497343172622) (lf 12013707411) (lf 12013707411)) (lf 1581241) (lf 1925351) (lf 11543085091)) (node (node (lf 101165338640520) (lf 2015350) (lf 101165338640520) (lf 101165338640520)) (lf 680003) (lf 7449927727) (lf 918834384642531382)) (node (lf 1044936279761125512) (lf 100344827939109294114947140) (lf 208914994790460) (lf 139650057355316))) (node (node (node (lf 13355786375) (lf 9371864819434403758126) (lf 13355786375) (lf 13355786375)) (lf 99517816152213) (lf 1108007568553951382) (lf 3440987)) (node (node (lf 117108257235091) (lf 8707655918795945803798) (lf 117108257235091) (lf 117108257235091)) (lf 4362575917) (lf 16443613413) (lf 13691805772)) (node (node (lf 303139) (lf 8560181064089500958776) (lf 303139) (lf 303139)) (lf 8412670172895966150788) (lf 7449944113) (lf 85772107743256)) (node (lf 26941055082509) (lf 8707800064226900869260) (lf 1843393) (lf 139651399532616))) (node (node (node (lf 900803497552822404) (lf 9371909871923351961676) (lf 900803497552822404) (lf 900803497552822404)) (lf 65424633159703) (lf 794717) (lf 3285391)) (node (node (lf 7822230220957885309060) (lf 130852890460196) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 1564735) (lf 16040911047) (lf 774702701744513048)) (node (node (lf 125906229436549) (lf 8781695123058330501190) (lf 125906229436549) (lf 125906229436549)) (lf 44535120453641) (lf 7852433461) (lf 109961632350236)) (node (lf 1433647) (lf 6510223433) (lf 3375389) (lf 7084324427007554584600)))) (node (node (node (node (lf 1204363) (lf 9371765730346996776988) (lf 1204363) (lf 1204363)) (lf 35737416622125) (lf 1744981) (lf 3359023)) (node (node (lf 918828891447050372) (lf 107761535320076) (lf 918828891447050372) (lf 918828891447050372)) (lf 106115288719513) (lf 23623114844) (lf 3383707)) (node (node (lf 963870385950048390) (lf 1622086) (lf 963870385950048390) (lf 963870385950048390)) (lf 1441187619047702584) (lf 893005) (lf 1008900885470511148)) (node (lf 15637880999) (lf 630859) (lf 140204310192311) (lf 112161863598126))) (node (node (node (lf 11074183301) (lf 7822338316140471222316) (lf 11074183301) (lf 11074183301)) (lf 16308920467) (lf 9003002017000365523092) (lf 3522881)) (node (node (lf 14161436819) (lf 101165002326036) (lf 14161436819) (lf 14161436819)) (lf 499755) (lf 1990891) (lf 13087653934)) (node (node (lf 1279072875734867988) (lf 107763280150566) (lf 1279072875734867988) (lf 1279072875734867988)) (lf 1728707) (lf 8523735087) (lf 918839882200670272)) (node (lf 3154485291) (lf 114912724082885) (lf 2089087) (lf 116560447045686))) (node (node (node (lf 11208417415) (lf 7379562420672666271798) (lf 11208417415) (lf 11208417415)) (lf 134702859460757) (lf 680011) (lf 3318163)) (node (node (lf 99516339658901) (lf 108861718052886) (lf 99516339658901) (lf 99516339658901)) (lf 4094074909) (lf 16443547813) (lf 14362001443)) (node (node (lf 1351843) (lf 9003074058645175894072) (lf 1351843) (lf 1351843)) (lf 118210990497927) (lf 7315529777) (lf 100065759117336)) (node (lf 90671650296583557193433100) (lf 7449747527) (lf 3260675) (lf 139651667968076))) (node (node (node (lf 11476770955) (lf 8559964864919107715080) (lf 11476770955) (lf 11476770955)) (lf 7010591510958326464662) (lf 6241820701) (lf 3277173)) (node (node (lf 5838659603) (lf 130853024677926) (lf 5838659603) (lf 5838659603)) (lf 8523358271) (lf 9076870068535266164902) (lf 1144003925751349272)) (node (node (lf 10847144912193109418018) (lf 130855843250256) (lf 10847144912193109418018) (lf 10847144912193109418018)) (lf 57729259970569) (lf 16443547861) (lf 123155772080156)) (node (lf 61026184060943) (lf 6510223437) (lf 3522845) (lf 9371720692151699734552))))) (node (node (node (node (node (lf 286739) (lf 7527091320773662916632) (lf 286739) (lf 286739)) (lf 91277957943850287122137102) (lf 15034097868) (lf 3490079)) (node (node (lf 42334217805837) (lf 1114120) (lf 42334217805837) (lf 42334217805837)) (lf 9076653868811560468630) (lf 15101305037) (lf 3449251)) (node (node (lf 100615582834835) (lf 130853695766576) (lf 100615582834835) (lf 100615582834835)) (lf 1040447) (lf 15638241481) (lf 918841536836894748)) (node (lf 15503581351) (lf 128107132035271) (lf 2023543) (lf 105564659515436))) (node (node (node (lf 872488965) (lf 7084333445201925619756) (lf 872488965) (lf 872488965)) (lf 106114751783085) (lf 12544308438262509879316) (lf 3359031)) (node (node (lf 122887) (lf 91268994875406) (lf 122887) (lf 122887)) (lf 12953526453) (lf 123709958095056) (lf 3539327)) (node (node (lf 31337759285257) (lf 127557308317776) (lf 31337759285257) (lf 31337759285257)) (lf 12953575601) (lf 130307497500845) (lf 1008901984982138926)) (node (lf 15637717129) (lf 1053954476615417994) (lf 2023609) (lf 100067638165556))) (node (node (node (lf 1543626759) (lf 7527082325669036064814) (lf 1543626759) (lf 1543626759)) (lf 64324987412517) (lf 1540278906820018198) (lf 3457359)) (node (node (lf 46731190542357) (lf 9003074038853966594068) (lf 46731190542357) (lf 46731190542357)) (lf 1548459) (lf 7047258149) (lf 12886237248)) (node (node (lf 120958896808084) (lf 130853024677926) (lf 120958896808084) (lf 120958896808084)) (lf 117111478853765) (lf 131407344877742) (lf 954873085252239432)) (node (lf 11745452171) (lf 130306155323589) (lf 17114783983) (lf 112163071557696))) (node (node (node (lf 1188989884648439812) (lf 9371900852629469298742) (lf 1188989884648439812) (lf 1188989884648439812)) (lf 9002839869819446395028) (lf 1827027) (lf 3539297)) (node (node (lf 117108525670533) (lf 127553416003606) (lf 117108525670533) (lf 117108525670533)) (lf 12953559221) (lf 7986864231) (lf 15033172035)) (node (node (lf 10773348927598900822020) (lf 129755526299716) (lf 10773348927598900822020) (lf 10773348927598900822020)) (lf 8486466154191170060422) (lf 16577880275) (lf 123155503644696)) (node (lf 130303739076749) (lf 1504262754050588742) (lf 3547567) (lf 139652339056726)))) (node (node (node (node (lf 1204357) (lf 7896125281440327368728) (lf 1204357) (lf 1204357)) (lf 7010555477762724118670) (lf 5839167571) (lf 3162407)) (node (node (lf 112711552835723) (lf 114358336749576) (lf 112711552835723) (lf 112711552835723)) (lf 35737953542169) (lf 14832738461) (lf 3391869)) (node (node (lf 118209782161559) (lf 129754720993336) (lf 118209782161559) (lf 118209782161559)) (lf 12819292335) (lf 16040960235) (lf 783720904101576748)) (node (lf 127005875364007) (lf 128106595131529) (lf 16577880279) (lf 117659287601196))) (node (node (node (lf 9463472261) (lf 7084369473998944649260) (lf 9463472261) (lf 9463472261)) (lf 1466419) (lf 134705007206597) (lf 3391803)) (node (node (lf 11678113926) (lf 1163278) (lf 11678113926) (lf 11678113926)) (lf 1515701) (lf 1990885) (lf 10940022812)) (node (node (lf 84122707067016) (lf 1933420) (lf 84122707067016) (lf 84122707067016)) (lf 565315) (lf 130307833036972) (lf 1008905283517022260)) (node (lf 828759099600830600) (lf 44535388872717) (lf 1908921) (lf 116560312827956))) (node (node (node (lf 9597689991) (lf 9371765740242601426990) (lf 9597689991) (lf 9597689991)) (lf 64325255864341) (lf 135804116066455) (lf 3424599)) (node (node (lf 83418980840614172431630340) (lf 1228822) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (lf 104466222563498) (lf 16443580645) (lf 13690830883)) (node (node (lf 19193643030) (lf 8781541988576371720240) (lf 19193643030) (lf 19193643030)) (lf 7822338331541218279556) (lf 7449976913) (lf 1008922875703066708)) (node (lf 59926672416811) (lf 130305886822541) (lf 2089185) (lf 139650862661696))) (node (node (node (lf 10268778629) (lf 9371864829330008408128) (lf 10268778629) (lf 10268778629)) (lf 65424767508519) (lf 1810525) (lf 3178857)) (node (node (lf 7822230220957885309074) (lf 114360215797796) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 12685058205) (lf 15638257863) (lf 17046683715)) (node (node (lf 15369412773) (lf 127556637229126) (lf 15369412773) (lf 15369412773)) (lf 57729259987013) (lf 2007157) (lf 98966515908636)) (node (lf 8707709976289488486540) (lf 5436448841) (lf 3178765) (lf 7084252369413516525592)))) (node (node (node (node (lf 1204359) (lf 7895981168451274506268) (lf 1204359) (lf 1204359)) (lf 8781505959783715618958) (lf 16309215443) (lf 3375405)) (node (node (lf 112711552966797) (lf 135249057988616) (lf 112711552966797) (lf 112711552966797)) (lf 101717107974297) (lf 17114587351) (lf 3506557)) (node (node (lf 963853893275631750) (lf 127556503011396) (lf 963853893275631750) (lf 963853893275631750)) (lf 1581121) (lf 1071986469458493610) (lf 864785697394393132)) (node (lf 11208532105) (lf 1044949476249747592) (lf 16577781943) (lf 100067235512366))) (node (node (node (lf 10000375941) (lf 7822284272944942678060) (lf 10000375941) (lf 10000375941)) (lf 16308936883) (lf 990909030104334484) (lf 3408193)) (node (node (lf 14161191059) (lf 8781442890692871716878) (lf 14161191059) (lf 14161191059)) (lf 12953526425) (lf 1990887) (lf 11544059948)) (node (node (lf 101165338624136) (lf 129757942218856) (lf 101165338624136) (lf 101165338624136)) (lf 1614019) (lf 1040495) (lf 1008906383028650038)) (node (lf 1044936280432230536) (lf 100344827885064449117683724) (lf 208914994659388) (lf 105565330604086))) (node (node (node (lf 10134610055) (lf 7527136372163099492404) (lf 10134610055) (lf 10134610055)) (lf 134702322573461) (lf 1108003719927611542) (lf 3473755)) (node (node (lf 99516339626131) (lf 101165136543766) (lf 99516339626131) (lf 99516339626131)) (lf 4362575901) (lf 15906676933) (lf 14228414548)) (node (node (lf 319523) (lf 8707755016679445807160) (lf 319523) (lf 319523)) (lf 1630279) (lf 7449747505) (lf 94568200896536)) (node (lf 59926672416805) (lf 8707854109071898132620) (lf 17047486656) (lf 116561923440716))) (node (node (node (lf 1006739467) (lf 81372987424776) (lf 1006739467) (lf 1006739467)) (lf 93694038668630720082395158) (lf 6510321693) (lf 3375473)) (node (node (lf 1237015) (lf 96768163708966) (lf 1237015) (lf 1237015)) (lf 4362592311) (lf 16040911015) (lf 918817891968114712)) (node (node (lf 8412526040113556504708) (lf 8781713137456840015942) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 57729259986953) (lf 13724904574675183108148) (lf 112160655638556)) (node (lf 26941189349391) (lf 663625) (lf 3391773) (lf 7527046284777389129752)))) (node (node (node (node (lf 1335435) (lf 7896071240443822080028) (lf 1335435) (lf 1335435)) (lf 3288719405) (lf 46734814781461) (lf 3408175)) (node (node (lf 1171471) (lf 114358605185036) (lf 1171471) (lf 1171471)) (lf 12953526455) (lf 193520556802128) (lf 3408255)) (node (node (lf 1253401) (lf 127556637229126) (lf 1253401) (lf 1253401)) (lf 1441187619047702576) (lf 892973) (lf 1144008874291871788)) (node (lf 15637733513) (lf 614411) (lf 9372058511608756486326) (lf 116559910174766))) (node (node (node (lf 13221666949) (lf 9371864818334892130348) (lf 13221666949) (lf 13221666949)) (lf 8929043885775664726162) (lf 1098999269653250196) (lf 3547567)) (node (node (lf 945853788350218387) (lf 1212436) (lf 945853788350218387) (lf 945853788350218387)) (lf 516139) (lf 1925315) (lf 12080930868)) (node (node (lf 1279072875734867980) (lf 8560181054193896308774) (lf 1279072875734867980) (lf 1279072875734867980)) (lf 1613893) (lf 140203773485231) (lf 954868679756505152)) (node (lf 90068884478223274941366282) (lf 130306155323595) (lf 210015244697710) (lf 117659958689846))) (node (node (node (lf 13355901063) (lf 7527136373262611120182) (lf 13355901063) (lf 13355901063)) (lf 134702322458773) (lf 190221686292554) (lf 3375457)) (node (node (lf 117108525703317) (lf 8560181045397803286550) (lf 117108525703317) (lf 117108525703317)) (lf 499765) (lf 15369543845) (lf 14362632278)) (node (node (lf 1368227) (lf 108864805060676) (lf 1368227) (lf 1368227)) (lf 127008023044231) (lf 7047094321) (lf 105563317338136)) (node (lf 90673421238059478307651620) (lf 5436399631) (lf 3416479) (lf 117661971955796))) (node (node (node (lf 13624254603) (lf 8707538817509052563464) (lf 13624254603) (lf 13624254603)) (lf 9076653869361651925158) (lf 761933) (lf 3162487)) (node (node (lf 3691175943) (lf 114361021104176) (lf 3691175943) (lf 3691175943)) (lf 516151) (lf 7047274569) (lf 1143997876692082712)) (node (node (lf 10847144907794593103878) (lf 8781695128555888640080) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 57729796874249) (lf 16443547829) (lf 139648446742556)) (node (lf 61026049777679) (lf 6510223433) (lf 3359007) (lf 7084333434206809341976))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 7822239225953552613400) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 97318524510375) (lf 15034097864) (lf 3522847)) (node (node (lf 9887797121270128132100) (lf 127552476479496) (lf 9887797121270128132100) (lf 9887797121270128132100)) (lf 1515577) (lf 15101304989) (lf 3187075)) (node (node (lf 118207768879251) (lf 134152230699056) (lf 118207768879251) (lf 118207768879251)) (lf 12953575607) (lf 1908965) (lf 954848888547205148)) (node (lf 12282290311) (lf 114912455614601) (lf 69826975162423) (lf 109962706092076))) (node (node (node (lf 4630585349) (lf 9371729710346070769708) (lf 4630585349) (lf 4630585349)) (lf 12953460911) (lf 102762974726246480931749908) (lf 3424567)) (node (node (lf 385039) (lf 96766553096206) (lf 385039) (lf 385039)) (lf 106115288703129) (lf 106994141370981130044981282) (lf 10200834072)) (node (node (lf 84122774184073) (lf 129756331606096) (lf 84122774184073) (lf 84122774184073)) (lf 106115557171377) (lf 130307833233612) (lf 1144009973803499566)) (node (lf 12416589961) (lf 1679437) (lf 2007273) (lf 105565196386356))) (node (node (node (lf 2617368583) (lf 9371756733043346669614) (lf 2617368583) (lf 2617368583)) (lf 64324987412501) (lf 1540295949585891350) (lf 3539279)) (node (node (lf 46732801155093) (lf 96767089967126) (lf 46732801155093) (lf 46732801155093)) (lf 1564851) (lf 7852630117) (lf 12885450816)) (node (node (lf 120958896808076) (lf 101166881374256) (lf 120958896808076) (lf 120958896808076)) (lf 125908377247941) (lf 139654017663150) (lf 1008916280780783688)) (node (lf 15772016811) (lf 114912724033677) (lf 17114718431) (lf 116561118134336))) (node (node (node (lf 10268778631) (lf 7896107289032050409536) (lf 10268778631) (lf 10268778631)) (lf 9002857885867424645268) (lf 1827019) (lf 3162467)) (node (node (lf 117110136348821) (lf 96768029491236) (lf 117110136348821) (lf 117110136348821)) (lf 12953559213) (lf 7449927719) (lf 15033983072)) (node (node (lf 12148121765) (lf 130855037943876) (lf 12148121765) (lf 12148121765)) (lf 1035945575395639430) (lf 16577880243) (lf 139648178307096)) (node (lf 6936768500368374268044) (lf 1504262754050588686) (lf 3383707) (lf 139653010145376)))) (node (node (node (node (lf 1335429) (lf 9371864807339775852568) (lf 1335429) (lf 1335429)) (lf 8781505959783715651750) (lf 14430150867) (lf 3260711)) (node (node (lf 95118293049477) (lf 8560226073697495678984) (lf 95118293049477) (lf 95118293049477)) (lf 1405154423445291032) (lf 1008927826794610844) (lf 3416479)) (node (node (lf 118209782145171) (lf 108864805060676) (lf 118209782145171) (lf 118209782145171)) (lf 17114325175) (lf 15906726091) (lf 810742501865848876)) (node (lf 8486322024707295297670) (lf 1044949476249747652) (lf 16577880247) (lf 123156845821996))) (node (node (node (lf 10000343173) (lf 7822239236948668891180) (lf 10000343173) (lf 10000343173)) (lf 3691421747) (lf 121510330671253) (lf 3522875)) (node (node (lf 1543675923) (lf 130851414065166) (lf 1543675923) (lf 1543675923)) (lf 12416622745) (lf 1876163) (lf 10469531676)) (node (node (lf 101165338640532) (lf 1949806) (lf 101165338640532) (lf 101165338640532)) (lf 581699) (lf 130307430383788) (lf 1144013272338382900)) (node (lf 1044936280432230564) (lf 59928820162573) (lf 135256306679992) (lf 117659824472116))) (node (node (node (lf 10134560903) (lf 7527136368864564609070) (lf 10134560903) (lf 10134560903)) (lf 64324987297813) (lf 1108007568553951430) (lf 3359067)) (node (node (lf 86321931657363) (lf 127553416003606) (lf 86321931657363) (lf 86321931657363)) (lf 1548349) (lf 15638241477) (lf 13691543628)) (node (node (lf 19193643022) (lf 8781713125362212110384) (lf 19193643022) (lf 19193643022)) (lf 8412634141899923931268) (lf 7449976881) (lf 1144031961552699459)) (node (lf 24741897609229) (lf 8707854109071898132676) (lf 2089153) (lf 112163608428616))) (node (node (node (lf 110511187370117) (lf 7896161332227578953792) (lf 110511187370117) (lf 110511187370117)) (lf 65424767508503) (lf 6510321749) (lf 3211625)) (node (node (lf 7822230218758660702340) (lf 1343524) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 12684992669) (lf 15638257831) (lf 17047249022)) (node (node (lf 99517413499013) (lf 130855172161606) (lf 99517413499013) (lf 99517413499013)) (lf 40136939708425) (lf 7852679221) (lf 100066027552796)) (node (lf 8707709974640019669132) (lf 6510223437) (lf 3277077) (lf 7895909108658213191704)))) (node (node (node (node (lf 1335431) (lf 9371720694350722990108) (lf 1335431) (lf 1335431)) (lf 8781505959233624260750) (lf 14430134419) (lf 3391789)) (node (node (lf 774704907278172292) (lf 90169349013516) (lf 774704907278172292) (lf 774704907278172292)) (lf 12416639157) (lf 1843297) (lf 3539325)) (node (node (lf 963870386017198226) (lf 129755526299716) (lf 963870386017198226) (lf 963870386017198226)) (lf 11806208975238779568176) (lf 1941613) (lf 918841537910636588)) (node (lf 11879637129) (lf 1044949476249731208) (lf 16577650871) (lf 105564793733166))) (node (node (node (lf 11074117765) (lf 7896071249239915102252) (lf 11074117765) (lf 11074117765)) (lf 12282388627) (lf 1098999269653364884) (lf 3473729)) (node (node (lf 12013723795) (lf 130851414065166) (lf 12013723795) (lf 12013723795)) (lf 1515673) (lf 1892547) (lf 13087637548)) (node (node (lf 1286173) (lf 130857453863016) (lf 1286173) (lf 1286173)) (lf 1630403) (lf 8523735087) (lf 1144014371850010678)) (node (lf 1044936280432214152) (lf 100344827939109294114947084) (lf 208914457788476) (lf 109963377180726))) (node (node (node (lf 11208351879) (lf 7896125296833490157620) (lf 11208351879) (lf 11208351879)) (lf 134702591025301) (lf 1108007568553853078) (lf 3490139)) (node (node (lf 117108525670547) (lf 107762206408726) (lf 117108525670547) (lf 117108525670547)) (lf 532541) (lf 15906676901) (lf 14227767363)) (node (node (lf 352291) (lf 8781541992974418231352) (lf 352291) (lf 352291)) (lf 5839069255) (lf 7315726417) (lf 95667712540696)) (node (lf 59926672416781) (lf 8707854107422429315212) (lf 3162371) (lf 117661435084876))) (node (node (node (lf 2885787659) (lf 6493929528659879837704) (lf 2885787659) (lf 2885787659)) (lf 93696104730989123407855638) (lf 6241820749) (lf 3408241)) (node (node (lf 3691192343) (lf 108862791794726) (lf 3691192343) (lf 3691192343)) (lf 4362592303) (lf 16577781959) (lf 954852741401444376)) (node (node (lf 1368103) (lf 127557308317776) (lf 1368103) (lf 1368103)) (lf 57729796874309) (lf 16443662517) (lf 116558702215196)) (node (lf 26941189316623) (lf 794705) (lf 3473693) (lf 7822194189957278826520)))) (node (node (node (node (lf 1597579) (lf 9371810766343270563868) (lf 1597579) (lf 1597579)) (lf 4362477615) (lf 64327135043605) (lf 3457327)) (node (node (lf 3154239499) (lf 129751768203276) (lf 3154239499) (lf 3154239499)) (lf 12416639129) (lf 23623114832) (lf 3441023)) (node (node (lf 13745439023113) (lf 130855172161606) (lf 13745439023113) (lf 13745439023113)) (lf 1441187619047669808) (lf 7315497005) (lf 810743601377476654)) (node (lf 11879620745) (lf 15772262603) (lf 2023669) (lf 117659421818926))) (node (node (node (lf 13221798021) (lf 7896161321232462676012) (lf 13221798021) (lf 13221798021)) (lf 1482805) (lf 1761367) (lf 3375437)) (node (node (lf 1220629) (lf 8707601874500905631764) (lf 1220629) (lf 1220629)) (lf 1414164371881738282) (lf 1925283) (lf 12080144436)) (node (node (lf 10478164998020038557708) (lf 8707755006783841157158) (lf 10478164998020038557708) (lf 10478164998020038557708)) (lf 46734412161093) (lf 140203773452463) (lf 963875879145463872)) (node (lf 11745468587) (lf 114912724082829) (lf 210015244697662) (lf 123157516910646))) (node (node (node (lf 13356032135) (lf 7822284278442500816950) (lf 13356032135) (lf 13356032135)) (lf 6936804533563976614036) (lf 1827037) (lf 3408225)) (node (node (lf 117108257235077) (lf 8707754997987748134934) (lf 117108257235077) (lf 117108257235077)) (lf 4094009373) (lf 9003074085041038983332) (lf 14362001475)) (node (node (lf 1400995) (lf 114362363281476) (lf 1400995) (lf 1400995)) (lf 1035945575462789314) (lf 1657385143260282928) (lf 112160387203096)) (node (lf 90673421238059478307651596) (lf 7449747471) (lf 3449251) (lf 123159530176596))) (node (node (node (lf 13624270987) (lf 101164197019656) (lf 13624270987) (lf 13624270987)) (lf 9076653869361651925142) (lf 6241755165) (lf 3211639)) (node (node (lf 5838659591) (lf 1441840) (lf 5838659591) (lf 5838659591)) (lf 8523341879) (lf 1621353597059760200) (lf 774708756574732316)) (node (node (lf 10847144912192639614982) (lf 129757942218856) (lf 10847144912192639614982) (lf 10847144912192639614982)) (lf 114912455614661) (lf 16443416757) (lf 95669054717996)) (node (lf 91277957943850287122169894) (lf 123709085556937) (lf 3408159) (lf 7527055291976643887128))))) (node (node (node (node (node (lf 1106053) (lf 7527136356769936703512) (lf 1106053) (lf 1106053)) (lf 131403519221903) (lf 123159329734856) (lf 3178789)) (node (node (lf 95118293049483) (lf 107761266884616) (lf 95118293049483) (lf 95118293049483)) (lf 35737953558581) (lf 14832804045) (lf 3219847)) (node (node (lf 100615582834823) (lf 108863999754296) (lf 100615582834823) (lf 100615582834823)) (lf 12953575599) (lf 1908937) (lf 963856087936163868)) (node (lf 15503515783) (lf 128106595147913) (lf 69826975031351) (lf 112161729380396))) (node (node (node (lf 1409392645) (lf 7084360466799689891884) (lf 1409392645) (lf 1409392645)) (lf 12953460909) (lf 134704470319301) (lf 3178809)) (node (node (lf 9597698182) (lf 108861181181966) (lf 9597698182) (lf 9597698182)) (lf 12953526453) (lf 1892581) (lf 10939990040)) (node (node (lf 101715094462601) (lf 130855843250256) (lf 101715094462601) (lf 101715094462601)) (lf 12953559217) (lf 130307833233580) (lf 918833285130903604)) (node (lf 15637815433) (lf 42336231399437) (lf 2007225) (lf 109963242962996))) (node (node (node (lf 2617434119) (lf 7084369475098456277038) (lf 2617434119) (lf 2617434119)) (lf 31339638464533) (lf 118211661586583) (lf 3424597)) (node (node (lf 29139004465157) (lf 101165136543766) (lf 29139004465157) (lf 29139004465157)) (lf 1564843) (lf 7852564517) (lf 13087801408)) (node (node (lf 990895282651824268) (lf 8560181059691454447664) (lf 990895282651824268) (lf 990895282651824268)) (lf 117111747289221) (lf 139654017630382) (lf 1144024269602144328)) (node (lf 15771984011) (lf 130306155323533) (lf 17114718399) (lf 117660629778496))) (node (node (node (lf 110511187370119) (lf 7822338327135587500096) (lf 110511187370119) (lf 110511187370119)) (lf 34638441930775) (lf 1728715) (lf 3195235)) (node (node (lf 6641530511650192507012) (lf 101166076067876) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 12953559197) (lf 7986798663) (lf 17046683683)) (node (node (lf 11611185285) (lf 135253084520516) (lf 11611185285) (lf 11611185285)) (lf 1646665) (lf 16309182643) (lf 94568469331996)) (node (lf 8707709976289488486564) (lf 1504262754050555918) (lf 3178761) (lf 6346382606463792283672)))) (node (node (node (node (lf 1597573) (lf 6715389547731715719196) (lf 1597573) (lf 1597573)) (lf 8781442908838841073806) (lf 16309199059) (lf 3326247)) (node (node (lf 112710479093893) (lf 127552476479496) (lf 112710479093893) (lf 112710479093893)) (lf 106115288719541) (lf 15101321431) (lf 3441021)) (node (node (lf 118209782145159) (lf 114362363281476) (lf 118209782145159) (lf 118209782145159)) (lf 17114325167) (lf 16040943819) (lf 810742495423397932)) (node (lf 11879637157) (lf 936859236700815496) (lf 17114783959) (lf 139649520484396))) (node (node (node (lf 11074084997) (lf 7896026213243641315372) (lf 11074084997) (lf 11074084997)) (lf 12282405043) (lf 134704470204565) (lf 3350935)) (node (node (lf 10134659219) (lf 8560027918612425900046) (lf 10134659219) (lf 10134659219)) (lf 12953526425) (lf 1876131) (lf 13087506460)) (node (node (lf 828746454143238280) (lf 1998964) (lf 828746454143238280) (lf 828746454143238280)) (lf 614467) (lf 1957999) (lf 1144013269854871604)) (node (lf 1044931881714614408) (lf 59928551661581) (lf 208914994790492) (lf 123157382692916))) (node (node (node (lf 11208302727) (lf 9371810776238875213870) (lf 11208302727) (lf 11208302727)) (lf 93091568025198314593337364) (lf 999917328870719638) (lf 3391835)) (node (node (lf 99516071190675) (lf 129752439291926) (lf 99516071190675) (lf 99516071190675)) (lf 4362575925) (lf 15638241445) (lf 13690830915)) (node (node (lf 157234323701774) (lf 108863999754296) (lf 157234323701774) (lf 157234323701774)) (lf 8412670170696942895236) (lf 7449944145) (lf 1144037461594194016)) (node (lf 59926403964941) (lf 8117504253868195217548) (lf 17114603713) (lf 123158724870216))) (node (node (node (lf 13490135177) (lf 9371864833728054919240) (lf 13490135177) (lf 13490135177)) (lf 65424633258007) (lf 6510321741) (lf 3309929)) (node (node (lf 7822230220957683957892) (lf 129753378816036) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 864795044384964764) (lf 16577847527) (lf 702645109250031640)) (node (node (lf 125906229502117) (lf 8707908146763358076998) (lf 125906229502117) (lf 125906229502117)) (lf 57729796874311) (lf 7852564533) (lf 105563585773596)) (node (lf 8707709976289488437388) (lf 663629) (lf 3326231) (lf 6715389545532692463640)))) (node (node (node (node (lf 1597575) (lf 7084369465202851627036) (lf 1597575) (lf 1597575)) (lf 1450033) (lf 8929188018558074372242) (lf 3457325)) (node (node (lf 918820095354028164) (lf 96766418878476) (lf 918820095354028164) (lf 918820095354028164)) (lf 12953526455) (lf 193520556802128) (lf 3359103)) (node (node (lf 963870386017198214) (lf 114362497499206) (lf 963870386017198214) (lf 963870386017198214)) (lf 11806208975238779568176) (lf 893035) (lf 963864884029186092)) (node (lf 12416508041) (lf 1663051) (lf 140204310421687) (lf 109962840309806))) (node (node (node (lf 13221601413) (lf 9371810775139363586092) (lf 13221601413) (lf 13221601413)) (lf 16308953267) (lf 1098995421161226388) (lf 3506497)) (node (node (lf 14161207443) (lf 82473304375316) (lf 14161207443) (lf 14161207443)) (lf 516157) (lf 1892515) (lf 11678277678)) (node (node (lf 1279055281468375052) (lf 134156257230956) (lf 1279055281468375052) (lf 1279055281468375052)) (lf 1663171) (lf 909359) (lf 1144014369366499382)) (node (lf 1400875) (lf 100344827939109294114897932) (lf 1711431637323710524) (lf 112162400469046))) (node (node (node (lf 13355835527) (lf 9371864822732938641460) (lf 13355835527) (lf 13355835527)) (lf 103915996881045) (lf 761931) (lf 3539291)) (node (node (lf 86321931657349) (lf 8707745990788493377558) (lf 86321931657349) (lf 86321931657349)) (lf 4094074925) (lf 16443547845) (lf 14228676692)) (node (node (lf 417827) (lf 114361557975096) (lf 417827) (lf 417827)) (lf 127008023060679) (lf 7315726385) (lf 98966247473176)) (node (lf 59926403915789) (lf 8707854109071898083468) (lf 3187075) (lf 123158993305676))) (node (node (node (lf 9597722763) (lf 82472499068936) (lf 9597722763) (lf 9597722763)) (lf 135801968418967) (lf 761941) (lf 3482023)) (node (node (lf 5838675991) (lf 1359910) (lf 5838675991) (lf 5838675991)) (lf 532543) (lf 15503777959) (lf 954846689523949592)) (node (node (lf 56628003266567) (lf 129756331606096) (lf 56628003266567) (lf 56628003266567)) (lf 44535120437257) (lf 134706483601589) (lf 117658213859356)) (node (lf 61026184060967) (lf 5436448841) (lf 3490077) (lf 7895981166252251250712)))) (node (node (node (node (lf 1335443) (lf 9371846795140289593372) (lf 1335443) (lf 1335443)) (lf 4362477613) (lf 12544308438262509879364) (lf 3522863)) (node (node (lf 122891) (lf 114358605185036) (lf 122891) (lf 122891)) (lf 1515703) (lf 15101321425) (lf 3473791)) (node (node (lf 31337759301653) (lf 134153707094086) (lf 31337759301653) (lf 31337759301653)) (lf 1441187618913452080) (lf 7315497005) (lf 819750800632234030)) (node (lf 15637815461) (lf 13758980235) (lf 16577896633) (lf 123156980039726))) (node (node (node (lf 1105927) (lf 9371900847131911159852) (lf 1105927) (lf 1105927)) (lf 31339638579237) (lf 65426780905495) (lf 3457357)) (node (node (lf 29139004465171) (lf 8707691946493453205524) (lf 29139004465171) (lf 29139004465171)) (lf 1564861) (lf 8929278100447367282850) (lf 12215148598)) (node (node (lf 103364630315148) (lf 8781541983078813581350) (lf 103364630315148) (lf 103364630315148)) (lf 117111747322053) (lf 139654017663206) (lf 1144019866924638272)) (node (lf 11611234443) (lf 130305886871693) (lf 210015244632126) (lf 139650191573046))) (node (node (node (lf 7305658333200028598407) (lf 7896125297933001785398) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 9002857885867424759972) (lf 1810643) (lf 3490145)) (node (node (lf 117110136316053) (lf 8781541974282720559126) (lf 117110136316053) (lf 117110136316053)) (lf 499757) (lf 1892455) (lf 15033172003)) (node (node (lf 1466531) (lf 8560226106682844512324) (lf 1466531) (lf 1466531)) (lf 963880284776317062) (lf 7986913395) (lf 116558433779736)) (node (lf 95119232770189) (lf 5033746447) (lf 3482023) (lf 139652204838996))) (node (node (node (lf 909820592747806859) (lf 107761266884616) (lf 909820592747806859) (lf 909820592747806859)) (lf 9076626847213796245654) (lf 761885) (lf 3277175)) (node (node (lf 5838921751) (lf 127555160834096) (lf 5838921751) (lf 5838921751)) (lf 516143) (lf 15638257865) (lf 864776894858919964)) (node (node (lf 12282355879) (lf 130857453863016) (lf 12282355879) (lf 12282355879)) (lf 128106595147973) (lf 134705544077493) (lf 98967589650476)) (node (lf 91277957880799342247591950) (lf 123159329734856) (lf 3440927) (lf 9371729699350954491928))))))
set_option maxRecDepth 524288 in
private def p18269 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x195c22d46518ca2116a327c65308b51936326845a8c57195422d45d98c9e116a15ec62b057900162ec80048bab17540024aa389e2099253bc15914ed143e19b850e94830ccc52049ed860e27b21e4c333079110ae199842a87470cdc1d1417382b205ca1a5c33306950d46199835086c70cd41b1423b82be08ea20bc339082d26ee17089ba869b0ccc1a6434986660d22502c05d1409289e1998a26952b0b24163827a84a7103422641ef84a60b2a0f4c1e9058607ba53ac051141529960288a0789e2287a4e5c4d3152918be18589ca8c1f18bc3074687892628d2296c48b0a5919f602e8a068ccf02cc234442d885a29d20bec15302f905ee0a9817a8bdf015c50545e78a162992271c50b0a4901862f3806086c3121c21a4101866a01441b0400389c614242c4867d0d021a1c31786670bde12940018100851b09ac1468a608c531a6431482bc9543024c0744a9f8a0e01c254ec33509d60e1c1b0443b8b2a09fa21bc43708be10ea54dc59508a50d3e199834e953312240a04a9788ce11942264a95866600dc54a4a6182a62982515ca2b014d2a561e5834c9527042c098467b8d0a19ea530c4e914c1284e2f985fc8cdf071416544558cde13f20bdc1f702f5114e229846308a926e602e8a128cb3103422845e9866626e2140c6590bd109fe13f82c505012a46005800702210d76003811284cb0cd41ae426384ca0b041314a8f86062a362de8a8b933a052a544c481150f123c2514a8581b6122421a4a8387fa29f2413c2d505be209a08bc909024622ea08ac11700260452540c8bb1212047c4654a7f815e039a53ec481094514b600c8089137d14ae29684a90a5529ee34886178cee185a53cc141015e26fa53bc4db02e529d6214846894e70c2c13c4a71815e044a537c97912ea15244bb49ad935a0802536c0af01d929ae03b80988d170af4345868894d3035453443b7860e0eda316c2bd0c7618b2341c69d0c4b1a0c3124a698912050a514c33309b628a406a83508b8f0ac419445418b8e0c1c2a04a6780ee029a532c5c30a7d298e0ae81bf00412986135817c94bf0c1c19446798ce219e252ec22f0595296e0ad84f3097d179e2a385e694b306f41054a578d1e191e34186468d171a6431445db8d16176c52ac65d0931189e16a85b08c171d8407f87588ac30b6c2d845438a8606f416542698ac211a2023c153008e09a40bd828d851a182c342862694a702bc0744a47948e1262528c487067e0f3a527c2fb01ea052a526c2ff014a0532516c2f51459292e16f851f0b69292624d8a478636291632f86610c6d0ede0de822304210ece1d98457076d290e23d85190ce9111622280f18bba17fa075c0eb001603c2520c03b069528fe00c8013014d143e28783a2947b01ec1de809886cb016c1b24a3b893628e62df8a379336196a4f6c22313d90d9619a844b09ea0d9251ac30f0b9110ae2668348884f109c2158468946715f42d64a31845e09ea517c03b01d928b616a831a945700640894a298666056401e80208793134c1e48350944f136c01e834c8c131a1c3044383870628962758a1e80fb01f4053435f866a0d7a50fc33506c1284e19a8a1e8bf7284c2fd4a238a5e08424dac5df0c01190e4da86429443142c29f4a1f89ee0d820c6c15b03192876057811094370ff42514a19890a17da50bc1bd0442084250ac2ed063d284e34c865a9423038c06a802081bb034406e8020863f122418f4a0f890e10ca506c4f514170cd41b24a098c96126a503c33509ee0d92502c15b09ee0632501c48901b610ea2f6c6710bd9280624183ce8c931a6432449ff8be619722efc5df0c85185634686148c9726a432e45dd8bba192a4fec2e7028927ee17289e093d7141c1ca498d891626323cbc21d0f2d19ce11289ea8abb19cc2ae46218c421a0c34749f9837a08324fbc1bd0a4605a40f349f5896612e429f49f3894e12a429f49f18bc21a4a34bc0810a2a2782339c6970d3219ca4e6c2dd139927be4cd86888b7714cc2dd49ed85ca0ca24f5c2af065127a614182c90429279e047814493cb05740af82ca93c70be429989df93be0c624f0c1bd03d5277e4c785be93bb14cc4c949db873e11a24dec2f3137927664e1831893af18cc2f9c68d0be518464e183168baf0ba40de822102ca27541e381e68377175c30881ba93ab059417481e493a70cdc19c846893a3102c22249cf817a15ac21a49cd88fe146c2da49cb845e27260de82e90595271e23f8138938b087c3c249c3935218ca4e0c2eb01b2050a4dfc14502820bac07649bd845a09d24ddc47f0b6526e626b834e936f181c2a3c6850c1515164c7831c815715142588546815302a400880aa8c731a8c18b85e38bc618e230fc5e30c3d19962eb8665094926b64d685be936b19dc34f49b3853a26c603289af820e04c24d6c69f0c3b19dc30e46198d3218624d5c40d086919d62ae85b50cea26a6346868a934f18c44d2c6990bf5268e29989a18606267e2df814d133b1a84301c6610c05266e34c8696933302040f545e58d2e1a7c2f285df0d12190c2da845707c9265e15182e30651265617481e693270be42df89918636263e34b86990c61263604985f785da05122f0c5e10bed262e1fa849a863f036c0a1431d863e0adc18e498988e60b4c09c498785ee052a4c2c06f0265260e14482f30639) (ReplayFast.packedGroup 6 0x52a5e0c46707992efe17480e50126051a59dc51916752ef606f8436977703945dcc33f086d062e25f858d031609ea5dbc25103d9164e17b831a8b1b16342c984be976b0bac0a1452d801214b25c0c57d17012ea62448ba896830c345a04b55881a2d52310c2d90c412bf61748afc837705540dd4bb184422ec25bbc2dd16ed2b8617e8ae097330b845cc4b2788ee2c9a568c04d15a12b962448ae48ac318442b04b9585ce0c7a53bc4d51729279e26b89e68cd30174334403d807a29da5d9c303134a266c5d94a37964628dc4c54bb38b76052c2c180f308a12ec6187853d030627e25d7c46f07f2126a5bbc47d16ed272e51389cb03c9038e0718146970308bc0728b8095f30b8423f85f3135204e457c89ba975b11dc06182e102712eae0bf8a728b7b26944cd814b04da16f25d4c0e5174f15f421a4b0985da2c225d2c0f5130d2e8e2c8827c97430fd424e4445888a052a002c073004e00125cfc0f702952e7651b85bc95af0c2c56b4b9b88ba118c585c57d16152bce106821100ee2bca5ccc47f02752e5e2458144972b00d40f1817293cf00ec4f34b938a1613c429f4b91800e287a5c7c4950ba52e3619f8394971704640964b8980aa299a062c0c50eae030c3b540c5819203143a84a09941216d25c3c295055a04525bfc4b10a4d18d623f82e10b690e264d383188197185c31a4005800a032a0bdc3c303d50186269803107122dfa020c04100c205ea5c2c319148b29144c54b839706087410d878297071df410f879497030a541304b718992149a2f3c03916e113be27785e694ff00ec53f4a5b8a16296a5bfc3c306992df6039808496f70b4c140c2f70631018e140806296f303dc0a44b77810604ea5bac15d02b6082a5b9c4730c412dc612d8b6296df0ccc19b83cc935b0c044d64b6d811e051a5b5c46708ca11425b4c14d16cf17ec24c494d843614d44a64b3586062cd25afc2d104322d7a5b2c4b90b012d8e26c8172842706040d5420f84260b1c1074b6181b62a6259ec2eb1679292e2378a0914952d7e0dc81dc96bb102c3264b5b82fe09fa5accb150b692d062cc8b4096af03cc04d814e96ab036c2194b53952a08325a8c51b043e2c325a7c10902612d3610f851d07de2c325a5c48513812c7e17b8b1e931f263c2de4b49882a02ea4d6c535135919ce1838672968f2c944e64b45844a0ca2347c1b9014a0802211c4230d1d2d0e29a8b3e9683042c13e4b3f860616fa578c53315e12cf606c813e8c3f080430f83e495f302f457c48b3814a22ca59dc47b0b69136e0dc84da967302cc59bc563082d2cd64ce814e9447026c51146138c52184c0ed4b1b86062c6a599c9cd16631a244cd82fd1601170e16182bf058205fc10685c304f52cbe0dc821b03b92cb623d8a4a876b0e641da4b0d85f22c3258dc5b516361a22211c64708452cae0c48a7296530be42de4ab1860a2ac2593c2db0ae216ca592c68913362c8e1818b009643059412e4b1f862e2c763188b1b93362c0258cc22f04c12c5e269834e962b18ac3494b138b0603cc13f424f845a093a588c317161f270c2da4b0d8a661572341c46707a509d62c382750d0616f21d8c3990761093e2b8824e9617037c21a4b09890a28640a18033010e0334010424f85b6093c2d94b0789ae0d32582c48502852c0e20880ba960314cc2df42af855e01940984aff85c211fc28a85b495fb059412f4afb881a113a57cc56b04c12bde1cc83e495eb27dc1e94af380aa0082578c5e50b7d2bbe052814e8abb15742df48b189de22c2576c30505360ca2575ca7b03b52ba627a82648c87190c1f145398a7216fa310c0c10271093e310824e95cf16fc32183e4827b020409e4ae581ca050a571c9ef0b652a9e2428aa695c3161c2de461f8c3e191256fc4f502012b76348863f07692b6e01d867095b303cc2c1827c95af05fc10549fd890a27f256ac48502892b4e02d835e95a304945384acf80ae281a566c0a50ea9136e314861303b9115626d8454959700dc1a54ac989b600f41a8450f80f6143a22ac03d069d0a061408454937b00ec4de4ac7876a18fc327417b89ca05ea263c249098d2b1602d8a24898f131c0a8439d873a144a561c22f04f92b062ea85eb01092afe117830b04f92af622e84509577041405d4ab988c6128a55bc02f03d12a760288a9c956b0364559c2eb0916050a1ebc04b14cd0f461e8846107ad2ac614c8328955308bc12e41c5838a12fa4f3c42f06a1228625885248cef15f4218438791422aa44f38677070e23a2478c30d059519de33b88a0916327d42cd48af8be6262233bc67700a223ac47888af0a9e2abc45848f180a223ac1ee8a0b09e223c2557c4f114152ab624084329557120c1e64aa987b623aa553c2e70285279e4f388a0954b122c0a04a298866119c1e749f788ca128a4f4c21f13b9279e34c86778cee23aa4dec42f0bd11a66028835e8d1b0e7c03f4685861627a233fc9a5029519de1ed88e88ce3134c1a645ed890a0502002c5ed000919a627b83628cc313ac1b1465f88e6126232bc03d1451058e24589e682a305440b14179850e26f20a9c15302f118ee11089f68c0b18ec30245f98c7617e2315c6610c551956330865e8c7f19dc31f45d98d1a176215ec68d0579193634c864c8c471a6431146538ce219fa2eac6850ba9129633484a488b7)) (q (ReplayFast.packedGroup 6 0x14b2602c2e10be626a45cc8c05010232e230dcb4304e327bc59d41fd8a6a08b417e821b198606e434d85fd0c3617040a5827103f933962068bb299c727bc2da4b6596ca1492670c107031209fa66fc0db028d2d562448b5499bb12240a24cdb853e05fc54a8ad699b3014c089418d80b2063266bc03d02e613541e64c2b82ce30aa13bc08d01ae04fa05ac277016915960048007014d0a0e0af801f002a044c14140b5816a159411d4cd5856a04c2669c4d10b01333e24580d7199d324e0818c928c7318e45704c9181fe09d25eec2ed17b9038e24482ed011a038a316c30b1921073616b81cd049208fc3164cd185820512667c08f028133363188ccb9336322a664c2d50b69331e2c58413089933165118688998706e416b82bc8b6f0b6c2db4bab853e2eaa546c30b02fe0c0c5d58a8d04f5090e30a82bd0486076a65bc167196d2dd600d801516e933064d38bc2991f05a40f249c7991e271a65dc48707aa32ec1e9450b83ca142c26a8524997f2404481854911fd32f62c786588b9316442e44cbb867e101265cc51503d132de04881e48407088c18382e5040532d61818bd4996708dc13d4cb1844205fc185899e93f308840bf830b13f1277e17c89de995f0e140384a9f886610d42bc834c83572a7c0d5423984720b2a656c4b7097a14fa511c9a51336288a2e3c30705ca08842e34c99938e26ec05e8c9899570b3c4ee4ca985b62cea4f8c0c913e22c9a653c50714492f261708bc8994b0a2c628862097931a6c351824b1791328e0ac815b0359328611a827c82f3161c0bc4c9f853e09ea5b1c1ad16c606ca611c30d184532764cd8b429937141c0d94b53853e03cc2c18b5a852f0c2c0bf8225052e326c30186a10b762cfc2c1852f16a5326e14b8225060632040a58c95813603cc64a8ad6993315ac4d54c9782ea026c1054c9585922eaa125c2e10495324e11a8baa96c700bc5b1427585fa09d2316c62d0d2a16c2102c205152932464d2899b15b20b245114203837a00d434d85fd144507fe10182bb03fd092e2f989a9138e092c4dd4c8f849a26ea064c2d908f2032409c4c8d8c662f0e1798318806b0b8423f85f3135200d2511c30314451a5e17d8bc2806b2e6434b85b4806700d4019825c99170be45804a038a76280a644c00701d100e6130803904bd2e261088b890419321e00880070131321600e800f0129320e181814a8b7b0c0c2de4c818606053263fc48707aa119c21c4c7d943a050a5a2c2e3060e2d12267c1c301121a32265c4cf0996098a63dc52f0136083a63cc40d141f0cfc5074c7789a2149a0b8c0e102e2098a63ac059041d31ce0ae815b041929ee53d85b096eb029c5ba4c7189aa149a637c183041d31b6117857b0aea062a635c40d18d3121c19f843098cf266c633852f167d319e17d89a513360534137809b0c5206dc1084c6595a206aa631c487135509be17e85bb04de052a5b6c48b05d62db25edc41508d114b6168831a82c72b94175848b156a058c2968bdb176931762be848918b9318634485b495b30c0c56c44d984ba13641304c5f85d603841318035027d317607289aa836b06b40da804f031917d601680e883bb17d40ee4c5b85f20c6a0ecc1b903b131664e1831a98af270c4dd4c55890e0f32629c5e10d4131464eb8318989f06f411081e6989711e46254c4d88f20b4c625c0c302713126025804f0415311e0838b2a82db0ba40b68c2a951b160c0798a8c988b0b844e34c438826162c2ba856895170c0c5458b3e933f0c0c4cf4c33810230ca620c2e901c2023409f48a58d12266c57041fb91e622940fd890294af295c2d74c3f809a044261ec02b00e12efe2448bbe9877105c2344c3986062b8407f8a8a986f24ac49685491251094612882ca986b1a4c2f08bac986717845cc4c31845e164413d4c2f8a0e06c24cfc1bd041627e404d852f133d30b61838997844e265a27ec36709f92f861878be0985702340f24c2985e60a2418c4c27846202bc12e4c2585aa16ca611c5990b9130862be80df04c5307e2c88be697c314f429d8be0983b2f243514c1b82120d642294ad9934a266c2dd8ad90295306622f846707a9305e0af8be298230be46084a23967e288c0a64c1593e22e62115c1b90455304e16a89dc88d711ac4e04c118d121a54607c5bd17912f760498bdc981b152c2da4c0b82de15ec1314c09934e052a603c40d1509301623f85b4845708ac3144c03935216d2600c23113912ff623f82e117fa04e25ffc5030af616b25b6c0e116d92ff64f889ba8beb185c2fa4bfb81a603840104bf993ae0c6a5e7c487179d2fde00e80a697eb03cc0974b5f81022d7a5f9ca2d0c6226945264aa180662a825f8c08117312fbe0b2826297db0b2416181c497d70b24161825e97d308bc5f3c17f04f52f9623b85b68ad308cc2b446878b1e1a1a5f1c23100412f8617489c913ca08cc25f4bdf890e0cfc5e0843097bb122c0a34bdb81a600825ebc14317ae05120e2c9e5038a0b2a5ecc05707212f5e019809894d705140a1803314d52f561c48a4e97a7269c18a4bd1806e0d4253ac39514ea0e325e7c33f07992f364d48bcb85aa2cea501c53d097d0e7619f8a02838307041ce4bc98bc60c624dbc9bb017a15ac21b417d936e05f20f5c2ed012607aa5e3c5e306352f16079812c95cb0bac5724bc381fe) (ReplayFast.packedGroup 6 0x135452d400b80160d722cbc00f0b2e280a376c0d916411b1e5a1899d1499005e1498abe801f1c5400780170d8d003e457800f0dd9245e2c189d0915f0be423882d50dca126451c865d135215342da46e585f211c452346b9915e197235ac2cf05160c6225ac46f146d0ede2388a3686670fd40fac5331a1105f61698744803b026c0fa4017866605f437284b5002e00741fa80a7076e1ae466082ff1a790f86454892707c2245a1e8c30507a112ee1478a3086030c0451d44ad85ca19ca0fac1f503f510e616e8c4a87a30a3c56143cd844a30c219bc2a716890cce0be86e506660fa469f86b4866710e419989d307a10cce21c84bb095a0cdc199845d0a4e0f32558c5db0b6914a61738ab0887312ec256852919c610e44924ce382fa0fd437244e789ce1492660c0a50d710a6614c89ec97a72f4c68943ab99c62cfa1d4c3ab07522272642c2f71a45243e2928c4e9137243c44d892498ff0adc59d48b7856e16d229fc2dd03aa04ea25ac4bb096a22dc29f43a784460e9a1e8c4bb095a0ccc642852707a130c61738328916f05f400786e48247048c45b4bf78a3225da523c2d5148d2fbe14382cf17a3330434b4bbd9a26269c14045fb8bf6344a5d1c29f16b527fe1fa89fe8d5f11c469545fb8bf62e82007c3f5001e1734363400f85aa003c69f8a090d5e1ad44c68d4896df11c416a8a4895bb0fe469649ff93fe344a52cc0f719e127fe2fd849693a7122c4e949fb87de0e6456e49b78afa2ef21dac3ef076924564f78b3e91db0b8c47643b396761464348863f076523de117830d174522161b688848c230b6c3088b2691db08bc14782608e930b54614474787da292a3a1c2ab17dd12764ff849c8e8311c432d898a8e2b05f43724703861a30c236bca4517851b4611189fa89cf263429344398a32146c38a43cf891e113a1d7c2a514bd0e9e1838a58866b0bec5e8417d801e12ec256874702fa120c24285250e0614641f7892482fb1d1c6aa8921097612d429f83a7097612d429f8335123a0f740be88a6874f0f6c1ec88ad02fb005c5fb4049894211a2007c3331222003c024817d06d624a20bec3351231012619a891916de0db42d085a50b56220c49789311212139c0d1819b11da23dc014804904d605f42634339845e0ba4590409782aa055c15e400f8e821b943a1800f09422482007c00f026a007421c83cf012e1d0c36b83390da22dbc23f83af074e18d434486930bc2311420d864c8daf1d2436b4339866e0ce4234849f113d1d2669a86e50e831d0c23f849b0e921d045b783330cba17cc4d48d59188a2e644dd8635017a02042b5851518fe1b5a3a4cb6f0e9219742f989a917320ebc31a47498e8611fc24d47418e8611fc24d8b6f066619746ac87410e911d1e24f84a113a50f3e1fe83ce8e871d0c21c474585f20c623a1c3e906660cd4283838c879f120c1e743ad875a24523a0c5f3135226dc62244399ab61d0c19989110e8a19742f989a908722e6431a84870e811d163a3865f0e89356e3a3874508fe0ccc4888a551ab317cc4d48c45083a26ea3a3c4bb096a172c3a3853f0a6624b269ac3330672120469a84331aaf15ac05e8bfc9a6b0ccc19c8d349aab12444e9443986660ce42f989a9188a26ec05e856b08712dbe1998910879f0cdc1998b6f079e354e28a8d518102305660a86349a9f0b7c28d84710b693536494892106de2462455c8ab07b624824ecc2e113b218d26a5c3810d3128ce14a8a329a9314643684d4788aa0ff45644d4589ae349a6a1c3f90a3228226a0c2e7027d080617a821d06360ae41004a3b8a6a28ea524c2f7149134fe16f851b141134f62388ce89a77195432f4d3981863114020c9ff0cbd008e0118040983b30742dd4d378be629524c7c2f9131e316a69ac481086134ce1738cdc9a63119c230843095f7123c57d4d2f890e10c2696c3fb0f9932260098c888ac30b3c10f851b0ac134ae07a82fb19e134a624281469a4f12044d54a13988a284c0a54d258c42284c5cf4d23843e14b2690c2d5043e146c587852c9a3f087c18b4d1d850e0c5a68dc4eb04c934665938571084532e616c813898630a546184bbb8afa2eea649c2fb197131ce14e8c9297030bac5c04b7385b22dca579cc7315e52d6616a8b58941311c45044abb85a62aea51cca390931345e4438375111d34560858a9a98070b546014c21855a308255dcc510275033e0678aba9a270bdc5cf4cf380b229c24cccaf917320b244cc4bd199e6126a01bc0370699144e1e58bd0838f071c2894d118c660c5a5cecb9d0935343e16282bf04bd343600c800b0131226e1d7889a9a1702cc0744d0382b2340a684c2f91475297e1718a5e8e830ebc3a04d0786f225725fdcbfb02853416169813a9a0705740f34c5b85aa316a55dc41515753406237846d0fa51396272804699ff2f8c3e14cfd85f2316261dc231046630ea60bc2eb182e098412f815917f533ee24583cc96cf0b541404abb84622aea0a4cb67029133e62bf825e99ef25a44ba8373111533d6269834897a3134c5e84597861a165c6594cf38bf6052a678cb67029523c611788f099df12cc20b4be38f3208643c348f985d627945f182ca83eb07e40fa88f899db270c18e4c5985aa31646124ceb85ee33a624d85fb0299339e17b8b689987195424e4cb981fe053a4ebcb7713ae))) (q (q (ReplayFast.packedGroup 6 0x271a13cc30b1779003e175800e83a7036c5ee41ab85ea115c1f2861f0c8a0ae45e3401f83a6007c25e84af042e0b94681815d02b20794374821702ba056417281e50102340c28a8c150d55007e00f8d630d85007e00f86c304f2074a00fc1d3042e007c1ec828503550f6637a821707b20afc1788d030df314544ec46f5897a12bc0ae8159042e1aac1768d0303ca1ba604985248d4f300c319401f803e074a165c30f0595007e0ac82170d4e1aac169801f050a301414e86be803f1c8c3558159042e1ccc35d86e90dc2007c35f46e985a635a2353c2171acd15062a0828083a7085c0e941fb990207e459f41f782b20bac39086aa803b00740fd88ad03ee228a2a2c21d0a8a2d0a13cc3070dd107561fa8b6e82b70b4c23e8138803f1aac23986bb0e361aec0ea86ab05a6056c0ac82790d4e0bdc00f8cbd0df2239c31986f4803f0bdc20682d3001a007c14282a106321c3407386f90c6215ac4d5845d17651a9e604830d01e62dd4142828385ee0e2213cc15b02be09e42c8830d05060a8413d42798d561aec16982f717921a9c37c82a10e560c6412585fd04f11cae17b847305a6056431886330c6e26942f989a90caa261c0a68989138e126c079809b017a0fa46b046a78d761aac17b86a70deb2f242df847305a60c6418d824b0cba154c24d46a79a7618da0eac6ab03aa1aec4f886a708e61bd438dc2f7185d1a9e15a86a70496197432f46a785a60a0416981590547239c31941d581d21aac39589f10e9503a635581d50e460c4c35380e9057e0ba418986a70b960a8c17b871a8d1715ac34541d58626075239ac9cd043e33b2390c47f05a60c6c3908c588e470c4c35382ad0d560c4c35385cb05ee0c4c38f82bf05d20a8c38dc1590e461c6a399c2e90e3d1cb617b8d208e4b0a445f442a382b6057410b82a3195a0832391c47f19fa316c390c56b0c663274131471b88fe348438d871f82be056438ec25f1aae097238dc2e90e351c6628d89d88a8318c44d2899b0df907f61448bd483ab0aac35341d383fa150447e41d183a222740ea889503a6225a389c15b02be0c3464f471188e23092386cc5706311c2e1698c5118991bf66408c7b167d1a2e05e8d268a831b0c10f86b285470a8c385821f0e410a8e10d821d0e2507f60af81590dfa0afc0fe82a704be169415144b785be146c1fd8a0883fb1acc25e84af0a4e12dc37e854103fa0c1c184868b0e5a1c7428d894c8d171bf4183830506120bc438682df0e6a1c941168d4f03721a2a386c4bd095e149c25b86fd0a820c1c182870d0a36253438f470d9662353a0fec6db0dfa0c1c18283090e321d3c399872303fa1caa151c2a319451bf6158887d06520b3417182e7117a1c3465186fd02b6057c0ac85d10b9a168438c871b04f61c4417e847f11ce1a6c32e85bf0a96126a45ec51b10fb21f44f24249917e230c12488bc90fb0b9c17182b1001a006c6518095097a2dc40ac889d121623bc0e885a50e1a092449b46e982ba057c17282ca84eb0a1c11682748db71744353c6c3191a1b6c35d86a713861b4a36dc6bb05aa32342e586a70dd20a2c140887d0c621b6c2478ce49ad70a2c4f143b3867a0eca57ac48315e9239e2f989a90496271c4734d69850e30126b3c4bd095e263417685251a05323664685d10d8535961f98b50991b0b54646828105ee0b5418d86bb050e1afc142815f0b961ba45468d63843a1ada646c631134a266c6468279850a0bdc0ad815f0d760a1c35f814b01e609e413f830d0b0616ec3744c8d8c6626a42f98631134a0b540ac82b511ce1aec59389c70b961b4c35586e901b62f146414c05980a32326b0c387025d06ae0ad800d002a05640d58ca29abf0b3c43e4d5d853e356e28385ac93870bdc59389c30d69356648c8931087e232a65ec10b08752b1e1cc8ac6994b180c642c6a1160130be16c8ca49813124c65e40e9801a007c0af815904be09742be80e896eb056c0af859504f5229e17b8c0919090f6610b8b7486bb0f64453423780de30ba0e8c1d511de074448041d583ae07544724211861606f410882ed059608d411b835d010e02340104af787de2bda2f7c4eb0bdd355628d85190f0d0e261c4814a936f26dc5138c209a9308bc5954d35845e0a4c1304d2d88ee176268cc0af0285338e4e98b26888b160c22243cd85620f32587c2d5161e0c6a2edc46d0bb62c9a1aec1bd041627841ae81e499830ab40964cb58be626a464c4c9d817a17cc6224a7f886a29fc2184c6d934a261a4e7c2f90cf70b3c23f8ca48c0f17cc4d48c45139e16ca263c4c70abe181c33d858898631244055406d80da019c0104c1789620a5411784b3094e062a213c05706bd09a613484270b012fee2368498800b31140028b9897db102c2214253891e094a03dc50d00f60e8a007c00f17f52f860078c1691f3003c47c4bbd801e31b2501c00f1405058e0078162968b003c5f041c5801e0712590c00f17d92bce0078af294b7003c52d4b09801e2c220c5c00f03151636007858c81bb003c06e4a11801e2842531c00f14c512fe00784be8043003c0104ab1943e12c41d14a31852a28c2523c471156128ee23b8d18947300c41a549d3993a1a224e8c2871785267656f844e918f0a2465a48b980a20ad461e487d85162ef238ac2c90586097226ac8c710fa047445c435d801e) (ReplayFast.packedGroup 6 0x231c31887bb061608bc3628ad881cb2d2c3b08c2d154e1e2c07282df0a361f6c23b85b50d1226a44d286bd149e1eea366c6c90fc61b3437287c68d9b30b43c582df1a9e350c34489a90faa269435e848b0f76270452787608d931f8c3bb868b168e1e2a362c295054e0ab43dd87c702ba1d82345c2e9037a08840b289d51aa6313a162c2f7043e1e2c34587ad02ca0b141748c4f0df21dda162c21f0f16085c65887bb0d161eb412e872b0ec109761768165189e06f40b689d501b20aa4131825d058a08c411984d1133e296c57946c3857e2b6235ec5fd0d3616ec641858301e60f422b4c56903551aee0798c088d6f15f463546b38afa23b21c4c2d301fe0e222b4c4130ad11a3e29b82ff0d1d0cbe083808e826b0cbc09a46a78d4e1ad2356cccd039d023e044808f00411aae238872c8d530ad44c2433185b6350a197c47106620cbc32687408d170b3c4f14651843a2fca09ac1350dc50a8e1518a98826b174409a86c4884326a42f98c450d1626ea1a3c48f0cb1037606e8021068e10ca196c0ff0d2e03c60788442826b04d4364832d065e172c37583f30841190e132835f094e001c1a6462b80b6287a2e7c03100a201c22cbcb3b19961a2225fc21d05aa0fbc29b8a4288b717cc5f84293845e0a4c5a0426d867e09b42b58bdf1a6214546a88a508843322c2998642865714cc54541358ba204d42e5845b0d5a1aa416a8331065e0cac69684bf08f61b5421080f70d9e194436e442185ee165c1c489a50c060a2414586310d42173c315831a86570bdc2fe863302962d9c090832b065a1082354c45b0dfe1cfc1818647097e11ec39c86510e7a2e7c30186ba8ca30ff400f46478d362c8a315cb3f065618ac39385070aa615441fe833f12bd18ae5c08bbb0e61173e3978b810e6d116e198832f08fe0b8432685d90be218c434485fd188a312c31085b3149e02f42b5845b0b2e03dc08f82810e76349c39e45979906052c17b873e88b702f422d8c830e5e23b439b445b86560cb408e8421922224641c08882883f11ec28c8b0e87b3120c50d41358d521aac09a83d908b6165c5a586d5090a0cac198832f08ee19443238421083e02f42b881430e520bb454385cb0e1e0fa45a8872e8b2f0cc419787051a5a1a6c64585cb0e11116e22d85d10dfd116e242845b150e1b3222dc3e90daa172c198832f1a5a1a6c3208b230b9e1cfa1ecc33107b21acc1f483fd0d861bfc39c85190b2e2d840408ac687b30cc419786b70e0e285438b851b0b2e2d6209ac6ab026a120423f8331065e116c31585f90d260f6436e41358d521aac09a847f06620cbc22d85f9188a02f417b8605029603cc36a80c90d7a0ab4037812e826b04d4366464f8a5e1a1a09ac13505c211fc198832f150e120c2e88739162a2cea09ac13507d20ff432786c48d9b174439e46c3972a193e327847f08f61c02327c331065e193c2ef85cf865a0cbc1f185cf0a661baa359c331065e1b0c5ca85cf15121c1c3a6847f0d651b0e544873c8d7f146431a46b786560cb448c891106fa2a22355c6ab06620cbc2e586fb0d6e1aca35dc6a116451ade37d832b065a11fc23d84770dde1bcc37b83fd15060cfc299846512b625945c98cfa8d57165c35546b3860618ac64246ab86620cb419786510bba110c07982b50ceb01bc098459788f611dc19589110daa0cfc367420582fe0a7c1858cdb040a08520efc1df01311506185817f041a15041648285151916364d2899b03f5147e1dc8667145d12fe19783310bb109b62438bfd137602f43498c3314510566484826d119503a60748158897b088456b449d878633d20e7c2d11a3d072e15d81cf03962fe409d43ad893a2eb21d4c02101ce03b40438cdc864f08744ee400d801a1c8a036c00d00d908460068210864b003460b4323801a165a007c00d001d09e60068278864300345014163801a058a0c5c00d03150bbe006858c81bb003406e42a3801a28420fbc00d161106ae00684be80430034010401f890a2a1a006c00d003e23f20afc3f50a6e02940d58cea82bb293c4d3898282b30ea444c40e991360ea41d6401b85be2cb428f8aea802b146c33a400d801a00543618321064a279200ac00d050a085c17b82d5062e18cc31b89a90caa005435580e908fe262c370401585aa2cec366898d0d66146c6a78cc90dc211dc3698ae50db5003610b815906461b0c16a800d002a1aec17b874b0636146c28c86330d661b34473898d0d5500560af815904ba1c7c35580e50da607dc17889e4801b057400d82bf002a003410b832305460bbc47c86b30a361b0c17b874a85df1b0c0ac86ab01d20bbc39085d305e612f435f42a386461b0c16a821702b2088417682e90d6e1aac35d82a314590c8e193832313c907de16a831b0c6626a40af815908ee2c9c62c86bb0ad60aac0fb825e8e971b6c3708471161d1cce4d2899b19062c4c2dd472b85aa231a391c489142226aa017c1b3005e06b238dc47b0732116a389c3fd18a901060208b728deb0bdc32289868dd334dc064464585aa17f44d289a90c62196c664831b0ab2126a13cc29504f10f3618383cc8c3f0e1445c44bd8b221c4a25dc2a1197912be18284ba87cb0a5447b43bf858e2c8203dc3bf00f5070629081c084870e1453241d785ae090a0e6c1d703990f661708c9883170c2c0c542b985b2)) (q (ReplayFast.packedGroup 6 0x3e048800f0ede11c405781bd05720ba424a8c430afe174c343853d0642262c290816f0cba116c0f6415990ba216c19e8858815f024415c84950596174c498847107ea02bc3ad82ad05261ecc1d480f302b102be048800f0ede11c41d687c5181203cc057431d871a00c41c9409181222e3a01cc22f0b2a0c2c14a87371586098401c8a5281230d0415c830f1802124c62186870b1e0c842bd849501220ab45ff85ad0a8615fc20284cd0992117c5e0409182de06f4174857f0a4607b44ca8091042e081c04583ff1542302c142831d0c6e0fd46614341971e163c249857f0572310c28180a9068203cc23886f486831d3c5b5845308a22f6c1ac83570116148404883411831140e24a83f50a050a4e14985d28aff125420183f5124113e62bf873887ff1034226805b0cb10ae600782b908e217dc3d2876f0dd21f144c5865d0be632e405e8c790f861e9416c8d4287e313e44c542b9801e125423885f70f821e943b783f1093619742f980c90f8a32e405e89a905b20ae42d98cb50ad6121c21b83ff144e23aa338c5d50bd517de1fa800f08e2126c32d89a5130e198c2f1865d0be633ac2fb82cf0e62292410b870101361db4052859519b61da22fbc0f30ed60b4c4c48281017a0a1408f812d0ead150e228844d0212281a281c405124113e632e86630bc61c02203c4070fbd12ee0188670880f1dec4f887b08753126c19a865b18da1eca1c7c38f07520dac44243a992360de4440438f921a244c1b9887e8597163c2e9408b89f2022c01040c5818a1dd43af80c10f5506160de82ca81c30bb401086c501ae051a057ccf105ee0bfc3ca400f801e2e3c057810b097606143b040af801e1c740078b8f0b1e124c176840718361d8408286c5131a09dc53187270e2e02a41878a350a76150c103852513c1003e5c783a9015e2e3c249858f001e101a057cb8f0bee12544c68403080e02bc07087ad143a0d64026838f0726140c1a840af815e28bc076802d13d517de3e3845f05da04fc4c68d01171e163c0798493089a016c362810d0dea17da2a1c4a70a851f6e19887d28a8712ac254823b0a851f560298a1c880f12544c6840715ba24821d4cc090b1e124c206844d00b6122462e80e305da1f1c06a83a88f8f0bb40a147618b1e124c3a78451082a1d823d6c2950f59003e228800f01191eee0d88ac907211eb6186859905da31044788ac3037e043c08680208f3b34544dc84ba8f170be432d8c0f0cc517de3e187b307da0cd2007c4530e9e0d6400785f68eef1f1459387a48ec31b142fb474d8e9a2d523a7c45f15791d365838c068e970b245db45218a4614840d544f989f200823a0c1bd0442079239fc59d0b46098239ec41308a11cee55884688e730d1469744f994c61a321adc1bd04421ce20c3c35b030e13e239cc2ed18551c46043872682db06f411089d5042605b438847378216005a109c2a90442059403282128e630b3c4e8472782121c9a362c0870d891c460438020811b0bb422f84150bee050c04680ec898b01446574003933616ec4d289870e2233245b3855f098a16f4001472f90ce2c9c42942af82120aba395c40d090e2c2a38fc0211836168c38f472980a2114a393c10500411c8e1f687d88e430414066812c8e3b310438e471f804201b45a7471d81b2033c59e8087004204246604717810e01fc23085f6801f021c00746ed85da1bb2387c013000e03b2384c53315cd1b1604680208ac7104436244178ac602dc20b4707852a2afa180c46f06011c1629b8af68e030b5412582808dff0b6409d46fb8906127c23446f98a2a306237bc4690ace105a13bc2ed04ed1bce4f78b26875f088c1d746798be626622b9c0d90259129606b808d1a8104d626285730cf21292002c1350009175609a85d4800704d400144a5826a1292332c1350cc903a6074889a8b6f11dc2b885b68187030c50944f5871a13d453a46ef959629042f6462188fe18820ebc9a903ae189a375c08119751b8e01a865c895f08bc57c43d187a233cc25746e185f21ab236ec5710ac11b6e29b80a5149a26d457b46d985d20594117871c8dab06f44fc8ad70a5e026c57b46c985a227a2137c2f905a22d0c10c899082bf08740af40e584de1f842e580e484df1b2436a877704de1f1c16a8d43131a1f5236ac6c908e2072436c826f0f8e1b4e17b8645130e053402184711316027c12e865c813b010c04e825d8be626a412e46cf85fe0fd40528d3c8d93039436485cb0fc11b362388d208d931e2c345c51b05be291a162c47f0e5909be2e680e58fc60394363879c84bb04d4170847f188a04ec59d80ad004e2b020f5c303134a266c137862881cb1f8c072821703d61e2c16f821f0f8e0c1c14b87bb18ce1a246a786cc840708bc1488a8c83d71f8c0728203042e09743d682db058a06f41838a230d122cec3ea809303d627f423887e084bb30b43e382d5042e080c31787bb118e09743b0420384061f1c364868b0f5a080c162c7c7058a0a1c65887ba8d17080c3e3868b0d93087c3c5468b8d161dda101c777060e085c17082030f1614fc63387bb053618b229fc47f0be21a2429f863481cb1f8c07286c90f8e32ac3d646c98d921b362e887e08d930edc3f146c581aa283a0f5c307037a088c0f58a230a2a3182072c7e30d921b343f08b4b0ec203943e38c5b05aa) (ReplayFast.packedGroup 6 0x3fc1f2879280e70bec238849919e22da432e80fb0be609740398b988e57037c156872b130a26da338c67117060752338c68b1045077e3388b7c800b010c002813880f301cc12e4033806601e40ef4497881603dc23683f5092e196c32e89a50c92176439b8b788acf11b451b41ff970608a447e417782ee07fa11dc56704751d7641a886d186a27323a5cd430fe51ce60b58cf88df32e6431a80810df112362468c3a8e6f0f7c5f647259a9e1d4a38ecd4f0ecd07865e781e114a11c6e69c883e8e2f0aac2d642d196ee1fda0ecc2d10432076238ac57d18c50b5e243815e839b0b5c17f81cc8e270bdc5e9470d85fe2bba06ec48701b9184e0818ca088470b6c2b884770c26102c21144db85ee28b43188633134a053404e814a847f11dc58d41db88fe34820e6c1b90a36076c11f81cd09b51c1e0a5814d013e1c16021825c8c2715c45f241db8c26090453d81da8e03345c44546f580760d32089c05b02251bb600380e683f71a6c2fe81fa846b08d40688b028dd30a8454944db8436136a0ebc2d5050e075c688463985f218e236bc22d050e32422e4c30d0b91055e052870482ab05540ab86288dab11ec58d46b988f627ea33cc1b9043226b2325c8a5165918de29a83aa8c0f0b5430d4605861605fc14f82ef196517ee17086068bef181438d41ed82ca27540f68d570e29173e16181c317ad11be23782648b2f087c3a944f18aa624d2237c42707db13c44dc820e875b1d5410e875a815b1d8c2e887630b960eb2002c0ad00090eb63b2875b0eba09c616a859684a30ba4237421184e22c8a0a4c2f705aa07f201ac03508e205241d6403588e2052401a82510006217c43482d505121b5a01ac149042200d4128800307ca11c407983ad0dea21a2108c4710006094401a82110b9a0eb624c865b134a094468987c2842317344348855039711c417b8a450d6905262e6803584a2000c1f68871006a17ec435403584a20fb401a8471075900d6001825107da21c423884990cba26a46a7883b05ca11c424c865d01ee072c0a488510136088c01a821110410fb623881eb07d915fe2f885f30bf2266c32e8695167e303424d44af852a12ba18ac28b059e0c5229fc6971055094612883ec8a5b070c180426185920b0c130446f82ca1d02201c2210da90fb600180e484a311bc24c865d135231fc52c41eb860629620e5c2ff14b1000e1f680030eb905c617c810f05aa30440f581cb0c69043e318853f0a59000e1f6840305aa0fd400187b705122f0c66186368007000c00784030afe0fb408682f708e20b54087828b1709043e6908828821b165418582eb052a09a41178c430e0e043c33781ab021a09e426c81710042097c0e182508b8f0bdc0fe457f87da1dcc1d4840388060fb43e143a985a611cc17b8499170a0ea4678451d9352353a201c47107da100c2e68a371019100e00183ed076e0f342e6882108e2262c32d865d134a17cc5278b7310c2215c14d82e3095d0fe63258d4e8107147410f808285770b44167877e81070b444eb82bb01050fb61fc800f092a100c2958bf686030c2c52e41dd946e20c2041cb7701060772001c30100060edc36785cd10a10c061f68a4b0602003c3be430180060c0400785cd1a7e1e3a2b9c5330a6e1ffa1d4c11f0d7101fe531807e87130bec1c4425785da0ea2128c25704a10a9615285728af70ba43a5452385521bb226bc33f0e2512f600780e487030e042e744b5837a12f2192c30b0e4909a6185832483eb135c134415f85c232d2060c2d30e1902460608a1280070fd421e85230122057c2388003096a11c40fa44b585ee11c424d86630bc61ad432d89a5149e19744d48851109621141178a4b184a2d9c412856b050a2bf2001c7ff05f23424675849b0cb6197433189a51352178c0a580430005057e0488523109a12d4427409182be148c048846f0d8e21aa291c52305ee15ec238849b0cb6197433189a51352178c0a580f30afe2e9435a8bcb10920f94421457f88e2126c32e89a917961ff22bdc15f0a4711c4291884d0ff6126c32d89a5149e211c6a18331056e21040a5854381e60f92291c47101230bfc048417b85d205ea286c2f5043214b2138c2e104e1140e2d38b628743310c2bd81aa838f0e840e343518b46114a057c5a308a1003e00785c7015d0cf6363876886131b1c3c842c7814a1e820bdc9a902f5089e52687a083f300c41a8417b95fe19e2057c0a9001e089c1728aed03f215fc007822705ca02bc1848a05032e064c0cd8329058e07940f383cb078e0e32057c57f03f2003c1848a05044e0b9415880af06520e4c1c882c7078a05ea184c00f044e0b94238850306120cf419445038156007422d41f9867a003c11382e506520c24238849507ea1014055845b124e22a40fc88fa89db1ec4064877a88b728dc3d043a7944e272c0f34239837a32dc0de863b03020c8411c808a8423088c1d38189042110ee09088e0883b124c61143ad901a34ac43043a994d21b121acc551124d0d5e018802d08650d064dc8adf04fd0cf6158800e80ab015402581b2822f045c44142cb894e228215cc8bb125e107448842938a1a14920f6c16517d627520dfc8c111160474470418d8b420e42046c40d0119043e0c4810f087501fe01086c500fd05be0df8716815f28142d084ed031a114a048c0a519d1)))) (q (q (q (ReplayFast.packedGroup 6 0x2e605c823a806b046c01a4209841208e2136c3c10a3d00e60868038827704ec1fc8b9504da2ebc3fe865c84db1a2c3c38367092611cc1fc84870d161e14136833f07d2126c32e85f3135211b21b3c3f90926197c32e85f306ce11cc243849507f610141708a09173217ec28a80810d05124e09d83f9172a1a2c3b3446d8df217ea036c06d135e00821fcc68b0f121a2c2ed83f888d72c94593422b845609f21fcc0730efd0f7e06d840d006e2a6213fc2f31a3904ee1718ba10d5604ec3c782f700e61dfc15d865b0cc626942f189870e620c6c18c80f30f020a142c8827f02fe2e0a09dc6ab07be01cc15d8471093611c409d43df85ee01cc15d865b0cc61e2c2f187810e8a0c6c14282170b1a18b43be42ff861e307a11ac30305fe213a081c103046904be59f852f0a81041e1508107025d0cde2c882ee864b1a2c4194301850e2f4210dc21b0d1d03be33380ee85df0a84670830b0c260082171c68b0f050b262438469073e037201bc0db09122a142198579006d06361b2818c838b0b3c0e24261853a2d6a0ecc81d15c2205a0e2c2870c71051e55a8b3d190e343406c82ad04d209e45c5401585be005206fc6c3095d01ce11e807301f5032e28680cb03b101e63448693134a178403c40058be6001203cc14b000b26940a68155000901ce5d0800300e60ab406f865b134a1f8c32e89a9000601cc2be80df00f20c9410188ed1a9e20da03cc00300e61cac072865b134a1a5c32e82ad01be147403c85cd044a20c418382e31336269451186fd03060b242bb826080e7051c35580730006051c13481c501ca11c417b8cf101fe1e02134c0d905d608bc18583bf1a6907160a38313092a000c03980d904f2174a0a3c00300e611ac06c81470b9a09e407282ef061e0ab406c82eb045e09a469a84d90389051e0a38301066e0fe41e8cbfb0f890c060728337106e30e4101882a828f0c040018073055a0cdc0a387470f85051e06780d905d62db424581470112023c16ec72705b90c0619b878285df126432d89a50d2e1eca16ec065025d04ee33886e480f314fc41a40738d161d9c345847100e6010e17b82e10932339c678865d008617cc04b8079027501ce170868b08e2126432e85f3135204e42d980bd0ad61ac43c1807311da1e0215bc3df088509e61568c430b1e1a1c29e853b06420e8426585ac84b3014c63a41ef967a2ad46868c870231077612c81ee838721ac570885a8007000c11e80fb0c5e08f407d8003185a12f40af87ed0eb611c439b875882bf000c11e80fb0c5e000c0078115097a03dc465400382be000c01a84710eb60bdc16a8d210e95000e2e6800315ca057c3f9823d01f60c1c1538035101a30e40e1822f15b2196c5fd88088387200c3a387ee8007057c01a85cd00060b74406415f8386057c0ee875b15ca0bdc366846d1a421d4a0e1c1dd02be2acc15b84711a56034c5b682eb047a03ec0e184710932196c32e89a51352353c4178d131055070e185822f052a19bc13c830104be070c0108189146205ac17742b7847a03ec0af810d0d5e1a2c3c041dd82be077415b8b6d092608f407d8307054e0bac11785cd0cde09e4476830107a2070c2c18be1165603cc5478764892711c430583f51a7e0cd43f742b783ba057c2e68c5d08e20fd469f849b0ff219744d48d4f0acd07760af81dd01ca11c40f58a59093234ac15b865b0cba19244d48d4f0b6615ac2498b810f01124e07b84930b9a23b441f891707a1124e24b882c83bb057c11e80fb0b9a04342388d2b0d1607720fec44307be2de20afc1fd08e2057c24987eb0e5a1f9a249c68b0fe21bc436941fd82be07f42388493096e1a2c40889ff102512de238823d01f60ea434588371a560c94415449388e20c0c0f584930d6e206a249c47103d60ea42bf875d106a02f42be84b717722192192c591064907f60af8471076e124c3458811102a0b5417b81fd0c8a261c2a1880e89270ea469c868b106e124c41942dd85c60b743fb87e718721eb43f742dd9a9e1a244d489a50d7a182c641415f8b9a057c238868b146e1fe20afc2e302be1a2c16e8655102a197c2388d2b0cba12bc418465588e207ac409857f017a1acc695882e85bb11c416e81eb0e36205216ec8131a7220f20afc2dd076e20542388d3902be20fa2bfc47105c215fa16ec23d01f60edc16e859506490b7632a857d18d61c543fd80bd08e634dc16e46559a9e1a2434989a50caa293c5fd88628acf159c3fa47f3806a000c3ff880a8fdb0bdc17d880085a3000c3f982d10fd9209651f8cd8876b14641da473986e225aa0e2c575038910fe4498877087e22221dfc66f04f10b261648739077d0b7616e84730271208e4b3843f11a920860e1868c8bef17dc386481f8956129c2cd480d901a1d1c3fc4123824621da366c6cd0fe9200e4018c391019202601a8baf10111ffe3a387f68ffb0e946aa89a90c6a1c723fdc815096e207a2bfc57f0271057e243815f14a91fce01a880a8fc72f144c346b79a42204a07dc6cf01f5124e249858f18121adc206871507fe113450e8a25146518de28d82df0c6d080630089a50c3a18c410047e1939a097207dc79101f611c422d47ad895e1af207dc5cd01f519c62a98559075503ee5c7867101f61e523b0c0d90ad61d0a07dc4bd08e203ea39bc6450d2d03ee17b8cf101e6) (ReplayFast.packedGroup 6 0x266c311878d15c206f43f2830f01fe324c64b827280ef013c09d8003006626343c680770ad615c43ee80db086e0d841a28463081e174c19085c880ef000c28d86270d12266c03b8c8b0fc901de667848b066e09fc267807719a104ee027800300661f5c23d8bcb05ee1a244d2899b02761f9459f8b290a5e160c1028b57174504ee001803304fe0b041cc831f16ba1f72027c0030f9100d600186d70f7900ce01a803316961e4401985d1009e00cc5a580350f4a0b5405286790efe00cc5a58035131a186c3d4404f8066172c01a8b4b0f6100ce001879f0066013c2e680030f7a30e43f24107914a16ca027c003006a00cc081843d0f921ef407f804f0f1a0864001878d0452146c55a81ef0a562342027c00301fe0bac4c687d7063e1f7420585f6806700d4150803305ce0c14294810301b208bc554873f031e327a019c03502060bac06c8b811a6a15ac01980030f921f943ee82d5009d00ce17580d9054208bc55488f1167a2ad4019410380061eba07dc51b0a3220e2071cb270fb9038600182f505b61f5c3de821d08f60bfa020c98d080100d60208035142a0c4c0ff407381b617b415080728083038402087a108d61e6a020c0e301c200d416d80fb0fbe01044c6826f0f1103ee5938689133600d417b831301f62e0c3088b43039a1e3a07dc40b090a0bb40a180bd1475038e00180e10fba1e7c67187e481c3000c01a85cb0fba1e7c00184770816172c17b82db164e1a244d2864d056a02943868399192603cc3eb87bd131a0c342c8822b0f1903164d8808e80e7040c197812c806b01cc01a85d10f2900d603985d1006901063ef861b0fa500d603982db006a186c02087c280e7000c16d87c90f3e2e542e687dd0fca15c4027c47715c62d0a020c98d170608a405485b901561e5429988b2806b172c3e5400f8b2a2f9a001c495001e00d4039800303e60ebc2e94035809e010401a810707f5010602080c5009f00d4027876a818b11cc01a83330f49010601a800f0f6100d606280e101f6010407184730932196c32e899b0be62dcc09d80e505ae00d209dcae10eb1038e23884990cba26a407184bd02bd038e070804108e2126432d899b01f6013c57081eb0fd1010607080fb0082038a07dc0fb0cbe197412582b5121103ee07d8209009e11c424c865b13362b843b640fb841204ec02781f3001e206423884990cb6198c4cd85e30e6212b40ec40e183a6038407d84730932197408389a90be62dcc3924107820e07ca0afc04f0e3903ee0e980e3052e07ca071c04f01c5010600780410ec903160f98471018a057c24c865b0cba198c4cd85f30bc6072c16c80fb16e61bfc0648ae10102201409d8a47049614540be86d110b903160278471093219742f981cb19720314070c0e103a7003c5c741cb809e176c3ba415f809e003c203410784460b94371865e81f708240278473093219742f980c51971038e007877a806b00d40278209097a0b42070c1f3053204ea027c47101c2013c0af800f146e1ec2070c04f03960edc070800f0f9503861e681f2809f003c02783b70ec9013e07081f302760824256804f115e1e943178c390f6503860f9813b095a013c104800f0f62263431784710f7e03fc3918334809f082402780fb05f2084c0e9847101c21b5c52a89a90085038609d82ed06ce021c07180db03a612240f9810305de03842c18107173a019c56e421384121b5c09d81f30bb632c43dc404f81f604ec104804f092503ee11e800f0bb61f7c0e980fa841312f409d404f98720bb41b380db0f660a8408186c5020e013c5d087330cb507ce367847103e5074e0e9813a83e7003c22d40fb801e1f6419887b080872f2c3db400f81f6010c0018073001e06f4174830f180212540b2821302da08844ea8c4f1842299c5c4807b04161714104848d13910756174816517621484627404383aa09840f9804307f20ea43b540438392075413081f300861daa130c26103aa1012130c98d03e6075416a8d430f5107ce0ea85cd0f4903ee07d81d583aa0b8c6af84bd093612da0eac1d5097a04ec0f941d585c6075413083f507a211c42338ceb16de026c1f8c4b50b2d09860ea8487059e0c0423883f105ee11c40ea876d0b2219144c380f304c1121e23883f10ca21da2233c2cf06021d621e8c7510d4a1d54120c2c504810b8e2e683d103aa173424b848705b611c424a876f07ea262c504865d0a2a17cc2fd86ff08ce1baa0f9c68b0ea5075625581f302760b8c24d859703a9126e167828b1abe0a0c35d80e483e70b8c4c683f508e2126c33185e30e6207cc675809b06621edc25a8798895712ac00782e3096f0bdc2388d210bb61e22255c0e505c6176c255813b1abe0bdc36644ab931a176c3ed432585861a32171c5cd064a12ac4c682e2864b1734192813b03a60f42255c0350662201a1e8c3310f850c962e683d1131a176c19244978b9a124e2ed87c487a3173411e83d10cba26a4198872e88db087c3c4440580e60fee1fa8d3f0efd0fe609d80730ead0f064fc817f06450d9e2448cde857b11641f14037806e2d82021c4730085090610e84da800b001431941f388e20bdc1678ceb1492126c0f9865d0cc60af44d485e3184a090414042ff8a320a1c588424f88ee093a13fc29f05fd08ee167827e847312ac302423585ee08d20afc11b02bd)) (q (ReplayFast.packedGroup 6 0x1542d08ba2823306f428589e08213152447141078b821a7434f85dd0bbe0af422040fb856a04ca06ec48f07b1036e00187c90f7a0a1c3d740c780da00cc154852301b203941188b3d04ee021c16e86c4817f01b4291823102d902862428bb4810b1c6403ac47f05aa2dec55d80c113b218c4319856d0ade145c28c861902aa17cc62280bf018e09143148075010a17ac2ea81bb0cca028410e853102ed03263188633134a1c1a033cc8b18a6032202bc057155d001617b847f05a62dec14180050c61010e01980e5002a123c2428a8707d2172c036806701b602241ec879d0085036e00a84850066039454383e90b9601b4033848f080203ec06b804396a2010a06bc6e9070a345200ac0030066039400a87d701121f7423b806d0f1a1ebc10f851b19921a542f1823b0f7a1ba4037879c802b000c036878d00660394001847b043e2d3425f83ef002a1f94327879e8113036c603840d063e2d8463c80e30582022406b8127169203742cf872881f701b401980e5180e2d845aa8343147a07d2071cccf02562a94044872681c3122c0478021064a051206bc48901b610345b083570e9a1c840968109011d03361e28aca818b1c04062897506ee2582062c37b1a0d01de00187c90f1a08643cf406d8066039401a82b30e4212b4036407385da298c36281e480db12941578021015205ba01ac03301ca263413b807300660394176831f006a160c2c780030f5e1f943ee86f30b7500d601980e5006a01b4176831f00ee01fe13b82ed028604fc388874e80ef02f400187af0f921ef4143807680db09dc176859502160bbc3a78087028900d601980e5006a165413b898d00da01ce2428a8703ee0044009871f080100d6054803301ca09dc176816f0e4e114c5b5874f028600d4028807280ef000c3d787bd049e1f72039c277006603940b7872719a901b600187af0f3e03843e4403d8006038c3d7403581ae033403f4033806600d401e83af04d210f40f782a4807b000c01e8035006609a45a5878d0f7a01b43f2864b156a1f5a036c0350066051c01ec003006a03645ee803304d22d2c3e487d70f7a0b5423d803d0fca1d84083403d800600d45a580330f920bdc13487bd01fe03645ee87d7006e053c04d82ad18160c3c5a28a16806f2f342fe4035806a174401b8035007a263441385cb0f4a1ec43bf80670a360fcc59185330f4e1a6c1d589a908ee189c3d5856b073900f60368037007a00d42e587b10f522d343bf403d806a00dc50c80810f52146401e406d806e1e92033c7b116a21dfa01ec7a90d722f2a01bc0350ba200dc01a85cb090a00f44c6806701b60c7c5b082cd00da169c096813301e60134047856300ee031413a8072818b00d42e58037007a019c18f82cd16c2121406d806d00ee16743d98587126101de3e583010f7d01b61b0843708c60f142514067806a00f44c680370b9601dc033806c816b11dc6904067806a26346678485087a0ad403386d700e71e046b287b480db00d42e58037007a263403b87b3114a1dda033c3d907fa01bc283846519ae0e4c33e81b0807b0ad401a80370b9610f401e806d018a1bbc05a806700e602f46aa80fa80e701cc2f640fb81f60a1c0e2824f08d903ee21187b880cf14ac033868913362b840e181590a32258a062c0db16c201ce6438072816b00d401e80370b9601de02187ca80e717b40968d0d023101b601b843d00da1aa40378507019a04c408c805900b61eea021c7bf0fbe1e3c14382f30db900f601a81f700ca00d40fb813100b2014c0798a15007a28640408033037a00dc2e5822104160964178852f00e6010c54587d107d61f62021c0770b7e1a6c34e89a90c4a05e40214077859e1f443ec83b30fbd01ce01a8a150b961f2c2df869b1352019e654872e807b00d40fb8067026200cc02c8221193500de01a803d00e600dc036c0db0d5100f601a8033087a00f4667898d0542121463989b1018a00842f68ad5073e0b040c6403d806a00f43778077054200cc18585cb090a10f40bf89b103ee14ac2e7806d042e02d407d8a6b014e081c16081c704f608e40c5859d0b42137207dc2150a5e27d44f9858101f60b3c4c940fb8a56100421e80fb02be02f421187c4816b0a840ce819f026604c42f385ad016a2a32036c4850b9e05fc1858ad7041a15945358a6713e60b042f6817318ca2eaa01ec035054200cc036813b15aa0b0401e40fb81f62454593415f826609241c3824d048e2562036c1f7143209dc043801300d901de01a803300ee01cc50a831f058200f401bc401006e118c53e4077854200d42428033087a01dc0ba85ed15aa035c06682c1188e00840af839f031b0c2c0bf8bab04f62b442d08b3703621bec66b415f806a05d456a82c100ee00cc2e5815f007b0a84185817f046e01bc5d5827b007a06320bac2a1006605d4062cc73018905d601a80770b9604ec0afc4010a561f446aa83f312ed04ee01a8077190e299c24280330b9e10f4150830b02fe01bc2838215155e1eea03bc9b303ed00d60818033006a0b9c339403580ee013c00187bd05e60a1c11682db006604ec3eb848b006a03fc3f2830f131a1e3410f851b0ac2073c30881d70ad618c43ee81b7134a188c06d8c9304e610dc21a809b02ea0d142078321042904ee00182f3006611ec28c8bcb16221a2410b821f134a) (ReplayFast.packedGroup 6 0x97c0b08039029e01dc0dc80cb003602045cb81468197024402780cb027500e600a803d052a00dc1758b81027e14b401c830b17c203946a48189081603cc2228a3081b3005401b803d131a051c317814f0122181c02740bf807a005401b810b02f102460ab8015007a0a3c363809080ff11dc20580f7134a19240fe864c807b00f405f80e4807b005401e80370b9a163c027810301d2036413c814f0292051c0b58bcb0d22185c03f8b3d16be04ea0a4c015020603a455a80368207055401e85cd0292013a05fc155006e00cc07480bf0b9a00f205fc18b009d00f602a8015006e00f41538ae5027e11dc0488637168604ec34d898d135205ac2d7856b02ca343c4cb409182b2005201ec055009e33340278155007a02443a480e881230b5400a803701b22f740a3861b017e053a01ec04f02aa04ec01e80e9006e00540bc813b0a360b5462e8176807b013c14482fd0d59005601e8091009e040c01b801501d20a2c167898d0502051c0bacbcd0c6500f609d8091009e00f402a82f9020600dc00a818d01d100f609d8091009e040c01b801501d20a2c1678d5f0502039431989a9007a1aec4534091806e0244173810315da05d42e6805505b605f45a1861b1a661a6c0a380810c2a263409d851b165d05f601b809105ce2bb40ba89d3007905e601b816d8066039209ac8fb0a9e240a029c0530ba204d43e040ad85ee076c0564135826a1f442e5805282b7092c03a413d85221b6208cc2f90d6a18c44cd828b1abe16ec08c8282826b0be409a8771163a0b4c17c831b02fa085c4e2828519161a6c17c8bc902f61e9a09ac135131a1b243c24135826a1dc417c805306261f3416a8b3b083e1a543cb89c50bc600d4007831900060a243da413585f2076c09a87b50f9a1e1420f800f0f2d04d617c81db0f9a1e1420f8519182a27640408285050e1e9c10b81ec80970a2417c82d50cf6012a08cc0f30b060d1c07240db829632540a640c9823a000a056c2f7019100d65a58034813b0d346a2834a812305b401b407985a6309431a856b0a2a1d0c57e80bd027a15ea025c0c10e16277c0dd89d90abe14242c28134806f024402581470db6012c0a380370232053c2e6811b009e2f34320807902aa0b14201813a80f3013c5e6863305a60bdc23e86bf0e62056c03c404b812200dc08c85cd009e194416282f7029e04ec04e810300ea012c06d409d858a04ec15681d502ca074a048c0370232015404885d3029e0acc0ba830713da297c194813b058633140bc4091813a015201bc11901d207cc01b814705c202b402a8091009e273c463810302aa0a5406f8c5b042e080c0a7807702f607ea048c09102060a9c04e8159829e05d452f409d82b211fc31b809c812311fc04886211a4a03cc07a85f101ca05544cd83050536165413e82c115da14e40ba40ad8b9a07cc074804f05c211fc690867b0276040c17481f7029e02b409f81ff01ca2e7c2e385fd095e05520ffcc430d0e103427c8320815b19ec08180ad01ca310c0ea41f782b2090201bc037023107d62f986331a4500de0f980e9006e07dc0fa847d074a013c1088055181205ac0ff80f3114e107c60a86a7050a04ec10b808103da040a0ffc04f02d627620fbc2e1027e312c2fc869503ea2f2c02741f58b9a084402a4037806e07ce17b8303009e055e2e68054806f03a4072847d173e34942fe81030be6055c5bb814f027630b401b804e82af03a40728b9f02ae18020f7c40b164607ac34d869d1a5a177415b416985d608bc4788599083a2a542798511074205a412f410b81b2042c66041cf87da04020e6ccf7039a073c44441eb966a2c8a0f2cc3d156d030e27480c283b323644a781211111075e148833882b711ec5e586910c7e14641f783b107321a4c2f0815b08362d6204ec53516862a2c4d0809d0d35074e17482330aea097a0e7c36f111d07361bd873882bf057c45641cb88be2ae208ec8bb1106047446541c588c227da0e1c74f150d06ee17c8c1c836f103420a80ec8363161c083419f92e6155c4b8418f85f21c220c6c28b0d59037e14a822f0c62037c31940b9817211a20c5cd13051226943188b6682f300f44e68b95023105de11f813e82eb08942e8814e82e7135c2328a8282df129c5bf41238246234a0abc5df02ad05b60aa82fb02060b9c16d816d01d201b418f813b027e05bc28d85b682df08b43448629037219cc0a7416d82aa03d417d85cd00aa2c0435086030e1a0f340a7416b8a32051a0b4c16b0ad1059e1c58031069d057e1ed891c818709ac2af84c70b120004340860f14c102b607b80c28007000c056415980061b7a0aac0030f79053e001879e828f000c3eb413f80061f7209dc0030f190466001877881d3000c3b1405580061f92029c0030f9d012e14e8221001e0f042e1863a805f012c5ec400f93f20884029802f02320b0411084b502fe0a7c2838055036601bc007402f8442014c4fc802f02320b040bf830b0b42327a017c05313f2088408c82c1005e0b2c13f8a20805f014c4fc8221080212d4567809b02fe07a40b48a27005e0a741918d4d01d2268c437402f8442014c0f48a2713f2100401781bd096a0c2c09d8c4900e104ee567838f01d21f32017c9f900a608840b381e902fe138c264829f005d003e0bf8a730616003c5154053853e088425a8a6700a6))) (q (q (ReplayFast.packedGroup 6 0x542478025030205fc10482ed090a1b1420a8c7d08a1006e00a802d004a05fc10481150302088417681bd005626340018059005e006c283805e805700b4012818105da066c0c985ad0e82313c26880870126149425c802b19a5017e330814e805f0e9c4f38d5a805b00940c082ed032e06440cc8741189e095c289801b8cfa006a012c01505da12140a18015005e123c012802d01be082402f8a91143a29b404683fe80bf017c00a802f091e1144012802d011b16840ad405f802a00bc104808c80832c1400a402f931a005406f8209022a00940168003005e00541048003007f03dc072402f81b621da012c01505da12140a18015090a009410480df044200b4176898d028a2a1c00185ab035e078c0484025802a082406f8221005a0bb424280410a0e0ff40d78003028a021c0f180251a8e195c214837d005e1f5457d803f01c900be00a8209090a017c10781150a1e047a012c015005a082406f82210a0e06bc1768485028a078c0018025005e083c2878091023f123c234409181ca045401f402f805e299a01fc0f7118a23342ab88ce804b00541048507035e0bb4242814503c6000c048808d0d8a039408a85a3007e24c408f80f702d6231449480250aae235a0b5c87b10ea155c43c402d8442005417681bd090a05141eb820b061e005401682ed090a05141eb820f02f600b406f816b01ca22c46ac417b80a22aba016c01501be05ac1048485091e05ec01681b7089e1314543417b802a0bb4582416b802a082417684851a3230fa0adc2210365053e22981d901ca10fc0a7816a80c7018c01a401b8722006a09ec0db110504be50c8014823f1384494410f821e0d8c00d410f94160e4204cc515039900ae151802b04ae026206fc98d001d036e4848121119501d626981f8809708846374035806a06ec3e1403580ea1dcc3658035015a2d9a01ac0350f5204f403a87730d96036c3db804b00060ab408f878705a6304423f85bd0be201e206dc13d00ea1dcc16982f7006a1ea414a80df0636085c06d817b0c5e07ec3cc40db80ea1dcc16982f7027a00d43d480df0636085c14a878717c618b40874075827a00d43d482d5002a2d2c00188c70f6e08bc14a8075134a2b64640830b041901d601a87a9002a2d2c00182d5118e1edc5c087d308ee0a5411782f7062618c4344831b0b6615ac1018afd19fd00d606d800301d21f640dd87c3002a00d43c380c1058a1dca01ac7c306060b6c3658015039200d43b9824102b601d45e487990c660a1c18d87b7042e04ba06dc0db027b03a43ec40db85b600540dd87c3138604643e940c19696010a002c2d3000a0a1406087b1049617f4319831b042e036c11340c1858a04f43c7400585aa0c6406080050c6615c43d884af05d20b143c74005802a1f7c16a83190c6218cc4d2842101ca084c0e48d1300ea0012109c7350f1d02960528792841b02943cc4209969601b2103ca6700fa0f52102c95d1116053c4b441d387ba0d72008c4a703a6004450f41ff953a241a0fec2cf0e2507de02d8a71022d07ce370876683df05a458641e98a361fc20eac9b915d22a8c569868483a712a41a283a282c312840b08928839b35440f641bb8ba200520dcc3b9085906c60748764831b2b3405480ab0ae622b20c4c411086905f62cb875a81ff102c19640f1881603fc01c80f11925048e01c81b0806705f43d282db002a00cc3e28189091e039424887cb08ba118c2998b230d361a7c4d485df02461dbc4c687830a3616d42d884570ad610c419f803902d20f8a091c01509221f2c591869b00661f1422e84630245062e1fe8a5082fb00cc3e28463175205f43b741898f86005424887cb0a660fbc248849f12f227cc2718bf682fb005401987c509221f2c181848f01ca11742318b9b174e1d6c05e80f7142500ce00a84910f9614cc24780e5083205f43ad80330ede11e420586c1031226a42ec839b13462a2c4e687048313005424886470f9505f600a848f01ca03dc24887cb03de1f120a4c14912510586488816112410276018809c829324640a4891082f3117c3a78adf079d05de2408a9e82e3123c0e5899d038505ae411895a80a70de4029416987e6014a0b3c37700a505861ba805282b30dcc029415786e2014a0aac36f00a5053e1b6805282930dac029414786d2014a09fc4fb00a504ee04483de826b11ec1da41338892105a095c4cd02cd048e23f85fa823f11fc0b8410b8d32346c03b410380261bb2074c5cb002901fe03f895681b3162c39e40cb890607a46a383d2819311dc52b842480bb13dc02e848f1415031629985370f4102fe1af8ad30262322205bc133022e000a02cc4d500b2048a048c0b3016e04ac064403d807a015409a407f8876222a03bc0c5072a014a031c3f700a5016608f812110e501562ad8358809f013c48089250ab624ca027c04f0aaa155c47d404f91fe1564491403d91fe13c44914025804a13041bc806280730d54029403787260734029401b871e014a00ac03d006e005414a80bf00360f94381816900b229c400a8037007a2e0409f80bf01d20a54048801b02d2039423b82eb009e2c642b58c2500fe1a2200dc055002a00dc01e8b81027e0244027822f05d611dc00d856b184a1a244cd8b43029e0c2c1df401b80aa024402780d902760be400a803d052a08bc01b82eb18be) (ReplayFast.packedGroup 6 0x1a62032c06508020094072807b0b42356203dc065080200940728d59056a04b40328401004a01ec0398149077211a40dc8b388117017c043406180c224a2008c077002200da03ec4b30c560362035ca611271011e023891880cb05a4490403b807602cc4df8d0a80c70d7c132801319dd011e49481551241011620080450596040402284bb018101161658047016e2b6c2008077008a16841328ac50311011e2d58401006e01dc0238cf480a7220c4948053122101864418159123100460308643081a035405c846900220d3437a800702ed0186215834914720d2c2538b91006d01161028045110e051c444404781b6190c0854045840a055c0b3895a804b00841a980d500be056c022840d06ae06640128144808b06ec023802106a601140e14047808e04140268125003e037c0478400808f00841a980450292066c093843d0b4216944988047034e068c0318944808f03540108353008a05242d0844d030a100409285a50572049c0798cc701d214140d1850104c606ac023852f1516101a023c1c108da1f12022c03102562c5c1a780e913e630da015c781032e093a012c0d50e4e11240b0402183760094037804502560ad40158020808b036c206840107720602010c02500de1e74032806b01aa28e41a7845500be129c08f80cd07722f6c010808b104208a40da402b856a03a40328025067601bc3ce806b01aa01f40228171025a00ac0308049017a26f409d8191081204ac1a785ad13e62b7c023809d002a1f142b8851b019102760c880c70f061e243c78303032e1842022c2b5004a01bc03580d5024a027402f811f00921034099812b0bd216b2015c0d5015207c4032807d00d60ad4074802500de046c0bc8171025a018402489bd081a03bc095834f047a16b44f98adf008a06540158047833e15442a6896e808b030c09f804512a62374023893c818724ec4b8895109ca236a022c13f0a92255449f804711bd00ae4a589470a922522012c0e1018601bc012802b026e0524032806f037603a402f80d1056a1e74035811b140e2b7c4dc81010b5a12cc25381a90b02081c11e80cf011606dc022878f058a1dea022c533130222d40228942826f035406180e100ca01bc012802b037603a402f80d1056a1e74035894f15be26e408085ad035212cc25382070b02033c010808b02c206dc2238c1905ee0b540968081017a054c0d68217062e18cc2f9813703e61dea0d4c0d500be0eec5ed802102c2104c223816f025a334c2eb8a630365038601281bb01d2030c02f82b500de1e74032806b018e1c84070808f0136081c087851502de0b34080894f03220fa40cb87b30f9607ac1338af0832f031c00a82870f01064609780c70efe00543d2415381aa16b45b5825b01dd030e061802481a30354206819701a20b22061c06f080100ae0d481ff033600ac0f88a9d0b4223d4498843d04d613a40a9860d0ca616242af85a5123d00ae2828501034e06ec0cd81a3004a019403580d5087a01ec2d085a5005624c45ed80210092104c0d580630322071c12188f511d2030c48f41919706104c03785210801018e47288f301862412022c045051900960378183004a064403189208387070c0a441c594de153c2a5897c8387168422941b78f961dbc3d98b330f0506ce18881dc82ef02e40bb80090e7506be19588a70f95058602f89da82530fbc01a40fb85a6164a03ac99b01020bdc591878f000a07b43df87310f61009606d8025023e06bc03a8077024a061406a844f0252017c1658675020101d62d08189030a0354226805b030a03542d08ca70899009601285a501b603ec08f805f00ea047c0378160804b009415a811f00be098c0b2852a804b03ec06a8185004a168454e844c804b036c08f805f01f601d40b080fb056a04b408f805f01b601d41c6844b0b5a00945b241af80760f22060c9111232051c490401581820052024c049002905860b08014813b027400a417982f200520cccafb0029062e0c5801482ef05dc00a4197955a005202ec05d0029037606e80148233046400a40cb819600520b8c1710029064e500801483232aac00a401f803e00520c4c1c3002905ce0b98014830b072c00a4183838a0052050c0a10029060637d801482ff108400a416b868e00520adc3d90029053e57a8014828b094c00a414398620052097cb4b0029047e5438014821f2b5400a40df8bda005206dca890029035624780148173120400a409189220052046c3fd0029021e251801480f7128400a4073893e005202fc483002900be16989de8047008c2a9855b12fd008e44f8359128225ec011888c805b16746ac402b87062a5a012c4c909a216b200dc015143200940c1817f0056006c016805f0b3612e440f82ed012600bc0c9890e80bf00541768485092202e40c2402f802a0824049800303021b140bf811503060bb4242813d032206642cf8c4f021e144c06a8188805b0054012817f041200ac08a82ed025e024c001807b189e06440c9813c8057006c0128183030208841ad82ed037a162c016802b13c2323c2908292805700541ad8025030200ac016817f04120bb4242807b189e064463e80150412024c09e8002805b0054247820905da12142348bdb036e1b14694402b802a123c0c0822106b60bb424281930e82313c039841500f611a200dc01b025e)) (q (ReplayFast.packedGroup 6 0x180c527400581d200143bd402183de06c200ec0010ded006617e812280270094071401181ae1e72006c30305ee1f2a000c1bb001a02440008235058e053401980c504021e82000c00105ee00ca000c03300260034008801901aa000404880e508ba118c58587b1000a2fbc3df401981aa00040b68091001a03943ef8479080e18bc3df8697071217f414285f3135201e2009c00d01221e3c0d780f300ca0002008c0d5000205b4048877b001b0c0c65280010606052c005c0f300c900260108130800300340008013001600440398007171a0022008c0d508ba118c6a585a70861002e0098001001a017400880d508ca117423180190d32352c1c28a75086210cc33b84b115a2002c0c5817314ee31dc0f081ac80170354005401980260004006801101aa07dc06a80190b5a01cc5748b8d025201fa00cc059085e01cc03b40138002003400880d508ba118c2758a9d1a360dfc505843100b616a409e4001801a004c00080190026000400e800d002203540118117017e32245058a0d09fe16b2011c2ab0025007606a800d0142034c089801100320aac09e401981aa1a6454e8d4b070a13d438b40018026003400880d5000202840698255022604f434c838500a2058c005c129007e2322000c013001a017400880d50002002c08a805b02260d945698b8714a628c45058117057e12c427f8385184e075c0ce8c71009d0006000811d04aa04f2000c23d00ba035434c8a9d1a960e1427a8a751262137c2d389291502242412d85f5147e0e1c26184fd0cda19ac304854702a20004014806a80270044009801d01d600642d38a808033004c00680d500b6006200ec0130022007401185a7022d008e00e804105860afc22e81410f8e004c006805d01aa2a740bd83d7042a08a4281401d8026003406a870f0033282c25984a70b01004e00680d5002600643878a0b155e0d7c27f8073125a24842a789288033003400880d508ba118c02081410582006408e80bb0d320e14028808f0011006600680d50031004e006801101aa03ac0098019822a0d946ae8ad28027035408e8a810d322a740bd8385034a00f2006c07300260354072802d003a004c00880d501ca02440118d591242168c2d08a8112520c7400680ed0162153c4968143175622c2006c02301aa03940098d590b4200dc00e85a300222a0418e8921025201a40b185f5003228fc0588afd012a053c277800c8047004c06a80e51ab21684023401d80260354072807308c63564490859d0b4204a46348046802701cc06a882511562462008c0910eca0354072807300221d6c16a8023003a004c2f780311a35004e06a80e501221d94039875b00220b54011801d1252004c02b805513b9004e06a80e501221d94039875b00220b54011801d00ba000c018810b15461a64009402381aa209401140318022000c04680910eca0354072875b05aa008c00e89dd00ba000c0468091042e083c5c98507009d008e048876505f2035407981150cfe18c41f8831a803b356449085830b42263c2ad8928802302440c6400d816e0f82004c1291241001e0048007056a00340188071009a0d4407285a31ab100362d580070291002600385ab00c1001e2d58009000e1a640294007801a002415582b5000e0e0400880e915a62a8c1af80730166040c08e80c080231004003400d80120ac414f82b50b560a142138ad304ca2a8c23784a70962012c10b80e50a4e24ac00681b103d20b5437086390fdd003649680f70211001e15a85ab001a01dc00486690022001c0d881bb1546004e0098515079605a43ad80231619004e0b48a6e800f16ac0068077003a134c0048ad304ca0d7c2588013000e00ec27382ab01cd00ee0b481be803b00242d58aa3038a24b2008c5ab0022003634c80098b560ad4004800d003a06941c08051187a064c022804e803b00242d58011001201ea006c18300130a7c15582b501d216ac20085a30b4e003404e803b00120eec5b5805b00a606940f284c4801316ac07482b5053e168c15584010b4e0034024809d007603ac4dc80d500fa02bc5c98521030e014c0d284c50012029c00e82b9039e1e6a057c5ab01d20ad414f85a3055610042d3800d013a00ec02f83d50c3e014a01dc40100be03541c083c3078a0ee40658bdb044202ac057805b007503062b9892c815f02ac1c08111007724b401d8572813b0ad415584010b46169c006829f015e016c50f84a7013a0304548834e818316ac029409d815e016c50385ab05620ad415584010b46169c0068049013a03ac02f83e901d206941c081a10c3e0f541cb80c10136074415c883f031e20ca060c1cf170632fa057c5ab056a0aac20085a30b4e0034024809d01d6035406080ae813b12740b7809c8183100415a82b101820e0430f8c188183047449581b102fa304c0f44049856a0aac20085a30b4e003402f82b1050a26340248013000e014402d870f137e010408e83c7059a06c40be892b163e07a2024c40101aa0ad4059898d0556168c2d3800d053e287c0b78049015e10540478c188093100406a805f088e01241de8a9114f1003602f80d5081a05ac1ff8161001a29fa01dc0d508a205ac01d811c817307d421c40b783a6057a059c3c5021e037c17581b904d90276080805280f7017c08f406f851607f2032ccd5004301bc03283530042) (q (ReplayFast.packedGroup 5 0x56c28d8020800f008c00b801d000e0024017802500221d7c3ab86f3191500460118313003e010c009819100221e2405e802a804b00bc011802d004a0aec64585330d92277c34d87890ece0a142f98030805f008c00c802d004a008c645869b135200bc3ba8b270ed500be64586a30bc61a6c2f9853305a600bc193828500621e6c3d58cb10e621ee2018c479027202f45fa832a805b1d7c3a880670ead0066063801b159a268a004c007003a006400480c70126268c1288acc80130074003800900161d42004c01900460b4c000805f010e008c299832b13be03cc14280090059006601186c90ea61ac44d1832b025e322c051809f0ece097434d40078046007417c811b000e00ec01982d50d8e00c410180188077008c00382bb003a00ec6b5877e8077008c364801c8067001c00e8023062600cc5c18c128067001c011801d002e043416a803199161a8c2f186c918521e02003c0310066001c48440398a8a277c16787908063008c00e8017051200cc01c80c5015600c41428a8b01e6048454d8341112100e6000802305120a2c02f8087006f175c65887a28067037400b4031814a2682016c0230626175c1d689dc803b1f7c0118313001a007405a878e803b1f7c00e877b0046101c013c2e90dce194405687a116ce06f41108165050a02640f3401d818e1d94049802313861ec412886510f4100663aa877d0f3602e43b440178002056c01180190fbe039400e8017013600e407f87bf03aa246200bc0e50072102c189800d01e21efc0a685fd0bfe17cc2ee84410886160c07980f70eca05b400b84ec803b02a406280ab058e22d200cc0010046039402f81690072322c299869f0bbe0f8c1cb8019015611a4031896c8033039429981690072008c645869f0bbe0f8c1cd8457005a1a6c189800d074a0064169809705a6322c34d85f301461b241958d05027203e401381de8033039429981690072008c645869f0bbe0f8c22c83970d3a1774189800d00be00c4019816d0032041c221876d000e160c079830b04fa184c00e40338a6605a401c8c8b0d3e177c1f184590d3a1774189800d0032041c2218b530eb100c6072802319161a843018d12805b00e464585330d3e177c1f340238376008c07280e90f961b0419589a3164603f407b809f0d361d6c4d4816d0fc21dba011c05f005a008c0dd80e9001a1f2c018853307d21e74591869b0d3e1874019898d0f06165416f851b043617942ae87950136085c66d40338be61d6c3b78bad02fe1f12018c0010115008e0dd8022805b023408f4023804600a607487ca8047008c005c00b0655008e0dd87b30a661d6c17e85bf0d42) (ReplayFast.packedGroup 4 0x376000c00387a5000a14cc00080350a3211ec16d83aa800f000c0028001006a001c3e284750a3208443b782eb021e020409a863d0c7e266c34888b71601001e0018005000200d457282110edd001600181bb0051000e0008007000600d4002812f00da00540748d5505aa1b543c7400581d2000401a800917961a244cd80048013000401a8175000200d428c8c1517961a2407d821716f60a1404180e900e9001e0748007000209c401a4007800200d45e586950bc6001c004821f043a1e3c3d0800f0e921efa004c001083e00d2003c31300190016645877a800303a4002802319161a843018313001a001c004814d013e028c19586a30bc61b2434d800105a6025c12e40018002017c01180870ea21d9c19e80f50d6a00da004c00b000b001c01183130ef600243d8800d0ef6021414380050f7d00260118313001a076c013878e800f008c189800d0012004c0118007177e1e3c10f80110eca05745c087be8027001c008876500461ec4009821f043a1e3c00d87a0802700040118007062a01bc31880e5134a293c0a587bf01e6165432c4009800e008c0048ae50d92004c00d80c500720a2c1844013857604643bf400995ca004400c8008802302240b640098002008c189817d0ea6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18269 : (runProg 6 (evenMask 217) (s18269,get4 s18269 0) p18269).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1_R1.H1 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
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
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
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
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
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
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1366 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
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
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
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
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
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
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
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
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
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
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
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
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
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
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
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
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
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
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3989 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4045 := (m.poolC true [7, 62] [16] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4061 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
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
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  intro h8 h15 h16 h39 h44 h56 h62 h64 h72 h79 h80 h84 h103 h108 h120 h124 h126
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u45 (R u39 (R u15 Z2397 15) 39) 45)
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u13 := (R (R (R (R Z6321 u16 16) u44 44) u80 80) u108 108)
  have u77 := (R (R (R (R Z6322 u16 16) u44 44) u80 80) u108 108)
  have u125 := (R (R (R (R Z6324 u16 16) u44 44) u80 80) u108 108)
  have u128 := (R (R (R (R (R Z7473 u16 16) u44 44) u64 64) u80 80) u108 108)
  have good : Claims4 f s18269 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4991,(R u1 Z3 1),(R u1 Z3 1)⟩,Z1172,(R (R (R Z2079 u72 72) u103 103) u120 120),Z3464⟩,⟨⟨Z247,(R (R Z6784 u16 16) u80 80),Z247,Z247⟩,Z1411,(R u109 Z2356 109),Z3857⟩,⟨⟨Z536,(R (R Z7429 u16 16) u80 80),Z536,Z536⟩,(R u29 Z1568 29),(R u124 (R u84 Z2663 84) 124),Z4155⟩,⟨⟨(R u84 Z968 84),(R (R Z7828 u44 44) u108 108),(R u84 Z968 84),(R u84 Z968 84)⟩,Z1848,(R Z2997 u126 126),(R (R Z4801 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z5164,(R u65 Z34 65),(R u65 Z34 65)⟩,(R u84 Z1228 84),(R Z2158 u44 44),Z3566⟩,⟨⟨(R u15 Z317 15),(R (R Z7068 u16 16) u80 80),(R u15 Z317 15),(R u15 Z317 15)⟩,(R u124 Z1449 124),(R u128 Z2475 128),Z3885⟩,⟨⟨Z573,(R (R (R (R Z7461 u16 16) u44 44) u80 80) u108 108),Z573,Z573⟩,Z1637,Z2770,Z4378⟩,⟨(R u84 Z1029 84),(R u109 Z1917 109),(R u128 (R u124 Z3083 124) 128),(R (R Z4825 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z5510,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1311,(R (R Z2210 u44 44) u47 47),Z3682⟩,⟨⟨Z471,(R (R Z7265 u44 44) u108 108),Z471,Z471⟩,(R u93 Z1485 93),(R u49 Z2525 49),(R (R Z4005 u8 8) u72 72)⟩,⟨⟨(R (R Z719 u77 77) u80 80),Z7606,(R (R Z719 u77 77) u80 80),(R (R Z719 u77 77) u80 80)⟩,Z1751,(R Z2835 u120 120),Z4556⟩,⟨(R u93 Z1077 93),Z1961,(R (R Z3237 u47 47) u61 61),(R (R Z4849 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u20 20),Z5679,(R (R Z162 u8 8) u20 20),(R (R Z162 u8 8) u20 20)⟩,Z1356,(R u109 Z2315 109),Z3763⟩,⟨⟨Z502,(R (R Z7370 u44 44) u108 108),Z502,Z502⟩,(R u62 (R u29 Z1510 29) 62),(R u49 Z2577 49),(R (R Z4030 u8 8) u72 72)⟩,⟨⟨Z883,(R (R Z7748 u44 44) u108 108),Z883,Z883⟩,(R Z1814 u103 103),(R u113 Z2927 113),(R (R Z4745 u8 8) u72 72)⟩,⟨Z1137,(R u39 Z1996 39),Z3337,(R (R Z4889 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z5022,(R u65 Z20 65),(R u65 Z20 65)⟩,Z1193,Z2083,Z3489⟩,⟨⟨Z282,(R (R Z6849 u44 44) u108 108),Z282,Z282⟩,Z1419,(R u109 Z2362 109),Z3873⟩,⟨⟨Z547,(R (R (R (R Z7437 u16 16) u44 44) u80 80) u108 108),Z547,Z547⟩,(R u93 Z1583 93),(R u49 Z2682 49),Z4187⟩,⟨Z979,Z1857,(R Z3023 u60 60),(R (R Z4806 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z5434,(R u1 Z45 1),(R u1 Z45 1)⟩,(R (R Z1251 u72 72) u120 120),Z2171,Z3589⟩,⟨⟨(R (R (R Z350 u72 72) u79 79) u103 103),(R (R Z7074 u16 16) u80 80),(R (R (R Z350 u72 72) u79 79) u103 103),(R (R (R Z350 u72 72) u79 79) u103 103)⟩,(R u84 Z1453 84),(R u113 Z2507 113),(R (R Z3975 u8 8) u72 72)⟩,⟨⟨Z605,(R (R (R (R Z7468 u16 16) u44 44) u80 80) u108 108),Z605,Z605⟩,(R Z1653 u80 80),(R Z2783 u120 120),Z4447⟩,⟨(R u84 Z1035 84),Z1936,(R u124 Z3093 124),(R (R Z4829 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z5523,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1322,Z2231,Z3716⟩,⟨⟨Z478,(R (R Z7299 u16 16) u80 80),Z478,Z478⟩,(R u93 Z1493 93),(R u113 Z2549 113),(R (R Z4011 u8 8) u72 72)⟩,⟨⟨(R (R (R u15 (R Z746 u13 13) 15) u16 16) u47 47),Z7655,(R (R (R u15 (R Z746 u13 13) 15) u16 16) u47 47),(R (R (R u15 (R Z746 u13 13) 15) u16 16) u47 47)⟩,Z1759,(R u56 Z2841 56),Z4596⟩,⟨Z1095,Z1967,(R Z3263 u125 125),(R (R Z4854 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u84 Z177 84),Z5719,(R u84 Z177 84),(R u84 Z177 84)⟩,Z1368,(R (R u109 (R Z2328 u77 77) 109) u125 125),Z3771⟩,⟨⟨Z507,(R (R Z7402 u16 16) u80 80),Z507,Z507⟩,(R u93 Z1531 93),(R u49 Z2590 49),(R (R Z4046 u8 8) u72 72)⟩,⟨⟨(R u84 Z922 84),(R (R Z7769 u44 44) u108 108),(R u84 Z922 84),(R u84 Z922 84)⟩,Z1819,(R Z2942 u125 125),(R (R Z4754 u8 8) u72 72)⟩,⟨Z1144,Z2030,Z3357,Z4909⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z5091,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1198,(R u109 Z2116 109),Z3517⟩,⟨⟨Z292,(R (R Z6865 u44 44) u108 108),Z292,Z292⟩,(R u84 Z1441 84),(R u109 Z2411 109),Z3877⟩,⟨⟨(R Z559 u79 79),(R (R (R (R Z7446 u16 16) u44 44) u80 80) u108 108),(R Z559 u79 79),(R Z559 u79 79)⟩,(R Z1604 u79 79),(R u113 Z2720 113),Z4322⟩,⟨(R u84 Z1017 84),(R Z1868 u108 108),(R u124 Z3032 124),(R (R Z4813 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5453,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u93 Z1286 93),(R Z2183 u108 108),Z3614⟩,⟨⟨(R u65 Z440 65),Z7091,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u124 (R u84 Z1457 84) 124),(R u113 Z2511 113),(R (R Z3989 u8 8) u72 72)⟩,⟨⟨(R (R Z616 u80 80) u108 108),(R (R (R (R Z7472 u16 16) u44 44) u80 80) u108 108),(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,(R u49 (R u1 Z1679 1) 49),(R u56 Z2794 56),Z4479⟩,⟨(R u84 Z1039 84),Z1945,(R (R u62 (R Z3180 u61 61) 62) u64 64),(R (R Z4837 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z5558,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1341,(R Z2238 u108 108),Z3737⟩,⟨⟨Z489,Z7338,Z489,Z489⟩,(R u29 Z1502 29),(R u113 Z2553 113),(R (R Z4016 u8 8) u72 72)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z7699,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,Z1763,(R u56 Z2847 56),(R (R Z4733 u8 8) u72 72)⟩,⟨Z1107,Z1973,(R u128 (R u124 Z3309 124) 128),(R (R Z4867 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z189 u72 72),Z5806,(R Z189 u72 72),(R Z189 u72 72)⟩,Z1380,(R u62 (R u45 Z2332 45) 62),Z3823⟩,⟨⟨Z511,(R (R Z7407 u16 16) u80 80),Z511,Z511⟩,Z1553,(R u113 Z2613 113),Z4061⟩,⟨⟨Z929,Z7783,Z929,Z929⟩,Z1825,(R u62 Z2965 62),(R (R Z4758 u8 8) u72 72)⟩,⟨Z1148,(R u39 Z2035 39),Z3451,Z4955⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z5137,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1203,Z2136,Z3536⟩,⟨⟨(R Z296 u72 72),(R (R Z6936 u16 16) u80 80),(R Z296 u72 72),(R Z296 u72 72)⟩,Z1445,(R (R (R (R Z2458 u16 16) u44 44) u47 47) u64 64),Z3881⟩,⟨⟨(R Z564 u79 79),(R (R (R (R Z7454 u16 16) u44 44) u80 80) u108 108),(R Z564 u79 79),(R Z564 u79 79)⟩,(R (R Z1629 u16 16) u64 64),(R u62 (R u56 Z2748 56) 62),Z4350⟩,⟨(R u84 Z1024 84),(R u45 (R u39 Z1873 39) 45),Z3044,(R (R Z4817 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5474,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u93 Z1299 93),Z2187,Z3619⟩,⟨⟨(R u65 Z452 65),(R (R Z7191 u16 16) u80 80),(R u65 Z452 65),(R u65 Z452 65)⟩,(R u29 Z1470 29),(R u113 Z2515 113),(R (R Z3996 u8 8) u72 72)⟩,⟨⟨(R (R Z694 u13 13) u16 16),(R (R Z7590 u44 44) u108 108),(R (R Z694 u13 13) u16 16),(R (R Z694 u13 13) u16 16)⟩,(R u113 (R u65 Z1705 65) 113),(R u39 Z2807 39),Z4519⟩,⟨(R u29 Z1044 29),Z1951,Z3211,(R (R Z4842 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z5653,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1352,(R u45 Z2306 45),Z3756⟩,⟨⟨Z497,(R (R Z7363 u44 44) u108 108),Z497,Z497⟩,(R u29 Z1506 29),(R u113 Z2557 113),(R (R Z4025 u8 8) u72 72)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z7724,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,Z1800,(R u56 Z2856 56),(R (R Z4739 u8 8) u72 72)⟩,⟨Z1116,(R u39 Z1983 39),Z3323,(R (R Z4875 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z226 65),Z6773,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1407,(R u45 Z2336 45),Z3847⟩,⟨⟨(R u15 Z525 15),(R (R Z7419 u16 16) u80 80),(R u15 Z525 15),(R u15 Z525 15)⟩,(R u29 Z1557 29),Z2626,Z4118⟩,⟨⟨(R Z958 u20 20),(R (R Z7799 u44 44) u108 108),(R Z958 u20 20),(R Z958 u20 20)⟩,Z1834,(R u124 Z2986 124),(R (R Z4763 u8 8) u72 72)⟩,⟨Z1158,(R u56 Z2044 56),Z3458,Z4965⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4993,(R u1 Z15 1),(R u1 Z15 1)⟩,Z1173,(R (R (R Z2080 u72 72) u103 103) u120 120),Z3465⟩,⟨⟨Z267,(R (R (R (R Z6786 u16 16) u44 44) u80 80) u108 108),Z267,Z267⟩,Z1412,(R u109 Z2357 109),Z3861⟩,⟨⟨Z541,(R (R Z7430 u16 16) u80 80),Z541,Z541⟩,(R u29 (R u15 Z1569 15) 29),(R u124 Z2668 124),Z4156⟩,⟨(R u84 Z969 84),Z1850,Z2999,(R (R Z4802 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z5420,(R u1 Z36 1),(R u1 Z36 1)⟩,Z1229,(R Z2159 u44 44),Z3572⟩,⟨⟨(R u39 (R u15 Z318 15) 39),(R (R Z7069 u16 16) u80 80),(R u39 (R u15 Z318 15) 39),(R u39 (R u15 Z318 15) 39)⟩,(R u84 Z1450 84),(R (R Z2483 u80 80) u108 108),Z3886⟩,⟨⟨Z579,(R (R Z7462 u16 16) u80 80),Z579,Z579⟩,(R u128 Z1641 128),Z2779,Z4402⟩,⟨(R u84 Z1031 84),(R Z1920 u103 103),(R u128 (R u124 Z3085 124) 128),(R (R Z4826 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z5512,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1316,(R (R Z2211 u44 44) u47 47),Z3684⟩,⟨⟨Z472,Z7284,Z472,Z472⟩,(R u93 Z1486 93),(R u49 Z2526 49),(R (R Z4006 u8 8) u72 72)⟩,⟨⟨(R (R Z720 u77 77) u80 80),(R (R Z7614 u44 44) u108 108),(R (R Z720 u77 77) u80 80),(R (R Z720 u77 77) u80 80)⟩,Z1753,(R (R Z2836 u103 103) u120 120),Z4564⟩,⟨(R u93 Z1082 93),Z1962,(R u128 Z3242 128),(R (R Z4850 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u20 20),Z5692,(R (R Z164 u8 8) u20 20),(R (R Z164 u8 8) u20 20)⟩,Z1357,(R u109 Z2318 109),Z3764⟩,⟨⟨Z503,(R (R Z7377 u44 44) u108 108),Z503,Z503⟩,(R u93 Z1527 93),(R u49 Z2586 49),(R (R Z4031 u8 8) u72 72)⟩,⟨⟨(R Z907 u20 20),(R (R Z7749 u44 44) u108 108),(R Z907 u20 20),(R Z907 u20 20)⟩,Z1815,(R u113 Z2933 113),(R (R Z4746 u8 8) u72 72)⟩,⟨Z1140,(R (R u39 Z1998 39) u47 47),Z3339,(R (R Z4893 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5023,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1195,(R u45 Z2084 45),Z3498⟩,⟨⟨Z283,(R (R Z6856 u44 44) u108 108),Z283,Z283⟩,Z1425,(R u109 Z2364 109),Z3874⟩,⟨⟨Z548,(R (R Z7439 u16 16) u80 80),Z548,Z548⟩,(R u93 Z1590 93),(R u113 Z2708 113),Z4314⟩,⟨Z980,Z1860,(R u124 Z3028 124),(R (R Z4807 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5443,(R u65 Z62 65),(R u65 Z62 65)⟩,Z1254,Z2179,Z3591⟩,⟨⟨(R (R (R Z351 u72 72) u79 79) u103 103),(R (R (R (R Z7075 u16 16) u44 44) u80 80) u108 108),(R (R (R Z351 u72 72) u79 79) u103 103),(R (R (R Z351 u72 72) u79 79) u103 103)⟩,(R u124 (R u84 Z1454 84) 124),(R u113 Z2508 113),(R (R Z3978 u8 8) u72 72)⟩,⟨⟨(R (R Z613 u80 80) u108 108),(R (R (R (R Z7469 u16 16) u44 44) u80 80) u108 108),(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,(R u49 (R u1 Z1669 1) 49),(R (R Z2784 u120 120) u126 126),Z4450⟩,⟨(R u84 Z1036 84),Z1937,(R u128 (R u124 Z3096 124) 128),(R (R Z4831 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z5531,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1323,Z2235,Z3719⟩,⟨⟨Z483,(R (R (R (R Z7300 u16 16) u44 44) u80 80) u108 108),Z483,Z483⟩,(R (R u93 (R Z1499 u77 77) 93) u125 125),(R u113 Z2550 113),(R (R Z4013 u8 8) u72 72)⟩,⟨⟨(R (R (R u15 (R Z747 u13 13) 15) u16 16) u47 47),Z7656,(R (R (R u15 (R Z747 u13 13) 15) u16 16) u47 47),(R (R (R u15 (R Z747 u13 13) 15) u16 16) u47 47)⟩,Z1760,(R u56 Z2843 56),Z4654⟩,⟨Z1099,Z1969,(R u128 (R u124 Z3296 124) 128),(R (R Z4858 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u84 Z181 84),Z5724,(R u84 Z181 84),(R u84 Z181 84)⟩,Z1369,Z2329,Z3793⟩,⟨⟨Z508,(R (R Z7403 u16 16) u80 80),Z508,Z508⟩,(R u93 Z1532 93),(R u113 Z2604 113),(R (R Z4047 u8 8) u72 72)⟩,⟨⟨(R u84 Z924 84),(R (R Z7776 u44 44) u108 108),(R u84 Z924 84),(R u84 Z924 84)⟩,Z1821,Z2946,(R (R Z4755 u8 8) u72 72)⟩,⟨Z1145,(R u39 Z2031 39),Z3372,Z4910⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5096,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1199,(R u109 Z2121 109),Z3527⟩,⟨⟨Z293,(R (R Z6867 u44 44) u108 108),Z293,Z293⟩,Z1442,(R u109 Z2420 109),Z3878⟩,⟨⟨(R Z560 u79 79),(R (R Z7447 u16 16) u80 80),(R Z560 u79 79),(R Z560 u79 79)⟩,Z1606,(R Z2731 u125 125),Z4326⟩,⟨(R u84 Z1018 84),(R Z1869 u108 108),(R u124 Z3034 124),(R (R Z4814 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5457,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u93 Z1287 93),(R Z2184 u108 108),Z3615⟩,⟨⟨(R u65 Z441 65),Z7114,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u124 Z1458 124),(R u113 Z2512 113),(R (R Z3990 u8 8) u72 72)⟩,⟨⟨(R (R Z617 u80 80) u108 108),(R (R Z7474 u16 16) u80 80),(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,(R u113 (R u65 Z1695 65) 113),(R u56 (R u39 Z2795 39) 56),Z4494⟩,⟨(R u84 Z1040 84),Z1947,(R (R u62 (R Z3181 u61 61) 62) u64 64),(R (R Z4838 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z5599,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1343,(R Z2239 u108 108),Z3738⟩,⟨⟨Z491,(R (R Z7346 u44 44) u108 108),Z491,Z491⟩,(R u29 Z1503 29),(R u113 Z2554 113),(R (R Z4022 u8 8) u72 72)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z7700,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,Z1765,(R u56 Z2850 56),(R (R Z4736 u8 8) u72 72)⟩,⟨Z1108,Z1974,(R u128 (R (R Z3314 u120 120) u126 126) 128),(R (R Z4869 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z195 1),(R (R Z6757 u44 44) u108 108),(R u1 Z195 1),(R u1 Z195 1)⟩,Z1381,(R u45 Z2333 45),Z3826⟩,⟨⟨Z512,(R (R Z7411 u16 16) u80 80),Z512,Z512⟩,(R u29 Z1554 29),(R u113 Z2614 113),Z4087⟩,⟨⟨Z934,Z7787,Z934,Z934⟩,Z1828,(R Z2970 u60 60),(R (R Z4759 u8 8) u72 72)⟩,⟨Z1151,(R u56 (R u39 Z2036 39) 56),Z3452,Z4957⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z5142,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u56 Z1205 56),Z2145,Z3538⟩,⟨⟨Z300,(R (R Z6938 u16 16) u80 80),Z300,Z300⟩,(R u124 Z1446 124),(R (R (R Z2459 u16 16) u47 47) u64 64),Z3882⟩,⟨⟨Z565,(R (R Z7455 u16 16) u80 80),Z565,Z565⟩,(R (R Z1630 u16 16) u64 64),(R u62 (R u56 Z2749 56) 62),Z4366⟩,⟨(R u84 Z1025 84),(R u45 (R u39 Z1886 39) 45),Z3051,(R (R Z4819 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5480,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1304,(R Z2188 u108 108),Z3620⟩,⟨⟨(R Z455 u77 77),(R (R (R (R Z7195 u16 16) u44 44) u80 80) u108 108),(R Z455 u77 77),(R Z455 u77 77)⟩,(R u29 Z1474 29),(R u113 Z2516 113),(R (R Z3998 u8 8) u72 72)⟩,⟨⟨(R (R Z695 u13 13) u16 16),Z7599,(R (R Z695 u13 13) u16 16),(R (R Z695 u13 13) u16 16)⟩,Z1712,Z2828,Z4527⟩,⟨Z1065,Z1953,(R (R (R Z3232 u47 47) u61 61) u64 64),(R (R Z4843 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z5654,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1353,(R (R (R u45 (R Z2312 u13 13) 45) u47 47) u61 61),Z3758⟩,⟨⟨Z498,Z7364,Z498,Z498⟩,(R u62 (R u29 Z1507 29) 62),(R u113 Z2558 113),(R (R Z4026 u8 8) u72 72)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z7734 u44 44) u108 108),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,Z1811,(R u56 Z2859 56),(R (R Z4740 u8 8) u72 72)⟩,⟨Z1117,(R u39 Z1984 39),Z3331,(R (R Z4883 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z227 65),Z6774,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1408,(R u62 (R u45 Z2337 45) 62),Z3850⟩,⟨⟨(R u15 Z529 15),(R (R Z7426 u16 16) u80 80),(R u15 Z529 15),(R u15 Z529 15)⟩,(R u29 (R u15 Z1565 15) 29),(R u56 Z2634 56),Z4119⟩,⟨⟨(R Z959 u20 20),Z7804,(R Z959 u20 20),(R Z959 u20 20)⟩,Z1837,(R u124 Z2987 124),(R (R Z4767 u8 8) u72 72)⟩,⟨Z1167,(R u56 Z2047 56),Z3460,Z4968⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z4995,(R u1 Z18 1),(R u1 Z18 1)⟩,Z1175,(R (R (R Z2081 u72 72) u103 103) u120 120),Z3467⟩,⟨⟨(R Z270 u8 8),(R (R Z6787 u16 16) u80 80),(R Z270 u8 8),(R Z270 u8 8)⟩,Z1413,(R u109 Z2359 109),Z3866⟩,⟨⟨Z542,(R (R Z7431 u16 16) u80 80),Z542,Z542⟩,(R u93 Z1580 93),(R u124 (R u84 Z2669 84) 124),Z4163⟩,⟨(R u84 Z970 84),Z1851,Z3017,(R (R Z4803 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z5430,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u84 Z1232 84),Z2161,Z3575⟩,⟨⟨(R u39 (R u15 Z320 15) 39),(R (R Z7070 u16 16) u80 80),(R u39 (R u15 Z320 15) 39),(R u39 (R u15 Z320 15) 39)⟩,Z1451,(R u49 Z2505 49),(R (R Z3973 u8 8) u72 72)⟩,⟨⟨Z593,(R (R Z7463 u16 16) u80 80),Z593,Z593⟩,Z1643,(R (R Z2781 u120 120) u126 126),Z4418⟩,⟨(R u84 Z1032 84),Z1924,(R u128 (R u124 Z3089 124) 128),(R (R Z4827 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z5520,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1317,(R (R Z2212 u44 44) u47 47),Z3688⟩,⟨⟨Z475,(R (R Z7295 u16 16) u80 80),Z475,Z475⟩,(R u93 Z1489 93),(R u49 Z2527 49),(R (R Z4007 u8 8) u72 72)⟩,⟨⟨(R (R Z721 u77 77) u80 80),(R (R Z7636 u44 44) u108 108),(R (R Z721 u77 77) u80 80),(R (R Z721 u77 77) u80 80)⟩,Z1755,(R (R Z2837 u103 103) u120 120),Z4572⟩,⟨(R u93 Z1083 93),Z1963,(R u128 Z3245 128),(R (R Z4852 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u84 Z175 84),Z5711,(R u84 Z175 84),(R u84 Z175 84)⟩,Z1359,(R u109 Z2319 109),Z3765⟩,⟨⟨Z504,(R (R Z7399 u16 16) u80 80),Z504,Z504⟩,(R u93 Z1528 93),(R u49 Z2588 49),(R (R Z4032 u8 8) u72 72)⟩,⟨⟨(R u84 Z920 84),(R (R Z7750 u44 44) u108 108),(R u84 Z920 84),(R u84 Z920 84)⟩,(R Z1817 u103 103),(R u113 Z2934 113),(R (R Z4750 u8 8) u72 72)⟩,⟨Z1142,(R (R u39 Z2001 39) u47 47),Z3341,(R (R Z4897 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5028,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1196,(R u109 Z2110 109),Z3503⟩,⟨⟨Z290,Z6857,Z290,Z290⟩,(R (R Z1437 u20 20) u60 60),(R Z2381 u126 126),Z3875⟩,⟨⟨Z554,(R (R Z7444 u16 16) u80 80),Z554,Z554⟩,(R u93 Z1592 93),(R u113 Z2713 113),Z4318⟩,⟨Z988,(R Z1865 u108 108),(R u124 Z3029 124),(R (R Z4808 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5447,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u29 Z1255 29),Z2180,Z3596⟩,⟨⟨(R u1 Z408 1),(R (R Z7078 u16 16) u80 80),(R u1 Z408 1),(R u1 Z408 1)⟩,(R u124 Z1455 124),(R u113 Z2509 113),(R (R Z3979 u8 8) u72 72)⟩,⟨⟨(R (R Z614 u80 80) u108 108),(R (R (R (R Z7470 u16 16) u44 44) u80 80) u108 108),(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,(R u49 (R u1 Z1675 1) 49),(R (R Z2786 u120 120) u126 126),Z4466⟩,⟨(R u84 Z1037 84),Z1940,(R u124 (R Z3102 u108 108) 124),(R (R Z4832 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z5533,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1327,(R Z2236 u108 108),Z3733⟩,⟨⟨Z486,(R (R Z7301 u16 16) u80 80),Z486,Z486⟩,Z1500,(R u113 Z2551 113),(R (R Z4014 u8 8) u72 72)⟩,⟨⟨(R (R (R u15 (R Z748 u13 13) 15) u16 16) u47 47),Z7678,(R (R (R u15 (R Z748 u13 13) 15) u16 16) u47 47),(R (R (R u15 (R Z748 u13 13) 15) u16 16) u47 47)⟩,Z1761,(R u56 Z2844 56),Z4691⟩,⟨Z1101,Z1971,(R u128 (R u124 Z3297 124) 128),(R (R Z4859 u8 8) u72 72)⟩⟩,⟨⟨⟨Z182,Z5732,Z182,Z182⟩,Z1370,(R u45 Z2330 45),Z3794⟩,⟨⟨Z509,(R (R (R (R Z7404 u16 16) u44 44) u80 80) u108 108),Z509,Z509⟩,(R u93 Z1534 93),(R u113 Z2605 113),(R (R Z4048 u8 8) u72 72)⟩,⟨⟨Z926,(R (R Z7778 u44 44) u108 108),Z926,Z926⟩,Z1822,(R u62 Z2953 62),(R (R Z4756 u8 8) u72 72)⟩,⟨Z1146,(R u39 Z2032 39),Z3417,Z4915⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z5101,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1200,(R u109 Z2122 109),Z3528⟩,⟨⟨(R Z294 u72 72),(R (R Z6932 u16 16) u80 80),(R Z294 u72 72),(R Z294 u72 72)⟩,(R u124 Z1443 124),Z2435,Z3879⟩,⟨⟨(R Z561 u79 79),(R (R Z7448 u16 16) u80 80),(R Z561 u79 79),(R Z561 u79 79)⟩,(R Z1627 u16 16),Z2734,Z4336⟩,⟨(R u84 Z1021 84),(R Z1870 u108 108),(R u124 Z3035 124),(R (R Z4815 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5458,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u93 Z1292 93),(R Z2185 u108 108),Z3617⟩,⟨⟨(R u65 Z446 65),(R (R Z7154 u44 44) u108 108),(R u65 Z446 65),(R u65 Z446 65)⟩,(R u124 (R u84 Z1459 84) 124),(R u113 Z2513 113),(R (R Z3992 u8 8) u72 72)⟩,⟨⟨Z671,(R (R Z7475 u16 16) u80 80),Z671,Z671⟩,(R u113 (R u65 Z1701 65) 113),(R u56 Z2796 56),Z4510⟩,⟨(R u84 Z1041 84),Z1948,(R (R u62 (R Z3182 u61 61) 62) u64 64),(R (R Z4839 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z5619,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1349,(R Z2240 u108 108),Z3739⟩,⟨⟨Z492,(R (R Z7355 u44 44) u108 108),Z492,Z492⟩,(R u62 (R u29 Z1504 29) 62),(R u113 Z2555 113),(R (R Z4023 u8 8) u72 72)⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z7701,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,(R u39 Z1770 39),(R u56 Z2852 56),(R (R Z4737 u8 8) u72 72)⟩,⟨Z1111,Z1975,Z3317,(R (R Z4870 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z200 1),Z6767,(R u1 Z200 1),(R u1 Z200 1)⟩,Z1383,(R u45 Z2334 45),Z3827⟩,⟨⟨(R u15 Z518 15),(R (R Z7414 u16 16) u80 80),(R u15 Z518 15),(R u15 Z518 15)⟩,(R u29 Z1555 29),(R u113 Z2615 113),Z4094⟩,⟨⟨Z936,(R (R Z7797 u44 44) u108 108),Z936,Z936⟩,Z1830,(R u124 Z2976 124),(R (R Z4761 u8 8) u72 72)⟩,⟨Z1154,(R u56 (R u39 Z2038 39) 56),Z3455,Z4959⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z5147,(R u65 Z30 65),(R u65 Z30 65)⟩,(R u56 Z1210 56),Z2156,Z3540⟩,⟨⟨(R u15 Z314 15),(R (R Z6941 u16 16) u80 80),(R u15 Z314 15),(R u15 Z314 15)⟩,(R u84 Z1447 84),(R (R (R (R Z2460 u16 16) u44 44) u47 47) u64 64),Z3883⟩,⟨⟨Z567,(R (R Z7457 u16 16) u80 80),Z567,Z567⟩,(R (R Z1631 u16 16) u64 64),(R u56 Z2750 56),Z4370⟩,⟨(R u84 Z1027 84),(R u109 Z1905 109),(R u128 (R u124 Z3079 124) 128),(R (R Z4820 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5488,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1307,Z2189,Z3671⟩,⟨⟨Z459,Z7210,Z459,Z459⟩,(R (R u29 (R Z1483 u13 13) 29) u61 61),(R u113 Z2517 113),(R (R Z3999 u8 8) u72 72)⟩,⟨⟨(R Z696 u13 13),Z7600,(R Z696 u13 13),(R Z696 u13 13)⟩,Z1723,Z2831,Z4531⟩,⟨(R u93 Z1070 93),Z1954,(R (R (R Z3234 u47 47) u61 61) u64 64),(R (R Z4844 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5656,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1354,(R u109 Z2313 109),Z3759⟩,⟨⟨Z500,Z7365,Z500,Z500⟩,(R u29 Z1508 29),Z2574,(R (R Z4027 u8 8) u72 72)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z7741 u44 44) u108 108),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,(R Z1812 u103 103),(R (R u56 Z2864 56) u64 64),(R (R Z4742 u8 8) u72 72)⟩,⟨Z1119,(R u39 Z1987 39),Z3333,(R (R Z4884 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z233 65),(R (R Z6782 u16 16) u80 80),(R u65 Z233 65),(R u65 Z233 65)⟩,Z1409,(R u45 Z2338 45),Z3852⟩,⟨⟨(R u15 Z530 15),(R (R (R (R Z7427 u16 16) u44 44) u80 80) u108 108),(R u15 Z530 15),(R u15 Z530 15)⟩,(R u29 Z1566 29),(R (R Z2652 u20 20) u60 60),Z4130⟩,⟨⟨(R Z960 u20 20),(R (R Z7818 u44 44) u108 108),(R Z960 u20 20),(R Z960 u20 20)⟩,Z1845,(R u124 Z2988 124),(R (R Z4799 u8 8) u72 72)⟩,⟨Z1170,Z2067,Z3462,Z4970⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z5003,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1184,(R (R Z2082 u72 72) u120 120),Z3488⟩,⟨⟨Z281,(R (R Z6841 u44 44) u108 108),Z281,Z281⟩,Z1414,(R u109 Z2360 109),Z3868⟩,⟨⟨Z546,(R (R Z7435 u16 16) u80 80),Z546,Z546⟩,(R u93 Z1581 93),(R u124 (R u84 Z2674 84) 124),Z4167⟩,⟨(R u84 Z972 84),Z1854,Z3018,(R (R Z4804 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z5432,(R u1 Z40 1),(R u1 Z40 1)⟩,(R u84 Z1238 84),Z2170,Z3581⟩,⟨⟨(R (R (R Z348 u72 72) u79 79) u103 103),(R (R Z7073 u16 16) u80 80),(R (R (R Z348 u72 72) u79 79) u103 103),(R (R (R Z348 u72 72) u79 79) u103 103)⟩,(R u124 Z1452 124),(R u113 Z2506 113),(R (R Z3974 u8 8) u72 72)⟩,⟨⟨Z599,(R (R Z7464 u16 16) u80 80),Z599,Z599⟩,(R u128 Z1647 128),(R (R Z2782 u120 120) u126 126),Z4435⟩,⟨(R u84 Z1034 84),Z1931,(R u128 (R u124 Z3091 124) 128),(R (R Z4828 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z5521,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1321,Z2230,Z3710⟩,⟨⟨Z476,(R (R Z7296 u16 16) u80 80),Z476,Z476⟩,(R u93 Z1490 93),(R u49 Z2531 49),(R (R Z4008 u8 8) u72 72)⟩,⟨⟨(R Z722 u77 77),Z7654,(R Z722 u77 77),(R Z722 u77 77)⟩,Z1756,(R (R Z2838 u103 103) u120 120),Z4588⟩,⟨(R u93 Z1088 93),Z1966,(R u128 Z3246 128),(R (R Z4853 u8 8) u72 72)⟩⟩,⟨⟨⟨Z176,Z5718,Z176,Z176⟩,Z1366,(R u109 Z2322 109),Z3767⟩,⟨⟨Z506,(R (R Z7400 u16 16) u80 80),Z506,Z506⟩,(R u93 Z1529 93),(R u49 Z2589 49),(R (R Z4045 u8 8) u72 72)⟩,⟨⟨(R u84 Z921 84),(R (R Z7752 u44 44) u108 108),(R u84 Z921 84),(R u84 Z921 84)⟩,Z1818,(R u113 Z2939 113),(R (R Z4753 u8 8) u72 72)⟩,⟨Z1143,(R (R u39 Z2002 39) u47 47),Z3351,Z4906⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5090,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1197,(R u109 Z2115 109),Z3506⟩,⟨⟨Z291,(R (R Z6863 u44 44) u108 108),Z291,Z291⟩,Z1440,(R u109 Z2409 109),Z3876⟩,⟨⟨Z558,(R (R Z7445 u16 16) u80 80),Z558,Z558⟩,(R u93 Z1594 93),(R u113 Z2719 113),Z4319⟩,⟨(R u84 Z1016 84),(R Z1866 u108 108),(R u124 Z3031 124),(R (R Z4812 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5448,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u93 Z1281 93),Z2182,Z3613⟩,⟨⟨(R u65 Z434 65),Z7089,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u84 Z1456 84),(R u113 Z2510 113),(R (R Z3980 u8 8) u72 72)⟩,⟨⟨(R Z615 u108 108),(R (R (R (R Z7471 u16 16) u44 44) u80 80) u108 108),(R Z615 u108 108),(R Z615 u108 108)⟩,(R u49 (R u1 Z1678 1) 49),Z2787,Z4467⟩,⟨(R u84 Z1038 84),Z1943,(R (R u62 (R Z3179 u61 61) 62) u64 64),(R (R Z4833 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z5541,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1330,(R Z2237 u108 108),Z3735⟩,⟨⟨Z488,(R (R Z7302 u16 16) u80 80),Z488,Z488⟩,(R u29 Z1501 29),(R u113 Z2552 113),(R (R Z4015 u8 8) u72 72)⟩,⟨⟨(R (R u15 (R Z750 u13 13) 15) u47 47),(R (R Z7698 u44 44) u108 108),(R (R u15 (R Z750 u13 13) 15) u47 47),(R (R u15 (R Z750 u13 13) 15) u47 47)⟩,Z1762,(R u56 Z2846 56),Z4706⟩,⟨Z1105,Z1972,(R u128 Z3300 128),(R (R Z4863 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u84 Z187 84),Z5760,(R u84 Z187 84),(R u84 Z187 84)⟩,Z1376,(R u45 Z2331 45),Z3799⟩,⟨⟨Z510,(R (R Z7406 u16 16) u80 80),Z510,Z510⟩,(R Z1552 u126 126),(R u113 Z2612 113),Z4051⟩,⟨⟨Z927,Z7782,Z927,Z927⟩,Z1824,(R u62 Z2964 62),(R (R Z4757 u8 8) u72 72)⟩,⟨Z1147,(R u56 (R u39 Z2033 39) 56),Z3430,Z4954⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z5127,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1201,Z2133,Z3531⟩,⟨⟨(R Z295 u72 72),(R (R Z6934 u16 16) u80 80),(R Z295 u72 72),(R Z295 u72 72)⟩,(R u84 Z1444 84),(R (R (R Z2457 u16 16) u44 44) u47 47),Z3880⟩,⟨⟨(R Z563 u79 79),(R (R Z7453 u16 16) u80 80),(R Z563 u79 79),(R Z563 u79 79)⟩,(R Z1628 u64 64),(R u62 (R u56 Z2736 56) 62),Z4347⟩,⟨(R u84 Z1023 84),Z1871,Z3038,(R (R Z4816 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5463,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u93 Z1293 93),(R Z2186 u108 108),Z3618⟩,⟨⟨(R u65 Z447 65),(R (R Z7181 u44 44) u108 108),(R u65 Z447 65),(R u65 Z447 65)⟩,(R u29 Z1468 29),(R u113 Z2514 113),(R (R Z3994 u8 8) u72 72)⟩,⟨⟨(R (R Z692 u13 13) u16 16),(R (R Z7480 u16 16) u80 80),(R (R Z692 u13 13) u16 16),(R (R Z692 u13 13) u16 16)⟩,(R u113 (R u65 Z1704 65) 113),(R u56 (R u39 Z2797 39) 56),Z4511⟩,⟨Z1042,Z1950,(R u62 (R Z3183 u61 61) 62),(R (R Z4840 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z5624,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1350,(R u45 Z2299 45),Z3741⟩,⟨⟨Z496,Z7357,Z496,Z496⟩,(R u29 Z1505 29),(R u113 Z2556 113),(R (R Z4024 u8 8) u72 72)⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z7705 u44 44) u108 108),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,Z1799,(R u56 Z2853 56),(R (R Z4738 u8 8) u72 72)⟩,⟨Z1114,Z1976,Z3318,(R (R Z4871 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R Z6772 u44 44) u108 108),(R u65 Z221 65),(R u65 Z221 65)⟩,Z1402,(R u62 (R u45 Z2335 45) 62),Z3830⟩,⟨⟨(R u15 Z519 15),(R (R (R (R Z7416 u16 16) u44 44) u80 80) u108 108),(R u15 Z519 15),(R u15 Z519 15)⟩,(R u29 (R u15 Z1556 15) 29),(R u113 Z2617 113),Z4095⟩,⟨⟨Z955,(R (R Z7798 u44 44) u108 108),Z955,Z955⟩,Z1831,Z2982,(R (R Z4762 u8 8) u72 72)⟩,⟨Z1155,(R u56 Z2042 56),Z3456,Z4960⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z5156,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u56 Z1216 56),(R Z2157 u44 44),Z3543⟩,⟨⟨(R u39 (R u15 Z315 15) 39),(R (R Z7009 u44 44) u108 108),(R u39 (R u15 Z315 15) 39),(R u39 (R u15 Z315 15) 39)⟩,(R u124 (R u84 Z1448 84) 124),(R u128 Z2469 128),Z3884⟩,⟨⟨Z568,(R (R Z7458 u16 16) u80 80),Z568,Z568⟩,(R (R Z1632 u16 16) u64 64),(R u62 Z2754 62),Z4374⟩,⟨(R u84 Z1028 84),(R u109 Z1906 109),(R u124 Z3082 124),(R (R Z4821 u8 8) u72 72)⟩⟩,⟨⟨⟨Z88,Z5493,Z88,Z88⟩,Z1309,Z2209,Z3675⟩,⟨⟨Z465,Z7243,Z465,Z465⟩,(R u93 Z1484 93),(R u113 Z2521 113),(R (R Z4002 u8 8) u72 72)⟩,⟨⟨(R (R Z718 u77 77) u80 80),Z7601,(R (R Z718 u77 77) u80 80),(R (R Z718 u77 77) u80 80)⟩,Z1749,(R (R Z2834 u103 103) u120 120),Z4551⟩,⟨(R u93 Z1076 93),Z1960,(R (R (R Z3235 u47 47) u61 61) u64 64),(R (R Z4848 u8 8) u72 72)⟩⟩,⟨⟨⟨Z139,Z5674,Z139,Z139⟩,Z1355,(R u109 Z2314 109),Z3762⟩,⟨⟨Z501,Z7366,Z501,Z501⟩,(R u62 (R u29 Z1509 29) 62),Z2575,(R (R Z4029 u8 8) u72 72)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z7742,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,(R Z1813 u103 103),(R u49 Z2895 49),(R (R Z4744 u8 8) u72 72)⟩,⟨Z1127,(R u39 Z1990 39),Z3335,(R (R Z4888 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z244 u77 77),(R (R Z6783 u16 16) u80 80),(R Z244 u77 77),(R Z244 u77 77)⟩,Z1410,(R u62 (R u45 Z2339 45) 62),Z3855⟩,⟨⟨(R u15 Z531 15),(R (R Z7428 u16 16) u80 80),(R u15 Z531 15),(R u15 Z531 15)⟩,(R u29 (R u15 Z1567 15) 29),(R u124 Z2662 124),Z4147⟩,⟨⟨(R u84 Z967 84),(R (R Z7819 u44 44) u108 108),(R u84 Z967 84),(R u84 Z967 84)⟩,Z1847,Z2992,(R (R Z4800 u8 8) u72 72)⟩,⟨Z1171,(R (R Z2078 u72 72) u103 103),Z3463,Z4978⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18269 ok18269)
